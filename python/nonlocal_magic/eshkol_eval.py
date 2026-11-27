# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""DoS-hardened forward-mode dual-number Eshkol (.esk) S-expression evaluator.

Executes our live Eshkol modules (`eshkol/src/*.esk`) with strict resource caps
(MAX_TOKENS, MAX_EXPR_DEPTH, MAX_EVAL_STEPS) and exact forward-mode automatic
differentiation via dual numbers `Dual(val, dot)`.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

MAX_TOKENS = 4096
MAX_EXPR_DEPTH = 64
MAX_EVAL_STEPS = 50000


class EshkolSecurityError(ValueError):
    """Raised when an Eshkol source violates DoS resource caps or syntax safety."""


@dataclass(frozen=True)
class Dual:
    val: float
    dot: float = 0.0

    def __add__(self, other: Dual | float) -> Dual:
        o = other if isinstance(other, Dual) else Dual(float(other), 0.0)
        return Dual(self.val + o.val, self.dot + o.dot)

    def __sub__(self, other: Dual | float) -> Dual:
        o = other if isinstance(other, Dual) else Dual(float(other), 0.0)
        return Dual(self.val - o.val, self.dot - o.dot)

    def __neg__(self) -> Dual:
        return Dual(-self.val, -self.dot)

    def __mul__(self, other: Dual | float) -> Dual:
        o = other if isinstance(other, Dual) else Dual(float(other), 0.0)
        return Dual(self.val * o.val, self.dot * o.val + self.val * o.dot)

    def __truediv__(self, other: Dual | float) -> Dual:
        o = other if isinstance(other, Dual) else Dual(float(other), 0.0)
        if o.val == 0.0:
            raise ZeroDivisionError("Dual division by zero")
        return Dual(self.val / o.val, (self.dot * o.val - self.val * o.dot) / (o.val * o.val))


def _d_sin(x: Dual) -> Dual:
    return Dual(math.sin(x.val), math.cos(x.val) * x.dot)


def _d_cos(x: Dual) -> Dual:
    return Dual(math.cos(x.val), -math.sin(x.val) * x.dot)


def _d_log(x: Dual) -> Dual:
    if x.val <= 0.0:
        raise ValueError("log domain error")
    return Dual(math.log(x.val), x.dot / x.val)


def _d_exp(x: Dual) -> Dual:
    ex = math.exp(x.val)
    return Dual(ex, ex * x.dot)


def _d_sqrt(x: Dual) -> Dual:
    if x.val < 0.0:
        raise ValueError("sqrt domain error")
    sq = math.sqrt(x.val)
    return Dual(sq, 0.0 if sq == 0.0 else x.dot / (2.0 * sq))


def _to_dual(x: Any) -> Dual:
    if isinstance(x, Dual):
        return x
    if isinstance(x, (int, float)):
        return Dual(float(x), 0.0)
    raise TypeError(f"Expected numeric or Dual, got {type(x)}")


def tokenize(src: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch in " \t\r\n":
            i += 1
            continue
        if ch == ";":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch in "()":
            tokens.append(ch)
            i += 1
        else:
            j = i
            while j < n and src[j] not in " \t\r\n();":
                j += 1
            tokens.append(src[i:j])
            i = j
        if len(tokens) > MAX_TOKENS:
            raise EshkolSecurityError(f"Token limit exceeded ({MAX_TOKENS})")
    return tokens


def parse_all(tokens: list[str]) -> list[Any]:
    pos = 0

    def parse_one(depth: int) -> Any:
        nonlocal pos
        if depth > MAX_EXPR_DEPTH:
            raise EshkolSecurityError(f"Expression depth limit exceeded ({MAX_EXPR_DEPTH})")
        if pos >= len(tokens):
            raise EshkolSecurityError("Unexpected EOF in Eshkol expression")
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            lst = []
            while pos < len(tokens) and tokens[pos] != ")":
                lst.append(parse_one(depth + 1))
            if pos >= len(tokens):
                raise EshkolSecurityError("Unclosed '(' in Eshkol source")
            pos += 1
            return lst
        if tok == ")":
            raise EshkolSecurityError("Unexpected ')' in Eshkol source")
        try:
            return Dual(float(tok), 0.0)
        except ValueError:
            return tok

    exprs = []
    while pos < len(tokens):
        exprs.append(parse_one(0))
    return exprs


class EshkolEnv:
    def __init__(self) -> None:
        self.steps = 0
        self.globals: dict[str, Any] = {
            "pi": Dual(math.pi, 0.0),
            "+": lambda a, b: _to_dual(a) + _to_dual(b),
            "-": lambda *args: (-_to_dual(args[0])) if len(args) == 1 else (_to_dual(args[0]) - _to_dual(args[1])),
            "*": lambda a, b: _to_dual(a) * _to_dual(b),
            "/": lambda a, b: _to_dual(a) / _to_dual(b),
            "sin": lambda a: _d_sin(_to_dual(a)),
            "cos": lambda a: _d_cos(_to_dual(a)),
            "log": lambda a: _d_log(_to_dual(a)),
            "exp": lambda a: _d_exp(_to_dual(a)),
            "sqrt": lambda a: _d_sqrt(_to_dual(a)),
        }

    def eval_expr(self, expr: Any, env: dict[str, Any], depth: int = 0) -> Any:
        self.steps += 1
        if self.steps > MAX_EVAL_STEPS:
            raise EshkolSecurityError(f"Evaluation step limit exceeded ({MAX_EVAL_STEPS})")
        if depth > MAX_EXPR_DEPTH:
            raise EshkolSecurityError(f"Evaluation depth limit exceeded ({MAX_EXPR_DEPTH})")
        if not hasattr(self, "call_depth"):
            self.call_depth = 0
        if self.call_depth > MAX_EXPR_DEPTH:
            raise EshkolSecurityError(f"Call recursion depth limit exceeded ({MAX_EXPR_DEPTH})")
        if isinstance(expr, Dual):
            return expr
        if isinstance(expr, str):
            if expr in env:
                return env[expr]
            if expr in self.globals:
                return self.globals[expr]
            raise NameError(f"Unbound Eshkol symbol: {expr}")
        if not isinstance(expr, list) or not expr:
            raise EshkolSecurityError("Empty or invalid S-expression")
        head = expr[0]
        if head == "define":
            sig = expr[1]
            body = expr[2]
            if isinstance(sig, list):
                fname = sig[0]
                params = list(sig[1:])
                captured_env = dict(env)

                def _closure(
                    *args: Any,
                    _fname: str = fname,
                    _params: list[Any] = params,
                    _body: Any = body,
                    _env: dict[str, Any] | None = None,
                ) -> Any:
                    if len(args) != len(_params):
                        raise TypeError(f"{_fname} expects {len(_params)} args, got {len(args)}")
                    self.call_depth += 1
                    try:
                        if self.call_depth > MAX_EXPR_DEPTH:
                            raise EshkolSecurityError(f"Call recursion depth limit exceeded ({MAX_EXPR_DEPTH})")
                        local = dict(captured_env if _env is None else _env)
                        for k, v in zip(_params, args):
                            local[k] = v
                        return self.eval_expr(_body, local, depth + 1)
                    finally:
                        self.call_depth -= 1

                self.globals[fname] = _closure
                return _closure
            val = self.eval_expr(body, env, depth + 1)
            self.globals[sig] = val
            return val
        if head == "let":
            bindings = expr[1]
            body = expr[2]
            local = dict(env)
            for b in bindings:
                local[b[0]] = self.eval_expr(b[1], env, depth + 1)
            return self.eval_expr(body, local, depth + 1)
        if head == "deriv":
            fn = self.eval_expr(expr[1], env, depth + 1)
            x_val = _to_dual(self.eval_expr(expr[2], env, depth + 1))
            if not callable(fn):
                raise TypeError("deriv expects a callable function")
            res = _to_dual(fn(Dual(x_val.val, 1.0)))
            return Dual(res.dot, 0.0)
        fn = self.eval_expr(head, env, depth + 1)
        if not callable(fn):
            raise TypeError(f"Non-callable head: {head}")
        args = [self.eval_expr(a, env, depth + 1) for a in expr[1:]]
        return fn(*args)

    def load_source(self, src: str) -> None:
        tokens = tokenize(src)
        for ex in parse_all(tokens):
            self.eval_expr(ex, self.globals, 0)

    def call(self, fname: str, *args: float | Dual) -> Dual:
        fn: Callable[..., Any] = self.globals[fname]
        return _to_dual(fn(*[_to_dual(a) for a in args]))


def evaluate_eshkol_file(path: Path) -> EshkolEnv:
    env = EshkolEnv()
    env.load_source(path.read_text(encoding="utf-8"))
    return env

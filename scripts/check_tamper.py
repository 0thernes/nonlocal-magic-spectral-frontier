"""Check that Lake Comparator rejects a stronger version of the exported rank inequality."""
# SPDX-License-Identifier: Apache-2.0
import subprocess
from pathlib import Path

THEOREM = "p1_universal_gap_c1_le_log2_7_3"


def strengthen_challenge(source: str) -> str:
    header = f"theorem {THEOREM} :"
    if source.count(header) != 1:
        raise ValueError("Expected one declaration of the universal rank inequality")
    start = source.index(header)
    stop = source.index(":= by sorry", start)
    signature = source[start:stop]
    coefficient = "≤ 7 * N_CB n"
    if signature.count(coefficient) != 1:
        raise ValueError("Expected one coefficient 7 in the target conclusion")
    return source[:start] + signature.replace(coefficient, "≤ 6 * N_CB n") + source[stop:]


def main() -> None:
    lean = Path(__file__).resolve().parents[1] / "lean"
    challenge = lean / "PalomarChallenge.lean"
    original = challenge.read_bytes()
    modified = strengthen_challenge(original.decode("utf-8"))
    try:
        challenge.write_bytes(modified.encode("utf-8"))
        run = subprocess.run(
            ["lake", "comparator", "--config", "palomar_comparator.json"],
            cwd=lean, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8", errors="replace", check=False,
        )
        print(run.stdout)
        expected = f"Challenge and solution theorem statement do not match: 'NonlocalMagic.Palomar.{THEOREM}'"
        if run.returncode == 0 or expected not in run.stdout:
            raise SystemExit("Expected Comparator to report the changed theorem statement")
    finally:
        challenge.write_bytes(original)
    print("PASS: Comparator rejected the strengthened rank inequality.")


if __name__ == "__main__":
    main()

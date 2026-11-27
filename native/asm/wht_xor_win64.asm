; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
; Hand-written x86-64 NASM assembly (Windows x64 ABI):
; 1. wht_butterfly_i64(int64_t *a [rcx], size_t n [rdx])
;    In-place exact integer Walsh-Hadamard Transform for Pauli/XOR energy spectra.
; 2. xor_f4_brute_u64(uint64_t a0 [rcx], uint64_t a1 [rdx], uint64_t a2 [r8], uint64_t a3 [r9])
;    Exact 4-loop XOR-quadruple counter for F4(a0, a1, a2, a3) with zero external deps.

default rel
section .text
global wht_butterfly_i64
global xor_f4_brute_u64

; void wht_butterfly_i64(int64_t *a, size_t n)
; rcx = a, rdx = n (power of 2)
wht_butterfly_i64:
    push rbx
    push rsi
    push rdi
    push r12
    mov r8, 1                   ; len = 1
.stage_loop:
    cmp r8, rdx
    jge .wht_done
    mov r9, r8
    shl r9, 1                   ; step = 2 * len
    xor r10, r10                ; i = 0
.block_loop:
    cmp r10, rdx
    jge .next_stage
    xor r11, r11                ; j = 0
.inner_loop:
    cmp r11, r8
    jge .next_block
    lea rsi, [r10 + r11]        ; idx1 = i + j
    lea rdi, [rsi + r8]         ; idx2 = i + j + len
    mov rax, [rcx + rsi*8]      ; u = a[idx1]
    mov rbx, [rcx + rdi*8]      ; v = a[idx2]
    mov r12, rax
    add r12, rbx                ; u + v
    sub rax, rbx                ; u - v
    mov [rcx + rsi*8], r12
    mov [rcx + rdi*8], rax
    inc r11
    jmp .inner_loop
.next_block:
    add r10, r9
    jmp .block_loop
.next_stage:
    shl r8, 1
    jmp .stage_loop
.wht_done:
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; uint64_t xor_f4_brute_u64(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3)
; rcx = a0, rdx = a1, r8 = a2, r9 = a3
xor_f4_brute_u64:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14
    push r15
    xor rax, rax                ; count = 0
    xor r10, r10                ; w0 = 0
.loop0:
    cmp r10, rcx
    jae .f4_done
    xor r11, r11                ; w1 = 0
.loop1:
    cmp r11, rdx
    jae .next0
    mov r12, r10
    xor r12, r11                ; w01 = w0 ^ w1
    xor r13, r13                ; w2 = 0
.loop2:
    cmp r13, r8
    jae .next1
    mov r14, r12
    xor r14, r13                ; w012 = w0 ^ w1 ^ w2
    cmp r14, r8
    jae .next2                  ; prune entire w3 loop if w0^w1^w2 >= a2!
    mov rsi, r10
    xor rsi, r13                ; w02 = w0 ^ w2
    mov rdi, r11
    xor rdi, r13                ; w12 = w1 ^ w2
    xor r15, r15                ; w3 = 0
.loop3:
    cmp r15, r9
    jae .next2
    mov rbx, r12
    xor rbx, r15                ; w0 ^ w1 ^ w3
    cmp rbx, r9
    jae .next3
    mov rbx, rsi
    xor rbx, r15                ; w0 ^ w2 ^ w3
    cmp rbx, r9
    jae .next3
    mov rbx, rdi
    xor rbx, r15                ; w1 ^ w2 ^ w3
    cmp rbx, r9
    jae .next3
    inc rax
.next3:
    inc r15
    jmp .loop3
.next2:
    inc r13
    jmp .loop2
.next1:
    inc r11
    jmp .loop1
.next0:
    inc r10
    jmp .loop0
.f4_done:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

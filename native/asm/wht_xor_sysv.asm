; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
; Hand-written x86-64 NASM assembly (Linux System V AMD64 ABI):
; 1. wht_butterfly_i64(int64_t *a [rdi], size_t n [rsi])
; 2. xor_f4_brute_u64(uint64_t a0 [rdi], uint64_t a1 [rsi], uint64_t a2 [rdx], uint64_t a3 [rcx])

default rel
section .text
global wht_butterfly_i64
global xor_f4_brute_u64

wht_butterfly_i64:
    push rbx
    push r12
    push r13
    push r14
    mov r8, 1                   ; len = 1
.stage_loop:
    cmp r8, rsi
    jge .wht_done
    mov r9, r8
    shl r9, 1                   ; step = 2 * len
    xor r10, r10                ; i = 0
.block_loop:
    cmp r10, rsi
    jge .next_stage
    xor r11, r11                ; j = 0
.inner_loop:
    cmp r11, r8
    jge .next_block
    lea r12, [r10 + r11]        ; idx1 = i + j
    lea r13, [r12 + r8]         ; idx2 = i + j + len
    mov rax, [rdi + r12*8]      ; u = a[idx1]
    mov rbx, [rdi + r13*8]      ; v = a[idx2]
    mov r14, rax
    add r14, rbx                ; u + v
    sub rax, rbx                ; u - v
    mov [rdi + r12*8], r14
    mov [rdi + r13*8], rax
    inc r11
    jmp .inner_loop
.next_block:
    add r10, r9
    jmp .block_loop
.next_stage:
    shl r8, 1
    jmp .stage_loop
.wht_done:
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; rdi = a0, rsi = a1, rdx = a2, rcx = a3
xor_f4_brute_u64:
    push rbx
    push r12
    push r13
    push r14
    push r15
    xor rax, rax                ; count = 0
    xor r8, r8                  ; w0 = 0
.loop0:
    cmp r8, rdi
    jae .f4_done
    xor r9, r9                  ; w1 = 0
.loop1:
    cmp r9, rsi
    jae .next0
    mov r10, r8
    xor r10, r9                 ; w01 = w0 ^ w1
    xor r11, r11                ; w2 = 0
.loop2:
    cmp r11, rdx
    jae .next1
    mov r12, r10
    xor r12, r11                ; w012 = w0 ^ w1 ^ w2
    cmp r12, rdx
    jae .next2
    mov r13, r8
    xor r13, r11                ; w02 = w0 ^ w2
    mov r14, r9
    xor r14, r11                ; w12 = w1 ^ w2
    xor r15, r15                ; w3 = 0
.loop3:
    cmp r15, rcx
    jae .next2
    mov rbx, r10
    xor rbx, r15                ; w0 ^ w1 ^ w3
    cmp rbx, rcx
    jae .next3
    mov rbx, r13
    xor rbx, r15                ; w0 ^ w2 ^ w3
    cmp rbx, rcx
    jae .next3
    mov rbx, r14
    xor rbx, r15                ; w1 ^ w2 ^ w3
    cmp rbx, rcx
    jae .next3
    inc rax
.next3:
    inc r15
    jmp .loop3
.next2:
    inc r11
    jmp .loop2
.next1:
    inc r9
    jmp .loop1
.next0:
    inc r8
    jmp .loop0
.f4_done:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

section .note.GNU-stack noalloc noexec nowrite progbits

# The system layer of the Tiger runtime on SPIM, as `sysspim.s` is for the
# C runtime: the program's `main`, SPIM's system calls for
# `src/sys/spim.rs`, and the functions of a C library that compiled code
# calls.  It goes, as it is, into the one file that SPIM loads, with the
# compiled program and the runtime.
#
# SPIM runs with -delayed_branches, as the code that LLVM compiles needs,
# so each branch and jump here fills its delay slot.  The functions follow
# the o32 calling convention, and use only $v0, $t0, $t1 and the argument
# registers ($sp too in main).

	.text

# The program's main, which SPIM's start-up code calls (`jal main`).  That
# code leaves $sp after the words of argc, argv and the environment, which
# makes it 8-byte aligned or not, by the number of environment variables;
# the o32 convention, which LLVM's code takes for granted, needs 8.  So
# main aligns $sp down to 8 bytes, makes the argument area of 16 bytes that
# the convention gives a callee, and calls the runtime's entry, which runs
# the compiled program and does not return.
	.globl	main
main:
	srl	$sp, $sp, 3
	sll	$sp, $sp, 3
	addiu	$sp, $sp, -16
	jal	tiger_lib_start
	nop

# int spim_write(unsigned fd, const char *buf, unsigned n): syscall 15,
# the bytes written.
	.globl	spim_write
spim_write:
	li	$v0, 15
	syscall
	jr	$ra
	nop

# int spim_read(unsigned fd, char *buf, unsigned n): syscall 14, the bytes
# read, 0 at the end of the input.
	.globl	spim_read
spim_read:
	li	$v0, 14
	syscall
	jr	$ra
	nop

# void *spim_sbrk(unsigned n): syscall 9.  SPIM ends the program itself if
# its data segment cannot grow (see -ldata).
	.globl	spim_sbrk
spim_sbrk:
	li	$v0, 9
	syscall
	jr	$ra
	nop

# void spim_exit2(int code): syscall 17; it does not return.
	.globl	spim_exit2
spim_exit2:
	li	$v0, 17
	syscall

# void *memcpy(void *d, const void *s, size_t n)
	.globl	memcpy
memcpy:
	move	$v0, $a0
	beq	$a2, $zero, memcpy_done
	nop
memcpy_loop:
	lbu	$t0, 0($a1)
	addiu	$a1, $a1, 1
	sb	$t0, 0($a0)
	addiu	$a2, $a2, -1
	bne	$a2, $zero, memcpy_loop
	addiu	$a0, $a0, 1
memcpy_done:
	jr	$ra
	nop

# void *memmove(void *d, const void *s, size_t n): forwards unless d is
# after s, backwards then.
	.globl	memmove
memmove:
	sltu	$t1, $a1, $a0
	beq	$t1, $zero, memcpy
	nop
	move	$v0, $a0
	addu	$a0, $a0, $a2
	beq	$a2, $zero, memmove_done
	addu	$a1, $a1, $a2
memmove_loop:
	addiu	$a1, $a1, -1
	lbu	$t0, 0($a1)
	addiu	$a0, $a0, -1
	addiu	$a2, $a2, -1
	bne	$a2, $zero, memmove_loop
	sb	$t0, 0($a0)
memmove_done:
	jr	$ra
	nop

# void *memset(void *d, int c, size_t n)
	.globl	memset
memset:
	move	$v0, $a0
	beq	$a2, $zero, memset_done
	nop
memset_loop:
	sb	$a1, 0($a0)
	addiu	$a2, $a2, -1
	bne	$a2, $zero, memset_loop
	addiu	$a0, $a0, 1
memset_done:
	jr	$ra
	nop

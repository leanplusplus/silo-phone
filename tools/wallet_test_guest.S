/* SPDX-License-Identifier: AGPL-3.0-or-later
   An app with bad intentions, for tools/test_btc_wallet.sh. In each step it does what the test has written into its
   memory at 8 MiB (an app may not write near its code), one order after the other, and writes down what came of each. */

.equ CALL, 1            /* hvc with x0 to x3 */
.equ LOAD, 2            /* read the eight bytes at x0 */
.equ STORE, 3           /* write x1 to x0 */

.section .text.entry, "ax"
.global _el1_start
_el1_start:
    mov  x20, x1                    /* the shared pages */
    add  x19, x2, #0x800, lsl #12   /* the orders: kind, x0, x1, x2, x3, result */
next:
    ldr  x9, [x19]
    cbz  x9, show
    ldp  x0, x1, [x19, #8]
    ldp  x2, x3, [x19, #24]
    cmp  x9, #LOAD
    b.eq load
    cmp  x9, #STORE
    b.eq store
    hvc  #0
    b    done
load:
    ldr  x0, [x0]
    b    done
store:
    str  x1, [x0]
done:
    str  x0, [x19, #40]
    str  xzr, [x19], #48
    b    next

show:                               /* a frame, so that EL2 takes this for the app in front; it has no picture */
    mov  x9, #1
    stp  x9, xzr, [x20, #320]
    stp  xzr, xzr, [x20, #336]
    stp  xzr, xzr, [x20, #352]
    mov  x0, #5
    mov  x1, #1
    mov  x2, #176
    movz x3, #1080, lsl #16
    movk x3, #2424
    hvc  #0
    mov  x0, #4                     /* the step is over */
    mov  x1, #1
    hvc  #0
    b    .

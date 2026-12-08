# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bala’s 2-adic valuation conjecture for OEIS A363412

## Original statement

    For every nonnegative integer $n$, define the integer coordinates $u(n)$ and $b(n)$ by
    $$\prod_{k=0}^n (1+k\sqrt{-3})=u(n)+b(n)\sqrt{-3},\qquad u(n),b(n)\in\mathbb Z.$$
    The OEIS entry denotes $b(n)$ by $a(n)$. Is $b(n)$ eventually nonzero, with
    $$\lim_{n\to\infty}\frac{v_2(b(n))}{n}=\frac12,$$
    as asserted by the asymptotic equivalence $v_2(b(n))\sim n/2$ in part (i) of Bala’s analogue of Moll’s Conjecture 5.5?

## Source or original work

    Peter Bala, OEIS A363412, revision #19 (March 27, 2025). The conjecture appeared in Bala’s revision #2 (June 1, 2023).

## Definitions and assumptions

    The sequence begins at $n=0$, with $b(0)=0$. For a nonzero integer $m$, $v_2(m)$ is the exponent of $2$ in $|m|$. The limit is taken along the natural indices tending to infinity.

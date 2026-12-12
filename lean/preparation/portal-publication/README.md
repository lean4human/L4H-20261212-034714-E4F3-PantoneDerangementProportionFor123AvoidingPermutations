# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pantone’s conjecture on the limiting derangement proportion for 123-avoiding permutations

## Original statement

    For each positive integer $n$, let $A_n$ be the number of permutations of $[n]=\{1,\ldots,n\}$ that avoid the classical pattern $123$. Let $D_n$ count those permutations that are derangements. Pantone conjectures that
    
    $$\lim_{n\to\infty}\frac{D_n}{A_n}=\frac{9}{16}.$$

## Source or original work

    Vincent Vatter, An Assortment of Problems in Permutation Patterns: Unimodality, Equivalence, Derangements, and Sorting, arXiv version two (2026). Section Four, page sixteen, Conjecture Four dot One. Vatter attributes the conjecture to Jay Pantone through personal communication.

## Definitions and assumptions

    A permutation $\pi$ avoids $123$ if there are no indices $i<j<k$ in $[n]$ with $\pi(i)<\pi(j)<\pi(k)$. It is a derangement if $\pi(i)\ne i$ for every $i\in[n]$. The decreasing permutation avoids $123$ at each length, so $A_n>0$.

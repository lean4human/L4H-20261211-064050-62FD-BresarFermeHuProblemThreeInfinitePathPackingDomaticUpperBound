# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An upper bound for the packing domatic chromatic number of the two-way infinite path

## Original statement

    Is it true that $\chi_{\rho,k}(P_\infty)\le k-1$ for every integer $k\ge 4$?

## Source or original work

    Boštjan Brešar, Jasmina Ferme and Wenjie Hu. Partitioning an S-packing coloring into broadcast dominating sets. First arXiv version, October 2026. Section Five, Problem Three, page twenty-one.

## Definitions and assumptions

    Let $P_\infty$ be the two-way infinite path with vertex set $\mathbb{Z}$ and distance $d(u,v)=|u-v|$. For positive integers $k$ and $t$, a packing $k$-domatic coloring with colors in $\{1,\ldots,t\}$ consists of a coloring $f:\mathbb{Z}\to\{1,\ldots,t\}$ and a partition $A_1,\ldots,A_k$ of $\mathbb{Z}$ with the following properties.
    
    - For every pair of distinct vertices $u,v$ with $f(u)=f(v)=j$, the distance satisfies $d(u,v)>j$.
    - For every vertex $v\in\mathbb{Z}$ and every $i\in\{1,\ldots,k\}$, there is a vertex $w\in A_i$ with $d(v,w)\le f(w)$.
    
    The packing $k$-domatic chromatic number $\chi_{\rho,k}(P_\infty)$ is the least positive integer $t$ admitting such a coloring and partition. Its value is $\infty$ if no such $t$ exists.

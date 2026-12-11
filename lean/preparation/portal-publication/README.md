# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nikolov–Savov conjecture on the largest restricted renewal minorant

## Original statement

    For every integer $k\ge 3$, is $Q_k$ the largest element of $\widehat{\mathcal A}_k$ in the pointwise order on $A_k$? The conjecture asserts both $Q_k\in\widehat{\mathcal A}_k$ and
    $$
    P(p)\le Q_k(p)\qquad\text{for every }P\in\widehat{\mathcal A}_k\text{ and every }p\in A_k.
    $$

## Source or original work

    Nikolai Nikolov and Mladen Savov, Properties and conjectures regarding discrete renewal sequences, second clause of Conjecture Three dot Seven, on page five.

## Definitions and assumptions

    Write
    $$
    A_k=\left\{p=(p_1,\ldots,p_{k-1})\in\mathbb R^{k-1}:\ p_i\ge0\ (1\le i\le k-1),\ \sum_{i=1}^{k-1}p_i\le1\right\}.
    $$
    For $p\in A_k$, set $p_k=1-\sum_{i=1}^{k-1}p_i$. The renewal masses are given by
    $$
    u_0(p)=1,\qquad u_n(p)=\sum_{\ell=1}^{\min(n,k)}p_\ell u_{n-\ell}(p)\quad(n\ge1).
    $$
    The polynomial and the unrestricted class of lower bounds are
    $$
    Q_k(p)=\prod_{j=1}^{k-1}\left(\sum_{\ell=1}^{j}p_\ell\right),\qquad
    \mathcal A_k=\left\{P\in\mathbb R[p_1,\ldots,p_{k-1}]:\ \deg P\le k-1,\ P(p)\le u_n(p)\ \text{for every }p\in A_k\text{ and }n\ge1\right\}.
    $$
    Here $\deg$ denotes total degree. In cumulative coordinates $s_i=\sum_{\ell=1}^{i}p_\ell$, with $s_0=0$, define
    $$
    \widehat P(s_1,\ldots,s_{k-1})=P(s_1-s_0,\ldots,s_{k-1}-s_{k-2}),\qquad
    \widehat P_j(s_1,\ldots,s_j)=\widehat P(s_1,\ldots,s_j,\underbrace{1,\ldots,1}_{k-1-j}).
    $$
    The restricted class is
    $$
    \widehat{\mathcal A}_k=\left\{P\in\mathcal A_k:\ \deg\widehat P_j\le j\ \text{for every integer }1\le j\le k-1\right\}.
    $$

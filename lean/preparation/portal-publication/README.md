# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Attainable spectral angles with prescribed common-anchor edge signs

## Original statement

    Let $\sigma_j$ be the product of the prescribed edge signs around the cycle closed by $\ell_j\to1$, and let $\sigma_N$ be the product around the spanning cycle. Write
    $$
    q_j=N-\ell_j,\quad
    s=\sin(N\theta),\quad c=\sigma_N\cos(N\theta),\quad
    b_j=\sigma_j\sin(q_j\theta),\quad a_j=\sigma_N\sigma_j\cos(q_j\theta).
    $$
    
    For every allowed graph and sign assignment, every $0<\theta<\pi$, and every $r>0$, prove that some matrix $A$ in the family has $r e^{\mathrm{i}\theta}$ as an eigenvalue if and only if both of the following tests pass.
    
    1. If $s\ne0$, some $j$ has $b_j s>0$. If $s=0$, either every $b_j$ is zero or some $j,k$ satisfy $b_j>0>b_k$.
    2. At least one of these alternatives holds.
       - $s=0$ and $c>0$.
       - Some $j$ satisfies $b_j s>0$ and $b_j(c b_j-a_j s)>0$.
       - Some $j$ satisfies $b_j=0$ and $a_j<0$.
       - Some $j,k$ satisfy $b_j>0>b_k$ and $-a_j b_k+a_k b_j<0$.
    
    Also prove that realizability is constant on each open component of $(0,\pi)\setminus\mathcal G_N$, where
    $$
    \mathcal G_N=\{k\pi/d : d,k\in\mathbb Z,\ 1\le d\le N,\ 0\le k\le d\}.
    $$
    In particular, the answer agrees for any two angles in the same component and any independently chosen positive radii. At interior grid points apply the pointwise test above.

## Source or original work

    Michel, O’Donncha and Basu, Spectral-Angle Realizability in Topology-Constrained Matrix Families, arXiv:2612.12926v1, §6, p. 34, final paragraph on restrictions, specialized to the common-anchor graph of §4.2.

## Definitions and assumptions

    Let $N\ge2$ be an integer. The graph consists of $1\to2\to\cdots\to N\to1$ and the distinct added arcs $\ell_j\to1$, indexed by $1\le j\le m$ with $1\le\ell_j<N$. The set of added arcs may be empty. The return $\ell_j=1$ is a loop at the anchor.
    
    Assign each arc $u\to v$ a sign in $\{-1,1\}$ and identify its weight with $A_{vu}$. On each arc the entry has the assigned sign and may have any strictly positive magnitude. Every other entry is zero. The signs are held fixed. The matrix may depend on the angle and radius. Eigenvalues are taken over $\mathbb C$, and angles are in radians.

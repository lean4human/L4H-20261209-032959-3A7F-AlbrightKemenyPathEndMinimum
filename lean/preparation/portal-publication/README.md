# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the path-end nonedge minimize the edge derivative of Kemeny’s constant? (Albright et al., Conjecture 3.5)

## Original statement

    For a finite connected simple undirected graph $G$ and distinct vertices $a,b$, give the unordered pair $\{a,b\}$ an additional weight $t$. Thus $A(t)=A_G+t(E_{ab}+E_{ba})$, where $A_G$ is the adjacency matrix and $E_{ij}$ is the matrix unit. Write $D(t)$ for the diagonal matrix of row sums of $A(t)$ and set $L(t)=I-D(t)^{-1/2}A(t)D(t)^{-1/2}$. Define $K(t)$ as the sum of the reciprocals of the nonzero eigenvalues of $L(t)$, with multiplicity, and write $\partial_{ab}K(G)$ for its derivative at $t=0$.
    
    Let $P_n$ be the path with vertices $0,\ldots,n-1$ in order. Is it true that for every integer $n\ge 3$, the derivative $\partial_{0,n-1}K(P_n)$ exists and attains the minimum over all finite connected simple graphs $G$ of order $n$ and all distinct vertex pairs $\{a,b\}$? Equivalently, is
    $$
    \partial_{0,n-1}K(P_n)\le \partial_{ab}K(G)
    $$
    for every such $G$ and pair with a derivative at zero?

## Source or original work

    Connor Albright, Kimberly P. Hadaway, Ari Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix. On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny’s Constant. arXiv:2211.01495v2 (2023). DOI 10.48550/arXiv.2211.01495. §3.2, Conjecture 3.5, first sentence, p. 19. See §1 and §2, pp. 2–4, for the definitions and §3, p. 15, for the derivative of Kemeny’s constant.

## Definitions and assumptions

    The initial graph is unweighted, with weight one on edges and zero on nonedges. Both edges and nonedges are allowed as comparison pairs. At order $n\ge 3$ the path endpoints form a nonedge. The derivative is at zero in the real parameter of the given spectral formula, with the weighted degrees recomputed for each $t$.

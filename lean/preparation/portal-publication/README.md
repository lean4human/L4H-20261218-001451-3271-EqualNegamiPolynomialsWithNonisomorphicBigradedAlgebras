# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equal Negami polynomials and nonisomorphic rank and edge bigraded algebras

## Original statement

    Mizukai poses the unnumbered Open comparison problem in §10, p. 7.
    
    > Find two loopless graphs with equal Negami polynomials whose algebras $N(G)$ are nonisomorphic as rank/edge-bigraded algebras, or prove an appropriate determination theorem.
    
    For an arbitrary field $F$, do there exist finite loopless graphs $G$ and $H$ such that $f(G;t,x,y)=f(H;t,x,y)$ and $N_F(G)$ and $N_F(H)$ are nonisomorphic as $F$-algebras preserving both rank degree and edge degree? For a fixed $F$, the other alternative is that equality of Negami polynomials always forces such an isomorphism. The paper asks for an isomorphism invariant beyond the bigraded Hilbert polynomial and socle dimensions, which the Negami polynomial already determines.

## Source or original work

    Iwao Mizukai, The Negami Polynomial and Broken-Circuit Stanley–Reisner Rings, arXiv version 2 (2026), §10, printed p. 7, unnumbered Open comparison problem.

## Definitions and assumptions

    Graphs are finite and loopless. Parallel edges and disconnected graphs are allowed. For $A\subseteq E(G)$, let $k_G(A)$ count components of the spanning subgraph $(V(G),A)$, including isolated vertices, and let $\rho_G(A)=|V(G)|-k_G(A)$. Equation (1) defines the Negami polynomial with integer coefficients by
    
    $$f(G;t,x,y)=\sum_{A\subseteq E(G)}t^{k_G(A)}x^{|A|}y^{|E(G)|-|A|}.$$
    
    Over the field $F$, let $B_G=F[z_e:e\in E(G)]/(z_e^2:e\in E(G))$ and $z_A=\prod_{e\in A}z_e$. In Definition 9.1, the filtration space $F_pB_G$ is the span of the $z_A$ with $\rho_G(A)\le p$, with $F_{-1}B_G=0$. Write $N_F(G)$ for the associated graded algebra. By Lemma 9.2, its subset basis $u_A$ has bidegree $(\rho_G(A),|A|)$ and unit $u_\varnothing$. The product $u_Au_B$ is $u_{A\cup B}$ when the subsets are disjoint and rank adds on their union, and zero otherwise. Isomorphisms are allowed to mix basis elements within a bidegree.

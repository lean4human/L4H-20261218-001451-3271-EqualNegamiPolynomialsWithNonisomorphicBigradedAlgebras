# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equal Negami polynomials and nonisomorphic rank and edge bigraded algebras

## Original statement

    Mizukai poses the unnumbered Open comparison problem in §10, p. 7.
    
    > Find two loopless graphs with equal Negami polynomials whose algebras $N(G)$ are nonisomorphic as rank/edge-bigraded algebras, or prove an appropriate determination theorem.
    
    Do there exist a coefficient field $F$ and two finite loopless graphs $G$ and $H$ such that $f(G;t,x,y)=f(H;t,x,y)$ and $N_F(G)$ and $N_F(H)$ are nonisomorphic as $F$-algebras preserving both rank degree and edge degree? The complementary determination statement says that, over every field $F$, equality of Negami polynomials forces such an isomorphism for every pair of finite loopless graphs. The paper asks for an isomorphism invariant beyond the bigraded Hilbert polynomial and socle dimensions, which the Negami polynomial already determines.

## Source or original work

    Iwao Mizukai, The Negami Polynomial and Broken-Circuit Stanley–Reisner Rings, arXiv version 2 (2026), §10, printed p. 7, unnumbered Open comparison problem.

## Definitions and assumptions

    Graphs are finite and loopless. Parallel edges and disconnected graphs are allowed. For $A\subseteq E(G)$, let $k_G(A)$ count components of the spanning subgraph $(V(G),A)$, including isolated vertices, and let $\rho_G(A)=|V(G)|-k_G(A)$. Equation (1) defines the Negami polynomial with integer coefficients by
    
    $$f(G;t,x,y)=\sum_{A\subseteq E(G)}t^{k_G(A)}x^{|A|}y^{|E(G)|-|A|}.$$
    
    Over the field $F$, let $B_G=F[z_e:e\in E(G)]/(z_e^2:e\in E(G))$ and $z_A=\prod_{e\in A}z_e$. In Definition 9.1, the filtration space $F_pB_G$ is the span of the $z_A$ with $\rho_G(A)\le p$, with $F_{-1}B_G=0$. Write $N_F(G)$ for the associated graded algebra. By Lemma 9.2, its subset basis $u_A$ has bidegree $(\rho_G(A),|A|)$ and unit $u_\varnothing$. The product $u_Au_B$ is $u_{A\cup B}$ when the subsets are disjoint and rank adds on their union, and zero otherwise. Isomorphisms are allowed to mix basis elements within a bidegree.

## Source attribution

Authors: Iwao Mizukai

Location: arXiv:2609.05936v2, §10, printed p. 7, the unnumbered Open comparison problem after Proposition 10.1. Equation (1), Definition 9.1 and Lemma 9.2 specify its objects.

Iwao Mizukai posed the question. Trureturing’s pinned formalization gives a fixed pair of seven-vertex simple graphs over every field. It distinguishes the algebras by the dimension of the span of kernels of multiplication by nonzero elements of rank two and edge degree three, restricted to rank one and edge degree one. The dimensions are eleven and twelve.
原题由 Iwao Mizukai 提出。Trureturing 的固定版本形式化用同一对七顶点简单图对任意域给出反例。在秩一、边数一次的分量上，取各个秩二、边数三次非零元素所诱导的乘法映射的核，再比较这些核所张成空间的维数。两图给出的维数分别为十一和十二。

Previous manuscript commit: `d3cdebf4789f8fde2caea0f9c93edad96031268b`

## 中文题面

Iwao Mizukai 在第 10 节第 7 页提出了这道未编号的比较问题。

> 找出两个无自环图，它们的 Negami 多项式相同，但其代数 $N(G)$ 作为秩与边数双分次代数不同构，或者证明适当的判定定理。

是否存在一个系数域 $F$ 和两个有限无自环图 $G$、$H$，使得 $f(G;t,x,y)=f(H;t,x,y)$，而 $N_F(G)$ 与 $N_F(H)$ 作为保持秩分次和边数分次的 $F$-代数不同构？对应的判定命题是，对每个域 $F$ 和任意两个有限无自环图，Negami 多项式相等总能推出这种同构。原文要求用双分次 Hilbert 多项式和基座（socle）的双分次维数以外的同构不变量区分这两个代数，因为这两项数据已由 Negami 多项式确定。

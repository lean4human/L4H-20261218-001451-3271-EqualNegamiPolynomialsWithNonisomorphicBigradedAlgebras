import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Span.Basic

open scoped BigOperators

universe u

/-- Edges have their own labels, so several edges may have the same endpoints. -/
structure MizukaiLooplessGraph where
  vertexCount : ℕ
  Edge : Type
  [edgeFintype : Fintype Edge]
  ends : Edge → Sym2 (Fin vertexCount)
  loopless : ∀ e, ¬ (ends e).IsDiag

/-- Components of the chosen spanning state. Repeated edges give the same connectivity relation,
and the vertex type keeps all isolated vertices. -/
noncomputable def mizukaiComponentCount (G : MizukaiLooplessGraph) (S : Finset G.Edge) : ℕ :=
  Nat.card (SimpleGraph.fromEdgeSet (G.ends '' (↑S : Set G.Edge))).ConnectedComponent

noncomputable def mizukaiRank (G : MizukaiLooplessGraph) (S : Finset G.Edge) : ℕ :=
  G.vertexCount - mizukaiComponentCount G S

/-- Equation (1), with the variables t, x, y at indices 0, 1, 2. -/
noncomputable def mizukaiNegami (G : MizukaiLooplessGraph) : MvPolynomial (Fin 3) ℤ := by
  classical
  letI := G.edgeFintype
  exact ∑ S : Finset G.Edge,
    MvPolynomial.X 0 ^ mizukaiComponentCount G S *
      MvPolynomial.X 1 ^ S.card * MvPolynomial.X 2 ^ (Nat.card G.Edge - S.card)

/-- A presentation of Definition 9.1 by Lemma 9.2. The basis is indexed by all subsets,
and its unit, products and homogeneous subspaces are prescribed. Sending these basis
vectors to the paper's monomial classes gives a bigraded algebra isomorphism. -/
structure MizukaiNegamiPresentation (K : Type u) [Field K] (G : MizukaiLooplessGraph) where
  Carrier : Type u
  [ring : CommRing Carrier]
  [algebra : Algebra K Carrier]
  subsetBasis : Module.Basis (Finset G.Edge) K Carrier
  piece : ℕ × ℕ → Submodule K Carrier
  unit_eq : subsetBasis ∅ = 1
  product_eq : ∀ S T : Finset G.Edge,
    subsetBasis S * subsetBasis T = (by
      classical
      exact if Disjoint S T ∧ mizukaiRank G (S ∪ T) = mizukaiRank G S + mizukaiRank G T
        then subsetBasis (S ∪ T) else 0)
  piece_eq : ∀ d : ℕ × ℕ,
    piece d = Submodule.span K (Set.range
      fun S : {S : Finset G.Edge // mizukaiRank G S = d.1 ∧ S.card = d.2} => subsetBasis S.1)

/-- An algebra equivalence may mix subset-basis elements in each homogeneous subspace. -/
def mizukaiHasBigradedEquiv {K : Type u} [Field K] {G H : MizukaiLooplessGraph}
    (P : MizukaiNegamiPresentation K G) (Q : MizukaiNegamiPresentation K H) : Prop :=
  letI := P.ring
  letI := Q.ring
  letI := P.algebra
  letI := Q.algebra
  ∃ e : P.Carrier ≃ₐ[K] Q.Carrier,
    ∀ d, (P.piece d).map e.toLinearEquiv.toLinearMap = Q.piece d

/-- The counterexample alternative in the unnumbered Open comparison problem, §10, p. 7. -/
def wishpool_target_prop : Prop :=
  ∃ (K : Type u) (fieldK : Field K),
    letI := fieldK
    ∃ (G H : MizukaiLooplessGraph) (P : MizukaiNegamiPresentation K G)
        (Q : MizukaiNegamiPresentation K H),
      mizukaiNegami G = mizukaiNegami H ∧ ¬ mizukaiHasBigradedEquiv P Q

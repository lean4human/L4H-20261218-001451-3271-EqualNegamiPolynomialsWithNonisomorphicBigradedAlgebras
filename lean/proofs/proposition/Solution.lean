-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.Polynomials.Mizukai.OpenComparison
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift

open MizukaiCompose MizukaiRankFiltration

universe u

private abbrev Mizukai3271.fullGraph (extra : Endpoints) : SimpleGraph Vertex :=
  MizukaiNegami.state (sym extra) Finset.univ

private noncomputable def Mizukai3271.graph (X : SimpleGraph Vertex) :
    MizukaiLooplessGraph := by
  classical
  exact {
    vertexCount := 7
    Edge := X.edgeSet
    edgeFintype := inferInstance
    ends := Subtype.val
    loopless := fun i => X.not_isDiag_of_mem_edgeSet i.property
  }

private theorem Mizukai3271.negami (X : SimpleGraph Vertex) :
    mizukaiNegami (Mizukai3271.graph X) = MizukaiNegami.graphNegami X := by
  rfl

private noncomputable def Mizukai3271.edgeRank {extra : Endpoints}
    (S : Finset (Mizukai3271.fullGraph extra).edgeSet) : ℕ :=
  mizukaiRank (Mizukai3271.graph (Mizukai3271.fullGraph extra)) S

private theorem Mizukai3271.rank_map {extra : Endpoints}
    (e : Label ≃ (Mizukai3271.fullGraph extra).edgeSet)
    (he : ∀ i, (e i).val = MizukaiNegami.edges (sym extra) i) (S : Finset Label) :
    Mizukai3271.edgeRank (extra := extra) (e.finsetCongr S) = graphRank extra S := by
  have hstate :
      Subtype.val '' (↑(e.finsetCongr S) : Set (Mizukai3271.fullGraph extra).edgeSet) =
        MizukaiNegami.edges (sym extra) '' (↑S : Set Label) := by
    apply Set.ext
    intro a
    change (∃ b ∈ e.finsetCongr S, b.val = a) ↔
      (∃ i ∈ S, MizukaiNegami.edges (sym extra) i = a)
    simp only [Equiv.finsetCongr_apply, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
      exact ⟨i, hi, (he i).symm.trans ha⟩
    · rintro ⟨i, hi, ha⟩
      exact ⟨e i, ⟨i, hi, rfl⟩, (he i).trans ha⟩
  change 7 - Nat.card (SimpleGraph.fromEdgeSet
    (Subtype.val '' (↑(e.finsetCongr S) : Set (Mizukai3271.fullGraph extra).edgeSet))).ConnectedComponent = _
  rw [hstate] <;> rfl

private noncomputable def Mizukai3271.labelBasis (K : Type u) [Field K] (extra : Endpoints) :
    Module.Basis (Finset Label) K (NegamiAlgebra K extra) :=
  Finsupp.basisSingleOne

private noncomputable def Mizukai3271.edgeBasis (K : Type u) [Field K] {extra : Endpoints}
    (e : Label ≃ (Mizukai3271.fullGraph extra).edgeSet) :
    Module.Basis (Finset (Mizukai3271.fullGraph extra).edgeSet) K (NegamiAlgebra K extra) :=
  (Mizukai3271.labelBasis K extra).reindex e.finsetCongr

private theorem Mizukai3271.edgeBasis_empty (K : Type u) [Field K] {extra : Endpoints}
    (e : Label ≃ (Mizukai3271.fullGraph extra).edgeSet) :
    Mizukai3271.edgeBasis K e ∅ = 1 := by
  change (Mizukai3271.labelBasis K extra).reindex e.finsetCongr ∅ =
    Mizukai3271.labelBasis K extra ∅
  rw [Module.Basis.reindex_apply, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply,
    Finset.map_empty]

/-- Compute the pinned ring multiplication on the label basis. -/
private theorem Mizukai3271.labelBasis_mul (K : Type u) [Field K] (extra : Endpoints)
    (S T : Finset Label) :
    Mizukai3271.labelBasis K extra S * Mizukai3271.labelBasis K extra T = (by
      classical
      exact if Disjoint S T ∧ graphRank extra (S ∪ T) = graphRank extra S + graphRank extra T
        then Mizukai3271.labelBasis K extra (S ∪ T) else 0) := by
  classical
  let b := Mizukai3271.labelBasis K extra
  let product : Finset Label → Finset Label → NegamiAlgebra K extra := fun U V =>
    if Disjoint U V ∧ graphRank extra (U ∪ V) = graphRank extra U + graphRank extra V
      then b (U ∪ V) else 0
  change (b.constr K (fun U => b.constr K (product U))) (b S) (b T) = product S T
  simp only [Module.Basis.constr_basis]

/-- Use the product expression with an abstract edge type, as in the target. -/
private noncomputable def Mizukai3271.subsetProduct {E : Type} {A : Type u} [Zero A]
    (rank : Finset E → ℕ) (basis : Finset E → A) (S T : Finset E) : A := by
  classical
  exact if Disjoint S T ∧ rank (S ∪ T) = rank S + rank T then basis (S ∪ T) else 0

private theorem Mizukai3271.edgeBasis_mul (K : Type u) [Field K] {extra : Endpoints}
    (e : Label ≃ (Mizukai3271.fullGraph extra).edgeSet)
    (he : ∀ i, (e i).val = MizukaiNegami.edges (sym extra) i)
    (S T : Finset (Mizukai3271.fullGraph extra).edgeSet) :
    Mizukai3271.edgeBasis K e S * Mizukai3271.edgeBasis K e T =
      Mizukai3271.subsetProduct (Mizukai3271.edgeRank (extra := extra))
        (Mizukai3271.edgeBasis K e) S T := by
  classical
  letI : DecidableEq (Mizukai3271.fullGraph extra).edgeSet := fun a b =>
    Classical.propDecidable (a = b)
  obtain ⟨S, rfl⟩ := e.finsetCongr.surjective S
  obtain ⟨T, rfl⟩ := e.finsetCongr.surjective T
  let rank := Mizukai3271.edgeRank (extra := extra)
  have hu : e.finsetCongr (S ∪ T) = e.finsetCongr S ∪ e.finsetCongr T := Finset.map_union S T
  have hd : Disjoint (e.finsetCongr S) (e.finsetCongr T) ↔ Disjoint S T :=
    Finset.disjoint_map e.toEmbedding
  have htest : (Disjoint (e.finsetCongr S) (e.finsetCongr T) ∧
      rank (e.finsetCongr S ∪ e.finsetCongr T) = rank (e.finsetCongr S) + rank (e.finsetCongr T)) ↔
      (Disjoint S T ∧ graphRank extra (S ∪ T) = graphRank extra S + graphRank extra T) := by
    dsimp only [rank]
    rw [hd, ← hu, Mizukai3271.rank_map e he (S ∪ T), Mizukai3271.rank_map e he S,
      Mizukai3271.rank_map e he T]
  unfold Mizukai3271.subsetProduct
  by_cases h : Disjoint S T ∧ graphRank extra (S ∪ T) = graphRank extra S + graphRank extra T
  · rw [ite_eq_left (htest.mpr h)]
    simpa only [← hu, Mizukai3271.edgeBasis, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply, ite_eq_left h] using Mizukai3271.labelBasis_mul K extra S T
  · rw [ite_eq_right (fun ht => h (htest.mp ht))]
    simpa only [Mizukai3271.edgeBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      ite_eq_right h] using Mizukai3271.labelBasis_mul K extra S T

private theorem Mizukai3271.monomial_coordinates (K : Type u) [Field K] {extra : Endpoints}
    (e : Label ≃ (Mizukai3271.fullGraph extra).edgeSet)
    (S : Finset (Mizukai3271.fullGraph extra).edgeSet) : (by
      classical
      exact (Mizukai3271.edgeBasis K e).equivFun.symm
        (squareZeroCoordinates K (quotientMonomial K S)) = Mizukai3271.edgeBasis K e S) := by
  classical
  apply (Mizukai3271.edgeBasis K e).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext T
  rw [squareZeroCoordinates_monomial, Module.Basis.equivFun_apply, Module.Basis.repr_self_apply]

private theorem Mizukai3271.paperPiece_eq (K : Type u) [Field K] {extra : Endpoints}
    (e : Label ≃ (Mizukai3271.fullGraph extra).edgeSet) (d : ℕ × ℕ) :
    paperPiece K (extra := extra) e d = Submodule.span K (Set.range
      fun S : {S : Finset (Mizukai3271.fullGraph extra).edgeSet //
          mizukaiRank (Mizukai3271.graph (Mizukai3271.fullGraph extra)) S = d.1 ∧
            S.card = d.2} => Mizukai3271.edgeBasis K e S.val) := by
  classical
  let X := Mizukai3271.graph (Mizukai3271.fullGraph extra)
  change Submodule.span K (Set.range
    fun S : {S : Finset (Mizukai3271.fullGraph extra).edgeSet //
        Nat.card Vertex - mizukaiComponentCount X S = d.1 ∧ S.card = d.2} =>
      (Mizukai3271.edgeBasis K e).equivFun.symm
        (squareZeroCoordinates K (quotientMonomial K S.val))) =
    Submodule.span K (Set.range
      fun S : {S : Finset (Mizukai3271.fullGraph extra).edgeSet //
          7 - mizukaiComponentCount X S = d.1 ∧ S.card = d.2} =>
        Mizukai3271.edgeBasis K e S.val)
  have hc : Nat.card Vertex = 7 := by
    change Nat.card (Fin 7) = 7
    simp [Nat.card_eq_fintype_card]
  rw [hc]
  apply congrArg (Submodule.span K)
  apply congrArg Set.range
  funext S
  exact Mizukai3271.monomial_coordinates K e S.val

private noncomputable def Mizukai3271.presentation (K : Type u) [Field K] {extra : Endpoints}
    (e : Label ≃ (Mizukai3271.fullGraph extra).edgeSet)
    (he : ∀ i, (e i).val = MizukaiNegami.edges (sym extra) i) :
    MizukaiNegamiPresentation K (Mizukai3271.graph (Mizukai3271.fullGraph extra)) where
  Carrier := NegamiAlgebra K extra
  ring := inferInstance
  algebra := inferInstance
  subsetBasis := Mizukai3271.edgeBasis K e
  piece := paperPiece K (extra := extra) e
  unit_eq := Mizukai3271.edgeBasis_empty K e
  product_eq := Mizukai3271.edgeBasis_mul K e he
  piece_eq := Mizukai3271.paperPiece_eq K e

theorem wishpool_solution : wishpool_target_prop.{u} := by
  let K : Type u := ULift.{u} ℚ
  letI fieldK : Field K := inferInstanceAs (Field (ULift.{u} ℚ))
  have hg (i : Label) : (gLabels i).val = MizukaiNegami.edges (sym gExtra) i :=
    (show (gLabels i).val = sym (endpoints gExtra i) from rfl).trans (endpoints_eq gExtra i)
  have hh (i : Label) : (hLabels i).val = MizukaiNegami.edges (sym hExtra) i :=
    (show (hLabels i).val = sym (endpoints hExtra i) from rfl).trans (endpoints_eq hExtra i)
  let P := Mizukai3271.presentation K (extra := gExtra) gLabels hg
  let Q := Mizukai3271.presentation K (extra := hExtra) hLabels hh
  obtain ⟨hpoly, hne⟩ := @MizukaiCompose.mizukai_open_comparison.{u} K fieldK
  refine ⟨K, fieldK, _, _, P, Q, ?_, ?_⟩
  · rw [Mizukai3271.negami, Mizukai3271.negami]
    exact hpoly
  · exact hne

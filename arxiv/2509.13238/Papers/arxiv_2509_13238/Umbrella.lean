module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_13238.AffineOrbits
public import Papers.arxiv_2509_13238.BinaryEdgePoly
public import Papers.arxiv_2509_13238.CharPHardness
public import Papers.arxiv_2509_13238.CharPOrbitPoly
public import Papers.arxiv_2509_13238.CharZeroHardness
public import Papers.arxiv_2509_13238.GraphLayout
public import Papers.arxiv_2509_13238.HajosRank
public import Papers.arxiv_2509_13238.HomogOrbitPoly
public import Papers.arxiv_2509_13238.Inapprox
public import Papers.arxiv_2509_13238.QuadraticHardness
public import Papers.arxiv_2509_13238.ROABP
public import Papers.arxiv_2509_13238.Tensoring
public import Papers.arxiv_2509_13238.WallCompleteness
public import Papers.arxiv_2509_13238.WallHardness
public import Papers.arxiv_2509_13238.WallReduction

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# On the Hardness of Order Finding and Equivalence Testing for ROABPs

This root module re-exports the complete Lean 4 formalization of C. Ramya and Pratik Shastri,
*"On the Hardness of Order Finding and Equivalence Testing for ROABPs"* (`arXiv:2509.13238`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
over arbitrary fields, and provides unconditional non-degenerate joint-hypothesis witnesses for
every decision and promise problem formalized in the paper.

## Main definitions

* `Papers.arxiv_2509_13238.ROABP`, `roWidthInOrder`, `roWidth`, `nisanRank`: layered ROABPs
  and Nisan coefficient-matrix rank.
* `Papers.arxiv_2509_13238.CktROWidth`, `CktROWidthInt`, `GapCktROWidth`, `GapCktROWidthInt`:
  exact and constant-factor gap circuit ROABP order-finding problems.
* `Papers.arxiv_2509_13238.ROABPEquivalence`, `ROABPEquivalenceInt`,
  `HomogeneousROABPEquivalence`, `HomogeneousROABPEquivalenceInt`: ROABP orbit equivalence
  testing problems.
* `Papers.arxiv_2509_13238.DenseROWidth2`, `DenseROWidth2Int`: dense quadratic ROABP
  order-finding.
* `Papers.arxiv_2509_13238.CutWidth`, `CutWidth3`, `LinearRankWidth`: prerequisite graph
  layout problems.

## Main results

* `Papers.arxiv_2509_13238.GapCktROWidth_npHard`, `GapCktROWidthInt_npHard`,
  `CktROWidth_npHard`, `CktROWidthInt_npHard`: Theorem 1.3 / Theorem 3.2 (inapproximability of
  `SearchCktROWidth-d` for every constant `α ≥ 1` over every field).
* `Papers.arxiv_2509_13238.HomogeneousROABPEquivalence_npHard`,
  `HomogeneousROABPEquivalenceInt_npHard`, `ROABPEquivalence_npHard_charZero`,
  `ROABPEquivalenceInt_npHard_charZero`: Theorem 4.3 (`NP`-hardness in characteristic `0`).
* `Papers.arxiv_2509_13238.ROABPEquivalence_npHard_charP`,
  `ROABPEquivalenceInt_npHard_charP`: Theorem 4.6 (`NP`-hardness in prime characteristic `p`).
* `Papers.arxiv_2509_13238.ROABPEquivalence_npHard`, `ROABPEquivalenceInt_npHard`:
  Theorem 1.5 (unconditional `NP`-hardness of `ROABP-Equivalence` over every field).
* `Papers.arxiv_2509_13238.DenseROWidth2_npHard`, `DenseROWidth2Int_npHard`:
  Theorem 1.6 / Theorem 5.1 (`NP`-hardness of `DenseROWidth-2` over every field).
* `Papers.arxiv_2509_13238.GavrilReduction.CutWidth_npHard`, `CutWidth3_npHard`,
  `LinearRankWidth_npHard`: unconditional `NP`-hardness of `CutWidth`, `CutWidth3`, and
  `LinearRankWidth` over every field.

## References

* C. Ramya, Pratik Shastri, *"On the Hardness of Order Finding and Equivalence Testing for
  ROABPs"*, `arXiv:2509.13238` (2025).
-/

public section

namespace Papers.arxiv_2509_13238

open Finset Cslib.Complexity

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses on `K_{1,3}` -/

section Witnesses

/-- Concrete 4-vertex subcubic star graph `K_{1,3}` encoded as a `Cslib.Complexity.Graph`. -/
def starK13Graph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

/-- Exact cutwidth of the 4-vertex subcubic star `K_{1,3}`: `cutwidth starK13 = 2`. -/
theorem cutwidth_starK13 : cutwidth starK13 = 2 := by
  apply le_antisymm
  · rw [cutwidth_le_iff]
    let π : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
      (finCongr (Fintype.card_fin 4)).trans (Equiv.swap (0 : Fin 4) 1)
    refine ⟨π, (cutwidthOfOrder_le_iff starK13 π).mpr fun k hk => ?_⟩
    rw [Fintype.card_fin] at hk
    have hstep : ∀ S : Finset (Fin 4),
        (S = ∅ ∨ S = {1} ∨ S = {1, 0} ∨ S = {1, 0, 2} ∨ S = Finset.univ) →
          cutSize starK13 S ≤ 2 := by
      intro S hS
      rcases hS with rfl | rfl | rfl | rfl | rfl <;> decide
    apply hstep
    interval_cases k
    · left; ext x; simp [π]
    · right; left; ext x
      simp only [mem_layoutPrefix, Fin.isValue, mem_singleton]
      fin_cases x <;> decide
    · right; right; left; ext x
      simp only [mem_layoutPrefix, Fin.isValue, mem_insert, mem_singleton]
      fin_cases x <;> decide
    · right; right; right; left; ext x
      simp only [mem_layoutPrefix, Fin.isValue, mem_insert, mem_singleton]
      fin_cases x <;> decide
    · right; right; right; right; ext x; simp [mem_layoutPrefix, π]
  · obtain ⟨π, hπ⟩ := (cutwidth_le_iff starK13).mp le_rfl
    have hcut2 : ∀ S : Finset (Fin 4), S.card = 2 → cutSize starK13 S = 2 := by decide
    have hcard : (layoutPrefix π 2).card = 2 := by
      apply card_layoutPrefix π
      rw [Fintype.card_fin]; omega
    have hle := cutSize_layoutPrefix_le_cutwidthOfOrder starK13 π
      (k := 2) (by rw [Fintype.card_fin]; omega)
    rw [hcut2 _ hcard] at hle
    exact hle.trans hπ

/-- Exact linear rank-width of `K_{1,3}` over every field `F`: `linearRankWidth F starK13 = 1`. -/
theorem linearRankWidth_starK13 (F : Type*) [Field F] :
    linearRankWidth F starK13 = 1 := by
  apply le_antisymm
  · rw [linearRankWidth_le_iff]
    let π : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
    refine ⟨π, (linearRankWidthOfOrder_le_iff F starK13 π).mpr fun k hk => ?_⟩
    rw [Fintype.card_fin] at hk
    interval_cases k
    · have h0 : (layoutPrefix π 0 : Set (Fin 4)) = ∅ := by ext x; simp
      rw [h0, SimpleGraph.cutRankOver_empty]; omega
    · have h1 : (layoutPrefix π 1 : Set (Fin 4)).ncard = 1 := by
        rw [Set.ncard_coe_finset]
        exact card_layoutPrefix π (by rw [Fintype.card_fin]; omega)
      exact (starK13.cutRankOver_le_ncard F _).trans (by rw [h1])
    · have h2 : (layoutPrefix π 2 : Set (Fin 4))ᶜ = ({2, 3} : Set (Fin 4)) := by
        ext x
        simp only [Set.mem_compl_iff, Finset.mem_coe, mem_layoutPrefix, π,
          finCongr_symm, finCongr_apply, Fin.val_cast, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases x <;> decide
      have hmod : starK13.IsModule ({2, 3} : Set (Fin 4)) := by
        intro x hx u v hu hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hu hv
        fin_cases x <;> fin_cases u <;> fin_cases v <;> simp_all [starK13_adj_iff]
      rw [← starK13.cutRankOver_compl_set F, h2]
      exact hmod.cutRankOver_le_one F
    · have h3 : (layoutPrefix π 3 : Set (Fin 4))ᶜ = ({3} : Set (Fin 4)) := by
        ext x
        simp only [Set.mem_compl_iff, Finset.mem_coe, mem_layoutPrefix, π,
          finCongr_symm, finCongr_apply, Fin.val_cast, Set.mem_singleton_iff]
        fin_cases x <;> decide
      have hcard : (layoutPrefix π 3 : Set (Fin 4))ᶜ.ncard = 1 := by
        rw [h3, Set.ncard_singleton]
      exact (starK13.cutRankOver_le_ncard_compl F _).trans (by rw [hcard])
    · have h4 : (layoutPrefix π 4 : Set (Fin 4)) = Set.univ := by
        ext x; simp only [Finset.mem_coe, mem_layoutPrefix, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le (π.symm x).isLt (by rw [Fintype.card_fin])
      rw [h4, SimpleGraph.cutRankOver_univ]; omega
  · obtain ⟨π, hπ⟩ := (linearRankWidth_le_iff F starK13).mp le_rfl
    by_contra hlt
    have h0 : linearRankWidthOfOrder F starK13 π = 0 := by omega
    have hrk : starK13.cutRankOver F (layoutPrefix π 1 : Set (Fin 4)) = 0 := by
      have hle := cutRankOver_layoutPrefix_le F starK13 π (k := 1)
        (by rw [Fintype.card_fin]; omega)
      omega
    have hno := starK13.cutRankOver_eq_zero_iff.mp hrk
    let u : Fin 4 := π ⟨0, by rw [Fintype.card_fin]; omega⟩
    have hu_in : u ∈ (layoutPrefix π 1 : Set (Fin 4)) := by
      simp [mem_layoutPrefix, u]
    have hcard : (layoutPrefix π 1).card = 1 :=
      card_layoutPrefix π (by rw [Fintype.card_fin]; omega)
    have hne_u : ∀ v : Fin 4, v ≠ u → v ∉ (layoutPrefix π 1 : Set (Fin 4)) := by
      intro v hv hvin
      have hsub : ({u, v} : Finset (Fin 4)) ⊆ layoutPrefix π 1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hu_in
        · exact hvin
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hv.symm, hcard] at h2
      omega
    have hdeg : ∀ x : Fin 4, ∃ v : Fin 4, v ≠ x ∧ starK13.Adj x v := by decide
    obtain ⟨v, hvu, hadj⟩ := hdeg u
    exact hno u hu_in v (hne_u v hvu) hadj

/-- `starK13Graph.induced` is isomorphic to `starK13`. -/
private def starK13Graph_iso : starK13Graph.induced ≃g starK13 := by
  have hdv : starK13Graph.distinctVertices = [0, 1, 2, 3] := by
    unfold starK13Graph Graph.distinctVertices
    decide
  have hiso := WallReduction.idxGraph_iso starK13Graph
  have hlen : starK13Graph.distinctVertices.length = 4 := by rw [hdv]; rfl
  refine hiso.trans ⟨finCongr hlen, ?_⟩
  intro a b
  change starK13.Adj (finCongr hlen a) (finCongr hlen b) ↔
    starK13Graph.toSimpleGraph.Adj (starK13Graph.vertexEquiv a).1 (starK13Graph.vertexEquiv b).1
  rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply, ← Graph.adjBool_eq_true_iff]
  have ha4 : a.val < 4 := hlen ▸ a.isLt
  have hb4 : b.val < 4 := hlen ▸ b.isLt
  have ha : (starK13Graph.distinctVertices.getD a.val 0) = a.val := by
    have hlt := ha4; generalize a.val = k at hlt ⊢; rw [hdv]; interval_cases k <;> rfl
  have hb : (starK13Graph.distinctVertices.getD b.val 0) = b.val := by
    have hlt := hb4; generalize b.val = k at hlt ⊢; rw [hdv]; interval_cases k <;> rfl
  rw [ha, hb]
  have hcast : ∀ x : Fin starK13Graph.distinctVertices.length,
      (finCongr hlen x).val = x.val := fun _ => rfl
  have hstar : starK13.Adj (finCongr hlen a) (finCongr hlen b) ↔
      (a.val = 0 ∧ b.val ≠ 0) ∨ (b.val = 0 ∧ a.val ≠ 0) := by
    simp only [starK13_adj_iff, ne_eq, Fin.ext_iff, hcast, Fin.val_zero]
  rw [hstar]
  revert ha4 hb4
  generalize a.val = ia; generalize b.val = ib
  intro ha4 hb4
  interval_cases ia <;> interval_cases ib <;> decide

/-- Unconditional non-degenerate YES/NO witness for `CutWidth` and `CutWidth3` on `K_{1,3}`. -/
theorem witness_CutWidth_and_CutWidth3 :
    (⟨starK13Graph, 2⟩ : CutWidthInstance) ∈ CutWidth3 ∧
    (⟨starK13Graph, 2⟩ : CutWidthInstance) ∈ CutWidth ∧
    (⟨starK13Graph, 1⟩ : CutWidthInstance) ∉ CutWidth := by
  have hcw : cutwidth starK13Graph.induced = 2 := by
    rw [Iso.cutwidth_eq starK13Graph_iso, cutwidth_starK13]
  have hdeg : HasMaxDegreeLe 3 starK13Graph := by
    rw [hasMaxDegreeLe_iff]
    intro v
    rw [← starK13Graph_iso.degree_eq v]
    have h3 : ∀ x : Fin 4, starK13.degree x ≤ 3 := by decide
    exact h3 (starK13Graph_iso v)
  refine ⟨mem_CutWidth3.mpr ⟨hdeg, by dsimp only; omega⟩,
    mem_CutWidth.mpr (by dsimp only; omega), fun h => ?_⟩
  have hle := mem_CutWidth.mp h
  dsimp only at hle
  omega

/-- Unconditional non-degenerate YES/NO witness for `LinearRankWidth F` over every field `F`. -/
theorem witness_LinearRankWidth (F : Type*) [Field F] :
    (⟨starK13Graph, 1⟩ : LinearRankWidthInstance) ∈ LinearRankWidth F ∧
    (⟨starK13Graph, 0⟩ : LinearRankWidthInstance) ∉ LinearRankWidth F := by
  have hlrw : linearRankWidth F starK13Graph.induced = 1 := by
    rw [Iso.linearRankWidth_eq F starK13Graph_iso, linearRankWidth_starK13 F]
  refine ⟨mem_LinearRankWidth.mpr (by dsimp only; omega), fun h => ?_⟩
  have hle := mem_LinearRankWidth.mp h
  dsimp only at hle
  omega

/-- Unconditional non-degenerate witness for `ROABP` and `roWidth` (4 variables, exact width `4`,
over every field `F`). -/
theorem witness_ROABP_binaryEdgePoly (F : Type*) [Field F] :
    roWidth (binaryEdgePoly F starK13) = 4 ∧
      ∃ R : ROABP F 4, R.evalPoly = binaryEdgePoly F starK13 ∧ R.width = 4 := by
  have hdeg : ∀ v : Fin 4, starK13.degree v ≤ 3 := by decide
  have hro : roWidth (binaryEdgePoly F starK13) = 4 := by
    have h1 := roWidth_tensor_binaryEdgePoly F (n := 4) (by omega) hdeg 1
    rw [tensorPoly_succ, tensorPoly_zero, map_one, mul_one, one_mul, cutwidth_starK13] at h1
    simpa using h1
  have hne : binaryEdgePoly F starK13 ≠ 0 := by
    intro h0
    have hev := congrArg (fun f : MvPolynomial (Fin 4) F => f.coeff 0) h0
    rw [binaryEdgePoly_coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hev
    exact one_ne_zero hev
  obtain ⟨σ, hσ⟩ := (roWidth_le_iff (n := 4) (by omega) hne).mp hro.le
  obtain ⟨R, _, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank (by omega) hne σ
  have hRle : R.width ≤ 4 := (ROABP.width_le_iff R).mpr fun k => by rw [hlw k]; exact hσ k
  have hRge : 4 ≤ R.width :=
    calc 4 = roWidth (binaryEdgePoly F starK13) := hro.symm
      _ ≤ R.width := (roWidth_le_iff (n := 4) (by omega) hne).mpr
          ⟨R.order, fun k => heval ▸ R.nisanRank_le_width k⟩
  exact ⟨hro, R, heval, le_antisymm hRle hRge⟩

/-- Unconditional non-degenerate YES/NO witness for `GapCktROWidthInt` (`α = 2`) and
`CktROWidthInt` over `ℚ` (4-variable circuit, width threshold `16`). -/
theorem witness_GapCktROWidthInt :
    InapproxReduction.toGapCktROWidth ℤ 1 2 ⟨starK13Graph, 2⟩ ∈
      (GapCktROWidthInt ℚ 2 (by norm_num)).yes ∧
    InapproxReduction.toGapCktROWidth ℤ 1 2 ⟨starK13Graph, 2⟩ ∈ CktROWidthInt ℚ ∧
    InapproxReduction.toGapCktROWidth ℤ 1 2 ⟨starK13Graph, 1⟩ ∈
      (GapCktROWidthInt ℚ 2 (by norm_num)).no := by
  have h2 := witness_CutWidth_and_CutWidth3.1
  have h1 : (⟨starK13Graph, 1⟩ : CutWidthInstance) ∉ CutWidth3 := fun h =>
    witness_CutWidth_and_CutWidth3.2.2 (mem_CutWidth.mpr (mem_CutWidth3.mp h).2)
  have hcor2 := (InapproxReduction.toGapCktROWidth_correct (F := ℚ)
    (Int.cast : ℤ → ℚ) 1 Int.cast_one (α := 2) (l := 2) (by norm_num) ⟨starK13Graph, 2⟩).1 h2
  have hcor1 := (InapproxReduction.toGapCktROWidth_correct (F := ℚ)
    (Int.cast : ℤ → ℚ) 1 Int.cast_one (α := 2) (l := 2) (by norm_num) ⟨starK13Graph, 1⟩).2 h1
  exact ⟨mem_GapCktROWidthInt_yes.mpr hcor2, mem_CktROWidthInt.mpr hcor2,
    mem_GapCktROWidthInt_no.mpr hcor1⟩

/-- Unconditional non-degenerate YES/NO witness for `HomogeneousROABPEquivalenceInt` and
`ROABPEquivalenceInt` over `ℚ` (characteristic `0`). -/
theorem witness_HomogeneousROABPEquivalenceInt :
    CharZeroReduction.toHomogROABPEquiv (1 : ℤ) ⟨starK13Graph, 2⟩ ∈
      HomogeneousROABPEquivalenceInt ℚ ∧
    CharZeroReduction.toHomogROABPEquiv (1 : ℤ) ⟨starK13Graph, 2⟩ ∈ ROABPEquivalenceInt ℚ ∧
    CharZeroReduction.toHomogROABPEquiv (1 : ℤ) ⟨starK13Graph, 1⟩ ∉
      HomogeneousROABPEquivalenceInt ℚ := by
  have hiff2 := CharZeroReduction.toHomogROABPEquiv_mem_iff (F := ℚ)
    (Int.cast : ℤ → ℚ) 1 Int.cast_one ⟨starK13Graph, 2⟩
  have hiff1 := CharZeroReduction.toHomogROABPEquiv_mem_iff (F := ℚ)
    (Int.cast : ℤ → ℚ) 1 Int.cast_one ⟨starK13Graph, 1⟩
  have h2 := hiff2.mpr witness_CutWidth_and_CutWidth3.2.1
  refine ⟨mem_HomogeneousROABPEquivalenceInt.mpr h2,
    mem_ROABPEquivalenceInt.mpr h2.2, fun h => ?_⟩
  exact witness_CutWidth_and_CutWidth3.2.2 (hiff1.mp (mem_HomogeneousROABPEquivalenceInt.mp h))

/-- Unconditional non-degenerate YES/NO witness for `ROABPEquivalenceInt` over `ZMod 2`
(prime characteristic `2`). -/
theorem witness_ROABPEquivalenceInt_charTwo :
    CharPReduction.toCharPROABPEquiv 2 (1 : ℤ) ⟨starK13Graph, 2⟩ ∈
      ROABPEquivalenceInt (ZMod 2) ∧
    CharPReduction.toCharPROABPEquiv 2 (1 : ℤ) ⟨starK13Graph, 1⟩ ∉
      ROABPEquivalenceInt (ZMod 2) := by
  have hiff2 := CharPReduction.toCharPROABPEquiv_mem_iff (F := ZMod 2) (p := 2)
    (Int.cast : ℤ → ZMod 2) 1 Int.cast_one ⟨starK13Graph, 2⟩
  have hiff1 := CharPReduction.toCharPROABPEquiv_mem_iff (F := ZMod 2) (p := 2)
    (Int.cast : ℤ → ZMod 2) 1 Int.cast_one ⟨starK13Graph, 1⟩
  have h1 : (⟨starK13Graph, 1⟩ : CutWidthInstance) ∉ CutWidth3 := fun h =>
    witness_CutWidth_and_CutWidth3.2.2 (mem_CutWidth.mpr (mem_CutWidth3.mp h).2)
  exact ⟨mem_ROABPEquivalenceInt.mpr (hiff2.mpr witness_CutWidth_and_CutWidth3.1),
    fun h => h1 (hiff1.mp (mem_ROABPEquivalenceInt.mp h))⟩

/-- Unconditional non-degenerate YES/NO witness for `DenseROWidth2Int F` over every field `F`. -/
theorem witness_DenseROWidth2Int (F : Type*) [Field F] :
    QuadraticReduction.toDenseROWidth2 (0 : ℤ) 1 ⟨starK13Graph, 1⟩ ∈ DenseROWidth2Int F ∧
    QuadraticReduction.toDenseROWidth2 (0 : ℤ) 1 ⟨starK13Graph, 0⟩ ∉ DenseROWidth2Int F := by
  have hiff1 := QuadraticReduction.toDenseROWidth2_mem_iff (F := F)
    (Int.cast : ℤ → F) 0 1 Int.cast_zero Int.cast_one ⟨starK13Graph, 1⟩
  have hiff0 := QuadraticReduction.toDenseROWidth2_mem_iff (F := F)
    (Int.cast : ℤ → F) 0 1 Int.cast_zero Int.cast_one ⟨starK13Graph, 0⟩
  exact ⟨mem_DenseROWidth2Int.mpr (hiff1.mpr (witness_LinearRankWidth F).1),
    fun h => (witness_LinearRankWidth F).2 (hiff0.mp (mem_DenseROWidth2Int.mp h))⟩

end Witnesses

end Papers.arxiv_2509_13238

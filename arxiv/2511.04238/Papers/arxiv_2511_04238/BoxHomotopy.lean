module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Kumar Gupta, Sourav Sarkar, Samir
   Shukla, "On the Vietoris-Rips Complexes of Integer Lattices", arXiv:2511.04238 (v1),
   https://arxiv.org/abs/2511.04238v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04238.BoxMorse
public import PaperLib.AlgebraicTopology.SimplicialComplex.MorseHomology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Homotopy Type and Critical 3-Simplices of $\Delta_m^{n, 2}$

Lower bound on the number of critical 3-simplices in $\Delta_m^{3, 2}$ (Lemma 4.11), the
simplicial retraction $\Delta_m^{n, 2} \to \Delta_m^{3, 2}$ (Proposition 4.12), and the
sphere-bouquet homotopy equivalence $\Delta_m^{n, 2} \simeq \bigvee^{\nu_m} S^3$ with
$\nu_m \ge (m - 2)^3$ (Theorem 4.13) for `arXiv:2511.04238 (v1)` (*On the Vietoris-Rips
Complexes of Integer Lattices*), proved under standard Lean axioms.

## Main declarations
- Lemma 4.11 (`lemma:3_critical_cells`): `criticalSquareThree`,
  `criticalSquareThree_mem_boxRipsComplex`, `isMaximal_criticalSquareThree`,
  `isCritical_criticalSquareThree`, `card_criticalFace_boxMorseMatching_three_ge`.
- Proposition 4.12 (`prop:retract`): `boxRipsRetractToThree`, `boxRipsInclFromThree`,
  `boxRipsRetractToThree_comp_incl`, `leftInverse_realizationMap_boxRipsRetractToThree`.
- Theorem 4.13 (`theorem:finitecase`) and homology/connectivity consequences:
  `simplyConnectedSpace_boxRipsComplex_two`, `isZero_singularHomology_boxRipsComplex_two`,
  `nonempty_singularHomology_boxRipsComplex_two_linearEquiv`,
  `card_criticalFace_boxMorseMatching_ge`,
  `nonempty_homotopyEquiv_boxRipsComplex_two_sphereBouquet_natCard`,
  `homotopyEquiv_boxRipsComplex_two_sphereBouquet_of_le`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Lemma 4.11 (`\label{lemma:3_critical_cells}`, L1542–1578), Proposition 4.12
  (`\label{prop:retract}`, L1581–1589), and Theorem 4.13 (`\label{theorem:finitecase}`,
  L1593–1600).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph AlgebraicTopology CategoryTheory Limits
open scoped ContinuousMap

/-! ### 1. Lemma 4.11: Explicit Critical 3-Simplices in $\Delta_m^{3, 2}$ -/

private def mkBoxThree (m : ℕ) (a b c : ℤ) (ha : 0 ≤ a ∧ a ≤ m) (hb : 0 ≤ b ∧ b ≤ m)
    (hc : 0 ≤ c ∧ c ≤ m) : gridBoxSet 3 m :=
  ⟨![a, b, c], mem_gridBoxSet_iff.mpr fun i ↦ by fin_cases i <;> assumption⟩

/-- The four-vertex 3-simplex `{(k₀, k₁, k₂), (k₀, k₁ - 1, k₂), (k₀ - 1, k₁, k₂),
(k₀ - 1, k₁ - 1, k₂)}` in `gridBoxSet 3 m`. -/
def criticalSquareThree (m : ℕ) (k : Fin 3 → ℕ)
    (hk : ∀ i : Fin 3, 2 ≤ k i ∧ k i ≤ m) : Finset (gridBoxSet 3 m) :=
  let h0 := hk 0
  let h1 := hk 1
  let h2 := hk 2
  { mkBoxThree m (k 0) (k 1) (k 2) (by omega) (by omega) (by omega),
    mkBoxThree m (k 0) ((k 1 : ℤ) - 1) (k 2) (by omega) (by omega) (by omega),
    mkBoxThree m ((k 0 : ℤ) - 1) (k 1) (k 2) (by omega) (by omega) (by omega),
    mkBoxThree m ((k 0 : ℤ) - 1) ((k 1 : ℤ) - 1) (k 2) (by omega) (by omega) (by omega) }

/-- Coordinate image of `criticalSquareThree m k hk` as a pair-square around `(k 0, k 1, k 2)`. -/
private lemma image_val_criticalSquareThree (m : ℕ) (k : Fin 3 → ℕ)
    (hk : ∀ i : Fin 3, 2 ≤ k i ∧ k i ≤ m) :
    (criticalSquareThree m k hk).image Subtype.val =
      { ![(k 0 : ℤ), k 1, k 2],
        shiftOne ![(k 0 : ℤ), k 1, k 2] (1, false),
        shiftOne ![(k 0 : ℤ), k 1, k 2] (0, false),
        shiftPair ![(k 0 : ℤ), k 1, k 2] (1, false) (0, false) } := by
  have heq1 : ![(k 0 : ℤ), (k 1 : ℤ) - 1, k 2] =
      shiftOne ![(k 0 : ℤ), k 1, k 2] (1, false) := by
    ext i; fin_cases i <;> simp [shiftOne_apply, sub_eq_add_neg]
  have heq2 : ![((k 0 : ℤ) - 1), k 1, k 2] =
      shiftOne ![(k 0 : ℤ), k 1, k 2] (0, false) := by
    ext i; fin_cases i <;> simp [shiftOne_apply, sub_eq_add_neg]
  have heq3 : ![((k 0 : ℤ) - 1), (k 1 : ℤ) - 1, k 2] =
      shiftPair ![(k 0 : ℤ), k 1, k 2] (1, false) (0, false) := by
    ext i
    rw [shiftPair_apply_of_ne ![(k 0 : ℤ), k 1, k 2] (u := (1, false)) (v := (0, false))
      (by decide) i]
    fin_cases i <;> simp [sub_eq_add_neg]
  simp only [criticalSquareThree, mkBoxThree, Finset.image_insert, Finset.image_singleton,
    heq1, heq2, heq3]

/-- `criticalSquareThree m k hk` is a maximal simplex of `boxRipsComplex 3 m 2`. -/
theorem isMaximal_criticalSquareThree {m : ℕ} {k : Fin 3 → ℕ}
    (hk : ∀ i : Fin 3, 2 ≤ k i ∧ k i ≤ m) :
    Maximal (· ∈ (boxRipsComplex 3 m 2).faces) (criticalSquareThree m k hk) :=
  isMaximal_pairSquare_boxRipsComplex_two
    (by decide : ((1 : Fin 3), false).1 ≠ ((0 : Fin 3), false).1)
    (image_val_criticalSquareThree m k hk)

/-- `criticalSquareThree m k hk` belongs to `boxRipsComplex 3 m 2`. -/
theorem criticalSquareThree_mem_boxRipsComplex {m : ℕ} {k : Fin 3 → ℕ}
    (hk : ∀ i : Fin 3, 2 ≤ k i ∧ k i ≤ m) :
    criticalSquareThree m k hk ∈ boxRipsComplex 3 m 2 :=
  (isMaximal_criticalSquareThree hk).1

private lemma card_criticalSquareThree {m : ℕ} {k : Fin 3 → ℕ}
    (hk : ∀ i : Fin 3, 2 ≤ k i ∧ k i ≤ m) :
    (criticalSquareThree m k hk).card = 4 := by
  rw [← Finset.card_image_of_injective _ Subtype.coe_injective,
    image_val_criticalSquareThree]
  have h01 : ((1 : Fin 3), false).1 ≠ ((0 : Fin 3), false).1 := by decide
  have hne1 : ![(k 0 : ℤ), k 1, k 2] ≠ shiftOne ![(k 0 : ℤ), k 1, k 2] (1, false) := fun h ↦ by
    have := congrFun h 1; simp [shiftOne_apply] at this
  have hne2 : ![(k 0 : ℤ), k 1, k 2] ≠ shiftOne ![(k 0 : ℤ), k 1, k 2] (0, false) := fun h ↦ by
    have := congrFun h 0; simp [shiftOne_apply] at this
  have hne3 : ![(k 0 : ℤ), k 1, k 2] ≠
      shiftPair ![(k 0 : ℤ), k 1, k 2] (1, false) (0, false) := fun h ↦ by
    have := intL1Dist_self_shiftPair_of_ne ![(k 0 : ℤ), k 1, k 2] h01
    rw [← h, intL1Dist_self] at this; omega
  have hne4 : shiftOne ![(k 0 : ℤ), k 1, k 2] (1, false) ≠
      shiftOne ![(k 0 : ℤ), k 1, k 2] (0, false) := fun h ↦
    h01 (congrArg Prod.fst (shiftOne_injective_right _ h))
  have hne5 : shiftOne ![(k 0 : ℤ), k 1, k 2] (1, false) ≠
      shiftPair ![(k 0 : ℤ), k 1, k 2] (1, false) (0, false) := fun h ↦ by
    have := intL1Dist_shiftOne_shiftPair ![(k 0 : ℤ), k 1, k 2] (1, false) (0, false)
    rw [← h, intL1Dist_self] at this; omega
  have hne6 : shiftOne ![(k 0 : ℤ), k 1, k 2] (0, false) ≠
      shiftPair ![(k 0 : ℤ), k 1, k 2] (1, false) (0, false) := fun h ↦ by
    have := intL1Dist_shiftOne_shiftPair ![(k 0 : ℤ), k 1, k 2] (0, false) (1, false)
    rw [shiftPair_comm, ← h, intL1Dist_self] at this; omega
  simp [Finset.card_insert_of_notMem, hne1, hne2, hne3, hne4, hne5, hne6]

private lemma antiLexLt_of_coord2_lt {x y : Fin 3 → ℤ} (h : x 2 < y 2) : antiLexLt x y :=
  antiLexLt_iff.mpr ⟨2, h, fun j hj ↦ by omega⟩

private lemma intL1Dist_fin3 (x y : Fin 3 → ℤ) :
    intL1Dist x y =
      (x 0 - y 0).natAbs + (x 1 - y 1).natAbs + (x 2 - y 2).natAbs := by
  rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_three]
  simp only [Pi.sub_apply]

/-- Every 3-simplex `criticalSquareThree m k hk` is critical in `boxMorseMatching 3 m`. -/
theorem isCritical_criticalSquareThree {m : ℕ} {k : Fin 3 → ℕ}
    (hk : ∀ i : Fin 3, 2 ≤ k i ∧ k i ≤ m) :
    Order.IsCritical (boxMorseMatching 3 m)
      ⟨criticalSquareThree m k hk, Or.inr (criticalSquareThree_mem_boxRipsComplex hk)⟩ := by
  let σ : Finset (gridBoxSet 3 m) := criticalSquareThree m k hk
  have hσ : σ ∈ boxRipsComplex 3 m 2 := criticalSquareThree_mem_boxRipsComplex hk
  have hmax : Maximal (· ∈ (boxRipsComplex 3 m 2).faces) σ := isMaximal_criticalSquareThree hk
  have hcard : σ.card = 4 := card_criticalSquareThree hk
  have hPM := isPartialMatching_boxMorseMatching 3 m
  rw [Order.isCritical_iff]
  refine ⟨fun b hmb ↦ ?_, fun a hma ↦ ?_⟩
  · have hlt : (⟨σ, Or.inr hσ⟩ : (boxRipsComplex 3 m 2).AugmentedFace) < b := hPM.lt hmb
    have hss : σ ⊂ b.1 := hlt
    have hb_mem : b.1 ∈ boxRipsComplex 3 m 2 :=
      b.2.resolve_left fun hb0 ↦ by
        rw [hb0] at hss
        exact (Finset.not_ssubset_empty σ) hss
    have hle : b.1 ⊆ σ := hmax.2 hb_mem hss.subset
    exact hss.2 hle
  · have hcov : a ⋖ (⟨σ, Or.inr hσ⟩ : (boxRipsComplex 3 m 2).AugmentedFace) := hPM.covBy hma
    obtain ⟨v, hva, hσ_eq⟩ :=
      AbstractSimplicialComplex.augmentedFace_covBy_iff_insert.mp hcov
    dsimp only at hσ_eq
    have hvσ : v ∈ σ := by rw [hσ_eq]; exact Finset.mem_insert_self v a.1
    have ha_card : a.1.card = 3 := by
      have := congrArg Finset.card hσ_eq
      rw [hcard, Finset.card_insert_of_notMem hva] at this; omega
    have ha_mem : a.1 ∈ boxRipsComplex 3 m 2 :=
      a.2.resolve_left fun ha0 ↦ by rw [ha0] at ha_card; simp at ha_card
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    -- Construct witness `w` with `w 2 = k 2 - 1` and `insert w a.1 ∈ boxRipsComplex 3 m 2`
    have hw_exists : ∃ w : gridBoxSet 3 m,
        (∀ y ∈ σ, antiLexLt w.1 y.1) ∧ insert w a.1 ∈ boxRipsComplex 3 m 2 := by
      have ha_sub : a.1 ⊆ σ := by rw [hσ_eq]; exact Finset.subset_insert v a.1
      have h_make : ∀ (w : gridBoxSet 3 m), w.1 2 = (k 2 : ℤ) - 1 →
          (∀ y ∈ a.1, intL1Dist w.1 y.1 ≤ 2) →
          (∀ y ∈ σ, antiLexLt w.1 y.1) ∧ insert w a.1 ∈ boxRipsComplex 3 m 2 := by
        intro w hw2 hdw
        refine ⟨fun y hy ↦ antiLexLt_of_coord2_lt ?_, ?_⟩
        · have hy2 : y.1 2 = (k 2 : ℤ) := by
            simp only [σ, criticalSquareThree, mkBoxThree, Finset.mem_insert,
              Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> rfl
          omega
        · refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty w a.1, fun p hp q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · simp
          · exact hdw q hq'
          · rw [intL1Dist_comm]; exact hdw p hp'
          · exact (mem_boxRipsComplex_iff.mp ha_mem).2 p hp' q hq'
      have hv_mem := hvσ
      simp only [σ, criticalSquareThree, Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl | rfl | rfl
      · -- Case (iv): `v = (k₀, k₁, k₂)`, witness `w = (k₀ - 1, k₁ - 1, k₂ - 1)`
        let w := mkBoxThree m ((k 0 : ℤ) - 1) ((k 1 : ℤ) - 1) ((k 2 : ℤ) - 1)
          (by omega) (by omega) (by omega)
        refine ⟨w, h_make w rfl fun y hy ↦ ?_⟩
        have hyne : y ≠ mkBoxThree m (k 0) (k 1) (k 2) (by omega) (by omega) (by omega) :=
          fun h ↦ hva (h ▸ hy)
        have hyσ := ha_sub hy
        simp only [σ, criticalSquareThree, Finset.mem_insert, Finset.mem_singleton] at hyσ
        rcases hyσ with rfl | rfl | rfl | rfl
        · exact (hyne rfl).elim
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
      · -- Case (iii): `v = (k₀, k₁ - 1, k₂)`, witness `w = (k₀ - 1, k₁, k₂ - 1)`
        let w := mkBoxThree m ((k 0 : ℤ) - 1) (k 1) ((k 2 : ℤ) - 1)
          (by omega) (by omega) (by omega)
        refine ⟨w, h_make w rfl fun y hy ↦ ?_⟩
        have hyne : y ≠ mkBoxThree m (k 0) ((k 1 : ℤ) - 1) (k 2)
            (by omega) (by omega) (by omega) := fun h ↦ hva (h ▸ hy)
        have hyσ := ha_sub hy
        simp only [σ, criticalSquareThree, Finset.mem_insert, Finset.mem_singleton] at hyσ
        rcases hyσ with rfl | rfl | rfl | rfl
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · exact (hyne rfl).elim
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
      · -- Case (ii): `v = (k₀ - 1, k₁, k₂)`, witness `w = (k₀, k₁ - 1, k₂ - 1)`
        let w := mkBoxThree m (k 0) ((k 1 : ℤ) - 1) ((k 2 : ℤ) - 1)
          (by omega) (by omega) (by omega)
        refine ⟨w, h_make w rfl fun y hy ↦ ?_⟩
        have hyne : y ≠ mkBoxThree m ((k 0 : ℤ) - 1) (k 1) (k 2)
            (by omega) (by omega) (by omega) := fun h ↦ hva (h ▸ hy)
        have hyσ := ha_sub hy
        simp only [σ, criticalSquareThree, Finset.mem_insert, Finset.mem_singleton] at hyσ
        rcases hyσ with rfl | rfl | rfl | rfl
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · exact (hyne rfl).elim
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
      · -- Case (i): `v = (k₀ - 1, k₁ - 1, k₂)`, witness `w = (k₀, k₁, k₂ - 1)`
        let w := mkBoxThree m (k 0) (k 1) ((k 2 : ℤ) - 1)
          (by omega) (by omega) (by omega)
        refine ⟨w, h_make w rfl fun y hy ↦ ?_⟩
        have hyne : y ≠ mkBoxThree m ((k 0 : ℤ) - 1) ((k 1 : ℤ) - 1) (k 2)
            (by omega) (by omega) (by omega) := fun h ↦ hva (h ▸ hy)
        have hyσ := ha_sub hy
        simp only [σ, criticalSquareThree, Finset.mem_insert, Finset.mem_singleton] at hyσ
        rcases hyσ with rfl | rfl | rfl | rfl
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · rw [intL1Dist_fin3]; simp [w, mkBoxThree]
        · exact (hyne rfl).elim
    obtain ⟨w, hw_lt, hw_ins⟩ := hw_exists
    have hw_a : ∀ y ∈ a.1, antiLexLt w.1 y.1 := fun y hy ↦
      hw_lt y (by rw [hσ_eq]; exact Finset.mem_insert_of_mem hy)
    obtain ⟨u, hu_ins, huw, hu_lt, hmu⟩ :=
      exists_le_mem_boxMorseMatching_of_lt_insert_mem ha_mem hw_a hw_ins
    have ha_eq : (⟨a.1, Or.inr ha_mem⟩ : (boxRipsComplex 3 m 2).AugmentedFace) = a :=
      Subtype.ext rfl
    rw [ha_eq] at hmu
    have hupper : (⟨insert u a.1, Or.inr hu_ins⟩ : (boxRipsComplex 3 m 2).AugmentedFace) =
        ⟨σ, Or.inr hσ⟩ := (Order.isPartialMatching_iff.mp hPM).2.1 hmu hma
    have hu_mem : u ∈ insert v a.1 := by
      have : insert u a.1 = insert v a.1 := (congrArg Subtype.val hupper).trans hσ_eq
      rw [← this]; exact Finset.mem_insert_self u a.1
    have hu_eq_v : u = v := by
      rcases Finset.mem_insert.mp hu_mem with rfl | hua
      · rfl
      · exact (antiLexLt_irrefl u.1 (hu_lt u hua)).elim
    subst hu_eq_v
    have hvw : antiLexLt w.1 u.1 := hw_lt u hvσ
    rcases antiLexLe_iff.mp huw with heq | hlt
    · exact hvw.ne heq.symm
    · exact hvw.asymm hlt

/-- For `3 ≤ m`, `boxMorseMatching 3 m` yields at least `(m - 2) ^ 3` critical 3-simplices in
`boxRipsComplex 3 m 2`. -/
theorem card_criticalFace_boxMorseMatching_three_ge {m : ℕ} (hm : 3 ≤ m) :
    (m - 2) ^ 3 ≤
      Nat.card ((boxRipsComplex 3 m 2).CriticalFace (boxMorseMatching 3 m)) := by
  let f : (Fin 3 → Fin (m - 2)) →
      (boxRipsComplex 3 m 2).CriticalFace (boxMorseMatching 3 m) := fun g ↦
    let k : Fin 3 → ℕ := fun i ↦ (g i).1 + 2
    have hk : ∀ i : Fin 3, 2 ≤ k i ∧ k i ≤ m := fun i ↦ by
      dsimp only [k]; have := (g i).2; omega
    ⟨criticalSquareThree m k hk,
      ⟨criticalSquareThree_mem_boxRipsComplex hk, isCritical_criticalSquareThree hk⟩⟩
  have hfin : Finite ((boxRipsComplex 3 m 2).CriticalFace (boxMorseMatching 3 m)) := by
    have : Finite (boxRipsComplex 3 m 2).faces := (finite_faces_boxRipsComplex 3 m 2).to_subtype
    exact Finite.of_injective
      (fun γ : (boxRipsComplex 3 m 2).CriticalFace (boxMorseMatching 3 m) ↦
        (⟨γ.1, γ.2.1⟩ : (boxRipsComplex 3 m 2).faces))
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : (boxRipsComplex 3 m 2).faces ↦ p.1) h)
  have hinj : Function.Injective f := by
    intro g₁ g₂ hfg
    have hset : (f g₁).1 = (f g₂).1 := congrArg Subtype.val hfg
    have hmax : ∀ (g : Fin 3 → Fin (m - 2)) (i : Fin 3),
        (∀ y ∈ (f g).1, y.1 i ≤ ((g i).1 + 2 : ℤ)) ∧
          ∃ y ∈ (f g).1, y.1 i = ((g i).1 + 2 : ℤ) := fun g i ↦ by
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · simp only [f, criticalSquareThree, mkBoxThree, Finset.mem_insert,
          Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
      · refine ⟨mkBoxThree m ((g 0).1 + 2 : ℕ) ((g 1).1 + 2 : ℕ) ((g 2).1 + 2 : ℕ)
          (by have := (g 0).2; omega) (by have := (g 1).2; omega) (by have := (g 2).2; omega),
          ?_, ?_⟩
        · simp only [f, criticalSquareThree, Finset.mem_insert, true_or]
        · fin_cases i <;> simp [mkBoxThree]
    funext i
    apply Fin.ext
    obtain ⟨h1_le, y₁, hy₁, hy₁_eq⟩ := hmax g₁ i
    obtain ⟨h2_le, y₂, hy₂, hy₂_eq⟩ := hmax g₂ i
    have hle1 : ((g₁ i).1 + 2 : ℤ) ≤ ((g₂ i).1 + 2 : ℤ) := by
      rw [← hy₁_eq]; exact h2_le y₁ (hset ▸ hy₁)
    have hle2 : ((g₂ i).1 + 2 : ℤ) ≤ ((g₁ i).1 + 2 : ℤ) := by
      rw [← hy₂_eq]; exact h1_le y₂ (hset.symm ▸ hy₂)
    omega
  have hcard_le := Nat.card_le_card_of_injective f hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hcard_le

/-! ### 2. Proposition 4.12: Simplicial Retraction $\Delta_m^{n, 2} \to \Delta_m^{3, 2}$ -/

/-- Projection of `gridBoxSet n m` onto the first 3 coordinates for `3 ≤ n`. -/
private def projThree {n m : ℕ} (hn : 3 ≤ n) (v : gridBoxSet n m) : gridBoxSet 3 m :=
  ⟨fun i : Fin 3 ↦ v.1 ⟨i.1, by omega⟩,
    mem_gridBoxSet_iff.mpr fun i ↦ mem_gridBoxSet_iff.mp v.2 ⟨i.1, by omega⟩⟩

/-- Inclusion of `gridBoxSet 3 m` into `gridBoxSet n m` by zero-padding coordinates `≥ 3`. -/
private def inclThree {n m : ℕ} (w : gridBoxSet 3 m) : gridBoxSet n m :=
  ⟨fun j : Fin n ↦ if h : j.1 < 3 then w.1 ⟨j.1, h⟩ else 0,
    mem_gridBoxSet_iff.mpr fun j ↦ by
      split_ifs with h
      · exact mem_gridBoxSet_iff.mp w.2 ⟨j.1, h⟩
      · exact ⟨le_rfl, Nat.cast_nonneg m⟩⟩

private lemma intL1Dist_projThree_le {n m : ℕ} (hn : 3 ≤ n) (v w : gridBoxSet n m) :
    intL1Dist (projThree hn v).1 (projThree hn w).1 ≤ intL1Dist v.1 w.1 := by
  rw [intL1Dist_def, intL1Dist_def, intL1Norm_def, intL1Norm_def]
  simp only [Pi.sub_apply, projThree]
  let emb : Fin 3 ↪ Fin n := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have h1 : ∑ i : Fin 3, (v.1 ⟨i.1, by omega⟩ - w.1 ⟨i.1, by omega⟩).natAbs =
      ∑ j ∈ Finset.univ.map emb, (v.1 j - w.1 j).natAbs := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma intL1Dist_inclThree_eq {n m : ℕ} (hn : 3 ≤ n) (v w : gridBoxSet 3 m) :
    intL1Dist (inclThree (n := n) v).1 (inclThree (n := n) w).1 = intL1Dist v.1 w.1 := by
  rw [intL1Dist_def, intL1Dist_def, intL1Norm_def, intL1Norm_def]
  simp only [Pi.sub_apply, inclThree]
  let emb : Fin 3 ↪ Fin n := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsum : ∑ j : Fin n, ((if h : j.1 < 3 then v.1 ⟨j.1, h⟩ else 0) -
        (if h : j.1 < 3 then w.1 ⟨j.1, h⟩ else 0)).natAbs =
      ∑ j ∈ Finset.univ.map emb, ((if h : j.1 < 3 then v.1 ⟨j.1, h⟩ else 0) -
        (if h : j.1 < 3 then w.1 ⟨j.1, h⟩ else 0)).natAbs := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hge : ¬ j.1 < 3 := fun hlt ↦
      hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]
  rw [hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (emb i).1 < 3 := i.2
  simp only [hi, ↓reduceDIte]
  rfl

/-- Simplicial projection `boxRipsComplex n m 2 → boxRipsComplex 3 m 2` forgetting coordinates
beyond the first three. -/
def boxRipsRetractToThree {n m : ℕ} (hn : 3 ≤ n) :
    PreAbstractSimplicialComplex.SimplicialMap
      (boxRipsComplex n m 2).toPreAbstractSimplicialComplex
      (boxRipsComplex 3 m 2).toPreAbstractSimplicialComplex where
  toFun := projThree hn
  map_face' := fun σ hσ ↦ by
    obtain ⟨hne, hdist⟩ := mem_boxRipsComplex_iff.mp hσ
    refine mem_boxRipsComplex_iff.mpr ⟨hne.image _, fun a ha b hb ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (intL1Dist_projThree_le hn x y).trans (hdist x hx y hy)

/-- Coordinate evaluation of `boxRipsRetractToThree`. -/
@[simp] theorem boxRipsRetractToThree_apply {n m : ℕ} (hn : 3 ≤ n) (v : gridBoxSet n m)
    (i : Fin 3) : (boxRipsRetractToThree hn v).1 i = v.1 ⟨i.1, by omega⟩ := by rfl

/-- Simplicial inclusion `boxRipsComplex 3 m 2 → boxRipsComplex n m 2` padding coordinates `≥ 3`
with `0`. -/
def boxRipsInclFromThree {n m : ℕ} (hn : 3 ≤ n) :
    PreAbstractSimplicialComplex.SimplicialMap
      (boxRipsComplex 3 m 2).toPreAbstractSimplicialComplex
      (boxRipsComplex n m 2).toPreAbstractSimplicialComplex where
  toFun := inclThree
  map_face' := fun σ hσ ↦ by
    obtain ⟨hne, hdist⟩ := mem_boxRipsComplex_iff.mp hσ
    refine mem_boxRipsComplex_iff.mpr ⟨hne.image _, fun a ha b hb ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [intL1Dist_inclThree_eq hn x y]
    exact hdist x hx y hy

/-- Coordinate evaluation of `boxRipsInclFromThree`. -/
@[simp] theorem boxRipsInclFromThree_apply {n m : ℕ} (hn : 3 ≤ n) (w : gridBoxSet 3 m)
    (j : Fin n) :
    (boxRipsInclFromThree hn w).1 j = if h : j.1 < 3 then w.1 ⟨j.1, h⟩ else 0 := by rfl

/-- `boxRipsRetractToThree hn` is a simplicial retraction with right inverse
`boxRipsInclFromThree hn`. -/
theorem boxRipsRetractToThree_comp_incl {n m : ℕ} (hn : 3 ≤ n) :
    (boxRipsRetractToThree (m := m) hn).comp (boxRipsInclFromThree (m := m) hn) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (boxRipsComplex 3 m 2).toPreAbstractSimplicialComplex := by
  refine DFunLike.ext _ _ fun w ↦ Subtype.ext (funext fun i ↦ ?_)
  rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply,
    boxRipsRetractToThree_apply, boxRipsInclFromThree_apply]
  simp only [i.2, ↓reduceDIte, Fin.eta]

/-- On geometric realizations, `(boxRipsRetractToThree hn).realizationMap` is a left inverse to
`(boxRipsInclFromThree hn).realizationMap`. -/
theorem leftInverse_realizationMap_boxRipsRetractToThree {n m : ℕ} (hn : 3 ≤ n) :
    Function.LeftInverse (boxRipsRetractToThree (m := m) hn).realizationMap
      (boxRipsInclFromThree (m := m) hn).realizationMap := by
  intro x
  have hcomp : ((boxRipsRetractToThree (m := m) hn).comp
      (boxRipsInclFromThree (m := m) hn)).realizationMap =
      ContinuousMap.id (boxRipsComplex 3 m 2).Realization := by
    rw [boxRipsRetractToThree_comp_incl (m := m) hn,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  have h := congrFun (congrArg DFunLike.coe hcomp) x
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp] at h
  exact h

/-! ### 3. Theorem 4.13: Simple Connectivity, Homology, and Sphere-Bouquet Equivalence -/

/-- `(boxRipsComplex n m 2).Realization` is simply connected for all `n m : ℕ`. -/
theorem simplyConnectedSpace_boxRipsComplex_two (n m : ℕ) :
    SimplyConnectedSpace (boxRipsComplex n m 2).Realization :=
  AbstractSimplicialComplex.simplyConnectedSpace_realization_of_isAcyclicMatching
    (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2)
    (boxMorseMatching n m) (isAcyclicMatching_boxMorseMatching n m)
    (not_isCritical_empty_boxMorseMatching n m) (d := 3) (by decide)
    fun γ ↦ (card_eq_four_of_criticalFace_boxMorseMatching γ).ge

/-- All higher singular homology groups `H_k((boxRipsComplex n m 2).Realization; ℤ)` vanish for
`k ≥ 2`, `k ≠ 3`. -/
theorem isZero_singularHomology_boxRipsComplex_two (n m : ℕ) :
    ∀ k : ℕ, 2 ≤ k → k ≠ 3 →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (boxRipsComplex n m 2).Realization)) :=
  AbstractSimplicialComplex.isZero_singularHomology_realization_of_isAcyclicMatching
    (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2)
    (boxMorseMatching n m) (isAcyclicMatching_boxMorseMatching n m)
    (not_isCritical_empty_boxMorseMatching n m) (d := 3)
    card_eq_four_of_criticalFace_boxMorseMatching

/-- `H_3((boxRipsComplex n m 2).Realization; ℤ)` is linearly isomorphic over `ℤ` to the free
abelian group generated by the critical 3-simplices of `boxMorseMatching n m`. -/
theorem nonempty_singularHomology_boxRipsComplex_two_linearEquiv (n m : ℕ) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (boxRipsComplex n m 2).Realization)) ≃ₗ[ℤ]
        ((boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m) →₀ ℤ)) :=
  AbstractSimplicialComplex.nonempty_singularHomology_realization_linearEquiv_of_isAcyclicMatching
    (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2)
    (boxMorseMatching n m) (isAcyclicMatching_boxMorseMatching n m)
    (not_isCritical_empty_boxMorseMatching n m) (d := 3) (by decide)
    card_eq_four_of_criticalFace_boxMorseMatching

/-- Retraction rank bound: for `3 ≤ n` and `3 ≤ m`, `boxMorseMatching n m` has at least
`(m - 2) ^ 3` critical faces. -/
theorem card_criticalFace_boxMorseMatching_ge {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (m - 2) ^ 3 ≤
      Nat.card ((boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m)) := by
  classical
  have hfin : ∀ d : ℕ, Finite ((boxRipsComplex d m 2).CriticalFace (boxMorseMatching d m)) :=
    fun d ↦ by
      have : Finite (boxRipsComplex d m 2).faces := (finite_faces_boxRipsComplex d m 2).to_subtype
      exact Finite.of_injective
        (fun γ : (boxRipsComplex d m 2).CriticalFace (boxMorseMatching d m) ↦
          (⟨γ.1, γ.2.1⟩ : (boxRipsComplex d m 2).faces))
        fun _ _ h ↦ Subtype.ext (congrArg (fun p : (boxRipsComplex d m 2).faces ↦ p.1) h)
  let : Fintype ((boxRipsComplex 3 m 2).CriticalFace (boxMorseMatching 3 m)) :=
    Fintype.ofFinite _
  let : Fintype ((boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m)) :=
    Fintype.ofFinite _
  obtain ⟨e₃⟩ := nonempty_singularHomology_boxRipsComplex_two_linearEquiv 3 m
  obtain ⟨eₙ⟩ := nonempty_singularHomology_boxRipsComplex_two_linearEquiv n m
  let H₃ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)
  let X₃ := TopCat.of (boxRipsComplex 3 m 2).Realization
  let Xₙ := TopCat.of (boxRipsComplex n m 2).Realization
  let fi : X₃ ⟶ Xₙ := TopCat.ofHom (boxRipsInclFromThree (m := m) hn).realizationMap
  let fr : Xₙ ⟶ X₃ := TopCat.ofHom (boxRipsRetractToThree (m := m) hn).realizationMap
  have hcomp : fi ≫ fr = 𝟙 X₃ :=
    TopCat.ext fun x ↦ leftInverse_realizationMap_boxRipsRetractToThree (m := m) hn x
  have hHcomp : H₃.map fi ≫ H₃.map fr = 𝟙 (H₃.obj X₃) := by
    rw [← H₃.map_comp, hcomp, H₃.map_id]
  have hinj_H : Function.Injective (H₃.map fi).hom := by
    refine Function.LeftInverse.injective (g := (H₃.map fr).hom) fun x ↦ ?_
    have h := congrArg (fun f : H₃.obj X₃ ⟶ H₃.obj X₃ ↦ f.hom x) hHcomp
    exact h
  let φ : ((boxRipsComplex 3 m 2).CriticalFace (boxMorseMatching 3 m) →₀ ℤ) →ₗ[ℤ]
      ((boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m) →₀ ℤ) :=
    eₙ.toLinearMap.comp ((H₃.map fi).hom.comp e₃.symm.toLinearMap)
  have hφ_inj : Function.Injective φ :=
    eₙ.injective.comp (hinj_H.comp e₃.symm.injective)
  have hrank := LinearMap.finrank_le_finrank_of_injective hφ_inj
  rw [Module.finrank_finsupp_self, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hrank
  exact (card_criticalFace_boxMorseMatching_three_ge hm).trans hrank

/-- `(boxRipsComplex n m 2).Realization` is homotopy equivalent to the wedge of
`Nat.card ((boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m))` copies of $S^3$. -/
theorem nonempty_homotopyEquiv_boxRipsComplex_two_sphereBouquet_natCard (n m : ℕ) :
    Nonempty ((boxRipsComplex n m 2).Realization ≃ₕ
      TopCat.sphereBouquet
        (Nat.card ((boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m))) 3) :=
  AbstractSimplicialComplex.nonempty_homotopyEquiv_sphereBouquet_natCard_of_isAcyclicMatching
    (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2)
    (boxMorseMatching n m) (isAcyclicMatching_boxMorseMatching n m)
    (not_isCritical_empty_boxMorseMatching n m) (d := 3) (by decide)
    card_eq_four_of_criticalFace_boxMorseMatching

/-- For `3 ≤ n` and `3 ≤ m`, `(boxRipsComplex n m 2).Realization` is homotopy equivalent to a
wedge of `ν` 3-spheres with `(m - 2) ^ 3 ≤ ν`. -/
theorem homotopyEquiv_boxRipsComplex_two_sphereBouquet_of_le {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∃ ν : ℕ, (m - 2) ^ 3 ≤ ν ∧
      Nonempty ((boxRipsComplex n m 2).Realization ≃ₕ TopCat.sphereBouquet ν 3) :=
  ⟨Nat.card ((boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m)),
    card_criticalFace_boxMorseMatching_ge hn hm,
    nonempty_homotopyEquiv_boxRipsComplex_two_sphereBouquet_natCard n m⟩

end Papers.arxiv_2511_04238

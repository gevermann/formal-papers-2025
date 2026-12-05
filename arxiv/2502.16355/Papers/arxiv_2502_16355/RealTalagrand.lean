module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.SubcubeModel
public import PaperLib.Analysis.BooleanFunction.DirectedGradient
public import PaperLib.Analysis.BooleanFunction.SensitivityPillars

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Real-Valued Directed Talagrand Inequality on the Boolean Hypercube

Formalization of Section 2.1 (`\label{sec:tal}` and `\label{sec:proof-tal}`) and the directed
isoperimetric ingredient of `\label{lem:far-case-reject}` from Chakrabarty, Chen, Ristic,
Seshadhri, and Waingarten (*Monotonicity Testing of High-Dimensional Distributions with Subcube
Conditioning*, `arXiv:2502.16355v1`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), because `BooleanFunction.directed_talagrand_sensitivity` in
`PaperLib.Analysis.BooleanFunction.SensitivityPillars` is itself proved under standard Lean
axioms:

1. **Affine rescaling invariance**: positive scaling and translation
   `y ↦ α * f y + β` (`0 ≤ α`) multiply both the average directed $\ell_2$ gradient and
   `BooleanFunction.distToMonotoneL1` by `α`, reducing arbitrary real-valued functions
   `f : (Fin n → Bool) → ℝ` to `[0, 1]`-valued functions via `y ↦ (2 * M + 1)⁻¹ * f y + 1 / 2`.
2. **Pointwise $\sqrt{\log n}$ thresholding gradient lemma**: for `f : (Fin n → Bool) → [0, 1]`
   and `x : Fin n → Bool`, sorting the `d ≤ n` negative-sensitive directional differences
   `a_0 ≥ ... ≥ a_{d-1} > 0` yields the exact decomposition
   `∫ t in [0, 1], √(negSensitivity (thresholdBool t f) x) = ∑ k, a k * (√(k + 1) - √k)`,
   which by Cauchy--Schwarz and `harmonic d ≤ 1 + log d` is bounded by
   `√(1 + log (max n 1)) * directedGradL2 f x` (and
   `√(1 + 1 / log 2) * √(log n) * directedGradL2 f x` for `2 ≤ n`).
3. **Real-valued directed Talagrand inequality**: combining the
   threshold-integral Boolean Talagrand inequality with the pointwise thresholding bound and
   affine rescaling gives `(realTalagrandConst / √(log n)) * distToMonotoneL1 f ≤ 2⁻ⁿ ∑ x,
   directedGradL2 f x` for all `2 ≤ n` and `f : (Fin n → Bool) → ℝ` (plus an all-`n` version).
4. **Distribution monotonicity corollary**: normalizing a nonnegative
   monotone $L^1$ minimizer shows `distToMonotonePMF p ≤ 2ⁿ * distToMonotoneL1 p.toProbDist`,
   yielding `(realTalagrandConst / 2) * (ε / √(log n)) ≤ ∑ x, directedGradL2 p.toProbDist x`
   for `ε`-far `p` and bridging to the support-guarded edge-tester gradient ratios.

## Main declarations

- `Papers.arxiv_2502_16355.directedGrad_affine`,
  `Papers.arxiv_2502_16355.directedGradL2_affine`,
  `Papers.arxiv_2502_16355.avgDirectedGradL2_affine`,
  `Papers.arxiv_2502_16355.distToMonotoneL1_affine`,
  `Papers.arxiv_2502_16355.directedGradL2_affine_mul_distToMonotoneL1`,
  `Papers.arxiv_2502_16355.directedGradL2_affine_div_distToMonotoneL1`,
  `Papers.arxiv_2502_16355.isoperimetric_of_unit_interval_bound`.
- `Papers.arxiv_2502_16355.exists_antitone_diff_setIntegral_sqrt_negSensitivity_thresholdBool`,
  `Papers.arxiv_2502_16355.setIntegral_sqrt_negSensitivity_thresholdBool_le_sqrt_log`,
  `Papers.arxiv_2502_16355.setIntegral_sqrt_negSensitivity_thresholdBool_le_of_one_le`,
  `Papers.arxiv_2502_16355.setIntegral_sqrt_negSensitivity_thresholdBool_le_of_two_le`.
- `Papers.arxiv_2502_16355.bool_directed_talagrand`,
  `Papers.arxiv_2502_16355.bry_threshold_distToMonotoneL1`,
  `Papers.arxiv_2502_16355.boolDirectedTalagrandConst`,
  `Papers.arxiv_2502_16355.boolDirectedTalagrandConst_pos`,
  `Papers.arxiv_2502_16355.boolDirectedTalagrandConst_le_one`,
  `Papers.arxiv_2502_16355.directedTalagrand_threshold_setIntegral`,
  `Papers.arxiv_2502_16355.realTalagrandConst`,
  `Papers.arxiv_2502_16355.realTalagrandConst_pos`,
  `Papers.arxiv_2502_16355.realTalagrand_unit_interval_all`,
  `Papers.arxiv_2502_16355.realTalagrand_all`,
  `Papers.arxiv_2502_16355.realTalagrand`,
  `Papers.arxiv_2502_16355.realTalagrand_inv_two_pow`.
- `Papers.arxiv_2502_16355.distToMonotonePMF_le_two_pow_mul_distToMonotoneL1`,
  `Papers.arxiv_2502_16355.div_two_mul_two_pow_le_distToMonotoneL1_of_isEpsFarFromMonotone`,
  `Papers.arxiv_2502_16355.sum_directedGradL2_ge_of_isEpsFarFromMonotone`,
  `Papers.arxiv_2502_16355.directedGradL2_toProbDist_eq_mul_sqrt_ratio`,
  `Papers.arxiv_2502_16355.sum_directedGradL2_toProbDist_eq_sum_support`,
  `Papers.arxiv_2502_16355.half_sum_directedGradL2_le_sum_edge_ratio`,
  `Papers.arxiv_2502_16355.sum_edge_ratio_ge_of_isEpsFarFromMonotone`.

## Source correspondence

- `intro.tex`:
  - `\label{thm:booliso}`: `bool_directed_talagrand`.
  - `\label{thm:l1-talagrand}`: `realTalagrand`, `realTalagrand_inv_two_pow`,
    `realTalagrand_all`.
- `testing-monotonicity.tex`:
  - `\label{thm:booliso}`: `bool_directed_talagrand`, `boolDirectedTalagrandConst`,
    `boolDirectedTalagrandConst_pos`, `boolDirectedTalagrandConst_le_one`,
    `directedTalagrand_threshold_setIntegral`.
  - `\label{lem:bry}`: `bry_threshold_distToMonotoneL1`.
  - `\label{cor:l1-tal}`: `distToMonotonePMF_le_two_pow_mul_distToMonotoneL1`,
    `div_two_mul_two_pow_le_distToMonotoneL1_of_isEpsFarFromMonotone`,
    `sum_directedGradL2_ge_of_isEpsFarFromMonotone`,
    `sum_directedGradL2_ge_of_isEpsFarFromMonotone_all`.
  - `\label{lem:far-case-reject}` (gradient ratio bridge):
    `directedGradL2_toProbDist_eq_mul_sqrt_ratio`,
    `sum_directedGradL2_toProbDist_eq_sum_support`, `half_pos_sub_div_le_div_add`,
    `half_sum_directedGradL2_le_sum_edge_ratio`, `sum_edge_ratio_ge_of_isEpsFarFromMonotone`.
  - `\label{clm:rescale}`: `directedGrad_affine`, `directedGradL2_affine`,
    `avgDirectedGradL2_affine`, `distToMonotoneL1_affine`,
    `directedGradL2_affine_mul_distToMonotoneL1`, `directedGradL2_affine_div_distToMonotoneL1`,
    `isoperimetric_of_unit_interval_bound`.
  - Pointwise $\sqrt{\log n}$ thresholding lemma (`testing-monotonicity.tex:239-291`):
    `exists_antitone_diff_setIntegral_sqrt_negSensitivity_thresholdBool`,
    `setIntegral_sqrt_negSensitivity_thresholdBool_le_sqrt_log`,
    `setIntegral_sqrt_negSensitivity_thresholdBool_le_of_one_le`,
    `setIntegral_sqrt_negSensitivity_thresholdBool_le_of_two_le`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2502_16355

private lemma card_fin_bool_cube (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-! ### 1. Affine Rescaling and Translation Invariance -/

/-- Nonnegative affine rescaling `y ↦ α * f y + β` scales `BooleanFunction.directedGrad` by `α`. -/
lemma directedGrad_affine {ι : Type*} (f : (ι → Bool) → ℝ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    (x : ι → Bool) (i : ι) :
    BooleanFunction.directedGrad (fun y ↦ α * f y + β) x i =
      α * BooleanFunction.directedGrad f x i := by
  rw [BooleanFunction.directedGrad_add_const (fun y ↦ α * f y) β x i,
    BooleanFunction.directedGrad_const_mul hα f x i]

/-- Nonnegative affine rescaling `y ↦ α * f y + β` scales `BooleanFunction.directedGradL2`
by `α`. -/
lemma directedGradL2_affine {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (β : ℝ) (x : ι → Bool) :
    BooleanFunction.directedGradL2 (fun y ↦ α * f y + β) x =
      α * BooleanFunction.directedGradL2 f x := by
  rw [BooleanFunction.directedGradL2_add_const (fun y ↦ α * f y) β x,
    BooleanFunction.directedGradL2_const_mul hα f x]

/-- Nonnegative affine rescaling scales the uniform hypercube average of `directedGradL2`
by `α`. -/
lemma avgDirectedGradL2_affine (n : ℕ) (f : (Fin n → Bool) → ℝ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 (fun y ↦ α * f y + β) x =
      α * (((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x) := by
  simp_rw [directedGradL2_affine f hα β]
  rw [← Finset.mul_sum, mul_left_comm]

/-- Nonnegative affine rescaling `y ↦ α * f y + β` scales `BooleanFunction.distToMonotoneL1`
by `α`. -/
lemma distToMonotoneL1_affine {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (β : ℝ) :
    BooleanFunction.distToMonotoneL1 (fun y ↦ α * f y + β) =
      α * BooleanFunction.distToMonotoneL1 f := by
  rw [BooleanFunction.distToMonotoneL1_add_const (fun y ↦ α * f y) β,
    BooleanFunction.distToMonotoneL1_const_mul hα f]

/-- Unconditional product form of Claim `\label{clm:rescale}`: the ratio between average
directed $\ell_2$ gradient and $L^1$ monotonicity distance is invariant under nonnegative affine
rescaling. -/
theorem directedGradL2_affine_mul_distToMonotoneL1 {n : ℕ} (f : (Fin n → Bool) → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    (((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 (fun y ↦ α * f y + β) x) *
      BooleanFunction.distToMonotoneL1 f =
    (((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x) *
      BooleanFunction.distToMonotoneL1 (fun y ↦ α * f y + β) := by
  rw [avgDirectedGradL2_affine n f hα β, distToMonotoneL1_affine f hα β]
  ring

/-- Ratio equality of Claim `\label{clm:rescale}` for positive scaling `0 < α`. -/
theorem directedGradL2_affine_div_distToMonotoneL1 {n : ℕ} (f : (Fin n → Bool) → ℝ)
    {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 (fun y ↦ α * f y + β) x) /
      BooleanFunction.distToMonotoneL1 (fun y ↦ α * f y + β) =
    (((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x) /
      BooleanFunction.distToMonotoneL1 f := by
  rw [avgDirectedGradL2_affine n f hα.le β, distToMonotoneL1_affine f hα.le β,
    mul_div_mul_left _ _ hα.ne']

/-- Reduction of any directed isoperimetric inequality from `[0, 1]`-valued functions to
arbitrary real-valued functions `f : (Fin n → Bool) → ℝ` via `y ↦ (2 * M + 1)⁻¹ * f y + 1 / 2`. -/
theorem isoperimetric_of_unit_interval_bound {n : ℕ} {C : ℝ}
    (hunit : ∀ g : (Fin n → Bool) → ℝ, (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      C * BooleanFunction.distToMonotoneL1 g ≤
        ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
          ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 g x)
    (f : (Fin n → Bool) → ℝ) :
    C * BooleanFunction.distToMonotoneL1 f ≤
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x := by
  let x₀ : Fin n → Bool := fun _ ↦ false
  let M : ℝ := Finset.univ.sup' ⟨x₀, Finset.mem_univ x₀⟩ (fun x ↦ |f x|)
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (f x₀)).trans (Finset.le_sup' (fun x ↦ |f x|) (Finset.mem_univ x₀))
  have hdenom_pos : 0 < 2 * M + 1 := by linarith
  let α : ℝ := (2 * M + 1)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hdenom_pos
  let g : (Fin n → Bool) → ℝ := fun x ↦ α * f x + 1 / 2
  have hg_unit : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    have habs : |f x| ≤ M := Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    have hmul_lo : α * (-M) ≤ α * f x := mul_le_mul_of_nonneg_left hlo hα_pos.le
    have hmul_hi : α * f x ≤ α * M := mul_le_mul_of_nonneg_left hhi hα_pos.le
    have hM_le : α * M ≤ 1 / 2 := by
      dsimp [α]; rw [inv_mul_eq_div, div_le_div_iff₀ hdenom_pos (by norm_num)]; linarith
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hbound := hunit g hg_unit
  rw [distToMonotoneL1_affine f hα_pos.le (1 / 2),
    avgDirectedGradL2_affine n f hα_pos.le (1 / 2), ← mul_assoc, mul_comm C α, mul_assoc] at hbound
  exact le_of_mul_le_mul_left hbound hα_pos

/-! ### 2. Pointwise $\sqrt{\log n}$ Thresholding Gradient Lemma -/

private lemma card_filter_le_fin {d : ℕ} (k : Fin d) :
    (Finset.univ.filter (fun j : Fin d ↦ j ≤ k)).card = k.1 + 1 := by
  let emb : Fin (k.1 + 1) ↪ Fin d :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have himg : Finset.univ.map emb = Finset.univ.filter (fun j : Fin d ↦ j ≤ k) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    refine ⟨?_, fun hjk ↦ ⟨⟨j.1, Nat.lt_succ_of_le hjk⟩, Fin.ext rfl⟩⟩
    rintro ⟨m, rfl⟩
    exact Nat.le_of_lt_succ m.2
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma integrableOn_and_setIntegral_finset_sum {κ : Type*} (s : Finset κ)
    (F : κ → ℝ → ℝ) (A : Set ℝ)
    (hF : ∀ k ∈ s, MeasureTheory.IntegrableOn (F k) A MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (fun t ↦ ∑ k ∈ s, F k t) A MeasureTheory.volume ∧
      (∫ t in A, ∑ k ∈ s, F k t) = ∑ k ∈ s, ∫ t in A, F k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    obtain ⟨hu_int, hu_eq⟩ := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have hj_int := hF j (Finset.mem_insert_self j u)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add hu_int, by rw [MeasureTheory.integral_add hj_int hu_int, hu_eq]⟩

private lemma sum_sub_mul_sqrt_eq_sum_mul_sub_sqrt {d : ℕ} (b : Fin (d + 1) → ℝ)
    (hlast : b (Fin.last d) = 0) :
    (∑ k : Fin d, (b k.castSucc - b k.succ) * Real.sqrt ((k.1 : ℝ) + 1)) =
      ∑ k : Fin d, b k.castSucc * (Real.sqrt ((k.1 : ℝ) + 1) - Real.sqrt (k.1 : ℝ)) := by
  have hall₁ := Fin.sum_univ_succ (fun j : Fin (d + 1) ↦ b j * Real.sqrt (j.1 : ℝ))
  have hall₂ := Fin.sum_univ_castSucc (fun j : Fin (d + 1) ↦ b j * Real.sqrt (j.1 : ℝ))
  have hshift : (∑ k : Fin d, b k.succ * Real.sqrt ((k.1 : ℝ) + 1)) =
      ∑ k : Fin d, b k.castSucc * Real.sqrt (k.1 : ℝ) := by
    have h0 : b 0 * Real.sqrt ((0 : Fin (d + 1)).1 : ℝ) = 0 := by simp
    have hL : b (Fin.last d) * Real.sqrt ((Fin.last d).1 : ℝ) = 0 := by simp [hlast]
    rw [h0, zero_add] at hall₁
    rw [hL, add_zero] at hall₂
    simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hall₁.symm.trans hall₂
  calc
    (∑ k : Fin d, (b k.castSucc - b k.succ) * Real.sqrt ((k.1 : ℝ) + 1))
        = (∑ k : Fin d, b k.castSucc * Real.sqrt ((k.1 : ℝ) + 1)) -
            (∑ k : Fin d, b k.succ * Real.sqrt ((k.1 : ℝ) + 1)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ sub_mul _ _ _
    _ = (∑ k : Fin d, b k.castSucc * Real.sqrt ((k.1 : ℝ) + 1)) -
          (∑ k : Fin d, b k.castSucc * Real.sqrt (k.1 : ℝ)) := by
          rw [hshift]
    _ = ∑ k : Fin d, b k.castSucc * (Real.sqrt ((k.1 : ℝ) + 1) - Real.sqrt (k.1 : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm

/-- Explicit decreasing-order difference decomposition of the thresholded directed gradient
integral at `x : Fin n → Bool` (`testing-monotonicity.tex:243-271`): ordering the `d ≤ n`
negative-sensitive directional differences in nonincreasing order `a_0 ≥ ... ≥ a_{d-1} > 0`
gives `∫ t in [0, 1], √(negSensitivity (thresholdBool t f) x) = ∑ k, a k * (√(k + 1) - √k)`. -/
theorem exists_antitone_diff_setIntegral_sqrt_negSensitivity_thresholdBool {n : ℕ}
    {f : (Fin n → Bool) → ℝ} (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    ∃ (d : ℕ) (a : Fin d → ℝ),
      d ≤ n ∧ Antitone a ∧ (∀ k : Fin d, 0 < a k) ∧
        (∑ k : Fin d, (a k) ^ 2 = (BooleanFunction.directedGradL2 f x) ^ 2) ∧
        (∫ t in Set.Icc (0 : ℝ) 1,
          Real.sqrt (BooleanFunction.negSensitivity
            (BooleanFunction.thresholdBool t f) x : ℝ)) =
          ∑ k : Fin d, a k * (Real.sqrt ((k.1 : ℝ) + 1) - Real.sqrt (k.1 : ℝ)) := by
  let S : Finset (Fin n) := BooleanFunction.orderNegSensitiveCoords f x
  let d : ℕ := S.card
  have hd_le : d ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let key : {i : Fin n // i ∈ S} → Lex (ℝ × Fin n) :=
    fun i ↦ toLex (f (BooleanFunction.flipCoord i.1 x), i.1)
  have hkey_inj : Function.Injective key := fun i₁ i₂ h ↦
    Subtype.ext (Prod.mk.inj (ofLex.injective h)).2
  let T : Finset (Lex (ℝ × Fin n)) := S.attach.image key
  have hT_card : T.card = d := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_attach]
  let emb : Fin d ↪o Lex (ℝ × Fin n) := T.orderEmbOfFin hT_card
  let idx : Fin d → Fin n := fun k ↦ (ofLex (emb k)).2
  have hval : ∀ k : Fin d, (ofLex (emb k)).1 = f (BooleanFunction.flipCoord (idx k) x) := by
    intro k
    have hmem : emb k ∈ T := Finset.orderEmbOfFin_mem T hT_card k
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have h1 : (ofLex (emb k)).1 = f (BooleanFunction.flipCoord i.1 x) :=
      congrArg Prod.fst (congrArg ofLex hi.symm)
    have h2 : idx k = i.1 := congrArg Prod.snd (congrArg ofLex hi.symm)
    rw [h1, h2]
  have hidx_mem : ∀ k : Fin d, idx k ∈ S := fun k ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hT_card k)
    have h2 : idx k = i.1 := congrArg Prod.snd (congrArg ofLex hi.symm)
    rw [h2]
    exact i.2
  have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦ emb.injective (ofLex.injective (by
    apply Prod.ext
    · rw [hval k₁, hval k₂, h]
    · exact h))
  have hidx_image : Finset.univ.image idx = S := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hi ↦ ?_⟩
    · rintro ⟨k, rfl⟩; exact hidx_mem k
    · have hiT : key ⟨i, hi⟩ ∈ (T : Set (Lex (ℝ × Fin n))) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem key (Finset.mem_attach S ⟨i, hi⟩))
      rw [← Finset.range_orderEmbOfFin T hT_card] at hiT
      obtain ⟨k, hk⟩ := Set.mem_range.mp hiT
      exact ⟨k, congrArg Prod.snd (congrArg ofLex hk)⟩
  have hy_mono : Monotone (fun k : Fin d ↦ f (BooleanFunction.flipCoord (idx k) x)) := by
    intro k₁ k₂ hk
    dsimp only
    have hlex : emb k₁ ≤ emb k₂ := emb.monotone hk
    rw [← hval k₁, ← hval k₂]
    rcases Prod.lex_def.mp hlex with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  let a : Fin d → ℝ := fun k ↦ f x - f (BooleanFunction.flipCoord (idx k) x)
  have ha_anti : Antitone a := fun k₁ k₂ hk ↦ sub_le_sub_left (hy_mono hk) (f x)
  have ha_pos : ∀ k : Fin d, 0 < a k := fun k ↦
    sub_pos.mpr (BooleanFunction.mem_orderNegSensitiveCoords_iff.mp (hidx_mem k)).2
  have ha_sq : ∑ k : Fin d, (a k) ^ 2 = (BooleanFunction.directedGradL2 f x) ^ 2 := by
    rw [BooleanFunction.directedGradL2_sq]
    have hfilter : (∑ i : Fin n, (BooleanFunction.directedGrad f x i) ^ 2) =
        ∑ i ∈ S, (f x - f (BooleanFunction.flipCoord i x)) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hxi, hlt⟩ := BooleanFunction.mem_orderNegSensitiveCoords_iff.mp hi
        rw [BooleanFunction.directedGrad_of_false f hxi, max_eq_left (sub_nonneg.mpr hlt.le)]
      · intro i _ hiS
        rw [BooleanFunction.directedGrad_apply]
        split_ifs with hxi
        · have hge : f x ≤ f (BooleanFunction.flipCoord i x) := by
            by_contra hlt; push Not at hlt
            exact hiS (BooleanFunction.mem_orderNegSensitiveCoords_iff.mpr ⟨hxi, hlt⟩)
          rw [max_eq_right (sub_nonpos.mpr hge), sq_eq_zero_iff]
        · simp
    rw [hfilter, ← hidx_image, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hidx_inj h)]
  let u : Fin (d + 1) → ℝ :=
    Fin.snoc (fun k : Fin d ↦ f (BooleanFunction.flipCoord (idx k) x)) (f x)
  have hu_Icc : ∀ j : Fin (d + 1), u j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [u] using hf x
    · simpa [u] using hf (BooleanFunction.flipCoord (idx k) x)
  have hu_mono : Monotone u := by
    intro i j
    refine Fin.lastCases ?_ (fun k₂ ↦ ?_) j
    · refine Fin.lastCases (fun _ ↦ le_rfl) (fun k₁ _ ↦ ?_) i
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last]
      exact (BooleanFunction.mem_orderNegSensitiveCoords_iff.mp (hidx_mem k₁)).2.le
    · refine Fin.lastCases (fun hij ↦ ?_) (fun k₁ hij ↦ ?_) i
      · exact False.elim (not_le_of_gt (Fin.castSucc_lt_last k₂) hij)
      · simp only [u, Fin.snoc_castSucc]
        exact hy_mono (Fin.castSucc_le_castSucc_iff.mp hij)
  have hpoint : ∀ t : ℝ,
      Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ) =
        ∑ k : Fin d, Set.indicator (Set.Ioc (u k.castSucc) (u k.succ))
          (fun _ ↦ Real.sqrt ((k.1 : ℝ) + 1)) t := by
    intro t
    have hcard_eq :
        BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x =
          (Finset.univ.filter (fun k : Fin d ↦ u k.castSucc < t ∧ t ≤ f x)).card := by
      have hset : BooleanFunction.negSensitiveCoords (BooleanFunction.thresholdBool t f) x =
          (Finset.univ.filter (fun k : Fin d ↦ u k.castSucc < t ∧ t ≤ f x)).image idx := by
        ext i
        simp only [BooleanFunction.mem_negSensitiveCoords_iff_eq,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, u, Fin.snoc_castSucc]
        refine ⟨?_, ?_⟩
        · rintro ⟨hxi, hfx, hfy⟩
          have hcond : f (BooleanFunction.flipCoord i x) < t ∧ t ≤ f x := by
            refine ⟨not_le.mp fun h ↦ ?_, BooleanFunction.thresholdBool_eq_true_iff.mp hfx⟩
            have htrue := BooleanFunction.thresholdBool_eq_true_iff.mpr h
            rw [hfy] at htrue; cases htrue
          have hiS : i ∈ S := BooleanFunction.mem_orderNegSensitiveCoords_iff.mpr
            ⟨hxi, hcond.1.trans_le hcond.2⟩
          rw [← hidx_image] at hiS
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hiS
          exact ⟨k, hcond, rfl⟩
        · rintro ⟨k, hcond, rfl⟩
          refine ⟨(BooleanFunction.mem_orderNegSensitiveCoords_iff.mp (hidx_mem k)).1,
            BooleanFunction.thresholdBool_eq_true_iff.mpr hcond.2, ?_⟩
          exact Bool.eq_false_iff.mpr
            (mt BooleanFunction.thresholdBool_eq_true_iff.mp (not_le.mpr hcond.1))
      rw [BooleanFunction.negSensitivity_def, hset, Finset.card_image_of_injective _ hidx_inj]
    rw [hcard_eq]
    by_cases ht0 : t ≤ u 0
    · have hemp : Finset.univ.filter (fun k : Fin d ↦ u k.castSucc < t ∧ t ≤ f x) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hlt
        exact False.elim (not_lt_of_ge (ht0.trans (hu_mono (Fin.zero_le k.castSucc))) hlt)
      rw [hemp, Finset.card_empty, Nat.cast_zero, Real.sqrt_zero]
      symm; refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _
      exact not_lt_of_ge (ht0.trans (hu_mono (Fin.zero_le k.castSucc))) hmem.1
    · push Not at ht0
      by_cases htfx : f x < t
      · have hemp : Finset.univ.filter (fun k : Fin d ↦ u k.castSucc < t ∧ t ≤ f x) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro _ hle; exact not_le_of_gt htfx hle
        rw [hemp, Finset.card_empty, Nat.cast_zero, Real.sqrt_zero]
        symm; refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _
        have hle_fx : u k.succ ≤ f x := by
          simpa [u] using hu_mono (Fin.le_last k.succ)
        exact not_lt_of_ge (hmem.2.trans hle_fx) htfx
      · push Not at htfx
        let A : Finset (Fin (d + 1)) := Finset.univ.filter (fun j : Fin (d + 1) ↦ u j < t)
        have hAne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht0⟩⟩
        let j₀ : Fin (d + 1) := A.max' hAne
        have hj₀_lt : u j₀ < t := (Finset.mem_filter.mp (A.max'_mem hAne)).2
        have hj₀_ne : j₀ ≠ Fin.last d := fun hlast ↦ by
          have hfx_eq : u (Fin.last d) = f x := by simp [u]
          exact not_lt_of_ge htfx (hfx_eq ▸ hlast ▸ hj₀_lt)
        obtain ⟨k₀, hk₀⟩ := Fin.exists_castSucc_eq.mpr hj₀_ne
        have hk₀_lt : u k₀.castSucc < t := hk₀ ▸ hj₀_lt
        have hk₀_le : t ≤ u k₀.succ := by
          by_contra hlt_succ; push Not at hlt_succ
          have hle_max : k₀.succ ≤ k₀.castSucc :=
            hk₀ ▸ A.le_max' k₀.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_succ⟩)
          exact not_lt_of_ge hle_max k₀.castSucc_lt_succ
        have hfil_eq : Finset.univ.filter (fun k : Fin d ↦ u k.castSucc < t ∧ t ≤ f x) =
            Finset.univ.filter (fun k : Fin d ↦ k ≤ k₀) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, htfx, and_true]
          refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
          · have hle_max : k.castSucc ≤ k₀.castSucc :=
              hk₀ ▸ A.le_max' k.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            exact Fin.castSucc_le_castSucc_iff.mp hle_max
          · exact (hu_mono (Fin.castSucc_le_castSucc_iff.mpr hle)).trans_lt hk₀_lt
        rw [hfil_eq, card_filter_le_fin k₀, Nat.cast_add, Nat.cast_one]
        have hind_k₀ : Set.indicator (Set.Ioc (u k₀.castSucc) (u k₀.succ))
            (fun _ ↦ Real.sqrt ((k₀.1 : ℝ) + 1)) t = Real.sqrt ((k₀.1 : ℝ) + 1) :=
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hk₀_lt, hk₀_le⟩)
            (fun _ ↦ Real.sqrt ((k₀.1 : ℝ) + 1))
        rw [← hind_k₀]
        symm
        refine Finset.sum_eq_single k₀ ?_ (fun habs ↦ (habs (Finset.mem_univ k₀)).elim)
        intro k _ hne
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        rcases lt_trichotomy k k₀ with hlt | rfl | hgt
        · have hle : k.succ ≤ k₀.castSucc := Nat.succ_le_of_lt hlt
          exact not_lt_of_ge (hmem.2.trans (hu_mono hle)) hk₀_lt
        · exact hne rfl
        · have hle : k₀.succ ≤ k.castSucc := Nat.succ_le_of_lt hgt
          exact not_lt_of_ge (hk₀_le.trans (hu_mono hle)) hmem.1
  have hint_pieces :
      (∫ t in Set.Icc (0 : ℝ) 1,
        ∑ k : Fin d, Set.indicator (Set.Ioc (u k.castSucc) (u k.succ))
          (fun _ ↦ Real.sqrt ((k.1 : ℝ) + 1)) t) =
      ∑ k : Fin d, (u k.succ - u k.castSucc) * Real.sqrt ((k.1 : ℝ) + 1) := by
    rw [(integrableOn_and_setIntegral_finset_sum Finset.univ
      (fun (k : Fin d) ↦ Set.indicator (Set.Ioc (u k.castSucc) (u k.succ))
        (fun _ ↦ Real.sqrt ((k.1 : ℝ) + 1)))
      (Set.Icc (0 : ℝ) 1) fun k _ ↦
        ((MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
          measurableSet_Ioc).integrableOn).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : Set.Ioc (u k.castSucc) (u k.succ) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨(hu_Icc k.castSucc).1.trans ht.1.le, ht.2.trans (hu_Icc k.succ).2⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub, MeasureTheory.setIntegral_const,
      Real.volume_real_Ioc_of_le (hu_mono k.castSucc_le_succ), smul_eq_mul]
  let b : Fin (d + 1) → ℝ := fun j ↦ u (Fin.last d) - u j
  have hb_last : b (Fin.last d) = 0 := sub_self _
  have hb_cast : ∀ k : Fin d, b k.castSucc = a k := fun k ↦ by
    simp [b, u, a]
  have hb_diff : ∀ k : Fin d, u k.succ - u k.castSucc = b k.castSucc - b k.succ := fun k ↦ by
    dsimp [b]; ring
  refine ⟨d, a, hd_le, ha_anti, ha_pos, ha_sq, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t _ ↦ hpoint t), hint_pieces]
  simp_rw [hb_diff]
  rw [sum_sub_mul_sqrt_eq_sum_mul_sub_sqrt b hb_last]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hb_cast k]

private lemma sq_sqrt_succ_sub_sqrt_le (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hprod : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
      (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hk1.le, Real.sq_sqrt hk0]
    ring
  have hdiff_eq : Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) =
      1 / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) :=
    eq_one_div_of_mul_eq_one_left hprod
  have hdiff_nonneg : 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hdiff_le : Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
    rw [hdiff_eq]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  calc
    (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) ^ 2
        ≤ (1 / Real.sqrt ((k : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    _ = ((k : ℝ) + 1)⁻¹ := by
          rw [one_div_pow, Real.sq_sqrt hk1.le, one_div]

private lemma sum_sq_sqrt_succ_sub_sqrt_le_one_add_log {d n : ℕ} (hdn : d ≤ n) :
    (∑ k : Fin d, (Real.sqrt ((k.1 : ℝ) + 1) - Real.sqrt (k.1 : ℝ)) ^ 2) ≤
      1 + Real.log (max (n : ℝ) 1) := by
  have hsum_inv : (∑ k : Fin d, ((k.1 : ℝ) + 1)⁻¹) = (harmonic d : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹)]
    have hq : (harmonic d : ℚ) = ∑ i ∈ Finset.range d, ((i + 1 : ℕ) : ℚ)⁻¹ := rfl
    have hr := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hr.symm
  have hharm : (harmonic d : ℝ) ≤ 1 + Real.log (max (n : ℝ) 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [harmonic_zero, Rat.cast_zero]
      have hlog : 0 ≤ Real.log (max (n : ℝ) 1) := Real.log_nonneg (le_max_right (n : ℝ) 1)
      linarith
    · have h1 := harmonic_le_one_add_log d
      have h2 : Real.log (d : ℝ) ≤ Real.log (max (n : ℝ) 1) :=
        Real.log_le_log (Nat.cast_pos.mpr hd_pos)
          ((Nat.cast_le.mpr hdn).trans (le_max_left (n : ℝ) 1))
      linarith
  exact (Finset.sum_le_sum fun k _ ↦ sq_sqrt_succ_sub_sqrt_le k.1).trans (hsum_inv.trans_le hharm)

/-- Pointwise $\sqrt{\log n}$ thresholding gradient bound for all `n : ℕ` and
`f : (Fin n → Bool) → [0, 1]`. -/
theorem setIntegral_sqrt_negSensitivity_thresholdBool_le_sqrt_log {n : ℕ}
    {f : (Fin n → Bool) → ℝ} (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    (∫ t in Set.Icc (0 : ℝ) 1,
      Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ)) ≤
      Real.sqrt (1 + Real.log (max (n : ℝ) 1)) * BooleanFunction.directedGradL2 f x := by
  obtain ⟨d, a, hdn, _, ha_pos, ha_sq, hint_eq⟩ :=
    exists_antitone_diff_setIntegral_sqrt_negSensitivity_thresholdBool hf x
  have hI_nonneg : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1,
      Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ) := by
    rw [hint_eq]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_pos k).le ?_
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hcs : (∫ t in Set.Icc (0 : ℝ) 1,
        Real.sqrt (BooleanFunction.negSensitivity
          (BooleanFunction.thresholdBool t f) x : ℝ)) ^ 2 ≤
      (BooleanFunction.directedGradL2 f x) ^ 2 * (1 + Real.log (max (n : ℝ) 1)) := by
    rw [hint_eq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
      (fun k : Fin d ↦ Real.sqrt ((k.1 : ℝ) + 1) - Real.sqrt (k.1 : ℝ))).trans ?_
    rw [ha_sq]
    exact mul_le_mul_of_nonneg_left (sum_sq_sqrt_succ_sub_sqrt_le_one_add_log hdn) (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hI_nonneg, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (BooleanFunction.directedGradL2_nonneg f x), mul_comm] at hsqrt
  exact hsqrt

/-- Pointwise thresholding gradient bound for `1 ≤ n`:
`∫ t in [0, 1], √(negSensitivity (thresholdBool t f) x) ≤ √(1 + log n) * directedGradL2 f x`. -/
theorem setIntegral_sqrt_negSensitivity_thresholdBool_le_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    (∫ t in Set.Icc (0 : ℝ) 1,
      Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ)) ≤
      Real.sqrt (1 + Real.log n) * BooleanFunction.directedGradL2 f x := by
  have h := setIntegral_sqrt_negSensitivity_thresholdBool_le_sqrt_log hf x
  rwa [max_eq_left (Nat.one_le_cast.mpr hn)] at h

/-- Pointwise thresholding gradient bound for `2 ≤ n` (`testing-monotonicity.tex:239-291`):
`∫ t in [0, 1], √(negSensitivity (thresholdBool t f) x) ≤
(√(1 + 1 / log 2) * √(log n)) * directedGradL2 f x`. -/
theorem setIntegral_sqrt_negSensitivity_thresholdBool_le_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    (∫ t in Set.Icc (0 : ℝ) 1,
      Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ)) ≤
      (Real.sqrt (1 + 1 / Real.log 2) * Real.sqrt (Real.log n)) *
        BooleanFunction.directedGradL2 f x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1 : 1 ≤ (1 / Real.log 2) * Real.log n := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2, one_mul]
    exact hlogn
  have hsum : 1 + Real.log n ≤ (1 + 1 / Real.log 2) * Real.log n := by linarith
  have hsqrt : Real.sqrt (1 + Real.log n) ≤
      Real.sqrt (1 + 1 / Real.log 2) * Real.sqrt (Real.log n) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsum
  exact (setIntegral_sqrt_negSensitivity_thresholdBool_le_of_one_le (by omega) hf x).trans
    (mul_le_mul_of_nonneg_right hsqrt (BooleanFunction.directedGradL2_nonneg f x))

/-! ### 3. Real-Valued Directed Talagrand Inequality -/

/-- **Theorem `\label{thm:booliso}`** (`intro.tex:121-124`, `testing-monotonicity.tex:111-114`):
Boolean directed Talagrand inequality of Khot--Minzer--Safra (2018) and
Pallavoor--Raskhodnikova--Waingarten (2022), recalled from
`BooleanFunction.directed_talagrand_sensitivity` (proved under standard Lean axioms). -/
theorem bool_directed_talagrand :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        c * BooleanFunction.monoDist f ≤
          BooleanFunction.cubeExpect
            (fun x ↦ Real.sqrt (BooleanFunction.negSensitivity f x : ℝ)) :=
  BooleanFunction.directed_talagrand_sensitivity

/-- **Lemma `\label{lem:bry}`** (Berman--Raskhodnikova--Yaroslavtsev 2014, Lemma 2.1;
`testing-monotonicity.tex:211-214`): for every `f : (Fin n → Bool) → [0, 1]`,
`distToMonotoneL1 f = ∫ t in [0, 1], monoDist (thresholdBool t f)`. -/
theorem bry_threshold_distToMonotoneL1 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    BooleanFunction.distToMonotoneL1 f =
      ∫ t in Set.Icc (0 : ℝ) 1,
        BooleanFunction.monoDist (BooleanFunction.thresholdBool t f) :=
  BooleanFunction.distToMonotoneL1_eq_setIntegral_thresholdBool hf

/-- Universal positive constant $C \in (0, 1]$ from the Khot--Minzer--Safra /
Pallavoor--Raskhodnikova--Waingarten Boolean directed Talagrand pillar
`BooleanFunction.directed_talagrand_sensitivity`. -/
noncomputable def boolDirectedTalagrandConst : ℝ :=
  Classical.choose BooleanFunction.directed_talagrand_sensitivity

/-- Definitional expansion of `boolDirectedTalagrandConst`. -/
lemma boolDirectedTalagrandConst_def :
    boolDirectedTalagrandConst =
      Classical.choose BooleanFunction.directed_talagrand_sensitivity := by rfl

/-- Positivity of `boolDirectedTalagrandConst`. -/
theorem boolDirectedTalagrandConst_pos : 0 < boolDirectedTalagrandConst :=
  (Classical.choose_spec BooleanFunction.directed_talagrand_sensitivity).1

/-- Sharpness upper bound `boolDirectedTalagrandConst ≤ 1` via
`BooleanFunction.directed_talagrand_const_le_one`. -/
theorem boolDirectedTalagrandConst_le_one : boolDirectedTalagrandConst ≤ 1 :=
  BooleanFunction.directed_talagrand_const_le_one (ι := Fin 1)
    ((Classical.choose_spec BooleanFunction.directed_talagrand_sensitivity).2 1)

/-- Threshold-integral directed Talagrand inequality on `[0, 1]`-valued functions: integrating
`BooleanFunction.directed_talagrand_sensitivity` over threshold slices `f_{\ge t}` yields
`boolDirectedTalagrandConst * distToMonotoneL1 f ≤ 2⁻ⁿ ∑ x, ∫ t in [0, 1], √(negSensitivity...)`.
-/
theorem directedTalagrand_threshold_setIntegral {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    boolDirectedTalagrandConst * BooleanFunction.distToMonotoneL1 f ≤
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) * ∑ x : Fin n → Bool,
        ∫ t in Set.Icc (0 : ℝ) 1,
          Real.sqrt (BooleanFunction.negSensitivity
            (BooleanFunction.thresholdBool t f) x : ℝ) := by
  rw [BooleanFunction.distToMonotoneL1_eq_setIntegral_thresholdBool hf]
  have hint_dist := BooleanFunction.integrableOn_monoDist_thresholdBool f
  have hint_grad : ∀ x : Fin n → Bool,
      IntegrableOn (fun t : ℝ ↦
        Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ))
        (Set.Icc 0 1) volume := fun x ↦
      BooleanFunction.integrableOn_sqrt_negSensitivity_thresholdBool f x
  obtain ⟨hsum_int, hsum_eq⟩ := integrableOn_and_setIntegral_finset_sum Finset.univ
    (fun (x : Fin n → Bool) t ↦
      Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ))
    (Set.Icc 0 1) fun x _ ↦ hint_grad x
  have hc_spec := (Classical.choose_spec BooleanFunction.directed_talagrand_sensitivity).2 n
  have hpt : ∀ t : ℝ, boolDirectedTalagrandConst *
      BooleanFunction.monoDist (BooleanFunction.thresholdBool t f) ≤
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) * ∑ x : Fin n → Bool,
        Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ) :=
    fun t ↦ by
      have h := hc_spec (BooleanFunction.thresholdBool t f)
      rw [BooleanFunction.cubeExpect_def, Fintype.card_fin, div_eq_inv_mul,
        Subsingleton.elim BooleanFunction.instFintypeBoolCube Pi.instFintype] at h
      simpa only [boolDirectedTalagrandConst_def, card_fin_bool_cube, Nat.cast_pow,
        Nat.cast_ofNat] using h
  have hmono_int : (∫ t in Set.Icc (0 : ℝ) 1,
        boolDirectedTalagrandConst *
          BooleanFunction.monoDist (BooleanFunction.thresholdBool t f)) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, Real.sqrt (BooleanFunction.negSensitivity
          (BooleanFunction.thresholdBool t f) x : ℝ) :=
    setIntegral_mono_on (hint_dist.const_mul _) (hsum_int.const_mul _) measurableSet_Icc
      fun t _ ↦ hpt t
  rw [integral_const_mul] at hmono_int
  have hpull : (∫ t in Set.Icc (0 : ℝ) 1, ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, Real.sqrt (BooleanFunction.negSensitivity
          (BooleanFunction.thresholdBool t f) x : ℝ)) =
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, ∫ t in Set.Icc (0 : ℝ) 1,
          Real.sqrt (BooleanFunction.negSensitivity
            (BooleanFunction.thresholdBool t f) x : ℝ) := by
    rw [integral_const_mul, hsum_eq]
  exact hmono_int.trans_eq hpull

/-- Universal constant `boolDirectedTalagrandConst / √(1 + 1 / log 2) > 0` in the real-valued
directed Talagrand inequality for `n ≥ 2`. -/
noncomputable def realTalagrandConst : ℝ :=
  boolDirectedTalagrandConst / Real.sqrt (1 + 1 / Real.log 2)

/-- Definitional expansion of `realTalagrandConst`. -/
lemma realTalagrandConst_def :
    realTalagrandConst =
      boolDirectedTalagrandConst / Real.sqrt (1 + 1 / Real.log 2) := by rfl

/-- Positivity of `realTalagrandConst`. -/
theorem realTalagrandConst_pos : 0 < realTalagrandConst := by
  rw [realTalagrandConst_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos boolDirectedTalagrandConst_pos (Real.sqrt_pos.mpr (by positivity))

/-- Real-valued directed Talagrand inequality on `[0, 1]`-valued functions for all `n : ℕ`. -/
theorem realTalagrand_unit_interval_all {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (boolDirectedTalagrandConst / Real.sqrt (1 + Real.log (max (n : ℝ) 1))) *
        BooleanFunction.distToMonotoneL1 f ≤
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x := by
  have hbase := directedTalagrand_threshold_setIntegral hf
  have hsum_le :
      (∑ x : Fin n → Bool,
        ∫ t in Set.Icc (0 : ℝ) 1,
          Real.sqrt (BooleanFunction.negSensitivity (BooleanFunction.thresholdBool t f) x : ℝ)) ≤
      Real.sqrt (1 + Real.log (max (n : ℝ) 1)) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦
      setIntegral_sqrt_negSensitivity_thresholdBool_le_sqrt_log hf x
  have hstep : boolDirectedTalagrandConst * BooleanFunction.distToMonotoneL1 f ≤
      (((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
          ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x) *
        Real.sqrt (1 + Real.log (max (n : ℝ) 1)) := by
    refine hbase.trans ?_
    rw [mul_comm _ (Real.sqrt _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hlog_nonneg : 0 ≤ Real.log (max (n : ℝ) 1) := Real.log_nonneg (le_max_right (n : ℝ) 1)
  have hsqrt_pos : 0 < Real.sqrt (1 + Real.log (max (n : ℝ) 1)) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]
  exact hstep

/-- Real-valued directed Talagrand inequality for all `n : ℕ` and arbitrary
`f : (Fin n → Bool) → ℝ`. -/
theorem realTalagrand_all (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (boolDirectedTalagrandConst / Real.sqrt (1 + Real.log (max (n : ℝ) 1))) *
        BooleanFunction.distToMonotoneL1 f ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x := by
  have h := isoperimetric_of_unit_interval_bound
    (fun g hg ↦ realTalagrand_unit_interval_all hg) f
  rwa [card_fin_bool_cube, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Theorem `\label{thm:l1-talagrand}`** (`intro.tex:64-69`, `testing-monotonicity.tex:293-303`):
for every `2 ≤ n` and every `f : (Fin n → Bool) → ℝ`,
`(realTalagrandConst / √(log n)) * distToMonotoneL1 f ≤ |{-1, 1}^n|⁻¹ * ∑ x, ‖∇⁻ f(x)‖₂`. -/
theorem realTalagrand {n : ℕ} (hn : 2 ≤ n) (f : (Fin n → Bool) → ℝ) :
    (realTalagrandConst / Real.sqrt (Real.log n)) * BooleanFunction.distToMonotoneL1 f ≤
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) *
        ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x := by
  have hall := realTalagrand_all n f
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ← card_fin_bool_cube n] at hall
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1 : 1 ≤ (1 / Real.log 2) * Real.log n := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2, one_mul]; exact hlogn
  have hsum : 1 + Real.log n ≤ (1 + 1 / Real.log 2) * Real.log n := by linarith
  have hsqrt_le : Real.sqrt (1 + Real.log (max (n : ℝ) 1)) ≤
      Real.sqrt (1 + 1 / Real.log 2) * Real.sqrt (Real.log n) := by
    rw [max_eq_left (Nat.one_le_cast.mpr (by omega)), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsum
  have hsqrt_pos : 0 < Real.sqrt (1 + Real.log (max (n : ℝ) 1)) := by
    rw [max_eq_left (Nat.one_le_cast.mpr (by omega))]
    exact Real.sqrt_pos.mpr (by linarith)
  have hconst_le : realTalagrandConst / Real.sqrt (Real.log n) ≤
      boolDirectedTalagrandConst / Real.sqrt (1 + Real.log (max (n : ℝ) 1)) := by
    rw [realTalagrandConst_def, div_div]
    exact div_le_div_of_nonneg_left boolDirectedTalagrandConst_pos.le
      hsqrt_pos hsqrt_le
  exact (mul_le_mul_of_nonneg_right hconst_le
    (BooleanFunction.distToMonotoneL1_nonneg f)).trans hall

/-- Theorem `\label{thm:l1-talagrand}` written with explicit `((2 : ℝ) ^ n)⁻¹` normalization. -/
theorem realTalagrand_inv_two_pow {n : ℕ} (hn : 2 ≤ n) (f : (Fin n → Bool) → ℝ) :
    (realTalagrandConst / Real.sqrt (Real.log n)) * BooleanFunction.distToMonotoneL1 f ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 f x := by
  have h := realTalagrand hn f
  rwa [card_fin_bool_cube, Nat.cast_pow, Nat.cast_ofNat] at h

/-! ### 4. Distribution Monotonicity Corollary and Edge-Tester Bridge -/

/-- Total variation distance from `p : PMF (Fin n → Bool)` to monotone distributions is at most
`2^n * distToMonotoneL1 p.toProbDist` (`testing-monotonicity.tex:128-142`). -/
theorem distToMonotonePMF_le_two_pow_mul_distToMonotoneL1 {n : ℕ} (p : PMF (Fin n → Bool)) :
    distToMonotonePMF p ≤ (2 : ℝ) ^ n * BooleanFunction.distToMonotoneL1 p.toProbDist := by
  obtain ⟨g, hg_mono, hg_nonneg, hdist⟩ :=
    BooleanFunction.exists_monotone_nonneg_distToMonotoneL1_eq (fun x ↦ p.toProbDist_nonneg x)
  rw [BooleanFunction.cubeExpect_def, Fintype.card_fin,
    Subsingleton.elim BooleanFunction.instFintypeBoolCube Pi.instFintype] at hdist
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_abs : (2 : ℝ) ^ n * BooleanFunction.distToMonotoneL1 p.toProbDist =
      ∑ x : Fin n → Bool, |p.toProbDist x - g x| := by
    rw [hdist, mul_div_cancel₀ _ htwo_pos.ne']
  rw [hsum_abs]
  let S : ℝ := ∑ x : Fin n → Bool, g x
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ hg_nonneg x
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hg0 : ∀ x : Fin n → Bool, g x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hg_nonneg y)).mp hS0.symm x (Finset.mem_univ x)
    have hsum1 : (∑ x : Fin n → Bool, |p.toProbDist x - g x|) = 1 := by
      simp_rw [hg0, sub_zero, abs_of_nonneg (p.toProbDist_nonneg _)]
      exact p.isProbDist_toProbDist.sum_eq_one
    rw [hsum1]
    exact distToMonotonePMF_le_one p
  · have hq_prob : ProbabilityTheory.IsProbDist (fun x : Fin n → Bool ↦ g x / S) := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun x ↦ div_nonneg (hg_nonneg x) hS_pos.le, ?_⟩
      rw [← Finset.sum_div]
      exact div_self hS_pos.ne'
    let q : PMF (Fin n → Bool) := hq_prob.toPMF
    have hq_apply : ∀ x, q.toProbDist x = g x / S := fun x ↦ by
      dsimp [q]
      exact ENNReal.toReal_ofReal (div_nonneg (hg_nonneg x) hS_pos.le)
    have hq_mono : IsMonotonePMF q := by
      rw [isMonotonePMF_iff]
      intro x y hxy
      rw [hq_apply x, hq_apply y]
      exact div_le_div_of_nonneg_right (hg_mono hxy) hS_pos.le
    refine (distToMonotonePMF_le_tvDistPMF p hq_mono).trans ?_
    rw [tvDistPMF_def]
    have htri : ∑ x : Fin n → Bool, |p.toProbDist x - q.toProbDist x| ≤
        (∑ x : Fin n → Bool, |p.toProbDist x - g x|) +
          (∑ x : Fin n → Bool, |g x - g x / S|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [hq_apply x, show p.toProbDist x - g x / S =
        (p.toProbDist x - g x) + (g x - g x / S) by ring]
      exact abs_add_le _ _
    have hnorm : ∑ x : Fin n → Bool, |g x - g x / S| = |S - 1| := by
      have hterm : ∀ x : Fin n → Bool, |g x - g x / S| = |1 - 1 / S| * g x := fun x ↦ by
        rw [show g x - g x / S = (1 - 1 / S) * g x by ring, abs_mul,
          abs_of_nonneg (hg_nonneg x)]
      simp_rw [hterm, ← Finset.mul_sum]
      change |1 - 1 / S| * S = |S - 1|
      rw [← abs_of_pos hS_pos, ← abs_mul, abs_of_pos hS_pos]
      congr 1; field_simp
    have hS_diff : |S - 1| ≤ ∑ x : Fin n → Bool, |p.toProbDist x - g x| := by
      have hp1 : (1 : ℝ) = ∑ x : Fin n → Bool, p.toProbDist x :=
        p.isProbDist_toProbDist.sum_eq_one.symm
      rw [hp1, show S - ∑ x : Fin n → Bool, p.toProbDist x =
        ∑ x : Fin n → Bool, (g x - p.toProbDist x) by dsimp [S]; rw [Finset.sum_sub_distrib]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun x _ ↦ abs_sub_comm _ _
    linarith

/-- Sharp $L^1$ monotonicity distance lower bound for `ε`-far distributions:
`ε / 2^n ≤ distToMonotoneL1 p.toProbDist`. -/
theorem div_two_pow_le_distToMonotoneL1_of_isEpsFarFromMonotone {n : ℕ} {ε : ℝ}
    {p : PMF (Fin n → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    ε / (2 : ℝ) ^ n ≤ BooleanFunction.distToMonotoneL1 p.toProbDist := by
  have h1 : ε ≤ distToMonotonePMF p := isEpsFarFromMonotone_iff_le_distToMonotonePMF.mp hfar
  have h2 := distToMonotonePMF_le_two_pow_mul_distToMonotoneL1 p
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Exact paper $L^1$ monotonicity distance lower bound (`testing-monotonicity.tex:141`):
`ε / (2 * 2^n) ≤ distToMonotoneL1 p.toProbDist` (valid for all `ε : ℝ`). -/
theorem div_two_mul_two_pow_le_distToMonotoneL1_of_isEpsFarFromMonotone {n : ℕ} {ε : ℝ}
    {p : PMF (Fin n → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    ε / (2 * (2 : ℝ) ^ n) ≤ BooleanFunction.distToMonotoneL1 p.toProbDist := by
  have h1 : ε ≤ distToMonotonePMF p := isEpsFarFromMonotone_iff_le_distToMonotonePMF.mp hfar
  have h2 : 0 ≤ distToMonotonePMF p := distToMonotonePMF_nonneg p
  have h3 := distToMonotonePMF_le_two_pow_mul_distToMonotoneL1 p
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Corollary `\label{cor:l1-tal}`** (`testing-monotonicity.tex:117-153`): if `p` is `ε`-far
from monotone and `2 ≤ n`, then
`(realTalagrandConst / 2) * (ε / √(log n)) ≤ ∑ x, directedGradL2 p.toProbDist x`. -/
theorem sum_directedGradL2_ge_of_isEpsFarFromMonotone {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    {p : PMF (Fin n → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    (realTalagrandConst / 2) * (ε / Real.sqrt (Real.log n)) ≤
      ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 p.toProbDist x := by
  have htal := realTalagrand_inv_two_pow hn p.toProbDist
  have hdist := div_two_mul_two_pow_le_distToMonotoneL1_of_isEpsFarFromMonotone hfar
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc_pos : 0 < realTalagrandConst / Real.sqrt (Real.log n) :=
    div_pos realTalagrandConst_pos (Real.sqrt_pos.mpr hlog_pos)
  have hmul : (realTalagrandConst / Real.sqrt (Real.log n)) * (ε / (2 * (2 : ℝ) ^ n)) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 p.toProbDist x :=
    (mul_le_mul_of_nonneg_left hdist hc_pos.le).trans htal
  have hmul2 := mul_le_mul_of_nonneg_left hmul htwo_pos.le
  rw [← mul_assoc ((2 : ℝ) ^ n) ((2 : ℝ) ^ n)⁻¹, mul_inv_cancel₀ htwo_pos.ne', one_mul] at hmul2
  refine le_trans ?_ hmul2
  have htwo_ne : (2 : ℝ) ^ n ≠ 0 := htwo_pos.ne'
  have hsqrt_ne : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
  refine le_of_eq ?_
  field_simp

/-- All-`n` version of Corollary `\label{cor:l1-tal}` valid for every `n : ℕ`. -/
theorem sum_directedGradL2_ge_of_isEpsFarFromMonotone_all (n : ℕ) {ε : ℝ}
    {p : PMF (Fin n → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    (boolDirectedTalagrandConst / 2) *
        (ε / Real.sqrt (1 + Real.log (max (n : ℝ) 1))) ≤
      ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 p.toProbDist x := by
  have htal := realTalagrand_all n p.toProbDist
  have hdist := div_two_mul_two_pow_le_distToMonotoneL1_of_isEpsFarFromMonotone hfar
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlog_nonneg : 0 ≤ Real.log (max (n : ℝ) 1) := Real.log_nonneg (le_max_right (n : ℝ) 1)
  have hsqrt_pos : 0 < Real.sqrt (1 + Real.log (max (n : ℝ) 1)) := Real.sqrt_pos.mpr (by linarith)
  have hc_pos : 0 < boolDirectedTalagrandConst /
      Real.sqrt (1 + Real.log (max (n : ℝ) 1)) :=
    div_pos boolDirectedTalagrandConst_pos hsqrt_pos
  have hmul : (boolDirectedTalagrandConst /
        Real.sqrt (1 + Real.log (max (n : ℝ) 1))) * (ε / (2 * (2 : ℝ) ^ n)) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 p.toProbDist x :=
    (mul_le_mul_of_nonneg_left hdist hc_pos.le).trans htal
  have hmul2 := mul_le_mul_of_nonneg_left hmul htwo_pos.le
  rw [← mul_assoc ((2 : ℝ) ^ n) ((2 : ℝ) ^ n)⁻¹, mul_inv_cancel₀ htwo_pos.ne', one_mul] at hmul2
  refine le_trans ?_ hmul2
  have htwo_ne : (2 : ℝ) ^ n ≠ 0 := htwo_pos.ne'
  have hsqrt_ne : Real.sqrt (1 + Real.log (max (n : ℝ) 1)) ≠ 0 := hsqrt_pos.ne'
  refine le_of_eq ?_
  field_simp

/-- Strict positivity of `p.toProbDist x` on `x ∈ p.support`. -/
lemma toProbDist_pos_of_mem_support {α : Type*} (p : PMF α) {x : α} (hx : x ∈ p.support) :
    0 < p.toProbDist x := by
  rw [PMF.toProbDist_apply]
  exact ENNReal.toReal_pos ((PMF.mem_support_iff p x).mp hx) (p.apply_ne_top x)

/-- Pointwise factor-out identity (`testing-monotonicity.tex:68`): for every `x : Fin n → Bool`,
`directedGradL2 p.toProbDist x` equals `p.toProbDist x` times the $\ell_2$ norm of the
relative upward violations `(p x - p (flipCoord i x))⁺ / p x` over `{i | x i = false}`. -/
theorem directedGradL2_toProbDist_eq_mul_sqrt_ratio {n : ℕ} (p : PMF (Fin n → Bool))
    (x : Fin n → Bool) :
    BooleanFunction.directedGradL2 p.toProbDist x =
      p.toProbDist x * Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false),
        (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
          p.toProbDist x) ^ 2) := by
  by_cases hx : x ∈ p.support
  · have hpx : 0 < p.toProbDist x := toProbDist_pos_of_mem_support p hx
    rw [BooleanFunction.directedGradL2_def]
    have hsum : (∑ i : Fin n, (BooleanFunction.directedGrad p.toProbDist x i) ^ 2) =
        (p.toProbDist x) ^ 2 *
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false),
            (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
              p.toProbDist x) ^ 2) := by
      have hterm : ∀ i : Fin n, (BooleanFunction.directedGrad p.toProbDist x i) ^ 2 =
          if x i = false then
            (p.toProbDist x) ^ 2 *
              (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
                p.toProbDist x) ^ 2
          else 0 := fun i ↦ by
        rw [BooleanFunction.directedGrad_apply]
        split_ifs with hxi
        · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hpx.ne')]
        · simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpx.le]
  · have hpx0 : p.toProbDist x = 0 := by
      rw [PMF.mem_support_iff, not_not] at hx
      rw [PMF.toProbDist_apply, hx, ENNReal.toReal_zero]
    rw [hpx0, zero_mul, BooleanFunction.directedGradL2_def]
    have hzero : (∑ i : Fin n, (BooleanFunction.directedGrad p.toProbDist x i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [BooleanFunction.directedGrad_apply]
      split_ifs with hxi
      · rw [hpx0, zero_sub, max_eq_right (neg_nonpos.mpr (p.toProbDist_nonneg _)), sq_eq_zero_iff]
      · simp
    rw [hzero, Real.sqrt_zero]

/-- Support-restricted expectation identity (`testing-monotonicity.tex:68`), avoiding any `0 / 0`
division outside `p.support`. -/
theorem sum_directedGradL2_toProbDist_eq_sum_support {n : ℕ} (p : PMF (Fin n → Bool)) :
    (∑ x : Fin n → Bool, BooleanFunction.directedGradL2 p.toProbDist x) =
      ∑ x ∈ @Finset.filter (Fin n → Bool) (fun x ↦ x ∈ p.support)
          (Classical.decPred _) Finset.univ,
        p.toProbDist x * Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false),
          (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
            p.toProbDist x) ^ 2) := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (fun x : Fin n → Bool ↦ x ∈ p.support)
    Finset.univ)]
  · refine Finset.sum_congr rfl fun x _ ↦ directedGradL2_toProbDist_eq_mul_sqrt_ratio p x
  · intro x _ hx_not
    have hx : x ∉ p.support := fun h ↦ hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    rw [directedGradL2_toProbDist_eq_mul_sqrt_ratio p x]
    have hpx0 : p.toProbDist x = 0 := by
      rw [PMF.mem_support_iff, not_not] at hx
      rw [PMF.toProbDist_apply, hx, ENNReal.toReal_zero]
    rw [hpx0, zero_mul]

/-- Coordinatewise half-factor bound (`testing-monotonicity.tex:70`): since
`p x - p (flipCoord i x) ≥ 0` implies `p x + p (flipCoord i x) ≤ 2 * p x`, we have
`(1 / 2) * ((p x - p (flipCoord i x))⁺ / p x) ≤
(p x - p (flipCoord i x))⁺ / (p x + p (flipCoord i x))`. -/
lemma half_pos_sub_div_le_div_add {n : ℕ} (p : PMF (Fin n → Bool))
    (x : Fin n → Bool) (i : Fin n) :
    (1 / 2 : ℝ) * (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
        p.toProbDist x) ≤
      max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
        (p.toProbDist x + p.toProbDist (BooleanFunction.flipCoord i x)) := by
  let a := p.toProbDist x
  let b := p.toProbDist (BooleanFunction.flipCoord i x)
  have ha : 0 ≤ a := p.toProbDist_nonneg x
  have hb : 0 ≤ b := p.toProbDist_nonneg (BooleanFunction.flipCoord i x)
  change (1 / 2 : ℝ) * (max (a - b) 0 / a) ≤ max (a - b) 0 / (a + b)
  rcases le_or_gt a b with hab | hab
  · have hmax : max (a - b) 0 = 0 := max_eq_right (sub_nonpos.mpr hab)
    simp [hmax]
  · have hmax : max (a - b) 0 = a - b := max_eq_left (sub_nonneg.mpr hab.le)
    rw [hmax, one_div_mul_eq_div, div_div, mul_comm]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by linarith) (by linarith)

/-- Expectation-level half-factor bridge (`testing-monotonicity.tex:70-73`):
`(1 / 2) * ∑ x, directedGradL2 p.toProbDist x` is bounded by the `p`-expectation of the
edge-tester $\ell_2$ gradient ratio. -/
theorem half_sum_directedGradL2_le_sum_edge_ratio {n : ℕ} (p : PMF (Fin n → Bool)) :
    (1 / 2 : ℝ) * ∑ x : Fin n → Bool, BooleanFunction.directedGradL2 p.toProbDist x ≤
      ∑ x : Fin n → Bool, p.toProbDist x *
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false),
          (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
            (p.toProbDist x + p.toProbDist (BooleanFunction.flipCoord i x))) ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [directedGradL2_toProbDist_eq_mul_sqrt_ratio p x, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (p.toProbDist_nonneg x)
  have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h14, ← Real.sqrt_mul (by norm_num), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hcoord := half_pos_sub_div_le_div_add p x i
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 / p.toProbDist x) :=
    mul_nonneg (by norm_num) (div_nonneg (le_max_right _ _) (p.toProbDist_nonneg x))
  calc
    (1 / 4 : ℝ) * (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
        p.toProbDist x) ^ 2
        = ((1 / 2 : ℝ) * (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
            p.toProbDist x)) ^ 2 := by ring
    _ ≤ (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
          (p.toProbDist x + p.toProbDist (BooleanFunction.flipCoord i x))) ^ 2 :=
        pow_le_pow_left₀ hnn hcoord 2

/-- Combined edge-tester lower bound (`\label{eq:exp1}` in `\label{lem:far-case-reject}`,
`testing-monotonicity.tex:72`): for `2 ≤ n` and `ε`-far `p`,
`(realTalagrandConst / 4) * (ε / √(log n))` lower-bounds the `p`-expectation of the edge-tester
$\ell_2$ gradient ratio written directly with `Function.update x i false` and
`Function.update x i true`. -/
theorem sum_edge_ratio_ge_of_isEpsFarFromMonotone {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    {p : PMF (Fin n → Bool)} (hfar : IsEpsFarFromMonotone ε p) :
    (realTalagrandConst / 4) * (ε / Real.sqrt (Real.log n)) ≤
      ∑ x : Fin n → Bool, p.toProbDist x *
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false),
          (max (p.toProbDist (Function.update x i false) -
            p.toProbDist (Function.update x i true)) 0 /
            (p.toProbDist (Function.update x i false) +
              p.toProbDist (Function.update x i true))) ^ 2) := by
  have h1 := sum_directedGradL2_ge_of_isEpsFarFromMonotone hn hfar
  have h2 := half_sum_directedGradL2_le_sum_edge_ratio p
  have hrew : (∑ x : Fin n → Bool, p.toProbDist x *
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false),
          (max (p.toProbDist x - p.toProbDist (BooleanFunction.flipCoord i x)) 0 /
            (p.toProbDist x + p.toProbDist (BooleanFunction.flipCoord i x))) ^ 2)) =
      ∑ x : Fin n → Bool, p.toProbDist x *
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false),
          (max (p.toProbDist (Function.update x i false) -
            p.toProbDist (Function.update x i true)) 0 /
            (p.toProbDist (Function.update x i false) +
              p.toProbDist (Function.update x i true))) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (p.toProbDist x * Real.sqrt ·) ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : x i = false := (Finset.mem_filter.mp hi).2
    have h0 : Function.update x i false = x := Function.update_eq_self_iff.mpr hxi.symm
    have h1' : Function.update x i true = BooleanFunction.flipCoord i x := by
      rw [BooleanFunction.flipCoord_def, hxi]; rfl
    rw [h0, h1']
  rw [← hrew]
  linarith

end Papers.arxiv_2502_16355

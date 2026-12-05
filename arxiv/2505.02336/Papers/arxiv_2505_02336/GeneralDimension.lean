module
/- Source paper attribution (adapted work):
   Adapted from Derong Kong, Beibei Sun, Zhiqiang Wang (https://arxiv.org/abs/2505.02336);
   copyright (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2505_02336/README.md. -/
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.MeasureTheory.Geometric.CompactDimension
public import PaperLib.Probability.Ergodic.SubadditiveCocycle
public import Papers.arxiv_2505_02336.Symbolic
import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
import PaperLib.Probability.Ergodic.KingmanSubadditive
/-!
# General Fractal Dimension Formulas, Ahlfors Regularity, and Constant-Hole Shifts
General Hausdorff, box-counting, and packing dimension formulas for `survivorSet b ω` and
`dynSurvivorSet b ω` (`arXiv:2505.02336`), ergodic Kingman dimension coincidence, exponential
word-count Ahlfors--David regularity criterion, and six-dimension evaluations for homogeneous Moran
sets (`m = 1`) and constant-hole shifts of finite type (`m ≥ 2`).
## Main declarations
* Hierarchy & Ahlfors bridge: `MovingHole.survivorSet_fractal_dimension_chain`,
  `MovingHole.isAhlforsDavidRegularSet_iff_of_isCompact`,
  `MovingHole.survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet`.
* Counting & general dimension formulas: `MovingHole.card_survivorWords_add_eq_entryL1Norm_prod`,
  `MovingHole.wordGrowthSeq`, `MovingHole.matrixGrowthSeq`, `MovingHole.lowerBoxDim_survivorSet`,
  `MovingHole.upperBoxDim_survivorSet`, `MovingHole.dimH_survivorSet_eq_lowerBoxDim`,
  `MovingHole.packingDim_survivorSet_eq_upperBoxDim`, `MovingHole.general_dimension_survivorSet`,
  `MovingHole.dimH_dynSurvivorSet`, `MovingHole.packingDim_dynSurvivorSet`.
* Ergodic, Ahlfors, Moran, & constant-hole SFT: `MovingHole.matrixLogCocycle`,
  `MovingHole.ae_tendsto_and_dimensions_eq_of_ergodic`, `MovingHole.ergodic_shift_dirac_const`,
  `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_bounds`,
  `MovingHole.isAhlforsDavidRegularSet_survivorSet_of_m_eq_one`,
  `MovingHole.isPrimitive_transitionMatrix`, `MovingHole.exists_pos_sum_pow_sum_transitionMatrix`,
  `MovingHole.isAhlforsDavidRegularSet_survivorSet_const`,
  `MovingHole.six_dimensions_survivorSet_const`.
## Source correspondence
- `Revision-Kong-Sun-Wang-2025.tex`: `\label{eq:fractal-dimension}`, `\label{rem:multifractal}`
  (i), `\label{prop:Ahlfors-regular}`.
## Formalization Notes None.
-/
@[expose] public section
open Bornology Filter MeasureTheory Metric Set
open ENNReal (ofReal)
open Finset (card_biUnion_le card_image_le mem_filter mem_univ mul_sum subset_univ sum_congr
  sum_const sum_le_sum sum_mul)
open Real (log)
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal Topology
namespace MovingHole
/-! ### 1. Six-dimension hierarchy and compact Ahlfors--David characterization -/
section HierarchyAndAhlforsBridge
variable {b m : ℕ}
/-- Six-dimension inequality chain on `survivorSet b ω` (`2 ≤ b`, `1 ≤ m`). -/
theorem survivorSet_fractal_dimension_chain (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    lowerDim (survivorSet b ω) ≤ dimH (survivorSet b ω) ∧
      dimH (survivorSet b ω) ≤ lowerBoxDim (survivorSet b ω) ∧
      dimH (survivorSet b ω) ≤ packingDim (survivorSet b ω) ∧
      lowerBoxDim (survivorSet b ω) ≤ upperBoxDim (survivorSet b ω) ∧
      packingDim (survivorSet b ω) ≤ upperBoxDim (survivorSet b ω) ∧
      upperBoxDim (survivorSet b ω) ≤ assouadDim (survivorSet b ω) :=
  (isCompact_survivorSet b ω).fractal_dimension_chain (survivorSet_nonempty hb hm ω)
/-- Six-dimension min/max inequality chain on `survivorSet b ω` (`2 ≤ b`, `1 ≤ m`). -/
theorem survivorSet_fractal_dimension_min_max_chain (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) : lowerDim (survivorSet b ω) ≤ dimH (survivorSet b ω) ∧
      dimH (survivorSet b ω) ≤ min (lowerBoxDim (survivorSet b ω)) (packingDim (survivorSet b ω)) ∧
      min (lowerBoxDim (survivorSet b ω)) (packingDim (survivorSet b ω)) ≤
        max (lowerBoxDim (survivorSet b ω)) (packingDim (survivorSet b ω)) ∧
      max (lowerBoxDim (survivorSet b ω)) (packingDim (survivorSet b ω)) ≤
        upperBoxDim (survivorSet b ω) ∧
      upperBoxDim (survivorSet b ω) ≤ assouadDim (survivorSet b ω) :=
  (isCompact_survivorSet b ω).fractal_dimension_min_max_chain (survivorSet_nonempty hb hm ω)
/-- On any nonempty compact `F ⊆ ℝ`, `IsAhlforsDavidRegularSet s F` is equivalent to `0 ≤ s`
together with closed-ball `μH[s]` bounds up to scale `1`. -/
theorem isAhlforsDavidRegularSet_iff_of_isCompact {s : ℝ} {F : Set ℝ}
    (hF : IsCompact F) (hne : F.Nonempty) : IsAhlforsDavidRegularSet s F ↔
      0 ≤ s ∧ ∃ c : ℝ, 1 ≤ c ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ x ∈ F,
        ofReal (c⁻¹ * r ^ s) ≤ μH[s] (F ∩ closedBall x r) ∧
          μH[s] (F ∩ closedBall x r) ≤ ofReal (c * r ^ s) := by
  constructor
  · rintro ⟨μ, c₁, c₂, R₀, hμ⟩
    obtain ⟨_, _, c₁', c₂', hrest⟩ :=
      hμ.hausdorffMeasure_pos_lt_top_and_restrict_one_of_isCompact hF hne
    let c : ℝ := max 1 (max c₁'⁻¹ c₂')
    have hc1 : 1 ≤ c := le_max_left _ _; have hc_pos : 0 < c := zero_lt_one.trans_le hc1
    have hcinv_le : c⁻¹ ≤ c₁' :=
      (inv_le_comm₀ hc_pos hrest.c₁_pos).mpr ((le_max_left _ _).trans (le_max_right _ _))
    have hc₂'_le : c₂' ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨hμ.nonneg_dim, c, hc1, fun r hr0 hr1 x hx ↦ ?_⟩
    have hr_enn : ofReal r < 1 := ENNReal.ofReal_lt_one.mpr hr1
    have hlo := hrest.le_measure_inter_closedBall hx hr0 hr_enn
    have hhi := hrest.measure_inter_closedBall_le hx hr0 hr_enn
    rw [Measure.restrict_eq_self (μ := μH[s]) inter_subset_left] at hlo hhi
    exact ⟨(ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hcinv_le (Real.rpow_nonneg hr0.le s))).trans hlo,
      hhi.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hc₂'_le (Real.rpow_nonneg hr0.le s)))⟩
  · rintro ⟨hs, c, hc1, hball⟩; have hc_pos : 0 < c := zero_lt_one.trans_le hc1
    have hreg : IsAhlforsRegularUpTo ((μH[s]).restrict F) s c⁻¹ c 1 F := by
      rw [isAhlforsRegularUpTo_iff]
      refine ⟨hs, inv_pos.mpr hc_pos, hc_pos, zero_lt_one, fun x hx r hr0 hr1 ↦ ?_⟩
      rw [Measure.restrict_eq_self (μ := μH[s]) inter_subset_left]
      exact hball r hr0 (ENNReal.ofReal_lt_one.mp hr1) x hx
    exact hreg.isUnifLocAhlforsRegularOn.isAhlforsDavidRegularSet
/-- Six-dimension coincidence on any nonempty compact Ahlfors--David `s`-regular subset of `ℝ`. -/
theorem six_dimensions_eq_of_isAhlforsDavidRegularSet_isCompact {s : ℝ} {F : Set ℝ}
    (h : IsAhlforsDavidRegularSet s F) (hF : IsCompact F) (hne : F.Nonempty) :
    lowerDim F = ofReal s ∧ dimH F = ofReal s ∧ lowerBoxDim F = ofReal s ∧
      packingDim F = ofReal s ∧ upperBoxDim F = ofReal s ∧ assouadDim F = ofReal s :=
  h.six_dimensions_eq_of_isBounded hne hF.isBounded
/-- Characterization of `IsAhlforsDavidRegularSet s (survivorSet b ω)` (`2 ≤ b`, `1 ≤ m`) via
closed-ball `μH[s]` bounds up to scale `1`. -/
theorem isAhlforsDavidRegularSet_survivorSet_iff (hb : 2 ≤ b) (hm : 1 ≤ m)
    (s : ℝ) (ω : ℕ → Fin m → Fin b) : IsAhlforsDavidRegularSet s (survivorSet b ω) ↔
      0 ≤ s ∧ ∃ c : ℝ, 1 ≤ c ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ x ∈ survivorSet b ω,
        ofReal (c⁻¹ * r ^ s) ≤ μH[s] (survivorSet b ω ∩ closedBall x r) ∧
          μH[s] (survivorSet b ω ∩ closedBall x r) ≤ ofReal (c * r ^ s) :=
  isAhlforsDavidRegularSet_iff_of_isCompact (isCompact_survivorSet b ω)
    (survivorSet_nonempty hb hm ω)
/-- Six-dimension coincidence on an `s`-Ahlfors--David regular `survivorSet b ω`. -/
theorem survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (hb : 2 ≤ b) (hm : 1 ≤ m)
    {s : ℝ} {ω : ℕ → Fin m → Fin b} (h : IsAhlforsDavidRegularSet s (survivorSet b ω)) :
    lowerDim (survivorSet b ω) = ofReal s ∧ dimH (survivorSet b ω) = ofReal s ∧
      lowerBoxDim (survivorSet b ω) = ofReal s ∧ packingDim (survivorSet b ω) = ofReal s ∧
      upperBoxDim (survivorSet b ω) = ofReal s ∧ assouadDim (survivorSet b ω) = ofReal s :=
  six_dimensions_eq_of_isAhlforsDavidRegularSet_isCompact h (isCompact_survivorSet b ω)
    (survivorSet_nonempty hb hm ω)
end HierarchyAndAhlforsBridge
/-! ### 2. Matrix-product `ℓ¹`-norm word counting -/
section MatrixCounting
variable {b m : ℕ}
private lemma list_prod_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {L : List (Matrix ι ι ℝ)}, (∀ M ∈ L, ∀ i j, 0 ≤ M i j) → ∀ i j, 0 ≤ L.prod i j
  | [], _, i, j => by rw [List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | M :: L, hL, i, j => by
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hL M List.mem_cons_self i k)
      (list_prod_nonneg (fun N hN ↦ hL N (List.mem_cons_of_mem M hN)) k j)
/-- Every entry of the length-`n` transition-matrix product along `ω` is nonnegative. -/
theorem prod_transitionMatrix_apply_nonneg (ω : ℕ → Fin m → Fin b) (n : ℕ)
    (u v : Fin (m - 1) → Fin b) :
    0 ≤ (List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod u v :=
  list_prod_nonneg (fun _ hM ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM; exact transitionMatrix_apply_nonneg (ω i.1)) u v
/-- For `1 ≤ m`, `((survivorWords ω (n + (m - 1))).card : ℝ)` equals the entrywise `ℓ¹` norm of
the length-`n` transition-matrix product along `ω`. -/
theorem card_survivorWords_add_eq_entryL1Norm_prod (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    ((survivorWords ω (n + (m - 1))).card : ℝ) =
      (List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod.entryL1Norm := by
  rw [card_survivorWords_eq_sum_prod hm ω n,
    Matrix.entryL1Norm_eq_sum_of_nonneg (prod_transitionMatrix_apply_nonneg ω n)]
/-- For `1 ≤ m` and `m - 1 ≤ k`, `((survivorWords ω k).card : ℝ)` equals the entrywise `ℓ¹` norm of
the length-`(k - (m - 1))` transition-matrix product along `ω`. -/
theorem card_survivorWords_eq_entryL1Norm_prod (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) {k : ℕ}
    (hk : m - 1 ≤ k) : ((survivorWords ω k).card : ℝ) =
      (List.ofFn fun i : Fin (k - (m - 1)) ↦ transitionMatrix (ω i.1)).prod.entryL1Norm := by
  rw [card_survivorWords_eq_sum_prod_of_le hm hk ω,
    Matrix.entryL1Norm_eq_sum_of_nonneg (prod_transitionMatrix_apply_nonneg ω _)]
/-- Two-sided exponential bounds on the `ℓ¹` norm of the length-`n` transition-matrix product. -/
theorem entryL1Norm_prod_transitionMatrix_bounds (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (n : ℕ) : ((b : ℝ) - 1) ^ (n + (m - 1)) ≤
        (List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod.entryL1Norm ∧
      (List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod.entryL1Norm ≤
        (b : ℝ) ^ (n + (m - 1)) := by
  rw [← card_survivorWords_add_eq_entryL1Norm_prod hm ω n]
  obtain ⟨hlo, hhi⟩ := card_survivorWords_bounds hm ω (n + (m - 1))
  have hb1 : (((b - 1 : ℕ) : ℝ) ^ (n + (m - 1))) = ((b : ℝ) - 1) ^ (n + (m - 1)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  exact ⟨hb1 ▸ by exact_mod_cast hlo, by exact_mod_cast hhi⟩
/-- Strict positivity of the `ℓ¹` norm of every transition-matrix product (`2 ≤ b`, `1 ≤ m`). -/
theorem entryL1Norm_prod_transitionMatrix_pos (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    0 < (List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod.entryL1Norm := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  exact zero_lt_one.trans_le ((one_le_pow₀ (by linarith)).trans
    (entryL1Norm_prod_transitionMatrix_bounds hb hm ω n).1)
end MatrixCounting
/-! ### 3. Word and matrix growth sequences and boundedness -/
section GrowthSequences
/-- Normalized logarithmic survivor-word growth sequence `log |Σ_n^ω| / (n log b)`. -/
noncomputable def wordGrowthSeq (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (n : ℕ) : ℝ :=
  log ((survivorWords ω n).card : ℝ) / ((n : ℝ) * log b)
theorem wordGrowthSeq_def (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    wordGrowthSeq b ω n = log ((survivorWords ω n).card : ℝ) / ((n : ℝ) * log b) := rfl
@[simp, grind =] theorem wordGrowthSeq_apply (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    wordGrowthSeq b ω n = log ((survivorWords ω n).card : ℝ) / ((n : ℝ) * log b) := rfl
/-- Normalized logarithmic matrix-product `ℓ¹` growth sequence. -/
noncomputable def matrixGrowthSeq (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (n : ℕ) : ℝ :=
  log ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm / ((n : ℝ) * log b)
theorem matrixGrowthSeq_def (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    matrixGrowthSeq b ω n =
      log ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm /
        ((n : ℝ) * log b) := rfl
@[simp, grind =] theorem matrixGrowthSeq_apply (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (n : ℕ) :
    matrixGrowthSeq b ω n =
      log ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm /
        ((n : ℝ) * log b) := rfl
/-- Pointwise bounds `log (b - 1) / log b ≤ wordGrowthSeq b ω n ≤ 1` (`2 ≤ b`, `1 ≤ m`, `1 ≤ n`). -/
theorem wordGrowthSeq_bounds {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b)
    {n : ℕ} (hn : 1 ≤ n) :
    log ((b : ℝ) - 1) / log b ≤ wordGrowthSeq b ω n ∧ wordGrowthSeq b ω n ≤ 1 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 < log b := Real.log_pos (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hden := mul_pos hn_pos hlogb
  obtain ⟨hlo, hhi⟩ := card_survivorWords_bounds hm ω n
  have hlo_r : ((b : ℝ) - 1) ^ n ≤ ((survivorWords ω n).card : ℝ) := by
    have hsub : (((b - 1 : ℕ) : ℝ) ^ n) = ((b : ℝ) - 1) ^ n := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    exact hsub ▸ by exact_mod_cast hlo
  have hpos_lo : 0 < ((b : ℝ) - 1) ^ n := pow_pos (by linarith) n
  rw [wordGrowthSeq_def]; refine ⟨?_, ?_⟩
  · have h := div_le_div_of_nonneg_right (Real.log_le_log hpos_lo hlo_r) hden.le
    rwa [Real.log_pow, mul_div_mul_left _ _ hn_pos.ne'] at h
  · have hhi_r : ((survivorWords ω n).card : ℝ) ≤ (b : ℝ) ^ n := by exact_mod_cast hhi
    have h := div_le_div_of_nonneg_right (Real.log_le_log (hpos_lo.trans_le hlo_r) hhi_r) hden.le
    rwa [Real.log_pow, div_self hden.ne'] at h
/-- Pointwise bounds `log (b - 1) / log b ≤ matrixGrowthSeq b ω n ≤ m` (`2 ≤ b`, `1 ≤ m`). -/
theorem matrixGrowthSeq_bounds {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b)
    {n : ℕ} (hn : 1 ≤ n) :
    log ((b : ℝ) - 1) / log b ≤ matrixGrowthSeq b ω n ∧ matrixGrowthSeq b ω n ≤ (m : ℝ) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 < log b := Real.log_pos (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hden := mul_pos hn_pos hlogb
  obtain ⟨hlo, hhi⟩ := entryL1Norm_prod_transitionMatrix_bounds hb hm ω n
  have hpow_le : ((b : ℝ) - 1) ^ n ≤ ((b : ℝ) - 1) ^ (n + (m - 1)) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_add_right n (m - 1))
  rw [matrixGrowthSeq_def]; refine ⟨?_, ?_⟩
  · have h := div_le_div_of_nonneg_right
      (Real.log_le_log (pow_pos (by linarith) n) (hpow_le.trans hlo)) hden.le
    rwa [Real.log_pow, mul_div_mul_left _ _ hn_pos.ne'] at h
  · refine (div_le_div_of_nonneg_right
      (Real.log_le_log (entryL1Norm_prod_transitionMatrix_pos hb hm ω n) hhi) hden.le).trans ?_
    rw [Real.log_pow, mul_div_mul_right _ _ hlogb.ne', div_le_iff₀ hn_pos]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast; rw [hm1]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
/-- `wordGrowthSeq b ω` is eventually bounded above and below (hence cobounded) along `atTop`. -/
theorem isBoundedUnder_wordGrowthSeq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    IsBoundedUnder (· ≤ ·) atTop (wordGrowthSeq b ω) ∧
      IsBoundedUnder (· ≥ ·) atTop (wordGrowthSeq b ω) ∧
      IsCoboundedUnder (· ≤ ·) atTop (wordGrowthSeq b ω) ∧
      IsCoboundedUnder (· ≥ ·) atTop (wordGrowthSeq b ω) := by
  have hle : IsBoundedUnder (· ≤ ·) atTop (wordGrowthSeq b ω) := isBoundedUnder_of_eventually_le
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (wordGrowthSeq_bounds hb hm ω hn).2)
  have hge : IsBoundedUnder (· ≥ ·) atTop (wordGrowthSeq b ω) := isBoundedUnder_of_eventually_ge
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (wordGrowthSeq_bounds hb hm ω hn).1)
  exact ⟨hle, hge, hge.isCoboundedUnder_le, hle.isCoboundedUnder_ge⟩
/-- `matrixGrowthSeq b ω` is eventually bounded above and below (hence cobounded) along `atTop`. -/
theorem isBoundedUnder_matrixGrowthSeq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    IsBoundedUnder (· ≤ ·) atTop (matrixGrowthSeq b ω) ∧
      IsBoundedUnder (· ≥ ·) atTop (matrixGrowthSeq b ω) ∧
      IsCoboundedUnder (· ≤ ·) atTop (matrixGrowthSeq b ω) ∧
      IsCoboundedUnder (· ≥ ·) atTop (matrixGrowthSeq b ω) := by
  have hle : IsBoundedUnder (· ≤ ·) atTop (matrixGrowthSeq b ω) := isBoundedUnder_of_eventually_le
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (matrixGrowthSeq_bounds hb hm ω hn).2)
  have hge : IsBoundedUnder (· ≥ ·) atTop (matrixGrowthSeq b ω) := isBoundedUnder_of_eventually_ge
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (matrixGrowthSeq_bounds hb hm ω hn).1)
  exact ⟨hle, hge, hge.isCoboundedUnder_le, hle.isCoboundedUnder_ge⟩
private lemma liminf_and_limsup_le_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (hu_hi : IsBoundedUnder (· ≤ ·) atTop u) (hv_lo : IsBoundedUnder (· ≥ ·) atTop v)
    (hdiff : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0)) :
    liminf v atTop ≤ liminf u atTop ∧ limsup v atTop ≤ limsup u atTop := by
  constructor
  · by_contra! hlt
    let c : ℝ := (liminf u atTop + liminf v atTop) / 2
    let δ : ℝ := (liminf v atTop - liminf u atTop) / 4
    have hev_v := eventually_lt_of_lt_liminf
      (show c + δ < liminf v atTop by dsimp [c, δ]; linarith) hv_lo
    have hev_d := hdiff.eventually (gt_mem_nhds (show 0 < δ by dsimp [δ]; linarith))
    have hle := le_liminf_of_le hu_hi.isCoboundedUnder_ge
      ((hev_v.and hev_d).mono fun _ ⟨hv_n, hd_n⟩ ↦ (by linarith : c ≤ _))
    dsimp [c] at hle; linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_u := eventually_lt_of_limsup_lt
      (show limsup u atTop < limsup u atTop + ε / 2 by linarith) hu_hi
    have hev_d := hdiff.eventually (gt_mem_nhds (half_pos hε))
    exact limsup_le_of_le hv_lo.isCoboundedUnder_le
      ((hev_u.and hev_d).mono fun _ ⟨hu_n, hd_n⟩ ↦ by linarith)
private lemma liminf_and_limsup_eq_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (hu_lo : IsBoundedUnder (· ≥ ·) atTop u) (hu_hi : IsBoundedUnder (· ≤ ·) atTop u)
    (hv_lo : IsBoundedUnder (· ≥ ·) atTop v) (hv_hi : IsBoundedUnder (· ≤ ·) atTop v)
    (hdiff : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0)) :
    liminf u atTop = liminf v atTop ∧ limsup u atTop = limsup v atTop := by
  have h1 := liminf_and_limsup_le_of_sub_tendsto_zero hu_hi hv_lo hdiff
  have h2 := liminf_and_limsup_le_of_sub_tendsto_zero hv_hi hu_lo
    (by simpa only [neg_sub, neg_zero] using hdiff.neg)
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩
/-- `matrixGrowthSeq b ω n - wordGrowthSeq b ω n → 0` as `n → ∞` (`2 ≤ b`, `1 ≤ m`). -/
theorem tendsto_matrixGrowthSeq_sub_wordGrowthSeq_zero {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    Tendsto (fun n ↦ matrixGrowthSeq b ω n - wordGrowthSeq b ω n) atTop (𝓝 0) := by
  have hlogb : 0 < log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have h0 : Tendsto (fun n : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((m - 1 : ℕ) : ℝ)
  refine squeeze_zero' ?_ ?_ h0 <;> filter_upwards [eventually_ge_atTop 1] with n hn
  · have hden : 0 < (n : ℝ) * log b := mul_pos (Nat.cast_pos.mpr hn) hlogb
    rw [matrixGrowthSeq_def, wordGrowthSeq_def, ← card_survivorWords_add_eq_entryL1Norm_prod hm ω n,
      ← sub_div]
    have hle : (survivorWords ω n).card ≤ (survivorWords ω (n + (m - 1))).card :=
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans
        (card_survivorWords_add_bounds hm ω n (m - 1)).1
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log
      (Nat.cast_pos.mpr (card_survivorWords_pos hb hm ω n)) (Nat.cast_le.mpr hle))) hden.le
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hden := mul_pos hn_pos hlogb
    rw [matrixGrowthSeq_def, wordGrowthSeq_def, ← card_survivorWords_add_eq_entryL1Norm_prod hm ω n,
      ← sub_div]
    have hhi : ((survivorWords ω (n + (m - 1))).card : ℝ) ≤
        (b : ℝ) ^ (m - 1) * ((survivorWords ω n).card : ℝ) := by
      exact_mod_cast (card_survivorWords_add_bounds hm ω n (m - 1)).2
    have hpos1 : (0 : ℝ) < (survivorWords ω (n + (m - 1))).card :=
      Nat.cast_pos.mpr (card_survivorWords_pos hb hm ω _)
    have hpos0 : (0 : ℝ) < (survivorWords ω n).card :=
      Nat.cast_pos.mpr (card_survivorWords_pos hb hm ω n)
    have h := Real.log_le_log hpos1 hhi
    rw [Real.log_mul (by positivity) hpos0.ne', Real.log_pow] at h
    exact (div_le_div_of_nonneg_right (by linarith) hden.le).trans_eq
      (mul_div_mul_right _ _ hlogb.ne')
/-- Asymptotic `liminf` coincidence between `wordGrowthSeq` and `matrixGrowthSeq`. -/
theorem liminf_wordGrowthSeq_eq_liminf_matrixGrowthSeq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    liminf (wordGrowthSeq b ω) atTop = liminf (matrixGrowthSeq b ω) atTop :=
  (liminf_and_limsup_eq_of_sub_tendsto_zero (isBoundedUnder_wordGrowthSeq hb hm ω).2.1
    (isBoundedUnder_wordGrowthSeq hb hm ω).1 (isBoundedUnder_matrixGrowthSeq hb hm ω).2.1
    (isBoundedUnder_matrixGrowthSeq hb hm ω).1
    (tendsto_matrixGrowthSeq_sub_wordGrowthSeq_zero hb hm ω)).1
/-- Asymptotic `limsup` coincidence between `wordGrowthSeq` and `matrixGrowthSeq`. -/
theorem limsup_wordGrowthSeq_eq_limsup_matrixGrowthSeq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    limsup (wordGrowthSeq b ω) atTop = limsup (matrixGrowthSeq b ω) atTop :=
  (liminf_and_limsup_eq_of_sub_tendsto_zero (isBoundedUnder_wordGrowthSeq hb hm ω).2.1
    (isBoundedUnder_wordGrowthSeq hb hm ω).1 (isBoundedUnder_matrixGrowthSeq hb hm ω).2.1
    (isBoundedUnder_matrixGrowthSeq hb hm ω).1
    (tendsto_matrixGrowthSeq_sub_wordGrowthSeq_zero hb hm ω)).2
/-- Universal bounds `log (b - 1) / log b ≤ liminf ≤ limsup ≤ 1` on `wordGrowthSeq b ω`. -/
theorem liminf_limsup_wordGrowthSeq_bounds {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) : log ((b : ℝ) - 1) / log b ≤ liminf (wordGrowthSeq b ω) atTop ∧
      liminf (wordGrowthSeq b ω) atTop ≤ limsup (wordGrowthSeq b ω) atTop ∧
      limsup (wordGrowthSeq b ω) atTop ≤ 1 :=
  ⟨le_liminf_of_le (isBoundedUnder_wordGrowthSeq hb hm ω).2.2.2
      ((eventually_ge_atTop 1).mono fun _ hn ↦ (wordGrowthSeq_bounds hb hm ω hn).1),
    liminf_le_limsup (isBoundedUnder_wordGrowthSeq hb hm ω).1
      (isBoundedUnder_wordGrowthSeq hb hm ω).2.1,
    limsup_le_of_le (isBoundedUnder_wordGrowthSeq hb hm ω).2.2.1
      ((eventually_ge_atTop 1).mono fun _ hn ↦ (wordGrowthSeq_bounds hb hm ω hn).2)⟩
end GrowthSequences
/-! ### 4. General dimension formulas -/
section GeneralDimension
variable {b m : ℕ}
private lemma ofReal_liminf_atTop {u : ℕ → ℝ}
    (h₁ : IsCoboundedUnder (· ≥ ·) atTop u) (h₂ : IsBoundedUnder (· ≥ ·) atTop u) :
    ofReal (liminf u atTop) = liminf (fun n ↦ ofReal (u n)) atTop := by
  refine le_antisymm ?_ ?_
  · rw [le_liminf_iff]; intro y hy; have hy_top : y ≠ ⊤ := (hy.trans_le le_top).ne
    have hy_lt : y.toReal < liminf u atTop :=
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (zero_le.trans_lt hy))).mp
        (by rwa [ENNReal.ofReal_toReal hy_top])
    filter_upwards [eventually_lt_of_lt_liminf hy_lt h₂] with n hn
    rw [← ENNReal.ofReal_toReal hy_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hn)).mpr hn
  · rw [liminf_le_iff]; intro y hy
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · exact (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top).frequently
    · have hy_pos : 0 < y.toReal := ENNReal.toReal_pos (zero_le.trans_lt hy).ne' hy_top
      have hlt : liminf u atTop < y.toReal := by
        by_contra! hge
        exact hy.not_ge (by simpa [ENNReal.ofReal_toReal hy_top] using ENNReal.ofReal_le_ofReal hge)
      refine (frequently_lt_of_liminf_lt h₁ hlt).mono fun n hn ↦ ?_
      rw [← ENNReal.ofReal_toReal hy_top]; exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mpr hn
private lemma nonempty_survivorSet_inter_basicInterval (hb : 2 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} {c : Fin k → Fin b} (hc : c ∈ survivorWords ω k) :
    (survivorSet b ω ∩ basicInterval b c).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := exists_mem_symbolicSurvivor_prefixWord hb hm hc
  exact ⟨baseProj b x, (survivorSet_eq_image_baseProj hb hm ω).symm ▸ ⟨x, hx, rfl⟩,
    baseProj_mem_basicInterval b x k⟩
private lemma coveringNumber_survivorSet_le (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) {ε : ℝ≥0} (hε : ((b : ℝ) ^ k)⁻¹ ≤ (ε : ℝ)) :
    coveringNumber ε (survivorSet b ω) ≤ (survivorWords ω k).card := by
  classical
  let f : {c : Fin k → Fin b // c ∈ survivorWords ω k} → ℝ :=
    fun c ↦ (nonempty_survivorSet_inter_basicInterval hb hm c.2).choose
  have hf_mem : ∀ c, f c ∈ survivorSet b ω ∧ f c ∈ basicInterval b c.1 :=
    fun c ↦ (nonempty_survivorSet_inter_basicInterval hb hm c.2).choose_spec
  let C : Finset ℝ := (survivorWords ω k).attach.image f
  have hC_sub : (C : Set ℝ) ⊆ survivorSet b ω := fun x hx ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨c, _, rfl⟩ := hx; exact (hf_mem c).1
  have hC_cov : IsCover ε (survivorSet b ω) (C : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]; intro y hy
    obtain ⟨c, hc, hyI⟩ := (mem_survivorSet_iff b ω y).mp hy k
    refine mem_iUnion₂.mpr ⟨f ⟨c, hc⟩, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem f (Finset.mem_attach _ ⟨c, hc⟩)), ?_⟩
    have hfI := (hf_mem ⟨c, hc⟩).2; rw [mem_basicInterval_iff] at hyI hfI
    rw [mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
  exact (hC_cov.coveringNumber_le_encard hC_sub).trans
    ((Set.encard_coe_eq_coe_finsetCard C).trans_le
      (by exact_mod_cast card_image_le.trans_eq Finset.card_attach))
private lemma half_card_le_packingNumber_of_inter_basicInterval {k : ℕ} (hb : 2 ≤ b)
    {A : Set ℝ} (W : Finset (Fin k → Fin b)) (hW : ∀ d ∈ W, (A ∩ basicInterval b d).Nonempty)
    {ε : ℝ≥0} (hε : (ε : ℝ) < (1 / 2 : ℝ) * ((b : ℝ) ^ k)⁻¹) :
    (((W.card + 1) / 2 : ℕ) : ℕ∞) ≤ packingNumber ε A := by
  classical
  refine le_trans ?_ (coveringNumber_le_packingNumber ε A)
  by_cases htop : coveringNumber ε A = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨C, _, hCfin, hCcov, hCenc⟩ := exists_set_encard_eq_coveringNumber htop
    rw [isCover_iff_subset_iUnion_closedBall] at hCcov; let F : Finset ℝ := hCfin.toFinset
    let fib : ℝ → Finset (Fin k → Fin b) := fun x ↦
      Finset.univ.filter fun d ↦ (closedBall x (ε : ℝ) ∩ basicInterval b d).Nonempty
    have hsub : W ⊆ F.biUnion fib := fun d hd ↦ by
      obtain ⟨y, hyA, hyI⟩ := hW d hd; obtain ⟨x, hxC, hyB⟩ := mem_iUnion₂.mp (hCcov hyA)
      exact Finset.mem_biUnion.mpr ⟨x, hCfin.mem_toFinset.mpr hxC,
        mem_filter.mpr ⟨mem_univ d, y, hyB, hyI⟩⟩
    have hfib_le : ∀ x ∈ F, (fib x).card ≤ 2 := fun x _ ↦
      card_filter_inter_basicInterval_le_two (by omega) (closedBall x (ε : ℝ)) fun u hu v hv ↦ by
        rw [mem_closedBall] at hu hv; have htri := dist_triangle u x v
        rw [dist_comm x v] at htri; linarith
    have hcard : W.card ≤ 2 * F.card := (Finset.card_le_card hsub).trans <|
      card_biUnion_le.trans <| (sum_le_sum hfib_le).trans_eq (by simp [mul_comm])
    exact (Nat.cast_le.mpr (show (W.card + 1) / 2 ≤ F.card by omega)).trans_eq
      (by rw [← Set.encard_coe_eq_coe_finsetCard F, hCfin.coe_toFinset, hCenc])
private noncomputable def scaleIdx (b : ℕ) (ρ : ℝ) : ℕ := ⌊(-log ρ) / log b⌋₊
private lemma scaleIdx_anti (hb : 2 ≤ b) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    scaleIdx b ρ₂ ≤ scaleIdx b ρ₁ :=
  Nat.floor_mono <| div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hρ₁ h12))
    (Real.log_pos (by exact_mod_cast (by omega : 1 < b))).le
private lemma scaleIdx_inv_pow (hb : 2 ≤ b) (n : ℕ) : scaleIdx b (((b : ℝ)⁻¹) ^ n) = n := by
  have hlogb : 0 < log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  rw [scaleIdx, Real.log_pow, Real.log_inv]
  have heq : -((n : ℝ) * -log b) / log b = (n : ℝ) := by field_simp [hlogb.ne']
  rw [heq, Nat.floor_natCast]
private lemma scaleIdx_spec (hb : 2 ≤ b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ((b : ℝ) ^ (scaleIdx b ρ + 1))⁻¹ < ρ ∧ ρ ≤ ((b : ℝ) ^ scaleIdx b ρ)⁻¹ := by
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlogb : 0 < log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hneg_pos : 0 < -log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hk_le : (scaleIdx b ρ : ℝ) ≤ (-log ρ) / log b := Nat.floor_le (by positivity)
  have hk_lt : (-log ρ) / log b < (scaleIdx b ρ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(Real.log_lt_log_iff (by positivity) hρ0).mp ?_,
    (Real.log_le_log_iff hρ0 (by positivity)).mp ?_⟩
  · rw [Real.log_inv, Real.log_pow]; push_cast; linarith [(div_lt_iff₀ hlogb).mp hk_lt]
  · rw [Real.log_inv, Real.log_pow]; linarith [(le_div_iff₀ hlogb).mp hk_le]
private lemma card_survivorWords_mono (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : (survivorWords ω k₁).card ≤ (survivorWords ω k₂).card := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans
    (card_survivorWords_add_bounds hm ω k₁ n).1
private lemma tendsto_half_card_log_diff (hb : 2 ≤ b) {M : ℕ → ℕ}
    (hM_pos : ∀ᶠ n in atTop, 1 ≤ M n) : Tendsto (fun n : ℕ ↦ log (M n : ℝ) / ((n : ℝ) * log b) -
      log (((M n + 1) / 2 : ℕ) : ℝ) / ((n : ℝ) * log b)) atTop (𝓝 0) := by
  have hlogb : 0 < log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have h0 : Tendsto (fun n : ℕ ↦ log 2 / ((n : ℝ) * log b)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const hlogb tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ h0 <;> filter_upwards [hM_pos, eventually_ge_atTop 1] with n hnM hn1
  · rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (by omega)))) (mul_pos (Nat.cast_pos.mpr hn1) hlogb).le
  · rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ (mul_pos (Nat.cast_pos.mpr hn1) hlogb).le
    have hle : (M n : ℝ) ≤ 2 * (((M n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show M n ≤ 2 * ((M n + 1) / 2) by omega)
    have hpos_half : (0 : ℝ) < ((M n + 1) / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hnM) hle
    rw [Real.log_mul two_ne_zero hpos_half.ne'] at hlog; linarith
private lemma boxDim_survivorSet_aux (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    lowerBoxDim (survivorSet b ω) = ofReal (liminf (wordGrowthSeq b ω) atTop) ∧
      upperBoxDim (survivorSet b ω) = ofReal (limsup (wordGrowthSeq b ω) atTop) := by
  have hb_pos : (0 : ℝ) < b := by positivity
  have hr0 : 0 < (b : ℝ)⁻¹ := inv_pos.mpr hb_pos
  have hr1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hlog_inv : -log ((b : ℝ)⁻¹) = log b := by rw [Real.log_inv, neg_neg]
  let N : ℝ → ℕ := fun ρ ↦ (survivorWords ω (scaleIdx b ρ)).card
  let N' : ℝ → ℕ := fun ρ ↦ (N ρ + 1) / 2
  have hN_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N ρ₂ ≤ N ρ₁ :=
    fun _ _ hρ₁ h12 _ ↦ card_survivorWords_mono hb hm ω (scaleIdx_anti hb hρ₁ h12)
  have hN'_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N' ρ₂ ≤ N' ρ₁ :=
    fun _ _ hρ₁ h12 hρ₂ ↦ Nat.div_le_div_right (Nat.add_le_add_right (hN_anti hρ₁ h12 hρ₂) 1)
  have hcov : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      coveringNumber (Real.toNNReal ((b : ℝ) * ρ)) (survivorSet b ω) ≤ N ρ := by
    rintro ρ ⟨hρ0, hρ1⟩; have hgt := (scaleIdx_spec hb hρ0 hρ1).1
    have hle : ((b : ℝ) ^ scaleIdx b ρ)⁻¹ ≤ (Real.toNNReal ((b : ℝ) * ρ) : ℝ) := by
      rw [Real.coe_toNNReal _ (mul_pos hb_pos hρ0).le]; rw [pow_succ', mul_inv] at hgt
      have hmul := mul_lt_mul_of_pos_left hgt hb_pos
      rw [mul_inv_cancel_left₀ hb_pos.ne'] at hmul; exact hmul.le
    exact coveringNumber_survivorSet_le hb hm ω (scaleIdx b ρ) hle
  have hpack : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (N' ρ : ℕ∞) ≤ packingNumber (Real.toNNReal ((1 / 3 : ℝ) * ρ)) (survivorSet b ω) := by
    rintro ρ ⟨hρ0, hρ1⟩; have hle := (scaleIdx_spec hb hρ0 hρ1).2
    have hlt : (Real.toNNReal ((1 / 3 : ℝ) * ρ) : ℝ) <
        (1 / 2 : ℝ) * ((b : ℝ) ^ scaleIdx b ρ)⁻¹ := by
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith [show 0 < ((b : ℝ) ^ scaleIdx b ρ)⁻¹ by positivity]
    exact half_card_le_packingNumber_of_inter_basicInterval hb (survivorWords ω (scaleIdx b ρ))
      (fun _ hd ↦ nonempty_survivorSet_inter_basicInterval hb hm hd) hlt
  let halfSeq : ℕ → ℝ := fun n ↦
    log ((((survivorWords ω n).card + 1) / 2 : ℕ) : ℝ) / ((n : ℝ) * log b)
  have hwb := isBoundedUnder_wordGrowthSeq hb hm ω
  have hhalf_lo : IsBoundedUnder (· ≥ ·) atTop halfSeq :=
    isBoundedUnder_of_eventually_ge ((eventually_ge_atTop 1).mono fun _ _ ↦ by
      dsimp [halfSeq]; positivity)
  have hhalf_hi : IsBoundedUnder (· ≤ ·) atTop halfSeq :=
    hwb.1.mono_le ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hlogb : 0 < log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
      have hpos : 1 ≤ (survivorWords ω n).card := card_survivorWords_pos hb hm ω n
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
        (mul_pos (Nat.cast_pos.mpr hn) hlogb).le)
  have heq_both := liminf_and_limsup_eq_of_sub_tendsto_zero hhalf_lo hhalf_hi hwb.2.1 hwb.1
    (tendsto_half_card_log_diff hb (Eventually.of_forall fun n ↦ card_survivorWords_pos hb hm ω n))
  have hN_pow : (fun n : ℕ ↦ ofReal
      (log (N (((b : ℝ)⁻¹) ^ n) : ℝ) / ((n : ℝ) * (-log ((b : ℝ)⁻¹))))) =
      fun n ↦ ofReal (wordGrowthSeq b ω n) := by
    ext n; dsimp only [N, wordGrowthSeq_def]; rw [scaleIdx_inv_pow hb n, hlog_inv]
  have hN'_pow : (fun n : ℕ ↦ ofReal
      (log (N' (((b : ℝ)⁻¹) ^ n) : ℝ) / ((n : ℝ) * (-log ((b : ℝ)⁻¹))))) =
      fun n ↦ ofReal (halfSeq n) := by
    ext n; dsimp only [N', N, halfSeq]; rw [scaleIdx_inv_pow hb n, hlog_inv]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [ofReal_liminf_atTop hwb.2.2.2 hwb.2.1, ← hN_pow,
      ← liminf_log_div_neg_log_eq_liminf_pow hr0 hr1 hN_anti]
    exact lowerBoxDim_le_liminf_log_div_neg_log (isCompact_survivorSet b ω).isBounded
      hb_pos zero_lt_one hcov
  · rw [← heq_both.1, ofReal_liminf_atTop hhalf_hi.isCoboundedUnder_ge hhalf_lo, ← hN'_pow,
      ← liminf_log_div_neg_log_eq_liminf_pow hr0 hr1 hN'_anti]
    exact liminf_log_div_neg_log_le_lowerBoxDim (by norm_num) zero_lt_one hpack
  · rw [ENNReal.ofReal_limsup hwb.2.2.1 hwb.1, ← hN_pow,
      ← limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hN_anti]
    exact upperBoxDim_le_limsup_log_div_neg_log (isCompact_survivorSet b ω).isBounded
      hb_pos zero_lt_one hcov
  · rw [← heq_both.2, ENNReal.ofReal_limsup hhalf_lo.isCoboundedUnder_le hhalf_hi, ← hN'_pow,
      ← limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hN'_anti]
    exact limsup_log_div_neg_log_le_upperBoxDim (by norm_num) zero_lt_one hpack
/-- Lower box-counting dimension formula for `survivorSet b ω` (`2 ≤ b`, `1 ≤ m`). -/
theorem lowerBoxDim_survivorSet (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    lowerBoxDim (survivorSet b ω) = ofReal (liminf (wordGrowthSeq b ω) atTop) :=
  (boxDim_survivorSet_aux hb hm ω).1
/-- Upper box-counting dimension formula for `survivorSet b ω` (`2 ≤ b`, `1 ≤ m`). -/
theorem upperBoxDim_survivorSet (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    upperBoxDim (survivorSet b ω) = ofReal (limsup (wordGrowthSeq b ω) atTop) :=
  (boxDim_survivorSet_aux hb hm ω).2
private lemma inv_pow_rpow_eq {x : ℝ} (hx : 0 < x) (k : ℕ) (t : ℝ) :
    (((x ^ k)⁻¹) ^ t) = (((x ^ t) ^ k)⁻¹) := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    mul_comm, Real.rpow_mul hx.le, Real.rpow_natCast]
private lemma exists_inv_pow_bracket {k₀ : ℕ} (hb : 2 ≤ b) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < ((b : ℝ) ^ k₀)⁻¹) :
    ∃ k : ℕ, k₀ ≤ k ∧ ((b : ℝ) ^ (k + 1))⁻¹ ≤ r ∧ r < ((b : ℝ) ^ k)⁻¹ := by
  classical
  have hb_inv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hlim : Tendsto (fun k : ℕ ↦ ((b : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb_inv_lt1
  have hex : ∃ K : ℕ, ((b : ℝ) ^ K)⁻¹ ≤ r :=
    let ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hr0)).exists; ⟨K, hK.le⟩
  let K : ℕ := Nat.find hex; have hK_le : ((b : ℝ) ^ K)⁻¹ ≤ r := Nat.find_spec hex
  have hk₀_lt_K : k₀ < K := by
    by_contra! hle
    linarith [inv_anti₀ (by positivity) (pow_le_pow_right₀
      (by exact_mod_cast (by omega : 1 ≤ b) : (1 : ℝ) ≤ b) hle)]
  exact ⟨K - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hK_le,
    not_le.mp (Nat.find_min hex (by omega))⟩
private lemma exists_thickening_rpow_aux {d η B t : ℝ} (ht : 0 ≤ t) (hη : 0 < η) (hB : 0 < B) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ) ≤ B ∧ (d + 2 * (ρ : ℝ)) ^ t ≤ d ^ t + η := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (d + 2 * x) ^ t) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr ht).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
  let ρr : ℝ := min (δ / 2) B; have hρr : 0 < ρr := lt_min (half_pos hδ_pos) hB
  refine ⟨Real.toNNReal ρr, Real.toNNReal_pos.mpr hρr,
    by rw [Real.coe_toNNReal _ hρr.le]; exact min_le_right _ _, ?_⟩
  rw [Real.coe_toNNReal _ hρr.le]
  have hd0 := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρr]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  rw [mul_zero, add_zero, Real.dist_eq, abs_lt] at hd0; linarith [hd0.2]
private lemma card_filter_wordSubword_eq_ext {k₀ K : ℕ} [DecidableEq (Fin k₀ → Fin b)]
    (ω : ℕ → Fin m → Fin b) (c : Fin k₀ → Fin b) (hk : 0 + k₀ ≤ K) :
    ((survivorWords ω K).filter fun w ↦ wordSubword w 0 k₀ hk = c).card =
      (survivorWordsExt ω c (K - k₀)).card := by
  symm; refine Finset.card_bij (fun e _ i ↦ wordAppend c e ⟨i.1, by omega⟩) ?_ ?_ ?_
  · intro e he; rw [mem_survivorWordsExt_iff] at he
    refine mem_filter.mpr ⟨(mem_survivorWords_iff ω _).mpr fun r hr ↦ ?_,
      funext fun j ↦ by simp only [wordSubword_apply, zero_add]; exact wordAppend_apply_lt c e j.2⟩
    rw [show wordSubword (fun i : Fin K ↦ wordAppend c e ⟨i.1, by omega⟩) r m hr =
        wordSubword (wordAppend c e) r m (by omega) from funext fun _ ↦ rfl]
    exact (mem_survivorWords_iff ω _).mp he r (by omega)
  · intro e₁ _ e₂ _ heq; funext j
    have hv := congr_fun heq ⟨k₀ + j.1, by omega⟩
    have h1 := wordAppend_apply_ge c e₁ (Nat.le_add_right k₀ j.1) (by omega)
    have h2 := wordAppend_apply_ge c e₂ (Nat.le_add_right k₀ j.1) (by omega)
    change wordAppend c e₁ ⟨k₀ + j.1, _⟩ = wordAppend c e₂ ⟨k₀ + j.1, _⟩ at hv; rw [h1, h2] at hv
    exact (congrArg e₁ (Fin.ext (by dsimp; omega))).symm.trans
      (hv.trans (congrArg e₂ (Fin.ext (by dsimp; omega))))
  · intro w hw; rw [mem_filter] at hw
    have hrestore : ∀ (i : ℕ) (hi1 : i < k₀ + (K - k₀)) (hi2 : i < K),
        wordAppend c (wordSubword w k₀ (K - k₀) (by omega)) ⟨i, hi1⟩ = w ⟨i, hi2⟩ := by
      intro i hi1 hi2; by_cases hlt : i < k₀
      · rw [wordAppend_apply_lt _ _ hlt, ← hw.2]; simp [wordSubword_apply]
      · rw [wordAppend_apply_ge _ _ (Nat.le_of_not_lt hlt) hi1, wordSubword_apply]
        exact congrArg w (Fin.ext (by dsimp; omega))
    refine ⟨wordSubword w k₀ (K - k₀) (by omega), ?_, funext fun i ↦ hrestore i.1 (by omega) i.2⟩
    rw [mem_survivorWordsExt_iff]; refine (mem_survivorWords_iff ω _).mpr fun r hr ↦ ?_
    have hsub : wordSubword (wordAppend c (wordSubword w k₀ (K - k₀) (by omega))) r m hr =
        wordSubword w r m (by omega) := funext fun j ↦ hrestore (r + j.1) (by omega) (by omega)
    rw [hsub]; exact (mem_survivorWords_iff ω w).mp hw.1 r (by omega)
private lemma mem_basicInterval_wordSubword_of_prefix {K r : ℕ} {x : ℕ → Fin b}
    {w : Fin K → Fin b} (hx : prefixWord K x = w) (hr : 0 + r ≤ K) :
    baseProj b x ∈ basicInterval b (wordSubword w 0 r hr) := by
  have hpre : prefixWord r x = wordSubword w 0 r hr :=
    funext fun j ↦ by simp [wordSubword_apply, ← hx, prefixWord_apply]
  have h1 := baseProj_mem_basicInterval b x r; rwa [hpre] at h1
private lemma survivorWords_sum_inv_ge_of_cover {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k_base : ℕ} {c₀ : Fin k_base → Fin b}
    (hc₀ : c₀ ∈ survivorWords ω k_base) {I : Finset ℕ} {U : ℕ → Set ℝ} {kn : ℕ → ℕ}
    (hI_cov : survivorSet b ω ∩ basicInterval b c₀ ⊆ ⋃ n ∈ I, U n)
    (hU_diam : ∀ n, ∀ x ∈ U n, ∀ y ∈ U n, dist x y < ((b : ℝ) ^ kn n)⁻¹) :
    1 ≤ (2 * (b : ℝ) ^ (2 * m - 2) * ((survivorWords ω k_base).card : ℝ)) *
      ∑ n ∈ I, 1 / ((survivorWords ω (kn n)).card : ℝ) := by
  classical
  have ⟨hb2, hb0⟩ : 2 ≤ b ∧ 0 < b := ⟨by omega, by omega⟩
  let S : ∀ n : ℕ, Finset (Fin (kn n) → Fin b) := fun n ↦
    (survivorWords ω (kn n)).filter fun c ↦ (U n ∩ basicInterval b c).Nonempty
  have hS_card : ∀ n, (S n).card ≤ 2 := fun n ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))).trans <|
      card_filter_inter_basicInterval_le_two hb0 (U n) (hU_diam n)
  let K : ℕ := max (k_base + m) (I.sup kn + m); have hK_base : k_base + m ≤ K := le_max_left _ _
  have hK_kn : ∀ n ∈ I, kn n + m ≤ K := fun n hn ↦
    (Nat.add_le_add_right (Finset.le_sup hn) m).trans (le_max_right _ _)
  let W₀ : Finset (Fin K → Fin b) :=
    (survivorWords ω K).filter fun w ↦ wordSubword w 0 k_base (by omega) = c₀
  let W_part : ∀ (n : ℕ), (Fin (kn n) → Fin b) → Finset (Fin K → Fin b) := fun n c ↦
    if h : 0 + kn n ≤ K then (survivorWords ω K).filter fun w ↦ wordSubword w 0 (kn n) h = c else ∅
  have hW₀_sub : W₀ ⊆ I.biUnion fun n ↦ (S n).biUnion (W_part n) := fun w hw ↦ by
    rw [mem_filter] at hw
    obtain ⟨x, hx, hx_pre⟩ := exists_mem_symbolicSurvivor_prefixWord hb2 hm hw.1
    have hyS : baseProj b x ∈ survivorSet b ω :=
      (survivorSet_eq_image_baseProj hb2 hm ω).symm ▸ ⟨x, hx, rfl⟩
    have hy_c₀ : baseProj b x ∈ basicInterval b c₀ :=
      hw.2 ▸ mem_basicInterval_wordSubword_of_prefix hx_pre (by omega)
    obtain ⟨n, hnI, hyU⟩ := mem_iUnion₂.mp (hI_cov ⟨hyS, hy_c₀⟩)
    have hkn_le : 0 + kn n ≤ K := by have := hK_kn n hnI; omega
    refine Finset.mem_biUnion.mpr ⟨n, hnI, Finset.mem_biUnion.mpr
      ⟨wordSubword w 0 (kn n) hkn_le, mem_filter.mpr
        ⟨wordSubword_mem_survivorWords hw.1 (by omega : kn n ≤ K), baseProj b x, hyU,
          mem_basicInterval_wordSubword_of_prefix hx_pre hkn_le⟩, ?_⟩⟩
    dsimp only [W_part]; rw [dite_eq_left hkn_le]; exact mem_filter.mpr ⟨hw.1, rfl⟩
  have hcount_nat : (survivorWordsExt ω c₀ (K - k_base)).card ≤
      ∑ n ∈ I, ∑ c ∈ S n, (survivorWordsExt ω c (K - kn n)).card := by
    rw [← card_filter_wordSubword_eq_ext ω c₀ (by omega : 0 + k_base ≤ K)]
    refine (Finset.card_le_card hW₀_sub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun _ _ ↦ card_biUnion_le).trans_eq ?_
    refine sum_congr rfl fun n hn ↦ sum_congr rfl fun c _ ↦ ?_
    have hle : 0 + kn n ≤ K := by have := hK_kn n hn; omega
    dsimp only [W_part]; rw [dite_eq_left hle]; exact card_filter_wordSubword_eq_ext ω c hle
  have hkey_lo := (card_survivorWordsExt_key_estimate hb hm (n := K - k_base) hc₀).1
  rw [show k_base + (K - k_base) = K by omega] at hkey_lo
  have hK_pos : (0 : ℝ) < ((survivorWords ω K).card : ℝ) :=
    Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω K)
  have hcount_real : ((survivorWords ω K).card : ℝ) ≤
      ((b : ℝ) ^ (m - 1) * ((survivorWords ω k_base).card : ℝ)) *
        ∑ n ∈ I, 2 * (b : ℝ) ^ (m - 1) * ((survivorWords ω K).card : ℝ) /
          ((survivorWords ω (kn n)).card : ℝ) := by
    refine (show ((survivorWords ω K).card : ℝ) ≤ _ by exact_mod_cast hkey_lo).trans
      (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcount_nat).trans ?_) (by positivity))
    rw [Nat.cast_sum]; refine sum_le_sum fun n hn ↦ ?_
    have hkn_m : kn n ≤ K := by have := hK_kn n hn; omega
    have hkn_pos : (0 : ℝ) < ((survivorWords ω (kn n)).card : ℝ) :=
      Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω (kn n))
    rw [Nat.cast_sum]
    refine (sum_le_sum (g := fun _ ↦ (b : ℝ) ^ (m - 1) * ((survivorWords ω K).card : ℝ) /
      ((survivorWords ω (kn n)).card : ℝ)) fun c hcS ↦ ?_).trans ?_
    · have hhi := (card_survivorWordsExt_key_estimate hb hm (n := K - kn n)
        (mem_filter.mp hcS).1).2
      rw [show kn n + (K - kn n) = K by omega] at hhi
      exact (le_div_iff₀' hkn_pos).mpr (by exact_mod_cast hhi)
    · rw [sum_const, nsmul_eq_mul, mul_div_assoc', mul_assoc 2]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card n) (by positivity)) hkn_pos.le
  have hpow_m : (b : ℝ) ^ (m - 1) * (b : ℝ) ^ (m - 1) = (b : ℝ) ^ (2 * m - 2) := by
    rw [← pow_add]; congr 1; omega
  have hdiv := (div_le_div_iff_of_pos_right hK_pos).mpr hcount_real
  rw [div_self hK_pos.ne', mul_sum, Finset.sum_div] at hdiv
  refine hdiv.trans_eq ?_; rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
  rw [← hpow_m]; field_simp [hK_pos.ne']
private lemma hausdorffMeasure_survivorSet_inter_basicInterval_ge
    (hb : 3 ≤ b) (hm : 1 ≤ m) {ω : ℕ → Fin m → Fin b} {k_base k₀ : ℕ}
    {c₀ : Fin k_base → Fin b} (hc₀ : c₀ ∈ survivorWords ω k_base)
    {t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (hcard_lo : ∀ k : ℕ, k₀ ≤ k → A * ((b : ℝ) ^ t) ^ k ≤ ((survivorWords ω k).card : ℝ)) :
    ofReal (A / (4 * (b : ℝ) ^ (2 * m - 2) * (b : ℝ) ^ t * ((survivorWords ω k_base).card : ℝ))) ≤
      μH[t] (survivorSet b ω ∩ basicInterval b c₀) := by
  classical
  have ⟨hb2, hb_pos⟩ : 2 ≤ b ∧ (0 : ℝ) < b := ⟨by omega, by positivity⟩
  let K₀ : Set ℝ := survivorSet b ω ∩ basicInterval b c₀
  have hK₀_comp : IsCompact K₀ := (isCompact_survivorSet b ω).inter_right isClosed_Icc
  have hcard_base_pos : (0 : ℝ) < ((survivorWords ω k_base).card : ℝ) :=
    Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω k_base)
  let C₀ : ℝ := A / (2 * (b : ℝ) ^ (2 * m - 2) * (b : ℝ) ^ t * ((survivorWords ω k_base).card : ℝ))
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  rw [← show C₀ / 2 = A / (4 * (b : ℝ) ^ (2 * m - 2) * (b : ℝ) ^ t *
      ((survivorWords ω k_base).card : ℝ)) by dsimp [C₀]; ring, Measure.hausdorffMeasure_apply]
  let r_init : ℝ := ((b : ℝ) ^ (k₀ + 1))⁻¹
  have hr_init_pos : 0 < r_init := by dsimp [r_init]; positivity
  refine le_iSup₂_of_le (ofReal r_init) (ENNReal.ofReal_pos.mpr hr_init_pos)
    (le_iInf₂ fun u hK₀u ↦ le_iInf fun hu_diam ↦ ?_)
  by_contra! hsum_lt; let d : ℕ → ℝ := fun n ↦ (ediam (u n)).toReal
  have hd_nn : ∀ n, 0 ≤ d n := fun _ ↦ ENNReal.toReal_nonneg
  have hd_le : ∀ n, d n ≤ r_init := fun n ↦
    ENNReal.toReal_le_of_le_ofReal hr_init_pos.le (hu_diam n)
  choose ρn hρn_pos hρn_le hρn_pow using fun n : ℕ ↦ exists_thickening_rpow_aux (d := d n) ht.le
    (show 0 < (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1) by positivity) (show 0 < r_init / 4 by positivity)
  let U : ℕ → Set ℝ := fun n ↦ thickening (ρn n : ℝ) (u n)
  have hU_cov : K₀ ⊆ ⋃ n, U n := fun y hy ↦ let ⟨n, hn⟩ := mem_iUnion.mp (hK₀u hy)
    mem_iUnion.mpr ⟨n, self_subset_thickening (NNReal.coe_pos.mpr (hρn_pos n)) _ hn⟩
  obtain ⟨I₀, hI₀⟩ := hK₀_comp.elim_finite_subcover U (fun _ ↦ isOpen_thickening) hU_cov
  let I : Finset ℕ := I₀.filter fun n ↦ (K₀ ∩ U n).Nonempty
  have hI_cov : K₀ ⊆ ⋃ n ∈ I, U n := fun y hy ↦ let ⟨n, hnI₀, hyU⟩ := mem_iUnion₂.mp (hI₀ hy)
    mem_iUnion₂.mpr ⟨n, mem_filter.mpr ⟨hnI₀, ⟨y, hy, hyU⟩⟩, hyU⟩
  let D : ℕ → ℝ := fun n ↦ d n + 2 * (ρn n : ℝ)
  have hD_pos : ∀ n, 0 < D n := fun n ↦ by
    dsimp [D]; linarith [hd_nn n, NNReal.coe_pos.mpr (hρn_pos n)]
  have hD_lt : ∀ n, D n < ((b : ℝ) ^ k₀)⁻¹ := fun n ↦ by
    have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have h4 : 3 * r_init ≤ (b : ℝ) * r_init := mul_le_mul_of_nonneg_right hb3 hr_init_pos.le
    have h5 : (b : ℝ) * r_init = ((b : ℝ) ^ k₀)⁻¹ := by
      dsimp [r_init]; rw [pow_succ', mul_inv, mul_inv_cancel_left₀ hb_pos.ne']
    dsimp [D]; linarith [hd_le n, hρn_le n]
  have hediam_U : ∀ n, ediam (U n) ≤ ofReal (D n) := fun n ↦ by
    refine (ediam_thickening_le (ρn n)).trans_eq ?_
    have hed_ne : ediam (u n) ≠ ⊤ := ((hu_diam n).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hed_ne, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (hd_nn n) (by positivity)]
  choose kn hkn_ge hkn_lo hkn_hi using fun n ↦ exists_inv_pow_bracket hb2 (hD_pos n) (hD_lt n)
  have hsum_inv := survivorWords_sum_inv_ge_of_cover hb hm hc₀ hI_cov fun n x hx y hy ↦ by
    have hed := edist_le_ediam_of_mem hx hy; rw [edist_dist] at hed
    exact ((ENNReal.ofReal_le_ofReal_iff (hD_pos n).le).mp (hed.trans (hediam_U n))).trans_lt
      (hkn_hi n)
  have hterm_le : ∀ n ∈ I, 1 / ((survivorWords ω (kn n)).card : ℝ) ≤
      (A⁻¹ * (b : ℝ) ^ t) * (D n) ^ t := fun n _ ↦ by
    have hbt_pos : 0 < (b : ℝ) ^ t := Real.rpow_pos_of_pos hb_pos t
    have h1 := one_div_le_one_div_of_le (by positivity) (hcard_lo (kn n) (hkn_ge n))
    have h2 : 1 / (A * ((b : ℝ) ^ t) ^ kn n) =
        (A⁻¹ * (b : ℝ) ^ t) * ((((b : ℝ) ^ (kn n + 1))⁻¹) ^ t) := by
      rw [inv_pow_rpow_eq hb_pos (kn n + 1) t, pow_succ]; field_simp [hA.ne', hbt_pos.ne']
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (hkn_lo n) ht.le) (by positivity)))
  have hC₀_le_D : C₀ ≤ ∑ n ∈ I, (D n) ^ t := by
    have hstep : 1 ≤ (2 * (b : ℝ) ^ (2 * m - 2) * ((survivorWords ω k_base).card : ℝ)) *
        ((A⁻¹ * (b : ℝ) ^ t) * ∑ n ∈ I, (D n) ^ t) := by
      rw [mul_sum]
      exact hsum_inv.trans (mul_le_mul_of_nonneg_left (sum_le_sum hterm_le) (by positivity))
    dsimp only [C₀]; rw [div_le_iff₀ (by positivity)]
    exact (mul_one A).symm.trans_le ((mul_le_mul_of_nonneg_left hstep hA.le).trans_eq
      (by field_simp [hA.ne']))
  have hsum_tail : (∑ n ∈ I, (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1)) ≤ C₀ / 2 := by
    rw [← mul_sum]
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    have htsum_eq : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      have h0 : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      simp_rw [pow_succ']; rw [tsum_mul_left, h0]; norm_num
    exact mul_le_of_le_one_right (by positivity)
      ((hgeom.sum_le_tsum I fun _ _ ↦ by positivity).trans_eq htsum_eq)
  have hsum_real_lt : (∑ n ∈ I, (d n) ^ t) < C₀ / 2 := by
    have hu_ne : ∀ n ∈ I, (u n).Nonempty := fun n hn ↦ by
      obtain ⟨y, _, hyU⟩ := (mem_filter.mp (show n ∈ I₀.filter _ from hn)).2
      exact (thickening_nonempty_iff_of_pos (NNReal.coe_pos.mpr (hρn_pos n))).mp ⟨y, hyU⟩
    have hterm_eq : ∀ n ∈ I, ofReal ((d n) ^ t) =
        ⨆ _ : (u n).Nonempty, ediam (u n) ^ t := fun n hn ↦ by
      rw [iSup_pos (hu_ne n hn)]
      have hed_ne : ediam (u n) ≠ ⊤ := ((hu_diam n).trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hed_ne, ENNReal.ofReal_rpow_of_nonneg (hd_nn n) ht.le]
    have hlt_enn := ((sum_congr rfl hterm_eq).trans_le (sum_le_tsum I)).trans_lt hsum_lt
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hd_nn _) _] at hlt_enn
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_enn
  exact lt_irrefl C₀ <| hC₀_le_D.trans_lt <|
    ((sum_le_sum fun n _ ↦ hρn_pow n).trans_eq Finset.sum_add_distrib).trans_lt <|
      (add_lt_add_of_lt_of_le hsum_real_lt hsum_tail).trans_eq (add_halves C₀)
/-- For `3 ≤ b` and `1 ≤ m`, the Hausdorff dimension and lower box-counting dimension of
`survivorSet b ω` coincide: `dimH (survivorSet b ω) = lowerBoxDim (survivorSet b ω)`. -/
theorem dimH_survivorSet_eq_lowerBoxDim (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    dimH (survivorSet b ω) = lowerBoxDim (survivorSet b ω) := by
  have hb2 : 2 ≤ b := by omega
  refine le_antisymm (dimH_le_lowerBoxDim _) ?_; rw [lowerBoxDim_survivorSet hb2 hm ω]
  let s : ℝ := liminf (wordGrowthSeq b ω) atTop; have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 < log b := Real.log_pos (by linarith)
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos (Real.log_pos (by linarith)) hlogb)
    (liminf_limsup_wordGrowthSeq_bounds hb2 hm ω).1
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_zero_or_pos r with rfl | hr_pos
  · exact zero_le
  · have hr_top : r ≠ ⊤ := (hr.trans_le le_top).ne
    let t : ℝ := r.toReal; have ht_pos : 0 < t := ENNReal.toReal_pos hr_pos.ne' hr_top
    have hts : t < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp
      (by rwa [ENNReal.ofReal_toReal hr_top])
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf hts (isBoundedUnder_wordGrowthSeq hb2 hm ω).2.1)
    have hcard_lo : ∀ k : ℕ, max k₀ 1 ≤ k →
        1 * ((b : ℝ) ^ t) ^ k ≤ ((survivorWords ω k).card : ℝ) := fun k hk ↦ by
      have hgt := hk₀ k ((le_max_left k₀ 1).trans hk)
      rw [wordGrowthSeq_def,
        lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr ((le_max_right k₀ 1).trans hk)) hlogb)] at hgt
      rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm t (k : ℝ),
        Real.rpow_def_of_pos (by positivity), ← Real.exp_log
          (Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω k))]
      exact Real.exp_le_exp.mpr (by linarith)
    let c₀ : Fin 0 → Fin b := Fin.elim0
    have hc₀ : c₀ ∈ survivorWords ω 0 := by rw [survivorWords_eq_univ_of_lt ω hm]; exact mem_univ c₀
    have hI_c₀ : survivorSet b ω ∩ basicInterval b c₀ = survivorSet b ω :=
      inter_eq_left.mpr <| (survivorSet_subset_Icc (by omega) ω).trans <| by
        simp [basicInterval_def]
    have hmeas := hausdorffMeasure_survivorSet_inter_basicInterval_ge hb hm hc₀ ht_pos
      zero_lt_one hcard_lo
    rw [hI_c₀] at hmeas
    have hcard0 : (0 : ℝ) < ((survivorWords ω 0).card : ℝ) :=
      Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω 0)
    have hle_dim := le_dimH_of_hausdorffMeasure_ne_zero
      (((ENNReal.ofReal_pos.mpr (by positivity)).trans_le hmeas).ne')
    rwa [ENNReal.coe_toNNReal hr_top] at hle_dim
private lemma card_survivorWordsExt_mono (hb : 2 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k₀ : ℕ} (c : Fin k₀ → Fin b) :
    Monotone (fun n : ℕ ↦ (survivorWordsExt ω c n).card) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_; classical
  have step_ext : ∀ d : Fin n → Fin b, d ∈ survivorWordsExt ω c n →
      ∃ a : Fin 1 → Fin b, a ∈ survivorWordsExt ω (wordAppend c d) 1 := fun d hd ↦
    Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < b - 1)
      (le_card_survivorWordsExt_one hm ((mem_survivorWordsExt_iff ω c d).mp hd)))
  let φ : (Fin n → Fin b) → (Fin (n + 1) → Fin b) := fun d ↦
    if hd : d ∈ survivorWordsExt ω c n then wordAppend d (step_ext d hd).choose
    else fun _ ↦ ⟨0, by omega⟩
  refine Finset.card_le_card_of_injOn φ (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
  · rw [Finset.mem_coe] at hd ⊢; dsimp only [φ]; rw [dite_eq_left hd, mem_survivorWordsExt_iff]
    have ha := (mem_survivorWordsExt_iff ω (wordAppend c d) _).mp (step_ext d hd).choose_spec
    refine (mem_survivorWords_iff ω _).mpr fun r hr ↦ ?_
    have hsub : wordSubword (wordAppend c (wordAppend d (step_ext d hd).choose)) r m hr =
        wordSubword (wordAppend (wordAppend c d) (step_ext d hd).choose) r m (by omega) := by
      funext j; simp only [wordSubword_apply]; by_cases h1 : r + j.1 < k₀
      · rw [wordAppend_apply_lt _ _ h1, wordAppend_apply_lt _ _ (by omega),
          wordAppend_apply_lt _ _ h1]
      · by_cases h2 : r + j.1 < k₀ + n
        · rw [wordAppend_apply_ge _ _ (by omega) (by omega), wordAppend_apply_lt _ _ (by omega),
            wordAppend_apply_lt _ _ h2, wordAppend_apply_ge _ _ (by omega) (by omega)]
        · rw [wordAppend_apply_ge _ _ (by omega) (by omega),
            wordAppend_apply_ge _ _ (by omega) (by omega),
            wordAppend_apply_ge _ _ (by omega) (by omega)]
          exact congrArg _ (Fin.ext (by dsimp; omega))
    rw [hsub]; exact (mem_survivorWords_iff ω _).mp ha r (by omega)
  · rw [Finset.mem_coe] at hd₁ hd₂; change φ d₁ = φ d₂ at heq; dsimp only [φ] at heq
    rw [dite_eq_left hd₁, dite_eq_left hd₂] at heq; funext i
    have hv := congr_fun heq ⟨i.1, by omega⟩
    rwa [wordAppend_apply_lt _ _ i.2, wordAppend_apply_lt _ _ i.2] at hv
/-- For `3 ≤ b` and `1 ≤ m`, the packing dimension and upper box-counting dimension of
`survivorSet b ω` coincide: `packingDim (survivorSet b ω) = upperBoxDim (survivorSet b ω)`. -/
theorem packingDim_survivorSet_eq_upperBoxDim (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    packingDim (survivorSet b ω) = upperBoxDim (survivorSet b ω) := by
  have hb2 : 2 ≤ b := by omega
  refine (isCompact_survivorSet b ω).packingDim_eq_upperBoxDim_of_forall_isOpen fun V hVo hKV ↦ ?_
  obtain ⟨y₀, hy₀S, hy₀V⟩ := hKV; obtain ⟨δ, hδ_pos, hballV⟩ := Metric.isOpen_iff.mp hVo y₀ hy₀V
  have hb_inv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hδ_pos hb_inv_lt1; let k₀ : ℕ := max k₁ m
  have hk₀_len : ((b : ℝ) ^ k₀)⁻¹ < δ :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b))
      (le_max_left k₁ m))).trans_lt (by simpa [inv_pow] using hk₁)
  obtain ⟨c, hc, hy₀c⟩ := (mem_survivorSet_iff b ω y₀).mp hy₀S k₀
  have hsub_V : survivorSet b ω ∩ basicInterval b c ⊆ survivorSet b ω ∩ V := fun z ⟨hzS, hzc⟩ ↦ by
    refine ⟨hzS, hballV ?_⟩; rw [mem_basicInterval_iff] at hy₀c hzc
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  refine le_trans ?_ (upperBoxDim_mono hsub_V); rw [upperBoxDim_survivorSet hb2 hm ω]
  let A : Set ℝ := survivorSet b ω ∩ basicInterval b c
  let extCnt : ℕ → ℕ := fun k ↦ if k₀ ≤ k then (survivorWordsExt ω c (k - k₀)).card else 0
  have hextCnt_mono : Monotone extCnt := fun n₁ n₂ hn12 ↦ by
    dsimp only [extCnt]; split_ifs with h1 h2 h2
    · exact card_survivorWordsExt_mono hb2 hm c (Nat.sub_le_sub_right hn12 k₀)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  let N' : ℝ → ℕ := fun ρ ↦ (extCnt (scaleIdx b ρ) + 1) / 2
  have hN'_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N' ρ₂ ≤ N' ρ₁ :=
    fun _ _ hρ₁ h12 _ ↦ Nat.div_le_div_right
      (Nat.add_le_add_right (hextCnt_mono (scaleIdx_anti hb2 hρ₁ h12)) 1)
  let r₀ : ℝ := ((b : ℝ) ^ (k₀ + 1))⁻¹; have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hpack : ∀ ρ ∈ Ioo (0 : ℝ) r₀,
      (N' ρ : ℕ∞) ≤ packingNumber (Real.toNNReal ((1 / 3 : ℝ) * ρ)) A := by
    rintro ρ ⟨hρ0, hρ_lt⟩
    have hr₀_le1 : r₀ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)))
    have hspec := scaleIdx_spec hb2 hρ0 (hρ_lt.trans_le hr₀_le1)
    have hk₀_le_idx : k₀ ≤ scaleIdx b ρ := by
      by_contra! hlt
      have hpow : r₀ ≤ ((b : ℝ) ^ (scaleIdx b ρ + 1))⁻¹ := inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega : _ ≤ k₀ + 1))
      linarith [hspec.1]
    classical
    let k : ℕ := scaleIdx b ρ
    let W : Finset (Fin k → Fin b) :=
      (survivorWords ω k).filter fun w ↦ wordSubword w 0 k₀ (by omega) = c
    have hW_card : W.card = extCnt k := by
      dsimp only [extCnt]; rw [ite_eq_left hk₀_le_idx]
      exact card_filter_wordSubword_eq_ext ω c (by omega)
    have hW_inter : ∀ w ∈ W, (A ∩ basicInterval b w).Nonempty := fun w hw ↦ by
      rw [mem_filter] at hw
      obtain ⟨x, hx, hx_pre⟩ := exists_mem_symbolicSurvivor_prefixWord hb2 hm hw.1
      exact ⟨baseProj b x, ⟨(survivorSet_eq_image_baseProj hb2 hm ω).symm ▸ ⟨x, hx, rfl⟩,
        hw.2 ▸ mem_basicInterval_wordSubword_of_prefix hx_pre (by omega)⟩,
        hx_pre ▸ baseProj_mem_basicInterval b x k⟩
    have hlt_rad : (Real.toNNReal ((1 / 3 : ℝ) * ρ) : ℝ) < (1 / 2 : ℝ) * ((b : ℝ) ^ k)⁻¹ := by
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith [show 0 < ((b : ℝ) ^ k)⁻¹ by positivity, hspec.2]
    dsimp only [N']; rw [← hW_card]
    exact half_card_le_packingNumber_of_inter_basicInterval hb2 W hW_inter hlt_rad
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlogb : 0 < log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_inv : -log ((b : ℝ)⁻¹) = log b := by rw [Real.log_inv, neg_neg]
  have hext_pos : ∀ k : ℕ, k₀ ≤ k → 1 ≤ extCnt k := fun k hk ↦ by
    have h0_mem : (Fin.elim0 : Fin 0 → Fin b) ∈ survivorWordsExt ω c 0 := by
      rw [mem_survivorWordsExt_iff]; refine (mem_survivorWords_iff ω _).mpr fun r hr ↦ ?_
      have hsub : wordSubword (wordAppend c Fin.elim0) r m hr = wordSubword c r m (by omega) :=
        funext fun _ ↦ wordAppend_apply_lt c Fin.elim0 (by omega)
      rw [hsub]; exact (mem_survivorWords_iff ω c).mp hc r (by omega)
    dsimp only [extCnt]; rw [ite_eq_left hk]
    exact (Finset.card_pos.mpr ⟨Fin.elim0, h0_mem⟩).trans_le
      (card_survivorWordsExt_mono hb2 hm c (Nat.zero_le _))
  let extHalfSeq : ℕ → ℝ := fun k ↦ log (((extCnt k + 1) / 2 : ℕ) : ℝ) / ((k : ℝ) * log b)
  have hwb := isBoundedUnder_wordGrowthSeq hb2 hm ω
  have hext_lo : IsBoundedUnder (· ≥ ·) atTop extHalfSeq :=
    isBoundedUnder_of_eventually_ge ((eventually_ge_atTop 1).mono fun _ _ ↦ by
      dsimp [extHalfSeq]; positivity)
  have hext_hi : IsBoundedUnder (· ≤ ·) atTop extHalfSeq :=
    hwb.1.mono_le ((eventually_ge_atTop (k₀ + 1)).mono fun k hk ↦ by
      have hk₀_le : k₀ ≤ k := by omega
      have hext_le : extCnt k ≤ (survivorWords ω k).card := by
        dsimp only [extCnt]; rw [ite_eq_left hk₀_le]
        have hsum := card_survivorWords_add_eq_sum_ext ω k₀ (k - k₀)
        rw [show k₀ + (k - k₀) = k by omega] at hsum; rw [hsum]
        exact Finset.single_le_sum (f := fun d ↦ (survivorWordsExt ω d (k - k₀)).card)
          (fun _ _ ↦ Nat.zero_le _) hc
      have hpos := hext_pos k hk₀_le
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
        (mul_pos (Nat.cast_pos.mpr (by omega : 1 ≤ k)) hlogb).le)
  have hle_limsup : limsup (wordGrowthSeq b ω) atTop ≤ limsup extHalfSeq atTop := by
    let constC : ℝ := log (2 * (b : ℝ) ^ (m - 1) * ((survivorWords ω k₀).card : ℝ))
    have htail : Tendsto (fun k : ℕ ↦ constC / ((k : ℝ) * log b)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Tendsto.atTop_mul_const hlogb tendsto_natCast_atTop_atTop)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev1 := eventually_lt_of_limsup_lt
      (show limsup extHalfSeq atTop < limsup extHalfSeq atTop + ε / 2 by linarith) hext_hi
    have hev2 := htail.eventually (gt_mem_nhds (half_pos hε))
    refine limsup_le_of_le hwb.2.2.1 ?_
    filter_upwards [eventually_ge_atTop (k₀ + m), hev1, hev2] with k hk he1 he2
    have hden : 0 < (k : ℝ) * log b := mul_pos (Nat.cast_pos.mpr (by omega : 1 ≤ k)) hlogb
    have hkey := (card_survivorWordsExt_key_estimate hb hm (n := k - k₀) hc).1
    rw [show k₀ + (k - k₀) = k by omega] at hkey
    have hpos_ext := hext_pos k (by omega)
    have hhalf_ge : (extCnt k : ℝ) ≤ 2 * (((extCnt k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show extCnt k ≤ 2 * ((extCnt k + 1) / 2) by omega)
    have hcard_le : ((survivorWords ω k).card : ℝ) ≤
        (2 * (b : ℝ) ^ (m - 1) * ((survivorWords ω k₀).card : ℝ)) *
          (((extCnt k + 1) / 2 : ℕ) : ℝ) := by
      have hkey_r : ((survivorWords ω k).card : ℝ) ≤
          (b : ℝ) ^ (m - 1) * ((survivorWords ω k₀).card : ℝ) * (extCnt k : ℝ) := by
        dsimp only [extCnt]; rw [ite_eq_left (by omega : k₀ ≤ k)]; exact_mod_cast hkey
      nlinarith [show (0 : ℝ) ≤ (b : ℝ) ^ (m - 1) * ((survivorWords ω k₀).card : ℝ) by positivity]
    have hpos_k : (0 : ℝ) < (survivorWords ω k).card :=
      Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω k)
    have hpos_k₀ : (0 : ℝ) < (survivorWords ω k₀).card :=
      Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω k₀)
    have hpos_half : (0 : ℝ) < ((extCnt k + 1) / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog_le := Real.log_le_log hpos_k hcard_le
    rw [Real.log_mul (by positivity) hpos_half.ne'] at hlog_le
    have hdiv_le : wordGrowthSeq b ω k ≤ constC / ((k : ℝ) * log b) + extHalfSeq k := by
      rw [wordGrowthSeq_def, ← add_div]; exact div_le_div_of_nonneg_right hlog_le hden.le
    linarith
  have hN'_pow : (fun k : ℕ ↦ ofReal
      (log (N' (((b : ℝ)⁻¹) ^ k) : ℝ) / ((k : ℝ) * (-log ((b : ℝ)⁻¹))))) =
      fun k ↦ ofReal (extHalfSeq k) := by
    ext k; dsimp only [N', extHalfSeq]; rw [scaleIdx_inv_pow hb2 k, hlog_inv]
  calc ofReal (limsup (wordGrowthSeq b ω) atTop)
      ≤ ofReal (limsup extHalfSeq atTop) := ENNReal.ofReal_le_ofReal hle_limsup
    _ = limsup (fun k : ℕ ↦ ofReal (extHalfSeq k)) atTop :=
          ENNReal.ofReal_limsup hext_lo.isCoboundedUnder_le hext_hi
    _ = limsup (fun ρ : ℝ ↦ ofReal (log (N' ρ : ℝ) / (-log ρ))) (𝓝[>] 0) := by
          rw [← hN'_pow,
            limsup_log_div_neg_log_eq_limsup_pow (inv_pos.mpr hb_pos) hb_inv_lt1 hN'_anti]
    _ ≤ upperBoxDim A := limsup_log_div_neg_log_le_upperBoxDim (by norm_num) hr₀_pos hpack
/-- Hausdorff dimension formula for `survivorSet b ω` (`3 ≤ b`, `1 ≤ m`) via `wordGrowthSeq`. -/
theorem dimH_survivorSet (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    dimH (survivorSet b ω) = ofReal (liminf (wordGrowthSeq b ω) atTop) := by
  rw [dimH_survivorSet_eq_lowerBoxDim hb hm ω, lowerBoxDim_survivorSet (by omega) hm ω]
/-- Packing dimension formula for `survivorSet b ω` (`3 ≤ b`, `1 ≤ m`) via `wordGrowthSeq`. -/
theorem packingDim_survivorSet (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    packingDim (survivorSet b ω) = ofReal (limsup (wordGrowthSeq b ω) atTop) := by
  rw [packingDim_survivorSet_eq_upperBoxDim hb hm ω, upperBoxDim_survivorSet (by omega) hm ω]
/-- General Hausdorff, box-counting, and packing dimension formulas for `survivorSet b ω`
(`3 ≤ b`, `1 ≤ m`) in terms of both `wordGrowthSeq b ω` and `matrixGrowthSeq b ω`. -/
theorem general_dimension_survivorSet (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    (dimH (survivorSet b ω) = lowerBoxDim (survivorSet b ω) ∧
      dimH (survivorSet b ω) = ofReal (liminf (wordGrowthSeq b ω) atTop) ∧
      dimH (survivorSet b ω) = ofReal (liminf (matrixGrowthSeq b ω) atTop)) ∧
    (packingDim (survivorSet b ω) = upperBoxDim (survivorSet b ω) ∧
      packingDim (survivorSet b ω) = ofReal (limsup (wordGrowthSeq b ω) atTop) ∧
      packingDim (survivorSet b ω) = ofReal (limsup (matrixGrowthSeq b ω) atTop)) :=
  ⟨⟨dimH_survivorSet_eq_lowerBoxDim hb hm ω, dimH_survivorSet hb hm ω, congrArg ofReal
      (liminf_wordGrowthSeq_eq_liminf_matrixGrowthSeq (by omega) hm ω) ▸ dimH_survivorSet hb hm ω⟩,
   ⟨packingDim_survivorSet_eq_upperBoxDim hb hm ω, packingDim_survivorSet hb hm ω, congrArg ofReal
      (limsup_wordGrowthSeq_eq_limsup_matrixGrowthSeq (by omega) hm ω) ▸
        packingDim_survivorSet hb hm ω⟩⟩
/-- Dynamical survivor set Hausdorff dimension formulas (`3 ≤ b`, `1 ≤ m`). -/
theorem dimH_dynSurvivorSet (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    dimH (dynSurvivorSet b ω) = ofReal (liminf (wordGrowthSeq b ω) atTop) ∧
      dimH (dynSurvivorSet b ω) = ofReal (liminf (matrixGrowthSeq b ω) atTop) := by
  rw [dimH_dynSurvivorSet_eq (by omega) hm ω, dimH_survivorSet hb hm ω]
  exact ⟨rfl, congrArg ofReal (liminf_wordGrowthSeq_eq_liminf_matrixGrowthSeq (by omega) hm ω)⟩
/-- Dynamical survivor set packing dimension formulas (`3 ≤ b`, `1 ≤ m`). -/
theorem packingDim_dynSurvivorSet (hb : 3 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    packingDim (dynSurvivorSet b ω) = ofReal (limsup (wordGrowthSeq b ω) atTop) ∧
      packingDim (dynSurvivorSet b ω) = ofReal (limsup (matrixGrowthSeq b ω) atTop) := by
  rw [packingDim_dynSurvivorSet_eq (by omega) hm ω, packingDim_survivorSet hb hm ω]
  exact ⟨rfl, congrArg ofReal (limsup_wordGrowthSeq_eq_limsup_matrixGrowthSeq (by omega) hm ω)⟩
end GeneralDimension
/-! ### 5. Ergodic dimension coincidence -/
section ErgodicCoincidence
/-- Logarithmic transition-matrix `ℓ¹` cocycle `log ‖A_{ω^0} ⋯ A_{ω^{n-1}}‖_1` over `shift`. -/
noncomputable def matrixLogCocycle (b m : ℕ) : ℕ → (ℕ → Fin m → Fin b) → ℝ :=
  fun n ω ↦ log ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm
theorem matrixLogCocycle_def (b m : ℕ) : matrixLogCocycle b m =
      fun n ω ↦ log ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm := rfl
@[simp, grind =] theorem matrixLogCocycle_apply (b m : ℕ) (n : ℕ) (ω : ℕ → Fin m → Fin b) :
    matrixLogCocycle b m n ω =
      log ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod).entryL1Norm := rfl
private lemma list_ofFn_transitionMatrix_add {b m : ℕ} (ω : ℕ → Fin m → Fin b) (r s : ℕ) :
    (List.ofFn fun i : Fin (r + s) ↦ transitionMatrix (ω i.1)).prod =
      (List.ofFn fun i : Fin r ↦ transitionMatrix (ω i.1)).prod *
        (List.ofFn fun j : Fin s ↦ transitionMatrix ((shift^[r] ω) j.1)).prod := by
  have hsplit : (List.ofFn fun i : Fin (r + s) ↦ transitionMatrix (ω i.1)) =
      (List.ofFn fun i : Fin r ↦ transitionMatrix (ω i.1)) ++
        (List.ofFn fun j : Fin s ↦ transitionMatrix ((shift^[r] ω) j.1)) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    by_cases hir : i < r
    · rw [List.getElem_append_left (by simp [hir])]; simp
    · rw [List.getElem_append_right (by simp [Nat.le_of_not_lt hir])]
      simp only [List.getElem_ofFn, List.length_ofFn, shift_iterate_apply]; congr 2; omega
  rw [hsplit, List.prod_append]
private lemma measurable_matrixLogCocycle (b m n : ℕ) : Measurable (matrixLogCocycle b m n) := by
  let eval : (Fin n → Fin m → Fin b) → ℝ := fun w ↦
    log ((List.ofFn fun i : Fin n ↦ transitionMatrix (w i)).prod).entryL1Norm
  exact (Measurable.of_discrete (f := eval)).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
/-- For `2 ≤ b`, `1 ≤ m`, and any finite measure `ν` on `ℕ → Fin m → Fin b`, `matrixLogCocycle b m`
is an integrable subadditive cocycle over `shift`. -/
theorem isSubadditiveCocycle_matrixLogCocycle {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ν : Measure (ℕ → Fin m → Fin b)) [IsFiniteMeasure ν] :
    IsSubadditiveCocycle shift (matrixLogCocycle b m) ν := by
  refine IsSubadditiveCocycle.of_forall_le (fun n _ ↦ ?_) (fun r s _ _ ω ↦ ?_)
  · refine Integrable.of_bound (measurable_matrixLogCocycle b m n).aestronglyMeasurable
      (((n + (m - 1) : ℕ) : ℝ) * log b) (Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨hlo, hhi⟩ := entryL1Norm_prod_transitionMatrix_bounds hb hm ω n
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have h1 : (1 : ℝ) ≤ ((b : ℝ) - 1) ^ (n + (m - 1)) := one_le_pow₀ (by linarith)
    rw [Real.norm_eq_abs, matrixLogCocycle_apply, abs_of_nonneg (Real.log_nonneg (h1.trans hlo))]
    simpa [Real.log_pow] using Real.log_le_log (zero_lt_one.trans_le (h1.trans hlo)) hhi
  · simp only [matrixLogCocycle_apply, list_ofFn_transitionMatrix_add]
    let P₁ := (List.ofFn fun i : Fin r ↦ transitionMatrix (ω i.1)).prod
    let P₂ := (List.ofFn fun j : Fin s ↦ transitionMatrix ((shift^[r] ω) j.1)).prod
    have hpos₁₂ : 0 < (P₁ * P₂).entryL1Norm := by
      simpa only [P₁, P₂, ← list_ofFn_transitionMatrix_add] using
        entryL1Norm_prod_transitionMatrix_pos hb hm ω (r + s)
    exact (Real.log_le_log hpos₁₂ (Matrix.entryL1Norm_mul_le P₁ P₂)).trans_eq (Real.log_mul
      (entryL1Norm_prod_transitionMatrix_pos hb hm ω r).ne'
      (entryL1Norm_prod_transitionMatrix_pos hb hm (shift^[r] ω) s).ne')
/-- For `2 ≤ b` and `1 ≤ m`, normalized expectations of `matrixLogCocycle b m` are bounded below. -/
theorem bddBelow_matrixLogCocycle {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ν : Measure (ℕ → Fin m → Fin b)) :
    BddBelow ((fun n : ℕ ↦ (∫ ω, matrixLogCocycle b m n ω ∂ν) / (n : ℝ)) '' Set.Ici 1) := by
  refine ⟨0, ?_⟩; rintro _ ⟨n, _, rfl⟩
  refine div_nonneg (integral_nonneg fun ω ↦ ?_) (Nat.cast_nonneg n)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  exact Real.log_nonneg ((one_le_pow₀ (by linarith)).trans
    (entryL1Norm_prod_transitionMatrix_bounds hb hm ω n).1)
/-- Under any `shift`-ergodic probability measure `ν` (`3 ≤ b`, `1 ≤ m`), `matrixGrowthSeq b ω` and
`wordGrowthSeq b ω` converge `ν`-a.e. to `subadditiveConstant (matrixLogCocycle b m) ν / log b`,
where `dimH`, `lowerBoxDim`, `packingDim`, and `upperBoxDim` of `survivorSet b ω` coincide. -/
theorem ae_tendsto_and_dimensions_eq_of_ergodic {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m)
    {ν : Measure (ℕ → Fin m → Fin b)} [IsProbabilityMeasure ν] (hν : Ergodic shift ν) :
    let γ : ℝ := subadditiveConstant (matrixLogCocycle b m) ν / log b
    ∀ᵐ ω ∂ν, Tendsto (matrixGrowthSeq b ω) atTop (𝓝 γ) ∧ Tendsto (wordGrowthSeq b ω) atTop (𝓝 γ) ∧
      dimH (survivorSet b ω) = ofReal γ ∧ lowerBoxDim (survivorSet b ω) = ofReal γ ∧
      packingDim (survivorSet b ω) = ofReal γ ∧ upperBoxDim (survivorSet b ω) = ofReal γ := by
  intro γ; have hb2 : 2 ≤ b := by omega
  filter_upwards [hν.ae_tendsto_div_subadditiveConstant
    (isSubadditiveCocycle_matrixLogCocycle hb2 hm ν) (bddBelow_matrixLogCocycle hb2 hm ν)] with ω ht
  have hmat : Tendsto (matrixGrowthSeq b ω) atTop (𝓝 γ) := (ht.div_const (log b)).congr fun n ↦ by
      rw [matrixGrowthSeq_def, matrixLogCocycle_def, div_div]
  have hwrd : Tendsto (wordGrowthSeq b ω) atTop (𝓝 γ) := by
    have hsub := hmat.sub (tendsto_matrixGrowthSeq_sub_wordGrowthSeq_zero hb2 hm ω)
    rw [sub_zero] at hsub; exact hsub.congr fun n ↦ by ring
  exact ⟨hmat, hwrd, by rw [dimH_survivorSet hb hm ω, hwrd.liminf_eq],
    by rw [lowerBoxDim_survivorSet hb2 hm ω, hwrd.liminf_eq],
    by rw [packingDim_survivorSet hb hm ω, hwrd.limsup_eq],
    by rw [upperBoxDim_survivorSet hb2 hm ω, hwrd.limsup_eq]⟩
/-- Non-vacuity witness: `Measure.dirac (fun _ ↦ d)` is `shift`-ergodic for `d : Fin m → Fin b`. -/
theorem ergodic_shift_dirac_const {b m : ℕ} (d : Fin m → Fin b) :
    Ergodic shift (Measure.dirac (fun _ : ℕ ↦ d)) := by
  let ω₀ : ℕ → Fin m → Fin b := fun _ ↦ d
  have hmeas : Measurable (shift : (ℕ → Fin m → Fin b) → (ℕ → Fin m → Fin b)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  refine Ergodic.of_preimage_eq ⟨hmeas, Measure.map_dirac' hmeas ω₀⟩
    fun s hs _ ↦ eventuallyEmptyOrUniv_iff.mpr ?_
  by_cases hmem : ω₀ ∈ s
  · refine Or.inl (ae_iff.mpr ?_); have hset : {a | a ∉ s} = sᶜ := rfl
    rw [hset, Measure.dirac_apply' _ hs.compl]; simp [ω₀, hmem]
  · refine Or.inr (ae_iff.mpr ?_); have hset : {x | ¬x ∉ s} = s := by ext x; simp
    rw [hset, Measure.dirac_apply' _ hs]; simp [ω₀, hmem]
end ErgodicCoincidence
/-! ### 6. Exponential word-count Ahlfors--David criterion -/
section AhlforsCriterion
variable {b m : ℕ}
/-- For `3 ≤ b` and `1 ≤ m`, two-sided exponential bounds on `(survivorWords ω k).card` with base
`β > 1` imply `(log β / log b)`-Ahlfors--David regularity of `survivorSet b ω`. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_bounds (hb : 3 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (hbounds : ∀ k : ℕ, 1 ≤ k →
      C⁻¹ * β ^ k ≤ ((survivorWords ω k).card : ℝ) ∧ ((survivorWords ω k).card : ℝ) ≤ C * β ^ k) :
    IsAhlforsDavidRegularSet (log β / log b) (survivorSet b ω) := by
  classical
  have ⟨hb2, hb0⟩ : 2 ≤ b ∧ 0 < b := ⟨by omega, by omega⟩
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < b := by positivity
  have hβ_pos : 0 < β := zero_lt_one.trans hβ; have hlogb : 0 < log b := Real.log_pos hb1
  let s : ℝ := log β / log b; have hs_pos : 0 < s := div_pos (Real.log_pos hβ) hlogb
  have hbs_eq : (b : ℝ) ^ s = β := by
    rw [Real.rpow_def_of_pos hb_pos]
    have hmul : log b * s = log β := by dsimp [s]; field_simp [hlogb.ne']
    rw [hmul, Real.exp_log hβ_pos]
  let c₁ : ℝ := C⁻¹ / (4 * (b : ℝ) ^ (2 * m - 2) * β ^ 2 * C)
  let c₂ : ℝ := 3 * β * (b : ℝ) ^ (m - 1) * C ^ 2; let R₀ : ℝ≥0∞ := ofReal (((b : ℝ) ^ m)⁻¹)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  suffices hreg : IsAhlforsRegularUpTo ((μH[s]).restrict (survivorSet b ω)) s c₁ c₂ R₀
      (survivorSet b ω) from hreg.isUnifLocAhlforsRegularOn.isAhlforsDavidRegularSet
  rw [isAhlforsRegularUpTo_iff]
  refine ⟨hs_pos.le, hc₁_pos, hc₂_pos, ENNReal.ofReal_pos.mpr (by positivity),
    fun x hx r hr0 hrR₀ ↦ ?_⟩
  rw [Measure.restrict_eq_self (μ := μH[s]) inter_subset_left]
  obtain ⟨k₀, hk₀_ge, hk₀_lo, hk₀_hi⟩ := exists_inv_pow_bracket hb2 hr0
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hrR₀)
  have hk₀_pos : 1 ≤ k₀ := hm.trans hk₀_ge; refine ⟨?_, ?_⟩
  · obtain ⟨c₀, hc₀, hxc₀⟩ := (mem_survivorSet_iff b ω x).mp hx (k₀ + 1)
    have hsub_ball : survivorSet b ω ∩ basicInterval b c₀ ⊆
        survivorSet b ω ∩ closedBall x r := fun y ⟨hyS, hyc₀⟩ ↦ by
      refine ⟨hyS, ?_⟩; rw [mem_basicInterval_iff] at hxc₀ hyc₀
      rw [mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
    have hlo_base := hausdorffMeasure_survivorSet_inter_basicInterval_ge hb hm hc₀ hs_pos
      (inv_pos.mpr hC) (fun k hk ↦ by rw [hbs_eq]; exact (hbounds k hk).1)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlo_base.trans (measure_mono hsub_ball))
    rw [hbs_eq]; have hcard_hi := (hbounds (k₀ + 1) (by omega)).2
    have hcard_pos : (0 : ℝ) < ((survivorWords ω (k₀ + 1)).card : ℝ) :=
      Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω (k₀ + 1))
    have hrs_le : r ^ s ≤ (β ^ k₀)⁻¹ :=
      (Real.rpow_le_rpow hr0.le hk₀_hi.le hs_pos.le).trans_eq
        (by rw [inv_pow_rpow_eq hb_pos k₀ s, hbs_eq])
    have halg : c₁ * (β ^ k₀)⁻¹ = C⁻¹ / (4 * (b : ℝ) ^ (2 * m - 2) * β * (C * β ^ (k₀ + 1))) := by
      dsimp [c₁]; rw [pow_succ]; field_simp [hC.ne', hβ_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left hrs_le hc₁_pos.le).trans
      (halg.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hcard_hi (by positivity))))
  · let S₀ : Finset (Fin k₀ → Fin b) :=
      (survivorWords ω k₀).filter fun c ↦ (closedBall x r ∩ basicInterval b c).Nonempty
    have hS₀_card : S₀.card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))).trans
        (card_filter_closedBall_inter_basicInterval_le_three (b := b) (k := k₀) hb0 x hk₀_hi)
    let ℐ : ∀ n : ℕ, Finset (Fin (k₀ + (n + m)) → Fin b) := fun n ↦
      S₀.biUnion fun c ↦ (survivorWordsExt ω c (n + m)).image (wordAppend c)
    let ι : ℕ → Type := fun n ↦ {w : Fin (k₀ + (n + m)) → Fin b // w ∈ ℐ n}
    let rad : ℕ → ℝ≥0∞ := fun n ↦ ofReal (((b : ℝ) ^ (k₀ + (n + m)))⁻¹)
    have hrad_tendsto : Tendsto rad atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ ((b : ℝ) ^ (k₀ + (n + m)))⁻¹) atTop (𝓝 0) := by
        have hcomp : (fun n : ℕ ↦ ((b : ℝ) ^ (k₀ + (n + m)))⁻¹) =
            (fun k : ℕ ↦ ((b : ℝ)⁻¹) ^ k) ∘ (fun n : ℕ ↦ n + (k₀ + m)) := by
          ext n; simp only [Function.comp_apply, inv_pow]
          rw [show k₀ + (n + m) = n + (k₀ + m) by omega]
        rw [hcomp]; exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hb1)).comp (tendsto_add_atTop_nat (k₀ + m))
      simpa only [rad, Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    have hmeas_le := Measure.hausdorffMeasure_le_liminf_sum s
      (survivorSet b ω ∩ closedBall x r) rad hrad_tendsto (fun n (w : ι n) ↦ basicInterval b w.1)
      (Eventually.of_forall fun n w ↦ by rw [basicInterval_def, Real.ediam_Icc]; simp [rad])
      (Eventually.of_forall fun n y ⟨hyS, hyB⟩ ↦ by
        rw [survivorSet_eq_image_baseProj hb2 hm ω] at hyS; obtain ⟨z, hz, rfl⟩ := hyS
        let w := prefixWord (k₀ + (n + m)) z
        let c := prefixWord k₀ z; let e := subword z k₀ (n + m)
        have hweq : wordAppend c e = w := funext fun i ↦ by
          by_cases hlt : i.1 < k₀
          · rw [wordAppend_apply_lt c e hlt]; simp [c, w, prefixWord_apply]
          · rw [wordAppend_apply_ge c e (by omega) (by omega)]
            simp only [e, subword_apply, w, prefixWord_apply]; exact congrArg z (by omega)
        have hc_mem : c ∈ S₀ := mem_filter.mpr
          ⟨prefixWord_mem_survivorWords hz k₀, baseProj b z, hyB, baseProj_mem_basicInterval b z k₀⟩
        have he_mem : e ∈ survivorWordsExt ω c (n + m) := by
          rw [mem_survivorWordsExt_iff, hweq]; exact prefixWord_mem_survivorWords hz _
        exact mem_iUnion.mpr ⟨⟨w, Finset.mem_biUnion.mpr
          ⟨c, hc_mem, Finset.mem_image.mpr ⟨e, he_mem, hweq⟩⟩⟩, baseProj_mem_basicInterval b z _⟩)
    have hsum_bound : ∀ n : ℕ,
        (∑ w : ι n, ediam (basicInterval b w.1) ^ s) ≤ ofReal (c₂ * r ^ s) := by
      intro n
      have hk₀_card_pos : (0 : ℝ) < ((survivorWords ω k₀).card : ℝ) :=
        Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm ω k₀)
      have hcard_ℐ : ((ℐ n).card : ℝ) ≤ 3 * (b : ℝ) ^ (m - 1) * C ^ 2 * β ^ (n + m) := by
        have hbi : (ℐ n).card ≤ ∑ c ∈ S₀, (survivorWordsExt ω c (n + m)).card :=
          card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
        refine (Nat.cast_le.mpr hbi).trans ?_; rw [Nat.cast_sum]
        refine (sum_le_sum (g := fun _ ↦ (b : ℝ) ^ (m - 1) * C ^ 2 * β ^ (n + m))
          fun c hcS ↦ ?_).trans ?_
        · have hhi := (card_survivorWordsExt_key_estimate hb hm (n := n + m)
            (mem_filter.mp hcS).1).2
          have hhi_r : ((survivorWordsExt ω c (n + m)).card : ℝ) ≤
              ((b : ℝ) ^ (m - 1) * ((survivorWords ω (k₀ + (n + m))).card : ℝ)) /
                ((survivorWords ω k₀).card : ℝ) :=
            (le_div_iff₀' hk₀_card_pos).mpr (by exact_mod_cast hhi)
          refine hhi_r.trans ((div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hbounds (k₀ + (n + m)) (by omega)).2 (by positivity))
            (by positivity) (hbounds k₀ hk₀_pos).1).trans_eq ?_)
          rw [pow_add β k₀ (n + m)]; field_simp [hC.ne', hβ_pos.ne']
        · rw [sum_const, nsmul_eq_mul]
          have hSc : (S₀.card : ℝ) ≤ 3 := by exact_mod_cast hS₀_card
          nlinarith [show (0 : ℝ) ≤ (b : ℝ) ^ (m - 1) * C ^ 2 * β ^ (n + m) by positivity]
      have hrad_s : (rad n) ^ s = ofReal ((β ^ (k₀ + (n + m)))⁻¹) := by
        dsimp only [rad]; rw [ENNReal.ofReal_rpow_of_pos (by positivity)]; congr 1
        rw [inv_pow_rpow_eq hb_pos _ s, hbs_eq]
      have hinv_le_rs : (β ^ (k₀ + 1))⁻¹ ≤ r ^ s := by
        have h1 := Real.rpow_le_rpow (by positivity) hk₀_lo hs_pos.le
        rwa [inv_pow_rpow_eq hb_pos (k₀ + 1) s, hbs_eq] at h1
      calc ∑ w : ι n, ediam (basicInterval b w.1) ^ s
          ≤ ∑ _w : ι n, (rad n) ^ s := sum_le_sum fun w _ ↦
              ENNReal.rpow_le_rpow (by rw [basicInterval_def, Real.ediam_Icc]; simp [rad]) hs_pos.le
        _ = ofReal (((ℐ n).card : ℝ) * (β ^ (k₀ + (n + m)))⁻¹) := by
              rw [sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hrad_s,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ofReal (c₂ * r ^ s) := ENNReal.ofReal_le_ofReal <|
              (mul_le_mul_of_nonneg_right hcard_ℐ (by positivity)).trans <|
                (show _ = c₂ * (β ^ (k₀ + 1))⁻¹ by
                  dsimp [c₂]; rw [pow_add β k₀ (n + m), pow_succ β k₀]
                  field_simp [hβ_pos.ne']).trans_le
                  (mul_le_mul_of_nonneg_left hinv_le_rs hc₂_pos.le)
    exact hmeas_le.trans ((liminf_le_liminf (Eventually.of_forall hsum_bound)).trans_eq
      (liminf_const _))
/-- Two-sided `β ^ k` word bounds (`3 ≤ b`, `1 ≤ m`, `1 < β`) yield six-dimension coincidence. -/
theorem six_dimensions_survivorSet_of_bounds (hb : 3 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (hbounds : ∀ k : ℕ, 1 ≤ k →
      C⁻¹ * β ^ k ≤ ((survivorWords ω k).card : ℝ) ∧ ((survivorWords ω k).card : ℝ) ≤ C * β ^ k) :
    let s : ℝ≥0∞ := ofReal (log β / log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) hm
    (isAhlforsDavidRegularSet_survivorSet_of_bounds hb hm hβ hC hbounds)
end AhlforsCriterion
/-! ### 7. Homogeneous Moran (`m = 1`), constant-hole SFT (`m ≥ 2`), and irreducibility of `𝒜` -/
section MoranAndConstantHole
variable {b m : ℕ}
/-- Homogeneous Moran case (`m = 1`): for `3 ≤ b` and any `ω : ℕ → Fin 1 → Fin b`,
`survivorSet b ω` is `(log (b - 1) / log b)`-Ahlfors--David regular. -/
theorem isAhlforsDavidRegularSet_survivorSet_of_m_eq_one (hb : 3 ≤ b) (ω : ℕ → Fin 1 → Fin b) :
    IsAhlforsDavidRegularSet (log ((b : ℝ) - 1) / log b) (survivorSet b ω) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  refine isAhlforsDavidRegularSet_survivorSet_of_bounds hb le_rfl (C := 1)
    (by linarith : 1 < (b : ℝ) - 1) zero_lt_one fun k _ ↦ ?_
  have hcard : ((survivorWords ω k).card : ℝ) = ((b : ℝ) - 1) ^ k := by
    rw [card_survivorWords_of_m_eq_one ω k, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ b),
      Nat.cast_one]
  simp [hcard]
/-- Homogeneous Moran case (`m = 1`): for `3 ≤ b` and any `ω : ℕ → Fin 1 → Fin b`, all six fractal
dimensions of `survivorSet b ω` equal `ofReal (log (b - 1) / log b)`. -/
theorem six_dimensions_survivorSet_of_m_eq_one (hb : 3 ≤ b) (ω : ℕ → Fin 1 → Fin b) :
    let s : ℝ≥0∞ := ofReal (log ((b : ℝ) - 1) / log b)
    lowerDim (survivorSet b ω) = s ∧ dimH (survivorSet b ω) = s ∧
      lowerBoxDim (survivorSet b ω) = s ∧ packingDim (survivorSet b ω) = s ∧
      upperBoxDim (survivorSet b ω) = s ∧ assouadDim (survivorSet b ω) = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) le_rfl
    (isAhlforsDavidRegularSet_survivorSet_of_m_eq_one hb ω)
private lemma pow_apply_pos_of_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) : ∀ {k : ℕ} (p : Fin (k + 1) → ι),
      (∀ t : Fin k, 0 < M (p t.castSucc) (p t.succ)) → 0 < (M ^ k) (p 0) (p (Fin.last k))
  | 0, _, _ => by simp
  | k + 1, p, hp => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM k _ x) (hM x _))
      ⟨p (Fin.last k).castSucc, mem_univ _, mul_pos
        (pow_apply_pos_of_chain hM (fun i ↦ p i.castSucc) (fun t ↦ hp t.castSucc))
        (hp (Fin.last k))⟩
private lemma pow_two_mul_pred_transitionMatrix_pos (hb : 3 ≤ b) (hm : 2 ≤ m)
    (d : Fin m → Fin b) (u v : Fin (m - 1) → Fin b) :
    0 < ((transitionMatrix d) ^ (2 * (m - 1))) u v := by
  classical
  have hcard_erase : 1 < (Finset.univ.erase (d ⟨0, by omega⟩)).card := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, ha_mem, ha_last⟩ := Finset.exists_mem_ne hcard_erase (d ⟨m - 1, by omega⟩)
  have ha0 : a ≠ d ⟨0, by omega⟩ := (Finset.mem_erase.mp ha_mem).1
  let W : ℕ → Fin b := fun j ↦ if hj1 : j < m - 1 then u ⟨j, hj1⟩ else if j < 2 * (m - 1) then a
    else if hj3 : j < 3 * (m - 1) then v ⟨j - 2 * (m - 1), by omega⟩ else ⟨0, by omega⟩
  let k : ℕ := 2 * (m - 1); let p : Fin (k + 1) → (Fin (m - 1) → Fin b) := fun t i ↦ W (t.1 + i.1)
  have hp0 : p 0 = u := funext fun i ↦ by simp only [p, Fin.val_zero, zero_add, W, i.2, ↓reduceDIte]
  have hpk : p (Fin.last k) = v := funext fun i ↦ by
    have ht : (Fin.last k).1 = 2 * (m - 1) := rfl
    simp only [p, ht, W, show ¬ (2 * (m - 1) + i.1 < m - 1) by omega,
      show ¬ (2 * (m - 1) + i.1 < 2 * (m - 1)) by omega,
      show 2 * (m - 1) + i.1 < 3 * (m - 1) by omega, ↓reduceDIte, ↓reduceIte]
    exact congrArg v (Fin.ext (by dsimp; omega))
  rw [← hp0, ← hpk]; refine pow_apply_pos_of_chain (transitionMatrix_apply_nonneg d) p fun t ↦ ?_
  rw [transitionMatrix_apply_of_two_le hm, ite_eq_left]; · exact zero_lt_one
  refine ⟨fun i ↦ by simp only [p, Fin.val_castSucc, Fin.val_succ]; exact congrArg W (by omega),
    fun heq ↦ ?_⟩
  by_cases htm : t.1 < m - 1
  · have hv := congr_fun heq ⟨m - 1, by omega⟩
    simp only [show ¬ (m - 1 < m - 1) by omega, ↓reduceDIte, p, Fin.val_succ] at hv
    rw [show t.1 + 1 + (m - 2) = t.1 + (m - 1) by omega] at hv
    have hW : W (t.1 + (m - 1)) = a := by
      simp only [W, show ¬ (t.1 + (m - 1) < m - 1) by omega,
        show t.1 + (m - 1) < 2 * (m - 1) by omega, ↓reduceDIte, ↓reduceIte]
    exact ha_last (hW ▸ hv)
  · have hv := congr_fun heq ⟨0, by omega⟩
    simp only [show (0 : ℕ) < m - 1 by omega, ↓reduceDIte, p, Fin.val_castSucc, add_zero] at hv
    have ht2 : t.1 < 2 * (m - 1) := t.2
    have hW : W t.1 = a := by simp only [W, htm, ht2, ↓reduceDIte, ↓reduceIte]
    exact ha0 (hW ▸ hv)
/-- Every single-hole transition matrix `transitionMatrix d` is primitive (`3 ≤ b`, `2 ≤ m`). -/
theorem isPrimitive_transitionMatrix (hb : 3 ≤ b) (hm : 2 ≤ m) (d : Fin m → Fin b) :
    (transitionMatrix d).IsPrimitive := ⟨transitionMatrix_apply_nonneg d, 2 * (m - 1), by omega,
  pow_two_mul_pred_transitionMatrix_pos hb hm d⟩
/-- Every single-hole transition matrix `transitionMatrix d` is irreducible (`3 ≤ b`, `2 ≤ m`). -/
theorem isIrreducible_transitionMatrix (hb : 3 ≤ b) (hm : 2 ≤ m) (d : Fin m → Fin b) :
    (transitionMatrix d).IsIrreducible := (isPrimitive_transitionMatrix hb hm d).isIrreducible
private lemma pow_le_pow_of_nonneg_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ k i j, (A ^ k) i j ≤ (B ^ k) i j
  | 0, _, _ => le_rfl
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]; exact sum_le_sum fun l _ ↦
      mul_le_mul (pow_le_pow_of_nonneg_le hA hAB k i l) (hAB l j)
        (hA l j) ((Matrix.pow_apply_nonneg hA k i l).trans (pow_le_pow_of_nonneg_le hA hAB k i l))
/-- For `3 ≤ b` and `2 ≤ m`, the sum `∑ d, transitionMatrix d` is a primitive matrix. -/
theorem isPrimitive_sum_transitionMatrix (hb : 3 ≤ b) (hm : 2 ≤ m) :
    (∑ d : Fin m → Fin b, transitionMatrix d).IsPrimitive := by
  let S := ∑ d : Fin m → Fin b, transitionMatrix d; let d₀ : Fin m → Fin b := fun _ ↦ ⟨0, by omega⟩
  have hS_nn : ∀ u v, 0 ≤ S u v := fun u v ↦ by
    dsimp [S]; rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun d _ ↦ transitionMatrix_apply_nonneg d u v
  have hd₀_le : ∀ u v, transitionMatrix d₀ u v ≤ S u v := fun u v ↦ by
    dsimp [S]; rw [Matrix.sum_apply]
    exact Finset.single_le_sum (fun d _ ↦ transitionMatrix_apply_nonneg d u v) (mem_univ d₀)
  exact ⟨hS_nn, 2 * (m - 1), by omega, fun u v ↦
    (pow_two_mul_pred_transitionMatrix_pos hb hm d₀ u v).trans_le
      (pow_le_pow_of_nonneg_le (transitionMatrix_apply_nonneg d₀) hd₀_le (2 * (m - 1)) u v)⟩
/-- For `3 ≤ b` and `2 ≤ m`, the sum `∑ d, transitionMatrix d` is an irreducible matrix. -/
theorem isIrreducible_sum_transitionMatrix (hb : 3 ≤ b) (hm : 2 ≤ m) :
    (∑ d : Fin m → Fin b, transitionMatrix d).IsIrreducible :=
  (isPrimitive_sum_transitionMatrix hb hm).isIrreducible
/-- Strictly positive finite power sum of `∑ d, transitionMatrix d` (`3 ≤ b`, `2 ≤ m`). -/
theorem exists_pos_sum_pow_sum_transitionMatrix (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ N > 0, ∀ u v : Fin (m - 1) → Fin b,
      0 < (∑ k ∈ Finset.Icc 1 N, (∑ d : Fin m → Fin b, transitionMatrix d) ^ k) u v := by
  obtain ⟨hS_nn, N, hN_pos, hN_pow⟩ := isPrimitive_sum_transitionMatrix hb hm
  refine ⟨N, hN_pos, fun u v ↦ ?_⟩; rw [Matrix.sum_apply]
  exact Finset.sum_pos' (fun k _ ↦ Matrix.pow_apply_nonneg hS_nn k u v)
    ⟨N, Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩, hN_pow u v⟩
/-- Row-sum lower bound `(b : ℝ) - 1 ≤ (transitionMatrix d).perronRoot` (`2 ≤ b`, `2 ≤ m`). -/
theorem le_perronRoot_transitionMatrix (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Fin m → Fin b) :
    (b : ℝ) - 1 ≤ Matrix.perronRoot (transitionMatrix d) := by
  classical
  have hne : Nonempty (Fin (m - 1) → Fin b) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine Matrix.le_perronRoot_of_le_rowSum (transitionMatrix_apply_nonneg d)
    (by linarith) fun u ↦ ?_
  let z_bad : Fin b := d ⟨m - 1, by omega⟩
  let shiftExt : Fin b → (Fin (m - 1) → Fin b) := fun z i ↦
    if hi : i.1 + 1 < m - 1 then u ⟨i.1 + 1, hi⟩ else z
  have hinj : Function.Injective shiftExt := fun z₁ z₂ heq ↦ by
    simpa [shiftExt, show ¬ (m - 2 + 1 < m - 1) by omega] using congr_fun heq ⟨m - 2, by omega⟩
  have hgood : ∀ z ∈ Finset.univ.erase z_bad, transitionMatrix d u (shiftExt z) = 1 := fun z hz ↦ by
    rw [transitionMatrix_apply_of_two_le hm, ite_eq_left]
    refine ⟨fun i ↦ by
      simp only [shiftExt, show i.1 + 1 < m - 1 by omega, ↓reduceDIte], fun heq ↦ ?_⟩
    have hv := congr_fun heq ⟨m - 1, by omega⟩
    simp only [show ¬ (m - 1 < m - 1) by omega, ↓reduceDIte, shiftExt,
      show ¬ (m - 2 + 1 < m - 1) by omega] at hv
    exact (Finset.mem_erase.mp hz).1 hv
  calc (b : ℝ) - 1 = ∑ _z ∈ Finset.univ.erase z_bad, (1 : ℝ) := by
          rw [sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    _ = ∑ v ∈ (Finset.univ.erase z_bad).image shiftExt, transitionMatrix d u v := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
          exact sum_congr rfl fun z hz ↦ (hgood z hz).symm
    _ ≤ ∑ v : Fin (m - 1) → Fin b, transitionMatrix d u v :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ ↦
            transitionMatrix_apply_nonneg d u v
/-- For `3 ≤ b` and `2 ≤ m`, `1 < Matrix.perronRoot (transitionMatrix d)`. -/
theorem one_lt_perronRoot_transitionMatrix (hb : 3 ≤ b) (hm : 2 ≤ m) (d : Fin m → Fin b) :
    1 < Matrix.perronRoot (transitionMatrix d) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  linarith [le_perronRoot_transitionMatrix (by omega) hm d]
private lemma double_sum_mul {ι : Type*} [Fintype ι] (f : ι → ι → ℝ) (c : ℝ) :
    (∑ i, ∑ j, f i j) * c = ∑ i, ∑ j, f i j * c := by
  rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ sum_mul _ _ _
/-- Constant-hole shift of finite type (`3 ≤ b`, `2 ≤ m`): `survivorSet b (fun _ ↦ d)` is
`(log (perronRoot (transitionMatrix d)) / log b)`-Ahlfors--David regular. -/
theorem isAhlforsDavidRegularSet_survivorSet_const (hb : 3 ≤ b) (hm : 2 ≤ m) (d : Fin m → Fin b) :
    IsAhlforsDavidRegularSet (log (Matrix.perronRoot (transitionMatrix d)) / log b)
      (survivorSet b (fun _ : ℕ ↦ d)) := by
  classical
  have ⟨hb2, hm1⟩ : 2 ≤ b ∧ 1 ≤ m := ⟨by omega, by omega⟩
  let A := transitionMatrix d; let ω : ℕ → Fin m → Fin b := fun _ ↦ d
  have hne : Nonempty (Fin (m - 1) → Fin b) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hirr : A.IsIrreducible := isIrreducible_transitionMatrix hb hm d
  obtain ⟨ρ, hρ_pos, v, hv_pos, hAv⟩ := hirr.exists_mulVec_eq_smul
  have hρ_eq := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hρ_pos.le hv_pos hAv
  rw [hρ_eq]; have hρ_gt1 : 1 < ρ := hρ_eq ▸ one_lt_perronRoot_transitionMatrix hb hm d
  let vmin := Finset.univ.inf' Finset.univ_nonempty v
  let vmax := Finset.univ.sup' Finset.univ_nonempty v; let Sv := ∑ u, v u
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff _).mpr fun u _ ↦ hv_pos u
  have hvmax_pos : 0 < vmax :=
    lt_of_lt_of_le (hv_pos hne.some) (Finset.le_sup' v (mem_univ hne.some))
  have hSv_pos : 0 < Sv := Finset.sum_pos (fun u _ ↦ hv_pos u) Finset.univ_nonempty
  have hAn_bounds : ∀ n : ℕ, (Sv / vmax) * ρ ^ n ≤ (A ^ n).entryL1Norm ∧
      (A ^ n).entryL1Norm ≤ (Sv / vmin) * ρ ^ n := fun n ↦ by
    have hpow_eig : (A ^ n) *ᵥ v = ρ ^ n • v := Matrix.pow_mulVec_eq_pow_smul hAv n
    have hsum_eig : ∑ u, ∑ w, (A ^ n) u w * v w = ρ ^ n * Sv := by
      calc ∑ u, ∑ w, (A ^ n) u w * v w = ∑ u, ((A ^ n) *ᵥ v) u := rfl
        _ = ∑ u, ρ ^ n * v u := by simp [hpow_eig]
        _ = ρ ^ n * Sv := by rw [← mul_sum]
    have hAn_nn := Matrix.pow_apply_nonneg (transitionMatrix_apply_nonneg d) n
    rw [Matrix.entryL1Norm_eq_sum_of_nonneg hAn_nn]; constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hvmax_pos, mul_comm Sv, ← hsum_eig]
      exact (sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' v (mem_univ w)) (hAn_nn u w)).trans_eq
        (double_sum_mul (fun u w ↦ (A ^ n) u w) vmax).symm
    · rw [div_mul_eq_mul_div, le_div_iff₀ hvmin_pos, mul_comm Sv, ← hsum_eig]
      exact (double_sum_mul (fun u w ↦ (A ^ n) u w) vmin).trans_le (sum_le_sum fun u _ ↦
        sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le v (mem_univ w)) (hAn_nn u w))
  let c_lo : ℝ := (Sv / vmax) / ρ ^ (m - 1); let c_hi : ℝ := (Sv / vmin) / ρ ^ (m - 1)
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  let C_init : ℝ := max (max c_lo⁻¹ c_hi) ((b : ℝ) ^ m)
  have hC_pos : 0 < C_init :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (b : ℝ) ^ m) (le_max_right _ _)
  refine isAhlforsDavidRegularSet_survivorSet_of_bounds hb hm1 hρ_gt1 hC_pos fun k hk ↦ ?_
  by_cases hkm : m - 1 ≤ k
  · have hprod_eq : ((survivorWords ω k).card : ℝ) = (A ^ (k - (m - 1))).entryL1Norm := by
      rw [card_survivorWords_eq_entryL1Norm_prod hm1 ω hkm]
      congr 1; dsimp only [ω, A]; rw [List.ofFn_const, List.prod_replicate]
    rw [hprod_eq]; obtain ⟨h1, h2⟩ := hAn_bounds (k - (m - 1))
    have hpow_split : ρ ^ k = ρ ^ (k - (m - 1)) * ρ ^ (m - 1) := by rw [← pow_add]; congr 1; omega
    have hcinv_le : C_init⁻¹ ≤ c_lo :=
      (inv_le_comm₀ hC_pos hc_lo_pos).mpr ((le_max_left _ _).trans (le_max_left _ _))
    have hchi_le : c_hi ≤ C_init := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨(mul_le_mul_of_nonneg_right hcinv_le (pow_nonneg hρ_pos.le k)).trans
        ((by dsimp [c_lo]; rw [hpow_split]; field_simp [hρ_pos.ne'] : _ = _).trans_le h1),
      h2.trans ((by dsimp [c_hi]; rw [hpow_split]; field_simp [hρ_pos.ne'] : _ = _).trans_le
        (mul_le_mul_of_nonneg_right hchi_le (pow_nonneg hρ_pos.le k)))⟩
  · have hk_lt_m : k < m := by omega
    rw [card_survivorWords_of_lt ω hk_lt_m, Nat.cast_pow]
    have hρ_le_b : ρ ≤ b := by
      by_contra! hgt
      have htend :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hρ_pos).mpr hgt)
      obtain ⟨N, hN⟩ := (htend.eventually
        (gt_mem_nhds (show 0 < (Sv / vmax) / (b : ℝ) ^ (m - 1) by positivity))).exists
      have hhiN : (A ^ N).entryL1Norm ≤ (b : ℝ) ^ (N + (m - 1)) := by
        simpa only [List.ofFn_const, List.prod_replicate, A, ω] using
          (entryL1Norm_prod_transitionMatrix_bounds hb2 hm1 ω N).2
      have hle_div : (Sv / vmax) / (b : ℝ) ^ (m - 1) ≤ ((b : ℝ) / ρ) ^ N := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos hρ_pos N)]
        linarith [(hAn_bounds N).1, pow_add (b : ℝ) N (m - 1)]
      linarith
    have hcinv_le1 : C_init⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <|
      (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))).trans (le_max_right _ _)
    have hb_le_C : (b : ℝ) ^ k ≤ C_init :=
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hk_lt_m.le).trans (le_max_right _ _)
    exact ⟨(mul_le_mul_of_nonneg_right hcinv_le1 (pow_nonneg hρ_pos.le k)).trans
        ((one_mul _).trans_le (pow_le_pow_left₀ hρ_pos.le hρ_le_b k)),
      (mul_one ((b : ℝ) ^ k)).symm.trans_le
        (mul_le_mul hb_le_C (one_le_pow₀ hρ_gt1.le) zero_le_one hC_pos.le)⟩
/-- Constant-hole shift of finite type (`3 ≤ b`, `2 ≤ m`): all six fractal dimensions of
`survivorSet b (fun _ ↦ d)` equal `ofReal (log (perronRoot (transitionMatrix d)) / log b)`. -/
theorem six_dimensions_survivorSet_const (hb : 3 ≤ b) (hm : 2 ≤ m) (d : Fin m → Fin b) :
    let K := survivorSet b (fun _ : ℕ ↦ d)
    let s : ℝ≥0∞ := ofReal (log (Matrix.perronRoot (transitionMatrix d)) / log b)
    lowerDim K = s ∧ dimH K = s ∧ lowerBoxDim K = s ∧ packingDim K = s ∧ upperBoxDim K = s ∧
      assouadDim K = s :=
  survivorSet_six_dimensions_eq_of_isAhlforsDavidRegularSet (by omega) (by omega)
    (isAhlforsDavidRegularSet_survivorSet_const hb hm d)
end MoranAndConstantHole
end MovingHole
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Designing optimal dual frames for $\ell^p-$average error optimization",
   arXiv:2508.07158, https://arxiv.org/abs/2508.07158. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Papers.arxiv_2508_07158.DualFramesAndError
public import Papers.arxiv_2508_07158.PowerMeanInequalities

/-!
# Optimal Dual Frames under the Numerical Radius

This module formalizes the numerical-radius erasure error optimization theory of Shankhadeep
Mondal, Deguang Han, and R. N. Mohapatra, *Designing optimal dual frames for $\ell^p$-average error
optimization*, `arXiv:2508.07158` (`Arxiv_lp_average.tex`, Section 6,
`\eqref{eqn5point14}`–`\label{prop6point2}`), under standard Lean axioms:

* **Average numerical-radius erasure error**: `avgNumericalRadiusError`, optimal `1`-erasure value
  `optAvgNumericalRadiusErrorOne`, and the optimal dual set `numOptimalDualsOne`.
* **Single-erasure rank-one reduction (`\eqref{eqn5point14}`)**:
  `numericalRadius_erasureErrorOp_singleton` and `avgNumericalRadiusError_one_eq`, together with
  the universal lower bound `finrank_div_card_le_avgNumericalRadiusError_one`.
* **Optimality and uniqueness for equal-norm Parseval frames**:
  `isEqualNormParseval_optAvgNumericalRadiusErrorOne` (`p ≥ 1`) and
  `isEqualNormParseval_unique_numOptimalDualsOne` (`p > 1`).
* **Numerical-radius optimality implies Frobenius-norm optimality for tight frames**:
  `IsTight.frobOptimalOne_of_canonicalDual_mem_numOptimalDualsOne`.
-/

@[expose] public section
noncomputable section

open FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2508_07158

/-! ### Average Numerical-Radius Erasure Error Definitions -/

section Definitions

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The `ℓ^p`-average numerical-radius erasure error of a pair `(F, G)` over all `m`-element
erasure subsets `Λ ⊆ Finset.univ`. -/
def avgNumericalRadiusError (m : ℕ) (p : ℝ) (F G : ι → E) : ℝ :=
  ((1 / (Nat.choose (Fintype.card ι) m : ℝ)) *
    ∑ Λ ∈ Finset.univ.powersetCard m, (erasureErrorOp 𝕜 F G Λ).numericalRadius ^ p) ^ (1 / p)

variable (𝕜) in
/-- Definitional equation for `avgNumericalRadiusError`. -/
theorem avgNumericalRadiusError_def (m : ℕ) (p : ℝ) (F G : ι → E) :
    avgNumericalRadiusError 𝕜 m p F G =
      ((1 / (Nat.choose (Fintype.card ι) m : ℝ)) *
        ∑ Λ ∈ Finset.univ.powersetCard m, (erasureErrorOp 𝕜 F G Λ).numericalRadius ^ p) ^ (1 / p) :=
  rfl

variable (𝕜) in
/-- The optimal `1`-erasure `ℓ^p`-average numerical-radius error over all dual frames `G` of `F`.
-/
def optAvgNumericalRadiusErrorOne (p : ℝ) (F : ι → E) : ℝ :=
  sInf { r | ∃ G, IsDualFrame 𝕜 F G ∧ r = avgNumericalRadiusError 𝕜 1 p F G }

variable (𝕜) in
/-- Definitional equation for `optAvgNumericalRadiusErrorOne`. -/
theorem optAvgNumericalRadiusErrorOne_def (p : ℝ) (F : ι → E) :
    optAvgNumericalRadiusErrorOne 𝕜 p F =
      sInf { r | ∃ G, IsDualFrame 𝕜 F G ∧ r = avgNumericalRadiusError 𝕜 1 p F G } :=
  rfl

variable (𝕜) in
/-- The set of `1`-erasure numerically optimal dual frames of `F`. -/
def numOptimalDualsOne (p : ℝ) (F : ι → E) : Set (ι → E) :=
  { G | IsDualFrame 𝕜 F G ∧
    avgNumericalRadiusError 𝕜 1 p F G = optAvgNumericalRadiusErrorOne 𝕜 p F }

variable (𝕜) in
/-- Definitional equation for `numOptimalDualsOne`. -/
theorem numOptimalDualsOne_def (p : ℝ) (F : ι → E) :
    numOptimalDualsOne 𝕜 p F =
      { G | IsDualFrame 𝕜 F G ∧
        avgNumericalRadiusError 𝕜 1 p F G = optAvgNumericalRadiusErrorOne 𝕜 p F } :=
  rfl

/-- Characterization of membership in `numOptimalDualsOne`. -/
@[simp, grind =]
theorem mem_numOptimalDualsOne_iff {p : ℝ} {F G : ι → E} :
    G ∈ numOptimalDualsOne 𝕜 p F ↔
      IsDualFrame 𝕜 F G ∧
        avgNumericalRadiusError 𝕜 1 p F G = optAvgNumericalRadiusErrorOne 𝕜 p F :=
  Iff.rfl

/-- The average numerical-radius erasure error is always nonnegative. -/
theorem avgNumericalRadiusError_nonneg (m : ℕ) (p : ℝ) (F G : ι → E) :
    0 ≤ avgNumericalRadiusError 𝕜 m p F G := by
  rw [avgNumericalRadiusError_def]
  refine Real.rpow_nonneg (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_) _
  exact Finset.sum_nonneg fun Λ _ ↦
    Real.rpow_nonneg (erasureErrorOp 𝕜 F G Λ).numericalRadius_nonneg p

end Definitions

/-! ### Single-Erasure Formula and Universal Lower Bound -/

section SingleErasure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Single-erasure numerical radius formula: for a single erased index `i`,
`(erasureErrorOp 𝕜 F G {i}).numericalRadius = (‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2`. -/
theorem numericalRadius_erasureErrorOp_singleton (F G : ι → E) (i : ι) :
    (erasureErrorOp 𝕜 F G {i}).numericalRadius = (‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2 := by
  rw [erasureErrorOp_singleton_eq_rankOne, ContinuousLinearMap.numericalRadius_rankOne,
    norm_inner_symm]
  ring

/-- Simplified expression for the `1`-erasure `ℓ^p`-average numerical-radius error. -/
theorem avgNumericalRadiusError_one_eq (p : ℝ) (F G : ι → E) :
    avgNumericalRadiusError 𝕜 1 p F G =
      ((1 / (Fintype.card ι : ℝ)) *
        ∑ i, ((‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2) ^ p) ^ (1 / p) := by
  rw [avgNumericalRadiusError_def, Nat.choose_one_right, Finset.powersetCard_one,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, numericalRadius_erasureErrorOp_singleton]

omit [Fintype ι] in
private lemma norm_inner_le_avg_singleton (F G : ι → E) (i : ι) :
    ‖⟪G i, F i⟫_𝕜‖ ≤ (‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2 := by
  have hcs : ‖⟪G i, F i⟫_𝕜‖ ≤ ‖F i‖ * ‖G i‖ := by
    simpa [mul_comm] using norm_inner_le_norm (G i) (F i)
  linarith

omit [Fintype ι] in
private lemma avg_singleton_le_mul_norm (F G : ι → E) (i : ι) :
    (‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2 ≤ ‖F i‖ * ‖G i‖ := by
  have hcs : ‖⟪G i, F i⟫_𝕜‖ ≤ ‖F i‖ * ‖G i‖ := by
    simpa [mul_comm] using norm_inner_le_norm (G i) (F i)
  linarith

/-- Universal lower bound on the `1`-erasure `ℓ^p`-average numerical-radius error for any dual
frame `G` of `F` when `1 ≤ p` and `ι` is nonempty. -/
theorem finrank_div_card_le_avgNumericalRadiusError_one [FiniteDimensional 𝕜 E] [Nonempty ι]
    {p : ℝ} (hp : 1 ≤ p) {F G : ι → E} (hG : IsDualFrame 𝕜 F G) :
    (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ≤ avgNumericalRadiusError 𝕜 1 p F G := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set x : ι → ℝ := fun i ↦ (‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦
    (norm_nonneg ⟪G i, F i⟫_𝕜).trans (norm_inner_le_avg_singleton F G i)
  have htr : (finrank 𝕜 E : ℝ) ≤ ∑ i, x i := by
    calc (finrank 𝕜 E : ℝ)
        = ‖(finrank 𝕜 E : 𝕜)‖ := by rw [RCLike.norm_natCast]
      _ = ‖∑ i, ⟪G i, F i⟫_𝕜‖ := by rw [hG.sum_inner_eq_finrank]
      _ ≤ ∑ i, ‖⟪G i, F i⟫_𝕜‖ := norm_sum_le _ _
      _ ≤ ∑ i, x i := Finset.sum_le_sum fun i _ ↦ norm_inner_le_avg_singleton F G i
  have hmean_le : (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ≤ (∑ i, x i) / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right htr hcard.le
  have hpow_le : ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ i, (x i) ^ p) := by
    calc ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p
        ≤ ((∑ i, x i) / (Fintype.card ι : ℝ)) ^ p :=
          Real.rpow_le_rpow (by positivity) hmean_le hp0.le
      _ ≤ (∑ i, (x i) ^ p) / (Fintype.card ι : ℝ) := rpow_mean_ge hx_nonneg hp
      _ = (1 / (Fintype.card ι : ℝ)) * ∑ i, (x i) ^ p := by ring
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) hpow_le
    (one_div_nonneg.mpr hp0.le)
  have hlhs : (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p) ^ (1 / p) =
      (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hlhs] at hrpow
  simpa only [avgNumericalRadiusError_one_eq, x] using hrpow

end SingleErasure

/-! ### Optimality and Uniqueness for Equal-Norm Parseval Frames -/

section EqualNormParsevalOptimality

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

omit [FiniteDimensional 𝕜 E] in
private lemma nonempty_of_isParseval_of_finrank_pos {F : ι → E}
    (hF : IsParseval 𝕜 F) (hd : 0 < finrank 𝕜 E) : Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hsub : Subsingleton E := ⟨fun x y ↦ by
    have hp := hF (x - y)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hp
    have hnorm0 : ‖x - y‖ = 0 := sq_eq_zero_iff.mp hp.symm
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩
  have hfin0 : finrank 𝕜 E = 0 := Module.finrank_zero_of_subsingleton
  omega

private lemma avgNumericalRadiusError_one_canonicalDual_of_isEqualNormParseval
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {F : ι → E} (hF : IsEqualNormParseval 𝕜 F) (hd : 0 < finrank 𝕜 E)
    {p : ℝ} (hp : 0 < p) :
    avgNumericalRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) =
      (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  have : Nonempty ι := nonempty_of_isParseval_of_finrank_pos hF.isParseval hd
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι,
      (‖⟪canonicalDual 𝕜 F i, F i⟫_𝕜‖ + ‖F i‖ * ‖canonicalDual 𝕜 F i‖) / 2 =
        (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := fun i ↦ by
    rw [canonicalDual_eq_self hF.isParseval, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_norm, ← sq, ← hF.norm_sq_eq_finrank_div_card i]
    ring
  rw [avgNumericalRadiusError_one_eq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcancel : (1 / (Fintype.card ι : ℝ)) *
      ((Fintype.card ι : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p) =
      ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p := by
    field_simp [hcard.ne']
  rw [hcancel, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- For an equal-norm Parseval frame `F` in a positive-dimensional Hilbert space and `1 ≤ p`,
the optimal `1`-erasure `ℓ^p`-average numerical-radius error equals
`(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)` and is attained by `canonicalDual 𝕜 F`. -/
theorem isEqualNormParseval_optAvgNumericalRadiusErrorOne
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {F : ι → E} (hF : IsEqualNormParseval 𝕜 F) (hd : 0 < finrank 𝕜 E)
    {p : ℝ} (hp : 1 ≤ p) :
    optAvgNumericalRadiusErrorOne 𝕜 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∧
      canonicalDual 𝕜 F ∈ numOptimalDualsOne 𝕜 p F := by
  have : Nonempty ι := nonempty_of_isParseval_of_finrank_pos hF.isParseval hd
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcan_dual : IsDualFrame 𝕜 F (canonicalDual 𝕜 F) := isDualFrame_canonicalDual hF.isFrame
  have hcan_val : avgNumericalRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) =
      (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) :=
    avgNumericalRadiusError_one_canonicalDual_of_isEqualNormParseval hF hd hp0
  have hmem : (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∈
      { r | ∃ G, IsDualFrame 𝕜 F G ∧ r = avgNumericalRadiusError 𝕜 1 p F G } :=
    ⟨canonicalDual 𝕜 F, hcan_dual, hcan_val.symm⟩
  have hbdd : BddBelow { r | ∃ G, IsDualFrame 𝕜 F G ∧ r = avgNumericalRadiusError 𝕜 1 p F G } :=
    ⟨(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ), by
      rintro _ ⟨G, hG, rfl⟩
      exact finrank_div_card_le_avgNumericalRadiusError_one hp hG⟩
  have hopt : optAvgNumericalRadiusErrorOne 𝕜 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) :=
    le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ fun _ hr ↦ by
      rcases hr with ⟨G, hG, rfl⟩
      exact finrank_div_card_le_avgNumericalRadiusError_one hp hG)
  exact ⟨hopt, hcan_dual, hcan_val.trans hopt.symm⟩

private lemma norm_inner_and_mul_eq_of_avgNumericalRadiusError_one_eq [Nonempty ι]
    {p : ℝ} (hp : 1 < p) {F G : ι → E} (hG : IsDualFrame 𝕜 F G)
    (hopt : avgNumericalRadiusError 𝕜 1 p F G = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) :
    ∀ i, ‖⟪G i, F i⟫_𝕜‖ = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∧
      ‖F i‖ * ‖G i‖ = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  set x : ι → ℝ := fun i ↦ (‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2
  set y : ι → ℝ := fun i ↦ ‖⟪G i, F i⟫_𝕜‖
  have hy_nonneg : ∀ i, 0 ≤ y i := fun _ ↦ norm_nonneg _
  have hy_le_x : ∀ i, y i ≤ x i := fun i ↦ norm_inner_le_avg_singleton F G i
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ (hy_nonneg i).trans (hy_le_x i)
  have htr_y : (finrank 𝕜 E : ℝ) ≤ ∑ i, y i := by
    calc (finrank 𝕜 E : ℝ)
        = ‖(finrank 𝕜 E : 𝕜)‖ := by rw [RCLike.norm_natCast]
      _ = ‖∑ i, ⟪G i, F i⟫_𝕜‖ := by rw [hG.sum_inner_eq_finrank]
      _ ≤ ∑ i, y i := norm_sum_le _ _
  have hc_le_mean_y : c ≤ (∑ i, y i) / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right htr_y hcard.le
  have hx_pow_eq : (∑ i, (x i) ^ p) / (Fintype.card ι : ℝ) = c ^ p := by
    have h1 : ((1 / (Fintype.card ι : ℝ)) * ∑ i, (x i) ^ p) ^ (1 / p) = c := by
      simpa only [avgNumericalRadiusError_one_eq] using hopt
    have h2 := congrArg (fun t : ℝ ↦ t ^ p) h1
    have hnonneg_base : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i, (x i) ^ p :=
      mul_nonneg (one_div_nonneg.mpr hcard.le)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx_nonneg i) p)
    rw [← Real.rpow_mul hnonneg_base, one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
    linarith [show (1 / (Fintype.card ι : ℝ)) * ∑ i, (x i) ^ p =
      (∑ i, (x i) ^ p) / (Fintype.card ι : ℝ) by ring]
  have hy_pow_le_x : (∑ i, (y i) ^ p) / (Fintype.card ι : ℝ) ≤
      (∑ i, (x i) ^ p) / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hy_nonneg i) (hy_le_x i) hp0.le) hcard.le
  have hc_pow_le_y : c ^ p ≤ ((∑ i, y i) / (Fintype.card ι : ℝ)) ^ p :=
    Real.rpow_le_rpow hc_nonneg hc_le_mean_y hp0.le
  have hy_rpow_ge := rpow_mean_ge hy_nonneg hp.le
  have hx_eq_y : ∀ i, x i = y i := by
    have hdiv_eq : (∑ i, (y i) ^ p) / (Fintype.card ι : ℝ) =
        (∑ i, (x i) ^ p) / (Fintype.card ι : ℝ) := by linarith
    have hsum_diff : ∑ i, ((x i) ^ p - (y i) ^ p) = 0 := by
      rw [Finset.sum_sub_distrib, (div_left_inj₀ hcard.ne').mp hdiv_eq, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr (Real.rpow_le_rpow (hy_nonneg i) (hy_le_x i) hp0.le)).mp hsum_diff
    intro i
    exact Real.rpow_left_injOn hp0.ne' (hx_nonneg i) (hy_nonneg i)
      (sub_eq_zero.mp (hterm i (Finset.mem_univ i)))
  have hy_const : ∀ i j, y i = y j := (rpow_mean_eq_iff hy_nonneg hp).mp (by linarith)
  have hy_eq_c : ∀ i, y i = c := by
    have hmean_eq : (∑ i, y i) / (Fintype.card ι : ℝ) = c := by
      refine le_antisymm ?_ hc_le_mean_y
      by_contra hlt
      push Not at hlt
      have hstrict := Real.rpow_lt_rpow hc_nonneg hlt hp0
      linarith
    intro i
    have hsum_y : ∑ j, y j = (Fintype.card ι : ℝ) * y i := by
      calc ∑ j, y j = ∑ _ : ι, y i := Finset.sum_congr rfl fun j _ ↦ hy_const j i
        _ = (Fintype.card ι : ℝ) * y i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_y, mul_div_cancel_left₀ _ hcard.ne'] at hmean_eq
    exact hmean_eq
  intro i
  have hxy := hx_eq_y i
  have hyc := hy_eq_c i
  dsimp only [x, y] at hxy hyc
  exact ⟨hyc, by linarith⟩

/-- For an equal-norm Parseval frame `F` in a positive-dimensional Hilbert space and `1 < p`,
`canonicalDual 𝕜 F` is the unique `1`-erasure numerically optimal dual frame of `F`. -/
theorem isEqualNormParseval_unique_numOptimalDualsOne
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {F : ι → E} (hF : IsEqualNormParseval 𝕜 F) (hd : 0 < finrank 𝕜 E)
    {p : ℝ} (hp : 1 < p) :
    numOptimalDualsOne 𝕜 p F = {canonicalDual 𝕜 F} := by
  have : Nonempty ι := nonempty_of_isParseval_of_finrank_pos hF.isParseval hd
  have hcard_ne : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨hopt_val, hcan_mem⟩ :=
    isEqualNormParseval_optAvgNumericalRadiusErrorOne hF hd hp.le
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hcan_mem, fun G hG_mem ↦ ?_⟩
  obtain ⟨hG, hG_opt⟩ := mem_numOptimalDualsOne_iff.mp hG_mem
  rw [hopt_val] at hG_opt
  have hscalar := norm_inner_and_mul_eq_of_avgNumericalRadiusError_one_eq hp hG hG_opt
  set c : ℝ := (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)
  have hinner_eq_c : ∀ i, ⟪G i, F i⟫_𝕜 = (c : 𝕜) := by
    refine sum_norm_eq_const_and_sum_eq_imp_const ?_ (fun i ↦ (hscalar i).1)
    rw [hG.sum_inner_eq_finrank]
    dsimp only [c]
    rw [RCLike.ofReal_div, RCLike.ofReal_natCast, RCLike.ofReal_natCast,
      mul_div_cancel₀ _ hcard_ne]
  set U : ι → E := fun i ↦ G i - F i
  have hUF_zero : ∀ i, ⟪U i, F i⟫_𝕜 = 0 := fun i ↦ by
    have hsplit : ⟪G i, F i⟫_𝕜 = ⟪F i, F i⟫_𝕜 + ⟪U i, F i⟫_𝕜 := by
      rw [← inner_add_left, show F i + U i = G i by simp [U]]
    have hFF : ⟪F i, F i⟫_𝕜 = (c : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hF.norm_sq_eq_finrank_div_card i]
    rw [hinner_eq_c i, hFF] at hsplit
    exact add_left_cancel (by rw [add_zero]; exact hsplit.symm)
  have hFU_zero : ∀ i, ⟪F i, U i⟫_𝕜 = 0 := fun i ↦ by
    rw [← inner_conj_symm, hUF_zero i, map_zero]
  have hU_norm_sq : ∀ i, ‖U i‖ ^ 2 = 0 := fun i ↦ by
    have hFi_ne : F i ≠ 0 := hF.ne_zero_of_finrank_pos hd i
    have hFi_pos : 0 < ‖F i‖ := norm_pos_iff.mpr hFi_ne
    have hGi_norm : ‖G i‖ = ‖F i‖ := by
      have h1 : ‖F i‖ * ‖G i‖ = ‖F i‖ * ‖F i‖ := by
        rw [(hscalar i).2, ← sq, hF.norm_sq_eq_finrank_div_card i]
      exact mul_left_cancel₀ hFi_pos.ne' h1
    have hpyth : ‖G i‖ ^ 2 = ‖F i‖ ^ 2 + 2 * RCLike.re ⟪F i, U i⟫_𝕜 + ‖U i‖ ^ 2 := by
      rw [show G i = F i + U i by simp [U]]
      exact norm_add_sq _ _
    rw [hGi_norm, hFU_zero i, map_zero, mul_zero, add_zero] at hpyth
    linarith
  funext i
  have hUi0 : U i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hU_norm_sq i))
  rw [canonicalDual_eq_self hF.isParseval]
  exact sub_eq_zero.mp hUi0

end EqualNormParsevalOptimality

/-! ### Comparison Between Numerical-Radius and Frobenius-Norm Optimality -/

section FrobeniusComparison

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

/-- For an `A`-tight frame `F`, if `canonicalDual 𝕜 F` is a `1`-erasure numerically optimal dual
frame of `F` for `0 < p`, then `canonicalDual 𝕜 F` also minimizes the `1`-erasure `ℓ^p`-average
Frobenius-norm error among all dual frames `G` of `F`. -/
theorem IsTight.frobOptimalOne_of_canonicalDual_mem_numOptimalDualsOne
    {A p : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (hp : 0 < p)
    (hcan : canonicalDual 𝕜 F ∈ numOptimalDualsOne 𝕜 p F)
    {G : ι → E} (hG : IsDualFrame 𝕜 F G) :
    ((1 / (Fintype.card ι : ℝ)) * ∑ i, (‖F i‖ * ‖canonicalDual 𝕜 F i‖) ^ p) ^ (1 / p) ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ i, (‖F i‖ * ‖G i‖) ^ p) ^ (1 / p) := by
  have hA : 0 < A := hF.pos
  have hcan_eq_num :
      ((1 / (Fintype.card ι : ℝ)) * ∑ i, (‖F i‖ * ‖canonicalDual 𝕜 F i‖) ^ p) ^ (1 / p) =
        avgNumericalRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) := by
    rw [avgNumericalRadiusError_one_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [canonicalDual_eq_inv_smul hF i, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hA),
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hA.le) (sq_nonneg _)), sq]
    ring
  have hnum_le_G : avgNumericalRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) ≤
      avgNumericalRadiusError 𝕜 1 p F G := by
    rw [(mem_numOptimalDualsOne_iff.mp hcan).2, optAvgNumericalRadiusErrorOne_def]
    refine csInf_le ⟨0, ?_⟩ ⟨G, hG, rfl⟩
    rintro _ ⟨G', -, rfl⟩
    exact avgNumericalRadiusError_nonneg 1 p F G'
  have hG_le_frob : avgNumericalRadiusError 𝕜 1 p F G ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ i, (‖F i‖ * ‖G i‖) ^ p) ^ (1 / p) := by
    rw [avgNumericalRadiusError_one_eq]
    refine Real.rpow_le_rpow (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
        ((norm_nonneg ⟪G i, F i⟫_𝕜).trans (norm_inner_le_avg_singleton F G i)) p))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (one_div_nonneg.mpr (Nat.cast_nonneg _)))
      (one_div_nonneg.mpr hp.le)
    exact Real.rpow_le_rpow ((norm_nonneg ⟪G i, F i⟫_𝕜).trans (norm_inner_le_avg_singleton F G i))
      (avg_singleton_le_mul_norm F G i) hp.le
  exact hcan_eq_num.le.trans (hnum_le_G.trans hG_le_frob)

end FrobeniusComparison

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness: for the Mercedes--Benz equal-norm Parseval frame in
`EuclideanSpace ℝ (Fin 2)` at `p = 2`, the optimal `1`-erasure `ℓ^2`-average numerical-radius
error is `2 / 3` and the frame itself is the unique `1`-erasure numerically optimal dual. -/
theorem mercedesBenzParsevalFrameFinTwo_numOptimalDualsOne :
    optAvgNumericalRadiusErrorOne ℝ 2 mercedesBenzParsevalFrameFinTwo = 2 / 3 ∧
      numOptimalDualsOne ℝ 2 mercedesBenzParsevalFrameFinTwo =
        {mercedesBenzParsevalFrameFinTwo} := by
  have h := isEqualNormParseval_mercedesBenzParsevalFrameFinTwo
  have hd : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have h1 := (isEqualNormParseval_optAvgNumericalRadiusErrorOne h hd (by norm_num : (1 : ℝ) ≤ 2)).1
  have h2 := isEqualNormParseval_unique_numOptimalDualsOne h hd (by norm_num : (1 : ℝ) < 2)
  rw [canonicalDual_eq_self h.isParseval] at h2
  simp only [finrank_euclideanSpace_fin, Fintype.card_fin, Nat.cast_ofNat] at h1
  exact ⟨h1, h2⟩

end Witnesses

end Papers.arxiv_2508_07158

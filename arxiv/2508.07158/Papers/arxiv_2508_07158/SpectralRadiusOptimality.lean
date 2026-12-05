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

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2508_07158.FrobeniusOptimality
public import Papers.arxiv_2508_07158.NumericalRadiusOptimality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Dual Frames under the Spectral Radius and Cross-Measure Comparisons

This module formalizes Section 5 of Shankhadeep Mondal, Deguang Han, and R. N. Mohapatra,
*Designing optimal dual frames for $\ell^p$-average error optimization*, `arXiv:2508.07158`
(`Arxiv_lp_average.tex`), under standard Lean axioms:

* **Rank-one spectral radius and `1`-erasure closed form (`\eqref{equation2}`)**:
  `toReal_spectralRadius_rankOne`, `toReal_spectralRadius_erasureErrorOp_singleton`,
  `avgSpectralRadiusError`, `optAvgSpectralRadiusError`, `specOptimalDuals`,
  `avgSpectralRadiusError_one_eq`, and the lower bound
  `finrank_div_card_le_avgSpectralRadiusError_one`.
* **`1`-uniform dual optimality (`\label{prop3point2}`, Proposition 5.1, Corollary 5.2,
  Remark 5.3)**: `specOptimalDuals_one_iff_isOneUniformDual`,
  `isTight_isEqualNorm_specOptimalDuals_one_iff`,
  `isTight_isEqualNorm_canonicalDual_mem_specOptimalDuals`, and
  `uniformRedundancy_mem_specOptimalDuals`.
* **Span-disjointness spectral optimality (`\label{prop4point1}`, Theorem 5.5)**:
  `maxInvSqrtNorm`, `specMaxSet`, `specSubMaxSet`, `inner_canonicalDual_self_eq_norm_invSqrt_sq`,
  `canonicalDual_mem_specOptimalDuals_one_of_disjoint_span`, diagonal inner-product rigidity
  `specOptimalDuals_one_inner_eq_canonicalDual_of_disjoint_span`, sharp repaired uniqueness
  `canonicalDual_unique_specOptimalDuals_one_of_disjoint_span`, and the non-uniqueness witness
  `not_unique_specOptimalDuals_one_of_disjoint_span`.
* **Cross-measure comparisons (`\label{prop6point1}`, Proposition 5.6, Corollary 5.7,
  Proposition 5.8)**: `IsTight.canonicalDual_mem_numOptimalDualsOne_of_mem_specOptimalDuals`,
  `IsTight.canonicalDual_mem_frobOptimalDualsOne_of_mem_specOptimalDuals`, and
  `isEqualNormParseval_canonicalDual_mem_all_optimal`.
* **Non-tight frame witness and separation (Example 5.9, `Arxiv_lp_average.tex:842–874`)**:
  `exampleFrameFinTwo`, optimality of its canonical dual under the spectral radius, analysis of
  the `1`-parameter candidate `paperExampleCandidate` and full `2`-parameter dual family
  `exampleDualFamily`, and non-optimality of the canonical dual under the Frobenius norm.
-/

@[expose] public section
noncomputable section

open FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct ENNReal NNReal

namespace Papers.arxiv_2508_07158

/-! ### Spectral Radius of Rank-One Operators and `1`-Erasure Formula (`\eqref{equation2}`) -/

section RankOneAndDefinitions

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma isUnit_clm_of_bijective [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E)
    (hbij : Function.Bijective T) : IsUnit T := by
  let e : E ≃ₗ[𝕜] E := LinearEquiv.ofBijective T.toLinearMap hbij
  let Tinv : E →L[𝕜] E := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩
  · ext x
    exact e.apply_symm_apply x
  · ext x
    exact e.symm_apply_apply x

private lemma spectrum_rankOne_subset [FiniteDimensional 𝕜 E] (u y : E) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 (InnerProductSpace.rankOne 𝕜 u y)) :
    μ = 0 ∨ μ = ⟪y, u⟫_𝕜 := by
  by_cases hμ0 : μ = 0
  · exact Or.inl hμ0
  right
  rw [spectrum.mem_iff] at hμ
  set A : E →L[𝕜] E := algebraMap 𝕜 (E →L[𝕜] E) μ - InnerProductSpace.rankOne 𝕜 u y
  have hnbij : ¬ Function.Bijective A := fun hbij ↦ hμ (isUnit_clm_of_bijective A hbij)
  have hninj : ¬ Function.Injective A.toLinearMap := fun hinj ↦
    hnbij ((LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hinj |> fun hsurj ↦
      ⟨hinj, hsurj⟩)
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨v, hv0, hv_ne⟩ := hninj
  have heig : ⟪y, v⟫_𝕜 • u = μ • v := by
    have hA : A v = 0 := hv0
    simp only [A, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      InnerProductSpace.rankOne_apply] at hA
    exact (sub_eq_zero.mp hA).symm
  have hinner_ne : ⟪y, v⟫_𝕜 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at heig
    exact hv_ne ((smul_eq_zero.mp heig.symm).resolve_left hμ0)
  have hmul : ⟪y, v⟫_𝕜 * ⟪y, u⟫_𝕜 = μ * ⟪y, v⟫_𝕜 := by
    calc ⟪y, v⟫_𝕜 * ⟪y, u⟫_𝕜 = ⟪y, ⟪y, v⟫_𝕜 • u⟫_𝕜 := (inner_smul_right _ _ _).symm
      _ = ⟪y, μ • v⟫_𝕜 := by rw [heig]
      _ = μ * ⟪y, v⟫_𝕜 := inner_smul_right _ _ _
  rw [mul_comm μ] at hmul
  exact mul_left_cancel₀ hinner_ne hmul.symm

private lemma inner_mem_spectrum_rankOne (u y : E)
    (hne : ⟪y, u⟫_𝕜 ≠ 0) :
    ⟪y, u⟫_𝕜 ∈ spectrum 𝕜 (InnerProductSpace.rankOne 𝕜 u y) := by
  rw [spectrum.mem_iff]
  rintro ⟨U, hU⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, inner_zero_right] at hne
    exact hne rfl
  have hker : (U.val : E →L[𝕜] E) u = 0 := by
    rw [hU]
    simp [Algebra.algebraMap_eq_smul_one, InnerProductSpace.rankOne_apply]
  have hinv : (U.inv : E →L[𝕜] E) ((U.val : E →L[𝕜] E) u) = u := by
    have h1 := DFunLike.congr_fun U.inv_val u
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using h1
  rw [hker, map_zero] at hinv
  exact hu_ne hinv.symm

/-- On a finite-dimensional inner product space `E`, the real spectral radius of the rank-one
operator `x ↦ ⟪y, x⟫_𝕜 • u` equals `‖⟪y, u⟫_𝕜‖`. -/
theorem toReal_spectralRadius_rankOne [FiniteDimensional 𝕜 E] (u y : E) :
    (spectralRadius 𝕜 (InnerProductSpace.rankOne 𝕜 u y)).toReal = ‖⟪y, u⟫_𝕜‖ := by
  set T : E →L[𝕜] E := InnerProductSpace.rankOne 𝕜 u y
  have hle : spectralRadius 𝕜 T ≤ (‖⟪y, u⟫_𝕜‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    rcases spectrum_rankOne_subset u y hμ with rfl | rfl
    · simp
    · exact le_rfl
  by_cases h0 : ⟪y, u⟫_𝕜 = 0
  · have hle_real : (spectralRadius 𝕜 T).toReal ≤ 0 := by
      have h1 := ENNReal.toReal_mono (by simp) hle
      simpa [h0] using h1
    rw [h0, norm_zero]
    exact le_antisymm hle_real ENNReal.toReal_nonneg
  · have hge : (‖⟪y, u⟫_𝕜‖₊ : ℝ≥0∞) ≤ spectralRadius 𝕜 T := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun μ (_ : μ ∈ spectrum 𝕜 T) ↦ (‖μ‖₊ : ℝ≥0∞))
        ⟪y, u⟫_𝕜 (inner_mem_spectrum_rankOne u y h0)
    rw [le_antisymm hle hge]
    simp

/-- For a single erased index `{i}`, the real spectral radius of `erasureErrorOp 𝕜 F G {i}`
equals `‖⟪G i, F i⟫_𝕜‖`. -/
theorem toReal_spectralRadius_erasureErrorOp_singleton [FiniteDimensional 𝕜 E] [Fintype ι]
    (F G : ι → E) (i : ι) :
    (spectralRadius 𝕜 (erasureErrorOp 𝕜 F G {i})).toReal = ‖⟪G i, F i⟫_𝕜‖ := by
  rw [erasureErrorOp_singleton_eq_rankOne, toReal_spectralRadius_rankOne, norm_inner_symm]

variable [Fintype ι]

variable (𝕜) in
/-- The `ℓ^p`-average spectral-radius erasure error of a pair `(F, G)` over all `m`-element
erasure subsets `Λ ⊆ Finset.univ`. -/
def avgSpectralRadiusError (m : ℕ) (p : ℝ) (F G : ι → E) : ℝ :=
  ((1 / (Nat.choose (Fintype.card ι) m : ℝ)) *
    ∑ Λ ∈ Finset.univ.powersetCard m,
      (spectralRadius 𝕜 (erasureErrorOp 𝕜 F G Λ)).toReal ^ p) ^ (1 / p)

variable (𝕜) in
/-- Definitional equation for `avgSpectralRadiusError`. -/
theorem avgSpectralRadiusError_def (m : ℕ) (p : ℝ) (F G : ι → E) :
    avgSpectralRadiusError 𝕜 m p F G =
      ((1 / (Nat.choose (Fintype.card ι) m : ℝ)) *
        ∑ Λ ∈ Finset.univ.powersetCard m,
          (spectralRadius 𝕜 (erasureErrorOp 𝕜 F G Λ)).toReal ^ p) ^ (1 / p) :=
  rfl

/-- Nonnegativity of `avgSpectralRadiusError`. -/
theorem avgSpectralRadiusError_nonneg (m : ℕ) (p : ℝ) (F G : ι → E) :
    0 ≤ avgSpectralRadiusError 𝕜 m p F G := by
  rw [avgSpectralRadiusError_def]
  refine Real.rpow_nonneg (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_) _
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p

variable (𝕜) in
/-- The infimal `m`-erasure `ℓ^p`-average spectral-radius error over all dual frames `G` of `F`. -/
def optAvgSpectralRadiusError (m : ℕ) (p : ℝ) (F : ι → E) : ℝ :=
  sInf { r : ℝ | ∃ G : ι → E, IsDualFrame 𝕜 F G ∧ r = avgSpectralRadiusError 𝕜 m p F G }

variable (𝕜) in
/-- Definitional equation for `optAvgSpectralRadiusError`. -/
theorem optAvgSpectralRadiusError_def (m : ℕ) (p : ℝ) (F : ι → E) :
    optAvgSpectralRadiusError 𝕜 m p F =
      sInf { r : ℝ | ∃ G : ι → E, IsDualFrame 𝕜 F G ∧ r = avgSpectralRadiusError 𝕜 m p F G } :=
  rfl

variable (𝕜) in
/-- The set of `m`-erasure spectrally optimal dual frames of `F`. -/
def specOptimalDuals (m : ℕ) (p : ℝ) (F : ι → E) : Set (ι → E) :=
  { G : ι → E | IsDualFrame 𝕜 F G ∧
    avgSpectralRadiusError 𝕜 m p F G = optAvgSpectralRadiusError 𝕜 m p F }

variable (𝕜) in
/-- Definitional equation for `specOptimalDuals`. -/
theorem specOptimalDuals_def (m : ℕ) (p : ℝ) (F : ι → E) :
    specOptimalDuals 𝕜 m p F =
      { G : ι → E | IsDualFrame 𝕜 F G ∧
        avgSpectralRadiusError 𝕜 m p F G = optAvgSpectralRadiusError 𝕜 m p F } :=
  rfl

/-- Membership characterization for `specOptimalDuals`. -/
@[simp, grind =]
theorem mem_specOptimalDuals_iff {m : ℕ} {p : ℝ} {F G : ι → E} :
    G ∈ specOptimalDuals 𝕜 m p F ↔
      IsDualFrame 𝕜 F G ∧
        avgSpectralRadiusError 𝕜 m p F G = optAvgSpectralRadiusError 𝕜 m p F :=
  Iff.rfl

/-- **Equation (`\eqref{equation2}`)**: closed-form expression for the `1`-erasure `ℓ^p`-average
spectral-radius error. -/
theorem avgSpectralRadiusError_one_eq [FiniteDimensional 𝕜 E] (p : ℝ) (F G : ι → E) :
    avgSpectralRadiusError 𝕜 1 p F G =
      ((1 / (Fintype.card ι : ℝ)) * ∑ i, ‖⟪G i, F i⟫_𝕜‖ ^ p) ^ (1 / p) := by
  rw [avgSpectralRadiusError_def, Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, toReal_spectralRadius_erasureErrorOp_singleton]

/-- Universal lower bound on the `1`-erasure `ℓ^p`-average spectral-radius error for any dual
frame `G` of `F` when `1 ≤ p` and `ι` is nonempty. -/
theorem finrank_div_card_le_avgSpectralRadiusError_one [FiniteDimensional 𝕜 E] [Nonempty ι]
    {p : ℝ} (hp : 1 ≤ p) {F G : ι → E} (hG : IsDualFrame 𝕜 F G) :
    (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ≤ avgSpectralRadiusError 𝕜 1 p F G := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set y : ι → ℝ := fun i ↦ ‖⟪G i, F i⟫_𝕜‖
  have hy_nonneg : ∀ i, 0 ≤ y i := fun _ ↦ norm_nonneg _
  have htr : (finrank 𝕜 E : ℝ) ≤ ∑ i, y i := by
    calc (finrank 𝕜 E : ℝ)
        = ‖(finrank 𝕜 E : 𝕜)‖ := by rw [RCLike.norm_natCast]
      _ = ‖∑ i, ⟪G i, F i⟫_𝕜‖ := by rw [hG.sum_inner_eq_finrank]
      _ ≤ ∑ i, y i := norm_sum_le _ _
  have hmean_le : (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ≤ (∑ i, y i) / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right htr hcard.le
  have hpow_le : ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p ≤
      ((1 / (Fintype.card ι : ℝ)) * ∑ i, (y i) ^ p) := by
    calc ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p
        ≤ ((∑ i, y i) / (Fintype.card ι : ℝ)) ^ p :=
          Real.rpow_le_rpow (by positivity) hmean_le hp0.le
      _ ≤ (∑ i, (y i) ^ p) / (Fintype.card ι : ℝ) := rpow_mean_ge hy_nonneg hp
      _ = (1 / (Fintype.card ι : ℝ)) * ∑ i, (y i) ^ p := by ring
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) hpow_le
    (one_div_nonneg.mpr hp0.le)
  have hlhs : (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p) ^ (1 / p) =
      (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hlhs] at hrpow
  simpa only [avgSpectralRadiusError_one_eq, y] using hrpow

end RankOneAndDefinitions

/-! ### `1`-Uniform Duals and Spectral Optimality (`\label{prop3point2}`, Corollary 5.2, Remark 5.3)
-/

section UniformDualOptimality

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] [Nonempty ι]

/-- For any `1`-uniform dual `G` of `F` and `0 < p`, the `1`-erasure `ℓ^p`-average
spectral-radius error equals `(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)`. -/
theorem IsOneUniformDual.avgSpectralRadiusError_one_eq {p : ℝ} (hp : 0 < p)
    {F G : ι → E} (hG : IsOneUniformDual 𝕜 F G) :
    avgSpectralRadiusError 𝕜 1 p F G = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι, ‖⟪G i, F i⟫_𝕜‖ = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := fun i ↦ by
    have hval : ⟪G i, F i⟫_𝕜 = (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) := by
      rw [hG.inner_eq_finrank_div_card i, RCLike.ofReal_div, RCLike.ofReal_natCast,
        RCLike.ofReal_natCast]
    rw [hval, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  rw [Papers.arxiv_2508_07158.avgSpectralRadiusError_one_eq,
    Finset.sum_congr rfl (fun i _ ↦ congrArg (· ^ p) (hterm i)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, inv_mul_cancel_left₀ hcard.ne', ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Whenever `F` admits at least one `1`-uniform dual `G₀` and `1 ≤ p`, the optimal `1`-erasure
`ℓ^p`-average spectral-radius error equals `(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)`. -/
theorem optAvgSpectralRadiusError_one_eq_of_exists_isOneUniformDual
    {p : ℝ} (hp : 1 ≤ p) {F : ι → E} (hex : ∃ G₀ : ι → E, IsOneUniformDual 𝕜 F G₀) :
    optAvgSpectralRadiusError 𝕜 1 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  obtain ⟨G₀, hG₀⟩ := hex
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmem : (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∈
      { r : ℝ | ∃ G : ι → E, IsDualFrame 𝕜 F G ∧ r = avgSpectralRadiusError 𝕜 1 p F G } :=
    ⟨G₀, hG₀.isDualFrame, (hG₀.avgSpectralRadiusError_one_eq hp0).symm⟩
  have hbdd : BddBelow
      { r : ℝ | ∃ G : ι → E, IsDualFrame 𝕜 F G ∧ r = avgSpectralRadiusError 𝕜 1 p F G } :=
    ⟨(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ), by
      rintro _ ⟨G, hG, rfl⟩
      exact finrank_div_card_le_avgSpectralRadiusError_one hp hG⟩
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro _ ⟨G, hG, rfl⟩
  exact finrank_div_card_le_avgSpectralRadiusError_one hp hG

/-- **Proposition 5.1**: For `1 < p`, if `F` admits at least one
`1`-uniform dual frame, then `optAvgSpectralRadiusError 𝕜 1 p F = (finrank 𝕜 E : ℝ) /
(Fintype.card ι : ℝ)` and a family `G : ι → E` is a `1`-erasure spectrally optimal dual of `F`
if and only if `G` is a `1`-uniform dual of `F`. -/
theorem specOptimalDuals_one_iff_isOneUniformDual
    {p : ℝ} (hp : 1 < p) {F : ι → E} (hex : ∃ G₀ : ι → E, IsOneUniformDual 𝕜 F G₀) :
    optAvgSpectralRadiusError 𝕜 1 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∧
      ∀ G : ι → E, G ∈ specOptimalDuals 𝕜 1 p F ↔ IsOneUniformDual 𝕜 F G := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hopt := optAvgSpectralRadiusError_one_eq_of_exists_isOneUniformDual hp.le hex
  refine ⟨hopt, fun G ↦ ?_⟩
  rw [mem_specOptimalDuals_iff, hopt]
  refine ⟨fun ⟨hG, heq⟩ ↦ ?_, fun hG ↦ ⟨hG.isDualFrame, hG.avgSpectralRadiusError_one_eq hp0⟩⟩
  set c : ℝ := (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  set y : ι → ℝ := fun i ↦ ‖⟪G i, F i⟫_𝕜‖
  have hy_nonneg : ∀ i, 0 ≤ y i := fun _ ↦ norm_nonneg _
  have htr_y : (finrank 𝕜 E : ℝ) ≤ ∑ i, y i := by
    calc (finrank 𝕜 E : ℝ)
        = ‖(finrank 𝕜 E : 𝕜)‖ := by rw [RCLike.norm_natCast]
      _ = ‖∑ i, ⟪G i, F i⟫_𝕜‖ := by rw [hG.sum_inner_eq_finrank]
      _ ≤ ∑ i, y i := norm_sum_le _ _
  have hc_le_mean : c ≤ (∑ i, y i) / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right htr_y hcard.le
  have hy_pow_eq : (∑ i, (y i) ^ p) / (Fintype.card ι : ℝ) = c ^ p := by
    have h1 : ((1 / (Fintype.card ι : ℝ)) * ∑ i, (y i) ^ p) ^ (1 / p) = c := by
      simpa only [avgSpectralRadiusError_one_eq] using heq
    have h2 := congrArg (fun t : ℝ ↦ t ^ p) h1
    have hnonneg_base : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i, (y i) ^ p :=
      mul_nonneg (one_div_nonneg.mpr hcard.le)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy_nonneg i) p)
    rw [← Real.rpow_mul hnonneg_base, one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
    linarith [show (1 / (Fintype.card ι : ℝ)) * ∑ i, (y i) ^ p =
      (∑ i, (y i) ^ p) / (Fintype.card ι : ℝ) by ring]
  have hc_pow_le : c ^ p ≤ ((∑ i, y i) / (Fintype.card ι : ℝ)) ^ p :=
    Real.rpow_le_rpow hc_nonneg hc_le_mean hp0.le
  have hrpow_ge := rpow_mean_ge hy_nonneg hp.le
  have hy_const : ∀ i j, y i = y j :=
    (rpow_mean_eq_iff hy_nonneg hp).mp (by linarith)
  have hmean_eq : (∑ i, y i) / (Fintype.card ι : ℝ) = c := by
    refine le_antisymm ?_ hc_le_mean
    by_contra hlt
    push Not at hlt
    have hstrict := Real.rpow_lt_rpow hc_nonneg hlt hp0
    linarith
  have hy_eq_c : ∀ i, ‖⟪G i, F i⟫_𝕜‖ = c := fun i ↦ by
    have hsum_y : ∑ j, y j = (Fintype.card ι : ℝ) * y i := by
      calc ∑ j, y j = ∑ _ : ι, y i := Finset.sum_congr rfl fun j _ ↦ hy_const j i
        _ = (Fintype.card ι : ℝ) * y i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_y, mul_div_cancel_left₀ _ hcard.ne'] at hmean_eq
    exact hmean_eq
  refine ⟨hG, ⟨(c : 𝕜), ?_⟩⟩
  refine sum_norm_eq_const_and_sum_eq_imp_const ?_ hy_eq_c
  rw [hG.sum_inner_eq_finrank]
  dsimp only [c]
  rw [RCLike.ofReal_div, RCLike.ofReal_natCast, RCLike.ofReal_natCast,
    mul_div_cancel₀ _ hcard_ne]

/-- Specialization of Proposition 5.1 to an equal-norm `A`-tight frame `F`
for `1 < p`. -/
theorem isTight_isEqualNorm_specOptimalDuals_one_iff
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {A p : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (hp : 1 < p) :
    optAvgSpectralRadiusError 𝕜 1 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∧
      ∀ G : ι → E, G ∈ specOptimalDuals 𝕜 1 p F ↔ IsOneUniformDual 𝕜 F G :=
  specOptimalDuals_one_iff_isOneUniformDual hp
    ⟨canonicalDual 𝕜 F, isOneUniformDual_canonicalDual hF heq⟩

/-- **Corollary 5.2**: For an equal-norm `A`-tight frame `F` and `1 ≤ p`, `canonicalDual 𝕜 F` is a
`1`-erasure spectrally optimal dual frame of `F`. -/
theorem isTight_isEqualNorm_canonicalDual_mem_specOptimalDuals
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {A p : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (hp : 1 ≤ p) :
    canonicalDual 𝕜 F ∈ specOptimalDuals 𝕜 1 p F := by
  have hcan : IsOneUniformDual 𝕜 F (canonicalDual 𝕜 F) := isOneUniformDual_canonicalDual hF heq
  have hopt :=
    optAvgSpectralRadiusError_one_eq_of_exists_isOneUniformDual hp ⟨canonicalDual 𝕜 F, hcan⟩
  rw [mem_specOptimalDuals_iff, hopt]
  exact ⟨hcan.isDualFrame, hcan.avgSpectralRadiusError_one_eq (zero_lt_one.trans_le hp)⟩

/-- **Remark 5.3**: For `1 ≤ p`, any dual frame `G` of `F` having the uniform diagonal
inner-product distribution `⟪G i, F i⟫_𝕜 = (finrank 𝕜 E : 𝕜) / (Fintype.card ι : 𝕜)` belongs to
`specOptimalDuals 𝕜 1 p F`. -/
theorem uniformRedundancy_mem_specOptimalDuals
    {p : ℝ} (hp : 1 ≤ p) {F G : ι → E} (hG : IsDualFrame 𝕜 F G)
    (hunif : ∀ i : ι, ⟪G i, F i⟫_𝕜 = (finrank 𝕜 E : 𝕜) / (Fintype.card ι : 𝕜)) :
    G ∈ specOptimalDuals 𝕜 1 p F := by
  have h1u : IsOneUniformDual 𝕜 F G := ⟨hG, ⟨_, hunif⟩⟩
  have hopt := optAvgSpectralRadiusError_one_eq_of_exists_isOneUniformDual hp ⟨G, h1u⟩
  rw [mem_specOptimalDuals_iff, hopt]
  exact ⟨hG, h1u.avgSpectralRadiusError_one_eq (zero_lt_one.trans_le hp)⟩

end UniformDualOptimality

/-! ### Span-Disjointness Spectral Optimality Criterion (Theorem 5.5) -/

section Theorem55

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
  [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι] [Nonempty ι]

variable (𝕜) in
/-- Maximum norm `L = max_i ‖(frameOp 𝕜 F).invSqrt (F i)‖` over a nonempty finite index set. -/
def maxInvSqrtNorm (F : ι → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖(frameOp 𝕜 F).invSqrt (F i)‖

variable (𝕜) in
/-- The index subset `I₁ = { i | ‖(frameOp 𝕜 F).invSqrt (F i)‖ = maxInvSqrtNorm 𝕜 F }` where
`‖S_F⁻¹/² f_i‖` attains its maximum. -/
def specMaxSet (F : ι → E) : Set ι :=
  { i : ι | ‖(frameOp 𝕜 F).invSqrt (F i)‖ = maxInvSqrtNorm 𝕜 F }

variable (𝕜) in
/-- The complementary index subset `I₂ = { i | i ∉ specMaxSet 𝕜 F }`. -/
def specSubMaxSet (F : ι → E) : Set ι :=
  { i : ι | i ∉ specMaxSet 𝕜 F }

omit [FiniteDimensional 𝕜 E] in
variable (𝕜) in
/-- Definitional equation for `maxInvSqrtNorm`. -/
theorem maxInvSqrtNorm_def (F : ι → E) :
    maxInvSqrtNorm 𝕜 F =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖(frameOp 𝕜 F).invSqrt (F i)‖ :=
  rfl

omit [FiniteDimensional 𝕜 E] in
variable (𝕜) in
/-- Definitional equation for `specMaxSet`. -/
theorem specMaxSet_def (F : ι → E) :
    specMaxSet 𝕜 F = { i : ι | ‖(frameOp 𝕜 F).invSqrt (F i)‖ = maxInvSqrtNorm 𝕜 F } :=
  rfl

omit [FiniteDimensional 𝕜 E] in
variable (𝕜) in
/-- Definitional equation for `specSubMaxSet`. -/
theorem specSubMaxSet_def (F : ι → E) :
    specSubMaxSet 𝕜 F = { i : ι | i ∉ specMaxSet 𝕜 F } :=
  rfl

omit [FiniteDimensional 𝕜 E] in
/-- Every index `i` satisfies `‖(frameOp 𝕜 F).invSqrt (F i)‖ ≤ maxInvSqrtNorm 𝕜 F`. -/
theorem le_maxInvSqrtNorm (F : ι → E) (i : ι) :
    ‖(frameOp 𝕜 F).invSqrt (F i)‖ ≤ maxInvSqrtNorm 𝕜 F :=
  Finset.le_sup' (fun j ↦ ‖(frameOp 𝕜 F).invSqrt (F j)‖) (Finset.mem_univ i)

omit [FiniteDimensional 𝕜 E] in
/-- `specMaxSet 𝕜 F` is nonempty whenever `ι` is nonempty. -/
theorem specMaxSet_nonempty (F : ι → E) : (specMaxSet 𝕜 F).Nonempty := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖(frameOp 𝕜 F).invSqrt (F i)‖)
  exact ⟨i₀, hi₀.symm⟩

omit [FiniteDimensional 𝕜 E] [Nonempty ι] in
/-- Diagonal canonical-dual inner product identity:
`⟪canonicalDual 𝕜 F i, F i⟫_𝕜 = ((‖(frameOp 𝕜 F).invSqrt (F i)‖ ^ 2 : ℝ) : 𝕜)`. -/
theorem inner_canonicalDual_self_eq_norm_invSqrt_sq (F : ι → E) (i : ι) :
    ⟪canonicalDual 𝕜 F i, F i⟫_𝕜 = ((‖(frameOp 𝕜 F).invSqrt (F i)‖ ^ 2 : ℝ) : 𝕜) := by
  calc ⟪canonicalDual 𝕜 F i, F i⟫_𝕜
      = ⟪(frameOp 𝕜 F).invSqrt ((frameOp 𝕜 F).invSqrt (F i)), F i⟫_𝕜 := rfl
    _ = ⟪(frameOp 𝕜 F).invSqrt (F i), (frameOp 𝕜 F).invSqrt.adjoint (F i)⟫_𝕜 :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪(frameOp 𝕜 F).invSqrt (F i), (frameOp 𝕜 F).invSqrt (F i)⟫_𝕜 := by
          rw [ContinuousLinearMap.adjoint_invSqrt]
    _ = ((‖(frameOp 𝕜 F).invSqrt (F i)‖ ^ 2 : ℝ) : 𝕜) := by
          rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]

/-- For any frame `F` in a positive-dimensional inner product space, `0 < maxInvSqrtNorm 𝕜 F`. -/
theorem maxInvSqrtNorm_pos {F : ι → E} (hF : IsFrame 𝕜 F) (hd : 0 < finrank 𝕜 E) :
    0 < maxInvSqrtNorm 𝕜 F := by
  have hne_sum : (∑ i : ι, ⟪canonicalDual 𝕜 F i, F i⟫_𝕜) ≠ 0 := by
    rw [(isDualFrame_canonicalDual hF).sum_inner_eq_finrank]
    exact Nat.cast_ne_zero.mpr hd.ne'
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
  rw [inner_canonicalDual_self_eq_norm_invSqrt_sq] at hi₀
  have hnorm_ne : ‖(frameOp 𝕜 F).invSqrt (F i₀)‖ ≠ 0 := by
    intro h0
    apply hi₀
    simp [h0]
  exact (norm_pos_iff.mpr (norm_ne_zero_iff.mp hnorm_ne)).trans_le (le_maxInvSqrtNorm F i₀)

private lemma disjoint_span_perturbation_vanish_subMax {F U : ι → E}
    (hdisj : (Submodule.span 𝕜 (F '' specMaxSet 𝕜 F)) ⊓
      (Submodule.span 𝕜 (F '' specSubMaxSet 𝕜 F)) = ⊥)
    (hli : LinearIndependent 𝕜 (fun i : specSubMaxSet 𝕜 F ↦ F i.1))
    (hU : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • U i = 0) :
    (∀ i ∉ specMaxSet 𝕜 F, U i = 0) ∧
      ∀ s : Finset ι, (∀ i, i ∈ s ↔ i ∈ specMaxSet 𝕜 F) → ∑ i ∈ s, ⟪U i, F i⟫_𝕜 = 0 := by
  classical
  let I₁ : Finset ι := Finset.univ.filter (fun i ↦ i ∈ specMaxSet 𝕜 F)
  let I₂ : Finset ι := Finset.univ.filter (fun i ↦ i ∉ specMaxSet 𝕜 F)
  have hU_swap : ∀ x : E, ∑ i : ι, ⟪U i, x⟫_𝕜 • F i = 0 :=
    sum_inner_smul_eq_zero_comm.mp hU
  have hsplit_F : ∀ x : E,
      (∑ i ∈ I₁, ⟪U i, x⟫_𝕜 • F i) + (∑ i ∈ I₂, ⟪U i, x⟫_𝕜 • F i) = 0 := fun x ↦ by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hU_swap x
  have hI₁_F : ∀ x : E, ∑ i ∈ I₁, ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
    have hm1 : (∑ i ∈ I₁, ⟪U i, x⟫_𝕜 • F i) ∈ Submodule.span 𝕜 (F '' specMaxSet 𝕜 F) :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_image_of_mem F (Finset.mem_filter.mp hi).2))
    have hm2 : (∑ i ∈ I₂, ⟪U i, x⟫_𝕜 • F i) ∈ Submodule.span 𝕜 (F '' specSubMaxSet 𝕜 F) :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_image_of_mem F (Finset.mem_filter.mp hi).2))
    have hmem_inf : (∑ i ∈ I₁, ⟪U i, x⟫_𝕜 • F i) ∈
        (Submodule.span 𝕜 (F '' specMaxSet 𝕜 F)) ⊓
          (Submodule.span 𝕜 (F '' specSubMaxSet 𝕜 F)) :=
      ⟨hm1, eq_neg_of_add_eq_zero_left (hsplit_F x) ▸ Submodule.neg_mem _ hm2⟩
    rwa [hdisj, Submodule.mem_bot] at hmem_inf
  have hI₂_F : ∀ x : E, ∑ i ∈ I₂, ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
    have h := hsplit_F x
    rwa [hI₁_F x, zero_add] at h
  have hU_I₂ : ∀ i ∉ specMaxSet 𝕜 F, U i = 0 := by
    have hsub_sum : ∀ x : E, ∑ j : specSubMaxSet 𝕜 F, ⟪U j.1, x⟫_𝕜 • F j.1 = 0 := fun x ↦ by
      rw [Finset.sum_nbij (f := fun j : specSubMaxSet 𝕜 F ↦ ⟪U j.1, x⟫_𝕜 • F j.1)
        (g := fun i : ι ↦ ⟪U i, x⟫_𝕜 • F i) (fun j : specSubMaxSet 𝕜 F ↦ j.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)]
      rw [Finset.filter_congr fun i _ ↦ by rw [specSubMaxSet_def]]
      exact hI₂_F x
    intro i hi
    exact inner_self_eq_zero.mp (Fintype.linearIndependent_iff.mp hli
      (fun j ↦ ⟪U j.1, U i⟫_𝕜) (hsub_sum (U i)) ⟨i, hi⟩)
  have hI₁_U : ∀ y : E, ∑ i ∈ I₁, ⟪F i, y⟫_𝕜 • U i = 0 := fun y ↦ by
    refine ext_inner_right 𝕜 fun x ↦ ?_
    have h1 : ⟪∑ i ∈ I₁, ⟪F i, y⟫_𝕜 • U i, x⟫_𝕜 = ⟪y, ∑ i ∈ I₁, ⟪U i, x⟫_𝕜 • F i⟫_𝕜 := by
      rw [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
    rw [h1, hI₁_F x, inner_zero_right, inner_zero_left]
  have horth_sub : ∀ x : E, ∑ j : I₁, ⟪F j.1, x⟫_𝕜 • U j.1 = 0 := fun x ↦ by
    rw [Finset.sum_nbij (f := fun j : I₁ ↦ ⟪F j.1, x⟫_𝕜 • U j.1)
      (g := fun i : ι ↦ ⟪F i, x⟫_𝕜 • U i) (fun j : I₁ ↦ j.1)
      (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
    exact hI₁_U x
  refine ⟨hU_I₂, fun s hs ↦ ?_⟩
  have hs_eq : s = I₁ := by
    ext i
    rw [hs i]
    exact ⟨fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
      fun hi ↦ (Finset.mem_filter.mp hi).2⟩
  subst hs_eq
  rw [← Finset.sum_nbij (f := fun j : I₁ ↦ ⟪U j.1, F j.1⟫_𝕜)
    (g := fun i : ι ↦ ⟪U i, F i⟫_𝕜) (fun j : I₁ ↦ j.1)
    (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
  exact (sum_inner_perturbation_eq_zero horth_sub).1

/-- **Theorem 5.5**: If `F` is a frame in a positive-dimensional Hilbert
space, `1 ≤ p`, the spans of `F '' specMaxSet 𝕜 F` and `F '' specSubMaxSet 𝕜 F` intersect
trivially, and `{F i : i ∈ specSubMaxSet 𝕜 F}` is linearly independent, then `canonicalDual 𝕜 F`
is a `1`-erasure spectrally optimal dual frame of `F`. -/
theorem canonicalDual_mem_specOptimalDuals_one_of_disjoint_span
    {F : ι → E} (hF : IsFrame 𝕜 F) (hd : 0 < finrank 𝕜 E) {p : ℝ} (hp : 1 ≤ p)
    (hdisj : (Submodule.span 𝕜 (F '' specMaxSet 𝕜 F)) ⊓
      (Submodule.span 𝕜 (F '' specSubMaxSet 𝕜 F)) = ⊥)
    (hli : LinearIndependent 𝕜 (fun i : specSubMaxSet 𝕜 F ↦ F i.1)) :
    canonicalDual 𝕜 F ∈ specOptimalDuals 𝕜 1 p F := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set Ftilde : ι → E := canonicalDual 𝕜 F
  set c : ℝ := maxInvSqrtNorm 𝕜 F ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (maxInvSqrtNorm_pos hF hd)
  let I₁ : Finset ι := Finset.univ.filter (fun i ↦ i ∈ specMaxSet 𝕜 F)
  have hI₁_ne : I₁.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := specMaxSet_nonempty (𝕜 := 𝕜) F
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hI₁_card_pos : (0 : ℝ) < (I₁.card : ℝ) := Nat.cast_pos.mpr hI₁_ne.card_pos
  have : Nonempty I₁ := hI₁_ne.coe_sort
  have hcanon_inner_I₁ : ∀ i ∈ I₁, ⟪Ftilde i, F i⟫_𝕜 = (c : 𝕜) := fun i hi ↦ by
    rw [inner_canonicalDual_self_eq_norm_invSqrt_sq, (Finset.mem_filter.mp hi).2]
  have hcanon_le : ∀ G : ι → E, IsDualFrame 𝕜 F G →
      avgSpectralRadiusError 𝕜 1 p F Ftilde ≤ avgSpectralRadiusError 𝕜 1 p F G := by
    intro G hG
    obtain ⟨U, hGU, hU⟩ := (isDualFrame_iff_exists_perturbation hF).mp hG
    obtain ⟨hU_I₂, htr_I₁_fn⟩ := disjoint_span_perturbation_vanish_subMax hdisj hli hU
    have htr_I₁ : ∑ i ∈ I₁, ⟪U i, F i⟫_𝕜 = 0 :=
      htr_I₁_fn I₁ fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
    have hsplitG := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ i ∈ specMaxSet 𝕜 F) (fun i ↦ ‖⟪G i, F i⟫_𝕜‖ ^ p)).symm
    have hsplitF := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ i ∈ specMaxSet 𝕜 F) (fun i ↦ ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p)).symm
    have hI₂_eq :
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ specMaxSet 𝕜 F), ‖⟪G i, F i⟫_𝕜‖ ^ p =
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ specMaxSet 𝕜 F), ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hGU i, hU_I₂ i (Finset.mem_filter.mp hi).2, add_zero]
    let a : I₁ → ℝ := fun j ↦ RCLike.re ⟪U j.1, F j.1⟫_𝕜
    have hsum_a : ∑ j : I₁, a j = 0 := by
      have h1 : ∑ j : I₁, a j = RCLike.re (∑ i ∈ I₁, ⟪U i, F i⟫_𝕜) := by
        rw [map_sum]
        exact Finset.sum_nbij (f := fun j : I₁ ↦ RCLike.re ⟪U j.1, F j.1⟫_𝕜)
          (g := fun i : ι ↦ RCLike.re ⟪U i, F i⟫_𝕜) (fun j : I₁ ↦ j.1)
          (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [h1, htr_I₁, map_zero]
    have hbound_I₁ : (I₁.card : ℝ) * c ^ p ≤ ∑ i ∈ I₁, ‖⟪G i, F i⟫_𝕜‖ ^ p := by
      have hmean_ge : c ≤ (∑ j : I₁, |c + a j|) / (I₁.card : ℝ) := by
        have hsum_ge : (I₁.card : ℝ) * c ≤ ∑ j : I₁, |c + a j| := by
          calc (I₁.card : ℝ) * c = ∑ j : I₁, (c + a j) := by
                rw [Finset.sum_add_distrib, hsum_a, add_zero, Finset.sum_const,
                  Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            _ ≤ ∑ j : I₁, |c + a j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
        exact (le_div_iff₀' hI₁_card_pos).mpr hsum_ge
      have hpow_le : (I₁.card : ℝ) * c ^ p ≤ ∑ j : I₁, |c + a j| ^ p := by
        have h1 := Real.rpow_le_rpow hc_pos.le hmean_ge hp0.le
        have h2 : ((∑ j : I₁, |c + a j|) / (I₁.card : ℝ)) ^ p ≤
            (∑ j : I₁, |c + a j| ^ p) / (I₁.card : ℝ) := by
          simpa only [Fintype.card_coe] using
            rpow_mean_ge (x := fun j : I₁ ↦ |c + a j|) (fun _ ↦ abs_nonneg _) hp
        have h3 : c ^ p ≤ (∑ j : I₁, |c + a j| ^ p) / (I₁.card : ℝ) := h1.trans h2
        exact (le_div_iff₀' hI₁_card_pos).mp h3
      have hterm_le : ∀ j : I₁, |c + a j| ^ p ≤ ‖⟪G j.1, F j.1⟫_𝕜‖ ^ p := fun j ↦ by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        have hre : RCLike.re ⟪G j.1, F j.1⟫_𝕜 = c + a j := by
          rw [hGU j.1, inner_add_left, hcanon_inner_I₁ j.1 j.2, map_add, RCLike.ofReal_re]
        calc |c + a j| = |RCLike.re ⟪G j.1, F j.1⟫_𝕜| := by rw [hre]
          _ ≤ ‖⟪G j.1, F j.1⟫_𝕜‖ := RCLike.abs_re_le_norm _
      have hbij : ∑ j : I₁, ‖⟪G j.1, F j.1⟫_𝕜‖ ^ p = ∑ i ∈ I₁, ‖⟪G i, F i⟫_𝕜‖ ^ p :=
        Finset.sum_nbij (f := fun j : I₁ ↦ ‖⟪G j.1, F j.1⟫_𝕜‖ ^ p)
          (g := fun i : ι ↦ ‖⟪G i, F i⟫_𝕜‖ ^ p) (fun j : I₁ ↦ j.1)
          (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      exact hpow_le.trans ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans hbij.le)
    have hI₁_rhs : ∑ i ∈ I₁, ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p = (I₁.card : ℝ) * c ^ p := by
      have hterm : ∀ i ∈ I₁, ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p = c ^ p := fun i hi ↦ by
        rw [hcanon_inner_I₁ i hi, RCLike.norm_ofReal, abs_of_pos hc_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hsum_le : ∑ i : ι, ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p ≤ ∑ i : ι, ‖⟪G i, F i⟫_𝕜‖ ^ p := by
      dsimp [I₁] at hbound_I₁ hI₁_rhs
      linarith
    rw [avgSpectralRadiusError_one_eq, avgSpectralRadiusError_one_eq]
    refine Real.rpow_le_rpow (mul_nonneg (one_div_nonneg.mpr hcard.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)) ?_
      (one_div_nonneg.mpr hp0.le)
    exact mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hcard.le)
  have hcanon_dual : IsDualFrame 𝕜 F Ftilde := isDualFrame_canonicalDual hF
  have hopt_eq : optAvgSpectralRadiusError 𝕜 1 p F = avgSpectralRadiusError 𝕜 1 p F Ftilde := by
    rw [optAvgSpectralRadiusError_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgSpectralRadiusError_nonneg 1 p F G⟩
        ⟨Ftilde, hcanon_dual, rfl⟩
    · refine le_csInf ⟨_, Ftilde, hcanon_dual, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩
      exact hcanon_le G hG
  exact ⟨hcanon_dual, hopt_eq.symm⟩

/-- Diagonal inner-product rigidity in Theorem 5.5: for `1 < p`, every
`G ∈ specOptimalDuals 𝕜 1 p F` has the exact same diagonal inner products `⟪G i, F i⟫_𝕜` as
`canonicalDual 𝕜 F`. -/
theorem specOptimalDuals_one_inner_eq_canonicalDual_of_disjoint_span
    {F : ι → E} (hF : IsFrame 𝕜 F) (hd : 0 < finrank 𝕜 E) {p : ℝ} (hp : 1 < p)
    (hdisj : (Submodule.span 𝕜 (F '' specMaxSet 𝕜 F)) ⊓
      (Submodule.span 𝕜 (F '' specSubMaxSet 𝕜 F)) = ⊥)
    (hli : LinearIndependent 𝕜 (fun i : specSubMaxSet 𝕜 F ↦ F i.1))
    {G : ι → E} (hG_mem : G ∈ specOptimalDuals 𝕜 1 p F) :
    ∀ i : ι, ⟪G i, F i⟫_𝕜 = ⟪canonicalDual 𝕜 F i, F i⟫_𝕜 := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcan_mem := canonicalDual_mem_specOptimalDuals_one_of_disjoint_span hF hd hp.le hdisj hli
  obtain ⟨hG, hG_opt⟩ := mem_specOptimalDuals_iff.mp hG_mem
  rw [← (mem_specOptimalDuals_iff.mp hcan_mem).2] at hG_opt
  set Ftilde : ι → E := canonicalDual 𝕜 F
  set c : ℝ := maxInvSqrtNorm 𝕜 F ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (maxInvSqrtNorm_pos hF hd)
  let I₁ : Finset ι := Finset.univ.filter (fun i ↦ i ∈ specMaxSet 𝕜 F)
  have hI₁_ne : I₁.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := specMaxSet_nonempty (𝕜 := 𝕜) F
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hI₁_card_pos : (0 : ℝ) < (I₁.card : ℝ) := Nat.cast_pos.mpr hI₁_ne.card_pos
  have : Nonempty I₁ := hI₁_ne.coe_sort
  have hcanon_inner_I₁ : ∀ i ∈ I₁, ⟪Ftilde i, F i⟫_𝕜 = (c : 𝕜) := fun i hi ↦ by
    rw [inner_canonicalDual_self_eq_norm_invSqrt_sq, (Finset.mem_filter.mp hi).2]
  obtain ⟨U, hGU, hU⟩ := (isDualFrame_iff_exists_perturbation hF).mp hG
  obtain ⟨hU_I₂, htr_I₁_fn⟩ := disjoint_span_perturbation_vanish_subMax hdisj hli hU
  have htr_I₁ : ∑ i ∈ I₁, ⟪U i, F i⟫_𝕜 = 0 :=
    htr_I₁_fn I₁ fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
  have hsum_eq : ∑ i : ι, ‖⟪G i, F i⟫_𝕜‖ ^ p = ∑ i : ι, ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p := by
    have h1 := congrArg (fun t : ℝ ↦ t ^ p) hG_opt
    rw [avgSpectralRadiusError_one_eq, avgSpectralRadiusError_one_eq,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact (mul_le_mul_iff_of_pos_left (one_div_pos.mpr hcard)).mp h1.le |>.antisymm
      ((mul_le_mul_iff_of_pos_left (one_div_pos.mpr hcard)).mp h1.ge)
  have hsplitG := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ i ∈ specMaxSet 𝕜 F) (fun i ↦ ‖⟪G i, F i⟫_𝕜‖ ^ p)).symm
  have hsplitF := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ i ∈ specMaxSet 𝕜 F) (fun i ↦ ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p)).symm
  have hI₂_eq :
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ specMaxSet 𝕜 F), ‖⟪G i, F i⟫_𝕜‖ ^ p =
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ specMaxSet 𝕜 F), ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hGU i, hU_I₂ i (Finset.mem_filter.mp hi).2, add_zero]
  have hI₁_rhs : ∑ i ∈ I₁, ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p = (I₁.card : ℝ) * c ^ p := by
    have hterm : ∀ i ∈ I₁, ‖⟪Ftilde i, F i⟫_𝕜‖ ^ p = c ^ p := fun i hi ↦ by
      rw [hcanon_inner_I₁ i hi, RCLike.norm_ofReal, abs_of_pos hc_pos]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hI₁_eq : ∑ i ∈ I₁, ‖⟪G i, F i⟫_𝕜‖ ^ p = (I₁.card : ℝ) * c ^ p := by
    dsimp [I₁] at hI₁_rhs
    linarith
  let a : I₁ → ℝ := fun j ↦ RCLike.re ⟪U j.1, F j.1⟫_𝕜
  let b : I₁ → ℝ := fun j ↦ RCLike.im ⟪U j.1, F j.1⟫_𝕜
  have hsum_a : ∑ j : I₁, a j = 0 := by
    have h1 : ∑ j : I₁, a j = RCLike.re (∑ i ∈ I₁, ⟪U i, F i⟫_𝕜) := by
      rw [map_sum]
      exact Finset.sum_nbij (f := fun j : I₁ ↦ RCLike.re ⟪U j.1, F j.1⟫_𝕜)
        (g := fun i : ι ↦ RCLike.re ⟪U i, F i⟫_𝕜) (fun j : I₁ ↦ j.1)
        (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [h1, htr_I₁, map_zero]
  have habs_le_norm : ∀ j : I₁, |c + a j| ≤ ‖⟪G j.1, F j.1⟫_𝕜‖ := fun j ↦ by
    have hre : RCLike.re ⟪G j.1, F j.1⟫_𝕜 = c + a j := by
      rw [hGU j.1, inner_add_left, hcanon_inner_I₁ j.1 j.2, map_add, RCLike.ofReal_re]
    calc |c + a j| = |RCLike.re ⟪G j.1, F j.1⟫_𝕜| := by rw [hre]
      _ ≤ ‖⟪G j.1, F j.1⟫_𝕜‖ := RCLike.abs_re_le_norm _
  have hsum_norm_I₁ : ∑ j : I₁, ‖⟪G j.1, F j.1⟫_𝕜‖ ^ p = (I₁.card : ℝ) * c ^ p := by
    have hbij : ∑ j : I₁, ‖⟪G j.1, F j.1⟫_𝕜‖ ^ p = ∑ i ∈ I₁, ‖⟪G i, F i⟫_𝕜‖ ^ p :=
      Finset.sum_nbij (f := fun j : I₁ ↦ ‖⟪G j.1, F j.1⟫_𝕜‖ ^ p)
        (g := fun i : ι ↦ ‖⟪G i, F i⟫_𝕜‖ ^ p) (fun j : I₁ ↦ j.1)
        (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    exact hbij.trans hI₁_eq
  have hsum_abs_pow_le : ∑ j : I₁, |c + a j| ^ p ≤ (I₁.card : ℝ) * c ^ p :=
    (Finset.sum_le_sum fun j _ ↦
      Real.rpow_le_rpow (abs_nonneg _) (habs_le_norm j) hp0.le).trans hsum_norm_I₁.le
  have hmean_ge : c ≤ (∑ j : I₁, |c + a j|) / (I₁.card : ℝ) := by
    have hsum_ge : (I₁.card : ℝ) * c ≤ ∑ j : I₁, |c + a j| := by
      calc (I₁.card : ℝ) * c = ∑ j : I₁, (c + a j) := by
            rw [Finset.sum_add_distrib, hsum_a, add_zero, Finset.sum_const,
              Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ j : I₁, |c + a j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
    exact (le_div_iff₀' hI₁_card_pos).mpr hsum_ge
  have hc_pow_le : c ^ p ≤ ((∑ j : I₁, |c + a j|) / (I₁.card : ℝ)) ^ p :=
    Real.rpow_le_rpow hc_pos.le hmean_ge hp0.le
  have hrpow_ge : ((∑ j : I₁, |c + a j|) / (I₁.card : ℝ)) ^ p ≤
      (∑ j : I₁, |c + a j| ^ p) / (I₁.card : ℝ) := by
    simpa only [Fintype.card_coe] using
      rpow_mean_ge (x := fun j : I₁ ↦ |c + a j|) (fun _ ↦ abs_nonneg _) hp.le
  have hdiv_le : (∑ j : I₁, |c + a j| ^ p) / (I₁.card : ℝ) ≤ c ^ p :=
    (div_le_iff₀' hI₁_card_pos).mpr hsum_abs_pow_le
  have habs_const : ∀ j₁ j₂ : I₁, |c + a j₁| = |c + a j₂| := by
    refine (rpow_mean_eq_iff (x := fun j : I₁ ↦ |c + a j|) (fun _ ↦ abs_nonneg _) hp).mp ?_
    simp only [Fintype.card_coe]
    linarith
  have hmean_eq : (∑ j : I₁, |c + a j|) / (I₁.card : ℝ) = c := by
    refine le_antisymm ?_ hmean_ge
    by_contra hlt
    push Not at hlt
    have hstrict := Real.rpow_lt_rpow hc_pos.le hlt hp0
    linarith [hstrict, hrpow_ge, hdiv_le]
  have hnonneg_ca : ∀ j : I₁, 0 ≤ c + a j := by
    have hdiff_sum : ∑ j : I₁, (|c + a j| - (c + a j)) = 0 := by
      rw [Finset.sum_sub_distrib, (div_eq_iff hI₁_card_pos.ne').mp hmean_eq,
        Finset.sum_add_distrib, hsum_a, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm c (I₁.card : ℝ), sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (le_abs_self _)).mp hdiff_sum
    intro j
    have heq_abs : |c + a j| = c + a j := sub_eq_zero.mp (hterm j (Finset.mem_univ j))
    rw [← heq_abs]
    exact abs_nonneg _
  have ha_zero : ∀ j : I₁, a j = 0 :=
    abs_add_const_eq_imp_zero_of_nonneg hsum_a hnonneg_ca habs_const
  have hnorm_eq_abs : ∀ j : I₁, ‖⟪G j.1, F j.1⟫_𝕜‖ = |c + a j| := by
    have hdiff_sum : ∑ j : I₁, (‖⟪G j.1, F j.1⟫_𝕜‖ ^ p - |c + a j| ^ p) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_norm_I₁,
        le_antisymm hsum_abs_pow_le ((le_div_iff₀' hI₁_card_pos).mp (hc_pow_le.trans hrpow_ge)),
        sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) (habs_le_norm j) hp0.le)).mp hdiff_sum
    intro j
    exact Real.rpow_left_injOn hp0.ne' (norm_nonneg _) (abs_nonneg (c + a j))
      (sub_eq_zero.mp (hterm j (Finset.mem_univ j)))
  have hb_zero : ∀ j : I₁, b j = 0 := fun j ↦ by
    have hre : RCLike.re ⟪G j.1, F j.1⟫_𝕜 = c := by
      rw [hGU j.1, inner_add_left, hcanon_inner_I₁ j.1 j.2, map_add, RCLike.ofReal_re]
      change c + a j = c
      rw [ha_zero j, add_zero]
    have him : RCLike.im ⟪G j.1, F j.1⟫_𝕜 = b j := by
      rw [hGU j.1, inner_add_left, hcanon_inner_I₁ j.1 j.2, map_add, RCLike.ofReal_im, zero_add]
    have hnorm_c : ‖⟪G j.1, F j.1⟫_𝕜‖ = c := by
      rw [hnorm_eq_abs j, ha_zero j, add_zero, abs_of_pos hc_pos]
    have hsq : ‖⟪G j.1, F j.1⟫_𝕜‖ ^ 2 =
        RCLike.re ⟪G j.1, F j.1⟫_𝕜 * RCLike.re ⟪G j.1, F j.1⟫_𝕜 +
          RCLike.im ⟪G j.1, F j.1⟫_𝕜 * RCLike.im ⟪G j.1, F j.1⟫_𝕜 :=
      RCLike.norm_sq_eq_def
    rw [hnorm_c, hre, him] at hsq
    nlinarith
  intro i
  by_cases hi : i ∈ specMaxSet 𝕜 F
  · let j : I₁ := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hinner_U0 : ⟪U i, F i⟫_𝕜 = 0 := by
      apply RCLike.ext
      · rw [map_zero]
        exact ha_zero j
      · rw [map_zero]
        exact hb_zero j
    rw [hGU i, inner_add_left, hinner_U0, add_zero]
  · rw [hGU i, hU_I₂ i hi, add_zero]

/-- Sharp uniqueness variant of Theorem 5.5: when
`{F i : i ∈ specMaxSet 𝕜 F}` is also linearly independent, `canonicalDual 𝕜 F` is the unique
`1`-erasure spectrally optimal dual frame of `F` for `1 < p`. -/
theorem canonicalDual_unique_specOptimalDuals_one_of_disjoint_span
    {F : ι → E} (hF : IsFrame 𝕜 F) (hd : 0 < finrank 𝕜 E) {p : ℝ} (hp : 1 < p)
    (hdisj : (Submodule.span 𝕜 (F '' specMaxSet 𝕜 F)) ⊓
      (Submodule.span 𝕜 (F '' specSubMaxSet 𝕜 F)) = ⊥)
    (hli_max : LinearIndependent 𝕜 (fun i : specMaxSet 𝕜 F ↦ F i.1))
    (hli_sub : LinearIndependent 𝕜 (fun i : specSubMaxSet 𝕜 F ↦ F i.1)) :
    canonicalDual 𝕜 F ∈ specOptimalDuals 𝕜 1 p F ∧
      ∀ G ∈ specOptimalDuals 𝕜 1 p F, G = canonicalDual 𝕜 F := by
  classical
  refine ⟨canonicalDual_mem_specOptimalDuals_one_of_disjoint_span hF hd hp.le hdisj hli_sub, ?_⟩
  intro G hG_mem
  obtain ⟨hG, _⟩ := mem_specOptimalDuals_iff.mp hG_mem
  obtain ⟨U, hGU, hU⟩ := (isDualFrame_iff_exists_perturbation hF).mp hG
  obtain ⟨hU_I₂, _⟩ := disjoint_span_perturbation_vanish_subMax hdisj hli_sub hU
  have hU_swap := sum_inner_smul_eq_zero_comm.mp hU
  have hsplit_F : ∀ x : E,
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ specMaxSet 𝕜 F), ⟪U i, x⟫_𝕜 • F i) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ specMaxSet 𝕜 F), ⟪U i, x⟫_𝕜 • F i) = 0 :=
    fun x ↦ by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact hU_swap x
  have hI₁_F : ∀ x : E,
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ specMaxSet 𝕜 F), ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ specMaxSet 𝕜 F), ⟪U i, x⟫_𝕜 • F i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hU_I₂ i (Finset.mem_filter.mp hi).2, inner_zero_left,
        zero_smul]
    have h1 := hsplit_F x
    rwa [h2, add_zero] at h1
  have hU_I₁ : ∀ i ∈ specMaxSet 𝕜 F, U i = 0 := by
    have hsub_sum : ∀ x : E, ∑ j : specMaxSet 𝕜 F, ⟪U j.1, x⟫_𝕜 • F j.1 = 0 := fun x ↦ by
      rw [Finset.sum_nbij (f := fun j : specMaxSet 𝕜 F ↦ ⟪U j.1, x⟫_𝕜 • F j.1)
        (g := fun i : ι ↦ ⟪U i, x⟫_𝕜 • F i) (fun j : specMaxSet 𝕜 F ↦ j.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)]
      exact hI₁_F x
    intro i hi
    exact inner_self_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_max
      (fun j ↦ ⟪U j.1, U i⟫_𝕜) (hsub_sum (U i)) ⟨i, hi⟩)
  funext i
  by_cases hi : i ∈ specMaxSet 𝕜 F
  · rw [hGU i, hU_I₁ i hi, add_zero]
  · rw [hGU i, hU_I₂ i hi, add_zero]

/-- Witness showing that uniqueness in Theorem 5.5 does not hold without
linear independence on `specMaxSet`: for the `4`-element Parseval frame
`{(1/√2, 0), (-1/√2, 0), (0, 1/√2), (0, -1/√2)}` in `EuclideanSpace ℝ (Fin 2)`, all hypotheses
of Theorem 5.5 hold (`specSubMaxSet = ∅`), yet `G ≠ canonicalDual ℝ F` is also `1`-erasure
spectrally optimal for every `1 ≤ p`. -/
theorem not_unique_specOptimalDuals_one_of_disjoint_span {p : ℝ} (hp : 1 ≤ p) :
    let F : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      match i with
      | 0 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![1, 0]
      | 1 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![-1, 0]
      | 2 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![0, 1]
      | 3 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![0, -1]
    let G : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      match i with
      | 0 => F 0 + WithLp.toLp 2 ![0, 1]
      | 1 => F 1 + WithLp.toLp 2 ![0, 1]
      | 2 => F 2
      | 3 => F 3
    IsFrame ℝ F ∧
      (Submodule.span ℝ (F '' specMaxSet ℝ F)) ⊓
        (Submodule.span ℝ (F '' specSubMaxSet ℝ F)) = ⊥ ∧
      LinearIndependent ℝ (fun i : specSubMaxSet ℝ F ↦ F i.1) ∧
      canonicalDual ℝ F ∈ specOptimalDuals ℝ 1 p F ∧
      G ∈ specOptimalDuals ℝ 1 p F ∧
      G ≠ canonicalDual ℝ F := by
  dsimp only
  set F : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with
    | 0 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![1, 0]
    | 1 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![-1, 0]
    | 2 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![0, 1]
    | 3 => (1 / Real.sqrt 2) • WithLp.toLp 2 ![0, -1]
  set G : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with
    | 0 => F 0 + WithLp.toLp 2 ![0, 1]
    | 1 => F 1 + WithLp.toLp 2 ![0, 1]
    | 2 => F 2
    | 3 => F 3
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_s2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hs2]
  have hparseval : IsParseval ℝ F := by
    intro x
    rw [Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [F, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring_nf
    rw [inv_pow, hs2]
    ring
  have heq_norm : IsEqualNorm F := by
    rw [isEqualNorm_iff_norm_sq]
    intro i j
    have hnorm : ∀ k : Fin 4, ‖F k‖ ^ 2 = 1 / 2 := fun k ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases k <;> simp [F]
    rw [hnorm i, hnorm j]
  have hcanon : canonicalDual ℝ F = F := canonicalDual_eq_self hparseval
  have hsub_empty : IsEmpty (specSubMaxSet ℝ F) := by
    refine ⟨fun ⟨i, hi⟩ ↦ hi ?_⟩
    have hinv_id : (frameOp ℝ F).invSqrt = 1 := by
      have hsp := isFrame_iff_isStrictlyPositive_frameOp.mp hparseval.isFrame
      have hS1 : frameOp ℝ F = 1 := isParseval_iff_frameOp_eq_one.mp hparseval
      have h1 : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          (frameOp ℝ F).invSqrt :=
        (ContinuousLinearMap.eq_invSqrt_iff hsp).mpr
          ⟨hS1 ▸ hsp.1, by ext v; simp [hS1]⟩
      exact h1.symm
    have hnorm_all : ∀ k : Fin 4, ‖(frameOp ℝ F).invSqrt (F k)‖ = 1 / Real.sqrt 2 := fun k ↦ by
      rw [hinv_id, one_apply_eq_self]
      have hsq : ‖F k‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        rw [hinv_s2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases k <;> simp [F]
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    rw [specMaxSet_def, Set.mem_ofPred_eq, maxInvSqrtNorm_def]
    refine le_antisymm (Finset.le_sup' (fun j ↦ ‖(frameOp ℝ F).invSqrt (F j)‖) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun j _ ↦ ?_)
    rw [hnorm_all i, hnorm_all j]
  have hG_dual : IsDualFrame ℝ F G := by
    intro x
    have hrecon : ∑ i : Fin 4, ⟪F i, x⟫_ℝ • F i = x := by
      have h := isDualFrame_canonicalDual hparseval.isFrame x
      rwa [hcanon] at h
    have h01 : ⟪F 0, x⟫_ℝ + ⟪F 1, x⟫_ℝ = 0 := by
      simp [F, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Fin.sum_univ_four] at hrecon ⊢
    dsimp [G]
    have hpair :
        (⟪F 0, x⟫_ℝ • (F 0 + WithLp.toLp 2 ![0, 1]) +
          ⟪F 1, x⟫_ℝ • (F 1 + WithLp.toLp 2 ![0, 1])) =
          ⟪F 0, x⟫_ℝ • F 0 + ⟪F 1, x⟫_ℝ • F 1 := by
      calc ⟪F 0, x⟫_ℝ • (F 0 + WithLp.toLp 2 ![0, 1]) +
            ⟪F 1, x⟫_ℝ • (F 1 + WithLp.toLp 2 ![0, 1])
          = (⟪F 0, x⟫_ℝ • F 0 + ⟪F 1, x⟫_ℝ • F 1) +
              (⟪F 0, x⟫_ℝ + ⟪F 1, x⟫_ℝ) • WithLp.toLp 2 ![0, 1] := by
              rw [smul_add, smul_add, add_smul]
              abel
        _ = ⟪F 0, x⟫_ℝ • F 0 + ⟪F 1, x⟫_ℝ • F 1 := by
              rw [h01, zero_smul, add_zero]
    rw [hpair, hrecon]
  have hG_unif : ∀ i : Fin 4, ⟪G i, F i⟫_ℝ =
      (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / (Fintype.card (Fin 4) : ℝ) := by
    intro i
    simp only [finrank_euclideanSpace_fin, Fintype.card_fin, Nat.cast_ofNat]
    fin_cases i <;> dsimp [G, F] <;>
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      nlinarith [hinv_s2]
  have hne_GF : G ≠ canonicalDual ℝ F := by
    rw [hcanon]
    intro heq
    have h0 := congrArg (fun H ↦ (H 0) 1) heq
    simp [G, F] at h0
  refine ⟨hparseval.isFrame, ?_, linearIndependent_empty_type,
    isTight_isEqualNorm_canonicalDual_mem_specOptimalDuals hparseval.isTight heq_norm hp,
    uniformRedundancy_mem_specOptimalDuals hp hG_dual hG_unif, hne_GF⟩
  have hI₂_eq_empty : specSubMaxSet ℝ F = ∅ := Set.eq_empty_of_isEmpty _
  simp [hI₂_eq_empty]

end Theorem55

/-! ### Cross-Measure Comparisons (Proposition 5.6 `\label{prop6point1}`, Corollary 5.7,
Proposition 5.8) -/

section CrossMeasureComparisons

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

/-- **Proposition 5.6**: For an `A`-tight frame `F` and `0 < p`, if
`canonicalDual 𝕜 F` is a `1`-erasure spectrally optimal dual of `F`, then `canonicalDual 𝕜 F` is
also a `1`-erasure numerically optimal dual of `F`. -/
theorem IsTight.canonicalDual_mem_numOptimalDualsOne_of_mem_specOptimalDuals
    [FiniteDimensional 𝕜 E] {A p : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (hp : 0 < p)
    (hspec : canonicalDual 𝕜 F ∈ specOptimalDuals 𝕜 1 p F) :
    canonicalDual 𝕜 F ∈ numOptimalDualsOne 𝕜 p F := by
  have hA : 0 < A := hF.pos
  have hcan_dual : IsDualFrame 𝕜 F (canonicalDual 𝕜 F) := isDualFrame_canonicalDual hF.isFrame
  have hcan_eq : avgNumericalRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) =
      avgSpectralRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) := by
    rw [avgNumericalRadiusError_one_eq, avgSpectralRadiusError_one_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [canonicalDual_eq_inv_smul hF i, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hA),
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hA.le) (sq_nonneg _)), sq]
    ring
  have hnum_le_G : ∀ G : ι → E, IsDualFrame 𝕜 F G →
      avgNumericalRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) ≤ avgNumericalRadiusError 𝕜 1 p F G := by
    intro G hG
    have hspec_le : avgSpectralRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) ≤
        avgSpectralRadiusError 𝕜 1 p F G := by
      rw [(mem_specOptimalDuals_iff.mp hspec).2, optAvgSpectralRadiusError_def]
      refine csInf_le ⟨0, ?_⟩ ⟨G, hG, rfl⟩
      rintro _ ⟨G', -, rfl⟩
      exact avgSpectralRadiusError_nonneg 1 p F G'
    have hspec_le_num : avgSpectralRadiusError 𝕜 1 p F G ≤ avgNumericalRadiusError 𝕜 1 p F G := by
      rw [avgSpectralRadiusError_one_eq, avgNumericalRadiusError_one_eq]
      refine Real.rpow_le_rpow
        (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (one_div_nonneg.mpr (Nat.cast_nonneg _)))
        (one_div_nonneg.mpr hp.le)
      have hcs : ‖⟪G i, F i⟫_𝕜‖ ≤ (‖⟪G i, F i⟫_𝕜‖ + ‖F i‖ * ‖G i‖) / 2 := by
        have h1 : ‖⟪G i, F i⟫_𝕜‖ ≤ ‖F i‖ * ‖G i‖ := by
          simpa [mul_comm] using norm_inner_le_norm (G i) (F i)
        linarith
      exact Real.rpow_le_rpow (norm_nonneg _) hcs hp.le
    exact hcan_eq.le.trans (hspec_le.trans hspec_le_num)
  have hopt_eq : optAvgNumericalRadiusErrorOne 𝕜 p F =
      avgNumericalRadiusError 𝕜 1 p F (canonicalDual 𝕜 F) := by
    rw [optAvgNumericalRadiusErrorOne_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgNumericalRadiusError_nonneg 1 p F G⟩
        ⟨canonicalDual 𝕜 F, hcan_dual, rfl⟩
    · refine le_csInf ⟨_, canonicalDual 𝕜 F, hcan_dual, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩
      exact hnum_le_G G hG
  exact ⟨hcan_dual, hopt_eq.symm⟩

/-- **Corollary 5.7**: For an `A`-tight frame `F` and `0 < p`, if `canonicalDual 𝕜 F` is a
`1`-erasure spectrally optimal dual of `F`, then `canonicalDual 𝕜 F` is also a `1`-erasure
Frobenius-optimal dual of `F`. -/
theorem IsTight.canonicalDual_mem_frobOptimalDualsOne_of_mem_specOptimalDuals
    [FiniteDimensional 𝕜 E] {A p : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (hp : 0 < p)
    (hspec : canonicalDual 𝕜 F ∈ specOptimalDuals 𝕜 1 p F) :
    canonicalDual 𝕜 F ∈ frobOptimalDualsOne 𝕜 p F := by
  have hnum := IsTight.canonicalDual_mem_numOptimalDualsOne_of_mem_specOptimalDuals hF hp hspec
  have hcan_dual : IsDualFrame 𝕜 F (canonicalDual 𝕜 F) := isDualFrame_canonicalDual hF.isFrame
  have hfrob_le : ∀ G : ι → E, IsDualFrame 𝕜 F G →
      avgFrobeniusError 𝕜 1 p F (canonicalDual 𝕜 F) ≤ avgFrobeniusError 𝕜 1 p F G := by
    intro G hG
    rw [avgFrobeniusError_one_eq, avgFrobeniusError_one_eq]
    exact IsTight.frobOptimalOne_of_canonicalDual_mem_numOptimalDualsOne hF hp hnum hG
  have hopt_eq : optAvgFrobeniusErrorOne 𝕜 p F = avgFrobeniusError 𝕜 1 p F (canonicalDual 𝕜 F) := by
    rw [optAvgFrobeniusErrorOne_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgFrobeniusError_nonneg 1 p F G⟩
        ⟨canonicalDual 𝕜 F, hcan_dual, rfl⟩
    · refine le_csInf ⟨_, canonicalDual 𝕜 F, hcan_dual, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩
      exact hfrob_le G hG
  exact ⟨hcan_dual, hopt_eq.symm⟩

omit [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma nonempty_of_isParseval_pos_finrank {F : ι → E}
    (hF : IsParseval 𝕜 F) (hd : 0 < finrank 𝕜 E) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hsub : Subsingleton E := ⟨fun x y ↦ by
    have hp := hF (x - y)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hp
    have hnorm0 : ‖x - y‖ = 0 := sq_eq_zero_iff.mp hp.symm
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩
  have hfin0 : finrank 𝕜 E = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- **Proposition 5.8**: For an equal-norm Parseval frame `F` in a positive-dimensional Hilbert
space and `1 ≤ p`, the canonical dual satisfies `canonicalDual 𝕜 F = F`, lies in the intersection
`frobOptimalDualsOne 𝕜 p F ∩ specOptimalDuals 𝕜 1 p F ∩ numOptimalDualsOne 𝕜 p F`, and all three
optimal `1`-erasure `ℓ^p`-average errors equal `(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)`. -/
theorem isEqualNormParseval_canonicalDual_mem_all_optimal
    [FiniteDimensional 𝕜 E] {F : ι → E} (hF : IsEqualNormParseval 𝕜 F)
    (hd : 0 < finrank 𝕜 E) {p : ℝ} (hp : 1 ≤ p) :
    canonicalDual 𝕜 F = F ∧
      canonicalDual 𝕜 F ∈
        frobOptimalDualsOne 𝕜 p F ∩ specOptimalDuals 𝕜 1 p F ∩ numOptimalDualsOne 𝕜 p F ∧
      optAvgFrobeniusErrorOne 𝕜 p F = optAvgSpectralRadiusError 𝕜 1 p F ∧
      optAvgSpectralRadiusError 𝕜 1 p F = optAvgNumericalRadiusErrorOne 𝕜 p F ∧
      optAvgNumericalRadiusErrorOne 𝕜 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  have : Nonempty ι := nonempty_of_isParseval_pos_finrank hF.isParseval hd
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcan_eq : canonicalDual 𝕜 F = F := canonicalDual_eq_self hF.isParseval
  have hspec_mem : canonicalDual 𝕜 F ∈ specOptimalDuals 𝕜 1 p F :=
    isTight_isEqualNorm_canonicalDual_mem_specOptimalDuals hF.isParseval.isTight hF.isEqualNorm hp
  have hspec_opt : optAvgSpectralRadiusError 𝕜 1 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) :=
    optAvgSpectralRadiusError_one_eq_of_exists_isOneUniformDual hp
      ⟨canonicalDual 𝕜 F, isOneUniformDual_canonicalDual hF.isParseval.isTight hF.isEqualNorm⟩
  obtain ⟨hnum_opt, hnum_mem⟩ := isEqualNormParseval_optAvgNumericalRadiusErrorOne hF hd hp
  have hfrob_mem : canonicalDual 𝕜 F ∈ frobOptimalDualsOne 𝕜 p F :=
    IsTight.canonicalDual_mem_frobOptimalDualsOne_of_mem_specOptimalDuals
      hF.isParseval.isTight hp0 hspec_mem
  have hfrob_val : avgFrobeniusError 𝕜 1 p F (canonicalDual 𝕜 F) =
      (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
    rw [avgFrobeniusError_one_eq, hcan_eq]
    simp_rw [← sq, hF.norm_sq_eq_finrank_div_card, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hfrob_opt : optAvgFrobeniusErrorOne 𝕜 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) :=
    (mem_frobOptimalDualsOne_iff.mp hfrob_mem).2.symm.trans hfrob_val
  refine ⟨hcan_eq, ⟨⟨hfrob_mem, hspec_mem⟩, hnum_mem⟩, ?_, ?_, hnum_opt⟩
  · rw [hfrob_opt, hspec_opt]
  · rw [hspec_opt, hnum_opt]

end CrossMeasureComparisons

/-! ### Non-Tight Frame Witness and Separation (Example 5.9, `Arxiv_lp_average.tex:842–874`) -/

section Example59

/-- The `3`-vector frame `{(1, 0), (0, 1), (1, 1)}` for `EuclideanSpace ℂ (Fin 2)` from
Example 5.9 (`Arxiv_lp_average.tex:842–849`). -/
def exampleFrameFinTwo : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- `exampleFrameFinTwo` is a frame for `EuclideanSpace ℂ (Fin 2)` with frame bounds `(1, 3)`. -/
theorem isFrame_exampleFrameFinTwo : IsFrame ℂ exampleFrameFinTwo := by
  refine ⟨1, 3, hasBounds_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ⟨?_, ?_⟩⟩⟩
  · rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_mul]
    simp [exampleFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue]
    have hpar : ‖x 0 + x 1‖ ^ 2 + ‖x 0 - x 1‖ ^ 2 = 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      have h1 := norm_add_sq (𝕜 := ℂ) (x 0) (x 1)
      have h2 := norm_sub_sq (𝕜 := ℂ) (x 0) (x 1)
      linarith
    have hsum_eq :
        ‖⟪exampleFrameFinTwo 0, x⟫_ℂ‖ ^ 2 + ‖⟪exampleFrameFinTwo 1, x⟫_ℂ‖ ^ 2 +
          ‖⟪exampleFrameFinTwo 2, x⟫_ℂ‖ ^ 2 =
          ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 := by
      simp [exampleFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    linarith [sq_nonneg ‖x 0 - x 1‖]

private lemma frameOp_exampleFrameFinTwo_apply (x : EuclideanSpace ℂ (Fin 2)) :
    frameOp ℂ exampleFrameFinTwo x =
      WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1] := by
  ext j
  rw [frameOp_apply, Fin.sum_univ_three]
  fin_cases j <;>
    simp [exampleFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] <;> ring

/-- Explicit coordinates of the canonical dual `canonicalDual ℂ exampleFrameFinTwo`:
`g₀ = (2/3, -1/3)`, `g₁ = (-1/3, 2/3)`, `g₂ = (1/3, 1/3)`. -/
theorem canonicalDual_exampleFrameFinTwo_apply :
    canonicalDual ℂ exampleFrameFinTwo 0 = WithLp.toLp 2 ![2 / 3, -(1 / 3)] ∧
      canonicalDual ℂ exampleFrameFinTwo 1 = WithLp.toLp 2 ![-(1 / 3), 2 / 3] ∧
      canonicalDual ℂ exampleFrameFinTwo 2 = WithLp.toLp 2 ![1 / 3, 1 / 3] := by
  have hsp : IsStrictlyPositive (frameOp ℂ exampleFrameFinTwo) :=
    isFrame_iff_isStrictlyPositive_frameOp.mp isFrame_exampleFrameFinTwo
  have hinv_frameOp : ∀ y : EuclideanSpace ℂ (Fin 2),
      ((frameOp ℂ exampleFrameFinTwo).invSqrt ∘L (frameOp ℂ exampleFrameFinTwo).invSqrt)
        (frameOp ℂ exampleFrameFinTwo y) = y := fun y ↦ by
    have h1 := DFunLike.congr_fun
      (ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hsp) y
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h1
  refine ⟨?_, ?_, ?_⟩
  · have h0 : frameOp ℂ exampleFrameFinTwo (WithLp.toLp 2 ![2 / 3, -(1 / 3)]) =
        exampleFrameFinTwo 0 := by
      ext j
      rw [frameOp_exampleFrameFinTwo_apply]
      dsimp [exampleFrameFinTwo]
      fin_cases j <;> simp <;> norm_num
    rw [canonicalDual_apply, ← h0]
    exact hinv_frameOp _
  · have h1 : frameOp ℂ exampleFrameFinTwo (WithLp.toLp 2 ![-(1 / 3), 2 / 3]) =
        exampleFrameFinTwo 1 := by
      ext j
      rw [frameOp_exampleFrameFinTwo_apply]
      dsimp [exampleFrameFinTwo]
      fin_cases j <;> simp <;> norm_num
    rw [canonicalDual_apply, ← h1]
    exact hinv_frameOp _
  · have h2 : frameOp ℂ exampleFrameFinTwo (WithLp.toLp 2 ![1 / 3, 1 / 3]) =
        exampleFrameFinTwo 2 := by
      ext j
      rw [frameOp_exampleFrameFinTwo_apply]
      dsimp [exampleFrameFinTwo]
      fin_cases j <;> simp <;> norm_num
    rw [canonicalDual_apply, ← h2]
    exact hinv_frameOp _

private lemma isOneUniformDual_exampleFrameFinTwo_canonicalDual :
    IsOneUniformDual ℂ exampleFrameFinTwo (canonicalDual ℂ exampleFrameFinTwo) := by
  obtain ⟨hg0, hg1, hg2⟩ := canonicalDual_exampleFrameFinTwo_apply
  refine ⟨isDualFrame_canonicalDual isFrame_exampleFrameFinTwo, ⟨(2 / 3 : ℂ), fun i ↦ ?_⟩⟩
  fin_cases i
  · change ⟪canonicalDual ℂ exampleFrameFinTwo 0, exampleFrameFinTwo 0⟫_ℂ = 2 / 3
    rw [hg0]
    simp [exampleFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Complex.conj_ofNat]
  · change ⟪canonicalDual ℂ exampleFrameFinTwo 1, exampleFrameFinTwo 1⟫_ℂ = 2 / 3
    rw [hg1]
    simp [exampleFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Complex.conj_ofNat]
  · change ⟪canonicalDual ℂ exampleFrameFinTwo 2, exampleFrameFinTwo 2⟫_ℂ = 2 / 3
    rw [hg2]
    simp [exampleFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Complex.conj_ofNat]
    norm_num

/-- In Example 5.9, the `1`-erasure `ℓ^p`-average spectral-radius error of
`canonicalDual ℂ exampleFrameFinTwo` equals `2 / 3` for every `0 < p`. -/
theorem avgSpectralRadiusError_exampleFrameFinTwo_canonicalDual {p : ℝ} (hp : 0 < p) :
    avgSpectralRadiusError ℂ 1 p exampleFrameFinTwo (canonicalDual ℂ exampleFrameFinTwo) =
      2 / 3 := by
  have h := isOneUniformDual_exampleFrameFinTwo_canonicalDual.avgSpectralRadiusError_one_eq hp
  simpa [finrank_euclideanSpace_fin, Fintype.card_fin] using h

/-- In Example 5.9, `canonicalDual ℂ exampleFrameFinTwo` is a `1`-erasure spectrally optimal dual
frame of `exampleFrameFinTwo` for every `1 ≤ p`. -/
theorem canonicalDual_exampleFrameFinTwo_mem_specOptimalDuals {p : ℝ} (hp : 1 ≤ p) :
    canonicalDual ℂ exampleFrameFinTwo ∈ specOptimalDuals ℂ 1 p exampleFrameFinTwo := by
  have h1u := isOneUniformDual_exampleFrameFinTwo_canonicalDual
  have hopt := optAvgSpectralRadiusError_one_eq_of_exists_isOneUniformDual hp ⟨_, h1u⟩
  rw [mem_specOptimalDuals_iff, hopt]
  exact ⟨h1u.isDualFrame, h1u.avgSpectralRadiusError_one_eq (zero_lt_one.trans_le hp)⟩

/-- In Example 5.9, the `1`-erasure `ℓ^2`-average Frobenius-norm error of
`canonicalDual ℂ exampleFrameFinTwo` equals `Real.sqrt (14 / 27)`. -/
theorem avgFrobeniusError_exampleFrameFinTwo_canonicalDual :
    avgFrobeniusError ℂ 1 2 exampleFrameFinTwo (canonicalDual ℂ exampleFrameFinTwo) =
      Real.sqrt (14 / 27) := by
  obtain ⟨hg0, hg1, hg2⟩ := canonicalDual_exampleFrameFinTwo_apply
  rw [avgFrobeniusError_one_eq, Fin.sum_univ_three, hg0, hg1, hg2]
  have hf0 : ‖exampleFrameFinTwo 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [exampleFrameFinTwo]
  have hf1 : ‖exampleFrameFinTwo 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [exampleFrameFinTwo]
  have hf2 : ‖exampleFrameFinTwo 2‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [exampleFrameFinTwo]
    norm_num
  have hcan0 : ‖(WithLp.toLp 2 ![2 / 3, -(1 / 3)] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 5 / 9 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  have hcan1 : ‖(WithLp.toLp 2 ![-(1 / 3), 2 / 3] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 5 / 9 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  have hcan2 : ‖(WithLp.toLp 2 ![1 / 3, 1 / 3] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 2 / 9 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  simp only [Fintype.card_fin, Nat.cast_ofNat, Real.rpow_two, mul_pow, hf0, hf1, hf2,
    hcan0, hcan1, hcan2, ← Real.sqrt_eq_rpow]
  norm_num

/-- The `1`-parameter family written in `Arxiv_lp_average.tex:859–863` for Example 5.9:
`g₀ = (2/3, -1/3 + α)`, `g₁ = (-1/3 + α, 2/3)`, `g₂ = (1/3 - α, 1/3 - α)`. -/
def paperExampleCandidate (α : ℂ) : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![2 / 3, -(1 / 3) + α]
  | 1 => WithLp.toLp 2 ![-(1 / 3) + α, 2 / 3]
  | 2 => WithLp.toLp 2 ![1 / 3 - α, 1 / 3 - α]

/-- `paperExampleCandidate α` is a dual frame of `exampleFrameFinTwo` only when `α = 0` (at
`x = (1, 0)`, reconstruction yields `(1 - α, 0)`). -/
theorem not_isDualFrame_paperExampleCandidate_of_ne_zero {α : ℂ} (hα : α ≠ 0) :
    ¬ IsDualFrame ℂ exampleFrameFinTwo (paperExampleCandidate α) := by
  intro hdual
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
    (hdual (WithLp.toLp 2 ![1, 0]))
  rw [Fin.sum_univ_three] at h0
  simp [exampleFrameFinTwo, paperExampleCandidate, -inner_self_eq_norm_sq_to_K,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
  apply hα
  linear_combination -h0

/-- The complete `2`-parameter dual family of `exampleFrameFinTwo` (`(α, β) ∈ ℂ × ℂ`):
`g₀ = (2/3 + α, -1/3 + β)`, `g₁ = (-1/3 + α, 2/3 + β)`, `g₂ = (1/3 - α, 1/3 - β)`. -/
def exampleDualFamily (α β : ℂ) : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![2 / 3 + α, -(1 / 3) + β]
  | 1 => WithLp.toLp 2 ![-(1 / 3) + α, 2 / 3 + β]
  | 2 => WithLp.toLp 2 ![1 / 3 - α, 1 / 3 - β]

/-- Every member of `exampleDualFamily α β` is a dual frame of `exampleFrameFinTwo`. -/
theorem isDualFrame_exampleDualFamily (α β : ℂ) :
    IsDualFrame ℂ exampleFrameFinTwo (exampleDualFamily α β) := by
  intro x
  ext j
  rw [Fin.sum_univ_three]
  fin_cases j <;>
    simp [exampleFrameFinTwo, exampleDualFamily,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct] <;> ring

/-- Complete classification of all dual frames of `exampleFrameFinTwo`: `G` is a dual frame of
`exampleFrameFinTwo` if and only if `G = exampleDualFamily α β` for some `α, β : ℂ`. -/
theorem isDualFrame_exampleFrameFinTwo_iff (G : Fin 3 → EuclideanSpace ℂ (Fin 2)) :
    IsDualFrame ℂ exampleFrameFinTwo G ↔ ∃ α β : ℂ, G = exampleDualFamily α β := by
  refine ⟨fun hG ↦ ?_, fun ⟨α, β, hG⟩ ↦ hG ▸ isDualFrame_exampleDualFamily α β⟩
  refine ⟨1 / 3 - G 2 0, 1 / 3 - G 2 1, ?_⟩
  have he0 := hG (WithLp.toLp 2 ![1, 0])
  have he1 := hG (WithLp.toLp 2 ![0, 1])
  rw [Fin.sum_univ_three] at he0 he1
  have he0_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) he0
  have he0_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) he0
  have he1_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) he1
  have he1_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) he1
  simp [exampleFrameFinTwo, -inner_self_eq_norm_sq_to_K,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at he0_0 he0_1
  simp [exampleFrameFinTwo, -inner_self_eq_norm_sq_to_K,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at he1_0 he1_1
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [exampleDualFamily]
  · linear_combination he0_0
  · linear_combination he0_1
  · linear_combination he1_0
  · linear_combination he1_1

/-- Closed-form `1`-erasure `ℓ^2`-average Frobenius-norm error of `exampleDualFamily α β` on
`exampleFrameFinTwo`, and attainment of the minimum `1 / Real.sqrt 2` at `α = β = 1 / 12`. -/
theorem avgFrobeniusError_exampleDualFamily_optimal :
    (∀ α β : ℂ,
      avgFrobeniusError ℂ 1 2 exampleFrameFinTwo (exampleDualFamily α β) =
        Real.sqrt (1 / 2 + (4 / 3) * (‖α - 1 / 12‖ ^ 2 + ‖β - 1 / 12‖ ^ 2))) ∧
    avgFrobeniusError ℂ 1 2 exampleFrameFinTwo (exampleDualFamily (1 / 12) (1 / 12)) =
      1 / Real.sqrt 2 := by
  have hformula : ∀ α β : ℂ,
      avgFrobeniusError ℂ 1 2 exampleFrameFinTwo (exampleDualFamily α β) =
        Real.sqrt (1 / 2 + (4 / 3) * (‖α - 1 / 12‖ ^ 2 + ‖β - 1 / 12‖ ^ 2)) := by
    intro α β
    rw [avgFrobeniusError_one_eq, Fin.sum_univ_three]
    have hf0 : ‖exampleFrameFinTwo 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [exampleFrameFinTwo]
    have hf1 : ‖exampleFrameFinTwo 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [exampleFrameFinTwo]
    have hf2 : ‖exampleFrameFinTwo 2‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [exampleFrameFinTwo]
      norm_num
    have hg0 : ‖exampleDualFamily α β 0‖ ^ 2 = ‖2 / 3 + α‖ ^ 2 + ‖-(1 / 3) + β‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [exampleDualFamily]
    have hg1 : ‖exampleDualFamily α β 1‖ ^ 2 = ‖-(1 / 3) + α‖ ^ 2 + ‖2 / 3 + β‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [exampleDualFamily]
    have hg2 : ‖exampleDualFamily α β 2‖ ^ 2 = ‖1 / 3 - α‖ ^ 2 + ‖1 / 3 - β‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [exampleDualFamily]
    have hquad : ∀ z : ℂ,
        ‖2 / 3 + z‖ ^ 2 + ‖-(1 / 3) + z‖ ^ 2 + 2 * ‖1 / 3 - z‖ ^ 2 =
          3 / 4 + 4 * ‖z - 1 / 12‖ ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    simp only [Fintype.card_fin, Nat.cast_ofNat, Real.rpow_two, mul_pow, hf0, hf1, hf2,
      hg0, hg1, hg2, ← Real.sqrt_eq_rpow]
    congr 1
    have hα := hquad α
    have hβ := hquad β
    linarith
  refine ⟨hformula, ?_⟩
  rw [hformula, sub_self, norm_zero, sq, mul_zero, add_zero, mul_zero, add_zero,
    Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Every dual frame `G` of `exampleFrameFinTwo` has `1`-erasure `ℓ^2`-average Frobenius-norm
error at least `1 / Real.sqrt 2`. -/
theorem le_avgFrobeniusError_exampleFrameFinTwo {G : Fin 3 → EuclideanSpace ℂ (Fin 2)}
    (hG : IsDualFrame ℂ exampleFrameFinTwo G) :
    1 / Real.sqrt 2 ≤ avgFrobeniusError ℂ 1 2 exampleFrameFinTwo G := by
  obtain ⟨α, β, rfl⟩ := (isDualFrame_exampleFrameFinTwo_iff G).mp hG
  rw [avgFrobeniusError_exampleDualFamily_optimal.1,
    ← avgFrobeniusError_exampleDualFamily_optimal.2,
    avgFrobeniusError_exampleDualFamily_optimal.1]
  refine Real.sqrt_le_sqrt ?_
  have hnonneg : 0 ≤ (4 / 3 : ℝ) * (‖α - 1 / 12‖ ^ 2 + ‖β - 1 / 12‖ ^ 2) := by positivity
  simp only [sub_self, norm_zero, sq, mul_zero, add_zero]
  linarith

/-- In Example 5.9, `canonicalDual ℂ exampleFrameFinTwo` is **not** `1`-erasure Frobenius-optimal
at `p = 2` (`√(14 / 27) > 1 / √2`), even though it is `1`-erasure spectrally optimal. -/
theorem canonicalDual_exampleFrameFinTwo_not_mem_frobOptimalDualsOne :
    canonicalDual ℂ exampleFrameFinTwo ∉ frobOptimalDualsOne ℂ 2 exampleFrameFinTwo := by
  intro hmem
  obtain ⟨_, hopt⟩ := mem_frobOptimalDualsOne_iff.mp hmem
  rw [avgFrobeniusError_exampleFrameFinTwo_canonicalDual, optAvgFrobeniusErrorOne_def] at hopt
  have hle : Real.sqrt (14 / 27) ≤
      avgFrobeniusError ℂ 1 2 exampleFrameFinTwo (exampleDualFamily (1 / 12) (1 / 12)) := by
    rw [hopt]
    refine csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgFrobeniusError_nonneg 1 2 _ G⟩
      ⟨exampleDualFamily (1 / 12) (1 / 12), isDualFrame_exampleDualFamily _ _, rfl⟩
  rw [avgFrobeniusError_exampleDualFamily_optimal.2] at hle
  have hsq : Real.sqrt (14 / 27) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by norm_num), div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Example59

end Papers.arxiv_2508_07158

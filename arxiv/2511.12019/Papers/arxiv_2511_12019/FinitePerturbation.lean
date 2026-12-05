module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "On
   perturbation of Hilbert-Schmidt frames", arXiv:2511.12019 (v1),
   https://arxiv.org/abs/2511.12019v1, DOI: https://doi.org/10.1007/s40840-026-02104-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12019.Defs

/-!
# Finite Perturbations of Hilbert–Schmidt Frames

Formalization of the finite-perturbation stability results for Hilbert–Schmidt frames
under weaving replacements (`hsWeaving`) from Section 3 of
*On perturbation of Hilbert-Schmidt frames* (`arXiv:2511.12019v1`,
`JyotiVashisht.tex`), together with concrete infinite-dimensional
intended-domain witnesses on `ℓ²(ℕ+, 𝕜)`. All declarations live in
`namespace Papers.arxiv_2511_12019`.

## Main declarations

- Linear finite-replacement stability:
  `abs_tsum_hsWeaving_sub_le_of_ncard_le`, `isGFrameWithBounds_hsWeaving_of_ncard_le`,
  `isGFrameWithBounds_hsWeaving_of_lt_div`.
- Concrete `N = 3` numerical example:
  `two_mul_three_mul_tenth_mul_sqrt_two_lt_one`,
  `isGFrameWithBounds_hsWeaving_ncard_le_three`, `isGFrame_hsWeaving_ncard_le_three`.
- Quadratic finite-replacement stability:
  `isGFrameWithBounds_hsWeaving_quadratic`.
- Localized finite perturbation without Bessel hypothesis:
  `isGFrameWithBounds_hsWeaving_of_subset_finset_norm_sub_sq_le`,
  `isGFrameWithBounds_hsWeaving_of_finset_norm_sub_sq_le`.
- Infinite-dimensional `ℓ²(ℕ+, 𝕜)` joint non-vacuity and non-Bessel witnesses:
  `pnatFrameFam`, `pnatFrameFam_def`, `pnatFrameFam_apply`,
  `pnatPerturbFam`, `pnatPerturbFam_def`, `pnatPerturbFam_apply`,
  `pnatNonBesselFam`, `pnatNonBesselFam_def`, `pnatNonBesselFam_apply`,
  `isGFrameWithBounds_pnatFrameFam`, `isGBesselWithBound_pnatPerturbFam`,
  `exists_pnat_finitePerturbation_joint_witness`,
  `not_isGBessel_pnatNonBesselFam`, `isGFrameWithBounds_hsWeaving_pnatNonBesselFam`.

## Source correspondence

From `JyotiVashisht.tex` (`arXiv:2511.12019v1`):

- `\label{thm1}` (lines 122–169): `abs_tsum_hsWeaving_sub_le_of_ncard_le`,
  `isGFrameWithBounds_hsWeaving_of_ncard_le`, `isGFrameWithBounds_hsWeaving_of_lt_div`.
- Unlabelled example after Remark (lines 177–183):
  `two_mul_three_mul_tenth_mul_sqrt_two_lt_one`,
  `isGFrameWithBounds_hsWeaving_ncard_le_three`, `isGFrame_hsWeaving_ncard_le_three`.
- `\label{thm2}` (lines 186–234): `isGFrameWithBounds_hsWeaving_quadratic`.
- `\label{th4}` (lines 237–276):
  `isGFrameWithBounds_hsWeaving_of_subset_finset_norm_sub_sq_le`,
  `isGFrameWithBounds_hsWeaving_of_finset_norm_sub_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12019

open ContinuousLinearMap Filter InnerProductSpace Set
open scoped InnerProductSpace lp

/-! ### Linear and quadratic finite-perturbation stability -/

section LinearAndQuadratic

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G F : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
  {A_G B_G B_F : ℝ}

/-- Quantitative energy-difference bound for a finite weaving `hsWeaving F G σ` of an
`(A_G, B_G)`-Hilbert–Schmidt frame `G` and a `B_F`-Hilbert–Schmidt Bessel family `F`
when `σ` is finite of cardinality at most `N` and `‖F i - G i‖ ≤ ε` for all `i`. -/
theorem abs_tsum_hsWeaving_sub_le_of_ncard_le
    (hG : IsGFrameWithBounds G A_G B_G) (hF : IsGBesselWithBound F B_F)
    {σ : Set ι} {N : ℕ} (hσ : σ.Finite) (hcard : σ.ncard ≤ N)
    {ε : ℝ} (hεNonneg : 0 ≤ ε) (hFG : ∀ i, ‖F i - G i‖ ≤ ε) (x : H) :
    |(∑' i, ‖hsWeaving F G σ i x‖ ^ 2) - ∑' i, ‖G i x‖ ^ 2| ≤
      2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ ^ 2 := by
  rw [tsum_hsWeaving_sub_eq_finset F hσ (hG.summable x)]
  have hmax_nonneg : 0 ≤ max (Real.sqrt B_F) (Real.sqrt B_G) :=
    le_max_of_le_left (Real.sqrt_nonneg _)
  have hterm (i : ι) :
      |‖F i x‖ ^ 2 - ‖G i x‖ ^ 2| ≤ 2 * ε * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ ^ 2 := by
    have hdiff : ‖F i x - G i x‖ ≤ ε * ‖x‖ := by
      calc ‖F i x - G i x‖ = ‖(F i - G i) x‖ := by rw [sub_apply]
        _ ≤ ‖F i - G i‖ * ‖x‖ := (F i - G i).le_opNorm x
        _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right (hFG i) (norm_nonneg x)
    have hFx : ‖F i x‖ ≤ Real.sqrt B_F * ‖x‖ :=
      ((F i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hF.opNorm_le i) (norm_nonneg x))
    have hGx : ‖G i x‖ ≤ Real.sqrt B_G * ‖x‖ :=
      ((G i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hG.isGBesselWithBound.opNorm_le i) (norm_nonneg x))
    have hsum_FG : ‖F i x‖ + ‖G i x‖ ≤ 2 * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ := by
      have h1 : Real.sqrt B_F ≤ max (Real.sqrt B_F) (Real.sqrt B_G) := le_max_left _ _
      have h2 : Real.sqrt B_G ≤ max (Real.sqrt B_F) (Real.sqrt B_G) := le_max_right _ _
      nlinarith [norm_nonneg x]
    calc |‖F i x‖ ^ 2 - ‖G i x‖ ^ 2|
        ≤ ‖F i x - G i x‖ * (‖F i x‖ + ‖G i x‖) := abs_norm_sq_sub_norm_sq_le (F i x) (G i x)
      _ ≤ (ε * ‖x‖) * (2 * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖) :=
        mul_le_mul hdiff hsum_FG (by positivity) (by positivity)
      _ = 2 * ε * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ ^ 2 := by ring
  calc |∑ i ∈ hσ.toFinset, (‖F i x‖ ^ 2 - ‖G i x‖ ^ 2)|
      ≤ ∑ i ∈ hσ.toFinset, |‖F i x‖ ^ 2 - ‖G i x‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ hσ.toFinset, (2 * ε * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (hσ.toFinset.card : ℝ) * (2 * ε * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (2 * ε * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Set.ncard_eq_toFinset_card σ hσ).symm.trans_le hcard
    _ = 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G) * ‖x‖ ^ 2 := by ring

/-- Multiplicative linear stability for finite weavings `hsWeaving F G σ` of an
`(A_G, B_G)`-Hilbert–Schmidt frame `G` and a `B_F`-Hilbert–Schmidt Bessel family `F`
when `σ` is finite with `σ.ncard ≤ N`, `‖F i - G i‖ ≤ ε`, `0 < ε`, and
`2 * N * ε * max (√B_F) (√B_G) < A_G`. -/
theorem isGFrameWithBounds_hsWeaving_of_ncard_le
    (hG : IsGFrameWithBounds G A_G B_G) (hF : IsGBesselWithBound F B_F)
    {σ : Set ι} {N : ℕ} (hσ : σ.Finite) (hcard : σ.ncard ≤ N)
    {ε : ℝ} (hFG : ∀ i, ‖F i - G i‖ ≤ ε) (hεPos : 0 < ε)
    (hε : 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G) < A_G) :
    IsGFrameWithBounds (hsWeaving F G σ)
      (A_G - 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G))
      (B_G + 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G)) := by
  have hmax_nonneg : 0 ≤ max (Real.sqrt B_F) (Real.sqrt B_G) :=
    le_max_of_le_left (Real.sqrt_nonneg _)
  have hη_nonneg : 0 ≤ 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G) := by positivity
  refine isGFrameWithBounds_of_tsum_sub_le hG hε (by linarith [hG.le])
    (fun x ↦ summable_hsWeaving_of_finite F hσ (hG.summable x)) (fun x ↦ ?_) (fun x ↦ ?_)
  · have hdiff := abs_tsum_hsWeaving_sub_le_of_ncard_le hG hF hσ hcard hεPos.le hFG x
    linarith [(abs_le.mp hdiff).1]
  · have hdiff := abs_tsum_hsWeaving_sub_le_of_ncard_le hG hF hσ hcard hεPos.le hFG x
    have hGupp := hG.le_upper x
    linarith [(abs_le.mp hdiff).2]

/-- Fractional linear stability for finite weavings `hsWeaving F G σ` of an
`(A_G, B_G)`-Hilbert–Schmidt frame `G` and a `B_F`-Hilbert–Schmidt Bessel family `F`
when `0 < N`, `σ` is finite with `σ.ncard ≤ N`, `‖F i - G i‖ ≤ ε`, and
`0 < ε < A_G / (2 * N * max (√B_F) (√B_G))`. -/
theorem isGFrameWithBounds_hsWeaving_of_lt_div
    (hG : IsGFrameWithBounds G A_G B_G) (hF : IsGBesselWithBound F B_F)
    {σ : Set ι} {N : ℕ} (hN : 0 < N) (hσ : σ.Finite) (hcard : σ.ncard ≤ N)
    {ε : ℝ} (hFG : ∀ i, ‖F i - G i‖ ≤ ε) (hεPos : 0 < ε)
    (hε : ε < A_G / (2 * (N : ℝ) * max (Real.sqrt B_F) (Real.sqrt B_G))) :
    IsGFrameWithBounds (hsWeaving F G σ)
      (A_G - 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G))
      (B_G + 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G)) := by
  have hden_pos : 0 < 2 * (N : ℝ) * max (Real.sqrt B_F) (Real.sqrt B_G) := by
    have hBG_pos : 0 < Real.sqrt B_G := Real.sqrt_pos.mpr hG.upper_pos
    have hmax_pos : 0 < max (Real.sqrt B_F) (Real.sqrt B_G) :=
      lt_of_lt_of_le hBG_pos (le_max_right _ _)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  have hmul : 2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G) < A_G := by
    have h := (lt_div_iff₀ hden_pos).mp hε
    rwa [show ε * (2 * (N : ℝ) * max (Real.sqrt B_F) (Real.sqrt B_G)) =
      2 * (N : ℝ) * ε * max (Real.sqrt B_F) (Real.sqrt B_G) by ring] at h
  exact isGFrameWithBounds_hsWeaving_of_ncard_le hG hF hσ hcard hFG hεPos hmul

/-- Numerical inequality `2 * 3 * (1 / 10) * max (√2) (√2) < 1` for the three-element
perturbation example. -/
theorem two_mul_three_mul_tenth_mul_sqrt_two_lt_one :
    (2 : ℝ) * 3 * (1 / 10) * max (Real.sqrt 2) (Real.sqrt 2) < 1 := by
  rw [max_self]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Explicit `(1 - 3 / 5 * √2, 2 + 3 / 5 * √2)`-frame bounds for a finite weaving
replacing at most `3` operators of a `(1, 2)`-Hilbert–Schmidt frame by a `2`-Hilbert–Schmidt
Bessel family within operator-norm distance `1 / 10`. -/
theorem isGFrameWithBounds_hsWeaving_ncard_le_three
    (hG : IsGFrameWithBounds G 1 2) (hF : IsGBesselWithBound F 2)
    {σ : Set ι} (hσ : σ.Finite) (hcard : σ.ncard ≤ 3)
    (hFG : ∀ i, ‖F i - G i‖ ≤ 1 / 10) :
    IsGFrameWithBounds (hsWeaving F G σ) (1 - 3 / 5 * Real.sqrt 2) (2 + 3 / 5 * Real.sqrt 2) := by
  have hlt : (2 : ℝ) * ((3 : ℕ) : ℝ) * (1 / 10) * max (Real.sqrt 2) (Real.sqrt 2) < 1 := by
    simpa using two_mul_three_mul_tenth_mul_sqrt_two_lt_one
  have hres := isGFrameWithBounds_hsWeaving_of_ncard_le hG hF hσ hcard hFG (by norm_num) hlt
  have hval : (2 : ℝ) * ((3 : ℕ) : ℝ) * (1 / 10) * max (Real.sqrt 2) (Real.sqrt 2) =
      3 / 5 * Real.sqrt 2 := by
    rw [max_self]
    norm_num
  simpa only [hval] using hres

/-- Corollary that replacing at most `3` operators of a `(1, 2)`-Hilbert–Schmidt frame by a
`2`-Hilbert–Schmidt Bessel family within distance `1 / 10` preserves the Hilbert–Schmidt frame
property. -/
theorem isGFrame_hsWeaving_ncard_le_three
    (hG : IsGFrameWithBounds G 1 2) (hF : IsGBesselWithBound F 2)
    {σ : Set ι} (hσ : σ.Finite) (hcard : σ.ncard ≤ 3)
    (hFG : ∀ i, ‖F i - G i‖ ≤ 1 / 10) :
    IsGFrame (hsWeaving F G σ) :=
  (isGFrameWithBounds_hsWeaving_ncard_le_three hG hF hσ hcard hFG).isGFrame

/-- Quadratic finite-perturbation stability for finite weavings `hsWeaving F G σ` of an
`(A_G, B_G)`-Hilbert–Schmidt frame `G` and a `B_F`-Hilbert–Schmidt Bessel family `F`
when `σ` is finite with `σ.ncard ≤ N`, `‖F i - G i‖ ≤ ε`, `0 < ε`, and
`N * ε ^ 2 + 2 * ε * √N * √B_G < A_G`. -/
theorem isGFrameWithBounds_hsWeaving_quadratic
    (hG : IsGFrameWithBounds G A_G B_G) (hF : IsGBesselWithBound F B_F)
    {σ : Set ι} {N : ℕ} (hσ : σ.Finite) (hcard : σ.ncard ≤ N)
    {ε : ℝ} (hFG : ∀ i, ‖F i - G i‖ ≤ ε) (hεPos : 0 < ε)
    (hε : (N : ℝ) * ε ^ 2 + 2 * ε * Real.sqrt N * Real.sqrt B_G < A_G) :
    IsGFrameWithBounds (hsWeaving F G σ)
      (A_G - (N : ℝ) * ε ^ 2 - 2 * ε * Real.sqrt N * Real.sqrt B_G) (B_F + B_G) := by
  have hη_nonneg : 0 ≤ (N : ℝ) * ε ^ 2 + 2 * ε * Real.sqrt N * Real.sqrt B_G := by positivity
  rw [← sub_add_eq_sub_sub]
  refine isGFrameWithBounds_of_tsum_sub_le hG hε (by linarith [hG.le, hF.nonneg])
    (fun x ↦ summable_hsWeaving_of_finite F hσ (hG.summable x)) (fun x ↦ ?_) (fun x ↦ ?_)
  · have hsub_eq : (∑' i, ‖G i x‖ ^ 2) - ∑' i, ‖hsWeaving F G σ i x‖ ^ 2 =
        ∑ i ∈ hσ.toFinset, (‖G i x‖ ^ 2 - ‖F i x‖ ^ 2) := by
      rw [← neg_sub (∑' i, ‖hsWeaving F G σ i x‖ ^ 2),
        tsum_hsWeaving_sub_eq_finset F hσ (hG.summable x), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ neg_sub _ _
    have hpt (i : ι) : ‖G i x‖ ^ 2 - ‖F i x‖ ^ 2 ≤ 2 * ‖(F i - G i) x‖ * ‖G i x‖ := by
      have hpol := norm_sub_sq_eq_add_sub_two_re_inner 𝕜 (F i x - G i x) (-G i x)
      have hid : F i x - G i x - (-G i x) = F i x := by abel
      rw [hid, norm_neg, inner_neg_right, map_neg] at hpol
      have hre : -RCLike.re ⟪F i x - G i x, G i x⟫_𝕜 ≤ ‖(F i - G i) x‖ * ‖G i x‖ := by
        calc -RCLike.re ⟪F i x - G i x, G i x⟫_𝕜
            = RCLike.re ⟪G i x - F i x, G i x⟫_𝕜 := by
              rw [← map_neg, ← inner_neg_left, neg_sub]
          _ ≤ ‖⟪G i x - F i x, G i x⟫_𝕜‖ := RCLike.re_le_norm _
          _ ≤ ‖G i x - F i x‖ * ‖G i x‖ := norm_inner_le_norm _ _
          _ = ‖(F i - G i) x‖ * ‖G i x‖ := by rw [norm_sub_rev, sub_apply]
      linarith [sq_nonneg ‖F i x - G i x‖]
    have hsum_diff : ∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ ^ 2 ≤ (N : ℝ) * (ε * ‖x‖) ^ 2 := by
      have hsq (i : ι) : ‖(F i - G i) x‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
        have hle : ‖(F i - G i) x‖ ≤ ε * ‖x‖ :=
          ((F i - G i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hFG i) (norm_nonneg x))
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      calc ∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ ^ 2
          ≤ ∑ _i ∈ hσ.toFinset, (ε * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq i
        _ = (hσ.toFinset.card : ℝ) * (ε * ‖x‖) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (ε * ‖x‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (Set.ncard_eq_toFinset_card σ hσ).symm.trans_le hcard
    have hsqrt_diff : Real.sqrt (∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ ^ 2) ≤
        Real.sqrt N * (ε * ‖x‖) := by
      calc Real.sqrt (∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ ^ 2)
          ≤ Real.sqrt ((N : ℝ) * (ε * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsum_diff
        _ = Real.sqrt N * Real.sqrt ((ε * ‖x‖) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
        _ = Real.sqrt N * (ε * ‖x‖) := by
          rw [Real.sqrt_sq (mul_nonneg hεPos.le (norm_nonneg x))]
    have hsum_G : ∑ i ∈ hσ.toFinset, ‖G i x‖ ^ 2 ≤ B_G * ‖x‖ ^ 2 :=
      ((hG.summable x).sum_le_tsum hσ.toFinset fun _ _ ↦ sq_nonneg _).trans (hG.le_upper x)
    have hsqrt_G : Real.sqrt (∑ i ∈ hσ.toFinset, ‖G i x‖ ^ 2) ≤ Real.sqrt B_G * ‖x‖ := by
      calc Real.sqrt (∑ i ∈ hσ.toFinset, ‖G i x‖ ^ 2)
          ≤ Real.sqrt (B_G * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum_G
        _ = Real.sqrt B_G * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul hG.upper_pos.le _
        _ = Real.sqrt B_G * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
    have hCS : ∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ * ‖G i x‖ ≤
        Real.sqrt N * (ε * ‖x‖) * (Real.sqrt B_G * ‖x‖) :=
      (finset_sum_mul_le_sqrt_mul_sqrt hσ.toFinset (fun i ↦ ‖(F i - G i) x‖)
        (fun i ↦ ‖G i x‖)).trans (mul_le_mul hsqrt_diff hsqrt_G (Real.sqrt_nonneg _)
          (by positivity))
    calc (∑' i, ‖G i x‖ ^ 2) - ∑' i, ‖hsWeaving F G σ i x‖ ^ 2
        = ∑ i ∈ hσ.toFinset, (‖G i x‖ ^ 2 - ‖F i x‖ ^ 2) := hsub_eq
      _ ≤ ∑ i ∈ hσ.toFinset, 2 * (‖(F i - G i) x‖ * ‖G i x‖) :=
        Finset.sum_le_sum fun i _ ↦ by simpa only [mul_assoc] using hpt i
      _ = 2 * ∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ * ‖G i x‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.sqrt N * (ε * ‖x‖) * (Real.sqrt B_G * ‖x‖)) := by linarith
      _ = 2 * ε * Real.sqrt N * Real.sqrt B_G * ‖x‖ ^ 2 := by ring
      _ ≤ ((N : ℝ) * ε ^ 2 + 2 * ε * Real.sqrt N * Real.sqrt B_G) * ‖x‖ ^ 2 := by
        nlinarith [sq_nonneg ‖x‖]
  · calc (∑' i, ‖hsWeaving F G σ i x‖ ^ 2)
        ≤ (∑' i, ‖F i x‖ ^ 2) + ∑' i, ‖G i x‖ ^ 2 :=
          tsum_hsWeaving_le_add σ (hF.summable x) (hG.summable x)
      _ ≤ B_F * ‖x‖ ^ 2 + B_G * ‖x‖ ^ 2 := add_le_add (hF.tsum_le x) (hG.le_upper x)
      _ = (B_F + B_G) * ‖x‖ ^ 2 := by ring

end LinearAndQuadratic

/-! ### Localized finite perturbation without Bessel assumption -/

section Localized

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
  {A_G B_G : ℝ}

/-- Localized finite-perturbation stability without a Bessel assumption on `F`: if `G` is an
`(A_G, B_G)`-Hilbert–Schmidt frame, `σ` is finite, `0 < δ < 1`, and `F - G` satisfies the
relative quadratic bound `∑ i ∈ J, ‖(F i - G i) x‖ ^ 2 ≤ δ * ∑ i ∈ J, ‖G i x‖ ^ 2` on all
finite subsets `J ⊆ σ`, then `hsWeaving F G σ` is an
`((1 - √δ) ^ 2 * A_G, 2 * (δ + 1) * B_G)`-Hilbert–Schmidt frame. -/
theorem isGFrameWithBounds_hsWeaving_of_subset_finset_norm_sub_sq_le
    (hG : IsGFrameWithBounds G A_G B_G)
    {F : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {σ : Set ι} (hσ : σ.Finite)
    (hFG : ∀ J : Finset ι, (J : Set ι) ⊆ σ →
      ∀ x : H, (∑ i ∈ J, ‖(F i - G i) x‖ ^ 2) ≤ δ * ∑ i ∈ J, ‖G i x‖ ^ 2) :
    IsGFrameWithBounds (hsWeaving F G σ) ((1 - Real.sqrt δ) ^ 2 * A_G) (2 * (δ + 1) * B_G) := by
  have hsqrt_lt : Real.sqrt δ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hδ₁)
  have hsqrt_nonneg : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have h1sub_pos : 0 < 1 - Real.sqrt δ := sub_pos.mpr hsqrt_lt
  have hc_pos : 0 < (1 - Real.sqrt δ) ^ 2 := sq_pos_of_pos h1sub_pos
  have hc_le_one : (1 - Real.sqrt δ) ^ 2 ≤ 1 := by nlinarith
  have hA_pos : 0 < (1 - Real.sqrt δ) ^ 2 * A_G := mul_pos hc_pos hG.lower_pos
  have hAB : (1 - Real.sqrt δ) ^ 2 * A_G ≤ 2 * (δ + 1) * B_G := by
    have h1 : (1 - Real.sqrt δ) ^ 2 * A_G ≤ 1 * A_G :=
      mul_le_mul_of_nonneg_right hc_le_one hG.lower_pos.le
    have h2 : A_G ≤ 2 * (δ + 1) * B_G := by nlinarith [hG.le, hG.upper_pos]
    linarith
  refine isGFrameWithBounds_iff.mpr ⟨hA_pos, hAB, fun x ↦ ?_⟩
  have hW_sum : Summable fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 :=
    summable_hsWeaving_of_finite F hσ (hG.summable x)
  refine ⟨hW_sum, ?_, ?_⟩
  · have hpt (i : ι) : (1 - Real.sqrt δ) ^ 2 * ‖G i x‖ ^ 2 ≤ ‖hsWeaving F G σ i x‖ ^ 2 := by
      by_cases hi : i ∈ σ
      · rw [hsWeaving_apply_mem hi]
        have hsing := hFG {i} (by simpa using hi) x
        simp only [Finset.sum_singleton] at hsing
        have hdiff_le : ‖F i x - G i x‖ ≤ Real.sqrt δ * ‖G i x‖ := by
          calc ‖F i x - G i x‖
              = Real.sqrt (‖(F i - G i) x‖ ^ 2) := by
                rw [Real.sqrt_sq (norm_nonneg _), sub_apply]
            _ ≤ Real.sqrt (δ * ‖G i x‖ ^ 2) := Real.sqrt_le_sqrt hsing
            _ = Real.sqrt δ * Real.sqrt (‖G i x‖ ^ 2) := Real.sqrt_mul hδ₀.le _
            _ = Real.sqrt δ * ‖G i x‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
        have htri : (1 - Real.sqrt δ) * ‖G i x‖ ≤ ‖F i x‖ := by
          have hsub : ‖G i x‖ - ‖F i x‖ ≤ ‖F i x - G i x‖ := by
            simpa only [norm_sub_rev] using norm_sub_norm_le (G i x) (F i x)
          linarith
        calc (1 - Real.sqrt δ) ^ 2 * ‖G i x‖ ^ 2
            = ((1 - Real.sqrt δ) * ‖G i x‖) ^ 2 := by ring
          _ ≤ ‖F i x‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg h1sub_pos.le (norm_nonneg _)) htri 2
      · rw [hsWeaving_apply_notMem hi]
        exact mul_le_of_le_one_left (sq_nonneg _) hc_le_one
    have hmul_sum : Summable fun i ↦ (1 - Real.sqrt δ) ^ 2 * ‖G i x‖ ^ 2 :=
      (hG.summable x).mul_left ((1 - Real.sqrt δ) ^ 2)
    calc (1 - Real.sqrt δ) ^ 2 * A_G * ‖x‖ ^ 2
        = (1 - Real.sqrt δ) ^ 2 * (A_G * ‖x‖ ^ 2) := by ring
      _ ≤ (1 - Real.sqrt δ) ^ 2 * ∑' i, ‖G i x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hG.lower_le x) hc_pos.le
      _ = ∑' i, (1 - Real.sqrt δ) ^ 2 * ‖G i x‖ ^ 2 := tsum_mul_left.symm
      _ ≤ ∑' i, ‖hsWeaving F G σ i x‖ ^ 2 := hmul_sum.tsum_le_tsum hpt hW_sum
  · have hsub_eq := tsum_hsWeaving_sub_eq_finset F hσ (hG.summable x)
    have hfin_bound : ∑ i ∈ hσ.toFinset, (‖F i x‖ ^ 2 - ‖G i x‖ ^ 2) ≤
        (2 * δ + 1) * ∑ i ∈ hσ.toFinset, ‖G i x‖ ^ 2 := by
      have hF_le (i : ι) : ‖F i x‖ ^ 2 ≤ 2 * ‖(F i - G i) x‖ ^ 2 + 2 * ‖G i x‖ ^ 2 := by
        simpa only [sub_apply, sub_add_cancel] using norm_add_sq_le_two_mul ((F i - G i) x) (G i x)
      have hsum_F : ∑ i ∈ hσ.toFinset, ‖F i x‖ ^ 2 ≤
          2 * ∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ ^ 2 + 2 * ∑ i ∈ hσ.toFinset, ‖G i x‖ ^ 2 := by
        calc ∑ i ∈ hσ.toFinset, ‖F i x‖ ^ 2
            ≤ ∑ i ∈ hσ.toFinset, (2 * ‖(F i - G i) x‖ ^ 2 + 2 * ‖G i x‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hF_le i
          _ = 2 * ∑ i ∈ hσ.toFinset, ‖(F i - G i) x‖ ^ 2 +
              2 * ∑ i ∈ hσ.toFinset, ‖G i x‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hloc := hFG hσ.toFinset (Set.Finite.coe_toFinset hσ).subset x
      rw [Finset.sum_sub_distrib]
      linarith
    have hGfin_le : ∑ i ∈ hσ.toFinset, ‖G i x‖ ^ 2 ≤ ∑' i, ‖G i x‖ ^ 2 :=
      (hG.summable x).sum_le_tsum hσ.toFinset fun _ _ ↦ sq_nonneg _
    have hGupp := hG.le_upper x
    have hcoef_nonneg : 0 ≤ 2 * δ + 1 := by linarith
    have htot : (∑' i, ‖hsWeaving F G σ i x‖ ^ 2) ≤ 2 * (δ + 1) * ∑' i, ‖G i x‖ ^ 2 := by
      nlinarith
    calc (∑' i, ‖hsWeaving F G σ i x‖ ^ 2)
        ≤ 2 * (δ + 1) * ∑' i, ‖G i x‖ ^ 2 := htot
      _ ≤ 2 * (δ + 1) * (B_G * ‖x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left hGupp (by linarith)
      _ = 2 * (δ + 1) * B_G * ‖x‖ ^ 2 := by ring

/-- Global finite-perturbation stability without a Bessel assumption on `F`: if `G` is an
`(A_G, B_G)`-Hilbert–Schmidt frame, `0 < δ < 1`, and
`∑ i ∈ J, ‖(F i - G i) x‖ ^ 2 ≤ δ * ∑ i ∈ J, ‖G i x‖ ^ 2` holds for every finite subset `J`,
then for every finite subset `σ`, `hsWeaving F G σ` is an
`((1 - √δ) ^ 2 * A_G, 2 * (δ + 1) * B_G)`-Hilbert–Schmidt frame. -/
theorem isGFrameWithBounds_hsWeaving_of_finset_norm_sub_sq_le
    (hG : IsGFrameWithBounds G A_G B_G)
    {F : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hFG : ∀ (J : Finset ι) (x : H),
      (∑ i ∈ J, ‖(F i - G i) x‖ ^ 2) ≤ δ * ∑ i ∈ J, ‖G i x‖ ^ 2)
    {σ : Set ι} (hσ : σ.Finite) :
    IsGFrameWithBounds (hsWeaving F G σ) ((1 - Real.sqrt δ) ^ 2 * A_G) (2 * (δ + 1) * B_G) :=
  isGFrameWithBounds_hsWeaving_of_subset_finset_norm_sub_sq_le hG hδ₀ hδ₁ hσ
    (fun J _ x ↦ hFG J x)

end Localized

/-! ### Concrete infinite-dimensional witnesses on `ℓ²(ℕ+, 𝕜)` -/

section PNatL2Witnesses

/-- Reference `(1, 2)`-Hilbert–Schmidt frame on `ℓ²(ℕ+, 𝕜)` indexed by `ℕ+`, built from
`rankOneCoordCLM` and `pnatL2Basis 𝕜` with weight `6 / 5` at index `1` and `1` elsewhere. -/
noncomputable def pnatFrameFam (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
  (if i = 1 then (6 / 5 : 𝕜) else 1) •
    rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)

/-- Definitional equation for `pnatFrameFam`. -/
theorem pnatFrameFam_def (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    pnatFrameFam 𝕜 i =
      (if i = 1 then (6 / 5 : 𝕜) else 1) •
        rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) := by
  rfl

/-- Pointwise evaluation of `pnatFrameFam`. -/
@[simp, grind =]
theorem pnatFrameFam_apply (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    pnatFrameFam 𝕜 i x =
      if i = 1 then
        ((6 / 5 : 𝕜) * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)
      else
        x i •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) := by
  rw [pnatFrameFam_def, smul_apply, rankOneCoordCLM_apply, inner_pnatL2Basis_apply, smul_smul]
  split_ifs <;> simp

/-- Orthogonal rank-one perturbation of `pnatFrameFam` on `ℓ²(ℕ+, 𝕜)` at distance `1 / 20`,
shifting the output left tensor factor from `pnatL2Basis 𝕜 i` to `pnatL2Basis 𝕜 (i + 1)`. -/
noncomputable def pnatPerturbFam (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
  pnatFrameFam 𝕜 i +
    (20 : 𝕜)⁻¹ •
      rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 i)

/-- Definitional equation for `pnatPerturbFam`. -/
theorem pnatPerturbFam_def (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    pnatPerturbFam 𝕜 i =
      pnatFrameFam 𝕜 i +
        (20 : 𝕜)⁻¹ •
          rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 i) := by
  rfl

/-- Pointwise evaluation of `pnatPerturbFam`. -/
@[simp, grind =]
theorem pnatPerturbFam_apply (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    pnatPerturbFam 𝕜 i x =
      (if i = 1 then
        ((6 / 5 : 𝕜) * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)
      else
        x i •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)) +
        ((20 : 𝕜)⁻¹ * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 i) := by
  rw [pnatPerturbFam_def, add_apply, smul_apply, pnatFrameFam_apply, rankOneCoordCLM_apply,
    inner_pnatL2Basis_apply, smul_smul]

/-- Operator family on `ℓ²(ℕ+, 𝕜)` that scales `pnatFrameFam` by `9 / 10` on `{1, 2, 3}` and
grows as `(i : ℕ)` outside `{1, 2, 3}`, yielding a non-Bessel family whose weaving along
`{1, 2, 3}` remains a Hilbert–Schmidt frame. -/
noncomputable def pnatNonBesselFam (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
  (if i ∈ ({1, 2, 3} : Finset ℕ+) then (9 / 10 : 𝕜) else ((i : ℕ) : 𝕜)) •
    pnatFrameFam 𝕜 i

/-- Definitional equation for `pnatNonBesselFam`. -/
theorem pnatNonBesselFam_def (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    pnatNonBesselFam 𝕜 i =
      (if i ∈ ({1, 2, 3} : Finset ℕ+) then (9 / 10 : 𝕜) else ((i : ℕ) : 𝕜)) •
        pnatFrameFam 𝕜 i := by
  rfl

/-- Pointwise evaluation of `pnatNonBesselFam`. -/
@[simp, grind =]
theorem pnatNonBesselFam_apply (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    pnatNonBesselFam 𝕜 i x =
      if i = 1 then
        ((27 / 25 : 𝕜) * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)
      else if i = 2 ∨ i = 3 then
        ((9 / 10 : 𝕜) * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)
      else
        (((i : ℕ) : 𝕜) * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) := by
  rw [pnatNonBesselFam_def, smul_apply, pnatFrameFam_apply]
  by_cases hi1 : i = 1
  · subst hi1
    simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton, true_or, smul_smul]
    rw [← mul_assoc]
    congr 1
    norm_num
  · by_cases hi23 : i = 2 ∨ i = 3
    · have hmem : i ∈ ({1, 2, 3} : Finset ℕ+) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr hi23
      simp [hi1, hi23, hmem, smul_smul]
    · have hnot : i ∉ ({1, 2, 3} : Finset ℕ+) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hi1, not_or.mp hi23⟩
      simp [hi1, hi23, hnot, smul_smul]

private lemma norm_natCast_rclike (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ = n := by
  rw [← RCLike.ofReal_natCast, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma norm_inv_twenty (𝕜 : Type*) [RCLike 𝕜] : ‖(20 : 𝕜)⁻¹‖ = (20 : ℝ)⁻¹ := by
  rw [norm_inv, ← Nat.cast_ofNat (n := 20), norm_natCast_rclike]
  norm_num

private lemma norm_sq_pnatFrameFam_apply (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    ‖pnatFrameFam 𝕜 i x‖ ^ 2 =
      ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 +
        if i = 1 then (11 / 25 : ℝ) * ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖ ^ 2 else 0 := by
  rw [pnatFrameFam_def, smul_apply, norm_smul, norm_rankOneCoordCLM_apply,
    norm_pnatL2Basis, mul_one, mul_one]
  by_cases hi : i = 1
  · subst hi
    have h65 : ‖(6 / 5 : 𝕜)‖ = 6 / 5 := by
      rw [norm_div, ← Nat.cast_ofNat (n := 6), ← Nat.cast_ofNat (n := 5),
        norm_natCast_rclike, norm_natCast_rclike]
      norm_num
    simp only [↓reduceIte, h65, mul_pow]
    ring
  · simp [hi]

private lemma summable_norm_sq_pnatFrameFam (𝕜 : Type*) [RCLike 𝕜] (x : ℓ²(ℕ+, 𝕜)) :
    Summable fun i : ℕ+ ↦ ‖pnatFrameFam 𝕜 i x‖ ^ 2 := by
  simp_rw [norm_sq_pnatFrameFam_apply]
  refine (summable_norm_sq_pnatL2 x).add ?_
  exact (hasSum_ite_eq (1 : ℕ+) ((11 / 25 : ℝ) * ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖ ^ 2)).summable

private lemma tsum_norm_sq_pnatFrameFam (𝕜 : Type*) [RCLike 𝕜] (x : ℓ²(ℕ+, 𝕜)) :
    (∑' i : ℕ+, ‖pnatFrameFam 𝕜 i x‖ ^ 2) =
      ‖x‖ ^ 2 + (11 / 25 : ℝ) * ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖ ^ 2 := by
  simp_rw [norm_sq_pnatFrameFam_apply]
  have h1 := summable_norm_sq_pnatL2 x
  have h2 := (hasSum_ite_eq (1 : ℕ+) ((11 / 25 : ℝ) * ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖ ^ 2)).summable
  rw [h1.tsum_add h2, tsum_norm_sq_pnatL2 x, tsum_ite_eq]

/-- `pnatFrameFam 𝕜` is a `(1, 2)`-Hilbert–Schmidt frame for `ℓ²(ℕ+, 𝕜)` with respect to
`ℓ²(ℕ+, 𝕜)`. -/
theorem isGFrameWithBounds_pnatFrameFam (𝕜 : Type*) [RCLike 𝕜] :
    IsGFrameWithBounds (pnatFrameFam 𝕜) 1 2 := by
  refine isGFrameWithBounds_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  refine ⟨summable_norm_sq_pnatFrameFam 𝕜 x, ?_, ?_⟩
  · rw [tsum_norm_sq_pnatFrameFam]
    linarith [sq_nonneg ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖]
  · rw [tsum_norm_sq_pnatFrameFam]
    have h1 : ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa only [inner_pnatL2Basis_apply] using norm_sq_apply_le_pnatL2 x 1
    linarith [sq_nonneg ‖x‖]

private lemma norm_sq_pnatPerturbFam_apply (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    ‖pnatPerturbFam 𝕜 i x‖ ^ 2 =
      ‖pnatFrameFam 𝕜 i x‖ ^ 2 + (1 / 400 : ℝ) * ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 := by
  let u : TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) := pnatFrameFam 𝕜 i x
  let v : TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) := ((20 : 𝕜)⁻¹ •
    rankOneCoordCLM (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 i)) x
  have huv_eq : pnatPerturbFam 𝕜 i x = u + v := by
    rw [pnatPerturbFam_def, add_apply]
  have hne : i + 1 ≠ i := by
    intro h
    have hval := congrArg PNat.val h
    rw [PNat.add_coe, PNat.one_coe] at hval
    omega
  have horth : ⟪u, v⟫_𝕜 = 0 := by
    simp only [u, v, pnatFrameFam_def, smul_apply, inner_smul_left,
      inner_smul_right, inner_rankOneCoordCLM_apply, inner_pnatL2Basis_of_ne hne,
      zero_mul, mul_zero]
  have hv_sq : ‖v‖ ^ 2 = (1 / 400 : ℝ) * ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 := by
    simp only [v, smul_apply, norm_smul, norm_rankOneCoordCLM_apply,
      norm_pnatL2Basis, mul_one, norm_inv_twenty, mul_pow]
    norm_num
  rw [huv_eq, norm_add_sq (𝕜 := 𝕜) u v, horth, map_zero, mul_zero, add_zero, hv_sq]

/-- `pnatPerturbFam 𝕜` is a `2`-Hilbert–Schmidt Bessel family on `ℓ²(ℕ+, 𝕜)`. -/
theorem isGBesselWithBound_pnatPerturbFam (𝕜 : Type*) [RCLike 𝕜] :
    IsGBesselWithBound (pnatPerturbFam 𝕜) 2 := by
  refine isGBesselWithBound_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
  have hsum1 := summable_norm_sq_pnatFrameFam 𝕜 x
  have hsum2 : Summable fun i : ℕ+ ↦ (1 / 400 : ℝ) * ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 :=
    (summable_norm_sq_pnatL2 x).mul_left (1 / 400 : ℝ)
  have hsum : Summable fun i : ℕ+ ↦ ‖pnatPerturbFam 𝕜 i x‖ ^ 2 := by
    simp_rw [norm_sq_pnatPerturbFam_apply]
    exact hsum1.add hsum2
  refine ⟨hsum, ?_⟩
  simp_rw [norm_sq_pnatPerturbFam_apply]
  rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_norm_sq_pnatL2 x]
  have htsum_eq := tsum_norm_sq_pnatFrameFam 𝕜 x
  have h1 : ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [inner_pnatL2Basis_apply] using norm_sq_apply_le_pnatL2 x 1
  linarith [sq_nonneg ‖x‖]

private lemma opNorm_pnatPerturbFam_sub (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    ‖pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i‖ = 1 / 20 := by
  have hdiff : pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i =
      (20 : 𝕜)⁻¹ •
        rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 i) := by
    rw [pnatPerturbFam_def, add_sub_cancel_left]
  simp only [hdiff, norm_smul, opNorm_rankOneCoordCLM, norm_pnatL2Basis, mul_one, norm_inv_twenty]
  norm_num

private lemma norm_sub_sq_pnatPerturbFam_le (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    ‖(pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i) x‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖pnatFrameFam 𝕜 i x‖ ^ 2 := by
  have hdiff : (pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i) x =
      (20 : 𝕜)⁻¹ •
        rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 i) x := by
    rw [pnatPerturbFam_def, sub_apply, add_apply, add_sub_cancel_left, smul_apply]
  have hlhs : ‖(pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i) x‖ ^ 2 =
      (1 / 400 : ℝ) * ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 := by
    simp only [hdiff, norm_smul, norm_rankOneCoordCLM_apply, norm_pnatL2Basis, mul_one,
      norm_inv_twenty, mul_pow]
    norm_num
  have hrhs : ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 ≤ ‖pnatFrameFam 𝕜 i x‖ ^ 2 := by
    rw [norm_sq_pnatFrameFam_apply]
    split_ifs <;> linarith [sq_nonneg ‖⟪pnatL2Basis 𝕜 1, x⟫_𝕜‖]
  linarith [sq_nonneg ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖]

private lemma finite_pnatThreeSet : ({1, 2, 3} : Set ℕ+).Finite :=
  Set.Finite.insert 1 (Set.Finite.insert 2 (Set.finite_singleton 3))

private lemma ncard_pnatThreeSet : ({1, 2, 3} : Set ℕ+).ncard = 3 := by
  have h12 : (1 : ℕ+) ∉ ({2, 3} : Set ℕ+) := by decide
  have h23 : (2 : ℕ+) ∉ ({3} : Set ℕ+) := by decide
  rw [Set.ncard_insert_of_notMem h12 (Set.Finite.insert 2 (Set.finite_singleton 3)),
    Set.ncard_insert_of_notMem h23 (Set.finite_singleton 3), Set.ncard_singleton]

private lemma hsWeaving_pnatPerturbFam_ne (𝕜 : Type*) [RCLike 𝕜] :
    hsWeaving (pnatPerturbFam 𝕜) (pnatFrameFam 𝕜) {1, 2, 3} ≠ pnatFrameFam 𝕜 ∧
      hsWeaving (pnatPerturbFam 𝕜) (pnatFrameFam 𝕜) {1, 2, 3} ≠ pnatPerturbFam 𝕜 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun f ↦ f 1) h
    rw [hsWeaving_apply_mem (by simp : (1 : ℕ+) ∈ ({1, 2, 3} : Set ℕ+))] at h1
    have hnorm := congrArg (fun T : ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) ↦
      ‖T - pnatFrameFam 𝕜 1‖) h1
    rw [sub_self, norm_zero, opNorm_pnatPerturbFam_sub] at hnorm
    norm_num at hnorm
  · have h4 := congrArg (fun f ↦ f 4) h
    have h4not : (4 : ℕ+) ∉ ({1, 2, 3} : Set ℕ+) := by decide
    rw [hsWeaving_apply_notMem h4not] at h4
    have hnorm := congrArg (fun T : ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) ↦
      ‖T - pnatFrameFam 𝕜 4‖) h4
    rw [sub_self, norm_zero, eq_comm, opNorm_pnatPerturbFam_sub] at hnorm
    norm_num at hnorm

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional Hilbert space
`ℓ²(ℕ+, 𝕜)`: `(pnatFrameFam 𝕜, pnatPerturbFam 𝕜, {1, 2, 3})` simultaneously satisfies every
hypothesis of the linear finite-perturbation theorem (both multiplicative and fractional forms),
the `N = 3` numerical example, the quadratic finite-perturbation theorem, and the Bessel-free
perturbation theorems (both localized and global), producing genuinely distinct HS-frame
weavings `hsWeaving (pnatPerturbFam 𝕜) (pnatFrameFam 𝕜) {1, 2, 3}`. -/
theorem exists_pnat_finitePerturbation_joint_witness (𝕜 : Type*) [RCLike 𝕜] :
    let G := pnatFrameFam 𝕜
    let F := pnatPerturbFam 𝕜
    let σ : Set ℕ+ := {1, 2, 3}
    let W := hsWeaving F G σ
    IsGFrameWithBounds G 1 2 ∧
      IsGBesselWithBound F 2 ∧
      σ.Finite ∧
      σ.ncard ≤ 3 ∧
      (∀ i, ‖F i - G i‖ ≤ 1 / 10) ∧
      ((2 : ℝ) * (3 : ℕ) * (1 / 10) * max (Real.sqrt 2) (Real.sqrt 2) < 1) ∧
      ((1 / 10 : ℝ) < 1 / (2 * (3 : ℕ) * max (Real.sqrt 2) (Real.sqrt 2))) ∧
      ((3 : ℕ) * (1 / 10 : ℝ) ^ 2 + 2 * (1 / 10) * Real.sqrt (3 : ℕ) * Real.sqrt 2 < 1) ∧
      (∀ (J : Finset ℕ+) (x : ℓ²(ℕ+, 𝕜)),
        (∑ i ∈ J, ‖(F i - G i) x‖ ^ 2) ≤ (1 / 4 : ℝ) * ∑ i ∈ J, ‖G i x‖ ^ 2) ∧
      W ≠ G ∧
      W ≠ F ∧
      IsGFrameWithBounds W (1 - 3 / 5 * Real.sqrt 2) (2 + 3 / 5 * Real.sqrt 2) ∧
      IsGFrameWithBounds W (1 - (3 : ℕ) * (1 / 10 : ℝ) ^ 2 -
        2 * (1 / 10) * Real.sqrt (3 : ℕ) * Real.sqrt 2) (2 + 2) ∧
      IsGFrameWithBounds W ((1 - Real.sqrt (1 / 4)) ^ 2 * 1) (2 * (1 / 4 + 1) * 2) := by
  have hG := isGFrameWithBounds_pnatFrameFam 𝕜
  have hF := isGBesselWithBound_pnatPerturbFam 𝕜
  have hσ := finite_pnatThreeSet
  have hcard : ({1, 2, 3} : Set ℕ+).ncard ≤ 3 := ncard_pnatThreeSet.le
  have hFG : ∀ i : ℕ+, ‖pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i‖ ≤ 1 / 10 := fun i ↦ by
    rw [opNorm_pnatPerturbFam_sub]
    norm_num
  have hlin : (2 : ℝ) * (3 : ℕ) * (1 / 10) * max (Real.sqrt 2) (Real.sqrt 2) < 1 := by
    simpa using two_mul_three_mul_tenth_mul_sqrt_two_lt_one
  have hdiv : (1 / 10 : ℝ) < 1 / (2 * (3 : ℕ) * max (Real.sqrt 2) (Real.sqrt 2)) := by
    have hden_pos : 0 < 2 * ((3 : ℕ) : ℝ) * max (Real.sqrt 2) (Real.sqrt 2) := by
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [max_self]
      positivity
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hquad :
      ((3 : ℕ) : ℝ) * (1 / 10 : ℝ) ^ 2 + 2 * (1 / 10) * Real.sqrt (3 : ℕ) * Real.sqrt 2 < 1 := by
    have hprod_lt : 2 * (1 / 10 : ℝ) * Real.sqrt (3 : ℕ) * Real.sqrt 2 < 97 / 100 := by
      have hs3 : 0 ≤ Real.sqrt (3 : ℕ) := Real.sqrt_nonneg _
      have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      have hsq : (2 * (1 / 10 : ℝ) * Real.sqrt (3 : ℕ) * Real.sqrt 2) ^ 2 <
          (97 / 100 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    norm_num at hprod_lt ⊢
    linarith
  have hfin : ∀ (J : Finset ℕ+) (x : ℓ²(ℕ+, 𝕜)),
      (∑ i ∈ J, ‖(pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i) x‖ ^ 2) ≤
        (1 / 4 : ℝ) * ∑ i ∈ J, ‖pnatFrameFam 𝕜 i x‖ ^ 2 := fun J x ↦ by
    calc ∑ i ∈ J, ‖(pnatPerturbFam 𝕜 i - pnatFrameFam 𝕜 i) x‖ ^ 2
        ≤ ∑ i ∈ J, (1 / 4 : ℝ) * ‖pnatFrameFam 𝕜 i x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ norm_sub_sq_pnatPerturbFam_le 𝕜 i x
      _ = (1 / 4 : ℝ) * ∑ i ∈ J, ‖pnatFrameFam 𝕜 i x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  have hne := hsWeaving_pnatPerturbFam_ne 𝕜
  have hw_ex := isGFrameWithBounds_hsWeaving_ncard_le_three hG hF hσ hcard hFG
  have hw_quad := isGFrameWithBounds_hsWeaving_quadratic hG hF hσ hcard hFG (by norm_num) hquad
  have hw_loc := isGFrameWithBounds_hsWeaving_of_finset_norm_sub_sq_le hG
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hfin hσ
  exact ⟨hG, hF, hσ, hcard, hFG, hlin, hdiv, hquad, hfin, hne.1, hne.2, hw_ex, hw_quad, hw_loc⟩

/-- `pnatNonBesselFam 𝕜` fails to be a Hilbert–Schmidt Bessel family on `ℓ²(ℕ+, 𝕜)`. -/
theorem not_isGBessel_pnatNonBesselFam (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsGBessel (pnatNonBesselFam 𝕜) := by
  intro hBess
  rw [isGBessel_iff] at hBess
  obtain ⟨B, hB⟩ := hBess
  obtain ⟨m, hm⟩ := exists_nat_gt B
  let k : ℕ+ := ⟨max m 4, by positivity⟩
  have hk_notMem : k ∉ ({1, 2, 3} : Finset ℕ+) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hk_ge : 4 ≤ (k : ℕ) := le_max_right m 4
    rcases hmem with h | h | h <;> rw [h] at hk_ge <;> norm_num at hk_ge
  have hk_ne_one : k ≠ 1 := by
    intro h1
    have hk_ge : 4 ≤ (k : ℕ) := le_max_right m 4
    rw [h1] at hk_ge
    norm_num at hk_ge
  let x : ℓ²(ℕ+, 𝕜) := pnatL2Basis 𝕜 k
  have hx_norm : ‖x‖ = 1 := norm_pnatL2Basis k
  have hknorm : ‖((k : ℕ) : 𝕜)‖ = ((k : ℕ) : ℝ) := by
    rw [← RCLike.ofReal_natCast, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg _)]
  have hval_sq : ‖pnatNonBesselFam 𝕜 k x‖ ^ 2 = ((k : ℕ) : ℝ) ^ 2 := by
    dsimp only [x]
    simp only [pnatNonBesselFam_def, pnatFrameFam_def, smul_apply, hk_notMem, hk_ne_one,
      ↓reduceIte, one_smul, norm_smul, norm_rankOneCoordCLM_apply, inner_pnatL2Basis_self,
      norm_one, norm_pnatL2Basis, mul_one, hknorm, sq]
  have hle := hB.norm_apply_sq_le k x
  rw [hval_sq, hx_norm, one_pow, mul_one] at hle
  have hm_le_k : (m : ℝ) ≤ (k : ℕ) := by exact_mod_cast le_max_left m 4
  have hk_ge_one : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.succ_le_of_lt k.pos
  have hk_le_sq : ((k : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) ^ 2 := by nlinarith
  have hm_lt_sq : B < ((k : ℕ) : ℝ) ^ 2 := hm.trans_le (hm_le_k.trans hk_le_sq)
  linarith

/-- Even though `pnatNonBesselFam 𝕜` is not a Hilbert–Schmidt Bessel family, its finite weaving
with `pnatFrameFam 𝕜` along `{1, 2, 3}` is certified by
`isGFrameWithBounds_hsWeaving_of_subset_finset_norm_sub_sq_le` to be an
`((1 - √(1 / 4)) ^ 2 * 1, 2 * (1 / 4 + 1) * 2)`-Hilbert–Schmidt frame on `ℓ²(ℕ+, 𝕜)`. -/
theorem isGFrameWithBounds_hsWeaving_pnatNonBesselFam (𝕜 : Type*) [RCLike 𝕜] :
    IsGFrameWithBounds (hsWeaving (pnatNonBesselFam 𝕜) (pnatFrameFam 𝕜) {1, 2, 3})
      ((1 - Real.sqrt (1 / 4)) ^ 2 * 1) (2 * (1 / 4 + 1) * 2) := by
  refine isGFrameWithBounds_hsWeaving_of_subset_finset_norm_sub_sq_le
    (isGFrameWithBounds_pnatFrameFam 𝕜) (by norm_num) (by norm_num) finite_pnatThreeSet ?_
  intro J hJ x
  have hpt (i : ℕ+) (hi : i ∈ J) :
      ‖(pnatNonBesselFam 𝕜 i - pnatFrameFam 𝕜 i) x‖ ^ 2 ≤
        (1 / 4 : ℝ) * ‖pnatFrameFam 𝕜 i x‖ ^ 2 := by
    have hi_set : i ∈ ({1, 2, 3} : Finset ℕ+) := by
      have hiσ : i ∈ ({1, 2, 3} : Set ℕ+) := hJ hi
      simpa using hiσ
    have hdiff : (pnatNonBesselFam 𝕜 i - pnatFrameFam 𝕜 i) x =
        (-1 / 10 : 𝕜) • pnatFrameFam 𝕜 i x := by
      rw [sub_apply, pnatNonBesselFam_def, smul_apply]
      simp only [hi_set, ↓reduceIte]
      calc (9 / 10 : 𝕜) • pnatFrameFam 𝕜 i x - pnatFrameFam 𝕜 i x
          = ((9 / 10 : 𝕜) - 1) • pnatFrameFam 𝕜 i x := by rw [sub_smul, one_smul]
        _ = (-1 / 10 : 𝕜) • pnatFrameFam 𝕜 i x := by
          congr 1; norm_num
    have hnorm10 : ‖(-1 / 10 : 𝕜)‖ = 1 / 10 := by
      rw [norm_div, norm_neg, norm_one, ← Nat.cast_ofNat (n := 10), ← RCLike.ofReal_natCast,
        RCLike.norm_ofReal]
      norm_num
    rw [hdiff, norm_smul, hnorm10, mul_pow]
    norm_num
    nlinarith [sq_nonneg ‖pnatFrameFam 𝕜 i x‖]
  calc ∑ i ∈ J, ‖(pnatNonBesselFam 𝕜 i - pnatFrameFam 𝕜 i) x‖ ^ 2
      ≤ ∑ i ∈ J, (1 / 4 : ℝ) * ‖pnatFrameFam 𝕜 i x‖ ^ 2 := Finset.sum_le_sum hpt
    _ = (1 / 4 : ℝ) * ∑ i ∈ J, ‖pnatFrameFam 𝕜 i x‖ ^ 2 := (Finset.mul_sum _ _ _).symm

end PNatL2Witnesses

end Papers.arxiv_2511_12019

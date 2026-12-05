module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2511_08774.CubicSplineKernel
public import Papers.arxiv_2511_08774.EulerConvergence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Boundary Re-Entry Counterexample for Literal `th_cv_scheme` (Section 3.4)

Formalization in Lean with standard Lean axioms of the boundary-re-entry counterexample to the
literal statement of Theorem `th_cv_scheme` (`sample.tex:949-980`) when regularity,
`HasRegData`, and `∇(Φ⁻¹) ∈ L^∞` are stated only on `V = Φ(Ω_ℓ)` without extending to a larger
tube `V' = Φ(Ω_{ℓ'})` (`ℓ < ℓ'`) or ensuring that discrete Euler particles `x_k^j` (`j ≥ n_ℓ`)
remain inside `V`.

## Main declarations

* `Papers.arxiv_2511_08774.erratum_th_cv_scheme_boundary_reentry`: explicit `d = 2`, `ℓ = 1`,
  `δ = 1 / 2` counterexample satisfying every literal hypothesis of `th_cv_scheme` on `V = Φ(Ω_1)`
  while violating the uniform error estimate at `x_* = (1, 0)` due to a single step exiting `V`
  near the inflow boundary `x₁ = e^{-8} - 1` and re-entering at `x_*` with diverging mass
  `ρ_0^{-N₀}`.

## Source correspondence

Addresses Theorem `th_cv_scheme` (Section 3.4, `sample.tex:949-980`) of R. Bailo, J. Binard,
P. Degond, P. Noble, *A Particle method for stationary transport equations* (`arXiv:2511.08774v1`).

## Formalization notes

Literal Theorem `th_cv_scheme` omits the tube extension `ℓ < ℓ'` (`V' = Φ(Ω_{ℓ'})`) and an
exit/re-entry control forcing particles entering `B_d(x, h)` to stay in `V` along `n_ℓ ≤ j`.
For the adjusted theorem with sharp hypotheses, see `Papers/arxiv_2511_08774/Convergence.lean`.
-/

public section

noncomputable section

open Manifold MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval NNReal Real

namespace Papers.arxiv_2511_08774

open TauCeti

section ConvergenceErrataHelpers

private lemma hd2 : 2 ≤ 2 := by norm_num

private def eOne : CoordinateSpace 2 := toCoord hd2 1 (0 : CoordinateSpace 1)

private def erratumC0 : ℝ := Real.exp (-8) - 1

private def erratumAin (u : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * u)) * (8 * (u + 1)) + Real.smoothTransition (2 * u) * 8

private def erratumA (y : CoordinateSpace 2) : CoordinateSpace 2 :=
  (if erratumC0 < firstCoord y then erratumAin (firstCoord y)
    else -(4 * Real.exp (-8) * (2 - Real.exp (-8))) / (erratumC0 - firstCoord y)) • eOne

private def erratumS (y : CoordinateSpace 2) : ℝ :=
  if erratumC0 < firstCoord y then 0 else -(erratumC0 - firstCoord y) ^ (-3 : ℤ)

private def erratumU : Set (CoordinateSpace 2) :=
  {y : CoordinateSpace 2 | erratumC0 < firstCoord y}

private def erratumApos (u : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * u + 1)) * 8 + Real.smoothTransition (4 * u + 1) * erratumAin u

private lemma eOne_fst : firstCoord eOne = 1 := firstCoord_toCoord hd2 _ _

private lemma eOne_tail : tailCoord eOne = 0 := tailCoord_toCoord hd2 _ _

private lemma eOne_zero : eOne 0 = 1 := by
  simpa [firstCoord_apply hd2] using eOne_fst

private lemma eOne_one : eOne 1 = 0 := by
  have h := congrArg (fun ξ : CoordinateSpace 1 ↦ ξ 0) eOne_tail
  simpa [tailCoord_apply hd2] using h

private lemma eOne_norm : ‖eOne‖ = 1 := by
  have h := norm_sub_toCoord_zero_tailCoord hd2 eOne
  rw [eOne_tail, eOne_fst] at h
  have h0 : toCoord hd2 0 (0 : CoordinateSpace 1) = 0 := map_zero (coordEquiv hd2)
  simpa [h0, abs_one] using h

private lemma firstCoord_smul (c : ℝ) (v : CoordinateSpace 2) :
    firstCoord (c • v) = c * firstCoord v := by
  simp only [firstCoord_apply hd2, PiLp.smul_apply, smul_eq_mul]

private lemma erratumC0_lt_neg_half : erratumC0 < -(1 / 2 : ℝ) := by
  have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hexp : Real.exp (-8) ≤ 1 / 9 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h9
  dsimp only [erratumC0]; linarith

private lemma erratumAin_contDiff {n : ℕ∞} : ContDiff ℝ n erratumAin := by
  have hst : ContDiff ℝ n (fun u : ℝ ↦ Real.smoothTransition (2 * u)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  exact ((contDiff_const.sub hst).mul (contDiff_const.mul (contDiff_id.add contDiff_const))).add
    (hst.mul contDiff_const)

private lemma erratumAin_of_nonpos {u : ℝ} (hu : u ≤ 0) : erratumAin u = 8 * (u + 1) := by
  dsimp only [erratumAin]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

private lemma erratumAin_of_half_le {u : ℝ} (hu : 1 / 2 ≤ u) : erratumAin u = 8 := by
  dsimp only [erratumAin]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma erratumAin_bounds {u : ℝ} (hu : erratumC0 < u) :
    8 * Real.exp (-8) ≤ erratumAin u ∧ erratumAin u ≤ 12 := by
  have h01 : 0 ≤ Real.smoothTransition (2 * u) ∧ Real.smoothTransition (2 * u) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [erratumAin_of_nonpos hu0]
    have hu_exp : Real.exp (-8) < u + 1 := by dsimp only [erratumC0] at hu; linarith
    exact ⟨by linarith, by linarith⟩
  · have h8_le : 8 ≤ 8 * (u + 1) := by linarith
    rcases le_or_gt (1 / 2 : ℝ) u with hu_h | hu_h
    · rw [erratumAin_of_half_le hu_h]; exact ⟨by linarith, by norm_num⟩
    · have h12 : 8 * (u + 1) ≤ 12 := by linarith
      dsimp only [erratumAin]; constructor <;> nlinarith [h01.1, h01.2, h8_le, h12, hexp1]

private lemma erratumApos_of_nonneg {u : ℝ} (hu : 0 ≤ u) : erratumApos u = erratumAin u := by
  dsimp only [erratumApos]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma erratumApos_bounds (u : ℝ) : 6 ≤ erratumApos u ∧ erratumApos u ≤ 12 := by
  have h01 : 0 ≤ Real.smoothTransition (4 * u + 1) ∧ Real.smoothTransition (4 * u + 1) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases le_or_gt u (-(1 / 4 : ℝ)) with hu1 | hu1
  · dsimp only [erratumApos]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · have hu_c0 : erratumC0 < u := lt_trans erratumC0_lt_neg_half (by linarith)
    rcases le_or_gt u 0 with hu0 | hu0
    · have h6_12 : 6 ≤ erratumAin u ∧ erratumAin u ≤ 12 := by
        rw [erratumAin_of_nonpos hu0]; constructor <;> linarith
      dsimp only [erratumApos]; constructor <;> nlinarith [h01.1, h01.2, h6_12.1, h6_12.2]
    · rw [erratumApos_of_nonneg hu0.le]
      have hbd := erratumAin_bounds hu_c0
      exact ⟨by
        dsimp only [erratumAin]
        have hs01 : 0 ≤ Real.smoothTransition (2 * u) ∧ Real.smoothTransition (2 * u) ≤ 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have h8u : 8 ≤ 8 * (u + 1) := by linarith
        nlinarith [hs01.1, hs01.2, h8u], hbd.2⟩

private lemma global_ode_pos :
    ∃ yPos : ℝ → ℝ, yPos 0 = 0 ∧ (∀ τ : ℝ, HasDerivAt yPos (erratumApos (yPos τ)) τ) ∧
      (∀ τ : ℝ, 0 ≤ τ → 6 * τ ≤ yPos τ ∧ 0 ≤ yPos τ) := by
  let a₂ : CoordinateSpace 2 → CoordinateSpace 2 := fun y ↦ erratumApos (firstCoord y) • eOne
  have hst4 : ContDiff ℝ 2 (fun u : ℝ ↦ Real.smoothTransition (4 * u + 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have ha₂_cd : ContDiff ℝ 2 a₂ :=
    ((((contDiff_const.sub hst4).mul contDiff_const).add
      (hst4.mul erratumAin_contDiff)).comp (contDiff_firstCoord hd2)).smul contDiff_const
  have ha₂_bd : ∀ y : CoordinateSpace 2, ‖a₂ y‖ ≤ 12 := fun y ↦ by
    change ‖erratumApos (firstCoord y) • eOne‖ ≤ 12
    rw [norm_smul, eOne_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(erratumApos_bounds (firstCoord y)).1])]
    exact (erratumApos_bounds _).2
  let M : Opens (CoordinateSpace 2) := ⟨Set.univ, isOpen_univ⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace 2) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace 2) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec isOpen_univ
    (ha₂_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn
  let x₀M : M := ⟨(0 : CoordinateSpace 2), trivial⟩
  let I := maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace 2))
    (M := M) (charOpenVec isOpen_univ a₂) x₀M
  let γ := maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)
    (charOpenVec isOpen_univ a₂) x₀M
  have h0I : (0 : ℝ) ∈ I := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hopen : IsOpen I := isOpen_maximalIntegralCurveInterval
  have hord : I.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have hγ_deriv : ∀ τ ∈ I,
      HasDerivAt (fun r ↦ (γ r : CoordinateSpace 2)) (a₂ (γ τ : CoordinateSpace 2)) τ :=
    fun τ hτ ↦ hasDerivAt_val_of_isMIntegralCurveOn isOpen_univ hopen
      (isMIntegralCurveOn_maximalIntegralCurve hvM) hτ
  have hγ0 : (γ 0 : CoordinateSpace 2) = 0 := by
    dsimp only [γ]
    rw [← TauCeti.flowOf_apply (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M),
      TauCeti.flowOf_zero (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)]
  have mk_K : ∀ R : ℝ, IsCompact (Subtype.val ⁻¹' (closedBall (0 : CoordinateSpace 2) R) :
      Set M) := fun R ↦ by
    have himg : Subtype.val '' ((Subtype.val : M → CoordinateSpace 2) ⁻¹' closedBall 0 R) =
        closedBall 0 R := by
      ext y; simp only [mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨_, _, hzK, hzy⟩ ↦ hzy ▸ hzK, fun hy ↦ ⟨y, trivial, hy, rfl⟩⟩
    have hKc := isCompact_closedBall (0 : CoordinateSpace 2) R
    rw [← himg] at hKc; exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hKc
  have hup : ¬ BddAbove I := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0I⟩ hbdd
    obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hopen 0 h0I
    have h0b : 0 < sSup I := lt_of_lt_of_le (half_pos hr₀) (le_csSup hbdd (hball0 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₀)]
      exact half_lt_self hr₀)))
    obtain ⟨a₀, ha₀, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    obtain ⟨t, ht_Ioo, h0t, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
      (Filter.Eventually.and (Ioo_mem_nhdsLT h0b)
        (eventually_notMem_nhdsLT_maximalIntegralCurve hvM hlub (mk_K (12 * sSup I))))).exists
    have hsub_0t : Icc 0 t ⊆ I := hord.out h0I (hsub ⟨ha₀.trans ht_Ioo.1, ht_Ioo.2⟩)
    have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (f := fun r ↦ (γ r : CoordinateSpace 2)) (C := 12)
      (fun τ hτ ↦ (hγ_deriv τ (hsub_0t hτ)).differentiableAt)
      (fun τ hτ ↦ by rw [(hγ_deriv τ (hsub_0t hτ)).deriv]; exact ha₂_bd _)
      ⟨le_rfl, h0t.1.le⟩ ⟨h0t.1.le, le_rfl⟩
    simp only [hγ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0t.1.le] at hmvt
    exact htK (show (γ t : CoordinateSpace 2) ∈ closedBall 0 (12 * sSup I) by
      rw [mem_closedBall_iff_norm, sub_zero]
      exact hmvt.trans (mul_le_mul_of_nonneg_left ht_Ioo.2.le (by norm_num)))
  have hlow : ¬ BddBelow I := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0I⟩ hbdd
    obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hopen 0 h0I
    have hc0 : sInf I < 0 := lt_of_le_of_lt (csInf_le hbdd (hball0 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr₀)]
      exact half_lt_self hr₀))) (neg_lt_zero.mpr (half_pos hr₀))
    obtain ⟨b₀, hb₀, hc_lt, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    obtain ⟨t, ht_Ioo, ht0, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hc_lt)
      (Filter.Eventually.and (Ioo_mem_nhdsGT hc0)
        (eventually_notMem_nhdsGT_maximalIntegralCurve hvM hglb (mk_K (12 * (-sInf I)))))).exists
    have hsub_t0 : Icc t 0 ⊆ I := hord.out (hsub ⟨ht_Ioo.1, ht_Ioo.2.trans hb₀⟩) h0I
    have hmvt := (convex_Icc t (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun r ↦ (γ r : CoordinateSpace 2)) (C := 12)
      (fun τ hτ ↦ (hγ_deriv τ (hsub_t0 hτ)).differentiableAt)
      (fun τ hτ ↦ by rw [(hγ_deriv τ (hsub_t0 hτ)).deriv]; exact ha₂_bd _)
      ⟨le_rfl, ht0.2.le⟩ ⟨ht0.2.le, le_rfl⟩
    simp only [hγ0, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonpos ht0.2.le] at hmvt
    exact htK (show (γ t : CoordinateSpace 2) ∈ closedBall 0 (12 * (-sInf I)) by
      rw [mem_closedBall_iff_norm, sub_zero]
      exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [ht_Ioo.1]) (by norm_num)))
  have hI_univ : I = Set.univ := by
    ext t; simp only [mem_univ, iff_true]
    obtain ⟨s₁, hs₁, hts₁⟩ := not_bddBelow_iff.mp hlow t
    obtain ⟨s₂, hs₂, hts₂⟩ := not_bddAbove_iff.mp hup t
    exact hord.out hs₁ hs₂ ⟨hts₁.le, hts₂.le⟩
  let yPos : ℝ → ℝ := fun τ ↦ firstCoord (γ τ : CoordinateSpace 2)
  have hyPos0 : yPos 0 = 0 := by dsimp only [yPos]; rw [hγ0, firstCoord_apply hd2, PiLp.zero_apply]
  have hyPos_deriv : ∀ τ : ℝ, HasDerivAt yPos (erratumApos (yPos τ)) τ := fun τ ↦ by
    let L : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
    have hL : (firstCoord (d := 2)) = L := funext (firstCoord_apply hd2)
    refine ((L.hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ (hI_univ ▸ trivial))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by dsimp only [Function.comp_def, yPos]; rw [hL])
      ).congr_deriv ?_
    rw [← hL]; dsimp only [a₂]; rw [firstCoord_smul, eOne_fst, mul_one]
  refine ⟨yPos, hyPos0, hyPos_deriv, fun τ hτ ↦ ?_⟩
  have hderiv_sub : ∀ r : ℝ,
      HasDerivAt (fun τ ↦ yPos τ - 6 * τ) (erratumApos (yPos r) - 6) r := fun r ↦
    ((hyPos_deriv r).sub ((hasDerivAt_id' r).const_mul 6)).congr_deriv (by ring)
  have hmono : Monotone (fun r ↦ yPos r - 6 * r) := monotone_of_deriv_nonneg
    (fun r ↦ (hderiv_sub r).differentiableAt) fun r ↦ by
      rw [(hderiv_sub r).deriv]; linarith [(erratumApos_bounds (yPos r)).1]
  have hle := hmono hτ; dsimp only at hle; rw [hyPos0, mul_zero, sub_zero] at hle
  exact ⟨by linarith, by linarith⟩

private lemma deriv_erratumAin_on_nonpos {u : ℝ} (hu : u ≤ 0) :
    deriv erratumAin u = 8 := by
  have h_neg : ∀ v < 0, deriv erratumAin v = 8 := fun v hv ↦ by
    have hev : erratumAin =ᶠ[𝓝 v] fun t : ℝ ↦ 8 * (t + 1) := by
      filter_upwards [gt_mem_nhds hv] with t ht; exact erratumAin_of_nonpos ht.le
    rw [hev.deriv_eq]
    exact (by simpa using ((hasDerivAt_id' v).add_const 1).const_mul (8 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 8 * (t + 1)) 8 v).deriv
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · have hcd1 : ContDiff ℝ 1 (deriv erratumAin) :=
      (contDiff_succ_iff_deriv.mp (erratumAin_contDiff (n := 2))).2.2
    exact tendsto_nhds_unique
      (hcd1.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact (h_neg t ht).symm))
  · exact h_neg u hu_lt

private lemma erratumAin_deriv_bounded :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ u : ℝ, |deriv erratumAin u| ≤ M₁) ∧ (∀ u : ℝ, |deriv (deriv erratumAin) u| ≤ M₂) := by
  have hcd1 : ContDiff ℝ ((0 : ℕ∞) + 1) (deriv erratumAin) :=
    (contDiff_succ_iff_deriv.mp (erratumAin_contDiff (n := 2))).2.2
  have hcont2 : Continuous (deriv (deriv erratumAin)) :=
    (contDiff_succ_iff_deriv.mp hcd1).2.2.continuous
  obtain ⟨m₁, hm₁⟩ := isCompact_Icc.bddAbove_image hcd1.continuous.norm.continuousOn
  obtain ⟨m₂, hm₂⟩ := isCompact_Icc.bddAbove_image hcont2.norm.continuousOn
  refine ⟨max m₁ 8, max m₂ 0, by positivity, le_max_right _ _, fun u ↦ ?_, fun u ↦ ?_⟩
  · rcases le_or_gt u 0 with hu0 | hu0
    · rw [deriv_erratumAin_on_nonpos hu0, abs_of_pos (by norm_num)]; exact le_max_right _ _
    · rcases le_or_gt u (1 / 2 : ℝ) with hu_h | hu_h
      · exact (hm₁ ⟨u, ⟨hu0.le, hu_h⟩, rfl⟩).trans (le_max_left _ _)
      · have hev : erratumAin =ᶠ[𝓝 u] fun _ ↦ (8 : ℝ) := by
          filter_upwards [lt_mem_nhds hu_h] with t ht; exact erratumAin_of_half_le ht.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
  · rcases lt_or_ge u 0 with hu0 | hu0
    · have hev : deriv erratumAin =ᶠ[𝓝 u] fun _ ↦ (8 : ℝ) := by
        filter_upwards [gt_mem_nhds hu0] with t ht; exact deriv_erratumAin_on_nonpos ht.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · rcases le_or_gt u (1 / 2 : ℝ) with hu_h | hu_h
      · exact (hm₂ ⟨u, ⟨hu0, hu_h⟩, rfl⟩).trans (le_max_left _ _)
      · have hev : deriv erratumAin =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
          filter_upwards [lt_mem_nhds hu_h] with t ht
          have hev2 : erratumAin =ᶠ[𝓝 t] fun _ ↦ (8 : ℝ) := by
            filter_upwards [lt_mem_nhds ht] with s hs; exact erratumAin_of_half_le hs.le
          rw [hev2.deriv_eq, deriv_const]
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

private lemma norm_smulRight_le_local {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (c : E →L[ℝ] ℝ) (w : W) :
    ‖c.smulRight w‖ ≤ ‖c‖ * ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc |c v| * ‖w‖ ≤ (‖c‖ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg _)
      _ = ‖c‖ * ‖w‖ * ‖v‖ := by ring

private lemma fderivDivergence_congr_of_eventuallyEq
    {a b : CoordinateSpace 2 → CoordinateSpace 2} {x : CoordinateSpace 2}
    (h : a =ᶠ[𝓝 x] b) :
    MeasureTheory.fderivDivergence a x = MeasureTheory.fderivDivergence b x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg (fun f : CoordinateSpace 2 →L[ℝ] ℝ ↦ f (EuclideanSpace.single j 1))
    (h.fun_comp (fun v : CoordinateSpace 2 ↦ v j)).fderiv_eq

private lemma fderivDivergence_comp_firstCoord_smul_eOne {φ : ℝ → ℝ} {y : CoordinateSpace 2}
    (hφ : DifferentiableAt ℝ φ (firstCoord y)) :
    MeasureTheory.fderivDivergence (fun z ↦ φ (firstCoord z) • eOne) y =
      deriv φ (firstCoord y) := by
  let L₀ : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
  have hL₀ : (firstCoord (d := 2)) = L₀ := funext (firstCoord_apply hd2)
  have hcomp := hφ.hasDerivAt.comp_hasFDerivAt y (by rw [hL₀]; exact L₀.hasFDerivAt)
  have hterm : ∀ j : Fin 2,
      fderiv ℝ (fun z ↦ (φ (firstCoord z) • eOne) j) y =
        (eOne j * deriv φ (firstCoord y)) • L₀ := fun j ↦ by
    have hm := (hcomp.const_mul (eOne j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ show (φ (firstCoord z) • eOne) j =
        eOne j * (φ ∘ firstCoord) z by
          simp only [Function.comp_def, PiLp.smul_apply, smul_eq_mul, mul_comm])
    rw [hm.fderiv, smul_smul]
  rw [MeasureTheory.fderivDivergence_apply]
  simp_rw [hterm, smul_apply, smul_eq_mul, Fin.sum_univ_two]
  have he00 : L₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⟨0, by omega⟩ = 1; simp
  have he01 : L₀ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ⟨0, by omega⟩ = 0; simp
  rw [he00, he01, eOne_zero, eOne_one]; ring

private lemma erratum_log_bounds {N : ℕ} (hN : 100 ≤ N) :
    -(8 / (N : ℝ)) ≤ Real.log (1 - 4 / (N : ℝ)) ∧ Real.log (1 - 4 / (N : ℝ)) ≤ 0 ∧
      Real.log (1 - 8 / (N : ℝ)) ≤ -(8 / (N : ℝ)) - 32 / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have h4N : (0 : ℝ) < 4 / (N : ℝ) ∧ 4 / (N : ℝ) ≤ 1 / 2 :=
    ⟨by positivity, by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith⟩
  have h8N : (0 : ℝ) < 8 / (N : ℝ) ∧ 8 / (N : ℝ) ≤ 1 / 2 :=
    ⟨by positivity, by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith⟩
  have hlog_ge : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 2 → -2 * t ≤ Real.log (1 - t) := fun {t} ht0 ht_h ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.log (1 - s) + 2 * s
    have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (-1 / (1 - s) + 2) s := fun s hs ↦
      ((((hasDerivAt_id' s).const_sub 1).log (by linarith [hs.2, ht_h])).add
        ((hasDerivAt_id' s).const_mul 2)).congr_deriv (by ring)
    have h0t := (monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hd s (interior_subset hs)).deriv, neg_div, neg_add_eq_sub, sub_nonneg,
          div_le_iff₀ (by linarith [(interior_subset hs).2, ht_h])]
        linarith [(interior_subset hs).2, ht_h]) ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    dsimp only [g] at h0t; rw [sub_zero, Real.log_one, mul_zero, add_zero] at h0t; linarith
  have hlog_le : ∀ {t : ℝ}, 0 ≤ t → t < 1 → Real.log (1 - t) ≤ -t - t ^ 2 / 2 :=
    fun {t} ht0 ht1 ↦ by
    let f : ℝ → ℝ := fun s ↦ Real.log (1 - s) + s + s ^ 2 / 2
    have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (-1 / (1 - s) + 1 + s) s := fun s hs ↦
      (((((hasDerivAt_id' s).const_sub 1).log (by linarith [hs.2, ht1])).add
        (hasDerivAt_id' s)).add
        (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))).congr_deriv (by ring)
    have h0t := (antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have h1s : 0 < 1 - s := by linarith [(interior_subset hs).2, ht1]
        rw [(hd s (interior_subset hs)).deriv,
          show -1 / (1 - s) + 1 + s = -(s ^ 2) / (1 - s) by field_simp [h1s.ne']; ring]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) h1s.le)
      ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    dsimp only [f] at h0t
    rw [sub_zero, Real.log_one, add_zero, zero_pow (by norm_num), zero_div, add_zero] at h0t
    linarith
  refine ⟨by linarith [hlog_ge h4N.1.le h4N.2, show -(8 / (N : ℝ)) = -2 * (4 / (N : ℝ)) by ring],
    Real.log_nonpos (by linarith) (by linarith [h4N.1]), ?_⟩
  linarith [hlog_le h8N.1.le (by linarith),
    show -(8 / (N : ℝ)) - (8 / (N : ℝ)) ^ 2 / 2 = -(8 / (N : ℝ)) - 32 / (N : ℝ) ^ 2 by ring]

private lemma exp_le_quadratic_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hd : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have h0 := (antitone_of_deriv_nonpos (fun t ↦ (hd t).differentiableAt) fun t ↦ by
    rw [(hd t).deriv]; linarith [Real.add_one_le_exp t]) hx
  dsimp only [f] at h0
  rw [add_zero, zero_pow (by norm_num), zero_div, add_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma cubicSplineBase_ge_quarter_of_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    10 / (7 * π) ≤ cubicSplineBase r := by
  rw [cubicSplineBase_piecewise, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith)))]
  have hq : 1 / 4 ≤ 1 - (3 / 2 : ℝ) * (2 * r) ^ 2 + (3 / 4 : ℝ) * (2 * r) ^ 3 := by
    have hnonneg : 0 ≤ (3 / 4 : ℝ) * (1 - 2 * r) * (1 + 2 * r * (1 - 2 * r)) := by
      have h1 : 0 ≤ 1 - 2 * r := by linarith
      have h2 : 0 ≤ 2 * r := by linarith
      positivity
    linarith [show 1 - (3 / 2 : ℝ) * (2 * r) ^ 2 + (3 / 4 : ℝ) * (2 * r) ^ 3 =
      1 / 4 + (3 / 4) * (1 - 2 * r) * (1 + 2 * r * (1 - 2 * r)) by ring]
  calc 10 / (7 * π) = (40 / (7 * π)) * (1 / 4) := by ring
    _ ≤ (40 / (7 * π)) * (1 - (3 / 2 : ℝ) * (2 * r) ^ 2 + (3 / 4 : ℝ) * (2 * r) ^ 3) :=
        mul_le_mul_of_nonneg_left hq (by positivity)

private def erratumR0 (N : ℕ) : ℝ :=
  (Real.exp (-8) * (1 - 4 / (N : ℝ))) ^ ((1 : ℝ) / ((N : ℝ) - 1))

private def erratumDelta (N : ℕ) : ℝ := (1 - erratumR0 N) / 8

private lemma erratum_step_bounds {N : ℕ} (hN : 1000 ≤ N) :
    1 / (2 * (N : ℝ)) < erratumDelta N ∧ erratumDelta N < 1 / (N : ℝ) ∧
      1 - 7 / (N : ℝ) ≤ (N : ℝ) * erratumDelta N ∧
      -(N : ℤ) - 8 ≤ lowerTimeIndex 1 (erratumDelta N) ∧
      lowerTimeIndex 1 (erratumDelta N) ≤ -(N : ℤ) ∧
      0 < erratumR0 N ∧ erratumR0 N < 1 ∧
      (erratumR0 N) ^ (N - 1) = Real.exp (-8) * (1 - 4 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h4N_pos : (0 : ℝ) < 1 - 4 / (N : ℝ) := by rw [sub_pos, div_lt_one hN_pos]; linarith
  have hbase_pos : 0 < Real.exp (-8) * (1 - 4 / (N : ℝ)) := mul_pos (Real.exp_pos _) h4N_pos
  have hbase_lt1 : Real.exp (-8) * (1 - 4 / (N : ℝ)) < 1 := by
    have hexp : Real.exp (-8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h4 : 1 - 4 / (N : ℝ) ≤ 1 := by linarith [show (0 : ℝ) < 4 / N by positivity]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le h4).trans_lt hexp
  have hr₀_pos : 0 < erratumR0 N := Real.rpow_pos_of_pos hbase_pos _
  have hr₀_lt1 : erratumR0 N < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt1 (by positivity)
  have hr₀_pow : (erratumR0 N) ^ (N - 1) = Real.exp (-8) * (1 - 4 / (N : ℝ)) := by
    dsimp only [erratumR0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
      show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num,
      one_div, inv_mul_cancel₀ hNm1_pos.ne', Real.rpow_one]
  obtain ⟨hlog4_ge, hlog4_le, hlog8_le⟩ := erratum_log_bounds (by omega : 100 ≤ N)
  let L : ℝ := (-8 + Real.log (1 - 4 / (N : ℝ))) / ((N : ℝ) - 1)
  have hr₀_exp : erratumR0 N = Real.exp L := by
    dsimp only [erratumR0, L]
    rw [Real.rpow_def_of_pos hbase_pos, Real.log_mul (Real.exp_pos _).ne' h4N_pos.ne',
      Real.log_exp]
    congr 1; ring
  have hL_le : L ≤ -(8 / ((N : ℝ) - 1)) := by
    dsimp only [L]; rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hNm1_pos.le
  have hL_neg : L < 0 := lt_of_le_of_lt hL_le (neg_lt_zero.mpr (div_pos (by norm_num) hNm1_pos))
  have hL_ge : -(10 / (N : ℝ)) ≤ L := by
    dsimp only [L]
    have h2 : (8 + 8 / (N : ℝ)) / ((N : ℝ) - 1) ≤ 10 / (N : ℝ) := by
      rw [div_le_div_iff₀ hNm1_pos hN_pos,
        (show (8 + 8 / (N : ℝ)) * (N : ℝ) = 8 * (N : ℝ) + 8 by field_simp)]
      linarith
    have h3 : -(8 + 8 / (N : ℝ)) / ((N : ℝ) - 1) ≤
        (-8 + Real.log (1 - 4 / (N : ℝ))) / ((N : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hNm1_pos.le
    rw [neg_div] at h3; linarith
  have h_log_cmp : ((N : ℝ) - 1) * Real.log (1 - 8 / (N : ℝ)) <
      -8 + Real.log (1 - 4 / (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog8_le hNm1_pos.le
    have hdiff : -(8 + 8 / (N : ℝ)) - ((N : ℝ) - 1) * (-(8 / (N : ℝ)) - 32 / (N : ℝ) ^ 2) =
        (16 * (N : ℝ) - 32) / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']; ring
    have hpos : 0 < (16 * (N : ℝ) - 32) / (N : ℝ) ^ 2 :=
      div_pos (by linarith) (sq_pos_of_pos hN_pos)
    linarith
  have hΔs₀_lt : erratumDelta N < 1 / (N : ℝ) := by
    have h8N_pos : (0 : ℝ) < 1 - 8 / (N : ℝ) := by rw [sub_pos, div_lt_one hN_pos]; linarith
    have hexp_lt : (1 - 8 / (N : ℝ)) ^ ((N : ℝ) - 1) < Real.exp (-8) * (1 - 4 / (N : ℝ)) := by
      rw [Real.rpow_def_of_pos h8N_pos, ← Real.exp_log hbase_pos,
        Real.log_mul (Real.exp_pos _).ne' h4N_pos.ne', Real.log_exp, mul_comm]
      exact Real.exp_lt_exp.mpr h_log_cmp
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg h8N_pos.le _) hexp_lt (one_div_pos.mpr hNm1_pos)
    rw [← Real.rpow_mul h8N_pos.le, mul_one_div_cancel hNm1_pos.ne', Real.rpow_one] at hrp
    change 1 - 8 / (N : ℝ) < erratumR0 N at hrp
    dsimp only [erratumDelta]; linarith [show (8 : ℝ) / (N : ℝ) = 8 * (1 / (N : ℝ)) by ring]
  have hΔs₀_gt : 1 / (2 * (N : ℝ)) < erratumDelta N := by
    have hNm2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    have hbound := mul_le_mul_of_nonneg_left (by linarith : -Real.log (1 - 4 / (N : ℝ)) ≤ 8 / N)
      hNm2.le
    have halt : ((N : ℝ) - 2) * (8 / (N : ℝ)) = 8 - 16 / (N : ℝ) := by
      field_simp [hN_pos.ne']; ring
    have h16 : (0 : ℝ) < 16 / (N : ℝ) := by positivity
    have h_cmp2 : -8 + Real.log (1 - 4 / (N : ℝ)) < ((N : ℝ) - 1) * Real.log (1 - 4 / (N : ℝ)) := by
      nlinarith
    have hexp_gt : Real.exp (-8) * (1 - 4 / (N : ℝ)) < (1 - 4 / (N : ℝ)) ^ ((N : ℝ) - 1) := by
      rw [Real.rpow_def_of_pos h4N_pos, ← Real.exp_log hbase_pos,
        Real.log_mul (Real.exp_pos _).ne' h4N_pos.ne', Real.log_exp, mul_comm]
      exact Real.exp_lt_exp.mpr h_cmp2
    have hrp := Real.rpow_lt_rpow hbase_pos.le hexp_gt (one_div_pos.mpr hNm1_pos)
    rw [← Real.rpow_mul h4N_pos.le, mul_one_div_cancel hNm1_pos.ne', Real.rpow_one] at hrp
    have h1 : erratumR0 N < 1 - 4 / (N : ℝ) := hrp
    dsimp only [erratumDelta]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have heq : (1 - (1 - 4 / (N : ℝ))) * (2 * (N : ℝ)) = 8 := by field_simp [hN_pos.ne']; ring
    nlinarith
  have hNΔ_ge : 1 - 7 / (N : ℝ) ≤ (N : ℝ) * erratumDelta N := by
    have hexp_q := exp_le_quadratic_of_nonpos hL_neg.le; rw [← hr₀_exp] at hexp_q
    have hL2 : L ^ 2 / 2 ≤ 50 / (N : ℝ) ^ 2 := by
      have hsq : L ^ 2 ≤ (10 / (N : ℝ)) ^ 2 := by
        rw [sq_le_sq, abs_of_nonpos hL_neg.le, abs_of_pos (by positivity)]; linarith [hL_ge]
      linarith [show (10 / (N : ℝ)) ^ 2 / 2 = 50 / (N : ℝ) ^ 2 by ring]
    have hL_lt_8N : L < -(8 / (N : ℝ)) := lt_of_le_of_lt hL_le
      (by rw [neg_lt_neg_iff, div_lt_div_iff₀ hN_pos hNm1_pos]; linarith)
    have h8Δ : 8 / (N : ℝ) - 50 / (N : ℝ) ^ 2 ≤ 8 * erratumDelta N := by
      dsimp only [erratumDelta]; linarith
    have hm := mul_le_mul_of_nonneg_left h8Δ hN_pos.le
    rw [show (N : ℝ) * (8 / (N : ℝ) - 50 / (N : ℝ) ^ 2) = 8 - 50 / (N : ℝ) by field_simp,
      show (N : ℝ) * (8 * erratumDelta N) = 8 * ((N : ℝ) * erratumDelta N) by ring] at hm
    have h50_56 : (50 : ℝ) / (N : ℝ) ≤ 56 / (N : ℝ) := by gcongr; norm_num
    linarith [show 8 * (7 / (N : ℝ)) = 56 / (N : ℝ) by ring]
  have hΔ_pos : 0 < erratumDelta N := lt_trans (by positivity) hΔs₀_gt
  have hnℓ_le : lowerTimeIndex 1 (erratumDelta N) ≤ -(N : ℤ) := by
    rw [lowerTimeIndex_def, Int.ceil_le, div_le_iff₀ hΔ_pos]; push_cast
    have h1 := mul_le_mul_of_nonneg_left hΔs₀_lt.le hN_pos.le
    rw [mul_one_div_cancel hN_pos.ne'] at h1; linarith
  have hnℓ_ge : -(N : ℤ) - 8 ≤ lowerTimeIndex 1 (erratumDelta N) := by
    rw [lowerTimeIndex_def, Int.le_ceil_iff]; push_cast; rw [lt_div_iff₀ hΔ_pos]
    have hm : ((N : ℝ) + 9) * (1 - 7 / (N : ℝ)) / (N : ℝ) ≤ ((N : ℝ) + 9) * erratumDelta N := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hN_pos).mpr hNΔ_ge)
        (by positivity)
    have hgt1 : 1 < ((N : ℝ) + 9) * (1 - 7 / (N : ℝ)) / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos, show ((N : ℝ) + 9) * (1 - 7 / (N : ℝ)) =
        (N : ℝ) + 2 - 63 / (N : ℝ) by field_simp [hN_pos.ne']; ring]
      have h63 : 63 / (N : ℝ) < 1 := by rw [div_lt_one hN_pos]; linarith
      linarith
    linarith
  exact ⟨hΔs₀_gt, hΔs₀_lt, hNΔ_ge, hnℓ_ge, hnℓ_le, hr₀_pos, hr₀_lt1, hr₀_pow⟩

private lemma erratumA_fst_gt {y : CoordinateSpace 2} (hy : erratumC0 < firstCoord y) :
    firstCoord (erratumA y) = erratumAin (firstCoord y) := by
  dsimp only [erratumA]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, firstCoord_smul, eOne_fst, mul_one]

private lemma erratumA_fst_le {y : CoordinateSpace 2} (hy : firstCoord y ≤ erratumC0) :
    firstCoord (erratumA y) =
      -(4 * Real.exp (-8) * (2 - Real.exp (-8))) / (erratumC0 - firstCoord y) := by
  dsimp only [erratumA]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hy (not_le.mpr h), firstCoord_smul, eOne_fst, mul_one]

private lemma erratum_euler_tail (ε Δs : ℝ) :
    ∀ k j, tailCoord (eulerPos hd2 erratumA ε Δs k j) = transverseNode 2 ε k := by
  have ha_tail : ∀ y : CoordinateSpace 2, tailCoord (erratumA y) = 0 := fun y ↦ by
    ext r; dsimp only [erratumA]
    rw [tailCoord_apply hd2, PiLp.smul_apply, smul_eq_mul,
      show eOne ⟨r.1 + 1, by omega⟩ = 0 from by rw [show r = 0 by omega]; exact eOne_one,
      mul_zero, PiLp.zero_apply]
  have htail_eq : ∀ z w : CoordinateSpace 2, tailCoord w = 0 →
      ∀ s : ℝ, tailCoord (z + s • w) = tailCoord z ∧ tailCoord (z - s • w) = tailCoord z := by
    intro z w hw s
    have hw1 : w 1 = 0 := by
      simpa [tailCoord_apply hd2] using congrArg (fun ξ : CoordinateSpace 1 ↦ ξ 0) hw
    constructor <;> ext r <;>
      (have hr0 : r = 0 := by omega
       subst hr0
       rw [tailCoord_apply hd2, tailCoord_apply hd2]
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
         show (⟨(0 : Fin (2 - 1)).1 + 1, by omega⟩ : Fin 2) = 1 from rfl, hw1,
         mul_zero, add_zero, sub_zero])
  intro k j
  rcases le_total 0 j with hj | hj
  · lift j to ℕ using hj
    induction j with
    | zero => simp [tailCoord_toCoord hd2]
    | succ n ihn =>
      rw [Nat.cast_add, Nat.cast_one,
        eulerPos_add_one_of_nonneg hd2 erratumA ε Δs k (Int.natCast_nonneg n),
        (htail_eq _ _ (ha_tail _) _).1, ihn]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    induction m with
    | zero => simp [tailCoord_toCoord hd2]
    | succ n ihn =>
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega,
        eulerPos_sub_one_of_nonpos hd2 erratumA ε Δs k (by omega : -(n : ℤ) ≤ 0),
        (htail_eq _ _ (ha_tail _) _).2, ihn (by omega : -(n : ℤ) ≤ 0)]

private lemma erratum_euler_fwd {N : ℕ} (hN : 1000 ≤ N) {ε : ℝ} (_hε : 0 < ε) :
    ∀ k (j : ℕ), 8 * (j : ℝ) * erratumDelta N ≤
        firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k j) ∧
      0 ≤ eulerRho hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0) ε (erratumDelta N) k j := by
  have hΔ_pos : 0 < erratumDelta N := lt_trans (by positivity) (erratum_step_bounds hN).1
  intro k j
  induction j with
  | zero =>
    refine ⟨by simp only [Nat.cast_zero, mul_zero, zero_mul, eulerPos_zero,
      firstCoord_toCoord hd2]; exact le_rfl, ?_⟩
    simp only [Nat.cast_zero, eulerRho_zero, eulerWeight_zero]
    rw [erratumA_fst_gt (by rw [firstCoord_toCoord hd2]; linarith [erratumC0_lt_neg_half]),
      firstCoord_toCoord hd2, erratumAin_of_nonpos le_rfl]
    positivity
  | succ n ihn =>
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have h8n : 0 ≤ 8 * (n : ℝ) * erratumDelta N := by positivity
    have hfc_n_c0 : erratumC0 < firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k n) :=
      lt_of_lt_of_le erratumC0_lt_neg_half (by linarith [ihn.1, h8n])
    have hain_ge8 : 8 ≤ erratumAin (firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k n)) := by
      have h01 : 0 ≤ Real.smoothTransition (2 * firstCoord
          (eulerPos hd2 erratumA ε (erratumDelta N) k n)) ∧
          Real.smoothTransition (2 * firstCoord
            (eulerPos hd2 erratumA ε (erratumDelta N) k n)) ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have h8u : 8 ≤ 8 * (firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k n) + 1) := by
        linarith [ihn.1, h8n]
      dsimp only [erratumAin]; nlinarith [h01.1, h01.2, h8u]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [eulerPos_add_one_of_nonneg hd2 erratumA ε (erratumDelta N) k hn0,
      eulerRho_add_one_of_nonneg hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0)
        ε (erratumDelta N) k hn0]
    refine ⟨?_, ?_⟩
    · have heq : firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k n +
          erratumDelta N • erratumA (eulerPos hd2 erratumA ε (erratumDelta N) k n)) =
          firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k n) +
            erratumDelta N *
              firstCoord (erratumA (eulerPos hd2 erratumA ε (erratumDelta N) k n)) := by
        simp only [firstCoord_apply hd2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [heq, erratumA_fst_gt hfc_n_c0]; nlinarith [ihn.1, hΔ_pos, hain_ge8]
    · have hS0 : erratumS (eulerPos hd2 erratumA ε (erratumDelta N) k n) = 0 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hfc_n_c0 h
      rw [hS0]; linarith [ihn.2]

private lemma erratum_euler_bwd {N : ℕ} (hN : 1000 ≤ N) {ε : ℝ} (_hε : 0 < ε) :
    ∀ k (m : ℕ), m ≤ N - 1 →
      firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k (-(m : ℤ))) = (erratumR0 N) ^ m - 1 ∧
      eulerWeight hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0) ε (erratumDelta N) k (-(m : ℤ)) =
        8 * erratumDelta N * ε * (erratumR0 N) ^ m ∧
      eulerRho hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0) ε (erratumDelta N) k (-(m : ℤ)) =
        8 * erratumDelta N * ε := by
  obtain ⟨hΔ_lo, -, -, -, -, hr₀_pos, hr₀_lt1, hr₀_pow⟩ := erratum_step_bounds hN
  intro k m hm
  induction m with
  | zero =>
    have ha0 : firstCoord (erratumA (toCoord hd2 0 (transverseNode 2 ε k))) = 8 := by
      rw [erratumA_fst_gt (by rw [firstCoord_toCoord hd2]; linarith [erratumC0_lt_neg_half]),
        firstCoord_toCoord hd2, erratumAin_of_nonpos le_rfl]
      norm_num
    simp only [Nat.cast_zero, neg_zero, pow_zero, mul_one,
      eulerPos_zero, firstCoord_toCoord hd2, eulerWeight_zero, eulerRho_zero, ha0]
    refine ⟨by ring, by ring, by ring⟩
  | succ n ihn =>
    obtain ⟨hfc_n, hw_n, hrho_n⟩ := ihn (by omega)
    have hpow_gt : Real.exp (-8) < (erratumR0 N) ^ n := by
      have hpow_le : (erratumR0 N) ^ (N - 1) ≤ (erratumR0 N) ^ (n + 1) := by
        rcases eq_or_lt_of_le (by omega : n + 1 ≤ N - 1) with heq | hlt
        · rw [heq]
        · exact (pow_lt_pow_right_of_lt_one₀ hr₀_pos hr₀_lt1 hlt).le
      have h4 : 4 / (N : ℝ) = 8 * (1 / (2 * (N : ℝ))) := by ring
      have hr₀_lt_sub : erratumR0 N < 1 - 4 / (N : ℝ) := by
        dsimp only [erratumDelta] at hΔ_lo; linarith
      nlinarith [mul_lt_mul_of_pos_left hr₀_lt_sub (Real.exp_pos (-8 : ℝ)), hr₀_pow, hpow_le,
        show (erratumR0 N) ^ (n + 1) = (erratumR0 N) ^ n * erratumR0 N from pow_succ _ _, hr₀_pos]
    have hfc_n_c0 : erratumC0 <
        firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ))) := by
      rw [hfc_n]; dsimp only [erratumC0]; linarith
    have hfc_n_le0 : firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ))) ≤ 0 := by
      rw [hfc_n]; linarith [pow_le_one₀ hr₀_pos.le hr₀_lt1.le (n := n)]
    have hn0 : -(n : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)
    have hsub_eq : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
    have hr₀_eq : 1 - 8 * erratumDelta N = erratumR0 N := by dsimp only [erratumDelta]; ring
    rw [hsub_eq, eulerPos_sub_one_of_nonpos hd2 erratumA ε (erratumDelta N) k hn0,
      eulerWeight_sub_one_of_nonpos hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0)
        ε (erratumDelta N) k hn0,
      eulerRho_sub_one_of_nonpos hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0)
        ε (erratumDelta N) k hn0]
    refine ⟨?_, ?_, ?_⟩
    · have heq : firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ)) -
          erratumDelta N • erratumA (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ)))) =
          firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ))) -
            erratumDelta N * firstCoord (erratumA
              (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ)))) := by
        simp only [firstCoord_apply hd2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [heq, erratumA_fst_gt hfc_n_c0, hfc_n,
        erratumAin_of_nonpos (by rw [← hfc_n]; exact hfc_n_le0),
        show (erratumR0 N) ^ n - 1 - erratumDelta N * (8 * ((erratumR0 N) ^ n - 1 + 1)) =
          (erratumR0 N) ^ n * (1 - 8 * erratumDelta N) - 1 by ring, hr₀_eq, pow_succ]
    · have hev : erratumA =ᶠ[𝓝 (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ)))]
          fun z ↦ erratumAin (firstCoord z) • eOne := by
        filter_upwards [(isOpen_lt continuous_const (continuous_firstCoord hd2)).mem_nhds
          hfc_n_c0] with z hz
        dsimp only [erratumA]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
      have hdiv : MeasureTheory.fderivDivergence erratumA
          (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ))) = 8 := by
        rw [fderivDivergence_congr_of_eventuallyEq hev,
          fderivDivergence_comp_firstCoord_smul_eOne
            ((erratumAin_contDiff (n := 1)).differentiable one_ne_zero).differentiableAt,
          deriv_erratumAin_on_nonpos hfc_n_le0]
      rw [hw_n, hdiv, show 8 * erratumDelta N * ε * (erratumR0 N) ^ n * (1 - erratumDelta N * 8) =
        8 * erratumDelta N * ε * ((erratumR0 N) ^ n * (1 - 8 * erratumDelta N)) by ring,
        hr₀_eq, pow_succ]
    · have hS0 : erratumS (eulerPos hd2 erratumA ε (erratumDelta N) k (-(n : ℤ))) = 0 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hfc_n_c0 h
      rw [hrho_n, hS0]; ring

private lemma erratum_euler_jump_tail {N : ℕ} (hN : 1000 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    (∀ k, |firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k (-(N : ℤ))) - 1| ≤
        18 / (N : ℝ) ∧
      1 / 2 < firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k (-(N : ℤ))) ∧
      (Real.exp 16 / 64) * (N : ℝ) * ε ≤ eulerRho hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0)
        ε (erratumDelta N) k (-(N : ℤ))) ∧
    (∀ k (j : ℤ), lowerTimeIndex 1 (erratumDelta N) ≤ j → j ≤ -(N : ℤ) →
      1 / 2 < firstCoord (eulerPos hd2 erratumA ε (erratumDelta N) k j) ∧
      0 ≤ eulerRho hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0) ε (erratumDelta N) k j) := by
  obtain ⟨hΔ_lo, hΔ_hi, hNΔ_ge, -, -, -, -, hr₀_pow⟩ := erratum_step_bounds hN
  have hΔ_pos : 0 < erratumDelta N := lt_trans (by positivity) hΔ_lo
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp_pos : 0 < Real.exp (-8) := Real.exp_pos _
  have hexp_le1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  let Δ := erratumDelta N
  let xE := eulerPos hd2 erratumA ε Δ
  let rE := eulerRho hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0) ε Δ
  have hjump : ∀ k, |firstCoord (xE k (-(N : ℤ))) - 1| ≤ 18 / (N : ℝ) ∧
      1 / 2 < firstCoord (xE k (-(N : ℤ))) ∧
      (Real.exp 16 / 64) * (N : ℝ) * ε ≤ rE k (-(N : ℤ)) := fun k ↦ by
    obtain ⟨hfc_m, hw_m, hrho_m⟩ := erratum_euler_bwd hN hε k (N - 1) le_rfl
    have hN_cast : -(N : ℤ) = -((N - 1 : ℕ) : ℤ) - 1 := by omega
    have hm_le0 : -((N - 1 : ℕ) : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
    have hfc_m_eq : firstCoord (xE k (-((N - 1 : ℕ) : ℤ))) = erratumC0 - 4 * Real.exp (-8) / N := by
      change firstCoord (eulerPos hd2 erratumA ε Δ k (-((N - 1 : ℕ) : ℤ))) = _
      rw [hfc_m, hr₀_pow]; dsimp only [erratumC0]; ring
    have hfc_m_lt : firstCoord (xE k (-((N - 1 : ℕ) : ℤ))) < erratumC0 := by
      rw [hfc_m_eq]; linarith [show 0 < 4 * Real.exp (-8) / (N : ℝ) by positivity]
    have hpos_N : firstCoord (xE k (-(N : ℤ))) =
        1 + ((N : ℝ) * Δ - 1) * (2 - Real.exp (-8)) - 4 * Real.exp (-8) / (N : ℝ) := by
      dsimp only [xE]; rw [hN_cast, eulerPos_sub_one_of_nonpos hd2 erratumA ε Δ k hm_le0]
      have heq : firstCoord (xE k (-((N - 1 : ℕ) : ℤ)) -
            Δ • erratumA (xE k (-((N - 1 : ℕ) : ℤ)))) =
          firstCoord (xE k (-((N - 1 : ℕ) : ℤ))) -
            Δ * firstCoord (erratumA (xE k (-((N - 1 : ℕ) : ℤ)))) := by
        simp only [firstCoord_apply hd2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [heq, erratumA_fst_le hfc_m_lt.le, hfc_m_eq, show erratumC0 -
        (erratumC0 - 4 * Real.exp (-8) / (N : ℝ)) = 4 * Real.exp (-8) / (N : ℝ) by ring]
      dsimp only [erratumC0, Δ]; field_simp [hN_pos.ne', hexp_pos.ne']; ring
    have hNΔ_lt1 : (N : ℝ) * Δ < 1 := by
      have := mul_lt_mul_of_pos_left hΔ_hi hN_pos; rwa [mul_one_div_cancel hN_pos.ne'] at this
    have habs_N : |firstCoord (xE k (-(N : ℤ))) - 1| ≤ 18 / (N : ℝ) := by
      rw [hpos_N, abs_le]
      have h1 : |((N : ℝ) * Δ - 1) * (2 - Real.exp (-8))| ≤ 14 / (N : ℝ) := by
        rw [abs_mul, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        calc -((N : ℝ) * Δ - 1) * (2 - Real.exp (-8))
              = (1 - (N : ℝ) * Δ) * (2 - Real.exp (-8)) := by ring
          _ ≤ (7 / (N : ℝ)) * 2 :=
              mul_le_mul (by linarith [hNΔ_ge]) (by linarith) (by linarith) (by positivity)
          _ = 14 / (N : ℝ) := by ring
      have h4 : 4 * Real.exp (-8) / (N : ℝ) ≤ 4 / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
        show (14 : ℝ) / (N : ℝ) + 4 / (N : ℝ) = 18 / (N : ℝ) by ring]
    have hgt_half : 1 / 2 < firstCoord (xE k (-(N : ℤ))) := by
      linarith [(abs_le.mp habs_N).1,
        show (18 : ℝ) / (N : ℝ) < 1 / 2 by rw [div_lt_div_iff₀ hN_pos (by norm_num)]; linarith]
    have hrho_N : (Real.exp 16 / 64) * (N : ℝ) * ε ≤ rE k (-(N : ℤ)) := by
      dsimp only [rE]
      rw [hN_cast, eulerRho_sub_one_of_nonpos hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0)
        ε Δ k hm_le0, hrho_m, hw_m, hr₀_pow]
      have hS_val : erratumS (xE k (-((N - 1 : ℕ) : ℤ))) =
          -((N : ℝ) ^ 3 / (64 * Real.exp (-24))) := by
        dsimp only [erratumS]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd hfc_m_lt (not_lt.mpr h.le), show erratumC0 -
          firstCoord (xE k (-((N - 1 : ℕ) : ℤ))) = 4 * Real.exp (-8) / (N : ℝ) by
          rw [hfc_m_eq]; ring,
          show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div,
          mul_pow, show Real.exp (-8) ^ 3 = Real.exp (-24) by rw [← Real.exp_nat_mul]; norm_num]
        ring
      rw [hS_val, mul_zero, zero_mul, add_zero, sub_eq_add_neg]
      have hexp_mul : Real.exp (-8) = Real.exp 16 * Real.exp (-24) := by
        rw [← Real.exp_add]; norm_num
      have hterm : -(Δ * (8 * Δ * ε * (Real.exp (-8) * (1 - 4 / (N : ℝ)))) *
            -((N : ℝ) ^ 3 / (64 * Real.exp (-24)))) =
          ((N : ℝ) * Δ) ^ 2 * (1 - 4 / (N : ℝ)) * (Real.exp 16 / 8) * (N : ℝ) * ε := by
        rw [hexp_mul]; field_simp [hN_pos.ne', (Real.exp_pos (-24 : ℝ)).ne']; ring
      have hdiv_eq : (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 := by field_simp [hN_pos.ne']
      have hNΔ_half : (1 / 2 : ℝ) ≤ (N : ℝ) * Δ := by
        linarith [mul_le_mul_of_nonneg_left hΔ_lo.le hN_pos.le, hdiv_eq]
      have h4_half : (1 / 2 : ℝ) ≤ 1 - 4 / (N : ℝ) := by
        have h4_le : (4 : ℝ) / (N : ℝ) ≤ 1 / 2 := (div_le_iff₀ hN_pos).mpr (by linarith)
        linarith
      have hprod : (Real.exp 16 / 64) * (N : ℝ) * ε ≤
          ((N : ℝ) * Δ) ^ 2 * (1 - 4 / (N : ℝ)) * (Real.exp 16 / 8) * (N : ℝ) * ε := by
        have hsq : (1 / 4 : ℝ) ≤ ((N : ℝ) * Δ) ^ 2 := by nlinarith
        calc (Real.exp 16 / 64) * (N : ℝ) * ε
              = (1 / 4 : ℝ) * (1 / 2) * ((Real.exp 16 / 8) * (N : ℝ) * ε) := by ring
          _ ≤ ((N : ℝ) * Δ) ^ 2 * (1 - 4 / (N : ℝ)) * ((Real.exp 16 / 8) * (N : ℝ) * ε) := by gcongr
          _ = ((N : ℝ) * Δ) ^ 2 * (1 - 4 / (N : ℝ)) * (Real.exp 16 / 8) * (N : ℝ) * ε := by ring
      linarith [show 0 ≤ 8 * Δ * ε by positivity, hterm, hprod]
    exact ⟨habs_N, hgt_half, hrho_N⟩
  refine ⟨hjump, fun k j hj_lo hj_hi ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(N : ℤ) - (m : ℤ) := ⟨(-(N : ℤ) - j).toNat, by omega⟩
  have hm_le : m ≤ 8 := by have := (erratum_step_bounds hN).2.2.2.1; omega
  have h8n : ∀ n : ℕ, n ≤ 8 → 8 * (n : ℝ) * Δ ≤ 64 / (N : ℝ) := fun n hn ↦ by
    have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast hn
    calc 8 * (n : ℝ) * Δ ≤ 8 * 8 * (1 / (N : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn8 (by norm_num)) hΔ_hi.le hΔ_pos.le (by norm_num)
      _ = 64 / (N : ℝ) := by ring
  have h82 : (18 : ℝ) / (N : ℝ) + 64 / (N : ℝ) < 1 / 2 := by
    rw [show (18 : ℝ) / (N : ℝ) + 64 / (N : ℝ) = 82 / (N : ℝ) by ring,
      div_lt_div_iff₀ hN_pos (by norm_num)]
    linarith
  have hstep : ∀ n : ℕ, n ≤ 8 → 1 - 18 / (N : ℝ) - 8 * (n : ℝ) * Δ ≤
      firstCoord (xE k (-(N : ℤ) - (n : ℤ))) ∧ 0 ≤ rE k (-(N : ℤ) - (n : ℤ)) := fun n hn ↦ by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul]
      obtain ⟨habs, _, hrhoN⟩ := hjump k
      exact ⟨by linarith [(abs_le.mp habs).1], le_trans (by positivity) hrhoN⟩
    | succ p ihp =>
      obtain ⟨hfc_p, hrho_p⟩ := ihp (by omega)
      have h_half_p : (1 / 2 : ℝ) < firstCoord (xE k (-(N : ℤ) - (p : ℤ))) := by
        linarith [h8n p (by omega)]
      have h_c0_p : erratumC0 < firstCoord (xE k (-(N : ℤ) - (p : ℤ))) :=
        lt_trans erratumC0_lt_neg_half (by linarith : -(1 / 2 : ℝ) < _)
      have hp_le0 : -(N : ℤ) - (p : ℤ) ≤ 0 := by omega
      dsimp only [xE, rE] at *
      rw [show -(N : ℤ) - ((p + 1 : ℕ) : ℤ) = (-(N : ℤ) - (p : ℤ)) - 1 by omega,
        eulerPos_sub_one_of_nonpos hd2 erratumA ε Δ k hp_le0,
        eulerRho_sub_one_of_nonpos hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0) ε Δ k hp_le0]
      refine ⟨?_, ?_⟩
      · have heq : firstCoord (eulerPos hd2 erratumA ε Δ k (-(N : ℤ) - (p : ℤ)) -
            Δ • erratumA (eulerPos hd2 erratumA ε Δ k (-(N : ℤ) - (p : ℤ)))) =
          firstCoord (eulerPos hd2 erratumA ε Δ k (-(N : ℤ) - (p : ℤ))) -
            Δ * firstCoord (erratumA (eulerPos hd2 erratumA ε Δ k (-(N : ℤ) - (p : ℤ)))) := by
          simp only [firstCoord_apply hd2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [heq, erratumA_fst_gt h_c0_p, erratumAin_of_half_le h_half_p.le]; push_cast; linarith
      · have hS0 : erratumS (eulerPos hd2 erratumA ε Δ k (-(N : ℤ) - (p : ℤ))) = 0 :=
          ite_eq_left_iff.mpr fun h ↦ absurd h_c0_p h
        rw [hS0]; linarith
  obtain ⟨hfc_m, hrho_m⟩ := hstep m hm_le
  exact ⟨by linarith [h8n m hm_le], hrho_m⟩

private lemma erratum_hasRegData (hU : IsOpen erratumU)
    (ha : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) erratumA erratumU) :
    HasRegData erratumU erratumA (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) erratumS := by
  let a_smooth : CoordinateSpace 2 → CoordinateSpace 2 := fun y ↦ erratumAin (firstCoord y) • eOne
  let L₀ : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
  have hL₀ : (firstCoord (d := 2)) = L₀ := funext (firstCoord_apply hd2)
  have hL₀_norm : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le v ⟨0, by omega⟩
  have ha_eq_on_U : EqOn erratumA a_smooth erratumU := fun y hy ↦ by
    dsimp only [erratumA, a_smooth]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show erratumC0 < firstCoord y from hy) h]
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁_bd, hM₂_bd⟩ := erratumAin_deriv_bounded
  have hfa_eq : ∀ y : CoordinateSpace 2,
      fderiv ℝ a_smooth y = (deriv erratumAin (L₀ y) • L₀).smulRight eOne := fun y ↦ by
    have hdiff : DifferentiableAt ℝ erratumAin (L₀ y) :=
      ((erratumAin_contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
    have hcomp := (hdiff.hasDerivAt.comp_hasFDerivAt y L₀.hasFDerivAt).smul_const eOne
    have hfun : (fun z ↦ (erratumAin ∘ ⇑L₀) z • eOne) = a_smooth := by
      ext z; dsimp only [Function.comp_def, a_smooth]; rw [hL₀]
    rw [hfun] at hcomp; exact hcomp.fderiv
  have ha1 : ContDiffOn ℝ 1 erratumA erratumU :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (2 : ℕ∞) + 1))
  have ha_mem : MemLp erratumA ⊤ (volume.restrict erratumU) := by
    refine memLp_top_of_bound (ha1.continuousOn.aestronglyMeasurable hU.measurableSet) 12 ?_
    rw [ae_restrict_iff' hU.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [ha_eq_on_U hy]; dsimp only [a_smooth]
    rw [norm_smul, eOne_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(erratumAin_bounds hy).1, Real.exp_pos (-8 : ℝ)])]
    exact (erratumAin_bounds hy).2
  have hda_mem : MemLp (fderiv ℝ erratumA) ⊤ (volume.restrict erratumU) := by
    refine memLp_top_of_bound ((ha1.continuousOn_fderiv_of_isOpen hU le_rfl).aestronglyMeasurable
      hU.measurableSet) M₁ ?_
    rw [ae_restrict_iff' hU.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hev : erratumA =ᶠ[𝓝 y] a_smooth :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦ ha_eq_on_U hz
    rw [hev.fderiv_eq, hfa_eq y]
    refine (norm_smulRight_le_local _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, eOne_norm, mul_one]
    exact (mul_le_mul (hM₁_bd _) hL₀_norm (norm_nonneg _) hM₁_nn).trans_eq (mul_one _)
  have ha2 : ContDiffOn ℝ 2 erratumA erratumU :=
    ha.of_le (WithTop.coe_mono (by norm_num : (2 : ℕ∞) ≤ 2 + 1))
  have hd2a_mem : MemLp (iteratedFDeriv ℝ 2 erratumA) ⊤ (volume.restrict erratumU) := by
    refine memLp_top_of_bound
      ((ContinuousOn.continuousOn_iteratedFDeriv ha2 hU le_rfl).aestronglyMeasurable
        hU.measurableSet) M₂ ?_
    rw [ae_restrict_iff' hU.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hev : fderiv ℝ erratumA =ᶠ[𝓝 y] fderiv ℝ a_smooth := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw ↦ ha_eq_on_U hw).fderiv_eq
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hev.fderiv_eq]
    have hfun : fderiv ℝ a_smooth = fun z ↦ deriv erratumAin (L₀ z) • (L₀.smulRight eOne) := by
      ext z v i; rw [hfa_eq z]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hcd1 : ContDiff ℝ 1 (deriv erratumAin) :=
      (contDiff_succ_iff_deriv.mp (erratumAin_contDiff (n := 2))).2.2
    have hsm : HasFDerivAt (fun z ↦ deriv erratumAin (L₀ z) • (L₀.smulRight eOne))
        ((deriv (deriv erratumAin) (L₀ y) • L₀).smulRight (L₀.smulRight eOne)) y :=
      ((hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp_hasFDerivAt y
        L₀.hasFDerivAt).smul_const (L₀.smulRight eOne)
    rw [hfun, hsm.fderiv]
    refine (norm_smulRight_le_local _ _).trans
      ((mul_le_mul_of_nonneg_left (norm_smulRight_le_local _ _) (norm_nonneg _)).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, eOne_norm, mul_one]
    exact (mul_le_mul (mul_le_mul (hM₂_bd _) hL₀_norm (norm_nonneg _) hM₂_nn) hL₀_norm
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hS0 : ∀ y ∈ erratumU, erratumS y = 0 := fun y hy ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (show erratumC0 < firstCoord y from hy) h
  have hevS : ∀ y ∈ erratumU, erratumS =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := fun y hy ↦
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦ hS0 z hz
  have hS_mem : MemLp erratumS ⊤ (volume.restrict erratumU) := by
    have hcdS : ContDiffOn ℝ 1 erratumS erratumU :=
      (contDiffOn_const (E := CoordinateSpace 2) (n := 1) (c := (0 : ℝ))).congr hS0
    refine memLp_top_of_bound (hcdS.continuousOn.aestronglyMeasurable hU.measurableSet) 0 ?_
    rw [ae_restrict_iff' hU.measurableSet]
    exact Filter.Eventually.of_forall fun y hy ↦ by rw [hS0 y hy, norm_zero]
  have hdS_mem : MemLp (fderiv ℝ erratumS) ⊤ (volume.restrict erratumU) := by
    have hfd_zero : EqOn (fderiv ℝ erratumS) (fun _ ↦ 0) erratumU := fun y hy ↦ by
      rw [(hevS y hy).fderiv_eq, (hasFDerivAt_const (0 : ℝ) y).fderiv]
    refine memLp_top_of_bound
      ((continuousOn_const.congr hfd_zero).aestronglyMeasurable hU.measurableSet) 0 ?_
    rw [ae_restrict_iff' hU.measurableSet]
    exact Filter.Eventually.of_forall fun y hy ↦ by rw [hfd_zero hy, norm_zero]
  exact HasRegData.of_contDiffOn hU ha2 ha_mem hda_mem hd2a_mem continuous_const
    (memLp_top_const (1 : ℝ)) contDiffOn_const (memLp_top_const (0 : ℝ))
    (by rw [show fderiv ℝ (fun _ : CoordinateSpace 2 ↦ (0 : ℝ)) = fun _ ↦ 0 from
          funext fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv]; exact memLp_top_const 0)
    ((contDiffOn_const (E := CoordinateSpace 2) (n := 1) (c := (0 : ℝ))).congr hS0) hS_mem
    hdS_mem

end ConvergenceErrataHelpers

/-- **Boundary-re-entry counterexample for literal `th_cv_scheme`** (Section 3.4,
`sample.tex:949-980`): if regularity (`C^{d+1}`, `C^d`, `HasRegData`, and
`‖∇(Φ⁻¹)‖ ∈ L^∞`) is assumed only on `V = Φ(Ω_ℓ)` without extending to a larger tube
`V' = Φ(Ω_{ℓ'})` (`ℓ < ℓ'`) or requiring Euler particles contributing near `X` to remain inside
`V`, the uniform convergence bound fails even on `d = 2`, `ℓ = 1`, `δ = 1 / 2`, `X = {(1, 0)}`,
and the cubic spline kernel `ζ = cubicSplineBase`. -/
theorem erratum_th_cv_scheme_boundary_reentry :
    let hd : 2 ≤ 2 := by norm_num
    let ℓ : ℝ := 1
    let δ : ℝ := 1 / 2
    let A : ℝ := 1
    let B : ℝ := 1
    let c₀ : ℝ := Real.exp (-8) - 1
    let e₁ : CoordinateSpace 2 := toCoord hd 1 (0 : CoordinateSpace 1)
    let U : Set (CoordinateSpace 2) := {y : CoordinateSpace 2 | c₀ < firstCoord y}
    let a_in : ℝ → ℝ := fun u ↦
      (1 - Real.smoothTransition (2 * u)) * (8 * (u + 1)) + Real.smoothTransition (2 * u) * 8
    let a : CoordinateSpace 2 → CoordinateSpace 2 := fun y ↦
      (if c₀ < firstCoord y then a_in (firstCoord y)
        else -(4 * Real.exp (-8) * (2 - Real.exp (-8))) / (c₀ - firstCoord y)) • e₁
    let g : CoordinateSpace (2 - 1) → ℝ := fun _ ↦ 1
    let a₀ : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let S : CoordinateSpace 2 → ℝ := fun y ↦
      if c₀ < firstCoord y then 0 else -(c₀ - firstCoord y) ^ (-3 : ℤ)
    let ζ : ℝ → ℝ := cubicSplineBase
    let X : Set (CoordinateSpace 2) := {toCoord hd 1 (0 : CoordinateSpace 1)}
    ∃ (hU : IsOpen U) (ha : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) a U)
      (hinc : HasIncomingBound hd a (8 * Real.exp (-8)) 16)
      (hΩ : omegaTube 2 ℓ ⊆ charDomain hd U a),
      let ha1 : ContDiffOn ℝ 1 a U :=
        ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (2 : ℕ∞) + 1))
      let V : Set (CoordinateSpace 2) := charFlow hd U a '' omegaTube 2 ℓ
      let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
      V = U ∧
      closedUpperHalfSpace 2 ⊆ U ∧
      halfSpaceStrip 2 δ ⊆ V ∧
      ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) a V ∧
      ContDiff ℝ 2 g ∧
      ContDiffOn ℝ 2 a₀ V ∧
      ContDiffOn ℝ 2 S V ∧
      HasRegData V a g a₀ S ∧
      (∃ M_inv > 0, ∀ y ∈ V, ‖fderiv ℝ Φ_eph.symm y‖ ≤ M_inv) ∧
      IsRadialKernel 2 ζ ∧
      ContDiff ℝ 2 (fun z : CoordinateSpace 2 ↦ ζ ‖z‖) ∧
      IsCompact X ∧
      X ⊆ upperHalfSpace 2 ∧
      ∃ u : CoordinateSpace 2 → ℝ,
        ContDiffOn ℝ 2 u V ∧
        (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x) ∧
        (∀ ξ : CoordinateSpace 1, u (toCoord hd 0 ξ) = g ξ) ∧
        ¬ (∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
            ∀ {h ε Δs : ℝ}, 0 < h → h ≤ δ → 0 < ε → ε ≤ B * h →
              0 < Δs → Δs ≤ A * ε → C₀ * Δs ≤ h →
              ∀ x ∈ X, |u x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| ≤
                C₁ * h ^ 2 + C₂ * (ε / h) ^ 2 + C₃ * (Δs / h)) := by
  intro hd ℓ δ A B c₀ e₁ U a_in a g a₀ S ζ X
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_firstCoord hd)
  let a_smooth : CoordinateSpace 2 → CoordinateSpace 2 := fun y ↦ erratumAin (firstCoord y) • eOne
  have ha_eq_on_U : EqOn a a_smooth U := fun y hy ↦ by
    change erratumA y = a_smooth y; dsimp only [erratumA, a_smooth]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show erratumC0 < firstCoord y from hy) h]
  have ha : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) a U :=
    ((erratumAin_contDiff.comp (contDiff_firstCoord hd)).smul contDiff_const).contDiffOn.congr
      ha_eq_on_U
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (2 : ℕ∞) + 1))
  have hinc : HasIncomingBound hd a (8 * Real.exp (-8)) 16 := by
    refine ⟨mul_pos (by norm_num) (Real.exp_pos _), fun ξ ↦ ?_⟩
    have hxU : toCoord hd 0 ξ ∈ U := by
      change erratumC0 < firstCoord (toCoord hd 0 ξ)
      rw [firstCoord_toCoord hd]; linarith [erratumC0_lt_neg_half]
    rw [ha_eq_on_U hxU]; dsimp only [a_smooth]
    rw [firstCoord_toCoord hd, erratumAin_of_nonpos le_rfl]
    refine ⟨?_, ?_⟩
    · rw [firstCoord_smul, eOne_fst, mul_one]; norm_num
    · rw [norm_smul, eOne_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨yPos, hyPos0, hyPos_deriv, hyPos_ge⟩ := global_ode_pos
  let y₁ : ℝ → ℝ := fun s ↦ if s ≤ 0 then Real.exp (8 * s) - 1 else yPos s
  have hy₁_zero : y₁ 0 = 0 := by
    dsimp only [y₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; norm_num
  have hy₁_nonpos : ∀ s ≤ 0, y₁ s = Real.exp (8 * s) - 1 := fun s hs ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hy₁_nonneg : ∀ s ≥ 0, y₁ s = yPos s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | h; · rw [hy₁_zero, hyPos0]
    · exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)
  have hy₁_deriv : ∀ s : ℝ, HasDerivAt y₁ (erratumAin (y₁ s)) s := fun s ↦ by
    have hL : ∀ r ≤ 0, HasDerivWithinAt y₁ (erratumAin (y₁ r)) (Iic 0) r := fun r hr ↦ by
      have hd_exp : HasDerivAt (fun t ↦ Real.exp (8 * t) - 1) (8 * Real.exp (8 * r)) r :=
        (((hasDerivAt_id' r).const_mul 8).exp.sub_const 1).congr_deriv (by ring)
      rw [show 8 * Real.exp (8 * r) = erratumAin (y₁ r) by
        rw [hy₁_nonpos r hr, erratumAin_of_nonpos (by
          linarith [Real.exp_le_one_iff.mpr (by linarith : 8 * r ≤ 0)])]; ring] at hd_exp
      exact hd_exp.hasDerivWithinAt.congr (fun t ht ↦ hy₁_nonpos t ht) (hy₁_nonpos r hr)
    have hR : ∀ r ≥ 0, HasDerivWithinAt y₁ (erratumAin (y₁ r)) (Ici 0) r := fun r hr ↦ by
      have hd_pos := hyPos_deriv r
      rw [erratumApos_of_nonneg (hyPos_ge r hr).2, ← hy₁_nonneg r hr] at hd_pos
      exact hd_pos.hasDerivWithinAt.congr (fun t ht ↦ hy₁_nonneg t ht) (hy₁_nonneg r hr)
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact (hL s hs.le).hasDerivAt (Iic_mem_nhds hs)
    · have hun := (hL 0 le_rfl).union (hR 0 le_rfl); rw [Iic_union_Ici] at hun
      exact hasDerivWithinAt_univ.mp hun
    · exact (hR s hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hy₁_gt_c0 : ∀ {s : ℝ}, -1 < s → erratumC0 < y₁ s := fun {s} hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hy₁_nonpos s hs0]; dsimp only [erratumC0]
      linarith [Real.exp_lt_exp.mpr (by linarith : (-8 : ℝ) < 8 * s)]
    · rw [hy₁_nonneg s hs0.le]; linarith [erratumC0_lt_neg_half, (hyPos_ge s hs0.le).2]
  have hy₁_mono : StrictMono y₁ := strictMono_of_deriv_pos fun s ↦ by
    rw [(hy₁_deriv s).deriv]
    rcases le_or_gt s (-1 : ℝ) with hs | hs
    · rw [hy₁_nonpos s (by linarith), erratumAin_of_nonpos (by
        linarith [Real.exp_le_one_iff.mpr (by linarith : 8 * s ≤ 0)])]
      have : 0 < 8 * Real.exp (8 * s) := by positivity
      linarith
    · linarith [(erratumAin_bounds (hy₁_gt_c0 hs)).1, Real.exp_pos (-8 : ℝ)]
  have hflow_all : ∀ {s : ℝ} (ξ : CoordinateSpace 1), -1 < s →
      (s, ξ) ∈ charDomain hd U a ∧ charFlow hd U a (s, ξ) = toCoord hd (y₁ s) ξ := by
    intro s ξ hs
    let t₁ : ℝ := min ((s - 1) / 2) (-1 / 2)
    let t₂ : ℝ := max 1 (s + 1)
    have ht₁_gt : -1 < t₁ := lt_min (by linarith) (by norm_num)
    let γ : ℝ → CoordinateSpace 2 := fun r ↦ toCoord hd (y₁ r) ξ
    have hγ : ∀ r ∈ Ioo t₁ t₂, γ r ∈ U ∧ HasDerivAt γ (a (γ r)) r := fun r hr ↦ by
      have hrU : γ r ∈ U := by
        change erratumC0 < firstCoord (toCoord hd (y₁ r) ξ)
        rw [firstCoord_toCoord hd]; exact hy₁_gt_c0 (ht₁_gt.trans hr.1)
      refine ⟨hrU, ?_⟩
      have hlin : γ = fun τ ↦ toCoord hd 0 ξ + (y₁ τ) • eOne := by
        ext τ; dsimp only [γ, eOne]; rw [toCoord_add_smul_one_zero hd 0 (y₁ τ) ξ, zero_add]
      have hd_lin := ((hy₁_deriv r).smul_const eOne).const_add (toCoord hd 0 ξ)
      rw [← hlin] at hd_lin
      have ha_val : a (γ r) = erratumAin (y₁ r) • eOne := by
        rw [ha_eq_on_U hrU]; dsimp only [a_smooth, γ]; rw [firstCoord_toCoord hd]
      rwa [ha_val]
    have hres := charFlow_eq_of_hasDerivAt hd hU ha1
      ⟨lt_of_le_of_lt (min_le_right _ _) (by norm_num), lt_of_lt_of_le one_pos (le_max_left _ _)⟩
      (by dsimp only [γ]; rw [hy₁_zero]) hγ
    have hs_mem : s ∈ Ioo t₁ t₂ :=
      ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    exact ⟨(mem_charInterval_iff).mp (hres.1 hs_mem), hres.2 hs_mem⟩
  have hΩ : omegaTube 2 ℓ ⊆ charDomain hd U a := fun ⟨_, ξ⟩ hs ↦
    (hflow_all ξ (by rw [mem_omegaTube_iff] at hs; exact hs)).1
  refine ⟨hU, ha, hinc, hΩ, ?_⟩
  intro ha1_let V Φ_eph
  have hV_eq_U : V = U := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩; exact charFlow_mem hU ha1 (hΩ hp)
    · intro y hy
      have hy_c0 : erratumC0 < firstCoord y := hy
      dsimp only [erratumC0] at hy_c0
      have hexp8 : 0 < Real.exp (-8) := Real.exp_pos _
      rcases le_or_gt (firstCoord y) 0 with hy0 | hy0
      · let s : ℝ := Real.log (firstCoord y + 1) / 8
        have hs_gt : -1 < s := by
          have hlog := Real.log_lt_log hexp8 (by linarith : Real.exp (-8) < firstCoord y + 1)
          rw [Real.log_exp] at hlog; dsimp only [s]; linarith
        refine ⟨(s, tailCoord y), by rw [mem_omegaTube_iff]; exact hs_gt, ?_⟩
        rw [(hflow_all (tailCoord y) hs_gt).2, hy₁_nonpos s (div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos (by linarith) (by linarith)) (by norm_num)),
          show Real.exp (8 * s) - 1 = firstCoord y by
            dsimp only [s]; rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log (by linarith)]; ring,
          toCoord_firstCoord_tailCoord]
      · have hiv : firstCoord y ∈ y₁ '' Icc 0 (firstCoord y / 6) := intermediate_value_Icc
          (by linarith : 0 ≤ firstCoord y / 6)
          (fun r _ ↦ (hy₁_deriv r).continuousAt.continuousWithinAt)
          ⟨by rw [hy₁_zero]; exact hy0.le, by
            rw [hy₁_nonneg _ (by linarith)]
            linarith [(hyPos_ge (firstCoord y / 6) (by linarith)).1]⟩
        obtain ⟨s, hs_mem, hs_eq⟩ := hiv
        refine ⟨(s, tailCoord y),
          by rw [mem_omegaTube_iff]; dsimp only [ℓ]; linarith [hs_mem.1], ?_⟩
        rw [(hflow_all (tailCoord y) (by linarith [hs_mem.1])).2, hs_eq,
          toCoord_firstCoord_tailCoord]
  have hclosed_U : closedUpperHalfSpace 2 ⊆ U := fun y hy ↦ by
    rw [mem_closedUpperHalfSpace_iff] at hy
    change erratumC0 < firstCoord y; linarith [erratumC0_lt_neg_half]
  have hstrip_V : halfSpaceStrip 2 δ ⊆ V := fun y hy ↦ by
    rw [hV_eq_U]; rw [mem_halfSpaceStrip_iff] at hy
    change erratumC0 < firstCoord y
    linarith [erratumC0_lt_neg_half, show -(1 / 2 : ℝ) < firstCoord y from hy]
  have ha_V : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) a V := by rw [hV_eq_U]; exact ha
  have hS_V : ContDiffOn ℝ 2 S V := contDiffOn_const.congr fun y hy ↦ by
    rw [hV_eq_U] at hy; change erratumS y = 0; dsimp only [erratumS]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (show erratumC0 < firstCoord y from hy) h
  have hreg : HasRegData V a g a₀ S := by rw [hV_eq_U]; exact erratum_hasRegData hU ha
  have hinv : ∃ M_inv > 0, ∀ y ∈ V, ‖fderiv ℝ Φ_eph.symm y‖ ≤ M_inv := by
    let M_inv : ℝ := max (1 / (8 * Real.exp (-8))) 1
    refine ⟨M_inv, lt_of_lt_of_le one_pos (le_max_right _ _), fun y hy ↦ ?_⟩
    let p := Φ_eph.symm y
    have hp_tube : p ∈ omegaTube 2 ℓ := Φ_eph.map_target hy
    have hp_s : -1 < p.1 := by rw [mem_omegaTube_iff] at hp_tube; exact hp_tube
    have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
    have hev_phi : (fun q ↦ toCoord hd 0 q.2 + (y₁ q.1) • eOne) =ᶠ[𝓝 p] Φ_eph := by
      filter_upwards [(isOpen_omegaTube ℓ).mem_nhds hp_tube] with q hq
      rw [charPartialHomeomorph_apply,
        (hflow_all q.2 (by rw [mem_omegaTube_iff] at hq; exact hq)).2]
      dsimp only [eOne]; rw [toCoord_add_smul_one_zero hd 0 (y₁ q.1) q.2, zero_add]
    have hain_lo : 8 * Real.exp (-8) ≤ erratumAin (y₁ p.1) := (erratumAin_bounds (hy₁_gt_c0 hp_s)).1
    have h_ain_ne : erratumAin (y₁ p.1) ≠ 0 := by linarith [Real.exp_pos (-8 : ℝ)]
    let L_eq : (ℝ × CoordinateSpace 1) ≃L[ℝ] CoordinateSpace 2 :=
      { toFun := fun v ↦ toCoord hd (erratumAin (y₁ p.1) * v.1) v.2
        invFun := fun w ↦ (firstCoord w / erratumAin (y₁ p.1), tailCoord w)
        map_add' := fun u v ↦ by
          simp only [toCoord_def, Prod.fst_add, Prod.snd_add, mul_add, ← map_add, Prod.mk_add_mk]
        map_smul' := fun r v ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, toCoord_def,
            ← map_smul, Prod.smul_mk]; ring_nf
        left_inv := fun v ↦ Prod.ext
          (by simp only [firstCoord_toCoord hd, mul_div_cancel_left₀ _ h_ain_ne])
          (by simp only [tailCoord_toCoord hd])
        right_inv := fun w ↦ by simp only [mul_div_cancel₀ _ h_ain_ne, toCoord_firstCoord_tailCoord]
        continuous_toFun := (contDiff_toCoord hd (n := 1)).continuous.comp
          ((continuous_const.mul continuous_fst).prodMk continuous_snd)
        continuous_invFun :=
          ((continuous_firstCoord hd).div_const _).prodMk (continuous_tailCoord hd) }
    have hL_fderiv :
        HasFDerivAt Φ_eph (L_eq : (ℝ × CoordinateSpace 1) →L[ℝ] CoordinateSpace 2) p := by
      let L_snd : (ℝ × CoordinateSpace 1) →L[ℝ] CoordinateSpace 2 :=
        (coordEquiv hd).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ℝ ℝ (CoordinateSpace 1)))
      have h_sum := L_snd.hasFDerivAt.add (((hy₁_deriv p.1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ (CoordinateSpace 1)).hasFDerivAt).smul_const eOne)
      refine (h_sum.congr_of_eventuallyEq (hev_phi.symm.trans (Filter.Eventually.of_forall
        fun q ↦ by simp [L_snd, toCoord_def]))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      rw [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      have hLsnd : L_snd v = toCoord hd 0 v.2 := by simp [L_snd, toCoord_def]
      rw [show ContinuousLinearMap.fst ℝ ℝ (CoordinateSpace 1) v = v.1 from rfl, hLsnd]
      dsimp only [eOne]; rw [toCoord_add_smul_one_zero hd 0 _ v.2, zero_add]; rfl
    have hsymm_cd : ContDiffOn ℝ 1 Φ_eph.symm V := contDiffOn_charPartialHomeomorph_symm hU
      (by simpa using ha1 : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U) hinc (isOpen_omegaTube ℓ) hΩ
    have hcomp : HasFDerivAt id
        ((L_eq : (ℝ × CoordinateSpace 1) →L[ℝ] CoordinateSpace 2).comp
          (fderiv ℝ Φ_eph.symm y)) y :=
      (hL_fderiv.comp y ((hsymm_cd.differentiableOn one_ne_zero).differentiableAt
        (hV_open.mem_nhds hy)).hasFDerivAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hy) fun z hz ↦
          (Φ_eph.right_inv (show z ∈ Φ_eph.target from hz)).symm)
    have hsymm_eq : fderiv ℝ Φ_eph.symm y =
        (L_eq.symm : CoordinateSpace 2 →L[ℝ] ℝ × CoordinateSpace 1) :=
      ContinuousLinearMap.ext fun w ↦ by
        simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
          Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]
          using congrArg (fun f : CoordinateSpace 2 →L[ℝ] CoordinateSpace 2 ↦ L_eq.symm (f w))
            (hcomp.unique (hasFDerivAt_id (𝕜 := ℝ) y))
    rw [hsymm_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ max_le ?_ ?_
    · change ‖firstCoord w / erratumAin (y₁ p.1)‖ ≤ M_inv * ‖w‖
      rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (show 0 < erratumAin (y₁ p.1) by linarith [Real.exp_pos (-8 : ℝ)])]
      have hfc_bd : |firstCoord w| ≤ ‖w‖ := by
        rw [firstCoord_apply hd, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le w ⟨0, by omega⟩
      calc |firstCoord w| / erratumAin (y₁ p.1) ≤ ‖w‖ / (8 * Real.exp (-8)) :=
            div_le_div₀ (norm_nonneg w) hfc_bd (by positivity) hain_lo
        _ = (1 / (8 * Real.exp (-8))) * ‖w‖ := by ring
        _ ≤ M_inv * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)
    · change ‖tailCoord w‖ ≤ M_inv * ‖w‖
      have htail_bd : ‖tailCoord w‖ ≤ ‖w‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs, tailCoord_apply hd]
        have h1 : ‖w (1 : Fin 2)‖ ≤ ‖w‖ := PiLp.norm_apply_le w 1
        rwa [Real.norm_eq_abs] at h1
      exact htail_bd.trans (le_mul_of_one_le_left (norm_nonneg w) (le_max_right _ _))
  obtain ⟨_, hu_cd, hu_pde, hu_bc, _⟩ := prop_caract_domain hU (m := 2) (by norm_num) ha hinc
    (contDiff_const (c := (1 : ℝ))) (by rw [← hV_eq_U]; exact hS_V.mono (by rw [hV_eq_U]))
    (contDiffOn_const (c := (0 : ℝ))) (by norm_num) hΩ
  let u : CoordinateSpace 2 → ℝ :=
    fun x ↦ charSolRep hd U a g S a₀ (Φ_eph.symm x).1 (Φ_eph.symm x).2
  have hu_at_xstar : u (toCoord hd 1 (0 : CoordinateSpace 1)) = 1 := by
    let xStar : CoordinateSpace 2 := toCoord hd 1 (0 : CoordinateSpace 1)
    have hxstar_V : xStar ∈ V := by
      rw [hV_eq_U]; change erratumC0 < firstCoord (toCoord hd 1 0)
      rw [firstCoord_toCoord hd]; linarith [erratumC0_lt_neg_half]
    let pStar := Φ_eph.symm xStar
    have hp_s : -1 < pStar.1 := by
      have hp_tube : pStar ∈ omegaTube 2 ℓ := Φ_eph.map_target hxstar_V
      rw [mem_omegaTube_iff] at hp_tube; exact hp_tube
    have hp_flow : charFlow hd U a pStar = xStar := by
      rw [← charPartialHomeomorph_apply hU ha1 hinc (isOpen_omegaTube ℓ) hΩ]
      exact Φ_eph.right_inv hxstar_V
    rw [(hflow_all pStar.2 hp_s).2] at hp_flow
    have hp_y1 : y₁ pStar.1 = 1 := by
      have hp1 := congrArg firstCoord hp_flow
      rwa [firstCoord_toCoord hd, firstCoord_toCoord hd] at hp1
    have hp_s_pos : 0 < pStar.1 := by
      by_contra hle; have h1 := hy₁_mono.monotone (not_lt.mp hle)
      rw [hp_y1, hy₁_zero] at h1; linarith
    have hint_S : ∫ t in (0 : ℝ)..pStar.1, S (charFlow hd U a (t, pStar.2)) *
        Real.exp (charIntFactor hd U a a₀ t pStar.2) = 0 := by
      rw [intervalIntegral.integral_of_le hp_s_pos.le]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have ht_mem : charFlow hd U a (t, pStar.2) ∈ U := charFlow_mem hU ha1
        (hΩ (by rw [mem_omegaTube_iff]; dsimp only [ℓ]; linarith [ht.1]))
      have hS0 : S (charFlow hd U a (t, pStar.2)) = 0 := by
        change erratumS _ = 0; dsimp only [erratumS]
        exact ite_eq_left_iff.mpr fun h ↦
          absurd (show erratumC0 < firstCoord (charFlow hd U a (t, pStar.2)) from ht_mem) h
      simp [hS0]
    have hint_I : charIntFactor hd U a a₀ pStar.1 pStar.2 = 0 := by
      rw [charIntFactor_def]
      have heq_on : EqOn (fun τ ↦ MeasureTheory.fderivDivergence a (charFlow hd U a (τ, pStar.2)) +
          a₀ (charFlow hd U a (τ, pStar.2))) (fun τ ↦ deriv erratumAin (y₁ τ)) (Ioi (-1)) :=
        fun τ hτ ↦ by
          have hτ_mem : charFlow hd U a (τ, pStar.2) ∈ U :=
            charFlow_mem hU ha1 (hΩ (by rw [mem_omegaTube_iff]; exact hτ))
          have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hτ_mem) fun z hz ↦ ha_eq_on_U hz
          have hfc_τ : firstCoord (charFlow hd U a (τ, pStar.2)) = y₁ τ := by
            rw [(hflow_all pStar.2 hτ).2, firstCoord_toCoord hd]
          dsimp only; rw [fderivDivergence_congr_of_eventuallyEq hev]; dsimp only [a_smooth, a₀]
          rw [fderivDivergence_comp_firstCoord_smul_eOne (by
            rw [hfc_τ]; exact ((erratumAin_contDiff (n := 1)).differentiable
              one_ne_zero).differentiableAt), hfc_τ, add_zero]
      have hlog_deriv : ∀ t ∈ uIcc (0 : ℝ) pStar.1,
          HasDerivAt (fun τ ↦ Real.log (erratumAin (y₁ τ)))
            (MeasureTheory.fderivDivergence a (charFlow hd U a (t, pStar.2)) +
              a₀ (charFlow hd U a (t, pStar.2))) t := fun t ht ↦ by
        rw [uIcc_of_le hp_s_pos.le] at ht
        have ht_gt : -1 < t := by linarith [(mem_Icc.mp ht).1]
        have hain_pos : 0 < erratumAin (y₁ t) := by
          linarith [(erratumAin_bounds (hy₁_gt_c0 ht_gt)).1, Real.exp_pos (-8 : ℝ)]
        have hcomp := (((erratumAin_contDiff (n := 1)).differentiable
          one_ne_zero).differentiableAt.hasDerivAt.comp t (hy₁_deriv t)).log hain_pos.ne'
        rw [show MeasureTheory.fderivDivergence a (charFlow hd U a (t, pStar.2)) +
            a₀ (charFlow hd U a (t, pStar.2)) = deriv erratumAin (y₁ t) from heq_on ht_gt]
        exact hcomp.congr_deriv (by
          dsimp only [Function.comp_apply]; exact mul_div_cancel_right₀ _ hain_pos.ne')
      have hcd1 : ContDiff ℝ 1 (deriv erratumAin) :=
        (contDiff_succ_iff_deriv.mp (erratumAin_contDiff (n := 2))).2.2
      have hcont_int : ContinuousOn (fun t ↦
          MeasureTheory.fderivDivergence a (charFlow hd U a (t, pStar.2)) +
            a₀ (charFlow hd U a (t, pStar.2))) (uIcc 0 pStar.1) := fun t ht ↦ by
        rw [uIcc_of_le hp_s_pos.le] at ht
        refine ((hcd1.continuous.comp (continuous_iff_continuousAt.mpr fun τ ↦
          (hy₁_deriv τ).continuousAt)).continuousAt.continuousWithinAt).congr
          (fun τ hτ ↦ heq_on (mem_Ioi.mpr (by
            rw [uIcc_of_le hp_s_pos.le] at hτ; linarith [(mem_Icc.mp hτ).1])))
          (heq_on (mem_Ioi.mpr (by linarith [(mem_Icc.mp ht).1])))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hcont_int.intervalIntegrable,
        hp_y1, hy₁_zero, erratumAin_of_half_le (by norm_num), erratumAin_of_nonpos le_rfl]
      norm_num
    change charSolRep hd U a g S a₀ pStar.1 pStar.2 = 1
    rw [charSolRep_def, hint_S, hint_I]; dsimp only [g]; norm_num
  refine ⟨hV_eq_U, hclosed_U, hstrip_V, ha_V, contDiff_const, contDiffOn_const, hS_V, hreg, hinv,
    isRadialKernel_cubicSplineBase, contDiff_cubicSplineBase_norm, isCompact_singleton, ?_,
    u, hu_cd, hu_pde, hu_bc, ?_⟩
  · rintro _ rfl; rw [mem_upperHalfSpace_iff, firstCoord_toCoord hd]; exact one_pos
  · rintro ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃, hC₃, hbound⟩
    let M_rhs : ℝ := 1 + C₁ * (1 / 2 : ℝ) ^ 2 + C₂ + C₃
    let N₀ : ℕ := max 1000 (max (Nat.ceil (2 * C₀) + 1)
      (Nat.ceil ((128 / Real.exp 16) * (7 * π / 40) * M_rhs) + 1))
    have hN₀_ge : 1000 ≤ N₀ := le_max_left _ _
    have hN₀_ge_r : (1000 : ℝ) ≤ N₀ := by exact_mod_cast hN₀_ge
    have hN₀_pos : (0 : ℝ) < N₀ := by positivity
    have hN₀_C₀ : 2 * C₀ < (N₀ : ℝ) := by
      have h1 : (Nat.ceil (2 * C₀) : ℝ) + 1 ≤ (N₀ : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith [Nat.le_ceil (2 * C₀)]
    have hN₀_big : M_rhs < ((Real.exp 16 / 64) * (N₀ : ℝ) * (1 / 2 : ℝ)) * (40 / (7 * π)) := by
      have h1 : (Nat.ceil ((128 / Real.exp 16) * (7 * π / 40) * M_rhs) : ℝ) + 1 ≤ (N₀ : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 := mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (Nat.le_ceil _) (by linarith : _ < (N₀ : ℝ)))
        (by positivity : 0 < (Real.exp 16 / 64) * (1 / 2 : ℝ) * (40 / (7 * π)))
      have heq : (Real.exp 16 / 64) * (1 / 2 : ℝ) * (40 / (7 * π)) *
          ((128 / Real.exp 16) * (7 * π / 40) * M_rhs) = M_rhs := by
        field_simp [(Real.exp_pos 16).ne', Real.pi_ne_zero]; ring
      linarith
    let Δs₀ : ℝ := erratumDelta N₀
    obtain ⟨hΔ_lo, hΔ_hi, _, _, hnℓ_le, _, _, _⟩ := erratum_step_bounds hN₀_ge
    have htail := erratum_euler_tail (1 / 2) Δs₀
    have hfwd := erratum_euler_fwd hN₀_ge (by norm_num : (0 : ℝ) < 1 / 2)
    have hbwd := erratum_euler_bwd hN₀_ge (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨hjump, htail_bwd⟩ := erratum_euler_jump_tail hN₀_ge (by norm_num : (0 : ℝ) < 1 / 2)
    have hΔ_pos : 0 < Δs₀ := lt_trans (by positivity) hΔ_lo
    have hΔ_lt1 : Δs₀ < 1 / 1000 := lt_of_lt_of_le hΔ_hi (by
      rw [div_le_div_iff₀ hN₀_pos (by norm_num)]; linarith)
    have hΔ_C₀ : C₀ * Δs₀ ≤ 1 / 2 := by
      calc C₀ * Δs₀ ≤ C₀ * (1 / (N₀ : ℝ)) := mul_le_mul_of_nonneg_left hΔ_hi.le hC₀.le
        _ = C₀ / (N₀ : ℝ) := by ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hN₀_pos (by norm_num)]; linarith
    have hbd := hbound (h := 1 / 2) (ε := 1 / 2) (Δs := Δs₀)
      (by norm_num) le_rfl (by norm_num) (by dsimp only [B]; norm_num) hΔ_pos
      (by dsimp only [A]; linarith) hΔ_C₀ (toCoord hd 1 0) rfl
    rw [hu_at_xstar] at hbd
    have hupper :
        fullyDiscrApprox hd a g S a₀ ζ ℓ (1 / 2) (1 / 2) Δs₀ (toCoord hd 1 0) ≤ M_rhs := by
      have hΔ_2 : Δs₀ / (1 / 2 : ℝ) ≤ 1 := by linarith
      have h2 : C₁ * (1 / 2 : ℝ) ^ 2 + C₂ * ((1 / 2 : ℝ) / (1 / 2 : ℝ)) ^ 2 +
          C₃ * (Δs₀ / (1 / 2 : ℝ)) ≤ C₁ * (1 / 2 : ℝ) ^ 2 + C₂ + C₃ := by
        rw [div_self (by norm_num), one_pow, mul_one]; nlinarith [hC₃]
      dsimp only [M_rhs]; linarith [(abs_le.mp hbd).1]
    let J : Finset ℤ := Finset.Icc (lowerTimeIndex 1 Δs₀) (N₀ : ℤ)
    let K : Finset (Fin 1 → ℤ) := (Finset.Icc (-1 : ℤ) 1).image (fun m _ ↦ m)
    have hsum_eq : fullyDiscrApprox hd a g S a₀ ζ ℓ (1 / 2) (1 / 2) Δs₀ (toCoord hd 1 0) =
        ∑ j ∈ J, ∑ k ∈ K, eulerRho hd a g S a₀ (1 / 2) Δs₀ k j *
          scaledKernel 2 ζ (1 / 2) (toCoord hd 1 0 - eulerPos hd a (1 / 2) Δs₀ k j) := by
      rw [fullyDiscrApprox_def]
      refine fullyDiscrApproxWith_eq_sum_of_finite isRadialKernel_cubicSplineBase (by norm_num)
        (fun j hj ↦ (Finset.mem_Icc.mp hj).1) fun j k hj_lo hmem ↦ ?_
      rw [mem_closedBall_iff_norm] at hmem
      refine ⟨Finset.mem_Icc.mpr ⟨hj_lo, ?_⟩, Finset.mem_image.mpr ?_⟩
      · rcases le_or_gt j 0 with hj0 | hj0
        · exact hj0.trans (Int.natCast_nonneg N₀)
        · lift j to ℕ using hj0.le
          have h1 : |firstCoord (eulerPos hd a (1 / 2) Δs₀ k j - toCoord hd 1 0)| ≤ 1 / 2 := by
            rw [firstCoord_apply hd, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ _).trans hmem
          have hsub : firstCoord (eulerPos hd a (1 / 2) Δs₀ k j - toCoord hd 1 0) =
              firstCoord (eulerPos hd a (1 / 2) Δs₀ k j) - 1 := by
            simp only [firstCoord_apply hd, PiLp.sub_apply]
            rw [← firstCoord_apply hd (toCoord hd 1 0), firstCoord_toCoord hd]
          have hfc_le : firstCoord (eulerPos hd a (1 / 2) Δs₀ k j) ≤ 3 / 2 := by
            rw [hsub] at h1; linarith [(abs_le.mp h1).2]
          have h2 : 8 * (j : ℝ) * (1 / (2 * (N₀ : ℝ))) ≤ 8 * (j : ℝ) * Δs₀ :=
            mul_le_mul_of_nonneg_left hΔ_lo.le (by positivity)
          have hfwd_j : 8 * (j : ℝ) * Δs₀ ≤ firstCoord (eulerPos hd a (1 / 2) Δs₀ k j) :=
            (hfwd k j).1
          have hj_N : 4 * (j : ℝ) / (N₀ : ℝ) ≤ 3 / 2 := by
            linarith [hfc_le, h2, hfwd_j,
              show 8 * (j : ℝ) * (1 / (2 * (N₀ : ℝ))) = 4 * (j : ℝ) / (N₀ : ℝ) by ring]
          have hj_le : (j : ℝ) ≤ (N₀ : ℝ) := by
            rw [div_le_iff₀ hN₀_pos] at hj_N; linarith [show 0 ≤ (j : ℝ) by positivity]
          exact_mod_cast (by exact_mod_cast hj_le : j ≤ N₀)
      · refine ⟨k 0, Finset.mem_Icc.mpr ?_, funext fun i ↦ congrArg k (Subsingleton.elim 0 i)⟩
        have h1 : |(eulerPos hd a (1 / 2) Δs₀ k j) 1 - (toCoord hd 1 (0 : CoordinateSpace 1)) 1| ≤
            1 / 2 := (PiLp.norm_apply_le _ 1).trans hmem
        have ht : (eulerPos hd2 erratumA (1 / 2) Δs₀ k j) 1 = (k 0 : ℝ) * (1 / 2) := by
          simpa [tailCoord_apply hd2, transverseNode_apply] using
            congrArg (fun ξ : CoordinateSpace 1 ↦ ξ 0) (htail k j)
        have he1 : (toCoord hd 1 (0 : CoordinateSpace 1)) 1 = 0 := eOne_one
        change |(eulerPos hd2 erratumA (1 / 2) Δs₀ k j) 1 -
          (toCoord hd 1 (0 : CoordinateSpace 1)) 1| ≤ 1 / 2 at h1
        rw [ht, he1, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
        have habs1 : |(k 0 : ℝ)| ≤ 1 := by linarith
        exact ⟨by exact_mod_cast (abs_le.mp habs1).1, by exact_mod_cast (abs_le.mp habs1).2⟩
    have hnonneg : ∀ j ∈ J, ∀ k ∈ K, 0 ≤ eulerRho hd a g S a₀ (1 / 2) Δs₀ k j *
        scaledKernel 2 ζ (1 / 2) (toCoord hd 1 0 - eulerPos hd a (1 / 2) Δs₀ k j) := by
      intro j hj k _
      refine mul_nonneg ?_ (scaledKernel_nonneg isRadialKernel_cubicSplineBase (by norm_num) _)
      change 0 ≤ eulerRho hd2 erratumA (fun _ ↦ 1) erratumS (fun _ ↦ 0) (1 / 2) Δs₀ k j
      have hj_lo : lowerTimeIndex 1 Δs₀ ≤ j := (Finset.mem_Icc.mp hj).1
      rcases le_or_gt 0 j with hj0 | hj0
      · lift j to ℕ using hj0; exact (hfwd k j).2
      · rcases le_or_gt j (-(N₀ : ℤ)) with hjN | hjN
        · exact (htail_bwd k j hj_lo hjN).2
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
          rw [(hbwd k m (by omega)).2.2]; positivity
    have hj_mem : -(N₀ : ℤ) ∈ J := Finset.mem_Icc.mpr ⟨hnℓ_le, by omega⟩
    have hk_mem : (0 : Fin 1 → ℤ) ∈ K := Finset.mem_image.mpr
      ⟨0, Finset.mem_Icc.mpr (by omega), funext fun _ ↦ rfl⟩
    have hterm_le : eulerRho hd a g S a₀ (1 / 2) Δs₀ 0 (-(N₀ : ℤ)) *
        scaledKernel 2 ζ (1 / 2) (toCoord hd 1 0 - eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))) ≤
        fullyDiscrApprox hd a g S a₀ ζ ℓ (1 / 2) (1 / 2) Δs₀ (toCoord hd 1 0) := by
      rw [hsum_eq]
      exact le_trans (Finset.single_le_sum (fun k hk ↦ hnonneg (-(N₀ : ℤ)) hj_mem k hk) hk_mem)
        (Finset.single_le_sum (fun j hj ↦ Finset.sum_nonneg fun k hk ↦ hnonneg j hj k hk) hj_mem)
    have hnorm_diff : ‖toCoord hd 1 (0 : CoordinateSpace 1) -
        eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))‖ ≤ 1 / 4 := by
      have ht0 : tailCoord (eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))) = 0 := by
        change tailCoord (eulerPos hd2 erratumA (1 / 2) Δs₀ 0 (-(N₀ : ℤ))) = 0
        rw [htail]; ext r; simp [transverseNode_apply]
      have hdiff_eq : toCoord hd 1 (0 : CoordinateSpace 1) -
          eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ)) =
          toCoord hd (1 - firstCoord (eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ)))) 0 := by
        calc toCoord hd 1 (0 : CoordinateSpace 1) - eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))
            = toCoord hd 1 (0 : CoordinateSpace 1) -
                toCoord hd (firstCoord (eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ)))) 0 := by
                rw [← ht0, toCoord_firstCoord_tailCoord]
          _ = toCoord hd (1 - firstCoord (eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ)))) 0 := by
                rw [toCoord_def, toCoord_def, toCoord_def, ← (coordEquiv hd).map_sub,
                  Prod.mk_sub_mk, sub_zero]
      rw [hdiff_eq]
      have h := norm_sub_toCoord_zero_tailCoord hd
        (toCoord hd (1 - firstCoord (eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ)))) 0)
      have h0 : toCoord hd 0 (0 : CoordinateSpace 1) = 0 := map_zero (coordEquiv hd)
      rw [tailCoord_toCoord hd, firstCoord_toCoord hd, h0, sub_zero] at h
      rw [h, abs_sub_comm]
      exact (hjump 0).1.trans (by rw [div_le_div_iff₀ hN₀_pos (by norm_num)]; linarith)
    have hk_ge : 40 / (7 * π) ≤ scaledKernel 2 ζ (1 / 2)
        (toCoord hd 1 (0 : CoordinateSpace 1) - eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))) := by
      rw [scaledKernel_apply]
      have hcub := cubicSplineBase_ge_quarter_of_le_half (by positivity)
        (by linarith : 2 * ‖toCoord hd 1 (0 : CoordinateSpace 1) -
          eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))‖ ≤ 1 / 2)
      rw [show ‖toCoord hd 1 (0 : CoordinateSpace 1) -
          eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))‖ / (1 / 2 : ℝ) =
          2 * ‖toCoord hd 1 (0 : CoordinateSpace 1) -
            eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))‖ by ring,
        show (1 / 2 : ℝ)⁻¹ ^ 2 = 4 by norm_num]
      calc (40 : ℝ) / (7 * π) = 4 * (10 / (7 * π)) := by ring
        _ ≤ 4 * cubicSplineBase _ := by gcongr
    have hprod_ge : ((Real.exp 16 / 64) * (N₀ : ℝ) * (1 / 2 : ℝ)) * (40 / (7 * π)) ≤
        eulerRho hd a g S a₀ (1 / 2) Δs₀ 0 (-(N₀ : ℤ)) * scaledKernel 2 ζ (1 / 2)
          (toCoord hd 1 0 - eulerPos hd a (1 / 2) Δs₀ 0 (-(N₀ : ℤ))) :=
      mul_le_mul (hjump 0).2.2 hk_ge (by positivity)
        (le_trans (by positivity) (hjump 0).2.2)
    linarith [hN₀_big, hprod_ge, hterm_le, hupper]

end Papers.arxiv_2511_08774

end

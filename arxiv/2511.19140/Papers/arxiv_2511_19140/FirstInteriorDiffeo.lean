module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Papers.arxiv_2511_19140.FirstCartExp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Interior Diffeomorphism and Gauss Lemma for the First Lorentzian Family

Formalization of the global real-analytic inverse of `firstCartExp ε` on `interior D`, the
resulting real-analytic Lorentzian distance candidate `firstInteriorTime ε`, and the Gauss Lemma
for the first Lorentzian problem in Yu. Sachkov, *Families of Lorentzian problems on the Heisenberg
group* (`arXiv:2511.19140`, Sections 2.3–2.9):

- **Real-analytic inverse and distance**:
  `firstInteriorParam`, `firstInteriorTime`, `firstInteriorParam_spec`,
  `firstInteriorTime_firstCartExp`, `contDiffOn_firstInteriorParam`,
  `contDiffOn_firstInteriorTime`, and `fderiv_firstInteriorTime_ne_zero`.
- **Gauss Lemma**:
  exact differential `hasFDerivAt_firstInteriorTime` (`fderiv_firstInteriorTime_apply`) of
  `firstInteriorTime` and the length-bound inequality `firstLength_le_firstInteriorTime`
  (`l(u) ≤ t₁`) along arbitrary admissible trajectories ending in `interior D`.

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Sections 2.3–2.9):
  global real-analytic inverse on `interior D` and Gauss Lemma for `d|_{interior D}`.

## Formalization Notes

- None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Real-Analytic Inverse `firstInteriorParam` and Distance `firstInteriorTime` -/

/-- Inverse parameter map `(h₂₀, h₃, t)` of `firstCartExp ε` on `interior (firstInvariantDomain ε)`
for `0 < ε` (and `(0, 0, 0)` outside). -/
def firstInteriorParam (ε : ℝ) (q : HeisVec) : HeisVec := by
  classical
  exact if h : 0 < ε ∧ q ∈ interior (firstInvariantDomain ε) then
    Classical.choose ((firstCartExp_bijOn h.1).surjOn h.2)
  else (0, 0, 0)

/-- Optimal Lorentzian arrival time `firstInteriorTime ε q = (firstInteriorParam ε q).2.2` on
`interior (firstInvariantDomain ε)`. -/
def firstInteriorTime (ε : ℝ) (q : HeisVec) : ℝ :=
  (firstInteriorParam ε q).2.2

/-- Specification of `firstInteriorParam ε q` for `0 < ε` and
`q ∈ interior (firstInvariantDomain ε)`: positive arrival time `0 < t` and
`firstCartExp ε h₂₀ h₃ t = q`. -/
theorem firstInteriorParam_spec {ε : ℝ} (hε : 0 < ε) {q : HeisVec}
    (hq : q ∈ interior (firstInvariantDomain ε)) :
    0 < (firstInteriorParam ε q).2.2 ∧
      firstCartExp ε (firstInteriorParam ε q).1 (firstInteriorParam ε q).2.1
        (firstInteriorParam ε q).2.2 = q := by
  classical
  have hspec := Classical.choose_spec ((firstCartExp_bijOn hε).surjOn hq)
  have hdef : firstInteriorParam ε q =
      Classical.choose ((firstCartExp_bijOn hε).surjOn hq) := by
    unfold firstInteriorParam
    simp [hε, hq]
  rw [hdef]
  exact ⟨hspec.1.2.2, hspec.2⟩

private lemma firstInteriorParam_firstCartExp {ε h₂₀ h₃ t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    firstInteriorParam ε (firstCartExp ε h₂₀ h₃ t) = (h₂₀, h₃, t) := by
  have hmem : (h₂₀, h₃, t) ∈ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) := ⟨trivial, trivial, ht⟩
  have hq : firstCartExp ε h₂₀ h₃ t ∈ interior (firstInvariantDomain ε) :=
    (firstCartExp_bijOn hε).mapsTo hmem
  have hspec := firstInteriorParam_spec hε hq
  have hmem' : (firstInteriorParam ε (firstCartExp ε h₂₀ h₃ t)) ∈
      Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) := ⟨trivial, trivial, hspec.1⟩
  exact (firstCartExp_bijOn hε).injOn hmem' hmem hspec.2

/-- Left-inverse identity `firstInteriorTime ε (firstCartExp ε h₂₀ h₃ t) = t` for `0 < ε` and
`0 < t`. -/
theorem firstInteriorTime_firstCartExp {ε h₂₀ h₃ t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    firstInteriorTime ε (firstCartExp ε h₂₀ h₃ t) = t := by
  unfold firstInteriorTime
  rw [firstInteriorParam_firstCartExp hε ht]

/-- Global real-analyticity (`ContDiffOn ℝ ω`) of `firstInteriorParam ε` on
`interior (firstInvariantDomain ε)` for `0 < ε`. -/
theorem contDiffOn_firstInteriorParam {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ω (firstInteriorParam ε) (interior (firstInvariantDomain ε)) := by
  intro q hq
  let F : HeisVec → HeisVec := fun p ↦ firstCartExp ε p.1 p.2.1 p.2.2
  let S : Set HeisVec := Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0
  have hS_open : IsOpen S := isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)
  let p := firstInteriorParam ε q
  obtain ⟨hp_pos, hp_eq⟩ := firstInteriorParam_spec hε hq
  have hdet_ne : (jacMatrix3 (fderiv ℝ F p)).det ≠ 0 :=
    firstCartExp_jacobian_ne_zero hε hp_pos
  have he : (continuousLinearEquivOfJacMatrix3DetNeZero (fderiv ℝ F p) hdet_ne :
      HeisVec →L[ℝ] HeisVec) = fderiv ℝ F p :=
    continuousLinearEquivOfJacMatrix3DetNeZero_coe _ hdet_ne
  obtain ⟨Θ, hΘ_eq, hp_src, hΘ_src, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph
      (contDiff_firstCartExp ε).contDiffOn hS_open ⟨trivial, trivial, hp_pos⟩ (by simp) he
  have hq_tgt : q ∈ Θ.target := by
    have hΘp : Θ p = q := by rw [hΘ_eq]; exact hp_eq
    exact hΘp ▸ Θ.map_source hp_src
  have hev_eq : firstInteriorParam ε =ᶠ[𝓝 q] Θ.symm := by
    filter_upwards [(Θ.open_target.inter isOpen_interior).mem_nhds ⟨hq_tgt, hq⟩] with y
      ⟨hy_tgt, hy_int⟩
    have hF_symm : F (Θ.symm y) = y := by
      have hΘ_y : (⇑Θ) (Θ.symm y) = y := Θ.right_inv hy_tgt
      rwa [hΘ_eq] at hΘ_y
    obtain ⟨hy_pos, hy_eq⟩ := firstInteriorParam_spec hε hy_int
    have hymem : firstInteriorParam ε y ∈ S := ⟨trivial, trivial, hy_pos⟩
    exact (firstCartExp_bijOn hε).injOn hymem (hΘ_src (Θ.map_target hy_tgt))
      (hy_eq.trans hF_symm.symm)
  exact ((hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hq_tgt)).congr_of_eventuallyEq
    hev_eq).contDiffWithinAt

/-- Global real-analyticity (`ContDiffOn ℝ ω`) of `firstInteriorTime ε` on
`interior (firstInvariantDomain ε)` for `0 < ε`. -/
theorem contDiffOn_firstInteriorTime {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ω (firstInteriorTime ε) (interior (firstInvariantDomain ε)) := by
  have h_eq : firstInteriorTime ε = fun q ↦ (firstInteriorParam ε q).2.2 := by
    funext q; unfold firstInteriorTime; rfl
  rw [h_eq]
  exact (contDiff_snd.comp contDiff_snd).comp_contDiffOn (contDiffOn_firstInteriorParam hε)

/-- Nonvanishing of the Fréchet derivative of `firstInteriorTime ε` at every point of
`interior (firstInvariantDomain ε)` for `0 < ε`. -/
theorem fderiv_firstInteriorTime_ne_zero {ε : ℝ} (hε : 0 < ε) {q : HeisVec}
    (hq : q ∈ interior (firstInvariantDomain ε)) :
    fderiv ℝ (firstInteriorTime ε) q ≠ 0 := by
  let p := firstInteriorParam ε q
  obtain ⟨hp_pos, hp_eq⟩ := firstInteriorParam_spec hε hq
  have hcurve : (fun s : ℝ ↦ firstInteriorTime ε (firstCartExp ε p.1 p.2.1 s)) =ᶠ[𝓝 p.2.2]
      (fun s : ℝ ↦ s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hp_pos] with s hs
    exact firstInteriorTime_firstCartExp hε hs
  have hT_diff : DifferentiableAt ℝ (firstInteriorTime ε) q :=
    ((contDiffOn_firstInteriorTime hε).contDiffAt (isOpen_interior.mem_nhds hq)).differentiableAt
      (by simp)
  have hc_diff : DifferentiableAt ℝ (fun s : ℝ ↦ firstCartExp ε p.1 p.2.1 s) p.2.2 := by
    have hp : DifferentiableAt ℝ (fun p' : HeisVec ↦ firstCartExp ε p'.1 p'.2.1 p'.2.2) p :=
      (contDiff_firstCartExp ε).differentiable (by simp) p
    have hγ : HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1, s)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    exact (hp.hasFDerivAt.comp_hasDerivAt _ hγ).differentiableAt
  have hT_fd : HasFDerivAt (firstInteriorTime ε) (fderiv ℝ (firstInteriorTime ε) q)
      (firstCartExp ε p.1 p.2.1 p.2.2) := hp_eq.symm ▸ hT_diff.hasFDerivAt
  have hcomp := hT_fd.comp_hasDerivAt p.2.2 hc_diff.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ firstInteriorTime ε (firstCartExp ε p.1 p.2.1 s)) 1 p.2.2 :=
    (hasDerivAt_id p.2.2).congr_of_eventuallyEq hcurve
  have heq1 := hcomp.unique h1
  intro hzero
  rw [hzero] at heq1
  simp at heq1

/-! ### 2. Gauss Lemma and Lorentzian Length Inequality on `interior D` -/

/-- Covector differential `d(firstInteriorTime ε)_q` along `q = firstCartExp ε h₂₀ h₃ t` given
by `v ↦ -(adjH₁ * v₁ + adjH₂ * v₂ + h₃ * ((q₂/2) v₁ - (q₁/2) v₂ + v₃))`. -/
def firstInteriorTimeFDeriv (ε h₂₀ h₃ t : ℝ) : HeisVec →L[ℝ] ℝ :=
  let q := firstCartExp ε h₂₀ h₃ t;
  let h₁₀ := -√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2);
  let adjH₁ := h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t);
  let adjH₂ := h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t);
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ);
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ));
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ));
  -((adjH₁ + h₃ * (q.2.1 / 2)) • π₁ + (adjH₂ - h₃ * (q.1 / 2)) • π₂ + h₃ • π₃)

/-- Pointwise evaluation of `firstInteriorTimeFDeriv`. -/
@[simp] lemma firstInteriorTimeFDeriv_apply (ε h₂₀ h₃ t : ℝ) (v : HeisVec) :
    firstInteriorTimeFDeriv ε h₂₀ h₃ t v =
      let q := firstCartExp ε h₂₀ h₃ t;
      let h₁₀ := -√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2);
      let adjH₁ := h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t);
      let adjH₂ := h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t);
      -(adjH₁ * v.1 + adjH₂ * v.2.1 +
        h₃ * ((q.2.1 / 2) * v.1 - (q.1 / 2) * v.2.1 + v.2.2)) := by
  unfold firstInteriorTimeFDeriv
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private def proj1CLM : HeisVec →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def proj2CLM : HeisVec →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def proj3CLM : HeisVec →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def cartAdjH₁ (ε : ℝ) (p : HeisVec) : ℝ :=
  -√(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2) * Real.cosh (p.2.1 * p.2.2) -
    p.1 * Real.sinh (p.2.1 * p.2.2)

private def cartAdjH₂ (ε : ℝ) (p : HeisVec) : ℝ :=
  p.1 * Real.cosh (p.2.1 * p.2.2) +
    √(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2) * Real.sinh (p.2.1 * p.2.2)

private lemma cartAdjH_sq_identity (ε : ℝ) (p : HeisVec) :
    cartAdjH₁ ε p ^ 2 - cartAdjH₂ ε p ^ 2 = 1 + ε ^ 2 * p.2.1 ^ 2 := by
  dsimp only [cartAdjH₁, cartAdjH₂]
  have hrad : √(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2) ^ 2 = 1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcs := Real.cosh_sq_sub_sinh_sq (p.2.1 * p.2.2)
  have h1 :
      (-√(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2) * Real.cosh (p.2.1 * p.2.2) -
          p.1 * Real.sinh (p.2.1 * p.2.2)) ^ 2 -
        (p.1 * Real.cosh (p.2.1 * p.2.2) +
          √(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2) * Real.sinh (p.2.1 * p.2.2)) ^ 2 =
      (√(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2) ^ 2 - p.1 ^ 2) *
        (Real.cosh (p.2.1 * p.2.2) ^ 2 - Real.sinh (p.2.1 * p.2.2) ^ 2) := by ring
  rw [h1, hrad, hcs, mul_one]
  ring

private lemma neg_cartAdjH₁_pos (ε : ℝ) (p : HeisVec) : 0 < -cartAdjH₁ ε p := by
  dsimp only [cartAdjH₁]
  set r := √(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2)
  have hp1_lt : |p.1| < r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg p.1) (by linarith [sq_nonneg (ε * p.2.1)])
  have habs_sh : |Real.sinh (p.2.1 * p.2.2)| ≤ Real.cosh (p.2.1 * p.2.2) := by
    rw [abs_le, Real.sinh_eq, Real.cosh_eq]
    have h1 := Real.exp_pos (p.2.1 * p.2.2)
    have h2 := Real.exp_pos (-(p.2.1 * p.2.2))
    constructor <;> linarith
  have hprod : |p.1 * Real.sinh (p.2.1 * p.2.2)| < r * Real.cosh (p.2.1 * p.2.2) := by
    rw [abs_mul]
    calc |p.1| * |Real.sinh (p.2.1 * p.2.2)|
        ≤ |p.1| * Real.cosh (p.2.1 * p.2.2) := mul_le_mul_of_nonneg_left habs_sh (abs_nonneg p.1)
      _ < r * Real.cosh (p.2.1 * p.2.2) := mul_lt_mul_of_pos_right hp1_lt (Real.cosh_pos _)
  linarith [(abs_lt.mp hprod).1]

private lemma contDiff_cartRad_local (ε : ℝ) :
    ContDiff ℝ ω (fun p : HeisVec ↦ √(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2)) :=
  ((contDiff_const.add (contDiff_fst.pow 2)).add
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2))).sqrt fun p ↦ by positivity

private lemma contDiff_cartTau_local :
    ContDiff ℝ ω (fun p : HeisVec ↦ p.2.1 * p.2.2) :=
  (contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)

private lemma contDiff_cartAdjH₁ (ε : ℝ) : ContDiff ℝ ω (cartAdjH₁ ε) :=
  ((contDiff_cartRad_local ε).neg.mul (Real.contDiff_cosh.comp contDiff_cartTau_local)).sub
    (contDiff_fst.mul (Real.contDiff_sinh.comp contDiff_cartTau_local))

private lemma contDiff_cartAdjH₂ (ε : ℝ) : ContDiff ℝ ω (cartAdjH₂ ε) :=
  (contDiff_fst.mul (Real.contDiff_cosh.comp contDiff_cartTau_local)).add
    ((contDiff_cartRad_local ε).mul (Real.contDiff_sinh.comp contDiff_cartTau_local))

private lemma hasDerivAt_cartAdjH (ε h₂₀ h₃ s : ℝ) :
    HasDerivAt (fun r ↦ cartAdjH₁ ε (h₂₀, h₃, r)) (-cartAdjH₂ ε (h₂₀, h₃, s) * h₃) s ∧
      HasDerivAt (fun r ↦ cartAdjH₂ ε (h₂₀, h₃, r)) (-cartAdjH₁ ε (h₂₀, h₃, s) * h₃) s := by
  have hτ : HasDerivAt (fun r ↦ h₃ * r) h₃ s := by simpa using (hasDerivAt_id s).const_mul h₃
  have hsh := (Real.hasDerivAt_sinh (h₃ * s)).comp s hτ
  have hch := (Real.hasDerivAt_cosh (h₃ * s)).comp s hτ
  set rad := √(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)
  exact ⟨((hch.const_mul (-rad)).sub (hsh.const_mul h₂₀)).congr_deriv
      (by dsimp only [cartAdjH₂]; ring),
    ((hch.const_mul h₂₀).add (hsh.const_mul rad)).congr_deriv
      (by dsimp only [cartAdjH₁]; ring)⟩

private def cartVel (ε : ℝ) (p : HeisVec) : HeisVec :=
  (-cartAdjH₁ ε p, cartAdjH₂ ε p,
    (firstCartExp ε p.1 p.2.1 p.2.2).2.1 / 2 * cartAdjH₁ ε p +
      (firstCartExp ε p.1 p.2.1 p.2.2).1 / 2 * cartAdjH₂ ε p + ε ^ 2 * p.2.1)

private lemma hasDerivAt_firstCartExp_time (ε h₂₀ h₃ s : ℝ) :
    HasDerivAt (fun r ↦ firstCartExp ε h₂₀ h₃ r) (cartVel ε (h₂₀, h₃, s)) s := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃
    have hcurve : (fun r ↦ firstCartExp ε h₂₀ 0 r) =
        fun r ↦ (r * √(1 + h₂₀ ^ 2), r * h₂₀, (0 : ℝ)) :=
      funext fun r ↦ firstCartExp_h3_zero ε h₂₀ r
    have hd1 : HasDerivAt (fun r ↦ r * √(1 + h₂₀ ^ 2)) √(1 + h₂₀ ^ 2) s := by
      simpa using (hasDerivAt_id s).mul_const √(1 + h₂₀ ^ 2)
    have hd2 : HasDerivAt (fun r ↦ r * h₂₀) h₂₀ s := by
      simpa using (hasDerivAt_id s).mul_const h₂₀
    have hd : HasDerivAt (fun r ↦ (r * √(1 + h₂₀ ^ 2), r * h₂₀, (0 : ℝ)))
        (√(1 + h₂₀ ^ 2), h₂₀, (0 : ℝ)) s :=
      hd1.prodMk (hd2.prodMk (hasDerivAt_const s (0 : ℝ)))
    rw [hcurve]
    refine hd.congr_deriv ?_
    ext <;> simp [cartVel, cartAdjH₁, cartAdjH₂, firstCartExp_h3_zero]; ring
  · have hcurve : (fun r ↦ firstCartExp ε h₂₀ h₃ r) =
        fun r ↦ firstCurvedExtremal ε (-√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)) h₂₀ h₃ r :=
      funext fun r ↦ firstCartExp_of_h3_ne_zero hh₃
    rw [hcurve]
    set rad := √(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)
    let h₁₀ := -rad
    have hτ : HasDerivAt (fun r ↦ h₃ * r) h₃ s := by simpa using (hasDerivAt_id s).const_mul h₃
    have hsh := (Real.hasDerivAt_sinh (h₃ * s)).comp s hτ
    have hch := ((Real.hasDerivAt_cosh (h₃ * s)).comp s hτ).sub_const 1
    have hrad_comm2 : √(1 + h₂₀ ^ 2 + h₃ ^ 2 * ε ^ 2) = rad := by dsimp [rad]; congr 1; ring
    have h1 : HasDerivAt (fun r ↦ (firstCurvedExtremal ε h₁₀ h₂₀ h₃ r).1)
        (-cartAdjH₁ ε (h₂₀, h₃, s)) s := by
      simp only [firstCurvedExtremal_fst]
      refine (((hsh.const_mul (-h₁₀)).add (hch.const_mul h₂₀)).div_const h₃).congr_deriv ?_
      dsimp only [cartAdjH₁, h₁₀]; field_simp [hh₃]; rw [hrad_comm2]; ring
    have h2 : HasDerivAt (fun r ↦ (firstCurvedExtremal ε h₁₀ h₂₀ h₃ r).2.1)
        (cartAdjH₂ ε (h₂₀, h₃, s)) s := by
      simp only [firstCurvedExtremal_snd_fst]
      refine (((hsh.const_mul h₂₀).sub (hch.const_mul h₁₀)).div_const h₃).congr_deriv ?_
      dsimp only [cartAdjH₂, h₁₀]; field_simp [hh₃]; rw [hrad_comm2]; ring
    have h3 : HasDerivAt (fun r ↦ (firstCurvedExtremal ε h₁₀ h₂₀ h₃ r).2.2)
        ((firstCartExp ε h₂₀ h₃ s).2.1 / 2 * cartAdjH₁ ε (h₂₀, h₃, s) +
          (firstCartExp ε h₂₀ h₃ s).1 / 2 * cartAdjH₂ ε (h₂₀, h₃, s) + ε ^ 2 * h₃) s := by
      simp only [firstCurvedExtremal_snd_snd]
      refine (((hsh.sub hτ).div_const (2 * h₃ ^ 2)).add
        ((hsh.add hτ).const_mul (ε ^ 2 / 2))).congr_deriv ?_
      rw [firstCartExp_of_h3_ne_zero hh₃, firstCurvedExtremal_fst, firstCurvedExtremal_snd_fst]
      have hcs := Real.cosh_sq_sub_sinh_sq (h₃ * s)
      have hrad : rad ^ 2 - h₂₀ ^ 2 = 1 + ε ^ 2 * h₃ ^ 2 := by
        dsimp only [rad]; rw [Real.sq_sqrt (by positivity)]; ring
      have hmid :
          ((h₂₀ * Real.sinh (h₃ * s) - h₁₀ * (Real.cosh (h₃ * s) - 1)) / h₃ / 2) *
              cartAdjH₁ ε (h₂₀, h₃, s) +
            ((-h₁₀ * Real.sinh (h₃ * s) + h₂₀ * (Real.cosh (h₃ * s) - 1)) / h₃ / 2) *
              cartAdjH₂ ε (h₂₀, h₃, s) =
          (1 + ε ^ 2 * h₃ ^ 2) * (Real.cosh (h₃ * s) - 1) / (2 * h₃) := by
        dsimp only [cartAdjH₁, cartAdjH₂, h₁₀]
        field_simp [hh₃]
        rw [hrad_comm2]
        linear_combination -(1 + ε ^ 2 * h₃ ^ 2) * hcs +
          (Real.cosh (h₃ * s) - (Real.cosh (h₃ * s) ^ 2 - Real.sinh (h₃ * s) ^ 2)) * hrad
      rw [hmid]; field_simp [hh₃]; ring
    exact h1.prodMk (h2.prodMk h3)

private lemma fderiv_firstCartExp_time_vec (ε : ℝ) (p : HeisVec) :
    fderiv ℝ (fun q : HeisVec ↦ firstCartExp ε q.1 q.2.1 q.2.2) p (0, 0, 1) = cartVel ε p := by
  let F : HeisVec → HeisVec := fun q ↦ firstCartExp ε q.1 q.2.1 q.2.2
  have hF_diff : DifferentiableAt ℝ F p := (contDiff_firstCartExp ε).differentiable (by simp) p
  have hγ : HasDerivAt (fun r : ℝ ↦ (p.1, p.2.1, r)) (0, 0, 1) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  have hline := hF_diff.hasFDerivAt.comp_hasDerivAt p.2.2 hγ
  have hd_time : HasDerivAt (F ∘ fun r : ℝ ↦ (p.1, p.2.1, r)) (cartVel ε p) p.2.2 :=
    hasDerivAt_firstCartExp_time ε p.1 p.2.1 p.2.2
  exact hline.unique hd_time

private lemma fderiv_firstCartExp_orthogonal_adjH (ε h₂₀ h₃ t : ℝ) (u : HeisVec)
    (hu3 : u.2.2 = 0) :
    let q := firstCartExp ε h₂₀ h₃ t
    let w := fderiv ℝ (fun p : HeisVec ↦ firstCartExp ε p.1 p.2.1 p.2.2) (h₂₀, h₃, t) u
    cartAdjH₁ ε (h₂₀, h₃, t) * w.1 + cartAdjH₂ ε (h₂₀, h₃, t) * w.2.1 +
      h₃ * ((q.2.1 / 2) * w.1 - (q.1 / 2) * w.2.1 + w.2.2) = 0 := by
  let F : HeisVec → HeisVec := fun p ↦ firstCartExp ε p.1 p.2.1 p.2.2
  let DF : HeisVec → (HeisVec →L[ℝ] HeisVec) := fderiv ℝ F
  have hF_cd : ContDiff ℝ ω F := contDiff_firstCartExp ε
  have hDF_diff : Differentiable ℝ DF :=
    (hF_cd.fderiv_right (m := 1) le_top).differentiable one_ne_zero
  let w : ℝ → HeisVec := fun s ↦ DF (h₂₀, h₃, s) u
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (fderiv ℝ (cartVel ε) (h₂₀, h₃, s) u) s := by
    intro s
    let p : HeisVec := (h₂₀, h₃, s)
    have hγ : HasDerivAt (fun r : ℝ ↦ (h₂₀, h₃, r)) (0, 0, 1) s :=
      (hasDerivAt_const s h₂₀).prodMk ((hasDerivAt_const s h₃).prodMk (hasDerivAt_id s))
    have hw_s : HasDerivAt w (fderiv ℝ DF p (0, 0, 1) u) s :=
      (ContinuousLinearMap.apply ℝ HeisVec u).hasFDerivAt.comp_hasDerivAt s
        ((hDF_diff p).hasFDerivAt.comp_hasDerivAt s hγ)
    have hsymm : fderiv ℝ DF p (0, 0, 1) u = fderiv ℝ DF p u (0, 0, 1) :=
      (hF_cd.contDiffAt.isSymmSndFDerivAt_of_omega).eq (0, 0, 1) u
    have hV_eq : (fun q : HeisVec ↦ DF q (0, 0, 1)) = cartVel ε :=
      funext fun q ↦ fderiv_firstCartExp_time_vec ε q
    have hV_fd : HasFDerivAt (cartVel ε)
        ((ContinuousLinearMap.apply ℝ HeisVec (0, 0, 1)).comp (fderiv ℝ DF p)) p := by
      rw [← hV_eq]
      exact (ContinuousLinearMap.apply ℝ HeisVec (0, 0, 1)).hasFDerivAt.comp p
        (hDF_diff p).hasFDerivAt
    have hV_eq_u : fderiv ℝ (cartVel ε) p u = fderiv ℝ DF p u (0, 0, 1) := by
      rw [hV_fd.fderiv]; rfl
    rwa [hsymm, ← hV_eq_u] at hw_s
  let ψ : ℝ → ℝ := fun s ↦
    cartAdjH₁ ε (h₂₀, h₃, s) * (w s).1 + cartAdjH₂ ε (h₂₀, h₃, s) * (w s).2.1 +
      h₃ * (((F (h₂₀, h₃, s)).2.1 / 2) * (w s).1 - ((F (h₂₀, h₃, s)).1 / 2) * (w s).2.1 +
        (w s).2.2)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ 0 s := by
    intro s
    let p : HeisVec := (h₂₀, h₃, s)
    have hadj1_diff : DifferentiableAt ℝ (cartAdjH₁ ε) p :=
      (contDiff_cartAdjH₁ ε).differentiable (by simp) p
    have hadj2_diff : DifferentiableAt ℝ (cartAdjH₂ ε) p :=
      (contDiff_cartAdjH₂ ε).differentiable (by simp) p
    have hF_diff_p : DifferentiableAt ℝ F p := hF_cd.differentiable (by simp) p
    set dh₁ := fderiv ℝ (cartAdjH₁ ε) p u
    set dh₂ := fderiv ℝ (cartAdjH₂ ε) p u
    have hp2_diff : HasFDerivAt (fun q : HeisVec ↦ q.2.1) proj2CLM p := proj2CLM.hasFDerivAt
    have hsq_id : (fun q : HeisVec ↦ cartAdjH₁ ε q ^ 2 - cartAdjH₂ ε q ^ 2 - ε ^ 2 * q.2.1 ^ 2) =
        fun _ ↦ (1 : ℝ) := funext fun q ↦ by linarith [cartAdjH_sq_identity ε q]
    have hsq_fd := ((hadj1_diff.hasFDerivAt.pow 2).sub (hadj2_diff.hasFDerivAt.pow 2)).sub
      ((hp2_diff.pow 2).const_mul (ε ^ 2))
    have hsq_zero : fderiv ℝ
        (fun q : HeisVec ↦ cartAdjH₁ ε q ^ 2 - cartAdjH₂ ε q ^ 2 - ε ^ 2 * q.2.1 ^ 2) p = 0 := by
      rw [hsq_id]; simp
    have hdh_id : -cartAdjH₁ ε p * dh₁ + cartAdjH₂ ε p * dh₂ + ε ^ 2 * h₃ * u.2.1 = 0 := by
      have hev := congrArg (fun L : HeisVec →L[ℝ] ℝ ↦ L u) (hsq_fd.fderiv.symm.trans hsq_zero)
      simp only [FunLike.coe_sub, Pi.sub_apply, smul_apply, smul_eq_mul, zero_apply, nsmul_eq_mul,
        Nat.cast_ofNat, Nat.reduceSub, pow_one] at hev
      have hp2u : proj2CLM u = u.2.1 := rfl
      rw [hp2u] at hev
      linarith
    have hF1 : HasFDerivAt (fun q ↦ (F q).1) (proj1CLM.comp (DF p)) p :=
      proj1CLM.hasFDerivAt.comp p hF_diff_p.hasFDerivAt
    have hF2 : HasFDerivAt (fun q ↦ (F q).2.1) (proj2CLM.comp (DF p)) p :=
      proj2CLM.hasFDerivAt.comp p hF_diff_p.hasFDerivAt
    have hV_pre := hadj1_diff.hasFDerivAt.neg.prodMk
      (hadj2_diff.hasFDerivAt.prodMk
        ((((hF2.const_mul (1 / 2 : ℝ)).mul hadj1_diff.hasFDerivAt).add
          ((hF1.const_mul (1 / 2 : ℝ)).mul hadj2_diff.hasFDerivAt)).add
          (hp2_diff.const_mul (ε ^ 2))))
    have hV_eq : cartVel ε = fun x ↦ ((-cartAdjH₁ ε) x, cartAdjH₂ ε x,
        (((fun y : HeisVec ↦ (1 / 2 : ℝ) * (F y).2.1) * cartAdjH₁ ε +
          (fun y : HeisVec ↦ (1 / 2 : ℝ) * (F y).1) * cartAdjH₂ ε) +
          fun y : HeisVec ↦ ε ^ 2 * y.2.1) x) := by
      funext q; ext <;> simp [cartVel]; ring
    have hVu : fderiv ℝ (cartVel ε) p u =
        (-dh₁, dh₂,
          ((F p).2.1 / 2) * dh₁ + (cartAdjH₁ ε p / 2) * (w s).2.1 +
            ((F p).1 / 2) * dh₂ + (cartAdjH₂ ε p / 2) * (w s).1 + ε ^ 2 * u.2.1) := by
      rw [hV_eq, hV_pre.fderiv]
      ext <;> simp [w, DF, dh₁, dh₂, proj1CLM, proj2CLM]; ring
    have hw_s := hw_deriv s
    rw [hVu] at hw_s
    obtain ⟨hda1, hda2⟩ := hasDerivAt_cartAdjH ε h₂₀ h₃ s
    have hdF := hasDerivAt_firstCartExp_time ε h₂₀ h₃ s
    have hFx : HasDerivAt (fun r ↦ (F (h₂₀, h₃, r)).1) (cartVel ε p).1 s := hdF.fst
    have hFy : HasDerivAt (fun r ↦ (F (h₂₀, h₃, r)).2.1) (cartVel ε p).2.1 s := hdF.snd.fst
    have hw1 : HasDerivAt (fun r ↦ (w r).1) (-dh₁) s := hw_s.fst
    have hw2 : HasDerivAt (fun r ↦ (w r).2.1) dh₂ s := hw_s.snd.fst
    have hw3 : HasDerivAt (fun r ↦ (w r).2.2) _ s := hw_s.snd.snd
    have hd_all := ((hda1.mul hw1).add (hda2.mul hw2)).add
      ((((hFy.div_const 2).mul hw1).sub ((hFx.div_const 2).mul hw2)).add hw3 |>.const_mul h₃)
    refine hd_all.congr_deriv ?_
    dsimp only [cartVel]
    linear_combination hdh_id
  have hψ_const : ψ t = ψ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
      (fun s ↦ (hψ_deriv s).deriv) t 0
  have hw0 : w 0 = 0 := by
    have hF_diff0 : DifferentiableAt ℝ F (h₂₀, h₃, 0) := hF_cd.differentiable (by simp) _
    have hγ : HasDerivAt (fun r : ℝ ↦ (h₂₀ + r * u.1, h₃ + r * u.2.1, (0 : ℝ))) u 0 := by
      have hid : HasDerivAt (fun r : ℝ ↦ r) 1 0 := hasDerivAt_id (0 : ℝ)
      have hd1 : HasDerivAt (fun r : ℝ ↦ h₂₀ + r * u.1) u.1 0 := by
        simpa using (hid.mul_const u.1).const_add h₂₀
      have hd2 : HasDerivAt (fun r : ℝ ↦ h₃ + r * u.2.1) u.2.1 0 := by
        simpa using (hid.mul_const u.2.1).const_add h₃
      have h_eq_u : u = (u.1, u.2.1, (0 : ℝ)) := by ext <;> simp [hu3]
      rw [h_eq_u]
      exact hd1.prodMk (hd2.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hcomp : HasDerivAt (fun r : ℝ ↦ F (h₂₀ + r * u.1, h₃ + r * u.2.1, (0 : ℝ))) (w 0) 0 := by
      have h0 : HasFDerivAt F (DF (h₂₀, h₃, 0)) (h₂₀ + 0 * u.1, h₃ + 0 * u.2.1, (0 : ℝ)) := by
        simpa only [zero_mul, add_zero] using hF_diff0.hasFDerivAt
      exact h0.comp_hasDerivAt 0 hγ
    have hconst : (fun r : ℝ ↦ F (h₂₀ + r * u.1, h₃ + r * u.2.1, (0 : ℝ))) = fun _ ↦ heisOne :=
      funext fun r ↦ firstCartExp_zero ε _ _
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 heisOne)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hw0]
  rwa [hψ0] at hψ_const

/-- **Gauss Lemma (differential of `firstInteriorTime`)**: at every point
`q = firstCartExp ε h₂₀ h₃ t` (`0 < ε`, `0 < t`) in `interior D`, the Fréchet derivative of
`firstInteriorTime ε` is `firstInteriorTimeFDeriv ε h₂₀ h₃ t`. -/
theorem hasFDerivAt_firstInteriorTime {ε h₂₀ h₃ t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasFDerivAt (firstInteriorTime ε) (firstInteriorTimeFDeriv ε h₂₀ h₃ t)
      (firstCartExp ε h₂₀ h₃ t) := by
  let F : HeisVec → HeisVec := fun p ↦ firstCartExp ε p.1 p.2.1 p.2.2
  let q := F (h₂₀, h₃, t)
  have hq : q ∈ interior (firstInvariantDomain ε) :=
    (firstCartExp_bijOn hε).mapsTo ⟨trivial, trivial, ht⟩
  have hT_diff : DifferentiableAt ℝ (firstInteriorTime ε) q :=
    ((contDiffOn_firstInteriorTime hε).contDiffAt (isOpen_interior.mem_nhds hq)).differentiableAt
      (by simp)
  have hF_diff : DifferentiableAt ℝ F (h₂₀, h₃, t) :=
    (contDiff_firstCartExp ε).differentiable (by simp) (h₂₀, h₃, t)
  let L := fderiv ℝ F (h₂₀, h₃, t)
  let Λ := firstInteriorTimeFDeriv ε h₂₀ h₃ t
  have hcomp_eq : (firstInteriorTime ε) ∘ F =ᶠ[𝓝 (h₂₀, h₃, t)] fun p : HeisVec ↦ p.2.2 := by
    filter_upwards [(isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)).mem_nhds
      ⟨trivial, trivial, ht⟩] with p hp
    exact firstInteriorTime_firstCartExp hε hp.2.2
  have hcomp_fd : HasFDerivAt ((firstInteriorTime ε) ∘ F)
      ((fderiv ℝ (firstInteriorTime ε) q).comp L) (h₂₀, h₃, t) :=
    hT_diff.hasFDerivAt.comp (h₂₀, h₃, t) hF_diff.hasFDerivAt
  have hchain : (fderiv ℝ (firstInteriorTime ε) q).comp L = proj3CLM :=
    (hcomp_fd.congr_of_eventuallyEq hcomp_eq.symm).unique proj3CLM.hasFDerivAt
  have h_eq1 : cartAdjH₁ ε (h₂₀, h₃, t) =
      -√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2) * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t) := rfl
  have h_eq2 : cartAdjH₂ ε (h₂₀, h₃, t) =
      h₂₀ * Real.cosh (h₃ * t) - (-√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)) * Real.sinh (h₃ * t) := by
    dsimp only [cartAdjH₂]; ring
  have he_orth : ∀ u : HeisVec, u.2.2 = 0 →
      (fderiv ℝ (firstInteriorTime ε) q).comp L u = Λ.comp L u := fun u hu3 ↦ by
    rw [hchain]
    have horth := fderiv_firstCartExp_orthogonal_adjH ε h₂₀ h₃ t u hu3
    dsimp only at horth
    simp only [ContinuousLinearMap.comp_apply, Λ, firstInteriorTimeFDeriv_apply, L, F]
    change u.2.2 = _
    rw [hu3, ← h_eq1, ← h_eq2, horth, neg_zero]
  have he3 : (fderiv ℝ (firstInteriorTime ε) q).comp L (0, 0, 1) = Λ.comp L (0, 0, 1) := by
    rw [hchain]
    simp only [ContinuousLinearMap.comp_apply, Λ, firstInteriorTimeFDeriv_apply]
    rw [show L (0, 0, 1) = cartVel ε (h₂₀, h₃, t) from fderiv_firstCartExp_time_vec ε (h₂₀, h₃, t)]
    dsimp only [cartVel]
    have hsq := cartAdjH_sq_identity ε (h₂₀, h₃, t)
    rw [← h_eq1, ← h_eq2]
    change (1 : ℝ) = -(cartAdjH₁ ε (h₂₀, h₃, t) * (-cartAdjH₁ ε (h₂₀, h₃, t)) +
      cartAdjH₂ ε (h₂₀, h₃, t) * cartAdjH₂ ε (h₂₀, h₃, t) +
      h₃ * (((F (h₂₀, h₃, t)).2.1 / 2) * (-cartAdjH₁ ε (h₂₀, h₃, t)) -
        ((F (h₂₀, h₃, t)).1 / 2) * cartAdjH₂ ε (h₂₀, h₃, t) +
        ((F (h₂₀, h₃, t)).2.1 / 2 * cartAdjH₁ ε (h₂₀, h₃, t) +
          (F (h₂₀, h₃, t)).1 / 2 * cartAdjH₂ ε (h₂₀, h₃, t) + ε ^ 2 * h₃)))
    linarith
  have hcomp_all : (fderiv ℝ (firstInteriorTime ε) q).comp L = Λ.comp L := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) := by ext <;> simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, he_orth (1, 0, 0) rfl, he_orth (0, 1, 0) rfl, he3]
  let e := continuousLinearEquivOfJacMatrix3DetNeZero L (firstCartExp_jacobian_ne_zero hε ht)
  have hfd_eq : fderiv ℝ (firstInteriorTime ε) q = Λ := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : L (e.symm w) = w := by
      have hc :=
        continuousLinearEquivOfJacMatrix3DetNeZero_coe L (firstCartExp_jacobian_ne_zero hε ht)
      rw [← hc]
      exact e.apply_symm_apply w
    simpa only [ContinuousLinearMap.comp_apply, hw] using
      congrArg (fun M : HeisVec →L[ℝ] ℝ ↦ M (e.symm w)) hcomp_all
  change HasFDerivAt (firstInteriorTime ε) Λ q
  rw [← hfd_eq]
  exact hT_diff.hasFDerivAt

/-- Pointwise evaluation of `fderiv ℝ (firstInteriorTime ε)` at `q = firstCartExp ε h₂₀ h₃ t`
(`0 < ε`, `0 < t`). -/
theorem fderiv_firstInteriorTime_apply {ε h₂₀ h₃ t : ℝ} (hε : 0 < ε) (ht : 0 < t) (v : HeisVec) :
    let q := firstCartExp ε h₂₀ h₃ t
    let h₁₀ := -√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)
    let adjH₁ := h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t)
    let adjH₂ := h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t)
    fderiv ℝ (firstInteriorTime ε) q v =
      -(adjH₁ * v.1 + adjH₂ * v.2.1 +
        h₃ * ((q.2.1 / 2) * v.1 - (q.1 / 2) * v.2.1 + v.2.2)) := by
  dsimp only
  rw [(hasFDerivAt_firstInteriorTime hε ht).fderiv, firstInteriorTimeFDeriv_apply]

/-- Translating any point `q ∈ firstInvariantDomain ε` forward by `(δ, 0, 0)` (`0 < δ`) places
`heisMul (δ, 0, 0) q` strictly inside `interior (firstInvariantDomain ε)`. -/
theorem heisMul_delta_mem_interior {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {q : HeisVec}
    (hq : q ∈ firstInvariantDomain ε) :
    heisMul (δ, 0, 0) q ∈ interior (firstInvariantDomain ε) := by
  rw [mem_firstInvariantDomain_iff] at hq
  rw [interior_firstInvariantDomain_eq hε, mem_ofPred_eq]
  simp only [heisMul_fst, heisMul_snd_fst, heisMul_snd_snd, mul_zero, sub_zero, zero_add]
  refine ⟨by linarith [hq.1], ?_⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ firstBoundaryProfile ε x q.2.1) (Icc q.1 (q.1 + δ)) :=
    (continuousOn_firstBoundaryProfile_heisVec ε).comp
      (f := fun x : ℝ ↦ (x, q.2.1, (0 : ℝ))) (by fun_prop) fun x hx ↦ by
        dsimp only [mem_ofPred_eq]; exact hq.1.trans hx.1
  have hderiv : ∀ x ∈ Ioo q.1 (q.1 + δ),
      HasDerivAt (fun x : ℝ ↦ firstBoundaryProfile ε x q.2.1)
        (firstBoundarySlope ε x q.2.1 * x / 2) x := fun x hx ↦ by
    simpa only [firstBoundarySlope_def] using
      hasDerivAt_firstBoundaryProfile_fst hε (hq.1.trans_lt hx.1)
  obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ ↦ firstBoundaryProfile ε x q.2.1)
    (fun x : ℝ ↦ firstBoundarySlope ε x q.2.1 * x / 2) (by linarith) hcont hderiv
  have hxy_c : |q.2.1| < c := hq.1.trans_lt hc.1
  have hsl_gt : 1 < firstBoundarySlope ε c q.2.1 := one_lt_firstBoundarySlope hε hxy_c
  have hc_pos : 0 < c := (abs_nonneg q.2.1).trans_lt hxy_c
  have hslope_bound : |q.2.1| / 2 < firstBoundarySlope ε c q.2.1 * c / 2 := by
    have : |q.2.1| < firstBoundarySlope ε c q.2.1 * c := by nlinarith
    linarith
  have hden : q.1 + δ - q.1 = δ := by ring
  rw [hden, eq_div_iff hδ.ne'] at hc_slope
  have hprof_inc : firstBoundaryProfile ε q.1 q.2.1 + δ * |q.2.1| / 2 <
      firstBoundaryProfile ε (δ + q.1) q.2.1 := by
    have hmul : δ * (|q.2.1| / 2) < δ * (firstBoundarySlope ε c q.2.1 * c / 2) :=
      mul_lt_mul_of_pos_left hslope_bound hδ
    rw [add_comm δ q.1]
    linarith
  have htri : |q.2.2 + δ * q.2.1 / 2| ≤ |q.2.2| + δ * |q.2.1| / 2 := by
    calc |q.2.2 + δ * q.2.1 / 2| ≤ |q.2.2| + |δ * q.2.1 / 2| := abs_add_le _ _
      _ = |q.2.2| + δ * |q.2.1| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [hq.2]

private lemma cauchy_schwarz_3d_le (A B C D E : ℝ) :
    A * C + B * D + E ≤ √(A ^ 2 + B ^ 2 + 1) * √(C ^ 2 + D ^ 2 + E ^ 2) := by
  rcases le_total (A * C + B * D + E) 0 with hneg | hpos
  · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hdiff : (A ^ 2 + B ^ 2 + 1) * (C ^ 2 + D ^ 2 + E ^ 2) - (A * C + B * D + E) ^ 2 =
        (A * D - B * C) ^ 2 + (A * E - C) ^ 2 + (B * E - D) ^ 2 := by ring
    nlinarith [sq_nonneg (A * D - B * C), sq_nonneg (A * E - C), sq_nonneg (B * E - D)]

private lemma firstLength_le_shifted_interiorTime {ε T δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : q 0 = heisOne) :
    firstLength T u ≤ firstInteriorTime ε (heisMul (δ, 0, 0) (q T)) - δ := by
  have hT := hadm.nonneg_time
  let qδ : ℝ → HeisVec := fun s ↦ heisMul (δ, 0, 0) (q s)
  have hadmδ : IsAdmissibleTrajectory ε firstControlSet T qδ u := hadm.mul_left (δ, 0, 0)
  have hqδ_int : ∀ s ∈ Icc 0 T, qδ s ∈ interior (firstInvariantDomain ε) := fun s hs ↦
    heisMul_delta_mem_interior hε hδ
      (isInvariant_firstInvariantDomain hε hadm (hq0 ▸ heisOne_mem_firstInvariantDomain ε) s hs)
  have hqδ0 : firstInteriorTime ε (qδ 0) = δ := by
    have h0 : qδ 0 = firstCartExp ε 0 0 δ := by simp [qδ, hq0, firstCartExp_h3_zero]
    rw [h0]
    exact firstInteriorTime_firstCartExp hε hδ
  have mk_ac : ∀ {f vf : ℝ → ℝ}, (∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in (0 : ℝ)..t, vf s) →
      IntervalIntegrable vf volume 0 T → AbsolutelyContinuousOnInterval f 0 T := fun hf hvf ↦
    ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hvf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)).congr
      fun t ht ↦ (hf t ((uIcc_of_le hT).symm ▸ ht)).symm
  have hqδ_ac : AbsolutelyContinuousOnInterval qδ 0 T :=
    (mk_ac hadmδ.integral_x hadmδ.integrable_u1).prodMk
      ((mk_ac hadmδ.integral_y hadmδ.integrable_u2).prodMk
        (mk_ac hadmδ.integral_z hadmδ.integrable_z_vel))
  have hcomp_ac : AbsolutelyContinuousOnInterval ((firstInteriorTime ε) ∘ qδ) 0 T :=
    hqδ_ac.comp_of_contDiffAt fun x ⟨s, hs, hxs⟩ ↦ by
      rw [← hxs]
      exact ((contDiffOn_firstInteriorTime hε).contDiffAt
        (isOpen_interior.mem_nhds (hqδ_int s ((uIcc_of_le hT).symm ▸ hs)))).of_le le_top
  let V : ℝ → ℝ := fun s ↦
    fderiv ℝ (firstInteriorTime ε) (qδ s) (heisControlField ε (qδ s) (u s))
  have hne_T : ∀ᵐ s : ℝ ∂volume, s ≠ T := ae_iff.mpr (by simp)
  have hqδ_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      HasDerivAt qδ (heisControlField ε (qδ s) (u s)) s := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hadmδ.integrable_u1,
      IntervalIntegrable.ae_hasDerivAt_integral hadmδ.integrable_u2,
      IntervalIntegrable.ae_hasDerivAt_integral hadmδ.integrable_z_vel,
      hne_T] with s hs1 hs2 hs3 hsT hs_uIoc
    rw [uIoc_of_le hT] at hs_uIoc
    have hs_icc : s ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ Ioc_subset_Icc_self hs_uIoc
    have hIoo : Ioo 0 T ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hsT⟩
    rw [heisControlField_eq]
    exact (((hs1 hs_icc 0 left_mem_uIcc).const_add (qδ 0).1).congr_of_eventuallyEq
        (Filter.Eventually.mono hIoo fun t ht ↦ hadmδ.integral_x t (Ioo_subset_Icc_self ht))).prodMk
      ((((hs2 hs_icc 0 left_mem_uIcc).const_add (qδ 0).2.1).congr_of_eventuallyEq
        (Filter.Eventually.mono hIoo fun t ht ↦ hadmδ.integral_y t (Ioo_subset_Icc_self ht))).prodMk
        (((hs3 hs_icc 0 left_mem_uIcc).const_add (qδ 0).2.2).congr_of_eventuallyEq
          (Filter.Eventually.mono hIoo fun t ht ↦ hadmδ.integral_z t (Ioo_subset_Icc_self ht))))
  have hcomp_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      HasDerivAt ((firstInteriorTime ε) ∘ qδ) (V s) s := by
    filter_upwards [hqδ_ae] with s hs hs_uIoc
    have hs_icc : s ∈ Icc 0 T := (uIcc_of_le hT).symm ▸ uIoc_subset_uIcc hs_uIoc
    have hdiff_T : DifferentiableAt ℝ (firstInteriorTime ε) (qδ s) :=
      ((contDiffOn_firstInteriorTime hε).contDiffAt
        (isOpen_interior.mem_nhds (hqδ_int s hs_icc))).differentiableAt (by simp)
    exact hdiff_T.hasFDerivAt.comp_hasDerivAt s (hs hs_uIoc)
  have hV_int : IntervalIntegrable V volume 0 T :=
    hcomp_ac.intervalIntegrable_of_ae_hasDerivAt hcomp_ae
  have hftc : ∫ s in (0 : ℝ)..T, V s = firstInteriorTime ε (qδ T) - δ := by
    rw [← hqδ0]
    exact hcomp_ac.integral_eq_sub_of_ae_hasDerivAt hcomp_ae
  have hlen_int : IntervalIntegrable (fun s ↦ √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2))
      volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    obtain ⟨M, hM⟩ := hadm.bounded_u
    have hae_u : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
          hadm.integrable_u1).aestronglyMeasurable.prodMk
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
            hadm.integrable_u2).aestronglyMeasurable.prodMk
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
            hadm.integrable_u3).aestronglyMeasurable)
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((by fun_prop : Continuous fun v : HeisVec ↦
        √(v.1 ^ 2 - v.2.1 ^ 2 - v.2.2 ^ 2)).comp_aestronglyMeasurable hae_u) √(M ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1 : |(u s).1| ≤ M := by
      have hn : ‖(u s).1‖ ≤ ‖u s‖ := norm_fst_le (u s)
      rw [Real.norm_eq_abs] at hn
      exact hn.trans (hM s (Ioc_subset_Icc_self hs))
    have hu1_sq : (u s).1 ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (u s).1]; exact sq_le_sq' (by linarith [abs_nonneg (u s).1]) h1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u s).2.1, sq_nonneg (u s).2.2])
  have hpointwise : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2) ≤ V s := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hadm.ae_mem_U, ae_restrict_mem measurableSet_Ioc] with s hsU hsIoc
    let p := firstInteriorParam ε (qδ s)
    obtain ⟨hp_pos, hp_eq⟩ := firstInteriorParam_spec hε (hqδ_int s (Ioc_subset_Icc_self hsIoc))
    have hp_eq' : firstCartExp ε p.1 p.2.1 p.2.2 = qδ s := hp_eq
    have hfd : fderiv ℝ (firstInteriorTime ε) (qδ s) =
        firstInteriorTimeFDeriv ε p.1 p.2.1 p.2.2 := by
      rw [← hp_eq']; exact (hasFDerivAt_firstInteriorTime hε hp_pos).fderiv
    have hV_eq : V s = (-cartAdjH₁ ε p) * (u s).1 - cartAdjH₂ ε p * (u s).2.1 -
        (ε * p.2.1) * (u s).2.2 := by
      dsimp only [V]
      rw [hfd, firstInteriorTimeFDeriv_apply, hp_eq', heisControlField_eq]
      dsimp only [cartAdjH₁, cartAdjH₂]
      ring
    rw [hV_eq]
    rw [mem_firstControlSet_iff] at hsU
    have hu1_nonneg : 0 ≤ (u s).1 := (Real.sqrt_nonneg _).trans hsU
    have hsub_nonneg : 0 ≤ (u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2 := by
      have hsq : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 ≤ (u s).1 ^ 2 := by
        calc (u s).2.1 ^ 2 + (u s).2.2 ^ 2 = (√((u s).2.1 ^ 2 + (u s).2.2 ^ 2)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
          _ ≤ (u s).1 ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg ((u s).2.1 ^ 2 + (u s).2.2 ^ 2)]) hsU
      linarith
    have hcs := cauchy_schwarz_3d_le (cartAdjH₂ ε p) (ε * p.2.1) (u s).2.1 (u s).2.2
      √((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2)
    have hleft_rad : √(cartAdjH₂ ε p ^ 2 + (ε * p.2.1) ^ 2 + 1) = -cartAdjH₁ ε p := by
      have hsq : cartAdjH₂ ε p ^ 2 + (ε * p.2.1) ^ 2 + 1 = (-cartAdjH₁ ε p) ^ 2 := by
        linarith [cartAdjH_sq_identity ε p]
      rw [hsq, Real.sqrt_sq (neg_cartAdjH₁_pos ε p).le]
    have hright_rad : √((u s).2.1 ^ 2 + (u s).2.2 ^ 2 +
        (√((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2)) ^ 2) = (u s).1 := by
      rw [Real.sq_sqrt hsub_nonneg]
      have hsq : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 + ((u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2) =
          (u s).1 ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hu1_nonneg]
    rw [hleft_rad, hright_rad] at hcs
    linarith
  rw [firstLength_def, ← hftc]
  exact intervalIntegral.integral_mono_ae_restrict hT hlen_int hV_int hpointwise

/-- **Gauss Lemma (length inequality)**: for `0 < ε`, any admissible trajectory `(q, u)` from
`q 0 = heisOne` ending at `q T ∈ interior (firstInvariantDomain ε)` satisfies
`firstLength T u ≤ firstInteriorTime ε (q T)`. -/
theorem firstLength_le_firstInteriorTime {ε T : ℝ} (hε : 0 < ε) {q u : ℝ → HeisVec}
    (hadm : IsAdmissibleTrajectory ε firstControlSet T q u)
    (hq0 : q 0 = heisOne) (hqT : q T ∈ interior (firstInvariantDomain ε)) :
    firstLength T u ≤ firstInteriorTime ε (q T) := by
  have hcont_T : ContinuousAt (firstInteriorTime ε) (q T) :=
    ((contDiffOn_firstInteriorTime hε).contDiffAt
      (isOpen_interior.mem_nhds hqT)).continuousAt
  have htend_mul : Tendsto (fun δ : ℝ ↦ heisMul (δ, 0, 0) (q T)) (𝓝[>] 0) (𝓝 (q T)) := by
    have hcont : Continuous (fun δ : ℝ ↦ heisMul (δ, 0, 0) (q T)) := by
      simp only [heisMul_def]; fun_prop
    have h0 : heisMul ((0 : ℝ), 0, 0) (q T) = q T := by rw [← heisOne_def, one_heisMul]
    have ht0 : Tendsto (fun δ : ℝ ↦ heisMul (δ, 0, 0) (q T)) (𝓝[>] (0 : ℝ))
        (𝓝 (heisMul ((0 : ℝ), 0, 0) (q T))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht0
  have htend : Tendsto (fun δ : ℝ ↦ firstInteriorTime ε (heisMul (δ, 0, 0) (q T)) - δ)
      (𝓝[>] 0) (𝓝 (firstInteriorTime ε (q T))) := by
    simpa only [Function.comp_def, id_eq, sub_zero] using
      (hcont_T.tendsto.comp htend_mul).sub
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto htend (eventually_of_mem (U := Set.Ioi (0 : ℝ)) self_mem_nhdsWithin
    fun δ hδ ↦ firstLength_le_shifted_interiorTime hε (Set.mem_Ioi.mp hδ) hadm hq0)

end Papers.arxiv_2511_19140

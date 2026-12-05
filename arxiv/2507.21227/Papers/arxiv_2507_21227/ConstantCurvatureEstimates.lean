module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.CharacteristicDoD
public import Papers.arxiv_2507_21227.CosmologyEMT
public import Papers.arxiv_2507_21227.PicardComparison

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2507_21227.CharacteristicFubini

/-!
# Constant Curvature Characteristic Estimates and Blow-Up Criterion

Section 4 propagation estimates and ODE comparison blow-up criterion for constant positive
curvature `0 < K < π²`, parameterized over general `C^1` characteristic wave solutions with
`u(0, ·) = u̇(0, ·) = 0` and `u(τ, 0) ≤ 0` for `τ ≤ 1`, formalized from Simão Correia, José
Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*,
`arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».deSitterHorizonDiameter_lt_one_iff`,
  `Papers.«arxiv-2507.21227».deSitterHorizonDiameter_flrw_lt_one_iff`: de Sitter cosmological
  horizon interpretation (`π R < 1 ↔ K > π²`).
- `Papers.«arxiv-2507.21227».eqOn_cauchyDevInit_log_cos`: exact solution
  `u(τ, λ) = log cos(√K τ)` and `L^± u = -√K tan(√K τ)` on `cauchyDevInit`.
- `Papers.«arxiv-2507.21227».nullPlusOn_le_on_regionB`,
  `Papers.«arxiv-2507.21227».le_log_cos_div_on_regionB`,
  `Papers.«arxiv-2507.21227».nullPlusOn_le_refined_on_regionB`,
  `Papers.«arxiv-2507.21227».segmentL_subset_regionB`,
  `Papers.«arxiv-2507.21227».le_on_segmentL`: propagation estimates across `ℬ` and `ℒ`.
- `Papers.«arxiv-2507.21227».hyperbolicODE`, `Papers.«arxiv-2507.21227».hyperbolicODEDeriv`,
  `Papers.«arxiv-2507.21227».le_hyperbolicODE_on_cauchyDevL`,
  `Papers.«arxiv-2507.21227».not_mem_timeInterval_of_segmentL_ode`: hyperbolic comparison ODE
  solution `\eqref{solutionODE}`, comparison `\eqref{arguing}`, and blow-up on `cauchyDevL`.

## Source correspondence

- `Expanding_rod.tex`, Section 4 (`\label{section4}`, lines 391–543): Figure `\label{Pen_dS}`,
  Theorem `\label{constantcurvature}`, regions `ℬ` and `ℒ`, and ODE comparison `\eqref{arguing}`–
  `\eqref{solutionODE}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. de Sitter Horizon Interpretation -/

/-- The de Sitter cosmological horizon diameter `π R = π / √K` is strictly less than `1` iff
`K > π²`. -/
theorem deSitterHorizonDiameter_lt_one_iff {K : ℝ} (hK : 0 < K) :
    Real.pi * (1 / Real.sqrt K) < 1 ↔ Real.pi ^ 2 < K := by
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  rw [mul_one_div, div_lt_one hsK]
  exact ⟨fun hlt ↦ (sq_lt_sq' (by linarith [Real.pi_pos]) hlt).trans_eq (Real.sq_sqrt hK.le),
    fun hlt ↦ (sq_lt_sq₀ Real.pi_pos.le hsK.le).mp (by rwa [Real.sq_sqrt hK.le])⟩

/-- Specialization of `deSitterHorizonDiameter_lt_one_iff` to the de Sitter FLRW scale factor
`a(t) = e^{Ht}` (`H > 0`), where `flrwCurvature a t = H²`. -/
theorem deSitterHorizonDiameter_flrw_lt_one_iff {H : ℝ} (hH : 0 < H) (t : ℝ) :
    Real.pi * (1 / Real.sqrt (flrwCurvature (fun s ↦ Real.exp (H * s)) t)) < 1 ↔
      Real.pi < H := by
  rw [flrwCurvature_deSitter, deSitterHorizonDiameter_lt_one_iff (sq_pos_of_pos hH)]
  exact ⟨fun hlt ↦ (sq_lt_sq₀ Real.pi_pos.le hH.le).mp hlt,
    fun hlt ↦ sq_lt_sq' (by linarith [Real.pi_pos]) hlt⟩

/-! ### 2. Elementary Trigonometric Bounds and Characteristic Restriction Helpers -/

private lemma sqrt_lt_pi_of_lt_sq {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2) :
    Real.sqrt K < Real.pi :=
  (sq_lt_sq₀ (Real.sqrt_nonneg K) Real.pi_pos.le).mp (by rwa [Real.sq_sqrt hK0.le])

private lemma angle_mem_Ico {K t : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : Real.sqrt K * t ∈ Set.Ico 0 (Real.pi / 2) := by
  have hs := sqrt_lt_pi_of_lt_sq hK0 hKpi
  exact ⟨mul_nonneg (Real.sqrt_nonneg K) ht0,
    (mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg K)).trans_lt (by nlinarith)⟩

private lemma cos_angle_pos {K t : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : 0 < Real.cos (Real.sqrt K * t) := by
  have hm := angle_mem_Ico hK0 hKpi ht0 ht1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hm.1], hm.2⟩

private lemma cos_angle_antitone {K t₁ t₂ : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1 / 2) :
    Real.cos (Real.sqrt K * t₂) ≤ Real.cos (Real.sqrt K * t₁) := by
  have h1 := angle_mem_Ico hK0 hKpi ht₁ (ht₁₂.trans ht₂)
  have h2 := angle_mem_Ico hK0 hKpi (ht₁.trans ht₁₂) ht₂
  exact Real.strictAntiOn_cos.antitoneOn ⟨h1.1, by linarith [Real.pi_pos, h1.2]⟩
    ⟨h2.1, by linarith [Real.pi_pos, h2.2]⟩ (mul_le_mul_of_nonneg_left ht₁₂ (Real.sqrt_nonneg K))

private lemma tan_angle_monotone {K t₁ t₂ : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1 / 2) :
    Real.tan (Real.sqrt K * t₁) ≤ Real.tan (Real.sqrt K * t₂) := by
  have h1 := angle_mem_Ico hK0 hKpi ht₁ (ht₁₂.trans ht₂)
  have h2 := angle_mem_Ico hK0 hKpi (ht₁.trans ht₁₂) ht₂
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hsin : Real.sin (Real.sqrt K * t₁) ≤ Real.sin (Real.sqrt K * t₂) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos, h1.1], h1.2.le⟩
      ⟨by linarith [Real.pi_pos, h2.1], h2.2.le⟩
      (mul_le_mul_of_nonneg_left ht₁₂ (Real.sqrt_nonneg K))
  have hsin_nn : 0 ≤ Real.sin (Real.sqrt K * t₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1.1 (by linarith [Real.pi_pos, h1.2])
  exact div_le_div₀ (hsin_nn.trans hsin) hsin (cos_angle_pos hK0 hKpi (ht₁.trans ht₁₂) ht₂)
    (cos_angle_antitone hK0 hKpi ht₁ ht₁₂ ht₂)

private lemma exp_neg_two_mul_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * Real.log x) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) * Real.log x = -((2 : ℕ) : ℝ) * Real.log x by norm_num, neg_mul,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx]

private lemma hasDerivAt_log_cos_affine {K a b s : ℝ}
    (hcos : 0 < Real.cos (Real.sqrt K * (a * s + b))) :
    HasDerivAt (fun r ↦ Real.log (Real.cos (Real.sqrt K * (a * r + b))))
      (-a * Real.sqrt K * Real.tan (Real.sqrt K * (a * s + b))) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ Real.sqrt K * (a * r + b)) (Real.sqrt K * a) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ a * r + b) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).add_const b
    simpa using h1.const_mul (Real.sqrt K)
  refine ((hlin.cos).log hcos.ne').congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]; ring

private lemma SatisfiesCharacteristicWaveOn.mono_timeInterval {T₁ T₂ : ℝ≥0∞} (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂) {K u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T₂))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T₂) K u) :
    SatisfiesCharacteristicWaveOn (timeInterval T₁) K u := by
  have hsub := timeInterval_mono hle
  have hJ₁ := uniqueDiffOn_timeInterval hT₁; have hJ₂ := uniqueDiffOn_timeInterval hT₂
  have hu' : ContDiffOn ℝ 1 u (timeInterval T₂ ×ˢ rodInterval) := by rwa [← stripDomain_def]
  refine ⟨fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ ?_, fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ ?_⟩
  · rw [nullPlusOn_mono hJ₁ hJ₂ hsub hu' ⟨hs₂, hy₂⟩,
      nullPlusOn_mono hJ₁ hJ₂ hsub hu' ⟨hs₁, hy₁⟩]
    exact hw.nullPlus_along_minus hs (hsub hs₁) (hsub hs₂) hy₁ hy₂
  · rw [nullMinusOn_mono hJ₁ hJ₂ hsub hu' ⟨hs₂, hy₂⟩,
      nullMinusOn_mono hJ₁ hJ₂ hsub hu' ⟨hs₁, hy₁⟩]
    exact hw.nullMinus_along_plus hs (hsub hs₁) (hsub hs₂) hy₁ hy₂

/-! ### 3. Exact Solution on `cauchyDevInit` -/

/-- Exact solution on the initial Cauchy development `𝒟 = cauchyDevInit` for constant curvature
`0 < K < π²` and `C^1` characteristic wave solutions with `u(0, ·) = u̇(0, ·) = 0`. -/
theorem eqOn_cauchyDevInit_log_cos {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0) :
    ∀ p ∈ cauchyDevInit, p.1 ∈ timeInterval T →
      u p = Real.log (Real.cos (Real.sqrt K * p.1)) ∧
        nullPlusOn (timeInterval T) u p = -Real.sqrt K * Real.tan (Real.sqrt K * p.1) ∧
        nullMinusOn (timeInterval T) u p = -Real.sqrt K * Real.tan (Real.sqrt K * p.1) := by
  intro p hp hpT; have hp_dev := mem_cauchyDevInit_iff.mp hp
  have hsK_pos := Real.sqrt_pos.mpr hK0; have hsK_lt := sqrt_lt_pi_of_lt_sq hK0 hKpi
  have hhalf_lt : 1 / 2 < Real.pi / (2 * Real.sqrt K) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith)
  let tcut : ℝ := (1 / 2 + Real.pi / (2 * Real.sqrt K)) / 2
  have htcut_lo : 1 / 2 < tcut := by dsimp only [tcut]; linarith
  have htcut_hi : tcut < Real.pi / (2 * Real.sqrt K) := by dsimp only [tcut]; linarith
  have htcut_pos : 0 < tcut := by linarith
  let T' : ℝ≥0∞ := min T (ENNReal.ofReal tcut)
  have hT' : 0 < T' := lt_min hT (ENNReal.ofReal_pos.mpr htcut_pos)
  have hT'_le_T : T' ≤ T := min_le_left _ _; have hsubT' := timeInterval_mono hT'_le_T
  have hpT' : p.1 ∈ timeInterval T' := by
    rw [mem_timeInterval_iff] at hpT ⊢
    exact ⟨hpT.1, lt_min hpT.2 ((ENNReal.ofReal_lt_ofReal_iff htcut_pos).mpr
      (by linarith [hp_dev.2.1, hp_dev.2.2]))⟩
  have hzeroT' : (0 : ℝ) ∈ timeInterval T' := zero_mem_timeInterval_iff.mpr hT'
  have hJ' := uniqueDiffOn_timeInterval hT'; have hJ := uniqueDiffOn_timeInterval hT
  have hu_strip : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by rwa [← stripDomain_def]
  let uex : ℝ × ℝ → ℝ := fun q ↦ Real.log (Real.cos (Real.sqrt K * q.1))
  have hcos_pos : ∀ q ∈ stripDomain T', 0 < Real.cos (Real.sqrt K * q.1) := fun q hq ↦ by
    have hq_cut : q.1 ∈ Set.Ico 0 tcut :=
      timeInterval_ofReal tcut ▸ timeInterval_mono (min_le_right _ _) (mem_stripDomain_iff.mp hq).1
    have hq_hi : Real.sqrt K * q.1 < Real.pi / 2 := by
      have h1 := (lt_div_iff₀ (by positivity)).mp (hq_cut.2.trans htcut_hi); linarith
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, mul_nonneg hsK_pos.le hq_cut.1], hq_hi⟩
  have huex_c2 : ContDiffOn ℝ 2 uex (stripDomain T') :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).contDiffOn).log
      fun q hq ↦ (hcos_pos q hq).ne'
  have hptau_uex : ∀ q ∈ timeInterval T' ×ˢ rodInterval,
      partialTauOn (timeInterval T') uex q = -Real.sqrt K * Real.tan (Real.sqrt K * q.1) :=
    fun q hq ↦ by
      rw [partialTauOn_def]
      have hd : HasDerivAt (fun r ↦ uex (r, q.2))
          (-Real.sqrt K * Real.tan (Real.sqrt K * q.1)) q.1 := by
        simpa [uex] using hasDerivAt_log_cos_affine (K := K) (a := 1) (b := 0) (s := q.1)
          (by simpa using hcos_pos q (mem_stripDomain_iff.mpr hq))
      exact hd.hasDerivWithinAt.derivWithin (hJ' q.1 hq.1)
  have hplam_uex : ∀ q ∈ timeInterval T' ×ˢ rodInterval, partialLambda uex q = 0 := fun q hq ↦ by
    rw [partialLambda_def]
    exact (hasDerivWithinAt_const q.2 rodInterval (uex q)).derivWithin
      (uniqueDiffOn_rodInterval q.2 hq.2)
  have huex_pde : SatisfiesWavePDEOn (timeInterval T') (fun _ ↦ K) uex := by
    rw [satisfiesWavePDEOn_def]; intro q hq
    have hcos_q := hcos_pos q (mem_stripDomain_iff.mpr hq)
    have htan_d : HasDerivAt (fun r ↦ -Real.sqrt K * Real.tan (Real.sqrt K * r))
        (-K / Real.cos (Real.sqrt K * q.1) ^ 2) q.1 := by
      have harg : HasDerivAt (fun r : ℝ ↦ Real.sqrt K * r) (Real.sqrt K) q.1 := by
        simpa using (hasDerivAt_id q.1).const_mul (Real.sqrt K)
      refine (((Real.hasDerivAt_tan hcos_q.ne').comp q.1 harg).const_mul
        (-Real.sqrt K)).congr_deriv ?_
      rw [show -Real.sqrt K * (1 / Real.cos (Real.sqrt K * q.1) ^ 2 * Real.sqrt K) =
        -(Real.sqrt K * Real.sqrt K) / Real.cos (Real.sqrt K * q.1) ^ 2 by ring,
        Real.mul_self_sqrt hK0.le]
    have htau_sq :
        partialTauSqOn (timeInterval T') uex q = -K / Real.cos (Real.sqrt K * q.1) ^ 2 := by
      rw [partialTauSqOn_def, partialTauOn_def]
      have hteq : Set.EqOn (fun r ↦ partialTauOn (timeInterval T') uex (r, q.2))
          (fun r ↦ -Real.sqrt K * Real.tan (Real.sqrt K * r)) (timeInterval T') :=
        fun r hr ↦ hptau_uex (r, q.2) ⟨hr, hq.2⟩
      exact (htan_d.hasDerivWithinAt.congr hteq (hteq hq.1)).derivWithin (hJ' q.1 hq.1)
    have hlam_sq : partialLambdaSq uex q = 0 := by
      rw [partialLambdaSq_def, partialLambda_def]
      have h0 : Set.EqOn (fun y ↦ partialLambda uex (q.1, y)) (fun _ ↦ (0 : ℝ)) rodInterval :=
        fun y hy ↦ hplam_uex (q.1, y) ⟨hq.1, hy⟩
      exact ((hasDerivWithinAt_const q.2 rodInterval (0 : ℝ)).congr h0 (h0 hq.2)).derivWithin
        (uniqueDiffOn_rodInterval q.2 hq.2)
    rw [htau_sq, hlam_sq, show uex q = Real.log (Real.cos (Real.sqrt K * q.1)) from rfl,
      exp_neg_two_mul_log hcos_q]; ring
  have huex_wave := huex_pde.satisfiesCharacteristicWaveOn (convex_timeInterval T')
    (interior_timeInterval_nonempty hT') continuousOn_const (by rwa [← stripDomain_def])
  have huniq := eqOn_and_null_eqOn_cauchyDevOn_of_characteristicWave hT' continuousOn_const
    (hu.mono (stripDomain_mono hT'_le_T)) (huex_c2.of_le one_le_two)
    (hw.mono_timeInterval hT' hT hT'_le_T hu) huex_wave hzeroT' hpT'
    zero_mem_rodInterval one_mem_rodInterval zero_lt_one
    (fun y hy ↦ by rw [hinit0 y (by rwa [rodInterval_def])]; simp [uex])
    (fun y hy ↦ by
      have hy_rod : y ∈ rodInterval := by rwa [rodInterval_def]
      rw [partialTauOn_mono hJ' hJ hsubT' hu_strip ⟨hzeroT', hy_rod⟩,
        hinit_t y hy_rod, hptau_uex (0, y) ⟨hzeroT', hy_rod⟩]; simp)
  have hpR : p ∈ cauchyDevOn 0 0 1 ∩ ({τ : ℝ | τ ≤ p.1} ×ˢ Set.univ) :=
    ⟨by rwa [← cauchyDevInit_eq_cauchyDevOn], Set.mem_ofPred_eq.mpr le_rfl, trivial⟩
  have hp_strip' : p ∈ timeInterval T' ×ˢ rodInterval := ⟨hpT', mem_rodInterval_iff.mpr
    ⟨by linarith [hp_dev.1, hp_dev.2.1], by linarith [hp_dev.1, hp_dev.2.2]⟩⟩
  refine ⟨huniq.1 hpR, ?_, ?_⟩
  · rw [← nullPlusOn_mono hJ' hJ hsubT' hu_strip hp_strip', huniq.2.1 hpR, nullPlusOn_def,
      hptau_uex p hp_strip', hplam_uex p hp_strip', add_zero]
  · rw [← nullMinusOn_mono hJ' hJ hsubT' hu_strip hp_strip', huniq.2.2 hpR, nullMinusOn_def,
      hptau_uex p hp_strip', hplam_uex p hp_strip', sub_zero]

/-! ### 4. Propagation Estimates on `regionB` and `segmentL` -/

private lemma nullPlusOn_eq_on_regionB {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0)
    {p : ℝ × ℝ} (hpB : p ∈ regionB) (hpT : p.1 ∈ timeInterval T) :
    nullPlusOn (timeInterval T) u p = -Real.sqrt K * Real.tan (Real.sqrt K * ((p.1 + p.2) / 2)) -
      ∫ s in ((p.1 + p.2) / 2)..p.1, K * Real.exp (-2 * u (s, p.1 + p.2 - s)) := by
  have hp := mem_regionB_iff.mp hpB
  let ξ : ℝ := p.1 + p.2; let s₁ : ℝ := (p.1 + p.2) / 2; let s₂ : ℝ := p.1
  have hs₁₂ : s₁ ≤ s₂ := by dsimp only [s₁, s₂]; linarith [hp.2.1]
  have hs₁0 : 0 ≤ s₁ := by dsimp only [s₁]; linarith [hp.1, hp.2.1]
  have hs₁T : s₁ ∈ timeInterval T := Icc_subset_timeInterval hpT ⟨hs₁0, hs₁₂⟩
  have hdev : (s₁, s₁) ∈ cauchyDevInit := mem_cauchyDevInit_iff.mpr
    ⟨hs₁0, le_rfl, by dsimp only [s₁]; linarith [hp.2.2]⟩
  have hex := (eqOn_cauchyDevInit_log_cos hK0 hKpi hT hu hw hinit0 hinit_t (s₁, s₁) hdev hs₁T).2.1
  have hwave := hw.nullPlus_along_minus (s₁ := s₁) (s₂ := s₂) (ξ := ξ) hs₁₂ hs₁T hpT
    (mem_rodInterval_iff.mpr ⟨by dsimp only [ξ, s₁]; linarith, by dsimp only [ξ, s₁]; linarith⟩)
    (mem_rodInterval_iff.mpr ⟨by dsimp only [ξ, s₂]; linarith, by dsimp only [ξ, s₂]; linarith⟩)
  have h1 : (s₂, ξ - s₂) = p := by ext <;> simp [s₂, ξ]
  have h2 : (s₁, ξ - s₁) = (s₁, s₁) := by ext <;> dsimp only [ξ, s₁]; ring
  rw [h1, h2] at hwave; linarith

/-- First propagation bound on `ℬ = regionB`: `L⁺ u(τ, λ) ≤ -√K tan(√K (τ + λ) / 2)`. -/
theorem nullPlusOn_le_on_regionB {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0) :
    ∀ p ∈ regionB, p.1 ∈ timeInterval T →
      nullPlusOn (timeInterval T) u p ≤
        -Real.sqrt K * Real.tan (Real.sqrt K * ((p.1 + p.2) / 2)) := by
  intro p hpB hpT; have hp := mem_regionB_iff.mp hpB
  have hint_nn : 0 ≤ ∫ s in ((p.1 + p.2) / 2)..p.1, K * Real.exp (-2 * u (s, p.1 + p.2 - s)) :=
    intervalIntegral.integral_nonneg (by linarith [hp.2.1])
      fun s _ ↦ mul_nonneg hK0.le (Real.exp_pos _).le
  linarith [nullPlusOn_eq_on_regionB hK0 hKpi hT hu hw hinit0 hinit_t hpB hpT]

/-- Second propagation bound on `ℬ = regionB`:
`u(τ, λ) ≤ log(cos(√K (τ + λ) / 2) / cos(√K (τ - λ) / 2))`. -/
theorem le_log_cos_div_on_regionB {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0)
    (hb0 : ∀ τ ∈ timeInterval T, τ ≤ 1 → u (τ, 0) ≤ 0) :
    ∀ p ∈ regionB, p.1 ∈ timeInterval T →
      u p ≤ Real.log (Real.cos (Real.sqrt K * ((p.1 + p.2) / 2)) /
        Real.cos (Real.sqrt K * ((p.1 - p.2) / 2))) := by
  intro p hpB hpT; have hp := mem_regionB_iff.mp hpB
  let η : ℝ := p.2 - p.1; let s₁ : ℝ := p.1 - p.2; let s₂ : ℝ := p.1
  have hs₁0 : 0 ≤ s₁ := by dsimp only [s₁]; linarith [hp.2.1]
  have hs₁₂ : s₁ ≤ s₂ := by dsimp only [s₁, s₂]; linarith [hp.1]
  have hmaps_B : ∀ s ∈ Set.Icc s₁ s₂, (s, η + s) ∈ regionB := fun s hs ↦
    mem_regionB_iff.mpr ⟨by dsimp only [η, s₁] at *; linarith [hs.1],
      by dsimp only [η]; linarith [hp.1], by dsimp only [η, s₂] at *; linarith [hs.2, hp.2.2]⟩
  have hmaps_strip : MapsTo (fun s ↦ (s, η + s)) (Set.Icc s₁ s₂)
      (timeInterval T ×ˢ rodInterval) := fun s hs ↦ by
    have hq := mem_regionB_iff.mp (hmaps_B s hs)
    exact ⟨Icc_subset_timeInterval hpT ⟨hs₁0.trans hs.1, hs.2⟩,
      mem_rodInterval_iff.mpr ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩⟩
  have hu' : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by rwa [← stripDomain_def]
  let g : ℝ → ℝ := fun s ↦ Real.log (Real.cos (Real.sqrt K * (s + η / 2)))
  have hg_deriv : ∀ s ∈ Set.Icc s₁ s₂,
      HasDerivAt g (-Real.sqrt K * Real.tan (Real.sqrt K * (s + η / 2))) s := fun s hs ↦ by
    have hc := cos_angle_pos hK0 hKpi (t := s + η / 2)
      (by dsimp only [η, s₁] at *; linarith [hs.1, hp.2.1])
      (by dsimp only [η, s₂] at *; linarith [hs.2, hp.2.2])
    simpa [g] using hasDerivAt_log_cos_affine (K := K) (a := 1) (b := η / 2) (s := s)
      (by simpa using hc)
  let φ : ℝ → ℝ := fun s ↦ u (s, η + s) - g s
  have hφ_cont : ContinuousOn φ (Set.Icc s₁ s₂) :=
    (hu'.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id))
      hmaps_strip).sub (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
  have hφ_anti : AntitoneOn φ (Set.Icc s₁ s₂) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₁ s₂) hφ_cont
      (f' := fun s ↦ nullPlusOn (timeInterval T) u (s, η + s) -
        -Real.sqrt K * Real.tan (Real.sqrt K * (s + η / 2))) ?_ ?_
    · intro s hs; have hsI := interior_subset hs
      exact ((hasDerivWithinAt_along_nullPlus (uniqueDiffOn_timeInterval hT) hu'
        hmaps_strip hsI).mono interior_subset).sub (hg_deriv s hsI).hasDerivWithinAt
    · intro s hs; have hsI := interior_subset hs
      have hnp := nullPlusOn_le_on_regionB hK0 hKpi hT hu hw hinit0 hinit_t _
        (hmaps_B s hsI) (hmaps_strip hsI).1
      rw [show (s + (η + s)) / 2 = s + η / 2 by ring] at hnp; linarith
  have hle := hφ_anti ⟨le_rfl, hs₁₂⟩ ⟨hs₁₂, le_rfl⟩ hs₁₂
  dsimp only [φ] at hle
  rw [show (s₂, η + s₂) = p by ext <;> simp [s₂, η],
    show (s₁, η + s₁) = (s₁, 0) by ext <;> simp [s₁, η],
    show g s₂ = Real.log (Real.cos (Real.sqrt K * ((p.1 + p.2) / 2))) by
      dsimp only [g, s₂, η]; ring_nf,
    show g s₁ = Real.log (Real.cos (Real.sqrt K * ((p.1 - p.2) / 2))) by
      dsimp only [g, s₁, η]; ring_nf] at hle
  have hbd : u (s₁, 0) ≤ 0 :=
    hb0 s₁ (Icc_subset_timeInterval hpT ⟨hs₁0, hs₁₂⟩) (by dsimp only [s₁]; linarith [hp.1, hp.2.2])
  have hc1 := cos_angle_pos hK0 hKpi (t := (p.1 + p.2) / 2)
    (by linarith [hp.1, hp.2.1]) (by linarith [hp.2.2])
  have hc2 := cos_angle_pos hK0 hKpi (t := (p.1 - p.2) / 2)
    (by linarith [hp.2.1]) (by linarith [hp.1, hp.2.2])
  rw [Real.log_div hc1.ne' hc2.ne']; linarith

/-- Refined propagation bound on `ℬ ∩ {τ - λ ≤ 2δ + Δ}`:
`L⁺ u ≤ -√K tan(√K (τ + λ) / 2) - K (τ - λ) cos²(√K (2δ + Δ) / 2) / (2 cos²(√K (τ + λ) / 2))`. -/
theorem nullPlusOn_le_refined_on_regionB {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0)
    (hb0 : ∀ τ ∈ timeInterval T, τ ≤ 1 → u (τ, 0) ≤ 0)
    {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hδΔ : δ + Δ < 1 / 2) :
    ∀ p ∈ regionB, p.1 ∈ timeInterval T → p.1 - p.2 ≤ 2 * δ + Δ →
      nullPlusOn (timeInterval T) u p ≤
        -Real.sqrt K * Real.tan (Real.sqrt K * ((p.1 + p.2) / 2)) -
          K * ((p.1 - p.2) * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2) /
            (2 * Real.cos (Real.sqrt K * ((p.1 + p.2) / 2)) ^ 2) := by
  intro p hpB hpT hdiff; have hp := mem_regionB_iff.mp hpB
  let ξ : ℝ := p.1 + p.2; let s₁ : ℝ := (p.1 + p.2) / 2; let s₂ : ℝ := p.1
  have hs₁₂ : s₁ ≤ s₂ := by dsimp only [s₁, s₂]; linarith [hp.2.1]
  have hs₁0 : 0 ≤ s₁ := by dsimp only [s₁]; linarith [hp.1, hp.2.1]
  have hcA := cos_angle_pos hK0 hKpi (t := (p.1 + p.2) / 2)
    (by linarith [hp.1, hp.2.1]) (by linarith [hp.2.2])
  have hcC_half : (2 * δ + Δ) / 2 ≤ 1 / 2 := by linarith
  have hcC := cos_angle_pos hK0 hKpi (t := (2 * δ + Δ) / 2) (by linarith) hcC_half
  have hmaps_strip : MapsTo (fun s ↦ (s, ξ - s)) (Set.Icc s₁ s₂) (stripDomain T) :=
    fun s hs ↦ mem_stripDomain_iff.mpr
      ⟨Icc_subset_timeInterval hpT ⟨hs₁0.trans hs.1, hs.2⟩, mem_rodInterval_iff.mpr
        ⟨by dsimp only [ξ, s₂] at *; linarith [hs.2, hp.1],
         by dsimp only [ξ, s₁] at *; linarith [hs.1, hp.2.2]⟩⟩
  have hint_exp : IntervalIntegrable (fun s ↦ K * Real.exp (-2 * u (s, ξ - s))) volume s₁ s₂ :=
    ii_Icc hs₁₂ (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((hu.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
        hmaps_strip).const_smul (-2 : ℝ))))
  let L : ℝ := K * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 /
    Real.cos (Real.sqrt K * ((p.1 + p.2) / 2)) ^ 2
  have hpt_le : ∀ s ∈ Set.Icc s₁ s₂, L ≤ K * Real.exp (-2 * u (s, ξ - s)) := fun s hs ↦ by
    have hqB : (s, ξ - s) ∈ regionB := mem_regionB_iff.mpr
      ⟨by dsimp only [ξ, s₂] at *; linarith [hs.2, hp.1],
       by dsimp only [ξ, s₁] at *; linarith [hs.1], by dsimp only [ξ]; linarith [hp.2.2]⟩
    have hu_le := le_log_cos_div_on_regionB hK0 hKpi hT hu hw hinit0 hinit_t hb0 _ hqB
      (mem_stripDomain_iff.mp (hmaps_strip hs)).1
    have hd_lo : 0 ≤ (s - (ξ - s)) / 2 := by dsimp only [ξ, s₁] at *; linarith [hs.1]
    have hd_hi : (s - (ξ - s)) / 2 ≤ (2 * δ + Δ) / 2 := by
      dsimp only [ξ, s₂] at *; linarith [hs.2, hdiff]
    have hcB := cos_angle_pos hK0 hKpi (t := (s - (ξ - s)) / 2) hd_lo (hd_hi.trans hcC_half)
    have hcos_ge := cos_angle_antitone hK0 hKpi hd_lo hd_hi hcC_half
    rw [show (s + (ξ - s)) / 2 = (p.1 + p.2) / 2 by dsimp only [ξ]; ring] at hu_le
    have h1 := Real.exp_le_exp.mpr (by linarith : -2 * Real.log (Real.cos
      (Real.sqrt K * ((p.1 + p.2) / 2)) / Real.cos (Real.sqrt K * ((s - (ξ - s)) / 2))) ≤
      -2 * u (s, ξ - s))
    rw [exp_neg_two_mul_log (div_pos hcA hcB), div_pow, inv_div] at h1
    have hexp_ge :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hcC.le hcos_ge 2) (sq_nonneg _)).trans h1
    exact (mul_le_mul_of_nonneg_left hexp_ge hK0.le).trans_eq' (by dsimp only [L]; ring)
  have hint_mono := intervalIntegral.integral_mono_on hs₁₂ intervalIntegrable_const hint_exp hpt_le
  rw [intervalIntegral.integral_const, smul_eq_mul, show (s₂ - s₁) * L =
    K * ((p.1 - p.2) * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2) /
      (2 * Real.cos (Real.sqrt K * ((p.1 + p.2) / 2)) ^ 2) by dsimp only [s₂, s₁, L]; ring]
    at hint_mono
  linarith [nullPlusOn_eq_on_regionB hK0 hKpi hT hu hw hinit0 hinit_t hpB hpT]

/-- Membership bounds and inclusion of `ℒ = segmentL δ Δ` in `ℬ ∩ {τ - λ ≤ 2δ + Δ}`. -/
theorem segmentL_subset_regionB {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ + Δ < 1 / 2) :
    segmentL δ Δ ⊆ regionB ∩ {p : ℝ × ℝ | p.1 - p.2 ≤ 2 * δ + Δ} ∧
      ∀ p ∈ segmentL δ Δ,
        p.1 = 1 / 2 + δ ∧ 1 - Δ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧
          2 * δ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 2 * δ + Δ := by
  have hbounds : ∀ p ∈ segmentL δ Δ, p.1 = 1 / 2 + δ ∧ 1 - Δ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧
      2 * δ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 2 * δ + Δ := fun p hp ↦ by
    rw [mem_segmentL_iff] at hp
    exact ⟨hp.1, by linarith [hp.1, hp.2.1], by linarith [hp.1, hp.2.2],
      by linarith [hp.1, hp.2.2], by linarith [hp.1, hp.2.1]⟩
  refine ⟨fun p hp ↦ ?_, hbounds⟩
  have hb := hbounds p hp; rw [mem_segmentL_iff] at hp
  exact ⟨mem_regionB_iff.mpr ⟨by linarith, by linarith, hb.2.2.1⟩, hb.2.2.2.2⟩

/-- Uniform upper bounds for `u` and `L⁺ u` on the horizontal segment `ℒ = segmentL δ Δ`. -/
theorem le_on_segmentL {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0)
    (hb0 : ∀ τ ∈ timeInterval T, τ ≤ 1 → u (τ, 0) ≤ 0)
    {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hδΔ : δ + Δ < 1 / 2)
    (hτL : 1 / 2 + δ ∈ timeInterval T) :
    ∀ p ∈ segmentL δ Δ,
      u p ≤ Real.log (Real.cos (Real.sqrt K * ((1 - Δ) / 2)) /
        Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2))) ∧
      nullPlusOn (timeInterval T) u p ≤
        -Real.sqrt K * Real.tan (Real.sqrt K * ((1 - Δ) / 2)) -
          K * δ * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 /
            Real.cos (Real.sqrt K * ((1 - Δ) / 2)) ^ 2 := by
  intro p hp
  obtain ⟨hsub, hbd⟩ := segmentL_subset_regionB hδ hδΔ
  have hmem := hsub hp; have hb := hbd p hp; have hpT : p.1 ∈ timeInterval T := by rwa [hb.1]
  have hcos_sum_pos := cos_angle_pos hK0 hKpi (t := (p.1 + p.2) / 2)
    (by linarith) (by linarith [hb.2.2.1])
  have hcos_1mΔ_pos := cos_angle_pos hK0 hKpi (t := (1 - Δ) / 2) (by linarith) (by linarith)
  have hcos_diff_pos := cos_angle_pos hK0 hKpi (t := (p.1 - p.2) / 2)
    (by linarith [hb.2.2.2.1]) (by linarith [hb.2.2.2.2])
  have hcos_2δΔ_pos := cos_angle_pos hK0 hKpi (t := (2 * δ + Δ) / 2) (by linarith) (by linarith)
  have hcos_sum_le := cos_angle_antitone hK0 hKpi (t₁ := (1 - Δ) / 2) (t₂ := (p.1 + p.2) / 2)
    (by linarith) (by linarith [hb.2.1]) (by linarith [hb.2.2.1])
  have hcos_diff_ge := cos_angle_antitone hK0 hKpi (t₁ := (p.1 - p.2) / 2) (t₂ := (2 * δ + Δ) / 2)
    (by linarith [hb.2.2.2.1]) (by linarith [hb.2.2.2.2]) (by linarith)
  refine ⟨?_, ?_⟩
  · exact (le_log_cos_div_on_regionB hK0 hKpi hT hu hw hinit0 hinit_t hb0 p hmem.1 hpT).trans
      (Real.log_le_log (div_pos hcos_sum_pos hcos_diff_pos)
        (div_le_div₀ hcos_1mΔ_pos.le hcos_sum_le hcos_2δΔ_pos hcos_diff_ge))
  · have hnp_le := nullPlusOn_le_refined_on_regionB hK0 hKpi hT hu hw hinit0 hinit_t hb0
      hδ hΔ hδΔ p hmem.1 hpT hmem.2
    have htan_le := tan_angle_monotone hK0 hKpi (t₁ := (1 - Δ) / 2) (t₂ := (p.1 + p.2) / 2)
      (by linarith) (by linarith [hb.2.1]) (by linarith [hb.2.2.1])
    have htan_term := mul_le_mul_of_nonpos_left htan_le (neg_nonpos.mpr (Real.sqrt_nonneg K))
    have hc2 : 0 ≤ K * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 := by positivity
    have hdiv := div_le_div₀ (mul_nonneg hK0.le (mul_nonneg (by linarith [hb.2.2.2.1])
      (sq_nonneg _))) (by nlinarith [hb.2.2.2.1] :
        K * (2 * δ) * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 ≤
        K * ((p.1 - p.2) * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2))
      (mul_pos two_pos (sq_pos_of_pos hcos_sum_pos))
      (by nlinarith : 2 * Real.cos (Real.sqrt K * ((p.1 + p.2) / 2)) ^ 2 ≤
        2 * Real.cos (Real.sqrt K * ((1 - Δ) / 2)) ^ 2)
    have hfrac_le : K * δ * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 /
          Real.cos (Real.sqrt K * ((1 - Δ) / 2)) ^ 2 ≤
        K * ((p.1 - p.2) * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2) /
          (2 * Real.cos (Real.sqrt K * ((p.1 + p.2) / 2)) ^ 2) :=
      hdiv.trans_eq' (by ring)
    linarith

/-! ### 5. Hyperbolic Comparison ODE and Blow-Up Criterion on `cauchyDevL` -/

/-- Hyperbolic blow-up comparison solution `\eqref{solutionODE}`:
`v(τ) = log((1/α) sinh(α √K (β - τ)))` of `v'' = -K e^{-2v}` for `τ < β`. -/
def hyperbolicODE (K α β τ : ℝ) : ℝ :=
  Real.log ((1 / α) * Real.sinh (α * Real.sqrt K * (β - τ)))

theorem hyperbolicODE_def (K α β τ : ℝ) :
    hyperbolicODE K α β τ = Real.log ((1 / α) * Real.sinh (α * Real.sqrt K * (β - τ))) := by rfl

@[simp] theorem hyperbolicODE_apply (K α β τ : ℝ) :
    hyperbolicODE K α β τ = Real.log ((1 / α) * Real.sinh (α * Real.sqrt K * (β - τ))) := by rfl

/-- First derivative of `hyperbolicODE`:
`v'(τ) = -α √K cosh(α √K (β - τ)) / sinh(α √K (β - τ))`. -/
def hyperbolicODEDeriv (K α β τ : ℝ) : ℝ :=
  -α * Real.sqrt K *
    (Real.cosh (α * Real.sqrt K * (β - τ)) / Real.sinh (α * Real.sqrt K * (β - τ)))

theorem hyperbolicODEDeriv_def (K α β τ : ℝ) :
    hyperbolicODEDeriv K α β τ = -α * Real.sqrt K *
      (Real.cosh (α * Real.sqrt K * (β - τ)) / Real.sinh (α * Real.sqrt K * (β - τ))) := by rfl

@[simp] theorem hyperbolicODEDeriv_apply (K α β τ : ℝ) :
    hyperbolicODEDeriv K α β τ = -α * Real.sqrt K *
      (Real.cosh (α * Real.sqrt K * (β - τ)) / Real.sinh (α * Real.sqrt K * (β - τ))) := by rfl

private lemma hasDerivAt_hyperbolicArg (K α β τ : ℝ) :
    HasDerivAt (fun s ↦ α * Real.sqrt K * (β - s)) (-(α * Real.sqrt K)) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ β - s) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub β
  simpa using h1.const_mul (α * Real.sqrt K)

/-- First derivative `HasDerivAt (hyperbolicODE K α β) (hyperbolicODEDeriv K α β τ) τ`
for `0 < K`, `0 < α`, `τ < β`. -/
theorem hasDerivAt_hyperbolicODE {K α β τ : ℝ} (hK : 0 < K) (hα : 0 < α) (hτ : τ < β) :
    HasDerivAt (hyperbolicODE K α β) (hyperbolicODEDeriv K α β τ) τ := by
  have hsK := Real.sqrt_pos.mpr hK
  have hsinh_pos := Real.sinh_pos_iff.mpr (by positivity : 0 < α * Real.sqrt K * (β - τ))
  have hne : (1 / α) * Real.sinh (α * Real.sqrt K * (β - τ)) ≠ 0 := by positivity
  refine ((((hasDerivAt_hyperbolicArg K α β τ).sinh).const_mul (1 / α)).log hne).congr_deriv ?_
  rw [hyperbolicODEDeriv_apply]; field_simp [hα.ne', hsinh_pos.ne']

/-- Second derivative `HasDerivAt (hyperbolicODEDeriv K α β) (-K * exp (-2 * v τ)) τ`
for `0 < K`, `0 < α`, `τ < β`. -/
theorem hasDerivAt_hyperbolicODEDeriv {K α β τ : ℝ} (hK : 0 < K) (hα : 0 < α) (hτ : τ < β) :
    HasDerivAt (hyperbolicODEDeriv K α β) (-K * Real.exp (-2 * hyperbolicODE K α β τ)) τ := by
  have hsK := Real.sqrt_pos.mpr hK
  have hsinh_pos := Real.sinh_pos_iff.mpr (by positivity : 0 < α * Real.sqrt K * (β - τ))
  have harg := hasDerivAt_hyperbolicArg K α β τ
  refine ((harg.cosh.div harg.sinh hsinh_pos.ne').const_mul (-α * Real.sqrt K)).congr_deriv ?_
  have hsq_K : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK.le
  have hid := Real.cosh_sq_sub_sinh_sq (α * Real.sqrt K * (β - τ))
  have hpos_arg : 0 < (1 / α) * Real.sinh (α * Real.sqrt K * (β - τ)) := by positivity
  rw [hyperbolicODE_apply, exp_neg_two_mul_log hpos_arg]
  have hid' : Real.sinh (α * Real.sqrt K * (β - τ)) ^ 2 -
      Real.cosh (α * Real.sqrt K * (β - τ)) ^ 2 = -1 := by linarith
  field_simp [hα.ne', hsinh_pos.ne']; nlinarith [hsq_K, hid']

/-- Nonpositivity `hyperbolicODEDeriv K α β τ ≤ 0` for `0 < K`, `0 < α`, `τ < β`. -/
theorem hyperbolicODEDeriv_nonpos {K α β τ : ℝ} (hK : 0 < K) (hα : 0 < α) (hτ : τ < β) :
    hyperbolicODEDeriv K α β τ ≤ 0 := by
  have hsK := Real.sqrt_pos.mpr hK
  have hθ : 0 < α * Real.sqrt K * (β - τ) := by positivity
  rw [hyperbolicODEDeriv_apply]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos hα hsK])
    (div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.mpr hθ).le)

/-- Hyperbolic ODE comparison `\eqref{arguing}` on `𝒟' = cauchyDevL δ Δ` for `1 / 2 + δ ≤ τ₁ < β`
with `τ₁ ∈ timeInterval T`. -/
theorem le_hyperbolicODE_on_cauchyDevL {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {δ Δ α β τ₁ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hδΔ : δ + Δ < 1 / 2) (hα : 0 < α)
    (hτ₁_lo : 1 / 2 + δ ≤ τ₁) (hτ₁_lt : τ₁ < β)
    (hode_u : hyperbolicODE K α β (1 / 2 + δ) =
      Real.log (Real.cos (Real.sqrt K * ((1 - Δ) / 2)) /
        Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2))))
    (hode_du : hyperbolicODEDeriv K α β (1 / 2 + δ) =
      -Real.sqrt K * Real.tan (Real.sqrt K * ((1 - Δ) / 2)) -
        K * δ * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 /
          Real.cos (Real.sqrt K * ((1 - Δ) / 2)) ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0)
    (hb0 : ∀ τ ∈ timeInterval T, τ ≤ 1 → u (τ, 0) ≤ 0)
    (hτ₁ : τ₁ ∈ timeInterval T) :
    ∀ p ∈ cauchyDevL δ Δ, p.1 ≤ τ₁ →
      u p ≤ hyperbolicODE K α β p.1 ∧
        nullPlusOn (timeInterval T) u p ≤ hyperbolicODEDeriv K α β p.1 := by
  have hτ₀ : 1 / 2 + δ ∈ timeInterval T := Icc_subset_timeInterval hτ₁ ⟨by linarith, hτ₁_lo⟩
  have hseg := le_on_segmentL hK0 hKpi hT hu hw hinit0 hinit_t hb0 hδ hΔ hδΔ hτ₀
  rw [cauchyDevL_def]
  exact characteristic_le_ode_on_cauchyDevOn
    (a := 1 / 2 - δ - Δ) (b := 1 / 2 - δ) hT continuousOn_const hu hw hτ₀ hτ₁ hτ₁_lo
    (mem_rodInterval_iff.mpr ⟨by linarith, by linarith⟩)
    (mem_rodInterval_iff.mpr ⟨by linarith, by linarith⟩) hK0.le (fun _ _ _ ↦ le_rfl)
    (fun y hy ↦ (hseg _ (mem_segmentL_iff.mpr ⟨rfl, hy.1, hy.2⟩)).1.trans_eq hode_u.symm)
    (fun y hy ↦ (hseg _ (mem_segmentL_iff.mpr ⟨rfl, hy.1, hy.2⟩)).2.trans_eq hode_du.symm)
    (hyperbolicODEDeriv_nonpos hK0 hα (hτ₁_lo.trans_lt hτ₁_lt))
    (fun s hs ↦ (hasDerivAt_hyperbolicODE hK0 hα (hs.2.trans_lt hτ₁_lt)).hasDerivWithinAt)
    (fun s hs ↦ (hasDerivAt_hyperbolicODEDeriv hK0 hα (hs.2.trans_lt hτ₁_lt)).hasDerivWithinAt)

/-- **Section 4 Blow-up Criterion on `cauchyDevL`**: if the hyperbolic ODE solution
`hyperbolicODE K α β` matches the segment `ℒ = segmentL δ Δ` upper bounds at `τ = 1/2 + δ`
with blow-up time `β < 1/2 + δ + Δ / 2`, then no `C^1` characteristic wave solution satisfying
`u(0, ·) = u̇(0, ·) = 0` and `u(τ, 0) ≤ 0` (`τ ≤ 1`) can survive up to `β`. -/
theorem not_mem_timeInterval_of_segmentL_ode {K : ℝ} (hK0 : 0 < K) (hKpi : K < Real.pi ^ 2)
    {δ Δ α β : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hδΔ : δ + Δ < 1 / 2) (hα : 0 < α)
    (hβ_lo : 1 / 2 + δ < β) (hβ_hi : β < 1 / 2 + δ + Δ / 2)
    (hode_u : hyperbolicODE K α β (1 / 2 + δ) =
      Real.log (Real.cos (Real.sqrt K * ((1 - Δ) / 2)) /
        Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2))))
    (hode_du : hyperbolicODEDeriv K α β (1 / 2 + δ) =
      -Real.sqrt K * Real.tan (Real.sqrt K * ((1 - Δ) / 2)) -
        K * δ * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 /
          Real.cos (Real.sqrt K * ((1 - Δ) / 2)) ^ 2)
    {T : ℝ≥0∞} (hT : 0 < T) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (stripDomain T))
    (hw : SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u)
    (hinit0 : ∀ y ∈ rodInterval, u (0, y) = 0)
    (hinit_t : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0)
    (hb0 : ∀ τ ∈ timeInterval T, τ ≤ 1 → u (τ, 0) ≤ 0) :
    ¬ (β ∈ timeInterval T) := by
  intro hβ_mem
  let y₀ : ℝ := 1 / 2 - δ - Δ / 2
  have hmaps_line : MapsTo (fun s : ℝ ↦ (s, y₀)) (Set.Icc (1 / 2 + δ) β) (stripDomain T) :=
    fun s hs ↦ mem_stripDomain_iff.mpr ⟨Icc_subset_timeInterval hβ_mem ⟨by linarith [hs.1], hs.2⟩,
      mem_rodInterval_iff.mpr ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩⟩
  obtain ⟨s_min, _, hs_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨1 / 2 + δ, left_mem_Icc.mpr hβ_lo.le⟩
    (hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hmaps_line)
  let M : ℝ := u (s_min, y₀); have hsK := Real.sqrt_pos.mpr hK0
  let ε : ℝ := min (1 / 2)
    (min ((α * Real.exp M) / 4) (α * Real.sqrt K * (β - (1 / 2 + δ)) / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity)
    (by have : 0 < β - (1 / 2 + δ) := sub_pos.mpr hβ_lo; positivity))
  let τ₁ : ℝ := β - ε / (α * Real.sqrt K)
  have hτ₁_lo : 1 / 2 + δ < τ₁ := by
    have h1 : ε / (α * Real.sqrt K) ≤ (β - (1 / 2 + δ)) / 2 :=
      (div_le_iff₀ (by positivity)).mpr
        (((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by ring))
    dsimp only [τ₁]; linarith
  have hτ₁_lt : τ₁ < β := sub_lt_self β (by positivity)
  have hτ₁_mem := Icc_subset_timeInterval hβ_mem ⟨by linarith, hτ₁_lt.le⟩
  have hM_le : M ≤ u (τ₁, y₀) := hs_min ⟨hτ₁_lo.le, hτ₁_lt.le⟩
  have hdev_mid : (τ₁, y₀) ∈ cauchyDevL δ Δ := by
    rw [cauchyDevL_def, mem_cauchyDevOn_iff]
    exact ⟨hτ₁_lo.le, by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
  have hcomp := le_hyperbolicODE_on_cauchyDevL hK0 hKpi hδ hΔ hδΔ hα hτ₁_lo.le hτ₁_lt
    hode_u hode_du hT hu hw hinit0 hinit_t hb0 hτ₁_mem (τ₁, y₀) hdev_mid le_rfl
  have hsinh_le : Real.sinh ε ≤ 2 * ε := by
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have h1_pos : 0 < 1 - ε := by linarith
    have h2 : Real.exp ε ≤ (1 - ε)⁻¹ := by
      rw [← inv_inv (Real.exp ε), ← Real.exp_neg]; exact inv_anti₀ h1_pos h1
    have h4 : (1 - ε)⁻¹ - (1 - ε) ≤ 4 * ε := by
      rw [← sub_nonneg, show 4 * ε - ((1 - ε)⁻¹ - (1 - ε)) =
          ((1 - ε) * (4 * ε + 1 - ε) - 1) / (1 - ε) by field_simp [h1_pos.ne']; ring]
      exact div_nonneg (by nlinarith) h1_pos.le
    rw [Real.sinh_eq]; linarith
  have hode_lt : hyperbolicODE K α β τ₁ < M := by
    rw [hyperbolicODE_apply, show α * Real.sqrt K * (β - τ₁) = ε by
      dsimp only [τ₁]; field_simp [hα.ne', hsK.ne']; ring]
    have hε_exp : ε ≤ (α * Real.exp M) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hlt_exp : (1 / α) * Real.sinh ε < Real.exp M := calc
      (1 / α) * Real.sinh ε ≤ (1 / α) * (2 * ε) :=
          mul_le_mul_of_nonneg_left hsinh_le (one_div_pos.mpr hα).le
      _ ≤ (1 / α) * (2 * ((α * Real.exp M) / 4)) := by gcongr
      _ < Real.exp M := by
        rw [show (1 / α) * (2 * ((α * Real.exp M) / 4)) = Real.exp M / 2 by
          field_simp [hα.ne']; ring]
        exact half_lt_self (Real.exp_pos M)
    exact (Real.log_lt_log (mul_pos (one_div_pos.mpr hα) (Real.sinh_pos_iff.mpr hε_pos))
      hlt_exp).trans_eq (Real.log_exp M)
  linarith [hcomp.1]

/-- Finite-lifespan bound `T ≤ ENNReal.ofReal β ∧ T < ⊤` derived from `¬ (β ∈ timeInterval T)`. -/
theorem lifespan_le_ofReal_of_not_mem_timeInterval {T : ℝ≥0∞} {β : ℝ} (hβ : 0 ≤ β)
    (hnot : ¬ (β ∈ timeInterval T)) : T ≤ ENNReal.ofReal β ∧ T < ⊤ := by
  rw [mem_timeInterval_iff, not_and, not_lt] at hnot
  have hle : T ≤ ENNReal.ofReal β := hnot hβ
  exact ⟨hle, hle.trans_lt ENNReal.ofReal_lt_top⟩

end Papers.arxiv_2507_21227

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira, "The Change
   of Variable Formula Integrals, do they have equal value?", arXiv:2502.12679,
   https://arxiv.org/abs/2502.12679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira,
"The Change of Variable Formula Integrals, do they have equal value?",
arXiv:2502.12679 (v5), https://arxiv.org/abs/2502.12679.
Original paper copyright (c) 2025 Oswaldo Rio Branco de Oliveira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2502_12679/README.md.
-/

public import Papers.arxiv_2502_12679.ChangeOfVariablesFirst
public import Papers.arxiv_2502_12679.ImproperIntegrals

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Examples and Remarks on Substitution Maps

This module formalizes Sections 9 and 10 (Examples and Remarks) of Oswaldo Rio Branco de Oliveira,
*The Change of Variable Formula Integrals, do they have equal value?* (`arXiv:2502.12679v5`),
proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_12679.example1Phi`,
  `Papers.arxiv_2502_12679.not_isRiemannIntegrableOn_example1_deriv`,
  `Papers.arxiv_2502_12679.example1_integral`: Example `\label{E1}` — $f(x) = x^3$ and
  $\varphi(t) = t \sin(1/t)$ ($\varphi(0) = 0$) on $[0, 2/\pi]$, where $\varphi'$ is unbounded and
  not Riemann integrable on $[0, 2/\pi]$, while
  $\int_0^{2/\pi} [\varphi(t)]^3 \varphi'(t)\,dt = \int_0^{2/\pi} x^3\,dx = 4/\pi^4$.
* `Papers.arxiv_2502_12679.not_isRiemannIntegrableOn_example2_deriv`,
  `Papers.arxiv_2502_12679.example2_integral`: Example `\label{E2}` — $f(x) = x / (x^4 + 1)$ and
  $\varphi(t) = \sqrt{t}$ on $[0, 1]$, where $\varphi'(t) = 1/(2\sqrt{t})$ is unbounded on
  $(0, 1]$ and not Riemann integrable on $[0, 1]$, while
  $\int_0^1 \frac{x}{x^4 + 1}\,dx = \frac{\pi}{8}$.
* `Papers.arxiv_2502_12679.example3_improperRiemannIntegral`: Example `\label{E3}` —
  $\int_{-\infty}^{+\infty} \frac{dx}{1 + x^2} = \pi$ via $\varphi(\theta) = \tan\theta$ on
  $(-\pi/2, \pi/2)$ and Corollary `\label{C3}`.
* `Papers.arxiv_2502_12679.cumMaxApprox`,
  `Papers.arxiv_2502_12679.cumMaxApprox_monotone_and_sandwiched`: Remark `\label{R1}` —
  monotone cumulative-maximum refinement $g_n = \max(f_1, \dots, f_n)$ of continuous lower
  approximants.
* `Papers.arxiv_2502_12679.monotone_decomp_deriv_mul_comp`: Remark `\label{R2}` — monotone
  decomposition $(g_n \circ \varphi)\varphi' = (g_n \circ \varphi)(\varphi')_+ -
  (g_n \circ \varphi)(\varphi')_-$ for Monotone Convergence proofs.
* `Papers.arxiv_2502_12679.ae_continuousAt_deriv_of_ae_continuousAt_comp_ne_zero`: Remark
  `\label{R3}` — when $(f \circ \varphi)\varphi'$ is Riemann integrable and $f \circ \varphi$ is
  a.e. continuous and a.e. nonzero on $(\alpha, \beta)$, $\varphi'$ is a.e. continuous on
  $(\alpha, \beta)$.
* `Papers.arxiv_2502_12679.exists_unbounded_outside_image_changeOfVariable`: Remark `\label{R4}` —
  concrete witness of Theorem `\label{T2}` with $f$ unbounded on $I = [0, 1]$ outside its
  interval of integration $J = [0, 1/2]$.
* `Papers.arxiv_2502_12679.not_exists_pompeiu_substitution`: Remark `\label{R6}` — a strictly
  increasing differentiable map $\varphi : [0, 1] \to [0, 1]$ whose bounded derivative vanishes on
  a dense subset (a Pompeiu derivative) cannot serve as a substitution map with
  $(f \circ \varphi)\varphi'$ almost everywhere continuous when $f$ is Riemann integrable and
  a.e. nonzero.
-/

open MeasureTheory Filter Topology Set

namespace Papers.arxiv_2502_12679

private lemma ae_ne_point (c : ℝ) : ∀ᵐ x ∂volume, x ≠ c := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ x ≠ c} = {c} := by
    ext x
    simp
  rw [hset]
  exact measure_singleton c

private lemma isRiemannIntegrableOn_of_bdd_ae_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x ∈ Icc a b, |f x| ≤ C)
    (hc : ∀ᵐ x ∂volume, x ∈ Ioo a b → ContinuousAt f x) :
    IsRiemannIntegrableOn f a b := by
  obtain ⟨C, hC⟩ := hb
  let g : ℝ → ℝ := (Icc a b).indicator f
  have hg : IsRiemannIntegrableOn g a b := by
    refine isRiemannIntegrableOn_of_bdd_ae_continuousAt ⟨max C 0, fun x hx ↦ ?_⟩ ?_
    · simpa [g, indicator_of_mem hx] using (hC x hx).trans (le_max_left C 0)
    · filter_upwards [hc, ae_ne_point a, ae_ne_point b] with x hcx hxa hxb
      by_cases hx_mem : x ∈ Icc a b
      · have hx_Ioo : x ∈ Ioo a b :=
          ⟨lt_of_le_of_ne hx_mem.1 (Ne.symm hxa), lt_of_le_of_ne hx_mem.2 hxb⟩
        exact (hcx hx_Ioo).congr (by
          filter_upwards [Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2] with y hy
          exact (indicator_of_mem (Ioo_subset_Icc_self hy) f).symm)
      · exact continuousAt_const.congr (by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx_mem] with y hy
          exact (indicator_of_notMem hy f).symm)
  exact hg.congr fun x hx ↦ indicator_of_mem hx f

public section

/-! ### Section 9, Example 1 -/

/-- Substitution map `φ(t) = t * sin(1 / t)` for `t ≠ 0` and `φ(0) = 0` from Example
`\label{E1}`. -/
noncomputable def example1Phi (t : ℝ) : ℝ :=
  if t = 0 then 0 else t * Real.sin (1 / t)

private lemma continuous_example1Phi : Continuous example1Phi := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have h0 : example1Phi 0 = 0 := by simp [example1Phi]
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    rw [h0, Real.dist_eq, sub_zero]
    rw [Real.dist_eq, sub_zero] at hs
    dsimp only [example1Phi]
    split_ifs with hs0
    · simpa using hε
    · calc |s * Real.sin (1 / s)|
          = |s| * |Real.sin (1 / s)| := abs_mul _ _
        _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |s| := mul_one _
        _ < ε := hs
  · have hev : example1Phi =ᶠ[𝓝 t] fun s ↦ s * Real.sin (1 / s) := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      simp [example1Phi, hs]
    refine ContinuousAt.congr_of_eventuallyEq ?_ hev
    exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div continuousAt_id ht))

private lemma hasDerivAt_example1Phi {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt example1Phi (Real.sin (1 / t) - (1 / t) * Real.cos (1 / t)) t := by
  have hev : example1Phi =ᶠ[𝓝 t] fun s ↦ s * Real.sin (1 / s) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    simp [example1Phi, hs]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hid_t : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
    simpa using hid_t.fun_inv ht
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s))
      (Real.cos (1 / t) * (-1 / t ^ 2)) t :=
    (Real.hasDerivAt_sin (1 / t)).comp t hinv
  have hmul : HasDerivAt (fun s : ℝ ↦ s * Real.sin (1 / s))
      (1 * Real.sin (1 / t) + t * (Real.cos (1 / t) * (-1 / t ^ 2))) t :=
    hid_t.mul hsin
  convert hmul using 1
  field_simp [ht]
  ring

/-- In Example `\label{E1}`, `deriv example1Phi` is unbounded on `[0, 2 / π]` and therefore not
Riemann integrable on `[0, 2 / π]`. -/
theorem not_isRiemannIntegrableOn_example1_deriv :
    ¬ IsRiemannIntegrableOn (deriv example1Phi) 0 (2 / Real.pi) := by
  intro hint
  have hpos : (0 : ℝ) < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  obtain ⟨M, _, hM⟩ := hint.exists_bound_Icc hpos
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (2 * Real.pi))
  let t : ℝ := 1 / (2 * Real.pi * ((k : ℝ) + 1))
  have ht_pos : 0 < t := by
    dsimp [t]
    have : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have ht_le : t ≤ 2 / Real.pi := by
    dsimp [t]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_div_iff₀ (by positivity) hpi]
    nlinarith
  have hd_eq : deriv example1Phi t = - (2 * Real.pi * ((k : ℝ) + 1)) := by
    rw [(hasDerivAt_example1Phi ht_pos.ne').deriv]
    have hinv : 1 / t = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [t]
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [hinv, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]
    push_cast
    ring
  have hbd := hM t ⟨ht_pos.le, ht_le⟩
  rw [hd_eq, abs_neg, abs_of_pos (by
    have : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity)] at hbd
  have h1 : M < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hk
  nlinarith [Real.pi_pos]

/-- **Example `\label{E1}`**: for `f(x) = x ^ 3` and `φ(t) = t * sin(1 / t)` (`φ(0) = 0`) on
`[0, 2 / π]`, the product `(φ t) ^ 3 * deriv φ t` is Riemann integrable on `[0, 2 / π]` and
`∫ x in 0..(2 / π), x ^ 3 = ∫ t in 0..(2 / π), (φ t) ^ 3 * deriv φ t = 4 / π ^ 4`. -/
theorem example1_integral :
    IsRiemannIntegrableOn (fun t ↦ (example1Phi t) ^ 3 * deriv example1Phi t) 0 (2 / Real.pi) ∧
      ∫ x in (0 : ℝ)..(2 / Real.pi), x ^ 3 =
        ∫ t in (0 : ℝ)..(2 / Real.pi), (example1Phi t) ^ 3 * deriv example1Phi t ∧
      ∫ t in (0 : ℝ)..(2 / Real.pi), (example1Phi t) ^ 3 * deriv example1Phi t =
        4 / Real.pi ^ 4 := by
  have hpos : (0 : ℝ) < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  have h2pi_le1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.two_le_pi]
  have hprod : IsRiemannIntegrableOn
      (fun t ↦ (example1Phi t) ^ 3 * deriv example1Phi t)
      0 (2 / Real.pi) := by
    refine isRiemannIntegrableOn_of_bdd_ae_Ioo ⟨2, ?_⟩ ?_
    · intro t ht
      by_cases ht0 : t = 0
      · simp [ht0, example1Phi]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have ht_le1 : t ≤ 1 := ht.2.trans h2pi_le1
        have hphi_eq : example1Phi t = t * Real.sin (1 / t) := ite_eq_right ht0
        rw [hphi_eq, (hasDerivAt_example1Phi ht0).deriv, abs_mul]
        have h1 : |(t * Real.sin (1 / t)) ^ 3| ≤ t ^ 3 := by
          rw [abs_pow, abs_mul, abs_of_pos ht_pos]
          have : t * |Real.sin (1 / t)| ≤ t := by
            nlinarith [Real.abs_sin_le_one (1 / t), ht_pos]
          exact pow_le_pow_left₀ (by positivity) this 3
        have h2 : |Real.sin (1 / t) - (1 / t) * Real.cos (1 / t)| ≤ 1 + 1 / t := by
          calc |Real.sin (1 / t) - (1 / t) * Real.cos (1 / t)|
              ≤ |Real.sin (1 / t)| + |(1 / t) * Real.cos (1 / t)| := abs_sub _ _
            _ ≤ 1 + (1 / t) * 1 := by
                rw [abs_mul, abs_of_pos (one_div_pos.mpr ht_pos)]
                exact add_le_add (Real.abs_sin_le_one _)
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                    (one_div_nonneg.mpr ht_pos.le))
            _ = 1 + 1 / t := by ring
        have hpow3 : t ^ 3 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
        have hpow2 : t ^ 2 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
        calc |(t * Real.sin (1 / t)) ^ 3| * |Real.sin (1 / t) - (1 / t) * Real.cos (1 / t)|
            ≤ t ^ 3 * (1 + 1 / t) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = t ^ 3 + t ^ 2 := by field_simp [ht0]
          _ ≤ 1 + 1 := add_le_add hpow3 hpow2
          _ = 2 := by norm_num
    · refine Eventually.of_forall fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd_eq : deriv example1Phi =ᶠ[𝓝 t]
          fun s ↦ Real.sin (1 / s) - (1 / s) * Real.cos (1 / s) := by
        filter_upwards [eventually_ne_nhds ht0] with s hs
        exact (hasDerivAt_example1Phi hs).deriv
      have hd_cont : ContinuousAt (deriv example1Phi) t := by
        refine ContinuousAt.congr_of_eventuallyEq ?_ hd_eq
        exact (Real.continuous_sin.continuousAt.comp
          (continuousAt_const.div continuousAt_id ht0)).sub
          ((continuousAt_const.div continuousAt_id ht0).mul
            (Real.continuous_cos.continuousAt.comp
              (continuousAt_const.div continuousAt_id ht0)))
      exact ((continuous_example1Phi.continuousAt).pow 3).mul hd_cont
  have hid : ∫ x in (0 : ℝ)..(2 / Real.pi), x ^ 3 =
      ∫ t in (0 : ℝ)..(2 / Real.pi), (example1Phi t) ^ 3 * deriv example1Phi t := by
    have hphi0 : example1Phi 0 = 0 := by simp [example1Phi]
    have hphi_end : example1Phi (2 / Real.pi) = 2 / Real.pi := by
      simp [example1Phi, hpos.ne']
    have hf_cont : Continuous (fun x : ℝ ↦ x ^ 3) := continuous_pow 3
    have hcov := changeOfVariable_of_ae_continuousAt_deriv (I := univ) (f := fun x : ℝ ↦ x ^ 3)
      hpos.le (fun _ _ _ _ _ ↦ isRiemannIntegrableOn_of_continuousOn hf_cont.continuousOn)
      continuous_example1Phi.continuousOn (mapsTo_univ _ _)
      (fun t ht ↦ (hasDerivAt_example1Phi ht.1.ne').differentiableAt.differentiableWithinAt)
      (Eventually.of_forall fun t ht ↦ by
        have ht0 : t ≠ 0 := ht.1.ne'
        have hd_eq : deriv example1Phi =ᶠ[𝓝 t]
            fun s ↦ Real.sin (1 / s) - (1 / s) * Real.cos (1 / s) := by
          filter_upwards [eventually_ne_nhds ht0] with s hs
          exact (hasDerivAt_example1Phi hs).deriv
        exact ContinuousAt.congr_of_eventuallyEq
          ((Real.continuous_sin.continuousAt.comp
            (continuousAt_const.div continuousAt_id ht0)).sub
            ((continuousAt_const.div continuousAt_id ht0).mul
              (Real.continuous_cos.continuousAt.comp
                (continuousAt_const.div continuousAt_id ht0)))) hd_eq)
      hprod
    rwa [hphi0, hphi_end] at hcov
  have hval : ∫ x in (0 : ℝ)..(2 / Real.pi), x ^ 3 = 4 / Real.pi ^ 4 := by
    rw [integral_pow]
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  exact ⟨hprod, hid, hid.symm.trans hval⟩

/-! ### Section 9, Example 2 -/

/-- In Example `\label{E2}`, `deriv Real.sqrt` is unbounded on `[0, 1]` and therefore not Riemann
integrable on `[0, 1]`. -/
theorem not_isRiemannIntegrableOn_example2_deriv :
    ¬ IsRiemannIntegrableOn (deriv Real.sqrt) 0 1 := by
  intro hint
  obtain ⟨M, _, hM⟩ := hint.exists_bound_Icc zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
  let t : ℝ := 1 / (((k : ℝ) + 1) ^ 2)
  have ht_pos : 0 < t := by
    dsimp [t]
    have : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have ht_le : t ≤ 1 := by
    dsimp [t]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_one (by positivity)]
    nlinarith
  have hd_eq : deriv Real.sqrt t = ((k : ℝ) + 1) / 2 := by
    rw [(Real.hasDerivAt_sqrt ht_pos.ne').deriv]
    dsimp [t]
    have hk1 : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hk1.le]
    field_simp [hk1.ne']
  have hbd := hM t ⟨ht_pos.le, ht_le⟩
  rw [hd_eq, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])] at hbd
  linarith

/-- **Example `\label{E2}`**: for `f(x) = x / (x ^ 4 + 1)` and `φ(t) = √t` on `[0, 1]`,
`∫ x in 0..1, x / (x ^ 4 + 1) = ∫ t in 0..1, (√t / ((√t) ^ 4 + 1)) * deriv √t = π / 8`. -/
theorem example2_integral :
    IsRiemannIntegrableOn
        (fun t ↦ (Real.sqrt t / ((Real.sqrt t) ^ 4 + 1)) * deriv Real.sqrt t) 0 1 ∧
      ∫ x in (0 : ℝ)..1, x / (x ^ 4 + 1) =
        ∫ t in (0 : ℝ)..1, (Real.sqrt t / ((Real.sqrt t) ^ 4 + 1)) * deriv Real.sqrt t ∧
      ∫ x in (0 : ℝ)..1, x / (x ^ 4 + 1) = Real.pi / 8 := by
  have heq_Ioo : ∀ t : ℝ, 0 < t →
      (Real.sqrt t / ((Real.sqrt t) ^ 4 + 1)) * deriv Real.sqrt t =
        (1 / 2 : ℝ) * (1 / (t ^ 2 + 1)) := by
    intro t ht
    rw [(Real.hasDerivAt_sqrt ht.ne').deriv]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hpow4 : Real.sqrt t ^ 4 = t ^ 2 := by
      calc Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 := by ring
        _ = t ^ 2 := by rw [hsq]
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [hpow4]
    field_simp [hsqrt_ne]
  have hprod : IsRiemannIntegrableOn
      (fun t ↦ (Real.sqrt t / ((Real.sqrt t) ^ 4 + 1)) * deriv Real.sqrt t) 0 1 := by
    refine isRiemannIntegrableOn_of_bdd_ae_Ioo ⟨1 / 2, ?_⟩ ?_
    · intro t ht
      rcases ht.1.eq_or_lt with rfl | hgt
      · simp
      · rw [heq_Ioo t hgt, abs_of_pos (by positivity)]
        have : 1 ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg t]
        have : 1 / (t ^ 2 + 1) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith
    · refine Eventually.of_forall fun t ht ↦ ?_
      have hev : (fun s ↦ (Real.sqrt s / ((Real.sqrt s) ^ 4 + 1)) * deriv Real.sqrt s) =ᶠ[𝓝 t]
          fun s ↦ (1 / 2 : ℝ) * (1 / (s ^ 2 + 1)) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact heq_Ioo s hs
      refine ContinuousAt.congr_of_eventuallyEq ?_ hev
      exact continuousAt_const.mul (continuousAt_const.div
        ((continuousAt_id.pow 2).add continuousAt_const) (by positivity))
  have hf_int : IsRiemannIntegrableOn (fun x : ℝ ↦ x / (x ^ 4 + 1)) 0 1 :=
    isRiemannIntegrableOn_of_continuousOn
      (continuous_id.div ((continuous_pow 4).add continuous_const)
        fun (x : ℝ) ↦ (by positivity : x ^ 4 + 1 ≠ 0)).continuousOn
  have hid : ∫ x in (0 : ℝ)..1, x / (x ^ 4 + 1) =
      ∫ t in (0 : ℝ)..1, (Real.sqrt t / ((Real.sqrt t) ^ 4 + 1)) * deriv Real.sqrt t :=
    changeOfVariable_Icc zero_le_one zero_le_one hf_int Real.continuous_sqrt.continuousOn
      (fun t ht ↦ ⟨Real.sqrt_nonneg t, Real.sqrt_le_one.mpr ht.2⟩)
      (fun t ht ↦ (Real.hasDerivAt_sqrt ht.1.ne').differentiableAt.differentiableWithinAt)
      Real.sqrt_zero Real.sqrt_one hprod
  have hval : ∫ x in (0 : ℝ)..1, x / (x ^ 4 + 1) = Real.pi / 8 := by
    rw [hid]
    have hcongr : EqOn (fun t ↦ (Real.sqrt t / ((Real.sqrt t) ^ 4 + 1)) * deriv Real.sqrt t)
        (fun t ↦ (1 / 2 : ℝ) * (1 / (t ^ 2 + 1))) (uIoc 0 1) := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact heq_Ioo t ht.1
    have hinv_eq : (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) = fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := by
      ext x
      rw [one_div, add_comm]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
      intervalIntegral.integral_const_mul, hinv_eq, integral_inv_one_add_sq]
    simp only [Real.arctan_one, Real.arctan_zero, sub_zero]
    ring
  exact ⟨hprod, hid, hval⟩

/-! ### Section 9, Example 3 -/

/-- **Example `\label{E3}`**: `1 / (x ^ 2 + 1)` is improper Riemann integrable on `(-∞, +∞)` with
improper Riemann integral `π`, established via `φ(θ) = tan θ` on `(-π / 2, π / 2)` and Corollary
`\label{C3}` (`changeOfVariable_improperRiemannIntegral`). -/
theorem example3_improperRiemannIntegral :
    HasImproperRiemannIntegralOn (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) ⊥ ⊤ Real.pi := by
  have h_ex : ∃ L₁ : ℝ, HasImproperRiemannIntegralOn (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) ⊥ ⊤ L₁ := by
    have hinv_eq : (fun x : ℝ ↦ 1 / (x ^ 2 + 1)) = fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := by
      ext x
      rw [one_div, add_comm]
    refine ⟨Real.pi, fun _ _ _ _ _ ↦ isRiemannIntegrableOn_of_continuousOn
      (continuous_const.div ((continuous_pow 2).add continuous_const)
        fun (x : ℝ) ↦ (by positivity : x ^ 2 + 1 ≠ 0)).continuousOn, ?_⟩
    have heq : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, 1 / (x ^ 2 + 1)) =
        fun p : ℝ × ℝ ↦ Real.arctan p.2 - Real.arctan p.1 := by
      ext p
      rw [hinv_eq, integral_inv_one_add_sq]
    rw [heq]
    have hcomap_bot : comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] (⊥ : EReal)) = atBot := by
      refine le_antisymm ?_ ?_
      · rw [le_def]
        intro s hs
        rw [mem_comap]
        obtain ⟨a, ha⟩ := mem_atBot_sets.mp hs
        refine ⟨Iio (a : EReal), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (EReal.bot_lt_coe a)),
          fun x hx ↦ ha x (EReal.coe_lt_coe_iff.mp hx).le⟩
      · rw [← tendsto_id', tendsto_comap_iff, tendsto_nhdsWithin_iff]
        refine ⟨tendsto_order.mpr ⟨fun _ h ↦ False.elim (not_lt_bot h), fun y hy ↦ ?_⟩,
          Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _⟩
        by_cases hy_top : y = ⊤
        · subst hy_top
          exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
        · have hy_coe : (y.toReal : EReal) = y := EReal.coe_toReal hy_top hy.ne'
          rw [← hy_coe]
          exact (eventually_lt_atBot y.toReal).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h
    have hcomap_top : comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] (⊤ : EReal)) = atTop := by
      refine le_antisymm ?_ ?_
      · rw [le_def]
        intro s hs
        rw [mem_comap]
        obtain ⟨a, ha⟩ := mem_atTop_sets.mp hs
        refine ⟨Ioi (a : EReal), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (EReal.coe_lt_top a)),
          fun x hx ↦ ha x (EReal.coe_lt_coe_iff.mp hx).le⟩
      · rw [← tendsto_id', tendsto_comap_iff, tendsto_nhdsWithin_iff]
        refine ⟨tendsto_order.mpr ⟨fun y hy ↦ ?_, fun _ h ↦ False.elim (not_top_lt h)⟩,
          Eventually.of_forall fun _ ↦ EReal.coe_lt_top _⟩
        by_cases hy_bot : y = ⊥
        · subst hy_bot
          exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
        · have hy_coe : (y.toReal : EReal) = y := EReal.coe_toReal hy.ne hy_bot
          rw [← hy_coe]
          exact (eventually_gt_atTop y.toReal).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h
    rw [hcomap_bot, hcomap_top]
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ Real.arctan p.2) (atBot ×ˢ atTop) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_snd
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ Real.arctan p.1) (atBot ×ˢ atTop) (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_fst
    convert h1.sub h2 using 2
    ring
  obtain ⟨L₁, hL₁⟩ := h_ex
  have hpi2 : ((-Real.pi / 2 : ℝ) : EReal) < ((Real.pi / 2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith [Real.pi_pos])
  have htan_id : ∀ θ : ℝ, Real.cos θ ≠ 0 →
      (1 / ((Real.tan θ) ^ 2 + 1)) * deriv Real.tan θ = 1 := by
    intro θ hcos
    rw [(Real.hasDerivAt_tan hcos).deriv, Real.tan_eq_sin_div_cos]
    have hpyth := Real.cos_sq_add_sin_sq θ
    field_simp [hcos]
    linarith
  have hprod_proper : IsRiemannIntegrableOn
      (fun θ ↦ (1 / ((Real.tan θ) ^ 2 + 1)) * deriv Real.tan θ) (-Real.pi / 2) (Real.pi / 2) := by
    refine isRiemannIntegrableOn_of_bdd_ae_Ioo ⟨1, ?_⟩ ?_
    · intro θ hθ
      rcases hθ.1.eq_or_lt with rfl | hgt
      · simp [neg_div, Real.cos_neg, Real.cos_pi_div_two]
      · rcases hθ.2.eq_or_lt with rfl | hlt
        · simp [Real.cos_pi_div_two]
        · have hcos : Real.cos θ ≠ 0 :=
            (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
          rw [htan_id θ hcos, abs_one]
    · refine Eventually.of_forall fun θ hθ ↦ ?_
      have hev : (fun s ↦ (1 / ((Real.tan s) ^ 2 + 1)) * deriv Real.tan s) =ᶠ[𝓝 θ] fun _ ↦ 1 := by
        filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with s hs
        exact htan_id s (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne'
      exact continuousAt_const.congr_of_eventuallyEq hev
  have hprod_imp : HasImproperRiemannIntegralOn
      (fun θ ↦ (1 / ((Real.tan θ) ^ 2 + 1)) * deriv Real.tan θ)
      ((-Real.pi / 2 : ℝ) : EReal) ((Real.pi / 2 : ℝ) : EReal) Real.pi := by
    have h1 := hasImproperRiemannIntegralOn_of_isRiemannIntegrableOn
      (by linarith [Real.pi_pos]) hprod_proper
    have hval : ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (1 / ((Real.tan θ) ^ 2 + 1)) * deriv Real.tan θ = Real.pi := by
      have hcongr : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi / 2) (Real.pi / 2) →
          (1 / ((Real.tan θ) ^ 2 + 1)) * deriv Real.tan θ = 1 := by
        filter_upwards [ae_ne_point (Real.pi / 2)] with θ hne hθ
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        exact htan_id θ (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 hne⟩).ne'
      rw [intervalIntegral.integral_congr_ae hcongr,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rwa [hval] at h1
  have hL₁_eq : L₁ = Real.pi :=
    changeOfVariable_improperRiemannIntegral bot_lt_top hpi2
      (fun θ hθ ↦ by
        rw [mem_erealIoo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hθ
        have hcos : Real.cos θ ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne'
        exact (Real.differentiableAt_tan.mpr hcos).differentiableWithinAt)
      (fun _ _ ↦ ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩)
      (by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _⟩
        have hcomap_eq : comap (fun t : ℝ ↦ (t : EReal)) (𝓝[>] ((-Real.pi / 2 : ℝ) : EReal)) =
            𝓝[>] (-Real.pi / 2) := by
          ext s
          simp only [mem_comap, mem_nhdsWithin]
          constructor
          · rintro ⟨t, ⟨u, hu_open, hu_mem, hu_sub⟩, hsub⟩
            refine ⟨(fun x : ℝ ↦ (x : EReal)) ⁻¹' u,
              hu_open.preimage (EReal.continuous_coe_iff.mpr continuous_id), hu_mem, fun x hx ↦ ?_⟩
            apply hsub
            exact hu_sub ⟨hx.1, EReal.coe_lt_coe_iff.mpr hx.2⟩
          · rintro ⟨u, hu_open, hu_mem, hsub⟩
            have hopen_e : IsOpen ((fun x : ℝ ↦ (x : EReal)) '' u) :=
              EReal.isOpenEmbedding_coe.isOpenMap u hu_open
            refine ⟨((fun x : ℝ ↦ (x : EReal)) '' u) ∩ Ioi ((-Real.pi / 2 : ℝ) : EReal),
              ⟨_, hopen_e, mem_image_of_mem _ hu_mem, Subset.rfl⟩, fun x hx ↦ ?_⟩
            obtain ⟨z, hz, hzeq⟩ := hx.1
            rw [EReal.coe_eq_coe_iff.mp hzeq] at hz
            exact hsub ⟨hz, EReal.coe_lt_coe_iff.mp hx.2⟩
        rw [hcomap_eq, tendsto_order]
        refine ⟨fun _ h ↦ False.elim (not_lt_bot h), fun y hy ↦ ?_⟩
        by_cases hy_top : y = ⊤
        · subst hy_top; exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
        · have hy_coe : (y.toReal : EReal) = y := EReal.coe_toReal hy_top hy.ne'
          rw [← hy_coe]
          have htan_bot : Tendsto Real.tan (𝓝[>] (-Real.pi / 2)) atBot := by
            simpa [neg_div] using Real.tendsto_tan_neg_pi_div_two
          exact (htan_bot.eventually
            (eventually_lt_atBot y.toReal)).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h)
      (by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun _ ↦ EReal.coe_lt_top _⟩
        have hcomap_eq : comap (fun t : ℝ ↦ (t : EReal)) (𝓝[<] ((Real.pi / 2 : ℝ) : EReal)) =
            𝓝[<] (Real.pi / 2) := by
          ext s
          simp only [mem_comap, mem_nhdsWithin]
          constructor
          · rintro ⟨t, ⟨u, hu_open, hu_mem, hu_sub⟩, hsub⟩
            refine ⟨(fun x : ℝ ↦ (x : EReal)) ⁻¹' u,
              hu_open.preimage (EReal.continuous_coe_iff.mpr continuous_id), hu_mem, fun x hx ↦ ?_⟩
            apply hsub
            exact hu_sub ⟨hx.1, EReal.coe_lt_coe_iff.mpr hx.2⟩
          · rintro ⟨u, hu_open, hu_mem, hsub⟩
            have hopen_e : IsOpen ((fun x : ℝ ↦ (x : EReal)) '' u) :=
              EReal.isOpenEmbedding_coe.isOpenMap u hu_open
            refine ⟨((fun x : ℝ ↦ (x : EReal)) '' u) ∩ Iio ((Real.pi / 2 : ℝ) : EReal),
              ⟨_, hopen_e, mem_image_of_mem _ hu_mem, Subset.rfl⟩, fun x hx ↦ ?_⟩
            obtain ⟨z, hz, hzeq⟩ := hx.1
            rw [EReal.coe_eq_coe_iff.mp hzeq] at hz
            exact hsub ⟨hz, EReal.coe_lt_coe_iff.mp hx.2⟩
        rw [hcomap_eq, tendsto_order]
        refine ⟨fun y hy ↦ ?_, fun _ h ↦ False.elim (not_top_lt h)⟩
        by_cases hy_bot : y = ⊥
        · subst hy_bot; exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
        · have hy_coe : (y.toReal : EReal) = y := EReal.coe_toReal hy.ne hy_bot
          rw [← hy_coe]
          exact (Real.tendsto_tan_pi_div_two.eventually
            (eventually_gt_atTop y.toReal)).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h)
      hL₁ hprod_imp
  rwa [hL₁_eq] at hL₁

/-! ### Section 10, Remarks (`\label{R1}`–`\label{R6}`) -/

/-- Cumulative pointwise maximum `g_n(x) = max(f_0(x), ..., f_n(x))` of a sequence of functions
(Remark `\label{R1}`). -/
noncomputable def cumMaxApprox (seq : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ fun k ↦ seq k x

/-- **Remark `\label{R1}`**: taking cumulative maxima `g_n = max(f_0, ..., f_n)` of continuous
lower approximants `0 ≤ f_n ≤ f` produces a monotone increasing sequence of continuous functions
sandwiched between `f_n` and `f`. -/
theorem cumMaxApprox_monotone_and_sandwiched {f : ℝ → ℝ} {seq : ℕ → ℝ → ℝ} {a b : ℝ}
    (hcont : ∀ k : ℕ, ContinuousOn (seq k) (Icc a b))
    (hnn : ∀ k : ℕ, ∀ x ∈ Icc a b, 0 ≤ seq k x)
    (hle : ∀ k : ℕ, ∀ x ∈ Icc a b, seq k x ≤ f x) :
    (∀ n : ℕ, ContinuousOn (cumMaxApprox seq n) (Icc a b)) ∧
      (∀ n : ℕ, ∀ x ∈ Icc a b, 0 ≤ cumMaxApprox seq n x) ∧
      (∀ n : ℕ, ∀ x ∈ Icc a b, cumMaxApprox seq n x ≤ cumMaxApprox seq (n + 1) x) ∧
      (∀ n : ℕ, ∀ x ∈ Icc a b, seq n x ≤ cumMaxApprox seq n x ∧ cumMaxApprox seq n x ≤ f x) := by
  refine ⟨fun n ↦ ?_, fun n x hx ↦ ?_, fun n x _ ↦ ?_, fun n x hx ↦ ⟨?_, ?_⟩⟩
  · exact (ContinuousOn.finset_sup' _ fun k _ ↦ hcont k).congr fun _ _ ↦
      (Finset.sup'_apply _ _ _).symm
  · exact (hnn 0 x hx).trans (Finset.le_sup' (fun k ↦ seq k x)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  · exact Finset.sup'_mono (f := fun k ↦ seq k x) (Finset.range_mono (Nat.le_succ _)) _
  · exact Finset.le_sup' (fun k ↦ seq k x) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  · exact Finset.sup'_le _ _ fun k _ ↦ hle k x hx

/-- **Remark `\label{R2}`**: splitting `deriv φ = (deriv φ)⁺ - (deriv φ)⁻` decomposes
`(g_n ∘ φ) * deriv φ` as the difference of two monotone increasing non-negative sequences
`(g_n ∘ φ) * (deriv φ)⁺` and `(g_n ∘ φ) * (deriv φ)⁻`. -/
theorem monotone_decomp_deriv_mul_comp {φ : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hgnn : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ g n x)
    (hgmono : ∀ n : ℕ, ∀ x : ℝ, g n x ≤ g (n + 1) x) :
    let dpos : ℝ → ℝ := fun t ↦ max (deriv φ t) 0
    let dneg : ℝ → ℝ := fun t ↦ max (-deriv φ t) 0
    (∀ n t, g n (φ t) * deriv φ t = g n (φ t) * dpos t - g n (φ t) * dneg t) ∧
      (∀ n t, 0 ≤ g n (φ t) * dpos t ∧ g n (φ t) * dpos t ≤ g (n + 1) (φ t) * dpos t) ∧
      (∀ n t, 0 ≤ g n (φ t) * dneg t ∧ g n (φ t) * dneg t ≤ g (n + 1) (φ t) * dneg t) := by
  intro dpos dneg
  refine ⟨fun n t ↦ ?_, fun n t ↦ ⟨?_, ?_⟩, fun n t ↦ ⟨?_, ?_⟩⟩
  · dsimp only [dpos, dneg]
    rcases le_total (deriv φ t) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · exact mul_nonneg (hgnn n (φ t)) (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_right (hgmono n (φ t)) (le_max_right _ _)
  · exact mul_nonneg (hgnn n (φ t)) (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_right (hgmono n (φ t)) (le_max_right _ _)

/-- **Remark `\label{R3}`**: if `(f ∘ φ) * deriv φ` is Riemann integrable on `[α, β]` (`α < β`)
and `f ∘ φ` is almost everywhere continuous and almost everywhere nonzero on `(α, β)`, then
`deriv φ` is almost everywhere continuous on `(α, β)`. -/
theorem ae_continuousAt_deriv_of_ae_continuousAt_comp_ne_zero {f φ : ℝ → ℝ} {α β : ℝ}
    (hαβ : α < β)
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β)
    (hcomp_cont : ∀ᵐ t ∂volume, t ∈ Ioo α β → ContinuousAt (fun s ↦ f (φ s)) t)
    (hcomp_ne : ∀ᵐ t ∂volume, t ∈ Ioo α β → f (φ t) ≠ 0) :
    ∀ᵐ t ∂volume, t ∈ Ioo α β → ContinuousAt (deriv φ) t := by
  filter_upwards [ae_continuousAt_Ioo_of_isRiemannIntegrableOn hαβ hprod,
    hcomp_cont, hcomp_ne] with t ht_prod ht_comp ht_ne ht_Ioo
  have hquot : ContinuousAt (fun s ↦ (f (φ s) * deriv φ s) / f (φ s)) t :=
    (ht_prod ht_Ioo).div (ht_comp ht_Ioo) (ht_ne ht_Ioo)
  have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ (f (φ s) * deriv φ s) / f (φ s) := by
    filter_upwards [(ht_comp ht_Ioo).eventually_ne (ht_ne ht_Ioo)] with s hs
    exact (mul_div_cancel_left₀ _ hs).symm
  exact hquot.congr_of_eventuallyEq hev

/-- **Remark `\label{R4}`**: concrete witness of Theorem `\label{T2}` where `f : [0, 1] → ℝ` is
unbounded on `[0, 1]` outside `J = [0, 1/2]` while `φ(t) = t / 2` maps `[0, 1]` onto `[0, 1/2]`
and `∫ x in 0..(1 / 2), f x = ∫ t in 0..1, f (φ t) * deriv φ t = 1 / 2`. -/
theorem exists_unbounded_outside_image_changeOfVariable :
    ∃ (f φ : ℝ → ℝ),
      (∀ M : ℝ, ∃ x ∈ Icc (0 : ℝ) 1, M < f x) ∧
      (∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → ContinuousWithinAt f (Icc 0 1) x) ∧
      IsRiemannIntegrableOn f (min (φ 0) (φ 1)) (max (φ 0) (φ 1)) ∧
      IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) 0 1 ∧
      ∫ x in (φ 0)..(φ 1), f x = ∫ t in (0 : ℝ)..1, f (φ t) * deriv φ t := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then 1 else 1 / (x - 1 / 2)
  let φ : ℝ → ℝ := fun t ↦ t / 2
  refine ⟨f, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    let N : ℝ := max M 1
    let x : ℝ := 1 / 2 + 1 / (2 * N)
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨x, ⟨by dsimp [x]; positivity, ?_⟩, ?_⟩
    · dsimp [x]
      have h2N : (2 : ℝ) ≤ 2 * N := by linarith [le_max_right M 1]
      have hdiv_le : 1 / (2 * N) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two h2N
      linarith
    · have hgt : ¬ x ≤ 1 / 2 := by
        dsimp [x]
        linarith [one_div_pos.mpr (by positivity : 0 < 2 * N)]
      dsimp only [f]
      rw [ite_eq_right hgt]
      have hsub : x - 1 / 2 = 1 / (2 * N) := by dsimp [x]; ring
      rw [hsub, one_div_one_div]
      linarith [le_max_left M 1]
  · filter_upwards [ae_ne_point (1 / 2)] with x hx_ne _
    by_cases hlt : x < 1 / 2
    · have hev : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact ite_eq_left hy.le
      exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
    · have hgt : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx_ne)
      have hev : f =ᶠ[𝓝 x] fun y ↦ 1 / (y - 1 / 2) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact ite_eq_right (not_le.mpr hy)
      exact ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hx_ne)).congr_of_eventuallyEq hev).continuousWithinAt
  · have hφ0 : φ 0 = 0 := by dsimp [φ]; norm_num
    have hφ1 : φ 1 = 1 / 2 := by dsimp [φ]
    rw [hφ0, hφ1, min_eq_left (by norm_num), max_eq_right (by norm_num)]
    exact (isRiemannIntegrableOn_const 1 0 (1 / 2)).congr fun x hx ↦
      (ite_eq_left hx.2).symm
  · have hd : ∀ t : ℝ, deriv φ t = 1 / 2 := fun t ↦ by
      have h1 : deriv (fun s : ℝ ↦ s / 2) t = 1 / 2 := by
        simp
      exact h1
    exact (isRiemannIntegrableOn_const (1 / 2) 0 1).congr fun t ht ↦ by
      have ht_le : φ t ≤ 1 / 2 := by
        dsimp [φ]
        linarith [ht.2]
      dsimp only [f]
      rw [ite_eq_left ht_le, hd t, one_mul]
  · have hφ0 : φ 0 = 0 := by dsimp [φ]; norm_num
    have hφ1 : φ 1 = 1 / 2 := by dsimp [φ]
    have hd : ∀ t : ℝ, deriv φ t = 1 / 2 := fun t ↦ by
      have h1 : deriv (fun s : ℝ ↦ s / 2) t = 1 / 2 := by
        simp
      exact h1
    rw [hφ0, hφ1]
    have h1 : ∫ x in (0 : ℝ)..(1 / 2), f x = ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx
        exact ite_eq_left hx.2
    have h2 : ∫ t in (0 : ℝ)..1, f (φ t) * deriv φ t = ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have ht_le : φ t ≤ 1 / 2 := by
          dsimp [φ]
          linarith [ht.2]
        dsimp only [f]
        rw [ite_eq_left ht_le, hd t, one_mul]
    rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_const]
    norm_num

/-- **Remark `\label{R6}`**: if `φ : [0, 1] → [0, 1]` is differentiable on `[0, 1]` with `φ 0 = 0`,
`φ 1 = 1`, and bounded derivative `deriv φ` vanishing on a dense subset `D ⊆ [0, 1]` (a Pompeiu
derivative), and `f : ℝ → ℝ` is Riemann integrable on `[0, 1]` with `f x ≠ 0` almost everywhere on
`[0, 1]`, then `(f ∘ φ) * deriv φ` cannot be almost everywhere continuous on `(0, 1)` (and in
particular cannot be Riemann integrable on `[0, 1]`). -/
theorem not_exists_pompeiu_substitution {f φ : ℝ → ℝ} {D : Set ℝ}
    (hφ_maps : MapsTo φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hφ_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ t)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hφ'_bdd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |deriv φ t| ≤ M)
    (hD_dense : Icc (0 : ℝ) 1 ⊆ closure D)
    (hD_zero : ∀ t ∈ D, deriv φ t = 0)
    (hf_int : IsRiemannIntegrableOn f 0 1)
    (hf_ne : ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → f x ≠ 0) :
    ¬ (∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → ContinuousAt (fun s ↦ f (φ s) * deriv φ s) t) := by
  intro hprod_ae
  let Z : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | f x = 0}
  have hZ_null : volume Z = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hf_ne)
    exact Classical.not_imp.mpr ⟨hx.1, not_not.mpr hx.2⟩
  let N : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousAt f x}
  have hN_null : volume N = 0 := by
    have hsub : N ⊆ {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousAt f x} ∪ ({0, 1} : Set ℝ) := by
      rintro x ⟨hx, hnc⟩
      rcases hx.1.eq_or_lt with rfl | hgt
      · exact Or.inr (Or.inl rfl)
      · rcases hx.2.eq_or_lt with rfl | hlt
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨⟨hgt, hlt⟩, hnc⟩
    refine measure_mono_null hsub (measure_union_null ?_
      (measure_union_null (measure_singleton 0) (measure_singleton 1)))
    convert (ae_iff.mp (ae_continuousAt_Ioo_of_isRiemannIntegrableOn zero_lt_one hf_int)) using 2
    ext x
    simp only [mem_ofPred_eq, not_imp]
  let M : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | φ t ∈ Z ∪ N}
  have hφM_null : volume (φ '' M) = 0 :=
    measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) (measure_union_null hZ_null hN_null)
  have hφ'_M : ∀ᵐ t ∂volume, t ∈ M → deriv φ t = 0 :=
    ae_deriv_eq_zero_of_differentiableAt_of_image_null
      (fun t ht ↦ hφ_diff t (Ioo_subset_Icc_self ht.1)) hφM_null
  have hae_zero : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → deriv φ t = 0 := by
    filter_upwards [hprod_ae, hφ'_M] with t ht_prod htM ht_Ioo
    by_cases hbad : φ t ∈ Z ∪ N
    · exact htM ⟨ht_Ioo, hbad⟩
    · have hφt_Icc : φ t ∈ Icc (0 : ℝ) 1 := hφ_maps (Ioo_subset_Icc_self ht_Ioo)
      have hf_ne0 : f (φ t) ≠ 0 := fun h0 ↦ hbad (Or.inl ⟨hφt_Icc, h0⟩)
      have hf_cont : ContinuousAt f (φ t) := by
        by_contra hnc; exact hbad (Or.inr ⟨hφt_Icc, hnc⟩)
      have hfφ_cont : ContinuousAt (fun s ↦ f (φ s)) t :=
        hf_cont.comp (hφ_diff t (Ioo_subset_Icc_self ht_Ioo)).continuousAt
      have hquot : ContinuousAt (fun s ↦ (f (φ s) * deriv φ s) / f (φ s)) t :=
        (ht_prod ht_Ioo).div hfφ_cont hf_ne0
      have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ (f (φ s) * deriv φ s) / f (φ s) := by
        filter_upwards [hfφ_cont.eventually_ne hf_ne0] with s hs
        exact (mul_div_cancel_left₀ _ hs).symm
      have hd_cont : ContinuousAt (deriv φ) t := hquot.congr_of_eventuallyEq hev
      rw [Metric.continuousAt_iff] at hd_cont
      by_contra hd_ne
      obtain ⟨δ, hδ_pos, hδ⟩ := hd_cont (|deriv φ t|) (abs_pos.mpr hd_ne)
      have ht_clos : t ∈ closure D := hD_dense (Ioo_subset_Icc_self ht_Ioo)
      obtain ⟨d, hdD, hd_dist⟩ := Metric.mem_closure_iff.mp ht_clos δ hδ_pos
      have h1 := hδ (dist_comm t d ▸ hd_dist)
      rw [hD_zero d hdD, Real.dist_eq, zero_sub, abs_neg] at h1
      exact lt_irrefl _ h1
  obtain ⟨M, hM⟩ := hφ'_bdd
  have hd_meas : AEStronglyMeasurable (deriv φ) (volume.restrict (Icc 0 1)) :=
    (measurable_deriv φ).aestronglyMeasurable
  have hd_int : IntegrableOn (deriv φ) (Icc 0 1) volume := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Icc 0 1) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.mono' hd_meas ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht ↦ hM t ht
  have hd_within_int : IntegrableOn (derivWithin φ (Icc 0 1)) (Icc 0 1) volume := by
    refine hd_int.congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_point 0, ae_ne_point 1] with t h0 h1 ht
    have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    exact ((hφ_diff t ht).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)).symm
  have hftc := setIntegral_Icc_eq_sub_of_hasDerivWithinAt zero_le_one
    (fun t ht ↦ (hφ_diff t ht).differentiableWithinAt.hasDerivWithinAt) hd_within_int
  have hzero : ∫ t in Icc (0 : ℝ) 1, derivWithin φ (Icc 0 1) t = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_zero, ae_ne_point 0, ae_ne_point 1] with t ht0 h0 h1 ht_Icc
    have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht_Icc.1 (Ne.symm h0), lt_of_le_of_ne ht_Icc.2 h1⟩
    rw [((hφ_diff t ht_Icc).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht_Icc))]
    exact ht0 ht_Ioo
  linarith [hφ0, hφ1]

end

end Papers.arxiv_2502_12679

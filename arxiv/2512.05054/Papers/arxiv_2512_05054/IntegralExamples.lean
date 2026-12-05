module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Hybrid
   Nehari-Schauder type fixed point results and applications", arXiv:2512.05054,
   https://arxiv.org/abs/2512.05054. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05054.IntegralSystem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Section 3 Counterexamples, Power-Law Nonlinearities, and Concrete Witnesses

This module accompanies `Papers.arxiv_2512_05054.IntegralSystem` on `C(unitInterval, ℝ)` and
formalizes:
- **Counterexamples to literal `(H5)`**: explicit continuous kernels and nonlinearities on
  $C([0,1], \mathbb{R})$ satisfying all standing assumptions and `(H1)`--`(H5)` literally while
  refuting both the invariance $T_2(K_1 \times B_R) \subseteq B_R$ and the existence of a solution
  in $K_1 \times B_R$ (`exists_counterexample_literalH5_invariance_and_fixedPoint` for $g > 0$ and
  $R = 1/4$, and `exists_counterexample_literalH5_negative_g` for $R = 1$ with negative $g$).
- **Power-law nonlinearities (`Remark [Typical examples of function f]`)**: verification that
  $f(x, y) = |x|^p f_1(y)$ ($p > 1$, $f_1 > 0$ continuous) satisfies `(H2)`, `(H3)`, and `(H4)`
  (`powerLawNonlinearity`, `existsZeroRatioBoundH2_powerLawNonlinearity`,
  `hasInfinityRatioBoundH3_powerLawNonlinearity`, `hasStrictMonoRatioH4_powerLawNonlinearity`).
- **Concrete end-to-end witness**: an explicit non-degenerate Hammerstein system on
  `C(unitInterval, ℝ)` satisfying every hypothesis of `exists_solution_integralSystem` with a
  nontrivial positive fixed point $(u, v) = (1, 1/4) \in U_b$ (`exists_witness_integralSystem`).

## Main declarations

- `Papers.arxiv_2512_05054.exists_counterexample_literalH5_invariance_and_fixedPoint`
- `Papers.arxiv_2512_05054.exists_counterexample_literalH5_negative_g`
- `Papers.arxiv_2512_05054.powerLawNonlinearity`
- `Papers.arxiv_2512_05054.existsZeroRatioBoundH2_powerLawNonlinearity`
- `Papers.arxiv_2512_05054.hasInfinityRatioBoundH3_powerLawNonlinearity`
- `Papers.arxiv_2512_05054.hasStrictMonoRatioH4_powerLawNonlinearity`
- `Papers.arxiv_2512_05054.exists_witness_integralSystem`

## Source correspondence

Corresponds to Section 3 (`\section{Application}`) of `bjourdoc.tex`:
- Literal `(H5)` counterexamples (see `README.md#formalization-notes`):
  `exists_counterexample_literalH5_invariance_and_fixedPoint`,
  `exists_counterexample_literalH5_negative_g`.
- `Remark [Typical examples of function f]` (lines 856--865):
  `powerLawNonlinearity`, `existsZeroRatioBoundH2_powerLawNonlinearity`,
  `hasInfinityRatioBoundH3_powerLawNonlinearity`, `hasStrictMonoRatioH4_powerLawNonlinearity`.
- End-to-end witness for `exists_solution_integralSystem`: `exists_witness_integralSystem`.

## Formalization Notes

Documents the counterexamples to literal condition `(H5)` in Section 3 of `arXiv:2512.05054`; see
`README.md#formalization-notes` and `Papers.arxiv_2512_05054.IntegralSystem`.
-/

@[expose] public section

namespace Papers.arxiv_2512_05054

open Bornology Filter MeasureTheory Metric Set Topology

/-! ### Counterexamples to literal (H5) -/

section Counterexamples

private lemma volume_real_unitIcc_univ :
    (volume : Measure unitInterval).real (Set.univ : Set unitInterval) = 1 := by simp [Measure.real]

private lemma norm_one_unitIcc : ‖(1 : C(unitInterval, ℝ))‖ = 1 := by simp

private lemma kernelAlpha1_one : kernelAlpha1 (1 : C(unitInterval, ℝ)) = 1 :=
  le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨_, h⟩ ↦ h ▸ le_rfl)
    (apply_le_kernelAlpha1 1 0)

private lemma kernelAlpha2_one_zero_one : kernelAlpha2 (1 : C(unitInterval × unitInterval, ℝ)) 0 1 =
    1 := by
  have hsub01 : subintervalSet 0 1 = Set.univ := by
    ext t; exact ⟨fun _ ↦ Set.mem_univ t, fun _ ↦ t.2⟩
  simp [kernelAlpha2_def, hsub01]

private lemma kernelAlpha3_const (c : ℝ) :
    kernelAlpha3 (ContinuousMap.const (unitInterval × unitInterval) c) = c := by
  have hconst : (Set.range fun t : unitInterval ↦
      ∫ θ : unitInterval, ContinuousMap.const (unitInterval × unitInterval) c (t, θ)) = {c} := by
    ext y; simp
  rw [kernelAlpha3_def, hconst, csSup_singleton]

private lemma quadraticCounterexample_setup (R : ℝ) :
    let k : C(unitInterval × unitInterval, ℝ) := 1
    let Φ : C(unitInterval, ℝ) := 1
    let f : C(ℝ × ℝ, ℝ) := ⟨fun q ↦ q.1 ^ 2, by fun_prop⟩
    kernelAlpha1 Φ = 1 ∧ kernelAlpha2 k 0 1 = 1 ∧ kernelAlpha3 k = 1 ∧
      HasHarnackKernelH1 k Φ 0 1 1 ∧ ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ) ∧
      HasInfinityRatioBoundH3 f R 1 (kernelAlpha2 k 0 1) ∧ HasStrictMonoRatioH4 f R := by
  intro k Φ f
  have hα₃ : kernelAlpha3 k = 1 := by simpa using kernelAlpha3_const 1
  refine ⟨kernelAlpha1_one, kernelAlpha2_one_zero_one, hα₃,
    ⟨fun _ ↦ zero_le_one, le_rfl, zero_le_one, le_rfl, zero_lt_one,
      fun _ _ ↦ le_rfl, fun _ _ _ ↦ by norm_num [k, Φ]⟩,
    ⟨1 / 2, by rw [kernelAlpha1_one]; norm_num, by norm_num, by rw [kernelAlpha1_one]; norm_num,
      fun y _ ↦ ⟨0, by norm_num, ?_⟩⟩,
    ?_, ?_⟩
  · have heq : (fun x : ℝ ↦ f (x, y) / x) =ᶠ[𝓝[>] (0 : ℝ)] id := by
      refine eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_
      change x ^ 2 / x = x; field_simp [hx.ne']
    exact (continuousWithinAt_id.tendsto).congr' heq.symm
  · rw [hasInfinityRatioBoundH3_iff_real]
    refine ⟨zero_lt_one, by rw [kernelAlpha2_one_zero_one]; exact zero_lt_one, 2,
      by rw [kernelAlpha2_one_zero_one]; norm_num,
      fun y _ ↦ Or.inl (tendsto_atTop_mono' atTop ?_ tendsto_id)⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x ≤ x ^ 2 / x; rw [sq, mul_div_cancel_right₀ _ hx.ne']
  · intro y _ x₁ hx₁ x₂ hx₂ hlt
    have h1 : f (x₁, y) / x₁ = x₁ := by change x₁ ^ 2 / x₁ = x₁; field_simp [hx₁.ne']
    have h2 : f (x₂, y) / x₂ = x₂ := by change x₂ ^ 2 / x₂ = x₂; field_simp [hx₂.ne']
    dsimp only; rwa [h1, h2]

private lemma literalH5_const_g_refutes {R c : ℝ} (hR : 0 ≤ R) (hRc : R < |c|) (hc : c ≤ 1 / 2) :
    let k : C(unitInterval × unitInterval, ℝ) := 1
    let g : C(ℝ × ℝ, ℝ) := ContinuousMap.const (ℝ × ℝ) c
    HasLiteralUpperBoundH5 g R (kernelAlpha3 k) ∧
      (¬ MapsTo (integralOp k g)
        (harnackCone 0 1 1 ×ˢ Metric.closedBall (0 : C(unitInterval, ℝ)) R)
        (Metric.closedBall (0 : C(unitInterval, ℝ)) R)) ∧
      (¬ ∃ u ∈ harnackCone 0 1 1, ∃ v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R,
        integralOp k (⟨fun q ↦ q.1 ^ 2, by fun_prop⟩ : C(ℝ × ℝ, ℝ)) (u, v) = u ∧
          integralOp k g (u, v) = v) := by
  intro k g
  have hα₃ : kernelAlpha3 k = 1 := by simpa using kernelAlpha3_const 1
  have hval : ∀ u v : C(unitInterval, ℝ), integralOp k g (u, v) 0 = c := fun u v ↦ by
    simp only [integralOp_apply, k, g, ContinuousMap.one_apply, ContinuousMap.const_apply,
      one_mul, integral_const, volume_real_unitIcc_univ, smul_eq_mul]
  refine ⟨⟨1 / 2, by rw [hα₃]; norm_num, fun _ _ _ _ ↦ hc⟩, ?_, ?_⟩
  · intro hmaps
    have himg := hmaps (x := (0, 0))
      ⟨⟨fun _ ↦ le_rfl, fun _ _ ↦ by norm_num⟩, Metric.mem_closedBall_self hR⟩
    rw [Metric.mem_closedBall, dist_zero_right] at himg
    have hev := (ContinuousMap.norm_coe_le_norm (integralOp k g (0, 0)) 0).trans himg
    rw [hval 0 0, Real.norm_eq_abs] at hev; exact hRc.not_ge hev
  · rintro ⟨u, -, v, hv, -, hv_eq⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hev := (ContinuousMap.norm_coe_le_norm v 0).trans hv
    have hv0 : v 0 = c := (congrArg (fun φ : C(unitInterval, ℝ) ↦ φ 0) hv_eq.symm).trans (hval u v)
    rw [hv0, Real.norm_eq_abs] at hev; exact hRc.not_ge hev

/-- Counterexample to literal `(H5)` with $g > 0$ and $R = 1/4$: every standing assumption
($k_1, k_2 \ge 0$, $f \ge 0$, $g > 0$, $R > 0$, $0 \le a < b \le 1$, $0 < c_1 \le 1$,
$\alpha_1, \alpha_2, \alpha_3 > 0$) and `(H1)`--`(H5)` holds literally, yet both
$T_2(K_1 \times B_R) \subseteq B_R$ and the existence of a fixed point in $K_1 \times B_R$ fail.
-/
theorem exists_counterexample_literalH5_invariance_and_fixedPoint :
    ∃ (k₁ k₂ : C(unitInterval × unitInterval, ℝ)) (Φ : C(unitInterval, ℝ))
      (f g : C(ℝ × ℝ, ℝ)) (a b c₁ R : ℝ),
      (∀ p, 0 ≤ k₁ p) ∧ (∀ p, 0 ≤ k₂ p) ∧
      (∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y)) ∧ (∀ p, 0 < g p) ∧
      0 < R ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
      0 < kernelAlpha1 Φ ∧ 0 < kernelAlpha2 k₁ a b ∧ 0 < kernelAlpha3 k₂ ∧
      HasHarnackKernelH1 k₁ Φ a b c₁ ∧ ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ) ∧
      HasInfinityRatioBoundH3 f R c₁ (kernelAlpha2 k₁ a b) ∧ HasStrictMonoRatioH4 f R ∧
      HasLiteralUpperBoundH5 g R (kernelAlpha3 k₂) ∧
      (¬ MapsTo (integralOp k₂ g)
        (harnackCone a b c₁ ×ˢ Metric.closedBall (0 : C(unitInterval, ℝ)) R)
        (Metric.closedBall (0 : C(unitInterval, ℝ)) R)) ∧
      (¬ ∃ u ∈ harnackCone a b c₁, ∃ v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R,
        integralOp k₁ f (u, v) = u ∧ integralOp k₂ g (u, v) = v) := by
  let k : C(unitInterval × unitInterval, ℝ) := 1; let Φ : C(unitInterval, ℝ) := 1
  let f : C(ℝ × ℝ, ℝ) := ⟨fun q ↦ q.1 ^ 2, by fun_prop⟩
  let g : C(ℝ × ℝ, ℝ) := ContinuousMap.const (ℝ × ℝ) (1 / 2)
  obtain ⟨hα₁, hα₂, hα₃, hH1, hH2, hH3, hH4⟩ := quadraticCounterexample_setup (1 / 4)
  obtain ⟨hH5, hnot_maps, hnot_fix⟩ :=
    literalH5_const_g_refutes (R := 1 / 4) (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨k, k, Φ, f, g, 0, 1, 1, 1 / 4, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
    fun _ _ _ ↦ sq_nonneg _, fun _ ↦ by norm_num [g], by norm_num, le_rfl, zero_lt_one, le_rfl,
    zero_lt_one, le_rfl, by rw [hα₁]; exact zero_lt_one, by rw [hα₂]; exact zero_lt_one,
    by rw [hα₃]; exact zero_lt_one, hH1, hH2, hH3, hH4, hH5, hnot_maps, hnot_fix⟩

/-- Counterexample to literal `(H5)` even when $R = 1$: omitting the lower bound on $g$ permits
negative $g$ (here $g \equiv -2 \le \alpha < 1 = 1/\alpha_3$), refuting both
$T_2(K_1 \times B_1) \subseteq B_1$ and solution existence in $K_1 \times B_1$. -/
theorem exists_counterexample_literalH5_negative_g :
    ∃ (k₁ k₂ : C(unitInterval × unitInterval, ℝ)) (Φ : C(unitInterval, ℝ))
      (f g : C(ℝ × ℝ, ℝ)) (a b c₁ : ℝ),
      (∀ p, 0 ≤ k₁ p) ∧ (∀ p, 0 ≤ k₂ p) ∧ (∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y)) ∧
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
      0 < kernelAlpha1 Φ ∧ 0 < kernelAlpha2 k₁ a b ∧ 0 < kernelAlpha3 k₂ ∧
      HasHarnackKernelH1 k₁ Φ a b c₁ ∧ ExistsZeroRatioBoundH2 f 1 (kernelAlpha1 Φ) ∧
      HasInfinityRatioBoundH3 f 1 c₁ (kernelAlpha2 k₁ a b) ∧ HasStrictMonoRatioH4 f 1 ∧
      HasLiteralUpperBoundH5 g 1 (kernelAlpha3 k₂) ∧
      (¬ MapsTo (integralOp k₂ g)
        (harnackCone a b c₁ ×ˢ Metric.closedBall (0 : C(unitInterval, ℝ)) 1)
        (Metric.closedBall (0 : C(unitInterval, ℝ)) 1)) ∧
      (¬ ∃ u ∈ harnackCone a b c₁, ∃ v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) 1,
        integralOp k₁ f (u, v) = u ∧ integralOp k₂ g (u, v) = v) := by
  let k : C(unitInterval × unitInterval, ℝ) := 1; let Φ : C(unitInterval, ℝ) := 1
  let f : C(ℝ × ℝ, ℝ) := ⟨fun q ↦ q.1 ^ 2, by fun_prop⟩
  let g : C(ℝ × ℝ, ℝ) := ContinuousMap.const (ℝ × ℝ) (-2)
  obtain ⟨hα₁, hα₂, hα₃, hH1, hH2, hH3, hH4⟩ := quadraticCounterexample_setup 1
  obtain ⟨hH5, hnot_maps, hnot_fix⟩ :=
    literalH5_const_g_refutes (R := 1) (c := -2) zero_le_one (by norm_num) (by norm_num)
  exact ⟨k, k, Φ, f, g, 0, 1, 1, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
    fun _ _ _ ↦ sq_nonneg _, le_rfl, zero_lt_one, le_rfl, zero_lt_one, le_rfl,
    by rw [hα₁]; exact zero_lt_one, by rw [hα₂]; exact zero_lt_one,
    by rw [hα₃]; exact zero_lt_one, hH1, hH2, hH3, hH4, hH5, hnot_maps, hnot_fix⟩

end Counterexamples

/-! ### Power-law example and end-to-end concrete witness -/

section ExampleAndWitness

/-- Power-law nonlinearity $f(x, y) = |x|^p f_1(y)$ with $p > 0$ and continuous
$f_1 : C(\mathbb{R}, \mathbb{R})$. -/
noncomputable def powerLawNonlinearity {p : ℝ} (hp : 0 < p) (f₁ : C(ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  ⟨fun q ↦ |q.1| ^ p * f₁ q.2,
    ((Real.continuous_rpow_const hp.le).comp (continuous_abs.comp continuous_fst)).mul
      (f₁.continuous.comp continuous_snd)⟩

/-- Unfolding lemma for `powerLawNonlinearity`. -/
lemma powerLawNonlinearity_def {p : ℝ} (hp : 0 < p) (f₁ : C(ℝ, ℝ)) :
    (powerLawNonlinearity hp f₁ : ℝ × ℝ → ℝ) = fun q ↦ |q.1| ^ p * f₁ q.2 := rfl

@[simp, grind =]
lemma powerLawNonlinearity_apply {p : ℝ} (hp : 0 < p) (f₁ : C(ℝ, ℝ)) (x y : ℝ) :
    powerLawNonlinearity hp f₁ (x, y) = |x| ^ p * f₁ y := rfl

/-- Nonnegativity of `powerLawNonlinearity hp f₁` whenever $f_1 \ge 0$. -/
lemma nonneg_powerLawNonlinearity {p : ℝ} (hp : 0 < p) {f₁ : C(ℝ, ℝ)}
    (hf₁ : ∀ y : ℝ, 0 ≤ f₁ y) (x y : ℝ) : 0 ≤ powerLawNonlinearity hp f₁ (x, y) :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (hf₁ y)

/-- Power-law nonlinearity $|x|^p f_1(y)$ satisfies `(H2)` when $p > 1$ and $\alpha_1 > 0$. -/
theorem existsZeroRatioBoundH2_powerLawNonlinearity {p : ℝ} (hp : 1 < p) {f₁ : C(ℝ, ℝ)}
    {R α₁ : ℝ} (hα₁ : 0 < α₁) :
    ExistsZeroRatioBoundH2 (powerLawNonlinearity (lt_trans zero_lt_one hp) f₁) R α₁ := by
  refine ⟨1 / (2 * α₁), hα₁, by positivity, ?_, fun y _ ↦ ⟨0, by positivity, ?_⟩⟩
  · rw [div_lt_div_iff₀ (by positivity) hα₁]; linarith
  · have hp1 := sub_pos.mpr hp
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (p - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
      (Real.continuous_rpow_const hp1.le).continuousAt.tendsto
    rw [Real.zero_rpow hp1.ne'] at hpow
    have hlim0 : Tendsto (fun x : ℝ ↦ x ^ (p - 1) * f₁ y) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using (hpow.mono_left nhdsWithin_le_nhds).mul_const (f₁ y)
    refine hlim0.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
    dsimp only; rw [powerLawNonlinearity_apply, abs_of_pos hx, Real.rpow_sub hx, Real.rpow_one]
    ring

/-- Power-law nonlinearity $|x|^p f_1(y)$ satisfies `(H3)` when $p > 1$, $f_1 > 0$,
$c_1 > 0$, and $\alpha_2 > 0$. -/
theorem hasInfinityRatioBoundH3_powerLawNonlinearity {p : ℝ} (hp : 1 < p) {f₁ : C(ℝ, ℝ)}
    (hf₁ : ∀ y : ℝ, 0 < f₁ y) {R c₁ α₂ : ℝ} (hc₁ : 0 < c₁) (hα₂ : 0 < α₂) :
    HasInfinityRatioBoundH3 (powerLawNonlinearity (lt_trans zero_lt_one hp) f₁) R c₁ α₂ := by
  refine ⟨hc₁, hα₂, ⊤, EReal.coe_lt_top _, fun y _ ↦ ⟨⊤, le_top, ?_⟩⟩
  rw [EReal.tendsto_coe_nhds_top_iff]
  refine ((tendsto_rpow_atTop (sub_pos.mpr hp)).atTop_mul_const (hf₁ y)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [powerLawNonlinearity_apply, abs_of_pos hx, Real.rpow_sub hx, Real.rpow_one]; ring

/-- Power-law nonlinearity $|x|^p f_1(y)$ satisfies `(H4)` when $p > 1$ and $f_1 > 0$. -/
theorem hasStrictMonoRatioH4_powerLawNonlinearity {p : ℝ} (hp : 1 < p) {f₁ : C(ℝ, ℝ)}
    (hf₁ : ∀ y : ℝ, 0 < f₁ y) (R : ℝ) :
    HasStrictMonoRatioH4 (powerLawNonlinearity (lt_trans zero_lt_one hp) f₁) R := by
  intro y _ x₁ (hx₁ : 0 < x₁) x₂ (hx₂ : 0 < x₂) hlt
  have h1 :
      powerLawNonlinearity (lt_trans zero_lt_one hp) f₁ (x₁, y) / x₁ = x₁ ^ (p - 1) * f₁ y := by
    rw [powerLawNonlinearity_apply, abs_of_pos hx₁, Real.rpow_sub hx₁, Real.rpow_one]; ring
  have h2 :
      powerLawNonlinearity (lt_trans zero_lt_one hp) f₁ (x₂, y) / x₂ = x₂ ^ (p - 1) * f₁ y := by
    rw [powerLawNonlinearity_apply, abs_of_pos hx₂, Real.rpow_sub hx₂, Real.rpow_one]; ring
  dsimp only; rw [h1, h2]
  exact mul_lt_mul_of_pos_right
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hp) hx₁.le hx₂.le hlt) (hf₁ y)

/-- Concrete end-to-end witness on $C([0,1], \mathbb{R})$: with $k_1 \equiv 1$,
$k_2 \equiv 1/2$, $\Phi \equiv 1$, $a = 0$, $b = 1$, $c_1 = 1$, $R = 1$,
$f(x, y) = |x|^2 \cdot 1$, and $g \equiv 1/2$, every hypothesis of `exists_solution_integralSystem`
holds and $(u, v) = (1, 1/4) \in U_b$ is a nontrivial positive solution. -/
theorem exists_witness_integralSystem :
    ∃ (k₁ k₂ : C(unitInterval × unitInterval, ℝ)) (Φ : C(unitInterval, ℝ))
      (f g : C(ℝ × ℝ, ℝ)) (a b c₁ R : ℝ),
      (∀ p, 0 ≤ k₁ p) ∧ (∀ p, 0 ≤ k₂ p) ∧
      (∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y)) ∧ 0 < R ∧
      HasHarnackKernelH1 k₁ Φ a b c₁ ∧ ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ) ∧
      HasInfinityRatioBoundH3 f R c₁ (kernelAlpha2 k₁ a b) ∧ HasStrictMonoRatioH4 f R ∧
      HasRepairedBoundH5 g R (kernelAlpha3 k₂) ∧
      ∃ u ∈ harnackCone a b c₁, ∃ v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R,
        integralOp k₁ f (u, v) = u ∧ integralOp k₂ g (u, v) = v ∧
        (u, v) ∈ nehariBoundary (harnackCone a b c₁)
          (Metric.closedBall (0 : C(unitInterval, ℝ)) R) integralNehariFunctional
          (integralOp k₁ f) := by
  let k₁ : C(unitInterval × unitInterval, ℝ) := 1
  let k₂ : C(unitInterval × unitInterval, ℝ) :=
    ContinuousMap.const (unitInterval × unitInterval) (1 / 2)
  let Φ : C(unitInterval, ℝ) := 1
  have hp2 : (1 : ℝ) < 2 := by norm_num
  have hp0 : (0 : ℝ) < 2 := by norm_num
  let f : C(ℝ × ℝ, ℝ) := powerLawNonlinearity hp0 (1 : C(ℝ, ℝ))
  let g : C(ℝ × ℝ, ℝ) := ContinuousMap.const (ℝ × ℝ) (1 / 2)
  have hk₁ : ∀ p, 0 ≤ k₁ p := fun _ ↦ zero_le_one
  have hk₂ : ∀ p, 0 ≤ k₂ p := fun _ ↦ by norm_num [k₂]
  have hf_nonneg : ∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y) := fun x _ y ↦
    nonneg_powerLawNonlinearity hp0 (fun _ ↦ zero_le_one) x y
  have hH1 : HasHarnackKernelH1 k₁ Φ 0 1 1 :=
    ⟨fun _ ↦ zero_le_one, le_rfl, zero_le_one, le_rfl, zero_lt_one,
      fun _ _ ↦ le_rfl, fun _ _ _ ↦ by norm_num [k₁, Φ]⟩
  have hH2 : ExistsZeroRatioBoundH2 f 1 (kernelAlpha1 Φ) := by
    rw [kernelAlpha1_one]
    exact existsZeroRatioBoundH2_powerLawNonlinearity hp2 (f₁ := 1) zero_lt_one
  have hH3 : HasInfinityRatioBoundH3 f 1 1 (kernelAlpha2 k₁ 0 1) := by
    rw [kernelAlpha2_one_zero_one]
    exact hasInfinityRatioBoundH3_powerLawNonlinearity hp2 (fun _ ↦ zero_lt_one)
      zero_lt_one zero_lt_one
  have hH4 : HasStrictMonoRatioH4 f 1 :=
    hasStrictMonoRatioH4_powerLawNonlinearity hp2 (fun _ ↦ zero_lt_one) 1
  have hH5 : HasRepairedBoundH5 g 1 (kernelAlpha3 k₂) :=
    ⟨1 / 2, by rw [kernelAlpha3_const]; norm_num, fun _ _ _ _ ↦ by norm_num [g]⟩
  have h1 := hasUniqueNehariScale_integralOp hk₁ hf_nonneg zero_lt_one hH1 hH2 hH3 hH4
  let u : C(unitInterval, ℝ) := 1
  let v : C(unitInterval, ℝ) := ContinuousMap.const unitInterval (1 / 4)
  have hu_mem : u ∈ harnackCone 0 1 1 :=
    ⟨fun _ ↦ zero_le_one, fun _ _ ↦ by norm_num [u, norm_one_unitIcc]⟩
  have hv_mem : v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by norm_num [v]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun φ : C(unitInterval, ℝ) ↦ φ 0) h0; norm_num [u] at hev
  have hT₁_eq : integralOp k₁ f (u, v) = u := by ext t; simp [integralOp_apply, k₁, f, u]
  have hT₂_eq : integralOp k₂ g (u, v) = v := by
    ext t; simp only [integralOp_apply, k₂, g, v, ContinuousMap.const_apply]
    norm_num [volume_real_unitIcc_univ]
  have hUb : (u, v) ∈ nehariBoundary (harnackCone 0 1 1)
      (Metric.closedBall (0 : C(unitInterval,
        ℝ)) 1) integralNehariFunctional (integralOp k₁ f) := by
    rw [mem_nehariBoundary_iff_zero h1]; refine ⟨hu_mem, hu_ne, hv_mem, ?_⟩
    rw [hT₁_eq]; exact (hasScalingZeroProperty_integralNehariFunctional _).apply_self hu_mem hu_ne
  exact ⟨k₁, k₂, Φ, f, g, 0, 1, 1, 1, hk₁, hk₂, hf_nonneg, zero_lt_one,
    hH1, hH2, hH3, hH4, hH5, u, hu_mem, v, hv_mem, hT₁_eq, hT₂_eq, hUb⟩

end ExampleAndWitness

end Papers.arxiv_2512_05054

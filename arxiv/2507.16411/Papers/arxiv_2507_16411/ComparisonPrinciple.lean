module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.MildSolution
public import Papers.arxiv_2507_16411.LocalExistenceCore
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Picard Iteration and Comparison Principle for the Mixed Heat Equation

Formalizes Picard iteration convergence, nonnegativity of mild supersolutions, Theorem 2.6 for
the semilinear mixed heat equation on the $n$-dimensional Heisenberg
group (`arXiv:2507.16411`, Section 2.3), and counterexamples demonstrating the sharp hypotheses
omitted in the literal source statement:

* Pointwise lower bound by the linear heat semigroup (`heatSemigroup_le_duhamelOperator`),
  Picard iteration sequence and continuity (`picardSeq`, `continuousOn_picardSeq`), and
  convergence under uniform $C_0$-bounds.
* Unconditional nonnegativity of mild supersolutions (`nonneg_of_isMildSupersolutionOn`) and
  pointwise comparison principles without spurious self-monotonicity or supersolution
  nonnegativity binders (`comparison_principle_solutions`, `comparison_principle_supersolution`,
  `power_comparison_principle_solutions`, `power_comparison_principle_supersolution`).
* Counterexamples on $\mathbf{H}_1$ (`comparison_counterexample_neg`,
  `comparison_supersolution_counterexample_nonmono`).

## Main declarations

* `Papers.arxiv_2507_16411.heatSemigroup_le_duhamelOperator`,
  `Papers.arxiv_2507_16411.picardSeq`,
  `Papers.arxiv_2507_16411.continuousOn_picardSeq`,
  `Papers.arxiv_2507_16411.nonneg_of_isMildSupersolutionOn`.
* `Papers.arxiv_2507_16411.comparison_principle_solutions`,
  `Papers.arxiv_2507_16411.comparison_principle_supersolution`,
  `Papers.arxiv_2507_16411.power_comparison_principle_solutions`,
  `Papers.arxiv_2507_16411.power_comparison_principle_supersolution`.
* `Papers.arxiv_2507_16411.comparison_counterexample_neg`,
  `Papers.arxiv_2507_16411.comparison_supersolution_counterexample_nonmono`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Theorem 2.6 (`\label{comparison}`, lines 380–417): `comparison_principle_solutions`,
  `comparison_principle_supersolution`, `power_comparison_principle_solutions`,
  `power_comparison_principle_supersolution`.

## Formalization Notes

* **Missing nonnegativity and monotonicity hypotheses in Theorem 2.6 (`FK22072025.tex`, lines
  380–386)**: The statement omits $f(0) = g(0) = 0$ and $f, g \ge 0$ on $[0, \infty)$ (though
  line 413 invokes *"since $f$ and $g$ are nonnegative"*), as well as monotonicity of $f, g$ on
  $[0, \infty)$ for general $(f, g)$ in part (ii). Counterexamples
  `comparison_counterexample_neg` and `comparison_supersolution_counterexample_nonmono` refute
  the literal unguarded statements on $\mathbf{H}_1$. See `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### 3. Picard Iteration Convergence and Comparison Principle (Theorem 2.6) -/

section PicardAndComparison

variable {n : ℕ}

theorem heatSemigroup_le_duhamelOperator (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T t : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t) (htT : t ≤ T) (u₀ : C₀H n)
    {w : ℝ → C₀H n} (hw : ContinuousOn w (Icc 0 T)) (hw_nn : ∀ s ∈ Icc 0 T, ∀ ξ, 0 ≤ w s ξ)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a) (η : HeisenbergGroupN n) :
    S₀ n hn t u₀ η ≤ duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ w t η := by
  rw [duhamelOperator_apply hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₀ htT u₀ hw η]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (memoryTerm hf hp₁ hf₀ γ w s) η :=
    intervalIntegral.integral_nonneg ht₀ fun s hs ↦
      heisenbergHeatSemigroupZeroAtInfty_nonneg hn (t - s) (fun ξ ↦ by
        rw [memoryTerm_apply hf hp₁ hf₀ γ
          (intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs.1 (hs.2.trans htT) hw) ξ]
        exact intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
            (hf_nn _ (hw_nn τ ⟨hτ.1, hτ.2.trans (hs.2.trans htT)⟩ ξ))) η
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (w s)) η :=
    intervalIntegral.integral_nonneg ht₀ fun s hs ↦
      heisenbergHeatSemigroupZeroAtInfty_nonneg hn (t - s)
        (fun ξ ↦ hg_nn _ (hw_nn s ⟨hs.1, hs.2.trans htT⟩ ξ)) η
  linarith

/-- Global Picard iteration sequence $u^{(0)}(t) = S_{\mathbf{H}}(t) u_0$,
$u^{(k+1)}(t) = \Phi_{fg}(u^{(k)})(t)$ (`FK22072025.tex`, Section 2.3, lines 391–392). -/
noncomputable def picardSeq (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) : ℕ → ℝ → C₀(HeisenbergGroupN n, ℝ)
  | 0 => fun t ↦ heisenbergHeatSemigroupZeroAtInfty n hn t u₀
  | k + 1 => duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
    (picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k)

/-- Base step $u^{(0)}(t) = S_{\mathbf{H}}(t) u_0$ of `picardSeq`. -/
theorem picardSeq_zero (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (t : ℝ) :
    picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ 0 t =
      heisenbergHeatSemigroupZeroAtInfty n hn t u₀ := by rfl

/-- Recursive step $u^{(k+1)}(t) = \Phi_{fg}(u^{(k)})(t)$ of `picardSeq`. -/
theorem picardSeq_succ (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (k : ℕ) (t : ℝ) :
    picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ (k + 1) t =
      duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
        (picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k) t := by rfl

/-- Every Picard iterate `picardSeq ... k` is continuous on $[0, T]$. -/
theorem continuousOn_picardSeq (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (k : ℕ) :
    ContinuousOn (picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k) (Icc 0 T) := by
  induction k with
  | zero => exact (continuous_heisenbergHeatSemigroupZeroAtInfty n hn u₀).continuousOn
  | succ k ih => exact continuousOn_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ ih

/-- Pointwise nonnegativity and order preservation along Picard iterates (`FK22072025.tex`,
Section 2.3, equation `\eqref{403}`). -/
theorem picardSeq_nonneg_and_mono (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ c₁' c₂' : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hf' : IsPowerLipschitz c₁' p₁ f') (hf'₀ : f' 0 = 0)
    (hg' : IsPowerLipschitz c₂' p₂ g') (hg'₀ : g' 0 = 0)
    {γ T : ℝ} (hγ : γ < 1)
    {u₀ v₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η) (hu₀v₀ : ∀ η, u₀ η ≤ v₀ η)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    (hf_mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f' b)
    (hg_mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g' b)
    (k : ℕ) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      0 ≤ picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η ∧
        picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η ≤
          picardSeq hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ γ v₀ k t η := by
  induction k with
  | zero => intro t _ η; exact ⟨heisenbergHeatSemigroupZeroAtInfty_nonneg hn t hu₀_nn η,
      heisenbergHeatSemigroupZeroAtInfty_mono hn t hu₀v₀ η⟩
  | succ k ih =>
    intro t ht η
    have hcu := continuousOn_picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ k (T := T)
    have hcv := continuousOn_picardSeq hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ hγ v₀ k (T := T)
    exact ⟨duhamelOperator_nonneg hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht.1 ht.2 hu₀_nn hcu
        (fun s hs ξ ↦ (ih s hs ξ).1) hf_nn hg_nn η,
      duhamelOperator_mono hn hf hp₁ hf₀ hg hp₂ hg₀ hf' hf'₀ hg' hg'₀ hγ ht.1 ht.2
        hu₀v₀ hcu hcv ih hf_mono hg_mono η⟩

/-- Pointwise sandwich $0 \le u^{(k)}(t, \eta) \le u(t, \eta)$ along Picard iterates for any
nonnegative mild solution $u$ under monotone nonnegative nonlinearities. -/
theorem picardSeq_nonneg_and_le_solution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    (hf_mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b)
    (hg_mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hu_nn : ∀ t ∈ Icc 0 T, ∀ η, 0 ≤ u t η) (k : ℕ) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      0 ≤ picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η ∧
        picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η ≤ u t η := by
  induction k with
  | zero =>
    intro t ht η; refine ⟨heisenbergHeatSemigroupZeroAtInfty_nonneg hn t hu₀_nn η, ?_⟩
    rw [hu.2 t ht]
    exact heatSemigroup_le_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht.1 ht.2
      u₀ hu.1 hu_nn hf_nn hg_nn η
  | succ k ih =>
    intro t ht η
    have hcu := continuousOn_picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ k (T := T)
    refine ⟨duhamelOperator_nonneg hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht.1 ht.2 hu₀_nn hcu
        (fun s hs ξ ↦ (ih s hs ξ).1) hf_nn hg_nn η, ?_⟩
    rw [hu.2 t ht]
    exact duhamelOperator_mono hn hf hp₁ hf₀ hg hp₂ hg₀ hf hf₀ hg hg₀ hγ ht.1 ht.2
      (fun _ ↦ le_rfl) hcu hu.1 ih hf_mono hg_mono η

private lemma geometric_rec_tendsto_zero {a r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_nn : ∀ m, 0 ≤ a m) (ha_lim : Tendsto a atTop (𝓝 0))
    (hr_nn : ∀ m, 0 ≤ r m) (hr_rec : ∀ m, r (m + 1) ≤ C * a m + (1 / 2) * r m) :
    Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha_lim ⊢; intro ε hε
  obtain ⟨N₀, hN₀⟩ := ha_lim (ε / (4 * (C + 1))) (by positivity)
  have hca : ∀ m ≥ N₀, C * a m ≤ ε / 4 := fun m hm ↦ by
    have h1 := hN₀ m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn m)] at h1
    calc C * a m ≤ (C + 1) * a m := mul_le_mul_of_nonneg_right (by linarith) (ha_nn m)
      _ ≤ (C + 1) * (ε / (4 * (C + 1))) := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = ε / 4 := by field_simp [(by positivity : C + 1 ≠ 0)]
  have hdec : ∀ j : ℕ, r (N₀ + j) ≤ ε / 2 + ((1 / 2 : ℝ) ^ j) * r N₀ := by
    intro j; induction j with
    | zero => simp; linarith
    | succ j ih =>
      rw [show N₀ + (j + 1) = (N₀ + j) + 1 by omega]
      calc r ((N₀ + j) + 1) ≤ C * a (N₀ + j) + (1 / 2) * r (N₀ + j) := hr_rec (N₀ + j)
        _ ≤ ε / 4 + (1 / 2) * (ε / 2 + ((1 / 2 : ℝ) ^ j) * r N₀) :=
            add_le_add (hca (N₀ +
              j) (Nat.le_add_right N₀ j)) (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = ε / 2 + ((1 / 2 : ℝ) ^ (j + 1)) * r N₀ := by rw [pow_succ']; ring
  obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_atTop.mp (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r N₀))) (ε / 2) (half_pos hε)
  refine ⟨N₀ + J₀, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nn m)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := hJ₀ (J₀ + j) (Nat.le_add_right J₀ j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hr_nn N₀; positivity)] at h1
  simp only [one_div, inv_pow] at hdec
  rw [show (N₀ + J₀) + j = N₀ + (J₀ + j) by omega]; linarith [hdec (J₀ + j)]

/-- Norm convergence of the Picard sequence on $[0, T]$ when bounded uniformly by `M`
(`FK22072025.tex`, Section 2.3, lines 404–405). -/
theorem tendsto_picardSeq_of_norm_bound (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T M : ℝ} (hγ : γ < 1) (hT : 0 < T) (hM : 0 < M) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hseq_bdd : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t‖ ≤ M) :
    ∀ t ∈ Icc 0 T,
      Tendsto (fun k ↦ picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t) atTop (𝓝 (u t)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ; have h2γ : 0 < 2 - γ := by linarith
  let uSeq := picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  let δ : ℝ := smallStepOfBound c₁ p₁ c₂ p₂ γ M
  have hδ : 0 < δ := smallStepOfBound_pos hf.1 hg.1 hγ hM
  let C₀ : ℝ := 2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
    2 * c₂ * T * M ^ (p₂ - 1)
  have hC₀ : 0 ≤ C₀ := by have := hf.1; have := hg.1; dsimp [C₀]; positivity
  let errOn : ℝ → ℕ → ℝ := fun b k ↦ sSup ((fun s ↦ ‖uSeq k s - u s‖) '' Icc 0 b)
  have herr_bdd : ∀ {b : ℝ}, 0 ≤ b → b ≤ T → ∀ k,
      BddAbove ((fun s ↦ ‖uSeq k s - u s‖) '' Icc 0 b) := fun _ hbT k ↦
    (isCompact_Icc.image_of_continuousOn
      (((continuousOn_picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ k (T := _)).sub
        (hu.1.mono (Icc_subset_Icc_right hbT))).norm)).bddAbove
  have herr_nn : ∀ {b : ℝ}, 0 ≤ b → b ≤ T → ∀ k, 0 ≤ errOn b k := fun hb hbT k ↦
    le_csSup_of_le (herr_bdd hb hbT k) ⟨0, ⟨le_rfl, hb⟩, rfl⟩ (norm_nonneg _)
  have herr_apply_le : ∀ {b : ℝ}, 0 ≤ b → b ≤ T → ∀ k,
      ∀ s ∈ Icc 0 b, ‖uSeq k s - u s‖ ≤ errOn b k :=
    fun hb hbT k s hs ↦ le_csSup (herr_bdd hb hbT k) ⟨s, hs, rfl⟩
  have hfull_lim : Tendsto (errOn T) atTop (𝓝 0) :=
    step_induction_Icc (P := fun b ↦ Tendsto (errOn b) atTop (𝓝 0)) hT hδ
      (by
        have h0 : errOn 0 = fun _ ↦ 0 := by
          ext k; dsimp [errOn]; simp only [Icc_self, image_singleton, csSup_singleton]
          rw [hu.2 0 ⟨le_rfl, hT.le⟩]; cases k <;> simp [uSeq, picardSeq, duhamelOperator_def]
        rw [h0]; exact tendsto_const_nhds)
      (fun t₀ ht₀ ht₀T ht₀_lim ↦ by
        let t₁ : ℝ := min (t₀ + δ) T
        have ht₀₁ : t₀ ≤ t₁ := le_min (by linarith) ht₀T; have ht₁T : t₁ ≤ T := min_le_right _ _
        let tailErr : ℕ → ℝ := fun k ↦ sSup ((fun s ↦ ‖uSeq k s - u s‖) '' Icc t₀ t₁)
        have htail_bdd : ∀ k, BddAbove ((fun s ↦ ‖uSeq k s - u s‖) '' Icc t₀ t₁) := fun k ↦
          (isCompact_Icc.image_of_continuousOn
            ((((continuousOn_picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ k (T := T)).sub hu.1).mono
              (Icc_subset_Icc ht₀ ht₁T)).norm)).bddAbove
        have htail_nn : ∀ k, 0 ≤ tailErr k := fun k ↦
          le_csSup_of_le (htail_bdd k) ⟨t₀, ⟨le_rfl, ht₀₁⟩, rfl⟩ (norm_nonneg _)
        have htail_rec : ∀ k, tailErr (k + 1) ≤ C₀ * errOn t₀ k + (1 / 2) * tailErr k := by
          intro k
          refine Real.sSup_le ?_ (add_nonneg (mul_nonneg hC₀ (herr_nn ht₀ ht₀T k))
            (mul_nonneg (by norm_num) (htail_nn k)))
          rintro _ ⟨t, ht, rfl⟩
          dsimp only; rw [hu.2 t ⟨ht₀.trans ht.1, ht.2.trans ht₁T⟩]
          have hsplit := norm_duhamelOperator_sub_split_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ
            ht₀ ht.1 ht.2 ht₁T (herr_nn ht₀ ht₀T k) (htail_nn k) u₀
            (continuousOn_picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ k (T := T)) hu.1
            (fun s hs ↦ hseq_bdd k s ⟨hs.1, hs.2.trans (ht₀₁.trans ht₁T)⟩)
            (fun s hs ↦ hub s ⟨hs.1, hs.2.trans (ht₀₁.trans ht₁T)⟩)
            (fun s hs ↦ hseq_bdd k s ⟨ht₀.trans hs.1, hs.2.trans ht₁T⟩)
            (fun s hs ↦ hub s ⟨ht₀.trans hs.1, hs.2.trans ht₁T⟩)
            (herr_apply_le ht₀ ht₀T k) (fun s hs ↦ le_csSup (htail_bdd k) ⟨s, hs, rfl⟩)
          have hlip_le : 2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
              2 * c₂ * (t₁ - t₀) * M ^ (p₂ - 1) ≤ 1 / 2 :=
            (by have := hf.1; have := hg.1
                have : t₁ - t₀ ≤ δ := by linarith [min_le_left (t₀ + δ) T]
                gcongr : 2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
                  2 * c₂ * (t₁ - t₀) * M ^ (p₂ - 1) ≤ _).trans
              (smallStepOfBound_bounds hf.1 hg.1 hγ hM).2
          exact hsplit.trans
            (add_le_add_right (mul_le_mul_of_nonneg_right hlip_le (htail_nn k)) _)
        have htail_lim :=
          geometric_rec_tendsto_zero hC₀ (herr_nn ht₀ ht₀T) ht₀_lim htail_nn htail_rec
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using ht₀_lim.max htail_lim) (herr_nn (ht₀.trans ht₀₁) ht₁T) fun k ↦ ?_
        refine Real.sSup_le ?_ (le_trans (herr_nn ht₀ ht₀T k) (le_max_left _ _))
        rintro _ ⟨s, hs, rfl⟩
        rcases le_total s t₀ with hst₀ | ht₀s
        · exact (herr_apply_le ht₀ ht₀T k s ⟨hs.1, hst₀⟩).trans (le_max_left _ _)
        · exact (le_csSup (htail_bdd k) ⟨s, ⟨ht₀s, hs.2⟩, rfl⟩).trans (le_max_right _ _))
  intro t ht; rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull_lim
    (fun _ ↦ norm_nonneg _) (fun k ↦ herr_apply_le hT.le le_rfl k t ht)

private lemma tendsto_picardSeq_of_nonneg_solution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T) {u₀ : C₀H n} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hf_mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b) (hg_mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b)
    {u : ℝ → C₀H n} (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u) :
    (∀ t ∈ Icc 0 T, ∀ η, 0 ≤ u t η) ∧
    (∀ k : ℕ, ∀ t ∈ Icc 0 T, ∀ η,
      0 ≤ picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η ∧
        picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η ≤ u t η) ∧
    (∀ t ∈ Icc 0 T, ∀ η,
      Tendsto (fun k ↦ picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η) atTop (𝓝 (u t η))) := by
  have hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a := fun a ha ↦ by simpa [hf₀] using hf_mono 0 a le_rfl ha
  have hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a := fun a ha ↦ by simpa [hg₀] using hg_mono 0 a le_rfl ha
  have hu_nn :=
    nonneg_of_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT hu₀_nn hf_nn hg_nn hu
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  let M : ℝ := max Mu₀ 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right Mu₀ (0 : ℝ)]
  have hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M :=
    fun t ht ↦ by dsimp [M]; linarith [hMu₀ t ht, le_max_left Mu₀ (0 : ℝ)]
  have hu_le_seq := picardSeq_nonneg_and_le_solution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hu₀_nn
    hf_nn hg_nn hf_mono hg_mono hu hu_nn
  have hlim_u := tendsto_picardSeq_of_norm_bound hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT hM u₀ hu hub
    fun k t ht ↦ (norm_zeroAtInfty_le (norm_nonneg (u t)) fun η ↦ by
      rw [abs_of_nonneg (hu_le_seq k t ht η).1]
      exact (hu_le_seq k t ht η).2.trans ((le_abs_self _).trans (abs_zeroAtInfty_le_norm
        (u t) η))).trans (hub t ht)
  exact ⟨hu_nn, hu_le_seq, fun t ht η ↦
    (zeroAtInftyEvalCLM n η).continuous.continuousAt.tendsto.comp (hlim_u t ht)⟩

private lemma duhamelOperator_congr_Icc (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ t₀ t : ℝ} (ht : t ∈ Icc 0 t₀) (u₀ : C₀H n) {w₁ w₂ : ℝ → C₀H n}
    (hw : EqOn w₁ w₂ (Icc 0 t₀)) :
    duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ w₁ t =
      duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ w₂ t := by
  rw [duhamelOperator_def, duhamelOperator_def]
  have h1 :
      (∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (memoryTerm hf hp₁ hf₀ γ w₁ s)) =
        ∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (memoryTerm hf hp₁ hf₀ γ w₂ s) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    refine congrArg (S₀ n hn (t - s)) ?_
    rw [memoryTerm_def, memoryTerm_def]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hs.1.le] at hτ
      rw [hw ⟨hτ.1.le, (hτ.2.trans hs.2).trans ht.2⟩])
  have h2 :
      (∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (w₁ s))) =
        ∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (hg.compZeroAtInfty hp₂ hg₀ (w₂ s)) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      rw [hw ⟨hs.1.le, hs.2.trans ht.2⟩])
  rw [h1, h2]

private noncomputable def localPicardSeq (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (u₀ : C₀H n) {u : ℝ → C₀H n}
    (hu_sol : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u) :
    ℕ → ℝ → C₀H n
  | 0 => extendIcc ht₀ (restrictIcc t₀ (hu_sol.1.mono (Icc_subset_Icc_right ht₀T)))
  | k + 1 => duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
      (localPicardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ ht₀ ht₀T u₀ hu_sol k)

private lemma localPicardSeq_properties (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T t₀ t₁ M : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hM : 0 < M) (hstep : t₁ - t₀ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ (3 * M + 1))
    (u₀ : C₀H n) {u : ℝ → C₀H n}
    (hu_sol : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hub : ∀ s ∈ Icc 0 t₁, ‖u s‖ ≤ M) (k : ℕ) :
    let uSeq := localPicardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ ht₀ (ht₀₁.trans ht₁T) u₀ hu_sol
    ContinuousOn (uSeq k) (Icc 0 t₁) ∧
    EqOn (uSeq k) u (Icc 0 t₀) ∧
    (∀ s ∈ Icc 0 t₁, ‖uSeq k s - u s‖ ≤ (1 / 2 : ℝ) ^ k * (2 * M)) ∧
    (∀ s ∈ Icc 0 t₁, ‖uSeq k s‖ ≤ 3 * M + 1) := by
  let M₁ : ℝ := 3 * M + 1
  have hM₁ : 0 < M₁ := by dsimp [M₁]; linarith
  have ht₀T : t₀ ≤ T := ht₀₁.trans ht₁T
  let uSeq := localPicardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ ht₀ ht₀T u₀ hu_sol
  have hcont₀ : ContinuousOn (uSeq 0) (Icc 0 t₁) :=
    (continuous_extendIcc ht₀
      (restrictIcc t₀ (hu_sol.1.mono (Icc_subset_Icc_right ht₀T)))).continuousOn
  have heq₀ : EqOn (uSeq 0) u (Icc 0 t₀) := fun s hs ↦ by
    dsimp only [uSeq, localPicardSeq]; rw [extendIcc_apply, clampIcc_of_mem hs, restrictIcc_apply]
  have hbd₀ : ∀ s ∈ Icc 0 t₁, ‖uSeq 0 s‖ ≤ M := fun s _ ↦ by
    dsimp only [uSeq, localPicardSeq]; rw [extendIcc_apply, restrictIcc_apply]
    exact hub (clampIcc ht₀ s).1 ⟨(clampIcc ht₀ s).2.1, (clampIcc ht₀ s).2.2.trans ht₀₁⟩
  induction k with
  | zero =>
    refine ⟨hcont₀, heq₀, fun s hs ↦ ?_, fun s hs ↦ by linarith [hbd₀ s hs]⟩
    simpa only [pow_zero, one_mul] using
      (norm_sub_le (uSeq 0 s) (u s)).trans (by linarith [hbd₀ s hs, hub s hs])
  | succ k ih =>
    rcases ih with ⟨ih_cont, ih_eq, ih_err, ih_bd⟩
    have hcont' : ContinuousOn (uSeq (k + 1)) (Icc 0 t₁) :=
      continuousOn_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ ih_cont
    have heq' : EqOn (uSeq (k + 1)) u (Icc 0 t₀) := fun s hs ↦ by
      dsimp only [uSeq, localPicardSeq]
      rw [duhamelOperator_congr_Icc hn hf hp₁ hf₀ hg hp₂ hg₀ hs u₀ ih_eq,
        ← hu_sol.2 s ⟨hs.1, hs.2.trans ht₀T⟩]
    have herr' : ∀ s ∈ Icc 0 t₁, ‖uSeq (k + 1) s - u s‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * (2 * M) := by
      intro s hs
      rcases le_total s t₀ with hst₀ | ht₀s
      · rw [heq' ⟨hs.1, hst₀⟩, sub_self, norm_zero]; positivity
      · have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₁T⟩
        dsimp only [uSeq, localPicardSeq]
        rw [hu_sol.2 s hsT]
        have hsplit := norm_duhamelOperator_sub_split_le (T := t₁) hn hf hp₁ hf₀ hg hp₂ hg₀ hγ
          ht₀ ht₀s hs.2 le_rfl le_rfl (by positivity) u₀ ih_cont
          (hu_sol.1.mono (Icc_subset_Icc_right ht₁T))
          (fun r hr ↦ ih_bd r ⟨hr.1, hr.2.trans ht₀₁⟩)
          (fun r hr ↦ by linarith [hub r ⟨hr.1, hr.2.trans ht₀₁⟩])
          (fun r hr ↦ ih_bd r ⟨ht₀.trans hr.1, hr.2⟩)
          (fun r hr ↦ by linarith [hub r ⟨ht₀.trans hr.1, hr.2⟩])
          (fun r hr ↦ by rw [ih_eq hr, sub_self, norm_zero])
          (fun r hr ↦ ih_err r ⟨ht₀.trans hr.1, hr.2⟩)
        have hlip := (smallStepOfBound_le_bounds hf.1 hg.1 hγ hM₁
          (sub_nonneg.mpr ht₀₁) hstep).2
        have h12 :
            (2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₁ ^ (p₁ - 1) +
              2 * c₂ * (t₁ - t₀) * M₁ ^ (p₂ - 1)) * ((1 / 2 : ℝ) ^ k * (2 * M)) ≤
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (2 * M)) :=
          mul_le_mul_of_nonneg_right hlip (by positivity)
        have hmul0 :
            (2 * c₁ * (t₁ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M₁ ^ (p₁ - 1) +
              2 * c₂ * t₁ * M₁ ^ (p₂ - 1)) * (0 : ℝ) = 0 := by ring
        have heq_pow : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (2 * M)) =
            (1 / 2 : ℝ) ^ (k + 1) * (2 * M) := by rw [pow_succ']; ring
        linarith [hsplit, hlip, h12, hmul0, heq_pow]
    have hbd' : ∀ s ∈ Icc 0 t₁, ‖uSeq (k + 1) s‖ ≤ M₁ := fun s hs ↦ by
      have htri : ‖uSeq (k + 1) s‖ ≤ ‖uSeq (k + 1) s - u s‖ + ‖u s‖ := by
        simpa [sub_add_cancel] using norm_add_le (uSeq (k + 1) s - u s) (u s)
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hm1 : (1 / 2 : ℝ) ^ (k + 1) * (2 * M) ≤ 2 * M := by nlinarith
      linarith [htri, herr' s hs, hm1, hub s hs]
    exact ⟨hcont', heq', herr', hbd'⟩

private lemma tendsto_localPicardSeq (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T t₀ t₁ M : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hM : 0 < M) (hstep : t₁ - t₀ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ (3 * M + 1))
    (u₀ : C₀H n) {u : ℝ → C₀H n}
    (hu_sol : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hub : ∀ s ∈ Icc 0 t₁, ‖u s‖ ≤ M) (s : ℝ) (hs : s ∈ Icc 0 t₁) :
    Tendsto
      (fun k ↦ localPicardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ ht₀ (ht₀₁.trans ht₁T) u₀ hu_sol k s)
      atTop (𝓝 (u s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (2 * M)) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * M)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
    (fun _ ↦ norm_nonneg _) fun k ↦
      (localPicardSeq_properties hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₀ ht₀₁ ht₁T hM hstep
        u₀ hu_sol hub k).2.2.1 s hs

private lemma localPicardSeq_nonneg_and_mono (hn : 1 ≤ n)
    {c₁ p₁ c₂ p₂ c₁' c₂' : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hf' : IsPowerLipschitz c₁' p₁ f') (hf'₀ : f' 0 = 0)
    (hg' : IsPowerLipschitz c₂' p₂ g') (hg'₀ : g' 0 = 0)
    {γ T t₀ t₁ M : ℝ} (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hM : 0 < M)
    (hstep_u : t₁ - t₀ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ (3 * M + 1))
    (hstep_v : t₁ - t₀ ≤ smallStepOfBound c₁' p₁ c₂' p₂ γ (3 * M + 1))
    {u₀ v₀ : C₀H n} (hu₀_nn : ∀ η, 0 ≤ u₀ η) (hu₀v₀ : ∀ η, u₀ η ≤ v₀ η)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    (hf_mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f' b)
    (hg_mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g' b)
    {u v : ℝ → C₀H n}
    (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hv : IsGeneralMildSolutionOn hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ γ v₀ T v)
    (hub : ∀ s ∈ Icc 0 t₁, ‖u s‖ ≤ M) (hvb : ∀ s ∈ Icc 0 t₁, ‖v s‖ ≤ M)
    (huv₀ : ∀ s ∈ Icc 0 t₀, ∀ η, 0 ≤ u s η ∧ u s η ≤ v s η) (k : ℕ) :
    ∀ s ∈ Icc 0 t₁, ∀ η : HeisenbergGroupN n,
      0 ≤ localPicardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ ht₀ (ht₀₁.trans ht₁T) u₀ hu k s η ∧
      localPicardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ ht₀ (ht₀₁.trans ht₁T) u₀ hu k s η ≤
        localPicardSeq hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ ht₀ (ht₀₁.trans ht₁T) v₀ hv k s η := by
  induction k with
  | zero =>
    intro s _ η
    dsimp only [localPicardSeq]
    rw [extendIcc_apply, extendIcc_apply, restrictIcc_apply, restrictIcc_apply]
    exact huv₀ (clampIcc ht₀ s).1 (clampIcc ht₀ s).2 η
  | succ k ih =>
    intro s hs η
    have hcu := (localPicardSeq_properties hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₀ ht₀₁ ht₁T hM
      hstep_u u₀ hu hub k).1
    have hcv := (localPicardSeq_properties hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ hγ ht₀ ht₀₁ ht₁T hM
      hstep_v v₀ hv hvb k).1
    dsimp only [localPicardSeq]
    exact ⟨duhamelOperator_nonneg hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hs.1 hs.2 hu₀_nn hcu
        (fun r hr ξ ↦ (ih r hr ξ).1) hf_nn hg_nn η,
      duhamelOperator_mono hn hf hp₁ hf₀ hg hp₂ hg₀ hf' hf'₀ hg' hg'₀ hγ hs.1 hs.2
        hu₀v₀ hcu hcv ih hf_mono hg_mono η⟩

private noncomputable def posPartZeroAtInfty {n : ℕ} (w : C₀H n) : C₀H n where
  toFun η := max (w η) 0
  continuous_toFun := (map_continuous w).max continuous_const
  zero_at_infty' := by
    have h0 := ((continuous_id.max (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))).tendsto
      (0 : ℝ)).comp (zero_at_infty w)
    simpa [Function.comp_def] using h0

private lemma posPartZeroAtInfty_apply {n : ℕ} (w : C₀H n) (η : HeisenbergGroupN n) :
    posPartZeroAtInfty w η = max (w η) 0 := rfl

private lemma norm_posPartZeroAtInfty_le {n : ℕ} (w : C₀H n) :
    ‖posPartZeroAtInfty w‖ ≤ ‖w‖ :=
  norm_zeroAtInfty_le (norm_nonneg w) fun η ↦ by
    rw [posPartZeroAtInfty_apply, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (abs_zeroAtInfty_le_norm w η)) (norm_nonneg w)

private lemma continuous_posPartZeroAtInfty {n : ℕ} :
    Continuous (posPartZeroAtInfty (n := n)) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨ε, hε, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  refine (norm_zeroAtInfty_le (norm_nonneg (v - w)) fun η ↦ ?_).trans_lt hv
  rw [sub_apply, posPartZeroAtInfty_apply, posPartZeroAtInfty_apply]
  have hmax : ∀ a b : ℝ, |max a (0 : ℝ) - max b 0| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]
  exact (hmax (v η) (w η)).trans (abs_zeroAtInfty_le_norm (v - w) η)

/-- Unconditional nonnegativity of mild supersolutions on $[0, T]$ when $u_0 \ge 0$ and
$f, g \ge 0$ on $[0, \infty)$ (`FK22072025.tex`, Section 2.3, equation `\eqref{lambdafg}`). -/
theorem nonneg_of_isMildSupersolutionOn (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    {v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hv : IsMildSupersolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T v) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ v t η := by
  let vPlus : ℝ → C₀H n := fun t ↦ posPartZeroAtInfty (v t)
  have hvPlus_cont : ContinuousOn vPlus (Icc 0 T) :=
    continuous_posPartZeroAtInfty.comp_continuousOn hv.1
  have hvPlus_nn : ∀ s ∈ Icc 0 T, ∀ η, 0 ≤ vPlus s η := fun _ _ _ ↦ le_max_right _ _
  obtain ⟨Mv₀, hMv₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  let M : ℝ := max Mv₀ 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right Mv₀ (0 : ℝ)]
  have hvb : ∀ s ∈ Icc 0 T, ‖v s‖ ≤ M := fun s hs ↦ by
    dsimp [M]; linarith [hMv₀ s hs, le_max_left Mv₀ (0 : ℝ)]
  have hvPlus_b : ∀ s ∈ Icc 0 T, ‖vPlus s‖ ≤ M := fun s hs ↦
    (norm_posPartZeroAtInfty_le (v s)).trans (hvb s hs)
  let δ : ℝ := smallStepOfBound c₁ p₁ c₂ p₂ γ M
  have hδ : 0 < δ := smallStepOfBound_pos hf.1 hg.1 hγ hM
  refine step_induction_Icc (P := fun b ↦ ∀ s ∈ Icc 0 b, ∀ η, 0 ≤ v s η) hT hδ
    (fun s hs η ↦ ?_) (fun t₀ ht₀ ht₀T hv₀ ↦ ?_)
  · have hs0 : s = 0 := by linarith [hs.1, hs.2]
    subst hs0
    have h0 : u₀ η = duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v 0 η := by
      simp [duhamelOperator_def]
    exact (hu₀_nn η).trans (h0 ▸ hv.2 0 ⟨le_rfl, hT.le⟩ η)
  · let t₁ : ℝ := min (t₀ + δ) T
    have ht₀₁ : t₀ ≤ t₁ := le_min (by linarith) ht₀T
    have ht₁T : t₁ ≤ T := min_le_right _ _
    have ht_sub : t₁ - t₀ ≤ δ := by linarith [min_le_left (t₀ + δ) T]
    let S : Set ℝ := (fun s ↦ ‖vPlus s - v s‖) '' Icc t₀ t₁
    have hS_ne : S.Nonempty := ⟨‖vPlus t₀ - v t₀‖, ⟨t₀, ⟨le_rfl, ht₀₁⟩, rfl⟩⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hvPlus_cont.sub hv.1).mono (Icc_subset_Icc ht₀ ht₁T)).norm)
    have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨s, hs, rfl⟩; simpa using hB s hs⟩
    let R : ℝ := sSup S
    have hR : 0 ≤ R := (norm_nonneg _).trans (le_csSup hS_bdd ⟨t₀, ⟨le_rfl, ht₀₁⟩, rfl⟩)
    have hR_le : R ≤ (1 / 2 : ℝ) * R := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have hpt : ‖vPlus t - v t‖ ≤
          ‖duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ vPlus t -
            duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v t‖ := by
        refine norm_zeroAtInfty_le (norm_nonneg _) fun η ↦ ?_
        rw [sub_apply, posPartZeroAtInfty_apply]
        rcases le_total 0 (v t η) with hvt | hvt
        · rw [max_eq_left hvt, sub_self, abs_zero]; exact norm_nonneg _
        · rw [max_eq_right hvt, zero_sub, abs_of_nonneg (neg_nonneg.mpr hvt)]
          have hdu_plus := duhamelOperator_nonneg hn hf hp₁ hf₀ hg hp₂ hg₀ hγ
            (ht₀.trans ht.1) (ht.2.trans ht₁T) hu₀_nn hvPlus_cont hvPlus_nn hf_nn hg_nn η
          have hdu_v := hv.2 t ⟨ht₀.trans ht.1, ht.2.trans ht₁T⟩ η
          have hsub : -v t η ≤ (duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ vPlus t -
              duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ v t) η := by
            rw [sub_apply]; linarith
          exact hsub.trans ((le_abs_self _).trans (abs_zeroAtInfty_le_norm _ η))
      have hsplit := norm_duhamelOperator_sub_split_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ
        ht₀ ht.1 ht.2 ht₁T le_rfl hR u₀ hvPlus_cont hv.1
        (fun s hs ↦ hvPlus_b s ⟨hs.1, hs.2.trans (ht₀₁.trans ht₁T)⟩)
        (fun s hs ↦ hvb s ⟨hs.1, hs.2.trans (ht₀₁.trans ht₁T)⟩)
        (fun s hs ↦ hvPlus_b s ⟨ht₀.trans hs.1, hs.2.trans ht₁T⟩)
        (fun s hs ↦ hvb s ⟨ht₀.trans hs.1, hs.2.trans ht₁T⟩)
        (fun s hs ↦ by
          have heq : vPlus s = v s := by
            ext η; dsimp only [vPlus]; rw [posPartZeroAtInfty_apply, max_eq_left (hv₀ s hs η)]
          rw [heq, sub_self, norm_zero])
        (fun s hs ↦ le_csSup hS_bdd ⟨s, hs, rfl⟩)
      have hlip := (smallStepOfBound_le_bounds hf.1 hg.1 hγ hM (sub_nonneg.mpr ht₀₁) ht_sub).2
      have h12 :
          (2 * c₁ * ((t₁ - t₀) ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
            2 * c₂ * (t₁ - t₀) * M ^ (p₂ - 1)) * R ≤ (1 / 2 : ℝ) * R :=
        mul_le_mul_of_nonneg_right hlip hR
      have hmul0 :
          (2 * c₁ * (T ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M ^ (p₁ - 1) +
            2 * c₂ * T * M ^ (p₂ - 1)) * (0 : ℝ) = 0 := by ring
      linarith [hpt, hsplit, h12, hmul0]
    have hR0 : R = 0 := by linarith
    intro s hs η
    rcases le_total s t₀ with hst₀ | ht₀s
    · exact hv₀ s ⟨hs.1, hst₀⟩ η
    · have hnorm0 : ‖vPlus s - v s‖ = 0 :=
        le_antisymm ((le_csSup hS_bdd ⟨s, ⟨ht₀s, hs.2⟩, rfl⟩).trans hR0.le) (norm_nonneg _)
      have heq : vPlus s = v s := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      rw [← heq]
      exact hvPlus_nn s ⟨hs.1, hs.2.trans ht₁T⟩ η

/-- **Theorem 2.6(i)**: Pointwise comparison principle between two
generalized mild solutions $u(t; u_0, f, g)$ and $v(t; v_0, \tilde{f}, \tilde{g})$ on $[0, T]$
assuming $f, g \ge 0$ on $[0, \infty)$ (`FK22072025.tex`, lines 380–385 and 413; see
`comparison_counterexample_neg` and `README.md#formalization-notes`). -/
theorem comparison_principle_solutions (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ c₁' c₂' : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hf' : IsPowerLipschitz c₁' p₁ f') (hf'₀ : f' 0 = 0)
    (hg' : IsPowerLipschitz c₂' p₂ g') (hg'₀ : g' 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T)
    {u₀ v₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η) (hu₀v₀ : ∀ η, u₀ η ≤ v₀ η)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    (hf_mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f' b)
    (hg_mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g' b)
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hv : IsGeneralMildSolutionOn hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ γ v₀ T v) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η ∧ u t η ≤ v t η := by
  have hu_nn :=
    nonneg_of_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT hu₀_nn hf_nn hg_nn hu
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨Mv₀, hMv₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  let M : ℝ := max (max Mu₀ Mv₀) 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right (max Mu₀ Mv₀) (0 : ℝ)]
  have hub : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ M := fun s hs ↦ by
    dsimp [M]; linarith [hMu₀ s hs, le_max_left Mu₀ Mv₀, le_max_left (max Mu₀ Mv₀) (0 : ℝ)]
  have hvb : ∀ s ∈ Icc 0 T, ‖v s‖ ≤ M := fun s hs ↦ by
    dsimp [M]; linarith [hMv₀ s hs, le_max_right Mu₀ Mv₀, le_max_left (max Mu₀ Mv₀) (0 : ℝ)]
  let M₁ : ℝ := 3 * M + 1
  let δ : ℝ := min (smallStepOfBound c₁ p₁ c₂ p₂ γ M₁) (smallStepOfBound c₁' p₁ c₂' p₂ γ M₁)
  have hM₁ : 0 < M₁ := by dsimp [M₁]; linarith
  have hδ : 0 < δ := lt_min (smallStepOfBound_pos hf.1 hg.1 hγ hM₁)
    (smallStepOfBound_pos hf'.1 hg'.1 hγ hM₁)
  have huv_le : ∀ s ∈ Icc 0 T, ∀ η, u s η ≤ v s η :=
    step_induction_Icc (P := fun b ↦ ∀ s ∈ Icc 0 b, ∀ η, u s η ≤ v s η) hT hδ
      (fun s hs η ↦ by
        have hs0 : s = 0 := by linarith [hs.1, hs.2]
        subst hs0
        have hu0 : u 0 = u₀ := by simpa [duhamelOperator_def] using hu.2 0 ⟨le_rfl, hT.le⟩
        have hv0 : v 0 = v₀ := by simpa [duhamelOperator_def] using hv.2 0 ⟨le_rfl, hT.le⟩
        rw [hu0, hv0]
        exact hu₀v₀ η)
      (fun t₀ ht₀ ht₀T huv₀ s hs η ↦ by
        let t₁ : ℝ := min (t₀ + δ) T
        have ht₀₁ : t₀ ≤ t₁ := le_min (by linarith) ht₀T
        have ht₁T : t₁ ≤ T := min_le_right _ _
        have hstep_u : t₁ - t₀ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ M₁ := by
          linarith [min_le_left (t₀ + δ) T,
            min_le_left (smallStepOfBound c₁ p₁ c₂ p₂ γ M₁)
              (smallStepOfBound c₁' p₁ c₂' p₂ γ M₁)]
        have hstep_v : t₁ - t₀ ≤ smallStepOfBound c₁' p₁ c₂' p₂ γ M₁ := by
          linarith [min_le_left (t₀ + δ) T,
            min_le_right (smallStepOfBound c₁ p₁ c₂ p₂ γ M₁)
              (smallStepOfBound c₁' p₁ c₂' p₂ γ M₁)]
        have hlim_u := (zeroAtInftyEvalCLM n η).continuous.continuousAt.tendsto.comp
          (tendsto_localPicardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₀ ht₀₁ ht₁T hM hstep_u u₀ hu
            (fun r hr ↦ hub r ⟨hr.1, hr.2.trans ht₁T⟩) s hs)
        have hlim_v := (zeroAtInftyEvalCLM n η).continuous.continuousAt.tendsto.comp
          (tendsto_localPicardSeq hn hf' hp₁ hf'₀ hg' hp₂ hg'₀ hγ ht₀ ht₀₁ ht₁T hM hstep_v
            v₀ hv (fun r hr ↦ hvb r ⟨hr.1, hr.2.trans ht₁T⟩) s hs)
        have hmono := localPicardSeq_nonneg_and_mono hn hf hp₁ hf₀ hg hp₂ hg₀ hf' hf'₀ hg' hg'₀
          hγ ht₀ ht₀₁ ht₁T hM hstep_u hstep_v hu₀_nn hu₀v₀ hf_nn hg_nn hf_mono hg_mono hu hv
          (fun r hr ↦ hub r ⟨hr.1, hr.2.trans ht₁T⟩)
          (fun r hr ↦ hvb r ⟨hr.1, hr.2.trans ht₁T⟩)
          (fun r hr ξ ↦ ⟨hu_nn r ⟨hr.1, hr.2.trans ht₀T⟩ ξ, huv₀ r hr ξ⟩)
        exact le_of_tendsto_of_tendsto hlim_u hlim_v
          (Eventually.of_forall fun k ↦ (hmono k s hs η).2))
  exact fun t ht η ↦ ⟨hu_nn t ht η, huv_le t ht η⟩

/-- **Theorem 2.6(ii)**: Pointwise comparison principle between a mild
solution $u$ ($u_0 \ge 0$) and a mild supersolution $v$ on $[0, T]$ under nonnegative monotone
nonlinearities (`FK22072025.tex`, lines 386 and 406–416; see `README.md#formalization-notes`). -/
theorem comparison_principle_supersolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hf_mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b)
    (hg_mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b)
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hv : IsMildSupersolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T v) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η ∧ u t η ≤ v t η := by
  have hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a := fun a ha ↦ by simpa [hf₀] using hf_mono 0 a le_rfl ha
  have hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a := fun a ha ↦ by simpa [hg₀] using hg_mono 0 a le_rfl ha
  have hv_nn :=
    nonneg_of_isMildSupersolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT hu₀_nn hf_nn hg_nn hv
  obtain ⟨hu_nn, hu_le_seq, hpt_u⟩ :=
    tendsto_picardSeq_of_nonneg_solution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT hu₀_nn hf_mono hg_mono hu
  let wSeq : ℕ → ℝ → C₀H n :=
    Nat.rec v fun _ prev ↦ duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ prev
  have hw_cont : ∀ k : ℕ, ContinuousOn (wSeq k) (Icc 0 T) := by
    intro k; induction k with
    | zero => exact hv.1
    | succ k ih => exact continuousOn_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ ih
  have hw_bounds : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ∀ η, 0 ≤ wSeq k t η ∧ wSeq k t η ≤ v t η := by
    intro k; induction k with
    | zero => intro t ht η; exact ⟨hv_nn t ht η, le_rfl⟩
    | succ k ih =>
      intro t ht η
      exact ⟨duhamelOperator_nonneg hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht.1 ht.2 hu₀_nn (hw_cont k)
          (fun s hs ξ ↦ (ih s hs ξ).1) hf_nn hg_nn η,
        (duhamelOperator_mono hn hf hp₁ hf₀ hg hp₂ hg₀ hf hf₀ hg hg₀ hγ ht.1 ht.2
          (fun _ ↦ le_rfl) (hw_cont k) hv.1 ih hf_mono hg_mono η).trans (hv.2 t ht η)⟩
  have hu_le_w : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ∀ η,
    picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ k t η ≤ wSeq k t η := by
    intro k; induction k with
    | zero => intro t ht η; exact (heatSemigroup_le_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀
        hγ ht.1 ht.2 u₀ hv.1 hv_nn hf_nn hg_nn η).trans (hv.2 t ht η)
    | succ k ih =>
      intro t ht η
      exact duhamelOperator_mono hn hf hp₁ hf₀ hg hp₂ hg₀ hf hf₀ hg hg₀ hγ ht.1 ht.2
        (fun _ ↦ le_rfl) (continuousOn_picardSeq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀ k (T := T))
        (hw_cont k) (fun s hs ξ ↦ ⟨(hu_le_seq k s hs ξ).1, ih s hs ξ⟩) hf_mono hg_mono η
  exact fun t ht η ↦ ⟨hu_nn t ht η, le_of_tendsto (hpt_u t ht η)
    (Eventually.of_forall fun k ↦ (hu_le_w k t ht η).trans (hw_bounds k t ht η).2)⟩

/-- Pure-power specialization of Theorem 2.6(i) for `signedPower p₁` and `signedPower p₂`. -/
theorem power_comparison_principle_solutions (hn : 1 ≤ n) {p₁ p₂ γ T : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ : γ < 1) (hT : 0 < T)
    {u₀ v₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η) (hu₀v₀ : ∀ η, u₀ η ≤ v₀ η)
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u)
    (hv : IsMildSolutionOn hn hp₁ hp₂ γ v₀ T v) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η ∧ u t η ≤ v t η :=
  comparison_principle_solutions hn
    (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂)
    (isPowerLipschitz_signedPower hp₁) (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) (signedPower_zero p₂)
    hγ hT hu₀_nn hu₀v₀
    (fun _ ha ↦ (signedPower_of_nonneg (zero_lt_one.trans hp₁) ha).symm ▸
      Real.rpow_nonneg ha _)
    (fun _ ha ↦ (signedPower_of_nonneg (zero_lt_one.trans hp₂) ha).symm ▸
      Real.rpow_nonneg ha _)
    (fun _ _ _ hab ↦ monotone_signedPower hp₁ hab) (fun _ _ _ hab ↦ monotone_signedPower hp₂ hab)
    hu hv

/-- Pure-power specialization of Theorem 2.6(ii) for `signedPower p₁` and `signedPower p₂`. -/
theorem power_comparison_principle_supersolution (hn : 1 ≤ n) {p₁ p₂ γ T : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ : γ < 1) (hT : 0 < T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    {u v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u)
    (hv : IsMildSupersolutionOn hn (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
      (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀ T v) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η ∧ u t η ≤ v t η :=
  comparison_principle_supersolution hn
    (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂)
    hγ hT hu₀_nn
    (fun _ _ _ hab ↦ monotone_signedPower hp₁ hab) (fun _ _ _ hab ↦ monotone_signedPower hp₂ hab)
    hu hv

private noncomputable def koranyiBump {r₁ r₂ : ℝ} (hr : r₁ < r₂) (_hr₂ : 0 < r₂) : C₀H 1 where
  toFun η := max 0 (min 1 ((r₂ - koranyiNorm η) / (r₂ - r₁)))
  continuous_toFun :=
    continuous_const.max
      (continuous_const.min ((continuous_const.sub continuous_koranyiNorm).div_const _))
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine mem_cocompact.mpr ⟨closedBall (1 : HeisenbergGroupN 1) r₂,
      isCompact_closedBall_one r₂, fun η hη ↦ ?_⟩
    have hgt : r₂ < koranyiNorm η := by
      simpa [mem_closedBall, HeisenbergGroupN.dist_eq, inv_one, one_mul, not_le] using hη
    have hdiv : (r₂ - koranyiNorm η) / (r₂ - r₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt.le) (sub_pos.mpr hr).le
    have h0 : max 0 (min 1 ((r₂ - koranyiNorm η) / (r₂ - r₁))) = 0 :=
      max_eq_left (min_le_of_right_le hdiv)
    simpa [h0, Real.dist_eq] using hε

private lemma koranyiBump_nonneg {r₁ r₂ : ℝ} (hr : r₁ < r₂) (hr₂ : 0 < r₂)
    (η : HeisenbergGroupN 1) : 0 ≤ koranyiBump hr hr₂ η := le_max_left _ _

private lemma koranyiBump_le_one {r₁ r₂ : ℝ} (hr : r₁ < r₂) (hr₂ : 0 < r₂)
    (η : HeisenbergGroupN 1) : koranyiBump hr hr₂ η ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma koranyiBump_eq_one {r₁ r₂ : ℝ} (hr : r₁ < r₂) (hr₂ : 0 < r₂)
    {η : HeisenbergGroupN 1} (hη : koranyiNorm η ≤ r₁) : koranyiBump hr hr₂ η = 1 := by
  have h1 : 1 ≤ (r₂ - koranyiNorm η) / (r₂ - r₁) :=
    (one_le_div (sub_pos.mpr hr)).mpr (by linarith)
  simp [koranyiBump, min_eq_left h1]

private lemma koranyiBump_eq_zero {r₁ r₂ : ℝ} (hr : r₁ < r₂) (hr₂ : 0 < r₂)
    {η : HeisenbergGroupN 1} (hη : r₂ ≤ koranyiNorm η) : koranyiBump hr hr₂ η = 0 :=
  max_eq_left (min_le_of_right_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη) (sub_pos.mpr hr).le))

private lemma norm_koranyiBump_le_one {r₁ r₂ : ℝ} (hr : r₁ < r₂) (hr₂ : 0 < r₂) :
    ‖koranyiBump hr hr₂‖ ≤ 1 :=
  norm_zeroAtInfty_le zero_le_one fun η ↦ by
    rw [abs_of_nonneg (koranyiBump_nonneg hr hr₂ η)]
    exact koranyiBump_le_one hr hr₂ η

private lemma exists_generalMildSolutionOn_of_bounded (hn : 1 ≤ n) {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz 0 2 (fun _ ↦ (0 : ℝ)))
    {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hf_bd : ∀ x, |f x| ≤ B) (u₀ : C₀H n) :
    ∃ u : ℝ → C₀H n, IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg one_lt_two rfl 0 u₀ T u := by
  let R : ℝ := ‖u₀‖ + T ^ 2 * B + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨δ, hδ, hex⟩ :=
    exists_extension_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg one_lt_two rfl
      (γ := 0) (R := R) (T_bd := T) (by norm_num) hR hT.le
  refine step_induction_Icc
    (P := fun b ↦ b ≤ T →
      ∃ u : ℝ → C₀H n, IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg one_lt_two rfl 0 u₀ b u)
    hT hδ
    (fun _ ↦ ⟨fun _ ↦ u₀, continuousOn_const, fun t ht ↦ by
      have ht0 : t = 0 := by linarith [ht.1, ht.2]
      subst ht0; simp [duhamelOperator_def]⟩)
    (fun t₀ ht₀ ht₀T ih _ ↦ by
      obtain ⟨u, hu⟩ := ih ht₀T
      have hub : ∀ t ∈ Icc 0 t₀, ‖u t‖ ≤ R := fun t ht ↦ by
        rw [hu.2 t ht, duhamelOperator_def]
        have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN n) one_lt_two rfl (u s) = 0 :=
          fun s ↦ by ext ξ; rfl
        simp only [hg0, map_zero, intervalIntegral.integral_zero, add_zero]
        have hmem_bd : ∀ s ∈ Ioc 0 t,
            ‖S₀ n hn (t - s) (memoryTerm hf hp₁ hf₀ 0 u s)‖ ≤ T * B := fun s hs ↦ by
          refine (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (t - s) _).trans ?_
          rw [memoryTerm_def]
          have hint : IntervalIntegrable (fun _ : ℝ ↦ B) volume 0 s := intervalIntegrable_const
          refine (intervalIntegral.norm_integral_le_of_norm_le hs.1.le
            (Eventually.of_forall fun τ hτ ↦ ?_) hint).trans ?_
          · rw [norm_smul, neg_zero, Real.rpow_zero, norm_one, one_mul]
            exact norm_zeroAtInfty_le hB fun ξ ↦ hf_bd _
          · simpa using mul_le_mul_of_nonneg_right (hs.2.trans (ht.2.trans ht₀T)) hB
        have hdu_bd : ‖∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (memoryTerm hf hp₁ hf₀ 0 u s)‖ ≤
            T ^ 2 * B := by
          calc ‖∫ s in (0 : ℝ)..t, S₀ n hn (t - s) (memoryTerm hf hp₁ hf₀ 0 u s)‖
              ≤ ∫ _ in (0 : ℝ)..t, (T * B : ℝ) :=
                intervalIntegral.norm_integral_le_of_norm_le ht.1
                  (Eventually.of_forall hmem_bd) intervalIntegrable_const
            _ = t * (T * B) := by simp; ring
            _ ≤ T * (T * B) :=
                mul_le_mul_of_nonneg_right (ht.2.trans ht₀T) (mul_nonneg hT.le hB)
            _ = T ^ 2 * B := by ring
        have htri := (norm_add_le _ _).trans
          (add_le_add (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn t u₀) hdu_bd)
        dsimp [R]; linarith
      obtain ⟨uExt, -, huExt⟩ := hex ht₀ ht₀T hu hub
      exact ⟨uExt, huExt.1.mono (Icc_subset_Icc_right (min_le_left _ _)),
        fun t ht ↦ huExt.2 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩)
    le_rfl

private lemma isPowerLipschitz_neg_div {A : ℝ} (hA : 0 ≤ A) :
    IsPowerLipschitz A 2 (fun x : ℝ ↦ -A * (x ^ 2 / (1 + x ^ 2))) := by
  refine ⟨hA, fun u v ↦ ?_⟩
  have hu1 : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hv1 : (1 : ℝ) ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg v]
  have hden1 : (1 : ℝ) ≤ (1 + u ^ 2) * (1 + v ^ 2) := by nlinarith
  have heq : -A * (u ^ 2 / (1 + u ^ 2)) - -A * (v ^ 2 / (1 + v ^ 2)) =
      -A * ((u - v) * (u + v) / ((1 + u ^ 2) * (1 + v ^ 2))) := by
    field_simp [(by positivity : 1 + u ^ 2 ≠ 0), (by positivity : 1 + v ^ 2 ≠ 0)]; ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hA, abs_div,
    abs_of_nonneg (zero_le_one.trans hden1), abs_mul]
  have hdiv : |u - v| * |u + v| / ((1 + u ^ 2) * (1 + v ^ 2)) ≤ |u - v| * (|u| + |v|) :=
    (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hden1).trans
      (mul_le_mul_of_nonneg_left (abs_add_le u v) (abs_nonneg _))
  have hrpow : (|u| : ℝ) ^ ((2 : ℝ) - 1) + |v| ^ ((2 : ℝ) - 1) = |u| + |v| := by
    norm_num
  rw [hrpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdiv hA

private lemma isPowerLipschitz_bump_sq {A : ℝ} (hA : 0 ≤ A) :
    IsPowerLipschitz (2 * A) 2 (fun x : ℝ ↦ A * min (x ^ 2) (max 0 (25 - x ^ 2))) := by
  refine ⟨by linarith, fun u v ↦ ?_⟩
  have hmin_sub : ∀ x y z w : ℝ, min x y - min z w ≤ |x - z| + |y - w| := fun x y z w ↦ by
    rcases le_total z w with hzw | hwz
    · rw [min_eq_left hzw]
      linarith [min_le_left x y, le_abs_self (x - z), abs_nonneg (y - w)]
    · rw [min_eq_right hwz]
      linarith [min_le_right x y, le_abs_self (y - w), abs_nonneg (x - z)]
  have hmin_le : ∀ a b c d : ℝ, |min a b - min c d| ≤ |a - c| + |b - d| := fun a b c d ↦
    abs_sub_le_iff.mpr ⟨hmin_sub a b c d, by
      linarith [hmin_sub c d a b, abs_sub_comm a c, abs_sub_comm b d]⟩
  have hmax_sub : ∀ x y : ℝ, max (0 : ℝ) x - max 0 y ≤ |x - y| := fun x y ↦ by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left hx]
      linarith [le_max_left (0 : ℝ) y, abs_nonneg (x - y)]
    · rw [max_eq_right hx]
      linarith [le_max_right (0 : ℝ) y, le_abs_self (x - y)]
  have hmax0 : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b ↦
    abs_sub_le_iff.mpr ⟨hmax_sub a b, by linarith [hmax_sub b a, abs_sub_comm a b]⟩
  have hsq : |u ^ 2 - v ^ 2| ≤ |u - v| * (|u| + |v|) := by
    rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le u v) (abs_nonneg _)
  have h1 : |min (u ^ 2) (max 0 (25 - u ^ 2)) - min (v ^ 2) (max 0 (25 - v ^ 2))| ≤
      2 * |u ^ 2 - v ^ 2| := by
    have hm := hmin_le (u ^ 2) (max 0 (25 - u ^ 2)) (v ^ 2) (max 0 (25 - v ^ 2))
    have h2 : |max 0 (25 - u ^ 2) - max 0 (25 - v ^ 2)| ≤ |u ^ 2 - v ^ 2| :=
      (hmax0 (25 - u ^ 2) (25 - v ^ 2)).trans (by
        rw [show (25 - u ^ 2) - (25 - v ^ 2) = -(u ^ 2 - v ^ 2) by ring, abs_neg])
    linarith
  have hrpow : (|u| : ℝ) ^ ((2 : ℝ) - 1) + |v| ^ ((2 : ℝ) - 1) = |u| + |v| := by norm_num
  rw [← mul_sub, abs_mul, abs_of_nonneg hA, hrpow]
  calc A * |min (u ^ 2) (max 0 (25 - u ^ 2)) - min (v ^ 2) (max 0 (25 - v ^ 2))|
      ≤ A * (2 * |u ^ 2 - v ^ 2|) := mul_le_mul_of_nonneg_left h1 hA
    _ ≤ A * (2 * (|u - v| * (|u| + |v|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two) hA
    _ = 2 * A * |u - v| * (|u| + |v|) := by ring

private lemma semigroup_le_complement {r M : ℝ} (hr : 0 ≤ r) (_hM : 0 ≤ M)
    {w χ : C₀H 1} (hw : ∀ ξ, w ξ ≤ M * (1 - χ ξ)) :
    S₀ 1 le_rfl r w 1 ≤ M * (1 - S₀ 1 le_rfl r χ 1) := by
  have hn : (1 : ℕ) ≤ 1 := le_rfl
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [heisenbergHeatSemigroupZeroAtInfty_zero]; exact hw 1
  · rw [heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroupZeroAtInfty_apply,
      heisenbergHeatSemigroup_eq_right hr_pos, heisenbergHeatSemigroup_eq_right hr_pos]
    have hint_w : Integrable (fun ζ : HeisenbergGroupN 1 ↦
        w ((1 : HeisenbergGroupN 1) * ζ⁻¹) * heisenbergHeatKernel 1 r ζ) :=
      ((integrable_heisenbergHeatKernel hn hr_pos).const_mul ‖w‖).mono'
        (((map_continuous w).comp (continuous_const.mul continuous_inv)).mul
          (continuous_heisenbergHeatKernel hn hr_pos)).aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (heisenbergHeatKernel_nonneg hn r ζ)]
          exact mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm w _)
            (heisenbergHeatKernel_nonneg hn r ζ))
    have hint_χ : Integrable (fun ζ : HeisenbergGroupN 1 ↦
        χ ((1 : HeisenbergGroupN 1) * ζ⁻¹) * heisenbergHeatKernel 1 r ζ) :=
      ((integrable_heisenbergHeatKernel hn hr_pos).const_mul ‖χ‖).mono'
        (((map_continuous χ).comp (continuous_const.mul continuous_inv)).mul
          (continuous_heisenbergHeatKernel hn hr_pos)).aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (heisenbergHeatKernel_nonneg hn r ζ)]
          exact mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm χ _)
            (heisenbergHeatKernel_nonneg hn r ζ))
    have hint_rhs : Integrable (fun ζ : HeisenbergGroupN 1 ↦
        M * heisenbergHeatKernel 1 r ζ -
          M * (χ ((1 : HeisenbergGroupN 1) * ζ⁻¹) * heisenbergHeatKernel 1 r ζ)) :=
      ((integrable_heisenbergHeatKernel hn hr_pos).const_mul M).sub (hint_χ.const_mul M)
    calc ∫ ζ : HeisenbergGroupN 1, w (1 * ζ⁻¹) * heisenbergHeatKernel 1 r ζ
        ≤ ∫ ζ : HeisenbergGroupN 1, (M * heisenbergHeatKernel 1 r ζ -
            M * (χ (1 * ζ⁻¹) * heisenbergHeatKernel 1 r ζ)) := by
          refine integral_mono hint_w hint_rhs fun ζ ↦ ?_
          have hk := mul_le_mul_of_nonneg_right (hw (1 * ζ⁻¹))
            (heisenbergHeatKernel_nonneg hn r ζ)
          linarith
      _ = M * (∫ ζ, heisenbergHeatKernel 1 r ζ) -
            M * (∫ ζ, χ (1 * ζ⁻¹) * heisenbergHeatKernel 1 r ζ) := by
          rw [integral_sub ((integrable_heisenbergHeatKernel hn hr_pos).const_mul M)
            (hint_χ.const_mul M), integral_const_mul, integral_const_mul]
      _ = M * (1 - ∫ ζ, χ (1 * ζ⁻¹) * heisenbergHeatKernel 1 r ζ) := by
          rw [integral_heisenbergHeatKernel hn hr_pos]; ring

private lemma integral_nonpos_on {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, g x ≤ 0) : ∫ x in a..b, g x ≤ 0 := by
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg hab fun x hx ↦ neg_nonneg.mpr (hg x hx)

private lemma heisenbergHeatSemigroupZeroAtInfty_nonpos {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {w : C₀H n} (hw : ∀ η, w η ≤ 0) (η : HeisenbergGroupN n) :
    S₀ n hn t w η ≤ 0 := by
  have h : 0 ≤ S₀ n hn t (-w) η :=
    heisenbergHeatSemigroupZeroAtInfty_nonneg hn t (fun ξ ↦ neg_nonneg.mpr (hw ξ)) η
  rw [map_neg, neg_apply, neg_nonneg] at h
  exact h

private lemma intervalIntegrable_eval_memory {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {T s : ℝ} (hs₀ : 0 ≤ s) (hsT : s ≤ T)
    {u : ℝ → C₀H 1} (hu : ContinuousOn u (Icc 0 T)) (η : HeisenbergGroupN 1) :
    IntervalIntegrable (fun τ : ℝ ↦ (s - τ) ^ (-(0 : ℝ)) * f (u τ η)) volume 0 s :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀).mpr
    ((zeroAtInftyEvalCLM 1 η).integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      hs₀).mp (intervalIntegrable_memory_integrand hf hp₁ hf₀ (by norm_num) hs₀ hsT hu)))

private lemma intervalIntegrable_eval_semigroup_memory {c₁ p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → C₀H 1} (hu : ContinuousOn u (Icc 0 T)) :
    IntervalIntegrable
      (fun s : ℝ ↦ S₀ 1 le_rfl (T - s) (memoryTerm hf hp₁ hf₀ 0 u s) 1) volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hT]
  exact (zeroAtInftyEvalCLM 1 1).continuous.comp_continuousOn
    ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty 1 le_rfl).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        (continuousOn_memoryTerm hf hp₁ hf₀ (by norm_num : (0 : ℝ) < 1) hu)))

/-- **Counterexample for Theorem 2.6(i)–(ii) without nonnegativity of $f, g$**: on $\mathbf{H}_1$,
there exist $c_1, T > 0$, nonpositive $f$ with $f(0) = 0$ and `IsPowerLipschitz c₁ 2 f`, $g = 0$,
and nontrivial $u_0 \in C_0(\mathbf{H}_1)$ with $u_0 \ge 0$ such that the mild solution $u$
becomes strictly negative at $(T, 1)$ (while $v(t) = S_{\mathbf{H}}(t) u_0$ is both a mild
solution for $(0, 0)$ and a mild supersolution for $(f, g)$). Thus the nonnegativity hypothesis
$f, g \ge 0$ on $[0, \infty)$ omitted in `FK22072025.tex` lines 380–386 (yet used on line 413)
is mathematically necessary (`README.md#formalization-notes`). -/
theorem comparison_counterexample_neg :
    ∃ (c₁ : ℝ) (f : ℝ → ℝ) (hf : IsPowerLipschitz c₁ 2 f) (hf₀ : f 0 = 0)
      (hg : IsPowerLipschitz 0 2 (fun _ ↦ (0 : ℝ)))
      (T : ℝ) (u₀ : C₀(HeisenbergGroupN 1, ℝ)) (u v : ℝ → C₀(HeisenbergGroupN 1, ℝ)),
      0 < T ∧ (∀ η, 0 ≤ u₀ η) ∧ (∀ a b, 0 ≤ a → a ≤ b → f a ≤ (0 : ℝ)) ∧
      IsGeneralMildSolutionOn le_rfl hf one_lt_two hf₀ hg one_lt_two rfl 0 u₀ T u ∧
      IsGeneralMildSolutionOn le_rfl hg one_lt_two rfl hg one_lt_two rfl 0 u₀ T v ∧
      IsMildSupersolutionOn le_rfl hf one_lt_two hf₀ hg one_lt_two rfl 0 u₀ T v ∧
      u T 1 < 0 := by
  have hn : (1 : ℕ) ≤ 1 := le_rfl
  let u₀ : C₀H 1 := koranyiBump (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one
  let χ : C₀H 1 := koranyiBump (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num)
  have hu₀_nn : ∀ η, 0 ≤ u₀ η := koranyiBump_nonneg _ _
  have hu₀_norm : ‖u₀‖ ≤ 1 := norm_koranyiBump_le_one _ _
  have hcont_u0 := (continuous_heisenbergHeatSemigroupZeroAtInfty 1 hn u₀).continuousAt (x := 0)
  have hcont_chi := (continuous_heisenbergHeatSemigroupZeroAtInfty 1 hn χ).continuousAt (x := 0)
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hcont_u0 (1 / 8) (by norm_num)
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hcont_chi (1 / 2) (by norm_num)
  let T₁ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hT₁ : 0 < T₁ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  let M_rt : ℝ := max (80 / T₁) 1
  have hM_rt_pos : 0 < M_rt := zero_lt_one.trans_le (le_max_right _ _)
  let A : ℝ := M_rt ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  let T₀ : ℝ := (1 / 4) / M_rt
  let T : ℝ := 80 / M_rt
  have hT₀ : 0 < T₀ := div_pos (by norm_num) hM_rt_pos
  have hT : 0 < T := div_pos (by norm_num) hM_rt_pos
  have hT₀T : T₀ ≤ T := by dsimp [T₀, T]; gcongr; norm_num
  have hT_le_T₁ : T ≤ T₁ := by
    dsimp [T]; rw [div_le_iff₀ hM_rt_pos, mul_comm]; exact (div_le_iff₀ hT₁).mp (le_max_left _ _)
  let f : ℝ → ℝ := fun x ↦ -A * (x ^ 2 / (1 + x ^ 2))
  have hf : IsPowerLipschitz A 2 f := isPowerLipschitz_neg_div hA
  have hf₀ : f 0 = 0 := by simp [f]
  have hf_le0 : ∀ x, f x ≤ 0 := fun x ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA)
    (div_nonneg (sq_nonneg x) (by positivity))
  have hf_bd : ∀ x, |f x| ≤ A := fun x ↦ by
    rw [abs_of_nonpos (hf_le0 x)]; dsimp [f]; rw [neg_mul, neg_neg]
    exact mul_le_of_le_one_right hA
      ((div_le_one (by positivity : 0 < 1 + x ^ 2)).mpr (by linarith [sq_nonneg x]))
  have hg : IsPowerLipschitz 0 2 (fun _ ↦ (0 : ℝ)) := ⟨le_rfl, fun _ _ ↦ by simp⟩
  obtain ⟨u, hu⟩ := exists_generalMildSolutionOn_of_bounded hn hf one_lt_two hf₀ hg hT hA hf_bd u₀
  let v : ℝ → C₀H 1 := fun t ↦ S₀ 1 hn t u₀
  have hv_sol : IsGeneralMildSolutionOn hn hg one_lt_two rfl hg one_lt_two rfl 0 u₀ T v := by
    refine ⟨(continuous_heisenbergHeatSemigroupZeroAtInfty 1 hn u₀).continuousOn, fun t _ ↦ ?_⟩
    have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN 1) one_lt_two rfl (v s) = 0 :=
      fun s ↦ by ext ξ; rfl
    simp [v, duhamelOperator_def, memoryTerm_def, hg0]
  have hv_sup : IsMildSupersolutionOn hn hf one_lt_two hf₀ hg one_lt_two rfl 0 u₀ T v := by
    refine ⟨hv_sol.1, fun t ht η ↦ ?_⟩
    rw [duhamelOperator_apply hn hf one_lt_two hf₀ hg one_lt_two rfl (by norm_num : (0 : ℝ) < 1)
      ht.1 ht.2 u₀ hv_sol.1 η]
    have hmem_le : ∫ s in (0 : ℝ)..t, S₀ 1 hn (t - s) (memoryTerm hf one_lt_two hf₀ 0 v s) η ≤ 0 :=
      integral_nonpos_on ht.1 fun s hs ↦
        heisenbergHeatSemigroupZeroAtInfty_nonpos hn (t - s) (fun ξ ↦ by
          rw [memoryTerm_apply hf one_lt_two hf₀ 0
            (intervalIntegrable_memory_integrand hf one_lt_two hf₀ (by norm_num : (0 : ℝ) < 1)
              hs.1 (hs.2.trans ht.2) hv_sol.1) ξ]
          exact integral_nonpos_on hs.1 fun τ _ ↦ by simp [hf_le0]) η
    have hloc_eq : ∫ s in (0 : ℝ)..t,
        S₀ 1 hn (t - s) (hg.compZeroAtInfty one_lt_two rfl (v s)) η = 0 := by
      have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN 1) one_lt_two rfl (v s) = 0 :=
        fun s ↦ by ext ξ; rfl
      simp [hg0]
    dsimp [v] at hmem_le hloc_eq ⊢
    linarith [hmem_le, hloc_eq]
  have hS_u0 : ∀ r ∈ Icc 0 T₁, ‖S₀ 1 hn r u₀ - u₀‖ ≤ 1 / 8 := fun r hr ↦ by
    have hd : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
    simpa [heisenbergHeatSemigroupZeroAtInfty_zero, dist_eq_norm] using (hδ₁_bd hd).le
  have hS_chi : ∀ r ∈ Icc 0 T₁, ‖S₀ 1 hn r χ - χ‖ ≤ 1 / 2 := fun r hr ↦ by
    have hd : dist r 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
    simpa [heisenbergHeatSemigroupZeroAtInfty_zero, dist_eq_norm] using (hδ₂_bd hd).le
  have hu_diff : ∀ τ ∈ Icc 0 T₀, ‖u τ - S₀ 1 hn τ u₀‖ ≤ 1 / 16 := fun τ hτ ↦ by
    rw [hu.2 τ ⟨hτ.1, hτ.2.trans hT₀T⟩, duhamelOperator_def]
    have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN 1) one_lt_two rfl (u s) = 0 :=
      fun s ↦ by ext ξ; rfl
    simp only [hg0, map_zero, intervalIntegral.integral_zero, add_zero, add_sub_cancel_left]
    have hmem_bd : ∀ s ∈ Ioc 0 τ,
        ‖S₀ 1 hn (τ - s) (memoryTerm hf one_lt_two hf₀ 0 u s)‖ ≤ T₀ * A := fun s hs ↦ by
      refine (norm_heisenbergHeatSemigroupZeroAtInfty_le 1 hn (τ - s) _).trans ?_
      rw [memoryTerm_def]
      refine (intervalIntegral.norm_integral_le_of_norm_le hs.1.le
        (Eventually.of_forall fun r _ ↦ by
        rw [norm_smul, neg_zero, Real.rpow_zero, norm_one, one_mul]
        exact norm_zeroAtInfty_le hA fun ξ ↦ hf_bd _) intervalIntegrable_const).trans ?_
      simpa using mul_le_mul_of_nonneg_right (hs.2.trans hτ.2) hA
    calc ‖∫ s in (0 : ℝ)..τ, S₀ 1 hn (τ - s) (memoryTerm hf one_lt_two hf₀ 0 u s)‖
        ≤ ∫ _ in (0 : ℝ)..τ, (T₀ * A : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le hτ.1
            (Eventually.of_forall hmem_bd) intervalIntegrable_const
      _ = τ * (T₀ * A) := by simp; ring
      _ ≤ T₀ * (T₀ * A) := mul_le_mul_of_nonneg_right hτ.2 (mul_nonneg hT₀.le hA)
      _ = 1 / 16 := by dsimp [T₀, A]; field_simp [hM_rt_pos.ne']; norm_num
  have hf_half : ∀ τ ∈ Icc 0 T₀, ∀ η : HeisenbergGroupN 1,
      koranyiNorm η ≤ 1 / 2 → f (u τ η) ≤ -A / 5 := fun τ hτ η hη ↦ by
    have hτT₁ : τ ∈ Icc 0 T₁ := ⟨hτ.1, (hτ.2.trans hT₀T).trans hT_le_T₁⟩
    have hu1 : u₀ η = 1 := koranyiBump_eq_one _ _ hη
    have hs1 : |S₀ 1 hn τ u₀ η - u₀ η| ≤ 1 / 8 :=
      (abs_zeroAtInfty_le_norm (S₀ 1 hn τ u₀ - u₀) η).trans (hS_u0 τ hτT₁)
    have hs2 : |u τ η - S₀ 1 hn τ u₀ η| ≤ 1 / 16 :=
      (abs_zeroAtInfty_le_norm (u τ - S₀ 1 hn τ u₀) η).trans (hu_diff τ hτ)
    have hu_low : (1 / 2 : ℝ) ≤ u τ η := by linarith [hu1, (abs_le.mp hs1).1, (abs_le.mp hs2).1]
    have hfrac : (1 / 5 : ℝ) ≤ u τ η ^ 2 / (1 + u τ η ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 + u τ η ^ 2)]; nlinarith
    dsimp [f]; nlinarith [hA]
  have hmem_le_s : ∀ s ∈ Icc T₀ T, ∀ η : HeisenbergGroupN 1,
      memoryTerm hf one_lt_two hf₀ 0 u s η ≤ -(1 / 20 : ℝ) * M_rt * χ η := fun s hs η ↦ by
    have hs0 : 0 ≤ s := hT₀.le.trans hs.1
    have hint := intervalIntegrable_memory_integrand hf one_lt_two hf₀ (by norm_num : (0 : ℝ) < 1)
      hs0 hs.2 hu.1
    rw [memoryTerm_apply hf one_lt_two hf₀ 0 hint η]
    have hint_η := intervalIntegrable_eval_memory hf one_lt_two hf₀ hs0 hs.2 hu.1 η
    have hint_0T₀ := hint_η.mono_set
      (by rw [uIcc_of_le hT₀.le, uIcc_of_le hs0]; exact Icc_subset_Icc_right hs.1)
    have hint_T₀s := hint_η.mono_set
      (by rw [uIcc_of_le hs.1, uIcc_of_le hs0]; exact Icc_subset_Icc_left hT₀.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0T₀ hint_T₀s]
    have htail_le : ∫ τ in T₀..s, (s - τ) ^ (-(0 : ℝ)) * f (u τ η) ≤ 0 :=
      integral_nonpos_on hs.1 fun τ _ ↦ by simp [hf_le0]
    by_cases hη : koranyiNorm η ≤ 1 / 2
    · have hhead_le :
          ∫ τ in (0 : ℝ)..T₀, (s - τ) ^ (-(0 : ℝ)) * f (u τ η) ≤ T₀ * (-A / 5) :=
        (intervalIntegral.integral_mono_on hT₀.le hint_0T₀ intervalIntegrable_const
          fun τ hτ ↦ by simpa using hf_half τ hτ η hη).trans_eq (by simp; ring)
      have hval : T₀ * (-A / 5) = -(1 / 20 : ℝ) * M_rt := by
        dsimp [T₀, A]; field_simp [hM_rt_pos.ne']; ring
      have hmul_le : -(1 / 20 : ℝ) * M_rt ≤ -(1 / 20 : ℝ) * M_rt * χ η := by
        nlinarith [koranyiBump_le_one (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num) η,
          hM_rt_pos]
      exact (add_le_add hhead_le htail_le).trans (by rw [add_zero, hval]; exact hmul_le)
    · have hχ0 : χ η = 0 := koranyiBump_eq_zero _ _ (lt_of_not_ge hη).le
      have hhead0 : ∫ τ in (0 : ℝ)..T₀, (s - τ) ^ (-(0 : ℝ)) * f (u τ η) ≤ 0 :=
        integral_nonpos_on hT₀.le fun τ _ ↦ by simp [hf_le0]
      rw [hχ0, mul_zero]; linarith
  have hu_T_neg : u T 1 < 0 := by
    have hint_S := intervalIntegrable_eval_semigroup_memory hf one_lt_two hf₀ hT.le hu.1
    have hint_S1 := hint_S.mono_set
      (by rw [uIcc_of_le hT₀.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hT₀T)
    have hint_S2 := hint_S.mono_set
      (by rw [uIcc_of_le hT₀T, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hT₀.le)
    have hS1_le : ∫ s in (0 : ℝ)..T₀,
        S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 ≤ 0 :=
      integral_nonpos_on hT₀.le fun s hs ↦
        heisenbergHeatSemigroupZeroAtInfty_nonpos hn (T - s) (fun ξ ↦ by
          have hint_s := intervalIntegrable_memory_integrand hf one_lt_two hf₀
            (by norm_num : (0 : ℝ) < 1) hs.1 (hs.2.trans hT₀T) hu.1
          rw [memoryTerm_apply hf one_lt_two hf₀ 0 hint_s ξ]
          exact integral_nonpos_on hs.1 fun τ _ ↦ by simp [hf_le0]) 1
    have hS2_pt : ∀ s ∈ Icc T₀ T,
        S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 ≤ -(1 / 40 : ℝ) * M_rt := by
      intro s hs
      have hmono : S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 ≤
          S₀ 1 hn (T - s) ((-(1 / 20 : ℝ) * M_rt) • χ) 1 :=
        heisenbergHeatSemigroupZeroAtInfty_mono hn (T - s) (fun ξ ↦ hmem_le_s s hs ξ) 1
      rw [map_smul, smul_apply, smul_eq_mul] at hmono
      have hTs : T - s ∈ Icc 0 T₁ := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hT₀, hT_le_T₁]⟩
      have hχ1 : χ 1 = 1 := koranyiBump_eq_one _ _ (by simp [koranyiNorm_one])
      have hs_chi : |S₀ 1 hn (T - s) χ 1 - χ 1| ≤ 1 / 2 :=
        (abs_zeroAtInfty_le_norm (S₀ 1 hn (T - s) χ - χ) 1).trans (hS_chi (T - s) hTs)
      have hchi_low : (1 / 2 : ℝ) ≤ S₀ 1 hn (T - s) χ 1 := by linarith [hχ1, (abs_le.mp hs_chi).1]
      exact hmono.trans (by nlinarith [hchi_low, hM_rt_pos])
    have hS2_le : ∫ s in T₀..T, S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 ≤
        (T - T₀) * (-(1 / 40 : ℝ) * M_rt) :=
      (intervalIntegral.integral_mono_on hT₀T hint_S2 intervalIntegrable_const hS2_pt).trans_eq
        (by simp; ring)
    have hS_full : ∫ s in (0 : ℝ)..T, S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 ≤
        -(319 / 160 : ℝ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_S1 hint_S2]
      have hval : (T - T₀) * (-(1 / 40 : ℝ) * M_rt) = -(319 / 160 : ℝ) := by
        dsimp [T, T₀]; field_simp [hM_rt_pos.ne']; norm_num
      linarith [hS1_le, hS2_le, hval]
    have hu0_1 : S₀ 1 hn T u₀ 1 ≤ 1 :=
      ((le_abs_self _).trans (abs_zeroAtInfty_le_norm _ 1)).trans
        ((norm_heisenbergHeatSemigroupZeroAtInfty_le 1 hn T u₀).trans hu₀_norm)
    rw [hu.2 T ⟨hT.le, le_rfl⟩, duhamelOperator_apply hn hf one_lt_two hf₀ hg one_lt_two rfl
      (by norm_num : (0 : ℝ) < 1) hT.le le_rfl u₀ hu.1 1]
    have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN 1) one_lt_two rfl (u s) = 0 :=
      fun s ↦ by ext ξ; rfl
    simp only [hg0, map_zero, zero_apply, intervalIntegral.integral_zero, add_zero]
    linarith [hu0_1, hS_full]
  exact ⟨A, f, hf, hf₀, hg, T, u₀, u, v, hT, hu₀_nn, fun a _ _ _ ↦ hf_le0 a,
    hu, hv_sol, hv_sup, hu_T_neg⟩

/-- **Counterexample for Theorem 2.6(ii) without monotonicity of $f, g$**: on $\mathbf{H}_1$,
there exist $c_1, T > 0$, a nonnegative power-Lipschitz nonlinearity $f \ge 0$ with $f(0) = 0$
(`IsPowerLipschitz c₁ 2 f`), $g = 0$, $u_0 \ge 0$ in $C_0(\mathbf{H}_1)$, a mild solution $u$,
and a nonnegative mild supersolution $v \ge 0$ such that $v(T, 1) < u(T, 1)$. Thus for general
$(f, g)$ satisfying `\eqref{growth1}`, part (ii) in `FK22072025.tex` line 386 requires monotonicity
of $f, g$ on $[0, \infty)$ (though pure-power `\eqref{1}` already satisfies it; see
`README.md#formalization-notes`).
-/
theorem comparison_supersolution_counterexample_nonmono :
    ∃ (c₁ : ℝ) (f : ℝ → ℝ) (hf : IsPowerLipschitz c₁ 2 f) (hf₀ : f 0 = 0)
      (hg : IsPowerLipschitz 0 2 (fun _ ↦ (0 : ℝ)))
      (T : ℝ) (u₀ : C₀(HeisenbergGroupN 1, ℝ)) (u v : ℝ → C₀(HeisenbergGroupN 1, ℝ)),
      0 < T ∧ (∀ η, 0 ≤ u₀ η) ∧ (∀ a, 0 ≤ a → 0 ≤ f a) ∧
      IsGeneralMildSolutionOn le_rfl hf one_lt_two hf₀ hg one_lt_two rfl 0 u₀ T u ∧
      IsMildSupersolutionOn le_rfl hf one_lt_two hf₀ hg one_lt_two rfl 0 u₀ T v ∧
      (∀ t ∈ Icc 0 T, ∀ η, 0 ≤ v t η) ∧
      v T 1 < u T 1 := by
  have hn : (1 : ℕ) ≤ 1 := le_rfl
  let u₀ : C₀H 1 := koranyiBump (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
  let χ : C₀H 1 := koranyiBump (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one
  let v₀ : C₀H 1 := (6 : ℝ) • u₀
  have hu₀_nn : ∀ η, 0 ≤ u₀ η := koranyiBump_nonneg _ _
  have hu₀_norm : ‖u₀‖ ≤ 1 := norm_koranyiBump_le_one _ _
  have hv₀_nn : ∀ η, 0 ≤ v₀ η := fun η ↦ mul_nonneg (by norm_num) (hu₀_nn η)
  have hu₀v₀ : ∀ η, u₀ η ≤ v₀ η := fun η ↦ by change u₀ η ≤ 6 * u₀ η; linarith [hu₀_nn η]
  have hcont_u0 := (continuous_heisenbergHeatSemigroupZeroAtInfty 1 hn u₀).continuousAt (x := 0)
  have hcont_chi := (continuous_heisenbergHeatSemigroupZeroAtInfty 1 hn χ).continuousAt (x := 0)
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hcont_u0 (1 / 100) (by norm_num)
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hcont_chi (1 / 30000000) (by norm_num)
  let T₁ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hT₁ : 0 < T₁ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  let M_rt : ℝ := max (800 / T₁) 1
  have hM_rt_pos : 0 < M_rt := zero_lt_one.trans_le (le_max_right _ _)
  let A : ℝ := M_rt ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  let B : ℝ := 25 * A
  have hB : 0 ≤ B := mul_nonneg (by norm_num) hA
  let T₀ : ℝ := (1 / 20) / M_rt
  let T : ℝ := 800 / M_rt
  have hT₀ : 0 < T₀ := div_pos (by norm_num) hM_rt_pos
  have hT : 0 < T := div_pos (by norm_num) hM_rt_pos
  have hT₀T : T₀ ≤ T := by dsimp [T₀, T]; gcongr; norm_num
  have hT_le_T₁ : T ≤ T₁ := by
    dsimp [T]; rw [div_le_iff₀ hM_rt_pos, mul_comm]; exact (div_le_iff₀ hT₁).mp (le_max_left _ _)
  let f : ℝ → ℝ := fun x ↦ A * min (x ^ 2) (max 0 (25 - x ^ 2))
  have hf : IsPowerLipschitz (2 * A) 2 f := isPowerLipschitz_bump_sq hA
  have hf₀ : f 0 = 0 := by simp [f]
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ mul_nonneg hA (le_min (sq_nonneg x) (le_max_left _ _))
  have hf_bd : ∀ x, |f x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (hf_nn x)]
    have hle25 : min (x ^ 2) (max 0 (25 - x ^ 2)) ≤ 25 :=
      (min_le_right _ _).trans (max_le (by norm_num) (by linarith [sq_nonneg x]))
    exact (mul_le_mul_of_nonneg_left hle25 hA).trans_eq (by dsimp [B]; ring)
  have hg : IsPowerLipschitz 0 2 (fun _ ↦ (0 : ℝ)) := ⟨le_rfl, fun _ _ ↦ by simp⟩
  obtain ⟨u, hu⟩ := exists_generalMildSolutionOn_of_bounded hn hf one_lt_two hf₀ hg hT hB hf_bd u₀
  obtain ⟨v, hv⟩ := exists_generalMildSolutionOn_of_bounded hn hf one_lt_two hf₀ hg hT hB hf_bd v₀
  have hv_nn : ∀ t ∈ Icc 0 T, ∀ η, 0 ≤ v t η :=
    nonneg_of_isGeneralMildSolutionOn hn hf one_lt_two hf₀ hg one_lt_two rfl (by norm_num) hT
      hv₀_nn (fun a _ ↦ hf_nn a) (fun _ _ ↦ le_rfl) hv
  have hv_sup : IsMildSupersolutionOn hn hf one_lt_two hf₀ hg one_lt_two rfl 0 u₀ T v := by
    refine ⟨hv.1, fun t ht η ↦ ?_⟩
    rw [duhamelOperator_apply hn hf one_lt_two hf₀ hg one_lt_two rfl (by norm_num : (0 : ℝ) < 1)
      ht.1 ht.2 u₀ hv.1 η, hv.2 t ht, duhamelOperator_apply hn hf one_lt_two hf₀ hg one_lt_two rfl
      (by norm_num : (0 : ℝ) < 1) ht.1 ht.2 v₀ hv.1 η]
    linarith [heisenbergHeatSemigroupZeroAtInfty_mono hn t hu₀v₀ η]
  have hS_u0 : ∀ r ∈ Icc 0 T₁, ‖S₀ 1 hn r u₀ - u₀‖ ≤ 1 / 100 := fun r hr ↦ by
    have hd : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
    simpa [heisenbergHeatSemigroupZeroAtInfty_zero, dist_eq_norm] using (hδ₁_bd hd).le
  have hS_chi : ∀ r ∈ Icc 0 T₁, ‖S₀ 1 hn r χ - χ‖ ≤ 1 / 30000000 := fun r hr ↦ by
    have hd : dist r 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
    simpa [heisenbergHeatSemigroupZeroAtInfty_zero, dist_eq_norm] using (hδ₂_bd hd).le
  have hu_diff : ∀ τ ∈ Icc 0 T₀, ‖u τ - S₀ 1 hn τ u₀‖ ≤ 1 / 16 := fun τ hτ ↦ by
    rw [hu.2 τ ⟨hτ.1, hτ.2.trans hT₀T⟩, duhamelOperator_def]
    have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN 1) one_lt_two rfl (u s) = 0 :=
      fun s ↦ by ext ξ; rfl
    simp only [hg0, map_zero, intervalIntegral.integral_zero, add_zero, add_sub_cancel_left]
    have hmem_bd : ∀ s ∈ Ioc 0 τ,
        ‖S₀ 1 hn (τ - s) (memoryTerm hf one_lt_two hf₀ 0 u s)‖ ≤ T₀ * B := fun s hs ↦ by
      refine (norm_heisenbergHeatSemigroupZeroAtInfty_le 1 hn (τ - s) _).trans ?_
      rw [memoryTerm_def]
      refine (intervalIntegral.norm_integral_le_of_norm_le hs.1.le
        (Eventually.of_forall fun r _ ↦ by
        rw [norm_smul, neg_zero, Real.rpow_zero, norm_one, one_mul]
        exact norm_zeroAtInfty_le hB fun ξ ↦ hf_bd _) intervalIntegrable_const).trans ?_
      simpa using mul_le_mul_of_nonneg_right (hs.2.trans hτ.2) hB
    calc ‖∫ s in (0 : ℝ)..τ, S₀ 1 hn (τ - s) (memoryTerm hf one_lt_two hf₀ 0 u s)‖
        ≤ ∫ _ in (0 : ℝ)..τ, (T₀ * B : ℝ) :=
          intervalIntegral.norm_integral_le_of_norm_le hτ.1
            (Eventually.of_forall hmem_bd) intervalIntegrable_const
      _ = τ * (T₀ * B) := by simp; ring
      _ ≤ T₀ * (T₀ * B) := mul_le_mul_of_nonneg_right hτ.2 (mul_nonneg hT₀.le hB)
      _ = 1 / 16 := by dsimp [T₀, B, A]; field_simp [hM_rt_pos.ne']; norm_num
  have hf_half : ∀ τ ∈ Icc 0 T₀, ∀ η : HeisenbergGroupN 1,
      koranyiNorm η ≤ 1 → A / 2 ≤ f (u τ η) := fun τ hτ η hη ↦ by
    have hτT₁ : τ ∈ Icc 0 T₁ := ⟨hτ.1, (hτ.2.trans hT₀T).trans hT_le_T₁⟩
    have hu1 : u₀ η = 1 := koranyiBump_eq_one _ _ hη
    have hs1 : |S₀ 1 hn τ u₀ η - u₀ η| ≤ 1 / 100 :=
      (abs_zeroAtInfty_le_norm (S₀ 1 hn τ u₀ - u₀) η).trans (hS_u0 τ hτT₁)
    have hs2 : |u τ η - S₀ 1 hn τ u₀ η| ≤ 1 / 16 :=
      (abs_zeroAtInfty_le_norm (u τ - S₀ 1 hn τ u₀) η).trans (hu_diff τ hτ)
    have hu_low : (3 / 4 : ℝ) ≤ u τ η := by linarith [hu1, (abs_le.mp hs1).1, (abs_le.mp hs2).1]
    have hu_high : u τ η ≤ 2 := by linarith [hu1, (abs_le.mp hs1).2, (abs_le.mp hs2).2]
    have hsq_low : (1 / 2 : ℝ) ≤ u τ η ^ 2 := by nlinarith
    have hsq_high : u τ η ^ 2 ≤ 25 - u τ η ^ 2 := by nlinarith
    have hmin_ge : (1 / 2 : ℝ) ≤ min (u τ η ^ 2) (max 0 (25 - u τ η ^ 2)) :=
      le_min hsq_low ((hsq_low.trans hsq_high).trans (le_max_right _ _))
    dsimp [f]; nlinarith [hA]
  have hmem_u_ge : ∀ s ∈ Icc T₀ T, ∀ η : HeisenbergGroupN 1,
      (1 / 40 : ℝ) * M_rt * χ η ≤ memoryTerm hf one_lt_two hf₀ 0 u s η := fun s hs η ↦ by
    have hs0 : 0 ≤ s := hT₀.le.trans hs.1
    have hint := intervalIntegrable_memory_integrand hf one_lt_two hf₀
      (by norm_num : (0 : ℝ) < 1) hs0 hs.2 hu.1
    rw [memoryTerm_apply hf one_lt_two hf₀ 0 hint η]
    by_cases hη : koranyiNorm η ≤ 1
    · have hint_η := intervalIntegrable_eval_memory hf one_lt_two hf₀ hs0 hs.2 hu.1 η
      have hint_0T₀ := hint_η.mono_set
        (by rw [uIcc_of_le hT₀.le, uIcc_of_le hs0]; exact Icc_subset_Icc_right hs.1)
      have hint_T₀s := hint_η.mono_set
        (by rw [uIcc_of_le hs.1, uIcc_of_le hs0]; exact Icc_subset_Icc_left hT₀.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0T₀ hint_T₀s]
      have htail_ge : 0 ≤ ∫ τ in T₀..s, (s - τ) ^ (-(0 : ℝ)) * f (u τ η) :=
        intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ by simp [hf_nn]
      have hhead_ge : T₀ * (A / 2) ≤ ∫ τ in (0 : ℝ)..T₀, (s - τ) ^ (-(0 : ℝ)) * f (u τ η) :=
        (by simp; ring : (T₀ * (A / 2) : ℝ) = ∫ _ in (0 : ℝ)..T₀, (A / 2 : ℝ)).trans_le
          (intervalIntegral.integral_mono_on hT₀.le intervalIntegrable_const hint_0T₀
            fun τ hτ ↦ by simpa using hf_half τ hτ η hη)
      have hval : T₀ * (A / 2) = (1 / 40 : ℝ) * M_rt := by
        dsimp [T₀, A]; field_simp [hM_rt_pos.ne']; ring
      have hmul : (1 / 40 : ℝ) * M_rt * χ η ≤ (1 / 40 : ℝ) * M_rt := by
        nlinarith [koranyiBump_le_one (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one η, hM_rt_pos]
      exact (hmul.trans_eq (by rw [hval, add_zero])).trans (add_le_add hhead_ge htail_ge)
    · have hχ0 : χ η = 0 := koranyiBump_eq_zero _ _ (lt_of_not_ge hη).le
      rw [hχ0, mul_zero]
      exact intervalIntegral.integral_nonneg hs0 fun τ _ ↦ by simp [hf_nn]
  have hu_T1 : 9 < u T 1 := by
    have hint_S := intervalIntegrable_eval_semigroup_memory hf one_lt_two hf₀ hT.le hu.1
    have hint_S1 := hint_S.mono_set
      (by rw [uIcc_of_le hT₀.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hT₀T)
    have hint_S2 := hint_S.mono_set
      (by rw [uIcc_of_le hT₀T, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hT₀.le)
    have hS1_ge : 0 ≤ ∫ s in (0 : ℝ)..T₀,
        S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 :=
      intervalIntegral.integral_nonneg hT₀.le fun s hs ↦
        heisenbergHeatSemigroupZeroAtInfty_nonneg hn (T - s) (fun ξ ↦ by
          have hint_s := intervalIntegrable_memory_integrand hf one_lt_two hf₀
            (by norm_num : (0 : ℝ) < 1) hs.1 (hs.2.trans hT₀T) hu.1
          rw [memoryTerm_apply hf one_lt_two hf₀ 0 hint_s ξ]
          exact intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ by simp [hf_nn]) 1
    have hS2_pt : ∀ s ∈ Icc T₀ T,
        (1 / 80 : ℝ) * M_rt ≤ S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 := by
      intro s hs
      have hmono : S₀ 1 hn (T - s) (((1 / 40 : ℝ) * M_rt) • χ) 1 ≤
          S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 :=
        heisenbergHeatSemigroupZeroAtInfty_mono hn (T - s) (fun ξ ↦ hmem_u_ge s hs ξ) 1
      rw [map_smul, smul_apply, smul_eq_mul] at hmono
      have hTs : T - s ∈ Icc 0 T₁ := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hT₀, hT_le_T₁]⟩
      have hχ1 : χ 1 = 1 := koranyiBump_eq_one _ _ (by simp [koranyiNorm_one])
      have hs_chi : |S₀ 1 hn (T - s) χ 1 - χ 1| ≤ 1 / 30000000 :=
        (abs_zeroAtInfty_le_norm (S₀ 1 hn (T - s) χ - χ) 1).trans (hS_chi (T - s) hTs)
      have hchi_low : (1 / 2 : ℝ) ≤ S₀ 1 hn (T - s) χ 1 := by linarith [hχ1, (abs_le.mp hs_chi).1]
      exact (by nlinarith [hchi_low, hM_rt_pos] :
        (1 / 80 : ℝ) * M_rt ≤ (1 / 40 : ℝ) * M_rt * S₀ 1 hn (T - s) χ 1).trans hmono
    have hS2_ge : (T - T₀) * ((1 / 80 : ℝ) * M_rt) ≤
        ∫ s in T₀..T, S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 :=
      (by simp; ring : (T - T₀) * ((1 / 80 : ℝ) * M_rt) =
        ∫ _ in T₀..T, ((1 / 80 : ℝ) * M_rt)).trans_le
        (intervalIntegral.integral_mono_on hT₀T intervalIntegrable_const hint_S2 hS2_pt)
    have hS_full : (9 : ℝ) <
        ∫ s in (0 : ℝ)..T, S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 u s) 1 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_S1 hint_S2]
      have hval : (T - T₀) * ((1 / 80 : ℝ) * M_rt) = 15999 / 1600 := by
        dsimp [T, T₀]; field_simp [hM_rt_pos.ne']; norm_num
      linarith [hS1_ge, hS2_ge, hval]
    have hu0_nn_1 : 0 ≤ S₀ 1 hn T u₀ 1 := heisenbergHeatSemigroupZeroAtInfty_nonneg hn T hu₀_nn 1
    rw [hu.2 T ⟨hT.le, le_rfl⟩, duhamelOperator_apply hn hf one_lt_two hf₀ hg one_lt_two rfl
      (by norm_num : (0 : ℝ) < 1) hT.le le_rfl u₀ hu.1 1]
    have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN 1) one_lt_two rfl (u s) = 0 :=
      fun s ↦ by ext ξ; rfl
    simp only [hg0, map_zero, zero_apply, intervalIntegral.integral_zero, add_zero]
    linarith [hu0_nn_1, hS_full]
  have hv_mem_le : ∀ s ∈ Icc 0 T, ∀ ξ : HeisenbergGroupN 1,
      memoryTerm hf one_lt_two hf₀ 0 v s ξ ≤ (T * B) * (1 - χ ξ) := by
    intro s hs ξ
    have hint_s := intervalIntegrable_memory_integrand hf one_lt_two hf₀
      (by norm_num : (0 : ℝ) < 1) hs.1 hs.2 hv.1
    rw [memoryTerm_apply hf one_lt_two hf₀ 0 hint_s ξ]
    by_cases hξ : koranyiNorm ξ ≤ 1
    · have hf0_all : ∀ τ ∈ Icc 0 s, f (v τ ξ) = 0 := fun τ hτ ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hs.2⟩
        have hτT₁ : τ ∈ Icc 0 T₁ := ⟨hτT.1, hτT.2.trans hT_le_T₁⟩
        have hlow_v : S₀ 1 hn τ v₀ ξ ≤ v τ ξ := by
          rw [hv.2 τ hτT]
          exact heatSemigroup_le_duhamelOperator hn hf one_lt_two hf₀ hg one_lt_two rfl
            (by norm_num) hτT.1 hτT.2 v₀ hv.1 hv_nn (fun a _ ↦ hf_nn a) (fun _ _ ↦ le_rfl) ξ
        have hu1 : u₀ ξ = 1 := koranyiBump_eq_one _ _ hξ
        have hs1 : |S₀ 1 hn τ u₀ ξ - u₀ ξ| ≤ 1 / 100 :=
          (abs_zeroAtInfty_le_norm (S₀ 1 hn τ u₀ - u₀) ξ).trans (hS_u0 τ hτT₁)
        have hsu_low : (99 / 100 : ℝ) ≤ S₀ 1 hn τ u₀ ξ := by linarith [hu1, (abs_le.mp hs1).1]
        have hsv_eq : S₀ 1 hn τ v₀ ξ = 6 * S₀ 1 hn τ u₀ ξ := by
          change S₀ 1 hn τ ((6 : ℝ) • u₀) ξ = _
          rw [map_smul, smul_apply, smul_eq_mul]
        have hv_ge5 : (5 : ℝ) ≤ v τ ξ := by linarith [hlow_v, hsv_eq, hsu_low]
        have hmax0 : max (0 : ℝ) (25 - v τ ξ ^ 2) = 0 := max_eq_left (by nlinarith)
        have hmin0 : min (v τ ξ ^ 2) (max (0 : ℝ) (25 - v τ ξ ^ 2)) = 0 := by
          rw [hmax0]; exact min_eq_right (sq_nonneg _)
        simp [f, hmin0]
      have hint0 : ∫ τ in (0 : ℝ)..s, (s - τ) ^ (-(0 : ℝ)) * f (v τ ξ) = 0 := by
        rw [intervalIntegral.integral_of_le hs.1]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        rw [hf0_all τ ⟨hτ.1.le, hτ.2⟩, mul_zero]
      rw [hint0]
      exact mul_nonneg (mul_nonneg hT.le hB) (sub_nonneg.mpr (koranyiBump_le_one _ _ ξ))
    · have hχ0 : χ ξ = 0 := koranyiBump_eq_zero _ _ (lt_of_not_ge hξ).le
      rw [hχ0, sub_zero, mul_one]
      have hint_η := intervalIntegrable_eval_memory hf one_lt_two hf₀ hs.1 hs.2 hv.1 ξ
      have hle_sB : ∫ τ in (0 : ℝ)..s, (s - τ) ^ (-(0 : ℝ)) * f (v τ ξ) ≤ s * B :=
        (intervalIntegral.integral_mono_on hs.1 hint_η intervalIntegrable_const
          fun τ _ ↦ by simpa using (le_abs_self _).trans (hf_bd (v τ ξ))).trans_eq (by simp)
      exact hle_sB.trans (mul_le_mul_of_nonneg_right hs.2 hB)
  have hv_T1 : v T 1 < 9 := by
    have hint_S := intervalIntegrable_eval_semigroup_memory hf one_lt_two hf₀ hT.le hv.1
    have hS_pt : ∀ s ∈ Icc 0 T,
        S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 v s) 1 ≤
          (T * B) * (1 / 30000000 : ℝ) := fun s hs ↦ by
      have hsc := semigroup_le_complement (sub_nonneg.mpr hs.2) (mul_nonneg hT.le hB)
        (hv_mem_le s hs)
      have hTs : T - s ∈ Icc 0 T₁ := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hT_le_T₁]⟩
      have hχ1 : χ 1 = 1 := koranyiBump_eq_one _ _ (by simp [koranyiNorm_one])
      have hs_chi : |S₀ 1 hn (T - s) χ 1 - χ 1| ≤ 1 / 30000000 :=
        (abs_zeroAtInfty_le_norm (S₀ 1 hn (T - s) χ - χ) 1).trans (hS_chi (T - s) hTs)
      have h1sub : 1 - S₀ 1 hn (T - s) χ 1 ≤ 1 / 30000000 := by linarith [hχ1, (abs_le.mp hs_chi).1]
      exact hsc.trans (mul_le_mul_of_nonneg_left h1sub (mul_nonneg hT.le hB))
    have hS_int : ∫ s in (0 : ℝ)..T, S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 v s) 1 ≤
        16 / 30 := by
      have h1 : (∫ s in (0 : ℝ)..T, S₀ 1 hn (T - s) (memoryTerm hf one_lt_two hf₀ 0 v s) 1) ≤
          T * (T * B * (1 / 30000000 : ℝ)) :=
        (intervalIntegral.integral_mono_on hT.le hint_S intervalIntegrable_const
          hS_pt).trans_eq (by simp; ring)
      have hval : T * (T * B * (1 / 30000000 : ℝ)) = 16 / 30 := by
        dsimp [T, B, A]; field_simp [hM_rt_pos.ne']; norm_num
      linarith [h1, hval]
    have hv0_1 : S₀ 1 hn T v₀ 1 ≤ 6 := by
      have hv0_norm : ‖v₀‖ ≤ 6 := by
        dsimp [v₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hu₀_norm]
      exact ((le_abs_self _).trans (abs_zeroAtInfty_le_norm _ 1)).trans
        ((norm_heisenbergHeatSemigroupZeroAtInfty_le 1 hn T v₀).trans hv0_norm)
    rw [hv.2 T ⟨hT.le, le_rfl⟩, duhamelOperator_apply hn hf one_lt_two hf₀ hg one_lt_two rfl
      (by norm_num : (0 : ℝ) < 1) hT.le le_rfl v₀ hv.1 1]
    have hg0 : ∀ s, hg.compZeroAtInfty (X := HeisenbergGroupN 1) one_lt_two rfl (v s) = 0 :=
      fun s ↦ by ext ξ; rfl
    simp only [hg0, map_zero, zero_apply, intervalIntegral.integral_zero, add_zero]
    linarith [hv0_1, hS_int]
  exact ⟨2 * A, f, hf, hf₀, hg, T, u₀, u, v, hT, hu₀_nn, fun a _ ↦ hf_nn a,
    hu, hv_sup, hv_nn, hv_T1.trans hu_T1⟩

end PicardAndComparison

end Papers.arxiv_2507_16411

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PoincareQuotient.Domains
public import Papers.arxiv_2503_23516.FullyDiscreteScheme

/-!
# Uniform `L²` Stability Bounds and Witnesses for the Fully Discrete Scheme

Formalizes the repaired uniform `L²` a priori stability bounds (`\label{eq:uni-bd}`,
Corollary 3.3) and concrete non-vacuity / separation witnesses on `unitBox1D` for the
Crank--Nicolson / secant fully discrete finite-element scheme of the Gompper--Schick--Zschocke
model.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Repaired Corollary 3.3 (uniform `L²` bounds)**:
  `fullyDiscrete_uniform_l2_bound_of_zeroMean`,
  `fullyDiscrete_uniform_l2_bound_of_zeroMean_convex`,
  `fullyDiscrete_uniform_l2_bound_sub_mean`,
  `fullyDiscrete_uniform_l2_bound_general_g0`.
- **Non-vacuity and separation witnesses on `unitBox1D`**:
  `fullyDiscrete_const_witness`, `fullyDiscrete_zero_witness`,
  `fullyDiscrete_sigma_fail_witness`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.2 (Corollary 3.3, `\label{eq:uni-bd}`, lines 557--590)**:
  `fullyDiscrete_uniform_l2_bound_of_zeroMean`,
  `fullyDiscrete_uniform_l2_bound_of_zeroMean_convex`,
  `fullyDiscrete_uniform_l2_bound_sub_mean`,
  `fullyDiscrete_uniform_l2_bound_general_g0`.
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2503_23516

/-! ### Repaired Corollary 3.3: Uniform `L²` a priori bounds -/

section UniformL2Bounds

section PoincareUniformBounds

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]

omit [FiniteDimensional ℝ F] in
private lemma freeEnergyW1p_ge_lam_half_norm_sigma_sq
    {h0 β g2 g0 : ℝ} (lam : ℝ) (hh0 : 0 ≤ h0) (hβ : 0 ≤ β) (hg2 : 0 ≤ g2) (hg0 : 0 ≤ g0)
    {φ : W1p mu Omega 2}
    (hφ : MemLp (W1p.value φ) ∞ (mu.restrict (Omega : Set F))) (σ : W1p mu Omega 2) :
    (lam / 2) * ‖W1p.value σ‖ ^ 2 ≤ freeEnergyW1p h0 β g2 g0 lam mu Omega φ σ := by
  rw [freeEnergyW1p_def, ← integral_value_sq_eq_norm_value_sq, ← integral_const_mul]
  refine integral_mono ?_ (integrable_energyDensity_w1p h0 β g2 g0 lam hφ σ) fun x ↦ ?_
  · have h2 : Integrable (fun x ↦ W1p.value σ x * W1p.value σ x)
        (mu.restrict (Omega : Set F)) :=
      (Lp.memLp (W1p.value σ)).integrable_mul (Lp.memLp (W1p.value σ))
    simpa [sq] using h2.const_mul (lam / 2)
  · rw [energyDensity_def]
    have hf : 0 ≤ β * f0 h0 (W1p.value φ x) := mul_nonneg hβ (f0_nonneg hh0 _)
    have hg : 0 ≤ gCoeff g2 g0 (W1p.value φ x) := le_trans hg0 (gCoeff_ge hg2 g0 _)
    have hgrad : 0 ≤ (1 / 2 : ℝ) * gCoeff g2 g0 (W1p.value φ x) * ‖W1p.gradient φ x‖ ^ 2 := by
      positivity
    linarith

omit [FiniteDimensional ℝ F] in
private lemma poincare_sigma_l2_bound
    {C_P : ℝ} (hCP : 0 ≤ C_P)
    (hPoincare : ∀ u ∈ zeroMeanSubmodule mu Omega 2, ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖)
    {h0 β g2 g0 lam M dt : ℝ} (hh0 : 0 ≤ h0) (hβ : 0 ≤ β) (hg2 : 0 ≤ g2) (hg0 : 0 ≤ g0)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hdt : 0 < dt)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h} {E0 : ℝ}
    (hcompat0 : ∀ σbar : Sigma_h,
      l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar)
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ)
    (hE0 : freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) ≤ E0)
    (n : ℕ) {w : W1p mu Omega 2}
    (hw_Sigma : w ∈ Sigma_h)
    (hw_zero : w ∈ zeroMeanSubmodule mu Omega 2)
    (hw_grad : W1p.gradient w = W1p.gradient (φ (n + 1) : W1p mu Omega 2)) :
    ‖W1p.value w‖ ^ 2 ≤ 2 * C_P ^ 4 * lam⁻¹ * E0 := by
  have hw_sq : ‖W1p.value w‖ ^ 2 ≤ C_P ^ 2 * ‖W1p.gradient w‖ ^ 2 := by
    calc
      ‖W1p.value w‖ ^ 2 ≤ (C_P * ‖W1p.gradient w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hPoincare w hw_zero) 2
      _ = C_P ^ 2 * ‖W1p.gradient w‖ ^ 2 := by ring
  have hEq3 := (hseq n).2.2 ⟨w, hw_Sigma⟩
  change l2Inner (σ (n + 1) : W1p mu Omega 2) w =
    l2GradInner (φ (n + 1) : W1p mu Omega 2) w at hEq3
  have hgrad_le : ‖W1p.gradient w‖ ^ 2 ≤
      ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ * ‖W1p.value w‖ := by
    rw [show ‖W1p.gradient w‖ ^ 2 = l2Inner (σ (n + 1) : W1p mu Omega 2) w by
      rw [hEq3, l2GradInner_eq_inner, hw_grad, real_inner_self_eq_norm_sq]]
    exact (le_abs_self _).trans (abs_l2Inner_le _ _)
  have hw_sigma : ‖W1p.value w‖ ^ 2 ≤
      C_P ^ 4 * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ ^ 2 := by
    have hmul : ‖W1p.value w‖ ^ 2 ≤
        C_P ^ 2 * (‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ * ‖W1p.value w‖) :=
      hw_sq.trans (mul_le_mul_of_nonneg_left hgrad_le (sq_nonneg C_P))
    have hy : 2 * (C_P ^ 2 * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ * ‖W1p.value w‖) ≤
        (C_P ^ 2 * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖) ^ 2 + ‖W1p.value w‖ ^ 2 := by
      nlinarith [sq_nonneg (C_P ^ 2 * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ - ‖W1p.value w‖)]
    linarith [show (C_P ^ 2 * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖) ^ 2 =
        C_P ^ 4 * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ ^ 2 by ring]
  have htel := fullyDiscrete_energy_telescope hPhi hdt.ne' hcompat0 hseq n
  have hdiss : 0 ≤ M * dt * ∑ l ∈ Finset.range (n + 1),
      ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2 :=
    mul_nonneg (mul_nonneg hM hdt.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsig_le : (lam / 2) * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ ^ 2 ≤ E0 :=
    (freeEnergyW1p_ge_lam_half_norm_sigma_sq lam hh0 hβ hg2 hg0
      (hPhi _ (φ (n + 1)).2) _).trans (by linarith)
  have hsig_sq : ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ ^ 2 ≤ 2 * lam⁻¹ * E0 := by
    calc
      ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ ^ 2 = (lam / 2)⁻¹ *
          ((lam / 2) * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ ^ 2) := by
        field_simp [hlam.ne']
      _ ≤ (lam / 2)⁻¹ * E0 :=
        mul_le_mul_of_nonneg_left hsig_le (inv_nonneg.2 (half_pos hlam).le)
      _ = 2 * lam⁻¹ * E0 := by ring
  calc
    ‖W1p.value w‖ ^ 2 ≤ C_P ^ 4 * ‖W1p.value (σ (n + 1) : W1p mu Omega 2)‖ ^ 2 := hw_sigma
    _ ≤ C_P ^ 4 * (2 * lam⁻¹ * E0) := mul_le_mul_of_nonneg_left hsig_sq (pow_nonneg hCP 4)
    _ = 2 * C_P ^ 4 * lam⁻¹ * E0 := by ring

/-- **Uniform `L²` stability bound (zero-mean case, general Poincaré constant)**
(`\label{eq:uni-bd}`):
under nonnegative `h0, β, g2, g0, M`, positive `lam, dt`, `W1p.const 1 ∈ M_h`, `Phi_h ≤ Sigma_h`,
`Phi_h ⊆ L^∞(Ω)`, step-0 curvature compatibility, zero initial mean `meanL (φ 0) = 0`, and
a zero-mean Poincaré inequality with constant `C_P ≥ 0`, every solution of
`SolvesFullyDiscreteSeq` satisfies `‖W1p.value (φ (n + 1))‖² ≤ 2 * C_P⁴ * λ⁻¹ * E0`. -/
theorem fullyDiscrete_uniform_l2_bound_of_zeroMean
    {C_P : ℝ} (hCP : 0 ≤ C_P)
    (hPoincare : ∀ u ∈ zeroMeanSubmodule mu Omega 2, ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖)
    {h0 β g2 g0 lam M dt : ℝ} (hh0 : 0 ≤ h0) (hβ : 0 ≤ β) (hg2 : 0 ≤ g2) (hg0 : 0 ≤ g0)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hdt : 0 < dt)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconst : (W1p.const 1 : W1p mu Omega 2) ∈ M_h)
    (hsub : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h} {E0 : ℝ}
    (hcompat0 : ∀ σbar : Sigma_h,
      l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar)
    (hmean0 : meanL (φ 0 : W1p mu Omega 2) = 0)
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ)
    (hE0 : freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) ≤ E0) (n : ℕ) :
    ‖W1p.value (φ (n + 1) : W1p mu Omega 2)‖ ^ 2 ≤ 2 * C_P ^ 4 * lam⁻¹ * E0 := by
  have hcons := fullyDiscrete_mass_conservation_seq hconst hdt.ne' hseq (n + 1)
  have hw_zero : (φ (n + 1) : W1p mu Omega 2) ∈ zeroMeanSubmodule mu Omega 2 := by
    rw [mem_zeroMeanSubmodule_iff, ← meanL_apply]
    rw [meanL_apply, setAverage_eq, hcons, ← setAverage_eq, ← meanL_apply]
    exact hmean0
  exact poincare_sigma_l2_bound hCP hPoincare hh0 hβ hg2 hg0 hlam hM hdt hPhi hcompat0 hseq hE0
    n (hsub (φ (n + 1)).2) hw_zero rfl

/-- **Uniform `L²` stability bound (zero-mean case on bounded convex open domains)**:
obtains a uniform Poincaré constant `C_P ≥ 0` depending only on `(F, mu, Omega)` from
`exists_norm_value_sub_const_le_of_convex` and yields the uniform `L²` bound
`2 * C_P⁴ * λ⁻¹ * E0` independent of `Phi_h, M_h, Sigma_h, dt, n`. -/
theorem fullyDiscrete_uniform_l2_bound_of_zeroMean_convex
    (hconv : Convex ℝ (Omega : Set F)) (hb : Bornology.IsBounded (Omega : Set F)) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      ∀ {h0 β g2 g0 lam M dt : ℝ}
        {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
        {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h} {E0 : ℝ},
        0 ≤ h0 → 0 ≤ β → 0 ≤ g2 → 0 ≤ g0 → 0 < lam → 0 ≤ M → 0 < dt →
        (W1p.const 1 : W1p mu Omega 2) ∈ M_h →
        Phi_h ≤ Sigma_h →
        (∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) →
        (∀ σbar : Sigma_h,
          l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar) →
        meanL (φ 0 : W1p mu Omega 2) = 0 →
        SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ →
        freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) ≤ E0 →
        ∀ n : ℕ,
          ‖W1p.value (φ (n + 1) : W1p mu Omega 2)‖ ^ 2 ≤ 2 * C_P ^ 4 * lam⁻¹ * E0 := by
  obtain ⟨C_P, hCP, hPW⟩ :=
    exists_norm_value_sub_const_le_of_convex (mu := mu) (p := 2) hconv hb
  refine ⟨C_P, hCP, fun hh0 hβ hg2 hg0 hlam hM hdt hconst hsub hPhi hcompat0 hmean0 hseq hE0
      n ↦ ?_⟩
  have hPoincare : ∀ u ∈ zeroMeanSubmodule mu Omega 2,
      ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖ := by
    intro u hu
    have hm : meanL u = 0 := by
      rw [meanL_apply]; exact (mem_zeroMeanSubmodule_iff u).mp hu
    have hbd := (hPW u).2
    have hcz : Lp.const 2 (mu.restrict (Omega : Set F)) (0 : ℝ) = 0 :=
      map_zero (Lp.constₗ 2 (mu.restrict (Omega : Set F)) ℝ)
    rwa [hm, hcz, sub_zero] at hbd
  exact fullyDiscrete_uniform_l2_bound_of_zeroMean hCP hPoincare hh0 hβ hg2 hg0 hlam hM hdt
    hconst hsub hPhi hcompat0 hmean0 hseq hE0 n

/-- **Uniform `L²` stability bound (mean-subtracted case for arbitrary initial mean)**:
without assuming `meanL (φ 0) = 0`, assuming `(W1p.const 1 : W1p mu Omega 2) ∈ Phi_h`, the
mean-centered fluctuation `φ (n + 1) - W1p.const (meanL (φ 0))` satisfies the uniform `L²`
bound `2 * C_P⁴ * λ⁻¹ * E0`. -/
theorem fullyDiscrete_uniform_l2_bound_sub_mean
    {C_P : ℝ} (hCP : 0 ≤ C_P)
    (hPoincare : ∀ u ∈ zeroMeanSubmodule mu Omega 2, ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖)
    {h0 β g2 g0 lam M dt : ℝ} (hh0 : 0 ≤ h0) (hβ : 0 ≤ β) (hg2 : 0 ≤ g2) (hg0 : 0 ≤ g0)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hdt : 0 < dt)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconstM : (W1p.const 1 : W1p mu Omega 2) ∈ M_h)
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hsub : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h} {E0 : ℝ}
    (hcompat0 : ∀ σbar : Sigma_h,
      l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar)
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ)
    (hE0 : freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) ≤ E0) (n : ℕ) :
    ‖W1p.value ((φ (n + 1) : W1p mu Omega 2) -
        W1p.const (meanL (φ 0 : W1p mu Omega 2)))‖ ^ 2 ≤
      2 * C_P ^ 4 * lam⁻¹ * E0 := by
  let m0 : ℝ := meanL (φ 0 : W1p mu Omega 2)
  let w : W1p mu Omega 2 := (φ (n + 1) : W1p mu Omega 2) - W1p.const m0
  by_cases hOmega : mu (Omega : Set F) = 0
  · have hres : mu.restrict (Omega : Set F) = 0 := Measure.restrict_eq_zero.mpr hOmega
    have hLp : Subsingleton (Lp ℝ 2 (mu.restrict (Omega : Set F))) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    rw [Subsingleton.elim (W1p.value w) 0, norm_zero, zero_pow two_ne_zero]
    have h0leE0 : 0 ≤ E0 :=
      (freeEnergyW1p_nonneg hh0 hβ hg2 hg0 hlam.le mu Omega (φ 0) (σ 0)).trans hE0
    positivity
  · have hm0_mem : (W1p.const m0 : W1p mu Omega 2) ∈ Phi_h := by
      rw [show (W1p.const m0 : W1p mu Omega 2) = m0 • W1p.const 1 by
        rw [← const_smul, mul_one]]
      exact Phi_h.smul_mem m0 hconstPhi
    have hw_Sigma : w ∈ Sigma_h := hsub (Phi_h.sub_mem (φ (n + 1)).2 hm0_mem)
    have hcons := fullyDiscrete_mass_conservation_seq hconstM hdt.ne' hseq (n + 1)
    have hmean_succ : meanL (φ (n + 1) : W1p mu Omega 2) = m0 := by
      dsimp only [m0]
      rw [meanL_apply, setAverage_eq, hcons, ← setAverage_eq, ← meanL_apply]
    have hw_zero : w ∈ zeroMeanSubmodule mu Omega 2 := by
      rw [mem_zeroMeanSubmodule_iff, ← meanL_apply]
      dsimp only [w]
      rw [map_sub, hmean_succ, meanL_const hOmega, sub_self]
    have hw_grad : W1p.gradient w = W1p.gradient (φ (n + 1) : W1p mu Omega 2) := by
      dsimp only [w]
      rw [W1p.gradient_sub, W1p.gradient_const, sub_zero]
    exact poincare_sigma_l2_bound hCP hPoincare hh0 hβ hg2 hg0 hlam hM hdt hPhi hcompat0 hseq
      hE0 n hw_Sigma hw_zero hw_grad

end PoincareUniformBounds

section GeneralG0Bound

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
  [IsFiniteMeasure (mu.restrict (Omega : Set F))]

private lemma poly_six_sub_bound {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    3 * c ^ 2 * u ^ 2 - 2 * c ^ 3 ≤ u ^ 6 := by
  have h : u ^ 6 - (3 * c ^ 2 * u ^ 2 - 2 * c ^ 3) = (u ^ 2 - c) ^ 2 * (u ^ 2 + 2 * c) := by
    ring
  have hpos : 0 ≤ (u ^ 2 - c) ^ 2 * (u ^ 2 + 2 * c) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg u])
  linarith

/-- **Uniform `L²` stability bound (general `g0 : ℝ`, including `g0 < 0`)**:
for arbitrary `h0, g0 : ℝ`, `0 < β`, `0 ≤ g2`, `0 < lam`, `0 ≤ M`, `0 < dt`, `Phi_h ≤ Sigma_h`,
`Phi_h ⊆ L^∞(Ω)`, and step-0 compatibility, any sequence solving `SolvesFullyDiscreteSeq`
satisfies an explicit `L²` bound independent of `Phi_h, M_h, Sigma_h, dt, n` (and without
Poincaré, zero-mean, or `1 ∈ M_h` assumptions). -/
theorem fullyDiscrete_uniform_l2_bound_general_g0
    {h0 β g2 g0 lam M dt : ℝ} (hβ : 0 < β) (hg2 : 0 ≤ g2) (hlam : 0 < lam)
    (hM : 0 ≤ M) (hdt : 0 < dt)
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hsub : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ : ℕ → Phi_h} {μ : ℕ → M_h} {σ : ℕ → Sigma_h} {E0 : ℝ}
    (hcompat0 : ∀ σbar : Sigma_h,
      l2Inner (σ 0 : W1p mu Omega 2) σbar = l2GradInner (φ 0 : W1p mu Omega 2) σbar)
    (hseq : SolvesFullyDiscreteSeq h0 β g2 g0 lam M dt Phi_h M_h Sigma_h φ μ σ)
    (hE0 : freeEnergyW1p h0 β g2 g0 lam mu Omega (φ 0) (σ 0) ≤ E0) (n : ℕ) :
    ‖W1p.value (φ (n + 1) : W1p mu Omega 2)‖ ^ 2 ≤
      E0 + β * (f0CoerciveShift h0 +
        (max 1 (2 * ((|g0| * (|g0| + 1)) / (4 * lam) + 1) / (3 * β))) ^ 3) *
        mu.real (Omega : Set F) := by
  let A : ℝ := (|g0| * (|g0| + 1)) / (4 * lam) + 1
  let c : ℝ := max 1 (2 * A / (3 * β))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 ≤ c := by linarith
  have hc_sq : c ≤ c ^ 2 := by nlinarith
  have h2A : 2 * A ≤ 3 * β * c := by
    have hpos : (0 : ℝ) < 3 * β := by positivity
    have hle : 2 * A ≤ c * (3 * β) := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith
  have hA_le : A ≤ (3 / 2 : ℝ) * β * c ^ 2 := by nlinarith
  have htel := fullyDiscrete_energy_telescope hPhi hdt.ne' hcompat0 hseq n
  have hdiss : 0 ≤ M * dt * ∑ l ∈ Finset.range (n + 1),
      ‖W1p.gradient (halfAvg (μ (l + 1) : W1p mu Omega 2) (μ l))‖ ^ 2 :=
    mul_nonneg (mul_nonneg hM hdt.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hEn_le : freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 1)) (σ (n + 1)) ≤ E0 := by
    linarith
  have hEq3 := (hseq n).2.2 ⟨(φ (n + 1) : W1p mu Omega 2), hsub (φ (n + 1)).2⟩
  change l2Inner (σ (n + 1) : W1p mu Omega 2) (φ (n + 1) : W1p mu Omega 2) =
    l2GradInner (φ (n + 1) : W1p mu Omega 2) (φ (n + 1) : W1p mu Omega 2) at hEq3
  let u := W1p.value (φ (n + 1) : W1p mu Omega 2)
  let du := W1p.gradient (φ (n + 1) : W1p mu Omega 2)
  let v := W1p.value (σ (n + 1) : W1p mu Omega 2)
  have hEq3_int : ∫ x in (Omega : Set F), v x * u x ∂mu =
      ∫ x in (Omega : Set F), ‖du x‖ ^ 2 ∂mu := by
    rw [← l2Inner_def, hEq3, l2GradInner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
  have hu2_int : Integrable (fun x ↦ u x ^ 2) (mu.restrict (Omega : Set F)) := by
    refine ((Lp.memLp u).integrable_mul (Lp.memLp u)).congr
      (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  have hvu_int : Integrable (fun x ↦ v x * u x) (mu.restrict (Omega : Set F)) :=
    (Lp.memLp v).integrable_mul (Lp.memLp u)
  have hdu2_int : Integrable (fun x ↦ ‖du x‖ ^ 2) (mu.restrict (Omega : Set F)) :=
    integrable_norm_gradient_sq (φ (n + 1) : W1p mu Omega 2)
  have hE_int : Integrable (fun x ↦ energyDensity h0 β g2 g0 lam (u x) (du x) (v x))
      (mu.restrict (Omega : Set F)) :=
    integrable_energyDensity_w1p h0 β g2 g0 lam (hPhi _ (φ (n + 1)).2) _
  have hpt : ∀ x : F,
      u x ^ 2 + (|g0| / 2) * (v x * u x) - (|g0| / 2) * ‖du x‖ ^ 2 -
        energyDensity h0 β g2 g0 lam (u x) (du x) (v x) ≤
      β * (f0CoerciveShift h0 + c ^ 3) := by
    intro x
    have hgrad_nonneg : 0 ≤ ((1 / 2 : ℝ) * g2 * u x ^ 2 + (1 / 2 : ℝ) * (|g0| + g0)) *
        ‖du x‖ ^ 2 := by
      have hg0_sum : 0 ≤ |g0| + g0 := by linarith [neg_le_abs g0]
      positivity
    have hquad : (|g0| / 2) * (v x * u x) - (lam / 2) * v x ^ 2 ≤
        (|g0| ^ 2 / (8 * lam)) * u x ^ 2 := by
      have hsq : 0 ≤ (lam * v x - (|g0| / 2) * u x) ^ 2 / (2 * lam) := by positivity
      have hid : (|g0| ^ 2 / (8 * lam)) * u x ^ 2 -
          ((|g0| / 2) * (v x * u x) - (lam / 2) * v x ^ 2) =
          (lam * v x - (|g0| / 2) * u x) ^ 2 / (2 * lam) := by
        field_simp [hlam.ne']; ring
      linarith
    have hg0_cmp : |g0| ^ 2 / (8 * lam) ≤ (|g0| * (|g0| + 1)) / (4 * lam) := by
      have hd : (|g0| * (|g0| + 1)) / (4 * lam) - |g0| ^ 2 / (8 * lam) =
          (|g0| ^ 2 + 2 * |g0|) / (8 * lam) := by field_simp [hlam.ne']; ring
      have hnonneg : 0 ≤ (|g0| ^ 2 + 2 * |g0|) / (8 * lam) := by positivity
      linarith
    have hquadA : u x ^ 2 + (|g0| / 2) * (v x * u x) - (lam / 2) * v x ^ 2 ≤ A * u x ^ 2 := by
      have hmul : (|g0| ^ 2 / (8 * lam)) * u x ^ 2 ≤
          ((|g0| * (|g0| + 1)) / (4 * lam)) * u x ^ 2 :=
        mul_le_mul_of_nonneg_right hg0_cmp (sq_nonneg _)
      dsimp only [A]; linarith
    have hf0_bd : - (β * f0 h0 (u x)) ≤ β * f0CoerciveShift h0 - (β / 2) * u x ^ 6 := by
      have hf := mul_le_mul_of_nonneg_left (half_pow_six_sub_le_f0 h0 (u x)) hβ.le
      linarith
    have hpoly : (3 / 2 : ℝ) * β * c ^ 2 * u x ^ 2 - β * c ^ 3 ≤ (β / 2) * u x ^ 6 := by
      have hp := mul_le_mul_of_nonneg_left (poly_six_sub_bound hc0 (u x)) (half_pos hβ).le
      linarith
    have hAu : A * u x ^ 2 ≤ (3 / 2 : ℝ) * β * c ^ 2 * u x ^ 2 :=
      mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)
    have hed : energyDensity h0 β g2 g0 lam (u x) (du x) (v x) =
        β * f0 h0 (u x) + (1 / 2 : ℝ) * (g2 * u x ^ 2 + g0) * ‖du x‖ ^ 2 +
          (lam / 2) * v x ^ 2 := by
      rw [energyDensity_def, gCoeff_def]
    linarith
  have hLHS_int : Integrable (fun x ↦
      u x ^ 2 + (|g0| / 2) * (v x * u x) - (|g0| / 2) * ‖du x‖ ^ 2 -
        energyDensity h0 β g2 g0 lam (u x) (du x) (v x))
      (mu.restrict (Omega : Set F)) :=
    ((hu2_int.fun_add (hvu_int.const_mul _)).sub' (hdu2_int.const_mul _)).sub' hE_int
  have hmono := integral_mono hLHS_int (integrable_const _) hpt
  have hLHS_eval : ∫ x in (Omega : Set F),
      (u x ^ 2 + (|g0| / 2) * (v x * u x) - (|g0| / 2) * ‖du x‖ ^ 2 -
        energyDensity h0 β g2 g0 lam (u x) (du x) (v x)) ∂mu =
      ‖u‖ ^ 2 - freeEnergyW1p h0 β g2 g0 lam mu Omega (φ (n + 1)) (σ (n + 1)) := by
    rw [integral_sub ((hu2_int.fun_add (hvu_int.const_mul _)).sub' (hdu2_int.const_mul _))
        hE_int,
      integral_sub (hu2_int.fun_add (hvu_int.const_mul _)) (hdu2_int.const_mul _),
      integral_add hu2_int (hvu_int.const_mul _),
      integral_const_mul, integral_const_mul, hEq3_int,
      integral_value_sq_eq_norm_value_sq, ← freeEnergyW1p_def]
    ring
  have hRHS_eval : ∫ _ in (Omega : Set F), β * (f0CoerciveShift h0 + c ^ 3) ∂mu =
      β * (f0CoerciveShift h0 + c ^ 3) * mu.real (Omega : Set F) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hLHS_eval, hRHS_eval] at hmono
  linarith

end GeneralG0Bound

end UniformL2Bounds

/-! ### Concrete non-vacuity and separation witnesses on `unitBox1D` -/

section Witnesses

private lemma steady_const_step_general
    {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (g0 c : ℝ) (hc_f0 : f0Deriv 1 c = 0)
    (φc : Phi_h) (hφc : (φc : W1p mu Omega 2) = W1p.const c) :
    SolvesFullyDiscreteStep 1 1 1 g0 1 1 1 Phi_h M_h Sigma_h φc 0 0 φc 0 0 ∧
      SolvesIterativeStep 1 1 1 g0 1 1 1 Phi_h M_h Sigma_h φc 0 0 φc φc 0 0 := by
  have hc_val : ∀ᵐ x ∂mu.restrict (Omega : Set F), W1p.value (φc : W1p mu Omega 2) x = c := by
    rw [hφc, W1p.value_const]
    filter_upwards [Lp.coeFn_const 2 (mu.restrict (Omega : Set F)) c] with x hx
    rw [hx, Function.const_apply]
  have hc_grad : ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.gradient (φc : W1p mu Omega 2) x = 0 := by
    rw [hφc, W1p.gradient_const]
    filter_upwards [Lp.coeFn_zero F 2 (mu.restrict (Omega : Set F))] with x hx
    rw [hx, Pi.zero_apply]
  have h0M : ((0 : M_h) : W1p mu Omega 2) = 0 := rfl
  have h0S : ((0 : Sigma_h) : W1p mu Omega 2) = 0 := rfl
  have hμHalf : halfAvg ((0 : M_h) : W1p mu Omega 2) ((0 : M_h) : W1p mu Omega 2) = 0 := by
    rw [h0M, halfAvg_self]
  have hσHalf : halfAvg ((0 : Sigma_h) : W1p mu Omega 2)
      ((0 : Sigma_h) : W1p mu Omega 2) = 0 := by
    rw [h0S, halfAvg_self]
  have hφHalf_grad : ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.gradient (halfAvg (φc : W1p mu Omega 2) (φc : W1p mu Omega 2)) x = 0 := by
    rw [halfAvg_self]; exact hc_grad
  have hstep : SolvesFullyDiscreteStep 1 1 1 g0 1 1 1 Phi_h M_h Sigma_h φc 0 0 φc 0 0 := by
    refine ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
    · rw [sub_self, l2Inner_zero_left, hμHalf, l2GradInner_zero_left]
      norm_num
    · have hi1 : ∫ x in (Omega : Set F),
          f0Secant 1 (W1p.value (φc : W1p mu Omega 2) x) (W1p.value (φc : W1p mu Omega 2) x) *
            W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hc_val] with x hx
        rw [hx, f0Secant_self, hc_f0, zero_mul]; rfl
      have hi2 : ∫ x in (Omega : Set F),
          gCoeffDeriv 1 (W1p.value (halfAvg (φc : W1p mu Omega 2) (φc : W1p mu Omega 2)) x) *
            ((‖W1p.gradient (φc : W1p mu Omega 2) x‖ ^ 2 +
              ‖W1p.gradient (φc : W1p mu Omega 2) x‖ ^ 2) / 2) *
            W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hc_grad] with x hx
        rw [hx, norm_zero, zero_pow two_ne_zero, add_zero, zero_div, mul_zero, zero_mul]; rfl
      have hi3 : ∫ x in (Omega : Set F),
          ((gCoeff 1 g0 (W1p.value (φc : W1p mu Omega 2) x) +
            gCoeff 1 g0 (W1p.value (φc : W1p mu Omega 2) x)) / 2) *
            ⟪W1p.gradient (halfAvg (φc : W1p mu Omega 2) (φc : W1p mu Omega 2)) x,
              W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hφHalf_grad] with x hx
        rw [hx, inner_zero_left, mul_zero]; rfl
      rw [hi1, hi2, hi3, hσHalf, hμHalf, l2GradInner_zero_left, l2Inner_zero_left]
      norm_num
    · rw [h0S, hφc, l2Inner_zero_left, l2GradInner_const_left]
  exact ⟨hstep, (solvesIterativeStep_self_iff_solvesFullyDiscreteStep 1 1 1 g0 1 1 1
    Phi_h M_h Sigma_h φc 0 0 φc 0 0).mpr hstep⟩

private lemma unitBox1D_convex :
    Convex ℝ (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro x hx y hy a b ha hb hab
  rw [unitBox1D_def, SetLike.mem_coe, mem_polyhedronBox_iff] at hx hy ⊢
  intro m
  have hxm := hx m
  have hym := hy m
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hym
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : 0 < a * x.ofLp m := mul_pos ha_pos hxm.1
    have h2 : 0 ≤ b * y.ofLp m := mul_nonneg hb hym.1.le
    have h3 : a * x.ofLp m < a := by nlinarith [hxm.2]
    have h4 : b * y.ofLp m ≤ b := by nlinarith [hym.2.le]
    exact ⟨by linarith, by linarith⟩

private lemma unitBox1D_isBounded :
    Bornology.IsBounded (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [unitBox1D_def]; exact isBounded_polyhedronBox _ _

private lemma unitBox1D_pos_vol :
    0 < volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hfin : volume (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) < ∞ :=
    (measure_mono subset_closure).trans_lt unitBox1D_isBounded.isCompact_closure.measure_lt_top
  have hne : (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
    rw [unitBox1D_def]; exact nonempty_polyhedronBox fun _ ↦ zero_lt_one
  exact ENNReal.toReal_pos (unitBox1D.isOpen.measure_pos volume hne).ne' hfin.ne

private lemma unitBox1D_constSubmodule_memLp_top
    (u : W1p volume unitBox1D 2) (hu : u ∈ constSubmodule volume unitBox1D 2) :
    MemLp (W1p.value u) ∞ (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff u).mp hu
  rw [W1p.value_const]
  exact (memLp_top_const c).ae_eq (Lp.coeFn_const 2 _ c).symm

private lemma unitBox1D_value_const_one_ae :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x = 1 := by
  rw [W1p.value_const]
  filter_upwards [Lp.coeFn_const 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ)] with x hx
  rw [hx, Function.const_apply]

private lemma unitBox1D_gradient_const_one_ae :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x = 0 := by
  rw [W1p.gradient_const]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
  rw [hx, Pi.zero_apply]

private lemma unitBox1D_value_zero_ae :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value (0 : W1p volume unitBox1D 2) x = 0 := by
  rw [← W1p.valueL_apply, map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
  rw [hx, Pi.zero_apply]

private lemma unitBox1D_gradient_zero_ae :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.gradient (0 : W1p volume unitBox1D 2) x = 0 := by
  rw [← W1p.gradientL_apply, map_zero]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
  rw [hx, Pi.zero_apply]

private lemma unitBox1D_const_one_energy_zero (g0 : ℝ) :
    freeEnergyW1p 1 1 1 g0 1 volume unitBox1D
      ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
        constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)
      ((0 : constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = 0 := by
  have h1 : ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
      constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = W1p.const 1 := rfl
  have h0 : ((0 : constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = 0 := rfl
  rw [freeEnergyW1p_def, h1, h0]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [unitBox1D_value_const_one_ae, unitBox1D_gradient_const_one_ae,
    unitBox1D_value_zero_ae] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, energyDensity_def]; simp [f0_one]

private lemma unitBox1D_const_one_poincare_bound :
    ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ u ∈ zeroMeanSubmodule volume unitBox1D 2,
      ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖ := by
  have hPWex := exists_norm_value_sub_const_le_of_convex
    (mu := volume) (Omega := unitBox1D) (p := 2) unitBox1D_convex unitBox1D_isBounded
  rcases hPWex with ⟨C_P, hCP, hPW⟩
  refine ⟨C_P, hCP, fun u hu ↦ ?_⟩
  have hm : meanL u = 0 := by
    rw [meanL_apply]; exact (mem_zeroMeanSubmodule_iff u).mp hu
  have hbd := (hPW u).2
  have hcz : Lp.const 2 (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) (0 : ℝ) =
      0 := map_zero (Lp.constₗ 2 _ ℝ)
  rwa [hm, hcz, sub_zero] at hbd

private lemma unitBox1D_const_one_seq (g0 : ℝ) :
    SolvesFullyDiscreteSeq 1 1 1 g0 1 1 1
      (constSubmodule volume unitBox1D 2)
      (constSubmodule volume unitBox1D 2)
      (constSubmodule volume unitBox1D 2)
      (fun _ ↦ ⟨W1p.const 1, const_mem_constSubmodule 1⟩) 0 0 := fun _ ↦
  (steady_const_step_general (constSubmodule volume unitBox1D 2)
    (constSubmodule volume unitBox1D 2) (constSubmodule volume unitBox1D 2) g0 1
    (f0Deriv_one 1) ⟨W1p.const 1, const_mem_constSubmodule 1⟩ rfl).1

private lemma unitBox1D_const_one_compat0 :
    ∀ σbar : constSubmodule volume unitBox1D 2,
      l2Inner ((0 : ℕ → constSubmodule volume unitBox1D 2) 0 : W1p volume unitBox1D 2) σbar =
      l2GradInner ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
        constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) σbar := fun σbar ↦ by
  have h1 : ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
      constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = W1p.const 1 := rfl
  have h0 : ((0 : ℕ → constSubmodule volume unitBox1D 2) 0 :
      W1p volume unitBox1D 2) = 0 := rfl
  rw [h0, h1, l2Inner_zero_left, l2GradInner_const_left]

private lemma unitBox1D_const_one_energy_law (n : ℕ) :
    (1 / 1 : ℝ) * (freeEnergyW1p 1 1 1 1 1 volume unitBox1D
          ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
            constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)
          ((0 : ℕ → constSubmodule volume unitBox1D 2) (n + 1) :
            W1p volume unitBox1D 2) -
        freeEnergyW1p 1 1 1 1 1 volume unitBox1D
          ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
            constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)
          ((0 : ℕ → constSubmodule volume unitBox1D 2) n : W1p volume unitBox1D 2)) +
      1 * ‖W1p.gradient (halfAvg
        ((0 : ℕ → constSubmodule volume unitBox1D 2) (n + 1) : W1p volume unitBox1D 2)
        ((0 : ℕ → constSubmodule volume unitBox1D 2) n))‖ ^ 2 = 0 :=
  fullyDiscrete_energy_law unitBox1D_constSubmodule_memLp_top one_ne_zero
    unitBox1D_const_one_compat0 (unitBox1D_const_one_seq 1 n)

private lemma unitBox1D_const_one_sub_mean_bound (n : ℕ) :
    ‖W1p.value (((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
          constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) -
        W1p.const (meanL ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
          constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)))‖ ^ 2 ≤ 0 := by
  rcases unitBox1D_const_one_poincare_bound with ⟨C_P, hCP, hPoincare⟩
  have h := fullyDiscrete_uniform_l2_bound_sub_mean hCP hPoincare
    zero_le_one zero_le_one zero_le_one zero_le_one one_pos zero_le_one one_pos
    (const_mem_constSubmodule 1) (const_mem_constSubmodule 1) le_rfl
    unitBox1D_constSubmodule_memLp_top unitBox1D_const_one_compat0
    (unitBox1D_const_one_seq 1) (unitBox1D_const_one_energy_zero 1).le n
  rwa [mul_zero] at h

private lemma unitBox1D_const_one_general_g0_bound (n : ℕ) :
    ‖W1p.value ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
        constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)‖ ^ 2 ≤
      0 + 1 * (f0CoerciveShift 1 +
        (max 1 (2 * ((|(-1 : ℝ)| * (|(-1 : ℝ)| + 1)) / (4 * 1) + 1) / (3 * 1))) ^ 3) *
        volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) :=
  fullyDiscrete_uniform_l2_bound_general_g0 one_pos zero_le_one one_pos zero_le_one one_pos
    le_rfl unitBox1D_constSubmodule_memLp_top unitBox1D_const_one_compat0
    (unitBox1D_const_one_seq (-1)) (unitBox1D_const_one_energy_zero (-1)).le n

/-- Non-vacuity witness on `unitBox1D = (0, 1)`: with `S = constSubmodule volume unitBox1D 2`,
the steady state `(W1p.const 1, 0, 0)` solves `SolvesFullyDiscreteStep`, `SolvesIterativeStep`,
and `SolvesFullyDiscreteSeq` (both for `g0 = 1` and `g0 = -1`), satisfies step-0 compatibility,
has zero free energy, satisfies the discrete energy law and mass conservation, and satisfies both
`fullyDiscrete_uniform_l2_bound_sub_mean` and `fullyDiscrete_uniform_l2_bound_general_g0`. -/
theorem fullyDiscrete_const_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let φ : ℕ → S := fun _ ↦ ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    SolvesFullyDiscreteStep 1 1 1 1 1 1 1 S S S (φ 0) 0 0 (φ 0) 0 0 ∧
    SolvesIterativeStep 1 1 1 1 1 1 1 S S S (φ 0) 0 0 (φ 0) (φ 0) 0 0 ∧
    SolvesFullyDiscreteSeq 1 1 1 1 1 1 1 S S S φ 0 0 ∧
    SolvesFullyDiscreteSeq 1 1 1 (-1) 1 1 1 S S S φ 0 0 ∧
    (∀ σbar : S, l2Inner ((0 : ℕ → S) 0 : W1p volume unitBox1D 2) σbar =
      l2GradInner (φ 0 : W1p volume unitBox1D 2) σbar) ∧
    freeEnergyW1p 1 1 1 1 1 volume unitBox1D (φ 0) (0 : S) = 0 ∧
    (∀ n : ℕ,
      (1 / 1 : ℝ) * (freeEnergyW1p 1 1 1 1 1 volume unitBox1D (φ (n + 1)) (0 : S) -
          freeEnergyW1p 1 1 1 1 1 volume unitBox1D (φ n) (0 : S)) +
        1 * ‖W1p.gradient (halfAvg ((0 : ℕ → S) (n + 1) : W1p volume unitBox1D 2)
          ((0 : ℕ → S) n))‖ ^ 2 = 0) ∧
    (∀ n : ℕ,
      ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
          W1p.value (φ n : W1p volume unitBox1D 2) x ∂volume =
        ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
          W1p.value (φ 0 : W1p volume unitBox1D 2) x ∂volume) ∧
    (∀ n : ℕ,
      ‖W1p.value ((φ (n + 1) : W1p volume unitBox1D 2) -
          W1p.const (meanL (φ 0 : W1p volume unitBox1D 2)))‖ ^ 2 ≤ 0) ∧
    (∀ n : ℕ,
      ‖W1p.value (φ (n + 1) : W1p volume unitBox1D 2)‖ ^ 2 ≤
        0 + 1 * (f0CoerciveShift 1 +
          (max 1 (2 * ((|(-1 : ℝ)| * (|(-1 : ℝ)| + 1)) / (4 * 1) + 1) / (3 * 1))) ^ 3) *
          volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have hw1 := steady_const_step_general (constSubmodule volume unitBox1D 2)
    (constSubmodule volume unitBox1D 2) (constSubmodule volume unitBox1D 2) 1 1
    (f0Deriv_one 1) ⟨W1p.const 1, const_mem_constSubmodule 1⟩ rfl
  have hmass := fullyDiscrete_mass_conservation_seq (const_mem_constSubmodule 1)
    one_ne_zero (unitBox1D_const_one_seq 1)
  exact ⟨hw1.1, hw1.2, unitBox1D_const_one_seq 1, unitBox1D_const_one_seq (-1),
    unitBox1D_const_one_compat0, unitBox1D_const_one_energy_zero 1,
    unitBox1D_const_one_energy_law, hmass, unitBox1D_const_one_sub_mean_bound,
    unitBox1D_const_one_general_g0_bound⟩

/-- Active zero-mean witness on `unitBox1D`: the steady zero trajectory `(0, 0, 0)` satisfies
all hypotheses of `fullyDiscrete_uniform_l2_bound_of_zeroMean_convex` and attains its uniform `L²`
bound. -/
theorem fullyDiscrete_zero_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      SolvesFullyDiscreteSeq 1 1 1 1 1 1 1 S S S (0 : ℕ → S) 0 0 ∧
      meanL ((0 : ℕ → S) 0 : W1p volume unitBox1D 2) = 0 ∧
      freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : S) 0 =
        volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ∀ n : ℕ,
        ‖W1p.value ((0 : ℕ → S) (n + 1) : W1p volume unitBox1D 2)‖ ^ 2 ≤
          2 * C_P ^ 4 * (1 : ℝ)⁻¹ *
            volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  dsimp only
  have hconv_ex := fullyDiscrete_uniform_l2_bound_of_zeroMean_convex
    (mu := volume) (Omega := unitBox1D) unitBox1D_convex unitBox1D_isBounded
  rcases hconv_ex with ⟨C_P, hCP, hconv_bd⟩
  have hseq : SolvesFullyDiscreteSeq 1 1 1 1 1 1 1
      (constSubmodule volume unitBox1D 2)
      (constSubmodule volume unitBox1D 2)
      (constSubmodule volume unitBox1D 2)
      (0 : ℕ → constSubmodule volume unitBox1D 2) 0 0 := fun _ ↦
    (steady_const_step_general (constSubmodule volume unitBox1D 2)
      (constSubmodule volume unitBox1D 2) (constSubmodule volume unitBox1D 2) 1 0
      (f0Deriv_zero 1) 0 const_zero.symm).1
  have hcompat0 : ∀ σbar : constSubmodule volume unitBox1D 2,
      l2Inner ((0 : ℕ → constSubmodule volume unitBox1D 2) 0 : W1p volume unitBox1D 2) σbar =
      l2GradInner ((0 : ℕ → constSubmodule volume unitBox1D 2) 0 :
        W1p volume unitBox1D 2) σbar := fun σbar ↦ by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, l2Inner_zero_left, l2GradInner_zero_left]
  have hmean0 : meanL ((0 : ℕ → constSubmodule volume unitBox1D 2) 0 :
      W1p volume unitBox1D 2) = 0 := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
  have hE0 : freeEnergyW1p 1 1 1 1 1 volume unitBox1D
      ((0 : constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) 0 =
      volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
    have h0coe : ((0 : constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = 0 := rfl
    rw [freeEnergyW1p_def, h0coe]
    have hae : (fun x ↦ energyDensity 1 1 1 1 1
        (W1p.value (0 : W1p volume unitBox1D 2) x)
        (W1p.gradient (0 : W1p volume unitBox1D 2) x)
        (W1p.value (0 : W1p volume unitBox1D 2) x)) =ᵐ[
        volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [unitBox1D_value_zero_ae, unitBox1D_gradient_zero_ae] with x hv hg
      rw [hv, hg, energyDensity_zero, mul_one]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
  exact ⟨C_P, hCP, hseq, hmean0, hE0, hconv_bd zero_le_one zero_le_one zero_le_one zero_le_one
    one_pos zero_le_one one_pos (const_mem_constSubmodule 1) le_rfl
    unitBox1D_constSubmodule_memLp_top hcompat0 hmean0 hseq hE0.le⟩

/-- Separation witness on `unitBox1D`: `(φ_next = 0, μ_next = 0, σ_next = W1p.const 1)` fails
`SolvesFullyDiscreteStep` (for any previous step `(φ_n, μ_n, σ_n)`) because the auxiliary
curvature equation tested at `σbar = W1p.const 1` gives `volume.real unitBox1D = 0`. -/
theorem fullyDiscrete_sigma_fail_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    ∀ (φ_n μ_n σ_n : S),
      ¬ SolvesFullyDiscreteStep 1 1 1 1 1 1 1 S S S
          φ_n μ_n σ_n 0 0 ⟨W1p.const 1, const_mem_constSubmodule 1⟩ := by
  intro S φ_n μ_n σ_n hsol
  have heq3 := ((solvesFullyDiscreteStep_def 1 1 1 1 1 1 1 S S S
    φ_n μ_n σ_n 0 0 ⟨W1p.const 1, const_mem_constSubmodule 1⟩).mp hsol).2.2
    ⟨W1p.const 1, const_mem_constSubmodule 1⟩
  have h0_rhs : l2GradInner ((0 : S) : W1p volume unitBox1D 2) (W1p.const 1) = 0 :=
    l2GradInner_const_right 0 1
  have hlhs : l2Inner (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) (W1p.const 1) =
      volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [l2Inner_const_left, one_mul,
      integral_congr_ae unitBox1D_value_const_one_ae, setIntegral_const, smul_eq_mul, mul_one]
  change l2Inner (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) (W1p.const 1) =
    l2GradInner ((0 : S) : W1p volume unitBox1D 2) (W1p.const 1) at heq3
  rw [hlhs, h0_rhs] at heq3
  linarith [unitBox1D_pos_vol]

end Witnesses

end Papers.arxiv_2503_23516

end

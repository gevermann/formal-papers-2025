module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Silvia Sastre-Gómez,
   "Non-autonomous problem for a $2m$-th order semilinear nonlocal parabolic equation",
   arXiv:2507.20257v1, https://arxiv.org/abs/2507.20257, DOI:
   https://doi.org/10.1007/s00028-025-01174-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_20257/README.md.
-/

public import Papers.arxiv_2507_20257.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.Distribution.OneDimDistribution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Semigroups.Identity
import TauCeti.Analysis.Sobolev.Wkp.Extension

/-!
# Sobolev and Mild-Comparison Counterexamples

Self-contained `TauCeti.Wkp0` counterexamples accompanying `README.md#formalization-notes`
under standard Lean axioms:

1. Failure of literal Theorem 2.4(i)/(iii) when the reaction
   $\gamma I + g(t, \cdot)$ is continuous and globally monotone without local Lipschitz regularity
   (`exists_nonLipschitz_monotone_comparison_failure`).
2. Order reversal in Theorem 2.5 between `IsAuxMildSolution` with
   $(b_0 / a_1) f_0$ and `IsRescaledNonlocalMildSolution` when $b_0 f_0 < 0$ and $0 < a_0 < a_1$
   (`exists_firstTheo_negative_reaction_reversal_wkp0`).
3. Unboundedness of $|u|_{L^\infty(B(0, 1))}$ on the unit ball of $H_0^1(B(0, 1)) \subset
   \mathbb{R}^3$ ($N = 3 > 2 = 2m$, $m = 1$) (`not_linfty_bounded_unitBall_wkp0`).
4. Non-integrability of $|u|^7$ and $F(x, u) = \frac{1}{7} u^7$ at the paper's upper growth bound
   $\rho = 2^* = 6$ in $H_0^1(B(0, 1)) \subset \mathbb{R}^3$
   (`exists_critical_exponent_primitive_not_integrable`).
5. Failure of Stampacchia clamping $u \mapsto \max(u, 0)$ to preserve $H_0^2(B(0, 1))$ in
   $\mathbb{R}^5$ ($m = 2, N = 5 > 4$) (`exists_wkp0_posPart_not_mem_secondOrder`).

## Main declarations

- `Papers.arxiv_2507_20257.exists_nonLipschitz_monotone_comparison_failure`
- `Papers.arxiv_2507_20257.exists_firstTheo_negative_reaction_reversal_wkp0`
- `Papers.arxiv_2507_20257.not_linfty_bounded_unitBall_wkp0`
- `Papers.arxiv_2507_20257.exists_critical_exponent_primitive_not_integrable`
- `Papers.arxiv_2507_20257.exists_wkp0_posPart_not_mem_secondOrder`

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 1 & Section 3, exponent bound `1 ≤ ρ ≤ 2N/(N-2m)` (lines 158, 176) and energy class
  $E \in C^1(H_0^m(\Omega))$ (line 488): `exists_critical_exponent_primitive_not_integrable`.
- Section 2.1, Theorem 2.4 (`\label{TheoCLR}`, items (i) and (iii), lines 321–337):
  `exists_nonLipschitz_monotone_comparison_failure`.
- Section 2.1, Definition 2.2 and Theorem 2.5 (`\label{FirstTheo}`,
  lines 270–279, 342–373): `exists_firstTheo_negative_reaction_reversal_wkp0`,
  `not_linfty_bounded_unitBall_wkp0`.
- Section 3, Theorem 3.2 truncation in $H_0^m(\Omega)$ ($m > 1$, lines 78, 549–560):
  `exists_wkp0_posPart_not_mem_secondOrder`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion.
-/

public section

namespace Papers.arxiv_2507_20257

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

private lemma exists_pos_wkp0_bump (N m : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∃ ψ : TauCeti.Wkp0 volume Ω 2 m, 0 < ψ := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hχ_supp : tsupport (χ : EuclideanSpace ℝ (Fin N) → ℝ) ⊆ Ω := χ.tsupport_eq.symm ▸
    (Metric.closedBall_subset_ball (show χ.rOut < R by dsimp only [χ]; linarith)).trans hball
  let χ_test : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp⟩
  let ψ : TauCeti.Wkp0 volume Ω 2 m :=
    TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) m χ_test
  have hψ_nn : 0 ≤ ψ := by
    rw [TauCeti.Wkp0.nonneg_iff_ae]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 χ_test] with x hx
    rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ, hx]
    exact χ.nonneg' x
  refine ⟨ψ, lt_of_le_of_ne hψ_nn fun h0 ↦ ?_⟩
  have hz : wkp0ValueL2 N m Ω ψ = 0 := by rw [← h0, map_zero]
  have hae0 : (χ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 χ_test,
      hz ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))] with x hx h0x
    rw [wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ,
      hx] at h0x; exact h0x
  have hB_null : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
      (Metric.ball x₀ (R / 4)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0)
    simp only [mem_ofPred_eq, Pi.zero_apply]
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]; exact one_ne_zero
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_self_of_subset_left ((Metric.ball_subset_ball (by linarith)).trans hball)] at hB_null
  exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by positivity)) hB_null

private lemma isEmbeddedMildSolutionOn_id_exp_smul {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (ψ : TauCeti.Wkp0 volume Ω 2 m) (α : ℝ) :
    Analysis.Semigroups.IsEmbeddedMildSolutionOn
      (TauCeti.Semigroups.StronglyContinuousSemigroup.id
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (wkp0ValueL2 N m Ω) (fun _ u ↦ (-α) • wkp0ValueL2 N m Ω u) 0 1
      (fun t ↦ Real.exp (-α * t) • ψ) := by
  have hu_cont : Continuous (fun t : ℝ ↦ Real.exp (-α * t) • ψ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hg_cont : Continuous (fun t : ℝ ↦ (-α) • wkp0ValueL2 N m Ω (Real.exp (-α * t) • ψ)) :=
    (continuous_const (y := -α)).smul ((wkp0ValueL2 N m Ω).continuous.comp hu_cont)
  rw [Analysis.Semigroups.isEmbeddedMildSolutionOn_iff]
  refine ⟨inferInstance, hu_cont.continuousOn, hg_cont.continuousOn, fun t ht ↦ ?_⟩
  have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) ((-α) * Real.exp (-α * ξ)) ξ := fun ξ _ ↦
    ((Real.hasDerivAt_exp (-α * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul (-α))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun ξ : ℝ ↦ (-α) * Real.exp (-α * ξ)) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hS_id : ∀ (r : ℝ) (x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      (TauCeti.Semigroups.StronglyContinuousSemigroup.id
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))).realOperator r x = x :=
    fun r x ↦ by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply]
  have hint_eq : (∫ ξ in Ioc (0 : ℝ) t, (-(α * Real.exp (-(α * ξ)))) • wkp0ValueL2 N m Ω ψ) =
      (Real.exp (-(α * t)) - 1) • wkp0ValueL2 N m Ω ψ := by
    rw [_root_.integral_smul_const, ← intervalIntegral.integral_of_le ht.1,
      show (fun ξ : ℝ ↦ -(α * Real.exp (-(α * ξ)))) = fun ξ ↦ (-α) * Real.exp (-α * ξ) by
        ext ξ; simp only [neg_mul],
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero, neg_mul]
  simp only [hS_id, mul_zero, Real.exp_zero, one_smul, map_smul, smul_smul, neg_mul]
  rw [hint_eq, sub_smul, one_smul, add_sub_cancel]

/-- Failure of literal Theorem 2.4(i)/(iii) without Lipschitz regularity on
$B_r^{H_0^m(\Omega)}(0)$: on any nonempty open $\Omega \subset \mathbb{R}^N$, with
$S_\Lambda = \mathrm{id}_{L^2(\Omega)}$ (positive with positive resolvent) and the continuous
monotone reaction $g(t, y) = \sqrt{\max(\langle y, w_0 \rangle_{L^2}, 0)}\,w_0$ along a
normalized nonnegative bump $0 < w_0 \in H_0^m(\Omega)$, both $u(t) \equiv 0$ and
$v(t) = (t^2 / 4)\psi$ are mild solutions from $v(0) = 0 \le 0 = u(0)$, and
$\gamma I + g(t, \cdot)$ is cone-preserving and globally monotone for every $\gamma > 0$, yet
$v(1) > 0 = u(1)$ and $v(1) \not\le u(1)$. -/
theorem exists_nonLipschitz_monotone_comparison_failure
    (N m : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∃ (S_Λ : TauCeti.Semigroups.StronglyContinuousSemigroup
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (g : ℝ → TauCeti.Wkp0 volume Ω 2 m →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
      (u v : ℝ → TauCeti.Wkp0 volume Ω 2 m),
      S_Λ.IsPositive ∧
      (∀ μ : ℝ, 0 < μ → ∀ x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
        0 ≤ x → 0 ≤ S_Λ.generator.resolvent μ x) ∧
      (∀ γ : ℝ, 0 < γ → ∀ (t : ℝ) (y : TauCeti.Wkp0 volume Ω 2 m), 0 ≤ y →
        0 ≤ γ • wkp0ValueL2 N m Ω y + g t y) ∧
      (∀ γ : ℝ, 0 < γ → ∀ (t : ℝ),
        Monotone (fun y : TauCeti.Wkp0 volume Ω 2 m ↦ γ • wkp0ValueL2 N m Ω y + g t y)) ∧
      (∀ t : ℝ, Monotone (g t)) ∧
      Continuous (fun p : ℝ × TauCeti.Wkp0 volume Ω 2 m ↦ g p.1 p.2) ∧
      IsAbstractNonlocalMildSolution N m Ω S_Λ g 0 1 u ∧
      IsAbstractNonlocalMildSolution N m Ω S_Λ g 0 1 v ∧
      v 0 ≤ u 0 ∧ 0 < v 1 ∧ u 1 < v 1 ∧ ¬ v 1 ≤ u 1 := by
  obtain ⟨φ, hφ_pos⟩ := exists_pos_wkp0_bump N m hΩ
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let c₀ : ℝ := ‖wkp0ValueL2 N m Ω φ‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr fun h0 ↦ hφ_pos.ne' <|
    wkp0ValueL2_injective N m Ω (h0.trans (map_zero (wkp0ValueL2 N m Ω)).symm)
  let ψ : TauCeti.Wkp0 volume Ω 2 m := c₀⁻¹ • φ
  let w₀ : Lp ℝ 2 μ := wkp0ValueL2 N m Ω ψ
  have hψ_pos : 0 < ψ := lt_of_le_of_ne (smul_nonneg (inv_nonneg.mpr hc₀_pos.le) hφ_pos.le)
    fun h0 ↦ hφ_pos.ne' ((smul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hc₀_pos.ne'))
  have hw₀_nn : 0 ≤ w₀ := wkp0ValueL2_nonneg_iff.mp hψ_pos.le
  have hw₀_norm : ‖w₀‖ = 1 := by
    change ‖wkp0ValueL2 N m Ω (c₀⁻¹ • φ)‖ = 1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₀_pos.le),
      inv_mul_cancel₀ hc₀_pos.ne']
  let S_Λ := TauCeti.Semigroups.StronglyContinuousSemigroup.id (Lp ℝ 2 μ)
  have hS_pos : S_Λ.IsPositive := fun _ _ hx ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]; exact hx
  have hS_res : ∀ μ₀ : ℝ, 0 < μ₀ → ∀ x : Lp ℝ 2 μ, 0 ≤ x → 0 ≤ S_Λ.generator.resolvent μ₀ x :=
    fun μ₀ hμ₀ x hx ↦ hS_pos.resolvent_nonneg isClosed_nonneg
      TauCeti.Semigroups.StronglyContinuousSemigroup.id_hasGrowthBound hμ₀ hx
  let g : ℝ → TauCeti.Wkp0 volume Ω 2 m → Lp ℝ 2 μ := fun _ y ↦
    Real.sqrt (max ⟪wkp0ValueL2 N m Ω y, w₀⟫_ℝ 0) • w₀
  have hg_nn : ∀ t y, 0 ≤ g t y := fun _ _ ↦ smul_nonneg (Real.sqrt_nonneg _) hw₀_nn
  have hinner_mono : ∀ ⦃y₁ y₂ : TauCeti.Wkp0 volume Ω 2 m⦄, y₁ ≤ y₂ →
      ⟪wkp0ValueL2 N m Ω y₁, w₀⟫_ℝ ≤ ⟪wkp0ValueL2 N m Ω y₂, w₀⟫_ℝ := by
    intro y₁ y₂ hle
    have h12 : (wkp0ValueL2 N m Ω y₁ : EuclideanSpace ℝ (Fin N) → ℝ) ≤ᵐ[μ] wkp0ValueL2 N m Ω y₂ :=
      (Lp.coeFn_le _ _).mpr (wkp0ValueL2_le_iff.mp hle)
    have hw0_ae : (0 : EuclideanSpace ℝ (Fin N) → ℝ) ≤ᵐ[μ] w₀ := (Lp.coeFn_nonneg w₀).mpr hw₀_nn
    rw [L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [h12, hw0_ae] with x hx hwx
    change ⟪wkp0ValueL2 N m Ω y₁ x, w₀ x⟫_ℝ ≤ ⟪wkp0ValueL2 N m Ω y₂ x, w₀ x⟫_ℝ
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_le_mul_of_nonneg_left hx hwx
  have hg_mono : ∀ t : ℝ, Monotone (g t) := fun t y₁ y₂ hle ↦ by
    have hsq := Real.sqrt_le_sqrt (max_le_max_right 0 (hinner_mono hle))
    rw [← sub_nonneg, show g t y₂ - g t y₁ = _ from rfl]; dsimp [g]; rw [← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hsq) hw₀_nn
  have hg_cont : Continuous (fun p : ℝ × TauCeti.Wkp0 volume Ω 2 m ↦ g p.1 p.2) :=
    ((((wkp0ValueL2 N m Ω).continuous.comp continuous_snd).inner continuous_const).max
      continuous_const).sqrt.smul continuous_const
  let u : ℝ → TauCeti.Wkp0 volume Ω 2 m := fun _ ↦ 0
  let v : ℝ → TauCeti.Wkp0 volume Ω 2 m := fun t ↦ (t ^ 2 / 4) • ψ
  have hS_id : ∀ (r : ℝ) (x : Lp ℝ 2 μ), S_Λ.realOperator r x = x := fun _ _ ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply]
  have hu_sol : IsAbstractNonlocalMildSolution N m Ω S_Λ g 0 1 u := by
    rw [isAbstractNonlocalMildSolution_iff, zero_add,
      Analysis.Semigroups.isEmbeddedMildSolutionOn_iff]
    have hgu0 : ∀ ξ : ℝ, g ξ (u ξ) = 0 := fun _ ↦ by
      dsimp [u, g]; rw [map_zero, inner_zero_left, max_self, Real.sqrt_zero, zero_smul]
    have hgu_cont : ContinuousOn (fun t : ℝ ↦ g t (u t)) (Icc 0 1) :=
      continuousOn_const.congr fun t _ ↦ hgu0 t
    refine ⟨inferInstance, continuousOn_const, hgu_cont, fun t _ ↦ ?_⟩
    rw [hS_id, show u 0 = 0 from rfl, map_zero, zero_add]
    have hint0 : (∫ ξ in Ioc (0 : ℝ) t, S_Λ.realOperator (t - ξ) (g ξ (u ξ))) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ by rw [hS_id, hgu0 ξ], integral_zero]
    rw [hint0]
  have hv_sol : IsAbstractNonlocalMildSolution N m Ω S_Λ g 0 1 v := by
    rw [isAbstractNonlocalMildSolution_iff, zero_add,
      Analysis.Semigroups.isEmbeddedMildSolutionOn_iff]
    have hv_cont : Continuous v := ((continuous_pow 2).div_const 4).smul continuous_const
    have hgv_cont : ContinuousOn (fun t : ℝ ↦ g t (v t)) (Icc 0 1) := by
      refine ((continuousOn_id.div_const 2).smul
        (continuousOn_const : ContinuousOn (fun _ ↦ w₀) _)).congr fun t ht ↦ ?_
      have hin : ⟪wkp0ValueL2 N m Ω (v t), w₀⟫_ℝ = t ^ 2 / 4 := by
        dsimp [v]; rw [map_smul, real_inner_smul_left]
        change (t ^ 2 / 4) * ⟪w₀, w₀⟫_ℝ = t ^ 2 / 4
        rw [real_inner_self_eq_norm_sq, hw₀_norm, one_pow, mul_one]
      dsimp [g]
      rw [hin, max_eq_left (by positivity), show t ^ 2 / 4 = (t / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith [ht.1])]
    refine ⟨inferInstance, hv_cont.continuousOn, hgv_cont, fun t ht ↦ ?_⟩
    have hgv_eq : ∀ ξ ∈ Ioc (0 : ℝ) t, g ξ (v ξ) = (ξ / 2) • w₀ := fun ξ hξ ↦ by
      have hξ_nn : 0 ≤ ξ := hξ.1.le
      have hin : ⟪wkp0ValueL2 N m Ω (v ξ), w₀⟫_ℝ = ξ ^ 2 / 4 := by
        dsimp [v]; rw [map_smul, real_inner_smul_left]
        change (ξ ^ 2 / 4) * ⟪w₀, w₀⟫_ℝ = ξ ^ 2 / 4
        rw [real_inner_self_eq_norm_sq, hw₀_norm, one_pow, mul_one]
      dsimp [g]
      rw [hin, max_eq_left (by positivity), show ξ ^ 2 / 4 = (ξ / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have hint_eq : ∫ ξ in Ioc (0 : ℝ) t, S_Λ.realOperator (t - ξ) (g ξ (v ξ)) =
        (t ^ 2 / 4) • w₀ := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ by rw [hS_id, hgv_eq ξ hξ],
        _root_.integral_smul_const, ← intervalIntegral.integral_of_le ht.1]
      have hd : ∀ ξ ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (ξ / 2) ξ := fun ξ _ ↦ by
        simpa using ((hasDerivAt_pow 2 ξ).div_const 4).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.div_const 2).intervalIntegrable 0 t)]
      norm_num
    rw [hint_eq, hS_id]
    have hv0 : v 0 = 0 := by dsimp [v]; rw [zero_pow two_ne_zero, zero_div, zero_smul]
    rw [hv0, map_zero, zero_add]
    exact map_smul (wkp0ValueL2 N m Ω) (t ^ 2 / 4) ψ
  have hv1_pos : 0 < v 1 := by
    have h14 : (0 : ℝ) < 1 ^ 2 / 4 := by norm_num
    exact lt_of_le_of_ne (smul_nonneg h14.le hψ_pos.le) fun h0 ↦
      hψ_pos.ne' ((smul_eq_zero.mp h0.symm).resolve_left h14.ne')
  have hu1_lt_v1 : u 1 < v 1 := by simpa [u] using hv1_pos
  have hv0_le_u0 : v 0 ≤ u 0 := by
    have hv0 : v 0 = 0 := by dsimp [v]; rw [zero_pow two_ne_zero, zero_div, zero_smul]
    change v 0 ≤ 0; rw [hv0]
  exact ⟨S_Λ, g, u, v, hS_pos, hS_res,
    fun γ hγ t y hy ↦ add_nonneg (smul_nonneg hγ.le (wkp0ValueL2_nonneg_iff.mp hy)) (hg_nn t y),
    fun γ hγ t _ _ hle ↦ add_le_add (smul_le_smul_of_nonneg_left (wkp0ValueL2_le_iff.mp hle) hγ.le)
      (hg_mono t hle),
    hg_mono, hg_cont, hu_sol, hv_sol, hv0_le_u0, hv1_pos, hu1_lt_v1, not_le_of_gt hu1_lt_v1⟩

/-- On any nonempty open set $\Omega \subset \mathbb{R}^N$, there exist a positive strongly
continuous semigroup $S_{\mathrm{lin}}$ on $L^2(\Omega)$ with positive resolvent, diffusivity bounds
$0 < a_0 < a_1$ with $a(\sigma, t) \in [a_0, a_1]$ and $\phi(t) = t$, reaction bounds $b_0 < b_1$
with monotone cone-preserving shifted reactions on $H_0^m(\Omega)$, an auxiliary mild solution $z$
with $(b_0 / a_1) f_0$, and a rescaled nonlocal mild solution $w$ starting at $0 < z(0) \le w(0)$
with $b_0 f_0(w(0)) < 0$ such that $w(1) < z(1)$ and $z(1) \not\le w(1)$ in $H_0^m(\Omega)$. -/
theorem exists_firstTheo_negative_reaction_reversal_wkp0
    (N m : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ) (lam₀ : ℝ) :
    ∃ (S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (a₀ a₁ b₀ b₁ : ℝ) (a : ℝ → ℝ → ℝ)
      (f₀ f₁ : TauCeti.Wkp0 volume Ω 2 m →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
      (fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
      (z w : ℝ → TauCeti.Wkp0 volume Ω 2 m),
      S_lin.IsPositive ∧
      (∀ μ : ℝ, 0 < μ → ∀ x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
        0 ≤ x → 0 ≤ S_lin.generator.resolvent μ x) ∧
      0 < a₀ ∧ a₀ < a₁ ∧ 0 < b₀ ∧ b₀ < b₁ ∧ Continuous (Function.uncurry a) ∧
      (∀ σ t : ℝ, a₀ ≤ a σ t ∧ a σ t ≤ a₁) ∧
      (∀ (t : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m), 0 ≤ u →
        b₀ • f₀ u ≤ fL2 t u ∧ fL2 t u ≤ b₁ • f₁ u) ∧
      (∃ γ > 0,
        (∀ (t : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m), 0 ≤ u →
          0 ≤ γ • wkp0ValueL2 N m Ω u + b₀ • f₀ u ∧
          γ • wkp0ValueL2 N m Ω u + b₀ • f₀ u ≤
            γ • wkp0ValueL2 N m Ω u + rescaledNonlocalReaction N m Ω pA lam₀ a id fL2 t u ∧
          γ • wkp0ValueL2 N m Ω u + rescaledNonlocalReaction N m Ω pA lam₀ a id fL2 t u ≤
            γ • wkp0ValueL2 N m Ω u + b₁ • f₁ u) ∧
        Monotone (fun u ↦ γ • wkp0ValueL2 N m Ω u + b₀ • f₀ u) ∧
        Monotone (fun u ↦ γ • wkp0ValueL2 N m Ω u + b₁ • f₁ u)) ∧
      kirchhoffTimeScale N m Ω pA lam₀ a w = id ∧
      IsAuxMildSolution N m Ω S_lin (fun u ↦ (b₀ / a₁) • f₀ u) 1 z ∧
      IsRescaledNonlocalMildSolution N m Ω S_lin pA lam₀ a id fL2 0 1 w ∧
      0 < z 0 ∧ z 0 ≤ w 0 ∧ b₀ • f₀ (w 0) < 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < z t ∧ 0 < w t) ∧ w 1 < z 1 ∧ ¬ z 1 ≤ w 1 := by
  obtain ⟨ψ, hψ_pos⟩ := exists_pos_wkp0_bump N m hΩ
  let X := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
  let S_lin := TauCeti.Semigroups.StronglyContinuousSemigroup.id X
  have hS_pos : S_lin.IsPositive := fun _ _ hx ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]; exact hx
  let f₀ : TauCeti.Wkp0 volume Ω 2 m → X := fun u ↦ -wkp0ValueL2 N m Ω u
  let f₁ : TauCeti.Wkp0 volume Ω 2 m → X := fun _ ↦ 0
  let fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m → X := fun _ u ↦ -wkp0ValueL2 N m Ω u
  let z : ℝ → TauCeti.Wkp0 volume Ω 2 m := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t) • ψ
  let w : ℝ → TauCeti.Wkp0 volume Ω 2 m := fun t ↦ Real.exp (-1 * t) • ψ
  have hpos_smul : ∀ c : ℝ, 0 < c → 0 < c • ψ := fun c hc ↦
    lt_of_le_of_ne (smul_nonneg hc.le hψ_pos.le) fun h0 ↦
      hψ_pos.ne' ((smul_eq_zero.mp h0.symm).resolve_left hc.ne')
  have hlt_smul : ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ • ψ < c₂ • ψ := fun {c₁ c₂} hc ↦ by
    have hd_pos : 0 < (c₂ - c₁) • ψ := hpos_smul (c₂ - c₁) (sub_pos.mpr hc)
    rw [show c₂ • ψ = c₁ • ψ + (c₂ - c₁) • ψ by rw [sub_smul, add_sub_cancel]]
    exact lt_of_le_of_ne (le_add_of_nonneg_right hd_pos.le) fun h ↦
      hd_pos.ne' (add_eq_left.mp h.symm)
  have hwz1 : w 1 < z 1 := hlt_smul (Real.exp_lt_exp.mpr (by norm_num))
  refine ⟨S_lin, 1, 2, 1, 2, fun _ _ ↦ 1, f₀, f₁, fL2, z, w, hS_pos,
    fun μ hμ x hx ↦ hS_pos.resolvent_nonneg isClosed_nonneg
      TauCeti.Semigroups.StronglyContinuousSemigroup.id_hasGrowthBound hμ hx,
    zero_lt_one, by norm_num, zero_lt_one, by norm_num, continuous_const,
    fun _ _ ↦ ⟨le_rfl, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, by simpa [z] using hψ_pos,
    by simp [z, w], ?_, fun _ _ ↦ ⟨hpos_smul _ (Real.exp_pos _), hpos_smul _ (Real.exp_pos _)⟩,
    hwz1, not_le_of_gt hwz1⟩
  · intro _ u hu; simp only [f₀, f₁, fL2, one_smul, smul_zero, le_rfl, true_and, neg_nonpos]
    exact wkp0ValueL2_nonneg_iff.mp hu
  · refine ⟨2, zero_lt_two, fun _ u hu ↦ ?_, fun _ _ hle ↦ ?_, fun _ _ hle ↦ ?_⟩
    · have hι : 0 ≤ wkp0ValueL2 N m Ω u := wkp0ValueL2_nonneg_iff.mp hu
      simp only [f₀, f₁, fL2, rescaledNonlocalReaction_apply, inv_one, one_smul, smul_zero,
        add_zero, two_smul, add_neg_cancel_right]
      exact ⟨hι, le_rfl, le_add_of_nonneg_right hι⟩
    · simp only [f₀, one_smul, two_smul, add_neg_cancel_right]; exact wkp0ValueL2_le_iff.mp hle
    · simp only [f₁, smul_zero, add_zero]
      exact smul_le_smul_of_nonneg_left (wkp0ValueL2_le_iff.mp hle) zero_le_two
  · ext t; rw [kirchhoffTimeScale_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one, id_eq]
  · rw [isAuxMildSolution_iff,
      show (fun (_ : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m) ↦ ((1 : ℝ) / 2) • f₀ u) =
        fun _ u ↦ (-(1 / 2 : ℝ)) • wkp0ValueL2 N m Ω u by ext _ u; simp [f₀, smul_neg, neg_smul]]
    exact isEmbeddedMildSolutionOn_id_exp_smul ψ (1 / 2)
  · rw [isRescaledNonlocalMildSolution_iff, zero_add,
      show rescaledNonlocalReaction N m Ω pA lam₀ (fun _ _ ↦ 1) id fL2 =
        fun _ u ↦ (-1 : ℝ) • wkp0ValueL2 N m Ω u by
          ext _ u; simp [rescaledNonlocalReaction_apply, fL2]]
    exact isEmbeddedMildSolutionOn_id_exp_smul ψ 1
  · simp only [w, mul_zero, Real.exp_zero, one_smul, f₀, neg_lt_zero]
    exact lt_of_le_of_ne (wkp0ValueL2_nonneg_iff.mp hψ_pos.le) fun h0 ↦
      hψ_pos.ne' ((wkp0ValueL2_injective N m Ω)
        (h0.symm.trans (map_zero (wkp0ValueL2 N m Ω)).symm))

/-- On the open unit ball $B(0, 1) \subset \mathbb{R}^3$ ($N = 3 > 2 = 2m$ with $m = 1$), for every
constant $C \in \mathbb{R}$ there exists a nonnegative function $u \in H_0^1(B(0, 1))$ with
$\|u\|_{H_0^1(B(0, 1))} \le 1$ whose underlying $L^2(B(0, 1))$ representative is not essentially
bounded by $C$ on $B(0, 1)$, refuting any continuous embedding $H_0^1(B(0, 1)) \hookrightarrow
L^\infty(B(0, 1))$ in supercritical dimension $N > 2m$. -/
theorem not_linfty_bounded_unitBall_wkp0 (C : ℝ) :
    ∃ u : TauCeti.Wkp0 volume
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2 1,
      0 ≤ u ∧ ‖u‖ ≤ 1 ∧
      ¬ (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
          |wkp0ValueL2 3 1
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ u x| ≤ C) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω₁ : Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  let χ : ContDiffBump (0 : E3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let M : ℝ := (∫ y : E3, (χ y) ^ 2) + ∫ y : E3, ‖fderiv ℝ (χ : E3 → ℝ) y‖ ^ 2
  have hI1_nn : 0 ≤ ∫ y : E3, (χ y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  let R : ℝ := Real.sqrt M + 1
  have hR_pos : 0 < R := by positivity
  let k : ℕ := Nat.ceil ((max C 0 + 1) * R) + 1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  let c : ℝ := (k : ℝ) ^ 2
  have hc1 : 1 ≤ c := by dsimp [c]; nlinarith
  have hc_pos : 0 < c := by linarith
  let gk : E3 → ℝ := fun x ↦ (k : ℝ) * χ (c • x)
  have hgk_supp : Function.support gk ⊆ Metric.closedBall (0 : E3) (1 / 2) := fun x hx ↦ by
    have hmem : c • x ∈ tsupport (χ : E3 → ℝ) :=
      subset_tsupport _ fun h0 ↦ hx (by simp [gk, h0])
    rw [χ.tsupport_eq] at hmem
    have hcx : ‖c • x‖ ≤ 1 / 2 := by simpa [χ, Metric.mem_closedBall, dist_zero_right] using hmem
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le] at hcx
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]
  let φk : 𝓓(Ω₁, ℝ) :=
    { toFun := gk
      contDiff' := contDiff_const.mul (χ.contDiff.comp ((c • ContinuousLinearMap.id ℝ E3).contDiff))
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (ProperSpace.isCompact_closedBall (0 : E3) (1 / 2)) hgk_supp
      tsupport_subset' := (closure_minimal hgk_supp Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)) }
  let vk : TauCeti.Wkp0 volume Ω₁ 2 1 := TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 1 φk
  let ψk : 𝓓((⊤ : Opens E3), ℝ) := TestFunction.monoCLM ℝ φk
  have hψk_coe : (ψk : E3 → ℝ) = gk := by ext x; simp [ψk, TestFunction.monoCLM_apply, le_top]; rfl
  have hvk_norm_sq : ‖vk‖ ^ 2 = (∫ x : E3, (gk x) ^ 2) + ∫ x : E3, ‖fderiv ℝ gk x‖ ^ 2 := by
    have hn : ‖vk‖ = ‖TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E3) 2 ψk‖ := by
      change ‖(vk : TauCeti.Wkp volume Ω₁ 2 1)‖ = _
      rw [TauCeti.Wkp0.coe_ofTestFunctionₗ,
        ← TauCeti.Wkp.norm_ofTestFunctionₗ_monoCLM (le_top : Ω₁ ≤ ⊤) 1 φk,
        TauCeti.Wkp.ofTestFunctionₗ_one]; rfl
    rw [hn, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.norm_value_ofTestFunctionₗ_top_sq,
      TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq, hψk_coe]
  have hfin3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hint_val : ∫ x : E3, (gk x) ^ 2 ≤ ∫ y : E3, (χ y) ^ 2 := by
    rw [show (fun x : E3 ↦ (gk x) ^ 2) = fun x : E3 ↦ c * (χ (c • x)) ^ 2 by
        ext x; dsimp [gk, c]; ring, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun y : E3 ↦ (χ y) ^ 2) c (hR := hc_pos.le),
      hfin3, smul_eq_mul, ← mul_assoc]
    have hle1 : c * (c ^ 3)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      simpa using pow_le_pow_right₀ hc1 (by omega : 1 ≤ 3)
    exact (mul_le_mul_of_nonneg_right hle1 hI1_nn).trans_eq (one_mul _)
  have hint_grad : ∫ x : E3, ‖fderiv ℝ gk x‖ ^ 2 = ∫ y : E3, ‖fderiv ℝ (χ : E3 → ℝ) y‖ ^ 2 := by
    have hfd : ∀ x : E3, ‖fderiv ℝ gk x‖ ^ 2 = c ^ 3 * ‖fderiv ℝ (χ : E3 → ℝ) (c • x)‖ ^ 2 := by
      intro x; let L : E3 →L[ℝ] E3 := c • ContinuousLinearMap.id ℝ E3
      have hχd := ((χ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt (x := L x)
      have hgkd : HasFDerivAt gk (((k : ℝ) * c) • fderiv ℝ (χ : E3 → ℝ) (c • x)) x :=
        ((hχd.hasFDerivAt.comp x L.hasFDerivAt).const_mul (k : ℝ)).congr_fderiv
          (by ext v; simp only [L, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
            Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]; ring)
      rw [hgkd.fderiv, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      congr 1; dsimp [c]; ring
    simp_rw [hfd]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun y : E3 ↦ ‖fderiv ℝ (χ : E3 → ℝ) y‖ ^ 2) c (hR := hc_pos.le),
      hfin3, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hc_pos.ne'), one_mul]
  have hvk_le : ‖vk‖ ≤ Real.sqrt M := Real.sqrt_sq (norm_nonneg vk) ▸
    Real.sqrt_le_sqrt (hvk_norm_sq ▸ add_le_add hint_val hint_grad.le)
  let u : TauCeti.Wkp0 volume Ω₁ 2 1 := R⁻¹ • vk
  have hu_ae : (wkp0ValueL2 3 1 Ω₁ u : E3 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : E3) 1)]
      fun x ↦ R⁻¹ * gk x := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul R⁻¹ (wkp0ValueL2 3 1 Ω₁ vk),
      TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φk] with x hsm hx
    rw [hsm, Pi.smul_apply, smul_eq_mul, wkp0ValueL2_apply,
      TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ, hx]; rfl
  have hu_nn : 0 ≤ u := by
    rw [wkp0ValueL2_nonneg_iff, ← Lp.coeFn_nonneg]
    filter_upwards [hu_ae] with x hx
    rw [hx]; exact mul_nonneg (inv_nonneg.mpr hR_pos.le)
      (mul_nonneg (Nat.cast_nonneg k) (χ.nonneg' _))
  have hu_norm : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    exact (mul_le_mul_of_nonneg_left (hvk_le.trans (by dsimp [R]; linarith))
      (inv_nonneg.mpr hR_pos.le)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
  refine ⟨u, hu_nn, hu_norm, fun hae ↦ ?_⟩
  let Bk := Metric.ball (0 : E3) (1 / (4 * c))
  have hBk_sub : Bk ⊆ Metric.ball (0 : E3) 1 :=
    Metric.ball_subset_ball ((div_le_one (by positivity)).mpr (by linarith))
  have hRk_gt : C < R⁻¹ * (k : ℝ) := by
    have hlt : (Nat.ceil ((max C 0 + 1) * R) : ℝ) < (k : ℝ) := by dsimp [k]; norm_cast; omega
    have hdiv : max C 0 + 1 < R⁻¹ * (k : ℝ) := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hR_pos]; linarith [Nat.le_ceil ((max C 0 + 1) * R)]
    linarith [le_max_left C 0]
  have hBk_null : (volume.restrict (Metric.ball (0 : E3) 1)) Bk = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (hae.and hu_ae))
    simp only [mem_ofPred_eq, not_and_or]
    by_cases hval : wkp0ValueL2 3 1 Ω₁ u x = R⁻¹ * gk x
    · left; rw [hval]
      have hcx : c • x ∈ Metric.closedBall (0 : E3) χ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hx' : ‖x‖ < 1 / (4 * c) := by simpa [Bk, Metric.mem_ball, dist_zero_right] using hx
        have hlt := mul_lt_mul_of_pos_left hx' hc_pos
        have hsimp : c * (1 / (4 * c)) = 1 / 4 := by field_simp
        dsimp [χ]; linarith
      rw [show gk x = (k : ℝ) by dsimp [gk]; rw [χ.one_of_mem_closedBall hcx, mul_one],
        abs_of_nonneg (by positivity)]
      exact not_le_of_gt hRk_gt
    · exact Or.inr hval
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_self_of_subset_left hBk_sub] at hBk_null
  exact Metric.isOpen_ball.measure_ne_zero volume
    (Metric.nonempty_ball.mpr (by positivity)) hBk_null

private noncomputable def critCenter (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - (1 / 2 : ℝ) ^ (k + 1)) • EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def critRadius (k : ℕ) : ℝ := (1 / 256 : ℝ) ^ (k + 1)

private noncomputable def critAmp (k : ℕ) : ℝ := (15 : ℝ) ^ (k + 1)

private noncomputable def critBump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma critRadius_pos (k : ℕ) : 0 < critRadius k := by
  dsimp [critRadius]; positivity

private lemma critAmp_pos (k : ℕ) : 0 < critAmp k := by
  dsimp [critAmp]; positivity

private lemma critRadius_le_pow (k : ℕ) :
    critRadius k ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
  have hpow : (1 / 256 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hmul : (1 / 256 : ℝ) * (1 / 256 : ℝ) ^ k ≤ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k :=
    mul_le_mul (by norm_num) hpow (by positivity) (by norm_num)
  calc critRadius k = (1 / 256 : ℝ) * (1 / 256 : ℝ) ^ k := by dsimp [critRadius]; rw [pow_succ']
    _ ≤ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k := hmul
    _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_add]; ring

private lemma crit_ball_subset (k : ℕ) :
    Metric.closedBall (critCenter k) (critRadius k / 2) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro x hx
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  let s : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 1)
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hs0 : 0 ≤ s k := by
    have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 : ℝ) := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [s]; linarith
  have hc_norm : ‖critCenter k‖ = s k := by
    change ‖s k • e₀‖ = s k
    rw [norm_smul, Real.norm_of_nonneg hs0, he₀_norm, mul_one]
  have htri : ‖x‖ ≤ ‖x - critCenter k‖ + ‖critCenter k‖ := by
    simpa using norm_add_le (x - critCenter k) (critCenter k)
  have hpow_ge : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  dsimp [s] at hc_norm
  linarith [critRadius_le_pow k, critRadius_pos k]

private lemma crit_ball_pairwise_disjoint :
    Pairwise (fun i j ↦ Disjoint (Metric.ball (critCenter i) (critRadius i / 4))
      (Metric.ball (critCenter j) (critRadius j / 4))) := by
  intro i j hij
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  let s : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 1)
  have hlt_wlog : ∀ i j : ℕ, i < j →
      Disjoint (Metric.ball (critCenter i) (critRadius i / 4))
        (Metric.ball (critCenter j) (critRadius j / 4)) := by
    intro i j hlt
    rw [Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxi hxj
    have hs_le : s i ≤ s j := by
      dsimp [s]; linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (by omega : i + 1 ≤ j + 1)]
    have hdiff_c : s j - s i ≤ ‖critCenter i - critCenter j‖ := by
      have heq : critCenter i - critCenter j = (s i - s j) • e₀ := by
        change s i • e₀ - s j • e₀ = (s i - s j) • e₀; rw [← sub_smul]
      rw [heq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have htri : ‖critCenter i - critCenter j‖ ≤ ‖x - critCenter i‖ + ‖x - critCenter j‖ := by
      have heq : critCenter i - critCenter j = (critCenter i - x) + (x - critCenter j) := by abel
      rw [heq]
      exact (norm_add_le (critCenter i - x) (x - critCenter j)).trans_eq
        (by rw [norm_sub_rev (critCenter i) x])
    have hpow_j : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : i + 2 ≤ j + 1)
    have hpow_j2 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (i + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : i + 2 ≤ j + 2)
    have hs_gap : (1 / 2 : ℝ) ^ (i + 2) ≤ s j - s i := by
      have hhalf : (1 / 2 : ℝ) ^ (i + 1) - (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) ^ (i + 2) := by
        rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]; ring
      dsimp [s]; linarith
    have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 2) := by positivity
    linarith [critRadius_le_pow i, critRadius_le_pow j]
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt_wlog i j h
  · exact (hlt_wlog j i h).symm

private noncomputable def critGfn (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  critAmp k * critBump0 ((critRadius k)⁻¹ • (x - critCenter k))

private lemma critGfn_supp (k : ℕ) :
    Function.support (critGfn k) ⊆ Metric.closedBall (critCenter k) (critRadius k / 2) := by
  intro x hx
  have hmem : (critRadius k)⁻¹ • (x - critCenter k) ∈
      tsupport (critBump0 : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    subset_tsupport _ fun h0 ↦ hx (by simp [critGfn, h0])
  rw [critBump0.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (critRadius_pos k).le)] at hmem
  rw [Metric.mem_closedBall, dist_eq_norm,
    ← mul_le_mul_iff_left₀ (inv_pos.mpr (critRadius_pos k))]
  dsimp [critBump0] at hmem
  linarith [show (critRadius k)⁻¹ * (critRadius k / 2) = 1 / 2 by
    field_simp [(critRadius_pos k).ne']]

private noncomputable def critPhi (k : ℕ) :
    𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩, ℝ) :=
  { toFun := critGfn k
    contDiff' := contDiff_const.mul <| critBump0.contDiff.comp <|
      (((critRadius k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).contDiff).comp
        (contDiff_id.sub contDiff_const)
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
      (ProperSpace.isCompact_closedBall (critCenter k) (critRadius k / 2)) (critGfn_supp k)
    tsupport_subset' :=
      (closure_minimal (critGfn_supp k) Metric.isClosed_closedBall).trans (crit_ball_subset k) }

private lemma critPhi_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    critPhi k x = critGfn k x := rfl

private noncomputable def critVk (k : ℕ) :
    TauCeti.Wkp0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2 1 :=
  TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 1 (critPhi k)

private noncomputable def critBound : ℝ :=
  Real.sqrt ((∫ y : EuclideanSpace ℝ (Fin 3), (critBump0 y) ^ 2) +
    ∫ y : EuclideanSpace ℝ (Fin 3),
      ‖fderiv ℝ (critBump0 : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2) + 1

private lemma critVk_norm_le (k : ℕ) :
    ‖critVk k‖ ≤ critBound * (15 / 16 : ℝ) ^ (k + 1) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω₁ : Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  let M : ℝ := (∫ y : E3, (critBump0 y) ^ 2) +
    ∫ y : E3, ‖fderiv ℝ (critBump0 : E3 → ℝ) y‖ ^ 2
  have hM_nn : 0 ≤ M := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  let ψk : 𝓓((⊤ : Opens E3), ℝ) := TestFunction.monoCLM ℝ (critPhi k)
  have hψk_coe : (ψk : E3 → ℝ) = critGfn k := by
    ext x; simp [ψk, TestFunction.monoCLM_apply, le_top]; rfl
  have hn : ‖critVk k‖ = ‖TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens E3) 2 ψk‖ := by
    change ‖(critVk k : TauCeti.Wkp volume Ω₁ 2 1)‖ = _
    rw [critVk, TauCeti.Wkp0.coe_ofTestFunctionₗ,
      ← TauCeti.Wkp.norm_ofTestFunctionₗ_monoCLM (le_top : Ω₁ ≤ ⊤) 1 (critPhi k),
      TauCeti.Wkp.ofTestFunctionₗ_one]; rfl
  have hnorm_sq :
      ‖critVk k‖ ^ 2 = (∫ x : E3, (critGfn k x) ^ 2) + ∫ x : E3, ‖fderiv ℝ (critGfn k) x‖ ^ 2 := by
    rw [hn, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.norm_value_ofTestFunctionₗ_top_sq,
      TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq, hψk_coe]
  have hfin3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  have htrans_val : ∫ x : E3, (critGfn k x) ^ 2 =
      critAmp k ^ 2 * critRadius k ^ 3 * ∫ y : E3, (critBump0 y) ^ 2 := by
    have hshift :=
      integral_add_right_eq_self (μ := volume) (fun x : E3 ↦ (critGfn k x) ^ 2) (critCenter k)
    have hcomp : ∫ x : E3, (critGfn k (x + critCenter k)) ^ 2 =
        critAmp k ^ 2 * ∫ x : E3, (critBump0 ((critRadius k)⁻¹ • x)) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [critGfn]; rw [add_sub_cancel_right]; ring
    rw [← hshift, hcomp, Measure.integral_comp_smul_of_nonneg volume
      (fun y : E3 ↦ (critBump0 y) ^ 2) (critRadius k)⁻¹
      (hR := (inv_pos.mpr (critRadius_pos k)).le), hfin3, smul_eq_mul, inv_pow, inv_inv]; ring
  have htrans_grad : ∫ x : E3, ‖fderiv ℝ (critGfn k) x‖ ^ 2 =
      critAmp k ^ 2 * critRadius k * ∫ y : E3, ‖fderiv ℝ (critBump0 : E3 → ℝ) y‖ ^ 2 := by
    have hfd : ∀ x : E3, ‖fderiv ℝ (critGfn k) x‖ ^ 2 =
        (critAmp k * (critRadius k)⁻¹) ^ 2 *
          ‖fderiv ℝ (critBump0 : E3 → ℝ) ((critRadius k)⁻¹ • (x - critCenter k))‖ ^ 2 := by
      intro x
      let L : E3 →L[ℝ] E3 := (critRadius k)⁻¹ • ContinuousLinearMap.id ℝ E3
      have hT : HasFDerivAt (fun z : E3 ↦ L (z - critCenter k)) L x :=
        L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (critCenter k))
      have hχ := ((critBump0.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
        (x := (critRadius k)⁻¹ • (x - critCenter k))
      have hL_eq : L (x - critCenter k) = (critRadius k)⁻¹ • (x - critCenter k) := rfl
      have hχ' : HasFDerivAt (critBump0 : E3 → ℝ)
          (fderiv ℝ (critBump0 : E3 → ℝ) ((critRadius k)⁻¹ • (x - critCenter k)))
          (L (x - critCenter k)) := hL_eq ▸ hχ.hasFDerivAt
      have hcomp_deriv : HasFDerivAt ((critBump0 : E3 → ℝ) ∘ fun z : E3 ↦ L (z - critCenter k))
          ((fderiv ℝ (critBump0 : E3 → ℝ) ((critRadius k)⁻¹ • (x - critCenter k))).comp L) x :=
        hχ'.comp x hT
      have hgd : HasFDerivAt (critGfn k)
          ((critAmp k * (critRadius k)⁻¹) •
            fderiv ℝ (critBump0 : E3 → ℝ) ((critRadius k)⁻¹ • (x - critCenter k))) x := by
        refine (hcomp_deriv.const_mul (critAmp k)).congr_fderiv ?_
        ext v; simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
        ring
      have hnonneg : 0 ≤ critAmp k * (critRadius k)⁻¹ :=
        mul_nonneg (critAmp_pos k).le (inv_nonneg.mpr (critRadius_pos k).le)
      rw [hgd.fderiv, norm_smul, Real.norm_of_nonneg hnonneg, mul_pow]
    simp_rw [hfd]
    rw [integral_const_mul, ← integral_add_right_eq_self
      (fun x : E3 ↦ ‖fderiv ℝ (critBump0 : E3 → ℝ) ((critRadius k)⁻¹ • (x - critCenter k))‖ ^ 2)
      (critCenter k)]
    simp_rw [add_sub_cancel_right]
    rw [Measure.integral_comp_smul_of_nonneg volume
      (fun y : E3 ↦ ‖fderiv ℝ (critBump0 : E3 → ℝ) y‖ ^ 2) (critRadius k)⁻¹
      (hR := (inv_pos.mpr (critRadius_pos k)).le), hfin3,
      smul_eq_mul, inv_pow, inv_inv, ← mul_assoc]
    congr 1; field_simp [(critRadius_pos k).ne']
  have hr3_le : critRadius k ^ 3 ≤ critRadius k := by
    have hr1 : critRadius k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [sq_nonneg (critRadius k), critRadius_pos k]
  have har_sq : critAmp k ^ 2 * critRadius k = ((15 / 16 : ℝ) ^ (k + 1)) ^ 2 := by
    dsimp [critAmp, critRadius]
    rw [show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num, pow_right_comm (1 / 16 : ℝ) 2 (k + 1),
      ← mul_pow, ← mul_pow, show (15 : ℝ) * (1 / 16) = 15 / 16 by norm_num, pow_right_comm]
  have hval_le : critAmp k ^ 2 * critRadius k ^ 3 * ∫ y : E3, (critBump0 y) ^ 2 ≤
      ((15 / 16 : ℝ) ^ (k + 1)) ^ 2 * ∫ y : E3, (critBump0 y) ^ 2 := by
    rw [← har_sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3_le (sq_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hgrad_le : critAmp k ^ 2 * critRadius k * ∫ y : E3, ‖fderiv ℝ (critBump0 : E3 → ℝ) y‖ ^ 2 =
      ((15 / 16 : ℝ) ^ (k + 1)) ^ 2 * ∫ y : E3, ‖fderiv ℝ (critBump0 : E3 → ℝ) y‖ ^ 2 := by
    rw [har_sq]
  have hnorm_le_sq : ‖critVk k‖ ^ 2 ≤ (critBound * (15 / 16 : ℝ) ^ (k + 1)) ^ 2 := by
    have h1 : (critAmp k ^ 2 * critRadius k ^ 3 * ∫ y : E3, (critBump0 y) ^ 2) +
        (critAmp k ^ 2 * critRadius k * ∫ y : E3, ‖fderiv ℝ (critBump0 : E3 → ℝ) y‖ ^ 2) ≤
        ((15 / 16 : ℝ) ^ (k + 1)) ^ 2 * M := by
      rw [hgrad_le]; dsimp only [M]; rw [mul_add]
      exact add_le_add hval_le le_rfl
    have h2 : M ≤ critBound ^ 2 := by
      change M ≤ (Real.sqrt M + 1) ^ 2
      nlinarith [Real.sq_sqrt hM_nn, Real.sqrt_nonneg M]
    have h3 : ((15 / 16 : ℝ) ^ (k + 1)) ^ 2 * M ≤ (critBound * (15 / 16 : ℝ) ^ (k + 1)) ^ 2 := by
      rw [show (critBound * (15 / 16 : ℝ) ^ (k + 1)) ^ 2 =
        ((15 / 16 : ℝ) ^ (k + 1)) ^ 2 * critBound ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    rw [hnorm_sq, htrans_val, htrans_grad]
    exact le_trans h1 h3
  have hcB_nn : 0 ≤ critBound := by dsimp [critBound]; positivity
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hcB_nn (by positivity)) hnorm_le_sq

private lemma abs_pow6_sub_pow6_le (y₁ y₂ : ℝ) :
    |y₁ ^ 6 - y₂ ^ 6| ≤ 6 * |y₁ - y₂| * (|y₁| ^ (6 - 1 : ℝ) + |y₂| ^ (6 - 1 : ℝ) + 1) := by
  rw [show (6 - 1 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hfac : y₁ ^ 6 - y₂ ^ 6 = (y₁ - y₂) *
      (y₁ ^ 5 + y₁ ^ 4 * y₂ + y₁ ^ 3 * y₂ ^ 2 + y₁ ^ 2 * y₂ ^ 3 + y₁ * y₂ ^ 4 + y₂ ^ 5) := by
    ring
  let m := max |y₁| |y₂|
  have hm5 : m ^ 5 ≤ |y₁| ^ 5 + |y₂| ^ 5 + 1 := by
    rcases le_total |y₁| |y₂| with h | h
    · rw [show m = |y₂| from max_eq_right h]; linarith [pow_nonneg (abs_nonneg y₁) 5]
    · rw [show m = |y₁| from max_eq_left h]; linarith [pow_nonneg (abs_nonneg y₂) 5]
  have hterm : ∀ j k : ℕ, j + k = 5 → |y₁| ^ j * |y₂| ^ k ≤ m ^ 5 := fun j k hjk ↦ by
    have hmul : |y₁| ^ j * |y₂| ^ k ≤ m ^ j * m ^ k :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) j)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) k) (by positivity) (by positivity)
    exact hmul.trans_eq (by rw [← pow_add, hjk])
  have hsum_le : |y₁ ^ 5 + y₁ ^ 4 * y₂ + y₁ ^ 3 * y₂ ^ 2 +
      y₁ ^ 2 * y₂ ^ 3 + y₁ * y₂ ^ 4 + y₂ ^ 5| ≤ 6 * (|y₁| ^ 5 + |y₂| ^ 5 + 1) := by
    have h4 := hterm 4 1 rfl; have h3 := hterm 3 2 rfl
    have h2 := hterm 2 3 rfl; have h1 := hterm 1 4 rfl
    have h5 := hterm 5 0 rfl; have h0 := hterm 0 5 rfl
    simp only [pow_zero, mul_one, one_mul] at h5 h0
    calc |y₁ ^ 5 + y₁ ^ 4 * y₂ + y₁ ^ 3 * y₂ ^ 2 +
            y₁ ^ 2 * y₂ ^ 3 + y₁ * y₂ ^ 4 + y₂ ^ 5|
        ≤ |y₁| ^ 5 + |y₁| ^ 4 * |y₂| + |y₁| ^ 3 * |y₂| ^ 2 +
            |y₁| ^ 2 * |y₂| ^ 3 + |y₁| * |y₂| ^ 4 + |y₂| ^ 5 := by
          simp only [← abs_pow, ← abs_mul]
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
              (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
      _ ≤ 6 * m ^ 5 := by linarith
      _ ≤ 6 * (|y₁| ^ 5 + |y₂| ^ 5 + 1) := by linarith
  rw [hfac, abs_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)).trans_eq (by ring)

private noncomputable def critU :
    TauCeti.Wkp0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ 2 1 :=
  ∑' k : ℕ, critVk k

private lemma critVk_summable : Summable critVk := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω₁ : Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  have : CompleteSpace (TauCeti.Wkp0 volume Ω₁ 2 1) :=
    (TauCeti.wkp0Submodule volume Ω₁ 2 1).isClosed.completeSpace_coe
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
    (15 / 16 : ℝ) < 1)).comp_injective Nat.succ_injective |>.mul_left critBound) critVk_norm_le

private lemma critVk_nonneg (k : ℕ) : 0 ≤ critVk k := by
  rw [wkp0ValueL2_nonneg_iff, ← Lp.coeFn_nonneg]
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (critPhi k)] with x hx
  rw [critVk, wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ,
    TauCeti.Wkp.value_ofTestFunctionₗ, hx, critPhi_apply]
  exact mul_nonneg (critAmp_pos k).le (critBump0.nonneg' _)

private lemma critVk_sum_le_critU (K : ℕ) : (∑ k ∈ Finset.range K, critVk k) ≤ critU := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω₁ : Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  have hclosed : IsClosed {w : TauCeti.Wkp0 volume Ω₁ 2 1 |
      ∑ k ∈ Finset.range K, critVk k ≤ w} := by
    rw [show {w : TauCeti.Wkp0 volume Ω₁ 2 1 | ∑ k ∈ Finset.range K, critVk k ≤ w} =
      (fun w ↦ w - ∑ k ∈ Finset.range K, critVk k) ⁻¹' {w | 0 ≤ w} by
        ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_nonneg]]
    exact (TauCeti.Wkp0.isClosed_nonneg 1).preimage (continuous_id.sub continuous_const)
  exact hclosed.mem_of_tendsto critVk_summable.hasSum.tendsto_sum_nat <|
    Filter.eventually_atTop.mpr ⟨K, fun n hKn ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKn) fun k _ _ ↦ critVk_nonneg k⟩

private lemma crit_ball_in_bump (k : ℕ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ Metric.ball (critCenter k) (critRadius k / 4)) :
    (critRadius k)⁻¹ • (x - critCenter k) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) critBump0.rIn := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (critRadius_pos k)).le,
    ← mul_le_mul_iff_right₀ (critRadius_pos k), ← mul_assoc,
    mul_inv_cancel₀ (critRadius_pos k).ne', one_mul]
  rw [Metric.mem_ball, dist_eq_norm] at hx; dsimp [critBump0]; linarith

private lemma critU_pos : 0 < critU := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω₁ : Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  let μ := volume.restrict (Metric.ball (0 : E3) 1)
  have hv0_le : critVk 0 ≤ critU := by
    simpa only [Finset.range_one, Finset.sum_singleton] using critVk_sum_le_critU 1
  refine lt_of_le_of_ne ((critVk_nonneg 0).trans hv0_le) fun h0 ↦ ?_
  have hv0 : critVk 0 = 0 := le_antisymm (hv0_le.trans_eq h0.symm) (critVk_nonneg 0)
  have h0' : wkp0ValueL2 3 1 Ω₁ (critVk 0) = 0 := by rw [hv0, map_zero]
  have hae0 : (critGfn 0 : E3 → ℝ) =ᵐ[μ] 0 := by
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (critPhi 0),
      h0' ▸ Lp.coeFn_zero ℝ 2 μ] with x hx h0x
    rw [critVk, wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ,
      TauCeti.Wkp.value_ofTestFunctionₗ, hx, critPhi_apply] at h0x
    exact h0x
  have hB_null : μ (Metric.ball (critCenter 0) (critRadius 0 / 4)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0)
    simp only [mem_ofPred_eq, Pi.zero_apply]
    rw [show critGfn 0 x = critAmp 0 by
      dsimp [critGfn]; rw [critBump0.one_of_mem_closedBall (crit_ball_in_bump 0 x hx), mul_one]]
    exact (critAmp_pos 0).ne'
  have hsub := Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall
    (by linarith [critRadius_pos 0] : critRadius 0 / 4 ≤ critRadius 0 / 2)).trans
    (crit_ball_subset 0))
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_self_of_subset_left hsub] at hB_null
  exact Metric.isOpen_ball.measure_ne_zero volume
    (Metric.nonempty_ball.mpr (by linarith [critRadius_pos 0])) hB_null

private lemma critU_not_integrable_pow7 :
    ¬ Integrable (fun x ↦ |wkp0ValueL2 3 1
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ critU x| ^ 7)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  intro hint
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω₁ : Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  let μ := volume.restrict (Metric.ball (0 : E3) 1)
  let B : ℕ → Set E3 := fun k ↦ Metric.ball (critCenter k) (critRadius k / 4)
  have hB_sub : ∀ k, B k ⊆ Metric.ball (0 : E3) 1 := fun k ↦
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall
      (by linarith [critRadius_pos k] : critRadius k / 4 ≤ critRadius k / 2)).trans
      (crit_ball_subset k))
  have hfin3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  let v₁ : ℝ := (volume (Metric.ball (0 : E3) 1)).toReal
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
    (MeasureTheory.measure_ball_lt_top (μ := volume) (x := (0 : E3)) (r := 1)).ne
  let C₀ : ℝ := (1 / 4 : ℝ) ^ 3 * v₁
  have hC₀_pos : 0 < C₀ := by positivity
  let K : ℕ := Nat.ceil ((∫ x, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ + 1) / C₀) + 1
  have hterm_ge : ∀ k : ℕ, C₀ ≤ ∫ x in B k, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ := by
    intro k
    have hle_u : critVk k ≤ critU := (Finset.single_le_sum (fun i _ ↦ critVk_nonneg i)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (critVk_sum_le_critU (k + 1))
    have hae_le := (Lp.coeFn_le _ _).mpr (wkp0ValueL2_le_iff.mp hle_u)
    have hae_tf := TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (critPhi k)
    have hu_ge : ∀ᵐ x ∂μ, x ∈ B k → critAmp k ≤ |wkp0ValueL2 3 1 Ω₁ critU x| := by
      filter_upwards [hae_le, hae_tf] with x hxu hφx hxB
      have hval : wkp0ValueL2 3 1 Ω₁ (critVk k) x = critGfn k x := by
        rw [critVk, wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ,
          TauCeti.Wkp.value_ofTestFunctionₗ, hφx, critPhi_apply]
      have hgfn_val : critGfn k x = critAmp k := by
        dsimp [critGfn]; rw [critBump0.one_of_mem_closedBall (crit_ball_in_bump k x hxB), mul_one]
      have hle_ak : critAmp k ≤ wkp0ValueL2 3 1 Ω₁ critU x := hgfn_val ▸ hval ▸ hxu
      exact hle_ak.trans (le_abs_self _)
    have hvol : μ.real (B k) = (critRadius k / 4) ^ 3 * v₁ := by
      have hrad3 : 0 ≤ (critRadius k / 4) ^ 3 :=
        pow_nonneg (div_nonneg (critRadius_pos k).le (by norm_num)) 3
      rw [Measure.real_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_self_of_subset_left (hB_sub k), Measure.addHaar_ball volume (critCenter k)
        (by linarith [critRadius_pos k]), hfin3, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hrad3]
    have hpow_ge : (10 : ℝ) ^ (k + 1) ≤ critAmp k ^ 7 * critRadius k ^ 3 := by
      refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 15 ^ 7 / 256 ^ 3)
        (k + 1)).trans_eq ?_
      dsimp [critAmp, critRadius]
      rw [div_pow, pow_right_comm (15 : ℝ) 7 (k + 1), pow_right_comm (256 : ℝ) 3 (k + 1),
        one_div, inv_pow, div_eq_mul_inv]
      congr 1
      rw [← inv_pow]
    have hC_le : C₀ ≤ (critAmp k) ^ 7 * μ.real (B k) := by
      rw [hvol, show (critAmp k) ^ 7 * ((critRadius k / 4) ^ 3 * v₁) =
        (critAmp k ^ 7 * critRadius k ^ 3) * C₀ by dsimp [C₀]; ring]
      exact le_mul_of_one_le_left hC₀_pos.le
        ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hpow_ge)
    have hB_lt : μ (B k) < ⊤ := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_self_of_subset_left (hB_sub k)]
      exact MeasureTheory.measure_ball_lt_top (μ := volume) (x := critCenter k)
        (r := critRadius k / 4)
    have hconst_le : ∫ _ in B k, (critAmp k) ^ 7 ∂μ ≤
        ∫ x in B k, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := hB_lt.ne))
        hint.integrableOn ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        ae_restrict_of_ae hu_ge] with x hxB hax
      exact pow_le_pow_left₀ (critAmp_pos k).le (hax hxB) 7
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hconst_le
    exact hC_le.trans hconst_le
  have hsum_le : (K : ℝ) * C₀ ≤ ∫ x, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ := by
    have hbi : ∫ x in ⋃ k ∈ Finset.range K, B k, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ =
        ∑ k ∈ Finset.range K, ∫ x in B k, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ :=
      integral_biUnion_finset (Finset.range K) (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
        (crit_ball_pairwise_disjoint.set_pairwise _) fun _ _ ↦ hint.integrableOn
    have hle_full : ∫ x in ⋃ k ∈ Finset.range K, B k, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ ≤
        ∫ x, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have hK_eq : (K : ℝ) * C₀ = ∑ _ ∈ Finset.range K, C₀ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hK_eq.trans_le ((Finset.sum_le_sum fun k _ ↦ hterm_ge k).trans (hbi ▸ hle_full))
  have hlt : (Nat.ceil ((∫ x, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ + 1) / C₀) : ℝ) < (K : ℝ) := by
    dsimp [K]; norm_cast; omega
  have hmul : ∫ x, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ + 1 ≤
      (Nat.ceil ((∫ x, |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7 ∂μ + 1) / C₀) : ℝ) * C₀ :=
    (div_le_iff₀ hC₀_pos).mp (Nat.le_ceil _)
  have hmul_lt := mul_lt_mul_of_pos_right hlt hC₀_pos
  linarith

/-- Non-integrability at the paper's upper growth bound $\rho = 2^* = \frac{2N}{N - 2m}$
(`NODEA_FB_SSG_25.tex`, lines 158, 176, 488): on $B(0, 1) \subset \mathbb{R}^3$
($N = 3, m = 1, 2^* = 6$), $f(x, y) = y^6$ satisfies the polynomial Lipschitz condition
$|f(x, y_1) - f(x, y_2)| \le c |y_1 - y_2| (|y_1|^5 + |y_2|^5 + 1)$ with $\rho = 6 \le 2^*$, yet
there exists $0 < u \in H_0^1(B(0, 1))$ such that neither $|u|^7$ nor the primitive
$F(x, u(x)) = \frac{1}{7} u(x)^7$ is integrable on $B(0, 1)$, refuting $E \in C^1(H_0^1(B(0, 1)))$
under $\rho \le 2^*$. -/
theorem exists_critical_exponent_primitive_not_integrable :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ y ↦ y ^ 6
    let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x y ↦ ∫ θ in (0 : ℝ)..y, f x θ
    ∃ (c : ℝ) (u : TauCeti.Wkp0 volume Ω 2 1),
      0 < c ∧ 0 < u ∧ (6 : ℝ) ≤ (2 * 3 : ℝ) / ((3 : ℝ) - 2 * 1) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (y₁ y₂ : ℝ),
        |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (6 - 1 : ℝ) + |y₂| ^ (6 - 1 : ℝ) + 1)) ∧
      ¬ Integrable (fun x ↦ |wkp0ValueL2 3 1 Ω u x| ^ 7)
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ¬ Integrable (fun x ↦ F x (wkp0ValueL2 3 1 Ω u x))
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Ω₁ : Opens E3 := ⟨Metric.ball (0 : E3) 1, Metric.isOpen_ball⟩
  let μ := volume.restrict (Metric.ball (0 : E3) 1)
  refine ⟨6, critU, by norm_num, critU_pos, by norm_num, fun _ ↦ abs_pow6_sub_pow6_le,
    critU_not_integrable_pow7, fun hintF ↦ ?_⟩
  have hu_nn_ae : (0 : E3 → ℝ) ≤ᵐ[μ] wkp0ValueL2 3 1 Ω₁ critU :=
    (Lp.coeFn_nonneg (wkp0ValueL2 3 1 Ω₁ critU)).mpr (wkp0ValueL2_nonneg_iff.mp critU_pos.le)
  have hpow_eq : (fun x ↦ |wkp0ValueL2 3 1 Ω₁ critU x| ^ 7) =ᵐ[μ]
      fun x ↦ 7 * (∫ θ in (0 : ℝ)..wkp0ValueL2 3 1 Ω₁ critU x, θ ^ 6) := by
    filter_upwards [hu_nn_ae] with x hx
    rw [integral_pow, abs_of_nonneg hx]; norm_num; ring
  exact critU_not_integrable_pow7 ((hintF.const_mul 7).congr hpow_eq.symm)

/-- Failure of Stampacchia positive-part clamping in higher order $m = 2$ with $N = 5 > 4 = 2m$
(`NODEA_FB_SSG_25.tex`, lines 78, 549–560): on $B(0, 1) \subset \mathbb{R}^5$, there exists a
smooth compactly supported function $u \in H_0^2(B(0, 1))$ such that no
$w \in H_0^2(B(0, 1))$ satisfies $w(x) = \max(u(x), 0)$ almost everywhere on $B(0, 1)$. -/
theorem exists_wkp0_posPart_not_mem_secondOrder :
    let Ω : Opens (EuclideanSpace ℝ (Fin 5)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1, Metric.isOpen_ball⟩
    ∃ u : TauCeti.Wkp0 volume Ω 2 2,
      ¬ ∃ w : TauCeti.Wkp0 volume Ω 2 2,
        ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1),
          wkp0ValueL2 5 2 Ω w x = max (wkp0ValueL2 5 2 Ω u x) 0 := by
  dsimp only
  let E5 := EuclideanSpace ℝ (Fin 5)
  let Ω₅ : Opens E5 := ⟨Metric.ball (0 : E5) 1, Metric.isOpen_ball⟩
  let μ := volume.restrict (Metric.ball (0 : E5) 1)
  let e₀ : E5 := EuclideanSpace.single (0 : Fin 5) (1 : ℝ)
  let χ : ContDiffBump (0 : E5) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let uFn : E5 → ℝ := fun x ↦ x 0 * χ x
  have hu_supp : Function.support uFn ⊆ Metric.closedBall (0 : E5) (3 / 4) := fun x hx ↦ by
    have hmem : x ∈ tsupport (χ : E5 → ℝ) := subset_tsupport _ fun h0 ↦ hx (by simp [uFn, h0])
    rw [χ.tsupport_eq] at hmem; exact hmem
  let φu : 𝓓(Ω₅, ℝ) :=
    { toFun := uFn
      contDiff' := (EuclideanSpace.proj (0 : Fin 5)).contDiff.mul χ.contDiff
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (ProperSpace.isCompact_closedBall (0 : E5) (3 / 4)) hu_supp
      tsupport_subset' := (closure_minimal hu_supp Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1)) }
  let u : TauCeti.Wkp0 volume Ω₅ 2 2 := TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 2 φu
  refine ⟨u, ?_⟩
  rintro ⟨w, hw⟩
  have hw_ae : (TauCeti.Wkp.value 2 (w : TauCeti.Wkp volume Ω₅ 2 2) : E5 → ℝ) =ᵐ[μ]
      fun x ↦ max (uFn x) 0 := by
    filter_upwards [hw, TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φu] with x hwx hφx
    rw [← wkp0ValueL2_apply 5 2 Ω₅ w, hwx, wkp0ValueL2_apply,
      TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ, hφx]; rfl
  let w₁ : TauCeti.Wkp volume Ω₅ 2 1 := TauCeti.Wkp.lowerOrder 1 (w : TauCeti.Wkp volume Ω₅ 2 2)
  let g : E5 → ℝ := fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 0 w₁ x, e₀⟫_ℝ
  let D : E5 → ℝ :=
    fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 (w : TauCeti.Wkp volume Ω₅ 2 2) x e₀, e₀⟫_ℝ
  have hwd_val : TauCeti.HasWeakLineDerivOn volume Ω₅ (fun x ↦ max (uFn x) 0) g e₀ := by
    have hfd := (TauCeti.Wkp.hasWeakFDerivOn_value w₁).hasWeakLineDerivOn e₀
    have hfd' : TauCeti.HasWeakLineDerivOn volume Ω₅
        (TauCeti.Wkp.value 2 (w : TauCeti.Wkp volume Ω₅ 2 2)) g e₀ := by
      have hvw : (TauCeti.Wkp.value 2 (w : TauCeti.Wkp volume Ω₅ 2 2) : E5 → ℝ) =
          TauCeti.Wkp.value 1 w₁ :=
        congrArg (fun f : Lp ℝ 2 μ ↦ (f : E5 → ℝ))
          (TauCeti.Wkp.value_succ 1 (w : TauCeti.Wkp volume Ω₅ 2 2))
      convert hfd using 1
      · ext x; simp only [g, innerSL_apply_apply, real_inner_comm]
    exact hfd'.congr_ae hw_ae
  have hwd_g : TauCeti.HasWeakLineDerivOn volume Ω₅ g D e₀ := by
    have hfd := (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0
      (w : TauCeti.Wkp volume Ω₅ 2 2)).hasWeakLineDerivOn e₀
    have hfd' := hfd.clm_comp (innerSL ℝ e₀)
    have h1 : (fun x : E5 ↦ (innerSL ℝ e₀) (TauCeti.Wkp.iteratedGradient 0 w₁ x)) = g := by
      ext x; simp only [g, innerSL_apply_apply, real_inner_comm]
    have h2 : (fun x : E5 ↦ (innerSL ℝ e₀)
        (TauCeti.Wkp.iteratedGradient 1 (w : TauCeti.Wkp volume Ω₅ 2 2) x e₀)) = D := by
      ext x; simp only [D, innerSL_apply_apply, real_inner_comm]
    rw [← h1, ← h2]; exact hfd'
  have hcoord_cont : Continuous (fun x : E5 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 5)).continuous
  let Vpos : Opens E5 := ⟨{x : E5 | ‖x‖ < 1 / 2 ∧ 0 < x 0},
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hcoord_cont)⟩
  let Vneg : Opens E5 := ⟨{x : E5 | ‖x‖ < 1 / 2 ∧ x 0 < 0},
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hcoord_cont continuous_const)⟩
  have hVpos_le : Vpos ≤ Ω₅ := fun x hx ↦ by
    change x ∈ Metric.ball (0 : E5) 1
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ < 1 / 2 ∧ 0 < x 0 := hx
    exact hx'.1.trans (by norm_num)
  have hVneg_le : Vneg ≤ Ω₅ := fun x hx ↦ by
    change x ∈ Metric.ball (0 : E5) 1
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ < 1 / 2 ∧ x 0 < 0 := hx
    exact hx'.1.trans (by norm_num)
  have hχ_one_on : ∀ {x : E5}, ‖x‖ < 1 / 2 → χ x = 1 := fun hx ↦
    χ.one_of_mem_closedBall (by simpa [χ, Metric.mem_closedBall, dist_zero_right] using hx.le)
  have hg_pos : g =ᵐ[volume.restrict (Vpos : Set E5)] fun _ ↦ (1 : ℝ) := by
    have hproj_wd : TauCeti.HasWeakLineDerivOn volume Vpos (fun x : E5 ↦ x 0)
        (fun _ ↦ (1 : ℝ)) e₀ := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hcoord_cont.continuousOn.locallyIntegrableOn Vpos.isOpen.measurableSet)
        (continuousOn_const.locallyIntegrableOn Vpos.isOpen.measurableSet) fun x _ ↦ ?_
      have hfd := (EuclideanSpace.proj (0 : Fin 5) (𝕜 := ℝ)).hasFDerivAt (x := x)
      simpa [e₀] using hfd.hasLineDerivAt e₀
    have heq : EqOn (fun x : E5 ↦ max (uFn x) 0) (fun x : E5 ↦ x 0) Vpos := fun x hx ↦ by
      dsimp [uFn]; rw [hχ_one_on hx.1, mul_one, max_eq_left hx.2.le]
    exact (hwd_val.mono hVpos_le).ae_eq (hproj_wd.congr_ae
      ((ae_restrict_mem Vpos.isOpen.measurableSet).mono fun _ hx ↦ (heq hx).symm))
  have hg_neg : g =ᵐ[volume.restrict (Vneg : Set E5)] fun _ ↦ (0 : ℝ) := by
    have heq : EqOn (fun x : E5 ↦ max (uFn x) 0) (fun _ ↦ (0 : ℝ)) Vneg := fun x hx ↦ by
      dsimp [uFn]; rw [hχ_one_on hx.1, mul_one, max_eq_right hx.2.le]
    exact (hwd_val.mono hVneg_le).ae_eq (TauCeti.hasWeakLineDerivOn_zero.congr_ae
      ((ae_restrict_mem Vneg.isOpen.measurableSet).mono fun _ hx ↦ (heq hx).symm))
  let B₀ : Set E5 := Metric.closedBall (0 : E5) (3 / 8)
  have hB₀_sub : B₀ ⊆ (Ω₅ : Set E5) := Metric.closedBall_subset_ball (by norm_num : (3 / 8 : ℝ) < 1)
  have hD_int : IntegrableOn D B₀ volume :=
    (hwd_g.locallyIntegrableOn_deriv.mono_set hB₀_sub).integrableOn_isCompact
      (ProperSpace.isCompact_closedBall (0 : E5) (3 / 8))
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let rSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_pos : ∀ n, 0 < rSeq n := fun n ↦ by dsimp [rSeq]; positivity
  let S : ℕ → Set E5 := fun n ↦
    {x : E5 | |x 0| ≤ 1 / (4 * rSeq n) ∧ ∀ j : Fin 4, |x j.succ| ≤ 1 / 16}
  have hS_closed : ∀ n, IsClosed (S n) := fun n ↦ by
    rw [show S n = {x : E5 | |x 0| ≤ 1 / (4 * rSeq n)} ∩
        ⋂ j : Fin 4, {x : E5 | |x j.succ| ≤ 1 / 16} by ext x; simp [S]]
    exact (isClosed_le hcoord_cont.abs continuous_const).inter
      (isClosed_iInter fun j ↦
        isClosed_le (EuclideanSpace.proj j.succ (𝕜 := ℝ)).continuous.abs continuous_const)
  have hS_sub_B₀ : ∀ n, S n ⊆ B₀ := fun n x hx ↦ by
    have hr1 : (1 : ℝ) ≤ rSeq n := by dsimp [rSeq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx0 : |x 0| ≤ 1 / 4 :=
      hx.1.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hsq0 : x 0 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
    have hsqj : ∀ j : Fin 4, x j.succ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := fun j ↦ by
      rw [← sq_abs]; nlinarith [hx.2 j, abs_nonneg (x j.succ)]
    have hnorm_sq : ‖x‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsum : ∑ j : Fin 4, x j.succ ^ 2 ≤ ∑ _ : Fin 4, (1 / 16 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hsqj j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      change x 0 ^ 2 + ∑ j : Fin 4, x j.succ ^ 2 ≤ (3 / 8 : ℝ) ^ 2
      linarith
    change x ∈ Metric.closedBall (0 : E5) (3 / 8)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp hnorm_sq
  have hzero0 : (volume : Measure E5) {x : E5 | x 0 = 0} = 0 := by
    let H : Submodule ℝ E5 :=
      LinearMap.ker (EuclideanSpace.proj (0 : Fin 5) (𝕜 := ℝ)).toLinearMap
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have he0_mem : e₀ ∈ H := htop ▸ Submodule.mem_top
      have h1 : (e₀ 0 : ℝ) = 0 := he0_mem
      have h2 : (e₀ 0 : ℝ) = 1 := by simp [e₀]
      linarith
    exact Measure.addHaar_submodule volume H hH_ne
  have hD_tend : Filter.Tendsto (fun n : ℕ ↦ ∫ x in S n, ‖D x‖) Filter.atTop (𝓝 0) := by
    let F : ℕ → E5 → ℝ := fun n x ↦ (S n).indicator (fun z ↦ ‖D z‖) x
    have hint_F : ∀ n : ℕ, ∫ x in S n, ‖D x‖ = ∫ x in B₀, F n x := fun n ↦ by
      rw [← integral_indicator (hS_closed n).measurableSet,
        ← integral_indicator Metric.isClosed_closedBall.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx_in : x ∈ S n
      · rw [Set.indicator_of_mem (hS_sub_B₀ n hx_in)]
      · rw [Set.indicator_of_notMem hx_in]
        by_cases hxB : x ∈ B₀
        · rw [Set.indicator_of_mem hxB]; exact (Set.indicator_of_notMem hx_in _).symm
        · exact (Set.indicator_of_notMem hxB _).symm
    simp_rw [hint_F]
    have hae_ne : ∀ᵐ x ∂(volume.restrict B₀), x 0 ≠ 0 := by
      rw [ae_iff]
      have hsub : {a : E5 | ¬a 0 ≠ 0} ⊆ {x : E5 | x 0 = 0} := fun _ hx ↦ not_ne_iff.mp hx
      have hnull : (volume.restrict B₀) {x : E5 | x 0 = 0} = 0 := by
        rw [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]
        exact measure_mono_null Set.inter_subset_left hzero0
      exact measure_mono_null hsub hnull
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ ∫ x in B₀, F n x) Filter.atTop
        (𝓝 (∫ _ in B₀, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖D x‖) (fun n ↦ ?_)
        hD_int.norm (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_) ?_
      · exact hD_int.aestronglyMeasurable.norm.indicator (hS_closed n).measurableSet
      · change ‖(S n).indicator (fun z ↦ ‖D z‖) x‖ ≤ ‖D x‖
        exact (norm_indicator_le_norm_self (fun z ↦ ‖D z‖) x).trans_eq
          (Real.norm_of_nonneg (norm_nonneg _))
      · filter_upwards [hae_ne] with x hx0
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt
          (mul_pos (by norm_num : (0 : ℝ) < 4) (abs_pos.mpr hx0))
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hlt : 1 / (4 * rSeq n) < |x 0| := by
          have h4eq : 1 / (4 * rSeq n) = (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) := by
            dsimp [rSeq]; field_simp
          rw [h4eq]; linarith
        have hnm : x ∉ S n := fun hmem ↦ not_le_of_gt hlt hmem.1
        exact (Set.indicator_of_notMem hnm (fun z ↦ ‖D z‖)).symm
    simpa only [integral_zero] using htend0
  let g4 : (Fin 4 → ℝ) → ℝ := fun w ↦ ∏ j : Fin 4, ψ (4 * w j)
  let C_other : ℝ := ∫ w : Fin 4 → ℝ, g4 w
  have hg4_cont : Continuous g4 := by
    have h0 : ∀ j : Fin 4, Continuous (fun w : Fin 4 → ℝ ↦ ψ (4 * w j)) := fun j ↦
      ψ.continuous.comp (continuous_const.mul (continuous_apply j))
    rw [show g4 = fun w ↦ ψ (4 * w 0) * ψ (4 * w 1) * ψ (4 * w 2) * ψ (4 * w 3) by
      ext w; simp [g4, Fin.prod_univ_four]]
    exact (((h0 0).mul (h0 1)).mul (h0 2)).mul (h0 3)
  have hg4_nn : ∀ w, 0 ≤ g4 w := fun w ↦ Finset.prod_nonneg fun j _ ↦ ψ.nonneg' _
  have hg4_le_one : ∀ w, g4 w ≤ 1 := fun w ↦ Finset.prod_le_one₀ (fun j _ ↦ ψ.nonneg' _)
    (fun j _ ↦ ψ.le_one)
  have hg4_supp : Function.support g4 ⊆ Metric.closedBall (0 : Fin 4 → ℝ) (1 / 16) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    intro j
    have hne : ψ (4 * w j) ≠ 0 := fun h0 ↦ hw (by
      dsimp [g4]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hmem : 4 * w j ∈ tsupport (ψ : ℝ → ℝ) := subset_tsupport _ hne
    rw [ψ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hmem
    dsimp [ψ] at hmem; rw [Real.norm_eq_abs]; linarith
  have hg4_int : Integrable g4 volume :=
    hg4_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (ProperSpace.isCompact_closedBall (0 : Fin 4 → ℝ) (1 / 16)) hg4_supp)
  have hC_other_pos : 0 < C_other := by
    let U4 : Set (Fin 4 → ℝ) := Metric.ball (0 : Fin 4 → ℝ) (1 / 32)
    have hU4_pos : 0 < volume.real U4 := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by norm_num)))
      (MeasureTheory.measure_ball_lt_top (μ := volume) (x := (0 : Fin 4 → ℝ)) (r := 1 / 32)).ne
    have hg4_eq_one : ∀ w ∈ U4, g4 w = 1 := fun w hw ↦ by
      refine Finset.prod_eq_one fun j _ ↦ ψ.one_of_mem_closedBall ?_
      have hj : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
      have hlt : ‖w‖ < 1 / 32 := by simpa [U4, Metric.mem_ball, dist_zero_right] using hw
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [Real.norm_eq_abs] at hj
      dsimp [ψ]; linarith
    have hint_U4 : volume.real U4 = ∫ w in U4, g4 w := by
      rw [show volume.real U4 = ∫ _ in U4, (1 : ℝ) by
        rw [setIntegral_const, smul_eq_mul, mul_one]]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw ↦ (hg4_eq_one w hw).symm
    have hle_full : ∫ w in U4, g4 w ≤ C_other :=
      setIntegral_le_integral hg4_int (Filter.Eventually.of_forall hg4_nn)
    linarith
  have hbound : ∀ n : ℕ, C_other ≤ ∫ x in S n, ‖D x‖ := by
    intro n
    let φFun : E5 → ℝ := fun x ↦ ψ (rSeq n * x 0) * g4 (fun j : Fin 4 ↦ x j.succ)
    have hφ_supp : Function.support φFun ⊆ S n := fun x hx ↦ by
      have hne0 : ψ (rSeq n * x 0) ≠ 0 := fun h0 ↦ hx (by simp [φFun, h0])
      have hmem0 : rSeq n * x 0 ∈ tsupport (ψ : ℝ → ℝ) := subset_tsupport _ hne0
      rw [ψ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
        abs_of_pos (hr_pos n)] at hmem0
      have hneg4 : g4 (fun j : Fin 4 ↦ x j.succ) ≠ 0 := fun h0 ↦ hx (by simp [φFun, h0])
      have hmem4 := hg4_supp hneg4
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)] at hmem4
      refine ⟨?_, fun j ↦ by simpa [Real.norm_eq_abs] using hmem4 j⟩
      rw [← mul_le_mul_iff_left₀ (hr_pos n)]
      dsimp [ψ] at hmem0
      linarith [show rSeq n * (1 / (4 * rSeq n)) = 1 / 4 by field_simp [(hr_pos n).ne']]
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φFun := by
      have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E5 ↦ ψ (rSeq n * x 0)) :=
        ψ.contDiff.comp (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 5) (𝕜 := ℝ)).contDiff)
      have hrest : ContDiff ℝ (⊤ : ℕ∞) (fun x : E5 ↦ g4 (fun j : Fin 4 ↦ x j.succ)) :=
        contDiff_prod fun j _ ↦
          ψ.contDiff.comp (contDiff_const.mul (EuclideanSpace.proj j.succ (𝕜 := ℝ)).contDiff)
      exact h0.mul hrest
    let φ : 𝓓(Ω₅, ℝ) :=
      { toFun := φFun
        contDiff' := hφ_cd
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (IsCompact.of_isClosed_subset (ProperSpace.isCompact_closedBall (0 : E5) (3 / 8))
            (hS_closed n) (hS_sub_B₀ n)) hφ_supp
        tsupport_subset' :=
          (closure_minimal hφ_supp (hS_closed n)).trans ((hS_sub_B₀ n).trans hB₀_sub) }
    have hibp := hwd_g.integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [smul_eq_mul] at hibp
    have hline_deriv_eq : ∀ x : E5, lineDeriv ℝ (φ : E5 → ℝ) x e₀ =
        rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * x 0) * g4 (fun j : Fin 4 ↦ x j.succ) := fun x ↦ by
      have hψd := ((ψ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
        (x := rSeq n * x 0)
      have hlin : HasDerivAt (fun t : ℝ ↦ rSeq n * (x 0 + t)) (rSeq n) 0 := by
        simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (rSeq n)
      have hψd' : HasDerivAt (ψ : ℝ → ℝ) (deriv (ψ : ℝ → ℝ) (rSeq n * x 0))
          (rSeq n * (x 0 + 0)) := by
        simpa [add_zero] using hψd.hasDerivAt
      have hcomp := (hψd'.comp (0 : ℝ) hlin).mul_const (g4 (fun j : Fin 4 ↦ x j.succ))
      have hcurve : (fun t : ℝ ↦ (φ : E5 → ℝ) (x + t • e₀)) =
          fun t : ℝ ↦ ψ (rSeq n * (x 0 + t)) * g4 (fun j : Fin 4 ↦ x j.succ) := by
        ext t
        have hc0 : (x + t • e₀) 0 = x 0 + t := by
          dsimp only [E5, e₀]; simp
        have hcj : ∀ j : Fin 4, (x + t • e₀) j.succ = x j.succ := fun j ↦ by
          dsimp only [E5, e₀]; simp [Fin.succ_ne_zero]
        change φFun (x + t • e₀) = _
        simp only [φFun, hc0, hcj]
      have hld : HasLineDerivAt ℝ (φ : E5 → ℝ)
          (rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * x 0) * g4 (fun j : Fin 4 ↦ x j.succ)) x
          e₀ := by
        change HasDerivAt (fun t : ℝ ↦ (φ : E5 → ℝ) (x + t • e₀)) _ 0
        rw [hcurve]
        exact hcomp.congr_deriv (by ring)
      exact hld.lineDeriv
    have hlhs : ∫ x : E5, lineDeriv ℝ (φ : E5 → ℝ) x e₀ * g x = -C_other := by
      have hnot_zero0 : (volume : Measure E5) {a : E5 | ¬a 0 ≠ 0} = 0 := by
        simpa [ne_eq, not_not] using hzero0
      have hg_ae_eq : (fun x : E5 ↦ lineDeriv ℝ (φ : E5 → ℝ) x e₀ * g x) =ᵐ[volume]
          fun x : E5 ↦
            (if 0 < x 0 then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * x 0) else 0) *
              g4 (fun j : Fin 4 ↦ x j.succ) := by
        filter_upwards [(ae_restrict_iff' Vpos.isOpen.measurableSet).mp hg_pos,
          (ae_restrict_iff' Vneg.isOpen.measurableSet).mp hg_neg,
          ae_iff.mpr hnot_zero0] with x hxpos hxneg hx0
        by_cases hxS : x ∈ S n
        · have hx_half : ‖x‖ < 1 / 2 := by
            simpa [Metric.mem_ball, dist_zero_right] using
              ((hS_sub_B₀ n).trans
                (Metric.closedBall_subset_ball (by norm_num : (3 / 8 : ℝ) < 1 / 2))) hxS
          rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
          · rw [ite_eq_right (not_lt.mpr hlt.le), hxneg ⟨hx_half, hlt⟩, mul_zero, zero_mul]
          · exact absurd heq hx0
          · rw [ite_eq_left hgt, hxpos ⟨hx_half, hgt⟩, mul_one, hline_deriv_eq x]
        · have hnot_and : 1 / (4 * rSeq n) < |x 0| ∨ ∃ j : Fin 4, 1 / 16 < |x j.succ| := by
            by_contra hcon; push Not at hcon; exact hxS hcon
          rcases hnot_and with h0_out | ⟨j, hj_out⟩
          · have hnot_supp : rSeq n * x 0 ∉ tsupport (ψ : ℝ → ℝ) := fun hmem ↦ by
              rw [ψ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
                abs_of_pos (hr_pos n)] at hmem
              rw [← mul_lt_mul_iff_left₀ (hr_pos n)] at h0_out
              dsimp [ψ] at hmem
              linarith [show rSeq n * (1 / (4 * rSeq n)) = 1 / 4 by field_simp [(hr_pos n).ne']]
            have hd0 : deriv (ψ : ℝ → ℝ) (rSeq n * x 0) = 0 := by
              simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot_supp).deriv_eq
            rw [hline_deriv_eq x, hd0, mul_zero, zero_mul, zero_mul]
            split_ifs <;> ring
          · have hj_supp : 4 * x j.succ ∉ tsupport (ψ : ℝ → ℝ) := fun hmem ↦ by
              rw [ψ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hmem
              dsimp [ψ] at hmem; linarith
            have hψj0 : ψ (4 * x j.succ) = 0 :=
              (notMem_tsupport_iff_eventuallyEq.mp hj_supp).eq_of_nhds
            have hg40 : g4 (fun k : Fin 4 ↦ x k.succ) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) hψj0
            rw [hline_deriv_eq x, hg40, mul_zero, zero_mul, mul_zero]
      rw [integral_congr_ae hg_ae_eq]
      let e5 : E5 ≃ᵐ ℝ × (Fin 4 → ℝ) :=
        (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)).symm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0)
      have he5_mp : MeasurePreserving e5 volume volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5))
      have hch : ∫ x : E5,
            (if 0 < x 0 then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * x 0) else 0) *
              g4 (fun j : Fin 4 ↦ x j.succ) =
          ∫ p : ℝ × (Fin 4 → ℝ),
            (if 0 < p.1 then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * p.1) else 0) * g4 p.2 := by
        rw [← he5_mp.integral_comp']
        rfl
      have hprod : ∫ p : ℝ × (Fin 4 → ℝ),
            (if 0 < p.1 then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * p.1) else 0) * g4 p.2 =
          (∫ t : ℝ, if 0 < t then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t) else 0) * C_other := by
        dsimp only [C_other]
        change ∫ p : ℝ × (Fin 4 → ℝ),
            (if 0 < p.1 then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * p.1) else 0) * g4 p.2
            ∂(volume.prod volume) = _
        exact MeasureTheory.integral_prod_mul
          (fun t : ℝ ↦ if 0 < t then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t) else 0) g4
      have h1d : ∫ t : ℝ, (if 0 < t then rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t) else 0) = -1 := by
        have hcont : Continuous (fun t : ℝ ↦ rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t)) :=
          continuous_const.mul (((ψ.contDiff (n := 1)).continuous_deriv le_rfl).comp
            (continuous_const.mul continuous_id))
        have hsupp_t : ∀ t : ℝ, 1 / (4 * rSeq n) + 1 ≤ t →
            rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t) = 0 := fun t ht ↦ by
          have ht_nn : 0 ≤ t := le_trans (by positivity) ht
          have hnot_supp : rSeq n * t ∉ tsupport (ψ : ℝ → ℝ) := fun hmem ↦ by
            rw [ψ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero,
              abs_of_nonneg (mul_nonneg (hr_pos n).le ht_nn)] at hmem
            have hr4 : rSeq n * (1 / (4 * rSeq n)) = 1 / 4 := by field_simp [(hr_pos n).ne']
            dsimp [ψ] at hmem; nlinarith [hr_pos n]
          rw [show deriv (ψ : ℝ → ℝ) (rSeq n * t) = 0 from by
            simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot_supp).deriv_eq, mul_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
            fun t ht ↦ ite_eq_right (by simpa using ht),
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ite_eq_left (Set.mem_Ioi.mp ht)]
        have hlt_b : (0 : ℝ) ≤ 1 / (4 * rSeq n) + 1 := by positivity
        have hIoi : Ioc (0 : ℝ) (1 / (4 * rSeq n) + 1) ∪ Ioi (1 / (4 * rSeq n) + 1) = Ioi 0 := by
          rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left hlt_b]
        have hsub_t : ∫ t in Ioi (0 : ℝ), rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t) =
            ∫ t in (0 : ℝ)..(1 / (4 * rSeq n) + 1),
              rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t) := by
          have hzero_tail :
              ∫ t in Ioi (1 / (4 * rSeq n) + 1), rSeq n * deriv (ψ : ℝ → ℝ) (rSeq n * t) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hsupp_t t (Set.mem_Ioi.mp ht).le
          rw [intervalIntegral.integral_of_le hlt_b, ← hIoi,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_zero.congr_fun (fun t ht ↦ (hsupp_t t ht.le).symm) measurableSet_Ioi),
            hzero_tail, add_zero]
        rw [hsub_t, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
          have hψd := ((ψ.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
            (x := rSeq n * t)
          simpa [mul_comm] using hψd.hasDerivAt.comp t
            (by simpa using (hasDerivAt_id t).const_mul (rSeq n))) (hcont.intervalIntegrable _ _)]
        have hψ_at_0 : ψ (rSeq n * 0) = 1 := by
          rw [mul_zero]
          exact ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [ψ]; norm_num))
        have hψ_at_hi : ψ (rSeq n * (1 / (4 * rSeq n) + 1)) = 0 := by
          apply ψ.zero_of_le_dist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hr_pos n).le (by positivity))]
          dsimp [ψ]
          have hr4 : rSeq n * (1 / (4 * rSeq n)) = 1 / 4 := by field_simp [(hr_pos n).ne']
          nlinarith [hr_pos n]
        dsimp only [Function.comp_def]
        rw [hψ_at_hi, hψ_at_0]; ring
      rw [hch, hprod, h1d]; ring
    have hrhs_le : |∫ x : E5, φ x * D x| ≤ ∫ x in S n, ‖D x‖ := by
      have hφ_int : Integrable (fun x : E5 ↦ φ x * D x) volume := by
        simpa [smul_eq_mul] using TestFunction.integrable_smul φ hwd_g.locallyIntegrableOn_deriv
      rw [show ∫ x : E5, φ x * D x = ∫ x in S n, φ x * D x from by
        rw [← integral_indicator (hS_closed n).measurableSet]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ S n
        · rw [Set.indicator_of_mem hx]
        · have hφ0 : φ x = 0 := by
            by_contra hne
            exact hx (hφ_supp hne)
          rw [Set.indicator_of_notMem hx]
          dsimp only
          rw [hφ0, zero_mul]]
      refine (norm_integral_le_integral_norm _).trans <|
        setIntegral_mono_on hφ_int.integrableOn.norm (hD_int.mono_set (hS_sub_B₀ n)).norm
          (hS_closed n).measurableSet fun x _ ↦ ?_
      have hφ_nn : 0 ≤ φ x := mul_nonneg (ψ.nonneg' _) (hg4_nn _)
      have hφ_le1 : φ x ≤ 1 :=
        (mul_le_mul ψ.le_one (hg4_le_one _) (hg4_nn _) zero_le_one).trans_eq (mul_one _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nn]
      exact (mul_le_mul_of_nonneg_right hφ_le1 (abs_nonneg _)).trans (by simp [Real.norm_eq_abs])
    have heq_abs : C_other = |∫ x : E5, φ x * D x| := by
      have h1 : ∫ x : E5, φ x * D x = C_other := by linarith [hibp, hlhs]
      rw [h1, abs_of_pos hC_other_pos]
    exact hrhs_le.trans_eq' heq_abs.symm
  obtain ⟨n, hn⟩ := (hD_tend.eventually (eventually_lt_nhds hC_other_pos)).exists
  linarith [hbound n]

end Papers.arxiv_2507_20257

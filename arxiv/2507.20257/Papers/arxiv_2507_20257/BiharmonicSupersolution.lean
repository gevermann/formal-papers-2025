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

public import Papers.arxiv_2507_20257.AutonomousExistence

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Biharmonic ($m = 2, N = 5 > 4$) Poincaré Inequality and Quartic Radial Barrier

Higher-order Sobolev analysis on $B(0, 1) \subset \mathbb{R}^5$ ($m = 2 > 1$, $N = 5 > 2m = 4$)
under standard Lean axioms:

1. Biharmonic Poincaré inequality (`biharmonicEllipticForm_poincare`), positive unshifted
   principal eigenvalue (`biharmonicPrincipalEigenvalue_ge_quarter`), eigenvalue shift identity
   (`firstEigenvalue_biharmonic_eq`), and shifted coercivity
   (`coercive_biharmonicEllipticForm_shift`).
2. Explicit positive bounded weak barrier `biharmonicBarrier ∈ H_0^2(B(0, 1))` representing
   $(1 - \|x\|^2)^2$ via smooth radial cutoffs (`biharmonicBarrier_le_one_ae`,
   `biharmonicBarrier_nonneg`, `biharmonicBarrier_pos`), its weak pairing identity
   (`biharmonicBarrier_pairing`), and strict Rayleigh inequality
   (`biharmonicBarrier_rayleigh_strict`).

## Main declarations

- `Papers.arxiv_2507_20257.biharmonicEllipticForm_poincare`
- `Papers.arxiv_2507_20257.biharmonicPrincipalEigenvalue`,
  `Papers.arxiv_2507_20257.biharmonicPrincipalEigenvalue_ge_quarter`,
  `Papers.arxiv_2507_20257.firstEigenvalue_biharmonic_eq`,
  `Papers.arxiv_2507_20257.coercive_biharmonicEllipticForm_shift`
- `Papers.arxiv_2507_20257.unitBall5`, `Papers.arxiv_2507_20257.biharmonicBarrierFun`,
  `Papers.arxiv_2507_20257.biharmonicBarrier`
- `Papers.arxiv_2507_20257.biharmonicBarrier_le_one_ae`,
  `Papers.arxiv_2507_20257.biharmonicBarrier_nonneg`,
  `Papers.arxiv_2507_20257.biharmonicBarrier_pos`
- `Papers.arxiv_2507_20257.biharmonicBarrier_pairing`,
  `Papers.arxiv_2507_20257.biharmonicBarrier_rayleigh_strict`

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 1 (lines 77–184) and Section 3, Theorem 3.2 (lines 529–539): biharmonic
  ($m = 2, N = 5 > 4$) Poincaré coercivity and radial quartic barrier $(1 - \|x\|^2)^2$.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### 1. Biharmonic Poincaré inequality and principal eigenvalue shift -/

section BiharmonicPoincare

/-- On any open subset $\Omega \subseteq B(0, 1) \subset \mathbb{R}^{n+1}$, the biharmonic form
`biharmonicEllipticForm` controls the $L^2(\Omega)$ norm:
$\frac{1}{4} \|u\|_{L^2(\Omega)}^2 \le p_A(u, u)$. -/
theorem biharmonicEllipticForm_poincare {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u : TauCeti.Wkp0 volume Ω 2 2) :
    (1 / 4 : ℝ) * ‖wkp0ValueL2 (n + 1) 2 Ω u‖ ^ 2 ≤
      biharmonicEllipticForm (n + 1) Ω u u := by
  let u₂ : TauCeti.Wkp volume Ω 2 2 := u.1
  let u₁ : TauCeti.Wkp volume Ω 2 1 := TauCeti.Wkp.lowerOrder 1 u₂
  have hu₁_mem : u₁ ∈ TauCeti.w1p0Submodule volume Ω 2 := by
    rw [← TauCeti.wkp0Submodule_one]
    exact TauCeti.Wkp.lowerOrder_mem_wkp0Submodule 1 u.2
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ hu₁_mem
  have hval : TauCeti.W1p.value u₁ = wkp0ValueL2 (n + 1) 2 Ω u := by
    rw [wkp0ValueL2_apply, TauCeti.Wkp.value_succ 1 u₂, TauCeti.Wkp.value_one]
  have hgrad : TauCeti.W1p.gradient u₁ = TauCeti.Wkp.iteratedGradient 0 u₁ :=
    (TauCeti.Wkp.iteratedGradient_zero u₁).symm
  rw [hval, hgrad, mul_one] at hpoinc
  have hsq : ‖wkp0ValueL2 (n + 1) 2 Ω u‖ ^ 2 ≤
      4 * ‖TauCeti.Wkp.iteratedGradient 0 u₁‖ ^ 2 := by
    have h2 : ‖wkp0ValueL2 (n + 1) 2 Ω u‖ ^ 2 ≤
        (2 * ‖TauCeti.Wkp.iteratedGradient 0 u₁‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpoinc 2
    linarith
  have hform : ‖TauCeti.Wkp.iteratedGradient 0 u₁‖ ^ 2 ≤
      biharmonicEllipticForm (n + 1) Ω u u := by
    rw [biharmonicEllipticForm_apply, real_inner_self_eq_norm_sq]
    have hsum_nn : 0 ≤ ∑ i : Fin (n + 1),
        ⟪(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace.single i (1 : ℝ))).compLpL 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            (TauCeti.Wkp.iteratedGradient 1 u₂),
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace.single i (1 : ℝ))).compLpL 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            (TauCeti.Wkp.iteratedGradient 1 u₂)⟫_ℝ :=
      Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
    change ‖TauCeti.Wkp.iteratedGradient 0 u₁‖ ^ 2 ≤
      ‖TauCeti.Wkp.iteratedGradient 0 u₁‖ ^ 2 + _
    linarith
  linarith

/-- Unshifted principal eigenvalue $\lambda_1(A)$ of `biharmonicEllipticForm N Ω` on
$H_0^2(\Omega)$. -/
noncomputable def biharmonicPrincipalEigenvalue (N : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) : ℝ :=
  firstEigenvalue N 2 Ω (biharmonicEllipticForm N Ω) 0

/-- Definitional unfolding of `biharmonicPrincipalEigenvalue`. -/
theorem biharmonicPrincipalEigenvalue_def (N : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    biharmonicPrincipalEigenvalue N Ω = firstEigenvalue N 2 Ω (biharmonicEllipticForm N Ω) 0 := by
  rfl

/-- On any nonempty open subset $\Omega \subseteq B(0, 1) \subset \mathbb{R}^{n+1}$, the
unshifted biharmonic principal eigenvalue satisfies $\frac{1}{4} \le \lambda_1(A)$. -/
theorem biharmonicPrincipalEigenvalue_ge_quarter {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (1 / 4 : ℝ) ≤ biharmonicPrincipalEigenvalue (n + 1) Ω := by
  rw [biharmonicPrincipalEigenvalue_def, firstEigenvalue_def]
  have h1 := firstEigenvalue_pos (m := 2) hΩ_ne (pA := biharmonicEllipticForm (n + 1) Ω)
    (lam₀ := 1) zero_lt_one (norm_sq_le_ellipticForm_biharmonic (n + 1) Ω)
  have hne : {ellipticForm (n + 1) 2 Ω (biharmonicEllipticForm (n + 1) Ω) 0 w w |
      (w : TauCeti.Wkp0 volume Ω 2 2) (_ : ‖wkp0ValueL2 (n + 1) 2 Ω w‖ = 1)}.Nonempty := by
    rw [firstEigenvalue_def] at h1
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heq : {ellipticForm (n + 1) 2 Ω (biharmonicEllipticForm (n + 1) Ω) 1 w w |
        (w : TauCeti.Wkp0 volume Ω 2 2) (_ : ‖wkp0ValueL2 (n + 1) 2 Ω w‖ = 1)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, _⟩
      exact absurd ⟨_, ⟨w, hw, rfl⟩⟩ (Set.not_nonempty_iff_eq_empty.mpr hemp)
    rw [heq, Real.sInf_empty] at h1
    exact lt_irrefl 0 h1
  refine le_csInf hne ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [ellipticForm_apply, zero_mul, add_zero]
  have hp := biharmonicEllipticForm_poincare hΩ w
  rw [hw, one_pow, mul_one] at hp
  exact hp

/-- Shifting `biharmonicEllipticForm` by $\lambda_0 I$ shifts its principal Rayleigh–Ritz
eigenvalue by exactly $\lambda_0$: `firstEigenvalue N 2 Ω (biharmonicEllipticForm N Ω) lam₀ =
biharmonicPrincipalEigenvalue N Ω + lam₀`. -/
theorem firstEigenvalue_biharmonic_eq {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) (lam₀ : ℝ) :
    firstEigenvalue N 2 Ω (biharmonicEllipticForm N Ω) lam₀ =
      biharmonicPrincipalEigenvalue N Ω + lam₀ := by
  let S0 : Set ℝ := {ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) 0 w w |
    (w : TauCeti.Wkp0 volume Ω 2 2) (_ : ‖wkp0ValueL2 N 2 Ω w‖ = 1)}
  let S1 : Set ℝ := {ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) lam₀ w w |
    (w : TauCeti.Wkp0 volume Ω 2 2) (_ : ‖wkp0ValueL2 N 2 Ω w‖ = 1)}
  have h1 := firstEigenvalue_pos (m := 2) hΩ_ne (pA := biharmonicEllipticForm N Ω)
    (lam₀ := 1) zero_lt_one (norm_sq_le_ellipticForm_biharmonic N Ω)
  have hS0_ne : S0.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : {ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) 1 w w |
        (w : TauCeti.Wkp0 volume Ω 2 2) (_ : ‖wkp0ValueL2 N 2 Ω w‖ = 1)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, _⟩; exact absurd ⟨_, ⟨w, hw, rfl⟩⟩ (Set.not_nonempty_iff_eq_empty.mpr hemp)
    rw [firstEigenvalue_def, this, Real.sInf_empty] at h1; exact lt_irrefl 0 h1
  have hS0_bdd : BddBelow S0 := ⟨0, by
    rintro _ ⟨w, -, rfl⟩
    rw [ellipticForm_apply, zero_mul, add_zero, biharmonicEllipticForm_apply]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)⟩
  have hS1_ne : S1.Nonempty := by
    obtain ⟨_, w, hw, rfl⟩ := hS0_ne; exact ⟨_, w, hw, rfl⟩
  have hS1_bdd : BddBelow S1 := ⟨lam₀, by
    rintro _ ⟨w, hw, rfl⟩
    rw [ellipticForm_apply, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    have hnn : 0 ≤ biharmonicEllipticForm N Ω w w := by
      rw [biharmonicEllipticForm_apply]
      exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
    linarith⟩
  have heval : ∀ w : TauCeti.Wkp0 volume Ω 2 2, ‖wkp0ValueL2 N 2 Ω w‖ = 1 →
      ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) lam₀ w w =
        ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) 0 w w + lam₀ := fun w hw ↦ by
    rw [ellipticForm_apply, ellipticForm_apply, zero_mul, add_zero, real_inner_self_eq_norm_sq,
      hw, one_pow, mul_one]
  rw [biharmonicPrincipalEigenvalue_def, firstEigenvalue_def, firstEigenvalue_def]
  change sInf S1 = sInf S0 + lam₀
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hS0_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    have hle : sInf S1 ≤ ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) lam₀ w w :=
      csInf_le hS1_bdd ⟨w, hw, rfl⟩
    linarith [heval w hw]
  · refine le_csInf hS1_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    have hle : sInf S0 ≤ ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) 0 w w :=
      csInf_le hS0_bdd ⟨w, hw, rfl⟩
    linarith [heval w hw]

/-- Coerciveness of `ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) lam₀` for any `0 < lam₀`,
with coercivity constant `min 1 lam₀ > 0`. -/
theorem coercive_biharmonicEllipticForm_shift {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    0 < min 1 lam₀ ∧ ∀ u : TauCeti.Wkp0 volume Ω 2 2,
      min 1 lam₀ * ‖u‖ ^ 2 ≤
        ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) lam₀ u u := by
  refine ⟨lt_min one_pos hlam₀, fun u ↦ ?_⟩
  have h1 := norm_sq_le_ellipticForm_biharmonic N Ω u
  rw [ellipticForm_apply, one_mul, one_mul, real_inner_self_eq_norm_sq] at h1
  rw [ellipticForm_apply, real_inner_self_eq_norm_sq]
  have hval_le : ‖wkp0ValueL2 N 2 Ω u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_wkp0ValueL2_le u) 2
  have hbih_nn : 0 ≤ biharmonicEllipticForm N Ω u u := by
    rw [biharmonicEllipticForm_apply]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  nlinarith [min_le_left 1 lam₀, min_le_right 1 lam₀, sq_nonneg ‖u‖,
    sq_nonneg ‖wkp0ValueL2 N 2 Ω u‖]

end BiharmonicPoincare

/-! ### 2. Explicit radial barrier $(1 - \|x\|^2)^2 \in H_0^2(B(0, 1))$ in $\mathbb{R}^5$ -/

section FiveDimBarrier

/-- The open Euclidean unit ball $B(0, 1) \subset \mathbb{R}^5$. -/
noncomputable def unitBall5 : Opens (EuclideanSpace ℝ (Fin 5)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1, Metric.isOpen_ball⟩

/-- Definitional unfolding of `unitBall5`. -/
theorem unitBall5_def :
    unitBall5 = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1, Metric.isOpen_ball⟩ := by
  rfl

private lemma unitBall5_nonempty : (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

private lemma unitBall5_bounded : IsBounded (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))) :=
  Metric.isBounded_ball

/-- Smooth radial quartic barrier $(1 - \|x\|^2)^2$ on $\mathbb{R}^5$. -/
noncomputable def biharmonicBarrierFun (x : EuclideanSpace ℝ (Fin 5)) : ℝ := (1 - ⟪x, x⟫_ℝ) ^ 2

/-- Definitional unfolding of `biharmonicBarrierFun`. -/
theorem biharmonicBarrierFun_def (x : EuclideanSpace ℝ (Fin 5)) :
    biharmonicBarrierFun x = (1 - ⟪x, x⟫_ℝ) ^ 2 := by
  rfl

private lemma biharmonicBarrierFun_eq_norm_sq (x : EuclideanSpace ℝ (Fin 5)) :
    biharmonicBarrierFun x = (1 - ‖x‖ ^ 2) ^ 2 := by
  rw [biharmonicBarrierFun_def, real_inner_self_eq_norm_sq]

private lemma contDiff_biharmonicBarrierFun : ContDiff ℝ ∞ biharmonicBarrierFun := by
  change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 - ⟪x, x⟫_ℝ) ^ 2)
  exact (contDiff_const.sub ((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 5))).inner ℝ
    (contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 5))))).pow 2

private lemma hasFDerivAt_innerSelf (x : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  refine h.congr_fderiv ?_
  ext y
  simp [two_smul, innerSL_apply_apply, real_inner_comm]

private lemma norm_innerSelf_fderiv_le (x : EuclideanSpace ℝ (Fin 5)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 5) ↦ ⟪y, y⟫_ℝ) x‖ ≤ 2 * ‖x‖ := by
  rw [(hasFDerivAt_innerSelf x).fderiv]
  calc ‖(2 : ℝ) • innerSL ℝ x‖
      ≤ ‖(2 : ℝ)‖ * ‖innerSL ℝ x‖ := norm_smul_le _ _
    _ ≤ 2 * ‖x‖ := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          fun y ↦ by rw [innerSL_apply_apply]; exact abs_real_inner_le_norm x y) (by norm_num)

private lemma smoothTransition_iteratedFDeriv_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (t : ℝ), i ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun s : ℝ ↦ 1 - Real.smoothTransition s) t‖ ≤ C := by
  let g : ℝ → ℝ := fun s ↦ 1 - Real.smoothTransition s
  have hg : ContDiff ℝ ∞ g := contDiff_const.sub Real.smoothTransition.contDiff
  have hb : ∀ i : ℕ, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ i g t‖ ≤ Cᵢ := fun i ↦ by
    have hcont : Continuous (fun t : ℝ ↦ ‖iteratedFDeriv ℝ i g t‖) :=
      (hg.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
    refine ⟨max (‖iteratedFDeriv ℝ i g t₀‖) 1, zero_le_one.trans (le_max_right _ _), fun t ↦ ?_⟩
    rcases lt_or_ge t 0 with ht0 | ht0
    · have hev : g =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.Eventually.mono (Iio_mem_nhds ht0) fun s hs ↦ by
          dsimp [g]; rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hs), sub_zero]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hev.eq_of_nhds, abs_one]
        exact le_max_right _ _
      · rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi]
        simp only [Pi.zero_apply, norm_zero]; exact zero_le_one.trans (le_max_right _ _)
    · rcases le_or_gt t 1 with ht1 | ht1
      · exact (ht₀ ⟨ht0, ht1⟩).trans (le_max_left _ _)
      · have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          Filter.Eventually.mono (Ioi_mem_nhds ht1) fun s hs ↦ by
            dsimp [g]; rw [Real.smoothTransition.one_of_one_le (le_of_lt hs), sub_self]
        rcases eq_or_ne i 0 with rfl | hi
        · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hev.eq_of_nhds, abs_zero]
          exact zero_le_one.trans (le_max_right _ _)
        · rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi]
          simp only [Pi.zero_apply, norm_zero]; exact zero_le_one.trans (le_max_right _ _)
  obtain ⟨C0, hC0_nn, hC0⟩ := hb 0
  obtain ⟨C1, hC1_nn, hC1⟩ := hb 1
  obtain ⟨C2, hC2_nn, hC2⟩ := hb 2
  refine ⟨max C0 (max C1 C2), le_trans hC0_nn (le_max_left _ _), fun i t hi ↦ ?_⟩
  interval_cases i
  · exact (hC0 t).trans (le_max_left _ _)
  · exact (hC1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC2 t).trans ((le_max_right _ _).trans (le_max_right _ _))

private noncomputable def barrierScale (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ((n : ℝ) + 4) * (1 - ⟪x, x⟫_ℝ) - 1

private lemma contDiff_barrierScale (n : ℕ) : ContDiff ℝ ∞ (barrierScale n) :=
  (contDiff_const.mul (contDiff_const.sub ((contDiff_id (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 5))).inner ℝ (contDiff_id (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 5)))))).sub contDiff_const

private noncomputable def barrierEta (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.smoothTransition (barrierScale n x)

private lemma contDiff_barrierEta (n : ℕ) : ContDiff ℝ ∞ (barrierEta n) :=
  Real.smoothTransition.contDiff.comp (contDiff_barrierScale n)

private noncomputable def barrierTestCutoff (n : ℕ) : 𝓓(unitBall5, ℝ) :=
  let E := EuclideanSpace ℝ (Fin 5)
  let K : Set E := Metric.closedBall (0 : E) (Real.sqrt (1 - 1 / ((n : ℝ) + 4)))
  have hK_sub : K ⊆ (unitBall5 : Set E) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    change x ∈ Metric.ball (0 : E) 1; rw [Metric.mem_ball, dist_zero_right]
    have hpos : 0 ≤ 1 - 1 / ((n : ℝ) + 4) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 4) (by positivity)]
    have hsq : ‖x‖ ^ 2 ≤ 1 - 1 / ((n : ℝ) + 4) :=
      (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (Real.sq_sqrt hpos)
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    nlinarith [norm_nonneg x]
  have hsupp : Function.support (fun x ↦ biharmonicBarrierFun x * barrierEta n x) ⊆ K :=
      fun x hx ↦ by
    by_contra hxK; apply hx
    have hgt : Real.sqrt (1 - 1 / ((n : ℝ) + 4)) < ‖x‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
    have hpos : 0 ≤ 1 - 1 / ((n : ℝ) + 4) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 4) (by positivity)]
    have hsq_lt : 1 - 1 / ((n : ℝ) + 4) < ‖x‖ ^ 2 :=
      (Real.sq_sqrt hpos).symm.trans_lt (pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero)
    have hr_le : barrierScale n x ≤ 0 := by
      dsimp [barrierScale]; rw [real_inner_self_eq_norm_sq]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have h1 : ((n : ℝ) + 4) * (1 - ‖x‖ ^ 2) < ((n : ℝ) + 4) * (1 / ((n : ℝ) + 4)) :=
        mul_lt_mul_of_pos_left (by linarith) hn_pos
      rw [mul_one_div_cancel hn_pos.ne'] at h1; linarith
    simp [barrierEta, Real.smoothTransition.zero_of_nonpos hr_le]
  { toFun := fun x ↦ biharmonicBarrierFun x * barrierEta n x
    contDiff' := contDiff_biharmonicBarrierFun.mul (contDiff_barrierEta n)
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
      (ProperSpace.isCompact_closedBall 0 _) hsupp
    tsupport_subset' := (closure_minimal hsupp Metric.isClosed_closedBall).trans hK_sub }

private noncomputable def barrierDiff (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  biharmonicBarrierFun x * (1 - barrierEta n x)

private lemma contDiff_barrierDiff (n : ℕ) : ContDiff ℝ ∞ (barrierDiff n) :=
  contDiff_biharmonicBarrierFun.mul (contDiff_const.sub (contDiff_barrierEta n))

private lemma barrierDiff_iteratedFDeriv_bound :
    ∃ K_unif : ℝ, 0 ≤ K_unif ∧ ∀ (n i : ℕ) (x : EuclideanSpace ℝ (Fin 5)),
      i ≤ 2 → x ∈ (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))) →
        ‖iteratedFDeriv ℝ i (barrierDiff n) x‖ ≤ K_unif := by
  let E := EuclideanSpace ℝ (Fin 5)
  obtain ⟨Cg, hCg_nn, hCg⟩ := smoothTransition_iteratedFDeriv_bdd
  have hCw_ex : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ x ∈ Metric.closedBall (0 : E) 1,
      ‖iteratedFDeriv ℝ 2 biharmonicBarrierFun x‖ ≤ Cw := by
    have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ 2 biharmonicBarrierFun x‖) :=
      (contDiff_biharmonicBarrierFun.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨x₀, -, hx₀⟩ := (ProperSpace.isCompact_closedBall (0 : E) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
    exact ⟨max ‖iteratedFDeriv ℝ 2 biharmonicBarrierFun x₀‖ 1,
      zero_le_one.trans (le_max_right _ _), fun x hx ↦ (hx₀ hx).trans (le_max_left _ _)⟩
  obtain ⟨Cw, hCw_nn, hCw⟩ := hCw_ex
  have hCr2_ex : ∃ Cr2 : ℝ, 0 ≤ Cr2 ∧ ∀ x ∈ Metric.closedBall (0 : E) 1,
      ‖iteratedFDeriv ℝ 2 (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) x‖ ≤ Cr2 := by
    have hcd : ContDiff ℝ ∞ (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) :=
      contDiff_const.sub ((contDiff_id (𝕜 := ℝ) (E := E)).inner ℝ
        (contDiff_id (𝕜 := ℝ) (E := E)))
    have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ 2 (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) x‖) :=
      (hcd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨x₀, -, hx₀⟩ := (ProperSpace.isCompact_closedBall (0 : E) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
    exact ⟨max ‖iteratedFDeriv ℝ 2 (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) x₀‖ 1,
      zero_le_one.trans (le_max_right _ _), fun x hx ↦ (hx₀ hx).trans (le_max_left _ _)⟩
  obtain ⟨Cr2, hCr2_nn, hCr2⟩ := hCr2_ex
  let K_unif : ℝ := 8 * Cg * (2 + Cr2) ^ 2 + 64 * Cg * (2 + Cr2) + 2 * Cw * Cg + 8 * Cg
  have hK_nn : 0 ≤ K_unif := by
    have : 0 ≤ 2 * Cw * Cg := by positivity
    have : 0 ≤ 8 * Cg * (2 + Cr2) ^ 2 := by positivity
    have : 0 ≤ 64 * Cg * (2 + Cr2) := by positivity
    have : 0 ≤ 8 * Cg := by positivity
    linarith
  refine ⟨K_unif, hK_nn, fun n i x hi hx ↦ ?_⟩
  have hx_norm : ‖x‖ < 1 := by
    change x ∈ Metric.ball (0 : E) 1 at hx; rwa [Metric.mem_ball, dist_zero_right] at hx
  have hx_cb : x ∈ Metric.closedBall (0 : E) 1 := Metric.ball_subset_closedBall hx
  rcases lt_or_ge (2 / ((n : ℝ) + 4)) (1 - ⟪x, x⟫_ℝ) with h_deep | h_rim
  · have hr_gt : 1 < barrierScale n x := by
      dsimp [barrierScale]; have hn : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have hm := mul_lt_mul_of_pos_left h_deep hn
      rw [mul_div_cancel₀ _ hn.ne'] at hm; linarith
    have hev : barrierDiff n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono
        ((isOpen_lt continuous_const (contDiff_barrierScale n).continuous).mem_nhds hr_gt)
        fun y hy ↦ by
          dsimp [barrierDiff, barrierEta]
          rw [Real.smoothTransition.one_of_one_le (le_of_lt hy), sub_self, mul_zero]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hev.eq_of_nhds, abs_zero]; exact hK_nn
    · rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi0]
      simp only [Pi.zero_apply, norm_zero]; exact hK_nn
  · have hnn : 0 ≤ 1 - ⟪x, x⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [hx_norm, norm_nonneg x]
    have hw_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j biharmonicBarrierFun x‖ ≤
        if j = 0 then 4 / ((n : ℝ) + 4) ^ 2 else
          if j = 1 then 8 / ((n : ℝ) + 4) else Cw := fun j hj ↦ by
      interval_cases j
      · simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ite_true]
        rw [biharmonicBarrierFun_def, abs_of_nonneg (sq_nonneg _)]
        have hsq := pow_le_pow_left₀ hnn h_rim 2
        rw [div_pow] at hsq; norm_num at hsq; rwa [real_inner_self_eq_norm_sq]
      · simp only [norm_iteratedFDeriv_one, one_ne_zero, ↓reduceIte]
        have hhd : HasFDerivAt biharmonicBarrierFun ((-4 * (1 - ⟪x, x⟫_ℝ)) • innerSL ℝ x) x := by
          have hbase : HasFDerivAt (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) ((-2 : ℝ) • innerSL ℝ x) x :=
            (hasFDerivAt_innerSelf x).const_sub 1 |>.congr_fderiv (by ext y; simp)
          refine ((hasDerivAt_pow 2 (1 - ⟪x, x⟫_ℝ)).comp_hasFDerivAt x hbase).congr_fderiv ?_
          ext y; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
        rw [hhd.fderiv]
        calc ‖(-4 * (1 - ⟪x, x⟫_ℝ)) • innerSL ℝ x‖
            ≤ |-4 * (1 - ⟪x, x⟫_ℝ)| * ‖innerSL ℝ x‖ := by
              simpa [Real.norm_eq_abs] using norm_smul_le (-4 * (1 - ⟪x, x⟫_ℝ)) (innerSL ℝ x)
          _ ≤ (4 * (2 / ((n : ℝ) + 4))) * ‖x‖ := by
              rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg hnn]
              exact mul_le_mul (mul_le_mul_of_nonneg_left h_rim (by norm_num))
                (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
                  rw [innerSL_apply_apply]; exact abs_real_inner_le_norm x y)
                (norm_nonneg _) (by positivity)
          _ ≤ 8 / ((n : ℝ) + 4) := by
              have hpos : (0 : ℝ) ≤ 4 * (2 / ((n : ℝ) + 4)) := by positivity
              calc (4 * (2 / ((n : ℝ) + 4))) * ‖x‖ ≤ (4 * (2 / ((n : ℝ) + 4))) * 1 :=
                    mul_le_mul_of_nonneg_left hx_norm.le hpos
                _ = 8 / ((n : ℝ) + 4) := by ring
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; exact hCw x hx_cb
    have h1η_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun y : E ↦ 1 - barrierEta n y) x‖ ≤
        2 * Cg * (((n : ℝ) + 4) * (2 + Cr2)) ^ j := fun j hj ↦ by
      rw [← iteratedFDerivWithin_univ]
      have hcomp := norm_iteratedFDerivWithin_comp_le
        (g := fun s : ℝ ↦ 1 - Real.smoothTransition s) (f := barrierScale n) (n := j)
        (s := Set.univ) (t := Set.univ) (x := x)
        (contDiff_const.sub Real.smoothTransition.contDiff).contDiffOn
        (contDiff_barrierScale n).contDiffOn (by simp) uniqueDiffOn_univ uniqueDiffOn_univ
        (Set.mapsTo_univ _ _) (Set.mem_univ x) (C := Cg) (D := ((n : ℝ) + 4) * (2 + Cr2))
        (fun k hk ↦ by rw [iteratedFDerivWithin_univ]; exact hCg k _ (hk.trans hj))
        (fun k hk1 hkj ↦ by
          rw [iteratedFDerivWithin_univ]
          have hkd : k = 1 ∨ k = 2 := by omega
          rcases hkd with rfl | rfl
          · rw [norm_iteratedFDeriv_one]
            have hfd : fderiv ℝ (barrierScale n) x =
                (-((n : ℝ) + 4)) • fderiv ℝ (fun y : E ↦ ⟪y, y⟫_ℝ) x := by
              have h1 : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ)
                  (fderiv ℝ (fun y : E ↦ ⟪y, y⟫_ℝ) x) x :=
                (hasFDerivAt_innerSelf x).fderiv ▸ hasFDerivAt_innerSelf x
              have h2 := ((h1.const_sub 1).const_mul ((n : ℝ) + 4)).sub_const 1
              rw [show (fun y ↦ ((n : ℝ) + 4) * (1 - ⟪y, y⟫_ℝ) - 1) = barrierScale n from rfl] at h2
              rw [h2.fderiv]; ext y; simp only [smul_apply, neg_apply, smul_eq_mul]; ring
            rw [hfd, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by positivity : 0 < (n : ℝ) + 4)]
            calc ((n : ℝ) + 4) * ‖fderiv ℝ (fun y : E ↦ ⟪y, y⟫_ℝ) x‖
                ≤ ((n : ℝ) + 4) * (2 * ‖x‖) :=
                  mul_le_mul_of_nonneg_left (norm_innerSelf_fderiv_le x) (by positivity)
              _ ≤ ((n : ℝ) + 4) * (2 + Cr2) := by nlinarith [hx_norm, hCr2_nn]
              _ = (((n : ℝ) + 4) * (2 + Cr2)) ^ 1 := (pow_one _).symm
          · have hfd2 : iteratedFDeriv ℝ 2 (barrierScale n) x =
                ((n : ℝ) + 4) • iteratedFDeriv ℝ 2 (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) x := by
              have hcd_inner : ContDiff ℝ 2 (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) :=
                contDiff_const.sub ((contDiff_id (𝕜 := ℝ) (E := E)).inner ℝ
                  (contDiff_id (𝕜 := ℝ) (E := E)))
              have hr_eq' : barrierScale n = (fun y : E ↦ ((n : ℝ) + 4) * (1 - ⟪y, y⟫_ℝ)) -
                  fun _ ↦ (1 : ℝ) := by ext y; dsimp [barrierScale]
              rw [hr_eq', iteratedFDeriv_sub (contDiff_const.mul hcd_inner) contDiff_const,
                iteratedFDeriv_const_of_ne (by norm_num), sub_zero]
              change iteratedFDeriv ℝ 2 (((n : ℝ) + 4) • (fun y : E ↦ 1 - ⟪y, y⟫_ℝ)) x = _
              exact iteratedFDeriv_const_smul_apply hcd_inner.contDiffAt
            rw [hfd2, norm_smul, Real.norm_of_nonneg (by positivity)]
            have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 4) * (2 + Cr2) := by nlinarith [hCr2_nn]
            calc ((n : ℝ) + 4) * ‖iteratedFDeriv ℝ 2 (fun y : E ↦ 1 - ⟪y, y⟫_ℝ) x‖
                ≤ ((n : ℝ) + 4) * Cr2 := mul_le_mul_of_nonneg_left (hCr2 x hx_cb) (by positivity)
              _ ≤ ((n : ℝ) + 4) * (2 + Cr2) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ ≤ (((n : ℝ) + 4) * (2 + Cr2)) ^ 2 := by nlinarith)
      refine hcomp.trans ?_
      have hfac : (Nat.factorial j : ℝ) ≤ 2 := by interval_cases j <;> norm_num
      have : (Nat.factorial j : ℝ) * Cg ≤ 2 * Cg := mul_le_mul_of_nonneg_right hfac hCg_nn
      nlinarith [pow_nonneg (by positivity : 0 ≤ ((n : ℝ) + 4) * (2 + Cr2)) j]
    have hmul := norm_iteratedFDeriv_mul_le (N := ∞) contDiff_biharmonicBarrierFun
      (contDiff_const (c := (1 : ℝ)) |>.sub (contDiff_barrierEta n)) x (n := i) (by simp)
    refine hmul.trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    interval_cases i
    · rw [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      have ha := hw_le 0 (by norm_num); simp only [ite_true] at ha
      have hb := h1η_le 0 (by norm_num); simp only [pow_zero, mul_one] at hb
      have h1_le : 4 / ((n : ℝ) + 4) ^ 2 ≤ 4 := div_le_self (by norm_num) (by nlinarith)
      have h00 := mul_le_mul ha hb (norm_nonneg _) (by positivity)
      dsimp [K_unif]; nlinarith [hCg_nn, hCw_nn, hCr2_nn, sq_nonneg (2 + Cr2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
      have ha0 := hw_le 0 (by norm_num); simp only [ite_true] at ha0
      have ha1 := hw_le 1 (by norm_num); simp only [one_ne_zero, ↓reduceIte] at ha1
      have hb0 := h1η_le 0 (by norm_num); simp only [pow_zero, mul_one] at hb0
      have hb1 := h1η_le 1 (by norm_num); simp only [pow_one] at hb1
      have hterm0 : (4 / ((n : ℝ) + 4) ^ 2) * (2 * Cg * (((n : ℝ) + 4) * (2 + Cr2))) ≤
          8 * Cg * (2 + Cr2) := by
        rw [show (4 / ((n : ℝ) + 4) ^ 2) * (2 * Cg * (((n : ℝ) + 4) * (2 + Cr2))) =
          (8 * Cg * (2 + Cr2)) / ((n : ℝ) + 4) by field_simp [hn_pos.ne']; ring]
        exact div_le_self (by positivity) (by linarith)
      have hterm1 : (8 / ((n : ℝ) + 4)) * (2 * Cg) ≤ 16 * Cg := by
        rw [show (8 / ((n : ℝ) + 4)) * (2 * Cg) = (16 * Cg) / ((n : ℝ) + 4) by ring]
        exact div_le_self (by positivity) (by linarith)
      have h01 := mul_le_mul ha0 hb1 (norm_nonneg _) (by positivity)
      have h10 := mul_le_mul ha1 hb0 (norm_nonneg _) (by positivity)
      have h2p : (1 : ℝ) ≤ 2 + Cr2 := by linarith
      dsimp [K_unif]; nlinarith [hCw_nn, hCg_nn, hCr2_nn, sq_nonneg (2 + Cr2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
        Nat.cast_one, Nat.cast_ofNat, one_mul]
      have ha0 := hw_le 0 (by norm_num); simp only [ite_true] at ha0
      have ha1 := hw_le 1 (by norm_num); simp only [one_ne_zero, ↓reduceIte] at ha1
      have ha2 := hw_le 2 le_rfl; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        ↓reduceIte] at ha2
      have hb0 := h1η_le 0 (by norm_num); simp only [pow_zero, mul_one] at hb0
      have hb1 := h1η_le 1 (by norm_num); simp only [pow_one] at hb1
      have hb2 := h1η_le 2 le_rfl
      have hterm0 : (4 / ((n : ℝ) + 4) ^ 2) * (2 * Cg * (((n : ℝ) + 4) * (2 + Cr2)) ^ 2) =
          8 * Cg * (2 + Cr2) ^ 2 := by field_simp [hn_pos.ne']; ring
      have hterm1 : 2 * (8 / ((n : ℝ) + 4)) * (2 * Cg * (((n : ℝ) + 4) * (2 + Cr2))) =
          32 * Cg * (2 + Cr2) := by field_simp [hn_pos.ne']; ring
      have h00 := mul_le_mul ha0 hb2 (norm_nonneg _) (by positivity)
      have h11 := mul_le_mul ha1 hb1 (norm_nonneg _) (by positivity)
      have h22 := mul_le_mul ha2 hb0 (norm_nonneg _) (by positivity)
      dsimp [K_unif]; nlinarith [hCw_nn, hCg_nn, hCr2_nn, sq_nonneg (2 + Cr2)]

private lemma barrierDiff_lpNorm_tendsto_zero (i : ℕ) (hi : i ≤ 2) :
    Tendsto (fun n : ℕ ↦ lpNorm (iteratedFDeriv ℝ i (barrierDiff n)) 2
      (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))))) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  obtain ⟨K_unif, -, hdiff_unif⟩ := barrierDiff_iteratedFDeriv_bound
  have _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact unitBall5_bounded.measure_lt_top⟩
  have hint_sq : Tendsto (fun n : ℕ ↦
      ∫ x, ‖iteratedFDeriv ℝ i (barrierDiff n) x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : E, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K_unif ^ 2) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ?_) ?_
    · exact (((contDiff_barrierDiff n).continuous_iteratedFDeriv (by simp)).norm.pow
        2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem unitBall5.isOpen.measurableSet] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdiff_unif n i x hi hx) 2
    · filter_upwards [ae_restrict_mem unitBall5.isOpen.measurableSet] with x hx
      have hx_norm : ‖x‖ < 1 := by
        change x ∈ Metric.ball (0 : E) 1 at hx; rwa [Metric.mem_ball, dist_zero_right] at hx
      have h1x : 0 < 1 - ⟪x, x⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]; nlinarith [hx_norm, norm_nonneg x]
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (1 - ⟪x, x⟫_ℝ))
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
      have hdeep : 2 / ((n : ℝ) + 4) < 1 - ⟪x, x⟫_ℝ := by
        have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hgt : 2 / (1 - ⟪x, x⟫_ℝ) < (n : ℝ) + 4 := by linarith
        exact (div_lt_comm₀ h1x (by positivity : (0 : ℝ) < (n : ℝ) + 4)).mp hgt
      have hr_gt : 1 < barrierScale n x := by
        dsimp [barrierScale]; have hn_pos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
        have hm := mul_lt_mul_of_pos_left hdeep hn_pos
        rw [mul_div_cancel₀ _ hn_pos.ne'] at hm; linarith
      have hev : barrierDiff n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono
          ((isOpen_lt continuous_const (contDiff_barrierScale n).continuous).mem_nhds hr_gt)
          fun y hy ↦ by
            dsimp [barrierDiff, barrierEta]
            rw [Real.smoothTransition.one_of_one_le (le_of_lt hy), sub_self, mul_zero]
      rcases eq_or_ne i 0 with rfl | hi0
      · symm; simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hev.eq_of_nhds,
          abs_zero, zero_pow two_ne_zero]
      · symm; simp only [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi0,
          Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
  rw [integral_zero] at hint_sq
  have hnorm_tend : Tendsto (fun n : ℕ ↦
      Real.sqrt (∫ x, ‖iteratedFDeriv ℝ i (barrierDiff n) x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hint_sq
  refine hnorm_tend.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  have haesm : AEStronglyMeasurable (iteratedFDeriv ℝ i (barrierDiff n)) μ :=
    ((contDiff_barrierDiff n).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  dsimp only
  rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top haesm]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, Real.sqrt_eq_rpow]
  rfl

private lemma barrier_cutoff_mem_wkp0 :
    ∃ w : TauCeti.Wkp0 volume unitBall5 2 2,
      (wkp0ValueL2 5 2 unitBall5 w : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume.restrict unitBall5]
        biharmonicBarrierFun := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  obtain ⟨w_raw, hw_raw⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitBall5) (p := 2) 2 (U := Set.univ) (K := Metric.closedBall (0 : E) 1)
    isOpen_univ (contDiff_biharmonicBarrierFun.of_le (by simp)).contDiffOn
    (ProperSpace.isCompact_closedBall 0 1) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hw_tend : Tendsto
      (fun n : ℕ ↦ TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := unitBall5)
        (p := 2) 2 (barrierTestCutoff n)) atTop (𝓝 w_raw) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n : ℕ ↦
        ∑ i ∈ Finset.range (2 + 1), lpNorm (iteratedFDeriv ℝ i (barrierDiff n)) 2 μ)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hsub : TauCeti.Wkp.value 2 (w_raw - TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
          (Omega := unitBall5) (p := 2) 2 (barrierTestCutoff n)) =
          TauCeti.Wkp.value 2 w_raw - TauCeti.testFunctionLp 2 (barrierTestCutoff n) := by
        rw [← TauCeti.Wkp.valueL_apply (mu := volume) (Omega := unitBall5) (p := 2) 2,
          map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply,
          TauCeti.Wkp.value_ofTestFunctionₗ]
      have hae : (TauCeti.Wkp.value 2
          (w_raw - TauCeti.Wkp.ofTestFunctionₗ 2 (barrierTestCutoff n)) : E → ℝ) =ᵐ[μ]
          barrierDiff n := by
        rw [hsub]
        filter_upwards [hw_raw, TauCeti.testFunctionLp_apply_ae (mu := volume) 2
            (barrierTestCutoff n),
          Lp.coeFn_sub (TauCeti.Wkp.value 2 w_raw)
            (TauCeti.testFunctionLp 2 (barrierTestCutoff n))] with x hx1 hx2 hx3
        rw [hx3, Pi.sub_apply, hx1, hx2]
        change biharmonicBarrierFun x - biharmonicBarrierFun x * barrierEta n x =
          barrierDiff n x
        dsimp [barrierDiff]; ring
      rw [norm_sub_rev]
      exact TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 _
        ((contDiff_barrierDiff n).of_le (by simp)).contDiffOn hae
    · simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simpa only [add_zero] using
        ((barrierDiff_lpNorm_tendsto_zero 0 (by norm_num)).add
          (barrierDiff_lpNorm_tendsto_zero 1 (by norm_num))).add
          (barrierDiff_lpNorm_tendsto_zero 2 le_rfl)
  have hw_mem : w_raw ∈ TauCeti.wkp0Submodule volume unitBall5 2 2 :=
    (TauCeti.wkp0Submodule volume unitBall5 2 2).isClosed.mem_of_tendsto hw_tend
      (Filter.Eventually.of_forall fun n ↦
        TauCeti.Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 (barrierTestCutoff n))
  refine ⟨⟨w_raw, hw_mem⟩, ?_⟩
  rw [wkp0ValueL2_apply]; exact hw_raw

/-- The quartic radial barrier $(1 - \|x\|^2)^2 \in H_0^2(B(0, 1))$ in $\mathbb{R}^5$. -/
noncomputable def biharmonicBarrier : TauCeti.Wkp0 volume unitBall5 2 2 :=
  Classical.choose barrier_cutoff_mem_wkp0

private lemma wkp0ValueL2_biharmonicBarrier_ae :
    (wkp0ValueL2 5 2 unitBall5 biharmonicBarrier : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[
      volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5)))] biharmonicBarrierFun :=
  Classical.choose_spec barrier_cutoff_mem_wkp0

/-- Almost-everywhere bounds $0 \le \overline{u}(x) \le 1$ on $B(0, 1)$ for `biharmonicBarrier`. -/
theorem biharmonicBarrier_le_one_ae :
    ∀ᵐ x ∂volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
      0 ≤ wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x ∧
        wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x ≤ 1 := by
  filter_upwards [wkp0ValueL2_biharmonicBarrier_ae,
    ae_restrict_mem unitBall5.isOpen.measurableSet] with x hx hxB
  rw [hx, biharmonicBarrierFun_eq_norm_sq]
  have hnorm : ‖x‖ < 1 := by
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1 at hxB
    rwa [Metric.mem_ball, dist_zero_right] at hxB
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hnorm]
  have h2 : 1 - ‖x‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖x‖]
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- Nonnegativity `0 ≤ biharmonicBarrier` in $H_0^2(B(0, 1))$. -/
theorem biharmonicBarrier_nonneg : 0 ≤ biharmonicBarrier :=
  wkp0ValueL2_nonneg_iff.mpr ((Lp.coeFn_nonneg _).mp
    (biharmonicBarrier_le_one_ae.mono fun _ hx ↦ hx.1))

private lemma biharmonicBarrier_ne_zero : biharmonicBarrier ≠ 0 := by
  intro h0
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  have hv0 : (wkp0ValueL2 5 2 unitBall5 biharmonicBarrier : E → ℝ) =ᵐ[μ] 0 := by
    rw [h0, map_zero]; exact Lp.coeFn_zero ℝ 2 μ
  have hnull : μ (Metric.ball (0 : E) (1 / 2)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.mp (wkp0ValueL2_biharmonicBarrier_ae.symm.trans hv0))
    have hnorm : ‖x‖ < 1 / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hx
    have h1 : (3 / 4 : ℝ) < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hnorm]
    have hpos : 0 < biharmonicBarrierFun x := by
      rw [biharmonicBarrierFun_eq_norm_sq]; positivity
    simpa [Pi.zero_apply] using hpos.ne'
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet] at hnull
  change volume (Metric.ball (0 : E) (1 / 2) ∩ Metric.ball (0 : E) 1) = 0 at hnull
  rw [inter_eq_self_of_subset_left (Metric.ball_subset_ball (by norm_num))] at hnull
  exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by norm_num)) hnull

/-- Strict positivity `0 < biharmonicBarrier` in $H_0^2(B(0, 1))$. -/
theorem biharmonicBarrier_pos : 0 < biharmonicBarrier :=
  lt_of_le_of_ne biharmonicBarrier_nonneg biharmonicBarrier_ne_zero.symm

private lemma integral_mul_lineDeriv_of_hasCompactSupport
    {g η : EuclideanSpace ℝ (Fin 5) → ℝ} (hg : ContDiff ℝ 1 g) (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η) (v : EuclideanSpace ℝ (Fin 5)) :
    ∫ x, g x * lineDeriv ℝ η x v = -∫ x, lineDeriv ℝ g x v * η x := by
  let E := EuclideanSpace ℝ (Fin 5)
  have hg_diff : ∀ x : E, DifferentiableAt ℝ g x :=
    fun x ↦ (hg.differentiable one_ne_zero).differentiableAt
  have hη_diff : ∀ x : E, DifferentiableAt ℝ η x :=
    fun x ↦ (hη.differentiable one_ne_zero).differentiableAt
  have hg'_cont : Continuous (fun x : E ↦ lineDeriv ℝ g x v) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun x ↦
      ((hg_diff x).hasFDerivAt.hasLineDerivAt v).lineDeriv.symm
  have hη'_cont : Continuous (fun x : E ↦ lineDeriv ℝ η x v) :=
    ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun x ↦
      ((hη_diff x).hasFDerivAt.hasLineDerivAt v).lineDeriv.symm
  have hsupp_η' : HasCompactSupport (fun x : E ↦ lineDeriv ℝ η x v) := by
    refine hη_supp.mono' fun x hx ↦ by_contra fun hnt ↦ hx ?_
    have hev : η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
    have hfd : fderiv ℝ η x = 0 := by rw [hev.fderiv_eq]; simp
    dsimp only
    rw [((hη_diff x).hasFDerivAt.hasLineDerivAt v).lineDeriv, hfd]; simp
  have hint1 : Integrable (fun x : E ↦ lineDeriv ℝ g x v * η x) :=
    (hg'_cont.mul hη.continuous).integrable_of_hasCompactSupport hη_supp.mul_left
  have hint2 : Integrable (fun x : E ↦ g x * lineDeriv ℝ η x v) :=
    (hg.continuous.mul hη'_cont).integrable_of_hasCompactSupport hsupp_η'.mul_left
  have hint3 : Integrable (fun x : E ↦ g x * η x) :=
    (hg.continuous.mul hη.continuous).integrable_of_hasCompactSupport hη_supp.mul_left
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) hint1 hint2 hint3
    (fun x _ ↦ let h := (hg_diff x).hasFDerivAt.hasLineDerivAt v; h.lineDeriv ▸ h)
    (fun x _ ↦ let h := (hη_diff x).hasFDerivAt.hasLineDerivAt v; h.lineDeriv ▸ h)
  simpa only [ContinuousLinearMap.mul_apply'] using hibp

private lemma gradient_biharmonicBarrierFun (x : EuclideanSpace ℝ (Fin 5)) :
    gradient biharmonicBarrierFun x = (-4 * (1 - ⟪x, x⟫_ℝ)) • x := by
  have hbase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 1 - ⟪y, y⟫_ℝ)
      ((-2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_innerSelf x).const_sub 1 |>.congr_fderiv (by ext y; simp)
  have hpow0 := (hasDerivAt_pow 2 (1 - ⟪x, x⟫_ℝ)).comp_hasFDerivAt x hbase
  have hpow : HasFDerivAt biharmonicBarrierFun
      ((-4 * (1 - ⟪x, x⟫_ℝ)) • innerSL ℝ x) x := by
    refine (show HasFDerivAt biharmonicBarrierFun
        ((2 * (1 - ⟪x, x⟫_ℝ) ^ 1) • ((-2 : ℝ) • innerSL ℝ x)) x from hpow0).congr_fderiv ?_
    ext y; simp [innerSL_apply_apply]; ring
  have hgrad : HasGradientAt biharmonicBarrierFun ((-4 * (1 - ⟪x, x⟫_ℝ)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hpow using 1
    ext y; simp [innerSL_apply_apply]
  exact hgrad.gradient

private lemma fderiv_gradient_biharmonicBarrierFun (x v : EuclideanSpace ℝ (Fin 5)) :
    fderiv ℝ (gradient biharmonicBarrierFun) x v =
      (8 * ⟪x, v⟫_ℝ) • x + (-4 * (1 - ⟪x, x⟫_ℝ)) • v := by
  rw [funext gradient_biharmonicBarrierFun]
  have hscalar : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ -4 * (1 - ⟪y, y⟫_ℝ))
      ((8 : ℝ) • innerSL ℝ x) x := by
    have h1 := ((hasFDerivAt_innerSelf x).const_sub 1).const_mul (-4 : ℝ)
    refine h1.congr_fderiv ?_
    ext y; simp [innerSL_apply_apply]; ring
  have hsmul := hscalar.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  change fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin 5) ↦ -4 * (1 - ⟪y, y⟫_ℝ)) • id) x v = _
  rw [hsmul.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, innerSL_apply_apply]
  exact add_comm _ _

private lemma lineDeriv_grad_coord (i : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    let e (k : Fin 5) : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single k (1 : ℝ)
    lineDeriv ℝ (fun y ↦ ⟪gradient biharmonicBarrierFun y, e i⟫_ℝ) x (e i) =
      8 * (x i) ^ 2 - 4 * (1 - ⟪x, x⟫_ℝ) := by
  intro e
  have hf : (fun y : EuclideanSpace ℝ (Fin 5) ↦ ⟪gradient biharmonicBarrierFun y, e i⟫_ℝ) =
      fun y ↦ -4 * (1 - ⟪y, y⟫_ℝ) * y i := by
    ext y; rw [gradient_biharmonicBarrierFun, real_inner_smul_left]
    congr 1; simp [e, EuclideanSpace.inner_single_right]
  rw [hf]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ -4 * (1 - ⟪y, y⟫_ℝ))
      ((8 : ℝ) • innerSL ℝ x) x := by
    have h := ((hasFDerivAt_innerSelf x).const_sub 1).const_mul (-4 : ℝ)
    exact h.congr_fderiv (by ext y; simp [innerSL_apply_apply]; ring)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y i)
      ((EuclideanSpace.proj i (𝕜 := ℝ)).toContinuousLinearMap) x :=
    (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt
  have hm := h1.mul h2
  change lineDeriv ℝ ((fun y : EuclideanSpace ℝ (Fin 5) ↦ -4 * (1 - ⟪y, y⟫_ℝ)) *
    fun y ↦ y i) x (e i) = _
  rw [(hm.hasLineDerivAt (e i)).lineDeriv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe]
  change (-4 * (1 - ⟪x, x⟫_ℝ)) * (e i) i + x i * (8 * ⟪x, e i⟫_ℝ) = _
  simp only [e, PiLp.single_apply, ite_true, EuclideanSpace.inner_single_right, mul_one,
    starRingEnd_apply, star_trivial]
  ring

private lemma lineDeriv_hess_coord (i j : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    let e (k : Fin 5) : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single k (1 : ℝ)
    let g1 (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
      ⟪fderiv ℝ (gradient biharmonicBarrierFun) y (e i), e j⟫_ℝ
    lineDeriv ℝ g1 x (e i) = 8 * x j + 16 * x i * (if i = j then 1 else 0) := by
  intro e g1
  have hg1 : g1 = fun y ↦ 8 * y i * y j - 4 * (1 - ⟪y, y⟫_ℝ) * (if i = j then 1 else 0) := by
    ext y; dsimp [g1]
    rw [fderiv_gradient_biharmonicBarrierFun, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    have h1 : ⟪y, e i⟫_ℝ = y i := by simp [e, EuclideanSpace.inner_single_right]
    have h2 : ⟪y, e j⟫_ℝ = y j := by simp [e, EuclideanSpace.inner_single_right]
    have h3 : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := by
      simp [e, EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm]
    rw [h1, h2, h3]; ring
  rw [hg1]
  have hA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ 8 * y i * y j)
      ((8 * x j) • (EuclideanSpace.proj i (𝕜 := ℝ)).toContinuousLinearMap +
        (8 * x i) • (EuclideanSpace.proj j (𝕜 := ℝ)).toContinuousLinearMap) x := by
    have ha := (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt (x := x).const_mul (8 : ℝ)
    have hb := (EuclideanSpace.proj j (𝕜 := ℝ)).hasFDerivAt (x := x)
    exact (ha.mul hb).congr_fderiv (by ext v; simp; ring)
  have hB : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦
      4 * (1 - ⟪y, y⟫_ℝ) * (if i = j then (1 : ℝ) else 0))
      ((-8 * (if i = j then (1 : ℝ) else 0)) • innerSL ℝ x) x := by
    have h0 := (((hasFDerivAt_innerSelf x).const_sub 1).const_mul (4 : ℝ)).mul_const
      (if i = j then (1 : ℝ) else 0)
    refine h0.congr_fderiv ?_
    ext v
    by_cases hij : i = j
    · simp [hij, innerSL_apply_apply]; ring
    · simp [hij]
  have hsub := hA.sub hB
  change lineDeriv ℝ ((fun y : EuclideanSpace ℝ (Fin 5) ↦ 8 * y i * y j) -
    fun y ↦ 4 * (1 - ⟪y, y⟫_ℝ) * (if i = j then (1 : ℝ) else 0)) x (e i) = _
  rw [(hsub.hasLineDerivAt (e i)).lineDeriv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  change 8 * x j * (e i) i + 8 * x i * (e i) j - (-8 * (if i = j then 1 else 0)) * ⟪x, e i⟫_ℝ = _
  simp only [e, PiLp.single_apply, ite_true, EuclideanSpace.inner_single_right, mul_one,
    starRingEnd_apply, star_trivial]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij, Ne.symm hij]

private lemma lineDeriv_hess_coord_twice (i j : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    let e (k : Fin 5) : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single k (1 : ℝ)
    let g1 (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
      ⟪fderiv ℝ (gradient biharmonicBarrierFun) y (e i), e j⟫_ℝ
    lineDeriv ℝ (fun z ↦ lineDeriv ℝ g1 z (e i)) x (e j) =
      8 + 16 * (if i = j then (1 : ℝ) else 0) := by
  intro e g1
  rw [show (fun z ↦ lineDeriv ℝ g1 z (e i)) =
    fun z ↦ 8 * z j + 16 * z i * (if i = j then 1 else 0) from
      funext (lineDeriv_hess_coord i j)]
  have hC : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) ↦
      8 * z j + 16 * z i * (if i = j then (1 : ℝ) else 0))
      ((8 : ℝ) • (EuclideanSpace.proj j (𝕜 := ℝ)).toContinuousLinearMap +
        (16 * (if i = j then (1 : ℝ) else 0)) •
          (EuclideanSpace.proj i (𝕜 := ℝ)).toContinuousLinearMap) x := by
    have h1 := (EuclideanSpace.proj j (𝕜 := ℝ)).hasFDerivAt (x := x).const_mul (8 : ℝ)
    have h2 := ((EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt (x := x).const_mul (16 : ℝ)).mul_const
      (if i = j then (1 : ℝ) else 0)
    refine (h1.add h2).congr_fderiv ?_
    ext v; split_ifs <;> simp
  rw [(hC.hasLineDerivAt (e j)).lineDeriv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe]
  change 8 * (e j) j + 16 * (if i = j then 1 else 0) * (e j) i = _
  simp only [e, PiLp.single_apply, ite_true]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma contDiff_grad_biharmonicBarrierFun :
    ContDiff ℝ 2 (gradient biharmonicBarrierFun) := by
  rw [funext gradient_biharmonicBarrierFun]
  exact (contDiff_const.mul (contDiff_const.sub ((contDiff_id (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 5))).inner ℝ (contDiff_id (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 5)))))).smul (contDiff_id (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 5)))

private lemma grad_biharmonicBarrier_inner_test (ψ : 𝓓(unitBall5, ℝ)) :
    ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1
        (biharmonicBarrier : TauCeti.Wkp volume unitBall5 2 2)),
      TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1
        ((TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ :
          TauCeti.Wkp0 volume unitBall5 2 2) : TauCeti.Wkp volume unitBall5 2 2))⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin 5),
        (20 - 28 * ‖x‖ ^ 2) * (ψ : EuclideanSpace ℝ (Fin 5) → ℝ) x := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  let φ := TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitBall5) (p := 2) 2 ψ
  let e : Fin 5 → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let b : OrthonormalBasis (Fin 5) ℝ E := EuclideanSpace.basisFun (Fin 5) ℝ
  have hb_eq : ∀ i : Fin 5, b i = e i := fun i ↦ EuclideanSpace.basisFun_apply (Fin 5) ℝ i
  let w₁ : TauCeti.Wkp volume unitBall5 2 1 := TauCeti.Wkp.lowerOrder 1 biharmonicBarrier.1
  let φ₁ : TauCeti.Wkp volume unitBall5 2 1 := TauCeti.Wkp.lowerOrder 1 φ.1
  have hw₁_ae : (TauCeti.Wkp.value 1 w₁ : E → ℝ) =ᵐ[μ] biharmonicBarrierFun := by
    have h1 := TauCeti.Wkp.value_succ (mu := volume) (Omega := unitBall5) (p := 2) 1
      biharmonicBarrier.1
    rw [← wkp0ValueL2_apply 5 2 unitBall5 biharmonicBarrier] at h1
    exact h1 ▸ wkp0ValueL2_biharmonicBarrier_ae
  have hgw_ae :
      (TauCeti.Wkp.iteratedGradient 0 w₁ : E → E) =ᵐ[μ] gradient biharmonicBarrierFun := by
    have h := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 w₁
      (contDiff_biharmonicBarrierFun.of_le (by simp)).contDiffOn hw₁_ae
    rwa [TauCeti.iteratedGradientChain_zero] at h
  have hφ₁_coe : φ₁ = TauCeti.Wkp.ofTestFunctionₗ 1 ψ := by
    dsimp [φ₁]; rw [TauCeti.Wkp0.coe_ofTestFunctionₗ 2 ψ, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ]
  have hgφ_ae : (TauCeti.Wkp.iteratedGradient 0 φ₁ : E → E) =ᵐ[μ] gradient (ψ : E → ℝ) := by
    rw [hφ₁_coe, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 0 ψ] with x hx
    rwa [TauCeti.iteratedGradientTestFunction_zero] at hx
  have htsupp_gψ : ∀ x ∉ (unitBall5 : Set E), gradient (ψ : E → ℝ) x = 0 := fun x hx ↦ by
    have hev : (ψ : E → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (ψ.tsupport_subset hm)
    have hfd : fderiv ℝ (ψ : E → ℝ) x = 0 := by rw [hev.fderiv_eq]; simp
    rw [gradient, hfd, map_zero]
  have hcont_ψ : ContDiff ℝ ∞ (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
  have hcont_gψ : ContDiff ℝ ∞ (gradient (ψ : E → ℝ)) := by
    simpa only [← TauCeti.iteratedGradientTestFunction_zero] using
      TauCeti.contDiff_iteratedGradientTestFunction ψ 0
  have hline_ψ : ∀ (j : Fin 5) (x : E),
      ⟪b j, gradient (ψ : E → ℝ) x⟫_ℝ = lineDeriv ℝ (ψ : E → ℝ) x (e j) := fun j x ↦ by
    have hdiff : DifferentiableAt ℝ (ψ : E → ℝ) x :=
      (hcont_ψ.differentiable (by simp)).differentiableAt
    have hl := (hdiff.hasFDerivAt.hasLineDerivAt (e j)).lineDeriv
    rw [hb_eq j, hl]
    change ⟪e j, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)⟫_ℝ =
      fderiv ℝ (ψ : E → ℝ) x (e j)
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [L2.inner_def]
  have hae : (fun x : E ↦
      ⟪TauCeti.Wkp.iteratedGradient 0 w₁ x, TauCeti.Wkp.iteratedGradient 0 φ₁ x⟫_ℝ) =ᵐ[μ]
      fun x ↦ ⟪gradient biharmonicBarrierFun x, gradient (ψ : E → ℝ) x⟫_ℝ := by
    filter_upwards [hgw_ae, hgφ_ae] with x hx1 hx2; rw [hx1, hx2]
  rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [htsupp_gψ x hx, inner_zero_right]]
  have hsum_eq : ∀ x : E, ⟪gradient biharmonicBarrierFun x, gradient (ψ : E → ℝ) x⟫_ℝ =
      ∑ j : Fin 5, ⟪gradient biharmonicBarrierFun x, e j⟫_ℝ *
        lineDeriv ℝ (ψ : E → ℝ) x (e j) := fun x ↦ by
    rw [← b.sum_inner_mul_inner (gradient biharmonicBarrierFun x) (gradient (ψ : E → ℝ) x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hline_ψ j x, hb_eq j]
  simp_rw [hsum_eq]
  have hint_j : ∀ j : Fin 5, Integrable (fun x : E ↦
      ⟪gradient biharmonicBarrierFun x, e j⟫_ℝ * lineDeriv ℝ (ψ : E → ℝ) x (e j)) := fun j ↦ by
    have hg : Continuous (fun x : E ↦ ⟪gradient biharmonicBarrierFun x, e j⟫_ℝ) :=
      contDiff_grad_biharmonicBarrierFun.continuous.inner continuous_const
    have hψ' : Continuous (fun x : E ↦ lineDeriv ℝ (ψ : E → ℝ) x (e j)) := by
      simp_rw [← hline_ψ j]
      exact (continuous_const (y := b j)).inner hcont_gψ.continuous
    have hsupp' : HasCompactSupport (fun x : E ↦ lineDeriv ℝ (ψ : E → ℝ) x (e j)) := by
      refine ψ.hasCompactSupport.mono' fun x hx ↦ by_contra fun hnt ↦ hx ?_
      have hev : (ψ : E → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
      have hfd : fderiv ℝ (ψ : E → ℝ) x = 0 := by rw [hev.fderiv_eq]; simp
      have hdiff : DifferentiableAt ℝ (ψ : E → ℝ) x :=
        (hcont_ψ.differentiable (by simp)).differentiableAt
      dsimp only
      rw [(hdiff.hasFDerivAt.hasLineDerivAt (e j)).lineDeriv, hfd]; simp
    exact (hg.mul hψ').integrable_of_hasCompactSupport hsupp'.mul_left
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]
  have hibp_j : ∀ j : Fin 5,
      (∫ x : E, ⟪gradient biharmonicBarrierFun x, e j⟫_ℝ * lineDeriv ℝ (ψ : E → ℝ) x (e j)) =
        ∫ x : E, (4 * (1 - ⟪x, x⟫_ℝ) - 8 * (x j) ^ 2) * (ψ : E → ℝ) x := fun j ↦ by
    have hg_cd : ContDiff ℝ 1 (fun y : E ↦ ⟪gradient biharmonicBarrierFun y, e j⟫_ℝ) :=
      (contDiff_grad_biharmonicBarrierFun.of_le (by simp)).inner ℝ contDiff_const
    rw [integral_mul_lineDeriv_of_hasCompactSupport hg_cd (hcont_ψ.of_le (by simp))
      ψ.hasCompactSupport (e j), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [e]; rw [lineDeriv_grad_coord j x]; ring
  simp_rw [hibp_j]
  have hint_k : ∀ j : Fin 5,
      Integrable (fun x : E ↦ (4 * (1 - ⟪x, x⟫_ℝ) - 8 * (x j) ^ 2) * (ψ : E → ℝ) x) := fun j ↦
    (((continuous_const.mul (continuous_const.sub (continuous_id.inner continuous_id))).sub
      (continuous_const.mul ((EuclideanSpace.proj j (𝕜 := ℝ)).continuous.pow 2))).mul
      hcont_ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  rw [← integral_finsetSum _ fun j _ ↦ hint_k j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Finset.sum_mul]
  have hnorm_sum : ∑ j : Fin 5, (x j) ^ 2 = ‖x‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right x
    have hcoord : ∀ j : Fin 5, ‖⟪b j, x⟫_ℝ‖ ^ 2 = (x j) ^ 2 := fun j ↦ by
      rw [hb_eq j, Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left]; simp
    simpa only [hcoord] using h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hnorm_sum, real_inner_self_eq_norm_sq]
  ring_nf

private lemma hess_biharmonicBarrier_coord_inner_test (ψ : 𝓓(unitBall5, ℝ)) (i : Fin 5) :
    ⟪(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 5))
        (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))))
        (TauCeti.Wkp.iteratedGradient 1
          (biharmonicBarrier : TauCeti.Wkp volume unitBall5 2 2)),
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 5))
        (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))))
        (TauCeti.Wkp.iteratedGradient 1
          ((TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ :
            TauCeti.Wkp0 volume unitBall5 2 2) : TauCeti.Wkp volume unitBall5 2 2))⟫_ℝ =
      ∑ j : Fin 5,
        ∫ x : EuclideanSpace ℝ (Fin 5),
          (8 + 16 * (if i = j then (1 : ℝ) else 0)) * (ψ : EuclideanSpace ℝ (Fin 5) → ℝ) x := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  let φ := TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitBall5) (p := 2) 2 ψ
  let e : Fin 5 → E := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let b : OrthonormalBasis (Fin 5) ℝ E := EuclideanSpace.basisFun (Fin 5) ℝ
  have hb_eq : ∀ k : Fin 5, b k = e k := fun k ↦ EuclideanSpace.basisFun_apply (Fin 5) ℝ k
  have hHw_ae : (TauCeti.Wkp.iteratedGradient 1 biharmonicBarrier.1 : E → E →L[ℝ] E) =ᵐ[μ]
      fderiv ℝ (gradient biharmonicBarrierFun) := by
    have h := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 biharmonicBarrier.1
      (contDiff_biharmonicBarrierFun.of_le (by simp)).contDiffOn
      (wkp0ValueL2_apply 5 2 unitBall5 biharmonicBarrier ▸ wkp0ValueL2_biharmonicBarrier_ae)
    rwa [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero] at h
  have hHφ_ae : (TauCeti.Wkp.iteratedGradient 1 φ.1 : E → E →L[ℝ] E) =ᵐ[μ]
      fderiv ℝ (gradient (ψ : E → ℝ)) := by
    rw [TauCeti.Wkp0.coe_ofTestFunctionₗ 2 ψ, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 1 ψ] with x hx
    rwa [TauCeti.iteratedGradientTestFunction_succ, TauCeti.iteratedGradientTestFunction_zero] at hx
  have htsupp_Hψ : ∀ x ∉ (unitBall5 : Set E), fderiv ℝ (gradient (ψ : E → ℝ)) x = 0 :=
    fun x hx ↦ by
      have hev : (ψ : E → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (ψ.tsupport_subset hm)
      have hevg : gradient (ψ : E → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        have hfd : fderiv ℝ (ψ : E → ℝ) y = 0 := by rw [hy.fderiv_eq]; simp
        rw [gradient, hfd, Pi.zero_apply, map_zero]
      rw [hevg.fderiv_eq]; simp
  have hcont_ψ : ContDiff ℝ ∞ (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
  have hcont_gψ : ContDiff ℝ ∞ (gradient (ψ : E → ℝ)) := by
    simpa only [← TauCeti.iteratedGradientTestFunction_zero] using
      TauCeti.contDiff_iteratedGradientTestFunction ψ 0
  have hline_ψ : ∀ (j : Fin 5) (x : E),
      ⟪b j, gradient (ψ : E → ℝ) x⟫_ℝ = lineDeriv ℝ (ψ : E → ℝ) x (e j) := fun j x ↦ by
    have hdiff : DifferentiableAt ℝ (ψ : E → ℝ) x :=
      (hcont_ψ.differentiable (by simp)).differentiableAt
    have hl := (hdiff.hasFDerivAt.hasLineDerivAt (e j)).lineDeriv
    rw [hb_eq j, hl]
    change ⟪e j, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x)⟫_ℝ =
      fderiv ℝ (ψ : E → ℝ) x (e j)
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hsupp_gψ_coord : ∀ j : Fin 5,
      HasCompactSupport (fun x : E ↦ ⟪gradient (ψ : E → ℝ) x, e j⟫_ℝ) := fun j ↦ by
    have h0 : HasCompactSupport (gradient (ψ : E → ℝ)) := by
      simpa only [← TauCeti.iteratedGradientTestFunction_zero] using
        TauCeti.hasCompactSupport_iteratedGradientTestFunction ψ 0
    exact h0.comp_left (g := fun z : E ↦ ⟪z, e j⟫_ℝ) (inner_zero_left (e j))
  have hline_gψ : ∀ (j : Fin 5) (x : E),
      ⟪b j, fderiv ℝ (gradient (ψ : E → ℝ)) x (e i)⟫_ℝ =
        lineDeriv ℝ (fun y ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) x (e i) := fun j x ↦ by
    have hdiff : DifferentiableAt ℝ (gradient (ψ : E → ℝ)) x :=
      (hcont_gψ.differentiable (by simp)).differentiableAt
    have hcomp := ((innerSL ℝ (e j)).hasFDerivAt (x := gradient (ψ : E → ℝ) x)).comp x
      hdiff.hasFDerivAt
    have hl := (hcomp.hasLineDerivAt (e i)).lineDeriv
    rw [hb_eq j, real_inner_comm]
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def, innerSL_apply_apply,
      real_inner_comm] using hl.symm
  rw [L2.inner_def]
  have hae : (fun x : E ↦
      ⟪((ContinuousLinearMap.apply ℝ E (e i)).compLpL 2 μ
          (TauCeti.Wkp.iteratedGradient 1 biharmonicBarrier.1)) x,
        ((ContinuousLinearMap.apply ℝ E (e i)).compLpL 2 μ
          (TauCeti.Wkp.iteratedGradient 1 φ.1)) x⟫_ℝ) =ᵐ[μ]
      fun x ↦ ⟪fderiv ℝ (gradient biharmonicBarrierFun) x (e i),
        fderiv ℝ (gradient (ψ : E → ℝ)) x (e i)⟫_ℝ := by
    filter_upwards [(ContinuousLinearMap.apply ℝ E (e i)).coeFn_compLpL
        (TauCeti.Wkp.iteratedGradient 1 biharmonicBarrier.1),
      (ContinuousLinearMap.apply ℝ E (e i)).coeFn_compLpL
        (TauCeti.Wkp.iteratedGradient 1 φ.1),
      hHw_ae, hHφ_ae] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2]
    change ⟪TauCeti.Wkp.iteratedGradient 1 biharmonicBarrier.1 x (e i),
      TauCeti.Wkp.iteratedGradient 1 φ.1 x (e i)⟫_ℝ = _
    rw [hx3, hx4]
  rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [htsupp_Hψ x hx, zero_apply, inner_zero_right]]
  have hsum_eq : ∀ x : E,
      ⟪fderiv ℝ (gradient biharmonicBarrierFun) x (e i),
        fderiv ℝ (gradient (ψ : E → ℝ)) x (e i)⟫_ℝ =
      ∑ j : Fin 5, ⟪fderiv ℝ (gradient biharmonicBarrierFun) x (e i), e j⟫_ℝ *
        lineDeriv ℝ (fun y ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) x (e i) := fun x ↦ by
    rw [← b.sum_inner_mul_inner (fderiv ℝ (gradient biharmonicBarrierFun) x (e i))
      (fderiv ℝ (gradient (ψ : E → ℝ)) x (e i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hline_gψ j x, hb_eq j]
  simp_rw [hsum_eq]
  have hint_j : ∀ j : Fin 5, Integrable (fun x : E ↦
      ⟪fderiv ℝ (gradient biharmonicBarrierFun) x (e i), e j⟫_ℝ *
        lineDeriv ℝ (fun y ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) x (e i)) := fun j ↦ by
    have hg : Continuous (fun x : E ↦
        ⟪fderiv ℝ (gradient biharmonicBarrierFun) x (e i), e j⟫_ℝ) :=
      ((contDiff_grad_biharmonicBarrierFun.continuous_fderiv
        (by simp)).clm_apply continuous_const).inner continuous_const
    have hη : Continuous (fun x : E ↦
        lineDeriv ℝ (fun y ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) x (e i)) := by
      simp_rw [← hline_gψ j]
      exact (continuous_const (y := b j)).inner
        ((hcont_gψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hsupp' : HasCompactSupport (fun x : E ↦
        lineDeriv ℝ (fun y ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) x (e i)) := by
      refine (hsupp_gψ_coord j).mono' fun x hx ↦ by_contra fun hnt ↦ hx ?_
      have hev : (fun y ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnt
      have hfd : fderiv ℝ (fun y ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) x = 0 := by
        rw [hev.fderiv_eq]; simp
      have hfun : (fun y : E ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) =
          (innerSL ℝ (e j)) ∘ gradient (ψ : E → ℝ) := funext fun y ↦ real_inner_comm _ _
      have hdiff : DifferentiableAt ℝ (fun y : E ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) x := by
        rw [hfun]
        exact ((innerSL ℝ (e j)).differentiableAt).comp x
          (hcont_gψ.differentiable (by simp)).differentiableAt
      dsimp only
      rw [(hdiff.hasFDerivAt.hasLineDerivAt (e i)).lineDeriv, hfd]; simp
    exact (hg.mul hη).integrable_of_hasCompactSupport hsupp'.mul_left
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg_cd : ContDiff ℝ 1 (fun y : E ↦
      ⟪fderiv ℝ (gradient biharmonicBarrierFun) y (e i), e j⟫_ℝ) :=
    ((contDiff_grad_biharmonicBarrierFun.fderiv_right
      (by norm_num)).clm_apply contDiff_const).inner ℝ contDiff_const
  have hη_cd : ContDiff ℝ 1 (fun y : E ↦ ⟪gradient (ψ : E → ℝ) y, e j⟫_ℝ) :=
    (hcont_gψ.of_le (by simp)).inner ℝ contDiff_const
  rw [integral_mul_lineDeriv_of_hasCompactSupport hg_cd hη_cd (hsupp_gψ_coord j) (e i)]
  have hline1 : (fun z : E ↦ lineDeriv ℝ (fun y ↦
      ⟪fderiv ℝ (gradient biharmonicBarrierFun) y (e i), e j⟫_ℝ) z (e i)) =
      fun z ↦ 8 * z j + 16 * z i * (if i = j then 1 else 0) :=
    funext (lineDeriv_hess_coord i j)
  have hcoord_eq (x : E) : ⟪gradient (ψ : E → ℝ) x, e j⟫_ℝ = lineDeriv ℝ (ψ : E → ℝ) x (e j) := by
    calc ⟪gradient (ψ : E → ℝ) x, e j⟫_ℝ = ⟪e j, gradient (ψ : E → ℝ) x⟫_ℝ := real_inner_comm _ _
      _ = ⟪b j, gradient (ψ : E → ℝ) x⟫_ℝ := by rw [hb_eq j]
      _ = lineDeriv ℝ (ψ : E → ℝ) x (e j) := hline_ψ j x
  have hg2_cd : ContDiff ℝ 1 (fun z : E ↦
      lineDeriv ℝ (fun y ↦ ⟪fderiv ℝ (gradient biharmonicBarrierFun) y (e i), e j⟫_ℝ)
        z (e i)) := by
    rw [hline1]
    exact (contDiff_const.mul (EuclideanSpace.proj j (𝕜 := ℝ)).contDiff).add
      ((contDiff_const.mul (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff).mul contDiff_const)
  simp_rw [hcoord_eq]
  rw [integral_mul_lineDeriv_of_hasCompactSupport hg2_cd
    (hcont_ψ.of_le (by simp)) ψ.hasCompactSupport (e j), neg_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [e]; rw [lineDeriv_hess_coord_twice i j x]

private lemma hess_biharmonicBarrier_inner_test (ψ : 𝓓(unitBall5, ℝ)) :
    ∑ i : Fin 5,
      ⟪(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 5))
          (EuclideanSpace.single i (1 : ℝ))).compLpL 2
          (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))))
          (TauCeti.Wkp.iteratedGradient 1
            (biharmonicBarrier : TauCeti.Wkp volume unitBall5 2 2)),
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 5))
          (EuclideanSpace.single i (1 : ℝ))).compLpL 2
          (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))))
          (TauCeti.Wkp.iteratedGradient 1
            ((TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ :
              TauCeti.Wkp0 volume unitBall5 2 2) : TauCeti.Wkp volume unitBall5 2 2))⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin 5), (280 : ℝ) * (ψ : EuclideanSpace ℝ (Fin 5) → ℝ) x := by
  let E := EuclideanSpace ℝ (Fin 5)
  have hcont_ψ : Continuous (ψ : E → ℝ) := ψ.continuous
  have hint_c : ∀ c : ℝ, Integrable (fun x : E ↦ c * (ψ : E → ℝ) x) := fun c ↦
    (continuous_const.mul hcont_ψ).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  simp_rw [hess_biharmonicBarrier_coord_inner_test ψ]
  have hinner (i : Fin 5) :
      ∑ j : Fin 5, ∫ x : E, (8 + 16 * (if i = j then (1 : ℝ) else 0)) * (ψ : E → ℝ) x =
        ∫ x : E, (∑ j : Fin 5, (8 + 16 * (if i = j then (1 : ℝ) else 0))) *
          (ψ : E → ℝ) x := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦
      hint_c (8 + 16 * if i = j then (1 : ℝ) else 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    hint_c (∑ j : Fin 5, (8 + 16 * if i = j then (1 : ℝ) else 0))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Finset.sum_mul]
  have h280 : ∑ i : Fin 5, ∑ j : Fin 5, (8 + 16 * (if i = j then (1 : ℝ) else 0)) = 280 := by
    norm_num [Fin.sum_univ_five]
  rw [h280]

private lemma biharmonicBarrier_pairing_test (ψ : 𝓓(unitBall5, ℝ)) :
    biharmonicEllipticForm 5 unitBall5 biharmonicBarrier
        (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ) =
      ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
        (300 - 28 * ‖x‖ ^ 2) *
          wkp0ValueL2 5 2 unitBall5
            (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ) x := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  let φ := TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitBall5) (p := 2) 2 ψ
  have hcont_ψ : ContDiff ℝ ∞ (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
  have hint1 : Integrable (fun x : E ↦ (20 - 28 * ‖x‖ ^ 2) * (ψ : E → ℝ) x) :=
    (((continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).mul
      hcont_ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)
  have hint2 : Integrable (fun x : E ↦ (280 : ℝ) * (ψ : E → ℝ) x) :=
    ((continuous_const.mul hcont_ψ.continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left)
  have hψ_val_ae : (wkp0ValueL2 5 2 unitBall5 φ : E → ℝ) =ᵐ[μ] (ψ : E → ℝ) := by
    rw [wkp0ValueL2_apply]
    change (TauCeti.Wkp.value 2 φ.1 : E → ℝ) =ᵐ[μ] (ψ : E → ℝ)
    rw [TauCeti.Wkp0.coe_ofTestFunctionₗ 2 ψ, TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ
  rw [biharmonicEllipticForm_apply, grad_biharmonicBarrier_inner_test ψ,
    hess_biharmonicBarrier_inner_test ψ, ← integral_add hint1 hint2]
  have hback : ∫ x : E, (20 - 28 * ‖x‖ ^ 2) * (ψ : E → ℝ) x + 280 * (ψ : E → ℝ) x =
      ∫ x in (unitBall5 : Set E), (300 - 28 * ‖x‖ ^ 2) * (ψ : E → ℝ) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (unitBall5 : Set E)) fun x hx ↦ by
      have h0 : (ψ : E → ℝ) x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (ψ.tsupport_subset hm)).eq_of_nhds
      rw [h0, mul_zero, mul_zero, add_zero]]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hback]; refine integral_congr_ae ?_
  filter_upwards [hψ_val_ae] with x hx; rw [hx]

private lemma memLp_laplacianBiharmonicBarrier :
    MemLp (fun x : EuclideanSpace ℝ (Fin 5) ↦ (300 - 28 * ‖x‖ ^ 2 : ℝ)) 2
      (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5)))) := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  have _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact unitBall5_bounded.measure_lt_top⟩
  refine MemLp.of_bound
    (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
    (328 : ℝ) ?_
  filter_upwards [ae_restrict_mem unitBall5.isOpen.measurableSet] with x hx
  have hnorm : ‖x‖ < 1 := by
    change x ∈ Metric.ball (0 : E) 1 at hx; rwa [Metric.mem_ball, dist_zero_right] at hx
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [norm_nonneg x]

private noncomputable def laplacianBiharmonicBarrierLp :
    Lp ℝ 2 (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5)))) :=
  memLp_laplacianBiharmonicBarrier.toLp _

/-- Exact weak pairing identity for `biharmonicBarrier`: for every $v \in H_0^2(B(0, 1))$ in
$\mathbb{R}^5$, `biharmonicEllipticForm 5 unitBall5 biharmonicBarrier v =
∫ x in B(0, 1), (300 - 28 * ‖x‖^2) * wkp0ValueL2 5 2 unitBall5 v x`. -/
theorem biharmonicBarrier_pairing (v : TauCeti.Wkp0 volume unitBall5 2 2) :
    biharmonicEllipticForm 5 unitBall5 biharmonicBarrier v =
      ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
        (300 - 28 * ‖x‖ ^ 2) * wkp0ValueL2 5 2 unitBall5 v x := by
  let E := EuclideanSpace ℝ (Fin 5)
  have hfun : (biharmonicEllipticForm 5 unitBall5 biharmonicBarrier :
      TauCeti.Wkp0 volume unitBall5 2 2 → ℝ) =
      (innerSL ℝ laplacianBiharmonicBarrierLp) ∘ (wkp0ValueL2 5 2 unitBall5) := by
    refine (TauCeti.Wkp0.denseRange_ofTestFunctionₗ 2).equalizer
      (biharmonicEllipticForm 5 unitBall5 biharmonicBarrier).continuous
      ((innerSL ℝ laplacianBiharmonicBarrierLp).continuous.comp
        (wkp0ValueL2 5 2 unitBall5).continuous) (funext fun ψ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [biharmonicBarrier_pairing_test ψ, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [memLp_laplacianBiharmonicBarrier.coeFn_toLp] with x hx
    change (300 - 28 * ‖x‖ ^ 2) * _ = ⟪(laplacianBiharmonicBarrierLp : E → ℝ) x, _⟫_ℝ
    dsimp only [laplacianBiharmonicBarrierLp]
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hv := congrFun hfun v
  dsimp only [Function.comp_def, innerSL_apply_apply] at hv
  rw [hv, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [memLp_laplacianBiharmonicBarrier.coeFn_toLp] with x hx
  change ⟪(laplacianBiharmonicBarrierLp : E → ℝ) x, _⟫_ℝ = (300 - 28 * ‖x‖ ^ 2) * _
  dsimp only [laplacianBiharmonicBarrierLp]
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma ellipticForm_eulerLagrange_of_eq {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ a b, pA a b = pA b a) (hnn : ∀ w, 0 ≤ pA w w)
    (u₀ : TauCeti.Wkp0 volume Ω 2 m)
    (heq : firstEigenvalue N m Ω pA 0 * ‖wkp0ValueL2 N m Ω u₀‖ ^ 2 = pA u₀ u₀)
    (v : TauCeti.Wkp0 volume Ω 2 m) :
    pA u₀ v = firstEigenvalue N m Ω pA 0 * ⟪wkp0ValueL2 N m Ω u₀, wkp0ValueL2 N m Ω v⟫_ℝ := by
  let μ₁ : ℝ := firstEigenvalue N m Ω pA 0
  have hQ0_nn : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA 0 w w := fun w ↦ by
    rw [ellipticForm_apply, zero_mul, add_zero]; exact hnn w
  let uL := wkp0ValueL2 N m Ω u₀
  let vL := wkp0ValueL2 N m Ω v
  let g : ℝ → ℝ := fun t ↦
    ellipticForm N m Ω pA 0 (u₀ + t • v) (u₀ + t • v) -
      μ₁ * ‖wkp0ValueL2 N m Ω (u₀ + t • v)‖ ^ 2
  have hg_min : IsLocalMin g 0 := (isMinOn_univ_iff.mpr fun t ↦ by
    have hg0 : g 0 = 0 := by
      dsimp [g, μ₁]
      rw [zero_smul, add_zero, ellipticForm_apply, zero_mul, add_zero, heq, sub_self]
    rw [hg0]; exact sub_nonneg.mpr (firstEigenvalue_mul_norm_sq_le hQ0_nn (u₀ + t • v))).isLocalMin
      Filter.univ_mem
  have hg_eq : g = fun t : ℝ ↦
      (ellipticForm N m Ω pA 0 u₀ u₀ - μ₁ * ‖uL‖ ^ 2) +
        t * (2 * ellipticForm N m Ω pA 0 u₀ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ) +
        t ^ 2 * (ellipticForm N m Ω pA 0 v v - μ₁ * ‖vL‖ ^ 2) := by
    ext t; dsimp [g]
    rw [ellipticForm_add_left, ellipticForm_add_right, ellipticForm_add_right,
      ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_smul_left,
      ellipticForm_smul_right, ellipticForm_symm hpA 0 v u₀, map_add, map_smul,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hder := hg_min.hasDerivAt_eq_zero (show HasDerivAt g
      (2 * ellipticForm N m Ω pA 0 u₀ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ) 0 by
    rw [hg_eq]; exact ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv (by ring))
  rw [ellipticForm_apply, zero_mul, add_zero] at hder
  linarith

/-- Non-eigenfunction strict Rayleigh inequality for `biharmonicBarrier`:
`biharmonicPrincipalEigenvalue 5 unitBall5 * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 <
biharmonicEllipticForm 5 unitBall5 biharmonicBarrier biharmonicBarrier`. -/
theorem biharmonicBarrier_rayleigh_strict :
    biharmonicPrincipalEigenvalue 5 unitBall5 *
        ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 <
      biharmonicEllipticForm 5 unitBall5 biharmonicBarrier biharmonicBarrier := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  let μ₁ : ℝ := biharmonicPrincipalEigenvalue 5 unitBall5
  have hpA_nn : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2,
      0 ≤ biharmonicEllipticForm 5 unitBall5 w w := fun w ↦ by
    rw [biharmonicEllipticForm_apply]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  have hQ0_nn : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2,
      0 ≤ ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 w w := fun w ↦ by
    rw [ellipticForm_apply, zero_mul, add_zero]; exact hpA_nn w
  have hle := firstEigenvalue_mul_norm_sq_le hQ0_nn biharmonicBarrier
  rw [ellipticForm_apply, zero_mul, add_zero, ← biharmonicPrincipalEigenvalue_def] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let uL := wkp0ValueL2 5 2 unitBall5 biharmonicBarrier
  have hel : ∀ v : TauCeti.Wkp0 volume unitBall5 2 2,
      biharmonicEllipticForm 5 unitBall5 biharmonicBarrier v =
        μ₁ * ⟪uL, wkp0ValueL2 5 2 unitBall5 v⟫_ℝ :=
    ellipticForm_eulerLagrange_of_eq (biharmonicEllipticForm_symm 5 unitBall5) hpA_nn
      biharmonicBarrier heq
  let gap (x : E) : ℝ := 300 - 28 * ‖x‖ ^ 2 - μ₁ * (1 - ‖x‖ ^ 2) ^ 2
  have hgap_cont : Continuous gap :=
    (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).sub
      (continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).pow 2))
  have hgap_int : ∀ ψ : 𝓓(unitBall5, ℝ),
      ∫ x in (unitBall5 : Set E), gap x * (ψ : E → ℝ) x = 0 := fun ψ ↦ by
    let φ := TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitBall5) (p := 2) 2 ψ
    have h1 := biharmonicBarrier_pairing φ
    have h2 := hel φ
    have hψ_ae : (wkp0ValueL2 5 2 unitBall5 φ : E → ℝ) =ᵐ[μ] (ψ : E → ℝ) := by
      rw [wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ
    have hleft : ∫ x in (unitBall5 : Set E), (300 - 28 * ‖x‖ ^ 2) * (ψ : E → ℝ) x =
        μ₁ * ∫ x in (unitBall5 : Set E), (1 - ‖x‖ ^ 2) ^ 2 * (ψ : E → ℝ) x := by
      have hlhs : ∫ x in (unitBall5 : Set E), (300 - 28 * ‖x‖ ^ 2) * (ψ : E → ℝ) x =
          biharmonicEllipticForm 5 unitBall5 biharmonicBarrier φ := by
        rw [h1]; exact integral_congr_ae (hψ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hrhs : biharmonicEllipticForm 5 unitBall5 biharmonicBarrier φ =
          μ₁ * ∫ x in (unitBall5 : Set E), (1 - ‖x‖ ^ 2) ^ 2 * (ψ : E → ℝ) x := by
        rw [h2, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [wkp0ValueL2_biharmonicBarrier_ae, hψ_ae] with x hbx hpx
        change ⟪(wkp0ValueL2 5 2 unitBall5 biharmonicBarrier : E → ℝ) x,
          (wkp0ValueL2 5 2 unitBall5 φ : E → ℝ) x⟫_ℝ = (1 - ‖x‖ ^ 2) ^ 2 * (ψ : E → ℝ) x
        rw [hbx, biharmonicBarrierFun_eq_norm_sq, hpx, RCLike.inner_apply, conj_trivial,
          mul_comm ((ψ : E → ℝ) x)]
      exact hlhs.trans hrhs
    have hint1 : Integrable (fun x : E ↦ (300 - 28 * ‖x‖ ^ 2) * (ψ : E → ℝ) x) μ :=
      (((continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).mul
        ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left).integrableOn
    have hint2 : Integrable (fun x : E ↦ μ₁ * ((1 - ‖x‖ ^ 2) ^ 2 * (ψ : E → ℝ) x)) μ :=
      ((continuous_const.mul (((continuous_const.sub (continuous_norm.pow 2)).pow 2).mul
        ψ.continuous)).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.mul_left.mul_left)).integrableOn
    have hsub := integral_sub hint1 hint2
    rw [hleft, ← integral_const_mul, sub_self] at hsub
    rw [← hsub]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp [gap]; ring)
  have hgap_zero : ∀ x₀ ∈ (unitBall5 : Set E), gap x₀ = 0 := fun x₀ hx₀ ↦ by
    by_contra hne
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp unitBall5.isOpen x₀ hx₀
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hgap_cont.continuousAt
      (|gap x₀| / 2) (half_pos (abs_pos.mpr hne))
    let η : ℝ := min (δ / 2) (r₁ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hr₁_pos)
    let χ : ContDiffBump x₀ := ⟨η / 2, η, half_pos hη_pos, half_lt_self hη_pos⟩
    have hχ_supp : tsupport (χ : E → ℝ) ⊆ (unitBall5 : Set E) := by
      rw [χ.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by
        dsimp [χ, η]; exact (min_le_right _ _).trans_lt (half_lt_self hr₁_pos))).trans hr₁_sub
    let ψ : 𝓓(unitBall5, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp⟩
    have hprod_ge : ∀ x : E, dist x x₀ < δ → (gap x₀) ^ 2 / 2 ≤ gap x₀ * gap x := fun x hdist ↦ by
      have hd_gap : |gap x₀ - gap x| ≤ |gap x₀| / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using (hδ hdist).le
      have htri : gap x₀ * (gap x₀ - gap x) ≤ |gap x₀| * (|gap x₀| / 2) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd_gap (abs_nonneg _))
      have hsq : |gap x₀| * (|gap x₀| / 2) = (gap x₀) ^ 2 / 2 := by
        calc |gap x₀| * (|gap x₀| / 2) = |gap x₀| ^ 2 / 2 := by ring
          _ = (gap x₀) ^ 2 / 2 := by rw [sq_abs]
      linarith
    have hint_gap : Integrable (fun x : E ↦ (gap x₀ * gap x) * (ψ : E → ℝ) x) μ :=
      ((continuous_const.mul hgap_cont).mul ψ.continuous |>.integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_left).integrableOn
    have hnonneg : ∀ x : E, 0 ≤ (gap x₀ * gap x) * (ψ : E → ℝ) x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall x₀ η
      · have hdist : dist x x₀ < δ := (Metric.mem_closedBall.mp hx).trans_lt
          ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
        exact mul_nonneg (le_trans (by positivity) (hprod_ge x hdist)) (χ.nonneg' x)
      · rw [show (ψ : E → ℝ) x = 0 from χ.zero_of_le_dist (not_le.mp fun hm ↦ hx hm).le, mul_zero]
    let B₀ : Set E := Metric.ball x₀ (η / 2)
    have hB₀_sub : B₀ ⊆ (unitBall5 : Set E) := Metric.ball_subset_closedBall.trans <|
      (Metric.closedBall_subset_closedBall (half_le_self hη_pos.le)).trans <|
        by rw [← χ.tsupport_eq]; exact hχ_supp
    have hB₀_lt : volume B₀ ≠ ⊤ :=
      (Metric.isBounded_ball (x := x₀) (r := η / 2)).measure_lt_top.ne
    have hint_B₀ : IntegrableOn (fun _ : E ↦ (gap x₀) ^ 2 / 2) B₀ μ := integrableOn_const
      (hs := by rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_self_of_subset_left hB₀_sub]; exact hB₀_lt)
    have hge_B₀ : ∀ x ∈ B₀, (gap x₀) ^ 2 / 2 ≤ (gap x₀ * gap x) * (ψ : E → ℝ) x := fun x hx ↦ by
      have hx_cb : x ∈ Metric.closedBall x₀ (η / 2) := Metric.ball_subset_closedBall hx
      have hdist : dist x x₀ < δ := (Metric.mem_closedBall.mp hx_cb).trans_lt
        ((half_le_self hη_pos.le).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos)))
      rw [show (ψ : E → ℝ) x = 1 from χ.one_of_mem_closedBall hx_cb, mul_one]
      exact hprod_ge x hdist
    have hzero_int : ∫ x in (unitBall5 : Set E), (gap x₀ * gap x) * (ψ : E → ℝ) x = 0 := by
      have heq : (fun x : E ↦ (gap x₀ * gap x) * (ψ : E → ℝ) x) =
          fun x ↦ gap x₀ * (gap x * (ψ : E → ℝ) x) := funext fun x ↦ by ring
      rw [heq, integral_const_mul, hgap_int ψ, mul_zero]
    have hset_le : ∫ x in B₀, (gap x₀) ^ 2 / 2 ∂μ ≤
        ∫ x in (unitBall5 : Set E), (gap x₀ * gap x) * (ψ : E → ℝ) x :=
      (setIntegral_mono_on hint_B₀ hint_gap.integrableOn
        Metric.isOpen_ball.measurableSet hge_B₀).trans
        (setIntegral_le_integral hint_gap (Filter.Eventually.of_forall hnonneg))
    have hvol_pos : 0 < μ.real B₀ := ENNReal.toReal_pos
      (by rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
            inter_eq_self_of_subset_left hB₀_sub]
          exact Metric.isOpen_ball.measure_ne_zero volume
            (Metric.nonempty_ball.mpr (half_pos hη_pos)))
      (by rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
            inter_eq_self_of_subset_left hB₀_sub]; exact hB₀_lt)
    rw [setIntegral_const, smul_eq_mul, hzero_int] at hset_le
    linarith [mul_pos hvol_pos (div_pos (sq_pos_of_ne_zero hne) two_pos : 0 < (gap x₀) ^ 2 / 2)]
  have h0 : gap 0 = 0 := hgap_zero 0 (Metric.mem_ball_self zero_lt_one)
  let x₁ : E := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hx₁_norm : ‖x₁‖ ^ 2 = 1 / 4 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp; norm_num
  have h1 : gap x₁ = 0 := hgap_zero x₁ (by
    change x₁ ∈ Metric.ball (0 : E) 1; rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg x₁, hx₁_norm])
  dsimp [gap] at h0 h1
  rw [norm_zero] at h0; norm_num at h0
  rw [hx₁_norm] at h1; norm_num at h1
  linarith

end FiveDimBarrier

end Papers.arxiv_2507_20257

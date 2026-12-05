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

public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Papers.arxiv_2507_20257.AutonomousEnergy
public import Papers.arxiv_2507_20257.Comparison
public import Papers.arxiv_2507_20257.PullbackAttractor

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Concrete Parabolic Models on Euclidean Unit Balls

Joint intended-domain non-vacuity models under standard Lean axioms for Section 2 of
`arXiv:2507.20257v1` (`NODEA_FB_SSG_25.tex`):
- `exists_concrete_dirichlet_mild_comparison` (Section 2.1, Theorem 2.5) on
  $B(0, 1) \subset \mathbb{R}^3$.
- `exists_concrete_biharmonic_nonautonomous_equilibrium` (Section 2.2, Theorem 2.7) on
  $B(0, 1) \subset \mathbb{R}^5$.

## Main declarations

- `Papers.arxiv_2507_20257.exists_concrete_dirichlet_mild_comparison`: joint non-vacuity
  witness for Section 2.1 (`firstTheo_of_global_lipschitz`, Theorem 2.5) on
  $B(0, 1) \subset \mathbb{R}^3$.
- `Papers.arxiv_2507_20257.exists_concrete_biharmonic_nonautonomous_equilibrium`: joint
  non-vacuity witness for Section 2.2 (`existsUnique_pullbackAttractor_restrict_X1Plus`,
  `exists_nonautonomousEquilibrium_of_comparison`, Theorem 2.7) on $B(0, 1) \subset \mathbb{R}^5$.

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 2.1, Theorem 2.5: `exists_concrete_dirichlet_mild_comparison`.
- Section 2.2, Definition 2.6 and Theorem 2.7:
  `exists_concrete_biharmonic_nonautonomous_equilibrium`.

## Formalization Notes

See `README.md#formalization-notes` for why Section 2.1 (`N > 2m`) uses globally Lipschitz
bounding nonlinearities without $H_0^m(\Omega) \hookrightarrow L^\infty(\Omega)$ and why Section 2.2
supplies the ambient compact pullback attractor explicitly.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Concrete 3D Dirichlet heat-semigroup nonlocal mild comparison (Theorem 2.5) -/

section DirichletComparisonModel

private noncomputable def dirichletGradForm {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] ℝ :=
  let gL := (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Ω) (p := 2) 0).comp
    (TauCeti.wkp0Submodule volume Ω 2 1).toSubmodule.subtypeL
  (innerSL ℝ).bilinearComp gL gL

private lemma dirichletGradForm_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u v : TauCeti.Wkp0 volume Ω 2 1) :
    dirichletGradForm Ω u v =
      ⟪TauCeti.Wkp.iteratedGradient 0 (u : TauCeti.Wkp volume Ω 2 1),
        TauCeti.Wkp.iteratedGradient 0 (v : TauCeti.Wkp volume Ω 2 1)⟫_ℝ := by
  rw [dirichletGradForm, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  congr 1 <;> exact TauCeti.Wkp.iteratedGradientL_apply 0 _

private lemma ellipticForm_dirichletGradForm_diag {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (w : TauCeti.Wkp0 volume Ω 2 1) :
    ellipticForm N 1 Ω (dirichletGradForm Ω) 1 w w = ‖w‖ ^ 2 := by
  rw [ellipticForm_apply, dirichletGradForm_apply, one_mul, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, wkp0ValueL2_apply, TauCeti.Wkp.value_succ,
    TauCeti.Wkp.value_zero, add_comm,
    ← TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (w : TauCeti.Wkp volume Ω 2 1)]; rfl

/-- Weak Euler–Lagrange equation for any normalized minimizer $e_1$ achieving
`firstEigenvalue N m Ω pA lam₀`. -/
theorem eulerLagrange_of_firstEigenvalue {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ w₁ w₂, pA w₁ w₂ = pA w₂ w₁) {lam₀ : ℝ}
    (hQ_nn : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA lam₀ w w)
    {e₁ : TauCeti.Wkp0 volume Ω 2 m} (he₁_norm : ‖wkp0ValueL2 N m Ω e₁‖ = 1)
    (he₁_val : ellipticForm N m Ω pA lam₀ e₁ e₁ = firstEigenvalue N m Ω pA lam₀)
    (v : TauCeti.Wkp0 volume Ω 2 m) :
    ellipticForm N m Ω pA lam₀ e₁ v =
      firstEigenvalue N m Ω pA lam₀ * ⟪wkp0ValueL2 N m Ω e₁, wkp0ValueL2 N m Ω v⟫_ℝ := by
  let μ₁ := firstEigenvalue N m Ω pA lam₀
  let uL := wkp0ValueL2 N m Ω e₁; let vL := wkp0ValueL2 N m Ω v
  let g : ℝ → ℝ := fun t ↦ ellipticForm N m Ω pA lam₀ (e₁ + t • v) (e₁ + t • v) -
    μ₁ * ‖wkp0ValueL2 N m Ω (e₁ + t • v)‖ ^ 2
  have hg_min : IsLocalMin g 0 := (isMinOn_univ_iff.mpr fun t ↦ by
    have hg0 : g 0 = 0 := by
      dsimp [g, μ₁]; rw [zero_smul, add_zero, he₁_val, he₁_norm, one_pow, mul_one, sub_self]
    rw [hg0]; exact sub_nonneg.mpr (firstEigenvalue_mul_norm_sq_le hQ_nn (e₁ + t • v))).isLocalMin
      univ_mem
  have hg_eq : g = fun t : ℝ ↦ (ellipticForm N m Ω pA lam₀ e₁ e₁ - μ₁ * ‖uL‖ ^ 2) +
      t * (2 * ellipticForm N m Ω pA lam₀ e₁ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ) +
      t ^ 2 * (ellipticForm N m Ω pA lam₀ v v - μ₁ * ‖vL‖ ^ 2) := by
    ext t; dsimp [g]
    rw [ellipticForm_add_left, ellipticForm_add_right, ellipticForm_add_right,
      ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_smul_left,
      ellipticForm_smul_right, ellipticForm_symm hpA lam₀ v e₁, map_add, map_smul,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
  linarith [hg_min.hasDerivAt_eq_zero (show HasDerivAt g
      (2 * ellipticForm N m Ω pA lam₀ e₁ v - 2 * μ₁ * ⟪uL, vL⟫_ℝ) 0 by
    rw [hg_eq]; exact ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv (by ring))]

private noncomputable def toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) : TauCeti.W1p volume Ω 2 := (u : TauCeti.Wkp volume Ω 2 1)

private lemma toW1p_mem {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) : toW1p u ∈ TauCeti.w1p0Submodule volume Ω 2 := by
  have h : (u : TauCeti.Wkp volume Ω 2 1) ∈ TauCeti.wkp0Submodule volume Ω 2 1 := u.2
  rwa [TauCeti.wkp0Submodule_one] at h

private noncomputable def wkp0OfW1pMem {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w : TauCeti.W1p volume Ω 2} (hw : w ∈ TauCeti.w1p0Submodule volume Ω 2) :
    TauCeti.Wkp0 volume Ω 2 1 :=
  ⟨w, by
    have hmem : (w : TauCeti.Wkp volume Ω 2 1) ∈ TauCeti.wkp0Submodule volume Ω 2 1 := by
      rwa [TauCeti.wkp0Submodule_one]
    exact hmem⟩

private lemma exists_pos_dirichletEigenfunction {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∃ e₁ : TauCeti.Wkp0 volume Ω 2 1, 0 < e₁ ∧ ‖wkp0ValueL2 N 1 Ω e₁‖ = 1 ∧
      1 ≤ firstEigenvalue N 1 Ω (dirichletGradForm Ω) 1 ∧
      ∀ v : TauCeti.Wkp0 volume Ω 2 1, ellipticForm N 1 Ω (dirichletGradForm Ω) 1 e₁ v =
        firstEigenvalue N 1 Ω (dirichletGradForm Ω) 1 *
          ⟪wkp0ValueL2 N 1 Ω e₁, wkp0ValueL2 N 1 Ω v⟫_ℝ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 1,
      (1 : ℝ) * ‖w‖ ^ 2 ≤ ellipticForm N 1 Ω (dirichletGradForm Ω) 1 w w := fun w ↦ by
    rw [one_mul, ellipticForm_dirichletGradForm_diag]
  obtain ⟨φ₁, hφ₁_norm, -, hφ₁_val, -⟩ := exists_firstEigenfunction (m := 1) le_rfl hΩ_bdd hΩ_ne
    (fun u v ↦ by rw [dirichletGradForm_apply, dirichletGradForm_apply, real_inner_comm])
    zero_lt_one hcoerc
  have hμ₁_ge : 1 ≤ firstEigenvalue N 1 Ω (dirichletGradForm Ω) 1 := by
    have hd := hφ₁_val
    rw [ellipticForm_apply, dirichletGradForm_apply, one_mul, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hφ₁_norm, one_pow] at hd
    linarith [sq_nonneg ‖TauCeti.Wkp.iteratedGradient 0 (φ₁ : TauCeti.Wkp volume Ω 2 1)‖]
  let φ₁W := toW1p φ₁
  let e₁W := TauCeti.W1p.abs (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top φ₁W
  let e₁ : TauCeti.Wkp0 volume Ω 2 1 := wkp0OfW1pMem
    (TauCeti.W1p.abs_mem_w1p0Submodule ENNReal.ofNat_ne_top (toW1p_mem φ₁))
  have he₁_val_ae : (wkp0ValueL2 N 1 Ω e₁ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
      fun x ↦ |wkp0ValueL2 N 1 Ω φ₁ x| := by
    have he₁W_val : wkp0ValueL2 N 1 Ω e₁ = TauCeti.W1p.value e₁W := by
      rw [wkp0ValueL2_apply]
      exact TauCeti.Wkp.value_one (e₁ : TauCeti.Wkp volume Ω 2 1)
    have hφ₁W_val : wkp0ValueL2 N 1 Ω φ₁ = TauCeti.W1p.value φ₁W := by
      rw [wkp0ValueL2_apply]
      exact TauCeti.Wkp.value_one (φ₁ : TauCeti.Wkp volume Ω 2 1)
    rw [he₁W_val, hφ₁W_val]
    exact TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top φ₁W
  have he₁_nn : 0 ≤ e₁ := wkp0ValueL2_nonneg_iff.mpr <| (Lp.coeFn_nonneg _).mp <| by
    filter_upwards [he₁_val_ae] with x hxe
    change 0 ≤ wkp0ValueL2 N 1 Ω e₁ x; rw [hxe]; exact abs_nonneg _
  have hl2_sq (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ :=
    (real_inner_self_eq_norm_sq g).symm.trans <|
      (L2.inner_def g g).trans (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq]))
  have he₁_norm : ‖wkp0ValueL2 N 1 Ω e₁‖ = 1 := by
    have hsq : ‖wkp0ValueL2 N 1 Ω e₁‖ ^ 2 = 1 := by
      rw [hl2_sq, integral_congr_ae (he₁_val_ae.mono fun x hx ↦
        (congrArg (· ^ 2) hx).trans (sq_abs _)), ← hl2_sq, hφ₁_norm, one_pow]
    nlinarith [norm_nonneg (wkp0ValueL2 N 1 Ω e₁)]
  have he₁_pos : 0 < e₁ := lt_of_le_of_ne he₁_nn fun h0 ↦ by
    have h0' : ‖wkp0ValueL2 N 1 Ω e₁‖ = 0 := by rw [← h0, map_zero, norm_zero]
    linarith
  have he₁_diag : ellipticForm N 1 Ω (dirichletGradForm Ω) 1 e₁ e₁ =
      firstEigenvalue N 1 Ω (dirichletGradForm Ω) 1 := by
    rw [ellipticForm_dirichletGradForm_diag, ← hφ₁_val, ellipticForm_dirichletGradForm_diag]
    have hnorm : ‖e₁‖ = ‖φ₁‖ := by
      change ‖(e₁W : TauCeti.Wkp volume Ω 2 1)‖ = ‖(φ₁W : TauCeti.Wkp volume Ω 2 1)‖
      exact TauCeti.W1p.norm_abs ENNReal.ofNat_ne_top φ₁W
    rw [hnorm]
  exact ⟨e₁, he₁_pos, he₁_norm, hμ₁_ge, eulerLagrange_of_firstEigenvalue
    (fun u v ↦ by rw [dirichletGradForm_apply, dirichletGradForm_apply, real_inner_comm])
    (fun w ↦ (mul_nonneg zero_le_one (sq_nonneg ‖w‖)).trans (hcoerc w)) he₁_norm he₁_diag⟩

/-- Action of the Dirichlet heat semigroup `TauCeti.PDE.dirichletSemigroupL2 Ω` on any weak
$H_0^1(\Omega)$ eigenfunction $u$ with
$\langle \nabla u, \nabla v \rangle = \kappa \langle u, v \rangle$. -/
theorem dirichletSemigroupL2_eigenfunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) {u : TauCeti.W1p0 volume Ω 2} {κ : ℝ}
    (hu_eig : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ * ⟪TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) (t : ℝ≥0) :
    TauCeti.PDE.dirichletSemigroupL2 Ω t (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)) =
      Real.exp (-(t : ℝ) * κ) • TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) := by
  let b := TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
  have hresW : u = TauCeti.PDE.dirichletResolventW1p0 Ω one_pos ((1 + κ) • b) := by
    refine TauCeti.PDE.eq_dirichletResolventW1p0 Ω one_pos fun v ↦ ?_
    rw [TauCeti.PDE.dirichletForm_apply, hu_eig v, one_mul, real_inner_smul_left]
    change κ * ⟪b, _⟫_ℝ + ⟪b, _⟫_ℝ = _; ring
  have hres : TauCeti.PDE.dirichletResolventL2 Ω one_pos ((1 + κ) • b) = b := by
    rw [TauCeti.PDE.dirichletResolventL2_apply, ← hresW]
  let S := (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
  have hb_lap : b ∈ (TauCeti.PDE.dirichletLaplacianL2 Ω).domain :=
    hres ▸ TauCeti.PDE.dirichletResolventL2_mem_domain Ω _
  have hb_dom : b ∈ S.domain := by
    rw [← S.generator_domain, TauCeti.PDE.dirichletSemigroupL2_generator_eq]; exact hb_lap
  have hgen : S.generator ⟨b, by rw [S.generator_domain]; exact hb_dom⟩ = (-κ) • b := by
    rw [LinearPMap.congr_fun (TauCeti.PDE.dirichletSemigroupL2_generator_eq Ω) _ hb_lap,
      show (⟨b, hb_lap⟩ : (TauCeti.PDE.dirichletLaplacianL2 Ω).domain) =
        ⟨_, TauCeti.PDE.dirichletResolventL2_mem_domain Ω _⟩ from Subtype.ext hres.symm,
      TauCeti.PDE.dirichletLaplacianL2_apply_resolvent_one, hres]
    nth_rw 1 [← one_smul ℝ b]; rw [← sub_smul]; congr 1; ring
  have hF_const : Real.exp ((t : ℝ) * κ) • S.realOperator (t : ℝ) b =
      Real.exp (0 * κ) • S.realOperator 0 b := constant_of_has_deriv_right_zero
    ((Continuous.continuousOn (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (s * κ)))).smul
      ((S.realOperator_continuousOn_Ici b).mono Icc_subset_Ici_self))
    (fun s hs ↦ ((((hasDerivAt_id' s).mul_const κ).congr_deriv
      (one_mul κ)).exp.congr_deriv (mul_comm _ _)).hasDerivWithinAt.smul
        (by have h := S.realOperator_hasDerivWithinAt_map_generator ⟨b, hb_dom⟩ hs.1
            rwa [hgen, map_smul] at h) |>.congr_deriv (by
      rw [smul_smul, ← add_smul,
        show Real.exp (s * κ) * -κ + κ * Real.exp (s * κ) = 0 by ring, zero_smul]))
    (t : ℝ) (right_mem_Icc.mpr t.coe_nonneg)
  rw [zero_mul, Real.exp_zero, one_smul, S.realOperator_zero_apply, S.realOperator_coe,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] at hF_const
  change TauCeti.PDE.dirichletSemigroupL2 Ω t b = Real.exp (-(t : ℝ) * κ) • b
  rw [← one_smul ℝ (TauCeti.PDE.dirichletSemigroupL2 Ω t b), ← Real.exp_zero,
    ← neg_add_cancel ((t : ℝ) * κ), Real.exp_add, mul_smul, hF_const, neg_mul]

private lemma dirichletGradForm_eq_inner_gradient {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (u v : TauCeti.Wkp0 volume Ω 2 1) :
    dirichletGradForm Ω u v =
      ⟪TauCeti.W1p.gradient (toW1p u), TauCeti.W1p.gradient (toW1p v)⟫_ℝ := by
  rw [dirichletGradForm_apply]
  exact congrArg₂ (⟪·, ·⟫_ℝ) (TauCeti.Wkp.iteratedGradient_zero _)
    (TauCeti.Wkp.iteratedGradient_zero _)

private lemma value_toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) :
    wkp0ValueL2 N 1 Ω u = TauCeti.W1p.value (toW1p u) := by
  rw [wkp0ValueL2_apply]; exact TauCeti.Wkp.value_one (u : TauCeti.Wkp volume Ω 2 1)

private lemma toW1p_wkp0OfW1pMem {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w : TauCeti.W1p volume Ω 2} (hw : w ∈ TauCeti.w1p0Submodule volume Ω 2) :
    toW1p (wkp0OfW1pMem hw) = w := rfl

private lemma dirichletSemigroupL2_wkp0_eigenfunction {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {e₁ : TauCeti.Wkp0 volume Ω 2 1} {μ₁ : ℝ}
    (he₁_eig : ∀ v : TauCeti.Wkp0 volume Ω 2 1,
      ellipticForm N 1 Ω (dirichletGradForm Ω) 1 e₁ v =
        μ₁ * ⟪wkp0ValueL2 N 1 Ω e₁, wkp0ValueL2 N 1 Ω v⟫_ℝ) (t : ℝ≥0) :
    TauCeti.PDE.dirichletSemigroupL2 Ω t (wkp0ValueL2 N 1 Ω e₁) =
      Real.exp (-(t : ℝ) * (μ₁ - 1)) • wkp0ValueL2 N 1 Ω e₁ := by
  let e₁W := toW1p e₁
  have hval : TauCeti.W1p.value ((⟨e₁W, toW1p_mem e₁⟩ : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) = wkp0ValueL2 N 1 Ω e₁ := (value_toW1p e₁).symm
  rw [← hval]; refine dirichletSemigroupL2_eigenfunction Ω (fun v ↦ ?_) t
  have hv := he₁_eig (wkp0OfW1pMem v.2)
  rw [ellipticForm_apply, dirichletGradForm_eq_inner_gradient, one_mul,
    value_toW1p, value_toW1p, toW1p_wkp0OfW1pMem] at hv
  change ⟪TauCeti.W1p.gradient e₁W, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
    ⟪TauCeti.W1p.value e₁W, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
    μ₁ * ⟪TauCeti.W1p.value e₁W, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ at hv
  linarith

/-- An exponential curve $t \mapsto c_0 e^{-(\mu_1 - \beta)(t - t_0)} e_1$ along an
eigenmode $e_1$ of $S_{\mathrm{lin}}$ solves the embedded mild equation for any forcing
matching $\beta u(t)$ on $[t_0, t_1]$. -/
theorem isEmbeddedMildSolutionOn_eigen_exp {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {e₁ : TauCeti.Wkp0 volume Ω 2 m} {μ₁ : ℝ}
    (hS_eig : ∀ t : ℝ, 0 ≤ t →
      S_lin.realOperator t (wkp0ValueL2 N m Ω e₁) = Real.exp (-μ₁ * t) • wkp0ValueL2 N m Ω e₁)
    {g : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))} {t₀ t₁ c₀ β : ℝ}
    (hg_on : ∀ t ∈ Icc t₀ t₁,
      g t ((c₀ * Real.exp (-(μ₁ - β) * (t - t₀))) • e₁) =
        β • wkp0ValueL2 N m Ω ((c₀ * Real.exp (-(μ₁ - β) * (t - t₀))) • e₁)) :
    Analysis.Semigroups.IsEmbeddedMildSolutionOn S_lin (wkp0ValueL2 N m Ω) g t₀ t₁
      (fun t ↦ (c₀ * Real.exp (-(μ₁ - β) * (t - t₀))) • e₁) := by
  let z : ℝ → TauCeti.Wkp0 volume Ω 2 m := fun t ↦ (c₀ * Real.exp (-(μ₁ - β) * (t - t₀))) • e₁
  have hz_cont : Continuous z := (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const)))).smul continuous_const
  rw [Analysis.Semigroups.isEmbeddedMildSolutionOn_iff]
  refine ⟨inferInstance, hz_cont.continuousOn, ((continuous_const (y := β)).smul
    ((wkp0ValueL2 N m Ω).continuous.comp hz_cont)).continuousOn.congr hg_on, fun t ht ↦ ?_⟩
  have hhom : S_lin.realOperator (t - t₀) (wkp0ValueL2 N m Ω (z t₀)) =
      (c₀ * Real.exp (-μ₁ * (t - t₀))) • wkp0ValueL2 N m Ω e₁ := by
    dsimp [z]; rw [sub_self, mul_zero, Real.exp_zero, mul_one, map_smul, map_smul,
      hS_eig (t - t₀) (sub_nonneg.mpr ht.1), smul_smul]
  have hint_fn : EqOn (fun ξ ↦ S_lin.realOperator (t - ξ) (g ξ (z ξ)))
      (fun ξ ↦ (β * Real.exp (β * (ξ - t₀))) •
        ((c₀ * Real.exp (-μ₁ * (t - t₀))) • wkp0ValueL2 N m Ω e₁)) (Ioc t₀ t) :=
    fun ξ hξ ↦ by
      dsimp only [z]; rw [hg_on ξ ⟨hξ.1.le, hξ.2.trans ht.2⟩, map_smul, map_smul, map_smul,
        hS_eig (t - ξ) (sub_nonneg.mpr hξ.2), smul_smul, smul_smul, smul_smul]; congr 1
      calc β * (c₀ * Real.exp (-(μ₁ - β) * (ξ - t₀))) * Real.exp (-μ₁ * (t - ξ))
          = (c₀ * β) * (Real.exp (-(μ₁ - β) * (ξ - t₀)) * Real.exp (-μ₁ * (t - ξ))) := by ring
        _ = (c₀ * β) * Real.exp (-(μ₁ - β) * (ξ - t₀) + -μ₁ * (t - ξ)) := by
            rw [Real.exp_add]
        _ = (c₀ * β) * Real.exp (β * (ξ - t₀) + -μ₁ * (t - t₀)) := by congr 2; ring
        _ = (β * Real.exp (β * (ξ - t₀))) * (c₀ * Real.exp (-μ₁ * (t - t₀))) := by
            rw [Real.exp_add]; ring
  have hint_scalar :
      ∫ ξ in Ioc t₀ t, β * Real.exp (β * (ξ - t₀)) = Real.exp (β * (t - t₀)) - 1 := by
    rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ξ : ℝ ↦ Real.exp (β * (ξ - t₀)))
      (f' := fun ξ : ℝ ↦ β * Real.exp (β * (ξ - t₀)))
      (fun ξ _ ↦ ((((hasDerivAt_id ξ).sub_const t₀).const_mul β).congr_deriv
        (mul_one β)).exp.congr_deriv (mul_comm _ _))
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable t₀ t),
      sub_self, mul_zero, Real.exp_zero]
  rw [hhom, setIntegral_congr_fun measurableSet_Ioc hint_fn, _root_.integral_smul_const,
    hint_scalar, smul_smul, ← add_smul, map_smul]
  congr 1; rw [← one_add_mul, add_sub_cancel, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma smul_mono_wkp0 {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {ψ : TauCeti.Wkp0 volume Ω 2 m} (hψ : 0 ≤ ψ) {a b : ℝ} (hab : a ≤ b) : a • ψ ≤ b • ψ := by
  rw [wkp0ValueL2_le_iff, map_smul, map_smul]
  exact smul_le_smul_of_nonneg_right hab (wkp0ValueL2_nonneg_iff.mp hψ)

private lemma dirichlet_mild_comparison_aux {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ (S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (pA : TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] ℝ)
      (a : ℝ → ℝ → ℝ) (φInv f₀ f₁ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ)
      (fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 1 →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
      (gAux1L2 gAux0L2 : TauCeti.Wkp0 volume Ω 2 1 →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
      (u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 1) (z₁ w z₀ : ℝ → TauCeti.Wkp0 volume Ω 2 1)
      (a₀ a₁ b₀ b₁ K : ℝ),
      S_lin.IsPositive ∧ 0 < a₀ ∧ a₀ < a₁ ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 ≤ K ∧
      (∀ r : ℝ, ∀ u : TauCeti.Wkp0 volume Ω 2 1,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          fL2 r u x = f x r (wkp0ValueL2 N 1 Ω u x)) ∧
      (∀ u : TauCeti.Wkp0 volume Ω 2 1,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          gAux1L2 u x = min ((b₀ / a₁) * f₀ (wkp0ValueL2 N 1 Ω u x))
            ((b₀ / a₀) * f₀ (wkp0ValueL2 N 1 Ω u x))) ∧
      (∀ u : TauCeti.Wkp0 volume Ω 2 1,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          gAux0L2 u x = max ((b₁ / a₁) * f₁ (wkp0ValueL2 N 1 Ω u x))
            ((b₁ / a₀) * f₁ (wkp0ValueL2 N 1 Ω u x))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : TauCeti.Wkp0 volume Ω 2 1,
        a₀ ≤ a (ellipticForm N 1 Ω pA 1 u u) t ∧ a (ellipticForm N 1 Ω pA 1 u u) t ≤ a₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y : ℝ,
        b₀ * f₀ y ≤ f x (φInv t) y ∧ f x (φInv t) y ≤ b₁ * f₁ y) ∧
      (∀ y₁ y₂ : ℝ, |f₀ y₁ - f₀ y₂| ≤ K * |y₁ - y₂|) ∧
      (∀ y₁ y₂ : ℝ, |f₁ y₁ - f₁ y₂| ≤ K * |y₁ - y₂|) ∧
      (∃ s₁ s₂ t : ℝ, a s₁ t ≠ a s₂ t) ∧ (∃ t₁ t₂ s : ℝ, a s t₁ ≠ a s t₂) ∧
      (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∃ r y : ℝ, f x r y ≠ 0) ∧
      Function.Bijective (kirchhoffTimeScale N 1 Ω pA 1 a w) ∧
      (∀ t : ℝ, φInv (kirchhoffTimeScale N 1 Ω pA 1 a w t) = t ∧
        kirchhoffTimeScale N 1 Ω pA 1 a w (φInv t) = t) ∧
      0 < u₀ ∧ u₀ ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₀ ≠ u₁ ∧ u₁ ≠ u₂ ∧
      IsAuxMildSolution N 1 Ω S_lin gAux1L2 1 z₁ ∧ z₁ 0 = u₀ ∧
      IsRescaledNonlocalMildSolution N 1 Ω S_lin pA 1 a φInv fL2 0 1 w ∧ w 0 = u₁ ∧
      IsAuxMildSolution N 1 Ω S_lin gAux0L2 1 z₀ ∧ z₀ 0 = u₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < z₁ t ∧ z₁ t ≤ w t ∧ w t ≤ z₀ t := by
  obtain ⟨e₁, he₁_pos, he₁_norm, hμ₁_ge, he₁_eig⟩ :=
    exists_pos_dirichletEigenfunction hΩ_bdd ⟨x₀, hx₀⟩
  let pA := dirichletGradForm Ω; let μ₁ := firstEigenvalue N 1 Ω pA 1
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le zero_lt_one hμ₁_ge
  let S_lin := (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.expShift 1
  have hS_pos := TauCeti.Semigroups.StronglyContinuousSemigroup.IsPositive.expShift
    (fun t f hf ↦ TauCeti.PDE.dirichletSemigroupL2_nonneg Ω t hf) 1
  have hS_eig : ∀ t : ℝ, 0 ≤ t → S_lin.realOperator t (wkp0ValueL2 N 1 Ω e₁) =
      Real.exp (-μ₁ * t) • wkp0ValueL2 N 1 Ω e₁ := fun t ht ↦ by
    dsimp [S_lin]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg
      _ 1 t ht, ← Real.coe_toNNReal t ht,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe]
    change Real.exp (-(1 * (t.toNNReal : ℝ))) •
      TauCeti.PDE.dirichletSemigroupL2 Ω t.toNNReal (wkp0ValueL2 N 1 Ω e₁) = _
    rw [dirichletSemigroupL2_wkp0_eigenfunction he₁_eig t.toNNReal, smul_smul, ← Real.exp_add]
    congr 2; ring
  let a : ℝ → ℝ → ℝ := fun q t ↦ 1 + ((1 + Real.sin t) / 2) * (|q| / (1 + |q|))
  have ha_bounds : ∀ q t : ℝ, 1 ≤ a q t ∧ a q t ≤ 2 := fun q t ↦ by
    have hq0 : 0 ≤ |q| / (1 + |q|) := div_nonneg (abs_nonneg q) (by positivity)
    have hq1 : |q| / (1 + |q|) ≤ 1 := div_le_one_of_le₀ (by linarith [abs_nonneg q]) (by positivity)
    have hs : 0 ≤ (1 + Real.sin t) / 2 := by linarith [Real.neg_one_le_sin t]
    exact ⟨by dsimp [a]; linarith [mul_nonneg hs hq0],
      by dsimp [a]; linarith [mul_le_mul_of_nonneg_left hq1 hs, Real.sin_le_one t]⟩
  let w : ℝ → TauCeti.Wkp0 volume Ω 2 1 := fun _ ↦ (2 : ℝ) • e₁
  have hw_form : ∀ t : ℝ, ellipticForm N 1 Ω pA 1 (w t) (w t) = 4 * μ₁ := fun _ ↦ by
    dsimp [w, pA, μ₁]; rw [ellipticForm_smul_left, ellipticForm_smul_right, he₁_eig e₁,
      real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one]; ring
  let φ := kirchhoffTimeScale N 1 Ω pA 1 a w
  have hφ_bij : Function.Bijective φ := bijective_kirchhoffTimeScale
    (by simp_rw [hw_form]; dsimp [a]; fun_prop) zero_lt_one fun σ ↦ (ha_bounds _ σ).1
  let φInv := Function.invFun φ
  have hφ_inv : ∀ t : ℝ, φInv (φ t) = t ∧ φ (φInv t) = t := fun t ↦
    ⟨Function.leftInverse_invFun hφ_bij.injective t,
      Function.rightInverse_invFun hφ_bij.surjective t⟩
  let f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ := fun _ r y ↦ μ₁ * a (4 * μ₁) (φ r) * y
  let fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 1 →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun r u ↦ (μ₁ * a (4 * μ₁) (φ r)) • wkp0ValueL2 N 1 Ω u
  let f₀ : ℝ → ℝ := fun y ↦ -2 * μ₁ * |y|; let f₁ : ℝ → ℝ := fun y ↦ μ₁ * |y|
  let gAux1L2 : TauCeti.Wkp0 volume Ω 2 1 →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun u ↦ (-2 * μ₁) • |wkp0ValueL2 N 1 Ω u|
  let gAux0L2 : TauCeti.Wkp0 volume Ω 2 1 →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun u ↦ (2 * μ₁) • |wkp0ValueL2 N 1 Ω u|
  let z₁ : ℝ → TauCeti.Wkp0 volume Ω 2 1 :=
    fun τ ↦ (1 * Real.exp (-(μ₁ - (-2 * μ₁)) * (τ - 0))) • e₁
  let z₀ : ℝ → TauCeti.Wkp0 volume Ω 2 1 :=
    fun τ ↦ (3 * Real.exp (-(μ₁ - 2 * μ₁) * (τ - 0))) • e₁
  have hsmul_ne : ∀ {c d : ℝ}, c ≠ d → c • e₁ ≠ d • e₁ := fun {c d} hcd h ↦ he₁_pos.ne' <|
    (smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr h)).resolve_left
      (sub_ne_zero.mpr hcd)
  have hu₀₁ : e₁ ≤ (2 : ℝ) • e₁ := by
    simpa only [one_smul] using smul_mono_wkp0 he₁_pos.le (by norm_num : (1 : ℝ) ≤ 2)
  have hu₁₂ : (2 : ℝ) • e₁ ≤ (3 : ℝ) • e₁ := smul_mono_wkp0 he₁_pos.le (by norm_num : (2 : ℝ) ≤ 3)
  have haux_sol : ∀ {c₀ β : ℝ}, 0 ≤ c₀ →
      IsAuxMildSolution N 1 Ω S_lin (fun u ↦ β • |wkp0ValueL2 N 1 Ω u|) 1
        (fun τ ↦ (c₀ * Real.exp (-(μ₁ - β) * (τ - 0))) • e₁) := fun {c₀ β} hc₀ ↦ by
    rw [isAuxMildSolution_iff]
    refine isEmbeddedMildSolutionOn_eigen_exp hS_eig fun τ _ ↦ ?_
    have hnn : 0 ≤ wkp0ValueL2 N 1 Ω ((c₀ * Real.exp (-(μ₁ - β) * (τ - 0))) • e₁) := by
      rw [map_smul]; exact smul_nonneg (by positivity) (wkp0ValueL2_nonneg_iff.mp he₁_pos.le)
    rw [abs_of_nonneg hnn]
  have hw_sol : IsRescaledNonlocalMildSolution N 1 Ω S_lin pA 1 a φInv fL2 0 1 w := by
    rw [isRescaledNonlocalMildSolution_iff, zero_add,
      show w = fun t ↦ (2 * Real.exp (-(μ₁ - μ₁) * (t - 0))) • e₁ by ext t; simp [w]]
    refine isEmbeddedMildSolutionOn_eigen_exp hS_eig (c₀ := 2) (β := μ₁) fun t _ ↦ ?_
    rw [show (2 * Real.exp (-(μ₁ - μ₁) * (t - 0))) • e₁ = w t by simp [w],
      rescaledNonlocalReaction_apply, hw_form t]
    dsimp [fL2]; rw [(hφ_inv t).2, smul_smul]
    congr 1; field_simp [(lt_of_lt_of_le zero_lt_one (ha_bounds (4 * μ₁) t).1).ne']
  have hf_bounds : ∀ t : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y : ℝ,
      1 * f₀ y ≤ f x (φInv t) y ∧ f x (φInv t) y ≤ 2 * f₁ y := fun t _ _ y ↦ by
    dsimp [f, f₀, f₁]; rw [(hφ_inv t).2]
    have hab : |μ₁ * a (4 * μ₁) t * y| ≤ 2 * μ₁ * |y| := by
      rw [abs_mul, abs_mul, abs_of_pos hμ₁_pos,
        abs_of_nonneg ((ha_bounds (4 * μ₁) t).1.trans' zero_le_one)]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha_bounds (4 * μ₁) t).2 hμ₁_pos.le) (abs_nonneg y)]
    have hle := abs_le.mp hab; exact ⟨by linarith, by linarith⟩
  have hlip : ∀ {c : ℝ}, abs c ≤ 2 * μ₁ → ∀ y₁ y₂ : ℝ,
      abs (c * abs y₁ - c * abs y₂) ≤ (2 * μ₁) * abs (y₁ - y₂) := fun hc y₁ y₂ ↦ by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y₁ y₂) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  have hf₀_lip : ∀ y₁ y₂ : ℝ, |f₀ y₁ - f₀ y₂| ≤ (2 * μ₁) * |y₁ - y₂| :=
    hlip (by rw [abs_of_neg (by linarith)]; linarith)
  have hf₁_lip : ∀ y₁ y₂ : ℝ, |f₁ y₁ - f₁ y₂| ≤ (2 * μ₁) * |y₁ - y₂| :=
    hlip (by rw [abs_of_pos hμ₁_pos]; linarith)
  have hfL2 : ∀ (r : ℝ) (u : TauCeti.Wkp0 volume Ω 2 1),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        fL2 r u x = f x r (wkp0ValueL2 N 1 Ω u x) := fun r u ↦ by
    filter_upwards [Lp.coeFn_smul (μ₁ * a (4 * μ₁) (φ r)) (wkp0ValueL2 N 1 Ω u)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hgAux1 : ∀ u : TauCeti.Wkp0 volume Ω 2 1,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux1L2 u x = min (((1 : ℝ) / 2) * f₀ (wkp0ValueL2 N 1 Ω u x))
          (((1 : ℝ) / 1) * f₀ (wkp0ValueL2 N 1 Ω u x)) := fun u ↦ by
    filter_upwards [Lp.coeFn_smul (-2 * μ₁) |wkp0ValueL2 N 1 Ω u|,
      Lp.coeFn_abs (wkp0ValueL2 N 1 Ω u)] with x hsm habs
    have hy := mul_nonneg hμ₁_pos.le (abs_nonneg (wkp0ValueL2 N 1 Ω u x))
    dsimp [gAux1L2, f₀]; rw [hsm, Pi.smul_apply, smul_eq_mul, habs, div_one, one_mul]
    exact (min_eq_right (by linarith)).symm
  have hgAux0 : ∀ u : TauCeti.Wkp0 volume Ω 2 1,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux0L2 u x = max (((2 : ℝ) / 2) * f₁ (wkp0ValueL2 N 1 Ω u x))
          (((2 : ℝ) / 1) * f₁ (wkp0ValueL2 N 1 Ω u x)) := fun u ↦ by
    filter_upwards [Lp.coeFn_smul (2 * μ₁) |wkp0ValueL2 N 1 Ω u|,
      Lp.coeFn_abs (wkp0ValueL2 N 1 Ω u)] with x hsm habs
    have hy := mul_nonneg hμ₁_pos.le (abs_nonneg (wkp0ValueL2 N 1 Ω u x))
    dsimp [gAux0L2, f₁]
    rw [hsm, Pi.smul_apply, smul_eq_mul, habs, div_self two_ne_zero, one_mul, div_one, ← mul_assoc]
    exact (max_eq_right (by linarith)).symm
  have hcomp := firstTheo_of_global_lipschitz hΩ_bdd hS_pos hfL2 hgAux1 hgAux0
    zero_lt_one (fun t _ u ↦ ha_bounds _ t) (fun t _ ↦ hf_bounds t) (by positivity)
    hf₀_lip hf₁_lip hu₀₁ hu₁₂ (haux_sol (c₀ := 1) zero_le_one) (by simp)
    hw_sol (by simp [w]) (haux_sol (c₀ := 3) (by norm_num)) (by simp)
  refine ⟨S_lin, pA, a, φInv, f₀, f₁, f, fL2, gAux1L2, gAux0L2, e₁, (2 : ℝ) • e₁, (3 : ℝ) • e₁,
    z₁, w, z₀, 1, 2, 1, 2, 2 * μ₁, hS_pos, zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    by positivity, hfL2, hgAux1, hgAux0, fun t _ u ↦ ha_bounds _ t, fun t _ ↦ hf_bounds t,
    hf₀_lip, hf₁_lip,
    ⟨0, 1, Real.pi / 2, by dsimp [a]; rw [Real.sin_pi_div_two]; norm_num⟩,
    ⟨0, Real.pi / 2, 1, by dsimp [a]; rw [Real.sin_zero, Real.sin_pi_div_two]; norm_num⟩,
    ⟨x₀, hx₀, 0, 1, by dsimp [f]; nlinarith [(ha_bounds (4 * μ₁) (φ 0)).1]⟩, hφ_bij, hφ_inv,
    he₁_pos, hu₀₁, hu₁₂, by simpa [one_smul] using @hsmul_ne 1 2 (by norm_num),
    @hsmul_ne 2 3 (by norm_num), haux_sol (c₀ := 1) zero_le_one, by dsimp only [z₁]; simp,
    hw_sol, by simp [w], haux_sol (c₀ := 3) (by norm_num), by dsimp only [z₀]; simp,
    fun t ht ↦ ?_⟩
  have hc_pos : 0 < 1 * Real.exp (-(μ₁ - (-2 * μ₁)) * (t - 0)) := by positivity
  have hz_pos : 0 < z₁ t := lt_of_le_of_ne (wkp0ValueL2_nonneg_iff.mpr <| by
      rw [map_smul]; exact smul_nonneg hc_pos.le (wkp0ValueL2_nonneg_iff.mp he₁_pos.le))
    fun h0 ↦ he₁_pos.ne' ((smul_eq_zero.mp h0.symm).resolve_left hc_pos.ne')
  have hct := hcomp t (by simpa only [zero_add] using ht); rw [sub_zero] at hct
  exact ⟨hz_pos, hct.1, hct.2⟩

/-- Concrete intended-domain non-vacuity for Section 2.1 (`firstTheo_of_global_lipschitz`,
Theorem 2.5) on $B(0, 1) \subset \mathbb{R}^3$ ($N = 3, m = 1$): exhibits the shifted Dirichlet
heat semigroup $S_{\mathrm{lin}}(t) = e^{-t} T_\Delta(t)$, a nonlocal time-dependent diffusivity
$a(q, t) \in [1, 2]$, bijective `kirchhoffTimeScale`, nonzero reaction $f$, globally Lipschitz
bounds $f_0, f_1$, pointwise coupled $L^2$ Nemytskii operators `(fL2, gAux1L2, gAux0L2)`, and
ordered positive mild solutions $0 < z_1 \le w \le z_0$ on $[0, 1]$. -/
theorem exists_concrete_dirichlet_mild_comparison :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
    ∃ (S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
      (pA : TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] ℝ)
      (a : ℝ → ℝ → ℝ) (φInv f₀ f₁ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ → ℝ)
      (fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 1 →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
      (gAux1L2 gAux0L2 : TauCeti.Wkp0 volume Ω 2 1 →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
      (u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 1) (z₁ w z₀ : ℝ → TauCeti.Wkp0 volume Ω 2 1)
      (a₀ a₁ b₀ b₁ K : ℝ),
      S_lin.IsPositive ∧ 0 < a₀ ∧ a₀ < a₁ ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 ≤ K ∧
      (∀ r : ℝ, ∀ u : TauCeti.Wkp0 volume Ω 2 1,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          fL2 r u x = f x r (wkp0ValueL2 3 1 Ω u x)) ∧
      (∀ u : TauCeti.Wkp0 volume Ω 2 1,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          gAux1L2 u x = min ((b₀ / a₁) * f₀ (wkp0ValueL2 3 1 Ω u x))
            ((b₀ / a₀) * f₀ (wkp0ValueL2 3 1 Ω u x))) ∧
      (∀ u : TauCeti.Wkp0 volume Ω 2 1,
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          gAux0L2 u x = max ((b₁ / a₁) * f₁ (wkp0ValueL2 3 1 Ω u x))
            ((b₁ / a₀) * f₁ (wkp0ValueL2 3 1 Ω u x))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : TauCeti.Wkp0 volume Ω 2 1,
        a₀ ≤ a (ellipticForm 3 1 Ω pA 1 u u) t ∧ a (ellipticForm 3 1 Ω pA 1 u u) t ≤ a₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))), ∀ y : ℝ,
        b₀ * f₀ y ≤ f x (φInv t) y ∧ f x (φInv t) y ≤ b₁ * f₁ y) ∧
      (∀ y₁ y₂ : ℝ, |f₀ y₁ - f₀ y₂| ≤ K * |y₁ - y₂|) ∧
      (∀ y₁ y₂ : ℝ, |f₁ y₁ - f₁ y₂| ≤ K * |y₁ - y₂|) ∧
      (∃ s₁ s₂ t : ℝ, a s₁ t ≠ a s₂ t) ∧ (∃ t₁ t₂ s : ℝ, a s t₁ ≠ a s t₂) ∧
      (∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))), ∃ r y : ℝ, f x r y ≠ 0) ∧
      Function.Bijective (kirchhoffTimeScale 3 1 Ω pA 1 a w) ∧
      (∀ t : ℝ, φInv (kirchhoffTimeScale 3 1 Ω pA 1 a w t) = t ∧
        kirchhoffTimeScale 3 1 Ω pA 1 a w (φInv t) = t) ∧
      0 < u₀ ∧ u₀ ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₀ ≠ u₁ ∧ u₁ ≠ u₂ ∧
      IsAuxMildSolution 3 1 Ω S_lin gAux1L2 1 z₁ ∧ z₁ 0 = u₀ ∧
      IsRescaledNonlocalMildSolution 3 1 Ω S_lin pA 1 a φInv fL2 0 1 w ∧ w 0 = u₁ ∧
      IsAuxMildSolution 3 1 Ω S_lin gAux0L2 1 z₀ ∧ z₀ 0 = u₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < z₁ t ∧ z₁ t ≤ w t ∧ w t ≤ z₀ t :=
  dirichlet_mild_comparison_aux isBounded_ball (mem_ball_self zero_lt_one)

end DirichletComparisonModel

/-! ### 2. Concrete 5D biharmonic non-autonomous pullback attractor (Theorem 2.7) -/

section BiharmonicPullbackModel

private noncomputable def bumpBall {N : ℕ} (n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) where
  rIn := 1 - 1 / ((n : ℝ) + 2)
  rOut := 1 - 1 / ((n : ℝ) + 3)
  rIn_pos := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [one_div_le_one_div_of_le (by norm_num) hn]
  rIn_lt_rOut := by
    have hlt : (n : ℝ) + 2 < (n : ℝ) + 3 := by linarith
    linarith [one_div_lt_one_div_of_lt (show (0 : ℝ) < (n : ℝ) + 2 by positivity) hlt]

private noncomputable def testBumpUnitBall {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin N))) = Metric.ball 0 1) (n : ℕ) : 𝓓(Ω, ℝ) where
  toFun := bumpBall n; contDiff' := (bumpBall n).contDiff
  hasCompactSupport' := (bumpBall n).hasCompactSupport
  tsupport_subset' := by
    rw [(bumpBall n).tsupport_eq, hΩ_eq]; refine Metric.closedBall_subset_ball ?_
    change 1 - 1 / ((n : ℝ) + 3) < 1; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]

private lemma exists_ae_pos_wkp0_unitBall (N m : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin N))) = Metric.ball 0 1) :
    ∃ ψ : TauCeti.Wkp0 volume Ω 2 m, 0 < ψ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 < wkp0ValueL2 N m Ω ψ x := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let u : ℕ → TauCeti.Wkp0 volume Ω 2 m := fun n ↦
    TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) m (testBumpUnitBall hΩ_eq n)
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * (1 + ‖u n‖)⁻¹
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by positivity
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
    rw [wkp0ValueL2_nonneg_iff, ← Lp.coeFn_nonneg]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2
      (testBumpUnitBall hΩ_eq n)] with x hx
    rw [wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ,
      hx, Pi.zero_apply]; exact (bumpBall n).nonneg' x
  have hsummable : Summable (fun n : ℕ ↦ c n • u n) := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      Nat.succ_injective) fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hc_pos n).le, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) <| by
      rw [mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith [norm_nonneg (u n)]
  let ψ : TauCeti.Wkp0 volume Ω 2 m := ∑' n : ℕ, c n • u n
  have hae_n : ∀ n : ℕ, ∀ᵐ x ∂μ,
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 - 1 / ((n : ℝ) + 2)) →
        0 < wkp0ValueL2 N m Ω ψ x := fun n ↦ by
    have hclosed : IsClosed {w : TauCeti.Wkp0 volume Ω 2 m | c n • u n ≤ w} := by
      rw [show {w : TauCeti.Wkp0 volume Ω 2 m | c n • u n ≤ w} =
        (fun w ↦ w - c n • u n) ⁻¹' {w | 0 ≤ w} by ext w; simp [sub_nonneg]]
      exact (TauCeti.Wkp0.isClosed_nonneg m).preimage (continuous_id.sub continuous_const)
    have hterm_le : c n • u n ≤ ψ := hclosed.mem_of_tendsto hsummable.hasSum.tendsto_sum_nat <|
      (eventually_ge_atTop (n + 1)).mono fun _ hM ↦ Finset.single_le_sum
        (fun k _ ↦ smul_nonneg (hc_pos k).le (hu_nn k)) (Finset.mem_range.mpr hM)
    have hle_ae := (Lp.coeFn_le _ _).mpr (wkp0ValueL2_le_iff.mp hterm_le)
    rw [map_smul] at hle_ae
    filter_upwards [hle_ae, Lp.coeFn_smul (c n) (wkp0ValueL2 N m Ω (u n)),
      TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (testBumpUnitBall hΩ_eq n)]
      with x hle hsm htest hx
    rw [hsm, Pi.smul_apply, smul_eq_mul, wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ,
      TauCeti.Wkp.value_ofTestFunctionₗ, htest,
      show (testBumpUnitBall hΩ_eq n : EuclideanSpace ℝ (Fin N) → ℝ) x = 1 from
        (bumpBall n).one_of_mem_closedBall (Metric.ball_subset_closedBall hx), mul_one] at hle
    exact (hc_pos n).trans_le hle
  have hψ_ae : ∀ᵐ x ∂μ, 0 < wkp0ValueL2 N m Ω ψ x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_all_iff.mpr hae_n] with x hxΩ hxn
    rw [hΩ_eq, Metric.mem_ball, dist_zero_right] at hxΩ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxΩ)
    refine hxn n ?_; rw [Metric.mem_ball, dist_zero_right]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)]
  exact ⟨ψ, wkp0_pos_of_ae_pos (by rw [hΩ_eq]; exact ⟨0, mem_ball_self zero_lt_one⟩) hψ_ae, hψ_ae⟩

private lemma monotone_exp_mul_one_add_sin_smul {α : ℝ} (hα : |α| ≤ 1 / 4) :
    Monotone (fun r : ℝ ↦ Real.exp r * (1 + α * Real.sin r)) := by
  refine monotone_of_deriv_nonneg (Real.differentiable_exp.mul
    ((differentiable_const 1).add (Real.differentiable_sin.const_mul α))) fun r ↦ ?_
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp x * (1 + α * Real.sin x))
      (Real.exp r * (1 + α * Real.sin r) + Real.exp r * (α * Real.cos r)) r := by
    convert (Real.hasDerivAt_exp r).mul (((Real.hasDerivAt_sin r).const_mul α).const_add 1)
      using 1
  rw [hd.deriv]
  have habs_le := abs_le.mp hα
  have hsin : -(1 / 4 : ℝ) ≤ α * Real.sin r := by
    rcases le_total 0 α with h0 | h0 <;> nlinarith [Real.neg_one_le_sin r, Real.sin_le_one r]
  have hcos : -(1 / 4 : ℝ) ≤ α * Real.cos r := by
    rcases le_total 0 α with h0 | h0 <;> nlinarith [Real.neg_one_le_cos r, Real.cos_le_one r]
  nlinarith [Real.exp_pos r]

private lemma forcedLinearProcess_comparison_bounds {N m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {ψ : TauCeti.Wkp0 volume Ω 2 m} (hψ : 0 ≤ ψ)
    {s t : ℝ} (hst : s ≤ t) {u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m} (hu₀₁ : u₀ ≤ u₁)
    (hu₁₂ : u₁ ≤ u₂) :
    Real.exp (-(t - s)) • (u₀ - ψ) + ψ ≤
        Dynamics.Semigroup.forcedLinearProcess 1 (fun r ↦ (2 + (1 / 4 : ℝ) * Real.sin r) • ψ)
          t s u₁ ∧
      Dynamics.Semigroup.forcedLinearProcess 1 (fun r ↦ (2 + (1 / 4 : ℝ) * Real.sin r) • ψ)
          t s u₁ ≤
        Real.exp (-(t - s)) • (u₂ - (3 : ℝ) • ψ) + (3 : ℝ) • ψ := by
  have hmono_sc : ∀ {α : ℝ}, |α| ≤ 1 / 4 →
      Real.exp (-(t - s)) * (1 + α * Real.sin s) ≤ 1 + α * Real.sin t := fun hα ↦ by
    have hm := mul_le_mul_of_nonneg_left
      (monotone_exp_mul_one_add_sin_smul hα hst) (Real.exp_pos (-t)).le
    have hshift : ∀ r : ℝ, Real.exp (-t) * (Real.exp s * r) = Real.exp (-(t - s)) * r :=
      fun r ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hcan : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rwa [hshift, ← mul_assoc, hcan, one_mul] at hm
  have hS_rw : Dynamics.Semigroup.forcedLinearProcess 1
        (fun r ↦ (2 + (1 / 4 : ℝ) * Real.sin r) • ψ) t s u₁ =
      Real.exp (-(t - s)) • u₁ + ((2 + (1 / 4 : ℝ) * Real.sin t) -
        Real.exp (-(t - s)) * (2 + (1 / 4 : ℝ) * Real.sin s)) • ψ := by
    rw [Dynamics.Semigroup.forcedLinearProcess_apply, neg_one_mul, smul_sub, smul_smul, sub_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [show Real.exp (-(t - s)) • (u₀ - ψ) + ψ =
      Real.exp (-(t - s)) • u₀ + (1 - Real.exp (-(t - s))) • ψ by
        rw [smul_sub, sub_smul, one_smul]; abel, hS_rw]
    refine add_le_add (wkp0ValueL2_le_iff.mpr ?_)
      (smul_mono_wkp0 hψ (by linarith [hmono_sc (α := 1 / 4) (by norm_num)]))
    rw [map_smul, map_smul]
    exact smul_le_smul_of_nonneg_left (wkp0ValueL2_le_iff.mp hu₀₁) (Real.exp_pos _).le
  · rw [hS_rw, show Real.exp (-(t - s)) • (u₂ - (3 : ℝ) • ψ) + (3 : ℝ) • ψ =
      Real.exp (-(t - s)) • u₂ + (3 - 3 * Real.exp (-(t - s))) • ψ by
        rw [smul_sub, smul_smul, sub_smul, mul_comm (Real.exp (-(t - s))) 3]; abel]
    refine add_le_add (wkp0ValueL2_le_iff.mpr ?_)
      (smul_mono_wkp0 hψ (by linarith [hmono_sc (α := -(1 / 4)) (by norm_num)]))
    rw [map_smul, map_smul]
    exact smul_le_smul_of_nonneg_left (wkp0ValueL2_le_iff.mp hu₁₂) (Real.exp_pos _).le

private lemma biharmonic_pullback_aux {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {ψ : TauCeti.Wkp0 volume Ω 2 m} (hψ_pos : 0 < ψ)
    (hψ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 < wkp0ValueL2 N m Ω ψ x) :
    ∃ (S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m)
      (T₁ T₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m)
      (A : ℝ → Set (TauCeti.Wkp0 volume Ω 2 m)) (φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m)
      (hX1 : ∀ ⦃s t : ℝ⦄, s ≤ t →
        MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}
          {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀})
      (A_X1 : ℝ → Set {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀})
      (ξ : ℝ → TauCeti.Wkp0 volume Ω 2 m),
      Dynamics.Semigroup.IsEvolutionProcess S ∧
      Dynamics.Semigroup.IsCompactPullbackAttractor S A ∧
      (∃ t₁ t₂ : ℝ, A t₁ ≠ A t₂) ∧ 0 < φ₁ ∧ φ₁ ≤ φ₀ ∧ φ₁ ≠ φ₀ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < wkp0ValueL2 N m Ω φ₁ x) ∧
      (∀ τ : ℝ, 0 ≤ τ → T₁ τ φ₁ = φ₁ ∧ T₀ τ φ₀ = φ₀) ∧
      (∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ⦃u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m⦄,
        u₀ ≤ u₁ → u₁ ≤ u₂ → T₁ (t - s) u₀ ≤ S t s u₁ ∧ S t s u₁ ≤ T₀ (t - s) u₂) ∧
      Dynamics.Semigroup.IsCompactPullbackAttractor
        (Dynamics.Semigroup.restrictProcess S hX1) A_X1 ∧
      (∀ A' : ℝ → Set {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀},
        Dynamics.Semigroup.IsCompactPullbackAttractor
          (Dynamics.Semigroup.restrictProcess S hX1) A' → A' = A_X1) ∧
      (∀ t : ℝ, Subtype.val '' A_X1 t ⊆
        A t ∩ {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}) ∧
      (∀ r : ℝ, ξ r ∈ A r ∧ φ₁ ≤ ξ r ∧ ξ r ≤ φ₀) ∧
      Dynamics.Semigroup.IsPastBoundedFamily (fun r ↦ {ξ r}) ∧
      IsNonautonomousEquilibrium N m Ω S ξ ∧ (∃ t₁ t₂ : ℝ, ξ t₁ ≠ ξ t₂) := by
  let uStar : ℝ → TauCeti.Wkp0 volume Ω 2 m := fun t ↦ (2 + (1 / 4 : ℝ) * Real.sin t) • ψ
  let S := Dynamics.Semigroup.forcedLinearProcess 1 uStar
  let T₁ : ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m :=
    fun τ u ↦ Real.exp (-τ) • (u - ψ) + ψ
  let T₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m :=
    fun τ u ↦ Real.exp (-τ) • (u - (3 : ℝ) • ψ) + (3 : ℝ) • ψ
  let A : ℝ → Set (TauCeti.Wkp0 volume Ω 2 m) := fun t ↦ {uStar t}
  have huStar_bdd : IsBounded (range uStar) :=
    (isBounded_closedBall (x := (0 : TauCeti.Wkp0 volume Ω 2 m)) (r := 3 * ‖ψ‖)).subset
      (by rintro _ ⟨t, rfl⟩; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩)
            (norm_nonneg ψ))
  have hS := Dynamics.Semigroup.isEvolutionProcess_forcedLinearProcess 1 uStar
  have hA :=
    Dynamics.Semigroup.isCompactPullbackAttractor_forcedLinearProcess zero_lt_one huStar_bdd
  have hφ₁₀ : ψ ≤ (3 : ℝ) • ψ := by
    simpa only [one_smul] using smul_mono_wkp0 hψ_pos.le (by norm_num : (1 : ℝ) ≤ 3)
  have hφ₁₀_ne : ψ ≠ (3 : ℝ) • ψ := fun h ↦ hψ_pos.ne' <|
    (smul_eq_zero.mp (by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h.symm :
      ((3 : ℝ) - 1) • ψ = 0)).resolve_left (by norm_num)
  have hT₁ : ∀ τ : ℝ, 0 ≤ τ → T₁ τ ψ = ψ := fun τ _ ↦ by simp [T₁]
  have hT₀ : ∀ τ : ℝ, 0 ≤ τ → T₀ τ ((3 : ℝ) • ψ) = (3 : ℝ) • ψ := fun τ _ ↦ by simp [T₀]
  have hcomp : ∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ⦃u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m⦄,
      u₀ ≤ u₁ → u₁ ≤ u₂ → T₁ (t - s) u₀ ≤ S t s u₁ ∧ S t s u₁ ≤ T₀ (t - s) u₂ :=
    fun _ _ hst _ _ _ hu₀₁ hu₁₂ ↦ forcedLinearProcess_comparison_bounds hψ_pos.le hst hu₀₁ hu₁₂
  let hX1 := mapsTo_wkp0OrderInterval_of_comparison hT₁ hT₀ hcomp
  obtain ⟨A_X1, ⟨hA_X1, hA_sub⟩, hA_uniq⟩ :=
    existsUnique_pullbackAttractor_restrict_X1Plus hS hA hX1
  obtain ⟨ξ, hξ_mem, hξ_bdd, hξ_eq⟩ := exists_nonautonomousEquilibrium_of_comparison
    hΩ_ne hS hA hφ₁₀ hψ_ae hT₁ hT₀ hcomp
  have hA_ne : A 0 ≠ A (Real.pi / 2) := fun heq ↦ by
    have hpt : uStar 0 = uStar (Real.pi / 2) := mem_singleton_iff.mp (heq.subset (mem_singleton _))
    dsimp [uStar] at hpt; rw [Real.sin_zero, Real.sin_pi_div_two] at hpt
    have hdiff : (1 / 4 : ℝ) • ψ = 0 := by
      have h1 : (2 + (1 / 4 : ℝ) * 1) • ψ - (2 + (1 / 4 : ℝ) * 0) • ψ = 0 :=
        sub_eq_zero.mpr hpt.symm
      rw [← sub_smul] at h1; simpa using h1
    exact hψ_pos.ne' ((smul_eq_zero.mp hdiff).resolve_left (by norm_num))
  have hξ_ne : ξ 0 ≠ ξ (Real.pi / 2) := fun heq ↦ hA_ne <| by
    simp [A, (mem_singleton_iff.mp (hξ_mem 0).1).symm.trans
      (heq.trans (mem_singleton_iff.mp (hξ_mem (Real.pi / 2)).1))]
  exact ⟨S, T₁, T₀, A, ψ, (3 : ℝ) • ψ, hX1, A_X1, ξ, hS, hA, ⟨0, Real.pi / 2, hA_ne⟩,
    hψ_pos, hφ₁₀, hφ₁₀_ne, hψ_ae, fun τ hτ ↦ ⟨hT₁ τ hτ, hT₀ τ hτ⟩, hcomp,
    hA_X1, fun A' hA' ↦ hA_uniq A' ⟨hA', hA.image_val_restrictProcess_subset_inter hS hX1 hA'⟩,
    hA_sub, hξ_mem, hξ_bdd, hξ_eq, ⟨0, Real.pi / 2, hξ_ne⟩⟩

/-- Concrete intended-domain non-vacuity for Section 2.2
(`existsUnique_pullbackAttractor_restrict_X1Plus` and
`exists_nonautonomousEquilibrium_of_comparison`, Theorem 2.7) on $B(0, 1) \subset \mathbb{R}^5$
($N = 5 > 2m = 4, m = 2$): exhibits $\phi_1 \in H_0^2(B(0, 1))$ a.e. positive, upper bound
$\phi_0 = 3\phi_1$, forced process $S$ between $T_1, T_0$, unique restricted pullback attractor
$A_{X_1^+}$, and time-varying past-bounded positive equilibrium $\xi$. -/
theorem exists_concrete_biharmonic_nonautonomous_equilibrium :
    let Ω : Opens (EuclideanSpace ℝ (Fin 5)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1, Metric.isOpen_ball⟩
    ∃ (S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 2 → TauCeti.Wkp0 volume Ω 2 2)
      (T₁ T₀ : ℝ → TauCeti.Wkp0 volume Ω 2 2 → TauCeti.Wkp0 volume Ω 2 2)
      (A : ℝ → Set (TauCeti.Wkp0 volume Ω 2 2)) (φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 2)
      (hX1 : ∀ ⦃s t : ℝ⦄, s ≤ t →
        MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 2 | φ₁ ≤ u ∧ u ≤ φ₀}
          {u : TauCeti.Wkp0 volume Ω 2 2 | φ₁ ≤ u ∧ u ≤ φ₀})
      (A_X1 : ℝ → Set {u : TauCeti.Wkp0 volume Ω 2 2 | φ₁ ≤ u ∧ u ≤ φ₀})
      (ξ : ℝ → TauCeti.Wkp0 volume Ω 2 2),
      Dynamics.Semigroup.IsEvolutionProcess S ∧
      Dynamics.Semigroup.IsCompactPullbackAttractor S A ∧
      (∃ t₁ t₂ : ℝ, A t₁ ≠ A t₂) ∧ 0 < φ₁ ∧ φ₁ ≤ φ₀ ∧ φ₁ ≠ φ₀ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 5))), 0 < wkp0ValueL2 5 2 Ω φ₁ x) ∧
      (∀ τ : ℝ, 0 ≤ τ → T₁ τ φ₁ = φ₁ ∧ T₀ τ φ₀ = φ₀) ∧
      (∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ⦃u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 2⦄,
        u₀ ≤ u₁ → u₁ ≤ u₂ → T₁ (t - s) u₀ ≤ S t s u₁ ∧ S t s u₁ ≤ T₀ (t - s) u₂) ∧
      Dynamics.Semigroup.IsCompactPullbackAttractor
        (Dynamics.Semigroup.restrictProcess S hX1) A_X1 ∧
      (∀ A' : ℝ → Set {u : TauCeti.Wkp0 volume Ω 2 2 | φ₁ ≤ u ∧ u ≤ φ₀},
        Dynamics.Semigroup.IsCompactPullbackAttractor
          (Dynamics.Semigroup.restrictProcess S hX1) A' → A' = A_X1) ∧
      (∀ t : ℝ, Subtype.val '' A_X1 t ⊆
        A t ∩ {u : TauCeti.Wkp0 volume Ω 2 2 | φ₁ ≤ u ∧ u ≤ φ₀}) ∧
      (∀ r : ℝ, ξ r ∈ A r ∧ φ₁ ≤ ξ r ∧ ξ r ≤ φ₀) ∧
      Dynamics.Semigroup.IsPastBoundedFamily (fun r ↦ {ξ r}) ∧
      IsNonautonomousEquilibrium 5 2 Ω S ξ ∧ (∃ t₁ t₂ : ℝ, ξ t₁ ≠ ξ t₂) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 5)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1, Metric.isOpen_ball⟩
  obtain ⟨ψ, hψ_pos, hψ_ae⟩ := exists_ae_pos_wkp0_unitBall 5 2 (Ω := Ω) rfl
  exact biharmonic_pullback_aux ⟨0, mem_ball_self zero_lt_one⟩ hψ_pos hψ_ae

end BiharmonicPullbackModel

end Papers.arxiv_2507_20257

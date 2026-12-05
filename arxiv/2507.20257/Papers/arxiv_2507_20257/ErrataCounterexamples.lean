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

public import PaperLib.Analysis.Semigroups.MonotoneComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_20257.AutonomousEnergy
public import Papers.arxiv_2507_20257.FirstOrderPositiveSolution

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Zero

/-!
# Counterexamples Documenting Statement Discrepancies

Counterexamples accompanying `README.md#formalization-notes` under standard Lean axioms:
- Arbitrary-order `TauCeti.Wkp0 volume Ω 2 m` ($m \ge 1, 2m < N$) failure of the Kirchhoff
  difference monotonicity inequality $\langle E'(u) - E'(\overline{u}), \varphi \rangle \ge
  \langle E'(u - \overline{u}), \varphi \rangle$ (`not_kirchhoff_difference_monotone_in_L576`).
- Full 3D ($N = 3, m = 1$) refutation on the Lipschitz cube $\Omega_3 = (0, \pi)^3$ of
  order-interval existence under all Section 1 and Section 3 growth, dissipativity, coercivity,
  and energy hypotheses (`exists_threeDim_nonlocal_orderInterval_refutation`), exhibiting a
  nontrivial positive non-constant weak supersolution $\overline{u} \in H_0^1(\Omega_3)$ with
  $0 \le \overline{u} \le 1/15$ such that $[0, \overline{u}]$ contains no nonzero weak solution.
- Global nonnegativity of `nonlocalEnergy` on `TauCeti.Wkp0 volume Ω 2 m` under all standing
  hypotheses (`\eqref{CCondf1}` (`(6)`), `\eqref{CCCCCondf2}` (`(8)`), `\eqref{EDswa}` (`(19)`),
  `a(0)\mu_1 < c_0`, and the backwards-sign primitive lower bound `F(x, y) ≥ -c_0 |y|^2`)
  (`exists_backwardsSign_primitive_nonneg_energy`).
- Failure of mild-solution comparison on $\mathbb{R}^2$ without quasimonotonicity
  (`exists_nonQuasimonotone_comparison_failure`).

## Main declarations

- `Papers.arxiv_2507_20257.not_kirchhoff_difference_monotone_in_L576`
- `Papers.arxiv_2507_20257.exists_threeDim_nonlocal_orderInterval_refutation`
- `Papers.arxiv_2507_20257.exists_backwardsSign_primitive_nonneg_energy`
- `Papers.arxiv_2507_20257.exists_nonQuasimonotone_comparison_failure`

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 2.1, Theorem 2.4 (`\label{TheoCLR}`, item (ii), lines 324–332):
  `exists_nonQuasimonotone_comparison_failure`.
- Section 3, Theorem 3.2 (lines 529–660), `\eqref{Eq01LocalEEESemt}`, and Section 1 standing
  hypotheses `\eqref{CCondf1}`, `\eqref{CCCCCondf2}`, `\eqref{EDswa}`, $a(0)\mu_1 < c_0$,
  and $F(x, u) \ge -c_0 |u|^2$:
  `not_kirchhoff_difference_monotone_in_L576`,
  `exists_threeDim_nonlocal_orderInterval_refutation`,
  `exists_backwardsSign_primitive_nonneg_energy`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Shared $L^2$ and $H_0^1 \leftrightarrow W_0^{1,2}$ private helpers -/

private lemma norm_sq_lp_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ :=
  (real_inner_self_eq_norm_sq g).symm.trans <| (L2.inner_def g g).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq]))

private noncomputable def toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) : TauCeti.W1p volume Ω 2 := (u : TauCeti.Wkp volume Ω 2 1)

private lemma value_toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) : TauCeti.W1p.value (toW1p u) = wkp0ValueL2 N 1 Ω u := by
  rw [wkp0ValueL2_apply]; exact (TauCeti.Wkp.value_one (u : TauCeti.Wkp volume Ω 2 1)).symm

private lemma toW1p_ofTestFunction {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (φ : 𝓓(Ω, ℝ)) :
    toW1p (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 1 φ) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ := by
  dsimp [toW1p]
  rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.ofTestFunctionₗ_one]
  congr!

private lemma wkp0_norm_sq_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) :
    ‖u‖ ^ 2 = ‖wkp0ValueL2 N 1 Ω u‖ ^ 2 + dirichletWkp0Form N Ω u u := by
  change ‖(u : TauCeti.Wkp volume Ω 2 1)‖ ^ 2 = _
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (u : TauCeti.Wkp volume Ω 2 1), TauCeti.Wkp.lowerOrder_zero,
    TauCeti.Wkp.iteratedGradient_zero, wkp0ValueL2_apply, TauCeti.Wkp.value_one,
    dirichletWkp0Form_apply, real_inner_self_eq_norm_sq]

/-! ### 1. Kirchhoff difference non-monotonicity on $H_0^m(\Omega)$ -/

private lemma exists_pos_wkp0_bump (N m : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∃ ψ : TauCeti.Wkp0 volume Ω 2 m, 0 < ψ := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨R, hR, hball⟩ := isOpen_iff.mp Ω.isOpen x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hχ_supp : tsupport (χ : EuclideanSpace ℝ (Fin N) → ℝ) ⊆ Ω :=
    χ.tsupport_eq.symm ▸ (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hball
  let χ_test : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp⟩
  let ψ : TauCeti.Wkp0 volume Ω 2 m :=
    TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) m χ_test
  have hψ_nn : 0 ≤ ψ := by
    rw [TauCeti.Wkp0.nonneg_iff_ae]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 χ_test] with x hx
    rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ, hx]; exact χ.nonneg' x
  refine ⟨ψ, lt_of_le_of_ne hψ_nn fun h0 ↦ ?_⟩
  have hz : wkp0ValueL2 N m Ω ψ = 0 := by rw [← h0, map_zero]
  have hae0 : (χ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 χ_test,
      hz ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))] with x hx h0x
    rwa [wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ,
      hx] at h0x
  have hB_null : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) (ball x₀ (R / 4)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0)
    simp only [mem_ofPred_eq, Pi.zero_apply]
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx)]; exact one_ne_zero
  rw [Measure.restrict_apply isOpen_ball.measurableSet,
    inter_eq_self_of_subset_left ((ball_subset_ball (by linarith)).trans hball)] at hB_null
  exact isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr (by positivity)) hB_null

/-- On arbitrary `TauCeti.Wkp0 volume Ω 2 m` ($m \ge 1, 2m < N$, nonempty $\Omega$) with any
coercive elliptic form $p_A$ ($C_1 \|w\|^2 \le \langle (A + \lambda_0 I)w, w \rangle$, $C_1 > 0$)
and $a(s) = 1 + s$, taking a positive bump $\overline{u} > 0$, $u = \frac{1}{2}\overline{u}$,
and $\varphi = \overline{u}$ gives $0 \le u \le \overline{u}$ and $\varphi \ge 0$, yet
$\langle E'(u) - E'(\overline{u}), \varphi \rangle < \langle E'(u - \overline{u}), \varphi \rangle$
(with difference $-\frac{3}{4} \langle (A + \lambda_0 I)\overline{u}, \overline{u} \rangle^2 < 0$).
-/
theorem not_kirchhoff_difference_monotone_in_L576
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w) :
    let a : ℝ → ℝ := fun s ↦ 1 + s
    2 < sobolevCriticalExp N m ∧
      Continuous a ∧ Monotone a ∧ (∀ s : ℝ, 0 ≤ s → 1 ≤ a s) ∧
      ∃ u uBar φ : TauCeti.Wkp0 volume Ω 2 m,
        0 < uBar ∧ 0 ≤ u ∧ u ≤ uBar ∧ 0 ≤ φ ∧
          a (ellipticForm N m Ω pA lam₀ u u) * ellipticForm N m Ω pA lam₀ u φ -
            a (ellipticForm N m Ω pA lam₀ uBar uBar) *
              ellipticForm N m Ω pA lam₀ uBar φ <
          a (ellipticForm N m Ω pA lam₀ (u - uBar) (u - uBar)) *
            ellipticForm N m Ω pA lam₀ (u - uBar) φ := by
  dsimp only
  obtain ⟨uBar, huBar_pos⟩ := exists_pos_wkp0_bump N m hΩ_ne
  let u : TauCeti.Wkp0 volume Ω 2 m := (1 / 2 : ℝ) • uBar
  have hu_le : u ≤ uBar := by simpa [u, one_smul] using
    smul_le_smul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) huBar_pos.le
  have hq_pos : 0 < ellipticForm N m Ω pA lam₀ uBar uBar :=
    (mul_pos hC₁ (sq_pos_of_pos (norm_pos_iff.mpr huBar_pos.ne'))).trans_le (hcoerc uBar)
  have hsub : u - uBar = (-(1 / 2 : ℝ)) • uBar := by
    dsimp [u]; rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, sub_smul, one_smul]
  refine ⟨two_lt_sobolevCriticalExp hm hN, by fun_prop, fun _ _ h ↦ by linarith,
    fun _ hs ↦ by linarith, u, uBar, uBar, huBar_pos, smul_nonneg (by norm_num) huBar_pos.le,
    hu_le, huBar_pos.le, ?_⟩
  rw [show ellipticForm N m Ω pA lam₀ u u = (1 / 4 : ℝ) * ellipticForm N m Ω pA lam₀ uBar uBar by
      dsimp [u]; rw [ellipticForm_smul_left, ellipticForm_smul_right]; ring,
    show ellipticForm N m Ω pA lam₀ u uBar = (1 / 2 : ℝ) * ellipticForm N m Ω pA lam₀ uBar uBar by
      dsimp [u]; rw [ellipticForm_smul_left],
    show ellipticForm N m Ω pA lam₀ (u - uBar) (u - uBar) =
        (1 / 4 : ℝ) * ellipticForm N m Ω pA lam₀ uBar uBar by
      rw [hsub, ellipticForm_smul_left, ellipticForm_smul_right]; ring,
    show ellipticForm N m Ω pA lam₀ (u - uBar) uBar =
        -(1 / 2 : ℝ) * ellipticForm N m Ω pA lam₀ uBar uBar by
      rw [hsub, ellipticForm_smul_left]]
  nlinarith [sq_pos_of_pos hq_pos]

/-! ### 2. Full 3D nonlocal order-interval refutation on $(0, \pi)^3$ -/

private def proj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i

private lemma proj3_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : proj3 i x = x i :=
  PiLp.proj_apply 2 (fun _ : Fin 3 ↦ ℝ) i x

private lemma continuous_prod3 {f₀ f₁ f₂ : ℝ → ℝ}
    (h0 : Continuous f₀) (h1 : Continuous f₁) (h2 : Continuous f₂) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) :=
  ((h0.comp (proj3 0).continuous).mul (h1.comp (proj3 1).continuous)).mul
    (h2.comp (proj3 2).continuous)

private def cube3 : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Ioo 0 Real.pi},
    (Set.ofPred_forall _ ▸ isOpen_iInter_of_finite fun i : Fin 3 ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i) : _)⟩

private lemma cube3_isBounded : IsBounded (cube3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨3 * Real.pi, fun x hx ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 ≤ (3 * Real.pi) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 ≤ ∑ _ : Fin 3, Real.pi ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]; exact pow_le_pow_left₀ (hx i).1.le (hx i).2.le 2
      _ = 3 * Real.pi ^ 2 := by simp
      _ ≤ (3 * Real.pi) ^ 2 := by nlinarith [sq_nonneg Real.pi]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

private lemma cube3_nonempty : (cube3 : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ Real.pi / 2), fun _ ↦
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩⟩

private lemma mem_frontier_cube3 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (cube3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    (∀ i : Fin 3, x i ∈ Icc 0 Real.pi) ∧ ∃ i : Fin 3, x i = 0 ∨ x i = Real.pi := by
  have hcl : closure (cube3 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      {y : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, y i ∈ Icc 0 Real.pi} :=
    closure_minimal (fun _ hy i ↦ Ioo_subset_Icc_self (hy i))
      (Set.ofPred_forall _ ▸ isClosed_iInter fun i : Fin 3 ↦
        isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i))
  have hx_cc : ∀ i : Fin 3, x i ∈ Icc 0 Real.pi := hcl hx.1
  refine ⟨hx_cc, ?_⟩
  by_contra hnone; push Not at hnone
  exact (by simpa [cube3.isOpen.interior_eq] using hx.2 :
    ¬ x ∈ (cube3 : Set (EuclideanSpace ℝ (Fin 3)))) fun i ↦
      ⟨lt_of_le_of_ne (hx_cc i).1 (Ne.symm (hnone i).1),
       lt_of_le_of_ne (hx_cc i).2 (hnone i).2⟩

private noncomputable def cube3Form :
    TauCeti.Wkp0 volume cube3 2 1 →L[ℝ] TauCeti.Wkp0 volume cube3 2 1 →L[ℝ] ℝ :=
  dirichletWkp0Form 3 cube3 -
    (1 / 2 : ℝ) • ((innerSL ℝ).bilinearComp (wkp0ValueL2 3 1 cube3) (wkp0ValueL2 3 1 cube3) :
      TauCeti.Wkp0 volume cube3 2 1 →L[ℝ] TauCeti.Wkp0 volume cube3 2 1 →L[ℝ] ℝ)

private lemma cube3Form_apply (u v : TauCeti.Wkp0 volume cube3 2 1) :
    cube3Form u v = dirichletWkp0Form 3 cube3 u v -
      (1 / 2 : ℝ) * ⟪wkp0ValueL2 3 1 cube3 u, wkp0ValueL2 3 1 cube3 v⟫_ℝ := by
  rw [cube3Form]
  simp only [sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply]

private lemma cube3Form_symm (u v : TauCeti.Wkp0 volume cube3 2 1) :
    cube3Form u v = cube3Form v u := by
  rw [cube3Form_apply, cube3Form_apply, dirichletWkp0Form_symm, real_inner_comm]

private lemma ellipticForm_cube3Form_eq (lam : ℝ) (u v : TauCeti.Wkp0 volume cube3 2 1) :
    ellipticForm 3 1 cube3 cube3Form lam u v = dirichletWkp0Form 3 cube3 u v +
      (lam - 1 / 2) * ⟪wkp0ValueL2 3 1 cube3 u, wkp0ValueL2 3 1 cube3 v⟫_ℝ := by
  rw [ellipticForm_apply, cube3Form_apply]; ring

private lemma ellipticForm_cube3Form_half (u v : TauCeti.Wkp0 volume cube3 2 1) :
    ellipticForm 3 1 cube3 cube3Form (1 / 2) u v = dirichletWkp0Form 3 cube3 u v := by
  rw [ellipticForm_cube3Form_eq]; ring

private lemma picone_oneDim_nonneg {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : tsupport ψ ⊆ Ioo 0 Real.pi) :
    ∫ t in (0 : ℝ)..Real.pi, (ψ t) ^ 2 ≤ ∫ t in (0 : ℝ)..Real.pi, (deriv ψ t) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (Real.cos t / Real.sin t) * (ψ t) ^ 2
  let h : ℝ → ℝ := fun t ↦ (deriv ψ t - (Real.cos t / Real.sin t) * ψ t) ^ 2
  have h_out : ∀ s ∉ tsupport ψ, ψ =ᶠ[𝓝 s] 0 ∧ deriv ψ s = 0 := fun s hs ↦ by
    have hψs : ψ =ᶠ[𝓝 s] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hs] with u hu
      exact image_eq_zero_of_notMem_tsupport hu
    exact ⟨hψs, (hψs.hasDerivAt_iff.mpr (hasDerivAt_const s 0)).deriv⟩
  have hderiv_g : ∀ t : ℝ, HasDerivAt g ((deriv ψ t) ^ 2 - (ψ t) ^ 2 - h t) t := fun t ↦ by
    by_cases ht : t ∈ Ioo 0 Real.pi
    · have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
      have hcot : HasDerivAt (fun s ↦ Real.cos s / Real.sin s)
          (-(1 + (Real.cos t / Real.sin t) ^ 2)) t := by
        refine ((Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hsin_ne).congr_deriv ?_
        have hid : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
        field_simp [hsin_ne]; linarith
      have hψ2 : HasDerivAt (fun s ↦ (ψ s) ^ 2) (2 * ψ t * deriv ψ t) t :=
        (((hψ.differentiable one_ne_zero t).hasDerivAt).pow 2).congr_deriv (by ring)
      refine (hcot.mul hψ2).congr_deriv ?_; dsimp [h]; ring
    · have hnt : t ∉ tsupport ψ := fun hm ↦ ht (hsupp hm)
      obtain ⟨hψ0, hd0⟩ := h_out t hnt
      rw [show (deriv ψ t) ^ 2 - (ψ t) ^ 2 - h t = 0 by
        dsimp [h]; rw [hd0, image_eq_zero_of_notMem_tsupport hnt]; ring]
      exact (hasDerivAt_const t 0).congr_of_eventuallyEq
        (hψ0.mono fun s hs ↦ by dsimp [g]; rw [hs, Pi.zero_apply]; ring)
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]; intro t
    by_cases ht : t ∈ Ioo 0 Real.pi
    · have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
      exact (((hψ.continuous_deriv le_rfl).continuousAt.sub
        ((Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin_ne).mul
          hψ.continuous.continuousAt)).pow 2)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm ↦ ht (hsupp hm)] with
        s (hs : s ∉ tsupport ψ)
      obtain ⟨-, hds⟩ := h_out s hs
      dsimp [h]; rw [hds, image_eq_zero_of_notMem_tsupport hs]; ring
  have hd_cont : Continuous (fun t ↦ (deriv ψ t) ^ 2 - (ψ t) ^ 2 - h t) :=
    (((hψ.continuous_deriv le_rfl).pow 2).sub (hψ.continuous.pow 2)).sub hh_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_g t)
    (hd_cont.intervalIntegrable 0 Real.pi)
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp hm).1.ne' rfl]; ring
  have hgπ : g Real.pi = 0 := by
    dsimp [g]; rw [image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp hm).2.ne rfl]; ring
  have hi_d : IntervalIntegrable (fun t ↦ deriv ψ t ^ 2) volume 0 Real.pi :=
    (Continuous.pow (hψ.continuous_deriv le_rfl) 2).intervalIntegrable 0 Real.pi
  have hi_v : IntervalIntegrable (fun t ↦ ψ t ^ 2) volume 0 Real.pi :=
    (Continuous.pow hψ.continuous 2).intervalIntegrable 0 Real.pi
  rw [hgπ, hg0, sub_zero, intervalIntegral.integral_sub (hi_d.sub hi_v)
    (hh_cont.intervalIntegrable 0 Real.pi), intervalIntegral.integral_sub hi_d hi_v] at hftc
  have hh_nn : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, h t :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
  linarith

private lemma integral_cube3_eq_iterated {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : Continuous F) (i : Fin 3) :
    Integrable (fun y : Fin 2 → ℝ ↦
        ∫ t in (0 : ℝ)..Real.pi, F (WithLp.toLp 2 (i.insertNth t y)))
        (Measure.pi (fun _ : Fin 2 ↦ volume.restrict (Ioo (0 : ℝ) Real.pi))) ∧
      ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))), F x =
        ∫ y : Fin 2 → ℝ,
          (∫ t in (0 : ℝ)..Real.pi, F (WithLp.toLp 2 (i.insertNth t y)))
            ∂(Measure.pi (fun _ : Fin 2 ↦ volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
  let B3 : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) Real.pi
  let B2 : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) Real.pi
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
  let eLp : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have heLp : eLp ⁻¹' B3 = (cube3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; simp [eLp, cube3, B3]
  have hstep1 : ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))), F x =
      ∫ y in B3, F (WithLp.toLp 2 y) := by
    have hcongr : ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))), F x =
        ∫ x in eLp ⁻¹' B3, F (WithLp.toLp 2 (eLp x)) := by
      rw [heLp]; exact setIntegral_congr_fun cube3.isOpen.measurableSet fun _ _ ↦ rfl
    rw [hcongr, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 3)).setIntegral_preimage_emb eLp.measurableEmbedding
      (fun y : Fin 3 → ℝ ↦ F (WithLp.toLp 2 y)) B3]
  have hmeas_eq : (volume : Measure (Fin 3 → ℝ)).restrict B3 =
      Measure.pi (fun _ : Fin 3 ↦ μ₀) := by
    dsimp only [B3]; rw [show (volume : Measure (Fin 3 → ℝ)) =
      Measure.pi (fun _ : Fin 3 ↦ volume) from rfl, Measure.restrict_pi_pi]
  have hstep2 : ∫ y : Fin 3 → ℝ, F (WithLp.toLp 2 y) ∂(Measure.pi (fun _ : Fin 3 ↦ μ₀)) =
      ∫ p : ℝ × (Fin 2 → ℝ), F (WithLp.toLp 2 (i.insertNth p.1 p.2)) ∂(μ₀.prod μ₂) :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ₀) i).symm.integral_comp'
      (fun y ↦ F (WithLp.toLp 2 y))).symm
  have _ : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Real.volume_Ioo.symm ▸ ENNReal.ofReal_lt_top⟩
  obtain ⟨M, hM⟩ := cube3_isBounded.isCompact_closure.bddAbove_image hF.norm.continuousOn
  have hprod_meas : μ₀.prod μ₂ =
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))).restrict
        ((Ioo (0 : ℝ) Real.pi) ×ˢ B2) := by
    have hμ₂ : μ₂ = (volume : Measure (Fin 2 → ℝ)).restrict B2 := by
      dsimp only [μ₂, B2]; rw [show (volume : Measure (Fin 2 → ℝ)) =
        Measure.pi (fun _ : Fin 2 ↦ volume) from rfl, Measure.restrict_pi_pi]
    rw [hμ₂, Measure.prod_restrict]
  have hbound : ∀ᵐ p ∂(μ₀.prod μ₂), ‖F (WithLp.toLp 2 (i.insertNth p.1 p.2))‖ ≤ M := by
    rw [hprod_meas]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo))] with p ⟨hp1, hp2⟩
    refine hM ⟨WithLp.toLp 2 (i.insertNth p.1 p.2), subset_closure ?_, rfl⟩
    intro k; rcases eq_or_ne k i with rfl | hki
    · simpa using hp1
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simpa using hp2 j (mem_univ j)
  have hcont_ins : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦
      (i.insertNth (α := fun _ : Fin 3 ↦ ℝ) p.1 p.2) := by
    refine continuous_pi fun k ↦ ?_; rcases eq_or_ne k i with rfl | hki
    · simpa only [Fin.insertNth_apply_same] using continuous_fst
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      simpa only [Fin.insertNth_apply_succAbove] using continuous_pi_iff.mp continuous_snd j
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦
      F (WithLp.toLp 2 (i.insertNth p.1 p.2))) (μ₀.prod μ₂) :=
    Integrable.of_bound
      ((hF.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hcont_ins)).aestronglyMeasurable)
      M hbound
  have hint_eq : ∀ y : Fin 2 → ℝ,
      (∫ t : ℝ, F (WithLp.toLp 2 (i.insertNth t y)) ∂μ₀) =
        ∫ t in (0 : ℝ)..Real.pi, F (WithLp.toLp 2 (i.insertNth t y)) := fun _ ↦ by
    dsimp only [μ₀]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ⟨hint_prod.integral_prod_right.congr (Filter.Eventually.of_forall hint_eq), ?_⟩
  rw [hstep1, hmeas_eq, hstep2, integral_prod_symm _ hint_prod]
  exact integral_congr_ae (Filter.Eventually.of_forall hint_eq)

private lemma integral_cube3_prod_eq (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))), f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
      (∫ t in (0 : ℝ)..Real.pi, f₀ t) * (∫ t in (0 : ℝ)..Real.pi, f₁ t) *
        (∫ t in (0 : ℝ)..Real.pi, f₂ t) := by
  let B3 : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) Real.pi
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let eLp : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have heLp : eLp ⁻¹' B3 = (cube3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; simp [eLp, cube3, B3]
  have hmeas_eq : (volume : Measure (Fin 3 → ℝ)).restrict B3 =
      Measure.pi (fun _ : Fin 3 ↦ μ₀) := by
    dsimp only [B3]; rw [show (volume : Measure (Fin 3 → ℝ)) =
      Measure.pi (fun _ : Fin 3 ↦ volume) from rfl, Measure.restrict_pi_pi]
  have _ : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Real.volume_Ioo.symm ▸ ENNReal.ofReal_lt_top⟩
  let fs : Fin 3 → ℝ → ℝ := fun i ↦ match i with | 0 => f₀ | 1 => f₁ | 2 => f₂
  have hprod : ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))), f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
      ∫ y : Fin 3 → ℝ, ∏ i : Fin 3, fs i (y i) ∂(Measure.pi (fun _ : Fin 3 ↦ μ₀)) := by
    have hpre := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 3)).setIntegral_preimage_emb eLp.measurableEmbedding
      (fun y : Fin 3 → ℝ ↦ ∏ i : Fin 3, fs i (y i)) B3
    rw [heLp] at hpre
    have hcongr : ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))), (∏ i : Fin 3, fs i (eLp x i)) =
        ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))), f₀ (x 0) * f₁ (x 1) * f₂ (x 2) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [eLp, fs, Fin.prod_univ_three, mul_assoc])
    rw [← hcongr, hpre, hmeas_eq]
  have h_int : ∀ f : ℝ → ℝ, ∫ t, f t ∂μ₀ = ∫ t in (0 : ℝ)..Real.pi, f t := fun _ ↦ by
    dsimp only [μ₀]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hprod, integral_fin_nat_prod_eq_prod fs, Fin.prod_univ_three]; simp [fs, h_int]

private lemma rayleigh_cube3_le (u : TauCeti.Wkp0 volume cube3 2 1) :
    3 * ‖wkp0ValueL2 3 1 cube3 u‖ ^ 2 ≤ dirichletWkp0Form 3 cube3 u u := by
  let S : Set (TauCeti.Wkp0 volume cube3 2 1) :=
    {w | 3 * ‖wkp0ValueL2 3 1 cube3 w‖ ^ 2 ≤ dirichletWkp0Form 3 cube3 w w}
  have hS_closed : IsClosed S := isClosed_le
    (continuous_const.mul ((wkp0ValueL2 3 1 cube3).continuous.norm.pow 2))
    ((dirichletWkp0Form 3 cube3).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id))
  have hS_tf : ∀ φ : 𝓓(cube3, ℝ),
      TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := cube3) (p := 2) 1 φ ∈ S := by
    intro φ
    let E3 := EuclideanSpace ℝ (Fin 3)
    let μ := volume.restrict (cube3 : Set E3)
    let uφ : TauCeti.Wkp0 volume cube3 2 1 :=
      TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := cube3) (p := 2) 1 φ
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hval_sq : ‖wkp0ValueL2 3 1 cube3 uφ‖ ^ 2 = ∫ x in (cube3 : Set E3), (φ x) ^ 2 := by
      rw [norm_sq_lp_eq_integral_sq]
      refine integral_congr_ae ?_
      have hae : (wkp0ValueL2 3 1 cube3 uφ : E3 → ℝ) =ᵐ[μ] (φ : E3 → ℝ) := by
        rw [← value_toW1p, toW1p_ofTestFunction]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae φ
      exact hae.mono fun x hx ↦ by dsimp only; rw [hx]
    have hgrad_sq : dirichletWkp0Form 3 cube3 uφ uφ =
        ∫ x in (cube3 : Set E3), ∑ i : Fin 3, (fderiv ℝ (φ : E3 → ℝ) x (b i)) ^ 2 := by
      rw [dirichletWkp0Form_apply, real_inner_self_eq_norm_sq]
      change ‖TauCeti.W1p.gradient (toW1p uφ)‖ ^ 2 = _
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      have hae_grad : (TauCeti.W1p.gradient (toW1p uφ) : E3 → E3) =ᵐ[μ]
          gradient (φ : E3 → ℝ) := by
        rw [toW1p_ofTestFunction, TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
      refine integral_congr_ae (hae_grad.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, ← b.sum_sq_inner_left]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left]
    have hcoord : ∀ i : Fin 3, ∫ x in (cube3 : Set E3), (φ x) ^ 2 ≤
        ∫ x in (cube3 : Set E3), (fderiv ℝ (φ : E3 → ℝ) x (b i)) ^ 2 := fun i ↦ by
      obtain ⟨hint_v, heq_v⟩ := integral_cube3_eq_iterated
        (F := fun x : E3 ↦ (φ x) ^ 2) (φ.contDiff.continuous.pow 2) i
      obtain ⟨hint_d, heq_d⟩ := integral_cube3_eq_iterated
        (F := fun x : E3 ↦ (fderiv ℝ (φ : E3 → ℝ) x (b i)) ^ 2)
        (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2) i
      rw [heq_v, heq_d]
      refine integral_mono hint_v hint_d fun y ↦ ?_
      let ins : ℝ → E3 := fun t ↦ WithLp.toLp 2 (i.insertNth t y)
      let ψ : ℝ → ℝ := fun t ↦ (φ : E3 → ℝ) (ins t)
      have hins_eq : ins = fun t ↦ WithLp.toLp 2 (i.insertNth 0 y) +
          t • EuclideanSpace.single i (1 : ℝ) := by
        ext t k; dsimp [ins]
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
        rcases eq_or_ne k i with rfl | hki
        · simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp [Fin.succAbove_ne]
      have hins_cd : ContDiff ℝ 1 ins := by
        rw [hins_eq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
      have hψ_deriv : ∀ t : ℝ, deriv ψ t = fderiv ℝ (φ : E3 → ℝ) (ins t) (b i) := fun t ↦
        ((φ.contDiff.differentiable (by simp) (ins t)).hasFDerivAt.comp_hasDerivAt t (by
          rw [hins_eq]; simpa [b, EuclideanSpace.basisFun_apply] using
            ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
              (WithLp.toLp 2 (i.insertNth 0 y)))).deriv
      have hψ_cd : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).comp hins_cd
      have hpic := picone_oneDim_nonneg hψ_cd
        ((tsupport_comp_subset_preimage (φ : E3 → ℝ) hins_cd.continuous).trans
          (preimage_mono φ.tsupport_subset) |>.trans fun t ht ↦ by simpa [cube3, ins] using ht i)
      simp_rw [hψ_deriv] at hpic; exact hpic
    have hgrad_split : ∑ i : Fin 3, ∫ x in (cube3 : Set E3), (fderiv ℝ (φ : E3 → ℝ) x (b i)) ^ 2 =
        ∫ x in (cube3 : Set E3), ∑ i : Fin 3, (fderiv ℝ (φ : E3 → ℝ) x (b i)) ^ 2 :=
      (integral_finsetSum Finset.univ fun i _ ↦
        ((((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).pow
          2).continuousOn.integrableOn_compact cube3_isBounded.isCompact_closure).mono_set
          subset_closure).symm
    change 3 * ‖wkp0ValueL2 3 1 cube3 uφ‖ ^ 2 ≤ dirichletWkp0Form 3 cube3 uφ uφ
    rw [hval_sq, hgrad_sq, ← hgrad_split]
    simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  exact (hS_closed.closure_subset_iff.mpr (by rintro _ ⟨φ, rfl⟩; exact hS_tf φ))
    ((TauCeti.Wkp0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := cube3) (p := 2)
      1).closure_range ▸ mem_univ u)

private lemma hasFDerivAt_prod3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (h0 : HasDerivAt f₀ d₀ (x 0)) (h1 : HasDerivAt f₁ d₁ (x 1)) (h2 : HasDerivAt f₂ d₂ (x 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₀ (y 0) * f₁ (y 1) * f₂ (y 2))
      ((d₀ * f₁ (x 1) * f₂ (x 2)) • proj3 0 + (f₀ (x 0) * d₁ * f₂ (x 2)) • proj3 1 +
       (f₀ (x 0) * f₁ (x 1) * d₂) • proj3 2) x := by
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₀ (y 0)) (d₀ • proj3 0) x :=
    h0.comp_hasFDerivAt x (proj3 0).hasFDerivAt
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₁ (y 1)) (d₁ • proj3 1) x :=
    h1.comp_hasFDerivAt x (proj3 1).hasFDerivAt
  have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₂ (y 2)) (d₂ • proj3 2) x :=
    h2.comp_hasFDerivAt x (proj3 2).hasFDerivAt
  refine ((hf0.mul hf1).mul hf2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, proj3_apply]
  ring

private lemma wkp0_of_contDiff_vanishing {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 1 g)
    (hbdry : ∀ x ∈ frontier (cube3 : Set (EuclideanSpace ℝ (Fin 3))), g x = 0) :
    ∃ u : TauCeti.Wkp0 volume cube3 2 1,
      (wkp0ValueL2 3 1 cube3 u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict cube3] g ∧
      (TauCeti.W1p.gradient (toW1p u) :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[volume.restrict cube3]
        gradient g := by
  obtain ⟨v, hv_val, hv_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := cube3) (p := 2) isOpen_univ hg.contDiffOn
      cube3_isBounded.isCompact_closure subset_closure (subset_univ _)
  have hv_mem : v ∈ TauCeti.w1p0Submodule volume cube3 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top cube3_isBounded
      hg.continuous.continuousOn hbdry hv_val
  let u : TauCeti.Wkp0 volume cube3 2 1 := ⟨v, by
    have hmem : (v : TauCeti.Wkp volume cube3 2 1) ∈ TauCeti.wkp0Submodule volume cube3 2 1 := by
      rwa [TauCeti.wkp0Submodule_one]
    exact hmem⟩
  exact ⟨u, (value_toW1p u).symm ▸ hv_val, hv_grad⟩

private lemma dirichletWkp0Form_eq_negLaplacian_of_prod3
    {f₀ f₁ f₂ f₀' f₁' f₂' f₀'' f₁'' f₂'' : ℝ → ℝ}
    (hf0 : ∀ t, HasDerivAt f₀ (f₀' t) t) (hf0' : ∀ t, HasDerivAt f₀' (f₀'' t) t)
    (hf0'' : Continuous f₀'')
    (hf1 : ∀ t, HasDerivAt f₁ (f₁' t) t) (hf1' : ∀ t, HasDerivAt f₁' (f₁'' t) t)
    (hf1'' : Continuous f₁'')
    (hf2 : ∀ t, HasDerivAt f₂ (f₂' t) t) (hf2' : ∀ t, HasDerivAt f₂' (f₂'' t) t)
    (hf2'' : Continuous f₂'')
    {u : TauCeti.Wkp0 volume cube3 2 1}
    (hu_grad : (TauCeti.W1p.gradient (toW1p u) :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[volume.restrict cube3]
        gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₀ (y 0) * f₁ (y 1) * f₂ (y 2)))
    (φ : TauCeti.Wkp0 volume cube3 2 1) :
    dirichletWkp0Form 3 cube3 u φ =
      ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))),
        (-(f₀'' (x 0) * f₁ (x 1) * f₂ (x 2) + f₀ (x 0) * f₁'' (x 1) * f₂ (x 2) +
           f₀ (x 0) * f₁ (x 1) * f₂'' (x 2))) * wkp0ValueL2 3 1 cube3 φ x := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let μ := volume.restrict (cube3 : Set E3)
  let g : E3 → ℝ := fun y ↦ f₀ (y 0) * f₁ (y 1) * f₂ (y 2)
  let h : E3 → ℝ := fun x ↦ -(f₀'' (x 0) * f₁ (x 1) * f₂ (x 2) +
    f₀ (x 0) * f₁'' (x 1) * f₂ (x 2) + f₀ (x 0) * f₁ (x 1) * f₂'' (x 2))
  have hc_of : ∀ {p p' : ℝ → ℝ}, (∀ t, HasDerivAt p (p' t) t) → Continuous p :=
    fun hp ↦ continuous_iff_continuousAt.mpr fun t ↦ (hp t).continuousAt
  have hh_cont : Continuous h :=
    ((continuous_prod3 hf0'' (hc_of hf1) (hc_of hf2)).add
      (continuous_prod3 (hc_of hf0) hf1'' (hc_of hf2))).add
      (continuous_prod3 (hc_of hf0) (hc_of hf1) hf2'') |>.neg
  have hh_memLp : MemLp h 2 μ :=
    hh_cont.continuousOn.memLp_restrict_of_subset_isCompact cube3_isBounded.isCompact_closure
      cube3.isOpen.measurableSet subset_closure 2
  let hL : Lp ℝ 2 μ := hh_memLp.toLp h
  let L₁ : TauCeti.Wkp0 volume cube3 2 1 →L[ℝ] ℝ := dirichletWkp0Form 3 cube3 u
  let L₂ : TauCeti.Wkp0 volume cube3 2 1 →L[ℝ] ℝ := (innerSL ℝ hL).comp (wkp0ValueL2 3 1 cube3)
  have heq_tf : ∀ ψ : 𝓓(cube3, ℝ),
      L₁ (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := cube3) (p := 2) 1 ψ) =
        L₂ (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := cube3) (p := 2) 1 ψ) := by
    intro ψ
    let uψ : TauCeti.Wkp0 volume cube3 2 1 :=
      TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := cube3) (p := 2) 1 ψ
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hψ_val : (wkp0ValueL2 3 1 cube3 uψ : E3 → ℝ) =ᵐ[μ] (ψ : E3 → ℝ) := by
      rw [← value_toW1p, toW1p_ofTestFunction]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae ψ
    have hψ_grad : (TauCeti.W1p.gradient (toW1p uψ) : E3 → E3) =ᵐ[μ]
        gradient (ψ : E3 → ℝ) := by
      rw [toW1p_ofTestFunction, TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
    have hL₁ : L₁ uψ = ∫ x in (cube3 : Set E3),
        ∑ i : Fin 3, fderiv ℝ g x (b i) * fderiv ℝ (ψ : E3 → ℝ) x (b i) := by
      change dirichletWkp0Form 3 cube3 u uψ = _; rw [dirichletWkp0Form_apply]
      change ⟪TauCeti.W1p.gradient (toW1p u), TauCeti.W1p.gradient (toW1p uψ)⟫_ℝ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_grad, hψ_grad] with x hx1 hx2
      rw [hx1, hx2, real_inner_comm, ← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪gradient (ψ : E3 → ℝ) x, b i⟫_ℝ * ⟪b i, gradient g x⟫_ℝ = _
      rw [inner_gradient_left, inner_gradient_right, conj_trivial, mul_comm]
    have hL₂ : L₂ uψ = ∫ x in (cube3 : Set E3), h x * ψ x := by
      change ⟪hL, wkp0ValueL2 3 1 cube3 uψ⟫_ℝ = _; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh_memLp.coeFn_toLp, hψ_val] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hb_proj : ∀ i j : Fin 3, proj3 i (b j) = if i = j then 1 else 0 := fun i j ↦ by
      rw [proj3_apply]; change (b j).ofLp i = _
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]
    let g_i : Fin 3 → E3 → ℝ := fun i x ↦ fderiv ℝ g x (b i)
    have hg_i_eq : ∀ i : Fin 3, g_i i = match i with
        | 0 => fun x : E3 ↦ f₀' (x 0) * f₁ (x 1) * f₂ (x 2)
        | 1 => fun x : E3 ↦ f₀ (x 0) * f₁' (x 1) * f₂ (x 2)
        | 2 => fun x : E3 ↦ f₀ (x 0) * f₁ (x 1) * f₂' (x 2) := fun i ↦ by
      ext x; dsimp [g_i]
      rw [(hasFDerivAt_prod3 (hf0 (x 0)) (hf1 (x 1)) (hf2 (x 2))).fderiv]
      fin_cases i <;> simp [hb_proj]
    have hcd : ∀ (i : Fin 3) (x : E3), fderiv ℝ (g_i i) x (b i) = match i with
        | 0 => f₀'' (x 0) * f₁ (x 1) * f₂ (x 2)
        | 1 => f₀ (x 0) * f₁'' (x 1) * f₂ (x 2)
        | 2 => f₀ (x 0) * f₁ (x 1) * f₂'' (x 2) := fun i x ↦ by
      rw [hg_i_eq i]; fin_cases i
      · rw [(hasFDerivAt_prod3 (hf0' (x 0)) (hf1 (x 1)) (hf2 (x 2))).fderiv]; simp [hb_proj]
      · rw [(hasFDerivAt_prod3 (hf0 (x 0)) (hf1' (x 1)) (hf2 (x 2))).fderiv]; simp [hb_proj]
      · rw [(hasFDerivAt_prod3 (hf0 (x 0)) (hf1 (x 1)) (hf2' (x 2))).fderiv]; simp [hb_proj]
    have hcont_gi : ∀ i : Fin 3, Continuous (g_i i) := fun i ↦ by
      rw [hg_i_eq i]; fin_cases i
      · exact continuous_prod3 (hc_of hf0') (hc_of hf1) (hc_of hf2)
      · exact continuous_prod3 (hc_of hf0) (hc_of hf1') (hc_of hf2)
      · exact continuous_prod3 (hc_of hf0) (hc_of hf1) (hc_of hf2')
    have hcont_dgi : ∀ i : Fin 3, Continuous (fun x : E3 ↦ fderiv ℝ (g_i i) x (b i)) := fun i ↦ by
      rw [show (fun x : E3 ↦ fderiv ℝ (g_i i) x (b i)) = fun x ↦ match i with
          | 0 => f₀'' (x 0) * f₁ (x 1) * f₂ (x 2)
          | 1 => f₀ (x 0) * f₁'' (x 1) * f₂ (x 2)
          | 2 => f₀ (x 0) * f₁ (x 1) * f₂'' (x 2) from funext (hcd i)]
      fin_cases i
      · exact continuous_prod3 hf0'' (hc_of hf1) (hc_of hf2)
      · exact continuous_prod3 (hc_of hf0) hf1'' (hc_of hf2)
      · exact continuous_prod3 (hc_of hf0) (hc_of hf1) hf2''
    have hfd_zero : ∀ x ∉ tsupport (ψ : E3 → ℝ), fderiv ℝ (ψ : E3 → ℝ) x = 0 := fun x hx ↦ by
      have hψ0 : (ψ : E3 → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (ψ : E3 → ℝ)).isOpen_compl.mem_nhds hx] with y
          (hy : y ∉ tsupport (ψ : E3 → ℝ))
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hψ0.fderiv_eq]; simp
    have hibp : ∀ i : Fin 3,
        ∫ x in (cube3 : Set E3), fderiv ℝ g x (b i) * fderiv ℝ (ψ : E3 → ℝ) x (b i) =
          -∫ x in (cube3 : Set E3), fderiv ℝ (g_i i) x (b i) * ψ x := fun i ↦ by
      have hfd_gi : ∀ x : E3, DifferentiableAt ℝ (g_i i) x := fun x ↦ by
        rw [hg_i_eq i]; fin_cases i
        · exact (hasFDerivAt_prod3 (hf0' (x 0)) (hf1 (x 1)) (hf2 (x 2))).differentiableAt
        · exact (hasFDerivAt_prod3 (hf0 (x 0)) (hf1' (x 1)) (hf2 (x 2))).differentiableAt
        · exact (hasFDerivAt_prod3 (hf0 (x 0)) (hf1 (x 1)) (hf2' (x 2))).differentiableAt
      have h1 : Integrable (fun x : E3 ↦ fderiv ℝ (g_i i) x (b i) * ψ x) volume :=
        ((hcont_dgi i).mul ψ.contDiff.continuous).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_left
      have h2 : Integrable (fun x : E3 ↦ g_i i x * fderiv ℝ (ψ : E3 → ℝ) x (b i)) volume :=
        ((hcont_gi i).mul ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact cube3_isBounded.isCompact_closure
            fun x hx ↦ subset_closure <| ψ.tsupport_subset <| Classical.byContradiction
              fun hnot ↦ hx (by rw [hfd_zero x hnot]; simp)).mul_left
      have h3 : Integrable (fun x : E3 ↦ g_i i x * ψ x) volume :=
        ((hcont_gi i).mul ψ.contDiff.continuous).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_left
      have hibp_full := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
        (fun x _ ↦ hfd_gi x) (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
      have hsupp1 : ∀ x ∉ (cube3 : Set E3), g_i i x * fderiv ℝ (ψ : E3 → ℝ) x (b i) = 0 :=
        fun x hx ↦ by rw [hfd_zero x fun hm ↦ hx (ψ.tsupport_subset hm)]; simp
      have hsupp2 : ∀ x ∉ (cube3 : Set E3), fderiv ℝ (g_i i) x (b i) * ψ x = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm), mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hsupp1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hsupp2] at hibp_full
      exact hibp_full
    have hsum_eq : (∫ x in (cube3 : Set E3),
        ∑ i : Fin 3, fderiv ℝ g x (b i) * fderiv ℝ (ψ : E3 → ℝ) x (b i)) =
        ∑ i : Fin 3, ∫ x in (cube3 : Set E3), fderiv ℝ g x (b i) * fderiv ℝ (ψ : E3 → ℝ) x (b i) :=
      integral_finsetSum Finset.univ fun i _ ↦
        (((hcont_gi i).mul ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
          continuous_const)).continuousOn.integrableOn_compact
          cube3_isBounded.isCompact_closure).mono_set subset_closure
    have hsum_neg : (∑ i : Fin 3, -∫ x in (cube3 : Set E3), fderiv ℝ (g_i i) x (b i) * ψ x) =
        ∫ x in (cube3 : Set E3), h x * ψ x := by
      have hint_neg : ∀ i : Fin 3,
          Integrable (fun x : E3 ↦ fderiv ℝ (g_i i) x (b i) * ψ x) μ := fun i ↦
        (((hcont_dgi i).mul ψ.contDiff.continuous).continuousOn.integrableOn_compact
          cube3_isBounded.isCompact_closure).mono_set subset_closure
      rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun i _ ↦ hint_neg i,
        ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Fin.sum_univ_three, hcd 0 x, hcd 1 x, hcd 2 x]; dsimp [h]; ring
    rw [hL₁, hL₂, hsum_eq, Finset.sum_congr rfl fun i _ ↦ hibp i, hsum_neg]
  have hL_eq : L₁ = L₂ := ContinuousLinearMap.coeFn_injective
    ((TauCeti.Wkp0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := cube3) (p := 2)
      1).equalizer L₁.continuous L₂.continuous (funext heq_tf))
  have hLw := congrArg (fun L : TauCeti.Wkp0 volume cube3 2 1 →L[ℝ] ℝ ↦ L φ) hL_eq
  change dirichletWkp0Form 3 cube3 u φ = ⟪hL, wkp0ValueL2 3 1 cube3 φ⟫_ℝ at hLw
  rw [hLw, L2.inner_def]
  exact integral_congr_ae (hh_memLp.coeFn_toLp.mono fun x hx ↦ by
    dsimp only [hL]; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])

private lemma exists_firstEigenfunction_cube3 :
    ∃ φ₁ : TauCeti.Wkp0 volume cube3 2 1,
      (wkp0ValueL2 3 1 cube3 φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict cube3]
        (fun x ↦ Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)) ∧
      ‖wkp0ValueL2 3 1 cube3 φ₁‖ ≠ 0 ∧
      dirichletWkp0Form 3 cube3 φ₁ φ₁ = 3 * ‖wkp0ValueL2 3 1 cube3 φ₁‖ ^ 2 ∧
      ∀ v : TauCeti.Wkp0 volume cube3 2 1,
        dirichletWkp0Form 3 cube3 φ₁ v =
          3 * ⟪wkp0ValueL2 3 1 cube3 φ₁, wkp0ValueL2 3 1 cube3 v⟫_ℝ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let φFn : E3 → ℝ := fun x ↦ Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2)
  have hcd : ContDiff ℝ 1 φFn :=
    ((Real.contDiff_sin.comp (proj3 0).contDiff).mul
      (Real.contDiff_sin.comp (proj3 1).contDiff)).mul
      (Real.contDiff_sin.comp (proj3 2).contDiff)
  have hbdry : ∀ x ∈ frontier (cube3 : Set E3), φFn x = 0 := fun x hx ↦ by
    rcases (mem_frontier_cube3 hx).2 with ⟨i, hi | hi⟩ <;>
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [φFn, hi]
  obtain ⟨φ₁, hφ_val, hφ_grad⟩ := wkp0_of_contDiff_vanishing hcd hbdry
  have hweak : ∀ v : TauCeti.Wkp0 volume cube3 2 1,
      dirichletWkp0Form 3 cube3 φ₁ v =
        3 * ⟪wkp0ValueL2 3 1 cube3 φ₁, wkp0ValueL2 3 1 cube3 v⟫_ℝ := fun v ↦ by
    have hibp := dirichletWkp0Form_eq_negLaplacian_of_prod3
      Real.hasDerivAt_sin Real.hasDerivAt_cos Real.continuous_sin.neg
      Real.hasDerivAt_sin Real.hasDerivAt_cos Real.continuous_sin.neg
      Real.hasDerivAt_sin Real.hasDerivAt_cos Real.continuous_sin.neg hφ_grad v
    rw [hibp, L2.inner_def, ← integral_const_mul]
    exact integral_congr_ae (hφ_val.mono fun x hx ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]; ring)
  have hnorm_sq : ‖wkp0ValueL2 3 1 cube3 φ₁‖ ^ 2 = Real.pi ^ 3 / 8 := by
    rw [norm_sq_lp_eq_integral_sq]
    have hcongr : ∫ x in (cube3 : Set E3), (wkp0ValueL2 3 1 cube3 φ₁ x) ^ 2 =
        ∫ x in (cube3 : Set E3),
          (Real.sin (x 0) ^ 2) * (Real.sin (x 1) ^ 2) * (Real.sin (x 2) ^ 2) :=
      integral_congr_ae (hφ_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    dsimp only [E3] at hcongr
    rw [hcongr, integral_cube3_prod_eq (fun t ↦ Real.sin t ^ 2)
      (fun t ↦ Real.sin t ^ 2) (fun t ↦ Real.sin t ^ 2), integral_sin_sq,
      Real.sin_zero, Real.sin_pi]; ring
  have hnorm_ne : ‖wkp0ValueL2 3 1 cube3 φ₁‖ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hnorm_sq; linarith [pow_pos Real.pi_pos 3]
  refine ⟨φ₁, hφ_val, hnorm_ne, ?_, hweak⟩
  rw [hweak φ₁, real_inner_self_eq_norm_sq]

private lemma firstEigenvalue_cube3Form (lam : ℝ) :
    firstEigenvalue 3 1 cube3 cube3Form lam = 3 + (lam - 1 / 2) := by
  rw [firstEigenvalue_def]
  obtain ⟨φ₁, -, hφ_ne, hφ_eq, -⟩ := exists_firstEigenfunction_cube3
  let ψ : TauCeti.Wkp0 volume cube3 2 1 := (‖wkp0ValueL2 3 1 cube3 φ₁‖)⁻¹ • φ₁
  have hψ_norm : ‖wkp0ValueL2 3 1 cube3 ψ‖ = 1 := by
    dsimp [ψ]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hφ_ne]
  have hψ_dir : dirichletWkp0Form 3 cube3 ψ ψ = 3 := by
    rw [← ellipticForm_cube3Form_half]; dsimp [ψ]
    rw [ellipticForm_smul_left, ellipticForm_smul_right, ellipticForm_cube3Form_half, hφ_eq]
    field_simp [hφ_ne]
  have hψ_val : ellipticForm 3 1 cube3 cube3Form lam ψ ψ = 3 + (lam - 1 / 2) := by
    rw [ellipticForm_cube3Form_eq, real_inner_self_eq_norm_sq, hψ_norm, one_pow, mul_one, hψ_dir]
  let S : Set ℝ := {ellipticForm 3 1 cube3 cube3Form lam w w |
    (w : TauCeti.Wkp0 volume cube3 2 1) (_ : ‖wkp0ValueL2 3 1 cube3 w‖ = 1)}
  change sInf S = 3 + (lam - 1 / 2)
  have hlb : ∀ x ∈ S, 3 + (lam - 1 / 2) ≤ x := by
    rintro _ ⟨w, hw, rfl⟩
    rw [ellipticForm_cube3Form_eq, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    have hray := rayleigh_cube3_le w
    rw [hw, one_pow, mul_one] at hray
    linarith
  exact le_antisymm (csInf_le ⟨3 + (lam - 1 / 2), hlb⟩ ⟨ψ, hψ_norm, hψ_val⟩)
    (le_csInf ⟨3 + (lam - 1 / 2), ψ, hψ_norm, hψ_val⟩ hlb)

private noncomputable def cube3ZCoord (t : ℝ) : ℝ := 2 * t / Real.pi - 1

private noncomputable def cube3SteepG0 (t : ℝ) : ℝ :=
  (1 / 30 : ℝ) * ((1 - cube3ZCoord t ^ 2) + (1 - cube3ZCoord t ^ 10000))

private noncomputable def cube3SteepG0' (t : ℝ) : ℝ :=
  -(2 / (15 * Real.pi)) * (cube3ZCoord t + 5000 * cube3ZCoord t ^ 9999)

private noncomputable def cube3SteepG0'' (t : ℝ) : ℝ :=
  -(4 / (15 * Real.pi ^ 2)) * (1 + 49995000 * cube3ZCoord t ^ 9998)

private lemma hasDerivAt_cube3ZCoord (t : ℝ) : HasDerivAt cube3ZCoord (2 / Real.pi) t := by
  rw [show cube3ZCoord = fun s : ℝ ↦ (2 / Real.pi) * s - 1 by ext s; dsimp [cube3ZCoord]; ring]
  simpa using ((hasDerivAt_id t).const_mul (2 / Real.pi)).sub_const 1

private lemma hasDerivAt_cube3SteepG0 (t : ℝ) :
    HasDerivAt cube3SteepG0 (cube3SteepG0' t) t := by
  have h1 : HasDerivAt (fun s ↦ 1 - cube3ZCoord s ^ 2)
      (-(2 * cube3ZCoord t * (2 / Real.pi))) t := by
    simpa using ((hasDerivAt_cube3ZCoord t).pow 2).const_sub 1
  have h2 : HasDerivAt (fun s ↦ 1 - cube3ZCoord s ^ 10000)
      (-(10000 * cube3ZCoord t ^ 9999 * (2 / Real.pi))) t := by
    simpa using ((hasDerivAt_cube3ZCoord t).pow 10000).const_sub 1
  refine ((h1.add h2).const_mul (1 / 30 : ℝ)).congr_deriv ?_
  dsimp [cube3SteepG0']
  generalize cube3ZCoord t = z
  field_simp; ring

private lemma hasDerivAt_cube3SteepG0' (t : ℝ) :
    HasDerivAt cube3SteepG0' (cube3SteepG0'' t) t := by
  refine (((hasDerivAt_cube3ZCoord t).add
    (((hasDerivAt_cube3ZCoord t).pow 9999).const_mul 5000)).const_mul
    (-(2 / (15 * Real.pi)))).congr_deriv ?_
  dsimp [cube3SteepG0'']
  generalize cube3ZCoord t = z
  field_simp; ring

private lemma exists_cube3_steep_supersol :
    ∃ uBar : TauCeti.Wkp0 volume cube3 2 1,
      0 < uBar ∧
      (wkp0ValueL2 3 1 cube3 uBar : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict cube3]
        (fun x ↦ cube3SteepG0 (x 0) * Real.sin (x 1) * Real.sin (x 2)) ∧
      (∀ᵐ x ∂volume.restrict (cube3 : Set (EuclideanSpace ℝ (Fin 3))),
        wkp0ValueL2 3 1 cube3 uBar x ≤ 1 / 15) ∧
      ‖wkp0ValueL2 3 1 cube3 uBar‖ ^ 2 ≤ Real.pi ^ 3 / 900 ∧
      10 < dirichletWkp0Form 3 cube3 uBar uBar ∧
      ∀ φ : TauCeti.Wkp0 volume cube3 2 1, 0 ≤ φ →
        Integrable (fun x ↦ 2 * wkp0ValueL2 3 1 cube3 uBar x * wkp0ValueL2 3 1 cube3 φ x)
          (volume.restrict (cube3 : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        0 ≤ min 10 (1 / 2 + ellipticForm 3 1 cube3 cube3Form (1 / 2) uBar uBar) *
            ellipticForm 3 1 cube3 cube3Form (1 / 2) uBar φ -
          ∫ x in (cube3 : Set (EuclideanSpace ℝ (Fin 3))),
            2 * wkp0ValueL2 3 1 cube3 uBar x * wkp0ValueL2 3 1 cube3 φ x := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let μ := volume.restrict (cube3 : Set E3)
  let uFn : E3 → ℝ := fun x ↦ cube3SteepG0 (x 0) * Real.sin (x 1) * Real.sin (x 2)
  have heven9998 : Even 9998 := ⟨4999, by norm_num⟩
  have heven10000 : Even 10000 := ⟨5000, by norm_num⟩
  have hz_cd : ContDiff ℝ 1 cube3ZCoord := by
    rw [show cube3ZCoord = fun s : ℝ ↦ (2 / Real.pi) * s - 1 by ext s; dsimp [cube3ZCoord]; ring]
    fun_prop
  have hg0_cd : ContDiff ℝ 1 cube3SteepG0 :=
    contDiff_const.mul ((contDiff_const.sub (hz_cd.pow 2)).add
      (contDiff_const.sub (hz_cd.pow 10000)))
  have hcd : ContDiff ℝ 1 uFn :=
    ((hg0_cd.comp (proj3 0).contDiff).mul
      (Real.contDiff_sin.comp (proj3 1).contDiff)).mul
      (Real.contDiff_sin.comp (proj3 2).contDiff)
  have hz0 : cube3ZCoord 0 = -1 := by dsimp [cube3ZCoord]; ring
  have hzπ : cube3ZCoord Real.pi = 1 := by dsimp [cube3ZCoord]; field_simp; ring
  have hg0_0 : cube3SteepG0 0 = 0 := by
    dsimp [cube3SteepG0]; rw [hz0, heven10000.neg_one_pow]; norm_num
  have hg0_π : cube3SteepG0 Real.pi = 0 := by
    dsimp [cube3SteepG0]; rw [hzπ, one_pow, one_pow]; norm_num
  have hbdry : ∀ x ∈ frontier (cube3 : Set E3), uFn x = 0 := fun x hx ↦ by
    rcases (mem_frontier_cube3 hx).2 with ⟨i, hi | hi⟩ <;>
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [uFn, hi, hg0_0, hg0_π]
  obtain ⟨uBar, hu_val, hu_grad⟩ := wkp0_of_contDiff_vanishing hcd hbdry
  have hz_cc : ∀ t ∈ Icc 0 Real.pi, |cube3ZCoord t| ≤ 1 := fun t ht ↦ by
    dsimp [cube3ZCoord]; rw [abs_le]
    have h1 : 0 ≤ 2 * t / Real.pi := div_nonneg (by linarith [ht.1]) Real.pi_pos.le
    have h2 : 2 * t / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [ht.2])
    exact ⟨by linarith, by linarith⟩
  have hg0_cc : ∀ t ∈ Icc 0 Real.pi, 0 ≤ cube3SteepG0 t ∧ cube3SteepG0 t ≤ 1 / 15 := fun t ht ↦ by
    have hz2 : cube3ZCoord t ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz_cc t ht)
    have hz2_nn : 0 ≤ cube3ZCoord t ^ 2 := sq_nonneg _
    have hz10_le : cube3ZCoord t ^ 10000 ≤ 1 := by
      rw [← heven10000.pow_abs]; exact pow_le_one₀ (abs_nonneg _) (hz_cc t ht)
    have hz10_nn : 0 ≤ cube3ZCoord t ^ 10000 := heven10000.pow_nonneg _
    dsimp [cube3SteepG0]
    generalize cube3ZCoord t ^ 2 = u2 at hz2 hz2_nn
    generalize cube3ZCoord t ^ 10000 = u1 at hz10_le hz10_nn
    exact ⟨by linarith, by linarith⟩
  have hg0_pos_oo : ∀ t ∈ Ioo 0 Real.pi, 0 < cube3SteepG0 t := fun t ht ↦ by
    have hhi : 2 * t / Real.pi - 1 < 1 := by
      linarith [(div_lt_iff₀ Real.pi_pos).mpr (by linarith [ht.2] : 2 * t < 2 * Real.pi)]
    have habs : |cube3ZCoord t| < 1 := abs_lt.mpr
      ⟨by dsimp [cube3ZCoord]; linarith [div_pos (by linarith [ht.1] : 0 < 2 * t) Real.pi_pos],
       by dsimp [cube3ZCoord]; exact hhi⟩
    have hz2 : cube3ZCoord t ^ 2 < 1 := by
      rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) habs two_ne_zero
    have hz10_le : cube3ZCoord t ^ 10000 ≤ 1 := by
      rw [← heven10000.pow_abs]; exact pow_le_one₀ (abs_nonneg _) habs.le
    dsimp [cube3SteepG0]; generalize cube3ZCoord t ^ 2 = u2 at hz2
    generalize cube3ZCoord t ^ 10000 = u1 at hz10_le; linarith
  have hu_pos_ae : ∀ᵐ x ∂μ, 0 < wkp0ValueL2 3 1 cube3 uBar x := by
    filter_upwards [ae_restrict_mem cube3.isOpen.measurableSet, hu_val] with x hxΩ hx
    rw [hx]
    exact mul_pos (mul_pos (hg0_pos_oo (x 0) (hxΩ 0))
      (Real.sin_pos_of_pos_of_lt_pi (hxΩ 1).1 (hxΩ 1).2))
      (Real.sin_pos_of_pos_of_lt_pi (hxΩ 2).1 (hxΩ 2).2)
  have huBar_pos : 0 < uBar := wkp0_pos_of_ae_pos cube3_nonempty hu_pos_ae
  have hu_le_ae : ∀ᵐ x ∂μ, wkp0ValueL2 3 1 cube3 uBar x ≤ 1 / 15 := by
    filter_upwards [ae_restrict_mem cube3.isOpen.measurableSet, hu_val] with x hxΩ hx
    rw [hx]
    have hg0_b := hg0_cc (x 0) (Ioo_subset_Icc_self (hxΩ 0))
    have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi (hxΩ 1).1.le (hxΩ 1).2.le
    have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi (hxΩ 2).1.le (hxΩ 2).2.le
    have hm1 : cube3SteepG0 (x 0) * Real.sin (x 1) ≤ 1 / 15 :=
      (mul_le_mul hg0_b.2 (Real.sin_le_one _) hs1 (by norm_num)).trans_eq (mul_one _)
    exact (mul_le_mul hm1 (Real.sin_le_one _) hs2 (by norm_num)).trans_eq (mul_one _)
  have hnorm_le : ‖wkp0ValueL2 3 1 cube3 uBar‖ ^ 2 ≤ Real.pi ^ 3 / 900 := by
    rw [norm_sq_lp_eq_integral_sq]
    have hcongr : ∫ x in (cube3 : Set E3), (wkp0ValueL2 3 1 cube3 uBar x) ^ 2 =
        ∫ x in (cube3 : Set E3),
          (cube3SteepG0 (x 0) ^ 2) * (Real.sin (x 1) ^ 2) * (Real.sin (x 2) ^ 2) :=
      integral_congr_ae (hu_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    dsimp only [E3] at hcongr
    have hsin2 : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2 = Real.pi / 2 := by
      rw [integral_sin_sq, Real.sin_zero, Real.sin_pi]; ring
    rw [hcongr, integral_cube3_prod_eq (fun t ↦ cube3SteepG0 t ^ 2)
      (fun t ↦ Real.sin t ^ 2) (fun t ↦ Real.sin t ^ 2), hsin2]
    have h1d : ∫ t in (0 : ℝ)..Real.pi, cube3SteepG0 t ^ 2 ≤ Real.pi / 225 := by
      have hi1 : IntervalIntegrable (fun t ↦ cube3SteepG0 t ^ 2) volume 0 Real.pi :=
        (hg0_cd.continuous.pow 2).intervalIntegrable 0 Real.pi
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 225 : ℝ)) volume 0 Real.pi :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hi1 hi2 fun t ht ↦ by
        have hb := hg0_cc t ht
        have hsq : cube3SteepG0 t ^ 2 ≤ (1 / 15 : ℝ) ^ 2 := pow_le_pow_left₀ hb.1 hb.2 2
        linarith
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono; linarith
    have hsin_nn : 0 ≤ Real.pi / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1d (mul_nonneg hsin_nn hsin_nn)
    linarith [show (Real.pi / 225) * ((Real.pi / 2) * (Real.pi / 2)) = Real.pi ^ 3 / 900 by ring]
  have hQ_gt : 10 < dirichletWkp0Form 3 cube3 uBar uBar := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hgrad_eq : dirichletWkp0Form 3 cube3 uBar uBar =
        ∫ x in (cube3 : Set E3), ∑ i : Fin 3, (fderiv ℝ uFn x (b i)) ^ 2 := by
      rw [dirichletWkp0Form_apply, real_inner_self_eq_norm_sq]
      change ‖TauCeti.W1p.gradient (toW1p uBar)‖ ^ 2 = _
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      refine integral_congr_ae (hu_grad.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, ← b.sum_sq_inner_left]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left]
    have hb0 : ∀ j : Fin 3, proj3 j (b 0) = if j = 0 then 1 else 0 := fun j ↦ by
      rw [proj3_apply]; change (b 0).ofLp j = _
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    have hfd_0 : ∀ x : E3, fderiv ℝ uFn x (b 0) =
        cube3SteepG0' (x 0) * Real.sin (x 1) * Real.sin (x 2) := fun x ↦ by
      rw [(hasFDerivAt_prod3 (hasDerivAt_cube3SteepG0 (x 0))
        (Real.hasDerivAt_sin (x 1)) (Real.hasDerivAt_sin (x 2))).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hb0, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        mul_one, mul_zero, add_zero]
    have hg0'_c : Continuous cube3SteepG0' := continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_cube3SteepG0' t).continuousAt
    have hge_0 : ∫ x in (cube3 : Set E3), (fderiv ℝ uFn x (b 0)) ^ 2 ≤
        dirichletWkp0Form 3 cube3 uBar uBar := by
      rw [hgrad_eq]
      have hci : ∀ i : Fin 3, Continuous (fun x : E3 ↦ (fderiv ℝ uFn x (b i)) ^ 2) := fun i ↦
        ((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
      have hcsum : Continuous (fun x : E3 ↦ ∑ i : Fin 3, (fderiv ℝ uFn x (b i)) ^ 2) := by
        simp_rw [Fin.sum_univ_three]; exact ((hci 0).add (hci 1)).add (hci 2)
      refine integral_mono_ae (((hci 0).continuousOn.integrableOn_compact
        cube3_isBounded.isCompact_closure).mono_set subset_closure)
        ((hcsum.continuousOn.integrableOn_compact
          cube3_isBounded.isCompact_closure).mono_set subset_closure)
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Fin.sum_univ_three]
          linarith [sq_nonneg (fderiv ℝ uFn x (b 1)), sq_nonneg (fderiv ℝ uFn x (b 2))])
    have hint_0_prod : ∫ x in (cube3 : Set E3), (fderiv ℝ uFn x (b 0)) ^ 2 =
        (∫ t in (0 : ℝ)..Real.pi, cube3SteepG0' t ^ 2) * (Real.pi / 2) * (Real.pi / 2) := by
      have hcongr : ∫ x in (cube3 : Set E3), (fderiv ℝ uFn x (b 0)) ^ 2 =
          ∫ x in (cube3 : Set E3),
            (cube3SteepG0' (x 0) ^ 2) * (Real.sin (x 1) ^ 2) * (Real.sin (x 2) ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hfd_0 x]; ring)
      dsimp only [E3] at hcongr
      rw [hcongr, integral_cube3_prod_eq (fun t ↦ cube3SteepG0' t ^ 2)
        (fun t ↦ Real.sin t ^ 2) (fun t ↦ Real.sin t ^ 2), integral_sin_sq,
        Real.sin_zero, Real.sin_pi]; ring
    have hpoly_lb : ∀ z : ℝ, (4000000 / (9 * Real.pi ^ 2)) * z ^ (2 * 9999) ≤
        (-(2 / (15 * Real.pi)) * (z + 5000 * z ^ 9999)) ^ 2 := fun z ↦ by
      have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hzw : 0 ≤ z * z ^ 9999 := by rw [← pow_succ']; exact heven10000.pow_nonneg z
      rw [show z ^ (2 * 9999) = (z ^ 9999) ^ 2 by rw [mul_comm, pow_mul]]
      generalize z ^ 9999 = w at hzw ⊢
      have hexp : (-(2 / (15 * Real.pi)) * (z + 5000 * w)) ^ 2 =
          (4 / (225 * Real.pi ^ 2)) * (z ^ 2 + 10000 * (z * w)) +
            (4000000 / (9 * Real.pi ^ 2)) * w ^ 2 := by field_simp; ring
      have hpos : 0 ≤ (4 / (225 * Real.pi ^ 2)) * (z ^ 2 + 10000 * (z * w)) := by positivity
      linarith
    have hz19998 : ∫ t in (0 : ℝ)..Real.pi, cube3ZCoord t ^ (2 * 9999) = Real.pi / 19999 := by
      have hprim : ∀ t ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt
          (fun s ↦ (Real.pi / 39998) * cube3ZCoord s ^ 19999) (cube3ZCoord t ^ (2 * 9999)) t :=
        fun t _ ↦ by
          refine (((hasDerivAt_cube3ZCoord t).pow 19999).const_mul (Real.pi / 39998)).congr_deriv ?_
          rw [show (19999 - 1 : ℕ) = 2 * 9999 from rfl]
          generalize cube3ZCoord t ^ (2 * 9999) = p
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((hz_cd.continuous.pow (2 * 9999)).intervalIntegrable 0 Real.pi), hzπ, hz0,
        one_pow, Odd.neg_one_pow ⟨9999, by omega⟩]
      ring
    have h1d_lb : 4000000 / (179991 * Real.pi) ≤ ∫ t in (0 : ℝ)..Real.pi, cube3SteepG0' t ^ 2 := by
      have hi_lb : IntervalIntegrable
          (fun t : ℝ ↦ (4000000 / (9 * Real.pi ^ 2)) * cube3ZCoord t ^ (2 * 9999)) volume 0
          Real.pi :=
        (continuous_const.mul (hz_cd.continuous.pow (2 * 9999))).intervalIntegrable 0 Real.pi
      have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hi_lb
        ((hg0'_c.pow 2).intervalIntegrable 0 Real.pi) fun t _ ↦ hpoly_lb (cube3ZCoord t)
      rw [intervalIntegral.integral_const_mul, hz19998] at hmono
      refine le_trans ?_ hmono
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; norm_num
    have hprod_lb : 1000000 * Real.pi / 179991 ≤
        (∫ t in (0 : ℝ)..Real.pi, cube3SteepG0' t ^ 2) * (Real.pi / 2) * (Real.pi / 2) := by
      have hmul := mul_le_mul_of_nonneg_right h1d_lb
        (by positivity : 0 ≤ (Real.pi / 2) * (Real.pi / 2))
      rw [← mul_assoc, ← mul_assoc] at hmul
      have heq : (1000000 * Real.pi / 179991 : ℝ) =
          4000000 / (179991 * Real.pi) * (Real.pi / 2) * (Real.pi / 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; norm_num
      exact heq.trans_le hmul
    have hgt10 : (10 : ℝ) < 1000000 * Real.pi / 179991 :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
    linarith [hgt10, hprod_lb, hint_0_prod, hge_0]
  have ha_eq10 : min 10 (1 / 2 + dirichletWkp0Form 3 cube3 uBar uBar) = 10 :=
    min_eq_left (by linarith)
  refine ⟨uBar, huBar_pos, hu_val, hu_le_ae, hnorm_le, hQ_gt, fun φ hφ_nn ↦ ?_⟩
  have hint_prod : Integrable (fun x ↦ 2 * wkp0ValueL2 3 1 cube3 uBar x *
      wkp0ValueL2 3 1 cube3 φ x) μ :=
    ((Lp.memLp (wkp0ValueL2 3 1 cube3 uBar)).const_mul 2).integrable_mul
      (Lp.memLp (wkp0ValueL2 3 1 cube3 φ))
  refine ⟨hint_prod, ?_⟩
  rw [ellipticForm_cube3Form_half, ellipticForm_cube3Form_half, ha_eq10]
  have hg0''_c : Continuous cube3SteepG0'' := continuous_const.mul (continuous_const.add
    (continuous_const.mul (hz_cd.continuous.pow 9998)))
  have hnegSin_c : Continuous (fun t : ℝ ↦ -Real.sin t) := Real.continuous_sin.neg
  let LFn : E3 → ℝ := fun x ↦ -(cube3SteepG0'' (x 0) * Real.sin (x 1) * Real.sin (x 2) +
    cube3SteepG0 (x 0) * (-Real.sin (x 1)) * Real.sin (x 2) +
    cube3SteepG0 (x 0) * Real.sin (x 1) * (-Real.sin (x 2)))
  have hibp : dirichletWkp0Form 3 cube3 uBar φ =
      ∫ x in (cube3 : Set E3), LFn x * wkp0ValueL2 3 1 cube3 φ x :=
    dirichletWkp0Form_eq_negLaplacian_of_prod3
      hasDerivAt_cube3SteepG0 hasDerivAt_cube3SteepG0' hg0''_c
      Real.hasDerivAt_sin Real.hasDerivAt_cos hnegSin_c
      Real.hasDerivAt_sin Real.hasDerivAt_cos hnegSin_c hu_grad φ
  have hlap_cont : Continuous LFn :=
    ((continuous_prod3 hg0''_c Real.continuous_sin Real.continuous_sin).add
      (continuous_prod3 hg0_cd.continuous hnegSin_c Real.continuous_sin)).add
      (continuous_prod3 hg0_cd.continuous Real.continuous_sin hnegSin_c) |>.neg
  have hlap_int : Integrable (fun x ↦ LFn x * wkp0ValueL2 3 1 cube3 φ x) μ :=
    (hlap_cont.continuousOn.memLp_restrict_of_subset_isCompact cube3_isBounded.isCompact_closure
      cube3.isOpen.measurableSet subset_closure 2).integrable_mul
      (Lp.memLp (wkp0ValueL2 3 1 cube3 φ))
  rw [hibp, ← integral_const_mul, ← integral_sub (hlap_int.const_mul 10) hint_prod]
  refine integral_nonneg_of_ae ?_
  have hφ_ae : (0 : E3 → ℝ) ≤ᵐ[μ] wkp0ValueL2 3 1 cube3 φ :=
    (Lp.coeFn_nonneg _).mpr (wkp0ValueL2_nonneg_iff.mp hφ_nn)
  filter_upwards [ae_restrict_mem cube3.isOpen.measurableSet, hu_val, hφ_ae] with x hxΩ hux hφx
  have hcurv : 0 ≤ -cube3SteepG0'' (x 0) := by
    have hz_nn : 0 ≤ cube3ZCoord (x 0) ^ 9998 := heven9998.pow_nonneg _
    dsimp [cube3SteepG0'']
    generalize cube3ZCoord (x 0) ^ 9998 = u98 at hz_nn
    linarith [show 0 ≤ (4 / (15 * Real.pi ^ 2)) * (1 + 49995000 * u98) by positivity]
  have hg0_nn : 0 ≤ cube3SteepG0 (x 0) := (hg0_pos_oo (x 0) (hxΩ 0)).le
  have hs1 : 0 ≤ Real.sin (x 1) := Real.sin_nonneg_of_nonneg_of_le_pi (hxΩ 1).1.le (hxΩ 1).2.le
  have hs2 : 0 ≤ Real.sin (x 2) := Real.sin_nonneg_of_nonneg_of_le_pi (hxΩ 2).1.le (hxΩ 2).2.le
  have hdiff_nn : 0 ≤ 10 * LFn x - 2 * wkp0ValueL2 3 1 cube3 uBar x := by
    rw [hux]; dsimp only [uFn, LFn]
    rw [show 10 * -(cube3SteepG0'' (x 0) * Real.sin (x 1) * Real.sin (x 2) +
        cube3SteepG0 (x 0) * (-Real.sin (x 1)) * Real.sin (x 2) +
        cube3SteepG0 (x 0) * Real.sin (x 1) * (-Real.sin (x 2))) -
        2 * (cube3SteepG0 (x 0) * Real.sin (x 1) * Real.sin (x 2)) =
        10 * (-cube3SteepG0'' (x 0)) * Real.sin (x 1) * Real.sin (x 2) +
          18 * cube3SteepG0 (x 0) * Real.sin (x 1) * Real.sin (x 2) by ring]
    positivity
  change (0 : ℝ) ≤ _
  exact (mul_nonneg hdiff_nn hφx).trans_eq (by ring)

private lemma cube3_coerc_34 (w : TauCeti.Wkp0 volume cube3 2 1) :
    (3 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ellipticForm 3 1 cube3 cube3Form (1 / 2) w w := by
  rw [ellipticForm_cube3Form_half]; linarith [wkp0_norm_sq_eq w, rayleigh_cube3_le w]

private lemma cube3_coerc_gard (w : TauCeti.Wkp0 volume cube3 2 1) :
    1 * ‖w‖ ^ 2 ≤ cube3Form w w + (3 / 2 : ℝ) * ‖wkp0ValueL2 3 1 cube3 w‖ ^ 2 := by
  rw [cube3Form_apply, real_inner_self_eq_norm_sq]; linarith [wkp0_norm_sq_eq w]

private lemma cube3_contradiction_aux {q ip nw nu : ℝ}
    (hip : 0 < ip) (hφ : min 10 (1 / 2 + q) * (3 * ip) = 2 * ip)
    (hw : min 10 (1 / 2 + q) * q = 2 * nw) (hle : nw ≤ nu) (hnu : nu ≤ Real.pi ^ 3 / 900) :
    False := by
  have ha : min 10 (1 / 2 + q) = 2 / 3 := by
    have hfac : (3 * min 10 (1 / 2 + q) - 2) * ip = 0 :=
      (show (3 * min 10 (1 / 2 + q) - 2) * ip =
        min 10 (1 / 2 + q) * (3 * ip) - 2 * ip by ring).trans (sub_eq_zero.mpr hφ)
    linarith [(mul_eq_zero.mp hfac).resolve_right hip.ne']
  have hq : q = 1 / 6 := by
    rcases le_total 10 (1 / 2 + q) with h | h
    · rw [min_eq_left h] at ha; norm_num at ha
    · rw [min_eq_right h] at ha; linarith
  rw [ha, hq] at hw
  have hpi3 : Real.pi ^ 3 < 50 :=
    (pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)).trans (by norm_num)
  linarith

private lemma cube3_not_orderInterval_sol
    {φ₁ uBar : TauCeti.Wkp0 volume cube3 2 1}
    (hφ₁_val : (wkp0ValueL2 3 1 cube3 φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict cube3]
      fun x ↦ Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2))
    (hφ₁_weak : ∀ v : TauCeti.Wkp0 volume cube3 2 1,
      dirichletWkp0Form 3 cube3 φ₁ v =
        3 * ⟪wkp0ValueL2 3 1 cube3 φ₁, wkp0ValueL2 3 1 cube3 v⟫_ℝ)
    (hnorm_uBar : ‖wkp0ValueL2 3 1 cube3 uBar‖ ^ 2 ≤ Real.pi ^ 3 / 900) :
    ¬ ∃ w : TauCeti.Wkp0 volume cube3 2 1,
      0 ≤ w ∧ w ≤ uBar ∧ w ≠ 0 ∧
        IsAutonomousNonlocalWeakSolution 3 1 cube3 cube3Form (1 / 2)
          (fun s ↦ min 10 (1 / 2 + s)) (fun _ y ↦ 2 * y) w := by
  rintro ⟨w, hw0, hw_le, hw_ne, hw_sol⟩
  rw [isAutonomousNonlocalWeakSolution_iff] at hw_sol
  let μ := volume.restrict (cube3 : Set (EuclideanSpace ℝ (Fin 3)))
  have hae_nonneg : 0 ≤ᵐ[μ] fun x ↦ wkp0ValueL2 3 1 cube3 φ₁ x * wkp0ValueL2 3 1 cube3 w x := by
    filter_upwards [ae_restrict_mem cube3.isOpen.measurableSet,
      (Lp.coeFn_nonneg _).mpr (wkp0ValueL2_nonneg_iff.mp hw0), hφ₁_val] with x hxΩ hwx hφx
    rw [hφx]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (hxΩ 0).1.le (hxΩ 0).2.le)
      (Real.sin_nonneg_of_nonneg_of_le_pi (hxΩ 1).1.le (hxΩ 1).2.le))
      (Real.sin_nonneg_of_nonneg_of_le_pi (hxΩ 2).1.le (hxΩ 2).2.le)) hwx
  have hinner_pos : 0 < ⟪wkp0ValueL2 3 1 cube3 w, wkp0ValueL2 3 1 cube3 φ₁⟫_ℝ := by
    have hnn_int : 0 ≤ ⟪wkp0ValueL2 3 1 cube3 w, wkp0ValueL2 3 1 cube3 φ₁⟫_ℝ := by
      rw [real_inner_comm, L2.inner_def]; exact integral_nonneg_of_ae (hae_nonneg.mono fun _ hx ↦
        by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]; exact hx)
    refine lt_of_le_of_ne hnn_int fun h0 ↦ hw_ne ?_
    have hint_zero : ∫ x, wkp0ValueL2 3 1 cube3 φ₁ x * wkp0ValueL2 3 1 cube3 w x ∂μ = 0 := by
      rw [L2.inner_def] at h0; simpa only [RCLike.inner_apply, conj_trivial] using h0.symm
    have hint_able : Integrable (fun x ↦ wkp0ValueL2 3 1 cube3 φ₁ x *
        wkp0ValueL2 3 1 cube3 w x) μ :=
      (Lp.memLp (wkp0ValueL2 3 1 cube3 φ₁)).integrable_mul (Lp.memLp (wkp0ValueL2 3 1 cube3 w))
    have hae_w0 : (wkp0ValueL2 3 1 cube3 w : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μ] 0 := by
      filter_upwards [ae_restrict_mem cube3.isOpen.measurableSet, hφ₁_val,
        (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_able).mp hint_zero] with
          x hxΩ hφx hprod
      have hφ_pos : 0 < wkp0ValueL2 3 1 cube3 φ₁ x := by
        rw [hφx]
        exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (hxΩ 0).1 (hxΩ 0).2)
          (Real.sin_pos_of_pos_of_lt_pi (hxΩ 1).1 (hxΩ 1).2))
          (Real.sin_pos_of_pos_of_lt_pi (hxΩ 2).1 (hxΩ 2).2)
      exact (mul_eq_zero.mp hprod).resolve_left hφ_pos.ne'
    exact wkp0ValueL2_injective 3 1 cube3
      (Lp.ext (hae_w0.trans (Lp.coeFn_zero ℝ 2 μ).symm) |>.trans (map_zero _).symm)
  have htest_φ : min 10 (1 / 2 + dirichletWkp0Form 3 cube3 w w) *
      (3 * ⟪wkp0ValueL2 3 1 cube3 w, wkp0ValueL2 3 1 cube3 φ₁⟫_ℝ) =
      2 * ⟪wkp0ValueL2 3 1 cube3 w, wkp0ValueL2 3 1 cube3 φ₁⟫_ℝ := by
    have h := (hw_sol φ₁).2
    rw [ellipticForm_cube3Form_half w w, ellipticForm_cube3Form_half w φ₁,
      dirichletWkp0Form_symm 3 cube3 w φ₁, hφ₁_weak w, real_inner_comm] at h
    rw [h, L2.inner_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring)
  have htest_w : min 10 (1 / 2 + dirichletWkp0Form 3 cube3 w w) * dirichletWkp0Form 3 cube3 w w =
      2 * ‖wkp0ValueL2 3 1 cube3 w‖ ^ 2 := by
    have h := (hw_sol w).2
    rw [ellipticForm_cube3Form_half w w] at h
    rw [h, norm_sq_lp_eq_integral_sq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact cube3_contradiction_aux hinner_pos htest_φ htest_w
    (pow_le_pow_left₀ (norm_nonneg _) (norm_wkp0ValueL2_le_of_nonneg_of_le hw0 hw_le) 2) hnorm_uBar

/-- On the Lipschitz 3D cube $\Omega_3 = (0, \pi)^3 \subset \mathbb{R}^3$ ($m = 1, N = 3 > 2$)
with $p_A(u, v) = \langle \nabla u, \nabla v \rangle_{L^2} - \frac{1}{2}\langle u, v \rangle_{L^2}$,
$\lambda_0 = \frac{1}{2}$ (so $A + \lambda_0 I = -\Delta$ with $\mu_1 = 3$),
$a(s) = \min(10, \frac{1}{2} + s) \in [\frac{1}{2}, 10]$, $f(x, y) = 2y$, $F(x, y) = y^2$,
$c_0 = 2$, and $C_0 = -2$ (so $\mu_1(A + C_0 I) = \frac{1}{2} > 0$), all Section 1 and Section 3
growth, dissipativity, coercivity, and energy hypotheses hold simultaneously (global Lipschitz
`\eqref{CCondf1}` (`(6)`), `\eqref{CCCCCondf2}` (`(8)`), `\eqref{EDswa}` (`(19)`),
$a(0)\mu_1 = \frac{3}{2} < 2 = c_0$, $F(x, y) \ge \frac{c_0}{2} y^2$), and there exists a
non-constant positive weak supersolution $0 < \overline{u} \in H_0^1(\Omega_3)$ with
$\overline{u} \le \frac{1}{15}$ a.e., yet NO nonzero $w \in [0, \overline{u}]$ is a weak solution
(whereas Section 1 lines 77–78 specify $\mathcal{C}^{2m+\mu}$ boundary regularity and $m > 1$,
both honored by `refutes_theorem32_orderInterval_biharmonic` on $B(0, 1) \subset \mathbb{R}^5$).
-/
theorem exists_threeDim_nonlocal_orderInterval_refutation :
    let Ω₃ : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨{x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Ioo 0 Real.pi},
        (Set.ofPred_forall _ ▸ isOpen_iInter_of_finite fun i : Fin 3 ↦
          isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i) : _)⟩
    let pA : TauCeti.Wkp0 volume Ω₃ 2 1 →L[ℝ] TauCeti.Wkp0 volume Ω₃ 2 1 →L[ℝ] ℝ :=
      dirichletWkp0Form 3 Ω₃ -
        (1 / 2 : ℝ) • ((innerSL ℝ).bilinearComp (wkp0ValueL2 3 1 Ω₃) (wkp0ValueL2 3 1 Ω₃) :
          TauCeti.Wkp0 volume Ω₃ 2 1 →L[ℝ] TauCeti.Wkp0 volume Ω₃ 2 1 →L[ℝ] ℝ)
    let lam₀ : ℝ := 1 / 2
    let a : ℝ → ℝ := fun s ↦ min 10 (1 / 2 + s)
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ y ↦ 2 * y
    let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ y ↦ y ^ 2
    let c₀ : ℝ := 2
    let C₀ : ℝ := -2
    IsBounded (Ω₃ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (Ω₃ : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧
      2 < sobolevCriticalExp 3 1 ∧
      (∀ u v, pA u v = dirichletWkp0Form 3 Ω₃ u v -
        (1 / 2 : ℝ) * ⟪wkp0ValueL2 3 1 Ω₃ u, wkp0ValueL2 3 1 Ω₃ v⟫_ℝ) ∧
      (∀ u v, pA u v = pA v u) ∧
      (∀ u v, ellipticForm 3 1 Ω₃ pA lam₀ u v = dirichletWkp0Form 3 Ω₃ u v) ∧
      (∀ w : TauCeti.Wkp0 volume Ω₃ 2 1,
        (3 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ellipticForm 3 1 Ω₃ pA lam₀ w w) ∧
      (∀ w : TauCeti.Wkp0 volume Ω₃ 2 1,
        1 * ‖w‖ ^ 2 ≤ pA w w + (3 / 2 : ℝ) * ‖wkp0ValueL2 3 1 Ω₃ w‖ ^ 2) ∧
      firstEigenvalue 3 1 Ω₃ pA lam₀ = 3 ∧
      firstEigenvalue 3 1 Ω₃ pA C₀ = 1 / 2 ∧
      0 < firstEigenvalue 3 1 Ω₃ pA C₀ ∧
      Continuous a ∧ Monotone a ∧ (∀ s : ℝ, 0 ≤ s → 1 / 2 ≤ a s ∧ a s ≤ 10) ∧
      Continuous (Function.uncurry f) ∧
      (1 ≤ (1 : ℝ) ∧ (1 : ℝ) + 1 ≤ sobolevCriticalExp 3 1) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (y₁ y₂ : ℝ),
        |f x y₁ - f x y₂| ≤
          2 * |y₁ - y₂| * (|y₁| ^ ((1 : ℝ) - 1) + |y₂| ^ ((1 : ℝ) - 1) + 1)) ∧
      (∀ x y, y * f x y ≤ -C₀ * y ^ 2 + 0 * y) ∧
      (∀ x y, F x y = ∫ θ in (0 : ℝ)..y, f x θ) ∧
      (∀ x y, 1 ≤ |y| → 0 < 2 * F x y ∧ 2 * F x y ≤ y * f x y) ∧
      a 0 * firstEigenvalue 3 1 Ω₃ pA lam₀ < c₀ ∧
      (∀ x y, (c₀ / 2) * y ^ 2 ≤ F x y) ∧
      ∃ uBar : TauCeti.Wkp0 volume Ω₃ 2 1,
        0 < uBar ∧
        (wkp0ValueL2 3 1 Ω₃ uBar : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω₃]
          (fun x ↦ (1 / 30 : ℝ) * ((1 - (2 * x 0 / Real.pi - 1) ^ 2) +
            (1 - (2 * x 0 / Real.pi - 1) ^ 10000)) * Real.sin (x 1) * Real.sin (x 2)) ∧
        (∀ᵐ x ∂volume.restrict (Ω₃ : Set (EuclideanSpace ℝ (Fin 3))),
          wkp0ValueL2 3 1 Ω₃ uBar x ≤ 1 / 15) ∧
        (∀ φ : TauCeti.Wkp0 volume Ω₃ 2 1, 0 ≤ φ →
          Integrable (fun x ↦ f x (wkp0ValueL2 3 1 Ω₃ uBar x) * wkp0ValueL2 3 1 Ω₃ φ x)
            (volume.restrict (Ω₃ : Set (EuclideanSpace ℝ (Fin 3)))) ∧
          0 ≤ a (ellipticForm 3 1 Ω₃ pA lam₀ uBar uBar) *
              ellipticForm 3 1 Ω₃ pA lam₀ uBar φ -
            ∫ x in (Ω₃ : Set (EuclideanSpace ℝ (Fin 3))),
              f x (wkp0ValueL2 3 1 Ω₃ uBar x) * wkp0ValueL2 3 1 Ω₃ φ x) ∧
        ¬ ∃ w : TauCeti.Wkp0 volume Ω₃ 2 1,
          0 ≤ w ∧ w ≤ uBar ∧ w ≠ 0 ∧
            IsAutonomousNonlocalWeakSolution 3 1 Ω₃ pA lam₀ a f w := by
  intro Ω₃ pA lam₀ a f F c₀ C₀
  refine ⟨cube3_isBounded, cube3_nonempty, two_lt_sobolevCriticalExp le_rfl (by norm_num),
    cube3Form_apply, cube3Form_symm, ellipticForm_cube3Form_half, cube3_coerc_34, cube3_coerc_gard,
    (firstEigenvalue_cube3Form (1 / 2)).trans (by norm_num),
    (firstEigenvalue_cube3Form (-2)).trans (by norm_num),
    ?_,
    continuous_const.min (continuous_const.add continuous_id),
    fun _ _ h ↦ min_le_min_left 10 (by linarith),
    fun s hs ↦ ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩,
    continuous_const.mul continuous_snd, ⟨le_rfl, by rw [sobolevCriticalExp_def]; norm_num⟩,
    fun _ y₁ y₂ ↦ by
      dsimp only [f]; rw [sub_self, Real.rpow_zero, Real.rpow_zero, ← mul_sub, abs_mul,
        show |(2 : ℝ)| = 2 by norm_num]; nlinarith [abs_nonneg (y₁ - y₂)],
    fun _ y ↦ by ring_nf; linarith,
    fun _ y ↦ by
      dsimp only [F, f]
      have hc : Continuous (fun θ : ℝ ↦ 2 * θ) := continuous_const.mul continuous_id
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ (hasDerivAt_pow 2 θ).congr_deriv (by norm_num)) (hc.intervalIntegrable 0 y)]
      ring,
    fun _ y hy ↦ by
      have hy2 : 1 ≤ y ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
      exact ⟨by linarith, by ring_nf; linarith⟩,
    ?_,
    fun _ y ↦ by ring_nf; linarith,
    ?_⟩
  · rw [show firstEigenvalue 3 1 Ω₃ pA C₀ = 1 / 2 from
      (firstEigenvalue_cube3Form (-2)).trans (by norm_num)]; norm_num
  · rw [show a 0 = (1 / 2 : ℝ) by dsimp only [a]; norm_num,
      show firstEigenvalue 3 1 Ω₃ pA lam₀ = 3 from
        (firstEigenvalue_cube3Form (1 / 2)).trans (by norm_num)]; norm_num
  · let hsup := exists_cube3_steep_supersol
    let heig := exists_firstEigenfunction_cube3
    exact ⟨hsup.choose, hsup.choose_spec.1, hsup.choose_spec.2.1, hsup.choose_spec.2.2.1,
      hsup.choose_spec.2.2.2.2.2,
      cube3_not_orderInterval_sol heig.choose_spec.1 heig.choose_spec.2.2.2
        hsup.choose_spec.2.2.2.1⟩

/-! ### 3. Backwards-sign primitive with nonnegativity of `nonlocalEnergy` on $H_0^m(\Omega)$ -/

/-- Under all standing Section 1 and Section 3 hypotheses ($1 \le m$, $2m < N$, bounded nonempty
$\Omega$, symmetric elliptic form $p_A$ with coercivity $C_1 > 0$), taking $a(s) = 1$,
$\mu_1 = \mathrm{firstEigenvalue}\;N\;m\;\Omega\;p_A\;\lambda_0 > 0$, $c_2 = \mu_1 / 4$,
$f(x, y) = 2 c_2 y - \frac{2(1 + c_2) y}{(1 + y^2)^2}$,
$F(x, y) = c_2 y^2 - \frac{(1 + c_2) y^2}{1 + y^2}$, $c_0 = \mu_1 + 1$, and $C_0 = -2 c_2$
simultaneously satisfies $F(x, y) = \int_0^y f(x, \theta)\,d\theta$, global Lipschitz
`\eqref{CCondf1}` (`(6)`), dissipativity `\eqref{CCCCCondf2}` (`(8)`) with
$\mu_1(A + (\lambda_0 + C_0)I) > 0$, Ambrosetti–Rabinowitz `\eqref{EDswa}` (`(19)`) for
$|y| \ge \sqrt{2 / c_2}$, $a(0)\mu_1 < c_0$, and the paper's backwards-sign lower bound
$F(x, y) \ge -c_0 |y|^2$, yet `nonlocalEnergy` is nonnegative on all of $H_0^m(\Omega)$ and never
negative along $\delta \varphi_1$. -/
theorem exists_backwardsSign_primitive_nonneg_energy
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) {lam₀ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w) :
    let μ₁ : ℝ := firstEigenvalue N m Ω pA lam₀
    let c₂ : ℝ := μ₁ / 4
    ∃ (a : ℝ → ℝ) (f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
      (φ₁ : TauCeti.Wkp0 volume Ω 2 m) (c₀ C₀ : ℝ),
      Continuous a ∧ Monotone a ∧ (∀ s : ℝ, 1 ≤ a s) ∧
      0 < μ₁ ∧ a 0 * μ₁ < c₀ ∧ 2 < sobolevCriticalExp N m ∧
      ‖wkp0ValueL2 N m Ω φ₁‖ = 1 ∧ φ₁ ≠ 0 ∧
      ellipticForm N m Ω pA lam₀ φ₁ φ₁ = μ₁ ∧
      (∀ x y, F x y = ∫ θ in (0 : ℝ)..y, f x θ) ∧
      (∀ x, Continuous (f x)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ (x : EuclideanSpace ℝ (Fin N)) (y₁ y₂ : ℝ),
        |f x y₁ - f x y₂| ≤
          c * |y₁ - y₂| * (|y₁| ^ ((1 : ℝ) - 1) + |y₂| ^ ((1 : ℝ) - 1) + 1)) ∧
      (∀ x y, y * f x y ≤ -C₀ * y ^ 2 + 0 * y) ∧
      0 < firstEigenvalue N m Ω pA (lam₀ + C₀) ∧
      (0 < Real.sqrt (2 / c₂) ∧
        ∀ x y, Real.sqrt (2 / c₂) ≤ |y| → 0 < 2 * F x y ∧ 2 * F x y ≤ y * f x y) ∧
      (∀ x y, -c₀ * |y| ^ 2 ≤ F x y) ∧
      (∀ u : TauCeti.Wkp0 volume Ω 2 m,
        Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω u x))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ∧
      (∀ u : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ nonlocalEnergy N m Ω pA lam₀ a F u) ∧
      (∀ δ : ℝ, ¬ nonlocalEnergy N m Ω pA lam₀ a F (δ • φ₁) < 0) := by
  dsimp only
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let μ₁ : ℝ := firstEigenvalue N m Ω pA lam₀
  let c₂ : ℝ := μ₁ / 4
  have hμ₁_pos : 0 < μ₁ := firstEigenvalue_pos hΩ_ne hC₁ hcoerc
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
  obtain ⟨φ₁, hφ₁_norm, hφ₁_ne, hφ₁_val, _⟩ :=
    exists_firstEigenfunction hm hΩ hΩ_ne hpA hC₁ hcoerc
  have hcrit : 2 < sobolevCriticalExp N m := two_lt_sobolevCriticalExp hm hN
  have hellip_nn : ∀ u : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ ellipticForm N m Ω pA lam₀ u u :=
    fun u ↦ (mul_nonneg hC₁.le (sq_nonneg ‖u‖)).trans (hcoerc u)
  let a : ℝ → ℝ := fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
    fun _ y ↦ 2 * c₂ * y - 2 * (1 + c₂) * y / (1 + y ^ 2) ^ 2
  let F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
    fun _ y ↦ c₂ * y ^ 2 - (1 + c₂) * y ^ 2 / (1 + y ^ 2)
  let c₀ : ℝ := μ₁ + 1
  let C₀ : ℝ := -2 * c₂
  have hf_cont : ∀ x, Continuous (f x) := fun _ ↦
    (continuous_const.mul continuous_id).sub ((continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_pow 2)).pow 2) fun _ ↦ by positivity)
  have hF_deriv : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2 - (1 + c₂) * s ^ 2 / (1 + s ^ 2))
      (2 * c₂ * y - 2 * (1 + c₂) * y / (1 + y ^ 2) ^ 2) y := fun y ↦ by
    have hden : 1 + y ^ 2 ≠ 0 := by positivity
    refine (((hasDerivAt_pow 2 y).const_mul c₂).sub
      (((hasDerivAt_pow 2 y).const_mul (1 + c₂)).div ((hasDerivAt_pow 2 y).const_add 1)
        hden)).congr_deriv ?_
    norm_num; field_simp [hden]; ring
  have hF_prim : ∀ x y, F x y = ∫ θ in (0 : ℝ)..y, f x θ := fun x y ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF_deriv θ)
      ((hf_cont x).intervalIntegrable 0 y)]
    dsimp [F]; simp
  have hf_deriv : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ f 0 s)
      (2 * c₂ - 2 * (1 + c₂) * (1 - 3 * y ^ 2) / (1 + y ^ 2) ^ 3) y := fun y ↦ by
    have h1y : 1 + y ^ 2 ≠ 0 := by positivity
    refine (((hasDerivAt_id y).const_mul (2 * c₂)).sub
      (((hasDerivAt_id y).const_mul (2 * (1 + c₂))).div
        (((hasDerivAt_pow 2 y).const_add 1).pow 2) (by dsimp; positivity))).congr_deriv ?_
    norm_num; field_simp [h1y]; ring
  have hf_lip : ∀ (x : EuclideanSpace ℝ (Fin N)) (y₁ y₂ : ℝ), |f x y₁ - f x y₂| ≤
      (6 + 8 * c₂) * |y₁ - y₂| * (|y₁| ^ ((1 : ℝ) - 1) + |y₂| ^ ((1 : ℝ) - 1) + 1) := by
    have hbound_deriv : ∀ c : ℝ, |2 * c₂ - 2 * (1 + c₂) * (1 - 3 * c ^ 2) / (1 + c ^ 2) ^ 3| ≤
        6 + 8 * c₂ := fun c ↦ by
      have hc3 : 1 + c ^ 2 ≤ (1 + c ^ 2) ^ 3 :=
        le_self_pow₀ (by linarith [sq_nonneg c]) (by norm_num)
      have hnum : |1 - 3 * c ^ 2| ≤ 3 * (1 + c ^ 2) ^ 3 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg c]
      have hfrac : |2 * (1 + c₂) * (1 - 3 * c ^ 2) / (1 + c ^ 2) ^ 3| ≤ 6 * (1 + c₂) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < (1 + c ^ 2) ^ 3), abs_mul,
          abs_of_pos (by linarith : 0 < 2 * (1 + c₂)), div_le_iff₀ (by positivity)]
        nlinarith
      linarith [abs_sub (2 * c₂) (2 * (1 + c₂) * (1 - 3 * c ^ 2) / (1 + c ^ 2) ^ 3),
        abs_of_pos (by positivity : 0 < 2 * c₂)]
    have hlip_0 : ∀ y₁ y₂ : ℝ, |f 0 y₁ - f 0 y₂| ≤ (6 + 8 * c₂) * |y₁ - y₂| := fun y₁ y₂ ↦ by
      rcases eq_or_ne y₁ y₂ with rfl | hne
      · simp
      · wlog hlt : y₁ < y₂ generalizing y₁ y₂
        · rw [abs_sub_comm, abs_sub_comm y₁ y₂]
          exact this y₂ y₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f 0 s)
          (fun s ↦ 2 * c₂ - 2 * (1 + c₂) * (1 - 3 * s ^ 2) / (1 + s ^ 2) ^ 3)
          hlt (hf_cont 0).continuousOn fun s _ ↦ hf_deriv s
        rw [abs_sub_comm, abs_sub_comm y₁ y₂, abs_of_pos (sub_pos.mpr hlt),
          show f 0 y₂ - f 0 y₁ = (2 * c₂ - 2 * (1 + c₂) * (1 - 3 * c ^ 2) / (1 + c ^ 2) ^ 3) *
            (y₂ - y₁) by rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
          abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right (hbound_deriv c) (sub_pos.mpr hlt).le
    intro x y₁ y₂; rw [sub_self, Real.rpow_zero, Real.rpow_zero]; change |f 0 y₁ - f 0 y₂| ≤ _
    nlinarith [hlip_0 y₁ y₂, mul_nonneg (by positivity : 0 ≤ 6 + 8 * c₂) (abs_nonneg (y₁ - y₂))]
  have hcoerc_shift : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      (C₁ / 2) * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA (lam₀ + C₀) w w := fun w ↦ by
    have hray := firstEigenvalue_mul_norm_sq_le hellip_nn w
    have hsplit : ellipticForm N m Ω pA (lam₀ + C₀) w w =
        ellipticForm N m Ω pA lam₀ w w - (μ₁ / 2) * ‖wkp0ValueL2 N m Ω w‖ ^ 2 := by
      rw [ellipticForm_apply, ellipticForm_apply, real_inner_self_eq_norm_sq]; dsimp [C₀, c₂]; ring
    rw [hsplit]; dsimp [μ₁] at *; linarith [hcoerc w]
  have heig_shift : 0 < firstEigenvalue N m Ω pA (lam₀ + C₀) :=
    firstEigenvalue_pos hΩ_ne (half_pos hC₁) hcoerc_shift
  have hsq_int : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ (wkp0ValueL2 N m Ω u x) ^ 2) μ := fun u ↦
    (L2.integrable_inner (𝕜 := ℝ) (wkp0ValueL2 N m Ω u) (wkp0ValueL2 N m Ω u)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  have hint_F : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω u x)) μ := fun u ↦ by
    have hF_cont : Continuous fun y : ℝ ↦ c₂ * y ^ 2 - (1 + c₂) * y ^ 2 / (1 + y ^ 2) :=
      (continuous_const.mul (continuous_pow 2)).sub ((continuous_const.mul (continuous_pow 2)).div
        (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity)
    refine ((hsq_int u).const_mul (1 + c₂)).mono'
      (hF_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; let y := wkp0ValueL2 N m Ω u x
    have hfrac : (1 + c₂) * y ^ 2 / (1 + y ^ 2) ≤ (1 + c₂) * y ^ 2 :=
      div_le_self (by positivity) (by linarith [sq_nonneg y])
    have hfrac_nn : 0 ≤ (1 + c₂) * y ^ 2 / (1 + y ^ 2) := by positivity
    dsimp [F]; constructor <;> nlinarith [sq_nonneg y]
  have hnn : ∀ u : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ nonlocalEnergy N m Ω pA lam₀ a F u := fun u ↦ by
    rw [nonlocalEnergy_apply]; dsimp only [a]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hray := firstEigenvalue_mul_norm_sq_le hellip_nn u
    have hF_ub : ∫ x, F x (wkp0ValueL2 N m Ω u x) ∂μ ≤ c₂ * ‖wkp0ValueL2 N m Ω u‖ ^ 2 :=
      (integral_mono_ae (hint_F u) ((hsq_int u).const_mul c₂)
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp [F]
          linarith [show 0 ≤ (1 + c₂) * (wkp0ValueL2 N m Ω u x) ^ 2 /
            (1 + (wkp0ValueL2 N m Ω u x) ^ 2) by positivity])).trans_eq
        (by rw [integral_const_mul, norm_sq_lp_eq_integral_sq])
    dsimp only [c₂, μ] at hF_ub
    change μ₁ * ‖wkp0ValueL2 N m Ω u‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ u u at hray
    linarith [mul_nonneg hμ₁_pos.le (sq_nonneg ‖wkp0ValueL2 N m Ω u‖)]
  refine ⟨a, f, F, φ₁, c₀, C₀, continuous_const, monotone_const, fun _ ↦ le_rfl,
    hμ₁_pos, by dsimp [a, c₀]; linarith, hcrit, hφ₁_norm, hφ₁_ne, hφ₁_val, hF_prim, hf_cont,
    ⟨6 + 8 * c₂, by positivity, hf_lip⟩, ?_, heig_shift, ?_, ?_, hint_F, hnn,
    fun δ ↦ not_lt.mpr (hnn (δ • φ₁))⟩
  · intro x y; dsimp [f, C₀]
    rw [show y * (2 * c₂ * y - 2 * (1 + c₂) * y / (1 + y ^ 2) ^ 2) =
      2 * c₂ * y ^ 2 - 2 * (1 + c₂) * y ^ 2 / (1 + y ^ 2) ^ 2 by ring]
    linarith [show 0 ≤ 2 * (1 + c₂) * y ^ 2 / (1 + y ^ 2) ^ 2 by positivity]
  · refine ⟨Real.sqrt_pos.mpr (by positivity), fun _ y hy ↦ ?_⟩
    have hy2 : 2 / c₂ ≤ y ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
      rwa [Real.sq_sqrt (by positivity), sq_abs] at hsq
    have hcy2 : 2 ≤ c₂ * y ^ 2 := (div_le_iff₀' hc₂_pos).mp hy2
    have hden_pos : 0 < 1 + y ^ 2 := by positivity
    have hF_fac : 2 * F 0 y = 2 * y ^ 2 * (c₂ * y ^ 2 - 1) / (1 + y ^ 2) := by
      dsimp [F]; field_simp [hden_pos.ne']; ring
    have hdiff : y * f 0 y - 2 * F 0 y = 2 * (1 + c₂) * y ^ 4 / (1 + y ^ 2) ^ 2 := by
      dsimp [f, F]; field_simp [hden_pos.ne']; ring
    exact ⟨by change 0 < 2 * F 0 y; rw [hF_fac]
              exact div_pos (mul_pos (mul_pos two_pos (lt_of_lt_of_le (by positivity) hy2))
                (by linarith)) hden_pos,
      by change 2 * F 0 y ≤ y * f 0 y
         linarith [hdiff, show 0 ≤ 2 * (1 + c₂) * y ^ 4 / (1 + y ^ 2) ^ 2 by positivity]⟩
  · intro x y; dsimp [F, c₀]; rw [sq_abs]
    have hfrac : (1 + c₂) * y ^ 2 / (1 + y ^ 2) ≤ (1 + c₂) * y ^ 2 :=
      div_le_self (by positivity) (by linarith [sq_nonneg y])
    nlinarith [sq_nonneg y]

/-! ### 4. Mild-solution comparison counterexample without quasimonotonicity -/

/-- On $\mathbb{R}^2$ with the identity strongly continuous semigroup, there exist $1$-Lipschitz
reactions $\ell \le g$ preserving the nonnegative cone under every shift $\gamma \ge 0$ and
nonnegative mild solutions $v, u : [0, 1] \to \mathbb{R}^2$ with $v(0) = u(0) = 0$ such that
$v(1) \not\le u(1)$, showing that comparison fails without quasimonotonicity. -/
theorem exists_nonQuasimonotone_comparison_failure :
    ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Fin 2 → ℝ))
      (ℓ g : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v u : ℝ → (Fin 2 → ℝ)),
      S.IsPositive ∧
      (∀ μ : ℝ, 0 < μ → ∀ x : Fin 2 → ℝ, 0 ≤ x → 0 ≤ S.generator.resolvent μ x) ∧
      (∀ t x y, ‖ℓ t x - ℓ t y‖ ≤ ‖x - y‖ ∧ ‖g t x - g t y‖ ≤ ‖x - y‖) ∧
      (∀ (γ : ℝ), 0 ≤ γ → ∀ (t : ℝ) (x : Fin 2 → ℝ), 0 ≤ x →
        0 ≤ γ • x + ℓ t x ∧ 0 ≤ γ • x + g t x) ∧
      (∀ t x, ℓ t x ≤ g t x) ∧
      Analysis.Semigroups.IsMildSolutionOn S ℓ 0 1 v ∧
      Analysis.Semigroups.IsMildSolutionOn S g 0 1 u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t ∧ 0 ≤ u t) ∧ v 0 ≤ u 0 ∧ ¬ v 1 ≤ u 1 := by
  have hw := Analysis.Semigroups.exists_mildSolutionOn_not_le_without_quasimonotonicity
  dsimp only at hw
  rcases hw with ⟨hS_pos, hres, hlip, hnn, hle, hv_sol, hu_sol, hv0, hu0, hnot_le⟩
  refine ⟨TauCeti.Semigroups.StronglyContinuousSemigroup.id (Fin 2 → ℝ),
    fun _ x ↦ ![0, max (1 - max (x 0) 0) 0], fun _ x ↦ ![1, max (1 - max (x 0) 0) 0],
    fun t ↦ ![0, t], fun t ↦ ![t, t - t ^ 2 / 2],
    hS_pos, hres, hlip, hnn, hle, hv_sol, hu_sol, ?_, by dsimp only; rw [hv0, hu0], hnot_le⟩
  intro t ht; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [ht.1]
  nlinarith [ht.1, ht.2]

end Papers.arxiv_2507_20257

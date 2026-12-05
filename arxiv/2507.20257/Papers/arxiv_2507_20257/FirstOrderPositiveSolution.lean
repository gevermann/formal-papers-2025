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
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import Papers.arxiv_2507_20257.AutonomousEnergy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# First-Order Positive Stationary Solutions via Stampacchia Clamping

Repaired first-order ($m = 1$) positive stationary existence theory under standard Lean axioms
for $a\big(\langle (A + \lambda_0 I) u, u \rangle\big) (A + \lambda_0 I) u = f(x, u)$ on
$H_0^1(\Omega)$ (`TauCeti.Wkp0 volume Ω 2 1`):

1. Principal Dirichlet form `dirichletWkp0Form`, coercivity
   (`coercive_ellipticForm_dirichletWkp0Form`), and closed convex clamping set `clampIntervalSet`.
2. Negative energy test function in $\mathcal{M}_{\overline{c}}$ from clamped $|\varphi_1|$
   (`exists_clampInterval_nonlocalEnergy_neg`).
3. Stampacchia clamping Euler–Lagrange theorem on $\mathcal{M}_{\overline{c}}$
   (`isAutonomousNonlocalWeakSolution_of_isMinOn_clampInterval`).
4. Repaired first-order existence (`exists_pos_nontrivial_weakSolution_firstOrder_le_const`),
   concrete 3D unit-ball instantiation (`exists_concrete_dirichlet_pos_weakSolution`), and a
   sharpness remark (`exists_oneDim_negativeForcing_sharpness_without_hf_zero`) showing that
   `(hf_zero : 0 ≤ f x 0)` cannot be omitted when `\eqref{CCCCCondf2}` (`(8)`) is absent.

## Main declarations

- `Papers.arxiv_2507_20257.dirichletWkp0Form`,
  `Papers.arxiv_2507_20257.coercive_ellipticForm_dirichletWkp0Form`
- `Papers.arxiv_2507_20257.clampIntervalSet`,
  `Papers.arxiv_2507_20257.isClosed_clampIntervalSet`,
  `Papers.arxiv_2507_20257.convex_clampIntervalSet`
- `Papers.arxiv_2507_20257.exists_clampInterval_nonlocalEnergy_neg`
- `Papers.arxiv_2507_20257.isAutonomousNonlocalWeakSolution_of_isMinOn_clampInterval`
- `Papers.arxiv_2507_20257.exists_pos_nontrivial_weakSolution_firstOrder_le_const`,
  `Papers.arxiv_2507_20257.exists_concrete_dirichlet_pos_weakSolution`,
  `Papers.arxiv_2507_20257.exists_oneDim_negativeForcing_sharpness_without_hf_zero`

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 3, Theorem 3.2 (pp. 14–16, lines 529–660): repaired first-order Stampacchia
  existence argument for $m = 1$ with constant supersolution $\overline{c} > 0$ (and sharpness
  of $f(x, 0) \ge 0$ when standing `\eqref{CCCCCondf2}` is absent).

## Formalization Notes

See `README.md#formalization-notes` for why Theorem 3.2 is refuted at higher order $m > 1$
and why the first-order constant-cap Stampacchia repair requires barrier signs at $0$ and
$\overline{c}$, positive quadratic primitive lower bound near $0$, and Stampacchia clamping.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace

/-! ### 1. First-order Dirichlet bilinear form and clamping set on $H_0^1(\Omega)$ -/

section FirstOrderDirichletForm

/-- The principal first-order Dirichlet bilinear form
$p_A(u, v) = \langle \nabla u, \nabla v \rangle_{L^2(\Omega)}$ on $H_0^1(\Omega)$. -/
noncomputable def dirichletWkp0Form (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] ℝ :=
  let gL := (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
    (TauCeti.wkp0Submodule (volume : Measure (EuclideanSpace ℝ (Fin N))) Ω 2 1).subtypeL
  (innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin N)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))).bilinearComp gL gL

/-- Definitional unfolding of `dirichletWkp0Form`. -/
theorem dirichletWkp0Form_def (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    dirichletWkp0Form N Ω =
      (innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))).bilinearComp
          ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
            (TauCeti.wkp0Submodule
              (volume : Measure (EuclideanSpace ℝ (Fin N))) Ω 2 1).subtypeL)
          ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
            (TauCeti.wkp0Submodule
              (volume : Measure (EuclideanSpace ℝ (Fin N))) Ω 2 1).subtypeL) := by
  rfl

/-- Evaluation of `dirichletWkp0Form` as the $L^2(\Omega)$ inner product of weak gradients. -/
theorem dirichletWkp0Form_apply (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u v : TauCeti.Wkp0 volume Ω 2 1) :
    dirichletWkp0Form N Ω u v =
      ⟪TauCeti.W1p.gradient (u : TauCeti.Wkp volume Ω 2 1),
        TauCeti.W1p.gradient (v : TauCeti.Wkp volume Ω 2 1)⟫_ℝ := by
  rw [dirichletWkp0Form, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  congr 1 <;> exact TauCeti.W1p.gradientL_apply _

/-- Symmetry of `dirichletWkp0Form`. -/
theorem dirichletWkp0Form_symm (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u v : TauCeti.Wkp0 volume Ω 2 1) :
    dirichletWkp0Form N Ω u v = dirichletWkp0Form N Ω v u := by
  rw [dirichletWkp0Form_apply, dirichletWkp0Form_apply, real_inner_comm]

/-- Coercivity of the shifted first-order Dirichlet form `ellipticForm` for `0 < lam₀` with
coercivity constant `min 1 lam₀ > 0`. -/
theorem coercive_ellipticForm_dirichletWkp0Form (N : ℕ)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    0 < min 1 lam₀ ∧ ∀ u : TauCeti.Wkp0 volume Ω 2 1,
      min 1 lam₀ * ‖u‖ ^ 2 ≤ ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u u := by
  refine ⟨lt_min one_pos hlam₀, fun u ↦ ?_⟩
  have hnorm : ‖u‖ ^ 2 =
      ‖wkp0ValueL2 N 1 Ω u‖ ^ 2 + ‖TauCeti.W1p.gradient (u : TauCeti.Wkp volume Ω 2 1)‖ ^ 2 := by
    change ‖(u : TauCeti.Wkp volume Ω 2 1)‖ ^ 2 = _
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
        (u : TauCeti.Wkp volume Ω 2 1), TauCeti.Wkp.lowerOrder_zero,
      TauCeti.Wkp.iteratedGradient_zero, wkp0ValueL2_apply, TauCeti.Wkp.value_one]
  rw [ellipticForm_apply, dirichletWkp0Form_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hnorm]
  nlinarith [min_le_left 1 lam₀, min_le_right 1 lam₀, sq_nonneg ‖wkp0ValueL2 N 1 Ω u‖,
    sq_nonneg ‖TauCeti.W1p.gradient (u : TauCeti.Wkp volume Ω 2 1)‖]

private noncomputable def toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) : TauCeti.W1p volume Ω 2 := (u : TauCeti.Wkp volume Ω 2 1)

private lemma toW1p_mem {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) : toW1p u ∈ TauCeti.w1p0Submodule volume Ω 2 := by
  have h : (u : TauCeti.Wkp volume Ω 2 1) ∈ TauCeti.wkp0Submodule volume Ω 2 1 := u.2
  rwa [TauCeti.wkp0Submodule_one] at h

private lemma value_toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : TauCeti.Wkp0 volume Ω 2 1) : TauCeti.W1p.value (toW1p u) = wkp0ValueL2 N 1 Ω u := by
  rw [wkp0ValueL2_apply]; exact (TauCeti.Wkp.value_one (u : TauCeti.Wkp volume Ω 2 1)).symm

private noncomputable def wkp0OfW1pMem {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w : TauCeti.W1p volume Ω 2} (hw : w ∈ TauCeti.w1p0Submodule volume Ω 2) :
    TauCeti.Wkp0 volume Ω 2 1 :=
  ⟨w, by
    have hmem : (w : TauCeti.Wkp volume Ω 2 1) ∈ TauCeti.wkp0Submodule volume Ω 2 1 := by
      rwa [TauCeti.wkp0Submodule_one]
    exact hmem⟩

private lemma toW1p_wkp0OfW1pMem {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w : TauCeti.W1p volume Ω 2} (hw : w ∈ TauCeti.w1p0Submodule volume Ω 2) :
    toW1p (wkp0OfW1pMem hw) = w := by rfl

/-- The closed convex clamping subset
$\mathcal{M}_{\overline{c}} = \{w \in H_0^1(\Omega) : 0 \le w(x) \le \overline{c}\text{ a.e.}\}$
in `TauCeti.Wkp0 volume Ω 2 1`. -/
def clampIntervalSet (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) (c_bar : ℝ) :
    Set (TauCeti.Wkp0 volume Ω 2 1) :=
  {w | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
    0 ≤ wkp0ValueL2 N 1 Ω w x ∧ wkp0ValueL2 N 1 Ω w x ≤ c_bar}

/-- Definitional unfolding of `clampIntervalSet`. -/
theorem clampIntervalSet_def (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) (c_bar : ℝ) :
    clampIntervalSet N Ω c_bar =
      {w | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ wkp0ValueL2 N 1 Ω w x ∧ wkp0ValueL2 N 1 Ω w x ≤ c_bar} := by
  rfl

/-- Membership characterization for `clampIntervalSet`. -/
@[grind =]
theorem mem_clampIntervalSet_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {c_bar : ℝ}
    {w : TauCeti.Wkp0 volume Ω 2 1} :
    w ∈ clampIntervalSet N Ω c_bar ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ wkp0ValueL2 N 1 Ω w x ∧ wkp0ValueL2 N 1 Ω w x ≤ c_bar := by
  rfl

/-- `0` lies in `clampIntervalSet N Ω c_bar` whenever `0 ≤ c_bar`. -/
theorem zero_mem_clampIntervalSet (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) {c_bar : ℝ}
    (hc_bar : 0 ≤ c_bar) : (0 : TauCeti.Wkp0 volume Ω 2 1) ∈ clampIntervalSet N Ω c_bar := by
  rw [mem_clampIntervalSet_iff, map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    with x hx0
  rw [hx0, Pi.zero_apply]; exact ⟨le_rfl, hc_bar⟩

/-- The clamping subset `clampIntervalSet N Ω c_bar` is norm-closed in $H_0^1(\Omega)$. -/
theorem isClosed_clampIntervalSet (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) (c_bar : ℝ) :
    IsClosed (clampIntervalSet N Ω c_bar) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h2 : IsClosed {g : Lp ℝ 2 μ | ∀ᵐ x ∂μ, g x ≤ c_bar} := by
    rw [← isSeqClosed_iff_isClosed]; intro u g hu hlim
    obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.mpr fun k ↦ hu (ns k)] with x hx hle
    exact le_of_tendsto' hx hle
  have heq : clampIntervalSet N Ω c_bar = wkp0ValueL2 N 1 Ω ⁻¹'
      ({g : Lp ℝ 2 μ | 0 ≤ g} ∩ {g : Lp ℝ 2 μ | ∀ᵐ x ∂μ, g x ≤ c_bar}) := by
    ext w
    rw [mem_clampIntervalSet_iff, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
      ← Lp.coeFn_nonneg, Filter.eventually_and]; rfl
  exact heq ▸ (TauCeti.PDE.isClosed_nonneg_Lp.inter h2).preimage (wkp0ValueL2 N 1 Ω).continuous

/-- The clamping subset `clampIntervalSet N Ω c_bar` is convex in $H_0^1(\Omega)$. -/
theorem convex_clampIntervalSet (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) (c_bar : ℝ) :
    Convex ℝ (clampIntervalSet N Ω c_bar) := by
  rintro u hu v hv a b ha hb hab
  rw [mem_clampIntervalSet_iff] at hu hv ⊢
  filter_upwards [hu, hv, show (wkp0ValueL2 N 1 Ω (a • u + b • v) : _ → ℝ) =ᵐ[_]
      fun x ↦ a * wkp0ValueL2 N 1 Ω u x + b * wkp0ValueL2 N 1 Ω v x by
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (a • wkp0ValueL2 N 1 Ω u) (b • wkp0ValueL2 N 1 Ω v),
      Lp.coeFn_smul a (wkp0ValueL2 N 1 Ω u), Lp.coeFn_smul b (wkp0ValueL2 N 1 Ω v)]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]]
    with x ⟨hu0, huc⟩ ⟨hv0, hvc⟩ hxy
  rw [hxy]; exact ⟨add_nonneg (mul_nonneg ha hu0) (mul_nonneg hb hv0), by nlinarith⟩

end FirstOrderDirichletForm

/-! ### 2. Clamped nonnegative eigenfunction negativity on $\mathcal{M}_{\overline{c}}$ -/

section EigenfunctionNegativity

private lemma norm_sq_lp_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ :=
  (real_inner_self_eq_norm_sq g).symm.trans <| (L2.inner_def g g).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq]))

private lemma exists_clamped_abs_eigenfunction_approx {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) {lam₀ c₀ : ℝ} (hlam₀ : 0 < lam₀)
    {a : ℝ → ℝ} (ha_eig : a 0 * firstEigenvalue N 1 Ω (dirichletWkp0Form N Ω) lam₀ < c₀) :
    ∃ (k : ℕ) (wk : TauCeti.Wkp0 volume Ω 2 1), 1 ≤ k ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ wkp0ValueL2 N 1 Ω wk x ∧ wkp0ValueL2 N 1 Ω wk x ≤ (k : ℝ)) ∧
      a 0 * ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ wk wk <
        c₀ * ‖wkp0ValueL2 N 1 Ω wk‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let μ₁ := firstEigenvalue N 1 Ω (dirichletWkp0Form N Ω) lam₀
  obtain ⟨hC₁_pos, hcoerc⟩ := coercive_ellipticForm_dirichletWkp0Form N Ω hlam₀
  obtain ⟨φ₁, hφ₁_norm, -, hφ₁_eig, -⟩ := exists_firstEigenfunction (N := N) (m := 1) le_rfl
    hΩ hΩ_ne (dirichletWkp0Form_symm N Ω) hC₁_pos hcoerc
  let φ₁AbsW1p := TauCeti.W1p.abs ENNReal.ofNat_ne_top (toW1p φ₁)
  let φ₁Abs := wkp0OfW1pMem
    (TauCeti.W1p.abs_mem_w1p0Submodule ENNReal.ofNat_ne_top (toW1p_mem φ₁))
  have hAbs_val : (wkp0ValueL2 N 1 Ω φ₁Abs : _ → ℝ) =ᵐ[μ] fun x ↦ |wkp0ValueL2 N 1 Ω φ₁ x| := by
    rw [← value_toW1p, toW1p_wkp0OfW1pMem]
    exact (TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top (toW1p φ₁)).mono fun x hx ↦ by
      rw [hx, value_toW1p]
  have hAbs_l2 : ‖wkp0ValueL2 N 1 Ω φ₁Abs‖ ^ 2 = 1 := by
    rw [norm_sq_lp_eq_integral_sq, show 1 = ‖wkp0ValueL2 N 1 Ω φ₁‖ ^ 2 by rw [hφ₁_norm, one_pow],
      norm_sq_lp_eq_integral_sq]
    exact integral_congr_ae (hAbs_val.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, sq_abs])
  have hAbs_grad : ‖TauCeti.W1p.gradient (toW1p φ₁Abs)‖ ^ 2 =
      ‖TauCeti.W1p.gradient (toW1p φ₁)‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact integral_congr_ae ((TauCeti.W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top
      (toW1p φ₁)).mono fun x hx ↦ by
        change ‖TauCeti.W1p.gradient φ₁AbsW1p x‖ ^ 2 = _; rw [hx])
  have hAbs_eig : ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ φ₁Abs φ₁Abs = μ₁ := by
    dsimp only [μ₁]
    rw [← hφ₁_eig, ellipticForm_apply, ellipticForm_apply, dirichletWkp0Form_apply,
      dirichletWkp0Form_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change ‖TauCeti.W1p.gradient (toW1p φ₁Abs)‖ ^ 2 + lam₀ * ‖wkp0ValueL2 N 1 Ω φ₁Abs‖ ^ 2 =
      ‖TauCeti.W1p.gradient (toW1p φ₁)‖ ^ 2 + lam₀ * ‖wkp0ValueL2 N 1 Ω φ₁‖ ^ 2
    rw [hAbs_grad, hAbs_l2, hφ₁_norm, one_pow]
  let wSeq : ℕ → TauCeti.Wkp0 volume Ω 2 1 := fun k ↦
    wkp0OfW1pMem (TauCeti.W1p.clamp_mem_w1p0Submodule ENNReal.ofNat_ne_top
      (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
      (TauCeti.W1p.abs_mem_w1p0Submodule ENNReal.ofNat_ne_top (toW1p_mem φ₁)))
  have hwSeq_lim : Tendsto wSeq atTop (𝓝 φ₁Abs) :=
    tendsto_subtype_rng.mpr (TauCeti.W1p.tendsto_clamp_nat_atTop ENNReal.ofNat_ne_top φ₁AbsW1p)
  have hwSeq_l2 : Tendsto (fun k ↦ ‖wkp0ValueL2 N 1 Ω (wSeq k)‖ ^ 2) atTop (𝓝 1) :=
    hAbs_l2 ▸ (((continuous_norm.pow 2).comp (wkp0ValueL2 N 1 Ω).continuous).tendsto φ₁Abs |>.comp
      hwSeq_lim)
  have hwSeq_Q : Tendsto (fun k ↦
      ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ (wSeq k) (wSeq k)) atTop (𝓝 μ₁) :=
    hAbs_eig ▸ ((continuous_ellipticForm_diag (dirichletWkp0Form N Ω) lam₀).tendsto φ₁Abs |>.comp
      hwSeq_lim)
  have hwSeq_gap : Tendsto (fun k ↦
      a 0 * ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ (wSeq k) (wSeq k) -
        c₀ * ‖wkp0ValueL2 N 1 Ω (wSeq k)‖ ^ 2) atTop (𝓝 (a 0 * μ₁ - c₀)) := by
    simpa [mul_one] using (tendsto_const_nhds.mul hwSeq_Q).sub (tendsto_const_nhds.mul hwSeq_l2)
  obtain ⟨k, hk1, hgap_k⟩ := ((eventually_ge_atTop 1).and
    (hwSeq_gap.eventually (eventually_lt_nhds (sub_neg.mpr ha_eig)))).exists
  refine ⟨k, wSeq k, hk1, ?_, sub_lt_zero.mp hgap_k⟩
  rw [← value_toW1p]
  filter_upwards [TauCeti.W1p.value_clamp_ae ENNReal.ofNat_ne_top
    (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) φ₁AbsW1p, hAbs_val] with x hcv hca
  have hnn : 0 ≤ TauCeti.W1p.value φ₁AbsW1p x := by
    have h1 : TauCeti.W1p.value φ₁AbsW1p x = wkp0ValueL2 N 1 Ω φ₁Abs x := by
      rw [← value_toW1p]; rfl
    rw [h1, hca]; exact abs_nonneg _
  rw [toW1p_wkp0OfW1pMem, hcv, max_eq_left ((neg_nonpos.mpr (Nat.cast_nonneg k)).trans hnn)]
  exact ⟨le_min hnn (Nat.cast_nonneg k), min_le_right _ _⟩

/-- Without assuming boundedness of the principal eigenfunction $\varphi_1$, taking its modulus
$|\varphi_1| \in H_0^1(\Omega)$, clamping at level $[-k, k]$ for large $k \ge 1$, and scaling by
a small $\delta > 0$ produces $\psi \in \mathcal{M}_{\overline{c}}$ with negative energy
`nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F ψ < 0`. -/
theorem exists_clampInterval_nonlocalEnergy_neg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {lam₀ c_bar c₀ r₀ : ℝ} (hlam₀ : 0 < lam₀) (hc_bar : 0 < c_bar) (hr₀ : 0 < r₀)
    {a : ℝ → ℝ} (ha : Continuous a) {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_int : ∀ w ∈ clampIntervalSet N Ω c_bar,
      Integrable (fun x ↦ F x (wkp0ValueL2 N 1 Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (ha_eig : a 0 * firstEigenvalue N 1 Ω (dirichletWkp0Form N Ω) lam₀ < c₀)
    (hF_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 r₀, (c₀ / 2) * y ^ 2 ≤ F x y) :
    ∃ ψ ∈ clampIntervalSet N Ω c_bar,
      nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F ψ < 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨hC₁_pos, hcoerc⟩ := coercive_ellipticForm_dirichletWkp0Form N Ω hlam₀
  obtain ⟨k, wk, hk1, hwk_bounds, hgap_k⟩ :=
    exists_clamped_abs_eigenfunction_approx hΩ hΩ_ne hlam₀ ha_eig
  set Qk := ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ wk wk
  set Lk := ‖wkp0ValueL2 N 1 Ω wk‖ ^ 2
  have hQk_nn : 0 ≤ Qk := (mul_nonneg hC₁_pos.le (sq_nonneg _)).trans (hcoerc wk)
  have hQk1_pos : 0 < Qk + 1 := add_pos_of_nonneg_of_pos hQk_nn one_pos
  set ε : ℝ := (c₀ * Lk - a 0 * Qk) / (2 * (Qk + 1))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgap_k) (mul_pos two_pos hQk1_pos)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp ha.continuousAt ε hε_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set δ : ℝ := min (min c_bar r₀ / (k : ℝ)) (Real.sqrt (η / (Qk + 1))) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min (div_pos (lt_min hc_bar hr₀) hk_pos)
    (Real.sqrt_pos.mpr (div_pos hη_pos hQk1_pos)))
  let ψ : TauCeti.Wkp0 volume Ω 2 1 := δ • wk
  have hψ_ae : (wkp0ValueL2 N 1 Ω ψ : _ → ℝ) =ᵐ[μ] fun x ↦ δ * wkp0ValueL2 N 1 Ω wk x := by
    rw [map_smul]; filter_upwards [Lp.coeFn_smul δ (wkp0ValueL2 N 1 Ω wk)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hδk_le : δ * (k : ℝ) ≤ min c_bar r₀ := by
    have hδ_le : δ ≤ min c_bar r₀ / k / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h1 := mul_le_mul_of_nonneg_right hδ_le hk_pos.le
    rw [div_div, mul_comm (k : ℝ) 2, ← div_div, div_mul_cancel₀ _ hk_pos.ne'] at h1
    exact h1.trans (half_le_self (le_min hc_bar.le hr₀.le))
  have hψ_mem : ψ ∈ clampIntervalSet N Ω c_bar := mem_clampIntervalSet_iff.mpr (by
    filter_upwards [hwk_bounds, hψ_ae] with x ⟨hx0, hxk⟩ hψx
    rw [hψx]; exact ⟨mul_nonneg hδ_pos.le hx0,
      (mul_le_mul_of_nonneg_left hxk hδ_pos.le).trans (hδk_le.trans (min_le_left _ _))⟩)
  refine ⟨ψ, hψ_mem, ?_⟩
  have hψ_Q : ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ ψ ψ = δ ^ 2 * Qk := by
    dsimp only [ψ]; rw [ellipticForm_smul_left, ellipticForm_smul_right]; ring
  have hδ2Q_lt_η : δ ^ 2 * Qk < η := by
    have hδ2 : δ ^ 2 ≤ (η / (Qk + 1)) / 4 :=
      (pow_le_pow_left₀ hδ_pos.le
        (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two) 2).trans_eq
        (by rw [div_pow, Real.sq_sqrt (div_nonneg hη_pos.le hQk1_pos.le)]; norm_num)
    have hm := mul_le_mul_of_nonneg_right hδ2 hQk1_pos.le
    rw [div_right_comm, div_mul_cancel₀ _ hQk1_pos.ne'] at hm
    nlinarith [hη_pos, sq_nonneg δ]
  have hint_a : ∫ s in (0 : ℝ)..(δ ^ 2 * Qk), a s ≤ (a 0 + ε) * (δ ^ 2 * Qk) := by
    rw [show (a 0 + ε) * (δ ^ 2 * Qk) = ∫ _ in (0 : ℝ)..(δ ^ 2 * Qk), (a 0 + ε) by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on (mul_nonneg (sq_nonneg δ) hQk_nn)
      (ha.intervalIntegrable 0 _) intervalIntegrable_const fun s hs ↦ ?_
    have hdist : dist s 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt hδ2Q_lt_η
    linarith [abs_sub_le_iff.mp (Real.dist_eq (a s) (a 0) ▸ hη hdist).le]
  have hint_F_lb : (c₀ / 2) * δ ^ 2 * Lk ≤ ∫ x, F x (wkp0ValueL2 N 1 Ω ψ x) ∂μ := by
    have hψ_sq : Integrable (fun x ↦ (c₀ / 2) * (wkp0ValueL2 N 1 Ω ψ x) ^ 2) μ :=
      ((L2.integrable_inner (𝕜 := ℝ) (wkp0ValueL2 N 1 Ω ψ) (wkp0ValueL2 N 1 Ω ψ)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [sq])).const_mul (c₀ / 2)
    have hmono := integral_mono_ae hψ_sq (hF_int ψ hψ_mem) <| by
      filter_upwards [hwk_bounds, hψ_ae, hF_lb] with x ⟨hx0, hxk⟩ hψx hlb
      rw [hψx]; exact hlb _ ⟨mul_nonneg hδ_pos.le hx0,
        (mul_le_mul_of_nonneg_left hxk hδ_pos.le).trans (hδk_le.trans (min_le_right _ _))⟩
    rwa [integral_const_mul, ← norm_sq_lp_eq_integral_sq, show ‖wkp0ValueL2 N 1 Ω ψ‖ ^ 2 =
      δ ^ 2 * Lk by dsimp only [ψ, Lk]; rw [map_smul, norm_smul, Real.norm_of_nonneg hδ_pos.le,
        mul_pow], ← mul_assoc] at hmono
  have hgap_final : (a 0 + ε) * Qk < c₀ * Lk :=
    lt_of_mul_lt_mul_left (a := 2 * (Qk + 1))
      (by nlinarith [hgap_k, mul_div_cancel₀ (c₀ * Lk - a 0 * Qk) (mul_pos two_pos hQk1_pos).ne'])
      (mul_pos two_pos hQk1_pos).le
  rw [nonlocalEnergy_apply, hψ_Q]
  change (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(δ ^ 2 * Qk), a s) -
      ∫ x, F x (wkp0ValueL2 N 1 Ω ψ x) ∂μ < 0
  exact (by linarith : _ ≤ (δ ^ 2 / 2) * ((a 0 + ε) * Qk - c₀ * Lk)).trans_lt
    (mul_neg_of_pos_of_neg (half_pos (sq_pos_of_pos hδ_pos)) (sub_neg.mpr hgap_final))

end EigenfunctionNegativity

/-! ### 3. Stampacchia clamping Euler–Lagrange theorem on $\mathcal{M}_{\overline{c}}$ -/

section StampacchiaEulerLagrange

private def clampedReaction {N : ℕ} (c_bar : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x y ↦ f x (min c_bar (max 0 y))

private noncomputable def clampedPrimitive {N : ℕ} (c_bar : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
  fun x y ↦ ∫ θ in (0 : ℝ)..y, clampedReaction c_bar f x θ

private lemma clampedPrimitive_eq_of_mem_Icc {N : ℕ} {c_bar : ℝ}
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hprim : ∀ y ∈ Icc 0 c_bar, F x y = ∫ θ in (0 : ℝ)..y, f x θ) {y : ℝ} (hy : y ∈ Icc 0 c_bar) :
    clampedPrimitive c_bar f x y = F x y := by
  rw [hprim y hy]; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hy.1] at hθ
  dsimp only [clampedReaction]; rw [max_eq_right hθ.1, min_eq_right (hθ.2.trans hy.2)]

private lemma abs_clampedPrimitive_le {N : ℕ} {c_bar M_c : ℝ} (hc_bar : 0 ≤ c_bar)
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : Continuous (f x)) (hbdd : ∀ y ∈ Icc 0 c_bar, |f x y| ≤ M_c) (y : ℝ) :
    |clampedPrimitive c_bar f x y| ≤ max M_c 0 * |y| := by
  have hcont : Continuous (clampedReaction c_bar f x) :=
    hf.comp (continuous_const.min (continuous_const.max continuous_id))
  have hM : ∀ θ : ℝ, |clampedReaction c_bar f x θ| ≤ max M_c 0 := fun θ ↦
    (hbdd _ ⟨le_min hc_bar (le_max_left 0 θ), min_le_left _ _⟩).trans (le_max_left M_c 0)
  dsimp only [clampedPrimitive]
  rcases le_total 0 y with hy | hy
  · calc |∫ θ in (0 : ℝ)..y, clampedReaction c_bar f x θ|
        ≤ ∫ θ in (0 : ℝ)..y, |clampedReaction c_bar f x θ| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (μ := volume)
              (f := clampedReaction c_bar f x) hy
      _ ≤ ∫ _ in (0 : ℝ)..y, max M_c 0 :=
          intervalIntegral.integral_mono_on hy (hcont.abs.intervalIntegrable 0 y)
            intervalIntegrable_const fun θ _ ↦ hM θ
      _ = max M_c 0 * |y| := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, abs_of_nonneg hy]
  · rw [intervalIntegral.integral_symm y 0, abs_neg]
    calc |∫ θ in y..(0 : ℝ), clampedReaction c_bar f x θ|
        ≤ ∫ θ in y..(0 : ℝ), |clampedReaction c_bar f x θ| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (μ := volume)
              (f := clampedReaction c_bar f x) hy
      _ ≤ ∫ _ in y..(0 : ℝ), max M_c 0 :=
          intervalIntegral.integral_mono_on hy (hcont.abs.intervalIntegrable y 0)
            intervalIntegrable_const fun θ _ ↦ hM θ
      _ = max M_c 0 * |y| := by
          rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul, mul_comm, abs_of_nonpos hy]

private lemma integrable_clampedPrimitive_comp {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {c_bar M_c : ℝ} (hc_bar : 0 ≤ c_bar)
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, |f x y| ≤ M_c) (w : TauCeti.Wkp0 volume Ω 2 1) :
    Integrable (fun x ↦ clampedPrimitive c_bar f x (wkp0ValueL2 N 1 Ω w x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  refine (((Lp.memLp (wkp0ValueL2 N 1 Ω w)).integrable one_le_two).norm.const_mul
    (max M_c 0)).mono' (aestronglyMeasurable_primitive_comp_of_caratheodory
      (hf_cont.mono fun _ h ↦ h.comp (continuous_const.min (continuous_const.max continuous_id)))
      (fun y ↦ hf_meas (min c_bar (max 0 y))) (Filter.Eventually.of_forall fun _ _ ↦ rfl)
      (Lp.aestronglyMeasurable (wkp0ValueL2 N 1 Ω w))) ?_
  filter_upwards [hf_cont, hf_bdd] with x hcont hbdd
  simpa only [Real.norm_eq_abs] using abs_clampedPrimitive_le hc_bar hcont hbdd _

private lemma nonlocalEnergy_clampedPrimitive_eq {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {c_bar : ℝ}
    (pA : TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] TauCeti.Wkp0 volume Ω 2 1 →L[ℝ] ℝ)
    (lam₀ : ℝ) (a : ℝ → ℝ) {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    {w : TauCeti.Wkp0 volume Ω 2 1} (hw : w ∈ clampIntervalSet N Ω c_bar) :
    nonlocalEnergy N 1 Ω pA lam₀ a (clampedPrimitive c_bar f) w =
      nonlocalEnergy N 1 Ω pA lam₀ a F w := by
  rw [nonlocalEnergy_apply, nonlocalEnergy_apply]; congr 1; refine integral_congr_ae ?_
  filter_upwards [hF_prim, mem_clampIntervalSet_iff.mp hw] with x hprim hx
  exact clampedPrimitive_eq_of_mem_Icc hprim hx

private lemma eventually_clamp_diff_quot_eq {c_bar u v : ℝ} (hc_bar : 0 < c_bar)
    (hu : 0 ≤ u ∧ u ≤ c_bar) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (min (max (u + ε n * v) 0) c_bar - u) / ε n =
      if 0 < u ∧ u < c_bar then v else if u = 0 then max v 0 else min v 0 := by
  have hlim_val : Tendsto (fun n ↦ u + ε n * v) atTop (𝓝 u) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hε_lim.mul tendsto_const_nhds)
  split_ifs with hmid hz
  · filter_upwards [hlim_val.eventually (eventually_gt_nhds hmid.1),
      hlim_val.eventually (eventually_lt_nhds hmid.2)] with n hlo hhi
    rw [max_eq_left hlo.le, min_eq_left hhi.le, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (hε_pos n).ne']
  · subst hz; filter_upwards [hlim_val.eventually (eventually_lt_nhds hc_bar)] with n hlt_c
    rw [zero_add] at hlt_c ⊢
    rcases le_or_gt 0 v with hv | hv
    · rw [max_eq_left (mul_nonneg (hε_pos n).le hv), min_eq_left hlt_c.le, max_eq_left hv,
        sub_zero, mul_div_cancel_left₀ _ (hε_pos n).ne']
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hε_pos n).le hv.le),
        min_eq_left hc_bar.le, max_eq_right hv.le, sub_self, zero_div]
  · have huc : u = c_bar := by
      rcases eq_or_lt_of_le hu.1 with h0 | hpos; · exact (hz h0.symm).elim
      rcases eq_or_lt_of_le hu.2 with hc | hlt; · exact hc
      exact (hmid ⟨hpos, hlt⟩).elim
    subst huc; filter_upwards [hlim_val.eventually (eventually_gt_nhds hc_bar)] with n hgt0
    rcases le_or_gt v 0 with hv | hv
    · rw [max_eq_left hgt0.le, min_eq_left (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos (hε_pos n).le hv)),
        min_eq_left hv, add_sub_cancel_left, mul_div_cancel_left₀ _ (hε_pos n).ne']
    · rw [max_eq_left hgt0.le, min_eq_right (le_add_of_nonneg_right
          (mul_nonneg (hε_pos n).le hv.le)), min_eq_right hv.le, sub_self, zero_div]

private lemma abs_clamp_sub_le {c_bar u δ : ℝ} (hu : 0 ≤ u ∧ u ≤ c_bar) :
    |min (max (u + δ) 0) c_bar - u| ≤ |δ| :=
  abs_le.mpr ⟨by linarith [le_min ((sub_le_iff_le_add'.mpr (by linarith [neg_abs_le δ])).trans
      (le_max_left (u + δ) 0)) (by linarith [hu.2, abs_nonneg δ] : u - |δ| ≤ c_bar)],
    by linarith [min_le_left (max (u + δ) 0) c_bar,
      max_le (add_le_add_right (le_abs_self δ) u) (add_nonneg hu.1 (abs_nonneg δ))]⟩

private lemma stampacchia_grad_inner_step {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c_bar : ℝ} (hc_bar : 0 < c_bar) (u φ : TauCeti.Wkp0 volume Ω 2 1) (ε : ℝ) :
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
    let w := toW1p u + ε • toW1p φ
    let S : Set (EuclideanSpace ℝ (Fin N)) :=
      {x | 0 < TauCeti.W1p.value w x ∧ TauCeti.W1p.value w x < c_bar}
    let v := wkp0OfW1pMem (TauCeti.W1p.clamp_mem_w1p0Submodule ENNReal.ofNat_ne_top (le_refl 0)
      hc_bar.le ((TauCeti.w1p0Submodule volume Ω 2).add_mem (toW1p_mem u)
        ((TauCeti.w1p0Submodule volume Ω 2).smul_mem ε (toW1p_mem φ))))
    Integrable (fun x ↦ S.indicator (fun y ↦ ⟪TauCeti.W1p.gradient (toW1p u) y,
        TauCeti.W1p.gradient (toW1p φ) y⟫_ℝ) x) μ ∧
      dirichletWkp0Form N Ω u v - dirichletWkp0Form N Ω u u ≤
        ε * ∫ x, S.indicator (fun y ↦ ⟪TauCeti.W1p.gradient (toW1p u) y,
          TauCeti.W1p.gradient (toW1p φ) y⟫_ℝ) x ∂μ := by
  intro μ w S v
  let gU := TauCeti.W1p.gradient (toW1p u)
  let gΦ := TauCeti.W1p.gradient (toW1p φ)
  have hzm : Measurable ((Lp.aestronglyMeasurable (TauCeti.W1p.value w)).mk _) :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.value w)).stronglyMeasurable_mk.measurable
  let T : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | 0 < (Lp.aestronglyMeasurable (TauCeti.W1p.value w)).mk _ x} ∩
      {x | (Lp.aestronglyMeasurable (TauCeti.W1p.value w)).mk _ x < c_bar}
  have hS_ind_ae : S.indicator (fun y ↦ ⟪gU y, gΦ y⟫_ℝ) =ᵐ[μ]
      T.indicator (fun y ↦ ⟪gU y, gΦ y⟫_ℝ) := by
    filter_upwards [(Lp.aestronglyMeasurable (TauCeti.W1p.value w)).ae_eq_mk] with x hx
    by_cases hmem : x ∈ T
    · rw [indicator_of_mem (by simpa only [S, T, mem_inter_iff, mem_ofPred_eq, hx] using hmem),
        indicator_of_mem hmem]
    · rw [indicator_of_notMem (by simpa only [S, T, mem_inter_iff, mem_ofPred_eq, hx] using hmem),
        indicator_of_notMem hmem]
  have hS_int : Integrable (fun x ↦ S.indicator (fun y ↦ ⟪gU y, gΦ y⟫_ℝ) x) μ :=
    ((L2.integrable_inner (𝕜 := ℝ) gU gΦ).norm).mono'
      (((L2.integrable_inner (𝕜 := ℝ) gU gΦ).aestronglyMeasurable.indicator
        ((measurableSet_lt measurable_const hzm).inter (measurableSet_lt hzm measurable_const))
        ).congr hS_ind_ae.symm)
      (Filter.Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
  refine ⟨hS_int, ?_⟩
  let vW1p := TauCeti.W1p.clamp ENNReal.ofNat_ne_top (le_refl 0) hc_bar.le w
  have hgw_eq : TauCeti.W1p.gradient w = gU + ε • gΦ := by
    dsimp only [w, gU, gΦ]
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply]
  have hsub_ae : (fun x ↦ ⟪gU x, (TauCeti.W1p.gradient vW1p - gU) x⟫_ℝ) =ᵐ[μ]
      fun x ↦ ⟪gU x, TauCeti.W1p.gradient vW1p x - gU x⟫_ℝ :=
    (Lp.coeFn_sub (TauCeti.W1p.gradient vW1p) gU).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, Pi.sub_apply]
  have hdiff : dirichletWkp0Form N Ω u v - dirichletWkp0Form N Ω u u =
      ∫ x, ⟪gU x, TauCeti.W1p.gradient vW1p x - gU x⟫_ℝ ∂μ := by
    rw [dirichletWkp0Form_apply, dirichletWkp0Form_apply, ← inner_sub_right, L2.inner_def]
    exact integral_congr_ae hsub_ae
  rw [hdiff, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) gU
    (TauCeti.W1p.gradient vW1p - gU)).congr hsub_ae) (hS_int.const_mul ε) ?_
  filter_upwards [TauCeti.W1p.gradient_clamp_ae ENNReal.ofNat_ne_top (le_refl 0) hc_bar.le w,
    Lp.coeFn_add gU (ε • gΦ), Lp.coeFn_smul ε gΦ] with x hcl hadd hsm
  rw [hcl]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem hx, hgw_eq, hadd, Pi.add_apply, hsm, Pi.smul_apply,
      add_sub_cancel_left, real_inner_smul_right]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_sub, inner_neg_right,
      real_inner_self_eq_norm_sq, mul_zero, neg_nonpos]; exact sq_nonneg _

private lemma clampInterval_step_nonneg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {lam₀ c_bar M_c ε : ℝ}
    (hc_bar : 0 < c_bar) (hε : 0 < ε) {a : ℝ → ℝ} (ha : Continuous a)
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, |f x y| ≤ M_c)
    {u : TauCeti.Wkp0 volume Ω 2 1} (hu_mem : u ∈ clampIntervalSet N Ω c_bar)
    (hu_min' : IsMinOn (nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a
      (clampedPrimitive c_bar f)) (clampIntervalSet N Ω c_bar) u)
    (hα_nn : 0 ≤ a (ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u u))
    (φ : TauCeti.Wkp0 volume Ω 2 1) :
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
    let w := toW1p u + ε • toW1p φ
    let v := wkp0OfW1pMem (TauCeti.W1p.clamp_mem_w1p0Submodule ENNReal.ofNat_ne_top (le_refl 0)
      hc_bar.le ((TauCeti.w1p0Submodule volume Ω 2).add_mem (toW1p_mem u)
        ((TauCeti.w1p0Submodule volume Ω 2).smul_mem ε (toW1p_mem φ))))
    let α_u := a (ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u u)
    let g := fun x ↦ α_u * lam₀ * wkp0ValueL2 N 1 Ω u x - f x (wkp0ValueL2 N 1 Ω u x)
    0 ≤ α_u * (∫ x, {y | 0 < TauCeti.W1p.value w y ∧ TauCeti.W1p.value w y < c_bar}.indicator
          (fun y ↦ ⟪TauCeti.W1p.gradient (toW1p u) y,
            TauCeti.W1p.gradient (toW1p φ) y⟫_ℝ) x ∂μ) +
        ∫ x, g x * ((wkp0ValueL2 N 1 Ω v x - wkp0ValueL2 N 1 Ω u x) / ε) ∂μ := by
  intro μ w v α_u g
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let u₀ := wkp0ValueL2 N 1 Ω u
  have hv_mem : v ∈ clampIntervalSet N Ω c_bar := by
    rw [mem_clampIntervalSet_iff, ← value_toW1p, toW1p_wkp0OfW1pMem]
    exact (TauCeti.W1p.value_clamp_ae ENNReal.ofNat_ne_top (le_refl 0) hc_bar.le w).mono
      fun _ hcv ↦ by rw [hcv]; exact ⟨le_min (le_max_right _ _) hc_bar.le, min_le_right _ _⟩
  have hf'_cont : ∀ᵐ x ∂μ, Continuous (clampedReaction c_bar f x) :=
    hf_cont.mono fun _ h ↦ h.comp (continuous_const.min (continuous_const.max continuous_id))
  have hfv := firstVariation_nonneg_of_isMinOn_convex (dirichletWkp0Form_symm N Ω) ha
    (convex_clampIntervalSet N Ω c_bar) hu_mem hv_mem hu_min'
    (Filter.Eventually.of_forall fun _ _ ↦ rfl) hf'_cont
    (fun z ↦ aestronglyMeasurable_primitive_comp_of_caratheodory hf'_cont
      (fun y ↦ hf_meas (min c_bar (max 0 y))) (Filter.Eventually.of_forall fun _ _ ↦ rfl)
      (Lp.aestronglyMeasurable (wkp0ValueL2 N 1 Ω z)))
    (integrable_clampedPrimitive_comp hΩ hc_bar.le hf_cont hf_meas hf_bdd u)
    (((Lp.memLp (wkp0ValueL2 N 1 Ω (v - u))).integrable one_le_two).norm.const_mul (max M_c 0))
    (hf_bdd.mono fun x hbdd _ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
        ((hbdd _ ⟨le_min hc_bar.le (le_max_left 0 _), min_le_left _ _⟩).trans
          (le_max_left M_c 0)) (abs_nonneg _))
  have hvn_sub : (wkp0ValueL2 N 1 Ω (v - u) : _ → ℝ) =ᵐ[μ] fun x ↦ wkp0ValueL2 N 1 Ω v x - u₀ x :=
    (wkp0ValueL2 N 1 Ω).map_sub v u ▸ Lp.coeFn_sub _ _
  have hinner_u : ⟪u₀, wkp0ValueL2 N 1 Ω (v - u)⟫_ℝ =
      ∫ x, u₀ x * (wkp0ValueL2 N 1 Ω v x - u₀ x) ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae (hvn_sub.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hf_u_int : Integrable (fun x ↦ f x (u₀ x) * (wkp0ValueL2 N 1 Ω v x - u₀ x)) μ := by
    refine ((((Lp.memLp (wkp0ValueL2 N 1 Ω v)).sub (Lp.memLp u₀)).integrable
      one_le_two).norm.const_mul (max M_c 0)).mono'
      ((aestronglyMeasurable_caratheodory_comp hf_cont hf_meas (Lp.aestronglyMeasurable u₀)).mul
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable u₀))) ?_
    filter_upwards [hf_bdd, mem_clampIntervalSet_iff.mp hu_mem] with x hbdd hux
    dsimp only [Pi.sub_apply]; simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hbdd _ hux).trans (le_max_left M_c 0)) (abs_nonneg _)
  have hfu_eq : ∫ x, clampedReaction c_bar f x (u₀ x) * wkp0ValueL2 N 1 Ω (v - u) x ∂μ =
      ∫ x, f x (u₀ x) * (wkp0ValueL2 N 1 Ω v x - u₀ x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hvn_sub, mem_clampIntervalSet_iff.mp hu_mem] with x hx huv
    dsimp only [clampedReaction] at hx ⊢; rw [hx, max_eq_right huv.1, min_eq_right huv.2]
  have hu_sub_int : Integrable (fun x ↦ α_u * (lam₀ *
      (u₀ x * (wkp0ValueL2 N 1 Ω v x - u₀ x)))) μ :=
    (((Lp.memLp u₀).integrable_mul ((Lp.memLp (wkp0ValueL2 N 1 Ω v)).sub (Lp.memLp u₀))).const_mul
      (α_u * lam₀)).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hsplit_int : α_u * (lam₀ * ∫ x, u₀ x * (wkp0ValueL2 N 1 Ω v x - u₀ x) ∂μ) -
      ∫ x, f x (u₀ x) * (wkp0ValueL2 N 1 Ω v x - u₀ x) ∂μ =
      ∫ x, g x * (wkp0ValueL2 N 1 Ω v x - u₀ x) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hu_sub_int hf_u_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [g]; ring)
  have hdiv_g : (∫ x, g x * (wkp0ValueL2 N 1 Ω v x - u₀ x) ∂μ) =
      ε * ∫ x, g x * ((wkp0ValueL2 N 1 Ω v x - u₀ x) / ε) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by field_simp [hε.ne'])
  have hgrad_le := mul_le_mul_of_nonneg_left (stampacchia_grad_inner_step hc_bar u φ ε).2 hα_nn
  change 0 ≤ α_u * ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u (v - u) -
    ∫ x, clampedReaction c_bar f x (u₀ x) * wkp0ValueL2 N 1 Ω (v - u) x ∂μ at hfv
  rw [ellipticForm_apply, (dirichletWkp0Form N Ω u).map_sub v u, hinner_u, hfu_eq] at hfv
  exact nonneg_of_mul_nonneg_right (by linarith [hsplit_int, hdiv_g, hgrad_le]) hε

private lemma clampInterval_grad_tendsto {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c_bar : ℝ} (hc_bar : 0 < c_bar) {u : TauCeti.Wkp0 volume Ω 2 1}
    (hu_mem : u ∈ clampIntervalSet N Ω c_bar) (φ : TauCeti.Wkp0 volume Ω 2 1)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
    Tendsto (fun n ↦ ∫ x,
      {y | 0 < TauCeti.W1p.value (toW1p u + ε n • toW1p φ) y ∧
            TauCeti.W1p.value (toW1p u + ε n • toW1p φ) y < c_bar}.indicator
        (fun y ↦ ⟪TauCeti.W1p.gradient (toW1p u) y,
          TauCeti.W1p.gradient (toW1p φ) y⟫_ℝ) x ∂μ) atTop
      (𝓝 (dirichletWkp0Form N Ω u φ)) := by
  intro μ; let u₀ := wkp0ValueL2 N 1 Ω u; let φ₀ := wkp0ValueL2 N 1 Ω φ
  have hgrad_supp : ∀ᵐ x ∂μ, ¬ (0 < u₀ x ∧ u₀ x < c_bar) →
      TauCeti.W1p.gradient (toW1p u) x = 0 := by
    have hu_cl : TauCeti.W1p.clamp ENNReal.ofNat_ne_top (le_refl 0) hc_bar.le (toW1p u) =
        toW1p u := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      filter_upwards [TauCeti.W1p.value_clamp_ae ENNReal.ofNat_ne_top (le_refl 0) hc_bar.le
          (toW1p u), mem_clampIntervalSet_iff.mp hu_mem] with x hcv hx
      rw [value_toW1p] at hcv ⊢; rw [hcv, max_eq_left hx.1, min_eq_left hx.2]
    have hg := TauCeti.W1p.gradient_clamp_ae ENNReal.ofNat_ne_top (le_refl 0) hc_bar.le (toW1p u)
    rw [hu_cl] at hg; filter_upwards [hg] with x hx hnot
    rw [hx]; exact indicator_of_notMem (by simpa only [mem_ofPred_eq, value_toW1p] using hnot) _
  rw [dirichletWkp0Form_apply, L2.inner_def]
  change Tendsto _ atTop
    (𝓝 (∫ x, ⟪TauCeti.W1p.gradient (toW1p u) x, TauCeti.W1p.gradient (toW1p φ) x⟫_ℝ ∂μ))
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖TauCeti.W1p.gradient (toW1p u) x‖ * ‖TauCeti.W1p.gradient (toW1p φ) x‖)
    (fun n ↦ (stampacchia_grad_inner_step hc_bar u φ (ε n)).1.aestronglyMeasurable)
    ((Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm)
    (fun n ↦ Filter.Eventually.of_forall fun _ ↦
      (norm_indicator_le_norm_self _ _).trans (norm_inner_le_norm _ _)) ?_
  have hval_all : ∀ᵐ x ∂μ, ∀ n : ℕ,
      TauCeti.W1p.value (toW1p u + ε n • toW1p φ) x = u₀ x + ε n * φ₀ x :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [TauCeti.W1p.value_add_ae (toW1p u) (ε n • toW1p φ),
        TauCeti.W1p.value_smul_ae (ε n) (toW1p φ)] with x hadd hsm
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, value_toW1p, value_toW1p]
  filter_upwards [hval_all, hgrad_supp] with x hval hzero
  by_cases hmem : 0 < u₀ x ∧ u₀ x < c_bar
  · have hlim_w : Tendsto (fun n ↦ u₀ x + ε n * φ₀ x) atTop (𝓝 (u₀ x)) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (hε_lim.mul tendsto_const_nhds)
    have hev : ∀ᶠ n in atTop, 0 < TauCeti.W1p.value (toW1p u + ε n • toW1p φ) x ∧
        TauCeti.W1p.value (toW1p u + ε n • toW1p φ) x < c_bar := by
      filter_upwards [hlim_w.eventually (eventually_gt_nhds hmem.1),
        hlim_w.eventually (eventually_lt_nhds hmem.2)] with n hlo hhi
      rw [hval n]; exact ⟨hlo, hhi⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
  · have hz0 : ⟪TauCeti.W1p.gradient (toW1p u) x, TauCeti.W1p.gradient (toW1p φ) x⟫_ℝ = 0 := by
      rw [hzero hmem, inner_zero_left]
    rw [hz0]; refine tendsto_const_nhds.congr fun n ↦ ?_
    by_cases hn : 0 < TauCeti.W1p.value (toW1p u + ε n • toW1p φ) x ∧
        TauCeti.W1p.value (toW1p u + ε n • toW1p φ) x < c_bar
    · rw [indicator_of_mem hn, hz0]
    · exact (indicator_of_notMem hn _).symm

private lemma clampInterval_dir_firstVariation_nonneg {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {lam₀ σ c_bar M_c : ℝ} (hlam₀ : 0 < lam₀) (hσ : 0 < σ) (hc_bar : 0 < c_bar)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, |f x y| ≤ M_c)
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hf_zero : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ f x 0)
    (hf_cbar : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      f x c_bar ≤ σ * lam₀ * c_bar)
    {u : TauCeti.Wkp0 volume Ω 2 1} (hu_mem : u ∈ clampIntervalSet N Ω c_bar)
    (hu_min : IsMinOn (nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F)
      (clampIntervalSet N Ω c_bar) u) (φ : TauCeti.Wkp0 volume Ω 2 1) :
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
    Integrable (fun x ↦ f x (wkp0ValueL2 N 1 Ω u x) * wkp0ValueL2 N 1 Ω φ x) μ ∧
      0 ≤ a (ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u u) *
            ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u φ -
          ∫ x, f x (wkp0ValueL2 N 1 Ω u x) * wkp0ValueL2 N 1 Ω φ x ∂μ := by
  intro μ
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let u₀ := wkp0ValueL2 N 1 Ω u; let φ₀ := wkp0ValueL2 N 1 Ω φ
  let α_u := a (ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u u)
  have hQ_nn : 0 ≤ ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u u :=
    let ⟨hC₁, hco⟩ := coercive_ellipticForm_dirichletWkp0Form N Ω hlam₀
    (mul_nonneg hC₁.le (sq_nonneg ‖u‖)).trans (hco u)
  have hα_ge : σ ≤ α_u := ha_lb _ hQ_nn
  have hα_pos : 0 < α_u := hσ.trans_le hα_ge
  have hfu_meas : AEStronglyMeasurable (fun x ↦ f x (u₀ x)) μ :=
    aestronglyMeasurable_caratheodory_comp hf_cont hf_meas (Lp.aestronglyMeasurable u₀)
  have hfu_bdd : ∀ᵐ x ∂μ, |f x (u₀ x)| ≤ max M_c 0 := by
    filter_upwards [hf_bdd, mem_clampIntervalSet_iff.mp hu_mem] with x hbdd hx
    exact (hbdd (u₀ x) hx).trans (le_max_left M_c 0)
  have hprod_int : Integrable (fun x ↦ f x (u₀ x) * φ₀ x) μ :=
    (((Lp.memLp φ₀).integrable one_le_two).norm.const_mul (max M_c 0)).mono'
      (hfu_meas.mul (Lp.aestronglyMeasurable φ₀)) (hfu_bdd.mono fun _ hfx ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hfx (abs_nonneg _))
  refine ⟨hprod_int, ?_⟩
  have hu_min' : IsMinOn (nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a
      (clampedPrimitive c_bar f)) (clampIntervalSet N Ω c_bar) u := fun w hw ↦ by
    change nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a (clampedPrimitive c_bar f) u ≤
      nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a (clampedPrimitive c_bar f) w
    rw [nonlocalEnergy_clampedPrimitive_eq _ lam₀ a hF_prim hu_mem,
      nonlocalEnergy_clampedPrimitive_eq _ lam₀ a hF_prim hw]; exact hu_min hw
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let vSeq : ℕ → TauCeti.Wkp0 volume Ω 2 1 := fun n ↦
    wkp0OfW1pMem (TauCeti.W1p.clamp_mem_w1p0Submodule ENNReal.ofNat_ne_top (le_refl 0)
      hc_bar.le ((TauCeti.w1p0Submodule volume Ω 2).add_mem (toW1p_mem u)
        ((TauCeti.w1p0Submodule volume Ω 2).smul_mem (ε n) (toW1p_mem φ))))
  have hv_ae : ∀ n : ℕ, (wkp0ValueL2 N 1 Ω (vSeq n) : _ → ℝ) =ᵐ[μ]
      fun x ↦ min (max (u₀ x + ε n * φ₀ x) 0) c_bar := fun n ↦ by
    rw [← value_toW1p, toW1p_wkp0OfW1pMem]
    filter_upwards [TauCeti.W1p.value_clamp_ae ENNReal.ofNat_ne_top (le_refl 0) hc_bar.le
        (toW1p u + ε n • toW1p φ), TauCeti.W1p.value_add_ae (toW1p u) (ε n • toW1p φ),
      TauCeti.W1p.value_smul_ae (ε n) (toW1p φ)] with x hcv hadd hsm
    rw [hcv, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, value_toW1p, value_toW1p]
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ α_u * lam₀ * u₀ x - f x (u₀ x)
  have hg_meas : AEStronglyMeasurable g μ :=
    ((Lp.aestronglyMeasurable u₀).const_mul (α_u * lam₀)).sub hfu_meas
  have hgφ_int : Integrable (fun x ↦ |g x| * |φ₀ x|) μ := by
    refine ((((Lp.memLp u₀).norm.integrable_mul (Lp.memLp φ₀).norm).const_mul (α_u * lam₀)).add
      (((Lp.memLp φ₀).integrable one_le_two).norm.const_mul (max M_c 0))).mono'
      (hg_meas.norm.mul (Lp.aestronglyMeasurable φ₀).norm) ?_
    filter_upwards [hfu_bdd] with x hfx
    dsimp only [Pi.add_apply, Pi.mul_apply]; simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    have hgx : |g x| ≤ α_u * lam₀ * |u₀ x| + max M_c 0 := by
      calc |α_u * lam₀ * u₀ x - f x (u₀ x)| ≤ |α_u * lam₀ * u₀ x| + |f x (u₀ x)| := abs_sub _ _
        _ = α_u * lam₀ * |u₀ x| + |f x (u₀ x)| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hα_pos.le hlam₀.le)]
        _ ≤ α_u * lam₀ * |u₀ x| + max M_c 0 := add_le_add_right hfx _
    nlinarith [abs_nonneg (φ₀ x)]
  let Lg : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    g x * (if 0 < u₀ x ∧ u₀ x < c_bar then φ₀ x
      else if u₀ x = 0 then max (φ₀ x) 0 else min (φ₀ x) 0)
  have hg_meas_n : ∀ n : ℕ,
      AEStronglyMeasurable (fun x ↦ g x * ((wkp0ValueL2 N 1 Ω (vSeq n) x - u₀ x) / ε n)) μ :=
    fun n ↦ hg_meas.mul (((Lp.aestronglyMeasurable (wkp0ValueL2 N 1 Ω (vSeq n))).sub
      (Lp.aestronglyMeasurable u₀)).mul_const (ε n)⁻¹ |>.congr
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
  have hg_bound_n : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ‖g x * ((wkp0ValueL2 N 1 Ω (vSeq n) x - u₀ x) / ε n)‖ ≤ |g x| * |φ₀ x| := fun n ↦ by
    filter_upwards [hv_ae n, mem_clampIntervalSet_iff.mp hu_mem] with x hvn hux
    rw [hvn, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hε_pos n)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hε_pos n)).mpr
      ((abs_clamp_sub_le hux).trans_eq (by rw [abs_mul, abs_of_pos (hε_pos n), mul_comm])))
      (abs_nonneg _)
  have hg_ae_lim : ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ g x * ((wkp0ValueL2 N 1 Ω (vSeq n) x - u₀ x) / ε n)) atTop (𝓝 (Lg x)) := by
    filter_upwards [ae_all_iff.mpr hv_ae, mem_clampIntervalSet_iff.mp hu_mem] with x hvn hux
    refine tendsto_const_nhds.mul <| tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_clamp_diff_quot_eq (v := φ₀ x) hc_bar hux hε_pos hε_lim] with n hn
    exact (hvn n).symm ▸ hn.symm
  have hg_lim := tendsto_integral_of_dominated_convergence (fun x ↦ |g x| * |φ₀ x|)
    hg_meas_n hgφ_int hg_bound_n hg_ae_lim
  have hLg_int : Integrable Lg μ := hgφ_int.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hg_meas_n hg_ae_lim)
    (by filter_upwards [hg_ae_lim, ae_all_iff.mpr hg_bound_n] with x hx hb
        exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hx) (Eventually.of_forall hb))
  have hLg_le : ∫ x, Lg x ∂μ ≤ ∫ x, g x * φ₀ x ∂μ := by
    refine integral_mono_ae hLg_int (hgφ_int.mono' (hg_meas.mul (Lp.aestronglyMeasurable φ₀))
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_mul])) ?_
    filter_upwards [mem_clampIntervalSet_iff.mp hu_mem, hf_zero, hf_cbar] with x hux hf0 hfc
    dsimp only [Lg]; split_ifs with hmid hz
    · rfl
    · exact mul_le_mul_of_nonpos_left (le_max_left _ _)
        (by dsimp only [g]; rw [hz, mul_zero, zero_sub]; exact neg_nonpos.mpr hf0)
    · have huc : u₀ x = c_bar := by
        rcases eq_or_lt_of_le hux.1 with h0 | hpos; · exact (hz h0.symm).elim
        rcases eq_or_lt_of_le hux.2 with hc | hlt; · exact hc
        exact (hmid ⟨hpos, hlt⟩).elim
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by
        dsimp only [g]; rw [huc]
        have hαc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_ge hlam₀.le)
          hc_bar.le
        linarith)
  have hlim_ge : 0 ≤ α_u * dirichletWkp0Form N Ω u φ + ∫ x, Lg x ∂μ :=
    ge_of_tendsto
      ((tendsto_const_nhds.mul (clampInterval_grad_tendsto hc_bar hu_mem φ hε_lim)).add hg_lim)
      (Filter.Eventually.of_forall fun n ↦ clampInterval_step_nonneg hΩ hc_bar (hε_pos n)
        ha hf_cont hf_meas hf_bdd hu_mem hu_min' hα_pos.le φ)
  have hgφ_split : ∫ x, g x * φ₀ x ∂μ =
      α_u * (lam₀ * ⟪u₀, φ₀⟫_ℝ) - ∫ x, f x (u₀ x) * φ₀ x ∂μ := by
    have huφ_int : Integrable (fun x ↦ α_u * lam₀ * (u₀ x * φ₀ x)) μ :=
      ((Lp.memLp u₀).integrable_mul (Lp.memLp φ₀)).const_mul (α_u * lam₀)
    rw [show (fun x ↦ g x * φ₀ x) = fun x ↦ α_u * lam₀ * (u₀ x * φ₀ x) - f x (u₀ x) * φ₀ x from
        funext fun x ↦ by dsimp only [g]; ring,
      integral_sub huφ_int hprod_int, integral_const_mul, L2.inner_def,
      show ∫ x, ⟪u₀ x, φ₀ x⟫_ℝ ∂μ = ∫ x, u₀ x * φ₀ x ∂μ from
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          change ⟪u₀ y, φ₀ y⟫_ℝ = u₀ y * φ₀ y; rw [RCLike.inner_apply, conj_trivial, mul_comm])]
    ring
  change 0 ≤ α_u * ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u φ -
    ∫ x, f x (u₀ x) * φ₀ x ∂μ
  rw [ellipticForm_apply]; linarith

/-- **Stampacchia clamping Euler–Lagrange theorem**: if $u \in \mathcal{M}_{\overline{c}}$
($\overline{c} > 0$) minimizes `nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F` on
$\mathcal{M}_{\overline{c}}$ under $0 < \lambda_0$, $0 < \sigma \le a(s)$ ($s \ge 0$), bounded
Carathéodory $f$ on $[0, \overline{c}]$ with primitive $F$, and the sub- and supersolution sign
conditions $f(x, 0) \ge 0$ and $f(x, \overline{c}) \le \sigma \lambda_0 \overline{c}$ a.e.,
then $u$ is a weak solution in $H_0^1(\Omega)$. -/
theorem isAutonomousNonlocalWeakSolution_of_isMinOn_clampInterval {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {lam₀ σ c_bar M_c : ℝ} (hlam₀ : 0 < lam₀) (hσ : 0 < σ) (hc_bar : 0 < c_bar)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, |f x y| ≤ M_c)
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hf_zero : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ f x 0)
    (hf_cbar : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      f x c_bar ≤ σ * lam₀ * c_bar)
    {u : TauCeti.Wkp0 volume Ω 2 1} (hu_mem : u ∈ clampIntervalSet N Ω c_bar)
    (hu_min : IsMinOn (nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F)
      (clampIntervalSet N Ω c_bar) u) :
    IsAutonomousNonlocalWeakSolution N 1 Ω (dirichletWkp0Form N Ω) lam₀ a f u := by
  rw [isAutonomousNonlocalWeakSolution_iff]; intro v
  have hv_pos := clampInterval_dir_firstVariation_nonneg hΩ hlam₀ hσ hc_bar ha ha_lb hf_cont
    hf_meas hf_bdd hF_prim hf_zero hf_cbar hu_mem hu_min v
  have hv_neg := (clampInterval_dir_firstVariation_nonneg hΩ hlam₀ hσ hc_bar ha ha_lb hf_cont
    hf_meas hf_bdd hF_prim hf_zero hf_cbar hu_mem hu_min (-v)).2
  have hneg_int : ∫ x, f x (wkp0ValueL2 N 1 Ω u x) * wkp0ValueL2 N 1 Ω (-v) x
      ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      -∫ x, f x (wkp0ValueL2 N 1 Ω u x) * wkp0ValueL2 N 1 Ω v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [← integral_neg, map_neg]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (wkp0ValueL2 N 1 Ω v)] with x hx
    change f x (wkp0ValueL2 N 1 Ω u x) * (-(wkp0ValueL2 N 1 Ω v) : Lp ℝ 2 _) x =
      -(f x (wkp0ValueL2 N 1 Ω u x) * wkp0ValueL2 N 1 Ω v x)
    rw [hx, Pi.neg_apply, mul_neg]
  have hell_neg : ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u (-v) =
      -ellipticForm N 1 Ω (dirichletWkp0Form N Ω) lam₀ u v := by
    rw [← neg_one_smul ℝ v, ellipticForm_smul_right]; ring
  dsimp only at hv_pos hv_neg; rw [hneg_int, hell_neg] at hv_neg
  exact ⟨hv_pos.1, by linarith [hv_pos.2, hv_neg]⟩

end StampacchiaEulerLagrange

/-! ### 4. Repaired first-order existence theorem and 3D unit-ball instantiation -/

section RepairedTheorem32

/-- **Repaired first-order positive stationary existence theorem**: on any nonempty bounded open
set $\Omega \subset \mathbb{R}^N$, given $\lambda_0 > 0$, continuous $a \ge \sigma > 0$ on
$[0, \infty)$, bounded Carathéodory $f$ on $[0, \overline{c}]$ with primitive $F$ satisfying
$f(x, 0) \ge 0$, $f(x, \overline{c}) \le \sigma \lambda_0 \overline{c}$, $a(0) \mu_1 < c_0$,
and $F(x, y) \ge \frac{c_0}{2} y^2$ on $[0, r_0]$, there exists $u \in H_0^1(\Omega)$ with
$0 < u$, $u \ne 0$, $0 \le u(x) \le \overline{c}$ a.e., $E(u) < 0$, and $u$ solving the weak
nonlocal equation `IsAutonomousNonlocalWeakSolution`. -/
theorem exists_pos_nontrivial_weakSolution_firstOrder_le_const {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) {lam₀ σ c_bar M_c c₀ r₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hσ : 0 < σ) (hc_bar : 0 < c_bar) (hr₀ : 0 < r₀)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, |f x y| ≤ M_c)
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 c_bar, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hf_zero : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ f x 0)
    (hf_cbar : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      f x c_bar ≤ σ * lam₀ * c_bar)
    (ha_eig : a 0 * firstEigenvalue N 1 Ω (dirichletWkp0Form N Ω) lam₀ < c₀)
    (hF_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc 0 r₀, (c₀ / 2) * y ^ 2 ≤ F x y) :
    ∃ u : TauCeti.Wkp0 volume Ω 2 1, 0 < u ∧ u ≠ 0 ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ wkp0ValueL2 N 1 Ω u x ∧ wkp0ValueL2 N 1 Ω u x ≤ c_bar) ∧
      nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F u < 0 ∧
      IsAutonomousNonlocalWeakSolution N 1 Ω (dirichletWkp0Form N Ω) lam₀ a f u := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let F' := clampedPrimitive c_bar f
  obtain ⟨hC₁_pos, hcoerc_Q⟩ := coercive_ellipticForm_dirichletWkp0Form N Ω hlam₀
  set c₂ : ℝ := (σ * min 1 lam₀ / 4) / (‖wkp0ValueL2 N 1 Ω‖ ^ 2 + 1)
  have hden_pos : 0 < ‖wkp0ValueL2 N 1 Ω‖ ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos
  have hc₂_pos : 0 < c₂ := div_pos (div_pos (mul_pos hσ hC₁_pos) (by norm_num)) hden_pos
  have hc₂_lt : c₂ * ‖wkp0ValueL2 N 1 Ω‖ ^ 2 < σ * min 1 lam₀ / 2 :=
    (show c₂ * ‖wkp0ValueL2 N 1 Ω‖ ^ 2 = (σ * min 1 lam₀ / 4) *
        (‖wkp0ValueL2 N 1 Ω‖ ^ 2 / (‖wkp0ValueL2 N 1 Ω‖ ^ 2 + 1)) by dsimp only [c₂]; ring) ▸
      (mul_lt_mul_of_pos_left ((div_lt_one hden_pos).mpr (lt_add_one _))
        (div_pos (mul_pos hσ hC₁_pos) (by norm_num))).trans (by linarith [mul_pos hσ hC₁_pos])
  set c₀' : ℝ := (max M_c 0) ^ 2 / (4 * c₂)
  have hF'_cont : ∀ᵐ x ∂μ, Continuous (F' x) := ae_continuous_primitive_of_caratheodory
    (hf_cont.mono fun _ h ↦ h.comp (continuous_const.min (continuous_const.max continuous_id)))
    (Filter.Eventually.of_forall fun _ _ ↦ rfl)
  have hF'_int : ∀ w : TauCeti.Wkp0 volume Ω 2 1,
      Integrable (fun x ↦ F' x (wkp0ValueL2 N 1 Ω w x)) μ :=
    integrable_clampedPrimitive_comp hΩ hc_bar.le hf_cont hf_meas hf_bdd
  have hF'_ub : ∀ᵐ x ∂μ, ∀ y : ℝ, F' x y ≤ c₂ * y ^ 2 + c₀' := by
    filter_upwards [hf_cont, hf_bdd] with x hcont hbdd y
    have h4 : 4 * c₂ * (max M_c 0 * |y|) ≤ 4 * c₂ * (c₂ * y ^ 2 + c₀') := by
      have hc₀'_mul : 4 * c₂ * c₀' = (max M_c 0) ^ 2 :=
        mul_div_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 4) hc₂_pos).ne'
      have hexp : 4 * c₂ * (c₂ * y ^ 2 + c₀') - 4 * c₂ * (max M_c 0 * |y|) =
          (2 * c₂ * |y| - max M_c 0) ^ 2 := by
        calc 4 * c₂ * (c₂ * y ^ 2 + c₀') - 4 * c₂ * (max M_c 0 * |y|)
            = 4 * c₂ ^ 2 * y ^ 2 + 4 * c₂ * c₀' - 4 * c₂ * max M_c 0 * |y| := by ring
          _ = 4 * c₂ ^ 2 * |y| ^ 2 + max M_c 0 ^ 2 - 4 * c₂ * max M_c 0 * |y| := by
              rw [sq_abs, hc₀'_mul]
          _ = (2 * c₂ * |y| - max M_c 0) ^ 2 := by ring
      linarith [sq_nonneg (2 * c₂ * |y| - max M_c 0), hexp]
    exact (le_abs_self _).trans ((abs_clampedPrimitive_le hc_bar.le hcont hbdd y).trans
      (le_of_mul_le_mul_left h4 (mul_pos (by norm_num : (0 : ℝ) < 4) hc₂_pos)))
  let C := clampIntervalSet N Ω c_bar
  obtain ⟨u, hu_mem, hu_min'⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    (TauCeti.Wkp0.surjective_inclusionInDoubleDual (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top 1)
    ⟨0, zero_mem_clampIntervalSet N Ω hc_bar.le⟩
    ((isClosed_clampIntervalSet N Ω c_bar).isWeakSeqClosed_of_convex
      (convex_clampIntervalSet N Ω c_bar))
    ((isWeakSeqLowerSemicontinuous_nonlocalEnergy le_rfl hΩ (dirichletWkp0Form_symm N Ω)
      (fun w ↦ (mul_nonneg hC₁_pos.le (sq_nonneg ‖w‖)).trans (hcoerc_Q w))
      ha (fun s hs ↦ hσ.le.trans (ha_lb s hs)) hF'_cont hF'_int
      hF'_ub).isWeakSeqLowerSemicontinuousOn C)
    (Or.inr ((isNormCoercive_nonlocalEnergy hΩ hC₁_pos hcoerc_Q ha hσ ha_lb hF'_int hF'_ub
      hc₂_lt).isNormCoerciveOn C))
  have hu_min : IsMinOn (nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F) C u :=
    fun w hw ↦ by
      change nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F u ≤
        nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F w
      rw [← nonlocalEnergy_clampedPrimitive_eq _ lam₀ a hF_prim hu_mem,
        ← nonlocalEnergy_clampedPrimitive_eq _ lam₀ a hF_prim hw]
      exact EReal.coe_le_coe_iff.mp (hu_min'.1 hw)
  obtain ⟨ψ, hψ_mem, hψ_neg⟩ := exists_clampInterval_nonlocalEnergy_neg hΩ hΩ_ne hlam₀ hc_bar hr₀
    ha (fun w hw ↦ (hF'_int w).congr (by
      filter_upwards [hF_prim, mem_clampIntervalSet_iff.mp hw] with x hprim hx
      exact clampedPrimitive_eq_of_mem_Icc hprim hx)) ha_eig hF_lb
  have hu_neg : nonlocalEnergy N 1 Ω (dirichletWkp0Form N Ω) lam₀ a F u < 0 :=
    (hu_min hψ_mem).trans_lt hψ_neg
  have hF0 : ∀ᵐ x ∂μ, F x 0 = 0 := hF_prim.mono fun _ hx ↦ by
    rw [hx 0 ⟨le_rfl, hc_bar.le⟩, intervalIntegral.integral_same]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, nonlocalEnergy_zero _ _ _ hF0] at hu_neg
    exact lt_irrefl 0 hu_neg
  have hu_nn : 0 ≤ u := wkp0ValueL2_nonneg_iff.mpr
    ((Lp.coeFn_nonneg _).mp ((mem_clampIntervalSet_iff.mp hu_mem).mono fun _ hx ↦ hx.1))
  exact ⟨u, lt_of_le_of_ne hu_nn hu_ne.symm, hu_ne, mem_clampIntervalSet_iff.mp hu_mem, hu_neg,
    isAutonomousNonlocalWeakSolution_of_isMinOn_clampInterval hΩ hlam₀ hσ hc_bar ha ha_lb hf_cont
      hf_meas hf_bdd hF_prim hf_zero hf_cbar hu_mem hu_min⟩

/-- Concrete 3D unit-ball instantiation on $\Omega = B(0, 1) \subset \mathbb{R}^3$ with
$\lambda_0 = 1$, $a(s) = 1 + \frac{s}{1 + |s|}$ ($\sigma = 1$), $f(x, y) = \kappa y - y^3$,
$\kappa = 2 \mu_1 + 2$, and $\overline{c} = \sqrt{\kappa}$. -/
theorem exists_concrete_dirichlet_pos_weakSolution :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
    let a : ℝ → ℝ := fun s ↦ 1 + s / (1 + |s|)
    let μ₁ : ℝ := firstEigenvalue 3 1 Ω (dirichletWkp0Form 3 Ω) 1
    let κ : ℝ := 2 * μ₁ + 2
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ y ↦ κ * y - y ^ 3
    let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ y ↦ (κ / 2) * y ^ 2 - (1 / 4) * y ^ 4
    let c_bar : ℝ := Real.sqrt κ
    Continuous a ∧ MonotoneOn a (Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 1 ≤ a s) ∧
      0 < μ₁ ∧ 0 < c_bar ∧ (∀ x, 0 ≤ f x 0) ∧ (∀ x, f x c_bar ≤ 1 * 1 * c_bar) ∧
      ∃ u : TauCeti.Wkp0 volume Ω 2 1, 0 < u ∧ u ≠ 0 ∧ u ∈ clampIntervalSet 3 Ω c_bar ∧
        nonlocalEnergy 3 1 Ω (dirichletWkp0Form 3 Ω) 1 a F u < 0 ∧
        IsAutonomousNonlocalWeakSolution 3 1 Ω (dirichletWkp0Form 3 Ω) 1 a f u := by
  dsimp only
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
  let a : ℝ → ℝ := fun s ↦ 1 + s / (1 + |s|)
  let μ₁ : ℝ := firstEigenvalue 3 1 Ω (dirichletWkp0Form 3 Ω) 1
  let κ : ℝ := 2 * μ₁ + 2
  let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ y ↦ κ * y - y ^ 3
  let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ y ↦ (κ / 2) * y ^ 2 - (1 / 4) * y ^ 4
  let c_bar : ℝ := Real.sqrt κ
  obtain ⟨hC₁_pos, hcoerc_Q⟩ := coercive_ellipticForm_dirichletWkp0Form 3 Ω one_pos
  have hμ₁_pos : 0 < μ₁ := firstEigenvalue_pos (Metric.nonempty_ball.mpr zero_lt_one) hC₁_pos
    hcoerc_Q
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hc_bar_pos : 0 < c_bar := Real.sqrt_pos.mpr hκ_pos
  have ha_cont : Continuous a := continuous_const.add
    (continuous_id.div (continuous_const.add continuous_abs) fun s ↦
      (add_pos_of_pos_of_nonneg one_pos (abs_nonneg s)).ne')
  have ha_mono : MonotoneOn a (Ici 0) := fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
    dsimp only [a]; rw [mem_Ici] at hs₁ hs₂
    rw [add_le_add_iff_left, abs_of_nonneg hs₁, abs_of_nonneg hs₂,
      div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have ha_lb : ∀ s : ℝ, 0 ≤ s → 1 ≤ a s := fun s hs ↦ by
    dsimp only [a]; linarith [div_nonneg hs (add_nonneg zero_le_one (abs_nonneg s))]
  have hf_zero : ∀ x, 0 ≤ f x 0 := fun _ ↦ by dsimp only [f]; norm_num
  have hf_cbar : ∀ x, f x c_bar ≤ 1 * 1 * c_bar := fun _ ↦ by
    dsimp only [f, c_bar]
    rw [show Real.sqrt κ ^ 3 = Real.sqrt κ ^ 2 * Real.sqrt κ by ring, Real.sq_sqrt hκ_pos.le,
      sub_self]; exact mul_nonneg (by norm_num) hc_bar_pos.le
  have hF_prim : ∀ x (y : ℝ), F x y = ∫ θ in (0 : ℝ)..y, f x θ := fun _ y ↦ by
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ ↦ (κ / 2) * s ^ 2 - (1 / 4) * s ^ 4) (κ * θ - θ ^ 3) θ := fun θ _ ↦
      (((hasDerivAt_pow 2 θ).const_mul (κ / 2)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)).sub
      (((hasDerivAt_pow 4 θ).const_mul (1 / 4 : ℝ)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub]; ring))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.mul continuous_id).sub (continuous_pow 3)).intervalIntegrable 0 y)
    dsimp only [F, f]; linarith [hint]
  have hf_bdd : ∀ x, ∀ y ∈ Icc 0 c_bar, |f x y| ≤ κ * c_bar + c_bar ^ 3 := fun _ y hy ↦
    (abs_sub _ _).trans ((by rw [abs_of_nonneg (mul_nonneg hκ_pos.le hy.1),
      abs_of_nonneg (pow_nonneg hy.1 3)] : |κ * y| + |y ^ 3| = κ * y + y ^ 3).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hy.2 hκ_pos.le) (pow_le_pow_left₀ hy.1 hy.2 3)))
  have ha0 : a 0 * μ₁ < 2 * μ₁ + 1 := by
    rw [show a 0 = 1 by dsimp only [a]; norm_num, one_mul]; linarith
  have hF_lb : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, ((2 * μ₁ + 1) / 2) * y ^ 2 ≤ F x y := fun _ y hy ↦ by
    dsimp only [F, κ]
    have hy4 : y ^ 4 ≤ 2 * y ^ 2 := by
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      nlinarith [mul_le_mul_of_nonneg_right hy2 (sq_nonneg y), sq_nonneg y]
    linarith
  obtain ⟨u, hu_pos, hu_ne, hu_mem, hu_neg, hu_sol⟩ :=
    exists_pos_nontrivial_weakSolution_firstOrder_le_const Metric.isBounded_ball
      (Metric.nonempty_ball.mpr zero_lt_one) one_pos one_pos hc_bar_pos one_pos ha_cont ha_lb
      (Filter.Eventually.of_forall fun _ ↦
        (continuous_const.mul continuous_id).sub (continuous_pow 3))
      (fun _ ↦ aestronglyMeasurable_const) (Filter.Eventually.of_forall hf_bdd)
      (Filter.Eventually.of_forall fun x y _ ↦ hF_prim x y)
      (Filter.Eventually.of_forall hf_zero) (Filter.Eventually.of_forall hf_cbar) ha0
      (Filter.Eventually.of_forall hF_lb)
  exact ⟨ha_cont, ha_mono, ha_lb, hμ₁_pos, hc_bar_pos, hf_zero, hf_cbar,
    ⟨u, hu_pos, hu_ne, mem_clampIntervalSet_iff.mpr hu_mem, hu_neg, hu_sol⟩⟩

private lemma nonneg_on_Icc_of_Ioo_of_endpoints_1d {φ : ℝ → ℝ}
    (h0 : φ 0 = 0) (hπ : φ Real.pi = 0) (hpos : ∀ x ∈ Ioo 0 Real.pi, 0 ≤ φ x) :
    ∀ x ∈ Icc 0 Real.pi, 0 ≤ φ x := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0; · simp [h0]
  rcases eq_or_lt_of_le hx.2 with rfl | hxπ; · simp [hπ]
  exact hpos x ⟨hx0, hxπ⟩

private lemma integral_deriv_mul_deriv_eq_neg_deriv2_mul_1d {u u' u'' φ : ℝ → ℝ}
    (hu1 : ∀ x : ℝ, HasDerivAt u (u' x) x) (hu2 : ∀ x : ℝ, HasDerivAt u' (u'' x) x)
    (hu''_cont : Continuous u'') (hφ_diff : ∀ x ∈ Icc 0 Real.pi, DifferentiableAt ℝ φ x)
    (hφ_cont : ContinuousOn (deriv φ) (Icc 0 Real.pi)) (hφ0 : φ 0 = 0) (hφπ : φ Real.pi = 0) :
    ∫ x in (0 : ℝ)..Real.pi, deriv u x * deriv φ x = ∫ x in (0 : ℝ)..Real.pi, (-u'' x) * φ x := by
  have hv : ∀ x ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt φ (deriv φ x) x := by
    rw [uIcc_of_le Real.pi_pos.le]; exact fun x hx ↦ (hφ_diff x hx).hasDerivAt
  rw [funext fun x ↦ (hu1 x).deriv,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hu2 x) hv
      (hu''_cont.intervalIntegrable 0 Real.pi) (hφ_cont.intervalIntegrable_of_Icc Real.pi_pos.le),
    hφπ, hφ0]
  simp only [mul_zero, sub_zero, zero_sub, neg_mul, intervalIntegral.integral_neg]

/-- **Sharpness remark** for `exists_pos_nontrivial_weakSolution_firstOrder_le_const` when
standing dissipativity `\eqref{CCCCCondf2}` (`(8)`) is dropped: on $(0, \pi)$ with $a(s) = 1$
and $f(x, u) = -1$ (which violates `\eqref{CCCCCondf2}` (`(8)`) and `hf_zero : 0 ≤ f x 0`),
$\overline{u}(x) = \sin x$ satisfies $0 \le \overline{u} \le 1$, vanishes at $0$ and $\pi$, and
inequality against nonnegative $C^1([0, \pi])$ test functions, yet the unique weak solution
$u_*(x) = -\frac{1}{2} x (\pi - x)$ is strictly negative on $(0, \pi)$. -/
theorem exists_oneDim_negativeForcing_sharpness_without_hf_zero :
    let a : ℝ → ℝ := fun _ ↦ 1; let f : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    let uBar : ℝ → ℝ := Real.sin; let uStar : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x * (Real.pi - x)
    Continuous a ∧ Monotone a ∧ (∀ s : ℝ, 1 ≤ a s) ∧ Continuous (Function.uncurry f) ∧
      (∀ x u, |f x u| ≤ 1) ∧
      ((∀ x ∈ Ioo 0 Real.pi, 0 ≤ uBar x ∧ uBar x ≤ 1) ∧ uBar 0 = 0 ∧ uBar Real.pi = 0) ∧
      (∀ φ : ℝ → ℝ, (∀ x ∈ Icc 0 Real.pi, DifferentiableAt ℝ φ x) →
        ContinuousOn (deriv φ) (Icc 0 Real.pi) → φ 0 = 0 → φ Real.pi = 0 →
        (∀ x ∈ Ioo 0 Real.pi, 0 ≤ φ x) →
        0 ≤ a (∫ x in (0 : ℝ)..Real.pi, (deriv uBar x) ^ 2) *
            (∫ x in (0 : ℝ)..Real.pi, deriv uBar x * deriv φ x) -
          ∫ x in (0 : ℝ)..Real.pi, f x (uBar x) * φ x) ∧
      ContDiff ℝ 2 uStar ∧ uStar 0 = 0 ∧ uStar Real.pi = 0 ∧
      (∀ x : ℝ, a (∫ t in (0 : ℝ)..Real.pi, (deriv uStar t) ^ 2) * (-deriv (deriv uStar) x) =
        f x (uStar x)) ∧
      (∀ φ : ℝ → ℝ, (∀ x ∈ Icc 0 Real.pi, DifferentiableAt ℝ φ x) →
        ContinuousOn (deriv φ) (Icc 0 Real.pi) → φ 0 = 0 → φ Real.pi = 0 →
        a (∫ x in (0 : ℝ)..Real.pi, (deriv uStar x) ^ 2) *
            (∫ x in (0 : ℝ)..Real.pi, deriv uStar x * deriv φ x) =
          ∫ x in (0 : ℝ)..Real.pi, f x (uStar x) * φ x) ∧
      (∀ x ∈ Ioo 0 Real.pi, uStar x < 0) ∧ uStar (Real.pi / 2) = -Real.pi ^ 2 / 8 ∧
      (∀ w : ℝ → ℝ, (∀ x ∈ Icc 0 Real.pi, DifferentiableAt ℝ w x) →
        ContinuousOn (deriv w) (Icc 0 Real.pi) → w 0 = 0 → w Real.pi = 0 →
        (∀ φ : ℝ → ℝ, (∀ x ∈ Icc 0 Real.pi, DifferentiableAt ℝ φ x) →
          ContinuousOn (deriv φ) (Icc 0 Real.pi) → φ 0 = 0 → φ Real.pi = 0 →
          a (∫ x in (0 : ℝ)..Real.pi, (deriv w x) ^ 2) *
              (∫ x in (0 : ℝ)..Real.pi, deriv w x * deriv φ x) =
            ∫ x in (0 : ℝ)..Real.pi, f x (w x) * φ x) →
        ∀ x ∈ Icc 0 Real.pi, w x = uStar x) := by
  dsimp only
  let uStar : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x * (Real.pi - x)
  have huStar_d1 : ∀ x : ℝ, HasDerivAt uStar (x - Real.pi / 2) x := fun x ↦ by
    rw [show uStar = fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - (Real.pi / 2) * t by
      ext t; dsimp [uStar]; ring]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x x := by
      simpa [mul_comm] using (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    exact h1.sub (by simpa using (hasDerivAt_id x).const_mul (Real.pi / 2))
  have huStar_d2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - Real.pi / 2) 1 x := fun x ↦ by
    simpa using (hasDerivAt_id x).sub_const (Real.pi / 2)
  have huStar_weak : ∀ φ : ℝ → ℝ, (∀ x ∈ Icc 0 Real.pi, DifferentiableAt ℝ φ x) →
      ContinuousOn (deriv φ) (Icc 0 Real.pi) → φ 0 = 0 → φ Real.pi = 0 →
      (1 : ℝ) * (∫ x in (0 : ℝ)..Real.pi, deriv uStar x * deriv φ x) =
        ∫ x in (0 : ℝ)..Real.pi, (-1 : ℝ) * φ x := fun φ hφ_diff hφ_cont hφ0 hφπ ↦ by
    rw [one_mul]
    exact integral_deriv_mul_deriv_eq_neg_deriv2_mul_1d huStar_d1 huStar_d2 continuous_const
      hφ_diff hφ_cont hφ0 hφπ
  refine ⟨continuous_const, monotone_const, fun _ ↦ le_rfl, continuous_const, fun _ _ ↦ by norm_num,
    ⟨fun x hx ↦ ⟨(Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le, Real.sin_le_one x⟩,
      Real.sin_zero, Real.sin_pi⟩, ?_, by fun_prop, by ring, by ring, ?_, huStar_weak,
    fun x hx ↦ by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)], by ring, ?_⟩
  · intro φ hφ_diff hφ_cont hφ0 hφπ hφ_nn
    have hibp := integral_deriv_mul_deriv_eq_neg_deriv2_mul_1d
      Real.hasDerivAt_sin Real.hasDerivAt_cos Real.continuous_sin.neg hφ_diff hφ_cont hφ0 hφπ
    simp only [one_mul, neg_neg] at hibp ⊢
    have hφ_cont0 : ContinuousOn φ (Icc 0 Real.pi) :=
      fun x hx ↦ (hφ_diff x hx).continuousAt.continuousWithinAt
    have hint1 : IntervalIntegrable (fun x ↦ Real.sin x * φ x) volume 0 Real.pi :=
      (Real.continuous_sin.continuousOn.mul hφ_cont0).intervalIntegrable_of_Icc Real.pi_pos.le
    have hint2 : IntervalIntegrable (fun x ↦ (-1 : ℝ) * φ x) volume 0 Real.pi :=
      (continuousOn_const.mul hφ_cont0).intervalIntegrable_of_Icc Real.pi_pos.le
    rw [hibp, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_nonneg Real.pi_pos.le fun x hx ↦ ?_
    rw [show Real.sin x * φ x - (-1 : ℝ) * φ x = (Real.sin x + 1) * φ x by ring]
    exact mul_nonneg (by linarith [Real.neg_one_le_sin x])
      (nonneg_on_Icc_of_Ioo_of_endpoints_1d hφ0 hφπ hφ_nn x hx)
  · intro x; rw [one_mul]; change -(deriv (deriv uStar) x) = -1
    rw [funext fun t ↦ (huStar_d1 t).deriv, (huStar_d2 x).deriv]
  · intro w hw_diff hw_cont hw0 hwπ hw_sol x hx
    let φ : ℝ → ℝ := fun t ↦ w t - uStar t
    have hφ_hd : ∀ t ∈ Icc 0 Real.pi, HasDerivAt φ (deriv w t - (t - Real.pi / 2)) t :=
      fun t ht ↦ (hw_diff t ht).hasDerivAt.sub (huStar_d1 t)
    have hφ_deriv_eq : EqOn (deriv φ) (fun t ↦ deriv w t - (t - Real.pi / 2)) (Icc 0 Real.pi) :=
      fun t ht ↦ (hφ_hd t ht).deriv
    have hφ_cont : ContinuousOn (deriv φ) (Icc 0 Real.pi) :=
      (hw_cont.sub (continuousOn_id.sub continuousOn_const)).congr hφ_deriv_eq
    have hφ0 : φ 0 = 0 := by dsimp [φ, uStar]; linarith
    have hφπ : φ Real.pi = 0 := by dsimp [φ, uStar]; ring_nf; linarith
    have heq_w := hw_sol φ (fun t ht ↦ (hφ_hd t ht).differentiableAt) hφ_cont hφ0 hφπ
    have heq_u := huStar_weak φ (fun t ht ↦ (hφ_hd t ht).differentiableAt) hφ_cont hφ0 hφπ
    rw [one_mul] at heq_w heq_u
    have hint_w : IntervalIntegrable (fun t ↦ deriv w t * deriv φ t) volume 0 Real.pi :=
      (hw_cont.mul hφ_cont).intervalIntegrable_of_Icc Real.pi_pos.le
    have hint_u : IntervalIntegrable (fun t ↦ deriv uStar t * deriv φ t) volume 0 Real.pi := by
      rw [funext fun t ↦ (huStar_d1 t).deriv]
      exact ((continuousOn_id.sub continuousOn_const).mul hφ_cont).intervalIntegrable_of_Icc
        Real.pi_pos.le
    have hdiff_int : ∫ t in (0 : ℝ)..Real.pi, (deriv φ t) ^ 2 = 0 := by
      have hcongr : EqOn (fun t ↦ (deriv φ t) ^ 2)
          (fun t ↦ deriv w t * deriv φ t - deriv uStar t * deriv φ t) (uIcc 0 Real.pi) := by
        rw [uIcc_of_le Real.pi_pos.le]
        exact fun t ht ↦ by dsimp only; rw [(huStar_d1 t).deriv, hφ_deriv_eq ht]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint_w hint_u,
        heq_w, heq_u, sub_self]
    have hderiv_zero : ∀ t ∈ Icc 0 Real.pi, deriv φ t = 0 := fun t ht ↦ by
      by_contra hne
      have hpos : 0 < ∫ s in (0 : ℝ)..Real.pi, (deriv φ s) ^ 2 :=
        intervalIntegral.integral_pos Real.pi_pos (hφ_cont.pow 2)
          (fun s _ ↦ sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hne⟩
      linarith
    have hφ_zero_hd : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt φ 0 s := by
      rw [uIcc_of_le hx.1]; intro s hs
      have hsI : s ∈ Icc 0 Real.pi := ⟨hs.1, hs.2.trans hx.2⟩
      exact (by linarith [hφ_deriv_eq hsI, hderiv_zero s hsI] :
        deriv w s - (s - Real.pi / 2) = 0) ▸ hφ_hd s hsI
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_zero_hd
      (intervalIntegrable_const (c := (0 : ℝ)))
    simp only [intervalIntegral.integral_zero, hφ0, sub_zero] at hftc
    change 0 = w x - (-(1 / 2 : ℝ) * x * (Real.pi - x)) at hftc; linarith

end RepairedTheorem32

end Papers.arxiv_2507_20257

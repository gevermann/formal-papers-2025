module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.Equivalence
public import Papers.arxiv_2510_27540.PiecewiseLinear
public import Papers.arxiv_2510_27540.PolyhedralGeometry
public import Papers.arxiv_2510_27540.ProximalSplitting
public import Papers.arxiv_2510_27540.PLQGeometry

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# PLQ Linear Convergence and Algorithm Equivalences

Formalization of Algorithm 1 (`\label{algo.DR}`, `\eqref{eq:FPI_DR}`), unscaled dual ADMM step
equivalence, $\Gamma_0$ and PLQ preservation of the ADMM primal infimal
projections (`\label{prop:linconv}`, Rockafellar--Wets Prop. 11.32(b)), piecewise affineness of
all six optimization operators, and Proposition 5 on local error bounds
and linear convergence to optimal solutions.

## Main declarations

- `drOp_eq_prox_form`, `drOp_iterate_eq_algoDR`, `unscaledAdmmStep_iff_drOp_dual`,
  `unscaledAdmmStep_eq_drOp_dual`.
- `inGamma0_admmPrimalTildeF_of_isPLQ`, `isPLQFunction_admmPrimalTildeF_of_isPLQ`,
  `inGamma0_admmPrimalTildeG_of_isPLQ`, `isPLQFunction_admmPrimalTildeG_of_isPLQ`,
  `isPLQFunction_admmPrimalTildeF_of_inGamma0`, `isPLQFunction_admmPrimalTildeG_of_inGamma0`.
- `isPiecewiseAffine_drOp_of_isPLQ`, `isPiecewiseAffine_admmOp_of_isPLQ`,
  `isPiecewiseAffine_admmOp_of_primal`, `isPiecewiseAffine_gdOp_of_isPLQ`,
  `isPiecewiseAffine_gpOp_of_isPLQ`, `isPiecewiseAffine_pgOp_of_isPLQ`.
- `hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine`,
  `linconv_proxOp_of_isPLQ`, `linconv_drOp_of_isPLQ`, `linconv_admmOp_of_isPLQ`,
  `linconv_admmOp_of_primal`, `linconv_gdOp_of_isPLQ`, `linconv_gpOp_of_isPLQ`,
  `linconv_pgOp_of_isPLQ`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`):
  - Section 4.1.1 (`\label{algo.DR}`, `\eqref{eq:FPI_DR}`): `drOp_eq_prox_form`,
    `drOp_iterate_eq_algoDR`.
  - Section 4.1.3: `unscaledAdmmStep_iff_drOp_dual`,
    `unscaledAdmmStep_eq_drOp_dual`.
  - Section 4.2: primal infimal projections
    (`inGamma0_admmPrimalTildeF_of_isPLQ`, `isPLQFunction_admmPrimalTildeF_of_isPLQ`,
    `inGamma0_admmPrimalTildeG_of_isPLQ`, `isPLQFunction_admmPrimalTildeG_of_isPLQ`), operator
    piecewise affineness, and all six convergence cases (`linconv_*_of_isPLQ`).

## Formalization Notes

- The smoothness/step-size correction from Example 2 and Proposition 5(ii) is incorporated via
  explicit $L$-smoothness with $0 < \lambda < 2 / L$
  (see `Papers/arxiv_2510_27540/ErrataExamples.lean`).
- In Algorithm 2, the unscaled dual update
  $w_{k+1} = w_k + \rho(Ax_{k+1} + By_{k+1} - c)$ is proven equivalent in
  `unscaledAdmmStep_iff_drOp_dual` / `unscaledAdmmStep_eq_drOp_dual` to the dual Douglas--Rachford
  step $F_{DR}^{\hat{g}, \hat{f}, \rho, 1/2}$ on $w - \rho B y$ (see
  `Papers/arxiv_2510_27540/PLQErrataExamples.lean`, Section 2).
- In Proposition 5(ii), proximal-gradient optimality
  $\mathcal{F}_{F_{PG}} = \arg\min(f + g)$ requires $\lambda = \gamma$; for $\lambda \ne \gamma$,
  fixed points satisfy $-(\lambda / \gamma)\nabla f(x) \in \partial g(x)$ (see
  `Papers/arxiv_2510_27540/PLQErrataExamples.lean`, Section 3).
- Proposition 5 omits nonemptiness of $\mathcal{F}_F$, nonemptiness of
  $S$ for $F_{GP}$, and dual finiteness ($\exists y, \hat{f}(y) < \infty$ and
  $\exists y, \hat{g}(y) < \infty$) needed for Rockafellar--Wets Prop. 11.32(b) to give
  $\tilde{f}, \tilde{g} \in \Gamma_0$ (see `Papers/arxiv_2510_27540/PLQErrataExamples.lean`,
  Section 4).
-/

public section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### 1. Douglas--Rachford and Unscaled ADMM Step Correspondence -/

/-- Proximal form of the Douglas--Rachford operator (`\eqref{eq:FPI_DR}`):
$F_{DR}(w) = w + 2\alpha(\mathrm{prox}_{\gamma g}(2\mathrm{prox}_{\gamma f}(w) - w) -
\mathrm{prox}_{\gamma f}(w))$. -/
theorem drOp_eq_prox_form {n : ℕ} (f g : Euc n → EReal) (γ α : ℝ) (w : Euc n) :
    drOp f g γ α w =
      w + (2 * α) • (proxOp g γ ((2 : ℝ) • proxOp f γ w - w) - proxOp f γ w) := by
  rw [drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply]
  module

/-- Single step of the Douglas--Rachford iteration matches evaluation of
`drOp`. -/
theorem drOp_iterate_eq_algoDR {n : ℕ} {f g : Euc n → EReal} {γ α : ℝ}
    {w xNext yNext wNext : Euc n} (hx : xNext = proxOp f γ w)
    (hy : yNext = proxOp g γ ((2 : ℝ) • xNext - w))
    (hw : wNext = w + (2 * α) • (yNext - xNext)) :
    wNext = drOp f g γ α w := by
  rw [hw, hy, hx, drOp_eq_prox_form]

private lemma neg_transpose_mem_subdifferential_of_isMinOn_augLag {m k : ℕ}
    {h : Euc k → EReal} (hh : VariationalAnalysis.InGamma0 h) (M : Matrix (Fin m) (Fin k) ℝ)
    (w r₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) {xStar : Euc k}
    (hmin : IsMinOn (fun x : Euc k ↦ h x + ((⟪w, M.toEuclideanLin x + r₀⟫_ℝ +
      (ρ / 2) * ‖M.toEuclideanLin x + r₀‖ ^ 2 : ℝ) : EReal)) Set.univ xStar) :
    -(Mᵀ.toEuclideanLin (w + ρ • (M.toEuclideanLin xStar + r₀))) ∈
      TauCeti.subdifferential (innerₗ (Euc k)) h xStar := by
  let L : Euc k →L[ℝ] Euc m := M.toEuclideanLin.toContinuousLinearMap
  let q : Euc k → ℝ := fun x ↦ ⟪w, L x + r₀⟫_ℝ + (ρ / 2) * ‖L x + r₀‖ ^ 2
  let qE : Euc k → EReal := fun x ↦ (q x : EReal)
  have hL_adj (u : Euc k) (v : Euc m) : ⟪Mᵀ.toEuclideanLin v, u⟫_ℝ = ⟪v, L u⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]; rfl
  have hq_grad (x : Euc k) :
      HasGradientAt q (Mᵀ.toEuclideanLin (w + ρ • (M.toEuclideanLin x + r₀))) x := by
    let g_lin : Euc k →L[ℝ] ℝ := (innerSL ℝ w).comp L
    have h1 : HasFDerivAt (fun z ↦ ⟪w, L z + r₀⟫_ℝ) g_lin x := by
      have haff : (fun z ↦ ⟪w, L z + r₀⟫_ℝ) = fun z ↦ g_lin z + ⟪w, r₀⟫_ℝ := by
        ext z; simp [g_lin, inner_add_right]
      rw [haff]
      exact g_lin.hasFDerivAt.add_const _
    have h2 : HasFDerivAt (fun z ↦ (ρ / 2) * ‖L z + r₀‖ ^ 2)
        (ρ • ((innerSL ℝ (L x + r₀)).comp L)) x := by
      have hLaff : HasFDerivAt (fun z : Euc k ↦ L z + r₀) L x := L.hasFDerivAt.add_const r₀
      have hsq := ((hasStrictFDerivAt_norm_sq (L x + r₀)).hasFDerivAt.comp x hLaff).const_smul
        (ρ / 2)
      refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, nsmul_eq_mul, Nat.cast_ofNat,
        innerSL_apply_apply, smul_eq_mul]
      ring
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [g_lin, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [hL_adj v _]
    change ⟪w, L v⟫_ℝ + ρ * ⟪L x + r₀, L v⟫_ℝ = ⟪w + ρ • (L x + r₀), L v⟫_ℝ
    rw [inner_add_left w, inner_smul_left, conj_trivial]
  have hq_conv : ConvexOn ℝ Set.univ q := by
    refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun x _ ↦ hq_grad x)).mpr fun x _ y _ ↦ ?_
    have hdiff : Mᵀ.toEuclideanLin (w + ρ • (M.toEuclideanLin y + r₀)) -
        Mᵀ.toEuclideanLin (w + ρ • (M.toEuclideanLin x + r₀)) =
        Mᵀ.toEuclideanLin (ρ • M.toEuclideanLin (y - x)) := by
      simp only [map_add, map_smul, map_sub, smul_add, smul_sub]; abel
    rw [hdiff, hL_adj, real_inner_smul_left, show L (y - x) = M.toEuclideanLin (y - x) from rfl,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg hρ.le (sq_nonneg _)
  have hq_cont : Continuous q := by
    refine (continuous_const.inner (L.continuous.add continuous_const)).add ?_
    exact continuous_const.mul (((L.continuous.add continuous_const).norm).pow 2)
  have hqE_conv : Convex ℝ {p : Euc k × ℝ | qE p.1 ≤ (p.2 : EReal)} := by
    simpa [qE] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hq_conv
  have hqE_g0 : VariationalAnalysis.InGamma0 qE :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      continuous_coe_real_ereal.comp hq_cont |>.lowerSemicontinuous, hqE_conv⟩
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  have hhq := hh.add_of_exists_ne_top hqE_g0 ⟨x₀, hx₀, EReal.coe_ne_top _⟩
  have h0_mem : (0 : Euc k) ∈ TauCeti.subdifferential (innerₗ (Euc k)) (h + qE) xStar :=
    (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc k))
      hhq.isProperPotential).mpr (by simpa [qE, q, L] using hmin)
  have hqual : ∃ z₀ : Euc k, h z₀ ≠ ⊤ ∧ qE z₀ ≠ ⊤ ∧ ∃ M_bd : ℝ, ∀ᶠ w in 𝓝 z₀,
      qE w ≤ (M_bd : EReal) :=
    ⟨x₀, hx₀, EReal.coe_ne_top _, q x₀ + 1,
      (hq_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (q x₀)))).mono
        fun _ hz ↦ EReal.coe_le_coe_iff.2 hz.le⟩
  rw [TauCeti.subdifferential_innerₗ_add_eq hh.convex_epigraph hqE_conv hh.ne_bot hqE_g0.ne_bot
    hqual xStar] at h0_mem
  rcases h0_mem with ⟨u, hu, v, hv, huv⟩
  have hv_eq : v = Mᵀ.toEuclideanLin (w + ρ • (M.toEuclideanLin xStar + r₀)) := by
    have hgrad_eq := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (hq_grad xStar).differentiableAt
    simpa [qE] using hgrad_eq.symm.trans (hq_grad xStar).gradient
  rw [hv_eq] at huv
  rwa [eq_neg_of_add_eq_zero_left huv] at hu

private lemma subdifferential_admmDualF_of_transpose_mem {m n₁ : ℕ} {f : Euc n₁ → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m)
    {x : Euc n₁} {u : Euc m}
    (hu : -(Aᵀ.toEuclideanLin u) ∈ TauCeti.subdifferential (innerₗ (Euc n₁)) f x) :
    c - A.toEuclideanLin x ∈ TauCeti.subdifferential (innerₗ (Euc m)) (admmDualF f A c) u := by
  have hx : x ∈ TauCeti.subdifferential (innerₗ (Euc n₁))
      (TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f) (-(Aᵀ.toEuclideanLin u)) :=
    (hf.mem_subdifferential_fenchelConjugate_iff).mpr hu
  rw [TauCeti.mem_subdifferential_iff] at hx ⊢
  refine ⟨EReal.add_ne_bot_iff.mpr ⟨hx.1, EReal.coe_ne_bot _⟩,
    EReal.add_ne_top hx.2.1 (EReal.coe_ne_top _), fun z ↦ ?_⟩
  have hle := hx.2.2 (-(Aᵀ.toEuclideanLin z))
  simp only [innerₗ_apply_apply, admmDualF_apply] at hle ⊢
  have hAT : ⟪Aᵀ.toEuclideanLin (z - u), x⟫_ℝ = ⟪z - u, A.toEuclideanLin x⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hinn : ⟪z - u, c - A.toEuclideanLin x⟫_ℝ =
      ⟪-(Aᵀ.toEuclideanLin z) - -(Aᵀ.toEuclideanLin u), x⟫_ℝ + (⟪c, z⟫_ℝ - ⟪c, u⟫_ℝ) := by
    rw [show -(Aᵀ.toEuclideanLin z) - -(Aᵀ.toEuclideanLin u) = -(Aᵀ.toEuclideanLin (z - u)) by
      rw [map_sub]; abel, inner_neg_left, hAT]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm c z, real_inner_comm c u]; ring
  have h1 := add_le_add hle (le_rfl : ((⟪c, z⟫_ℝ : ℝ) : EReal) ≤ ((⟪c, z⟫_ℝ : ℝ) : EReal))
  have heq1 : TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (-(Aᵀ.toEuclideanLin u)) +
      ((⟪-(Aᵀ.toEuclideanLin z) - -(Aᵀ.toEuclideanLin u), x⟫_ℝ : ℝ) : EReal) +
      ((⟪c, z⟫_ℝ : ℝ) : EReal) =
      TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (-(Aᵀ.toEuclideanLin u)) +
      ((⟪c, u⟫_ℝ : ℝ) : EReal) + ((⟪z - u, c - A.toEuclideanLin x⟫_ℝ : ℝ) : EReal) := by
    rw [add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add, hinn]
    congr 2; ring
  rwa [heq1] at h1

private lemma subdifferential_admmDualG_of_transpose_mem {m n₂ : ℕ} {g : Euc n₂ → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (B : Matrix (Fin m) (Fin n₂) ℝ)
    {y : Euc n₂} {w : Euc m}
    (hw : -(Bᵀ.toEuclideanLin w) ∈ TauCeti.subdifferential (innerₗ (Euc n₂)) g y) :
    -(B.toEuclideanLin y) ∈ TauCeti.subdifferential (innerₗ (Euc m)) (admmDualG g B) w := by
  have h := subdifferential_admmDualF_of_transpose_mem hg B 0 hw
  simpa [admmDualF, admmDualG] using h

/-- Exact step equivalence for unscaled dual ADMM: under the inductive
optimality relation $-B^\top w \in \partial g(y)$ and the $x$-update optimality `hx_min`, the dual
update $w_{\mathrm{next}} = w + \rho (A x_{\mathrm{next}} + B y_{\mathrm{next}} - c)$ is
equivalent to $v_{\mathrm{next}} = F_{DR}^{\hat{g}, \hat{f}, \rho, 1/2}(v)$ for
$v = w - \rho B y$ and $v_{\mathrm{next}} = w_{\mathrm{next}} - \rho B y_{\mathrm{next}}$. -/
theorem unscaledAdmmStep_iff_drOp_dual {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hhatF : VariationalAnalysis.InGamma0 (admmDualF f A c))
    (hhatG : VariationalAnalysis.InGamma0 (admmDualG g B)) {ρ : ℝ} (hρ : 0 < ρ)
    {w wNext : Euc m} {xNext : Euc n₁} {y yNext : Euc n₂}
    (hy_sub : -(Bᵀ.toEuclideanLin w) ∈ TauCeti.subdifferential (innerₗ (Euc n₂)) g y)
    (hx_min : IsMinOn (fun x : Euc n₁ ↦ f x + ((⟪w, A.toEuclideanLin x + B.toEuclideanLin y - c⟫_ℝ +
      (ρ / 2) * ‖A.toEuclideanLin x + B.toEuclideanLin y - c‖ ^ 2 : ℝ) : EReal)) Set.univ xNext) :
    wNext = w + ρ • (A.toEuclideanLin xNext + B.toEuclideanLin yNext - c) ↔
      wNext - ρ • B.toEuclideanLin yNext =
        drOp (admmDualG g B) (admmDualF f A c) ρ (1 / 2) (w - ρ • B.toEuclideanLin y) := by
  set v : Euc m := w - ρ • B.toEuclideanLin y
  have hw_prox : w = proxOp (admmDualG g B) ρ v := by
    rw [proxOp_eq_iff_mem_subdifferential hhatG hρ]
    have hv_eq : ρ⁻¹ • (v - w) = -(B.toEuclideanLin y) := by
      simp only [v, sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    rw [hv_eq]
    exact subdifferential_admmDualG_of_transpose_mem hg B hy_sub
  set u : Euc m := w + ρ • (A.toEuclideanLin xNext + B.toEuclideanLin y - c)
  have hx_sub := neg_transpose_mem_subdifferential_of_isMinOn_augLag hf A w
    (B.toEuclideanLin y - c) hρ (by simpa [add_sub_assoc] using hx_min)
  have hu_sub : c - A.toEuclideanLin xNext ∈
      TauCeti.subdifferential (innerₗ (Euc m)) (admmDualF f A c) u :=
    subdifferential_admmDualF_of_transpose_mem hf A c (by simpa [u, add_sub_assoc] using hx_sub)
  have hu_prox : u = proxOp (admmDualF f A c) ρ ((2 : ℝ) • w - v) := by
    rw [proxOp_eq_iff_mem_subdifferential hhatF hρ]
    have heq : ρ⁻¹ • (((2 : ℝ) • w - v) - u) = c - A.toEuclideanLin xNext := by
      have hsub : ((2 : ℝ) • w - v) - u = -(ρ • (A.toEuclideanLin xNext - c)) := by
        dsimp only [v, u]; module
      rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]; abel
    rwa [heq]
  have hdr : drOp (admmDualG g B) (admmDualF f A c) ρ (1 / 2) v =
      w + ρ • (A.toEuclideanLin xNext - c) := by
    rw [drOp_eq_prox_form, ← hw_prox, ← hu_prox]
    dsimp only [v, u]
    simp only [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, one_smul, smul_add, smul_sub]
    abel
  rw [hdr]
  constructor <;> intro h
  · rw [h]; module
  · rw [eq_add_of_sub_eq h]; module

/-- Forward ADMM step invariance: augmented-Lagrangian `x` and `y` updates together with the
dual update propagate $-B^\top w_{\mathrm{next}} \in \partial g(y_{\mathrm{next}})$ and advance
$v = w - \rho B y$ by one dual Douglas--Rachford step. -/
theorem unscaledAdmmStep_eq_drOp_dual {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hhatF : VariationalAnalysis.InGamma0 (admmDualF f A c))
    (hhatG : VariationalAnalysis.InGamma0 (admmDualG g B)) {ρ : ℝ} (hρ : 0 < ρ)
    {w wNext : Euc m} {xNext : Euc n₁} {y yNext : Euc n₂}
    (hy_sub : -(Bᵀ.toEuclideanLin w) ∈ TauCeti.subdifferential (innerₗ (Euc n₂)) g y)
    (hx_min : IsMinOn (fun x : Euc n₁ ↦ f x + ((⟪w, A.toEuclideanLin x + B.toEuclideanLin y - c⟫_ℝ +
      (ρ / 2) * ‖A.toEuclideanLin x + B.toEuclideanLin y - c‖ ^ 2 : ℝ) : EReal)) Set.univ xNext)
    (hy_min : IsMinOn (fun y' : Euc n₂ ↦ g y' + ((⟪w, A.toEuclideanLin xNext +
      B.toEuclideanLin y' - c⟫_ℝ + (ρ / 2) * ‖A.toEuclideanLin xNext +
      B.toEuclideanLin y' - c‖ ^ 2 : ℝ) : EReal)) Set.univ yNext)
    (hw_upd : wNext = w + ρ • (A.toEuclideanLin xNext + B.toEuclideanLin yNext - c)) :
    -(Bᵀ.toEuclideanLin wNext) ∈ TauCeti.subdifferential (innerₗ (Euc n₂)) g yNext ∧
      wNext - ρ • B.toEuclideanLin yNext =
        drOp (admmDualG g B) (admmDualF f A c) ρ (1 / 2) (w - ρ • B.toEuclideanLin y) := by
  refine ⟨?_, (unscaledAdmmStep_iff_drOp_dual hf hg hhatF hhatG hρ hy_sub hx_min).mp hw_upd⟩
  have h1 := neg_transpose_mem_subdifferential_of_isMinOn_augLag hg B w
    (A.toEuclideanLin xNext - c) hρ (xStar := yNext) (by convert hy_min using 4; abel)
  rwa [show B.toEuclideanLin yNext + (A.toEuclideanLin xNext - c) =
    A.toEuclideanLin xNext + B.toEuclideanLin yNext - c by abel, ← hw_upd] at h1

/-! ### 2. Primal ADMM Infimal Projections (`\label{prop:linconv}`, Prop. 11.32(b)) -/

private lemma admmPrimalTildeF_ne_bot {m n₁ : ℕ} {f : Euc n₁ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {c : Euc m} (hne_dual : ∃ y : Euc m, admmDualF f A c y ≠ ⊤)
    (w : Euc m) : admmPrimalTildeF f A c w ≠ ⊥ := by
  obtain ⟨y₀, hy₀⟩ := hne_dual
  intro hbot
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc m)) (admmPrimalTildeF f A c) w y₀
  rw [← admmDualF_eq_fenchelConjugate_admmPrimalTildeF, hbot, innerₗ_apply_apply,
    EReal.sub_bot (EReal.coe_ne_bot _)] at hsub
  exact hy₀ (top_le_iff.mp hsub)

private lemma coe_sub_le_toReal_of_admmDualF {m n₁ : ℕ} {f : Euc n₁ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) {A : Matrix (Fin m) (Fin n₁) ℝ} {c : Euc m}
    {y₀ : Euc m} (hy₀ : admmDualF f A c y₀ ≠ ⊤) {x : Euc n₁} (hx : f x ≠ ⊤) :
    ⟪c - A.toEuclideanLin x, y₀⟫_ℝ - (admmDualF f A c y₀).toReal ≤ (f x).toReal := by
  have hy₀_bot : admmDualF f A c y₀ ≠ ⊥ := by
    rw [admmDualF_apply]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf_g0.fenchelConjugate.ne_bot _, EReal.coe_ne_bot _⟩
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc m))
    (admmPrimalTildeF f A c) (c - A.toEuclideanLin x) y₀
  rw [← admmDualF_eq_fenchelConjugate_admmPrimalTildeF] at hsub
  have hle_tilde : admmPrimalTildeF f A c (c - A.toEuclideanLin x) ≤ f x := by
    rw [admmPrimalTildeF_def]; exact iInf_le_of_le x (iInf_le _ rfl)
  have h1 : (⟪c - A.toEuclideanLin x, y₀⟫_ℝ : EReal) - f x ≤ admmDualF f A c y₀ :=
    (EReal.sub_le_sub le_rfl hle_tilde).trans (by
      simpa [innerₗ_apply_apply, inner_sub_left] using hsub)
  rw [← EReal.coe_toReal hx (hf_g0.ne_bot x), ← EReal.coe_toReal hy₀ hy₀_bot, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h1
  linarith

private lemma convexOn_quad_linear_prod {n : ℕ} :
    ConvexOn ℝ Set.univ (fun p : Euc n × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  have htri : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hnn : (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖p.1‖ - ‖q.1‖), mul_nonneg ha hb,
      show a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 =
        a * b * (‖p.1‖ - ‖q.1‖) ^ 2 by
        linear_combination (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2) * hab.symm]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, hnn]

open scoped MatrixOrder in
/-- If $f \in \Gamma_0(\mathbb{R}^{n_1})$ is PLQ and $\hat{f}$ is somewhere finite, then the
primal infimal projection $\tilde{f}(w) = \inf_{c - Ax = w} f(x)$ belongs to
$\Gamma_0(\mathbb{R}^m)$ (Rockafellar--Wets, Proposition 11.32(b)). -/
theorem inGamma0_admmPrimalTildeF_of_isPLQ {m n₁ : ℕ} {f : Euc n₁ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) (hne_dual : ∃ y : Euc m, admmDualF f A c y ≠ ⊤) :
    VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c) := by
  classical
  have hne_bot : ∀ w : Euc m, admmPrimalTildeF f A c w ≠ ⊥ := admmPrimalTildeF_ne_bot hne_dual
  have hex_ne_top : ∃ w₀ : Euc m, admmPrimalTildeF f A c w₀ ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hf_g0.exists_ne_top
    refine ⟨c - A.toEuclideanLin x₀, ne_top_of_le_ne_top hx₀ ?_⟩
    rw [admmPrimalTildeF_def]; exact iInf_le_of_le x₀ (iInf_le _ rfl)
  have hconv : Convex ℝ {p : Euc m × ℝ | admmPrimalTildeF f A c p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨w₁, t₁⟩ h₁ ⟨w₂, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hε : ∀ ε : ℝ, 0 < ε →
        admmPrimalTildeF f A c (a • w₁ + b • w₂) ≤ ((a * t₁ + b * t₂ + ε : ℝ) : EReal) := by
      intro ε hε_pos
      have hlt₁ : admmPrimalTildeF f A c w₁ < ((t₁ + ε : ℝ) : EReal) :=
        h₁.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right t₁ hε_pos))
      have hlt₂ : admmPrimalTildeF f A c w₂ < ((t₂ + ε : ℝ) : EReal) :=
        h₂.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right t₂ hε_pos))
      rw [admmPrimalTildeF_def, iInf_lt_iff] at hlt₁ hlt₂
      obtain ⟨x₁, hx₁⟩ := hlt₁; rw [iInf_lt_iff] at hx₁
      obtain ⟨x₂, hx₂⟩ := hlt₂; rw [iInf_lt_iff] at hx₂
      have hcomb : c - A.toEuclideanLin (a • x₁ + b • x₂) = a • w₁ + b • w₂ := by
        rw [map_add, map_smul, map_smul, ← hx₁.1, ← hx₂.1]
        conv_lhs => rw [show c = a • c + b • c by rw [← add_smul, hab, one_smul]]
        module
      have hf_comb := hf_g0.convex_epigraph (x := (x₁, t₁ + ε)) (y := (x₂, t₂ + ε))
        hx₁.2.le hx₂.2.le ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hf_comb
      have hle_t : admmPrimalTildeF f A c (a • w₁ + b • w₂) ≤ f (a • x₁ + b • x₂) := by
        rw [admmPrimalTildeF_def]; exact iInf_le_of_le (a • x₁ + b • x₂) (iInf_le _ hcomb)
      refine hle_t.trans (hf_comb.trans_eq ?_)
      congr 1; calc a * (t₁ + ε) + b * (t₂ + ε) = a * t₁ + b * t₂ + (a + b) * ε := by ring
        _ = a * t₁ + b * t₂ + ε := by rw [hab, one_mul]
    have htop : admmPrimalTildeF f A c (a • w₁ + b • w₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hε 1 zero_lt_one)
    rw [← EReal.coe_toReal htop (hne_bot _), EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
    have h1 := hε ε hε_pos
    rwa [← EReal.coe_toReal htop (hne_bot _), EReal.coe_le_coe_iff] at h1
  have hlsc : LowerSemicontinuous (admmPrimalTildeF f A c) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro α
    rcases eq_or_ne α ⊤ with rfl | htop
    · convert isClosed_univ using 1; ext w; simp
    rcases eq_or_ne α ⊥ with rfl | hbot_α
    · convert isClosed_empty using 1; ext w; simp [hne_bot w]
    set r : ℝ := α.toReal
    have hα : α = (r : EReal) := (EReal.coe_toReal htop hbot_α).symm
    rw [hα]
    refine IsSeqClosed.isClosed ?_
    intro w wBar hw hw_lim
    have hlt (k : ℕ) : admmPrimalTildeF f A c (w k) < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
      (hw k).trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r (by positivity)))
    have hex_x (k : ℕ) : ∃ x : Euc n₁, c - A.toEuclideanLin x = w k ∧
        f x < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      have hk := hlt k
      rw [admmPrimalTildeF_def, iInf_lt_iff] at hk
      obtain ⟨x, hx⟩ := hk; rw [iInf_lt_iff] at hx; exact ⟨x, hx.1, hx.2⟩
    choose x hx_eq hx_lt using hex_x
    obtain ⟨K, P, Q, c_f, b_f, hP, hdom, heval⟩ :=
      exists_isPLQFunction_posSemidef_rep hf_plq hf_g0.convex_epigraph
    have hx_mem (k : ℕ) : ∃ i : Fin K, x k ∈ P i := by
      have hdom_k : x k ∈ {z : Euc n₁ | f z ≠ ⊤} := (hx_lt k).trans_le le_top |>.ne
      rwa [hdom, Set.mem_iUnion] at hdom_k
    choose idx hidx using hx_mem
    obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
    have hi_set : (idx ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi_inf
    have hrec : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ idx k = i := fun n ↦ by
      obtain ⟨k, hk_mem, hk_ge⟩ := hi_set.exists_gt n
      exact ⟨k, hk_ge.le, hk_mem⟩
    let ψ : ℕ → ℕ := Nat.rec (hrec 0).choose fun _ prev ↦ (hrec (prev + 1)).choose
    have hψ_step (j : ℕ) : ψ j < ψ (j + 1) := (hrec (ψ j + 1)).choose_spec.1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_step
    have hψ_mem (j : ℕ) : idx (ψ j) = i := by
      cases j with
      | zero => exact (hrec 0).choose_spec.2
      | succ j => exact (hrec (ψ j + 1)).choose_spec.2
    obtain ⟨R, hR⟩ :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr (hP i).2.2)
    let Rclm : Euc n₁ →L[ℝ] Euc n₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) R
    have hR_norm (z : Euc n₁) : ‖Rclm z‖ ^ 2 = ⟪z, (Q i).toEuclideanLin z⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply, hR,
        Matrix.star_eq_conjTranspose]
      simpa [Matrix.one_mul] using Matrix.inner_toEuclideanLin_toEuclideanLin R 1 z
    let Aclm : Euc n₁ →L[ℝ] Euc m := A.toEuclideanLin.toContinuousLinearMap
    let T : Euc n₁ →ᴬ[ℝ] (Euc m × (Euc n₁ × ℝ)) :=
      { toFun := fun z ↦ (c - A.toEuclideanLin z, (Rclm z, ⟪c_f i, z⟫_ℝ + b_f i)),
        linear := (-A.toEuclideanLin).prod (Rclm.toLinearMap.prod (innerSL ℝ (c_f i)).toLinearMap),
        map_vadd' := fun z v ↦ by
          ext <;> simp [vadd_eq_add, map_add, inner_add_right] <;> ring,
        cont := (continuous_const.sub Aclm.continuous).prodMk
          (Rclm.continuous.prodMk ((continuous_const.inner continuous_id).add continuous_const)) }
    let Kset : Set (Euc m × (Euc n₁ × ℝ)) := T '' P i
    have hK_poly := isConvexPolyhedron_image_affineMap_of_finiteDimensional T (hP i).2.1
    let φ : Euc n₁ × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖q.1‖ ^ 2 + q.2
    have hφ_cont : Continuous φ :=
      (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)).add continuous_snd
    let K₁ : Set (Euc m × (Euc n₁ × ℝ)) := Kset ∩ {p | φ p.2 ≤ r + 1}
    have hK₁_closed : IsClosed K₁ :=
      hK_poly.isClosed.inter (isClosed_le (hφ_cont.comp continuous_snd) continuous_const)
    have hK₁_conv : Convex ℝ K₁ :=
      hK_poly.convex.inter (by simpa [φ] using (convexOn_quad_linear_prod.comp_linearMap
        (LinearMap.snd ℝ (Euc m) (Euc n₁ × ℝ))).convex_le (r + 1))
    let q (j : ℕ) : Euc n₁ × ℝ := (Rclm (x (ψ j)), ⟪c_f i, x (ψ j)⟫_ℝ + b_f i)
    let p (j : ℕ) : Euc m × (Euc n₁ × ℝ) := (w (ψ j), q j)
    have hp_T (j : ℕ) : p j = T (x (ψ j)) := by
      simp [p, q, T, hx_eq (ψ j)]
    have hp_K (j : ℕ) : p j ∈ Kset := ⟨x (ψ j), hψ_mem j ▸ hidx (ψ j), (hp_T j).symm⟩
    have hf_toReal (j : ℕ) : (f (x (ψ j))).toReal = φ (q j) := by
      rw [heval i (x (ψ j)) (hψ_mem j ▸ hidx (ψ j)), EReal.toReal_coe]
      simp only [φ, q, hR_norm]; ring
    have hφ_le (j : ℕ) : φ (q j) ≤ r + 1 / ((Nat.cast (ψ j) : ℝ) + 1) := by
      have hlt_j := hx_lt (ψ j)
      have hne_top_j : f (x (ψ j)) ≠ ⊤ := hlt_j.ne_top
      rw [← EReal.coe_toReal hne_top_j (hf_g0.ne_bot _), EReal.coe_lt_coe_iff,
        hf_toReal j] at hlt_j
      exact hlt_j.le
    have hp_K₁ (j : ℕ) : p j ∈ K₁ := by
      refine ⟨hp_K j, (hφ_le j).trans ?_⟩
      have hdiv : 1 / ((Nat.cast (ψ j) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    obtain ⟨y₀, hy₀⟩ := hne_dual
    have hy₀_bot : admmDualF f A c y₀ ≠ ⊥ := by
      rw [admmDualF_apply]
      exact EReal.add_ne_bot_iff.mpr ⟨hf_g0.fenchelConjugate.ne_bot _, EReal.coe_ne_bot _⟩
    set M₀ : ℝ := (admmDualF f A c y₀).toReal
    have hlow_K {w' : Euc m} {q' : Euc n₁ × ℝ} (hq' : (w', q') ∈ Kset) :
        ⟪w', y₀⟫_ℝ - M₀ ≤ φ q' := by
      obtain ⟨z, hzP, hzT⟩ := hq'
      have hz_eq : c - A.toEuclideanLin z = w' := congrArg Prod.fst hzT
      have hz_q : (Rclm z, ⟪c_f i, z⟫_ℝ + b_f i) = q' := congrArg Prod.snd hzT
      have hz_top : f z ≠ ⊤ := show z ∈ {u : Euc n₁ | f u ≠ ⊤} from
        hdom ▸ Set.mem_iUnion.mpr ⟨i, hzP⟩
      have hlow := coe_sub_le_toReal_of_admmDualF hf_g0 hy₀ hz_top
      rw [heval i z hzP, EReal.toReal_coe, ← hR_norm z, hz_eq] at hlow
      dsimp only [M₀, φ]; rw [← hz_q]; linarith
    have hq_bdd : Bornology.IsBounded (Set.range q) := by
      by_contra hunbdd
      have hex_j : ∀ k : ℕ, ∃ j : ℕ, (k + 1 : ℝ) ≤ ‖q j‖ := fun k ↦ by
        by_contra hnot; push Not at hnot
        exact hunbdd (isBounded_iff_forall_norm_le.mpr
          ⟨k + 1, by rintro _ ⟨j, rfl⟩; exact (hnot j).le⟩)
      choose idx_q hq_norm using hex_j
      have hp_norm (k : ℕ) : (k + 1 : ℝ) ≤ ‖p (idx_q k)‖ :=
        (hq_norm k).trans (norm_snd_le (p (idx_q k)))
      let v : ℕ → Euc m × (Euc n₁ × ℝ) := fun k ↦ (‖p (idx_q k)‖)⁻¹ • p (idx_q k)
      have hv_mem (k : ℕ) : v k ∈ Metric.sphere (0 : Euc m × (Euc n₁ × ℝ)) 1 := by
        have hpos : 0 < ‖p (idx_q k)‖ := lt_of_lt_of_le (by positivity) (hp_norm k)
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hpos.ne']
      obtain ⟨d, hd_mem, σ, hσ_mono, hσ_lim⟩ :=
        (isCompact_sphere (0 : Euc m × (Euc n₁ × ℝ)) 1).tendsto_subseq hv_mem
      have hnorm_atTop : Tendsto (fun k ↦ ‖p (idx_q (σ k))‖) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ by
          have hσk : (k : ℝ) ≤ σ k := by exact_mod_cast hσ_mono.id_le k
          linarith [hp_norm (σ k)]) tendsto_natCast_atTop_atTop
      have hp_asymp : Tendsto (fun k ↦ p (idx_q (σ k))) atTop
          (AffineSpace.asymptoticNhds ℝ (Euc m × (Euc n₁ × ℝ)) d) := by
        rw [show (fun k ↦ p (idx_q (σ k))) = fun k ↦ ‖p (idx_q (σ k))‖ • v (σ k) from
          funext fun k ↦ by
            have hpos : 0 < ‖p (idx_q (σ k))‖ := lt_of_lt_of_le (by positivity) (hp_norm (σ k))
            simp [v, smul_smul, mul_inv_cancel₀ hpos.ne']]
        exact hnorm_atTop.atTop_smul_nhds_tendsto_asymptoticNhds hσ_lim
      have hd_rec : d ∈ Set.recessionCone ℝ K₁ := by
        rw [← SetLike.mem_coe,
          Convex.recessionCone_eq_asymptoticCone hK₁_conv hK₁_closed ⟨p 0, hp_K₁ 0⟩]
        exact hp_asymp.frequently
          (Eventually.frequently (Eventually.of_forall fun k ↦ hp_K₁ (idx_q (σ k))))
      have hw_bdd : ∃ Bw : ℝ, 0 < Bw ∧ ∀ j : ℕ, ‖w j‖ ≤ Bw := by
        obtain ⟨Bw, hBw⟩ := (hw_lim.cauchySeq.isBounded_range).subset_closedBall 0
        refine ⟨max Bw 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j ↦ ?_⟩
        have hj := hBw (Set.mem_range_self j)
        rw [Metric.mem_closedBall, dist_zero_right] at hj
        exact hj.trans (le_max_left _ _)
      obtain ⟨Bw, hBw_pos, hw_norm⟩ := hw_bdd
      have hd1 : d.1 = 0 := by
        have hv1_lim : Tendsto (fun k ↦ (v (σ k)).1) atTop (𝓝 d.1) :=
          continuous_fst.continuousAt.tendsto.comp hσ_lim
        have hv1_zero : Tendsto (fun k ↦ (v (σ k)).1) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (squeeze_zero (g := fun k : ℕ ↦ Bw / ((k : ℝ) + 1))
              (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
          · change ‖(v (σ k)).1‖ ≤ Bw / ((k : ℝ) + 1)
            have hpos : 0 < ‖p (idx_q (σ k))‖ := lt_of_lt_of_le (by positivity) (hp_norm (σ k))
            have hk_le : (k : ℝ) + 1 ≤ ‖p (idx_q (σ k))‖ := by
              have hσk : (k : ℝ) ≤ σ k := by exact_mod_cast hσ_mono.id_le k
              linarith [hp_norm (σ k)]
            simp only [v, Prod.smul_fst, norm_smul, norm_inv, norm_norm]
            rw [inv_mul_eq_div]
            exact div_le_div₀ hBw_pos.le (hw_norm _) (by positivity) hk_le
          · simpa using (tendsto_const_nhds (x := Bw)).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact tendsto_nhds_unique hv1_lim hv1_zero
      have hn : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd_mem
      have hd2_norm : ‖d.2‖ = 1 := by simpa [Prod.norm_def, hd1] using hn
      have hray (τ : ℝ) (hτ : 0 ≤ τ) :
          ⟪w (ψ 0), y₀⟫_ℝ - M₀ ≤ φ (q 0 + τ • d.2) ∧ φ (q 0 + τ • d.2) ≤ r + 1 := by
        have hm := Set.mem_recessionCone.mp hd_rec (p 0) (hp_K₁ 0) τ hτ
        have hlow := hlow_K hm.1
        rw [Prod.smul_fst, hd1, smul_zero, add_zero] at hlow
        exact ⟨hlow, hm.2⟩
      set M_low : ℝ := ⟪w (ψ 0), y₀⟫_ℝ - M₀
      have hd21 : d.2.1 = 0 := by
        by_contra hd21_ne
        have hsq : 0 < ‖d.2.1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd21_ne)
        have hle1 : ‖d.2.1‖ ≤ 1 := (norm_fst_le d.2).trans_eq hd2_norm
        let τ : ℝ := (2 / ‖d.2.1‖ ^ 2) * (|⟪(q 0).1, d.2.1⟫_ℝ + d.2.2| + |r + 1 - φ (q 0)| + 1)
        have hτ_nn : 0 ≤ τ := by positivity
        have hle := (hray τ hτ_nn).2
        have hexp : φ (q 0 + τ • d.2) =
            (1 / 2 : ℝ) * ‖d.2.1‖ ^ 2 * τ ^ 2 + (⟪(q 0).1, d.2.1⟫_ℝ + d.2.2) * τ + φ (q 0) := by
          simp only [φ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
          rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ_nn, real_inner_smul_right,
            smul_eq_mul]; ring
        have hquad : (1 / 2 : ℝ) * ‖d.2.1‖ ^ 2 * τ =
            |⟪(q 0).1, d.2.1⟫_ℝ + d.2.2| + |r + 1 - φ (q 0)| + 1 := by
          dsimp [τ]; field_simp [hsq.ne']
        have h2 : 1 + |r + 1 - φ (q 0)| ≤
            (1 / 2 : ℝ) * ‖d.2.1‖ ^ 2 * τ + (⟪(q 0).1, d.2.1⟫_ℝ + d.2.2) := by
          linarith [neg_abs_le (⟪(q 0).1, d.2.1⟫_ℝ + d.2.2)]
        have hinv : 1 ≤ 2 / ‖d.2.1‖ ^ 2 := by
          rw [le_div_iff₀ hsq]; nlinarith [hle1, norm_nonneg d.2.1]
        have h3 : 1 ≤ τ := one_le_mul_of_one_le_of_one_le hinv
          (by linarith [abs_nonneg (⟪(q 0).1, d.2.1⟫_ℝ + d.2.2), abs_nonneg (r + 1 - φ (q 0))])
        have hprod := mul_le_mul h2 h3 (by positivity) (by linarith [abs_nonneg (r + 1 - φ (q 0))])
        rw [mul_one] at hprod; rw [hexp] at hle; linarith [le_abs_self (r + 1 - φ (q 0))]
      have hd22_abs : |d.2.2| = 1 := by simpa [Prod.norm_def, hd21] using hd2_norm
      let τ : ℝ := |r + 1 - φ (q 0)| + |φ (q 0) - M_low| + 1
      have hray_τ := hray τ (by positivity)
      have hval : φ (q 0 + τ • d.2) = φ (q 0) + τ * d.2.2 := by
        simp only [φ, hd21, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
          add_zero, smul_eq_mul]; ring
      rw [hval] at hray_τ
      rcases abs_eq zero_le_one |>.mp hd22_abs with hd22 | hd22 <;>
        [rw [hd22, mul_one] at hray_τ; rw [hd22, mul_neg_one] at hray_τ] <;>
        linarith [le_abs_self (r + 1 - φ (q 0)), abs_nonneg (φ (q 0) - M_low),
          le_abs_self (φ (q 0) - M_low), abs_nonneg (r + 1 - φ (q 0))]
    obtain ⟨Bq, hBq⟩ := hq_bdd.subset_closedBall (0 : Euc n₁ × ℝ)
    obtain ⟨qBar, _, φsub, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : Euc n₁ × ℝ) Bq).tendsto_subseq
        (fun j ↦ hBq (Set.mem_range_self j))
    have hp_lim : Tendsto (fun j ↦ p (φsub j)) atTop (𝓝 (wBar, qBar)) :=
      (hw_lim.comp (hψ_mono.comp hφ_mono).tendsto_atTop).prodMk_nhds hφ_lim
    have hpBar_K : (wBar, qBar) ∈ Kset :=
      hK_poly.isClosed.mem_of_tendsto hp_lim (Eventually.of_forall fun j ↦ hp_K (φsub j))
    obtain ⟨xBar, hxBarP, hxBarT⟩ := hpBar_K
    have hxBar_eq : c - A.toEuclideanLin xBar = wBar := congrArg Prod.fst hxBarT
    have hxBar_q : (Rclm xBar, ⟪c_f i, xBar⟫_ℝ + b_f i) = qBar := congrArg Prod.snd hxBarT
    have hf_lim : Tendsto (fun j ↦ φ (q (φsub j))) atTop (𝓝 (φ qBar)) :=
      hφ_cont.continuousAt.tendsto.comp hφ_lim
    have hrhs_lim :
        Tendsto (fun j : ℕ ↦ r + 1 / ((Nat.cast (ψ (φsub j)) : ℝ) + 1)) atTop (𝓝 r) := by
      have hinv : Tendsto (fun j : ℕ ↦ 1 / ((Nat.cast (ψ (φsub j)) : ℝ) + 1)) atTop (𝓝 0) := by
        refine (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ?_
        exact (tendsto_natCast_atTop_atTop.comp
          (hψ_mono.comp hφ_mono).tendsto_atTop).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.add hinv
    have hφBar_le : φ qBar ≤ r :=
      le_of_tendsto_of_tendsto' hf_lim hrhs_lim (fun j ↦ hφ_le (φsub j))
    have hfxBar_le : f xBar ≤ (r : EReal) := by
      rw [heval i xBar hxBarP, EReal.coe_le_coe_iff, ← hR_norm xBar]
      dsimp only [φ] at hφBar_le; rw [← hxBar_q] at hφBar_le; linarith
    have htilde_le : admmPrimalTildeF f A c wBar ≤ f xBar := by
      rw [admmPrimalTildeF_def]; exact iInf_le_of_le xBar (iInf_le _ hxBar_eq)
    exact htilde_le.trans hfxBar_le
  exact ⟨⟨hne_bot, hex_ne_top⟩, hlsc, hconv⟩

/-- If $f \in \Gamma_0(\mathbb{R}^{n_1})$ is PLQ and $\hat{f}$ is somewhere finite, then the
primal infimal projection $\tilde{f}$ is PLQ (Rockafellar--Wets, Proposition 11.32(b)). -/
theorem isPLQFunction_admmPrimalTildeF_of_isPLQ {m n₁ : ℕ} {f : Euc n₁ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) (hne_dual : ∃ y : Euc m, admmDualF f A c y ≠ ⊤) :
    IsPLQFunction (admmPrimalTildeF f A c) := by
  have htildeF := inGamma0_admmPrimalTildeF_of_isPLQ hf_g0 hf_plq A c hne_dual
  have hhatF_g0 := inGamma0_admmDualF_of_inGamma0_admmPrimalTildeF htildeF
  have hhatF_plq := hf_plq.admmDualF hf_g0 A c
  rw [← htildeF.biconjugate_eq, ← admmDualF_eq_fenchelConjugate_admmPrimalTildeF]
  exact isPLQFunction_fenchelConjugate hhatF_g0 hhatF_plq

/-- If $g \in \Gamma_0(\mathbb{R}^{n_2})$ is PLQ and $\hat{g}$ is somewhere finite, then
$\tilde{g}(w) = \inf_{By = w} g(y)$ belongs to $\Gamma_0(\mathbb{R}^m)$. -/
theorem inGamma0_admmPrimalTildeG_of_isPLQ {m n₂ : ℕ} {g : Euc n₂ → EReal}
    (hg_g0 : VariationalAnalysis.InGamma0 g) (hg_plq : IsPLQFunction g)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (hne_dual : ∃ y : Euc m, admmDualG g B y ≠ ⊤) :
    VariationalAnalysis.InGamma0 (admmPrimalTildeG g B) := by
  have htilde_eq : admmPrimalTildeG g B = admmPrimalTildeF g (-B) 0 := by
    ext w; simp [admmPrimalTildeG_def, admmPrimalTildeF_def]
  have hne' : ∃ y : Euc m, admmDualF g (-B) 0 y ≠ ⊤ := by
    obtain ⟨y, hy⟩ := hne_dual
    exact ⟨-y, by simpa [admmDualF_apply, admmDualG_apply] using hy⟩
  rw [htilde_eq]
  exact inGamma0_admmPrimalTildeF_of_isPLQ hg_g0 hg_plq (-B) 0 hne'

/-- If $g \in \Gamma_0(\mathbb{R}^{n_2})$ is PLQ and $\hat{g}$ is somewhere finite, then
$\tilde{g}$ is PLQ. -/
theorem isPLQFunction_admmPrimalTildeG_of_isPLQ {m n₂ : ℕ} {g : Euc n₂ → EReal}
    (hg_g0 : VariationalAnalysis.InGamma0 g) (hg_plq : IsPLQFunction g)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (hne_dual : ∃ y : Euc m, admmDualG g B y ≠ ⊤) :
    IsPLQFunction (admmPrimalTildeG g B) := by
  have htilde_eq : admmPrimalTildeG g B = admmPrimalTildeF g (-B) 0 := by
    ext w; simp [admmPrimalTildeG_def, admmPrimalTildeF_def]
  have hne' : ∃ y : Euc m, admmDualF g (-B) 0 y ≠ ⊤ := by
    obtain ⟨y, hy⟩ := hne_dual
    exact ⟨-y, by simpa [admmDualF_apply, admmDualG_apply] using hy⟩
  rw [htilde_eq]
  exact isPLQFunction_admmPrimalTildeF_of_isPLQ hg_g0 hg_plq (-B) 0 hne'

/-- If $f \in \Gamma_0(\mathbb{R}^{n_1})$ is PLQ and $\tilde{f} \in \Gamma_0(\mathbb{R}^m)$, then
$\tilde{f}$ is PLQ. -/
theorem isPLQFunction_admmPrimalTildeF_of_inGamma0 {m n₁ : ℕ} {f : Euc n₁ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    {A : Matrix (Fin m) (Fin n₁) ℝ} {c : Euc m}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c)) :
    IsPLQFunction (admmPrimalTildeF f A c) :=
  isPLQFunction_admmPrimalTildeF_of_isPLQ hf_g0 hf_plq A c
    (inGamma0_admmDualF_of_inGamma0_admmPrimalTildeF htildeF).exists_ne_top

/-- If $g \in \Gamma_0(\mathbb{R}^{n_2})$ is PLQ and $\tilde{g} \in \Gamma_0(\mathbb{R}^m)$, then
$\tilde{g}$ is PLQ. -/
theorem isPLQFunction_admmPrimalTildeG_of_inGamma0 {m n₂ : ℕ} {g : Euc n₂ → EReal}
    (hg_g0 : VariationalAnalysis.InGamma0 g) (hg_plq : IsPLQFunction g)
    {B : Matrix (Fin m) (Fin n₂) ℝ}
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) :
    IsPLQFunction (admmPrimalTildeG g B) :=
  isPLQFunction_admmPrimalTildeG_of_isPLQ hg_g0 hg_plq B
    (inGamma0_admmDualG_of_inGamma0_admmPrimalTildeG htildeG).exists_ne_top

/-! ### 3. Piecewise Affineness of All Six PLQ Fixed-Point Operators -/

/-- The Douglas--Rachford operator `drOp f g γ α` of convex PLQ functions $f, g$ with $\gamma > 0$
is piecewise affine. -/
theorem isPiecewiseAffine_drOp_of_isPLQ {n : ℕ} {f g : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hg_g0 : VariationalAnalysis.InGamma0 g)
    (hf_plq : IsPLQFunction f) (hg_plq : IsPLQFunction g) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    IsPiecewiseAffine (drOp f g γ α) := by
  have hpr : IsPiecewiseAffine (prOp f g γ) :=
    (isPiecewiseAffine_reflectOp_of_isPLQ hf_g0 hf_plq hγ).comp
      (isPiecewiseAffine_reflectOp_of_isPLQ hg_g0 hg_plq hγ)
  rw [show drOp f g γ α = (1 - α) • id + α • prOp f g γ from funext fun x ↦ drOp_apply f g γ α x]
  exact ((isPiecewiseAffine_id n).smul (1 - α)).add (hpr.smul α)

/-- The ADMM fixed-point operator `admmOp f g A B c γ` for convex PLQ functions $f, g$ with
somewhere finite duals $\hat{f}, \hat{g}$ and $\gamma > 0$ is piecewise affine. -/
theorem isPiecewiseAffine_admmOp_of_isPLQ {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hg_g0 : VariationalAnalysis.InGamma0 g)
    (hf_plq : IsPLQFunction f) (hg_plq : IsPLQFunction g)
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m}
    (hfHat_ne : ∃ y : Euc m, admmDualF f A c y ≠ ⊤)
    (hgHat_ne : ∃ y : Euc m, admmDualG g B y ≠ ⊤) {γ : ℝ} (hγ : 0 < γ) :
    IsPiecewiseAffine (admmOp f g A B c γ) := by
  rw [admmOp_eq_drOp_dual]
  exact isPiecewiseAffine_drOp_of_isPLQ (inGamma0_admmDualF hf_g0 A c hfHat_ne)
    (inGamma0_admmDualG hg_g0 B hgHat_ne) (hf_plq.admmDualF hf_g0 A c) (hg_plq.admmDualG hg_g0 B)
    hγ (1 / 2)

/-- The ADMM fixed-point operator `admmOp f g A B c γ` is piecewise affine whenever $f, g$ are
convex PLQ, $\tilde{f}, \tilde{g} \in \Gamma_0$, and $\gamma > 0$. -/
theorem isPiecewiseAffine_admmOp_of_primal {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hg_g0 : VariationalAnalysis.InGamma0 g)
    (hf_plq : IsPLQFunction f) (hg_plq : IsPLQFunction g)
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) {γ : ℝ} (hγ : 0 < γ) :
    IsPiecewiseAffine (admmOp f g A B c γ) :=
  isPiecewiseAffine_admmOp_of_isPLQ hf_g0 hg_g0 hf_plq hg_plq
    (inGamma0_admmDualF_of_inGamma0_admmPrimalTildeF htildeF).exists_ne_top
    (inGamma0_admmDualG_of_inGamma0_admmPrimalTildeG htildeG).exists_ne_top hγ

/-- The gradient descent operator `gdOp fReal lam` of a differentiable convex PLQ function is
piecewise affine. -/
theorem isPiecewiseAffine_gdOp_of_isPLQ {n : ℕ} {fReal : Euc n → ℝ}
    (hf_diff : Differentiable ℝ fReal) (hf_conv : ConvexOn ℝ Set.univ fReal)
    (hf_plq : IsPLQFunction (fun x : Euc n ↦ (fReal x : EReal))) (lam : ℝ) :
    IsPiecewiseAffine (gdOp fReal lam) := by
  rw [show gdOp fReal lam = id - lam • gradient fReal from funext fun x ↦ gdOp_apply fReal lam x]
  exact (isPiecewiseAffine_id n).sub
    ((isPiecewiseAffine_gradient_of_isPLQ hf_diff hf_conv hf_plq).smul lam)

/-- The gradient projection operator `gpOp S ... fReal lam` onto a nonempty convex polyhedron for
a differentiable convex PLQ function is piecewise affine. -/
theorem isPiecewiseAffine_gpOp_of_isPLQ {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (hS_poly : TauCeti.IsConvexPolyhedron S)
    {fReal : Euc n → ℝ} (hf_diff : Differentiable ℝ fReal) (hf_conv : ConvexOn ℝ Set.univ fReal)
    (hf_plq : IsPLQFunction (fun x : Euc n ↦ (fReal x : EReal))) (lam : ℝ) :
    IsPiecewiseAffine (gpOp S hS_ne hS_cl hS_conv fReal lam) := by
  rw [show gpOp S hS_ne hS_cl hS_conv fReal lam =
      projPoly S hS_ne hS_cl hS_conv ∘ gdOp fReal lam from
    funext fun x ↦ by simp [gpOp_apply, gdOp_apply]]
  exact (isPiecewiseAffine_gdOp_of_isPLQ hf_diff hf_conv hf_plq lam).comp
    (isPiecewiseAffine_projPoly hS_ne hS_cl hS_conv hS_poly)

/-- The proximal gradient operator `pgOp fReal g lam γ` for a differentiable convex PLQ $f$,
convex PLQ $g$, and $\gamma > 0$ is piecewise affine. -/
theorem isPiecewiseAffine_pgOp_of_isPLQ {n : ℕ} {fReal : Euc n → ℝ} {g : Euc n → EReal}
    (hf_diff : Differentiable ℝ fReal) (hf_conv : ConvexOn ℝ Set.univ fReal)
    (hf_plq : IsPLQFunction (fun x : Euc n ↦ (fReal x : EReal)))
    (hg_g0 : VariationalAnalysis.InGamma0 g) (hg_plq : IsPLQFunction g)
    (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsPiecewiseAffine (pgOp fReal g lam γ) := by
  rw [show pgOp fReal g lam γ = proxOp g γ ∘ gdOp fReal lam from
    funext fun x ↦ by simp [pgOp_apply, gdOp_apply]]
  exact (isPiecewiseAffine_gdOp_of_isPLQ hf_diff hf_conv hf_plq lam).comp
    (isPiecewiseAffine_proxOp_of_isPLQ hg_g0 hg_plq hγ)

/-! ### 4. Generic Local Linear Convergence for PLQ Operators -/

/-- Any $\alpha$-averaged piecewise affine operator on $\mathbb{R}^n$ with nonempty fixed-point
set satisfies a local error bound and local linear convergence of every fixed-point iteration. -/
theorem hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine {n : ℕ} {α : ℝ}
    {F : Euc n → Euc n} (hF_avg : IsAveragedOp α F) (hF_pa : IsPiecewiseAffine F)
    (hfix : (fixSet F).Nonempty) :
    ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
      HasLocalErrorBound F R K ∧ HasLinearConvergenceOn F R ρ ∧
      ∀ {x : ℕ → Euc n}, (∀ k, x (k + 1) = F (x k)) →
        ∃ xBar ∈ fixSet F, Tendsto x atTop (𝓝 xBar) ∧
          ∀ k, Metric.infDist (x k) (fixSet F) ≤ R →
            Metric.infDist (x (k + 1)) (fixSet F) ≤ ρ * Metric.infDist (x k) (fixSet F) ∧
            ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  by_cases huniv : fixSet F = Set.univ
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 0, ⟨le_rfl, zero_lt_one⟩, 0,
      ⟨le_rfl, zero_lt_one⟩, ?_, ?_, ?_⟩
    · refine ⟨zero_lt_one, zero_lt_one, fun x _ ↦ ?_⟩
      have hx : x ∈ fixSet F := huniv ▸ Set.mem_univ x
      rw [Metric.infDist_zero_of_mem hx]
      exact mul_nonneg zero_le_one (norm_nonneg _)
    · refine ⟨zero_lt_one, le_rfl, zero_lt_one, fun x _ ↦ ?_⟩
      have hFx : F x ∈ fixSet F := huniv ▸ Set.mem_univ (F x)
      rw [Metric.infDist_zero_of_mem hFx, zero_mul]
    · intro x hx
      have hconst : ∀ k : ℕ, x k = x 0 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hFk : F (x k) = x k := mem_fixSet_iff.mp (huniv ▸ Set.mem_univ (x k))
          rw [hx k, hFk, ih]
      refine ⟨x 0, huniv ▸ Set.mem_univ _, ?_, fun k _ ↦ ?_⟩
      · rw [show x = fun _ ↦ x 0 from funext hconst]
        exact tendsto_const_nhds
      · rw [hconst (k + 1), hconst k, sub_self, norm_zero, mul_zero]
        have hx0 : x 0 ∈ fixSet F := huniv ▸ Set.mem_univ (x 0)
        rw [Metric.infDist_zero_of_mem hx0, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨k, P, Fp, hcomp, rfl⟩ := hF_pa
    obtain ⟨R, hR_pos, hR⟩ := hasLocalErrorBound_piecewiseAffineOp hcomp hfix
    set K : ℝ := max (maxActiveRelHoffmanConst P Fp) 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have heb : HasLocalErrorBound (piecewiseAffineOp P Fp) R K := hR R hR_pos le_rfl
    set ρ : ℝ := Real.sqrt (1 - (1 - α) / (α * K ^ 2))
    set rhoTilde : ℝ := Real.sqrt (1 - (1 + ρ) / 2 * (1 - ρ) ^ 2)
    obtain ⟨hρ0, hρ1, -, -⟩ := infDist_apply_le_of_hasLocalErrorBound hF_avg hfix huniv heb
    have hlc : HasLinearConvergenceOn (piecewiseAffineOp P Fp) R ρ :=
      hasLinearConvergenceOn_of_hasLocalErrorBound hF_avg hfix huniv heb
    have hv_pos : 0 < (1 + ρ) / 2 * (1 - ρ) ^ 2 := by
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; positivity
    have hrt0 : 0 ≤ rhoTilde := Real.sqrt_nonneg _
    have hrt1 : rhoTilde < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _ |> fun _ ↦ by
        have h1 : 1 + ρ ≤ 2 := by linarith
        have h2 : (1 - ρ) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ1.le) (by linarith)
        nlinarith) (by linarith)
    refine ⟨R, hR_pos, K, hK_pos, ρ, ⟨hρ0, hρ1⟩, rhoTilde, ⟨hrt0, hrt1⟩, heb, hlc, ?_⟩
    intro x hx
    obtain ⟨xBar, hxBar, hxtend, _, _, _, _, _, _, hstep⟩ :=
      linear_convergence_of_hasLocalErrorBound hF_avg hfix huniv heb hx
    exact ⟨xBar, hxBar, hxtend, hstep⟩

/-- Proximal-point local error bound and linear convergence for PLQ objectives: for $f \in
\Gamma_0$ PLQ, $\gamma > 0$, and
$\mathcal{F}_{F_P} \ne \emptyset$, `proxOp f γ` satisfies a local error bound and every
iteration converges linearly to a global minimizer of $f$. -/
theorem linconv_proxOp_of_isPLQ {n : ℕ} {f : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    {γ : ℝ} (hγ : 0 < γ) (hfix : (fixSet (proxOp f γ)).Nonempty) :
    ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
      HasLocalErrorBound (proxOp f γ) R K ∧ HasLinearConvergenceOn (proxOp f γ) R ρ ∧
      ∀ {x : ℕ → Euc n}, (∀ k, x (k + 1) = proxOp f γ (x k)) →
        ∃ xBar ∈ fixSet (proxOp f γ), IsMinOn f Set.univ xBar ∧ Tendsto x atTop (𝓝 xBar) ∧
          ∀ k, Metric.infDist (x k) (fixSet (proxOp f γ)) ≤ R →
            Metric.infDist (x (k + 1)) (fixSet (proxOp f γ)) ≤
              ρ * Metric.infDist (x k) (fixSet (proxOp f γ)) ∧
            ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  obtain ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, hconv⟩ :=
    hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine
      (isAveragedOp_half_proxOp hf_g0 hγ) (isPiecewiseAffine_proxOp_of_isPLQ hf_g0 hf_plq hγ) hfix
  refine ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, fun hx ↦ ?_⟩
  obtain ⟨xBar, hxBar, hxtend, hstep⟩ := hconv hx
  have hxBar_min : IsMinOn f Set.univ xBar := by
    have heq := fixSet_proxOp_eq_isMinOn hf_g0 hγ
    rwa [heq, Set.mem_ofPred_eq] at hxBar
  exact ⟨xBar, hxBar, hxBar_min, hxtend, hstep⟩

/-- Douglas--Rachford local error bound and linear convergence for PLQ objectives: for $f, g \in
\Gamma_0$ PLQ, $\gamma > 0$, $\alpha \in (0, 1)$, and
$\mathcal{F}_{F_{DR}} \ne \emptyset$, `drOp f g γ α` satisfies a local error bound and every
iteration converges linearly to $\bar{x}$ with $\mathrm{prox}_{\gamma f}(\bar{x}) \in
\arg\min(f + g)$. -/
theorem linconv_drOp_of_isPLQ {n : ℕ} {f g : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hg_g0 : VariationalAnalysis.InGamma0 g)
    (hf_plq : IsPLQFunction f) (hg_plq : IsPLQFunction g)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (fixSet (drOp f g γ α)).Nonempty) :
    ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
      HasLocalErrorBound (drOp f g γ α) R K ∧ HasLinearConvergenceOn (drOp f g γ α) R ρ ∧
      ∀ {x : ℕ → Euc n}, (∀ k, x (k + 1) = drOp f g γ α (x k)) →
        ∃ xBar ∈ fixSet (drOp f g γ α),
          IsMinOn (fun z ↦ f z + g z) Set.univ (proxOp f γ xBar) ∧
          Tendsto x atTop (𝓝 xBar) ∧
          ∀ k, Metric.infDist (x k) (fixSet (drOp f g γ α)) ≤ R →
            Metric.infDist (x (k + 1)) (fixSet (drOp f g γ α)) ≤
              ρ * Metric.infDist (x k) (fixSet (drOp f g γ α)) ∧
            ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  obtain ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, hconv⟩ :=
    hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine
      (isAveragedOp_drOp hf_g0 hg_g0 hγ hα)
      (isPiecewiseAffine_drOp_of_isPLQ hf_g0 hg_g0 hf_plq hg_plq hγ α) hfix
  refine ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, fun hx ↦ ?_⟩
  obtain ⟨xBar, hxBar, hxtend, hstep⟩ := hconv hx
  have hxBar_min : IsMinOn (fun z ↦ f z + g z) Set.univ (proxOp f γ xBar) :=
    proxOp_image_fixSet_drOp_subset_isMinOn_add hf_g0 hg_g0 hγ hα ⟨xBar, hxBar, rfl⟩
  exact ⟨xBar, hxBar, hxBar_min, hxtend, hstep⟩

/-- ADMM local error bound and linear convergence for PLQ objectives: for
$f, g \in \Gamma_0$ PLQ with somewhere finite duals $\hat{f}, \hat{g}$, $\gamma > 0$, and
$\mathcal{F}_{F_{ADMM}} \ne \emptyset$, the primal projections $\tilde{f}, \tilde{g}$ lie in
$\Gamma_0$ and are PLQ, `admmOp` satisfies a local error bound and converges linearly to
$\bar{w} \in \mathcal{F}_{F_{ADMM}}$, and fiber minimizers over
$\mathrm{prox}_{\gamma^{-1}\tilde{f}}(\gamma^{-1}\bar{w})$ solve the constrained ADMM problem. -/
theorem linconv_admmOp_of_isPLQ {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hg_g0 : VariationalAnalysis.InGamma0 g)
    (hf_plq : IsPLQFunction f) (hg_plq : IsPLQFunction g)
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m}
    (hfHat_ne : ∃ y : Euc m, admmDualF f A c y ≠ ⊤)
    (hgHat_ne : ∃ y : Euc m, admmDualG g B y ≠ ⊤)
    {γ : ℝ} (hγ : 0 < γ) (hfix : (fixSet (admmOp f g A B c γ)).Nonempty) :
    VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c) ∧
      IsPLQFunction (admmPrimalTildeF f A c) ∧
      VariationalAnalysis.InGamma0 (admmPrimalTildeG g B) ∧
      IsPLQFunction (admmPrimalTildeG g B) ∧
      ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
        HasLocalErrorBound (admmOp f g A B c γ) R K ∧
        HasLinearConvergenceOn (admmOp f g A B c γ) R ρ ∧
        ∀ {w : ℕ → Euc m}, (∀ k, w (k + 1) = admmOp f g A B c γ (w k)) →
          ∃ wBar ∈ fixSet (admmOp f g A B c γ), Tendsto w atTop (𝓝 wBar) ∧
            (∀ k, Metric.infDist (w k) (fixSet (admmOp f g A B c γ)) ≤ R →
              Metric.infDist (w (k + 1)) (fixSet (admmOp f g A B c γ)) ≤
                ρ * Metric.infDist (w k) (fixSet (admmOp f g A B c γ)) ∧
              ‖w (k + 1) - wBar‖ ≤ rhoTilde * ‖w k - wBar‖) ∧
            (∀ {xHat : Euc n₁} {yHat : Euc n₂},
              c - A.toEuclideanLin xHat = proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar) →
              IsMinOn f {x : Euc n₁ | c - A.toEuclideanLin x =
                proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar)} xHat →
              B.toEuclideanLin yHat = proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar) →
              IsMinOn g {y : Euc n₂ | B.toEuclideanLin y =
                proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar)} yHat →
              A.toEuclideanLin xHat + B.toEuclideanLin yHat = c ∧
                IsMinOn (fun q : Euc n₁ × Euc n₂ ↦ f q.1 + g q.2)
                  {q : Euc n₁ × Euc n₂ | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c}
                  (xHat, yHat)) := by
  have htildeF_g0 := inGamma0_admmPrimalTildeF_of_isPLQ hf_g0 hf_plq A c hfHat_ne
  have htildeF_plq := isPLQFunction_admmPrimalTildeF_of_isPLQ hf_g0 hf_plq A c hfHat_ne
  have htildeG_g0 := inGamma0_admmPrimalTildeG_of_isPLQ hg_g0 hg_plq B hgHat_ne
  have htildeG_plq := isPLQFunction_admmPrimalTildeG_of_isPLQ hg_g0 hg_plq B hgHat_ne
  obtain ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, hconv⟩ :=
    hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine
      (isAveragedOp_admmOp_of_primal htildeF_g0 htildeG_g0 hγ)
      (isPiecewiseAffine_admmOp_of_primal hf_g0 hg_g0 hf_plq hg_plq htildeF_g0 htildeG_g0 hγ) hfix
  refine ⟨htildeF_g0, htildeF_plq, htildeG_g0, htildeG_plq,
    R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, fun hw ↦ ?_⟩
  obtain ⟨wBar, hwBar, hwtend, hstep⟩ := hconv hw
  exact ⟨wBar, hwBar, hwtend, hstep, fun hx_eq hx_min hy_eq hy_min ↦
    isMinOn_admm_of_mem_fixSet htildeF_g0 htildeG_g0 hγ hwBar hx_eq hx_min hy_eq hy_min⟩

/-- Primal-assumed variant of `linconv_admmOp_of_isPLQ` assuming
$\tilde{f}, \tilde{g} \in \Gamma_0(\mathbb{R}^m)$. -/
theorem linconv_admmOp_of_primal {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hg_g0 : VariationalAnalysis.InGamma0 g)
    (hf_plq : IsPLQFunction f) (hg_plq : IsPLQFunction g)
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B))
    {γ : ℝ} (hγ : 0 < γ) (hfix : (fixSet (admmOp f g A B c γ)).Nonempty) :
    IsPLQFunction (admmPrimalTildeF f A c) ∧
      IsPLQFunction (admmPrimalTildeG g B) ∧
      ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
        HasLocalErrorBound (admmOp f g A B c γ) R K ∧
        HasLinearConvergenceOn (admmOp f g A B c γ) R ρ ∧
        ∀ {w : ℕ → Euc m}, (∀ k, w (k + 1) = admmOp f g A B c γ (w k)) →
          ∃ wBar ∈ fixSet (admmOp f g A B c γ), Tendsto w atTop (𝓝 wBar) ∧
            (∀ k, Metric.infDist (w k) (fixSet (admmOp f g A B c γ)) ≤ R →
              Metric.infDist (w (k + 1)) (fixSet (admmOp f g A B c γ)) ≤
                ρ * Metric.infDist (w k) (fixSet (admmOp f g A B c γ)) ∧
              ‖w (k + 1) - wBar‖ ≤ rhoTilde * ‖w k - wBar‖) ∧
            (∀ {xHat : Euc n₁} {yHat : Euc n₂},
              c - A.toEuclideanLin xHat = proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar) →
              IsMinOn f {x : Euc n₁ | c - A.toEuclideanLin x =
                proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar)} xHat →
              B.toEuclideanLin yHat = proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar) →
              IsMinOn g {y : Euc n₂ | B.toEuclideanLin y =
                proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • wBar)} yHat →
              A.toEuclideanLin xHat + B.toEuclideanLin yHat = c ∧
                IsMinOn (fun q : Euc n₁ × Euc n₂ ↦ f q.1 + g q.2)
                  {q : Euc n₁ × Euc n₂ | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c}
                  (xHat, yHat)) := by
  have hfHat_ne := (inGamma0_admmDualF_of_inGamma0_admmPrimalTildeF htildeF).exists_ne_top
  have hgHat_ne := (inGamma0_admmDualG_of_inGamma0_admmPrimalTildeG htildeG).exists_ne_top
  obtain ⟨_, htildeF_plq, _, htildeG_plq, rest⟩ :=
    linconv_admmOp_of_isPLQ hf_g0 hg_g0 hf_plq hg_plq hfHat_ne hgHat_ne hγ hfix
  exact ⟨htildeF_plq, htildeG_plq, rest⟩

/-- Gradient-descent local error bound and linear convergence for smooth PLQ objectives: for a
differentiable convex PLQ function
$f : \mathbb{R}^n \to \mathbb{R}$ with $L$-Lipschitz gradient ($L > 0$), $0 < \lambda < 2 / L$,
and $\mathcal{F}_{F_{GD}} \ne \emptyset$, `gdOp fReal lam` satisfies a local error bound and
every iteration converges linearly to a global minimizer of `fReal`. -/
theorem linconv_gdOp_of_isPLQ {n : ℕ} {fReal : Euc n → ℝ}
    (hf_diff : Differentiable ℝ fReal) (hf_conv : ConvexOn ℝ Set.univ fReal)
    (hf_plq : IsPLQFunction (fun x : Euc n ↦ (fReal x : EReal)))
    {L lam : ℝ} (hL : 0 < L) (hlip : LipschitzWith ⟨L, hL.le⟩ (gradient fReal))
    (hlam0 : 0 < lam) (hlam1 : lam < 2 / L)
    (hfix : (fixSet (gdOp fReal lam)).Nonempty) :
    ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
      HasLocalErrorBound (gdOp fReal lam) R K ∧ HasLinearConvergenceOn (gdOp fReal lam) R ρ ∧
      ∀ {x : ℕ → Euc n}, (∀ k, x (k + 1) = gdOp fReal lam (x k)) →
        ∃ xBar ∈ fixSet (gdOp fReal lam), IsMinOn fReal Set.univ xBar ∧
          Tendsto x atTop (𝓝 xBar) ∧
          ∀ k, Metric.infDist (x k) (fixSet (gdOp fReal lam)) ≤ R →
            Metric.infDist (x (k + 1)) (fixSet (gdOp fReal lam)) ≤
              ρ * Metric.infDist (x k) (fixSet (gdOp fReal lam)) ∧
            ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  have hlt : lam * L < 2 := (lt_div_iff₀ hL).mp hlam1
  have havg : IsAveragedOp (lam * L / 2) (gdOp fReal lam) := by
    rw [isAveragedOp_gdOp_iff_lipschitzWith hf_conv hf_diff hlam0 ⟨by positivity, by linarith⟩]
    rwa [show Real.toNNReal (2 * (lam * L / 2) / lam) = ⟨L, hL.le⟩ by
      rw [show 2 * (lam * L / 2) / lam = L by field_simp [hlam0.ne']]
      exact NNReal.coe_injective (Real.coe_toNNReal L hL.le)]
  obtain ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, hconv⟩ :=
    hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine
      havg (isPiecewiseAffine_gdOp_of_isPLQ hf_diff hf_conv hf_plq lam) hfix
  refine ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, fun hx ↦ ?_⟩
  obtain ⟨xBar, hxBar, hxtend, hstep⟩ := hconv hx
  have hxBar_min : IsMinOn fReal Set.univ xBar := by
    have heq := fixSet_gdOp_eq_isMinOn hf_conv hf_diff hlam0
    rwa [heq, Set.mem_ofPred_eq] at hxBar
  exact ⟨xBar, hxBar, hxBar_min, hxtend, hstep⟩

/-- Gradient-projection local error bound and linear convergence for smooth PLQ objectives: for
a nonempty convex polyhedron $S$, a differentiable convex PLQ
function $f : \mathbb{R}^n \to \mathbb{R}$ with $L$-Lipschitz gradient ($L > 0$),
$0 < \lambda < 2 / L$, and $\mathcal{F}_{F_{GP}} \ne \emptyset$, `gpOp` satisfies a local error
bound and every iteration converges linearly to a minimizer of `fReal` over $S$. -/
theorem linconv_gpOp_of_isPLQ {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_poly : TauCeti.IsConvexPolyhedron S) {fReal : Euc n → ℝ}
    (hf_diff : Differentiable ℝ fReal) (hf_conv : ConvexOn ℝ Set.univ fReal)
    (hf_plq : IsPLQFunction (fun x : Euc n ↦ (fReal x : EReal)))
    {L lam : ℝ} (hL : 0 < L) (hlip : LipschitzWith ⟨L, hL.le⟩ (gradient fReal))
    (hlam0 : 0 < lam) (hlam1 : lam < 2 / L)
    (hfix : (fixSet (gpOp S hS_ne hS_cl hS_conv fReal lam)).Nonempty) :
    ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
      HasLocalErrorBound (gpOp S hS_ne hS_cl hS_conv fReal lam) R K ∧
      HasLinearConvergenceOn (gpOp S hS_ne hS_cl hS_conv fReal lam) R ρ ∧
      ∀ {x : ℕ → Euc n}, (∀ k, x (k + 1) = gpOp S hS_ne hS_cl hS_conv fReal lam (x k)) →
        ∃ xBar ∈ fixSet (gpOp S hS_ne hS_cl hS_conv fReal lam),
          xBar ∈ S ∧ IsMinOn fReal S xBar ∧ Tendsto x atTop (𝓝 xBar) ∧
          ∀ k, Metric.infDist (x k) (fixSet (gpOp S hS_ne hS_cl hS_conv fReal lam)) ≤ R →
            Metric.infDist (x (k + 1)) (fixSet (gpOp S hS_ne hS_cl hS_conv fReal lam)) ≤
              ρ * Metric.infDist (x k) (fixSet (gpOp S hS_ne hS_cl hS_conv fReal lam)) ∧
            ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  have havg := isAveragedOp_gpOp hS_ne hS_cl hS_conv hf_conv hf_diff hL hlip hlam0 hlam1
  have hpa := isPiecewiseAffine_gpOp_of_isPLQ hS_ne hS_cl hS_conv hS_poly hf_diff hf_conv hf_plq lam
  obtain ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, hconv⟩ :=
    hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine havg hpa hfix
  refine ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, fun hx ↦ ?_⟩
  obtain ⟨xBar, hxBar, hxtend, hstep⟩ := hconv hx
  have hxBar_min : xBar ∈ S ∧ IsMinOn fReal S xBar := by
    have heq := fixSet_gpOp_eq_isMinOn hS_ne hS_cl hS_conv
      (hf_conv.subset (Set.subset_univ S) hS_conv) hf_diff hlam0
    rwa [heq, Set.mem_ofPred_eq] at hxBar
  exact ⟨xBar, hxBar, hxBar_min.1, hxBar_min.2, hxtend, hstep⟩

/-- Proximal-gradient local error bound and linear convergence for smooth PLQ objectives: for a
differentiable convex PLQ $f$ with $L$-Lipschitz gradient
($L > 0$), $g \in \Gamma_0$ PLQ, $0 < \lambda < 2 / L$, $\gamma > 0$, and
$\mathcal{F}_{F_{PG}} \ne \emptyset$, `pgOp` satisfies a local error bound and every iteration
converges linearly to $\bar{x}$ with $-\frac{\lambda}{\gamma}\nabla f(\bar{x}) \in
\partial g(\bar{x})$ (a global minimizer of $f + g$ when $\lambda = \gamma$). -/
theorem linconv_pgOp_of_isPLQ {n : ℕ} {fReal : Euc n → ℝ} {g : Euc n → EReal}
    (hf_diff : Differentiable ℝ fReal) (hf_conv : ConvexOn ℝ Set.univ fReal)
    (hf_plq : IsPLQFunction (fun x : Euc n ↦ (fReal x : EReal)))
    (hg_g0 : VariationalAnalysis.InGamma0 g) (hg_plq : IsPLQFunction g)
    {L lam γ : ℝ} (hL : 0 < L) (hlip : LipschitzWith ⟨L, hL.le⟩ (gradient fReal))
    (hlam0 : 0 < lam) (hlam1 : lam < 2 / L) (hγ : 0 < γ)
    (hfix : (fixSet (pgOp fReal g lam γ)).Nonempty) :
    ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
      HasLocalErrorBound (pgOp fReal g lam γ) R K ∧
      HasLinearConvergenceOn (pgOp fReal g lam γ) R ρ ∧
      ∀ {x : ℕ → Euc n}, (∀ k, x (k + 1) = pgOp fReal g lam γ (x k)) →
        ∃ xBar ∈ fixSet (pgOp fReal g lam γ),
          (-(lam / γ)) • gradient fReal xBar ∈ TauCeti.subdifferential (innerₗ (Euc n)) g xBar ∧
          (lam = γ → IsMinOn (fun z ↦ (fReal z : EReal) + g z) Set.univ xBar) ∧
          Tendsto x atTop (𝓝 xBar) ∧
          ∀ k, Metric.infDist (x k) (fixSet (pgOp fReal g lam γ)) ≤ R →
            Metric.infDist (x (k + 1)) (fixSet (pgOp fReal g lam γ)) ≤
              ρ * Metric.infDist (x k) (fixSet (pgOp fReal g lam γ)) ∧
            ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  have havg := isAveragedOp_pgOp hf_conv hf_diff hg_g0 hL hlip hlam0 hlam1 hγ
  have hpa := isPiecewiseAffine_pgOp_of_isPLQ hf_diff hf_conv hf_plq hg_g0 hg_plq lam hγ
  obtain ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, hconv⟩ :=
    hasLinearConvergence_of_isAveragedOp_of_isPiecewiseAffine havg hpa hfix
  refine ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, fun hx ↦ ?_⟩
  obtain ⟨xBar, hxBar, hxtend, hstep⟩ := hconv hx
  have hxBar_sub :
      (-(lam / γ)) • gradient fReal xBar ∈ TauCeti.subdifferential (innerₗ (Euc n)) g xBar := by
    have heq := fixSet_pgOp_eq_neg_smul_gradient_mem_subdifferential fReal hg_g0 lam hγ
    rwa [heq, Set.mem_ofPred_eq] at hxBar
  have hxBar_min : lam = γ → IsMinOn (fun z ↦ (fReal z : EReal) + g z) Set.univ xBar := by
    rintro rfl
    have heq := fixSet_pgOp_eq_isMinOn_add hf_conv hf_diff hg_g0 hγ rfl
    rwa [heq, Set.mem_ofPred_eq] at hxBar
  exact ⟨xBar, hxBar, hxBar_sub, hxBar_min, hxtend, hstep⟩

end Papers.arxiv_2510_27540

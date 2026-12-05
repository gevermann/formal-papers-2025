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
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.GameTheory.VariationalInequality
import PaperLib.Optimization.QuasiFejer.Averaged
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Proximal Splitting Operators, ADMM Reduction, and Fixed-Point Optimality

Formalization of Section 4.1 of *Linear Convergence
and Error Bounds for Optimization Without Strong Convexity* (`arXiv:2510.27540v1`).
Gradient descent fixed points (`fixSet_gdOp_eq_gradient_zero`, `fixSet_gdOp_eq_isMinOn`, item 4
of `\label{lem:fix.p.opt.con}`) live in `Papers.arxiv-2510.27540.Equivalence`.

## Formalization Notes

- In `\eqref{eq:DRtoopt}` and `\label{lem:fix.p.opt.con}`(2), the reverse inclusion
  $0 \in \partial f(\mathrm{prox}_{\gamma f}(y)) + \partial g(\mathrm{prox}_{\gamma f}(y))
  \implies y \in \mathcal{F}_{F_{DR}}$ fails for nonsmooth $f$
  (`exists_not_mem_fixSet_drOp_of_zero_mem_subdifferential_sum`), holding under singleton
  $\partial f$ (`fixSet_drOp_eq_zero_mem_subdifferential_sum`) or as the primal-image identity
  (`proxOp_image_fixSet_drOp_eq_zero_mem_subdifferential_sum`).
- In `\label{lem:fix.p.opt.con}`(3), the ADMM fixed-point primal projection is
  $\mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w)$ (with $\rho = \gamma^{-1}$) rather
  than $\mathrm{prox}_{\gamma \tilde{f}}(w)$ (counterexample in
  `Papers/arxiv_2510_27540/PLQErrataExamples.lean`).
- In `\label{lem:fix.p.opt.con}`(5), optimality $\mathcal{F}_{F_{PG}} = \arg\min(f + g)$ requires
  $\lambda = \gamma$ (`fixSet_pgOp_eq_isMinOn_add`), whereas general $\lambda, \gamma > 0$ yield
  $-(\lambda / \gamma)\nabla f(x) \in \partial g(x)$
  (`fixSet_pgOp_eq_neg_smul_gradient_mem_subdifferential`; counterexample for $\lambda \ne \gamma$
  in `Papers/arxiv_2510_27540/PLQErrataExamples.lean`).
- Algorithm 2 dual-update and dual-DR scaling/order discrepancies are
  resolved in `Papers/arxiv_2510_27540/PLQOptimization.lean` (`unscaledAdmmStep_eq_drOp_dual`)
  and `Papers/arxiv_2510_27540/PLQErrataExamples.lean` (`errata6_algoADMM_dualStep_mismatch`).
-/

public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### Proximal and Reflector Calculus -/

private lemma nnreal_pos {γ : ℝ} (hγ : 0 < γ) : (0 : ℝ≥0) < ⟨γ, hγ.le⟩ := NNReal.coe_pos.mp hγ

private lemma inGamma0_comp_neg {n : ℕ} {h : Euc n → EReal}
    (hh : VariationalAnalysis.InGamma0 h) : VariationalAnalysis.InGamma0 (fun z ↦ h (-z)) := by
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  refine ⟨⟨fun x ↦ hh.ne_bot (-x), -x₀, by simpa using hx₀⟩,
    hh.lowerSemicontinuous.comp continuous_neg, fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  simpa [show -(a • x₁ + b • x₂) = a • (-x₁) + b • (-x₂) by module] using
    hh.convex_epigraph (x := (-x₁, t₁)) (y := (-x₂, t₂)) h₁ h₂ ha hb hab

private lemma mem_subdifferential_comp_neg_iff {n : ℕ} (h : Euc n → EReal) (p v : Euc n) :
    v ∈ TauCeti.subdifferential (innerₗ (Euc n)) (fun z ↦ h (-z)) p ↔
      -v ∈ TauCeti.subdifferential (innerₗ (Euc n)) h (-p) := by
  have hinn (w : Euc n) : ⟪-w - p, v⟫_ℝ = ⟪w - -p, -v⟫_ℝ := by
    rw [show w - -p = -(-w - p) by abel, inner_neg_left, inner_neg_right, neg_neg]
  simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun hz w ↦ by simpa [hinn] using hz (-w),
    fun hw z ↦ by have := hw (-z); rwa [← hinn, neg_neg] at this⟩)

/-- Subdifferential characterization (`\eqref{eq:prox->diff}`):
$u = \mathrm{prox}_{\gamma f}(x) \iff \gamma^{-1}(x - u) \in \partial f(u)$. -/
theorem proxOp_eq_iff_mem_subdifferential {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) {x u : Euc n} :
    u = proxOp f γ x ↔ γ⁻¹ • (x - u) ∈ TauCeti.subdifferential (innerₗ (Euc n)) f u := by
  rw [proxOp_apply_of_pos f hγ]
  exact VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf.isProperPotential
    hf.convex_epigraph hf.lowerSemicontinuous (nnreal_pos hγ)

/-- Euler--Lagrange subgradient inclusion for `proxOp f γ x`. -/
theorem smul_sub_proxOp_mem_subdifferential {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x : Euc n) :
    γ⁻¹ • (x - proxOp f γ x) ∈ TauCeti.subdifferential (innerₗ (Euc n)) f (proxOp f γ x) :=
  (proxOp_eq_iff_mem_subdifferential hf hγ).mp rfl

/-- Moreau's proximal decomposition (`\eqref{eq.moreau}`):
$\mathrm{prox}_{\gamma f}(x) + \gamma\,\mathrm{prox}_{\gamma^{-1} f^*}(\gamma^{-1} x) = x$. -/
theorem moreau_decomposition_proxOp {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x : Euc n) :
    proxOp f γ x +
      γ • proxOp (TauCeti.fenchelConjugate (innerₗ (Euc n)) f) γ⁻¹ (γ⁻¹ • x) = x := by
  let τ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hdec := VariationalAnalysis.moreau_decomposition_proximalOp hf.isProperPotential
    hf.convex_epigraph hf.lowerSemicontinuous (nnreal_pos hγ) x
  change x = VariationalAnalysis.proximalOp f τ x +
    (τ : ℝ) • VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ (Euc n)) f)
      τ⁻¹ ((τ : ℝ)⁻¹ • x) at hdec
  rw [show τ⁻¹ = ⟨γ⁻¹, (inv_pos.2 hγ).le⟩ from
    NNReal.coe_injective (by rw [NNReal.coe_inv]; rfl)] at hdec
  rw [proxOp_apply_of_pos f hγ, proxOp_apply_of_pos _ (inv_pos.2 hγ)]; exact hdec.symm

/-- For nonempty closed convex $S$, $\gamma > 0$, $\mathrm{prox}_{\gamma \delta_S} = \Pi_S$. -/
theorem proxOp_charIndicator_eq_projPoly {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) {γ : ℝ} (hγ : 0 < γ) (x : Euc n) :
    proxOp (VariationalAnalysis.charIndicator S) γ x = projPoly S hS_ne hS_cl hS_conv x := by
  have hf := VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨hS_ne, hS_cl, hS_conv⟩
  have hp := (GameTheory.eq_hilbertProjection_iff hS_ne hS_cl.isComplete hS_conv).mp
    (projPoly_def S hS_ne hS_cl hS_conv x)
  symm; rw [proxOp_eq_iff_mem_subdifferential hf hγ,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨hp.1, fun z hz ↦ by
    rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hγ).le (hp.2 z hz)⟩

/-- For $f \in \Gamma_0$ and $\gamma > 0$, `proxOp f γ` is $(1 / 2)$-averaged. -/
theorem isAveragedOp_half_proxOp {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) :
    IsAveragedOp (1 / 2 : ℝ) (proxOp f γ) := by
  rw [show proxOp f γ = VariationalAnalysis.proximalOp f ⟨γ, hγ.le⟩ from
    funext (proxOp_apply_of_pos f hγ)]
  refine isAveragedOp_of_isAveragedOn (by norm_num) ?_
  rw [← Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half,
    Optimization.isFirmlyNonexpansiveOn_univ_iff]
  exact VariationalAnalysis.isFirmlyNonexpansive_proximalOp hf.isProperPotential
    hf.convex_epigraph hf.lowerSemicontinuous (nnreal_pos hγ)

/-- For $f \in \Gamma_0$ and $\gamma > 0$, `proxOp f γ` is nonexpansive. -/
theorem isNonexpansive_proxOp {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) : IsNonexpansive (proxOp f γ) :=
  (isAveragedOp_half_proxOp hf hγ).isNonexpansive

/-- Euclidean projection `projPoly` onto a nonempty closed convex set is $(1 / 2)$-averaged. -/
theorem isAveragedOp_half_projPoly {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) :
    IsAveragedOp (1 / 2 : ℝ) (projPoly S hS_ne hS_cl hS_conv) := by
  rw [show projPoly S hS_ne hS_cl hS_conv = proxOp (VariationalAnalysis.charIndicator S) 1 from
    funext fun x ↦ (proxOp_charIndicator_eq_projPoly hS_ne hS_cl hS_conv zero_lt_one x).symm]
  exact isAveragedOp_half_proxOp
    (VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨hS_ne, hS_cl, hS_conv⟩) zero_lt_one

/-- Euclidean projection `projPoly` onto a nonempty closed convex set is nonexpansive. -/
theorem isNonexpansive_projPoly {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) :
    IsNonexpansive (projPoly S hS_ne hS_cl hS_conv) :=
  (isAveragedOp_half_projPoly hS_ne hS_cl hS_conv).isNonexpansive

/-- Proximal--reflector identity (`\eqref{def:refop2}`):
$\mathrm{prox}_{\gamma f}(x) = \frac{1}{2}(x + \mathrm{ref}_{\gamma f}(x))$. -/
theorem proxOp_eq_half_add_reflectOp {n : ℕ} (f : Euc n → EReal) (γ : ℝ) (x : Euc n) :
    proxOp f γ x = (1 / 2 : ℝ) • (x + reflectOp f γ x) := by rw [reflectOp_apply]; module

/-- Subdifferential characterization of `reflectOp` (`\eqref{eq:refop->diff}`):
$u = \mathrm{ref}_{\gamma f}(x) \iff
\frac{1}{2\gamma}(x - u) \in \partial f(\frac{1}{2}(x + u))$. -/
theorem reflectOp_eq_iff_mem_subdifferential {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) {x u : Euc n} :
    u = reflectOp f γ x ↔ (1 / (2 * γ)) • (x - u) ∈
      TauCeti.subdifferential (innerₗ (Euc n)) f ((1 / 2 : ℝ) • (x + u)) := by
  have heq : u = reflectOp f γ x ↔ (1 / 2 : ℝ) • (x + u) = proxOp f γ x := by
    rw [reflectOp_apply]; refine ⟨fun h ↦ by rw [h]; module, fun h ↦ eq_sub_of_add_eq' ?_⟩
    simpa [smul_smul] using congrArg ((2 : ℝ) • ·) h
  have hsmul : γ⁻¹ • (x - (1 / 2 : ℝ) • (x + u)) = (1 / (2 * γ)) • (x - u) := by
    rw [show x - (1 / 2 : ℝ) • (x + u) = (1 / 2 : ℝ) • (x - u) by module, smul_smul]
    congr 1; field_simp [hγ.ne']
  rw [heq, proxOp_eq_iff_mem_subdifferential hf hγ, hsmul]

/-- For $f \in \Gamma_0$ and $\gamma > 0$, `reflectOp f γ` is nonexpansive
(`\eqref{eq:refopnonexpansive}`). -/
theorem isNonexpansive_reflectOp {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) :
    IsNonexpansive (reflectOp f γ) := by
  have hhalf := (isAveragedOp_half_proxOp hf hγ).isAveragedOn
  rw [← Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half,
    Optimization.isFirmlyNonexpansiveOn_iff_two_smul_sub_id] at hhalf
  exact isNonexpansive_iff_isNonexpansiveOn.mpr hhalf

private lemma proxOp_comp_neg {n : ℕ} {h : Euc n → EReal} (hh : VariationalAnalysis.InGamma0 h)
    {γ : ℝ} (hγ : 0 < γ) (x : Euc n) : proxOp (fun z ↦ h (-z)) γ (-x) = -proxOp h γ x := by
  symm; rw [proxOp_eq_iff_mem_subdifferential (inGamma0_comp_neg hh) hγ,
    mem_subdifferential_comp_neg_iff, neg_neg,
    show -(γ⁻¹ • (-x - -proxOp h γ x)) = γ⁻¹ • (x - proxOp h γ x) by module]
  exact smul_sub_proxOp_mem_subdifferential hh hγ x

/-- Conjugate reflector identity:
$\mathrm{ref}_{\gamma f}(x) = -\gamma \, \mathrm{ref}_{\gamma^{-1} f^*}(\gamma^{-1} x)$. -/
theorem reflectOp_fenchelConjugate {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x : Euc n) :
    reflectOp f γ x =
      -γ • reflectOp (TauCeti.fenchelConjugate (innerₗ (Euc n)) f) γ⁻¹ (γ⁻¹ • x) := by
  have hprox := eq_sub_of_add_eq (moreau_decomposition_proxOp hf hγ x)
  rw [reflectOp_apply, reflectOp_apply, hprox]
  simp only [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hγ.ne']; module

/-- Signed conjugate reflector identity:
$\mathrm{ref}_{\gamma g}(x) = \gamma \, \mathrm{ref}_{\gamma^{-1} g_*}(-\gamma^{-1} x)$,
$g_*(z) = g^*(-z)$. -/
theorem reflectOp_fenchelConjugate_neg {n : ℕ} {g : Euc n → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {γ : ℝ} (hγ : 0 < γ) (x : Euc n) :
    reflectOp g γ x = γ • reflectOp (fun z ↦ TauCeti.fenchelConjugate (innerₗ (Euc n)) g (-z))
      γ⁻¹ (-γ⁻¹ • x) := by
  have href_neg : reflectOp (fun z ↦ TauCeti.fenchelConjugate (innerₗ (Euc n)) g (-z)) γ⁻¹
      (-(γ⁻¹ • x)) =
      -reflectOp (TauCeti.fenchelConjugate (innerₗ (Euc n)) g) γ⁻¹ (γ⁻¹ • x) := by
    rw [reflectOp_apply, reflectOp_apply, proxOp_comp_neg hg.fenchelConjugate (inv_pos.2 hγ)]
    module
  rw [neg_smul, href_neg, smul_neg, ← neg_smul, ← reflectOp_fenchelConjugate hg hγ x]

/-! ### Operator Composition, Averagedness, DR, and PR -/

/-- Composition of nonexpansive operators is nonexpansive. -/
theorem IsNonexpansive.comp {n : ℕ} {N₁ N₂ : Euc n → Euc n}
    (hN₂ : IsNonexpansive N₂) (hN₁ : IsNonexpansive N₁) : IsNonexpansive (N₂ ∘ N₁) :=
  fun x y ↦ (hN₂ (N₁ x) (N₁ y)).trans (hN₁ x y)

private lemma isAveragedOp_iff_norm_sq_add_le {n : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {T : Euc n → Euc n} :
    IsAveragedOp α T ↔ ∀ x y : Euc n,
      ‖T x - T y‖ ^ 2 + ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  let N : Euc n → Euc n := fun x ↦ α⁻¹ • (T x - (1 - α) • x)
  have hTN : ∀ x, T x = (1 - α) • x + α • N x := fun x ↦ by
    dsimp only [N]; rw [smul_inv_smul₀ hα.1.ne', add_sub_cancel]
  refine ⟨fun hT x y ↦ ?_, fun hle ↦ ⟨hα, N, fun x y ↦ ?_, hTN⟩⟩
  · have havg := hT.isAveragedOn
    rw [Optimization.isAveragedOn_univ_iff_isAveraged hα.2] at havg
    exact havg.norm_sub_sq_add_div_le x y
  · have hsubT : T x - T y = (1 - α) • (x - y) + α • (N x - N y) := by
      rw [hTN x, hTN y, smul_sub, smul_sub]; abel
    have hIsq : ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ 2 =
        α * (1 - α) * ‖(x - y) - (N x - N y)‖ ^ 2 := by
      have hsubI : (x - T x) - (y - T y) = α • ((x - y) - (N x - N y)) := by
        rw [hTN x, hTN y]; module
      rw [hsubI, norm_smul, Real.norm_of_nonneg hα.1.le, mul_pow]; field_simp [hα.1.ne']
    have h1 := hle x y; rw [hsubT, norm_one_sub_smul_add_smul_sq, hIsq] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by have := hα.1; nlinarith)

/-- Composition of averaged operators: if $F_1$ is $\alpha_1$-averaged and $F_2$ is
$\alpha_2$-averaged, then $F_2 \circ F_1$ is
$\frac{\alpha_1 + \alpha_2 - 2\alpha_1\alpha_2}{1 - \alpha_1\alpha_2}$-averaged. -/
theorem IsAveragedOp.comp {n : ℕ} {α₁ α₂ : ℝ} {F₁ F₂ : Euc n → Euc n}
    (hF₂ : IsAveragedOp α₂ F₂) (hF₁ : IsAveragedOp α₁ F₁) :
    IsAveragedOp ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) (F₂ ∘ F₁) := by
  have ⟨h10, h11⟩ := hF₁.1; have ⟨h20, h21⟩ := hF₂.1
  have hden : 0 < 1 - α₁ * α₂ := by nlinarith
  have hnum : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith
  set α : ℝ := (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hnum hden, (div_lt_one hden).2 (by nlinarith)⟩
  rw [isAveragedOp_iff_norm_sq_add_le hα]
  have hF₁_le := (isAveragedOp_iff_norm_sq_add_le hF₁.1).mp hF₁
  have hF₂_le := (isAveragedOp_iff_norm_sq_add_le hF₂.1).mp hF₂
  set c₁ : ℝ := (1 - α₁) / α₁; set c₂ : ℝ := (1 - α₂) / α₂
  have hc₁ : 0 < c₁ := div_pos (sub_pos.2 h11) h10
  have hc₂ : 0 < c₂ := div_pos (sub_pos.2 h21) h20
  have hc_eq : (1 - α) / α = c₁ * c₂ / (c₁ + c₂) := by
    have hc₁₂ : c₁ + c₂ = (α₁ + α₂ - 2 * α₁ * α₂) / (α₁ * α₂) := by
      dsimp only [c₁, c₂]; rw [div_add_div _ _ h10.ne' h20.ne']; congr 1; ring
    dsimp only [α]; rw [one_sub_div hden.ne', div_div_div_cancel_right₀ hden.ne', hc₁₂]
    dsimp only [c₁, c₂]
    rw [div_mul_div_comm, div_div_div_cancel_right₀ (mul_ne_zero h10.ne' h20.ne')]; ring
  intro x y; dsimp only [Function.comp_apply]
  have h1 := hF₁_le x y; have h2 := hF₂_le (F₁ x) (F₁ y)
  set a : ℝ := ‖(x - F₁ x) - (y - F₁ y)‖
  set b : ℝ := ‖(F₁ x - F₂ (F₁ x)) - (F₁ y - F₂ (F₁ y))‖
  have htri : ‖(x - F₂ (F₁ x)) - (y - F₂ (F₁ y))‖ ≤ a + b :=
    (congrArg norm (by abel : (x - F₂ (F₁ x)) - (y - F₂ (F₁ y)) =
      ((x - F₁ x) - (y - F₁ y)) + ((F₁ x - F₂ (F₁ x)) - (F₁ y - F₂ (F₁ y))))).le.trans
      (norm_add_le _ _)
  have hcs : c₁ * c₂ * (a + b) ^ 2 ≤ (c₁ + c₂) * (c₁ * a ^ 2 + c₂ * b ^ 2) := by
    nlinarith [sq_nonneg (c₁ * a - c₂ * b)]
  have hc_le : (c₁ * c₂ / (c₁ + c₂)) * ‖(x - F₂ (F₁ x)) - (y - F₂ (F₁ y))‖ ^ 2 ≤
      c₁ * a ^ 2 + c₂ * b ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hc₁ hc₂)]; linarith)
  rw [hc_eq]; linarith

/-- For $f, g \in \Gamma_0$ and $\gamma > 0$, `prOp f g γ` is nonexpansive. -/
theorem isNonexpansive_prOp {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {γ : ℝ} (hγ : 0 < γ) : IsNonexpansive (prOp f g γ) :=
  (isNonexpansive_reflectOp hg hγ).comp (isNonexpansive_reflectOp hf hγ)

/-- For $f, g \in \Gamma_0$, $\gamma > 0$, and $\alpha \in (0, 1)$, `drOp f g γ α` is
$\alpha$-averaged. -/
theorem isAveragedOp_drOp {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsAveragedOp α (drOp f g γ α) :=
  ⟨hα, prOp f g γ, isNonexpansive_prOp hf hg hγ, drOp_apply f g γ α⟩

private lemma isAveragedOp_gdOp_of_lipschitz {n : ℕ} {f : Euc n → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) {L lam : ℝ}
    (hL : 0 < L) (hlip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hlam0 : 0 < lam) (hlam1 : lam < 2 / L) : IsAveragedOp (lam * L / 2) (gdOp f lam) := by
  have hlt : lam * L < 2 := (lt_div_iff₀ hL).mp hlam1
  rw [isAveragedOp_gdOp_iff_lipschitzWith hf_conv hf_diff hlam0 ⟨by positivity, by linarith⟩]
  rwa [show Real.toNNReal (2 * (lam * L / 2) / lam) = ⟨L, hL.le⟩ by
    rw [show 2 * (lam * L / 2) / lam = L by field_simp [hlam0.ne']]
    exact NNReal.coe_injective (Real.coe_toNNReal L hL.le)]

private lemma comp_half_averaged_param {α : ℝ} (hα : α < 1) :
    (α + (1 / 2 : ℝ) - 2 * α * (1 / 2 : ℝ)) / (1 - α * (1 / 2 : ℝ)) = 1 / (2 - α) :=
  (div_eq_div_iff (by linarith) (by linarith)).2 (by ring)

private lemma comp_half_gd_param {L lam : ℝ} (hL : 0 < L) (hlam1 : lam < 2 / L) :
    (2 / (4 - lam * L) : ℝ) = 1 / (2 - lam * L / 2) := by
  have hlt : lam * L < 2 := (lt_div_iff₀ hL).mp hlam1
  exact (div_eq_div_iff (by linarith) (by linarith)).2 (by ring)

/-- If `gdOp f lam` is $\alpha$-averaged, then `gpOp S ... f lam` is
$\frac{1}{2 - \alpha}$-averaged. -/
theorem isAveragedOp_gpOp_of_isAveragedOp {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) {f : Euc n → ℝ} {lam α : ℝ}
    (hgd : IsAveragedOp α (gdOp f lam)) :
    IsAveragedOp (1 / (2 - α)) (gpOp S hS_ne hS_cl hS_conv f lam) := by
  rw [← comp_half_averaged_param hgd.1.2]
  exact (isAveragedOp_half_projPoly hS_ne hS_cl hS_conv).comp hgd

/-- For convex differentiable $f$ with $L$-Lipschitz gradient ($L > 0$) and
$0 < \lambda < 2 / L$, `gpOp S ... f lam` is $\frac{2}{4 - \lambda L}$-averaged. -/
theorem isAveragedOp_gpOp {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) {f : Euc n → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) {L lam : ℝ}
    (hL : 0 < L) (hlip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hlam0 : 0 < lam) (hlam1 : lam < 2 / L) :
    IsAveragedOp (2 / (4 - lam * L)) (gpOp S hS_ne hS_cl hS_conv f lam) := by
  rw [comp_half_gd_param hL hlam1]
  exact isAveragedOp_gpOp_of_isAveragedOp hS_ne hS_cl hS_conv
    (isAveragedOp_gdOp_of_lipschitz hf_conv hf_diff hL hlip hlam0 hlam1)

/-- If $g \in \Gamma_0$, $\gamma > 0$, and `gdOp f lam` is $\alpha$-averaged, then
`pgOp f g lam γ` is $\frac{1}{2 - \alpha}$-averaged. -/
theorem isAveragedOp_pgOp_of_isAveragedOp {n : ℕ} {f : Euc n → ℝ} {g : Euc n → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {lam γ α : ℝ} (hγ : 0 < γ)
    (hgd : IsAveragedOp α (gdOp f lam)) : IsAveragedOp (1 / (2 - α)) (pgOp f g lam γ) := by
  rw [← comp_half_averaged_param hgd.1.2]; exact (isAveragedOp_half_proxOp hg hγ).comp hgd

/-- For convex differentiable $f$ with $L$-Lipschitz gradient ($L > 0$), $g \in \Gamma_0$,
$0 < \lambda < 2 / L$, and $\gamma > 0$, `pgOp f g lam γ` is
$\frac{2}{4 - \lambda L}$-averaged. -/
theorem isAveragedOp_pgOp {n : ℕ} {f : Euc n → ℝ} {g : Euc n → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hg : VariationalAnalysis.InGamma0 g) {L lam γ : ℝ} (hL : 0 < L)
    (hlip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hlam0 : 0 < lam) (hlam1 : lam < 2 / L) (hγ : 0 < γ) :
    IsAveragedOp (2 / (4 - lam * L)) (pgOp f g lam γ) := by
  rw [comp_half_gd_param hL hlam1]
  exact isAveragedOp_pgOp_of_isAveragedOp hg hγ
    (isAveragedOp_gdOp_of_lipschitz hf_conv hf_diff hL hlip hlam0 hlam1)

/-! ### ADMM Dual/Primal Equivalence and Reduction -/

private lemma inner_toEuclideanLin_eq_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : Euc k) (y : Euc m) : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma admmPrimalTildeF_le {m n₁ : ℕ} (f : Euc n₁ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) {x : Euc n₁} {z : Euc m}
    (hx : c - A.toEuclideanLin x = z) : admmPrimalTildeF f A c z ≤ f x := by
  rw [admmPrimalTildeF_def]; exact iInf_le_of_le x (iInf_le _ hx)

private lemma admmPrimalTildeG_le {m n₂ : ℕ} (g : Euc n₂ → EReal)
    (B : Matrix (Fin m) (Fin n₂) ℝ) {y : Euc n₂} {z : Euc m}
    (hy : B.toEuclideanLin y = z) : admmPrimalTildeG g B z ≤ g y := by
  rw [admmPrimalTildeG_def]; exact iInf_le_of_le y (iInf_le _ hy)

private lemma sub_ereal_add_coe (a b : ℝ) (z : EReal) :
    ((a : EReal) - z) + (b : EReal) = ((a + b : ℝ) : EReal) - z := by
  induction z <;> simp [← EReal.coe_sub, ← EReal.coe_add]; ring

private lemma ereal_coe_sub_le_coe_iff (a b : ℝ) (z : EReal) :
    (a : EReal) - z ≤ (b : EReal) ↔ ((a - b : ℝ) : EReal) ≤ z := by
  induction z with
  | bot => simp [-EReal.coe_sub, EReal.coe_ne_top, EReal.coe_ne_bot]
  | top => simp
  | coe r => rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; exact
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_coe_le_iff (a b : EReal) (r : ℝ) :
    a + (r : EReal) ≤ b ↔ a ≤ b - (r : EReal) := by
  induction a <;> induction b <;> simp [← EReal.coe_add, ← EReal.coe_sub, le_sub_iff_add_le]

private lemma coe_le_ereal_add_coe_iff (s r : ℝ) (a : EReal) :
    (s : EReal) ≤ a + (r : EReal) ↔ ((s - r : ℝ) : EReal) ≤ a := by
  induction a with
  | bot => simp [-EReal.coe_sub, EReal.coe_ne_bot]
  | top => simp
  | coe x => rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; exact
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Conjugate identity `\eqref{eq:tildes}` for $\hat{f}$ and $\tilde{f}$:
$\hat{f} = (\tilde{f})^*$. -/
theorem admmDualF_eq_fenchelConjugate_admmPrimalTildeF {m n₁ : ℕ} (f : Euc n₁ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) :
    admmDualF f A c = TauCeti.fenchelConjugate (innerₗ (Euc m)) (admmPrimalTildeF f A c) := by
  ext y; rw [admmDualF_apply]
  have hinn (x : Euc n₁) :
      ⟪x, -(Aᵀ.toEuclideanLin y)⟫_ℝ + ⟪c, y⟫_ℝ = ⟪c - A.toEuclideanLin x, y⟫_ℝ := by
    rw [inner_neg_right, ← inner_toEuclideanLin_eq_transpose, inner_sub_left]; ring
  refine le_antisymm ?_ ?_
  · rw [ereal_add_coe_le_iff]
    refine TauCeti.fenchelConjugate_le (innerₗ (Euc n₁)) fun x ↦ ?_
    rw [← ereal_add_coe_le_iff, innerₗ_apply_apply, sub_ereal_add_coe, hinn x]
    exact (EReal.sub_le_sub le_rfl (admmPrimalTildeF_le f A c rfl)).trans
      (TauCeti.sub_le_fenchelConjugate (innerₗ (Euc m)) (admmPrimalTildeF f A c) _ y)
  · refine TauCeti.fenchelConjugate_le (innerₗ (Euc m)) fun w ↦ ?_
    set C := TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (-(Aᵀ.toEuclideanLin y))
    rcases eq_or_ne C ⊤ with htop | htop; · rw [htop, EReal.top_add_coe]; exact le_top
    rcases eq_or_ne C ⊥ with hbot | hbot
    · have htop_all := (TauCeti.fenchelConjugate_eq_bot_iff (innerₗ (Euc n₁))).mp hbot
      rw [show admmPrimalTildeF f A c w = ⊤ by rw [admmPrimalTildeF_def]; simp [htop_all],
        EReal.sub_top]; exact bot_le
    · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, innerₗ_apply_apply,
        ereal_coe_sub_le_coe_iff, admmPrimalTildeF_def]
      refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
      have hsub :=
        TauCeti.sub_le_fenchelConjugate (innerₗ (Euc n₁)) f x (-(Aᵀ.toEuclideanLin y))
      change _ ≤ C at hsub
      rw [innerₗ_apply_apply, ← EReal.coe_toReal htop hbot, ereal_coe_sub_le_coe_iff] at hsub
      rwa [show ⟪w, y⟫_ℝ - (C.toReal + ⟪c, y⟫_ℝ) = ⟪x, -(Aᵀ.toEuclideanLin y)⟫_ℝ - C.toReal by
        have := hinn x; rw [hx] at this; linarith]

/-- Conjugate identity `\eqref{eq:tildes}` for $\hat{g}$ and $\tilde{g}$:
$\hat{g}_* = (\tilde{g})^*$, where $\hat{g}_*(y) = \hat{g}(-y)$. -/
theorem admmDualG_neg_eq_fenchelConjugate_admmPrimalTildeG {m n₂ : ℕ} (g : Euc n₂ → EReal)
    (B : Matrix (Fin m) (Fin n₂) ℝ) : (fun y ↦ admmDualG g B (-y)) =
      TauCeti.fenchelConjugate (innerₗ (Euc m)) (admmPrimalTildeG g B) := by
  have h1 : (fun y ↦ admmDualG g B (-y)) = admmDualF g (-B) 0 := by
    ext y; simp [admmDualG_apply, admmDualF_apply]
  have h2 : admmPrimalTildeG g B = admmPrimalTildeF g (-B) 0 := by
    ext w; simp [admmPrimalTildeG_def, admmPrimalTildeF_def]
  rw [h1, h2]; exact admmDualF_eq_fenchelConjugate_admmPrimalTildeF g (-B) 0

/-- If $\tilde{f} \in \Gamma_0$, then $\hat{f} \in \Gamma_0$. -/
theorem inGamma0_admmDualF_of_inGamma0_admmPrimalTildeF {m n₁ : ℕ} {f : Euc n₁ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {c : Euc m}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c)) :
    VariationalAnalysis.InGamma0 (admmDualF f A c) := by
  rw [admmDualF_eq_fenchelConjugate_admmPrimalTildeF]; exact htildeF.fenchelConjugate

/-- If $\tilde{g} \in \Gamma_0$, then $\hat{g} \in \Gamma_0$. -/
theorem inGamma0_admmDualG_of_inGamma0_admmPrimalTildeG {m n₂ : ℕ} {g : Euc n₂ → EReal}
    {B : Matrix (Fin m) (Fin n₂) ℝ}
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) :
    VariationalAnalysis.InGamma0 (admmDualG g B) := by
  have hneg : VariationalAnalysis.InGamma0 (fun y ↦ admmDualG g B (-y)) := by
    rw [admmDualG_neg_eq_fenchelConjugate_admmPrimalTildeG]; exact htildeG.fenchelConjugate
  simpa only [neg_neg] using inGamma0_comp_neg hneg

/-- Dual Douglas--Rachford formulation of ADMM (`\eqref{def:FADDM}`, `\eqref{eq:dualadmm}`):
$F_{ADMM} = F_{DR}^{\hat{f}, \hat{g}, \gamma, 1/2}$. -/
theorem admmOp_eq_drOp_dual {m n₁ n₂ : ℕ} (f : Euc n₁ → EReal) (g : Euc n₂ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ) (c : Euc m) (γ : ℝ) :
    admmOp f g A B c γ = drOp (admmDualF f A c) (admmDualG g B) γ (1 / 2) := by
  funext w; rw [admmOp_apply, drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply]; module

/-- For $\hat{f}, \hat{g} \in \Gamma_0$ and $\gamma > 0$, `admmOp` is $(1 / 2)$-averaged. -/
theorem isAveragedOp_admmOp {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m} {γ : ℝ}
    (hfHat : VariationalAnalysis.InGamma0 (admmDualF f A c))
    (hgHat : VariationalAnalysis.InGamma0 (admmDualG g B)) (hγ : 0 < γ) :
    IsAveragedOp (1 / 2 : ℝ) (admmOp f g A B c γ) := by
  rw [admmOp_eq_drOp_dual]; exact isAveragedOp_drOp hfHat hgHat hγ ⟨by norm_num, by norm_num⟩

/-- For $\tilde{f}, \tilde{g} \in \Gamma_0$ and $\gamma > 0$, `admmOp` is $(1 / 2)$-averaged. -/
theorem isAveragedOp_admmOp_of_primal {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m} {γ : ℝ}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) (hγ : 0 < γ) :
    IsAveragedOp (1 / 2 : ℝ) (admmOp f g A B c γ) :=
  isAveragedOp_admmOp (inGamma0_admmDualF_of_inGamma0_admmPrimalTildeF htildeF)
    (inGamma0_admmDualG_of_inGamma0_admmPrimalTildeG htildeG) hγ

/-- Primal reduction of ADMM (`\eqref{eq:FADMMprimal}`): with $\rho = \gamma^{-1}$,
$\gamma^{-1} F_{ADMM}(\gamma w) = F_{DR}^{\tilde{f}, \tilde{g}, \gamma^{-1}, 1/2}(w)$. -/
theorem admmOp_eq_smul_drOp_primal {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m} {γ : ℝ}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) (hγ : 0 < γ) (w : Euc m) :
    γ⁻¹ • admmOp f g A B c γ (γ • w) =
      drOp (admmPrimalTildeF f A c) (admmPrimalTildeG g B) γ⁻¹ (1 / 2) w := by
  have hf_conj := reflectOp_fenchelConjugate htildeF (inv_pos.2 hγ) w
  rw [← admmDualF_eq_fenchelConjugate_admmPrimalTildeF, inv_inv] at hf_conj
  have hrefF : reflectOp (admmDualF f A c) γ (γ • w) =
      -γ • reflectOp (admmPrimalTildeF f A c) γ⁻¹ w := by
    simpa [smul_smul, hγ.ne'] using (congrArg ((-γ) • ·) hf_conj).symm
  set u := reflectOp (admmPrimalTildeF f A c) γ⁻¹ w
  have hg_conj := reflectOp_fenchelConjugate_neg htildeG (inv_pos.2 hγ) u
  have hdualG : (fun z ↦ TauCeti.fenchelConjugate (innerₗ (Euc m))
      (admmPrimalTildeG g B) (-z)) = admmDualG g B := by
    funext z; simp only [← admmDualG_neg_eq_fenchelConjugate_admmPrimalTildeG, neg_neg]
  rw [hdualG, inv_inv] at hg_conj
  have hrefG : reflectOp (admmDualG g B) γ (-γ • u) =
      γ • reflectOp (admmPrimalTildeG g B) γ⁻¹ u := by
    simpa [smul_smul, hγ.ne'] using (congrArg (γ • ·) hg_conj).symm
  rw [admmOp_eq_drOp_dual, drOp_apply, prOp_apply, hrefF, hrefG, drOp_apply, prOp_apply]
  simp only [smul_add, smul_smul]; congr 1 <;> · congr 1; field_simp [hγ.ne']

/-- Scaled fixed-point correspondence between ADMM and primal Douglas--Rachford:
$w \in \mathcal{F}_{F_{ADMM}} \iff \gamma^{-1} w \in
\mathcal{F}_{F_{DR}^{\tilde{f}, \tilde{g}, \gamma^{-1}, 1/2}}$. -/
theorem fixSet_admmOp_eq_smul_fixSet_drOp_primal {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal}
    {g : Euc n₂ → EReal} {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Euc m} {γ : ℝ} (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) (hγ : 0 < γ) (w : Euc m) :
    w ∈ fixSet (admmOp f g A B c γ) ↔
      γ⁻¹ • w ∈ fixSet (drOp (admmPrimalTildeF f A c) (admmPrimalTildeG g B) γ⁻¹ (1 / 2)) := by
  have heq := admmOp_eq_smul_drOp_primal htildeF htildeG hγ (γ⁻¹ • w)
  rw [smul_inv_smul₀ hγ.ne'] at heq; simp only [mem_fixSet_iff, ← heq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective (Euc m) (inv_ne_zero hγ.ne') h⟩

/-- For $A = -I$ and $c = 0$, the primal infimal projection $\tilde{f}$ reduces to $f$. -/
@[simp]
theorem admmPrimalTildeF_neg_one_zero {n : ℕ} (f : Euc n → EReal) :
    admmPrimalTildeF f (-1 : Matrix (Fin n) (Fin n) ℝ) 0 = f := by
  ext w; rw [admmPrimalTildeF_def]
  simp only [show ∀ x : Euc n, (0 : Euc n) - (-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x
    from fun x ↦ by simp [Matrix.toEuclideanLin]]
  exact le_antisymm (iInf_le_of_le w (iInf_le _ rfl))
    (le_iInf fun x ↦ le_iInf fun hx ↦ hx ▸ le_rfl)

/-- For $B = I$, the primal infimal projection $\tilde{g}$ reduces to $g$. -/
@[simp]
theorem admmPrimalTildeG_one {n : ℕ} (g : Euc n → EReal) :
    admmPrimalTildeG g (1 : Matrix (Fin n) (Fin n) ℝ) = g := by
  ext w; rw [admmPrimalTildeG_def]
  simp only [show ∀ y : Euc n, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y = y
    from fun y ↦ by simp [Matrix.toEuclideanLin]]
  exact le_antisymm (iInf_le_of_le w (iInf_le _ rfl))
    (le_iInf fun y ↦ le_iInf fun hy ↦ hy ▸ le_rfl)

/-- Specialization `\eqref{eq.simpleadmm}`: ADMM on $\min f(x) + g(y)$ subject to
$-x + y = 0$ reduces to Douglas--Rachford on $f + g$ with $\rho = \gamma^{-1}$. -/
theorem admmOp_simple_eq_smul_drOp {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {γ : ℝ} (hγ : 0 < γ) (w : Euc n) :
    γ⁻¹ • admmOp f g (-1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 γ
        (γ • w) = drOp f g γ⁻¹ (1 / 2) w := by
  have h := admmOp_eq_smul_drOp_primal (A := (-1 : Matrix (Fin n) (Fin n) ℝ)) (c := 0)
    (B := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simpa using hf) (by simpa using hg) hγ w
  simpa using h

/-! ### Fixed Points and Optimality Conditions -/

/-- Proximal-point fixed points, subdifferential form (`\label{lem:fix.p.opt.con}`, item (1)):
$\mathcal{F}_{F_P} = \{x \in \mathbb{R}^n : 0 \in \partial f(x)\}$. -/
theorem fixSet_proxOp_eq_zero_mem_subdifferential {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) :
    fixSet (proxOp f γ) =
      {x : Euc n | (0 : Euc n) ∈ TauCeti.subdifferential (innerₗ (Euc n)) f x} := by
  ext x; rw [mem_fixSet_iff, proxOp_apply_of_pos f hγ]
  exact VariationalAnalysis.proximalOp_eq_self_iff_zero_mem_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (nnreal_pos hγ)

/-- Proximal-point fixed points, optimality form (`\label{lem:fix.p.opt.con}`, item (1)):
$\mathcal{F}_{F_P} = \arg\min_{x \in \mathbb{R}^n} f(x)$. -/
theorem fixSet_proxOp_eq_isMinOn {n : ℕ} {f : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) :
    fixSet (proxOp f γ) = {x : Euc n | IsMinOn f Set.univ x} := by
  ext x; rw [mem_fixSet_iff, proxOp_apply_of_pos f hγ]
  exact VariationalAnalysis.proximalOp_eq_self_iff_isMinOn
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (nnreal_pos hγ)

/-- Douglas--Rachford vs. Peaceman--Rachford fixed points (`\label{lem:fix.p.opt.con}`, item (2)):
$\mathcal{F}_{F_{DR}} = \mathcal{F}_{F_{PR}}$. -/
theorem fixSet_drOp_eq_fixSet_prOp {n : ℕ} (f g : Euc n → EReal) (γ : ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : fixSet (drOp f g γ α) = fixSet (prOp f g γ) :=
  fixSet_eq_of_isAveragedOp hα (drOp_apply f g γ α)

/-- Exact subgradient characterization of $\mathcal{F}_{F_{DR}}$:
$y \in \mathcal{F}_{F_{DR}} \iff -\gamma^{-1}(y - \mathrm{prox}_{\gamma f}(y)) \in
\partial g(\mathrm{prox}_{\gamma f}(y))$. -/
theorem mem_fixSet_drOp_iff {n : ℕ} (f : Euc n → EReal) {g : Euc n → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (y : Euc n) :
    y ∈ fixSet (drOp f g γ α) ↔ -(γ⁻¹ • (y - proxOp f γ y)) ∈
      TauCeti.subdifferential (innerₗ (Euc n)) g (proxOp f γ y) := by
  rw [fixSet_drOp_eq_fixSet_prOp f g γ hα, mem_fixSet_iff, prOp_apply, eq_comm,
    reflectOp_eq_iff_mem_subdifferential hg hγ,
    show (1 / 2 : ℝ) • (reflectOp f γ y + y) = proxOp f γ y by
      rw [add_comm, proxOp_eq_half_add_reflectOp],
    show (1 / (2 * γ)) • (reflectOp f γ y - y) = -(γ⁻¹ • (y - proxOp f γ y)) by
      rw [reflectOp_apply, show (2 : ℝ) • proxOp f γ y - y - y =
        -((2 : ℝ) • (y - proxOp f γ y)) by module, smul_neg, smul_smul,
        show (1 / (2 * γ)) * 2 = γ⁻¹ by field_simp [hγ.ne']]]

/-- Forward subdifferential inclusion for DR fixed points (`\label{lem:fix.p.opt.con}`, item (2)):
$\mathcal{F}_{F_{DR}} \subseteq \{y \in \mathbb{R}^n :
0 \in \partial f(\mathrm{prox}_{\gamma f}(y)) + \partial g(\mathrm{prox}_{\gamma f}(y))\}$. -/
theorem fixSet_drOp_subset_zero_mem_subdifferential_sum {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    fixSet (drOp f g γ α) ⊆ {y : Euc n | (0 : Euc n) ∈
      TauCeti.subdifferential (innerₗ (Euc n)) f (proxOp f γ y) +
        TauCeti.subdifferential (innerₗ (Euc n)) g (proxOp f γ y)} := by
  intro y hy; rw [mem_fixSet_drOp_iff f hg hγ hα] at hy
  exact ⟨_, smul_sub_proxOp_mem_subdifferential hf hγ y, _, hy, add_neg_cancel _⟩

/-- DR fixed-point equality under singleton subdifferentials of $f$ (`\label{lem:fix.p.opt.con}`,
item (2)): $\mathcal{F}_{F_{DR}} = \{y \in \mathbb{R}^n :
0 \in \partial f(\mathrm{prox}_{\gamma f}(y)) + \partial g(\mathrm{prox}_{\gamma f}(y))\}$. -/
theorem fixSet_drOp_eq_zero_mem_subdifferential_sum {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hf_single : ∀ p : Euc n, (TauCeti.subdifferential (innerₗ (Euc n)) f p).Subsingleton)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    fixSet (drOp f g γ α) = {y : Euc n | (0 : Euc n) ∈
      TauCeti.subdifferential (innerₗ (Euc n)) f (proxOp f γ y) +
        TauCeti.subdifferential (innerₗ (Euc n)) g (proxOp f γ y)} := by
  refine Subset.antisymm (fixSet_drOp_subset_zero_mem_subdifferential_sum hf hg hγ hα) ?_
  rintro y ⟨u, hu, v, hv, huv⟩; rw [mem_fixSet_drOp_iff f hg hγ hα]
  rw [hf_single (proxOp f γ y) hu (smul_sub_proxOp_mem_subdifferential hf hγ y)] at huv
  rw [← eq_neg_of_add_eq_zero_right huv]; exact hv

/-- Nonsmooth counterexample to the reverse inclusion of `\eqref{eq:DRtoopt}`
(`\label{lem:fix.p.opt.con}`, item (2)): $f(x) = \|x\|$, $g = 0$ on $\mathbb{R}^1$, $y = 1$
satisfies $0 \in \partial f(\mathrm{prox}_f(y)) + \partial g(\mathrm{prox}_f(y))$, yet
$y \notin \mathcal{F}_{F_{DR}} = \mathcal{F}_{F_{PR}}$. -/
theorem exists_not_mem_fixSet_drOp_of_zero_mem_subdifferential_sum :
    let f : Euc 1 → EReal := fun z ↦ (‖z‖ : EReal)
    let g : Euc 1 → EReal := fun _ ↦ 0
    let y : Euc 1 := WithLp.toLp 2 ![1]
    VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      (0 : Euc 1) ∈ TauCeti.subdifferential (innerₗ (Euc 1)) f (proxOp f 1 y) +
        TauCeti.subdifferential (innerₗ (Euc 1)) g (proxOp f 1 y) ∧
      y ∉ fixSet (drOp f g 1 (1 / 2)) := by
  dsimp only
  let f : Euc 1 → EReal := fun z ↦ (‖z‖ : EReal)
  let g : Euc 1 → EReal := fun _ ↦ 0
  let y : Euc 1 := WithLp.toLp 2 ![1]
  have hf_epi : Convex ℝ {p : Euc 1 × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    convert (convexOn_univ_norm (E := Euc 1)).convex_epigraph using 1
    ext ⟨z, r⟩; simp [f, EReal.coe_le_coe_iff]
  have hf : VariationalAnalysis.InGamma0 f :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, hf_epi⟩
  have hg : VariationalAnalysis.InGamma0 g := by
    rw [show g = VariationalAnalysis.charIndicator Set.univ from funext fun _ ↦ by simp [g]]
    exact VariationalAnalysis.inGamma0_charIndicator_iff.mpr
      ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩
  have hy_norm : ‖y‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [y]
  have hprox_f : proxOp f 1 y = 0 := by
    rw [proxOp_apply_of_pos f zero_lt_one]
    exact VariationalAnalysis.proximalOp_norm_of_norm_le zero_lt_one (by norm_num [hy_norm])
  have h0_sub {φ : Euc 1 → EReal} (hφ0 : φ 0 = 0) (hφ : ∀ z, (0 : EReal) ≤ φ z) :
      (0 : Euc 1) ∈ TauCeti.subdifferential (innerₗ (Euc 1)) φ 0 :=
    (TauCeti.mem_subdifferential_iff _).2
      ⟨by simp [hφ0], by simp [hφ0], fun z ↦ by simpa [hφ0] using hφ z⟩
  have h0f := h0_sub (φ := f) (by simp [f]) (fun z ↦ EReal.coe_nonneg.2 (norm_nonneg z))
  have h0g := h0_sub (φ := g) rfl (fun _ ↦ le_rfl)
  have hprox_g (u : Euc 1) : proxOp g 1 u = u := Eq.symm <|
    (proxOp_eq_iff_mem_subdifferential hg zero_lt_one).2 <| by
      simpa [sub_self, smul_zero] using h0g
  have hdr : drOp f g 1 (1 / 2) y = 0 := by
    rw [drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply, hprox_f, hprox_g]; module
  refine ⟨hf, hg, by rw [hprox_f]; exact ⟨0, h0f, 0, h0g, add_zero 0⟩, fun h ↦ ?_⟩
  rw [mem_fixSet_iff, hdr] at h
  have hn := congrArg norm h.symm; rw [hy_norm, norm_zero] at hn; norm_num at hn

/-- Exact primal-subdifferential image (`\label{lem:fix.p.opt.con}`, item 2):
$\mathrm{prox}_{\gamma f}(\mathcal{F}_{F_{DR}}) =
\{x \in \mathbb{R}^n : 0 \in \partial f(x) + \partial g(x)\}$. -/
theorem proxOp_image_fixSet_drOp_eq_zero_mem_subdifferential_sum {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    proxOp f γ '' fixSet (drOp f g γ α) = {x : Euc n | (0 : Euc n) ∈
      TauCeti.subdifferential (innerₗ (Euc n)) f x +
        TauCeti.subdifferential (innerₗ (Euc n)) g x} := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact fixSet_drOp_subset_zero_mem_subdifferential_sum hf hg hγ hα hy
  · rintro ⟨u, hu, v, hv, huv⟩
    set y : Euc n := x + γ • u
    have hsub : γ⁻¹ • (y - x) = u := by
      dsimp only [y]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
    have hpx : x = proxOp f γ y := (proxOp_eq_iff_mem_subdifferential hf hγ).2 (by rwa [hsub])
    exact ⟨y, by rwa [mem_fixSet_drOp_iff f hg hγ hα, ← hpx, hsub,
      ← eq_neg_of_add_eq_zero_right huv], hpx.symm⟩

/-- Every DR fixed point yields a minimizer of $f + g$ via $\mathrm{prox}_{\gamma f}$:
$\mathrm{prox}_{\gamma f}(\mathcal{F}_{F_{DR}}) \subseteq \arg\min (f + g)$. -/
theorem proxOp_image_fixSet_drOp_subset_isMinOn_add {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    proxOp f γ '' fixSet (drOp f g γ α) ⊆
      {x : Euc n | IsMinOn (fun z ↦ f z + g z) Set.univ x} := by
  rw [proxOp_image_fixSet_drOp_eq_zero_mem_subdifferential_sum hf hg hγ hα]; intro x hx
  have hsub := TauCeti.subdifferential_add_subset (innerₗ (Euc n)) f g x hx
  rw [TauCeti.mem_subdifferential_iff] at hsub
  rw [mem_ofPred_eq, isMinOn_univ_iff]; exact fun z ↦ by simpa using hsub.2.2 z

private lemma setOf_isMinOn_add_eq_zero_mem_subdifferential_sum {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hqual : ∃ x₀ : Euc n, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ (M : EReal)) :
    {x : Euc n | IsMinOn (fun z ↦ f z + g z) Set.univ x} = {x : Euc n | (0 : Euc n) ∈
      TauCeti.subdifferential (innerₗ (Euc n)) f x +
        TauCeti.subdifferential (innerₗ (Euc n)) g x} := by
  have ⟨x₀, hfx₀, hgx₀, _⟩ := hqual
  have hfg := hf.add_of_exists_ne_top hg ⟨x₀, hfx₀, hgx₀⟩
  ext x; rw [mem_ofPred_eq, mem_ofPred_eq,
    ← VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc n))
      hfg.isProperPotential,
    ← TauCeti.subdifferential_innerₗ_add_eq hf.convex_epigraph hg.convex_epigraph
      hf.ne_bot hg.ne_bot hqual x]; rfl

/-- DR fixed-point optimality characterization (`\label{lem:fix.p.opt.con}`, item (2)) under
Rockafellar qualification: $\arg\min (f + g) = \mathrm{prox}_{\gamma f}(\mathcal{F}_{F_{DR}})$. -/
theorem proxOp_image_fixSet_drOp_eq_isMinOn_add {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hqual : ∃ x₀ : Euc n, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ (M : EReal))
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {x : Euc n | IsMinOn (fun z ↦ f z + g z) Set.univ x} =
      proxOp f γ '' fixSet (drOp f g γ α) := by
  rw [proxOp_image_fixSet_drOp_eq_zero_mem_subdifferential_sum hf hg hγ hα]
  exact setOf_isMinOn_add_eq_zero_mem_subdifferential_sum hf hg hqual

/-- Symmetric Rockafellar-qualified optimality characterization for DR when $f$ is locally
bounded above near a point of $\mathrm{dom}(f) \cap \mathrm{dom}(g)$. -/
theorem proxOp_image_fixSet_drOp_eq_isMinOn_add_of_qual_left {n : ℕ} {f g : Euc n → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hqual : ∃ x₀ : Euc n, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f w ≤ (M : EReal))
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {x : Euc n | IsMinOn (fun z ↦ f z + g z) Set.univ x} =
      proxOp f γ '' fixSet (drOp f g γ α) := by
  obtain ⟨x₀, hfx₀, hgx₀, M, hM⟩ := hqual
  have heq := setOf_isMinOn_add_eq_zero_mem_subdifferential_sum hg hf ⟨x₀, hgx₀, hfx₀, M, hM⟩
  have hcomm : (fun z ↦ f z + g z) = fun z ↦ g z + f z := funext fun z ↦ add_comm _ _
  rw [proxOp_image_fixSet_drOp_eq_zero_mem_subdifferential_sum hf hg hγ hα, hcomm, heq]
  ext x; simp only [mem_ofPred_eq, add_comm]

/-- Exact subgradient characterization of $\mathcal{F}_{F_{ADMM}}$:
$w \in \mathcal{F}_{F_{ADMM}} \iff -(w - \gamma z) \in \partial \tilde{g}(z)$ where
$z = \mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w)$. -/
theorem mem_fixSet_admmOp_iff {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m} {γ : ℝ}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) (hγ : 0 < γ) (w : Euc m) :
    w ∈ fixSet (admmOp f g A B c γ) ↔
      -(w - γ • proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)) ∈
        TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeG g B)
          (proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)) := by
  rw [fixSet_admmOp_eq_smul_fixSet_drOp_primal htildeF htildeG hγ w,
    mem_fixSet_drOp_iff (admmPrimalTildeF f A c) htildeG (inv_pos.2 hγ)
      ⟨by norm_num, by norm_num⟩,
    show (γ⁻¹)⁻¹ • (γ⁻¹ • w - proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)) =
      w - γ • proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w) by
      rw [inv_inv, smul_sub, smul_inv_smul₀ hγ.ne']]

/-- Forward subdifferential inclusion for ADMM fixed points (`\label{lem:fix.p.opt.con}`,
item (3)): every $w \in \mathcal{F}_{F_{ADMM}}$ satisfies $0 \in \partial \tilde{f}(z) +
\partial \tilde{g}(z)$ at $z = \mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w)$. -/
theorem fixSet_admmOp_subset_zero_mem_subdifferential_sum {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal}
    {g : Euc n₂ → EReal} {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Euc m} {γ : ℝ} (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) (hγ : 0 < γ) :
    fixSet (admmOp f g A B c γ) ⊆ {w : Euc m |
      let z := proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)
      (0 : Euc m) ∈ TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeF f A c) z +
        TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeG g B) z} := fun w hw ↦
  fixSet_drOp_subset_zero_mem_subdifferential_sum htildeF htildeG (inv_pos.2 hγ)
    ⟨by norm_num, by norm_num⟩
    ((fixSet_admmOp_eq_smul_fixSet_drOp_primal htildeF htildeG hγ w).1 hw)

/-- ADMM fixed-point equality under singleton subdifferentials of $\tilde{f}$
(`\label{lem:fix.p.opt.con}`, item (3)): $\mathcal{F}_{F_{ADMM}} = \{w \in \mathbb{R}^m :
0 \in \partial \tilde{f}(z) + \partial \tilde{g}(z)\}$ with
$z = \mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w)$. -/
theorem fixSet_admmOp_eq_zero_mem_subdifferential_sum {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal}
    {g : Euc n₂ → EReal} {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Euc m} {γ : ℝ} (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B))
    (htildeF_single : ∀ z : Euc m,
      (TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeF f A c) z).Subsingleton)
    (hγ : 0 < γ) :
    fixSet (admmOp f g A B c γ) = {w : Euc m |
      let z := proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)
      (0 : Euc m) ∈ TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeF f A c) z +
        TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeG g B) z} := by
  ext w; rw [fixSet_admmOp_eq_smul_fixSet_drOp_primal htildeF htildeG hγ w,
    fixSet_drOp_eq_zero_mem_subdifferential_sum htildeF htildeG htildeF_single (inv_pos.2 hγ)
      ⟨by norm_num, by norm_num⟩]; rfl

/-- Exact scaled proximal image of $\mathcal{F}_{F_{ADMM}}$:
$\{\mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w) : w \in \mathcal{F}_{F_{ADMM}}\} =
\{z \in \mathbb{R}^m : 0 \in \partial \tilde{f}(z) + \partial \tilde{g}(z)\}$. -/
theorem scaled_proxOp_image_fixSet_admmOp_eq_zero_mem_subdifferential_sum {m n₁ n₂ : ℕ}
    {f : Euc n₁ → EReal} {g : Euc n₂ → EReal} {A : Matrix (Fin m) (Fin n₁) ℝ}
    {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m} {γ : ℝ}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) (hγ : 0 < γ) :
    (fun w ↦ proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)) '' fixSet (admmOp f g A B c γ) =
      {z : Euc m | (0 : Euc m) ∈
        TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeF f A c) z +
          TauCeti.subdifferential (innerₗ (Euc m)) (admmPrimalTildeG g B) z} := by
  ext z; rw [← proxOp_image_fixSet_drOp_eq_zero_mem_subdifferential_sum htildeF htildeG
    (inv_pos.2 hγ) (α := 1 / 2) ⟨by norm_num, by norm_num⟩]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ⟨γ⁻¹ • w, (fixSet_admmOp_eq_smul_fixSet_drOp_primal
    htildeF htildeG hγ w).1 hw, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨γ • u, ?_, by simpa [hγ.ne'] using h⟩⟩
  rwa [fixSet_admmOp_eq_smul_fixSet_drOp_primal htildeF htildeG hγ, inv_smul_smul₀ hγ.ne']

private lemma admmPrimalTildeF_eq_of_isMinOn {m n₁ : ℕ} {f : Euc n₁ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {c z : Euc m} {xHat : Euc n₁}
    (hx : c - A.toEuclideanLin xHat = z)
    (hmin : IsMinOn f {x : Euc n₁ | c - A.toEuclideanLin x = z} xHat) :
    admmPrimalTildeF f A c z = f xHat :=
  le_antisymm (admmPrimalTildeF_le f A c hx)
    (by rw [admmPrimalTildeF_def]; exact le_iInf fun _ ↦ le_iInf fun h ↦ hmin h)

private lemma admmPrimalTildeG_eq_of_isMinOn {m n₂ : ℕ} {g : Euc n₂ → EReal}
    {B : Matrix (Fin m) (Fin n₂) ℝ} {z : Euc m} {yHat : Euc n₂}
    (hy : B.toEuclideanLin yHat = z)
    (hmin : IsMinOn g {y : Euc n₂ | B.toEuclideanLin y = z} yHat) :
    admmPrimalTildeG g B z = g yHat :=
  le_antisymm (admmPrimalTildeG_le g B hy)
    (by rw [admmPrimalTildeG_def]; exact le_iInf fun _ ↦ le_iInf fun h ↦ hmin h)

/-- Forward optimality from ADMM fixed points (`\label{lem:fix.p.opt.con}`, item (3)): any ADMM
fixed point $w$ and fiber minimizers $\hat{x}, \hat{y}$ at
$z = \mathrm{prox}_{\gamma^{-1} \tilde{f}}(\gamma^{-1} w)$
solve $\min_{Ax + By = c} f(x) + g(y)$. -/
theorem isMinOn_admm_of_mem_fixSet {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal} {g : Euc n₂ → EReal}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m} {γ : ℝ}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B)) (hγ : 0 < γ)
    {w : Euc m} (hw : w ∈ fixSet (admmOp f g A B c γ)) {xHat : Euc n₁} {yHat : Euc n₂}
    (hx_eq : c - A.toEuclideanLin xHat = proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w))
    (hx_min : IsMinOn f {x : Euc n₁ | c - A.toEuclideanLin x =
      proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)} xHat)
    (hy_eq : B.toEuclideanLin yHat = proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w))
    (hy_min : IsMinOn g {y : Euc n₂ | B.toEuclideanLin y =
      proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)} yHat) :
    A.toEuclideanLin xHat + B.toEuclideanLin yHat = c ∧
      IsMinOn (fun q : Euc n₁ × Euc n₂ ↦ f q.1 + g q.2)
        {q : Euc n₁ × Euc n₂ | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c}
        (xHat, yHat) := by
  set z := proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)
  refine ⟨by rw [hy_eq, ← hx_eq]; abel, ?_⟩
  have h0 := TauCeti.subdifferential_add_subset (innerₗ (Euc m)) (admmPrimalTildeF f A c)
    (admmPrimalTildeG g B) z
    (fixSet_admmOp_subset_zero_mem_subdifferential_sum htildeF htildeG hγ hw)
  rw [TauCeti.mem_subdifferential_iff] at h0
  rw [isMinOn_iff]; rintro ⟨x', y'⟩ hxy'; rw [mem_ofPred_eq] at hxy'
  calc f xHat + g yHat
      = admmPrimalTildeF f A c z + admmPrimalTildeG g B z := by
        rw [admmPrimalTildeF_eq_of_isMinOn hx_eq hx_min,
          admmPrimalTildeG_eq_of_isMinOn hy_eq hy_min]
    _ ≤ admmPrimalTildeF f A c (B.toEuclideanLin y') +
          admmPrimalTildeG g B (B.toEuclideanLin y') :=
        by simpa using h0.2.2 (B.toEuclideanLin y')
    _ ≤ f x' + g y' := add_le_add (admmPrimalTildeF_le f A c (by rw [← hxy']; abel))
        (admmPrimalTildeG_le g B rfl)

private lemma ereal_le_of_add_le_add_right {a b c : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    (hb_bot : b ≠ ⊥) (hc_top : c ≠ ⊤) (hc_bot : c ≠ ⊥) (hle : a + c ≤ b + c) : a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb_top; · exact le_top
  rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_toReal hc_top hc_bot, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot, EReal.coe_le_coe_iff]
  linarith

/-- ADMM fixed-point optimality characterization (`\label{lem:fix.p.opt.con}`, item (3)) under
Rockafellar qualification for $(\tilde{f}, \tilde{g})$: constrained optimal solutions of
$\min_{Ax + By = c} f(x) + g(y)$ coincide with fiber minimizers over fixed points of
$F_{ADMM}$. -/
theorem admm_opt_eq_of_fixSet_admmOp {m n₁ n₂ : ℕ} {f : Euc n₁ → EReal}
    {g : Euc n₂ → EReal} {A : Matrix (Fin m) (Fin n₁) ℝ}
    {B : Matrix (Fin m) (Fin n₂) ℝ} {c : Euc m} {γ : ℝ}
    (htildeF : VariationalAnalysis.InGamma0 (admmPrimalTildeF f A c))
    (htildeG : VariationalAnalysis.InGamma0 (admmPrimalTildeG g B))
    (hqual : ∃ z₀ : Euc m, admmPrimalTildeF f A c z₀ ≠ ⊤ ∧ admmPrimalTildeG g B z₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, admmPrimalTildeG g B w ≤ (M : EReal))
    (hγ : 0 < γ) :
    {p : Euc n₁ × Euc n₂ | A.toEuclideanLin p.1 + B.toEuclideanLin p.2 = c ∧
      IsMinOn (fun q : Euc n₁ × Euc n₂ ↦ f q.1 + g q.2)
        {q : Euc n₁ × Euc n₂ | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c} p} =
      {p : Euc n₁ × Euc n₂ | ∃ w ∈ fixSet (admmOp f g A B c γ),
        let z := proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)
        c - A.toEuclideanLin p.1 = z ∧
          IsMinOn f {x : Euc n₁ | c - A.toEuclideanLin x = z} p.1 ∧
          B.toEuclideanLin p.2 = z ∧ IsMinOn g {y : Euc n₂ | B.toEuclideanLin y = z} p.2} := by
  ext ⟨xStar, yStar⟩
  refine ⟨?_, fun ⟨w, hw, hxz, hx_min, hyz, hy_min⟩ ↦
    isMinOn_admm_of_mem_fixSet htildeF htildeG hγ hw hxz hx_min hyz hy_min⟩
  rintro ⟨hfeas, hmin⟩
  have ⟨z₀, hz₀F, hz₀G, _⟩ := hqual
  have hf_bot (x : Euc n₁) : f x ≠ ⊥ := fun h ↦
    htildeF.ne_bot _ (le_bot_iff.mp <| h ▸ admmPrimalTildeF_le f A c rfl)
  have hg_bot (y : Euc n₂) : g y ≠ ⊥ := fun h ↦
    htildeG.ne_bot _ (le_bot_iff.mp <| h ▸ admmPrimalTildeG_le g B rfl)
  have ⟨x₀, hx₀_eq, hx₀_top⟩ : ∃ x₀, c - A.toEuclideanLin x₀ = z₀ ∧ f x₀ ≠ ⊤ := by
    have hlt := lt_top_iff_ne_top.mpr hz₀F; rw [admmPrimalTildeF_def, iInf_lt_iff] at hlt
    rcases hlt with ⟨x₀, hx₀⟩; rw [iInf_lt_iff] at hx₀; exact ⟨x₀, hx₀.1, hx₀.2.ne⟩
  have ⟨y₀, hy₀_eq, hy₀_top⟩ : ∃ y₀, B.toEuclideanLin y₀ = z₀ ∧ g y₀ ≠ ⊤ := by
    have hlt := lt_top_iff_ne_top.mpr hz₀G; rw [admmPrimalTildeG_def, iInf_lt_iff] at hlt
    rcases hlt with ⟨y₀, hy₀⟩; rw [iInf_lt_iff] at hy₀; exact ⟨y₀, hy₀.1, hy₀.2.ne⟩
  have hfeas₀ : (x₀, y₀) ∈
      {q : Euc n₁ × Euc n₂ | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c} := by
    rw [mem_ofPred_eq, hy₀_eq, ← hx₀_eq]; abel
  have hsum_top : f xStar + g yStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hx₀_top hy₀_top) (hmin hfeas₀)
  have hfx_top : f xStar ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.top_add_of_ne_bot (hg_bot yStar))
  have hgy_top : g yStar ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.add_top_of_ne_bot (hf_bot xStar))
  set z : Euc m := B.toEuclideanLin yStar
  have hxz : c - A.toEuclideanLin xStar = z := by dsimp only [z]; rw [← hfeas]; abel
  have hx_min : IsMinOn f {x : Euc n₁ | c - A.toEuclideanLin x = z} xStar := by
    rw [isMinOn_iff]; intro x hx; rw [mem_ofPred_eq] at hx
    have hfx : (x, yStar) ∈ {q | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c} := by
      rw [mem_ofPred_eq]; change A.toEuclideanLin x + z = c; rw [← hx]; abel
    exact ereal_le_of_add_le_add_right hfx_top (hf_bot xStar) (hf_bot x) hgy_top (hg_bot yStar)
      (hmin hfx)
  have hy_min : IsMinOn g {y : Euc n₂ | B.toEuclideanLin y = z} yStar := by
    rw [isMinOn_iff]; intro y hy; rw [mem_ofPred_eq] at hy
    have hfy : (xStar, y) ∈ {q | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c} := by
      rw [mem_ofPred_eq]; change A.toEuclideanLin xStar + B.toEuclideanLin y = c; rw [hy, ← hxz]
      abel
    exact ereal_le_of_add_le_add_right hgy_top (hg_bot yStar) (hg_bot y) hfx_top (hf_bot xStar)
      (by simpa [add_comm] using hmin hfy)
  have hz_min :
      IsMinOn (fun u ↦ admmPrimalTildeF f A c u + admmPrimalTildeG g B u) Set.univ z := by
    rw [isMinOn_univ_iff]; intro u
    rw [admmPrimalTildeF_eq_of_isMinOn hxz hx_min, admmPrimalTildeG_eq_of_isMinOn rfl hy_min]
    set s : ℝ := (f xStar).toReal + (g yStar).toReal
    have hs_eq : f xStar + g yStar = (s : EReal) := by
      rw [← EReal.coe_toReal hfx_top (hf_bot xStar),
        ← EReal.coe_toReal hgy_top (hg_bot yStar), ← EReal.coe_add]
    rw [hs_eq]
    have hpair (y : Euc n₂) (hy : B.toEuclideanLin y = u) :
        (s : EReal) ≤ admmPrimalTildeF f A c u + g y := by
      rcases eq_or_ne (g y) ⊤ with hyt | hyt
      · rw [hyt, EReal.add_top_of_ne_bot (htildeF.ne_bot u)]; exact le_top
      set r : ℝ := (g y).toReal
      have hr_eq : g y = (r : EReal) := (EReal.coe_toReal hyt (hg_bot y)).symm
      rw [hr_eq, coe_le_ereal_add_coe_iff, admmPrimalTildeF_def]
      refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
      have hxy : (x, y) ∈ {q | A.toEuclideanLin q.1 + B.toEuclideanLin q.2 = c} := by
        rw [mem_ofPred_eq]; change A.toEuclideanLin x + B.toEuclideanLin y = c
        rw [hy, ← hx]; abel
      have hle_xy : f xStar + g yStar ≤ f x + g y := hmin hxy
      rwa [hs_eq, hr_eq, coe_le_ereal_add_coe_iff] at hle_xy
    rcases eq_or_ne (admmPrimalTildeF f A c u) ⊤ with hu_top | hu_top
    · rw [hu_top, EReal.top_add_of_ne_bot (htildeG.ne_bot u)]; exact le_top
    set t : ℝ := (admmPrimalTildeF f A c u).toReal
    have ht_eq : admmPrimalTildeF f A c u = (t : EReal) :=
      (EReal.coe_toReal hu_top (htildeF.ne_bot u)).symm
    rw [ht_eq, add_comm, coe_le_ereal_add_coe_iff, admmPrimalTildeG_def]
    refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    have hpy := hpair y hy; rwa [ht_eq, add_comm, coe_le_ereal_add_coe_iff] at hpy
  have htildeFG := htildeF.add_of_exists_ne_top htildeG ⟨z₀, hz₀F, hz₀G⟩
  have hsum := TauCeti.subdifferential_innerₗ_add_eq htildeF.convex_epigraph
    htildeG.convex_epigraph htildeF.ne_bot htildeG.ne_bot hqual z
  have hz_mem : z ∈ (fun w ↦ proxOp (admmPrimalTildeF f A c) γ⁻¹ (γ⁻¹ • w)) ''
      fixSet (admmOp f g A B c γ) := by
    rw [scaled_proxOp_image_fixSet_admmOp_eq_zero_mem_subdifferential_sum htildeF htildeG hγ,
      mem_ofPred_eq, ← hsum]
    exact (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc m))
      htildeFG.isProperPotential).mpr hz_min
  rcases hz_mem with ⟨w, hw, hwz⟩
  exact ⟨w, hw, by dsimp only at hwz ⊢; rw [hwz]; exact ⟨hxz, hx_min, rfl, hy_min⟩⟩

/-- Proximal-gradient fixed points, subdifferential form (`\label{lem:fix.p.opt.con}`, item (5)):
$\mathcal{F}_{F_{PG}} = \{x \in \mathbb{R}^n : -\frac{\lambda}{\gamma}\nabla f(x) \in
\partial g(x)\}$. -/
theorem fixSet_pgOp_eq_neg_smul_gradient_mem_subdifferential {n : ℕ} (f : Euc n → ℝ)
    {g : Euc n → EReal} (hg : VariationalAnalysis.InGamma0 g) (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    fixSet (pgOp f g lam γ) = {x : Euc n | (-(lam / γ)) • gradient f x ∈
      TauCeti.subdifferential (innerₗ (Euc n)) g x} := by
  ext x; rw [mem_fixSet_iff, pgOp_apply, eq_comm, proxOp_eq_iff_mem_subdifferential hg hγ]
  rw [show γ⁻¹ • ((x - lam • gradient f x) - x) = (-(lam / γ)) • gradient f x by
    rw [sub_sub_cancel_left, smul_neg, smul_smul, ← neg_smul, mul_comm, div_eq_mul_inv]]; rfl

/-- Proximal-gradient fixed points, optimality form (`\label{lem:fix.p.opt.con}`, item (5)) for
$\lambda = \gamma > 0$: for convex differentiable $f$ and $g \in \Gamma_0$,
$\mathcal{F}_{F_{PG}} = \arg\min_{x \in \mathbb{R}^n} (f(x) + g(x))$. -/
theorem fixSet_pgOp_eq_isMinOn_add {n : ℕ} {f : Euc n → ℝ} {g : Euc n → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hg : VariationalAnalysis.InGamma0 g) {lam γ : ℝ} (hγ : 0 < γ) (hlam : lam = γ) :
    fixSet (pgOp f g lam γ) =
      {x : Euc n | IsMinOn (fun z ↦ (f z : EReal) + g z) Set.univ x} := by
  subst lam
  rw [fixSet_pgOp_eq_neg_smul_gradient_mem_subdifferential f hg γ hγ]
  let fE : Euc n → EReal := fun z ↦ (f z : EReal)
  have hfE_conv : Convex ℝ {p : Euc n × ℝ | fE p.1 ≤ (p.2 : EReal)} := by
    convert hf_conv.convex_epigraph using 1; ext ⟨z, r⟩; simp [fE, EReal.coe_le_coe_iff]
  have hfE_g : VariationalAnalysis.InGamma0 fE :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hf_diff.continuous).lowerSemicontinuous, hfE_conv⟩
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  have hqual : ∃ x₀ : Euc n, g x₀ ≠ ⊤ ∧ fE x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, fE w ≤ (M : EReal) :=
    ⟨x₀, hx₀, EReal.coe_ne_top _, f x₀ + 1,
      ((hf_diff x₀).continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (f x₀)))).mono
        fun w hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hfg := hfE_g.add_of_exists_ne_top hg ⟨x₀, EReal.coe_ne_top _, hx₀⟩
  have hsub_f (x : Euc n) :
      TauCeti.subdifferential (innerₗ (Euc n)) fE x = {gradient f x} := by
    ext v; rw [mem_singleton_iff]
    exact ⟨fun hv ↦ (TauCeti.gradient_toReal_eq_of_mem_subdifferential hv
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (hf_diff x)).symm, fun hv ↦ hv ▸
      TauCeti.gradient_toReal_mem_subdifferential hfE_conv (fun _ ↦ EReal.coe_ne_bot _)
        (EReal.coe_ne_top _) (hf_diff x)⟩
  ext x; rw [mem_ofPred_eq, mem_ofPred_eq, div_self hγ.ne', neg_one_smul]
  change (-gradient f x ∈ TauCeti.subdifferential (innerₗ (Euc n)) g x) ↔
    IsMinOn (fun z ↦ fE z + g z) Set.univ x
  rw [← VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ (Euc n))
    hfg.isProperPotential, show (fun z ↦ fE z + g z) = g + fE from funext fun _ ↦ add_comm _ _,
    TauCeti.subdifferential_innerₗ_add_eq hg.convex_epigraph hfE_conv hg.ne_bot
      (fun _ ↦ EReal.coe_ne_bot _) hqual x, hsub_f x]
  refine ⟨fun hx ↦ ⟨-(gradient f x), hx, gradient f x, rfl, neg_add_cancel _⟩,
    fun ⟨u, hu, _, hv, huv⟩ ↦ ?_⟩
  rw [mem_singleton_iff] at hv; rw [hv] at huv; rwa [← eq_neg_of_add_eq_zero_left huv]

/-- Gradient-projection fixed points, variational inequality form (`\label{lem:fix.p.opt.con}`,
item (6)): $\mathcal{F}_{F_{GP}} = \{x \in S : \langle \nabla f(x), y - x \rangle \ge 0
\text{ for all } y \in S\}$. -/
theorem fixSet_gpOp_eq_variationalInequality {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (f : Euc n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    fixSet (gpOp S hS_ne hS_cl hS_conv f lam) =
      {x : Euc n | x ∈ S ∧ ∀ y ∈ S, 0 ≤ ⟪gradient f x, y - x⟫_ℝ} := by
  ext x; rw [mem_fixSet_iff, gpOp_apply, projPoly_def,
    ← GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hS_ne hS_cl.isComplete
      hS_conv hlam, GameTheory.isVariationalInequalitySol_iff]; rfl

/-- Gradient-projection fixed points, optimality form (`\label{lem:fix.p.opt.con}`, item (6)):
for convex differentiable $f$ and nonempty closed convex $S$,
$\mathcal{F}_{F_{GP}} = \arg\min_{x \in S} f(x)$. -/
theorem fixSet_gpOp_eq_isMinOn {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) {f : Euc n → ℝ}
    (hf_conv : ConvexOn ℝ S f) (hf_diff : Differentiable ℝ f) {lam : ℝ} (hlam : 0 < lam) :
    fixSet (gpOp S hS_ne hS_cl hS_conv f lam) = {x : Euc n | x ∈ S ∧ IsMinOn f S x} := by
  rw [fixSet_gpOp_eq_variationalInequality hS_ne hS_cl hS_conv f hlam]
  ext x; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hxS, hvi⟩ ↦ ⟨hxS, fun y hy ↦ (le_add_of_nonneg_right (hvi y hy)).trans
    ((convexOn_iff_tangent_le_of_hasGradientAt hS_conv
      (fun z _ ↦ (hf_diff z).hasGradientAt)).mp hf_conv x hxS y hy)⟩,
    fun ⟨hxS, hmin⟩ ↦ ⟨hxS, fun y hy ↦ ?_⟩⟩
  let γ : ℝ → Euc n := fun t ↦ x + t • (y - x)
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (y - x))
    rwa [zero_add, one_smul] at h
  have hf_deriv : HasDerivAt (fun t ↦ f (γ t)) ⟪gradient f x, y - x⟫_ℝ 0 := by
    have hg := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt
    have hd := hg.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp [γ])
    rwa [innerSL_apply_apply] at hd
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (γ t) - f x)) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, y - x⟫_ℝ) := by
    simpa [γ, smul_eq_mul] using hf_deriv.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * (f (γ t) - f x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : γ t ∈ S := by
      rw [show γ t = (1 - t) • x + t • y by dsimp only [γ]; module]
      exact hS_conv hxS hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact mul_nonneg (inv_pos.2 ht.1).le (sub_nonneg.2 (hmin hmem))
  exact ge_of_tendsto hslope hev

end Papers.arxiv_2510_27540

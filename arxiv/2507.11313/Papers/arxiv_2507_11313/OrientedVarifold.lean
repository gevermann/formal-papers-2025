module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.Dual
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Papers.arxiv_2507_11313.SmoothCurve
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Oriented Varifold RKHS, Dual Inner Product, Metric Properties, and Bounds

This module formalizes Section 3 of Maignant, Conrad, and von Tycowicz (*Tree inference with
varifold distances*, arXiv:2507.11313v1) on the canonical `Mathlib` RKHS carrier
`RKHS.OfKernel` and the canonical `PaperLib` separable Gaussian product kernel
`RKHS.prodKernel (RKHS.gaussianKernel σx) (RKHS.gaussianKernel σt)`:

* The separable Gaussian varifold kernel $k((x_1, t_1), (x_2, t_2)) = k_{\sigma_x}(x_1, x_2)
  k_{\sigma_t}(t_1, t_2)$, its positive (semi-)definiteness, and the RKHS
  `VarifoldRKHS n σx σt`.
* The Bochner-integral RKHS representative `varifoldElem σx σt γ : VarifoldRKHS n σx σt` and dual
  functional `varifoldDualElem σx σt γ : StrongDual ℝ (VarifoldRKHS n σx σt)` satisfying
  $\mu_\gamma(\omega) = \langle \mu_\gamma, \omega \rangle_W$ (Equation 3).
* The dual inner product `varifoldInner` (Equations 4--5), squared norm `varifoldNormSq`, squared
  distance `varifoldDistSq`, and distance `varifoldDist` (Equation 6), proved equal to the exact
  Hilbert / dual inner product and distance on `VarifoldRKHS n σx σt`.
* Metric axioms (nonnegativity, symmetry, triangle inequality), domain additivity and
  shared-prefix cancellation (Property (i)), reparameterization invariance (Property (iii)),
  exponential upper bounds, and the diagonal lower bound
  $\|\mu_\gamma\|_{W^\ast}^2 \ge C\,\sigma_x$.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2507_11313

variable {n : ℕ}

/-! ### 1. Separable Gaussian Product Kernel and Varifold RKHS -/

/-- Gaussian radial basis kernel $k_\sigma(x, y) = \exp(-\|x - y\|^2 / \sigma^2)$ on
$\mathbb{R}^n$, realized directly as the canonical `PaperLib` kernel `RKHS.gaussianKernel`. -/
noncomputable abbrev gaussianKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  RKHS.gaussianKernel σ x y

theorem gaussianKernel_def (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x y = Real.exp (-(1 / σ ^ 2) * ‖x - y‖ ^ 2) :=
  RKHS.gaussianKernel_def σ x y

theorem gaussianKernel_eq_exp_neg_div (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel σ x y = Real.exp (- ‖x - y‖ ^ 2 / σ ^ 2) := by
  rw [gaussianKernel, RKHS.gaussianKernel_def]
  congr 1
  ring

/-- Separable product varifold kernel $k((x_1, t_1), (x_2, t_2)) =
k_{\sigma_x}(x_1, x_2)\,k_{\sigma_t}(t_1, t_2)$ on $\mathbb{R}^n \times \mathbb{R}^n$,
realized directly as `RKHS.prodKernel`. -/
noncomputable abbrev varifoldKernel (σx σt : ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ :=
  RKHS.prodKernel (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin n)) σx)
    (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin n)) σt)

theorem varifoldKernel_apply (σx σt : ℝ)
    (p q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    varifoldKernel σx σt p q = gaussianKernel σx p.1 q.1 * gaussianKernel σt p.2 q.2 :=
  RKHS.prodKernel_apply _ _ p q

theorem isPsdKernel_varifoldKernel (σx σt : ℝ) :
    RKHS.IsPsdKernel (varifoldKernel (n := n) σx σt) :=
  (RKHS.isPsdKernel_gaussianKernel σx).prod (RKHS.isPsdKernel_gaussianKernel σt)

theorem isStrictPdKernel_varifoldKernel {σx σt : ℝ} (hσx : 0 < σx) (hσt : 0 < σt) :
    RKHS.IsStrictPdKernel (varifoldKernel (n := n) σx σt) :=
  (RKHS.isStrictPdKernel_gaussianKernel hσx).prod (RKHS.isStrictPdKernel_gaussianKernel hσt)

/-- Operator-valued kernel matrix associated to `varifoldKernel` for `RKHS.OfKernel`. -/
noncomputable def varifoldOpKernel (n : ℕ) (σx σt : ℝ) :
    Matrix (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ℝ →L[ℝ] ℝ) :=
  RKHS.toOpKernel (varifoldKernel (n := n) σx σt)

theorem varifoldOpKernel_def (n : ℕ) (σx σt : ℝ) :
    varifoldOpKernel n σx σt = RKHS.toOpKernel (varifoldKernel (n := n) σx σt) := by rfl

theorem posSemidef_varifoldOpKernel (n : ℕ) (σx σt : ℝ) :
    (varifoldOpKernel n σx σt).PosSemidef :=
  (isPsdKernel_varifoldKernel (n := n) σx σt).posSemidef_toOpKernel

scoped instance instFactPosSemidefVarifoldOpKernel (n : ℕ) (σx σt : ℝ) :
    Fact (varifoldOpKernel n σx σt).PosSemidef :=
  ⟨posSemidef_varifoldOpKernel n σx σt⟩

/-- The Reproducing Kernel Hilbert Space $W$ of test functions on $\mathbb{R}^n \times \mathbb{R}^n$
generated by the separable Gaussian varifold kernel `varifoldKernel σx σt`. -/
abbrev VarifoldRKHS (n : ℕ) (σx σt : ℝ) : Type :=
  RKHS.OfKernel (varifoldOpKernel n σx σt)

private theorem gaussianKernel_nonneg (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussianKernel σ x y :=
  (RKHS.gaussianKernel_pos σ x y).le

private theorem gaussianKernel_le_exp_of_le (σ : ℝ) {x y : EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ ‖x - y‖) :
    gaussianKernel σ x y ≤ Real.exp (- B ^ 2 / σ ^ 2) := by
  rw [gaussianKernel_eq_exp_neg_div]
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

private theorem exp_le_gaussianKernel_of_le (σ : ℝ) {x y : EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hB : ‖x - y‖ ≤ B) :
    Real.exp (- B ^ 2 / σ ^ 2) ≤ gaussianKernel σ x y := by
  rw [gaussianKernel_eq_exp_neg_div]
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

private theorem continuous_gaussianKernel_uncurry (σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gaussianKernel σ p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gaussianKernel σ p.1 p.2) =
      fun p ↦ Real.exp (- ‖p.1 - p.2‖ ^ 2 / σ ^ 2) := by
    ext p; exact gaussianKernel_eq_exp_neg_div σ p.1 p.2
  rw [heq]
  exact Real.continuous_exp.comp
    ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const (σ ^ 2))

private theorem continuousOn_gaussianKernel_comp {X : Type*} [TopologicalSpace X]
    (σ : ℝ) {f g : X → EuclideanSpace ℝ (Fin n)} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ gaussianKernel σ (f x) (g x)) s :=
  (continuous_gaussianKernel_uncurry σ).comp_continuousOn (hf.prodMk hg)

private theorem continuous_varifoldKernel_uncurry (σx σt : ℝ) :
    Continuous (fun pq : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      varifoldKernel σx σt pq.1 pq.2) := by
  have heq : (fun pq : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      varifoldKernel σx σt pq.1 pq.2) =
      fun pq ↦ gaussianKernel σx pq.1.1 pq.2.1 * gaussianKernel σt pq.1.2 pq.2.2 := by
    ext pq; exact varifoldKernel_apply σx σt pq.1 pq.2
  rw [heq]
  exact ((continuous_gaussianKernel_uncurry σx).comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).mul
    ((continuous_gaussianKernel_uncurry σt).comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

private theorem continuous_varifoldOpKernel_uncurry (σx σt : ℝ) :
    Continuous (fun pq : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      RKHS.kernel (VarifoldRKHS n σx σt) pq.1 pq.2) := by
  rw [RKHS.OfKernel.kernel_ofKernel]
  have heq : (fun pq : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      varifoldOpKernel n σx σt pq.1 pq.2) =
      fun pq ↦ varifoldKernel σx σt pq.1 pq.2 • ContinuousLinearMap.id ℝ ℝ := by
    ext pq
    rw [varifoldOpKernel_def, RKHS.toOpKernel_apply]
  rw [heq]
  exact (continuous_varifoldKernel_uncurry σx σt).smul continuous_const

theorem continuous_varifoldRKHS_coe (σx σt : ℝ) (ω : VarifoldRKHS n σx σt) :
    Continuous (fun p ↦ ω p) :=
  RKHS.continuous_of_continuous_kernel (continuous_varifoldOpKernel_uncurry σx σt) ω

private theorem continuous_varifoldKerFun_one (σx σt : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kerFun (VarifoldRKHS n σx σt) p 1) := by
  have hker : Continuous (RKHS.kerFun (VarifoldRKHS n σx σt)) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun (H := VarifoldRKHS n σx σt)).mp
      (continuous_varifoldOpKernel_uncurry σx σt)
  exact (ContinuousLinearMap.apply ℝ (VarifoldRKHS n σx σt) (1 : ℝ)).continuous.comp hker

private theorem intervalIntegrable_varifoldElem_integrand (σx σt : ℝ)
    (γ : SmoothRegularCurve n) {c d : ℝ}
    (hc : c ∈ Set.Icc γ.a γ.b) (hd : d ∈ Set.Icc γ.a γ.b) :
    IntervalIntegrable
      (fun s ↦ γ.speed s •
        RKHS.kerFun (VarifoldRKHS n σx σt) (γ.toFun s, γ.unitTangentAtParam s) 1)
      volume c d := by
  have hcont : ContinuousOn
      (fun s ↦ γ.speed s •
        RKHS.kerFun (VarifoldRKHS n σx σt) (γ.toFun s, γ.unitTangentAtParam s) 1)
      (Set.Icc γ.a γ.b) :=
    γ.continuous_speed.continuousOn.smul
      ((continuous_varifoldKerFun_one σx σt).comp_continuousOn
        (γ.continuous_toFun.continuousOn.prodMk γ.continuousOn_unitTangentAtParam))
  exact (hcont.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable

/-! ### 2. Oriented Varifold Element in `VarifoldRKHS` and Its Dual $W^\ast$ -/

/-- Bochner-integral RKHS representative $\int_a^b \|\gamma'(s)\|\,
k_{(\gamma(s), \vec{t}(\gamma(s)))}\,ds \in W$ of the oriented varifold $\mu_\gamma$. -/
noncomputable def varifoldElem (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    VarifoldRKHS n σx σt :=
  ∫ s in γ.a..γ.b,
    γ.speed s • RKHS.kerFun (VarifoldRKHS n σx σt) (γ.toFun s, γ.unitTangentAtParam s) 1

theorem varifoldElem_def (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    varifoldElem σx σt γ =
      ∫ s in γ.a..γ.b,
        γ.speed s • RKHS.kerFun (VarifoldRKHS n σx σt) (γ.toFun s, γ.unitTangentAtParam s) 1 := by
  rfl

/-- Oriented varifold $\mu_\gamma \in W^\ast$ as a continuous linear functional on
`VarifoldRKHS n σx σt`, obtained via the Riesz representation of `varifoldElem`. -/
noncomputable def varifoldDualElem (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    StrongDual ℝ (VarifoldRKHS n σx σt) :=
  InnerProductSpace.toDual ℝ (VarifoldRKHS n σx σt) (varifoldElem σx σt γ)

theorem varifoldDualElem_def (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    varifoldDualElem σx σt γ =
      InnerProductSpace.toDual ℝ (VarifoldRKHS n σx σt) (varifoldElem σx σt γ) := by rfl

/-- Reproducing representation of the oriented varifold functional (Equation 3):
for every test function $\omega \in W$, $\langle \mu_\gamma, \omega \rangle_W =
\int_a^b \omega(\gamma(s), \vec{t}(\gamma(s)))\,\|\gamma'(s)\|\,ds$. -/
theorem inner_varifoldElem_eq_orientedVarifold (σx σt : ℝ) (γ : SmoothRegularCurve n)
    (ω : VarifoldRKHS n σx σt) :
    ⟪varifoldElem σx σt γ, ω⟫ = γ.orientedVarifold ω := by
  have hint := intervalIntegrable_varifoldElem_integrand σx σt γ γ.left_mem_Icc γ.right_mem_Icc
  let L : VarifoldRKHS n σx σt →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (VarifoldRKHS n σx σt) ω
  have hcomm : L (varifoldElem σx σt γ) =
      ∫ s in γ.a..γ.b,
        L (γ.speed s •
          RKHS.kerFun (VarifoldRKHS n σx σt) (γ.toFun s, γ.unitTangentAtParam s) 1) :=
    (L.intervalIntegral_comp_comm hint).symm
  rw [real_inner_comm]
  change L (varifoldElem σx σt γ) = γ.orientedVarifold ω
  rw [hcomm, SmoothRegularCurve.orientedVarifold_def]
  refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
  change ⟪ω, γ.speed s •
      RKHS.kerFun (VarifoldRKHS n σx σt) (γ.toFun s, γ.unitTangentAtParam s) 1⟫ =
    ω (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s
  rw [inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, mul_comm]

/-- Action of the dual varifold functional $\mu_\gamma \in W^\ast$ on any $\omega \in W$
(Equation 3). -/
theorem varifoldDualElem_apply (σx σt : ℝ) (γ : SmoothRegularCurve n)
    (ω : VarifoldRKHS n σx σt) :
    varifoldDualElem σx σt γ ω = γ.orientedVarifold ω := by
  rw [varifoldDualElem_def, InnerProductSpace.toDual_apply_apply,
    inner_varifoldElem_eq_orientedVarifold]

/-- Evaluation of the RKHS representative `varifoldElem` at a point $(x, t)$ equals the
oriented varifold integral of the reproducing kernel section $k_{(x, t)}$. -/
theorem varifoldElem_apply (σx σt : ℝ) (γ : SmoothRegularCurve n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    varifoldElem σx σt γ p =
      ∫ s in γ.a..γ.b, varifoldKernel σx σt (γ.toFun s, γ.unitTangentAtParam s) p * γ.speed s := by
  have h1 : varifoldElem σx σt γ p =
      ⟪varifoldElem σx σt γ, RKHS.kerFun (VarifoldRKHS n σx σt) p 1⟫ := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
  rw [h1, inner_varifoldElem_eq_orientedVarifold, SmoothRegularCurve.orientedVarifold_def]
  refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
  have hker : RKHS.kerFun (VarifoldRKHS n σx σt) p 1 (γ.toFun s, γ.unitTangentAtParam s) =
      varifoldKernel σx σt (γ.toFun s, γ.unitTangentAtParam s) p := by
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, varifoldOpKernel_def,
      RKHS.toOpKernel_apply]
    simp
  rw [hker]

/-! ### 3. Dual Inner Product, Norm, Distance, and Metric Properties (Equations 4--6) -/

/-- Dual RKHS inner product $\langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast}$ between two
smooth regular oriented curves (Equations 4--5). -/
noncomputable def varifoldInner (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) : ℝ :=
  ∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
    gaussianKernel σx (γ₁.toFun s) (γ₂.toFun u) *
      gaussianKernel σt (γ₁.unitTangentAtParam s) (γ₂.unitTangentAtParam u) *
      (γ₁.speed s * γ₂.speed u)

theorem varifoldInner_def (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldInner σx σt γ₁ γ₂ =
      ∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
        gaussianKernel σx (γ₁.toFun s) (γ₂.toFun u) *
          gaussianKernel σt (γ₁.unitTangentAtParam s) (γ₂.unitTangentAtParam u) *
          (γ₁.speed s * γ₂.speed u) := by rfl

/-- Squared varifold norm $\|\mu_\gamma\|_{W^\ast}^2$ of a smooth regular oriented curve. -/
noncomputable def varifoldNormSq (σx σt : ℝ) (γ : SmoothRegularCurve n) : ℝ :=
  varifoldInner σx σt γ γ

theorem varifoldNormSq_def (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    varifoldNormSq σx σt γ = varifoldInner σx σt γ γ := by rfl

/-- Squared varifold distance $d_{W^\ast}(\gamma_1, \gamma_2)^2 =
\|\mu_{\gamma_1} - \mu_{\gamma_2}\|_{W^\ast}^2$ between two smooth regular oriented curves. -/
noncomputable def varifoldDistSq (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) : ℝ :=
  varifoldNormSq σx σt γ₁ - 2 * varifoldInner σx σt γ₁ γ₂ + varifoldNormSq σx σt γ₂

theorem varifoldDistSq_def (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDistSq σx σt γ₁ γ₂ =
      varifoldNormSq σx σt γ₁ - 2 * varifoldInner σx σt γ₁ γ₂ + varifoldNormSq σx σt γ₂ := by
  rfl

/-- Varifold distance $d_{W^\ast}(\gamma_1, \gamma_2) =
\|\mu_{\gamma_1} - \mu_{\gamma_2}\|_{W^\ast}$ (Equation 6). -/
noncomputable def varifoldDist (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) : ℝ :=
  Real.sqrt (varifoldDistSq σx σt γ₁ γ₂)

theorem varifoldDist_def (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDist σx σt γ₁ γ₂ = Real.sqrt (varifoldDistSq σx σt γ₁ γ₂) := by rfl

/-- Equations (4)--(5): the RKHS inner product $\langle \mu_{\gamma_1}, \mu_{\gamma_2}
\rangle_{W^\ast}$ coincides with the double integral `varifoldInner`. -/
theorem inner_varifoldElem (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    ⟪varifoldElem σx σt γ₁, varifoldElem σx σt γ₂⟫ = varifoldInner σx σt γ₁ γ₂ := by
  rw [inner_varifoldElem_eq_orientedVarifold, SmoothRegularCurve.orientedVarifold_def,
    varifoldInner_def]
  refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
  rw [varifoldElem_apply, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
  rw [varifoldKernel_apply]
  simp only [gaussianKernel]
  rw [RKHS.gaussianKernel_symm σx, RKHS.gaussianKernel_symm σt]
  ring

theorem varifoldNormSq_eq_norm_sq (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    varifoldNormSq σx σt γ = ‖varifoldElem σx σt γ‖ ^ 2 := by
  rw [varifoldNormSq_def, ← inner_varifoldElem, real_inner_self_eq_norm_sq]

theorem varifoldNormSq_eq_dual_norm_sq (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    varifoldNormSq σx σt γ = ‖varifoldDualElem σx σt γ‖ ^ 2 := by
  rw [varifoldNormSq_eq_norm_sq, varifoldDualElem_def, LinearIsometryEquiv.norm_map]

theorem varifoldDistSq_eq_norm_sub_sq (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDistSq σx σt γ₁ γ₂ = ‖varifoldElem σx σt γ₁ - varifoldElem σx σt γ₂‖ ^ 2 := by
  rw [norm_sub_sq_real, varifoldDistSq_def, varifoldNormSq_eq_norm_sq, varifoldNormSq_eq_norm_sq,
    inner_varifoldElem]

theorem varifoldDistSq_eq_dual_norm_sub_sq (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDistSq σx σt γ₁ γ₂ = ‖varifoldDualElem σx σt γ₁ - varifoldDualElem σx σt γ₂‖ ^ 2 := by
  rw [varifoldDistSq_eq_norm_sub_sq, varifoldDualElem_def, varifoldDualElem_def, ← map_sub,
    LinearIsometryEquiv.norm_map]

theorem varifoldDist_eq_norm_sub (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDist σx σt γ₁ γ₂ = ‖varifoldElem σx σt γ₁ - varifoldElem σx σt γ₂‖ := by
  rw [varifoldDist_def, varifoldDistSq_eq_norm_sub_sq, Real.sqrt_sq (norm_nonneg _)]

theorem varifoldDist_eq_dual_dist (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDist σx σt γ₁ γ₂ = dist (varifoldDualElem σx σt γ₁) (varifoldDualElem σx σt γ₂) := by
  rw [varifoldDist_def, varifoldDistSq_eq_dual_norm_sub_sq, Real.sqrt_sq (norm_nonneg _),
    dist_eq_norm]

theorem varifoldInner_comm (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldInner σx σt γ₁ γ₂ = varifoldInner σx σt γ₂ γ₁ := by
  rw [← inner_varifoldElem, ← inner_varifoldElem, real_inner_comm]

theorem varifoldDistSq_nonneg (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    0 ≤ varifoldDistSq σx σt γ₁ γ₂ := by
  rw [varifoldDistSq_eq_norm_sub_sq]
  exact sq_nonneg _

theorem varifoldDist_nonneg (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    0 ≤ varifoldDist σx σt γ₁ γ₂ :=
  Real.sqrt_nonneg _

theorem varifoldDist_sq (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDist σx σt γ₁ γ₂ ^ 2 = varifoldDistSq σx σt γ₁ γ₂ :=
  Real.sq_sqrt (varifoldDistSq_nonneg σx σt γ₁ γ₂)

@[simp]
theorem varifoldDistSq_self (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    varifoldDistSq σx σt γ γ = 0 := by
  rw [varifoldDistSq_eq_norm_sub_sq, sub_self, norm_zero, sq, mul_zero]

@[simp]
theorem varifoldDist_self (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    varifoldDist σx σt γ γ = 0 := by
  rw [varifoldDist_def, varifoldDistSq_self, Real.sqrt_zero]

theorem varifoldDistSq_comm (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDistSq σx σt γ₁ γ₂ = varifoldDistSq σx σt γ₂ γ₁ := by
  rw [varifoldDistSq_eq_norm_sub_sq, varifoldDistSq_eq_norm_sub_sq, norm_sub_rev]

theorem varifoldDist_comm (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDist σx σt γ₁ γ₂ = varifoldDist σx σt γ₂ γ₁ := by
  rw [varifoldDist_def, varifoldDistSq_comm, varifoldDist_def]

theorem varifoldDist_triangle (σx σt : ℝ) (γ₁ γ₂ γ₃ : SmoothRegularCurve n) :
    varifoldDist σx σt γ₁ γ₃ ≤ varifoldDist σx σt γ₁ γ₂ + varifoldDist σx σt γ₂ γ₃ := by
  rw [varifoldDist_eq_dual_dist, varifoldDist_eq_dual_dist, varifoldDist_eq_dual_dist]
  exact dist_triangle _ _ _

theorem varifoldDist_eq_zero_iff_varifoldElem_eq (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDist σx σt γ₁ γ₂ = 0 ↔ varifoldElem σx σt γ₁ = varifoldElem σx σt γ₂ := by
  rw [varifoldDist_eq_norm_sub, norm_eq_zero, sub_eq_zero]

theorem varifoldDistSq_eq_zero_iff_varifoldElem_eq (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldDistSq σx σt γ₁ γ₂ = 0 ↔ varifoldElem σx σt γ₁ = varifoldElem σx σt γ₂ := by
  rw [varifoldDistSq_eq_norm_sub_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-! ### 4. Domain Additivity (Property (i)), Reparameterization (Property (iii)), and Bounds -/

private noncomputable def varifoldIntegrand (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s u : ℝ) : ℝ :=
  gaussianKernel σx (γ₁.toFun s) (γ₂.toFun u) *
    gaussianKernel σt (γ₁.unitTangentAtParam s) (γ₂.unitTangentAtParam u) *
    (γ₁.speed s * γ₂.speed u)

private theorem varifoldIntegrand_nonneg (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s u : ℝ) :
    0 ≤ varifoldIntegrand σx σt γ₁ γ₂ s u :=
  mul_nonneg
    (mul_nonneg (gaussianKernel_nonneg _ _ _) (gaussianKernel_nonneg _ _ _))
    (mul_nonneg (γ₁.speed_nonneg s) (γ₂.speed_nonneg u))

private theorem continuousOn_varifoldIntegrand_uncurry (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) :
    ContinuousOn (Function.uncurry (varifoldIntegrand σx σt γ₁ γ₂))
      (Set.Icc γ₁.a γ₁.b ×ˢ Set.Icc γ₂.a γ₂.b) := by
  unfold Function.uncurry varifoldIntegrand
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact continuousOn_gaussianKernel_comp σx
      (γ₁.continuous_toFun.comp continuous_fst).continuousOn
      (γ₂.continuous_toFun.comp continuous_snd).continuousOn
  · exact continuousOn_gaussianKernel_comp σt
      (γ₁.continuousOn_unitTangentAtParam.comp continuousOn_fst (fun _ hp ↦ hp.1))
      (γ₂.continuousOn_unitTangentAtParam.comp continuousOn_snd (fun _ hp ↦ hp.2))
  · exact ((γ₁.continuous_speed.comp continuous_fst).mul
      (γ₂.continuous_speed.comp continuous_snd)).continuousOn

private theorem continuousOn_varifoldIntegrand_right (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s : ℝ) :
    ContinuousOn (varifoldIntegrand σx σt γ₁ γ₂ s) (Set.Icc γ₂.a γ₂.b) := by
  unfold varifoldIntegrand
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact continuousOn_gaussianKernel_comp σx continuousOn_const γ₂.continuous_toFun.continuousOn
  · exact continuousOn_gaussianKernel_comp σt continuousOn_const γ₂.continuousOn_unitTangentAtParam
  · exact continuousOn_const.mul γ₂.continuous_speed.continuousOn

private theorem intervalIntegrable_varifoldIntegrand_right (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s : ℝ) {c d : ℝ}
    (hc : c ∈ Set.Icc γ₂.a γ₂.b) (hd : d ∈ Set.Icc γ₂.a γ₂.b) :
    IntervalIntegrable (varifoldIntegrand σx σt γ₁ γ₂ s) volume c d :=
  ((continuousOn_varifoldIntegrand_right σx σt γ₁ γ₂ s).mono
    (Set.uIcc_subset_Icc hc hd)).intervalIntegrable

private theorem integrableOn_varifoldIntegrand_uIoc (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc γ₁.a γ₁.b) (hb₁ : b₁ ∈ Set.Icc γ₁.a γ₁.b)
    (ha₂ : a₂ ∈ Set.Icc γ₂.a γ₂.b) (hb₂ : b₂ ∈ Set.Icc γ₂.a γ₂.b) :
    IntegrableOn (Function.uncurry (varifoldIntegrand σx σt γ₁ γ₂))
      (Set.uIoc a₁ b₁ ×ˢ Set.uIoc a₂ b₂) volume := by
  have hint : IntegrableOn (Function.uncurry (varifoldIntegrand σx σt γ₁ γ₂))
      (Set.Icc γ₁.a γ₁.b ×ˢ Set.Icc γ₂.a γ₂.b) volume :=
    (continuousOn_varifoldIntegrand_uncurry σx σt γ₁ γ₂).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  exact hint.mono_set (Set.prod_mono
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha₁ hb₁))
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha₂ hb₂)))

private theorem intervalIntegrable_inner_varifoldIntegrand (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc γ₁.a γ₁.b) (hb₁ : b₁ ∈ Set.Icc γ₁.a γ₁.b)
    (ha₂ : a₂ ∈ Set.Icc γ₂.a γ₂.b) (hb₂ : b₂ ∈ Set.Icc γ₂.a γ₂.b) :
    IntervalIntegrable (fun s ↦ ∫ u in a₂..b₂, varifoldIntegrand σx σt γ₁ γ₂ s u)
      volume a₁ b₁ := by
  rw [intervalIntegrable_iff]
  have hprod : Integrable (Function.uncurry (varifoldIntegrand σx σt γ₁ γ₂))
      ((volume.restrict (Set.uIoc a₁ b₁)).prod (volume.restrict (Set.uIoc a₂ b₂))) := by
    rw [Measure.prod_restrict]
    exact integrableOn_varifoldIntegrand_uIoc σx σt γ₁ γ₂ ha₁ hb₁ ha₂ hb₂
  have hleft := hprod.integral_prod_left
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hleft.smul (if a₂ ≤ b₂ then (1 : ℝ) else -1)

theorem varifoldInner_nonneg (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n) :
    0 ≤ varifoldInner σx σt γ₁ γ₂ :=
  intervalIntegral.integral_nonneg γ₁.hab (fun s _ ↦
    intervalIntegral.integral_nonneg γ₂.hab (fun u _ ↦
      varifoldIntegrand_nonneg σx σt γ₁ γ₂ s u))

theorem varifoldNormSq_nonneg (σx σt : ℝ) (γ : SmoothRegularCurve n) :
    0 ≤ varifoldNormSq σx σt γ :=
  varifoldInner_nonneg σx σt γ γ

/-- Every non-degenerate curve ($a < b$) has strictly positive squared varifold norm
$\|\mu_\gamma\|_{W^\ast}^2 > 0$. -/
theorem varifoldNormSq_pos (σx σt : ℝ) {γ : SmoothRegularCurve n} (hab : γ.a < γ.b) :
    0 < varifoldNormSq σx σt γ := by
  have hcomp : IsCompact (Set.Icc γ.a γ.b ×ˢ Set.Icc γ.a γ.b) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc γ.a γ.b ×ˢ Set.Icc γ.a γ.b).Nonempty :=
    ⟨(γ.a, γ.a), γ.left_mem_Icc, γ.left_mem_Icc⟩
  obtain ⟨⟨s₀, u₀⟩, ⟨hs₀, hu₀⟩, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuousOn_varifoldIntegrand_uncurry σx σt γ γ)
  set c : ℝ := varifoldIntegrand σx σt γ γ s₀ u₀
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (RKHS.gaussianKernel_pos _ _ _) (RKHS.gaussianKernel_pos _ _ _))
      (mul_pos (γ.speed_pos hs₀) (γ.speed_pos hu₀))
  have hinner : ∀ s ∈ Set.Icc γ.a γ.b,
      c * (γ.b - γ.a) ≤ ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u := by
    intro s hs
    have hmono : (∫ _ in γ.a..γ.b, c) ≤ ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u :=
      intervalIntegral.integral_mono_on γ.hab intervalIntegrable_const
        (intervalIntegrable_varifoldIntegrand_right σx σt γ γ s γ.left_mem_Icc γ.right_mem_Icc)
        (fun u hu ↦ hmin (show (s, u) ∈ Set.Icc γ.a γ.b ×ˢ Set.Icc γ.a γ.b from ⟨hs, hu⟩))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have houter : (∫ _ in γ.a..γ.b, c * (γ.b - γ.a)) ≤
      ∫ s in γ.a..γ.b, ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u :=
    intervalIntegral.integral_mono_on γ.hab intervalIntegrable_const
      (intervalIntegrable_inner_varifoldIntegrand σx σt γ γ
        γ.left_mem_Icc γ.right_mem_Icc γ.left_mem_Icc γ.right_mem_Icc)
      hinner
  rw [intervalIntegral.integral_const, smul_eq_mul] at houter
  have hpos : 0 < (γ.b - γ.a) * (c * (γ.b - γ.a)) :=
    mul_pos (sub_pos.mpr hab) (mul_pos hc_pos (sub_pos.mpr hab))
  exact lt_of_lt_of_le hpos houter

/-- Domain additivity of the RKHS varifold element when splitting $\gamma$ at $c \in [a, b]$
(Property (i), Section 3). -/
theorem varifoldElem_split (σx σt : ℝ) (γ : SmoothRegularCurve n) {c : ℝ}
    (hc : c ∈ Set.Icc γ.a γ.b) :
    varifoldElem σx σt γ =
      varifoldElem σx σt (γ.restrict γ.a c le_rfl hc.1 hc.2) +
        varifoldElem σx σt (γ.restrict c γ.b hc.1 hc.2 le_rfl) := by
  unfold varifoldElem
  simp only [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b,
    SmoothRegularCurve.restrict_toFun, SmoothRegularCurve.restrict_unitTangentAtParam,
    SmoothRegularCurve.restrict_speed]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_varifoldElem_integrand σx σt γ γ.left_mem_Icc hc)
    (intervalIntegrable_varifoldElem_integrand σx σt γ hc γ.right_mem_Icc)).symm

/-- Parameterization invariance of the RKHS varifold element (Property (iii), Section 3). -/
theorem varifoldElem_reparam (σx σt : ℝ) (γ : SmoothRegularCurve n) (τ : ℝ → ℝ) (c d : ℝ)
    (hcd : c ≤ d) (hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : τ c = γ.a) (hτd : τ d = γ.b)
    (hτ_deriv : ∀ u ∈ Set.Icc c d, 0 < deriv τ u) :
    varifoldElem σx σt (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv) =
      varifoldElem σx σt γ := by
  refine ext_inner_right ℝ (fun ω ↦ ?_)
  rw [inner_varifoldElem_eq_orientedVarifold, inner_varifoldElem_eq_orientedVarifold,
    γ.orientedVarifold_reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv]

theorem varifoldDistSq_reparam (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n)
    (τ₁ : ℝ → ℝ) (c₁ d₁ : ℝ) (hcd₁ : c₁ ≤ d₁)
    (hτ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) τ₁) (hτ₁c : τ₁ c₁ = γ₁.a) (hτ₁d : τ₁ d₁ = γ₁.b)
    (hτ₁_deriv : ∀ u ∈ Set.Icc c₁ d₁, 0 < deriv τ₁ u)
    (τ₂ : ℝ → ℝ) (c₂ d₂ : ℝ) (hcd₂ : c₂ ≤ d₂)
    (hτ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) τ₂) (hτ₂c : τ₂ c₂ = γ₂.a) (hτ₂d : τ₂ d₂ = γ₂.b)
    (hτ₂_deriv : ∀ u ∈ Set.Icc c₂ d₂, 0 < deriv τ₂ u) :
    varifoldDistSq σx σt (γ₁.reparam τ₁ c₁ d₁ hcd₁ hτ₁_smooth hτ₁c hτ₁d hτ₁_deriv)
      (γ₂.reparam τ₂ c₂ d₂ hcd₂ hτ₂_smooth hτ₂c hτ₂d hτ₂_deriv) =
      varifoldDistSq σx σt γ₁ γ₂ := by
  rw [varifoldDistSq_eq_norm_sub_sq, varifoldDistSq_eq_norm_sub_sq,
    varifoldElem_reparam, varifoldElem_reparam]

theorem varifoldDist_reparam (σx σt : ℝ) (γ₁ γ₂ : SmoothRegularCurve n)
    (τ₁ : ℝ → ℝ) (c₁ d₁ : ℝ) (hcd₁ : c₁ ≤ d₁)
    (hτ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) τ₁) (hτ₁c : τ₁ c₁ = γ₁.a) (hτ₁d : τ₁ d₁ = γ₁.b)
    (hτ₁_deriv : ∀ u ∈ Set.Icc c₁ d₁, 0 < deriv τ₁ u)
    (τ₂ : ℝ → ℝ) (c₂ d₂ : ℝ) (hcd₂ : c₂ ≤ d₂)
    (hτ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) τ₂) (hτ₂c : τ₂ c₂ = γ₂.a) (hτ₂d : τ₂ d₂ = γ₂.b)
    (hτ₂_deriv : ∀ u ∈ Set.Icc c₂ d₂, 0 < deriv τ₂ u) :
    varifoldDist σx σt (γ₁.reparam τ₁ c₁ d₁ hcd₁ hτ₁_smooth hτ₁c hτ₁d hτ₁_deriv)
      (γ₂.reparam τ₂ c₂ d₂ hcd₂ hτ₂_smooth hτ₂c hτ₂d hτ₂_deriv) =
      varifoldDist σx σt γ₁ γ₂ := by
  rw [varifoldDist_def, varifoldDistSq_reparam, ← varifoldDist_def]

/-- Congruence of `varifoldElem` for curves agreeing on their parameter interval. -/
theorem varifoldElem_congr (σx σt : ℝ) {γ₁ γ₂ : SmoothRegularCurve n}
    (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hfun : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.toFun s = γ₂.toFun s)
    (hderiv : ∀ s ∈ Set.Icc γ₁.a γ₁.b, deriv γ₁.toFun s = deriv γ₂.toFun s) :
    varifoldElem σx σt γ₁ = varifoldElem σx σt γ₂ := by
  refine ext_inner_right ℝ (fun ω ↦ ?_)
  rw [inner_varifoldElem_eq_orientedVarifold, inner_varifoldElem_eq_orientedVarifold,
    SmoothRegularCurve.orientedVarifold_def, SmoothRegularCurve.orientedVarifold_def, ← ha, ← hb]
  refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
  rw [Set.uIcc_of_le γ₁.hab] at hs
  rw [hfun s hs, SmoothRegularCurve.unitTangentAtParam_congr (hderiv s hs),
    SmoothRegularCurve.speed_congr (hderiv s hs)]

theorem varifoldInner_congr (σx σt : ℝ) {γ₁ γ₁' γ₂ γ₂' : SmoothRegularCurve n}
    (ha₁ : γ₁.a = γ₁'.a) (hb₁ : γ₁.b = γ₁'.b)
    (hfun₁ : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.toFun s = γ₁'.toFun s)
    (hderiv₁ : ∀ s ∈ Set.Icc γ₁.a γ₁.b, deriv γ₁.toFun s = deriv γ₁'.toFun s)
    (ha₂ : γ₂.a = γ₂'.a) (hb₂ : γ₂.b = γ₂'.b)
    (hfun₂ : ∀ s ∈ Set.Icc γ₂.a γ₂.b, γ₂.toFun s = γ₂'.toFun s)
    (hderiv₂ : ∀ s ∈ Set.Icc γ₂.a γ₂.b, deriv γ₂.toFun s = deriv γ₂'.toFun s) :
    varifoldInner σx σt γ₁ γ₂ = varifoldInner σx σt γ₁' γ₂' := by
  rw [← inner_varifoldElem, ← inner_varifoldElem,
    varifoldElem_congr σx σt ha₁ hb₁ hfun₁ hderiv₁,
    varifoldElem_congr σx σt ha₂ hb₂ hfun₂ hderiv₂]

theorem varifoldNormSq_congr (σx σt : ℝ) {γ₁ γ₂ : SmoothRegularCurve n}
    (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hfun : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.toFun s = γ₂.toFun s)
    (hderiv : ∀ s ∈ Set.Icc γ₁.a γ₁.b, deriv γ₁.toFun s = deriv γ₂.toFun s) :
    varifoldNormSq σx σt γ₁ = varifoldNormSq σx σt γ₂ :=
  varifoldInner_congr σx σt ha hb hfun hderiv ha hb hfun hderiv

theorem varifoldInner_split_left (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {c : ℝ} (hc : c ∈ Set.Icc γ₁.a γ₁.b) :
    varifoldInner σx σt γ₁ γ₂ =
      varifoldInner σx σt (γ₁.restrict γ₁.a c le_rfl hc.1 hc.2) γ₂ +
        varifoldInner σx σt (γ₁.restrict c γ₁.b hc.1 hc.2 le_rfl) γ₂ := by
  rw [← inner_varifoldElem, varifoldElem_split σx σt γ₁ hc, inner_add_left,
    inner_varifoldElem, inner_varifoldElem]

theorem varifoldInner_split_right (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {c : ℝ} (hc : c ∈ Set.Icc γ₂.a γ₂.b) :
    varifoldInner σx σt γ₁ γ₂ =
      varifoldInner σx σt γ₁ (γ₂.restrict γ₂.a c le_rfl hc.1 hc.2) +
        varifoldInner σx σt γ₁ (γ₂.restrict c γ₂.b hc.1 hc.2 le_rfl) := by
  rw [← inner_varifoldElem, varifoldElem_split σx σt γ₂ hc, inner_add_right,
    inner_varifoldElem, inner_varifoldElem]

theorem varifoldInner_split_four (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc γ₁.a γ₁.b) (hc₂ : c₂ ∈ Set.Icc γ₂.a γ₂.b) :
    varifoldInner σx σt γ₁ γ₂ =
      varifoldInner σx σt (γ₁.restrict γ₁.a c₁ le_rfl hc₁.1 hc₁.2)
        (γ₂.restrict γ₂.a c₂ le_rfl hc₂.1 hc₂.2) +
      varifoldInner σx σt (γ₁.restrict γ₁.a c₁ le_rfl hc₁.1 hc₁.2)
        (γ₂.restrict c₂ γ₂.b hc₂.1 hc₂.2 le_rfl) +
      varifoldInner σx σt (γ₁.restrict c₁ γ₁.b hc₁.1 hc₁.2 le_rfl)
        (γ₂.restrict γ₂.a c₂ le_rfl hc₂.1 hc₂.2) +
      varifoldInner σx σt (γ₁.restrict c₁ γ₁.b hc₁.1 hc₁.2 le_rfl)
        (γ₂.restrict c₂ γ₂.b hc₂.1 hc₂.2 le_rfl) := by
  rw [varifoldInner_split_left σx σt γ₁ γ₂ hc₁,
    varifoldInner_split_right σx σt (γ₁.restrict γ₁.a c₁ le_rfl hc₁.1 hc₁.2) γ₂ hc₂,
    varifoldInner_split_right σx σt (γ₁.restrict c₁ γ₁.b hc₁.1 hc₁.2 le_rfl) γ₂ hc₂]
  ring

theorem varifoldNormSq_split (σx σt : ℝ)
    (γ : SmoothRegularCurve n) {c : ℝ} (hc : c ∈ Set.Icc γ.a γ.b) :
    varifoldNormSq σx σt γ =
      varifoldNormSq σx σt (γ.restrict γ.a c le_rfl hc.1 hc.2) +
        2 * varifoldInner σx σt (γ.restrict γ.a c le_rfl hc.1 hc.2)
          (γ.restrict c γ.b hc.1 hc.2 le_rfl) +
        varifoldNormSq σx σt (γ.restrict c γ.b hc.1 hc.2 le_rfl) := by
  unfold varifoldNormSq
  rw [varifoldInner_split_four σx σt γ γ hc hc,
    varifoldInner_comm σx σt (γ.restrict c γ.b hc.1 hc.2 le_rfl)]
  ring

/-- Shared-prefix cancellation for the squared varifold distance (Property (i), Section 3):
if $\gamma_1$ and $\gamma_2$ share the same prefix varifold element on $[a_1, c_1]$ and
$[a_2, c_2]$, then $d_{W^\ast}(\gamma_1, \gamma_2)^2$ equals the squared varifold distance
between their remaining suffixes. -/
theorem varifoldDistSq_cancel_shared_prefix (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc γ₁.a γ₁.b) (hc₂ : c₂ ∈ Set.Icc γ₂.a γ₂.b)
    (hprefix : varifoldElem σx σt (γ₁.restrict γ₁.a c₁ le_rfl hc₁.1 hc₁.2) =
      varifoldElem σx σt (γ₂.restrict γ₂.a c₂ le_rfl hc₂.1 hc₂.2)) :
    varifoldDistSq σx σt γ₁ γ₂ =
      varifoldDistSq σx σt (γ₁.restrict c₁ γ₁.b hc₁.1 hc₁.2 le_rfl)
        (γ₂.restrict c₂ γ₂.b hc₂.1 hc₂.2 le_rfl) := by
  rw [varifoldDistSq_eq_norm_sub_sq, varifoldDistSq_eq_norm_sub_sq,
    varifoldElem_split σx σt γ₁ hc₁, varifoldElem_split σx σt γ₂ hc₂, hprefix,
    add_sub_add_left_eq_sub]

/-- Pointwise exponential upper bound on the varifold inner product when the spatial distance
between $\gamma_1$ and $\gamma_2$ is bounded below by $B_x \ge 0$ and the tangent distance is
bounded below by $B_t \ge 0$. -/
theorem varifoldInner_le_mul_arcLength_mul_exp (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {Bx Bt : ℝ} (hBx0 : 0 ≤ Bx) (hBt0 : 0 ≤ Bt)
    (hBx : ∀ x ∈ γ₁.imageSet, ∀ y ∈ γ₂.imageSet, Bx ≤ ‖x - y‖)
    (hBt : ∀ s ∈ Set.Icc γ₁.a γ₁.b, ∀ u ∈ Set.Icc γ₂.a γ₂.b,
      Bt ≤ ‖γ₁.unitTangentAtParam s - γ₂.unitTangentAtParam u‖) :
    varifoldInner σx σt γ₁ γ₂ ≤
      γ₁.arcLength * γ₂.arcLength *
        Real.exp (- Bx ^ 2 / σx ^ 2) * Real.exp (- Bt ^ 2 / σt ^ 2) := by
  let Ex := Real.exp (- Bx ^ 2 / σx ^ 2)
  let Et := Real.exp (- Bt ^ 2 / σt ^ 2)
  have hinner : ∀ s ∈ Set.Icc γ₁.a γ₁.b,
      (∫ u in γ₂.a..γ₂.b, varifoldIntegrand σx σt γ₁ γ₂ s u) ≤
        (Ex * Et * γ₁.speed s) * γ₂.arcLength := by
    intro s hs
    have hmono : (∫ u in γ₂.a..γ₂.b, varifoldIntegrand σx σt γ₁ γ₂ s u) ≤
        ∫ u in γ₂.a..γ₂.b, (Ex * Et * γ₁.speed s) * γ₂.speed u := by
      refine intervalIntegral.integral_mono_on γ₂.hab
        (intervalIntegrable_varifoldIntegrand_right σx σt γ₁ γ₂ s
          γ₂.left_mem_Icc γ₂.right_mem_Icc)
        ((γ₂.intervalIntegrable_speed γ₂.a γ₂.b).const_mul _) (fun u hu ↦ ?_)
      have hkx := gaussianKernel_le_exp_of_le σx hBx0
        (hBx _ (γ₁.toFun_mem_imageSet hs) _ (γ₂.toFun_mem_imageSet hu))
      have hkt := gaussianKernel_le_exp_of_le σt hBt0 (hBt s hs u hu)
      unfold varifoldIntegrand
      calc
        gaussianKernel σx (γ₁.toFun s) (γ₂.toFun u) *
            gaussianKernel σt (γ₁.unitTangentAtParam s) (γ₂.unitTangentAtParam u) *
            (γ₁.speed s * γ₂.speed u)
          ≤ Ex * Et * (γ₁.speed s * γ₂.speed u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hkx hkt
              (gaussianKernel_nonneg _ _ _) (Real.exp_nonneg _))
              (mul_nonneg (γ₁.speed_nonneg s) (γ₂.speed_nonneg u))
        _ = (Ex * Et * γ₁.speed s) * γ₂.speed u := by ring
    rwa [intervalIntegral.integral_const_mul, ← SmoothRegularCurve.arcLength_def] at hmono
  have houter :
      (∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b, varifoldIntegrand σx σt γ₁ γ₂ s u) ≤
        ∫ s in γ₁.a..γ₁.b, (Ex * Et * γ₂.arcLength) * γ₁.speed s := by
    refine intervalIntegral.integral_mono_on γ₁.hab
      (intervalIntegrable_inner_varifoldIntegrand σx σt γ₁ γ₂
        γ₁.left_mem_Icc γ₁.right_mem_Icc γ₂.left_mem_Icc γ₂.right_mem_Icc)
      ((γ₁.intervalIntegrable_speed γ₁.a γ₁.b).const_mul _) (fun s hs ↦ ?_)
    linarith [hinner s hs]
  rw [intervalIntegral.integral_const_mul, ← SmoothRegularCurve.arcLength_def] at houter
  change (∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b, varifoldIntegrand σx σt γ₁ γ₂ s u) ≤
    γ₁.arcLength * γ₂.arcLength * Ex * Et
  linarith

theorem varifoldInner_le_mul_arcLength_mul_exp_of_imageSet (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {Bx Bt : ℝ} (hBx0 : 0 ≤ Bx) (hBt0 : 0 ≤ Bt)
    (hBx : ∀ x ∈ γ₁.imageSet, ∀ y ∈ γ₂.imageSet, Bx ≤ ‖x - y‖)
    (hBt : ∀ x ∈ γ₁.imageSet, ∀ y ∈ γ₂.imageSet,
      Bt ≤ ‖γ₁.unitTangent x - γ₂.unitTangent y‖) :
    varifoldInner σx σt γ₁ γ₂ ≤
      γ₁.arcLength * γ₂.arcLength *
        Real.exp (- Bx ^ 2 / σx ^ 2) * Real.exp (- Bt ^ 2 / σt ^ 2) := by
  refine varifoldInner_le_mul_arcLength_mul_exp σx σt γ₁ γ₂ hBx0 hBt0 hBx (fun s hs u hu ↦ ?_)
  simpa [γ₁.unitTangent_toFun hs, γ₂.unitTangent_toFun hu] using
    hBt (γ₁.toFun s) (γ₁.toFun_mem_imageSet hs) (γ₂.toFun u) (γ₂.toFun_mem_imageSet hu)

theorem varifoldInner_le_mul_arcLength (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) :
    varifoldInner σx σt γ₁ γ₂ ≤ γ₁.arcLength * γ₂.arcLength := by
  simpa using varifoldInner_le_mul_arcLength_mul_exp σx σt γ₁ γ₂ le_rfl le_rfl
    (fun _ _ _ _ ↦ norm_nonneg _) (fun _ _ _ _ ↦ norm_nonneg _)

theorem varifoldInner_le_mul_arcLength_mul_spatial_exp (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {Bx : ℝ} (hBx0 : 0 ≤ Bx)
    (hBx : ∀ x ∈ γ₁.imageSet, ∀ y ∈ γ₂.imageSet, Bx ≤ ‖x - y‖) :
    varifoldInner σx σt γ₁ γ₂ ≤
      γ₁.arcLength * γ₂.arcLength * Real.exp (- Bx ^ 2 / σx ^ 2) := by
  simpa using varifoldInner_le_mul_arcLength_mul_exp σx σt γ₁ γ₂ hBx0 le_rfl hBx
    (fun _ _ _ _ ↦ norm_nonneg _)

theorem varifoldInner_le_mul_arcLength_mul_tangent_exp (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {Bt : ℝ} (hBt0 : 0 ≤ Bt)
    (hBt : ∀ x ∈ γ₁.imageSet, ∀ y ∈ γ₂.imageSet,
      Bt ≤ ‖γ₁.unitTangent x - γ₂.unitTangent y‖) :
    varifoldInner σx σt γ₁ γ₂ ≤
      γ₁.arcLength * γ₂.arcLength * Real.exp (- Bt ^ 2 / σt ^ 2) := by
  simpa using varifoldInner_le_mul_arcLength_mul_exp_of_imageSet σx σt γ₁ γ₂ le_rfl hBt0
    (fun _ _ _ _ ↦ norm_nonneg _) hBt

private theorem integral_le_integral_of_subinterval {f : ℝ → ℝ} {a c d b : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    (∫ x in c..d, f x) ≤ ∫ x in a..b, f x := by
  have hint : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b, IntervalIntegrable f volume p q :=
    fun p hp q hq ↦ (hf_cont.mono (Set.uIcc_subset_Icc hp hq)).intervalIntegrable
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hac.trans (hcd.trans hdb)⟩
  have hc : c ∈ Set.Icc a b := ⟨hac, hcd.trans hdb⟩
  have hd : d ∈ Set.Icc a b := ⟨hac.trans hcd, hdb⟩
  have hb : b ∈ Set.Icc a b := ⟨hac.trans (hcd.trans hdb), le_rfl⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint a ha c hc) (hint c hc d hd)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint a ha d hd) (hint d hd b hb)
  have h_ac : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg hac (fun x hx ↦ hf_nonneg x ⟨hx.1, hx.2.trans hc.2⟩)
  have h_db : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb (fun x hx ↦ hf_nonneg x ⟨hd.1.trans hx.1, hx.2⟩)
  linarith

/-- Diagonal lower bound on the squared varifold norm $\|\mu_\gamma\|_{W^\ast}^2$: for any
non-degenerate curve $\gamma$ ($a < b$) and scale ratio lower bound $k_1 > 0$, there exist
constants $C > 0$ and $\sigma_0 > 0$ such that $\|\mu_\gamma\|_{W^\ast}^2 \ge C\,\sigma_x$
whenever $0 < \sigma_x \le \sigma_0$ and $\sigma_t \ge k_1\,\sigma_x$. -/
theorem exists_const_mul_le_varifoldNormSq (γ : SmoothRegularCurve n) (hab : γ.a < γ.b)
    {k₁ : ℝ} (hk₁ : 0 < k₁) :
    ∃ C > 0, ∃ σ₀ > 0, ∀ ⦃σx σt : ℝ⦄,
      0 < σx → σx ≤ σ₀ → k₁ * σx ≤ σt → C * σx ≤ varifoldNormSq σx σt γ := by
  obtain ⟨m, M, hm_pos, hmM, hm_bound⟩ := γ.exists_speed_bounds
  obtain ⟨K, hK_pos, hK_lip⟩ := γ.exists_lipschitz_unitTangentAtParam
  let σ₀ : ℝ := (γ.b - γ.a) / 2
  have hσ₀_def : σ₀ = (γ.b - γ.a) / 2 := rfl
  have hσ₀_pos : 0 < σ₀ := by positivity
  let c : ℝ := (γ.a + γ.b) / 2
  have hc_def : c = (γ.a + γ.b) / 2 := rfl
  have hac : γ.a ≤ c := by linarith [hc_def]
  have hcb : c ≤ γ.b := by linarith [hc_def]
  let q : ℝ := Real.exp (- M ^ 2) * Real.exp (- (K / k₁) ^ 2) * m ^ 2
  have hq_pos : 0 < q := by positivity
  refine ⟨σ₀ * q, mul_pos hσ₀_pos hq_pos, σ₀, hσ₀_pos, ?_⟩
  intro σx σt hσx_pos hσx_le hσt_ge
  have hσt_pos : 0 < σt := lt_of_lt_of_le (mul_pos hk₁ hσx_pos) hσt_ge
  have hM_nonneg : 0 ≤ M := hm_pos.le.trans hmM
  have hinner_bound : ∀ s ∈ Set.Icc γ.a c,
      q * σx ≤ ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc γ.a γ.b := ⟨hs.1, hs.2.trans hcb⟩
    have hs_add_le : s + σx ≤ γ.b := by linarith [hs.2, hc_def, hσ₀_def]
    have hsub : (∫ u in s..(s + σx), varifoldIntegrand σx σt γ γ s u) ≤
        ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u :=
      integral_le_integral_of_subinterval hs.1 (by linarith) hs_add_le
        (continuousOn_varifoldIntegrand_right σx σt γ γ s)
        (fun u _ ↦ varifoldIntegrand_nonneg σx σt γ γ s u)
    have hconst : q * σx ≤ ∫ u in s..(s + σx), varifoldIntegrand σx σt γ γ s u := by
      have hmono : (∫ _ in s..(s + σx), q) ≤
          ∫ u in s..(s + σx), varifoldIntegrand σx σt γ γ s u := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (intervalIntegrable_varifoldIntegrand_right σx σt γ γ s hs_Icc
            ⟨hs.1.trans (by linarith), hs_add_le⟩) (fun u hu ↦ ?_)
        have hu_Icc : u ∈ Set.Icc γ.a γ.b := ⟨hs.1.trans hu.1, hu.2.trans hs_add_le⟩
        have h_abs : |s - u| ≤ σx := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          linarith [hu.2]
        have h_pos_diff : ‖γ.toFun s - γ.toFun u‖ ≤ M * σx :=
          (γ.norm_toFun_sub_le_of_speed_le (fun t ht ↦ (hm_bound t ht).2) hs_Icc hu_Icc).trans
            (by gcongr)
        have hkx : Real.exp (- M ^ 2) ≤ gaussianKernel σx (γ.toFun s) (γ.toFun u) := by
          have h1 := exp_le_gaussianKernel_of_le σx h_pos_diff
          have h2 : - (M * σx) ^ 2 / σx ^ 2 = - M ^ 2 := by
            rw [mul_pow, neg_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hσx_pos.ne')]
          rwa [h2] at h1
        have h_tan_diff :
            ‖γ.unitTangentAtParam s - γ.unitTangentAtParam u‖ ≤ (K / k₁) * σt := by
          calc
            ‖γ.unitTangentAtParam s - γ.unitTangentAtParam u‖
              ≤ K * |s - u| := hK_lip s hs_Icc u hu_Icc
            _ ≤ K * σx := by gcongr
            _ = (K / k₁) * (k₁ * σx) := by
              rw [← mul_assoc, div_mul_cancel₀ _ hk₁.ne']
            _ ≤ (K / k₁) * σt := by gcongr
        have hkt : Real.exp (- (K / k₁) ^ 2) ≤
            gaussianKernel σt (γ.unitTangentAtParam s) (γ.unitTangentAtParam u) := by
          have h1 := exp_le_gaussianKernel_of_le σt h_tan_diff
          have h2 : - ((K / k₁) * σt) ^ 2 / σt ^ 2 = - (K / k₁) ^ 2 := by
            rw [mul_pow, neg_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hσt_pos.ne')]
          rwa [h2] at h1
        have hsp : m ^ 2 ≤ γ.speed s * γ.speed u := by
          rw [sq]
          exact mul_le_mul (hm_bound s hs_Icc).1 (hm_bound u hu_Icc).1
            hm_pos.le (γ.speed_nonneg s)
        unfold varifoldIntegrand
        exact mul_le_mul
          (mul_le_mul hkx hkt (Real.exp_nonneg _) (gaussianKernel_nonneg _ _ _))
          hsp (sq_nonneg m)
          (mul_nonneg (gaussianKernel_nonneg _ _ _) (gaussianKernel_nonneg _ _ _))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    exact hconst.trans hsub
  have hc_mem : c ∈ Set.Icc γ.a γ.b := ⟨hac, hcb⟩
  have houter_split :
      varifoldNormSq σx σt γ =
        (∫ s in γ.a..c, ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u) +
          (∫ s in c..γ.b, ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u) := by
    rw [varifoldNormSq_def, varifoldInner_split_left σx σt γ γ hc_mem]
    simp only [varifoldInner_def, SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b,
      SmoothRegularCurve.restrict_toFun, SmoothRegularCurve.restrict_unitTangentAtParam,
      SmoothRegularCurve.restrict_speed]
    rfl
  have houter_right_nonneg :
      0 ≤ ∫ s in c..γ.b, ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u := by
    have hnn := varifoldInner_nonneg σx σt (γ.restrict c γ.b hac hcb le_rfl) γ
    simp only [varifoldInner_def, SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b,
      SmoothRegularCurve.restrict_toFun, SmoothRegularCurve.restrict_unitTangentAtParam,
      SmoothRegularCurve.restrict_speed] at hnn
    exact hnn
  have houter_left :
      (σ₀ * q) * σx ≤ ∫ s in γ.a..c, ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u := by
    have hmono : (∫ _ in γ.a..c, q * σx) ≤
        ∫ s in γ.a..c, ∫ u in γ.a..γ.b, varifoldIntegrand σx σt γ γ s u :=
      intervalIntegral.integral_mono_on hac intervalIntegrable_const
        (intervalIntegrable_inner_varifoldIntegrand σx σt γ γ
          γ.left_mem_Icc hc_mem γ.left_mem_Icc γ.right_mem_Icc)
        hinner_bound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hca : (c - γ.a) * (q * σx) = (σ₀ * q) * σx := by
      rw [hc_def, hσ₀_def]; ring
    linarith
  linarith

end Papers.arxiv_2507_11313

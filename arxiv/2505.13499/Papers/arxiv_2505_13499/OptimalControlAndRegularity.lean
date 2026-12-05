module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Optimal Control for Transformer
   Architectures: Enhancing Generalization, Robustness and Efficiency", arXiv:2505.13499 (v1),
   https://arxiv.org/abs/2505.13499v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import Papers.arxiv_2505_13499.Defs
public import Papers.arxiv_2505_13499.LossRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic
import TauCeti.Analysis.Convex.Differentiability

/-!
# HJB Optimal Control, Legendre Inversion, and Value Function Regularity

This module formalizes the convex-analytic, variational, and Hamilton–Jacobi–Bellman (HJB)
foundations for `arXiv:2505.13499v1` under standard Lean axioms:

1. **Appendix G strict-convexity gradient inversion**: concrete $C^\infty$ 2D open-convex
   counterexample (`expAddSubStrip` on $(0, 1) \times \mathbb{R}$) where the gradient image is
   non-convex and non-star-shaped, paired with the repaired global Legendre–Fenchel duality
   characterization (`lemma_strict_convex_global`) and bijectivity/Lipschitzness of
   `proxPotential` and `proxTerminal`.
2. **Variational derivative, Hamiltonian, and classical $C^1$ HJB solution**: first variation of
   `terminalDensityFunctional`, Hamiltonian supremum/degeneracy analysis for $\lambda > 0$ vs.
   $\lambda \le 0$, quadratic-excess optimality identity for `controlSampleObjective`, and
   verification that `valuePotential` satisfies the HJB PDE pointwise on $E \times (-\infty, T)$.

## Main declarations

- `Papers.arxiv_2505_13499.expAddSubStrip`,
  `Papers.arxiv_2505_13499.exists_counterexample_lemma_strict_convex_open_convex`,
  `Papers.arxiv_2505_13499.proxPotential`,
  `Papers.arxiv_2505_13499.legendreDualPotential`,
  `Papers.arxiv_2505_13499.lemma_strict_convex_global`,
  `Papers.arxiv_2505_13499.bijective_gradient_proxPotential`,
  `Papers.arxiv_2505_13499.proxTerminal`,
  `Papers.arxiv_2505_13499.proxTerminal_add_grad`,
  `Papers.arxiv_2505_13499.proxTerminal_unique`,
  `Papers.arxiv_2505_13499.norm_proxTerminal_sub_joint_le`,
  `Papers.arxiv_2505_13499.proxTerminal_eq_gradient_legendreDualPotential`
- `Papers.arxiv_2505_13499.terminalDensityFunctional`,
  `Papers.arxiv_2505_13499.hasDerivAt_terminalDensityFunctional`,
  `Papers.arxiv_2505_13499.isGreatest_controlHamiltonianVal`,
  `Papers.arxiv_2505_13499.controlHamiltonian_eq_norm_sq`,
  `Papers.arxiv_2505_13499.not_bddAbove_controlHamiltonianVal_of_nonpos`,
  `Papers.arxiv_2505_13499.optimalVelocityField`,
  `Papers.arxiv_2505_13499.valuePotential`,
  `Papers.arxiv_2505_13499.controlSampleObjective_ge_valuePotential_add_excess`,
  `Papers.arxiv_2505_13499.valuePotential_eq_sInf`,
  `Papers.arxiv_2505_13499.hasGradientAt_valuePotential`,
  `Papers.arxiv_2505_13499.hasDerivAt_valuePotential_time`,
  `Papers.arxiv_2505_13499.hjb_equation_valuePotential`

## Source correspondence

- `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`):
  Appendices F.2–F.3, F.6, and Appendix G.

## Formalization Notes

- Appendix G Lemma 2: the paper omits convexity/coercivity
  assumptions ensuring $\nabla H(\mathcal{D})$ is convex or star-shaped around $0$;
  `exists_counterexample_lemma_strict_convex_open_convex` provides a smooth strictly convex
  counterexample on $(0, 1) \times \mathbb{R}$, and `lemma_strict_convex_global` formalizes the
  repaired global Euclidean statement (`\mathcal{D} = \mathbb{R}^k`). See also
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_13499

open Filter Function InnerProductSpace MeasureTheory Metric Real Set
open scoped RealInnerProductSpace Topology Matrix

/-! ### 1. Auxiliary Strict-Convexity Gradient Inversion Lemma (Appendix G) -/

/-- Smooth strictly convex potential $H(z_0, z_1) = e^{z_0 + z_1} + e^{z_0 - z_1}$ on
$\mathbb{R}^2$, used on $(0, 1) \times \mathbb{R}$ to witness that $\nabla H(\mathcal{D})$ need
neither be convex nor star-shaped around $0$ on proper open convex domains. -/
def expAddSubStrip (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (z.ofLp 0 + z.ofLp 1) + Real.exp (z.ofLp 0 - z.ofLp 1)

theorem expAddSubStrip_def (z : EuclideanSpace ℝ (Fin 2)) :
    expAddSubStrip z = Real.exp (z.ofLp 0 + z.ofLp 1) + Real.exp (z.ofLp 0 - z.ofLp 1) := by
  rfl

@[simp]
theorem expAddSubStrip_apply (z : EuclideanSpace ℝ (Fin 2)) :
    expAddSubStrip z = Real.exp (z.ofLp 0 + z.ofLp 1) + Real.exp (z.ofLp 0 - z.ofLp 1) := by
  rfl

private lemma gradient_expAddSubStrip (z : EuclideanSpace ℝ (Fin 2)) :
    gradient expAddSubStrip z =
      WithLp.toLp 2 ![Real.exp (z.ofLp 0 + z.ofLp 1) + Real.exp (z.ofLp 0 - z.ofLp 1),
        Real.exp (z.ofLp 0 + z.ofLp 1) - Real.exp (z.ofLp 0 - z.ofLp 1)] := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (w.ofLp 0 + w.ofLp 1))
      (Real.exp (z.ofLp 0 + z.ofLp 1) • (p0 + p1)) z :=
    ((p0.hasFDerivAt (x := z)).add (p1.hasFDerivAt (x := z))).exp
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (w.ofLp 0 - w.ofLp 1))
      (Real.exp (z.ofLp 0 - z.ofLp 1) • (p0 - p1)) z :=
    ((p0.hasFDerivAt (x := z)).sub (p1.hasFDerivAt (x := z))).exp
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial]
  dsimp [p0, p1]
  ring

/-- Counterexample to the unrestricted open-domain formulation of Appendix G Lemma 2: on
$\mathcal{D} = (0, 1) \times \mathbb{R} \subseteq \mathbb{R}^2$,
`expAddSubStrip` is $C^\infty$ and strictly convex, yet $\nabla H(\mathcal{D})$ is neither convex
(so no $\psi$ is strictly convex on $\nabla H(\mathcal{D})$) nor star-shaped around $0$ (refuting
the radial line-integral formula at L1060). -/
theorem exists_counterexample_lemma_strict_convex_open_convex :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {z | z.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1}
    IsOpen D ∧ Convex ℝ D ∧ ContDiff ℝ (⊤ : ℕ∞) expAddSubStrip ∧
      StrictConvexOn ℝ D expAddSubStrip ∧
      ¬ Convex ℝ (gradient expAddSubStrip '' D) ∧
      (¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        StrictConvexOn ℝ (gradient expAddSubStrip '' D) ψ) ∧
      ∃ y ∈ gradient expAddSubStrip '' D, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        t • y ∉ gradient expAddSubStrip '' D := by
  intro D
  have hopen : IsOpen D :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hconvD : Convex ℝ D := fun z hz w hw a b ha hb hab ↦
    (convex_Ioo (0 : ℝ) 1) hz hw ha hb hab
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) expAddSubStrip := by
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    exact ((p0.contDiff.add p1.contDiff).exp).add ((p0.contDiff.sub p1.contDiff).exp)
  have hstrict : StrictConvexOn ℝ D expAddSubStrip := by
    refine ⟨hconvD, fun z _ w _ hzw a b ha hb hab ↦ ?_⟩
    have hsplit : z.ofLp 0 + z.ofLp 1 ≠ w.ofLp 0 + w.ofLp 1 ∨
        z.ofLp 0 - z.ofLp 1 ≠ w.ofLp 0 - w.ofLp 1 := by
      by_contra hboth; push Not at hboth; apply hzw; ext i
      fin_cases i <;> dsimp <;> linarith [hboth.1, hboth.2]
    have hlin1 : (a • z + b • w).ofLp 0 + (a • z + b • w).ofLp 1 =
        a * (z.ofLp 0 + z.ofLp 1) + b * (w.ofLp 0 + w.ofLp 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hlin2 : (a • z + b • w).ofLp 0 - (a • z + b • w).ofLp 1 =
        a * (z.ofLp 0 - z.ofLp 1) + b * (w.ofLp 0 - w.ofLp 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp only [expAddSubStrip_apply, smul_eq_mul, hlin1, hlin2]
    rcases hsplit with hne1 | hne2
    · have hlt := strictConvexOn_exp.2 (mem_univ (z.ofLp 0 + z.ofLp 1))
        (mem_univ (w.ofLp 0 + w.ofLp 1)) hne1 ha hb hab
      have hle := convexOn_exp.2 (mem_univ (z.ofLp 0 - z.ofLp 1))
        (mem_univ (w.ofLp 0 - w.ofLp 1)) ha.le hb.le hab
      simp only [smul_eq_mul] at hlt hle; linarith
    · have hle := convexOn_exp.2 (mem_univ (z.ofLp 0 + z.ofLp 1))
        (mem_univ (w.ofLp 0 + w.ofLp 1)) ha.le hb.le hab
      have hlt := strictConvexOn_exp.2 (mem_univ (z.ofLp 0 - z.ofLp 1))
        (mem_univ (w.ofLp 0 - w.ofLp 1)) hne2 ha hb hab
      simp only [smul_eq_mul] at hle hlt; linarith
  have hnot_conv : ¬ Convex ℝ (gradient expAddSubStrip '' D) := by
    intro hconv_img
    let z_pos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 2]
    let z_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), -2]
    have hmid := hconv_img ⟨z_pos, by simp [D, z_pos]; norm_num, rfl⟩
      ⟨z_neg, by simp [D, z_neg]; norm_num, rfl⟩ (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by norm_num)
    rcases hmid with ⟨z, hzD, hz_eq⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hz_eq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hz_eq
    simp only [gradient_expAddSubStrip, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z_pos,
      z_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hexp_eq : Real.exp (z.ofLp 0 + z.ofLp 1) = Real.exp (z.ofLp 0 - z.ofLp 1) := by
      norm_num at h1; linarith
    have hz1 : z.ofLp 1 = 0 := by linarith [Real.exp_injective hexp_eq]
    rw [hz1, add_zero, sub_zero] at h0; norm_num at h0
    have hexp_lt : Real.exp (z.ofLp 0) < Real.exp 1 := Real.exp_lt_exp.mpr hzD.2
    have h32 : (5 / 2 : ℝ) < Real.exp (3 / 2) := by
      linarith [Real.add_one_lt_exp (x := (3 / 2 : ℝ)) (by norm_num)]
    have hexp52 : Real.exp (5 / 2) = Real.exp (3 / 2) * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1, Real.exp_pos (-3 / 2 : ℝ)]
  refine ⟨hopen, hconvD, hsmooth, hstrict, hnot_conv, fun ⟨_, hψ⟩ ↦ hnot_conv hψ.1, ?_⟩
  let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  refine ⟨gradient expAddSubStrip z0, ⟨z0, by simp [D, z0]; norm_num, rfl⟩,
    1 / (2 * Real.exp (1 / 2)), ?_, ?_⟩
  · have hgt1 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  · rintro ⟨z, hzD, hz_eq⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hz_eq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hz_eq
    simp only [gradient_expAddSubStrip, PiLp.smul_apply, smul_eq_mul, z0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, sub_zero, sub_self, mul_zero]
      at h0 h1
    have hz1 : z.ofLp 1 = 0 := by
      linarith [Real.exp_injective (by linarith :
        Real.exp (z.ofLp 0 + z.ofLp 1) = Real.exp (z.ofLp 0 - z.ofLp 1))]
    rw [hz1, add_zero, sub_zero] at h0
    have hrhs : 1 / (2 * Real.exp (1 / 2)) * (Real.exp (1 / 2) + Real.exp (1 / 2)) = 1 := by
      have hexp_ne : (2 * Real.exp (1 / 2)) ≠ 0 := by positivity
      field_simp [hexp_ne]; ring
    linarith [Real.one_lt_exp_iff.mpr hzD.1]

/-- Strongly convex proximal potential $F_t(X) = \frac{1}{2}\|X\|^2 + \frac{T - t}{\lambda} G(X, y)$
from the proof of Proposition 2. -/
def proxPotential {E Y : Type*} [Norm E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (t : ℝ)
    (X : E) : ℝ :=
  (1 / 2 : ℝ) * ‖X‖ ^ 2 + ((T - t) / lam) * G X y

theorem proxPotential_def {E Y : Type*} [Norm E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (t : ℝ)
    (X : E) :
    proxPotential G lam T y t X = (1 / 2 : ℝ) * ‖X‖ ^ 2 + ((T - t) / lam) * G X y := by
  rfl

@[simp]
theorem proxPotential_apply {E Y : Type*} [Norm E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (t : ℝ)
    (X : E) :
    proxPotential G lam T y t X = (1 / 2 : ℝ) * ‖X‖ ^ 2 + ((T - t) / lam) * G X y := by
  rfl

section InnerSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Legendre–Fenchel conjugate real potential
$\psi(y) = \sup_{z \in E} (\langle z, y \rangle - H(z))$ associated with $H : E \to \mathbb{R}$. -/
def legendreDualPotential (H : E → ℝ) (y : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (H z : EReal)) y).toReal

theorem legendreDualPotential_def (H : E → ℝ) (y : E) :
    legendreDualPotential H y =
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (H z : EReal)) y).toReal := by
  rfl

@[simp]
theorem legendreDualPotential_apply (H : E → ℝ) (y : E) :
    legendreDualPotential H y =
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (H z : EReal)) y).toReal := by
  rfl

/-- Repaired global formulation of Appendix G Lemma 2. -/
theorem lemma_strict_convex_global [FiniteDimensional ℝ E] {H : E → ℝ}
    (hconv : StrictConvexOn ℝ Set.univ H) (hdiff : Differentiable ℝ H) :
    IsOpen (Set.range (gradient H)) ∧
      Convex ℝ (Set.range (gradient H)) ∧
      Function.Injective (gradient H) ∧
      ContDiffOn ℝ 1 (legendreDualPotential H) (Set.range (gradient H)) ∧
      StrictConvexOn ℝ (Set.range (gradient H)) (legendreDualPotential H) ∧
      (∀ x : E, gradient (legendreDualPotential H) (gradient H x) = x) ∧
      (∀ y ∈ Set.range (gradient H), gradient H (gradient (legendreDualPotential H) y) = y) := by
  have heq : legendreDualPotential H =
      fun y ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (H z : EReal)) y).toReal :=
    funext (legendreDualPotential_def H)
  rw [heq]
  exact ⟨hconv.isOpen_range_gradient hdiff, hconv.convex_range_gradient hdiff,
    hconv.injective_gradient hdiff, hconv.contDiffOn_one_fenchelConjugate_toReal hdiff,
    hconv.strictConvexOn_fenchelConjugate_toReal hdiff,
    hconv.gradient_fenchelConjugate_gradient hdiff,
    fun _ hy ↦ hconv.gradient_gradient_fenchelConjugate hdiff hy⟩

private lemma strictConvexOn_half_norm_sq :
    StrictConvexOn ℝ Set.univ (fun X : E ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hident : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    calc
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2
        = (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - ‖a • u + b • v‖ ^ 2 := by rw [hab, one_mul]
      _ = a * b * ‖u - v‖ ^ 2 := by
            rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
              Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, real_inner_smul_left,
              real_inner_smul_right]; ring
  linarith [mul_pos (mul_pos ha hb) (pow_pos (norm_sub_pos_iff.mpr huv) 2)]

/-- Global strict convexity of `proxPotential G lam T y t`. -/
theorem strictConvexOn_proxPotential {G : E → Y → ℝ} {lam T : ℝ} {y : Y} {t : ℝ}
    (hlam : 0 < lam) (ht : t ≤ T) (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y)) :
    StrictConvexOn ℝ Set.univ (proxPotential G lam T y t) :=
  strictConvexOn_half_norm_sq.add_convexOn (hG_conv.smul (div_nonneg (sub_nonneg.mpr ht) hlam.le))

/-- `HasGradientAt` formula for `proxPotential`. -/
theorem hasGradientAt_proxPotential [CompleteSpace E] {G : E → Y → ℝ} (lam T : ℝ) {y : Y}
    (t : ℝ) (X : E) (hG_diff : DifferentiableAt ℝ (fun W ↦ G W y) X) :
    HasGradientAt (proxPotential G lam T y t)
      (X + ((T - t) / lam) • gradient (fun W ↦ G W y) X) X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : proxPotential G lam T y t =
      fun W ↦ (1 / 2 : ℝ) * ‖W‖ ^ 2 + ((T - t) / lam) * G W y :=
    funext (proxPotential_def G lam T y t)
  rw [heq]
  refine (((hasFDerivAt_id X).norm_sq.const_mul (1 / 2 : ℝ)).add
    (hG_diff.hasGradientAt.hasFDerivAt.const_mul ((T - t) / lam))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    coe_innerSL_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, toDual_apply_apply,
    inner_add_left, real_inner_smul_left]
  ring

/-- Gradient formula for `proxPotential`. -/
theorem gradient_proxPotential [CompleteSpace E] {G : E → Y → ℝ} (lam T : ℝ) {y : Y}
    (t : ℝ) (X : E) (hG_diff : DifferentiableAt ℝ (fun W ↦ G W y) X) :
    gradient (proxPotential G lam T y t) X =
      X + ((T - t) / lam) • gradient (fun W ↦ G W y) X :=
  (hasGradientAt_proxPotential lam T t X hG_diff).gradient

private lemma inner_gradient_sub_nonneg [CompleteSpace E] {u : E → ℝ}
    (hu : ConvexOn ℝ Set.univ u) (hd : Differentiable ℝ u) (x₁ x₂ : E) :
    0 ≤ ⟪gradient u x₁ - gradient u x₂, x₁ - x₂⟫_ℝ := by
  have h1 := hu.inner_gradient_sub_le (hd x₁) x₂
  have h2 := hu.inner_gradient_sub_le (hd x₂) x₁
  rw [inner_sub_right] at h1 h2
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- Global bijectivity of $\nabla F_t$ when $\lambda > 0$, $t \le T$, and $G(\cdot, y)$ is globally
convex and differentiable on finite-dimensional $E$. -/
theorem bijective_gradient_proxPotential [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} {t : ℝ} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_diff : Differentiable ℝ (fun W ↦ G W y)) :
    Function.Bijective (gradient (proxPotential G lam T y t)) := by
  have hF_diff : Differentiable ℝ (proxPotential G lam T y t) := fun W ↦
    (hasGradientAt_proxPotential lam T t W (hG_diff W)).differentiableAt
  refine ⟨(strictConvexOn_proxPotential hlam ht hG_conv).injective_gradient hF_diff, fun z ↦ ?_⟩
  let c : ℝ := (T - t) / lam
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr ht) hlam.le
  let g0 : E := gradient (fun W ↦ G W y) 0
  let M : ℝ := c * ‖g0‖ + ‖z‖
  let R : ℝ := 2 * M + 1
  have hR : 0 < R := by dsimp [R, M]; positivity
  let φ : E → ℝ := fun W ↦ proxPotential G lam T y t W - ⟪z, W⟫_ℝ
  obtain ⟨W₀, _, hW₀_min⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR.le⟩
    (hF_diff.continuous.sub (continuous_const.inner continuous_id)).continuousOn
  have hW₀_global : IsMinOn φ Set.univ W₀ := fun W _ ↦ by
    by_cases hball : W ∈ closedBall (0 : E) R
    · exact hW₀_min hball
    · have hgt : R < ‖W‖ := by simpa [mem_closedBall_zero_iff] using hball
      have hsupp := hG_conv.inner_gradient_sub_le (hG_diff 0) W
      rw [sub_zero] at hsupp
      change ⟪g0, W⟫_ℝ ≤ G W y - G 0 y at hsupp
      have hg0_bound : -‖g0‖ * ‖W‖ ≤ ⟪g0, W⟫_ℝ := by
        linarith [abs_real_inner_le_norm g0 W, neg_abs_le ⟪g0, W⟫_ℝ]
      have hz_bound : ⟪z, W⟫_ℝ ≤ ‖z‖ * ‖W‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm z W)
      have hcG : c * G 0 y - c * ‖g0‖ * ‖W‖ ≤ c * G W y := by
        linarith [mul_le_mul_of_nonneg_left (by linarith : G 0 y - ‖g0‖ * ‖W‖ ≤ G W y) hc]
      have hφ0 : φ W₀ ≤ c * G 0 y := by
        simpa [φ, proxPotential_apply, c] using hW₀_min (mem_closedBall_self hR.le)
      have hquad : 0 < (1 / 2 : ℝ) * ‖W‖ ^ 2 - M * ‖W‖ := by
        have hW_pos : 0 < ‖W‖ := lt_trans hR hgt
        have hW_gt : 2 * M < ‖W‖ := by dsimp [R] at hgt; linarith
        nlinarith
      dsimp only [φ, proxPotential_apply, M] at hquad ⊢
      change φ W₀ ≤ (1 / 2 : ℝ) * ‖W‖ ^ 2 + c * G W y - ⟪z, W⟫_ℝ
      linarith
  have hderiv : HasFDerivAt φ (toDual ℝ E (gradient (proxPotential G lam T y t) W₀ - z)) W₀ := by
    have hsub := (hF_diff W₀).hasGradientAt.hasFDerivAt.sub (toDual ℝ E z).hasFDerivAt
    rwa [← map_sub] at hsub
  have hfd0 := (hW₀_global.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hderiv
  have hzero : gradient (proxPotential G lam T y t) W₀ - z = 0 :=
    (toDual ℝ E).injective (by simpa only [map_zero] using hfd0)
  exact ⟨W₀, sub_eq_zero.mp hzero⟩

/-- Inverse proximal terminal-state operator $Z(X, t) = (\nabla F_t)^{-1}(X)$ solving
$Z + \frac{T - t}{\lambda} \nabla G(Z, y) = X$. -/
def proxTerminal [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (t : ℝ) (X : E) : E := by
  classical
  exact if h : ∃ Z : E, Z + ((T - t) / lam) • gradient (fun W ↦ G W y) Z = X then
    Classical.choose h
  else
    X

theorem proxTerminal_def [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (t : ℝ) (X : E) :
    proxTerminal G lam T y t X = by
      classical
      exact if h : ∃ Z : E, Z + ((T - t) / lam) • gradient (fun W ↦ G W y) Z = X then
        Classical.choose h
      else
        X := by
  rfl

/-- Proximal optimality equation
$\mathrm{proxTerminal}\;X + \frac{T - t}{\lambda}\nabla G(\mathrm{proxTerminal}\;X, y) = X$. -/
theorem proxTerminal_add_grad [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {t : ℝ} (X : E) (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    proxTerminal G lam T y t X +
        ((T - t) / lam) • gradient (fun W ↦ G W y) (proxTerminal G lam T y t X) = X := by
  classical
  have hG_diff : Differentiable ℝ (fun W ↦ G W y) := hG_c1.differentiable one_ne_zero
  obtain ⟨Z, hZ⟩ := (bijective_gradient_proxPotential hlam ht hG_conv hG_diff).2 X
  rw [gradient_proxPotential lam T t Z (hG_diff Z)] at hZ
  have hex : ∃ Z : E, Z + ((T - t) / lam) • gradient (fun W ↦ G W y) Z = X := ⟨Z, hZ⟩
  simp only [proxTerminal_def, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `proxTerminal`. -/
theorem proxTerminal_unique [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {t : ℝ} {Z X : E} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    Z + ((T - t) / lam) • gradient (fun W ↦ G W y) Z = X ↔
      Z = proxTerminal G lam T y t X := by
  have hG_diff : Differentiable ℝ (fun W ↦ G W y) := hG_c1.differentiable one_ne_zero
  have hinj := (bijective_gradient_proxPotential hlam ht hG_conv hG_diff).1
  refine ⟨fun hZ ↦ hinj ?_, fun hEq ↦ hEq ▸ proxTerminal_add_grad X hlam ht hG_conv hG_c1⟩
  rw [gradient_proxPotential lam T t Z (hG_diff Z),
    gradient_proxPotential lam T t _ (hG_diff _), hZ,
    proxTerminal_add_grad X hlam ht hG_conv hG_c1]

/-- At terminal time $t = T$, `proxTerminal G lam T y T X = X`. -/
@[simp]
theorem proxTerminal_at_terminal [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E) :
    proxTerminal G lam T y T X = X := by
  classical
  have hex : ∃ Z : E, Z + ((T - T) / lam) • gradient (fun W ↦ G W y) Z = X := ⟨X, by simp⟩
  simp only [proxTerminal_def, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have hzero : ((T - T) / lam) • gradient (fun W ↦ G W y) (Classical.choose hex) = 0 := by simp
  rw [hzero, add_zero] at hspec
  exact hspec

/-- Joint state-and-time stability estimate for `proxTerminal` on $E \times (-\infty, T]$. -/
theorem norm_proxTerminal_sub_joint_le [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} {t₁ t₂ : ℝ} (X₁ X₂ : E) (hlam : 0 < lam) (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    ‖proxTerminal G lam T y t₁ X₁ - proxTerminal G lam T y t₂ X₂‖ ≤
      ‖X₁ - X₂‖ +
        (|t₁ - t₂| / lam) * ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y t₂ X₂)‖ := by
  have hG_diff : Differentiable ℝ (fun W ↦ G W y) := hG_c1.differentiable one_ne_zero
  let Z₁ := proxTerminal G lam T y t₁ X₁
  let Z₂ := proxTerminal G lam T y t₂ X₂
  let g₁ := gradient (fun W ↦ G W y) Z₁
  let g₂ := gradient (fun W ↦ G W y) Z₂
  have h1 : Z₁ + ((T - t₁) / lam) • g₁ = X₁ := proxTerminal_add_grad X₁ hlam ht₁ hG_conv hG_c1
  have h2 : Z₂ + ((T - t₂) / lam) • g₂ = X₂ := proxTerminal_add_grad X₂ hlam ht₂ hG_conv hG_c1
  have hdiff : (Z₁ - Z₂) + ((T - t₁) / lam) • (g₁ - g₂) =
      (X₁ - X₂) + ((t₁ - t₂) / lam) • g₂ := by
    calc
      (Z₁ - Z₂) + ((T - t₁) / lam) • (g₁ - g₂)
        = (Z₁ + ((T - t₁) / lam) • g₁) - (Z₂ + ((T - t₂) / lam) • g₂) +
            (((T - t₂) / lam) - ((T - t₁) / lam)) • g₂ := by rw [smul_sub, sub_smul]; abel
      _ = (X₁ - X₂) + ((t₁ - t₂) / lam) • g₂ := by
            rw [h1, h2, show (T - t₂) / lam - (T - t₁) / lam = (t₁ - t₂) / lam by ring]
  have hmono : 0 ≤ ((T - t₁) / lam) * ⟪g₁ - g₂, Z₁ - Z₂⟫_ℝ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr ht₁) hlam.le)
      (inner_gradient_sub_nonneg hG_conv hG_diff Z₁ Z₂)
  have hsq : ‖Z₁ - Z₂‖ ^ 2 ≤ (‖X₁ - X₂‖ + (|t₁ - t₂| / lam) * ‖g₂‖) * ‖Z₁ - Z₂‖ := by
    have hinner := congr_arg (fun v ↦ ⟪v, Z₁ - Z₂⟫_ℝ) hdiff
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
    have hcs1 : ⟪X₁ - X₂, Z₁ - Z₂⟫_ℝ ≤ ‖X₁ - X₂‖ * ‖Z₁ - Z₂‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hcs2 : ((t₁ - t₂) / lam) * ⟪g₂, Z₁ - Z₂⟫_ℝ ≤
        (|t₁ - t₂| / lam) * ‖g₂‖ * ‖Z₁ - Z₂‖ := by
      calc
        ((t₁ - t₂) / lam) * ⟪g₂, Z₁ - Z₂⟫_ℝ
          ≤ |((t₁ - t₂) / lam) * ⟪g₂, Z₁ - Z₂⟫_ℝ| := le_abs_self _
        _ = (|t₁ - t₂| / lam) * |⟪g₂, Z₁ - Z₂⟫_ℝ| := by rw [abs_mul, abs_div, abs_of_pos hlam]
        _ ≤ (|t₁ - t₂| / lam) * (‖g₂‖ * ‖Z₁ - Z₂‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ = (|t₁ - t₂| / lam) * ‖g₂‖ * ‖Z₁ - Z₂‖ := by ring
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (Z₁ - Z₂)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos

/-- Spatial $1$-nonexpansiveness of `proxTerminal`. -/
theorem norm_proxTerminal_sub_le [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {t : ℝ} (X₁ X₂ : E) (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    ‖proxTerminal G lam T y t X₁ - proxTerminal G lam T y t X₂‖ ≤ ‖X₁ - X₂‖ := by
  simpa using norm_proxTerminal_sub_joint_le X₁ X₂ hlam ht ht hG_conv hG_c1

/-- Joint continuity of `(X, t) ↦ proxTerminal G lam T y t X` on $E \times (-\infty, T]$. -/
theorem continuousOn_proxTerminal_uncurry [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} (hlam : 0 < lam) (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    ContinuousOn (fun p : E × ℝ ↦ proxTerminal G lam T y p.2 p.1) (Set.univ ×ˢ Set.Iic T) := by
  intro ⟨X₀, t₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let g0 := gradient (fun W ↦ G W y) (proxTerminal G lam T y t₀ X₀)
  let C : ℝ := ‖g0‖ / lam + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min (ε / 2) (ε / (2 * C)), lt_min (half_pos hε) (div_pos hε (by positivity)), ?_⟩
  rintro ⟨X, t⟩ hp hdist
  have hdX : ‖X - X₀‖ < ε / 2 :=
    (dist_eq_norm X X₀).symm.trans_lt
      ((le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _)))
  have hdt : |t - t₀| < ε / (2 * C) :=
    (Real.dist_eq t t₀).symm.trans_lt
      ((le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _)))
  have hbound := norm_proxTerminal_sub_joint_le X X₀ hlam hp.2 hp₀.2 hG_conv hG_c1
  have hleC : (|t - t₀| / lam) * ‖g0‖ ≤ |t - t₀| * C := by
    have h1 : ‖g0‖ / lam ≤ C := by change ‖g0‖ / lam ≤ ‖g0‖ / lam + 1; linarith
    calc
      (|t - t₀| / lam) * ‖g0‖ = |t - t₀| * (‖g0‖ / lam) := by ring
      _ ≤ |t - t₀| * C := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have ht_term : (|t - t₀| / lam) * ‖g0‖ < ε / 2 := by
    calc
      (|t - t₀| / lam) * ‖g0‖ ≤ |t - t₀| * C := hleC
      _ < (ε / (2 * C)) * C := mul_lt_mul_of_pos_right hdt hC
      _ = ε / 2 := by field_simp [hC.ne']
  rw [dist_eq_norm]
  change ‖proxTerminal G lam T y t X - proxTerminal G lam T y t₀ X₀‖ < ε
  linarith

/-- Global inverse-gradient property: `proxTerminal G lam T y t` is the
gradient of the globally $C^1$ strictly convex dual potential of `proxPotential G lam T y t`. -/
theorem proxTerminal_eq_gradient_legendreDualPotential [FiniteDimensional ℝ E] {G : E → Y → ℝ}
    {lam T : ℝ} {y : Y} {t : ℝ} (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    let ψ := legendreDualPotential (proxPotential G lam T y t)
    ContDiff ℝ 1 ψ ∧ StrictConvexOn ℝ Set.univ ψ ∧
      ∀ X : E, proxTerminal G lam T y t X = gradient ψ X := by
  intro ψ
  have hG_diff : Differentiable ℝ (fun W ↦ G W y) := hG_c1.differentiable one_ne_zero
  have hF_conv := strictConvexOn_proxPotential hlam ht hG_conv
  have hF_diff : Differentiable ℝ (proxPotential G lam T y t) := fun W ↦
    (hasGradientAt_proxPotential lam T t W (hG_diff W)).differentiableAt
  have hrange : Set.range (gradient (proxPotential G lam T y t)) = Set.univ :=
    (bijective_gradient_proxPotential hlam ht hG_conv hG_diff).2.range_eq
  obtain ⟨_, _, _, hc1_on, hstrict_on, hleft_inv, _⟩ := lemma_strict_convex_global hF_conv hF_diff
  rw [hrange] at hc1_on hstrict_on
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ (hc1_on x (mem_univ x)).contDiffAt Filter.univ_mem,
    hstrict_on, fun X ↦ ?_⟩
  let Z := proxTerminal G lam T y t X
  have hgradZ : gradient (proxPotential G lam T y t) Z = X := by
    rw [gradient_proxPotential lam T t Z (hG_diff Z)]
    exact proxTerminal_add_grad X hlam ht hG_conv hG_c1
  dsimp only [ψ]
  change Z = gradient (legendreDualPotential (proxPotential G lam T y t)) X
  rw [← hgradZ]
  exact (hleft_inv Z).symm

/-! ### 2. Variational Derivative, Control Hamiltonian, Value Function & HJB PDE -/

/-- Mean-field terminal cost functional $\mathcal{G}(\rho) = \int g(z)\,\rho(z)\,d\nu(z)$. -/
def terminalDensityFunctional {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (g ρ : Z → ℝ) : ℝ :=
  ∫ z, g z * ρ z ∂ν

theorem terminalDensityFunctional_def {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (g ρ : Z → ℝ) :
    terminalDensityFunctional ν g ρ = ∫ z, g z * ρ z ∂ν := by
  rfl

@[simp]
theorem terminalDensityFunctional_apply {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (g ρ : Z → ℝ) :
    terminalDensityFunctional ν g ρ = ∫ z, g z * ρ z ∂ν := by
  rfl

/-- First variation of `terminalDensityFunctional`, identifying $\frac{\delta \mathcal{G}}{\delta
\rho}$ with $g$. -/
theorem hasDerivAt_terminalDensityFunctional {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    {g ρ w : Z → ℝ} (hρ : Integrable (fun z ↦ g z * ρ z) ν)
    (hw : Integrable (fun z ↦ g z * w z) ν) :
    HasDerivAt (fun h : ℝ ↦ terminalDensityFunctional ν g (fun z ↦ ρ z + h * w z))
      (∫ z, g z * w z ∂ν) 0 := by
  have heq : (fun h : ℝ ↦ terminalDensityFunctional ν g (fun z ↦ ρ z + h * w z)) =
      fun h : ℝ ↦ (∫ z, g z * ρ z ∂ν) + h * ∫ z, g z * w z ∂ν := by
    ext h
    have hlin : (fun z ↦ g z * (ρ z + h * w z)) = fun z ↦ g z * ρ z + h * (g z * w z) := by
      ext z; ring
    rw [terminalDensityFunctional_apply, hlin, integral_add hρ (hw.const_mul h), integral_const_mul]
  rw [heq]
  have hd := ((hasDerivAt_id (0 : ℝ)).mul_const (∫ z, g z * w z ∂ν)).const_add
    (∫ z, g z * ρ z ∂ν)
  rwa [one_mul] at hd

/-- Completing-the-square identity for `controlHamiltonianVal`. -/
theorem controlHamiltonianVal_eq_sub_sq {lam : ℝ} (hlam : lam ≠ 0) (P v : E) :
    controlHamiltonianVal lam P v =
      (1 / (2 * lam)) * ‖P‖ ^ 2 - (lam / 2) * ‖v + (1 / lam) • P‖ ^ 2 := by
  rw [controlHamiltonianVal_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm P v]
  field_simp [hlam]
  ring

/-- For $\lambda > 0$, `controlHamiltonianVal lam P` attains its unique global maximum
$\frac{1}{2\lambda}\|P\|^2$ at $v = -\frac{1}{\lambda} P$. -/
theorem isGreatest_controlHamiltonianVal {lam : ℝ} (hlam : 0 < lam) (P : E) :
    IsGreatest (Set.range (controlHamiltonianVal lam P)) ((1 / (2 * lam)) * ‖P‖ ^ 2) ∧
      ∀ v : E, controlHamiltonianVal lam P v = (1 / (2 * lam)) * ‖P‖ ^ 2 ↔
        v = -(1 / lam) • P := by
  refine ⟨⟨⟨-(1 / lam) • P, ?_⟩, ?_⟩, fun v ↦ ?_⟩
  · rw [controlHamiltonianVal_eq_sub_sq hlam.ne', ← add_smul, neg_add_cancel, zero_smul, norm_zero]
    ring
  · rintro _ ⟨v, rfl⟩
    rw [controlHamiltonianVal_eq_sub_sq hlam.ne']
    nlinarith [sq_nonneg ‖v + (1 / lam) • P‖]
  · rw [controlHamiltonianVal_eq_sub_sq hlam.ne']
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq : ‖v + (1 / lam) • P‖ ^ 2 = 0 := by nlinarith
      have hzero : v + (1 / lam) • P = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hzero
    · rw [h, ← add_smul, neg_add_cancel, zero_smul, norm_zero]
      ring

/-- Closed-form quadratic Hamiltonian $H_\lambda(P) = \frac{1}{2\lambda}\|P\|^2$ for $\lambda >
0$. -/
theorem controlHamiltonian_eq_norm_sq {lam : ℝ} (hlam : 0 < lam) (P : E) :
    controlHamiltonian lam P = (1 / (2 * lam)) * ‖P‖ ^ 2 := by
  rw [controlHamiltonian_def]
  exact (isGreatest_controlHamiltonianVal hlam P).1.csSup_eq

/-- Gradient of the control Hamiltonian: $\nabla_P H_\lambda(P) = \frac{1}{\lambda} P$ for
$\lambda > 0$. -/
theorem gradient_controlHamiltonian [CompleteSpace E] {lam : ℝ} (hlam : 0 < lam) (P : E) :
    gradient (controlHamiltonian lam) P = (1 / lam) • P := by
  have heq : controlHamiltonian (E := E) lam = fun W ↦ (1 / (2 * lam)) * ‖W‖ ^ 2 :=
    funext (controlHamiltonian_eq_norm_sq hlam)
  rw [heq]
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine ((hasFDerivAt_id P).norm_sq.const_mul (1 / (2 * lam))).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    coe_innerSL_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, toDual_apply_apply,
    real_inner_smul_left]
  field_simp [hlam.ne']

/-- Degeneracy (unboundedness above) of `controlHamiltonianVal lam P` when $\lambda \le 0$. -/
theorem not_bddAbove_controlHamiltonianVal_of_nonpos {lam : ℝ} {P : E}
    (hdeg : (lam = 0 ∧ P ≠ 0) ∨ (lam < 0 ∧ Nontrivial E)) :
    ¬ BddAbove (Set.range (controlHamiltonianVal lam P)) := by
  rintro ⟨M, hM⟩
  rcases hdeg with ⟨rfl, hP⟩ | ⟨hlam, hE⟩
  · have hP_sq : 0 < ‖P‖ ^ 2 := pow_pos (norm_pos_iff.mpr hP) 2
    let c : ℝ := (max M 0 + 1) / ‖P‖ ^ 2
    have hle : controlHamiltonianVal 0 P (-c • P) ≤ M := hM ⟨-c • P, rfl⟩
    rw [controlHamiltonianVal_apply, zero_div, zero_mul, sub_zero, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hle
    have hc : -(-c * ‖P‖ ^ 2) = max M 0 + 1 := by dsimp [c]; field_simp [hP_sq.ne']
    linarith [le_max_left M 0]
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hv₀_sq : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv₀) 2
    let a : ℝ := (-lam / 2) * ‖v₀‖ ^ 2
    have ha : 0 < a := mul_pos (by linarith) hv₀_sq
    let b : ℝ := ‖P‖ * ‖v₀‖
    let R : ℝ := (b + max M 0 + 1) / a + 1
    have hR : 1 ≤ R := by
      dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ b + max M 0 + 1) ha.le]
    have hle : controlHamiltonianVal lam P (R • v₀) ≤ M := hM ⟨R • v₀, rfl⟩
    have hval : controlHamiltonianVal lam P (R • v₀) = -R * ⟪P, v₀⟫_ℝ + a * R ^ 2 := by
      rw [controlHamiltonianVal_apply, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by linarith : 0 ≤ R), mul_pow]
      dsimp [a]; ring
    rw [hval] at hle
    have hcs : -R * b ≤ -R * ⟪P, v₀⟫_ℝ := by
      have habs : ⟪P, v₀⟫_ℝ ≤ b := (le_abs_self _).trans (abs_real_inner_le_norm P v₀)
      nlinarith
    have haR : b + max M 0 + 1 < a * R := by
      have hcalc : a * R = b + max M 0 + 1 + a := by dsimp [R]; field_simp [ha.ne']
      linarith
    have hgt : max M 0 + 1 < a * R ^ 2 - R * b := by
      have h1 : R * (b + max M 0 + 1) < R * (a * R) := mul_lt_mul_of_pos_left haR (by linarith)
      have h2 : max M 0 + 1 ≤ R * (max M 0 + 1) :=
        le_mul_of_one_le_left (by positivity) hR
      nlinarith
    linarith [le_max_left M 0]

/-- Optimal feedback velocity field
$f^*(X, t) = -\frac{1}{\lambda}\nabla G(\mathrm{proxTerminal}\;G\;\lambda\;T\;y\;t\;X, y)$. -/
def optimalVelocityField [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E)
    (t : ℝ) : E :=
  -(1 / lam) • gradient (fun W ↦ G W y) (proxTerminal G lam T y t X)

theorem optimalVelocityField_def [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E)
    (t : ℝ) :
    optimalVelocityField G lam T y X t =
      -(1 / lam) • gradient (fun W ↦ G W y) (proxTerminal G lam T y t X) := by
  rfl

@[simp]
theorem optimalVelocityField_apply [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E)
    (t : ℝ) :
    optimalVelocityField G lam T y X t =
      -(1 / lam) • gradient (fun W ↦ G W y) (proxTerminal G lam T y t X) := by
  rfl

/-- Closed-form HJB value potential
$\Phi_y(X, t) = G(Z(X, t), y) + \frac{T - t}{2\lambda}\|\nabla G(Z(X, t), y)\|^2$. -/
def valuePotential [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E) (t : ℝ) : ℝ :=
  G (proxTerminal G lam T y t X) y +
    ((T - t) / (2 * lam)) * ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y t X)‖ ^ 2

theorem valuePotential_def [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E)
    (t : ℝ) :
    valuePotential G lam T y X t =
      G (proxTerminal G lam T y t X) y +
        ((T - t) / (2 * lam)) *
          ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y t X)‖ ^ 2 := by
  rfl

@[simp]
theorem valuePotential_apply [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E)
    (t : ℝ) :
    valuePotential G lam T y X t =
      G (proxTerminal G lam T y t X) y +
        ((T - t) / (2 * lam)) *
          ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y t X)‖ ^ 2 := by
  rfl

/-- Terminal boundary condition $\Phi_y(X, T) = G(X, y)$. -/
theorem valuePotential_terminal [CompleteSpace E] (G : E → Y → ℝ) (lam T : ℝ) (y : Y) (X : E) :
    valuePotential G lam T y X T = G X y := by
  simp [valuePotential_apply]

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt φ (φ' s) (Set.Icc a b) s)
    (hcont' : ContinuousOn φ' (Set.Icc a b)) :
    ∫ s in a..b, φ' s = φ b - φ a := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun s hs ↦ (hderiv s hs).continuousWithinAt)
      (fun s hs ↦ (hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hcont'.intervalIntegrable_of_Icc hab)

/-- Fundamental quadratic-excess optimality identity for `controlSampleObjective`. -/
theorem controlSampleObjective_ge_valuePotential_add_excess [FiniteDimensional ℝ E]
    {G : E → Y → ℝ} {lam t T : ℝ} {y : Y} {X : E} {γ u : ℝ → E}
    (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y))
    (hcurve : IsControlledCurve t T X γ u) :
    valuePotential G lam T y X t +
        (lam / 2) * ∫ s in t..T, ‖u s - optimalVelocityField G lam T y X t‖ ^ 2 ≤
      controlSampleObjective G lam t T y γ u := by
  obtain ⟨hγt, hu_cont, hγ_deriv⟩ := isControlledCurve_iff.mp hcurve
  have hG_diff : Differentiable ℝ (fun W ↦ G W y) := hG_c1.differentiable one_ne_zero
  let Z := proxTerminal G lam T y t X
  let g := gradient (fun W ↦ G W y) Z
  let vstar := optimalVelocityField G lam T y X t
  have hZ : Z + ((T - t) / lam) • g = X := proxTerminal_add_grad X hlam ht hG_conv hG_c1
  have hsupp : G Z y + ⟪g, γ T - Z⟫_ℝ ≤ G (γ T) y := by
    have h := hG_conv.inner_gradient_sub_le (hG_diff Z) (γ T)
    change ⟪g, γ T - Z⟫_ℝ ≤ G (γ T) y - G Z y at h
    linarith
  have hftc : ∫ s in t..T, ⟪g, u s⟫_ℝ = ⟪g, γ T⟫_ℝ - ⟪g, X⟫_ℝ := by
    rw [← hγt]
    refine integral_eq_sub_of_hasDerivWithinAt_Icc (φ := fun s ↦ ⟪g, γ s⟫_ℝ) ht (fun s hs ↦ ?_)
      (continuousOn_const.inner hu_cont)
    exact ((innerSL ℝ g).hasFDerivAt (x := γ s)).comp_hasDerivWithinAt s (hγ_deriv s hs)
  have hinner_split : ⟪g, γ T - Z⟫_ℝ =
      (∫ s in t..T, ⟪g, u s⟫_ℝ) + ((T - t) / lam) * ‖g‖ ^ 2 := by
    have hXZ : X - Z = ((T - t) / lam) • g := (eq_sub_of_add_eq' hZ).symm
    have hdecomp : γ T - Z = (γ T - X) + (X - Z) := by abel
    rw [hdecomp, inner_add_right, inner_sub_right, hXZ, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hftc]
  have hint_u2 : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume t T :=
    (hu_cont.norm.pow 2).intervalIntegrable_of_Icc ht
  have hint_gu : IntervalIntegrable (fun s ↦ ⟪g, u s⟫_ℝ) volume t T :=
    (continuousOn_const.inner hu_cont).intervalIntegrable_of_Icc ht
  have hint_ex : IntervalIntegrable (fun s ↦ (lam / 2) * ‖u s - vstar‖ ^ 2) volume t T :=
    (continuousOn_const.mul ((hu_cont.sub continuousOn_const).norm.pow 2)).intervalIntegrable_of_Icc
      ht
  have hpt (s : ℝ) :
      (lam / 2) * ‖u s‖ ^ 2 + ⟪g, u s⟫_ℝ =
        (lam / 2) * ‖u s - vstar‖ ^ 2 - (1 / (2 * lam)) * ‖g‖ ^ 2 := by
    have hv : u s - vstar = u s + (1 / lam) • g := by
      change u s - (-(1 / lam)) • g = u s + (1 / lam) • g
      rw [neg_smul, sub_neg_eq_add]
    rw [hv, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hlam).le, mul_pow,
      real_inner_smul_right, real_inner_comm (u s) g]
    field_simp [hlam.ne']
    ring
  have hint_ident :
      (lam / 2) * (∫ s in t..T, ‖u s‖ ^ 2) + ∫ s in t..T, ⟪g, u s⟫_ℝ =
        (lam / 2) * (∫ s in t..T, ‖u s - vstar‖ ^ 2) - ((T - t) / (2 * lam)) * ‖g‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hint_u2.const_mul _) hint_gu]
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub hint_ex intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hhalf : ((T - t) / lam) * ‖g‖ ^ 2 - ((T - t) / (2 * lam)) * ‖g‖ ^ 2 =
      ((T - t) / (2 * lam)) * ‖g‖ ^ 2 := by ring
  rw [controlSampleObjective_apply, valuePotential_apply]
  change G Z y + ((T - t) / (2 * lam)) * ‖g‖ ^ 2 +
      (lam / 2) * ∫ s in t..T, ‖u s - vstar‖ ^ 2 ≤ _
  linarith

/-- Variational characterization of `valuePotential`. -/
theorem valuePotential_eq_sInf [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam t T : ℝ} {y : Y}
    (X : E) (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    valuePotential G lam T y X t =
      sInf {c | ∃ γ u, IsControlledCurve t T X γ u ∧
        c = controlSampleObjective G lam t T y γ u} := by
  refine (IsLeast.csInf_eq ⟨?_, ?_⟩).symm
  · let vstar := optimalVelocityField G lam T y X t
    let γ : ℝ → E := fun s ↦ X + (s - t) • vstar
    let u : ℝ → E := fun _ ↦ vstar
    refine ⟨γ, u, isControlledCurve_iff.mpr ⟨by simp [γ], continuousOn_const, fun s _ ↦ ?_⟩, ?_⟩
    · have hd : HasDerivAt γ vstar s := by
        have h1 : HasDerivAt (fun s : ℝ ↦ X + (s - t) • vstar) vstar s := by
          simpa using (((hasDerivAt_id s).sub_const t).smul_const vstar).const_add X
        exact h1
      exact hd.hasDerivWithinAt
    · let Z := proxTerminal G lam T y t X
      let g := gradient (fun W ↦ G W y) Z
      have hZ : Z + ((T - t) / lam) • g = X := proxTerminal_add_grad X hlam ht hG_conv hG_c1
      have hγT : γ T = Z := by
        change X + (T - t) • (-(1 / lam)) • g = Z
        rw [smul_smul, show (T - t) * -(1 / lam) = -((T - t) / lam) by ring, neg_smul,
          ← sub_eq_add_neg, ← hZ, add_sub_cancel_right]
      have hv_sq : ‖vstar‖ ^ 2 = (1 / lam) ^ 2 * ‖g‖ ^ 2 := by
        change ‖(-(1 / lam)) • g‖ ^ 2 = _
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
      rw [controlSampleObjective_apply, valuePotential_apply, hγT]
      dsimp [u]
      rw [intervalIntegral.integral_const, smul_eq_mul, hv_sq]
      change G Z y + ((T - t) / (2 * lam)) * ‖g‖ ^ 2 =
        G Z y + lam / 2 * ((T - t) * ((1 / lam) ^ 2 * ‖g‖ ^ 2))
      field_simp [hlam.ne']
  · rintro _ ⟨γ, u, hcurve, rfl⟩
    have hex := controlSampleObjective_ge_valuePotential_add_excess hlam ht hG_conv hG_c1 hcurve
    have hnonneg : 0 ≤ (lam / 2) *
        ∫ s in t..T, ‖u s - optimalVelocityField G lam T y X t‖ ^ 2 :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
    linarith

private lemma valuePotential_sub_spatial_ge [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} {t : ℝ} (X W : E) (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun U ↦ G U y))
    (hG_c1 : ContDiff ℝ 1 (fun U ↦ G U y)) :
    ⟪gradient (fun U ↦ G U y) (proxTerminal G lam T y t X), W - X⟫_ℝ ≤
      valuePotential G lam T y W t - valuePotential G lam T y X t := by
  have hG_diff : Differentiable ℝ (fun U ↦ G U y) := hG_c1.differentiable one_ne_zero
  let c : ℝ := (T - t) / lam
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr ht) hlam.le
  let ZX := proxTerminal G lam T y t X
  let ZW := proxTerminal G lam T y t W
  let gX := gradient (fun U ↦ G U y) ZX
  let gW := gradient (fun U ↦ G U y) ZW
  have hX : ZX + c • gX = X := proxTerminal_add_grad X hlam ht hG_conv hG_c1
  have hW : ZW + c • gW = W := proxTerminal_add_grad W hlam ht hG_conv hG_c1
  have hZsub : ZW - ZX = (W - X) - c • (gW - gX) := by
    calc
      ZW - ZX = (ZW + c • gW) - (ZX + c • gX) - c • (gW - gX) := by rw [smul_sub]; abel
      _ = (W - X) - c • (gW - gX) := by rw [hX, hW]
  have hsupp := hG_conv.inner_gradient_sub_le (hG_diff ZX) ZW
  change ⟪gX, ZW - ZX⟫_ℝ ≤ G ZW y - G ZX y at hsupp
  rw [hZsub, inner_sub_right, real_inner_smul_right] at hsupp
  have hsq : (c / 2) * (‖gW‖ ^ 2 - ‖gX‖ ^ 2) - c * ⟪gX, gW - gX⟫_ℝ =
      (c / 2) * ‖gW - gX‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm gW gX]
    ring
  have hnonneg : 0 ≤ (c / 2) * ‖gW - gX‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hc2 : (T - t) / (2 * lam) = c / 2 := by dsimp [c]; ring
  rw [valuePotential_apply, valuePotential_apply, hc2]
  change ⟪gX, W - X⟫_ℝ ≤ G ZW y + (c / 2) * ‖gW‖ ^ 2 - (G ZX y + (c / 2) * ‖gX‖ ^ 2)
  linarith

private lemma continuous_gradient_of_contDiff_one [CompleteSpace E] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
  have heq : gradient u = fun x ↦ (toDual ℝ E).symm (fderiv ℝ u x) := rfl
  rw [heq]
  exact (toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

/-- `HasGradientAt` characterization of `valuePotential` in the spatial variable. -/
theorem hasGradientAt_valuePotential [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} {t : ℝ} (X : E) (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    HasGradientAt (fun W ↦ valuePotential G lam T y W t)
      (gradient (fun W ↦ G W y) (proxTerminal G lam T y t X)) X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g : E → E := fun W ↦ gradient (fun U ↦ G U y) (proxTerminal G lam T y t W)
  have hg_cont : Continuous g := by
    refine (continuous_gradient_of_contDiff_one hG_c1).comp ?_
    refine continuous_iff_continuousAt.mpr fun W₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε, hε, fun W hW ↦ ?_⟩
    rw [dist_eq_norm] at hW ⊢
    exact (norm_proxTerminal_sub_le W W₀ hlam ht hG_conv hG_c1).trans_lt hW
  refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
  filter_upwards [Metric.tendsto_nhds.mp hg_cont.continuousAt ε hε] with W hW
  rw [dist_eq_norm] at hW
  have hlo := valuePotential_sub_spatial_ge X W hlam ht hG_conv hG_c1
  have hhi := valuePotential_sub_spatial_ge W X hlam ht hG_conv hG_c1
  have hhi' : valuePotential G lam T y W t - valuePotential G lam T y X t ≤ ⟪g W, W - X⟫_ℝ := by
    have : ⟪g W, X - W⟫_ℝ = -⟪g W, W - X⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    change ⟪g W, X - W⟫_ℝ ≤ _ at hhi
    linarith
  have hcs : ⟪g W - g X, W - X⟫_ℝ ≤ ε * ‖W - X‖ :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right hW.le (norm_nonneg _))
  rw [toDual_apply_apply, Real.norm_eq_abs]
  change |valuePotential G lam T y W t - valuePotential G lam T y X t - ⟪g X, W - X⟫_ℝ| ≤ _
  rw [inner_sub_left] at hcs
  exact abs_le.mpr ⟨by linarith [norm_nonneg (W - X)], by linarith⟩

/-- Spatial gradient formula for `valuePotential`. -/
theorem gradient_valuePotential [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y}
    {t : ℝ} (X : E) (hlam : 0 < lam) (ht : t ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    gradient (fun W ↦ valuePotential G lam T y W t) X =
      gradient (fun W ↦ G W y) (proxTerminal G lam T y t X) :=
  (hasGradientAt_valuePotential X hlam ht hG_conv hG_c1).gradient

/-- Feedback relation $f^*(X, t) = -\frac{1}{\lambda}\nabla_X \Phi_y(X, t)$. -/
theorem optimalVelocityField_eq_neg_inv_lam_smul_gradient_valuePotential
    [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ} {y : Y} {t : ℝ} (X : E)
    (hlam : 0 < lam) (ht : t ≤ T) (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    optimalVelocityField G lam T y X t =
      -(1 / lam) • gradient (fun W ↦ valuePotential G lam T y W t) X := by
  rw [optimalVelocityField_apply, gradient_valuePotential X hlam ht hG_conv hG_c1]

private lemma valuePotential_sub_time_ge [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} (X : E) {t s : ℝ} (hlam : 0 < lam) (ht : t ≤ T) (hs : s ≤ T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    ((s - t) / (2 * lam)) * ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y t X)‖ ^ 2 ≤
      valuePotential G lam T y X s - valuePotential G lam T y X t := by
  have hG_diff : Differentiable ℝ (fun W ↦ G W y) := hG_c1.differentiable one_ne_zero
  let Zt := proxTerminal G lam T y t X
  let Zs := proxTerminal G lam T y s X
  let gt := gradient (fun W ↦ G W y) Zt
  let gs := gradient (fun W ↦ G W y) Zs
  let ct : ℝ := (T - t) / lam
  let cs : ℝ := (T - s) / lam
  have hcs_nonneg : 0 ≤ cs := div_nonneg (sub_nonneg.mpr hs) hlam.le
  have ht_eq : Zt + ct • gt = X := proxTerminal_add_grad X hlam ht hG_conv hG_c1
  have hs_eq : Zs + cs • gs = X := proxTerminal_add_grad X hlam hs hG_conv hG_c1
  have hZsub : Zs - Zt = ((s - t) / lam) • gt - cs • (gs - gt) := by
    calc
      Zs - Zt = (Zs + cs • gs) - (Zt + ct • gt) + (ct - cs) • gt - cs • (gs - gt) := by
        rw [sub_smul, smul_sub]; abel
      _ = ((s - t) / lam) • gt - cs • (gs - gt) := by
        rw [ht_eq, hs_eq, sub_self, zero_add, show ct - cs = (s - t) / lam by dsimp [ct, cs]; ring]
  have hsupp := hG_conv.inner_gradient_sub_le (hG_diff Zt) Zs
  change ⟪gt, Zs - Zt⟫_ℝ ≤ G Zs y - G Zt y at hsupp
  rw [hZsub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hsupp
  have hsq : ((s - t) / lam) * ‖gt‖ ^ 2 - cs * ⟪gt, gs - gt⟫_ℝ +
      (cs / 2) * ‖gs‖ ^ 2 - (ct / 2) * ‖gt‖ ^ 2 =
      ((s - t) / (2 * lam)) * ‖gt‖ ^ 2 + (cs / 2) * ‖gs - gt‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm gs gt]
    dsimp [ct, cs]
    field_simp [hlam.ne']
    ring
  have hnonneg : 0 ≤ (cs / 2) * ‖gs - gt‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hct2 : (T - t) / (2 * lam) = ct / 2 := by dsimp [ct]; ring
  have hcs2 : (T - s) / (2 * lam) = cs / 2 := by dsimp [cs]; ring
  rw [valuePotential_apply, valuePotential_apply, hct2, hcs2]
  change ((s - t) / (2 * lam)) * ‖gt‖ ^ 2 ≤
    G Zs y + (cs / 2) * ‖gs‖ ^ 2 - (G Zt y + (ct / 2) * ‖gt‖ ^ 2)
  linarith

/-- Time derivative of `valuePotential` for $t < T$:
$\partial_t \Phi_y(X, t) = \frac{1}{2\lambda}\|\nabla_X \Phi_y(X, t)\|^2$. -/
theorem hasDerivAt_valuePotential_time [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} (X : E) {t : ℝ} (hlam : 0 < lam) (ht : t < T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    HasDerivAt (fun s ↦ valuePotential G lam T y X s)
      ((1 / (2 * lam)) * ‖gradient (fun W ↦ valuePotential G lam T y W t) X‖ ^ 2) t := by
  rw [gradient_valuePotential X hlam ht.le hG_conv hG_c1, hasDerivAt_iff_isLittleO]
  let q : ℝ → ℝ := fun s ↦
    (1 / (2 * lam)) * ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y s X)‖ ^ 2
  have hq_cont : ContinuousWithinAt q (Set.Iic T) t := by
    have hp : ContinuousWithinAt (fun s : ℝ ↦ proxTerminal G lam T y s X) (Set.Iic T) t :=
      (continuousOn_proxTerminal_uncurry hlam hG_conv hG_c1 (X, t) ⟨trivial, ht.le⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun _ hs ↦ ⟨trivial, hs⟩)
    exact continuousWithinAt_const.mul
      (((continuous_gradient_of_contDiff_one hG_c1).continuousAt.comp_continuousWithinAt
        hp).norm.pow 2)
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Iic_mem_nhds ht,
    Metric.tendsto_nhds.mp (hq_cont.continuousAt (Iic_mem_nhds ht)) ε hε] with s hs hqs
  rw [Real.dist_eq] at hqs
  have hlo := valuePotential_sub_time_ge X hlam ht.le hs hG_conv hG_c1
  have hhi := valuePotential_sub_time_ge X hlam hs ht.le hG_conv hG_c1
  have hlo' : (s - t) * q t ≤ valuePotential G lam T y X s - valuePotential G lam T y X t := by
    have heq : (s - t) * q t =
        ((s - t) / (2 * lam)) * ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y t X)‖ ^ 2 := by
      dsimp [q]; ring
    linarith
  have hhi' : valuePotential G lam T y X s - valuePotential G lam T y X t ≤ (s - t) * q s := by
    have heq : -(s - t) * q s =
        ((t - s) / (2 * lam)) * ‖gradient (fun W ↦ G W y) (proxTerminal G lam T y s X)‖ ^ 2 := by
      dsimp [q]; ring
    linarith
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hprod : |(s - t) * (q s - q t)| ≤ ε * |s - t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hqs.le (abs_nonneg _)
  rw [abs_le] at hprod ⊢
  exact ⟨by linarith, by linarith⟩

/-- Classical Hamilton–Jacobi–Bellman PDE satisfied
pointwise by `valuePotential G lam T y` on $E \times (-\infty, T)$. -/
theorem hjb_equation_valuePotential [FiniteDimensional ℝ E] {G : E → Y → ℝ} {lam T : ℝ}
    {y : Y} (X : E) {t : ℝ} (hlam : 0 < lam) (ht : t < T)
    (hG_conv : ConvexOn ℝ Set.univ (fun W ↦ G W y))
    (hG_c1 : ContDiff ℝ 1 (fun W ↦ G W y)) :
    -deriv (fun s ↦ valuePotential G lam T y X s) t +
        (1 / (2 * lam)) * ‖gradient (fun W ↦ valuePotential G lam T y W t) X‖ ^ 2 = 0 ∧
      -deriv (fun s ↦ valuePotential G lam T y X s) t +
        controlHamiltonian lam (gradient (fun W ↦ valuePotential G lam T y W t) X) = 0 := by
  have hd := (hasDerivAt_valuePotential_time X hlam ht hG_conv hG_c1).deriv
  rw [hd, controlHamiltonian_eq_norm_sq hlam]
  exact ⟨by ring, by ring⟩

end InnerSpace

end Papers.arxiv_2505_13499

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27615.BranchingProcessCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Stein Integration by Parts & Torus Heat-Drift Semigroup

Constructs an explicit probability space `(ConstCoeffBDSpace d N, constCoeffBDMeasure ν₀)` and
coupled $N$-particle continuous-time branching-diffusion process
`(constCoeffBDAlive r₀, constCoeffBDPos a₀ D)` on $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$
for arbitrary dimension $d$, particle count $N \ge 1$, drift $a_0 \in \mathbb{R}^d$, diffusion
$D \ge 0$, non-conservative death rate $-r_0 \le 0$ ($r_0 \ge 0$), and initial law $\nu_0$, and
proves `isBranchingDiffusionProcess_constCoeff` (`IsBranchingDiffusionProcess`, Eq. (21)) via
Gaussian Stein integration by parts and parametric differentiation under the integral sign.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 1. Product Measure Independence & Torus Shift Calculus Helpers -/

section Helpers

private theorem integrable_sum_finset_cc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_add := (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h_add.congr (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hat])

private theorem integral_sum_finset_cc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_head := hg a (Finset.mem_insert_self a t)
    have h_tail : ∀ i ∈ t, Integrable (g i) P := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add h_head (integrable_sum_finset_cc t h_tail), ih h_tail]

/-- Continuity of a pointwise finite sum `x ↦ ∑ i ∈ s, g i x`. -/
theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Pairwise coordinate projections on a finite product probability space `Measure.pi μ` are
independent. -/
theorem indepFun_eval_pi {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i l : ι} (hne : i ≠ l) :
    IndepFun (fun x : (∀ j, α j) ↦ x i) (fun x : (∀ j, α j) ↦ x l) (Measure.pi μ) := by
  classical
  rw [IndepFun_iff]
  rintro t₁ t₂ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
  have h1 : ((fun x : (∀ j, α j) ↦ x i) ⁻¹' A₁) =
      Set.univ.pi (Function.update (fun _ ↦ Set.univ) i A₁) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun hx j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hx
        · simp [Function.update_of_ne hj],
      fun hx ↦ by simpa using hx i⟩
  have h2 : ((fun x : (∀ j, α j) ↦ x l) ⁻¹' A₂) =
      Set.univ.pi (Function.update (fun _ ↦ Set.univ) l A₂) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun hx j ↦ by
        by_cases hj : j = l
        · subst hj; simpa using hx
        · simp [Function.update_of_ne hj],
      fun hx ↦ by simpa using hx l⟩
  have h12 : ((fun x : (∀ j, α j) ↦ x i) ⁻¹' A₁) ∩ ((fun x : (∀ j, α j) ↦ x l) ⁻¹' A₂) =
      Set.univ.pi (Function.update (Function.update (fun _ ↦ Set.univ) i A₁) l A₂) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hxi, hxl⟩ j
      by_cases hjl : j = l
      · subst hjl; simpa [Function.update_self] using hxl
      · rw [Function.update_of_ne hjl]
        by_cases hji : j = i
        · subst hji; simpa [Function.update_self] using hxi
        · simp [Function.update_of_ne hji]
    · intro hall
      refine ⟨?_, ?_⟩
      · have hi := hall i
        rwa [Function.update_of_ne hne, Function.update_self] at hi
      · have hl := hall l
        rwa [Function.update_self] at hl
  rw [h12, h1, h2, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hp1 : (∏ j : ι, μ j (Function.update (fun _ ↦ Set.univ) i A₁ j)) = μ i A₁ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        μ j (Function.update (fun _ ↦ Set.univ) i A₁ j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.1 hj).1, measure_univ]
    rw [hrest, mul_one]
  have hp2 : (∏ j : ι, μ j (Function.update (fun _ ↦ Set.univ) l A₂ j)) = μ l A₂ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
    have hrest : (∏ j ∈ Finset.univ.erase l,
        μ j (Function.update (fun _ ↦ Set.univ) l A₂ j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.1 hj).1, measure_univ]
    rw [hrest, mul_one]
  have hp12 : (∏ j : ι, μ j
      (Function.update (Function.update (fun _ ↦ Set.univ) i A₁) l A₂ j)) =
      μ i A₁ * μ l A₂ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_of_ne hne, Function.update_self,
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l⟩),
      Function.update_self]
    have hrest : (∏ j ∈ (Finset.univ.erase i).erase l,
        μ j (Function.update (Function.update (fun _ ↦ Set.univ) i A₁) l A₂ j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjl : j ≠ l := (Finset.mem_erase.1 hj).1
      have hji : j ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      rw [Function.update_of_ne hjl, Function.update_of_ne hji, measure_univ]
    rw [hrest, mul_one]
  rw [hp12, hp1, hp2]

/-- Independence of functions depending only on the first factor of a product probability space. -/
theorem indepFun_fst_prod {α β γ₁ γ₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] {ν : Measure α} {ρ : Measure β}
    [IsProbabilityMeasure ρ] {g₁ : α → γ₁} {g₂ : α → γ₂} (hind : IndepFun g₁ g₂ ν) :
    IndepFun (fun p : α × β ↦ g₁ p.1) (fun p : α × β ↦ g₂ p.1) (ν.prod ρ) := by
  rw [IndepFun_iff] at hind ⊢
  rintro t₁ t₂ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
  have heq1 : ((fun p : α × β ↦ g₁ p.1) ⁻¹' A₁) = (g₁ ⁻¹' A₁) ×ˢ Set.univ := by ext p; simp
  have heq2 : ((fun p : α × β ↦ g₂ p.1) ⁻¹' A₂) = (g₂ ⁻¹' A₂) ×ˢ Set.univ := by ext p; simp
  rw [heq1, heq2, Set.prod_inter_prod, Set.univ_inter,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one]
  exact hind (g₁ ⁻¹' A₁) (g₂ ⁻¹' A₂) ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩

/-- Spatial translation on `Torus2Pi d` by a real displacement vector `v : Fin d → ℝ`. -/
def torusShift {d : ℕ} (x : Torus2Pi d) (v : Fin d → ℝ) : Torus2Pi d :=
  fun i ↦ x i + (v i : AddCircle (2 * Real.pi))

/-- Coordinate-wise unfolding of `torusShift`. -/
@[simp, grind =] theorem torusShift_def {d : ℕ} (x : Torus2Pi d) (v : Fin d → ℝ) (i : Fin d) :
    torusShift x v i = x i + (v i : AddCircle (2 * Real.pi)) := by rfl

/-- Associativity of `torusShift` with respect to real vector addition. -/
theorem torusShift_add {d : ℕ} (x : Torus2Pi d) (u v : Fin d → ℝ) :
    torusShift x (fun i ↦ u i + v i) = torusShift (torusShift x u) v := by
  ext i; simp [torusShift, QuotientAddGroup.mk_add, add_assoc]

/-- Evaluating `f` at `torusShift x v` equals evaluating `torusLift f` at `(x i).out + v i`. -/
theorem apply_torusShift_eq_torusLift {E : Type*} {d : ℕ} (f : Torus2Pi d → E)
    (x : Torus2Pi d) (v : Fin d → ℝ) :
    f (torusShift x v) = torusLift f (fun i ↦ (x i).out + v i) := by
  rw [torusLift_def]
  congr 1; ext i
  simp only [torusShift, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']

/-- Partial derivative of a `C²` periodic function on `Torus2Pi d` is `C¹`. -/
theorem torusContDiff_one_torusPartialDeriv {d : ℕ} (j : Fin d) {f : Torus2Pi d → ℝ}
    (hf : TorusContDiff 2 f) : TorusContDiff 1 (torusPartialDeriv j f) :=
  torusContDiff_torusPartialDeriv (m := 1) j hf

/-- Square of a `C²` periodic function on `Torus2Pi d` is `C²`. -/
theorem torusContDiff_sq {d : ℕ} {f : Torus2Pi d → ℝ} (hf : TorusContDiff 2 f) :
    TorusContDiff 2 (fun y ↦ (f y) ^ 2) := by
  rw [torusContDiff_def] at hf ⊢
  rw [show torusLift (fun y ↦ (f y) ^ 2) = fun x ↦ torusLift f x * torusLift f x from
    funext fun _ ↦ by simp [torusLift_def, sq]]
  exact hf.mul hf

/-- Product rule for `torusPartialDeriv` on `C¹` periodic functions. -/
theorem torusPartialDeriv_mul {d : ℕ} (j : Fin d) {f g : Torus2Pi d → ℝ}
    (hf : TorusContDiff 1 f) (hg : TorusContDiff 1 g) (z : Torus2Pi d) :
    torusPartialDeriv j (fun w ↦ f w * g w) z =
      torusPartialDeriv j f z * g z + f z * torusPartialDeriv j g z := by
  rw [torusContDiff_def] at hf hg
  rw [torusPartialDeriv_def, torusPartialDeriv_def, torusPartialDeriv_def]
  let x := fun i ↦ (z i).out
  have hmul := ((hf.differentiable (by norm_num) x).hasFDerivAt.mul
    (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  rw [show torusLift (fun w ↦ f w * g w) = torusLift f * torusLift g from
    funext fun _ ↦ by simp only [torusLift_def, Pi.mul_apply], hmul]
  simp only [add_apply, smul_apply, smul_eq_mul, torusLift_def]
  dsimp only [x]
  rw [show (fun i ↦ ((z i).out : AddCircle (2 * Real.pi))) = z from
    funext fun i ↦ QuotientAddGroup.out_eq' (z i)]
  ring

/-- Gradient of `f ^ 2` on `Torus2Pi d` equals `2 * f * ∇f` for `f ∈ C¹(𝕋^d)`. -/
theorem torusGrad_sq {d : ℕ} {f : Torus2Pi d → ℝ} (hf : TorusContDiff 1 f)
    (z : Torus2Pi d) (j : Fin d) :
    torusGrad (fun w ↦ (f w) ^ 2) z j = 2 * f z * torusGrad f z j := by
  rw [torusGrad_def, torusGrad_def,
    show (fun w : Torus2Pi d ↦ (f w) ^ 2) = fun w ↦ f w * f w from funext fun _ ↦ sq _,
    torusPartialDeriv_mul j hf hf z]
  ring

/-- Laplacian of `f ^ 2` on `Torus2Pi d` equals `2 |∇f|² + 2 f Δf` for `f ∈ C²(𝕋^d)`. -/
theorem torusLaplacian_sq {d : ℕ} {f : Torus2Pi d → ℝ} (hf : TorusContDiff 2 f) (z : Torus2Pi d) :
    torusLaplacian (fun w ↦ (f w) ^ 2) z =
      2 * (∑ j : Fin d, (torusGrad f z j) ^ 2) + 2 * f z * torusLaplacian f z := by
  have hf1 : TorusContDiff 1 f := hf.of_le (by norm_num)
  have hpd1 : ∀ j : Fin d, torusPartialDeriv j (fun w ↦ (f w) ^ 2) =
      fun y ↦ 2 * f y * torusPartialDeriv j f y := fun j ↦
    funext fun y ↦ by rw [← torusGrad_def, ← torusGrad_def]; exact torusGrad_sq hf1 y j
  have hpd2 : ∀ j : Fin d, torusPartialDeriv j (torusPartialDeriv j (fun w ↦ (f w) ^ 2)) z =
      2 * (torusGrad f z j) ^ 2 + 2 * f z * torusPartialDeriv j (torusPartialDeriv j f) z := by
    intro j
    have hdfj : TorusContDiff 1 (torusPartialDeriv j f) :=
      torusContDiff_one_torusPartialDeriv j hf
    have h2f : TorusContDiff 1 (fun y ↦ 2 * f y) := by
      have hf1' := (torusContDiff_def 1 f).1 hf1
      rw [torusContDiff_def,
        show torusLift (fun y ↦ 2 * f y) = fun x ↦ torusLift f x + torusLift f x from
          funext fun _ ↦ by simp [torusLift_def]; ring]
      exact hf1'.add hf1'
    have hc2 : TorusContDiff 1 (fun _ : Torus2Pi d ↦ (2 : ℝ)) := by
      rw [torusContDiff_def, show torusLift (fun _ : Torus2Pi d ↦ (2 : ℝ)) = fun _ ↦ 2 from
        funext fun _ ↦ by simp [torusLift_def]]
      exact contDiff_const
    have h2f_pd : torusPartialDeriv j (fun y ↦ 2 * f y) z = 2 * torusPartialDeriv j f z := by
      have h1 := torusPartialDeriv_mul j hc2 hf1 z
      have h0 : torusPartialDeriv j (fun _ : Torus2Pi d ↦ (2 : ℝ)) z = 0 := by
        rw [torusPartialDeriv_def, show torusLift (fun _ : Torus2Pi d ↦ (2 : ℝ)) = fun _ ↦ 2 from
          funext fun _ ↦ by simp [torusLift_def],
          (hasFDerivAt_const (2 : ℝ) (fun i ↦ (z i).out)).fderiv, zero_apply]
      rw [h1, h0, zero_mul, zero_add]
    rw [hpd1 j, torusPartialDeriv_mul j h2f hdfj z, h2f_pd, torusGrad_def]
    ring
  rw [torusLaplacian_def, torusLaplacian_def, Finset.sum_congr rfl fun j _ ↦ hpd2 j,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end Helpers

/-! ### 2. Gaussian Stein Lemma & Single-Particle Heat-Drift Semigroup on $\mathbb{T}^d$ -/

section SingleParticleSemigroup

/-- Standard Gaussian probability measure on `Fin d → ℝ`. -/
def stdGaussianVec (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

instance isProbabilityMeasure_stdGaussianVec (d : ℕ) :
    IsProbabilityMeasure (stdGaussianVec d) := by
  rw [stdGaussianVec]; infer_instance

private theorem integrable_abs_gaussianPDFReal :
    Integrable (fun z : ℝ ↦ |z| * gaussianPDFReal 0 1 z) := by
  have hdom : Integrable (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
      Real.exp (-(1 / 4 : ℝ) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono ((continuous_abs.mul (by unfold gaussianPDFReal; fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have hL : ‖|z| * gaussianPDFReal 0 1 z‖ = |z| * gaussianPDFReal 0 1 z :=
    (Real.norm_eq_abs _).trans
      (abs_of_nonneg (mul_nonneg (abs_nonneg z) (gaussianPDFReal_nonneg 0 1 z)))
  have hR : ‖(Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(1 / 4 : ℝ) * z ^ 2)‖ =
      (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(1 / 4 : ℝ) * z ^ 2) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (by positivity))
  rw [hL, hR, gaussianPDFReal_def]
  rw [← mul_assoc, mul_comm |z|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle1 : |z| ≤ Real.exp ((1 / 4 : ℝ) * z ^ 2) := by
    have hsq : |z| ≤ (1 / 4 : ℝ) * z ^ 2 + 1 := by
      nlinarith [sq_nonneg (|z| / 2 - 1), sq_abs z]
    exact hsq.trans (Real.add_one_le_exp ((1 / 4 : ℝ) * z ^ 2))
  calc |z| * Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0)))
      ≤ Real.exp ((1 / 4 : ℝ) * z ^ 2) * Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) :=
        mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 4 : ℝ) * z ^ 2) := by
        rw [← Real.exp_add]; congr 1; norm_num; ring

private theorem integrable_abs_gaussianReal_zero_one :
    Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), gaussianPDF_def,
    integrable_withDensity_iff (by unfold gaussianPDFReal; fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  convert integrable_abs_gaussianPDFReal using 2 with z
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]

private theorem integrable_coord_abs_stdGaussianVec {d : ℕ} (j : Fin d) :
    Integrable (fun w : Fin d → ℝ ↦ |w j|) (stdGaussianVec d) := by
  have hlaw : HasLaw (fun w : Fin d → ℝ ↦ w j) (gaussianReal 0 1) (stdGaussianVec d) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j).hasLaw
  exact hlaw.integrable_comp integrable_abs_gaussianReal_zero_one

/-- **1D Gaussian Stein Lemma**: for bounded `C¹` `h : ℝ → ℝ` with bounded derivative `h'`,
`∫ z, z * h z ∂gaussianReal 0 1 = ∫ z, h' z ∂gaussianReal 0 1`. -/
theorem integral_mul_gaussianReal_zero_one {h h' : ℝ → ℝ}
    (hh_cont : Continuous h) (hh'_cont : Continuous h')
    {B₀ B₁ : ℝ} (hB₀ : ∀ z, |h z| ≤ B₀) (hB₁ : ∀ z, |h' z| ≤ B₁)
    (hh_deriv : ∀ z, HasDerivAt h (h' z) z) :
    ∫ z : ℝ, z * h z ∂gaussianReal 0 1 = ∫ z : ℝ, h' z ∂gaussianReal 0 1 := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  have hφ_cont : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ (-z * φ z) z := fun z ↦ by
    have hexp_arg : ∀ w : ℝ, -(w - 0) ^ 2 / (2 * (1 : ℝ≥0) : ℝ) = -(1 / 2 : ℝ) * w ^ 2 :=
      fun w ↦ by push_cast; ring
    have heq : φ = fun w : ℝ ↦
        (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
      ext w; simp only [φ, gaussianPDFReal_def, hexp_arg]
    rw [heq]
    have hq : HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * w ^ 2) (-z) z :=
      ((hasDerivAt_pow 2 z).const_mul (-(1 / 2 : ℝ))).congr_deriv (by norm_num; ring)
    exact (hq.exp.const_mul (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹).congr_deriv (by ring)
  have hint_φh : Integrable (fun z : ℝ ↦ φ z * h z) := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul (max 0 B₀)).mono
      (hφ_cont.mul hh_cont).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
      abs_of_nonneg (mul_nonneg (le_max_left 0 B₀) (gaussianPDFReal_nonneg 0 1 z)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB₀ z).trans (le_max_right 0 B₀))
      (gaussianPDFReal_nonneg 0 1 z)
  have hint_zφh : Integrable (fun z : ℝ ↦ φ z * (z * h z)) := by
    refine (integrable_abs_gaussianPDFReal.const_mul (max 0 B₀)).mono
      (hφ_cont.mul (continuous_id.mul hh_cont)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
      abs_of_nonneg (mul_nonneg (le_max_left 0 B₀)
        (mul_nonneg (abs_nonneg z) (gaussianPDFReal_nonneg 0 1 z)))]
    calc gaussianPDFReal 0 1 z * (|z| * |h z|)
        = |h z| * (|z| * gaussianPDFReal 0 1 z) := by ring
      _ ≤ max 0 B₀ * (|z| * gaussianPDFReal 0 1 z) :=
          mul_le_mul_of_nonneg_right ((hB₀ z).trans (le_max_right 0 B₀))
            (mul_nonneg (abs_nonneg z) (gaussianPDFReal_nonneg 0 1 z))
  have hint_φh' : Integrable (fun z : ℝ ↦ φ z * h' z) := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul (max 0 B₁)).mono
      (hφ_cont.mul hh'_cont).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
      abs_of_nonneg (mul_nonneg (le_max_left 0 B₁) (gaussianPDFReal_nonneg 0 1 z)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB₁ z).trans (le_max_right 0 B₁))
      (gaussianPDFReal_nonneg 0 1 z)
  have hF_deriv : ∀ z : ℝ, HasDerivAt (fun w ↦ φ w * h w)
      (φ z * h' z - φ z * (z * h z)) z := fun z ↦ by
    convert (hφ_deriv z).mul (hh_deriv z) using 1; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hF_deriv
    (hint_φh'.sub hint_zφh) hint_φh
  rw [integral_sub hint_φh' hint_zφh] at hzero
  linarith

/-- Coordinate-wise Gaussian Stein identity on `Torus2Pi d` for `f ∈ C²(𝕋^d)`. -/
theorem stein_coord_torusShift {d : ℕ} {f : Torus2Pi d → ℝ} (hf : TorusContDiff 2 f)
    (y : Torus2Pi d) (σ : ℝ) (j : Fin d) :
    ∫ w : Fin d → ℝ, w j * torusPartialDeriv j f (torusShift y (fun i ↦ σ * w i))
        ∂stdGaussianVec d =
      σ * ∫ w : Fin d → ℝ, torusPartialDeriv j (torusPartialDeriv j f)
        (torusShift y (fun i ↦ σ * w i)) ∂stdGaussianVec d := by
  rcases d with _ | n
  · exact Fin.elim0 j
  · let g := torusPartialDeriv j f
    have hg1 : TorusContDiff 1 g := torusContDiff_one_torusPartialDeriv j hf
    have hg1_cd := (torusContDiff_def 1 g).1 hg1
    have hg_cont : Continuous g := hg1.continuous
    have hdg_cont : Continuous (torusPartialDeriv j g) := continuous_torusPartialDeriv j hg1
    obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn hdg_cont.continuousOn
    let μ := fun _ : Fin (n + 1) ↦ gaussianReal 0 1
    have mp := (MeasureTheory.measurePreserving_piFinSuccAbove μ j).symm
    let ins : ℝ → (Fin n → ℝ) → Fin (n + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) j
    have hins_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ ins p.1 p.2) := by
      refine continuous_pi fun i ↦ ?_
      induction i using Fin.succAboveCases j with
      | x => simp only [ins, Fin.insertNth_apply_same]; exact continuous_fst
      | p k =>
        simp only [ins, Fin.insertNth_apply_succAbove]
        exact (continuous_apply k).comp continuous_snd
    have hshift_cont : Continuous (fun w : Fin (n + 1) → ℝ ↦ torusShift y (fun i ↦ σ * w i)) := by
      refine continuous_pi fun i ↦ continuous_const.add ?_
      exact continuous_quotient_mk'.comp (continuous_const.mul (continuous_apply i))
    have hintL : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        p.1 * g (torusShift y (fun i ↦ σ * ins p.1 p.2 i)))
        ((gaussianReal 0 1).prod (stdGaussianVec n)) := by
      have hdom : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ max 0 B₀ * |p.1|)
          ((gaussianReal 0 1).prod (stdGaussianVec n)) := by
        have h1 : Integrable (fun z : ℝ ↦ max 0 B₀ * |z|) (gaussianReal 0 1) :=
          integrable_abs_gaussianReal_zero_one.const_mul _
        simpa only [mul_one] using h1.mul_prod (integrable_const (1 : ℝ))
      refine hdom.mono (continuous_fst.mul (hg_cont.comp
        (hshift_cont.comp hins_cont))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (le_max_left 0 B₀) (abs_nonneg p.1)), mul_comm |p.1|]
      exact mul_le_mul_of_nonneg_right
        ((by simpa only [Real.norm_eq_abs] using hB₀ _ (Set.mem_univ _) :
          |g _| ≤ B₀).trans (le_max_right 0 B₀)) (abs_nonneg _)
    have hintR : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        torusPartialDeriv j g (torusShift y (fun i ↦ σ * ins p.1 p.2 i)))
        ((gaussianReal 0 1).prod (stdGaussianVec n)) :=
      Integrable.of_bound (hdg_cont.comp (hshift_cont.comp hins_cont)).aestronglyMeasurable B₁
        (ae_of_all _ fun p ↦ hB₁ _ (Set.mem_univ _))
    have hL_eq : (∫ w : Fin (n + 1) → ℝ, w j * g (torusShift y (fun i ↦ σ * w i))
        ∂stdGaussianVec (n + 1)) =
        ∫ w' : Fin n → ℝ, (∫ z : ℝ, z * g (torusShift y (fun i ↦ σ * ins z w' i))
          ∂gaussianReal 0 1) ∂stdGaussianVec n := by
      rw [stdGaussianVec, ← mp.integral_comp']
      change ∫ p : ℝ × (Fin n → ℝ), (ins p.1 p.2 j) *
          g (torusShift y (fun i ↦ σ * ins p.1 p.2 i))
          ∂((gaussianReal 0 1).prod (stdGaussianVec n)) = _
      simp_rw [ins, Fin.insertNth_apply_same]
      exact MeasureTheory.integral_prod_symm _ hintL
    have hR_eq : (∫ w : Fin (n + 1) → ℝ, torusPartialDeriv j g (torusShift y (fun i ↦ σ * w i))
        ∂stdGaussianVec (n + 1)) =
        ∫ w' : Fin n → ℝ, (∫ z : ℝ,
          torusPartialDeriv j g (torusShift y (fun i ↦ σ * ins z w' i))
          ∂gaussianReal 0 1) ∂stdGaussianVec n := by
      rw [stdGaussianVec, ← mp.integral_comp']
      change ∫ p : ℝ × (Fin n → ℝ),
          torusPartialDeriv j g (torusShift y (fun i ↦ σ * ins p.1 p.2 i))
          ∂((gaussianReal 0 1).prod (stdGaussianVec n)) = _
      exact MeasureTheory.integral_prod_symm _ hintR
    change ∫ w : Fin (n + 1) → ℝ, w j * g (torusShift y (fun i ↦ σ * w i))
        ∂stdGaussianVec (n + 1) =
      σ * ∫ w : Fin (n + 1) → ℝ, torusPartialDeriv j g (torusShift y (fun i ↦ σ * w i))
        ∂stdGaussianVec (n + 1)
    rw [hL_eq, hR_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w' ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    have hslice_cont : Continuous (fun z : ℝ ↦ torusShift y (fun i ↦ σ * ins z w' i)) :=
      hshift_cont.comp (hins_cont.comp (continuous_id.prodMk continuous_const))
    refine integral_mul_gaussianReal_zero_one (hg_cont.comp hslice_cont)
      (continuous_const.mul (hdg_cont.comp hslice_cont))
      (fun z ↦ by simpa only [Real.norm_eq_abs] using hB₀ _ (Set.mem_univ _))
      (fun z ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((by simpa only [Real.norm_eq_abs] using hB₁ _ (Set.mem_univ _) :
            |torusPartialDeriv j g _| ≤ B₁).trans (le_max_right 0 B₁)) (abs_nonneg σ))
      (fun z ↦ ?_)
    let γ : ℝ → Fin (n + 1) → ℝ := fun s i ↦ (y i).out + σ * ins s w' i
    let ej : Fin (n + 1) → ℝ := Pi.single j (1 : ℝ)
    have hγ : HasDerivAt γ (fun i ↦ σ * ej i) z := by
      refine hasDerivAt_pi.2 fun i ↦ ?_
      induction i using Fin.succAboveCases j with
      | x =>
        simp only [γ, ins, ej, Fin.insertNth_apply_same, Pi.single_eq_same, mul_one]
        exact (((hasDerivAt_id z).const_mul σ).const_add (y j).out).congr_deriv (by ring)
      | p k =>
        simp only [γ, ins, ej, Fin.insertNth_apply_succAbove,
          Pi.single_eq_of_ne (Fin.succAbove_ne j k), mul_zero]
        exact hasDerivAt_const z _
    have heq_fn : (fun s : ℝ ↦ g (torusShift y (fun i ↦ σ * ins s w' i))) =
        fun s : ℝ ↦ torusLift g (γ s) := by
      ext s; exact apply_torusShift_eq_torusLift g y _
    rw [heq_fn]
    have hcomp := (hg1_cd.differentiable (by norm_num) (γ z)).hasFDerivAt.comp_hasDerivAt z hγ
    refine HasDerivAt.congr_deriv hcomp ?_
    have hvec : (fun i ↦ σ * ej i) = σ • ej := by
      ext i; simp [Pi.smul_apply]
    rw [hvec, map_smul, smul_eq_mul]
    dsimp only [ej]
    rw [← torusPartialDeriv_coe j g (γ z)]
    congr 2; ext i
    simp [γ, torusShift, QuotientAddGroup.mk_add]

/-- Single-particle heat-drift semigroup `M_f(t, x) = 𝔼_w[f(x - t a₀ + √(2 D t) w)]` on
`Torus2Pi d`. -/
def singleParticleSemigroup {d : ℕ} (a₀ : Fin d → ℝ) (D : ℝ) (f : Torus2Pi d → ℝ)
    (t : ℝ) (x : Torus2Pi d) : ℝ :=
  ∫ w : Fin d → ℝ, f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))
    ∂stdGaussianVec d

/-- Definitional unfolding of `singleParticleSemigroup`. -/
theorem singleParticleSemigroup_def {d : ℕ} (a₀ : Fin d → ℝ) (D : ℝ) (f : Torus2Pi d → ℝ)
    (t : ℝ) (x : Torus2Pi d) :
    singleParticleSemigroup a₀ D f t x =
      ∫ w : Fin d → ℝ, f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))
        ∂stdGaussianVec d := by rfl

/-- Uniform bound on `singleParticleSemigroup` from a supremum bound on `f`. -/
theorem abs_singleParticleSemigroup_le {d : ℕ} (a₀ : Fin d → ℝ) (D : ℝ) {f : Torus2Pi d → ℝ}
    {M : ℝ} (_hM_nonneg : 0 ≤ M) (hf_bd : ∀ y, |f y| ≤ M) (t : ℝ) (x : Torus2Pi d) :
    |singleParticleSemigroup a₀ D f t x| ≤ M := by
  rw [singleParticleSemigroup]
  calc |∫ w : Fin d → ℝ, f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))
          ∂stdGaussianVec d|
      ≤ ∫ w : Fin d → ℝ, ‖f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))‖
          ∂stdGaussianVec d := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Fin d → ℝ, M ∂stdGaussianVec d :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const M)
          (ae_of_all _ fun w ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hf_bd _)
    _ = M := by simp

/-- Continuity of `t ↦ singleParticleSemigroup a₀ D f t x` for continuous `f`. -/
theorem continuous_singleParticleSemigroup_time {d : ℕ} (a₀ : Fin d → ℝ) (D : ℝ)
    {f : Torus2Pi d → ℝ} (hf : Continuous f) (x : Torus2Pi d) :
    Continuous (fun t : ℝ ↦ singleParticleSemigroup a₀ D f t x) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  have hshift_cont : ∀ t : ℝ, Continuous (fun w : Fin d → ℝ ↦
      f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))) := fun t ↦
    hf.comp (continuous_pi fun i ↦ continuous_const.add
      (continuous_quotient_mk'.comp (continuous_const.add
        (continuous_const.mul (continuous_apply i)))))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max 0 M)
    (Eventually.of_forall fun t ↦ (hshift_cont t).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun w ↦
      (hM _ (Set.mem_univ _)).trans (le_max_right 0 M))
    (integrable_const _) (ae_of_all _ fun w ↦ ?_)
  have hpt : Continuous (fun t : ℝ ↦
      f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))) :=
    hf.comp (continuous_pi fun i ↦ continuous_const.add
      (continuous_quotient_mk'.comp ((continuous_const.mul continuous_id).add
        ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul continuous_const))))
  exact hpt.continuousAt

/-- Spatial continuity of `x ↦ singleParticleSemigroup a₀ D f t x` for continuous `f`. -/
theorem continuous_singleParticleSemigroup_space {d : ℕ} (a₀ : Fin d → ℝ) (D : ℝ)
    {f : Torus2Pi d → ℝ} (hf : Continuous f) (t : ℝ) :
    Continuous (fun x : Torus2Pi d ↦ singleParticleSemigroup a₀ D f t x) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hshift_cont : ∀ x : Torus2Pi d, Continuous (fun w : Fin d → ℝ ↦
      f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))) := fun x ↦
    hf.comp (continuous_pi fun i ↦ continuous_const.add
      (continuous_quotient_mk'.comp (continuous_const.add
        (continuous_const.mul (continuous_apply i)))))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max 0 M)
    (Eventually.of_forall fun x ↦ (hshift_cont x).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun w ↦
      (hM _ (Set.mem_univ _)).trans (le_max_right 0 M))
    (integrable_const _) (ae_of_all _ fun w ↦ ?_)
  have hpt : Continuous (fun x : Torus2Pi d ↦
      f (torusShift x (fun i ↦ -a₀ i * t + Real.sqrt (2 * D * t) * w i))) :=
    hf.comp (continuous_pi fun i ↦ (continuous_apply i).add continuous_const)
  exact hpt.continuousAt

/-- **Kolmogorov Backward Derivative of `singleParticleSemigroup`**: for `f ∈ C²(𝕋^d)`, `D ≥ 0`,
and `t > 0`, `∂_t M_f(t, x) = M_{-∇f · a₀ + D Δf}(t, x)`. -/
theorem hasDerivAt_singleParticleSemigroup {d : ℕ} (a₀ : Fin d → ℝ) {D : ℝ} (hD : 0 ≤ D)
    {f : Torus2Pi d → ℝ} (hf : TorusContDiff 2 f) {t : ℝ} (ht : 0 < t) (x : Torus2Pi d) :
    HasDerivAt (fun τ ↦ singleParticleSemigroup a₀ D f τ x)
      (singleParticleSemigroup a₀ D
        (fun y ↦ -(∑ j : Fin d, torusGrad f y j * a₀ j) + D * torusLaplacian f y) t x) t := by
  have hf1 : TorusContDiff 1 f := hf.of_le (by norm_num)
  have hf1_cd := (torusContDiff_def 1 f).1 hf1
  have hf_cont : Continuous f := hf.continuous
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hgrad_bd : ∀ j : Fin d, ∃ Bg : ℝ, 0 ≤ Bg ∧ ∀ y, |torusPartialDeriv j f y| ≤ Bg := fun j ↦ by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_torusPartialDeriv j hf1).continuousOn
    exact ⟨max 0 B, le_max_left 0 B, fun y ↦
      ((by simpa only [Real.norm_eq_abs] using hB y (Set.mem_univ y) :
        |torusPartialDeriv j f y| ≤ B)).trans (le_max_right 0 B)⟩
  choose Bg hBg_nn hBg using hgrad_bd
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · -- Deterministic drift case `D = 0`
    have hsimp : ∀ τ : ℝ, singleParticleSemigroup a₀ 0 f τ x =
        f (torusShift x (fun i ↦ -a₀ i * τ)) := fun τ ↦ by
      simp [singleParticleSemigroup]
    have hsimp_rhs : singleParticleSemigroup a₀ 0
        (fun y ↦ -(∑ j : Fin d, torusGrad f y j * a₀ j) + 0 * torusLaplacian f y) t x =
        -(∑ j : Fin d, torusGrad f (torusShift x (fun i ↦ -a₀ i * t)) j * a₀ j) := by
      simp [singleParticleSemigroup]
    simp_rw [hsimp, hsimp_rhs]
    let γ : ℝ → Fin d → ℝ := fun τ i ↦ (x i).out + (-a₀ i * τ)
    have hγ : HasDerivAt γ (fun i ↦ -a₀ i) t :=
      hasDerivAt_pi.2 fun i ↦
        (((hasDerivAt_id t).const_mul (-a₀ i)).const_add (x i).out).congr_deriv (by ring)
    have heq : (fun τ : ℝ ↦ f (torusShift x (fun i ↦ -a₀ i * τ))) = fun τ ↦ torusLift f (γ τ) :=
      funext fun τ ↦ apply_torusShift_eq_torusLift f x _
    rw [heq]
    have hcomp := (hf1_cd.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    refine HasDerivAt.congr_deriv hcomp ?_
    have hvec : (fun i : Fin d ↦ -a₀ i) = ∑ j : Fin d, (-a₀ j) • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    simp_rw [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torusGrad_def, ← torusPartialDeriv_coe j f (γ t)]
    have hsh : (fun i ↦ (γ t i : AddCircle (2 * Real.pi))) = torusShift x (fun i ↦ -a₀ i * t) := by
      ext i; simp [γ, torusShift, QuotientAddGroup.mk_add]
    rw [hsh]; ring
  · -- Non-degenerate diffusion case `D > 0`: ParametricIntegral + Stein's lemma
    let F : ℝ → (Fin d → ℝ) → ℝ := fun τ w ↦
      f (torusShift x (fun i ↦ -a₀ i * τ + Real.sqrt (2 * D * τ) * w i))
    let F' : ℝ → (Fin d → ℝ) → ℝ := fun τ w ↦
      ∑ j : Fin d, (-a₀ j + (D / Real.sqrt (2 * D * τ)) * w j) *
        torusPartialDeriv j f (torusShift x (fun i ↦ -a₀ i * τ + Real.sqrt (2 * D * τ) * w i))
    let s : Set ℝ := Set.Ioo (t / 2) (t + 1)
    have hs_nhds : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hF_cont : ∀ τ : ℝ, Continuous (F τ) := fun τ ↦
      hf_cont.comp (continuous_pi fun i ↦ continuous_const.add
        (continuous_quotient_mk'.comp (continuous_const.add
          (continuous_const.mul (continuous_apply i)))))
    have hF'_cont : ∀ τ : ℝ, Continuous (F' τ) := fun τ ↦ by
      refine continuous_sum_finset Finset.univ fun j _ ↦ ?_
      exact (continuous_const.add (continuous_const.mul (continuous_apply j))).mul
        ((continuous_torusPartialDeriv j hf1).comp (continuous_pi fun i ↦ continuous_const.add
          (continuous_quotient_mk'.comp (continuous_const.add
            (continuous_const.mul (continuous_apply i))))))
    have hFt_int : Integrable (F t) (stdGaussianVec d) :=
      Integrable.of_bound (hF_cont t).aestronglyMeasurable Mf
        (ae_of_all _ fun w ↦ hMf _ (Set.mem_univ _))
    let bound : (Fin d → ℝ) → ℝ := fun w ↦
      ∑ j : Fin d, (|a₀ j| + (D / Real.sqrt (D * t)) * |w j|) * Bg j
    have hbound_int : Integrable bound (stdGaussianVec d) :=
      integrable_sum_finset_cc Finset.univ fun j _ ↦
        ((integrable_const |a₀ j|).add
          ((integrable_coord_abs_stdGaussianVec j).const_mul _)).mul_const (Bg j)
    have hpt_deriv : ∀ w : Fin d → ℝ, ∀ τ ∈ s, HasDerivAt (fun u ↦ F u w) (F' τ w) τ := by
      intro w τ hτ
      have hτ_pos : 0 < τ := by linarith [hτ.1]
      have h2Dτ : 0 < 2 * D * τ := by positivity
      let γ : ℝ → Fin d → ℝ := fun u i ↦ (x i).out + (-a₀ i * u + Real.sqrt (2 * D * u) * w i)
      have hsqrt_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * D * u))
          (D / Real.sqrt (2 * D * τ)) τ :=
        (HasDerivAt.sqrt ((hasDerivAt_id τ).const_mul (2 * D)) h2Dτ.ne').congr_deriv (by
          dsimp only [id]; field_simp [(Real.sqrt_pos.2 h2Dτ).ne'])
      have hγ : HasDerivAt γ (fun i ↦ -a₀ i + (D / Real.sqrt (2 * D * τ)) * w i) τ :=
        hasDerivAt_pi.2 fun i ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ -a₀ i * u) (-a₀ i) τ :=
            ((hasDerivAt_id τ).const_mul (-a₀ i)).congr_deriv (by ring)
          exact (hlin.add (hsqrt_d.mul_const (w i))).const_add (x i).out
      have heq : (fun u : ℝ ↦ F u w) = fun u ↦ torusLift f (γ u) :=
        funext fun u ↦ apply_torusShift_eq_torusLift f x _
      rw [heq]
      have hcomp := (hf1_cd.differentiable (by norm_num) (γ τ)).hasFDerivAt.comp_hasDerivAt τ hγ
      refine HasDerivAt.congr_deriv hcomp ?_
      have hvec : (fun i : Fin d ↦ -a₀ i + (D / Real.sqrt (2 * D * τ)) * w i) =
          ∑ j : Fin d, (-a₀ j + (D / Real.sqrt (2 * D * τ)) * w j) • Pi.single j (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hvec, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← torusPartialDeriv_coe j f (γ τ)]
      congr 2; ext i
      simp [γ, torusShift, QuotientAddGroup.mk_add]
    have hpt_bd : ∀ w : Fin d → ℝ, ∀ τ ∈ s, ‖F' τ w‖ ≤ bound w := by
      intro w τ hτ
      have hτ_pos : 0 < τ := by linarith [hτ.1]
      have hDτ_ge : D * t ≤ 2 * D * τ := by nlinarith [hτ.1, hD_pos]
      have hsqrt_le : Real.sqrt (D * t) ≤ Real.sqrt (2 * D * τ) := Real.sqrt_le_sqrt hDτ_ge
      have hdiv_le : D / Real.sqrt (2 * D * τ) ≤ D / Real.sqrt (D * t) :=
        div_le_div_of_nonneg_left hD_pos.le (Real.sqrt_pos.2 (by positivity)) hsqrt_le
      dsimp only [F', bound]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ (hBg j _) (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add (abs_neg (a₀ j)).le
        (by rw [abs_mul, abs_of_pos (by positivity : 0 < D / Real.sqrt (2 * D * τ))]
            exact mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg (w j))))
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Eventually.of_forall fun τ ↦ (hF_cont τ).aestronglyMeasurable) hFt_int
      (hF'_cont t).aestronglyMeasurable (ae_of_all _ hpt_bd) hbound_int (ae_of_all _ hpt_deriv)
    rw [show (fun τ ↦ singleParticleSemigroup a₀ D f τ x) =
        fun τ ↦ ∫ w, F τ w ∂stdGaussianVec d from rfl]
    refine HasDerivAt.congr_deriv hderiv ?_
    let y₀ : Torus2Pi d := torusShift x (fun i ↦ -a₀ i * t)
    let σ : ℝ := Real.sqrt (2 * D * t)
    have hσ_pos : 0 < σ := Real.sqrt_pos.2 (by positivity)
    have hsh_eq : ∀ w : Fin d → ℝ,
        torusShift x (fun i ↦ -a₀ i * t + σ * w i) = torusShift y₀ (fun i ↦ σ * w i) :=
      fun w ↦ torusShift_add x (fun i ↦ -a₀ i * t) (fun i ↦ σ * w i)
    have hsh_cont : Continuous (fun w : Fin d → ℝ ↦ torusShift y₀ (fun i ↦ σ * w i)) :=
      continuous_pi fun i ↦ continuous_const.add
        (continuous_quotient_mk'.comp (continuous_const.mul (continuous_apply i)))
    have hint_pd : ∀ j : Fin d, Integrable
        (fun w : Fin d → ℝ ↦ torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i)))
        (stdGaussianVec d) := fun j ↦
      Integrable.of_bound ((continuous_torusPartialDeriv j hf1).comp hsh_cont).aestronglyMeasurable
        (Bg j) (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hBg j _)
    have hint_wpd : ∀ j : Fin d, Integrable
        (fun w : Fin d → ℝ ↦ w j * torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i)))
        (stdGaussianVec d) := fun j ↦ by
      refine ((integrable_coord_abs_stdGaussianVec j).const_mul (Bg j)).mono
        ((continuous_apply j).mul
          ((continuous_torusPartialDeriv j hf1).comp hsh_cont)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (hBg_nn j) (abs_nonneg (w j))), mul_comm |w j|]
      exact mul_le_mul_of_nonneg_right (hBg j _) (abs_nonneg (w j))
    have hint_pd2 : ∀ j : Fin d, Integrable
        (fun w : Fin d → ℝ ↦
          torusPartialDeriv j (torusPartialDeriv j f) (torusShift y₀ (fun i ↦ σ * w i)))
        (stdGaussianVec d) := fun j ↦ by
      have hcd := continuous_torusPartialDeriv j (torusContDiff_one_torusPartialDeriv j hf)
      obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn hcd.continuousOn
      exact Integrable.of_bound (hcd.comp hsh_cont).aestronglyMeasurable B₂
        (ae_of_all _ fun w ↦ hB₂ _ (Set.mem_univ _))
    have hF't_sum : ∫ w : Fin d → ℝ, F' t w ∂stdGaussianVec d =
        ∑ j : Fin d, ((-a₀ j) * ∫ w, torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i))
            ∂stdGaussianVec d +
          D * ∫ w, torusPartialDeriv j (torusPartialDeriv j f) (torusShift y₀ (fun i ↦ σ * w i))
            ∂stdGaussianVec d) := by
      have hterm_int : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable
          (fun w : Fin d → ℝ ↦ (-a₀ j + (D / σ) * w j) *
            torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i))) (stdGaussianVec d) := by
        intro j _
        have hsum := ((hint_pd j).const_mul (-a₀ j)).add ((hint_wpd j).const_mul (D / σ))
        exact hsum.congr (ae_of_all _ fun w ↦ by dsimp only [Pi.add_apply]; ring)
      have hF't_eq : F' t = fun w ↦ ∑ j : Fin d,
          (-a₀ j + (D / σ) * w j) * torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i)) := by
        ext w; dsimp only [F']; simp_rw [show Real.sqrt (2 * D * t) = σ from rfl, hsh_eq w]
      rw [hF't_eq, integral_sum_finset_cc Finset.univ hterm_int]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsplit : (fun w : Fin d → ℝ ↦ (-a₀ j + (D / σ) * w j) *
          torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i))) =
          fun w ↦ (-a₀ j) * torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i)) +
            (D / σ) * (w j * torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i))) := by
        ext w; ring
      rw [hsplit, integral_add ((hint_pd j).const_mul _) ((hint_wpd j).const_mul _),
        integral_const_mul, integral_const_mul, stein_coord_torusShift hf y₀ σ j]
      congr 1
      field_simp [hσ_pos.ne']
    rw [hF't_sum, singleParticleSemigroup]
    simp_rw [show Real.sqrt (2 * D * t) = σ from rfl, hsh_eq, torusGrad_def, torusLaplacian_def]
    have h1 : Integrable (fun w : Fin d → ℝ ↦
        -(∑ j : Fin d, torusPartialDeriv j f (torusShift y₀ (fun i ↦ σ * w i)) * a₀ j))
        (stdGaussianVec d) :=
      ((integrable_sum_finset_cc Finset.univ fun j _ ↦ (hint_pd j).mul_const (a₀ j)).neg).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.neg_apply])
    have h2 : Integrable (fun w : Fin d → ℝ ↦
        D * ∑ j : Fin d,
          torusPartialDeriv j (torusPartialDeriv j f) (torusShift y₀ (fun i ↦ σ * w i)))
        (stdGaussianVec d) :=
      (integrable_sum_finset_cc Finset.univ fun j _ ↦ hint_pd2 j).const_mul D
    rw [integral_add h1 h2, integral_neg, integral_const_mul,
      integral_sum_finset_cc Finset.univ (fun j _ ↦ (hint_pd j).mul_const (a₀ j)),
      integral_sum_finset_cc Finset.univ (fun j _ ↦ hint_pd2 j), Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const]
    ring

end SingleParticleSemigroup


end Papers.arxiv_2510_27615

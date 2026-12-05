module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Papers.arxiv_2502_09432.Geometry
import Papers.arxiv_2502_09432.RectangularDual
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Policy Gradient Theorems and Uniform Smoothness

This module formalizes exact Fréchet policy gradients for discounted MDPs and rank-one perturbed
kernels, covering Proposition `rs:sap:RPG` (`main.tex:896–908`), Lemma `main:rs:PGT`
(`main.tex:548–553`), and the Approximate Policy Gradient Theorem (`main.tex:1302–1319`), together
with uniform gradient Lipschitzness and `L`-smoothness of `π ↦ J^π_P` across all valid transition
kernels `P`.

## Main definitions

* `saInner`, `saNormSq`, `saNorm`, `saInnerCLM`: Euclidean inner product and norm on `S → A → ℝ`.
* `weightedVal`, `weightedValGrad`, `policyGrad`: weighted value functional and exact policy
  gradient `d^π_P(s) Q^π_P(s, a)`.
* `rankOneOccCorrection`: rank-one occupation correction `c^π` (`main.tex:902`).
* `approxPolicyGrad`: four-term nominal policy gradient for rank-one perturbations
  (`main.tex:550, 1309`).

## Main results

* `weightedVal_sub_eq`, `hasFDerivAt_weightedVal`, `hasFDerivAt_returnVal_policy`: exact Fréchet
  policy gradient theorem (`main.tex:879`).
* `occMeasure_rankOneKernel`, `policyGrad_rankOneKernel_eq`, `sum_rankOneOccCorrection`:
  Proposition `rs:sap:RPG` (`main.tex:896–908`).
* `hasFDerivAt_returnVal_rankOneKernel`, `policyGrad_rankOneKernel_eq_approxPolicyGrad`: Lemma
  `main:rs:PGT` (`main.tex:548–553`) and Approximate Policy Gradient Theorem (`main.tex:1302–1319`).
* `policyGrad_saNorm_le`, `policyGrad_saNorm_sub_le`, `returnVal_smooth_upper`,
  `returnVal_smooth_lower`, `robustReturn_weakly_concave_upper`: uniform Lipschitzness,
  `L`-smoothness, and `L`-weak concavity of `π ↦ J^π_U`.
-/

open scoped Matrix ENNReal BigOperators Topology

namespace Papers.arxiv_2502_09432

public section

variable {S A : Type*}

/-! ### Euclidean inner product and norm on state-action tables `S → A → ℝ` -/

/-- Euclidean inner product on state-action tables `S → A → ℝ`. -/
def saInner [Fintype S] [Fintype A] (g Δ : S → A → ℝ) : ℝ :=
  ∑ s, ∑ a, g s a * Δ s a

/-- Squared Euclidean (Frobenius) norm on state-action tables `S → A → ℝ`. -/
def saNormSq [Fintype S] [Fintype A] (Δ : S → A → ℝ) : ℝ :=
  ∑ s, ∑ a, Δ s a ^ 2

/-- Euclidean (Frobenius) norm on state-action tables `S → A → ℝ`. -/
noncomputable def saNorm [Fintype S] [Fintype A] (Δ : S → A → ℝ) : ℝ :=
  Real.sqrt (saNormSq Δ)

/-- Evaluation lemma for `saInner`. -/
theorem saInner_eq [Fintype S] [Fintype A] (g Δ : S → A → ℝ) :
    saInner g Δ = ∑ s, ∑ a, g s a * Δ s a := by
  rfl

/-- Evaluation lemma for `saNormSq`. -/
theorem saNormSq_eq [Fintype S] [Fintype A] (Δ : S → A → ℝ) :
    saNormSq Δ = ∑ s, ∑ a, Δ s a ^ 2 := by
  rfl

/-- Evaluation lemma for `saNorm`. -/
theorem saNorm_eq_sqrt [Fintype S] [Fintype A] (Δ : S → A → ℝ) :
    saNorm Δ = Real.sqrt (saNormSq Δ) := by
  rfl

/-- `0 ≤ saNormSq Δ`. -/
theorem saNormSq_nonneg [Fintype S] [Fintype A] (Δ : S → A → ℝ) : 0 ≤ saNormSq Δ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `0 ≤ saNorm Δ`. -/
theorem saNorm_nonneg [Fintype S] [Fintype A] (Δ : S → A → ℝ) : 0 ≤ saNorm Δ :=
  Real.sqrt_nonneg _

/-- `saNorm Δ ^ 2 = saNormSq Δ`. -/
theorem saNorm_sq [Fintype S] [Fintype A] (Δ : S → A → ℝ) :
    saNorm Δ ^ 2 = saNormSq Δ :=
  Real.sq_sqrt (saNormSq_nonneg Δ)

/-- Symmetry of `saInner`. -/
theorem saInner_comm [Fintype S] [Fintype A] (u v : S → A → ℝ) :
    saInner u v = saInner v u := by
  simp only [saInner_eq]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- `saInner u u = saNormSq u`. -/
theorem saInner_self [Fintype S] [Fintype A] (u : S → A → ℝ) :
    saInner u u = saNormSq u := by
  simp only [saInner_eq, saNormSq_eq, sq]

/-- `saNormSq` is symmetric under negation. -/
theorem saNormSq_neg [Fintype S] [Fintype A] (u : S → A → ℝ) :
    saNormSq (-u) = saNormSq u := by
  simp [saNormSq_eq]

/-- `saNormSq (u - v) = saNormSq (v - u)`. -/
theorem saNormSq_sub_comm [Fintype S] [Fintype A] (u v : S → A → ℝ) :
    saNormSq (u - v) = saNormSq (v - u) := by
  simp only [saNormSq_eq, Pi.sub_apply]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Quadratic expansion `‖u + v‖² = ‖u‖² + 2 ⟨u, v⟩ + ‖v‖²`. -/
theorem saNormSq_add [Fintype S] [Fintype A] (u v : S → A → ℝ) :
    saNormSq (u + v) = saNormSq u + 2 * saInner u v + saNormSq v := by
  simp only [saNormSq_eq, saInner_eq, Pi.add_apply, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Quadratic expansion `‖u - v‖² = ‖u‖² - 2 ⟨u, v⟩ + ‖v‖²`. -/
theorem saNormSq_sub [Fintype S] [Fintype A] (u v : S → A → ℝ) :
    saNormSq (u - v) = saNormSq u - 2 * saInner u v + saNormSq v := by
  simp only [saNormSq_eq, saInner_eq, Pi.sub_apply, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Scaling of `saNormSq`. -/
theorem saNormSq_smul [Fintype S] [Fintype A] (c : ℝ) (u : S → A → ℝ) :
    saNormSq (c • u) = c ^ 2 * saNormSq u := by
  simp only [saNormSq_eq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Scaling of `saNorm`. -/
theorem saNorm_smul [Fintype S] [Fintype A] (c : ℝ) (u : S → A → ℝ) :
    saNorm (c • u) = |c| * saNorm u := by
  rw [saNorm_eq_sqrt, saNorm_eq_sqrt, saNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- `saInner` is linear in the second argument. -/
theorem saInner_add_right [Fintype S] [Fintype A] (g u v : S → A → ℝ) :
    saInner g (u + v) = saInner g u + saInner g v := by
  simp only [saInner_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `saInner` is linear in the first argument. -/
theorem saInner_add_left [Fintype S] [Fintype A] (g₁ g₂ Δ : S → A → ℝ) :
    saInner (g₁ + g₂) Δ = saInner g₁ Δ + saInner g₂ Δ := by
  simp only [saInner_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `saInner` is homogeneous in the second argument. -/
theorem saInner_smul_right [Fintype S] [Fintype A] (g : S → A → ℝ) (c : ℝ) (Δ : S → A → ℝ) :
    saInner g (c • Δ) = c * saInner g Δ := by
  simp only [saInner_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- `saInner` is homogeneous in the first argument. -/
theorem saInner_smul_left [Fintype S] [Fintype A] (c : ℝ) (g Δ : S → A → ℝ) :
    saInner (c • g) Δ = c * saInner g Δ := by
  simp only [saInner_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- `saInner` distributes over subtraction in the second argument. -/
theorem saInner_sub_right [Fintype S] [Fintype A] (g u v : S → A → ℝ) :
    saInner g (u - v) = saInner g u - saInner g v := by
  simp only [saInner_eq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `saInner` distributes over subtraction in the first argument. -/
theorem saInner_sub_left [Fintype S] [Fintype A] (g₁ g₂ Δ : S → A → ℝ) :
    saInner (g₁ - g₂) Δ = saInner g₁ Δ - saInner g₂ Δ := by
  simp only [saInner_eq, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Cauchy–Schwarz inequality for `saInner`: `|saInner g Δ| ≤ saNorm g * saNorm Δ`. -/
theorem abs_saInner_le_saNorm_mul [Fintype S] [Fintype A] (g Δ : S → A → ℝ) :
    |saInner g Δ| ≤ saNorm g * saNorm Δ := by
  have hsq : saInner g Δ ^ 2 ≤ saNormSq g * saNormSq Δ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S × A))
      (fun p ↦ g p.1 p.2) (fun p ↦ Δ p.1 p.2)
    simpa only [Fintype.sum_prod_type, saInner_eq, saNormSq_eq] using hcs
  have h1 : 0 ≤ saNorm g * saNorm Δ := mul_nonneg (saNorm_nonneg g) (saNorm_nonneg Δ)
  have h2 : (saNorm g * saNorm Δ) ^ 2 = saNormSq g * saNormSq Δ := by
    rw [mul_pow, saNorm_sq, saNorm_sq]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (saInner g Δ)]

/-- Continuous linear map `Δ ↦ saInner g Δ` on `S → A → ℝ`. -/
noncomputable def saInnerCLM [Fintype S] [Fintype A] (g : S → A → ℝ) : (S → A → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := saInner g
      map_add' := saInner_add_right g
      map_smul' := fun c Δ ↦ by simp [saInner_smul_right] }
    (∑ s, ∑ a, |g s a|)
    (fun Δ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, saInner_eq]
      calc |∑ s, ∑ a, g s a * Δ s a|
          ≤ ∑ s, |∑ a, g s a * Δ s a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s, ∑ a, |g s a * Δ s a| :=
            Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s, ∑ a, |g s a| * ‖Δ‖ := by
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |Δ s a| = ‖Δ s a‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖Δ s‖ := norm_le_pi_norm (Δ s) a
              _ ≤ ‖Δ‖ := norm_le_pi_norm Δ s
        _ = (∑ s, ∑ a, |g s a|) * ‖Δ‖ := by
            simp only [← Finset.sum_mul])

/-- Evaluation lemma for `saInnerCLM`. -/
@[simp]
theorem saInnerCLM_apply [Fintype S] [Fintype A] (g Δ : S → A → ℝ) :
    saInnerCLM g Δ = saInner g Δ := by
  rfl

/-- Extensionality of `saInnerCLM` via pointwise equality of tables. -/
theorem saInnerCLM_injective [Fintype S] [Fintype A]
    {g₁ g₂ : S → A → ℝ} (h : saInnerCLM g₁ = saInnerCLM g₂) : g₁ = g₂ := by
  classical
  ext s a
  let e : S → A → ℝ := fun s' a' ↦ if s' = s ∧ a' = a then 1 else 0
  have hev := congr_arg (fun L : (S → A → ℝ) →L[ℝ] ℝ ↦ L e) h
  simp only [saInnerCLM_apply, saInner_eq, e] at hev
  have hcalc : ∀ g : S → A → ℝ,
      ∑ s', ∑ a', g s' a' * (if s' = s ∧ a' = a then (1 : ℝ) else 0) = g s a := fun g ↦ by
    rw [Finset.sum_eq_single s
      (fun s' _ hs' ↦ Finset.sum_eq_zero fun a' _ ↦ by simp [hs'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single a
      (fun a' _ ha' ↦ by simp [ha'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rwa [hcalc g₁, hcalc g₂] at hev

/-! ### Exact Fréchet Policy Gradient Theorem (`main.tex:879`) -/

/-- Weighted value functional `w ⬝ᵥ v^π_x` as a function of policy `π`. -/
noncomputable def weightedVal [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (x : S → A → ℝ) (w : S → ℝ) (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  w ⬝ᵥ valueFn P x π γ

/-- Exact gradient table of `π ↦ weightedVal P x w γ π`: `(w ᵥ* D^π) s * Q^π_x(s, a)`. -/
noncomputable def weightedValGrad [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (x : S → A → ℝ) (w : S → ℝ) (γ : ℝ) (π : S → A → ℝ) : S → A → ℝ :=
  fun s a ↦ (w ᵥ* occupancyMatrix P π γ) s * qFn P x π γ s a

/-- Exact policy gradient table `∇_π J^π_P(s, a) = d^π_P(s) Q^π_P(s, a)` (`main.tex:879`). -/
noncomputable def policyGrad [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) : S → A → ℝ :=
  fun s a ↦ occMeasure P π γ μ s * qFn P R π γ s a

/-- Evaluation lemma for `weightedVal`. -/
theorem weightedVal_eq [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (x : S → A → ℝ) (w : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    weightedVal P x w γ π = w ⬝ᵥ valueFn P x π γ := by
  rfl

/-- Evaluation lemma for `policyGrad`. -/
theorem policyGrad_apply [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) (s : S) (a : A) :
    policyGrad P R π γ μ s a = occMeasure P π γ μ s * qFn P R π γ s a := by
  rfl

/-- `policyGrad` equals `weightedValGrad` with weight `μ`. -/
theorem policyGrad_eq_weightedValGrad [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) :
    policyGrad P R π γ μ = weightedValGrad P R μ γ π := by
  ext s a
  simp only [policyGrad_apply, weightedValGrad, occMeasure_eq_vecMul]

/-- Exact finite-difference identity for `weightedVal`: holds for arbitrary (not necessarily
simplex) perturbations `π' - π` whenever both `1 - γ P^π` and `1 - γ P^{π'}` are invertible. -/
theorem weightedVal_sub_eq [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (x : S → A → ℝ) (w : S → ℝ) (γ : ℝ) {π π' : S → A → ℝ}
    (hu : IsUnit (1 - γ • policyKernel P π)) (hu' : IsUnit (1 - γ • policyKernel P π')) :
    weightedVal P x w γ π' - weightedVal P x w γ π =
      ∑ s, (w ᵥ* occupancyMatrix P π' γ) s *
        ∑ a, (π' s a - π s a) * qFn P x π γ s a := by
  let M : Matrix S S ℝ := 1 - γ • policyKernel P π
  let M' : Matrix S S ℝ := 1 - γ • policyKernel P π'
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  have hdet' : IsUnit M'.det := (Matrix.isUnit_iff_isUnit_det M').mp hu'
  have hM_mul : M *ᵥ valueFn P x π γ = policyAvg π x := by
    rw [valueFn_eq_mulVec, occupancyMatrix_eq_inv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hM'_mul : M' *ᵥ valueFn P x π' γ = policyAvg π' x := by
    rw [valueFn_eq_mulVec, occupancyMatrix_eq_inv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet', Matrix.one_mulVec]
  have hdiff_mul : M' *ᵥ (valueFn P x π' γ - valueFn P x π γ) =
      fun s ↦ ∑ a, (π' s a - π s a) * qFn P x π γ s a := by
    ext s
    rw [Matrix.mulVec_sub, Pi.sub_apply, hM'_mul]
    have hM_s := congr_fun hM_mul s
    simp only [M, M', Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hM_s ⊢
    have hlin : policyAvg π' x s - policyAvg π x s +
        γ * ((policyKernel P π' *ᵥ valueFn P x π γ) s -
          (policyKernel P π *ᵥ valueFn P x π γ) s) =
        ∑ a, (π' s a - π s a) * qFn P x π γ s a := by
      simp only [policyAvg_apply, Matrix.mulVec, dotProduct, policyKernel_apply, qFn_eq,
        ← Finset.sum_sub_distrib]
      have hswap : ∀ π₁ : S → A → ℝ,
          ∑ s', (∑ a, π₁ s a * P s a s') * valueFn P x π γ s' =
          ∑ a, π₁ s a * ∑ s', P s a s' * valueFn P x π γ s' := fun π₁ ↦ by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
      have h1 : γ * (∑ s', ((∑ a, π' s a * P s a s') * valueFn P x π γ s' -
          (∑ a, π s a * P s a s') * valueFn P x π γ s')) =
          ∑ a, γ * ((π' s a - π s a) * ∑ s', P s a s' * valueFn P x π γ s') := by
        rw [Finset.sum_sub_distrib, hswap π', hswap π, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  have hv_sub : valueFn P x π' γ - valueFn P x π γ =
      occupancyMatrix P π' γ *ᵥ fun s ↦ ∑ a, (π' s a - π s a) * qFn P x π γ s a := by
    rw [← hdiff_mul, occupancyMatrix_eq_inv, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet', Matrix.one_mulVec]
  calc weightedVal P x w γ π' - weightedVal P x w γ π
      = w ⬝ᵥ (valueFn P x π' γ - valueFn P x π γ) := by
        rw [weightedVal_eq, weightedVal_eq, dotProduct_sub]
    _ = w ⬝ᵥ (occupancyMatrix P π' γ *ᵥ fun s ↦ ∑ a, (π' s a - π s a) * qFn P x π γ s a) := by
        rw [hv_sub]
    _ = (w ᵥ* occupancyMatrix P π' γ) ⬝ᵥ fun s ↦ ∑ a, (π' s a - π s a) * qFn P x π γ s a := by
        rw [Matrix.dotProduct_mulVec]
    _ = ∑ s, (w ᵥ* occupancyMatrix P π' γ) s * ∑ a, (π' s a - π s a) * qFn P x π γ s a := rfl

/-- Continuity of `π' ↦ 1 - γ • policyKernel P π'`. -/
private theorem continuous_one_sub_smul_policyKernel [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) :
    Continuous (fun π' : S → A → ℝ ↦ 1 - γ • policyKernel P π') := by
  have hpk : Continuous (fun π' : S → A → ℝ ↦ policyKernel P π') :=
    continuous_matrix fun s s' ↦ by simp only [policyKernel_apply]; fun_prop
  exact continuous_const.sub (hpk.const_smul γ)

/-- Continuity of `π' ↦ occupancyMatrix P π' γ` at any `π` with invertible `1 - γ P^π`. -/
theorem continuousAt_occupancyMatrix_policy [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hu : IsUnit (1 - γ • policyKernel P π)) :
    ContinuousAt (fun π' ↦ occupancyMatrix P π' γ) π := by
  have hlin := continuous_one_sub_smul_policyKernel P γ
  have hinv : ContinuousAt (fun π' ↦ (1 - γ • policyKernel P π')⁻¹) π :=
    (continuousAt_matrix_inv hu).comp (f := fun π' ↦ 1 - γ • policyKernel P π') hlin.continuousAt
  simpa only [occupancyMatrix_eq_inv] using hinv

/-- Exact Fréchet differentiability of `π ↦ weightedVal P x w γ π` at any `π` with invertible
`1 - γ P^π`. -/
theorem hasFDerivAt_weightedVal [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (x : S → A → ℝ) (w : S → ℝ) (γ : ℝ) {π : S → A → ℝ}
    (hu : IsUnit (1 - γ • policyKernel P π)) :
    HasFDerivAt (fun π' ↦ weightedVal P x w γ π')
      (saInnerCLM (weightedValGrad P x w γ π)) π := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlin := continuous_one_sub_smul_policyKernel P γ
  have hdet_cont : Continuous (fun π' : S → A → ℝ ↦ (1 - γ • policyKernel P π').det) :=
    Continuous.matrix_det hlin
  have hdet_ne : (1 - γ • policyKernel P π).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hev_unit : ∀ᶠ Δ : S → A → ℝ in 𝓝 0, IsUnit (1 - γ • policyKernel P (π + Δ)) := by
    have hopen : IsOpen {π' : S → A → ℝ | (1 - γ • policyKernel P π').det ≠ 0} :=
      isOpen_ne.preimage hdet_cont
    have hnhds : {π' : S → A → ℝ | (1 - γ • policyKernel P π').det ≠ 0} ∈ 𝓝 π :=
      hopen.mem_nhds hdet_ne
    have hshift : Filter.Tendsto (fun Δ : S → A → ℝ ↦ π + Δ) (𝓝 0) (𝓝 π) := by
      have h0 := (continuous_const_add π).continuousAt (x := (0 : S → A → ℝ))
      rwa [ContinuousAt, add_zero] at h0
    filter_upwards [hshift hnhds] with Δ hΔ
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hΔ)
  let err : (S → A → ℝ) → ℝ := fun Δ ↦
    ∑ s, |(w ᵥ* occupancyMatrix P (π + Δ) γ) s - (w ᵥ* occupancyMatrix P π γ) s| *
      ∑ a, |qFn P x π γ s a|
  have herr_cont : ContinuousAt err 0 := by
    have hD : ContinuousAt (fun Δ : S → A → ℝ ↦ occupancyMatrix P (π + Δ) γ) 0 :=
      (continuousAt_occupancyMatrix_policy P γ hu).comp_of_eq
        (continuous_const_add π).continuousAt (add_zero π)
    have hD_ent : ∀ t s, ContinuousAt (fun Δ ↦ occupancyMatrix P (π + Δ) γ t s) 0 := fun t s ↦
      (continuous_apply_apply t s).continuousAt.comp hD
    have hvec : ∀ s, ContinuousAt (fun Δ ↦ (w ᵥ* occupancyMatrix P (π + Δ) γ) s) 0 := fun s ↦ by
      simp only [Matrix.vecMul, dotProduct]
      fun_prop
    dsimp only [err]
    fun_prop
  have herr_zero : err 0 = 0 := by simp [err]
  have hev_err : ∀ᶠ Δ : S → A → ℝ in 𝓝 0, err Δ ≤ c := by
    have hlt : ∀ᶠ Δ in 𝓝 (0 : S → A → ℝ), err Δ < c := by
      have hmem : Set.Iio c ∈ 𝓝 (err 0) := Iio_mem_nhds (by rw [herr_zero]; exact hc)
      exact herr_cont.preimage_mem_nhds hmem
    filter_upwards [hlt] with Δ hΔ using hΔ.le
  filter_upwards [hev_unit, hev_err] with Δ hΔ_unit hΔ_err
  rw [Real.norm_eq_abs, weightedVal_sub_eq P x w γ hu hΔ_unit]
  simp only [saInnerCLM_apply, saInner_eq, weightedValGrad, Pi.add_apply, add_sub_cancel_left]
  have hrem : (∑ s, (w ᵥ* occupancyMatrix P (π + Δ) γ) s * ∑ a, Δ s a * qFn P x π γ s a) -
      ∑ s, ∑ a, (w ᵥ* occupancyMatrix P π γ) s * qFn P x π γ s a * Δ s a =
      ∑ s, ((w ᵥ* occupancyMatrix P (π + Δ) γ) s - (w ᵥ* occupancyMatrix P π γ) s) *
        ∑ a, Δ s a * qFn P x π γ s a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h2 : ∑ a, (w ᵥ* occupancyMatrix P π γ) s * qFn P x π γ s a * Δ s a =
        (w ᵥ* occupancyMatrix P π γ) s * ∑ a, Δ s a * qFn P x π γ s a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h2]; ring
  rw [hrem]
  calc |∑ s, ((w ᵥ* occupancyMatrix P (π + Δ) γ) s - (w ᵥ* occupancyMatrix P π γ) s) *
          ∑ a, Δ s a * qFn P x π γ s a|
      ≤ ∑ s, |((w ᵥ* occupancyMatrix P (π + Δ) γ) s - (w ᵥ* occupancyMatrix P π γ) s) *
          ∑ a, Δ s a * qFn P x π γ s a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, |(w ᵥ* occupancyMatrix P (π + Δ) γ) s - (w ᵥ* occupancyMatrix P π γ) s| *
          ((∑ a, |qFn P x π γ s a|) * ‖Δ‖) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ a, Δ s a * qFn P x π γ s a|
            ≤ ∑ a, |Δ s a * qFn P x π γ s a| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a, |qFn P x π γ s a| * ‖Δ‖ := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [abs_mul, mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |Δ s a| = ‖Δ s a‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖Δ s‖ := norm_le_pi_norm (Δ s) a
                _ ≤ ‖Δ‖ := norm_le_pi_norm Δ s
          _ = (∑ a, |qFn P x π γ s a|) * ‖Δ‖ := (Finset.sum_mul _ _ _).symm
    _ = err Δ * ‖Δ‖ := by
        dsimp only [err]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ c * ‖Δ‖ := mul_le_mul_of_nonneg_right hΔ_err (norm_nonneg Δ)

/-- **Policy Gradient Theorem** (`main.tex:879`): for any valid transition kernel `P`, policy `π`,
and `0 ≤ γ < 1`, the return `π' ↦ returnVal P R π' γ μ` is Fréchet differentiable at `π` with
gradient `policyGrad P R π γ μ s a = occMeasure P π γ μ s * qFn P R π γ s a`. -/
theorem hasFDerivAt_returnVal_policy [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} (R : S → A → ℝ) {π : S → A → ℝ} {γ : ℝ} (μ : S → ℝ)
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    HasFDerivAt (fun π' ↦ returnVal P R π' γ μ) (saInnerCLM (policyGrad P R π γ μ)) π := by
  have hu : IsUnit (1 - γ • policyKernel P π) :=
    isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  rw [policyGrad_eq_weightedValGrad]
  have hEq : (fun π' ↦ returnVal P R π' γ μ) = fun π' ↦ weightedVal P R μ γ π' := by
    funext π'; rw [returnVal_eq_dot, weightedVal_eq]
  rw [hEq]
  exact hasFDerivAt_weightedVal P R μ γ hu

/-! ### Proposition `rs:sap:RPG` (`main.tex:896–908`) & Lemma `main:rs:PGT` (`main.tex:548–553`) -/

/-- Rank-one occupation-measure correction `c^π` from Proposition `rs:sap:RPG`
(`main.tex:902`). -/
noncomputable def rankOneOccCorrection [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (b : S → A → ℝ) (k : S → ℝ) (π : S → A → ℝ) (γ : ℝ)
    (μ : S → ℝ) : S → ℝ :=
  (γ * (occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) / (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) •
    (k ᵥ* occupancyMatrix Phat π γ)

/-- Occupation measure of a rank-one perturbed kernel `Phat - b kᵀ` equals nominal occupation
measure minus the correction `rankOneOccCorrection`. -/
theorem occMeasure_rankOneKernel [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {b : S → A → ℝ} {k : S → ℝ} {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hPhat : IsTransitionKernel Phat) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) ≠ 0) :
    occMeasure (rankOneKernel Phat b k) π γ μ =
      occMeasure Phat π γ μ - rankOneOccCorrection Phat b k π γ μ := by
  ext s
  have hvec : (μ ᵥ* Matrix.vecMulVec (valueFn Phat b π γ) (k ᵥ* occupancyMatrix Phat π γ)) s =
      (occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * (k ᵥ* occupancyMatrix Phat π γ) s := by
    have hdot : μ ⬝ᵥ valueFn Phat b π γ = occMeasure Phat π γ μ ⬝ᵥ policyAvg π b := by
      rw [← returnVal_eq_dot, returnVal_eq_dot_occMeasure]
    rw [← hdot]
    simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [occMeasure_eq_vecMul, occupancyMatrix_rankOneKernel hPhat hπ hγ0 hγ1 hd,
    Matrix.vecMul_sub, Matrix.vecMul_smul]
  simp only [Pi.sub_apply, rankOneOccCorrection, Pi.smul_apply, smul_eq_mul]
  rw [hvec, ← occMeasure_eq_vecMul]
  ring

/-- **Proposition `rs:sap:RPG`** (`main.tex:896–904`): the policy gradient of a rank-one perturbed
kernel `P = Phat - b kᵀ` equals `(d^π(s) - c^π(s)) Q^π_P(s, a)`. -/
theorem policyGrad_rankOneKernel_eq [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {b : S → A → ℝ} {k : S → ℝ} (R : S → A → ℝ)
    {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hPhat : IsTransitionKernel Phat) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) ≠ 0) (s : S) (a : A) :
    policyGrad (rankOneKernel Phat b k) R π γ μ s a =
      (occMeasure Phat π γ μ s - rankOneOccCorrection Phat b k π γ μ s) *
        qFn (rankOneKernel Phat b k) R π γ s a := by
  rw [policyGrad_apply, occMeasure_rankOneKernel hPhat hπ hγ0 hγ1 hd, Pi.sub_apply]

/-- **Zero-sum property of the correction `c^π`** (`main.tex:907–908`): whenever `∑ s, k s = 0`,
`∑ s, rankOneOccCorrection Phat b k π γ μ s = 0`. -/
theorem sum_rankOneOccCorrection [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {b : S → A → ℝ} {k : S → ℝ} {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hPhat : IsTransitionKernel Phat) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hk : ∑ s, k s = 0) :
    ∑ s, rankOneOccCorrection Phat b k π γ μ s = 0 := by
  simp only [rankOneOccCorrection, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hsum_dk : ∑ s, (k ᵥ* occupancyMatrix Phat π γ) s = 0 := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    have hrow : ∀ t, ∑ s, k t * occupancyMatrix Phat π γ t s = k t * (1 - γ)⁻¹ := fun t ↦ by
      rw [← Finset.mul_sum, occupancyMatrix_eq_inv,
        sum_inv_one_sub_smul_row (policyKernel_mem_rowStochastic hPhat hπ) hγ0 hγ1 t]
    simp_rw [hrow, ← Finset.sum_mul, hk, zero_mul]
  rw [hsum_dk, mul_zero]

/-- Four-term nominal policy gradient formula from **Lemma `main:rs:PGT`** (`main.tex:550`) and
**Approximate Policy Gradient Theorem** (`main.tex:1309`). -/
noncomputable def approxPolicyGrad [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (b : S → A → ℝ) (k : S → ℝ) (R : S → A → ℝ)
    (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) : S → A → ℝ :=
  let d := occMeasure Phat π γ μ
  let D := occupancyMatrix Phat π γ
  let vR := valueFn Phat R π γ
  let vb := valueFn Phat b π γ
  let QR := qFn Phat R π γ
  let Qb := qFn Phat b π γ
  let Jb := returnVal Phat b π γ μ
  let denom := 1 + γ * (k ⬝ᵥ vb)
  fun s a ↦
    d s * QR s a
    - (γ * (k ⬝ᵥ vR) / denom) * (d s * Qb s a)
    - (γ * Jb / denom) * ((k ᵥ* D) s * QR s a)
    + (γ ^ 2 * Jb * (k ⬝ᵥ vR) / denom ^ 2) * ((k ᵥ* D) s * Qb s a)

/-- **Lemma `main:rs:PGT`** (`main.tex:548–553`) & **Approximate Policy Gradient Theorem**
(`main.tex:1302–1319`): the Fréchet derivative of `π' ↦ J^{π'}_{Phat - b kᵀ}` at `π` equals
`saInnerCLM (approxPolicyGrad Phat b k R π γ μ)`, expressed solely in nominal quantities. -/
theorem hasFDerivAt_returnVal_rankOneKernel [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} (b : S → A → ℝ) (k : S → ℝ) (R : S → A → ℝ)
    {π : S → A → ℝ} {γ : ℝ} (μ : S → ℝ)
    (hPhat : IsTransitionKernel Phat) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) ≠ 0) :
    HasFDerivAt (fun π' ↦ returnVal (rankOneKernel Phat b k) R π' γ μ)
      (saInnerCLM (approxPolicyGrad Phat b k R π γ μ)) π := by
  have hu0 : IsUnit (1 - γ • policyKernel Phat π) :=
    isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hPhat hπ) hγ0 hγ1
  have h1 := hasFDerivAt_weightedVal Phat R μ γ hu0
  have h2 := hasFDerivAt_weightedVal Phat b μ γ hu0
  have h3 := hasFDerivAt_weightedVal Phat R k γ hu0
  have h4 := hasFDerivAt_weightedVal Phat b k γ hu0
  have hden : HasFDerivAt (fun π' ↦ 1 + γ * weightedVal Phat b k γ π')
      (γ • saInnerCLM (weightedValGrad Phat b k γ π)) π := by
    simpa using (h4.const_mul γ).const_add 1
  have hnum : HasFDerivAt (fun π' ↦ weightedVal Phat b μ γ π' * weightedVal Phat R k γ π')
      (weightedVal Phat b μ γ π • saInnerCLM (weightedValGrad Phat R k γ π) +
        weightedVal Phat R k γ π • saInnerCLM (weightedValGrad Phat b μ γ π)) π :=
    h2.mul h3
  have hd' : 1 + γ * weightedVal Phat b k γ π ≠ 0 := hd
  have hden_inv : HasFDerivAt (fun π' ↦ (1 + γ * weightedVal Phat b k γ π')⁻¹)
      ((-((1 + γ * weightedVal Phat b k γ π) ^ 2)⁻¹) •
        (γ • saInnerCLM (weightedValGrad Phat b k γ π))) π :=
    (hasDerivAt_inv hd').comp_hasFDerivAt π hden
  have hfrac := hnum.mul hden_inv
  have hcomb := h1.sub (hfrac.const_mul γ)
  have hlin0 := continuous_one_sub_smul_policyKernel Phat γ
  have hev_u0 : ∀ᶠ π' in 𝓝 π, IsUnit (1 - γ • policyKernel Phat π') := by
    have hopen : IsOpen {π' : S → A → ℝ | (1 - γ • policyKernel Phat π').det ≠ 0} :=
      isOpen_ne.preimage (Continuous.matrix_det hlin0)
    have hdet0 : (1 - γ • policyKernel Phat π).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu0)
    filter_upwards [hopen.mem_nhds hdet0] with π' hπ'
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hπ')
  have hev_den : ∀ᶠ π' in 𝓝 π, 1 + γ * weightedVal Phat b k γ π' ≠ 0 :=
    hden.continuousAt.eventually_ne hd'
  have hev_eq : (fun π' ↦ returnVal (rankOneKernel Phat b k) R π' γ μ) =ᶠ[𝓝 π]
      fun π' ↦ weightedVal Phat R μ γ π' -
        γ * (weightedVal Phat b μ γ π' * weightedVal Phat R k γ π' *
          (1 + γ * weightedVal Phat b k γ π')⁻¹) := by
    filter_upwards [hev_u0, hev_den] with π' hu' hden'
    have hocc' : occupancyMatrix (rankOneKernel Phat b k) π' γ =
        occupancyMatrix Phat π' γ -
          (γ / (1 + γ * (k ⬝ᵥ valueFn Phat b π' γ))) •
            Matrix.vecMulVec (valueFn Phat b π' γ) (k ᵥ* occupancyMatrix Phat π' γ) := by
      rw [occupancyMatrix_eq_inv, policyKernel_rankOneKernel]
      have hmat : 1 - γ • (policyKernel Phat π' - Matrix.vecMulVec (policyAvg π' b) k) =
          (1 - γ • policyKernel Phat π') + γ • Matrix.vecMulVec (policyAvg π' b) k := by
        rw [smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
      rw [hmat]
      have hval : (1 - γ • policyKernel Phat π')⁻¹ *ᵥ policyAvg π' b = valueFn Phat b π' γ := by
        rw [valueFn_eq_mulVec, occupancyMatrix_eq_inv]
      have hd'' : 1 + γ * (k ⬝ᵥ ((1 - γ • policyKernel Phat π')⁻¹ *ᵥ policyAvg π' b)) ≠ 0 := by
        rwa [hval]
      rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec hu' γ hd'', hval,
        ← occupancyMatrix_eq_inv]
    have hvec : Matrix.vecMulVec (valueFn Phat b π' γ) (k ᵥ* occupancyMatrix Phat π' γ) *ᵥ
        policyAvg π' R = (k ⬝ᵥ valueFn Phat R π' γ) • valueFn Phat b π' γ := by
      ext s
      rw [valueFn_eq_mulVec (R := R)]
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.vecMul]
      calc ∑ s', valueFn Phat b π' γ s * (∑ t, k t * occupancyMatrix Phat π' γ t s') *
              policyAvg π' R s'
          = valueFn Phat b π' γ s *
              ∑ s', (∑ t, k t * occupancyMatrix Phat π' γ t s') * policyAvg π' R s' := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = valueFn Phat b π' γ s *
              ∑ t, k t * ∑ s', occupancyMatrix Phat π' γ t s' * policyAvg π' R s' := by
              congr 1
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = (∑ t, k t * ∑ s', occupancyMatrix Phat π' γ t s' * policyAvg π' R s') *
              valueFn Phat b π' γ s := by ring
    rw [returnVal_eq_dot, valueFn_eq_mulVec, hocc', Matrix.sub_mulVec, Matrix.smul_mulVec, hvec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← valueFn_eq_mulVec]
    simp only [weightedVal_eq, div_eq_mul_inv]
    ring
  have hclm : saInnerCLM (weightedValGrad Phat R μ γ π) -
      γ • ((weightedVal Phat b μ γ π * weightedVal Phat R k γ π) •
          (-((1 + γ * weightedVal Phat b k γ π) ^ 2)⁻¹) •
            (γ • saInnerCLM (weightedValGrad Phat b k γ π)) +
        (1 + γ * weightedVal Phat b k γ π)⁻¹ •
          (weightedVal Phat b μ γ π • saInnerCLM (weightedValGrad Phat R k γ π) +
            weightedVal Phat R k γ π • saInnerCLM (weightedValGrad Phat b μ γ π))) =
      saInnerCLM (approxPolicyGrad Phat b k R π γ μ) := by
    ext Δ
    simp only [sub_apply, smul_apply, add_apply, saInnerCLM_apply, smul_eq_mul,
      saInner_eq, approxPolicyGrad, weightedValGrad, weightedVal_eq, returnVal_eq_dot,
      occMeasure_eq_vecMul]
    have hden_ne : (1 + γ * (k ⬝ᵥ valueFn Phat b π γ)) ≠ 0 := hd
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp [hden_ne]
    ring
  rw [← hclm]
  exact hcomb.congr_of_eventuallyEq hev_eq

/-- Exact pointwise equality between the policy gradient of a valid rank-one kernel
`P = Phat - b kᵀ` and the four-term nominal formula `approxPolicyGrad` (`main.tex:550, 1309`). -/
theorem policyGrad_rankOneKernel_eq_approxPolicyGrad [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {b : S → A → ℝ} {k : S → ℝ} (R : S → A → ℝ)
    {π : S → A → ℝ} {γ : ℝ} (μ : S → ℝ)
    (hPhat : IsTransitionKernel Phat) (hP1 : IsTransitionKernel (rankOneKernel Phat b k))
    (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) ≠ 0) :
    policyGrad (rankOneKernel Phat b k) R π γ μ = approxPolicyGrad Phat b k R π γ μ := by
  have h1 := hasFDerivAt_returnVal_policy R μ hP1 hπ hγ0 hγ1
  have h2 := hasFDerivAt_returnVal_rankOneKernel b k R μ hPhat hπ hγ0 hγ1 hd
  exact saInnerCLM_injective (h1.unique h2)

/-! ### Uniform Lipschitzness, `L`-Smoothness, and `L`-Weak Concavity across all kernels `P` -/

/-- Row `L₁` bound for any policy perturbation: `∑ a, |Δ s a| ≤ √|A| * saNorm Δ`. -/
private theorem sum_abs_action_le_sqrt_card_mul_saNorm [Fintype S] [Fintype A]
    (Δ : S → A → ℝ) (s : S) :
    ∑ a, |Δ s a| ≤ Real.sqrt (Fintype.card A) * saNorm Δ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun _ ↦ (1 : ℝ)) (fun a ↦ |Δ s a|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hle : ∑ a, Δ s a ^ 2 ≤ saNormSq Δ := by
    rw [saNormSq_eq]
    exact Finset.single_le_sum (f := fun s' ↦ ∑ a, Δ s' a ^ 2)
      (fun s' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
  have hsq : (∑ a, |Δ s a|) ^ 2 ≤ (Fintype.card A : ℝ) * saNormSq Δ :=
    le_trans hcs (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card A) * saNorm Δ :=
    mul_nonneg (Real.sqrt_nonneg _) (saNorm_nonneg _)
  have hrhs_sq : (Real.sqrt (Fintype.card A) * saNorm Δ) ^ 2 =
      (Fintype.card A : ℝ) * saNormSq Δ := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), saNorm_sq]
  nlinarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (Δ s a)]

/-- Uniform bound on `|valueFn P R π γ s|` when `|R s a| ≤ B_R`. -/
theorem abs_valueFn_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π : S → A → ℝ} {γ B_R : ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : ∀ s a, |R s a| ≤ B_R) (s : S) :
    |valueFn P R π γ s| ≤ B_R / (1 - γ) := by
  have hπ_prob : ∀ s', (∀ a, 0 ≤ π s' a) ∧ ∑ a, π s' a = 1 := fun s' ↦
    isProbDist_iff.mp (isPolicy_iff.mp hπ s')
  rw [valueFn_eq_mulVec, Matrix.mulVec, dotProduct]
  have hD_nn := inv_one_sub_smul_nonneg (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  have hD_row := sum_inv_one_sub_smul_row (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1 s
  have havg : ∀ s', |policyAvg π R s'| ≤ B_R := fun s' ↦ by
    rw [policyAvg_apply]
    calc |∑ a, π s' a * R s' a|
        ≤ ∑ a, |π s' a * R s' a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, π s' a * |R s' a| := Finset.sum_congr rfl fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg ((hπ_prob s').1 a)]
      _ ≤ ∑ a, π s' a * B_R := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hR s' a) ((hπ_prob s').1 a)
      _ = B_R := by rw [← Finset.sum_mul, (hπ_prob s').2, one_mul]
  calc |∑ s', occupancyMatrix P π γ s s' * policyAvg π R s'|
      ≤ ∑ s', |occupancyMatrix P π γ s s' * policyAvg π R s'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', occupancyMatrix P π γ s s' * |policyAvg π R s'| :=
        Finset.sum_congr rfl fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (by rw [occupancyMatrix_eq_inv]; exact hD_nn s s')]
    _ ≤ ∑ s', occupancyMatrix P π γ s s' * B_R := Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (havg s') (by rw [occupancyMatrix_eq_inv]; exact hD_nn s s')
    _ = (1 - γ)⁻¹ * B_R := by rw [← Finset.sum_mul, occupancyMatrix_eq_inv, hD_row]
    _ = B_R / (1 - γ) := by rw [div_eq_inv_mul]

/-- Uniform bound on `|qFn P R π γ s a|` when `|R s a| ≤ B_R`. -/
theorem abs_qFn_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π : S → A → ℝ} {γ B_R : ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : ∀ s a, |R s a| ≤ B_R) (s : S) (a : A) :
    |qFn P R π γ s a| ≤ B_R / (1 - γ) := by
  have hP_prob := isProbDist_iff.mp (isTransitionKernel_iff.mp hP s a)
  rw [qFn_eq]
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have htail : |P s a ⬝ᵥ valueFn P R π γ| ≤ B_R / (1 - γ) := by
    calc |∑ s', P s a s' * valueFn P R π γ s'|
        ≤ ∑ s', |P s a s' * valueFn P R π γ s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s', P s a s' * |valueFn P R π γ s'| := Finset.sum_congr rfl fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP_prob.1 s')]
      _ ≤ ∑ s', P s a s' * (B_R / (1 - γ)) := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (abs_valueFn_le hP hπ hγ0 hγ1 hR s') (hP_prob.1 s')
      _ = B_R / (1 - γ) := by rw [← Finset.sum_mul, hP_prob.2, one_mul]
  calc |R s a + γ * (P s a ⬝ᵥ valueFn P R π γ)|
      ≤ |R s a| + |γ * (P s a ⬝ᵥ valueFn P R π γ)| := abs_add_le _ _
    _ = |R s a| + γ * |P s a ⬝ᵥ valueFn P R π γ| := by rw [abs_mul, abs_of_nonneg hγ0]
    _ ≤ B_R + γ * (B_R / (1 - γ)) := add_le_add (hR s a) (mul_le_mul_of_nonneg_left htail hγ0)
    _ = B_R / (1 - γ) := by field_simp [h1m.ne']; ring

/-- Uniform bound on the Euclidean norm of the policy gradient:
`saNorm (policyGrad P R π γ μ) ≤ B_R * √|A| / (1 - γ)²`. -/
theorem policyGrad_saNorm_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) :
    saNorm (policyGrad P R π γ μ) ≤ B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hd_nn : ∀ s, 0 ≤ occMeasure P π γ μ s := occMeasure_nonneg hP hπ hμ hγ0 hγ1
  have hd_sum : ∑ s, occMeasure P π γ μ s = (1 - γ)⁻¹ := sum_occMeasure hP hπ hμ hγ0 hγ1
  have hsq : saNormSq (policyGrad P R π γ μ) ≤
      (B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2) ^ 2 := by
    have hsum_sq_d : ∑ s, occMeasure P π γ μ s ^ 2 ≤ ((1 - γ)⁻¹) ^ 2 := by
      rw [← hd_sum]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun s _ ↦ hd_nn s
    calc saNormSq (policyGrad P R π γ μ)
        = ∑ s, ∑ a, occMeasure P π γ μ s ^ 2 * qFn P R π γ s a ^ 2 := by
          simp only [saNormSq_eq, policyGrad_apply, mul_pow]
      _ ≤ ∑ s, ∑ _a : A, occMeasure P π γ μ s ^ 2 * (B_R / (1 - γ)) ^ 2 := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_qFn_le hP hπ hγ0 hγ1 hR s a) 2
      _ = (Fintype.card A : ℝ) * (B_R / (1 - γ)) ^ 2 * ∑ s, occMeasure P π γ μ s ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
            ← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card A : ℝ) * (B_R / (1 - γ)) ^ 2 * ((1 - γ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_sq_d (by positivity)
      _ = (B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_pow]
          field_simp [h1m.ne']
  have hrhs_nn : 0 ≤ B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 := by positivity
  nlinarith [saNorm_nonneg (policyGrad P R π γ μ), saNorm_sq (policyGrad P R π γ μ)]

/-- Uniform `L₁` Lipschitz bound for the occupation measure `π ↦ occMeasure P π γ μ`. -/
theorem sum_abs_occMeasure_sub_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {π π' : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hπ' : IsPolicy π') (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑ s, |occMeasure P π' γ μ s - occMeasure P π γ μ s| ≤
      γ * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hu := isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  have hu' := isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ') hγ0 hγ1
  have hres : occupancyMatrix P π' γ - occupancyMatrix P π γ =
      γ • (occupancyMatrix P π' γ * (policyKernel P π' - policyKernel P π) *
        occupancyMatrix P π γ) := by
    let M : Matrix S S ℝ := 1 - γ • policyKernel P π
    let M' : Matrix S S ℝ := 1 - γ • policyKernel P π'
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
    have hdet' : IsUnit M'.det := (Matrix.isUnit_iff_isUnit_det M').mp hu'
    have hM : M - M' = γ • (policyKernel P π' - policyKernel P π) := by
      simp only [M, M', smul_sub]; abel
    have h1 : occupancyMatrix P π' γ * (M - M') * occupancyMatrix P π γ =
        occupancyMatrix P π' γ - occupancyMatrix P π γ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        occupancyMatrix_eq_inv, occupancyMatrix_eq_inv]
      change M'⁻¹ * (M * M⁻¹) - (M'⁻¹ * M') * M⁻¹ = M'⁻¹ - M⁻¹
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet',
        Matrix.mul_one, Matrix.one_mul]
    rw [← h1, hM, Matrix.mul_smul, Matrix.smul_mul]
  let u : S → ℝ := occMeasure P π' γ μ ᵥ* (policyKernel P π' - policyKernel P π)
  have hdiff : occMeasure P π' γ μ - occMeasure P π γ μ = γ • (u ᵥ* occupancyMatrix P π γ) := by
    have h1 : occMeasure P π' γ μ - occMeasure P π γ μ =
        μ ᵥ* (occupancyMatrix P π' γ - occupancyMatrix P π γ) := by
      ext s
      rw [Pi.sub_apply, occMeasure_eq_vecMul, occMeasure_eq_vecMul]
      simp [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [h1, hres, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    dsimp only [u]; rw [occMeasure_eq_vecMul]
  have hD_nn := inv_one_sub_smul_nonneg (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  have hD_row := sum_inv_one_sub_smul_row (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  have hu_l1 : ∑ s', |u s'| ≤ (1 - γ)⁻¹ * Real.sqrt (Fintype.card A) * saNorm (π' - π) := by
    have hd'_nn := occMeasure_nonneg hP hπ' hμ hγ0 hγ1
    have hd'_sum := sum_occMeasure hP hπ' hμ hγ0 hγ1
    calc ∑ s', |u s'|
        = ∑ s', |∑ s, occMeasure P π' γ μ s * (policyKernel P π' s s' - policyKernel P π s s')| :=
          rfl
      _ ≤ ∑ s', ∑ s, occMeasure P π' γ μ s * |policyKernel P π' s s' - policyKernel P π s s'| := by
          refine Finset.sum_le_sum fun s' _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hd'_nn s)]
      _ = ∑ s, occMeasure P π' γ μ s * ∑ s', |policyKernel P π' s s' - policyKernel P π s s'| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ s, occMeasure P π' γ μ s * ∑ a, |(π' - π) s a| := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hd'_nn s)
          calc ∑ s', |policyKernel P π' s s' - policyKernel P π s s'|
              = ∑ s', |∑ a, (π' - π) s a * P s a s'| := by
                refine Finset.sum_congr rfl fun s' _ ↦ ?_
                simp only [policyKernel_apply, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_mul]
            _ ≤ ∑ s', ∑ a, |(π' - π) s a| * P s a s' := by
                refine Finset.sum_le_sum fun s' _ ↦
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
                rw [abs_mul,
                  abs_of_nonneg ((isProbDist_iff.mp (isTransitionKernel_iff.mp hP s a)).1 s')]
            _ = ∑ a, |(π' - π) s a| * ∑ s', P s a s' := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
            _ = ∑ a, |(π' - π) s a| :=
                Finset.sum_congr rfl fun a _ ↦ by
                  rw [(isProbDist_iff.mp (isTransitionKernel_iff.mp hP s a)).2, mul_one]
      _ ≤ ∑ s, occMeasure P π' γ μ s * (Real.sqrt (Fintype.card A) * saNorm (π' - π)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            (sum_abs_action_le_sqrt_card_mul_saNorm (π' - π) s) (hd'_nn s)
      _ = (1 - γ)⁻¹ * Real.sqrt (Fintype.card A) * saNorm (π' - π) := by
          rw [← Finset.sum_mul, hd'_sum, mul_assoc]
  calc ∑ s, |occMeasure P π' γ μ s - occMeasure P π γ μ s|
      = ∑ s, |γ * (u ᵥ* occupancyMatrix P π γ) s| := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs := congr_fun hdiff s
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congr_arg abs hs
    _ = γ * ∑ s, |∑ s', u s' * occupancyMatrix P π γ s' s| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [abs_mul, abs_of_nonneg hγ0]; rfl
    _ ≤ γ * ∑ s, ∑ s', |u s'| * occupancyMatrix P π γ s' s := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hγ0
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
        have hD_s : 0 ≤ occupancyMatrix P π γ s' s := by
          rw [occupancyMatrix_eq_inv]; exact hD_nn s' s
        rw [abs_mul, abs_of_nonneg hD_s]
    _ = γ * ∑ s', |u s'| * ∑ s, occupancyMatrix P π γ s' s := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum _ _ _).symm
    _ = γ * (1 - γ)⁻¹ * ∑ s', |u s'| := by
        have hsum_row : ∀ s', ∑ s, occupancyMatrix P π γ s' s = (1 - γ)⁻¹ := fun s' ↦ by
          rw [occupancyMatrix_eq_inv]; exact hD_row s'
        simp_rw [hsum_row, ← Finset.sum_mul]; ring
    _ ≤ γ * (1 - γ)⁻¹ * ((1 - γ)⁻¹ * Real.sqrt (Fintype.card A) * saNorm (π' - π)) :=
        mul_le_mul_of_nonneg_left hu_l1 (by positivity)
    _ = γ * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
        field_simp [h1m.ne']

/-- Uniform Lipschitz bound for `π ↦ valueFn P R π γ s` when `|R s a| ≤ B_R`. -/
theorem abs_valueFn_sub_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π π' : S → A → ℝ} {γ B_R : ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hπ' : IsPolicy π')
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) (s₀ : S) :
    |valueFn P R π' γ s₀ - valueFn P R π γ s₀| ≤
      B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hu := isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1
  have hu' := isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ') hγ0 hγ1
  let e : S → ℝ := Pi.single s₀ 1
  have he_val : ∀ π₁, weightedVal P R e γ π₁ = valueFn P R π₁ γ s₀ := fun π₁ ↦ by
    simp [weightedVal_eq, dotProduct, e, Pi.single_apply]
  have he_vec : e ᵥ* occupancyMatrix P π' γ = occupancyMatrix P π' γ s₀ := by
    ext s; simp [Matrix.vecMul, dotProduct, e, Pi.single_apply]
  have hdiff := weightedVal_sub_eq P R e γ hu hu'
  rw [he_val π', he_val π, he_vec] at hdiff
  rw [hdiff]
  have hD'_nn := inv_one_sub_smul_nonneg (policyKernel_mem_rowStochastic hP hπ') hγ0 hγ1
  have hD'_row := sum_inv_one_sub_smul_row (policyKernel_mem_rowStochastic hP hπ') hγ0 hγ1 s₀
  calc |∑ s, occupancyMatrix P π' γ s₀ s * ∑ a, (π' s a - π s a) * qFn P R π γ s a|
      ≤ ∑ s, occupancyMatrix P π' γ s₀ s * |∑ a, (π' s a - π s a) * qFn P R π γ s a| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by rw [occupancyMatrix_eq_inv]; exact hD'_nn s₀ s)]
    _ ≤ ∑ s, occupancyMatrix P π' γ s₀ s *
          ((B_R / (1 - γ)) * (Real.sqrt (Fintype.card A) * saNorm (π' - π))) := by
        refine Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left ?_ (by rw [occupancyMatrix_eq_inv]; exact hD'_nn s₀ s)
        calc |∑ a, (π' s a - π s a) * qFn P R π γ s a|
            ≤ ∑ a, |(π' s a - π s a) * qFn P R π γ s a| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a, |(π' - π) s a| * (B_R / (1 - γ)) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_qFn_le hP hπ hγ0 hγ1 hR s a) (abs_nonneg _)
          _ = (B_R / (1 - γ)) * ∑ a, |(π' - π) s a| := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ (B_R / (1 - γ)) * (Real.sqrt (Fintype.card A) * saNorm (π' - π)) :=
              mul_le_mul_of_nonneg_left (sum_abs_action_le_sqrt_card_mul_saNorm (π' - π) s)
                (by positivity)
    _ = (1 - γ)⁻¹ * ((B_R / (1 - γ)) * (Real.sqrt (Fintype.card A) * saNorm (π' - π))) := by
        rw [← Finset.sum_mul, occupancyMatrix_eq_inv, hD'_row]
    _ = B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
        field_simp [h1m.ne']

/-- **Uniform gradient Lipschitzness** across all valid transition kernels `P`:
`saNorm (policyGrad P R π' γ μ - policyGrad P R π γ μ) ≤
  (2 γ B_R |A| / (1 - γ)³) * saNorm (π' - π)`. -/
theorem policyGrad_saNorm_sub_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π π' : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hπ' : IsPolicy π') (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) :
    saNorm (policyGrad P R π' γ μ - policyGrad P R π γ μ) ≤
      (2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3) * saNorm (π' - π) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsn : 0 ≤ saNorm (π' - π) := saNorm_nonneg _
  have hQ_diff : ∀ s a, |qFn P R π' γ s a - qFn P R π γ s a| ≤
      γ * B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := fun s a ↦ by
    have hP_prob := isProbDist_iff.mp (isTransitionKernel_iff.mp hP s a)
    rw [qFn_eq, qFn_eq]
    have hsub : (R s a + γ * (P s a ⬝ᵥ valueFn P R π' γ)) -
        (R s a + γ * (P s a ⬝ᵥ valueFn P R π γ)) =
        γ * ∑ s', P s a s' * (valueFn P R π' γ s' - valueFn P R π γ s') := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsub, abs_mul, abs_of_nonneg hγ0]
    have hsum : |∑ s', P s a s' * (valueFn P R π' γ s' - valueFn P R π γ s')| ≤
        B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
      calc |∑ s', P s a s' * (valueFn P R π' γ s' - valueFn P R π γ s')|
          ≤ ∑ s', P s a s' * |valueFn P R π' γ s' - valueFn P R π γ s'| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (hP_prob.1 s')]
        _ ≤ ∑ s', P s a s' * (B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π)) :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (abs_valueFn_sub_le hP hπ hπ' hγ0 hγ1 hR hBR s') (hP_prob.1 s')
        _ = B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
            rw [← Finset.sum_mul, hP_prob.2, one_mul]
    calc γ * |∑ s', P s a s' * (valueFn P R π' γ s' - valueFn P R π γ s')|
        ≤ γ * (B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π)) :=
          mul_le_mul_of_nonneg_left hsum hγ0
      _ = γ * B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by ring
  let c : S → ℝ := fun s ↦
    |occMeasure P π' γ μ s - occMeasure P π γ μ s| * (B_R / (1 - γ)) +
      occMeasure P π γ μ s *
        (γ * B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π))
  have hc_nn : ∀ s, 0 ≤ c s := fun s ↦
    add_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
      (mul_nonneg (occMeasure_nonneg hP hπ hμ hγ0 hγ1 s) (by positivity))
  have hpt : ∀ s a, |(policyGrad P R π' γ μ - policyGrad P R π γ μ) s a| ≤ c s := fun s a ↦ by
    simp only [Pi.sub_apply, policyGrad_apply]
    have hsplit : occMeasure P π' γ μ s * qFn P R π' γ s a -
        occMeasure P π γ μ s * qFn P R π γ s a =
        (occMeasure P π' γ μ s - occMeasure P π γ μ s) * qFn P R π' γ s a +
          occMeasure P π γ μ s * (qFn P R π' γ s a - qFn P R π γ s a) := by ring
    rw [hsplit]
    calc |(occMeasure P π' γ μ s - occMeasure P π γ μ s) * qFn P R π' γ s a +
            occMeasure P π γ μ s * (qFn P R π' γ s a - qFn P R π γ s a)|
        ≤ |(occMeasure P π' γ μ s - occMeasure P π γ μ s) * qFn P R π' γ s a| +
            |occMeasure P π γ μ s * (qFn P R π' γ s a - qFn P R π γ s a)| := abs_add_le _ _
      _ = |occMeasure P π' γ μ s - occMeasure P π γ μ s| * |qFn P R π' γ s a| +
            occMeasure P π γ μ s * |qFn P R π' γ s a - qFn P R π γ s a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (occMeasure_nonneg hP hπ hμ hγ0 hγ1 s)]
      _ ≤ c s := add_le_add
          (mul_le_mul_of_nonneg_left (abs_qFn_le hP hπ' hγ0 hγ1 hR s a) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hQ_diff s a) (occMeasure_nonneg hP hπ hμ hγ0 hγ1 s))
  have hc_sum : ∑ s, c s ≤
      2 * γ * B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 3 * saNorm (π' - π) := by
    simp only [c, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_occMeasure hP hπ hμ hγ0 hγ1]
    have hocc := sum_abs_occMeasure_sub_le hP hπ hπ' hμ hγ0 hγ1
    have h1 : (∑ s, |occMeasure P π' γ μ s - occMeasure P π γ μ s|) * (B_R / (1 - γ)) ≤
        (γ * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π)) * (B_R / (1 - γ)) :=
      mul_le_mul_of_nonneg_right hocc (by positivity)
    have h2 : (γ * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π)) * (B_R / (1 - γ)) +
        (1 - γ)⁻¹ * (γ * B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π)) =
        2 * γ * B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 3 * saNorm (π' - π) := by
      field_simp [h1m.ne']; ring
    linarith
  have hsq : saNormSq (policyGrad P R π' γ μ - policyGrad P R π γ μ) ≤
      ((2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3) * saNorm (π' - π)) ^ 2 := by
    calc saNormSq (policyGrad P R π' γ μ - policyGrad P R π γ μ)
        ≤ ∑ s, ∑ _a : A, c s ^ 2 := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt s a) 2
      _ = (Fintype.card A : ℝ) * ∑ s, c s ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (Fintype.card A : ℝ) * (∑ s, c s) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun s _ ↦ hc_nn s)
            (Nat.cast_nonneg _)
      _ ≤ (Fintype.card A : ℝ) *
            (2 * γ * B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 3 * saNorm (π' - π)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun s _ ↦ hc_nn s) hc_sum 2)
            (Nat.cast_nonneg _)
      _ = ((2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3) * saNorm (π' - π)) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            mul_pow, div_pow, mul_pow, mul_pow, mul_pow]
          ring
  have hrhs_nn : 0 ≤ (2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3) * saNorm (π' - π) := by
    positivity
  nlinarith [saNorm_nonneg (policyGrad P R π' γ μ - policyGrad P R π γ μ),
    saNorm_sq (policyGrad P R π' γ μ - policyGrad P R π γ μ)]

/-- **Uniform `L`-smoothness upper quadratic bound** for `π ↦ returnVal P R π γ μ`:
for `L = 2 γ B_R |A| / (1 - γ)³`,
`J^{π'}_P ≤ J^π_P + ⟨∇ J^π_P, π' - π⟩ + (L / 2) ‖π' - π‖₂²`. -/
theorem returnVal_smooth_upper [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π π' : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hπ' : IsPolicy π') (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) :
    returnVal P R π' γ μ ≤ returnVal P R π γ μ + saInner (policyGrad P R π γ μ) (π' - π) +
      (2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3) / 2 * saNormSq (π' - π) := by
  let L : ℝ := 2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3
  let Δ : S → A → ℝ := π' - π
  let path : ℝ → S → A → ℝ := fun t ↦ π + t • Δ
  let g : ℝ → ℝ := fun t ↦
    returnVal P R (path t) γ μ - t * saInner (policyGrad P R π γ μ) Δ -
      (L / 2) * t ^ 2 * saNormSq Δ
  have hpath_pol : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPolicy (path t) := fun t ht ↦ by
    have hEq : path t = (1 - t) • π + t • π' := by
      ext s a; simp only [path, Δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hEq]
    exact mem_policySet.mp (convex_policySet (mem_policySet.mpr hπ) (mem_policySet.mpr hπ')
      (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have hpath_deriv : ∀ t : ℝ, HasDerivAt path Δ t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • Δ) ((1 : ℝ) • Δ) t :=
      (hasDerivAt_id t).smul_const Δ
    simpa [path] using h1.const_add π
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (saInner (policyGrad P R (path t) γ μ - policyGrad P R π γ μ) Δ -
        L * t * saNormSq Δ) t := fun t ht ↦ by
    have hJ : HasDerivAt (fun s ↦ returnVal P R (path s) γ μ)
        (saInner (policyGrad P R (path t) γ μ) Δ) t := by
      have hf := hasFDerivAt_returnVal_policy R μ hP (hpath_pol t ht) hγ0 hγ1
      have hcomp := hf.comp_hasDerivAt t (hpath_deriv t)
      convert hcomp using 1 <;> rfl
    have hlin : HasDerivAt (fun s : ℝ ↦ s * saInner (policyGrad P R π γ μ) Δ)
        (1 * saInner (policyGrad P R π γ μ) Δ) t := (hasDerivAt_id t).mul_const _
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * saNormSq Δ)
        (((L / 2) * (2 * t ^ (2 - 1))) * saNormSq Δ) t := by
      simpa using (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (saNormSq Δ))
    have hcomb := (hJ.sub hlin).sub hquad
    convert hcomb using 1
    rw [saInner_sub_left]; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun t ↦ saInner (policyGrad P R (path t) γ μ - policyGrad P R π γ μ) Δ -
        L * t * saNormSq Δ) hg_cont ?_ ?_
    · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hlip := policyGrad_saNorm_sub_le hP hπ (hpath_pol t ht') hμ hγ0 hγ1 hR hBR
      have hdiff : path t - π = t • Δ := by simp [path]
      rw [hdiff, saNorm_smul, abs_of_nonneg ht'.1] at hlip
      have hcs := abs_saInner_le_saNorm_mul
        (policyGrad P R (path t) γ μ - policyGrad P R π γ μ) Δ
      have hle : saInner (policyGrad P R (path t) γ μ - policyGrad P R π γ μ) Δ ≤
          L * t * saNormSq Δ := by
        calc saInner (policyGrad P R (path t) γ μ - policyGrad P R π γ μ) Δ
            ≤ |saInner (policyGrad P R (path t) γ μ - policyGrad P R π γ μ) Δ| := le_abs_self _
          _ ≤ saNorm (policyGrad P R (path t) γ μ - policyGrad P R π γ μ) * saNorm Δ := hcs
          _ ≤ (L * (t * saNorm Δ)) * saNorm Δ :=
              mul_le_mul_of_nonneg_right hlip (saNorm_nonneg Δ)
          _ = L * t * (saNorm Δ ^ 2) := by ring
          _ = L * t * saNormSq Δ := by rw [saNorm_sq]
      linarith
  have h10 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1)
  have hp0 : path 0 = π := by simp [path]
  have hp1 : path 1 = π' := by simp [path, Δ]
  simp only [g, hp0, hp1, zero_mul, sub_zero, one_mul, one_pow] at h10
  linarith

/-- **Uniform `L`-smoothness lower quadratic bound** for `π ↦ returnVal P R π γ μ`:
`J^{π'}_P ≥ J^π_P + ⟨∇ J^π_P, π' - π⟩ - (L / 2) ‖π' - π‖₂²`. -/
theorem returnVal_smooth_lower [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π π' : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hπ' : IsPolicy π') (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) :
    returnVal P R π γ μ + saInner (policyGrad P R π γ μ) (π' - π) -
      (2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3) / 2 * saNormSq (π' - π) ≤
      returnVal P R π' γ μ := by
  have hneg := returnVal_smooth_upper (R := -R) hP hπ hπ' hμ hγ0 hγ1
    (fun s a ↦ by simpa using hR s a) hBR
  have hval_neg : ∀ π₁, returnVal P (-R) π₁ γ μ = -returnVal P R π₁ γ μ := fun π₁ ↦ by
    have hv : valueFn P (-R) π₁ γ = -valueFn P R π₁ γ := by
      rw [valueFn_eq_mulVec, valueFn_eq_mulVec]
      have havg : policyAvg π₁ (-R) = -policyAvg π₁ R := by
        ext s; simp [policyAvg_apply, Finset.sum_neg_distrib]
      rw [havg, Matrix.mulVec_neg]
    rw [returnVal_eq_dot, returnVal_eq_dot, hv, dotProduct_neg]
  have hgrad_neg : policyGrad P (-R) π γ μ = -policyGrad P R π γ μ := by
    ext s a
    have hv : valueFn P (-R) π γ = -valueFn P R π γ := by
      rw [valueFn_eq_mulVec, valueFn_eq_mulVec]
      have havg : policyAvg π (-R) = -policyAvg π R := by
        ext t; simp [policyAvg_apply, Finset.sum_neg_distrib]
      rw [havg, Matrix.mulVec_neg]
    have hq : qFn P (-R) π γ s a = -qFn P R π γ s a := by
      rw [qFn_eq, qFn_eq, hv, dotProduct_neg]
      simp only [Pi.neg_apply]; ring
    simp [policyGrad_apply, hq]
  rw [hval_neg π', hval_neg π, hgrad_neg] at hneg
  have hin_neg : saInner (-policyGrad P R π γ μ) (π' - π) =
      -saInner (policyGrad P R π γ μ) (π' - π) := by
    simp [saInner_eq, Finset.sum_neg_distrib]
  rw [hin_neg] at hneg
  linarith

/-- **Weak concavity / inexact subgradient upper bound** for `π ↦ robustReturn U R π γ μ`:
for ANY nonempty valid uncertainty set `U` and ANY `P ∈ U` with suboptimality
`returnVal P R π γ μ - robustReturn U R π γ μ ≤ ε`,
`J^{π'}_U ≤ J^π_U + ε + ⟨∇ J^π_P, π' - π⟩ + (L / 2) ‖π' - π‖₂²` for all `π' ∈ policySet`. -/
theorem robustReturn_weakly_concave_upper [Fintype S] [DecidableEq S] [Fintype A]
    {U : Set (S → A → S → ℝ)} {P : S → A → S → ℝ} {R : S → A → ℝ} {π π' : S → A → ℝ}
    {γ B_R ε : ℝ} {μ : S → ℝ}
    (hValid : ValidUncertaintySet U) (hPU : P ∈ U)
    (hπ : IsPolicy π) (hπ' : IsPolicy π') (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R)
    (hε : returnVal P R π γ μ - robustReturn U R π γ μ ≤ ε) :
    robustReturn U R π' γ μ ≤
      robustReturn U R π γ μ + ε + saInner (policyGrad P R π γ μ) (π' - π) +
        (2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3) / 2 * saNormSq (π' - π) := by
  have hP : IsTransitionKernel P := (validUncertaintySet_iff.mp hValid) P hPU
  have hbdd : BddBelow ((fun P' ↦ returnVal P' R π' γ μ) '' U) := by
    refine ⟨-(B_R / (1 - γ)), ?_⟩
    rintro _ ⟨P', hP'U, rfl⟩
    have hP' := (validUncertaintySet_iff.mp hValid) P' hP'U
    have habs : |returnVal P' R π' γ μ| ≤ B_R / (1 - γ) := by
      rw [returnVal_eq_dot]
      calc |μ ⬝ᵥ valueFn P' R π' γ|
          ≤ ∑ s, μ s * |valueFn P' R π' γ s| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg ((isProbDist_iff.mp hμ).1 s)]
        _ ≤ ∑ s, μ s * (B_R / (1 - γ)) := Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (abs_valueFn_le hP' hπ' hγ0 hγ1 hR s)
              ((isProbDist_iff.mp hμ).1 s)
        _ = B_R / (1 - γ) := by rw [← Finset.sum_mul, (isProbDist_iff.mp hμ).2, one_mul]
    linarith [(abs_le.mp habs).1]
  have hle : robustReturn U R π' γ μ ≤ returnVal P R π' γ μ := by
    rw [robustReturn_eq_sInf]
    exact csInf_le hbdd ⟨P, hPU, rfl⟩
  have hsm := returnVal_smooth_upper hP hπ hπ' hμ hγ0 hγ1 hR hBR
  linarith

end

end Papers.arxiv_2502_09432

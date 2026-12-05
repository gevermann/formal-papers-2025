module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.SausageModel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First-Order UV Conformal Perturbation Theory

This module formalizes the general first-order ultraviolet conformal perturbation theory around flat
Euclidean space for the generalized Ricci flow equation
$-\\dot{G}_{\\mu\\nu} = R_{\\mu\\nu} + 2\\nabla_\\mu\\nabla_\\nu\\Phi$ from Section 2.3 and
Sections 3.1–3.2 of Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed
$\\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Linearized Ricci-dilaton operator**: `linearizedUVRicciDilaton` and
   `deriv_at_zero_ricci_plus_two_hessian`.
2. **Multi-exponential light-like graviton perturbations**: `expGravitonPerturb`,
   `linearizedUVRicciDilaton_sum_exp`, and `expGravitonPerturb_uv_solution_iff`.
3. **Sausage Toda, $\\mathrm{O}(4)$, and $\\mathrm{O}(6)$ UV solutions**: `sausagePerturbH`,
   `sausageUV_uv_solution_iff`, `sausageTodaMetric_uv_asymptotics`, `o4YBPerturbH`,
   `o4YB_uv_solution_iff`, `o4DualPerturbH`, `o4Dual_uv_solution_iff`,
   `o4Dual_uv_paper_sign_fails`, `o6YBPerturbH`, `o6YB_uv_solution_iff`, `o6DualPerturbH`, and
   `o6Dual_uv_solution_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Asymptotics Filter Matrix Set
open scoped ContDiff Matrix Topology

private theorem hasDerivAt_ofReal (f : ℝ → ℝ) {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r : ℝ ↦ (f r : ℂ)) (f' : ℂ) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).congr fun _ ↦ by
    simp [Complex.real_smul]

/-! ### 5. First-Order UV Conformal Perturbation Theory and $\mathrm{O}(4)$/$\mathrm{O}(6)$ -/

private theorem tendsto_cSum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℂ} {g : ι → ℂ} {a : ℝ}
    (hf : ∀ i ∈ I, Tendsto (f i) (𝓝 a) (𝓝 (g i))) :
    Tendsto (fun ε ↦ ∑ i ∈ I, f i ε) (𝓝 a) (𝓝 (∑ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i J)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private theorem tendsto_cProd {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℂ} {g : ι → ℂ} {a : ℝ}
    (hf : ∀ i ∈ I, Tendsto (f i) (𝓝 a) (𝓝 (g i))) :
    Tendsto (fun ε ↦ ∏ i ∈ I, f i ε) (𝓝 a) (𝓝 (∏ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i J)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private theorem hasDerivAt_cProd {ι : Type*} [DecidableEq ι] (I : Finset ι) {f : ι → ℝ → ℂ}
    {f' : ι → ℂ} {s : ℝ} (hf : ∀ i ∈ I, HasDerivAt (f i) (f' i) s) :
    HasDerivAt (fun r : ℝ ↦ ∏ i ∈ I, f i r) (∑ i ∈ I, f' i * ∏ j ∈ I.erase i, f j s) s := by
  induction I using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | insert a J ha ih =>
    simp_rw [Finset.prod_insert ha]
    refine ((hf a (Finset.mem_insert_self a J)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hi),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private theorem hasDerivAt_det_tendsto {n : ℕ} (M : ℝ → ℝ → Matrix (Fin n) (Fin n) ℂ)
    (M₀ M' : Matrix (Fin n) (Fin n) ℂ) (s₀ : ℝ)
    (hcont : ∀ i j, Tendsto (fun ε : ℝ ↦ M ε s₀ i j) (𝓝 0) (𝓝 (M₀ i j)))
    (hderiv : ∀ ε i j, HasDerivAt (fun r : ℝ ↦ M ε r i j) ((ε : ℂ) * M' i j) s₀) :
    Tendsto (fun ε : ℝ ↦ (M ε s₀).det) (𝓝 0) (𝓝 M₀.det) ∧
      (∀ ε, DifferentiableAt ℝ (fun r : ℝ ↦ (M ε r).det) s₀) ∧
      Tendsto (fun ε : ℝ ↦ deriv (fun r : ℝ ↦ (M ε r).det) s₀) (𝓝 0) (𝓝 0) := by
  have hdet_eq : ∀ N : Matrix (Fin n) (Fin n) ℂ,
      N.det = ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤ) : ℂ) * ∏ i, N (p i) i :=
    fun N ↦ Matrix.det_apply' N
  have h1 : Tendsto (fun ε : ℝ ↦ (M ε s₀).det) (𝓝 0) (𝓝 M₀.det) := by
    simp_rw [hdet_eq]; exact tendsto_cSum _ fun p _ ↦
      tendsto_const_nhds.mul (tendsto_cProd _ fun i _ ↦ hcont (p i) i)
  have hd : ∀ ε : ℝ, HasDerivAt (fun r : ℝ ↦ (M ε r).det)
      ((ε : ℂ) * ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤ) : ℂ) *
        ∑ i : Fin n, M' (p i) i * ∏ j ∈ Finset.univ.erase i, M ε s₀ (p j) j) s₀ := fun ε ↦ by
    simp_rw [hdet_eq]
    refine (HasDerivAt.fun_sum fun p _ ↦ (hasDerivAt_cProd Finset.univ fun i _ ↦
      hderiv ε (p i) i).const_mul ((Equiv.Perm.sign p : ℤ) : ℂ)).congr_deriv ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨h1, fun ε ↦ (hd ε).differentiableAt, ?_⟩; simp_rw [fun ε ↦ (hd ε).deriv]
  simpa using (Complex.continuous_ofReal.tendsto 0).mul
    (tendsto_cSum Finset.univ fun p _ ↦ tendsto_const_nhds.mul (tendsto_cSum Finset.univ fun i _ ↦
      tendsto_const_nhds.mul (tendsto_cProd (Finset.univ.erase i) fun j _ ↦ hcont (p j) j)))

private theorem coordDeriv_finset_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    (f : ι → (Fin n → ℝ) → ℂ) (k : Fin n) (x : Fin n → ℝ)
    (hf : ∀ r ∈ I, DifferentiableAt ℝ (fun s ↦ f r (Function.update x k s)) (x k)) :
    coordDeriv k (fun y ↦ ∑ r ∈ I, f r y) x = ∑ r ∈ I, coordDeriv k (f r) x := by
  simp_rw [coordDeriv_apply]; exact (HasDerivAt.fun_sum fun r hr ↦ (hf r hr).hasDerivAt).deriv

private theorem coordDeriv_linear_comb {n : ℕ} (ρ : Fin n → ℂ) (y : Fin n → ℝ) (k : Fin n) :
    coordDeriv k (fun z : Fin n → ℝ ↦ ∑ j, ρ j * (z j : ℂ)) y = ρ k := by
  rw [coordDeriv_apply, show (fun s : ℝ ↦ ∑ j, ρ j * (Function.update y k s j : ℂ)) =
    fun s : ℝ ↦ ρ k * (s : ℂ) + ∑ j ∈ Finset.univ.erase k, ρ j * (y j : ℂ) from funext fun s ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
  exact (((hasDerivAt_ofReal id (hasDerivAt_id (y k))).const_mul (ρ k)).add_const _).deriv.trans
    (mul_one _)

/-- Linearized operator of $R_{\mu\nu}(G) + 2\nabla_\mu\nabla_\nu\Phi$ around flat space. -/
def linearizedUVRicciDilaton {n : ℕ} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (ρ : Fin n → ℂ) (x : Fin n → ℝ) (mu nu : Fin n) : ℂ :=
  (1 / 2 : ℂ) * ∑ lam, (coordDeriv lam (fun y ↦ coordDeriv mu (fun z ↦ H z lam nu) y) x +
      coordDeriv lam (fun y ↦ coordDeriv nu (fun z ↦ H z lam mu) y) x -
      coordDeriv lam (coordDeriv lam (fun z ↦ H z mu nu)) x -
      coordDeriv mu (coordDeriv nu (fun z ↦ H z lam lam)) x) -
    ∑ lam, ρ lam * (coordDeriv mu (fun z ↦ H z lam nu) x +
      coordDeriv nu (fun z ↦ H z lam mu) x - coordDeriv lam (fun z ↦ H z mu nu) x)
theorem linearizedUVRicciDilaton_def {n : ℕ} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (ρ : Fin n → ℂ) : linearizedUVRicciDilaton H ρ = fun x mu nu ↦
      (1 / 2 : ℂ) * ∑ lam, (coordDeriv lam (fun y ↦ coordDeriv mu (fun z ↦ H z lam nu) y) x +
          coordDeriv lam (fun y ↦ coordDeriv nu (fun z ↦ H z lam mu) y) x -
          coordDeriv lam (coordDeriv lam (fun z ↦ H z mu nu)) x -
          coordDeriv mu (coordDeriv nu (fun z ↦ H z lam lam)) x) -
        ∑ lam, ρ lam * (coordDeriv mu (fun z ↦ H z lam nu) x +
          coordDeriv nu (fun z ↦ H z lam mu) x - coordDeriv lam (fun z ↦ H z mu nu) x) := by rfl
@[simp] theorem linearizedUVRicciDilaton_apply {n : ℕ} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (ρ : Fin n → ℂ) (x : Fin n → ℝ) (mu nu : Fin n) : linearizedUVRicciDilaton H ρ x mu nu =
      (1 / 2 : ℂ) * ∑ lam, (coordDeriv lam (fun y ↦ coordDeriv mu (fun z ↦ H z lam nu) y) x +
          coordDeriv lam (fun y ↦ coordDeriv nu (fun z ↦ H z lam mu) y) x -
          coordDeriv lam (coordDeriv lam (fun z ↦ H z mu nu)) x -
          coordDeriv mu (coordDeriv nu (fun z ↦ H z lam lam)) x) -
        ∑ lam, ρ lam * (coordDeriv mu (fun z ↦ H z lam nu) x +
          coordDeriv nu (fun z ↦ H z lam mu) x - coordDeriv lam (fun z ↦ H z mu nu) x) := by rfl

/-- First-order linearization of $R_{\mu\nu} + 2\nabla_\mu\nabla_\nu\Phi$ around flat space. -/
theorem deriv_at_zero_ricci_plus_two_hessian {n : ℕ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ i j, ContDiff ℝ 2 (fun y ↦ H y i j))
    (hHsymm : ∀ y, (H y).IsSymm) (ρ : Fin n → ℂ) (t : ℝ) (x : Fin n → ℝ) (mu nu : Fin n) :
    deriv (fun ε : ℝ ↦ ricciTensorCoord (fun _ y ↦ 1 + ε • H y) t x mu nu +
        2 * hessianCoord (fun _ y ↦ 1 + ε • H y) (fun _ y ↦ ∑ k, ρ k * (y k : ℂ)) t x mu nu) 0 =
      linearizedUVRicciDilaton H ρ x mu nu := by
  let A : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun ε y ↦ 1 + ε • H y
  let D (y : Fin n → ℝ) (σ a b : Fin n) : ℂ := coordDeriv a (fun z ↦ H z σ b) y +
    coordDeriv b (fun z ↦ H z σ a) y - coordDeriv σ (fun z ↦ H z a b) y
  let γ (ε : ℝ) (y : Fin n → ℝ) (lam a b : Fin n) : ℂ :=
    (1 / 2 : ℂ) * ∑ σ, (A ε y)⁻¹ lam σ * D y σ a b
  have hA_cd : ∀ ε y c a b, coordDeriv c (fun z ↦ A ε z a b) y =
      (ε : ℂ) * coordDeriv c (fun z ↦ H z a b) y := fun ε y c a b ↦ by
    rw [coordDeriv_apply, coordDeriv_apply, show (fun s : ℝ ↦ A ε (Function.update y c s) a b) =
      fun s : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) a b + (ε : ℂ) * H (Function.update y c s) a b from
      funext fun s ↦ by simp [A, Complex.real_smul], deriv_const_add, deriv_const_mul_field]
  have hchr : ∀ ε y lam a b, christoffel (fun _ z ↦ A ε z) t y lam a b =
      (ε : ℂ) * γ ε y lam a b := fun ε y lam a b ↦ by
    rw [christoffel_apply]; simp only [γ, hA_cd, D, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  let Q (ε : ℝ) (lam : Fin n) : ℂ :=
    ∑ σ, (γ ε x lam lam σ * γ ε x σ nu mu - γ ε x lam nu σ * γ ε x σ lam mu)
  let F (ε : ℝ) : ℂ := (∑ lam, (coordDeriv lam (fun y ↦ γ ε y lam nu mu) x -
      coordDeriv nu (fun y ↦ γ ε y lam lam mu) x + (ε : ℂ) * Q ε lam)) -
    2 * ∑ lam, γ ε x lam mu nu * ρ lam
  have hg_eq : ∀ ε : ℝ, ricciTensorCoord (fun _ y ↦ A ε y) t x mu nu +
      2 * hessianCoord (fun _ y ↦ A ε y) (fun _ y ↦ ∑ k, ρ k * (y k : ℂ)) t x mu nu =
      (ε : ℂ) * F ε := fun ε ↦ by
    rw [ricciTensorCoord_apply, hessianCoord_apply,
      show coordDeriv nu (fun y : Fin n → ℝ ↦ ∑ k, ρ k * (y k : ℂ)) = fun _ ↦ ρ nu from
        funext fun y ↦ coordDeriv_linear_comb ρ y nu, coordDeriv_const]
    simp only [riemannTensor_apply, hchr, coordDeriv_const_mul, coordDeriv_linear_comb, F]
    have hq : ∀ lam, (∑ σ, ((ε : ℂ) * γ ε x lam lam σ * ((ε : ℂ) * γ ε x σ nu mu) -
        (ε : ℂ) * γ ε x lam nu σ * ((ε : ℂ) * γ ε x σ lam mu))) =
        (ε : ℂ) * ((ε : ℂ) * Q ε lam) := fun lam ↦ by
      simp_rw [Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hq]
    rw [show (∑ lam, ((ε : ℂ) * coordDeriv lam (fun y ↦ γ ε y lam nu mu) x -
          (ε : ℂ) * coordDeriv nu (fun y ↦ γ ε y lam lam mu) x + (ε : ℂ) * ((ε : ℂ) * Q ε lam))) =
        (ε : ℂ) * ∑ lam, (coordDeriv lam (fun y ↦ γ ε y lam nu mu) x -
          coordDeriv nu (fun y ↦ γ ε y lam lam mu) x + (ε : ℂ) * Q ε lam) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (∑ lam, (ε : ℂ) * γ ε x lam mu nu * ρ lam) = (ε : ℂ) * ∑ lam, γ ε x lam mu nu * ρ lam
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hH_diff1 : ∀ i j (y : Fin n → ℝ) k, HasDerivAt (fun r : ℝ ↦ H (Function.update y k r) i j)
      (coordDeriv k (fun z ↦ H z i j) y) (y k) := fun i j y k ↦ by
    rw [coordDeriv_apply]
    exact (((hH i j).differentiable (by norm_num) (Function.update y k (y k))).comp (y k)
      (hasDerivAt_update y k).differentiableAt).hasDerivAt
  have hCD_diff : ∀ c i j, Differentiable ℝ (coordDeriv c (fun z ↦ H z i j)) := fun c i j ↦ by
    rw [show coordDeriv c (fun z ↦ H z i j) = fun y ↦ fderiv ℝ (fun z ↦ H z i j) y (Pi.single c 1)
      from funext fun y ↦ coordDeriv_eq_fderiv ((hH i j).differentiable (by norm_num) y) c]
    exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single c 1)).differentiable).comp
      (((hH i j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
  have hD_diff : ∀ σ a b k, DifferentiableAt ℝ (fun s ↦ D (Function.update x k s) σ a b) (x k) :=
    fun σ a b k ↦ let hu := (hasDerivAt_update x k).differentiableAt
    (((hCD_diff a σ b _).comp (x k) hu).add ((hCD_diff b σ a _).comp (x k) hu)).sub
      ((hCD_diff σ a b _).comp (x k) hu)
  have hinv_props : ∀ k lam σ,
      Tendsto (fun ε : ℝ ↦ (A ε x)⁻¹ lam σ) (𝓝 0) (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ) lam σ)) ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r ↦ (A ε (Function.update x k r))⁻¹ lam σ)
          (x k)) ∧ Tendsto (fun ε : ℝ ↦ coordDeriv k (fun y ↦ (A ε y)⁻¹ lam σ) x) (𝓝 0) (𝓝 0) := by
    intro k lam σ; have hx_eq : Function.update x k (x k) = x := Function.update_eq_self k x
    have hcontA : ∀ i j, Tendsto (fun ε : ℝ ↦ A ε (Function.update x k (x k)) i j) (𝓝 0)
        (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ) i j)) := fun i j ↦ by
      simp only [hx_eq, A, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      simpa using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds)
    have hderA : ∀ ε i j, HasDerivAt (fun r : ℝ ↦ A ε (Function.update x k r) i j)
        ((ε : ℂ) * coordDeriv k (fun z ↦ H z i j) x) (x k) := fun ε i j ↦
      (((hH_diff1 i j x k).const_mul (ε : ℂ)).const_add
        ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [A]; simp [Complex.real_smul])
    have hM1 := hasDerivAt_det_tendsto (fun ε r ↦ A ε (Function.update x k r)) 1
      (fun i j ↦ coordDeriv k (fun z ↦ H z i j) x) (x k) hcontA hderA
    rw [hx_eq, Matrix.det_one] at hM1
    have hM2 := hasDerivAt_det_tendsto
      (fun ε r ↦ (A ε (Function.update x k r)).updateRow σ (Pi.single lam 1))
      ((1 : Matrix (Fin n) (Fin n) ℂ).updateRow σ (Pi.single lam 1))
      (fun i j ↦ if i = σ then 0 else coordDeriv k (fun z ↦ H z i j) x) (x k)
      (fun i j ↦ by
        by_cases hi : i = σ
        · subst hi; simp only [Matrix.updateRow_self]; exact tendsto_const_nhds
        · simp only [Matrix.updateRow_ne hi]; exact hcontA i j)
      (fun ε i j ↦ by
        by_cases hi : i = σ
        · subst hi; simp only [Matrix.updateRow_self, ↓reduceIte, mul_zero]
          exact hasDerivAt_const (x k) _
        · simp only [Matrix.updateRow_ne hi, hi, ↓reduceIte]; exact hderA ε i j)
    simp only [← Matrix.adjugate_apply, hx_eq, Matrix.adjugate_one] at hM2
    have hinv_eq : ∀ ε y, (A ε y)⁻¹ lam σ = (A ε y).adjugate lam σ / (A ε y).det := fun ε y ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, inv_mul_eq_div]
    have hdiff_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt (fun r ↦ (A ε (Function.update x k r))⁻¹ lam σ)
        ((deriv (fun r ↦ (A ε (Function.update x k r)).adjugate lam σ) (x k) * (A ε x).det -
          (A ε x).adjugate lam σ * deriv (fun r ↦ (A ε (Function.update x k r)).det) (x k)) /
          (A ε x).det ^ 2) (x k) := by
      filter_upwards [hM1.1.eventually_ne one_ne_zero] with ε hε; simp_rw [hinv_eq]
      simpa [hx_eq] using (hM2.2.1 ε).hasDerivAt.fun_div (hM1.2.1 ε).hasDerivAt (by rwa [hx_eq])
    refine ⟨by simp_rw [hinv_eq]; simpa only [Pi.div_def, div_one] using
        hM2.1.div hM1.1 one_ne_zero,
      hdiff_ev.mono fun _ hε ↦ hε.differentiableAt, ?_⟩
    have hlim := ((hM2.2.2.mul hM1.1).sub (hM2.1.mul hM1.2.2)).div (hM1.1.pow 2) (by norm_num)
    simp only [zero_mul, mul_zero, sub_self, one_pow, zero_div] at hlim
    exact hlim.congr' (hdiff_ev.mono fun ε hε ↦ by
      rw [Pi.div_apply]; dsimp only; rw [coordDeriv_apply, hε.deriv])
  have hγ_t : ∀ lam a b,
      Tendsto (fun ε : ℝ ↦ γ ε x lam a b) (𝓝 0) (𝓝 ((1 / 2 : ℂ) * D x lam a b)) := fun lam a b ↦ by
    simpa [γ, Matrix.one_apply] using tendsto_const_nhds.mul
      (tendsto_cSum Finset.univ fun σ _ ↦ ((hinv_props mu lam σ).1).mul tendsto_const_nhds)
  have hγ_cd_t : ∀ k lam a b, Tendsto (fun ε : ℝ ↦ coordDeriv k (fun y ↦ γ ε y lam a b) x) (𝓝 0)
      (𝓝 ((1 / 2 : ℂ) * coordDeriv k (fun y ↦ D y lam a b) x)) := fun k lam a b ↦ by
    have hev_eq : (fun ε : ℝ ↦ coordDeriv k (fun y ↦ γ ε y lam a b) x) =ᶠ[𝓝 0]
        fun ε : ℝ ↦ (1 / 2 : ℂ) * ∑ σ, (coordDeriv k (fun y ↦ (A ε y)⁻¹ lam σ) x * D x σ a b +
          (A ε x)⁻¹ lam σ * coordDeriv k (fun y ↦ D y σ a b) x) := by
      filter_upwards [Filter.eventually_all.mpr fun σ ↦ (hinv_props k lam σ).2.1] with ε hε
      simp only [γ]; rw [coordDeriv_const_mul, coordDeriv_finset_sum Finset.univ _ k x
        (fun σ _ ↦ (hε σ).mul (hD_diff σ a b k))]
      exact congrArg ((1 / 2 : ℂ) * ·)
        (Finset.sum_congr rfl fun σ _ ↦ coordDeriv_mul k (hε σ) (hD_diff σ a b k))
    exact Filter.Tendsto.congr' hev_eq.symm (by
      simpa [Matrix.one_apply] using tendsto_const_nhds.mul (tendsto_cSum Finset.univ fun σ _ ↦
        (((hinv_props k lam σ).2.2).mul tendsto_const_nhds).add
          (((hinv_props k lam σ).1).mul tendsto_const_nhds)))
  have hF_lim : Tendsto F (𝓝 0) (𝓝 (linearizedUVRicciDilaton H ρ x mu nu)) := by
    have hquad_t : ∀ lam, Tendsto (fun ε : ℝ ↦ (ε : ℂ) * Q ε lam) (𝓝 0) (𝓝 0) := fun lam ↦ by
      simpa [Q] using (Complex.continuous_ofReal.tendsto 0).mul (tendsto_cSum Finset.univ fun σ _ ↦
        ((hγ_t lam lam σ).mul (hγ_t σ nu mu)).sub ((hγ_t lam nu σ).mul (hγ_t σ lam mu)))
    have h12 := (tendsto_cSum Finset.univ fun lam _ ↦
      (((hγ_cd_t lam lam nu mu).sub (hγ_cd_t nu lam lam mu)).add (hquad_t lam))).sub
      ((tendsto_const_nhds (x := (2 : ℂ))).mul
        (tendsto_cSum Finset.univ fun lam _ ↦
          (hγ_t lam mu nu).mul (tendsto_const_nhds (x := ρ lam))))
    suffices heq_lim : (∑ lam, ((1 / 2 : ℂ) * coordDeriv lam (fun y ↦ D y lam nu mu) x -
          (1 / 2 : ℂ) * coordDeriv nu (fun y ↦ D y lam lam mu) x + 0) -
        2 * ∑ lam, (1 / 2 : ℂ) * D x lam mu nu * ρ lam) =
        linearizedUVRicciDilaton H ρ x mu nu by rw [← heq_lim]; exact h12
    have hD1 : ∀ lam, coordDeriv lam (fun y ↦ D y lam nu mu) x =
        coordDeriv lam (fun y ↦ coordDeriv mu (fun z ↦ H z lam nu) y) x +
          coordDeriv lam (fun y ↦ coordDeriv nu (fun z ↦ H z lam mu) y) x -
          coordDeriv lam (coordDeriv lam (fun z ↦ H z mu nu)) x := fun lam ↦ by
      have hu := (hasDerivAt_update x lam).differentiableAt
      have hd1 := (hCD_diff nu lam mu _).comp (x lam) hu
      have hd2 := (hCD_diff mu lam nu _).comp (x lam) hu
      have hd3 := (hCD_diff lam nu mu _).comp (x lam) hu
      simp only [D]; rw [coordDeriv_sub lam (hd1.add hd2) hd3, coordDeriv_add lam hd1 hd2,
        funext fun z ↦ (hHsymm z).apply mu nu]; ring
    have hD2 : ∀ lam, coordDeriv nu (fun y ↦ D y lam lam mu) x =
        coordDeriv mu (coordDeriv nu (fun z ↦ H z lam lam)) x := fun lam ↦ by
      rw [show (fun y ↦ D y lam lam mu) = coordDeriv mu (fun z ↦ H z lam lam) from
        funext fun y ↦ by simp only [D]; ring,
        coordDeriv_comm_of_contDiffAt ((hH lam lam).contDiffAt) nu mu]
    rw [linearizedUVRicciDilaton_apply]
    simp only [hD1, hD2, add_zero, D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine HasDerivAt.deriv (hasDerivAt_iff_tendsto_slope_zero.mpr
    ((hF_lim.mono_left nhdsWithin_le_nhds).congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_c : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  rw [zero_add, hg_eq ε, hg_eq 0, Complex.ofReal_zero, zero_mul, sub_zero, Complex.real_smul,
    Complex.ofReal_inv, inv_mul_cancel_left₀ hε_c]

/-- Multi-exponential graviton perturbation $H(x) = \sum_r c_r e^{(\beta_r, x)} a_r \otimes a_r$. -/
def expGravitonPerturb {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (β : ι → Fin n → ℝ) (a : ι → Fin n → ℂ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ r, (c r * (Real.exp (∑ k, β r k * x k) : ℂ)) • vecOuter (a r)
theorem expGravitonPerturb_def {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (β : ι → Fin n → ℝ) (a : ι → Fin n → ℂ) : expGravitonPerturb c β a =
      fun x ↦ ∑ r, (c r * (Real.exp (∑ k, β r k * x k) : ℂ)) • vecOuter (a r) := by rfl
@[simp] theorem expGravitonPerturb_apply {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (β : ι → Fin n → ℝ) (a : ι → Fin n → ℂ) (x : Fin n → ℝ) (mu nu : Fin n) :
    expGravitonPerturb c β a x mu nu =
      ∑ r, c r * (Real.exp (∑ k, β r k * x k) : ℂ) * (a r mu * a r nu) := by
  simp [expGravitonPerturb_def, Matrix.sum_apply, smul_eq_mul]

theorem expGravitonPerturb_isSymm {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (β : ι → Fin n → ℝ) (a : ι → Fin n → ℂ) (x : Fin n → ℝ) :
    (expGravitonPerturb c β a x).IsSymm := by
  ext mu nu; simp only [Matrix.transpose_apply, expGravitonPerturb_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem contDiff_expGravitonPerturb {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (β : ι → Fin n → ℝ) (a : ι → Fin n → ℂ) (mu nu : Fin n) :
    ContDiff ℝ 2 (fun x ↦ expGravitonPerturb c β a x mu nu) := by
  simp_rw [expGravitonPerturb_apply]; refine ContDiff.sum fun r _ ↦ ?_
  have hlin : ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ ∑ k, β r k * x k) := ContDiff.sum fun k _ ↦
    contDiff_const.mul ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hlin))).mul
    contDiff_const

private theorem hasDerivAt_exp_linear {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (∑ j, b j * Function.update y k s j) : ℂ))
      ((b k : ℂ) * (Real.exp (∑ j, b j * y j) : ℂ)) (y k) := by
  have hlin : (fun s : ℝ ↦ ∑ j, b j * Function.update y k s j) =
      fun s : ℝ ↦ b k * s + ∑ j ∈ Finset.univ.erase k, b j * y j := funext fun s ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hy : b k * y k + ∑ j ∈ Finset.univ.erase k, b j * y j = ∑ j, b j * y j := by
    have h := (congr_fun hlin (y k)).symm; rwa [Function.update_eq_self] at h
  exact (hasDerivAt_ofReal _ (((Real.hasDerivAt_exp _).comp (y k)
    (((hasDerivAt_id (y k)).const_mul (b k)).add_const _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrArg Real.exp (congr_fun hlin s)))).congr_deriv
    (by simp only [id_eq, hy]; push_cast; ring)

/-- Closed-form evaluation of `linearizedUVRicciDilaton` on light-like graviton perturbations. -/
theorem linearizedUVRicciDilaton_sum_exp {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (β : ι → Fin n → ℝ) (a : ι → Fin n → ℂ)
    (ha : ∀ r, ∑ k, a r k ^ 2 = 0) (ρ : Fin n → ℂ) (x : Fin n → ℝ) (mu nu : Fin n) :
    linearizedUVRicciDilaton (expGravitonPerturb c β a) ρ x mu nu =
      ∑ r, c r * (Real.exp (∑ k, β r k * x k) : ℂ) *
        (((∑ k, a r k * (β r k : ℂ)) / 2 - ∑ k, a r k * ρ k) *
            ((β r mu : ℂ) * a r nu + (β r nu : ℂ) * a r mu) +
          ((∑ k, ρ k * (β r k : ℂ)) - (∑ k, (β r k : ℂ) ^ 2) / 2) * (a r mu * a r nu)) := by
  have hcd1 : ∀ p i j, coordDeriv p (fun z ↦ expGravitonPerturb c β a z i j) =
      fun y ↦ ∑ r, (c r * (a r i * a r j) * (β r p : ℂ)) *
        (Real.exp (∑ k, β r k * y k) : ℂ) := fun p i j ↦ funext fun y ↦ by
    simp_rw [expGravitonPerturb_apply]
    rw [coordDeriv_finset_sum Finset.univ _ p y (fun r _ ↦
      (((hasDerivAt_exp_linear (β r) y p).const_mul (c r)).mul_const _).differentiableAt)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (fun z : Fin n → ℝ ↦ c r * (Real.exp (∑ k, β r k * z k) : ℂ) * (a r i * a r j)) =
      fun z ↦ (c r * (a r i * a r j)) * (Real.exp (∑ k, β r k * z k) : ℂ) from
        funext fun _ ↦ by ring,
      coordDeriv_const_mul, coordDeriv_apply, (hasDerivAt_exp_linear (β r) y p).deriv]; ring
  have hcd2 : ∀ q p i j, coordDeriv q (coordDeriv p (fun z ↦ expGravitonPerturb c β a z i j)) x =
      ∑ r, c r * (Real.exp (∑ k, β r k * x k) : ℂ) *
        ((β r p : ℂ) * (β r q : ℂ) * (a r i * a r j)) := fun q p i j ↦ by
    rw [hcd1 p i j, coordDeriv_finset_sum Finset.univ _ q x (fun r _ ↦
      ((hasDerivAt_exp_linear (β r) x q).const_mul _).differentiableAt)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coordDeriv_const_mul, coordDeriv_apply, (hasDerivAt_exp_linear (β r) x q).deriv]; ring
  rw [linearizedUVRicciDilaton_apply]
  have hs1 : (∑ lam,
        (coordDeriv lam (fun y ↦ coordDeriv mu (fun z ↦ expGravitonPerturb c β a z lam nu) y) x +
          coordDeriv lam (fun y ↦ coordDeriv nu (fun z ↦ expGravitonPerturb c β a z lam mu) y) x -
          coordDeriv lam (coordDeriv lam (fun z ↦ expGravitonPerturb c β a z mu nu)) x -
          coordDeriv mu (coordDeriv nu (fun z ↦ expGravitonPerturb c β a z lam lam)) x)) =
      ∑ r, c r * (Real.exp (∑ k, β r k * x k) : ℂ) *
        ((∑ lam, a r lam * (β r lam : ℂ)) * ((β r mu : ℂ) * a r nu + (β r nu : ℂ) * a r mu) -
          (∑ lam, (β r lam : ℂ) ^ 2) * (a r mu * a r nu)) := by
    rw [Finset.sum_congr rfl fun lam _ ↦ by
      rw [hcd2 lam mu lam nu, hcd2 lam nu lam mu, hcd2 lam lam mu nu, hcd2 mu nu lam lam]]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h0 : ∑ lam, c r * (Real.exp (∑ k, β r k * x k) : ℂ) *
        ((β r nu : ℂ) * (β r mu : ℂ) * (a r lam * a r lam)) = 0 := by
      rw [show (∑ lam, c r * (Real.exp (∑ k, β r k * x k) : ℂ) *
          ((β r nu : ℂ) * (β r mu : ℂ) * (a r lam * a r lam))) =
        (c r * (Real.exp (∑ k, β r k * x k) : ℂ) * (β r nu : ℂ) * (β r mu : ℂ)) *
          ∑ lam, a r lam ^ 2 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        ha r, mul_zero]
    rw [Finset.sum_sub_distrib, h0, sub_zero, mul_sub, Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs1]; simp only [hcd1]
  have hs2 : (∑ lam, ρ lam *
        ((∑ r, (c r * (a r lam * a r nu) * (β r mu : ℂ)) * (Real.exp (∑ k, β r k * x k) : ℂ)) +
          (∑ r, (c r * (a r lam * a r mu) * (β r nu : ℂ)) * (Real.exp (∑ k, β r k * x k) : ℂ)) -
          ∑ r, (c r * (a r mu * a r nu) * (β r lam : ℂ)) * (Real.exp (∑ k, β r k * x k) : ℂ))) =
      ∑ r, c r * (Real.exp (∑ k, β r k * x k) : ℂ) *
        ((∑ lam, a r lam * ρ lam) * ((β r mu : ℂ) * a r nu + (β r nu : ℂ) * a r mu) -
          (∑ lam, ρ lam * (β r lam : ℂ)) * (a r mu * a r nu)) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_sub, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private theorem exp_linear_eq_zero_of_injective {n : ℕ} {ι : Type*} (β : ι → Fin n → ℝ) :
    ∀ (m : ℕ) (s : Finset ι) (d : ι → ℂ), s.card = m →
      (∀ r₁ ∈ s, ∀ r₂ ∈ s, β r₁ = β r₂ → r₁ = r₂) →
      (∀ x : Fin n → ℝ, ∑ r ∈ s, d r * (Real.exp (∑ k, β r k * x k) : ℂ) = 0) →
      ∀ r ∈ s, d r = 0 := by
  classical
  intro m; induction m with
  | zero => intro s _ hs _ _ r hr; rw [Finset.card_eq_zero.mp hs] at hr; simp at hr
  | succ m ih =>
    intro s d hs hinj hsum r₁ hr₁
    rcases (s.erase r₁).eq_empty_or_nonempty with hempty | ⟨r₂, hr₂⟩
    · have hs_eq : s = {r₁} :=
        ((Finset.erase_eq_empty_iff s r₁).mp hempty).resolve_left (Finset.ne_empty_of_mem hr₁)
      simpa [hs_eq] using hsum 0
    · obtain ⟨hr₂_ne, hr₂_mem⟩ := Finset.mem_erase.mp hr₂
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (show β r₁ ≠ β r₂ from
        fun h ↦ hr₂_ne (hinj r₂ hr₂_mem r₁ hr₁ h.symm))
      have hk₀_c : (β r₁ k₀ : ℂ) - (β r₂ k₀ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk₀)
      have hsum' : ∀ x : Fin n → ℝ, ∑ r ∈ s.erase r₂,
          (d r * ((β r k₀ : ℂ) - (β r₂ k₀ : ℂ))) * (Real.exp (∑ k, β r k * x k) : ℂ) = 0 :=
        fun x ↦ by
          have hd_zero : coordDeriv k₀
              (fun y : Fin n → ℝ ↦ ∑ r ∈ s, d r * (Real.exp (∑ k, β r k * y k) : ℂ)) x = 0 := by
            rw [funext hsum, coordDeriv_const]
          rw [coordDeriv_finset_sum s _ k₀ x (fun r _ ↦
            ((hasDerivAt_exp_linear (β r) x k₀).const_mul (d r)).differentiableAt)] at hd_zero
          have hd_sum : ∑ r ∈ s, d r * ((β r k₀ : ℂ) * (Real.exp (∑ k, β r k * x k) : ℂ)) = 0 := by
            rw [← hd_zero]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [coordDeriv_const_mul, coordDeriv_apply, (hasDerivAt_exp_linear (β r) x k₀).deriv]
          have hmul := congrArg ((β r₂ k₀ : ℂ) * ·) (hsum x)
          simp only [mul_zero, Finset.mul_sum] at hmul
          have hcomb : ∑ r ∈ s, (d r * ((β r k₀ : ℂ) - (β r₂ k₀ : ℂ))) *
              (Real.exp (∑ k, β r k * x k) : ℂ) = 0 := by
            rw [← sub_eq_zero.mpr (hd_sum.trans hmul.symm), ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [← Finset.add_sum_erase _ _ hr₂_mem] at hcomb; simpa using hcomb
      have hcard : (s.erase r₂).card = m := by have := Finset.card_erase_of_mem hr₂_mem; omega
      exact (mul_eq_zero.mp (ih (s.erase r₂) _ hcard (fun a ha b hb hab ↦
        hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab) hsum' r₁
        (Finset.mem_erase.mpr ⟨hr₂_ne.symm, hr₁⟩))).resolve_right hk₀_c

/-- Characterization of first-order UV Ricci-dilaton solutions for multi-exponential light-like
perturbations with pairwise distinct nonzero real wavevectors and light-like polarizations. -/
theorem expGravitonPerturb_uv_solution_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {c : ι → ℂ} {β : ι → Fin n → ℝ} {a : ι → Fin n → ℂ}
    (hc : ∀ r, c r ≠ 0) (hβ_inj : Function.Injective β) (hβ_ne : ∀ r, β r ≠ 0)
    (ha_ne : ∀ r, a r ≠ 0) (ha_null : ∀ r, ∑ k, a r k ^ 2 = 0)
    (α : ℂ) (ρ : Fin n → ℂ) :
    (∀ x mu nu, linearizedUVRicciDilaton (expGravitonPerturb c β a) ρ x mu nu =
        -α * expGravitonPerturb c β a x mu nu) ↔
      ∀ r, (∑ k, a r k * ρ k = (∑ k, a r k * (β r k : ℂ)) / 2) ∧
        (α + ∑ k, ρ k * (β r k : ℂ) = (∑ k, (β r k : ℂ) ^ 2) / 2) := by
  classical
  refine ⟨fun hsol r ↦ ?_, fun hcond x mu nu ↦ ?_⟩
  · let ξ : ℂ := (∑ k, a r k * (β r k : ℂ)) / 2 - ∑ k, a r k * ρ k
    let η : ℂ := (∑ k, ρ k * (β r k : ℂ)) - (∑ k, (β r k : ℂ) ^ 2) / 2 + α
    have hmn : ∀ mu nu : Fin n,
        ξ * ((β r mu : ℂ) * a r nu + (β r nu : ℂ) * a r mu) + η * (a r mu * a r nu) = 0 :=
      fun mu nu ↦ (mul_eq_zero.mp (exp_linear_eq_zero_of_injective β (Fintype.card ι) Finset.univ
        (fun s ↦ c s * (((∑ k, a s k * (β s k : ℂ)) / 2 - ∑ k, a s k * ρ k) *
            ((β s mu : ℂ) * a s nu + (β s nu : ℂ) * a s mu) +
          ((∑ k, ρ k * (β s k : ℂ)) - (∑ k, (β s k : ℂ) ^ 2) / 2 + α) * (a s mu * a s nu)))
        rfl (fun _ _ _ _ hab ↦ hβ_inj hab) (fun x ↦ by
          have hx := sub_eq_zero.mpr (hsol x mu nu)
          rw [linearizedUVRicciDilaton_sum_exp c β a ha_null, expGravitonPerturb_apply,
            neg_mul, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib] at hx
          exact (Finset.sum_congr rfl fun s _ ↦ by ring).trans hx)
        r (Finset.mem_univ r))).resolve_left (hc r)
    obtain ⟨nu₀, hnu₀⟩ := Function.ne_iff.mp (ha_ne r)
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (hβ_ne r)
    simp only [Pi.zero_apply] at hnu₀ hk₀
    have hβ_sq_ne : (∑ k, (β r k : ℂ) ^ 2) ≠ 0 := by
      rw [show (∑ k, (β r k : ℂ) ^ 2) = ((∑ k, β r k ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast (lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (β r k)) (Finset.mem_univ k₀))).ne'
    have hξ : ξ = 0 := by
      by_contra hξ_ne
      let lam : ℂ := -(ξ * (β r nu₀ : ℂ) + η * a r nu₀) / (ξ * a r nu₀)
      have hprop : ∀ mu, (β r mu : ℂ) = lam * a r mu := fun mu ↦ by
        have hlin : (ξ * a r nu₀) * (β r mu : ℂ) =
            -(ξ * (β r nu₀ : ℂ) + η * a r nu₀) * a r mu := by linear_combination hmn mu nu₀
        dsimp only [lam]; field_simp [hξ_ne, hnu₀]; linear_combination hlin
      exact hβ_sq_ne <| calc ∑ mu, (β r mu : ℂ) ^ 2
          = ∑ mu, lam ^ 2 * a r mu ^ 2 := Finset.sum_congr rfl fun mu _ ↦ by rw [hprop mu]; ring
        _ = lam ^ 2 * ∑ mu, a r mu ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [ha_null r, mul_zero]
    have hη : η = 0 := by
      have hnn := hmn nu₀ nu₀; rw [hξ, zero_mul, zero_add] at hnn
      exact (mul_eq_zero.mp hnn).resolve_right (mul_ne_zero hnu₀ hnu₀)
    exact ⟨by linear_combination -hξ, by linear_combination hη⟩
  · rw [linearizedUVRicciDilaton_sum_exp c β a ha_null, expGravitonPerturb_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨h1, h2⟩ := hcond r
    rw [show (∑ k, a r k * (β r k : ℂ)) / 2 - ∑ k, a r k * ρ k = 0 by linear_combination -h1,
      show (∑ k, ρ k * (β r k : ℂ)) - (∑ k, (β r k : ℂ) ^ 2) / 2 = -α
        by linear_combination h2]; ring

private lemma fin_matrix_non_deg {n m : ℕ}
    {c : Fin m → ℂ} {β : Fin m → Fin n → ℝ} {a : Fin m → Fin n → ℂ}
    (hc : ∀ r, c r ≠ 0) (hβ_inj : ∀ i j, i ≠ j → ∃ k, β i k ≠ β j k)
    (hβ_ne : ∀ r, ∃ k, β r k ≠ 0) (ha_ne : ∀ r, ∃ k, a r k ≠ 0)
    (ha_null : ∀ r, ∑ k, a r k ^ 2 = 0) (α : ℂ) (ρ : Fin n → ℂ) :
    (∀ x mu nu, linearizedUVRicciDilaton (expGravitonPerturb c β a) ρ x mu nu =
        -α * expGravitonPerturb c β a x mu nu) ↔
      ∀ r, (∑ k, a r k * ρ k = (∑ k, a r k * (β r k : ℂ)) / 2) ∧
        (α + ∑ k, ρ k * (β r k : ℂ) = (∑ k, (β r k : ℂ) ^ 2) / 2) :=
  expGravitonPerturb_uv_solution_iff hc
    (fun i j h ↦ by_contra fun hne ↦ let ⟨k, hk⟩ := hβ_inj i j hne; hk (congr_fun h k))
    (fun r h ↦ let ⟨k, hk⟩ := hβ_ne r; hk (congr_fun h k))
    (fun r h ↦ let ⟨k, hk⟩ := ha_ne r; hk (congr_fun h k)) ha_null α ρ

private lemma fin_4_distinct {n : ℕ} [NeZero n] {β : Fin 4 → Fin n → ℝ} (k02 k13 k23 : Fin n)
    (h01 : β 0 0 ≠ β 1 0) (h02 : β 0 k02 ≠ β 2 k02) (h03 : β 0 0 ≠ β 3 0)
    (h12 : β 1 0 ≠ β 2 0) (h13 : β 1 k13 ≠ β 3 k13) (h23 : β 2 k23 ≠ β 3 k23) :
    ∀ i j : Fin 4, i ≠ j → ∃ k, β i k ≠ β j k := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp only [] at hij ⊢ <;> first
    | exact False.elim (hij rfl) | exact ⟨0, h01⟩ | exact ⟨0, h01.symm⟩ | exact ⟨k02, h02⟩
    | exact ⟨k02, h02.symm⟩ | exact ⟨0, h03⟩ | exact ⟨0, h03.symm⟩ | exact ⟨0, h12⟩
    | exact ⟨0, h12.symm⟩ | exact ⟨k13, h13⟩ | exact ⟨k13, h13.symm⟩ | exact ⟨k23, h23⟩
    | exact ⟨k23, h23.symm⟩

/-! ### 2. Sausage Toda, $\mathrm{O}(4)$, and $\mathrm{O}(6)$ First-Order UV Solutions -/

/-- First-order Toda graviton perturbation $H = \frac{1}{2}(e^{2y} A^{(1)} + e^{-2y} A^{(2)})$
of the T-dual sausage model. -/
def sausagePerturbH : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
  expGravitonPerturb ![1 / 2, 1 / 2] ![![2, 0], ![-2, 0]] ![![1, Complex.I], ![1, -Complex.I]]
theorem sausagePerturbH_def : sausagePerturbH = expGravitonPerturb ![1 / 2, 1 / 2]
    ![![2, 0], ![-2, 0]] ![![1, Complex.I], ![1, -Complex.I]] := by rfl
@[simp] theorem sausagePerturbH_apply (x : Fin 2 → ℝ) (mu nu : Fin 2) :
    sausagePerturbH x mu nu = expGravitonPerturb (![1 / 2, 1 / 2] : Fin 2 → ℂ)
      ![![2, 0], ![-2, 0]] ![![1, Complex.I], ![1, -Complex.I]] x mu nu := by rfl

/-- Unique first-order UV Ricci-dilaton solution for the T-dual sausage Toda perturbation. -/
theorem sausageUV_uv_solution_iff (α : ℂ) (ρ : Fin 2 → ℂ) :
    (∀ x mu nu, linearizedUVRicciDilaton sausagePerturbH ρ x mu nu =
        -α * sausagePerturbH x mu nu) ↔
      α = 2 ∧ ρ = ![0, -Complex.I] := by
  rw [sausagePerturbH_def, fin_matrix_non_deg (fun r ↦ by fin_cases r <;> norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact ⟨0, by norm_num⟩)
    (fun r ↦ ⟨0, by fin_cases r <;> norm_num⟩) (fun r ↦ ⟨0, by fin_cases r <;> norm_num⟩)
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_two])]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ r ↦ ?_⟩
  · have h0' := h 0; have h1' := h 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_ofNat,
      Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, add_zero] at h0' h1'
    have h0 : ρ 0 + Complex.I * ρ 1 = 1 ∧ α + 2 * ρ 0 = 2 :=
      ⟨by linear_combination h0'.1, by linear_combination h0'.2⟩
    have h1 : ρ 0 + -(Complex.I * ρ 1) = -1 ∧ α + -(2 * ρ 0) = 2 :=
      ⟨by linear_combination h1'.1, by linear_combination h1'.2⟩
    have hα : α = 2 := by linear_combination (1 / 2 : ℂ) * h0.2 + (1 / 2 : ℂ) * h1.2
    have hρ0 : ρ 0 = 0 := by linear_combination (1 / 4 : ℂ) * h0.2 - (1 / 4 : ℂ) * h1.2
    have hρ1 : ρ 1 = -Complex.I := by
      linear_combination -Complex.I * h0.1 + Complex.I * hρ0 + ρ 1 * Complex.I_sq
    exact ⟨hα, funext fun i ↦ by fin_cases i <;> simp [hρ0, hρ1]⟩
  · subst h1 h2
    fin_cases r <;> simp [Fin.sum_univ_two] <;> ring_nf

open scoped Matrix.Norms.Elementwise in
/-- Ultraviolet asymptotic expansion of `sausageTodaMetric (kappaRG 1 1 t) X` as $t \to -\infty$:
$G_{\mathrm{Toda}}(\kappa(t), X) = I + \epsilon(t) H(X) + O(\epsilon(t)^2)$ where
$\epsilon(t) = 2 e^{2t}$. -/
theorem sausageTodaMetric_uv_asymptotics (X : Fin 2 → ℝ) :
    (fun t : ℝ ↦ sausageTodaMetric (kappaRG 1 1 t) X -
        (1 + (sausageUVEpsilon t : ℂ) • sausagePerturbH X)) =O[atBot]
      fun t : ℝ ↦ sausageUVEpsilon t ^ 2 := by
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.exp (2 * X 0) : ℂ) • sausagePerturbMatrix1 +
      (Real.exp (-2 * X 0) : ℂ) • sausagePerturbMatrix2
  have hH : sausagePerturbH X = (1 / 2 : ℂ) • M₂ := by
    ext mu nu
    simp only [sausagePerturbH_apply, expGravitonPerturb_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_mul, add_zero,
      M₂, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, sausagePerturbMatrix1_apply,
      sausagePerturbMatrix2_apply, vecOuter_apply]
    fin_cases mu <;> fin_cases nu <;> simp <;> ring
  have hdiff : ∀ t : ℝ, sausageTodaMetric (kappaRG 1 1 t) X -
        (1 + (sausageUVEpsilon t : ℂ) • sausagePerturbH X) =
      (((1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (((1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) - sausageUVEpsilon t / 2 : ℝ) : ℂ) • M₂ :=
    fun t ↦ by
      rw [sausageTodaMetric_def, hH]
      ext mu nu
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₂,
        Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
  simp_rw [hdiff]
  have hO₁ := sausageUV_kappa_expansion.2.2.2.1
  have hO₂ := sausageUV_kappa_expansion.2.2.2.2
  have hc₁ : (fun t : ℝ ↦ (((1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1 : ℝ) : ℂ)) =O[atBot]
      fun t : ℝ ↦ sausageUVEpsilon t ^ 2 := by
    rcases hO₁.bound with ⟨C, hC⟩
    refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun t ht ↦ ?_⟩
    rw [Complex.norm_real]; exact ht
  have hc₂ : (fun t : ℝ ↦ (((1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) -
        sausageUVEpsilon t / 2 : ℝ) : ℂ)) =O[atBot]
      fun t : ℝ ↦ sausageUVEpsilon t ^ 2 := by
    rcases hO₂.bound with ⟨C, hC⟩
    refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun t ht ↦ ?_⟩
    rw [Complex.norm_real]; exact ht
  have hm₁ : (fun t : ℝ ↦
        (((1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) =O[atBot] fun t : ℝ ↦ sausageUVEpsilon t ^ 2 := by
    rcases hc₁.bound with ⟨C, hC⟩
    refine Asymptotics.isBigO_iff.mpr
      ⟨C * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖, hC.mono fun t ht ↦ ?_⟩
    calc
      ‖(((1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ)‖
        = ‖(((1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1 : ℝ) : ℂ)‖ *
            ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := norm_smul _ _
      _ ≤ (C * ‖sausageUVEpsilon t ^ 2‖) * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
          mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = (C * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖) * ‖sausageUVEpsilon t ^ 2‖ := by ring
  have hm₂ : (fun t : ℝ ↦
        (((1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) - sausageUVEpsilon t / 2 : ℝ) : ℂ) • M₂)
      =O[atBot] fun t : ℝ ↦ sausageUVEpsilon t ^ 2 := by
    rcases hc₂.bound with ⟨C, hC⟩
    refine Asymptotics.isBigO_iff.mpr ⟨C * ‖M₂‖, hC.mono fun t ht ↦ ?_⟩
    calc
      ‖(((1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) - sausageUVEpsilon t / 2 : ℝ) : ℂ) • M₂‖
        = ‖(((1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) - sausageUVEpsilon t / 2 : ℝ) : ℂ)‖ *
            ‖M₂‖ := norm_smul _ _
      _ ≤ (C * ‖sausageUVEpsilon t ^ 2‖) * ‖M₂‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = (C * ‖M₂‖) * ‖sausageUVEpsilon t ^ 2‖ := by ring
  exact hm₁.add hm₂

/-- UV metric perturbation $H = A e^{x_1} + B e^{-x_1}$ of the YB $\mathrm{O}(4)$ model. -/
def o4YBPerturbH : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ :=
  expGravitonPerturb ![1, 1] ![![1, 0, 0], ![-1, 0, 0]] ![![1, Complex.I, 0], ![1, 0, Complex.I]]
theorem o4YBPerturbH_def : o4YBPerturbH = expGravitonPerturb ![1, 1]
    ![![1, 0, 0], ![-1, 0, 0]] ![![1, Complex.I, 0], ![1, 0, Complex.I]] := by rfl
@[simp] theorem o4YBPerturbH_apply (x : Fin 3 → ℝ) (mu nu : Fin 3) :
    o4YBPerturbH x mu nu = expGravitonPerturb (![1, 1] : Fin 2 → ℂ)
      ![![1, 0, 0], ![-1, 0, 0]] ![![1, Complex.I, 0], ![1, 0, Complex.I]] x mu nu := by rfl

/-- Unique first-order UV Ricci-dilaton solution for the $\mathrm{O}(4)$ Yang-Baxter regime. -/
theorem o4YB_uv_solution_iff (α : ℂ) (ρ : Fin 3 → ℂ) :
    (∀ x mu nu, linearizedUVRicciDilaton o4YBPerturbH ρ x mu nu = -α * o4YBPerturbH x mu nu) ↔
      α = 1 / 2 ∧ ρ = ![0, -Complex.I / 2, Complex.I / 2] := by
  rw [o4YBPerturbH_def, fin_matrix_non_deg (fun r ↦ by fin_cases r <;> norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact ⟨0, by norm_num⟩)
    (fun r ↦ ⟨0, by fin_cases r <;> norm_num⟩) (fun r ↦ ⟨0, by fin_cases r <;> norm_num⟩)
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_three])]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ r ↦ ?_⟩
  · have h0 : ρ 0 + Complex.I * ρ 1 = 1 / 2 ∧ α + ρ 0 = 1 / 2 := by
      simpa [Fin.sum_univ_three] using h 0
    have h1 : ρ 0 + Complex.I * ρ 2 = -1 / 2 ∧ α + -ρ 0 = 1 / 2 := by
      simpa [Fin.sum_univ_three] using h 1
    have hα : α = 1 / 2 := by linear_combination (1 / 2 : ℂ) * h0.2 + (1 / 2 : ℂ) * h1.2
    have hρ0 : ρ 0 = 0 := by linear_combination (1 / 2 : ℂ) * h0.2 - (1 / 2 : ℂ) * h1.2
    have hρ1 : ρ 1 = -Complex.I / 2 := by
      linear_combination -Complex.I * h0.1 + Complex.I * hρ0 + ρ 1 * Complex.I_sq
    have hρ2 : ρ 2 = Complex.I / 2 := by
      linear_combination -Complex.I * h1.1 + Complex.I * hρ0 + ρ 2 * Complex.I_sq
    exact ⟨hα, funext fun i ↦ by fin_cases i <;> simp [hρ0, hρ1, hρ2]⟩
  · subst h1 h2
    fin_cases r <;> simp [Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- UV metric perturbation of the dual regime of the $\mathrm{O}(4)$ model on $\mathbb{R}^3$. -/
def o4DualPerturbH : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ :=
  expGravitonPerturb ![-1, -1, -1, -1] ![![1, 1, 0], ![-1, 1, 0], ![1, -1, 0], ![-1, -1, 0]]
    ![![1, 0, Complex.I], ![1, 0, -Complex.I], ![1, 0, Complex.I], ![1, 0, -Complex.I]]
theorem o4DualPerturbH_def : o4DualPerturbH = expGravitonPerturb ![-1, -1, -1, -1]
    ![![1, 1, 0], ![-1, 1, 0], ![1, -1, 0], ![-1, -1, 0]]
    ![![1, 0, Complex.I], ![1, 0, -Complex.I], ![1, 0, Complex.I], ![1, 0, -Complex.I]] := by rfl
@[simp] theorem o4DualPerturbH_apply (x : Fin 3 → ℝ) (mu nu : Fin 3) :
    o4DualPerturbH x mu nu = expGravitonPerturb (![-1, -1, -1, -1] : Fin 4 → ℂ)
      ![![1, 1, 0], ![-1, 1, 0], ![1, -1, 0], ![-1, -1, 0]]
      ![![1, 0, Complex.I], ![1, 0, -Complex.I], ![1, 0, Complex.I], ![1, 0, -Complex.I]] x
      mu nu := by rfl

/-- Unique first-order UV Ricci-dilaton solution for the $\mathrm{O}(4)$ dual regime. -/
theorem o4Dual_uv_solution_iff (α : ℂ) (ρ : Fin 3 → ℂ) :
    (∀ x mu nu, linearizedUVRicciDilaton o4DualPerturbH ρ x mu nu = -α * o4DualPerturbH x mu nu) ↔
      α = 1 ∧ ρ = ![0, 0, -Complex.I / 2] := by
  rw [o4DualPerturbH_def, fin_matrix_non_deg (fun r ↦ by fin_cases r <;> norm_num)
    (fin_4_distinct 1 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    (fun r ↦ ⟨0, by fin_cases r <;> norm_num⟩) (fun r ↦ ⟨0, by fin_cases r <;> norm_num⟩)
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_three])]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ r ↦ ?_⟩
  · have h0 : ρ 0 + Complex.I * ρ 2 = 1 / 2 ∧ α + (ρ 0 + ρ 1) = 1 := by
      simpa [Fin.sum_univ_three] using h 0
    have h1 : ρ 0 + -(Complex.I * ρ 2) = -1 / 2 ∧ α + (-ρ 0 + ρ 1) = 1 := by
      simpa [Fin.sum_univ_three] using h 1
    have h2 : ρ 0 + Complex.I * ρ 2 = 1 / 2 ∧ α + (ρ 0 + -ρ 1) = 1 := by
      simpa [Fin.sum_univ_three] using h 2
    have hρ0 : ρ 0 = 0 := by linear_combination (1 / 2 : ℂ) * h0.2 - (1 / 2 : ℂ) * h1.2
    have hρ1 : ρ 1 = 0 := by linear_combination (1 / 2 : ℂ) * h0.2 - (1 / 2 : ℂ) * h2.2
    have hα : α = 1 := by linear_combination (1 / 2 : ℂ) * h1.2 + (1 / 2 : ℂ) * h2.2
    have hρ2 : ρ 2 = -Complex.I / 2 := by
      linear_combination -Complex.I * h0.1 + Complex.I * hρ0 + ρ 2 * Complex.I_sq
    exact ⟨hα, funext fun i ↦ by fin_cases i <;> simp [hρ0, hρ1, hρ2]⟩
  · subst h1 h2
    fin_cases r <;> simp [Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- The opposite dilaton sign $\rho = (0, 0, +\frac{i}{2})$ fails for `o4DualPerturbH`. -/
theorem o4Dual_uv_paper_sign_fails :
    ¬(∀ x mu nu, linearizedUVRicciDilaton o4DualPerturbH ![0, 0, Complex.I / 2] x mu nu =
        -(1 : ℂ) * o4DualPerturbH x mu nu) := by
  rw [o4Dual_uv_solution_iff]; rintro ⟨_, hρ⟩
  exact Complex.I_ne_zero
    (by linear_combination (by simpa using congr_fun hρ 2 : Complex.I / 2 = -Complex.I / 2))

/-- UV metric perturbation of the Yang-Baxter $\mathrm{O}(6)$ model on $\mathbb{R}^5$. -/
def o6YBPerturbH : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 5) ℂ :=
  expGravitonPerturb ![1, 1, 1] ![![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![-1, 1, 0, 0, 0]]
    ![![1, 0, Complex.I, 0, 0], ![0, 1, 0, 0, Complex.I], ![0, 1, 0, -Complex.I, 0]]
theorem o6YBPerturbH_def : o6YBPerturbH = expGravitonPerturb ![1, 1, 1]
    ![![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![-1, 1, 0, 0, 0]]
    ![![1, 0, Complex.I, 0, 0], ![0, 1, 0, 0, Complex.I], ![0, 1, 0, -Complex.I, 0]] := by rfl
@[simp] theorem o6YBPerturbH_apply (x : Fin 5 → ℝ) (mu nu : Fin 5) :
    o6YBPerturbH x mu nu = expGravitonPerturb (![1, 1, 1] : Fin 3 → ℂ)
      ![![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![-1, 1, 0, 0, 0]]
      ![![1, 0, Complex.I, 0, 0], ![0, 1, 0, 0, Complex.I], ![0, 1, 0, -Complex.I, 0]] x
      mu nu := by rfl

/-- Unique first-order UV Ricci-dilaton solution for the $\mathrm{O}(6)$ Yang-Baxter regime. -/
theorem o6YB_uv_solution_iff (α : ℂ) (ρ : Fin 5 → ℂ) :
    (∀ x mu nu, linearizedUVRicciDilaton o6YBPerturbH ρ x mu nu = -α * o6YBPerturbH x mu nu) ↔
      α = 2 / 3 ∧
        ρ = (1 / 6 : ℂ) • ![-1, 1, -4 * Complex.I, 2 * Complex.I, 4 * Complex.I] := by
  rw [o6YBPerturbH_def, fin_matrix_non_deg (fun r ↦ by fin_cases r <;> norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact ⟨0, by norm_num⟩)
    (fun r ↦ by
      fin_cases r <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩])
    (fun r ↦ by
      fin_cases r <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩; exact ⟨1, by norm_num⟩])
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_succ])]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ r ↦ ?_⟩
  · have h0 : ρ 0 + Complex.I * ρ 2 = 1 / 2 ∧ α + ρ 0 = 1 / 2 := by
      simpa [Fin.sum_univ_succ] using h 0
    have h1 : ρ 1 + Complex.I * ρ 4 = -1 / 2 ∧ α + -ρ 1 = 1 / 2 := by
      simpa [Fin.sum_univ_succ] using h 1
    have h2 : ρ 1 + -(Complex.I * ρ 3) = 1 / 2 ∧ α + (-ρ 0 + ρ 1) = 1 := by
      simpa [Fin.sum_univ_succ] using h 2
    have hα : α = 2 / 3 := by
      linear_combination (1 / 3 : ℂ) * h0.2 + (1 / 3 : ℂ) * h1.2 + (1 / 3 : ℂ) * h2.2
    have hρ0 : ρ 0 = -1 / 6 := by linear_combination h0.2 - hα
    have hρ1 : ρ 1 = 1 / 6 := by linear_combination -h1.2 + hα
    have hρ2 : ρ 2 = -2 * Complex.I / 3 := by
      linear_combination -Complex.I * h0.1 + Complex.I * hρ0 + ρ 2 * Complex.I_sq
    have hρ3 : ρ 3 = Complex.I / 3 := by
      linear_combination Complex.I * h2.1 - Complex.I * hρ1 + ρ 3 * Complex.I_sq
    have hρ4 : ρ 4 = 2 * Complex.I / 3 := by
      linear_combination -Complex.I * h1.1 + Complex.I * hρ1 + ρ 4 * Complex.I_sq
    exact ⟨hα, funext fun i ↦ by fin_cases i <;> simp [hρ0, hρ1, hρ2, hρ3, hρ4] <;> ring⟩
  · subst h1 h2
    fin_cases r <;> simp [Fin.sum_univ_succ] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- UV metric perturbation of the dual regime of the $\mathrm{O}(6)$ model on $\mathbb{R}^5$. -/
def o6DualPerturbH : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 5) ℂ :=
  expGravitonPerturb ![-1, -1, -1, -1]
    ![![1, 1, 0, 0, 0], ![-1, 1, 0, 0, 0], ![0, -1, 1, 0, 0], ![0, -1, -1, 0, 0]]
    ![![1, 0, 0, Complex.I, 0], ![1, 0, 0, -Complex.I, 0],
      ![0, 0, 1, 0, Complex.I], ![0, 0, 1, 0, -Complex.I]]
theorem o6DualPerturbH_def : o6DualPerturbH = expGravitonPerturb ![-1, -1, -1, -1]
    ![![1, 1, 0, 0, 0], ![-1, 1, 0, 0, 0], ![0, -1, 1, 0, 0], ![0, -1, -1, 0, 0]]
    ![![1, 0, 0, Complex.I, 0], ![1, 0, 0, -Complex.I, 0],
      ![0, 0, 1, 0, Complex.I], ![0, 0, 1, 0, -Complex.I]] := by rfl
@[simp] theorem o6DualPerturbH_apply (x : Fin 5 → ℝ) (mu nu : Fin 5) :
    o6DualPerturbH x mu nu = expGravitonPerturb (![-1, -1, -1, -1] : Fin 4 → ℂ)
      ![![1, 1, 0, 0, 0], ![-1, 1, 0, 0, 0], ![0, -1, 1, 0, 0], ![0, -1, -1, 0, 0]]
      ![![1, 0, 0, Complex.I, 0], ![1, 0, 0, -Complex.I, 0],
        ![0, 0, 1, 0, Complex.I], ![0, 0, 1, 0, -Complex.I]] x mu nu := by rfl

/-- Unique first-order UV Ricci-dilaton solution for the $\mathrm{O}(6)$ dual regime. -/
theorem o6Dual_uv_solution_iff (α : ℂ) (ρ : Fin 5 → ℂ) :
    (∀ x mu nu, linearizedUVRicciDilaton o6DualPerturbH ρ x mu nu = -α * o6DualPerturbH x mu nu) ↔
      α = 1 ∧ ρ = (1 / 2 : ℂ) • ![0, 0, 0, -Complex.I, -Complex.I] := by
  rw [o6DualPerturbH_def, fin_matrix_non_deg (fun r ↦ by fin_cases r <;> norm_num)
    (fin_4_distinct 0 0 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    (fun r ↦ by fin_cases r <;> [exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩;
      exact ⟨2, by norm_num⟩; exact ⟨2, by norm_num⟩])
    (fun r ↦ by fin_cases r <;> [exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩;
      exact ⟨2, by norm_num⟩; exact ⟨2, by norm_num⟩])
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_succ])]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ r ↦ ?_⟩
  · have h0 : ρ 0 + Complex.I * ρ 3 = 1 / 2 ∧ α + (ρ 0 + ρ 1) = 1 := by
      simpa [Fin.sum_univ_succ] using h 0
    have h1 : ρ 0 + -(Complex.I * ρ 3) = -1 / 2 ∧ α + (-ρ 0 + ρ 1) = 1 := by
      simpa [Fin.sum_univ_succ] using h 1
    have h2 : ρ 2 + Complex.I * ρ 4 = 1 / 2 ∧ α + (-ρ 1 + ρ 2) = 1 := by
      simpa [Fin.sum_univ_succ] using h 2
    have h3 : ρ 2 + -(Complex.I * ρ 4) = -1 / 2 ∧ α + (-ρ 1 + -ρ 2) = 1 := by
      simpa [Fin.sum_univ_succ] using h 3
    have hρ0 : ρ 0 = 0 := by linear_combination (1 / 2 : ℂ) * h0.2 - (1 / 2 : ℂ) * h1.2
    have hρ2 : ρ 2 = 0 := by linear_combination (1 / 2 : ℂ) * h2.2 - (1 / 2 : ℂ) * h3.2
    have hα : α = 1 := by
      linear_combination (1 / 2 : ℂ) * h0.2 + (1 / 2 : ℂ) * h2.2 -
        (1 / 2 : ℂ) * hρ0 - (1 / 2 : ℂ) * hρ2
    have hρ1 : ρ 1 = 0 := by linear_combination h0.2 - hα - hρ0
    have hρ3 : ρ 3 = -Complex.I / 2 := by
      linear_combination -Complex.I * h0.1 + Complex.I * hρ0 + ρ 3 * Complex.I_sq
    have hρ4 : ρ 4 = -Complex.I / 2 := by
      linear_combination -Complex.I * h2.1 + Complex.I * hρ2 + ρ 4 * Complex.I_sq
    exact ⟨hα, funext fun i ↦ by fin_cases i <;> simp [hρ0, hρ1, hρ2, hρ3, hρ4] <;> ring⟩
  · subst h1 h2
    fin_cases r <;> simp [Fin.sum_univ_succ] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

end Papers.arxiv_2505_22589

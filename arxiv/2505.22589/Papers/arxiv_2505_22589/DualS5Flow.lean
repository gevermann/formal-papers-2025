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

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2505_22589.GeneralSpheresFlow
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.LaxAndMCYBE
public import Papers.arxiv_2505_22589.O6DualElliptic
public import Papers.arxiv_2505_22589.SphereDeformation

import Mathlib.GroupTheory.Perm.Basic
import Papers.arxiv_2505_22589.SphereFlowEngine

/-!
# $\mathrm{dual}\text{-}\mathbb{S}^5$ Generalized Ricci Flow

This module formalizes the $\mathrm{dual}\text{-}\mathbb{S}^5$ generalized Ricci flow solutions
from Section 3.2 (`S5-S7-S5-dual`, eqs. (3.39)–(3.40)) of Bychkov and Litvinov, *On dual regime
in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under standard
Lean axioms:

1. **Fields and regular locus**: `dualS5V`, `dualS5Omega`, `dualS5RegularSet`,
   `isOpen_dualS5RegularSet`, and `dualS5_regularSet_nonempty`.
2. **Coordinate identification**: `dualOdd_two_swap_eq_dualS5`, permuting $(\phi_2, \theta_3)$ to
   $(\theta_3, \phi_2)$ from `dualOddMetric 2` to `dualS5Metric`.
3. **Flow theorems**: `dualS5_solvesGeneralizedRicciFlowOn` and
   `dualS5Scaled_solvesGeneralizedRicciFlowOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

private theorem pi_div_four_reg'' :
    Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact ⟨div_ne_zero hsq (by norm_num), div_ne_zero hsq (by norm_num)⟩

/-! ### 1. $\mathrm{dual}\text{-}\mathbb{S}^5$ Forms and Regular Chart -/

/-- Dilaton 1-form $V_{\mathrm{dual}\text{-}\mathbb{S}^5}$ in coordinates
$(\theta_1, \theta_2, \theta_3, \phi_2, \phi_3)$ parameterized by $\kappa$. -/
def dualS5V (κ : ℝ) (θ : Fin 5 → ℝ) (i : Fin 5) : ℂ :=
  let angles : Fin 3 → ℝ := ![θ 0, θ 1, θ 2]
  if i = 0 then
    (2 * Real.cot (θ 0) * ((sphereF 3 κ angles 1 - sphereF 3 κ angles 0) +
      (sphereF 3 κ angles 2 - sphereF 3 κ angles 0)) : ℂ)
  else if i = 1 then
    (2 * Real.cot (θ 1) * (sphereF 3 κ angles 2 - sphereF 3 κ angles 1) : ℂ)
  else 0

theorem dualS5V_def (κ : ℝ) (θ : Fin 5 → ℝ) :
    dualS5V κ θ = fun i ↦
      let angles : Fin 3 → ℝ := ![θ 0, θ 1, θ 2]
      if i = 0 then
        (2 * Real.cot (θ 0) * ((sphereF 3 κ angles 1 - sphereF 3 κ angles 0) +
          (sphereF 3 κ angles 2 - sphereF 3 κ angles 0)) : ℂ)
      else if i = 1 then
        (2 * Real.cot (θ 1) * (sphereF 3 κ angles 2 - sphereF 3 κ angles 1) : ℂ)
      else 0 := by rfl

@[simp] theorem dualS5V_apply (κ : ℝ) (θ : Fin 5 → ℝ) (i : Fin 5) :
    dualS5V κ θ i =
      let angles : Fin 3 → ℝ := ![θ 0, θ 1, θ 2]
      if i = 0 then
        (2 * Real.cot (θ 0) * ((sphereF 3 κ angles 1 - sphereF 3 κ angles 0) +
          (sphereF 3 κ angles 2 - sphereF 3 κ angles 0)) : ℂ)
      else if i = 1 then
        (2 * Real.cot (θ 1) * (sphereF 3 κ angles 2 - sphereF 3 κ angles 1) : ℂ)
      else 0 := by rfl

/-- Gauge 1-form $\omega_{\mathrm{dual}\text{-}\mathbb{S}^5}$ in coordinates
$(\theta_1, \theta_2, \theta_3, \phi_2, \phi_3)$ parameterized by $\kappa$. -/
def dualS5Omega (κ : ℝ) (θ : Fin 5 → ℝ) (i : Fin 5) : ℂ :=
  let angles : Fin 3 → ℝ := ![θ 0, θ 1, θ 2]
  if i = 3 then
    Complex.I * ((3 * sphereS 3 κ angles 1 * Real.cos (θ 1) ^ 2 : ℝ) : ℂ)
  else if i = 4 then
    Complex.I * ((sphereS 3 κ angles 2 * Real.cos (θ 2) ^ 2 : ℝ) : ℂ)
  else 0

theorem dualS5Omega_def (κ : ℝ) (θ : Fin 5 → ℝ) :
    dualS5Omega κ θ = fun i ↦
      let angles : Fin 3 → ℝ := ![θ 0, θ 1, θ 2]
      if i = 3 then
        Complex.I * ((3 * sphereS 3 κ angles 1 * Real.cos (θ 1) ^ 2 : ℝ) : ℂ)
      else if i = 4 then
        Complex.I * ((sphereS 3 κ angles 2 * Real.cos (θ 2) ^ 2 : ℝ) : ℂ)
      else 0 := by rfl

@[simp] theorem dualS5Omega_apply (κ : ℝ) (θ : Fin 5 → ℝ) (i : Fin 5) :
    dualS5Omega κ θ i =
      let angles : Fin 3 → ℝ := ![θ 0, θ 1, θ 2]
      if i = 3 then
        Complex.I * ((3 * sphereS 3 κ angles 1 * Real.cos (θ 1) ^ 2 : ℝ) : ℂ)
      else if i = 4 then
        Complex.I * ((sphereS 3 κ angles 2 * Real.cos (θ 2) ^ 2 : ℝ) : ℂ)
      else 0 := by rfl

/-- Regular open coordinate chart on $\mathrm{dual}\text{-}\mathbb{S}^5$ where
$\sin\theta_k, \cos\theta_k \neq 0$ for $k = 1, 2, 3$. -/
def dualS5RegularSet : Set (Fin 5 → ℝ) :=
  {θ | ∀ k : Fin 3, Real.sin (θ ⟨k.1, by omega⟩) ≠ 0 ∧ Real.cos (θ ⟨k.1, by omega⟩) ≠ 0}

theorem dualS5RegularSet_def :
    dualS5RegularSet =
      {θ : Fin 5 → ℝ | ∀ k : Fin 3,
        Real.sin (θ ⟨k.1, by omega⟩) ≠ 0 ∧ Real.cos (θ ⟨k.1, by omega⟩) ≠ 0} := by rfl

@[simp] theorem mem_dualS5RegularSet_iff (θ : Fin 5 → ℝ) :
    θ ∈ dualS5RegularSet ↔
      ∀ k : Fin 3, Real.sin (θ ⟨k.1, by omega⟩) ≠ 0 ∧ Real.cos (θ ⟨k.1, by omega⟩) ≠ 0 :=
  Iff.rfl

/-- Explicit non-emptiness witness for `dualS5RegularSet`. -/
theorem dualS5_regularSet_nonempty : dualS5RegularSet.Nonempty :=
  ⟨fun _ ↦ Real.pi / 4, fun _ ↦ pi_div_four_reg''⟩

/-- Openness of the regular coordinate chart `dualS5RegularSet`. -/
theorem isOpen_dualS5RegularSet : IsOpen dualS5RegularSet := by
  have hset : dualS5RegularSet =
      ⋂ k : Fin 3, ({y : Fin 5 → ℝ | Real.sin (y ⟨k.1, by omega⟩) ≠ 0} ∩
        {y : Fin 5 → ℝ | Real.cos (y ⟨k.1, by omega⟩) ≠ 0}) := by
    ext y; simp [dualS5RegularSet_def]
  rw [hset]
  refine isOpen_iInter_of_finite fun k ↦ ?_
  exact (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply _))).inter
    (isOpen_ne.preimage (Real.continuous_cos.comp (continuous_apply _)))

/-! ### 2. Permutation Identification and Generalized Ricci Flow -/

private theorem dualTheta_two_swap (θ : Fin 5 → ℝ) :
    dualTheta (m := 2) (θ ∘ (Equiv.swap (2 : Fin 5) 3).symm) = ![θ 0, θ 1, θ 2] := by
  ext k; rw [dualTheta_apply]; fin_cases k <;> rfl

private theorem sinProdSq_three_zero (θ : Fin 3 → ℝ) : sinProdSq 3 θ 0 = 1 := by
  rw [sinProdSq_apply]
  have hem : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by
    ext j; simp
  rw [hem, Finset.prod_empty]

private theorem sinProdSq_three_one (θ : Fin 3 → ℝ) : sinProdSq 3 θ 1 = Real.sin (θ 0) ^ 2 := by
  rw [sinProdSq_apply]
  have hs : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by
    ext j; fin_cases j <;> simp
  rw [hs, Finset.prod_singleton]

private theorem sinProdSq_three_two (θ : Fin 3 → ℝ) :
    sinProdSq 3 θ 2 = Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 := by
  rw [sinProdSq_apply]
  have hs : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by
    ext j; fin_cases j <;> simp
  rw [hs, Finset.prod_pair (by decide)]

private theorem sinProdSq_three_eq (θ : Fin 3 → ℝ) (k : Fin 3) :
    sinProdSq 3 θ k = if k.1 = 0 then 1
      else if k.1 = 1 then Real.sin (θ 0) ^ 2
      else Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 := by
  fin_cases k
  · exact sinProdSq_three_zero θ
  · exact sinProdSq_three_one θ
  · exact sinProdSq_three_two θ

/-- Swapping coordinates `2` and `3` identifies the `m = 2` general dual odd-sphere fields with the
explicit $\mathrm{dual}\text{-}\mathbb{S}^5$ metric, $B$-field, dilaton 1-form, and gauge 1-form.
-/
theorem dualOdd_two_swap_eq_dualS5 (t : ℝ) (θ : Fin 5 → ℝ) :
    let e := Equiv.swap (2 : Fin 5) 3
    (dualOddMetric 2 t (θ ∘ e.symm)).submatrix e e = dualS5Metric (kappaRG 4 1 t) θ ∧
      (dualOddBField 2 t (θ ∘ e.symm)).submatrix e e = dualS5BField (kappaRG 4 1 t) θ ∧
      (dualOddV 2 t (θ ∘ e.symm)) ∘ e = dualS5V (kappaRG 4 1 t) θ ∧
      (dualOddOmega 2 t (θ ∘ e.symm)) ∘ e = dualS5Omega (kappaRG 4 1 t) θ := by
  intro e
  have hfin5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have hs0 : e 0 = 0 := by decide
  have hs1 : e 1 = 1 := by decide
  have hs2 : e 2 = 3 := by decide
  have hs3 : e 3 = 2 := by decide
  have hs4 : e 4 = 4 := by decide
  have hθ : dualTheta (m := 2) (θ ∘ e.symm) = ![θ 0, θ 1, θ 2] := dualTheta_two_swap θ
  have hv5 : (0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2 ∧
      (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hnat : ((1 : ℕ) + 1) / 2 = 1 ∧ ((3 : ℕ) + 1) / 2 = 2 ∧ (2 : ℕ) / 2 = 1 ∧
      (4 : ℕ) / 2 = 2 ∧ (2 : ℕ) + 1 = 3 ∧ (2 : ℕ) * 2 = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsp :
      (∀ k : Fin 3, sinProdSq (2 + 1) ![θ 0, θ 1, θ 2] k =
        if k.1 = 0 then 1
        else if k.1 = 1 then Real.sin (θ 0) ^ 2
        else Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2) ∧
      (∀ k : Fin 3, sinProdSq 3 ![θ 0, θ 1, θ 2] k =
        if k.1 = 0 then 1
        else if k.1 = 1 then Real.sin (θ 0) ^ 2
        else Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2) :=
    ⟨sinProdSq_three_eq _, sinProdSq_three_eq _⟩
  have hcons3 : ∀ (a b c : ℝ),
      (![a, b, c] : Fin 3 → ℝ) 0 = a ∧ (![a, b, c] : Fin 3 → ℝ) 1 = b ∧
      (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
  have hcons5 : ∀ (a b c d f : ℂ),
      (![a, b, c, d, f] : Fin 5 → ℂ) 0 = a ∧ (![a, b, c, d, f] : Fin 5 → ℂ) 1 = b ∧
      (![a, b, c, d, f] : Fin 5 → ℂ) 2 = c ∧ (![a, b, c, d, f] : Fin 5 → ℂ) 3 = d ∧
      (![a, b, c, d, f] : Fin 5 → ℂ) 4 = f := fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmat5 : ∀ (r0 r1 r2 r3 r4 : Fin 5 → ℂ),
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 0 = r0 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 1 = r1 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 2 = r2 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 3 = r3 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 4 = r4 :=
    fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hfin3mk : (⟨0, Nat.succ_pos 2⟩ : Fin 3) = 0 ∧
      (⟨1, by omega⟩ : Fin 3) = 1 ∧ (⟨2, by omega⟩ : Fin 3) = 2 := ⟨rfl, rfl, rfl⟩
  have hv3 : (0 : Fin 3).1 = 0 ∧ (1 : Fin 3).1 = 1 ∧ (2 : Fin 3).1 = 2 := ⟨rfl, rfl, rfl⟩
  have h2eq : ((2 : ℕ) = 0 ↔ False) ∧ ((2 : ℕ) = 1 ↔ False) := ⟨by decide, by decide⟩
  have hC : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rcases eq_or_ne i j with rfl | hij
    · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Matrix.submatrix_apply, dualOddMetric_apply, dualS5Metric_apply, ↓reduceIte,
          hs0, hs1, hs2, hs3, hs4, hθ, hv5, hnat, hC, sphereS_apply, sphereF_apply, hsp.1,
          Matrix.diagonal_apply_eq, hcons5, hfin3mk, hv3, hcons3]
      · push_cast; simp only [div_eq_mul_inv]; ring
      · simp only [Nat.one_ne_zero, ↓reduceIte]; push_cast; simp only [div_eq_mul_inv]
      · simp only [show (3 : ℕ) ≠ 0 by decide, h2eq, ↓reduceIte]
        push_cast; simp only [div_eq_mul_inv]; ring
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) % 2 = 0 by decide,
          Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte]
        push_cast; simp only [div_eq_mul_inv]; ring
      · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) % 2 = 0 by decide,
          Nat.zero_ne_one, h2eq, ↓reduceIte]
        push_cast; simp only [div_eq_mul_inv]; ring
    · simp only [Matrix.submatrix_apply, dualOddMetric_apply, dualS5Metric_apply,
        e.injective.ne hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hij]
  · ext i j
    rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin5 j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Matrix.submatrix_apply, dualOddBField_apply, dualS5BField_apply,
        hs0, hs1, hs2, hs3, hs4, hθ, hv5, hnat, hC, sphereB_apply, sphereF_apply, hsp.1,
        hmat5, hcons5, hfin3mk, hv3, hcons3,
        ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
    all_goals
      simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) % 2 = 1 by decide,
        show (3 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) % 2 = 0 by decide,
        show (2 : ℕ) % 2 = 1 ↔ False by decide,
        show (4 : ℕ) ≠ 0 by decide,
        show (1 : ℕ) ≠ 2 by decide, h2eq,
        ↓reduceIte, not_false_eq_true, and_true, and_self, and_false]
    all_goals
      simp only [div_eq_mul_inv]
    all_goals
      simp only [mul_pow, mul_assoc]
  · ext i
    have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by
      ext j; fin_cases j <;> simp
    have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by
      ext j; fin_cases j <;> simp
    have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by
      ext j; fin_cases j <;> simp
    rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.comp_apply, dualOddV_apply, dualS5V_apply, hs0, hs1, hs2, hs3, hs4,
        hθ, hv5, hnat, hC, sphereF_apply, hsp.1, hfin3mk]
    · simp only [↓reduceIte, hv3, Nat.one_ne_zero, h2eq, hcons3, hf0,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      push_cast; ring
    · simp only [Nat.one_ne_zero, ↓reduceIte, hv3, h2eq, hcons3, hf1, Finset.sum_singleton,
        Fin.reduceEq]
      push_cast; ring
    · simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte,
        hf2, Finset.sum_empty, Fin.reduceEq, mul_zero, Complex.ofReal_zero]
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) % 2 = 0 by decide, Nat.zero_ne_one,
        ↓reduceIte, Fin.reduceEq]
    · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) % 2 = 0 by decide, Nat.zero_ne_one,
        ↓reduceIte, Fin.reduceEq]
  · ext i
    rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.comp_apply, dualOddOmega_apply, dualS5Omega_apply, hs0, hs1, hs2, hs3,
        hs4, hθ, hv5, hnat, hC, sphereS_apply, sphereF_apply, hsp.1,
        hfin3mk, hv3, hcons3]
    · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Fin.reduceEq]
    · simp only [show (1 : ℕ) % 2 = 1 by decide, Nat.one_ne_zero, and_false, ↓reduceIte,
        Fin.reduceEq]
    · simp only [show (3 : ℕ) % 2 = 1 by decide, Nat.one_ne_zero, and_false, ↓reduceIte,
        Fin.reduceEq]
    · simp only [show (2 : ℕ) ≠ 0 by decide, Nat.one_ne_zero, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte]
      congr 2; norm_num
    · simp only [show (4 : ℕ) ≠ 0 by decide, h2eq, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte, Fin.reduceEq]
      congr 2; norm_num

/-- **Unscaled $\mathrm{dual}\text{-}\mathbb{S}^5$ generalized Ricci flow**: `dualS5Metric`,
`dualS5BField`, `dualS5V`, and `dualS5Omega` at $\kappa(t) = -\tanh(4t)$ solve generalized Ricci
flow on `{t | t < 0} × dualS5RegularSet`. -/
theorem dualS5_solvesGeneralizedRicciFlowOn :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} dualS5RegularSet
      (fun t θ ↦ dualS5Metric (kappaRG 4 1 t) θ)
      (fun t θ ↦ dualS5BField (kappaRG 4 1 t) θ)
      (fun t θ ↦ dualS5V (kappaRG 4 1 t) θ)
      (fun t θ ↦ dualS5Omega (kappaRG 4 1 t) θ) := by
  let e := Equiv.swap (2 : Fin 5) 3
  have hU : ∀ θ ∈ dualS5RegularSet, θ ∘ e.symm ∈ dualOddRegularSet 2 := fun θ hθ ↦ by
    rw [mem_dualOddRegularSet_iff, dualTheta_two_swap]
    have hθ' := (mem_dualS5RegularSet_iff θ).mp hθ
    intro k; fin_cases k <;> [exact hθ' 0; exact hθ' 1; exact hθ' 2]
  have hperm := solvesGeneralizedRicciFlowOn_comp_perm e hU
    (dualOdd_solvesGeneralizedRicciFlowOn (m := 2) (by decide))
  have hG : (fun t θ ↦ (dualOddMetric 2 t (θ ∘ e.symm)).submatrix e e) =
      fun t θ ↦ dualS5Metric (kappaRG 4 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_two_swap_eq_dualS5 t θ).1
  have hB : (fun t θ ↦ (dualOddBField 2 t (θ ∘ e.symm)).submatrix e e) =
      fun t θ ↦ dualS5BField (kappaRG 4 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_two_swap_eq_dualS5 t θ).2.1
  have hV : (fun t θ ↦ (dualOddV 2 t (θ ∘ e.symm)) ∘ e) =
      fun t θ ↦ dualS5V (kappaRG 4 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_two_swap_eq_dualS5 t θ).2.2.1
  have hW : (fun t θ ↦ (dualOddOmega 2 t (θ ∘ e.symm)) ∘ e) =
      fun t θ ↦ dualS5Omega (kappaRG 4 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_two_swap_eq_dualS5 t θ).2.2.2
  rwa [hG, hB, hV, hW] at hperm

/-- **$4\times$-scaled $\mathrm{dual}\text{-}\mathbb{S}^5$ generalized Ricci flow** (eqs.
(3.39)–(3.40)): `(dualS5MetricScaled (-tanh t), dualS5BFieldScaled (-tanh t))` with unscaled
`dualS5V` and `dualS5Omega` solves generalized Ricci flow on `{t | t < 0} × dualS5RegularSet`. -/
theorem dualS5Scaled_solvesGeneralizedRicciFlowOn :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} dualS5RegularSet
      (fun t θ ↦ dualS5MetricScaled (-Real.tanh t) θ)
      (fun t θ ↦ dualS5BFieldScaled (-Real.tanh t) θ)
      (fun t θ ↦ dualS5V (-Real.tanh t) θ)
      (fun t θ ↦ dualS5Omega (-Real.tanh t) θ) := by
  let e := Equiv.swap (2 : Fin 5) 3
  have hU : ∀ θ ∈ dualS5RegularSet, θ ∘ e.symm ∈ dualOddRegularSet 2 := fun θ hθ ↦ by
    rw [mem_dualOddRegularSet_iff, dualTheta_two_swap]
    have hθ' := (mem_dualS5RegularSet_iff θ).mp hθ
    intro k; fin_cases k <;> [exact hθ' 0; exact hθ' 1; exact hθ' 2]
  have hperm := solvesGeneralizedRicciFlowOn_comp_perm e hU
    (dualOddScaled_solvesGeneralizedRicciFlowOn (m := 2) (by decide))
  have hκ : ∀ s : ℝ, kappaRG 4 1 (s / 4) = -Real.tanh s := fun s ↦ by
    rw [kappaRG_apply]; congr 2; ring
  have hG : (fun t θ ↦ ((4 : ℂ) • dualOddMetric 2 (t / 4) (θ ∘ e.symm)).submatrix e e) =
      fun t θ ↦ dualS5MetricScaled (-Real.tanh t) θ := by
    ext t θ i j
    have hm := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M i j)
      (dualOdd_two_swap_eq_dualS5 (t / 4) θ).1
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      dualS5MetricScaled_apply] at hm ⊢
    rw [hm, hκ t]
  have hB : (fun t θ ↦ ((4 : ℂ) • dualOddBField 2 (t / 4) (θ ∘ e.symm)).submatrix e e) =
      fun t θ ↦ dualS5BFieldScaled (-Real.tanh t) θ := by
    ext t θ i j
    have hm := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M i j)
      (dualOdd_two_swap_eq_dualS5 (t / 4) θ).2.1
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      dualS5BFieldScaled_apply] at hm ⊢
    rw [hm, hκ t]
  have hV : (fun t θ ↦ (dualOddV 2 (t / 4) (θ ∘ e.symm)) ∘ e) =
      fun t θ ↦ dualS5V (-Real.tanh t) θ := by
    ext t θ i
    have hm := congr_fun (dualOdd_two_swap_eq_dualS5 (t / 4) θ).2.2.1 i
    simp only [Function.comp_apply] at hm ⊢
    rw [hm, hκ t]
  have hW : (fun t θ ↦ (dualOddOmega 2 (t / 4) (θ ∘ e.symm)) ∘ e) =
      fun t θ ↦ dualS5Omega (-Real.tanh t) θ := by
    ext t θ i
    have hm := congr_fun (dualOdd_two_swap_eq_dualS5 (t / 4) θ).2.2.2 i
    simp only [Function.comp_apply] at hm ⊢
    rw [hm, hκ t]
  rwa [hG, hB, hV, hW] at hperm

end Papers.arxiv_2505_22589

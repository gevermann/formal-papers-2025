module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.Defs
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Clifford Gate Actions, Finite-Order Induction, and Stabilizer Rank API

This module establishes explicit amplitude formulas for placed Clifford and `CS` gates,
finite-order induction principles for `cliffordGroup n` and `bwCliffordGroup n`, closure of
stabilizer states under computational basis states and tensor products, and the core algebraic
properties of exact stabilizer rank `χ`.

## Main results

* `Papers.arxiv_2503_04101.unitaryEquiv_place_gateS`, `unitaryEquiv_place_gateH`,
  `unitaryEquiv_place_gateHTilde`, `unitaryEquiv_place_gateCX`, `unitaryEquiv_place_gateCS`:
  explicit amplitude actions of placed gates.
* `Papers.arxiv_2503_04101.cliffordGroup_induction`, `bwCliffordGroup_induction`: forward-only
  generator induction principles using the finite orders of `S`, `H`, `e^{-iπ/4} H`, and `CX`.
* `Papers.arxiv_2503_04101.isStabilizerState_ket`, `isStabilizerState_tensorState`,
  `isStabilizerState_tensorPower`, `isStabilizerState_tensorPow1`.
* `Papers.arxiv_2503_04101.stabilizerRank_le_two_pow`, `stabilizerRank_clifford`,
  `stabilizerRank_add_le`, `stabilizerRank_tensorState_le`, `stabilizerRank_tensorPower_le`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder

private theorem sum_fin1_bool' {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let eqv : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← Fintype.sum_equiv eqv (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]

/-! ### Explicit Action of Placed Clifford and `CS` Gates -/

/-- Action of a placed single-qubit gate `U` on qubit `A 0`. -/
theorem unitaryEquiv_place_one {n : ℕ} (A : Fin 1 ↪ Fin n) (U : Gate 1) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (unitaryEquiv (place A U) ψ).ofLp y =
      U.1 (fun _ ↦ y (A 0)) (fun _ ↦ false) * ψ.ofLp (Function.update y (A 0) false) +
      U.1 (fun _ ↦ y (A 0)) (fun _ ↦ true) * ψ.ofLp (Function.update y (A 0) true) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hcond (x : Fin n → Bool) :
      (∀ j, (¬∃ i, A i = j) → y j = x j) ↔
        x = Function.update y (A 0) false ∨ x = Function.update y (A 0) true := by
    constructor
    · intro h
      cases hx : x (A 0)
      · left
        funext j
        by_cases hj : j = A 0
        · subst hj; simp [hx]
        · rw [Function.update_of_ne hj]
          exact (h j fun ⟨i, hi⟩ ↦ hj (by rw [← hi, Fin.eq_zero i])).symm
      · right
        funext j
        by_cases hj : j = A 0
        · subst hj; simp [hx]
        · rw [Function.update_of_ne hj]
          exact (h j fun ⟨i, hi⟩ ↦ hj (by rw [← hi, Fin.eq_zero i])).symm
    · rintro (rfl | rfl) j hj
      · rw [Function.update_of_ne (fun h ↦ hj ⟨0, h.symm⟩)]
      · rw [Function.update_of_ne (fun h ↦ hj ⟨0, h.symm⟩)]
  have hne : Function.update y (A 0) false ≠ Function.update y (A 0) true := by
    intro h
    have := congrFun h (A 0)
    simp at this
  have hsum : (∑ x : Fin n → Bool, (place A U).1 y x * ψ.ofLp x) =
      (place A U).1 y (Function.update y (A 0) false) * ψ.ofLp (Function.update y (A 0) false) +
      (place A U).1 y (Function.update y (A 0) true) * ψ.ofLp (Function.update y (A 0) true) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      {Function.update y (A 0) false, Function.update y (A 0) true})]
    · rw [Finset.sum_pair hne]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [place_apply, ite_eq_right (mt (hcond x).mp (not_or.mpr hx)), zero_mul]
  rw [hsum, place_apply, place_apply]
  have hfalse : ∀ j, (¬∃ i, A i = j) → y j = Function.update y (A 0) false j :=
    (hcond _).mpr (Or.inl rfl)
  have htrue : ∀ j, (¬∃ i, A i = j) → y j = Function.update y (A 0) true j :=
    (hcond _).mpr (Or.inr rfl)
  rw [ite_eq_left hfalse, ite_eq_left htrue]
  have hy : y ∘ A = fun _ ↦ y (A 0) := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  have hf : Function.update y (A 0) false ∘ A = fun _ ↦ false :=
    funext fun i ↦ by rw [Fin.eq_zero i]; simp
  have ht : Function.update y (A 0) true ∘ A = fun _ ↦ true :=
    funext fun i ↦ by rw [Fin.eq_zero i]; simp
  rw [hy, hf, ht]

theorem unitaryEquiv_place_gateS {n : ℕ} (A : Fin 1 ↪ Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    (unitaryEquiv (place A gateS) ψ).ofLp y =
      (if y (A 0) then Complex.I else 1) * ψ.ofLp y := by
  rw [unitaryEquiv_place_one]
  cases hy : y (A 0)
  · have hupd : Function.update y (A 0) false = y := by
      funext j; by_cases hj : j = A 0 <;> simp [hj, hy]
    simp [gateS_apply, hupd]
  · have hupd : Function.update y (A 0) true = y := by
      funext j; by_cases hj : j = A 0 <;> simp [hj, hy]
    simp [gateS_apply, hupd]

theorem unitaryEquiv_place_gateH {n : ℕ} (A : Fin 1 ↪ Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    (unitaryEquiv (place A gateH) ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) * (ψ.ofLp (Function.update y (A 0) false) +
        (if y (A 0) then -1 else 1) * ψ.ofLp (Function.update y (A 0) true)) := by
  rw [unitaryEquiv_place_one]
  simp only [gateH_apply]
  cases y (A 0) <;> simp <;> ring

theorem unitaryEquiv_place_gateHTilde {n : ℕ} (A : Fin 1 ↪ Fin n) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (unitaryEquiv (place A gateHTilde) ψ).ofLp y =
      (1 + Complex.I)⁻¹ * (ψ.ofLp (Function.update y (A 0) false) +
        (if y (A 0) then -1 else 1) * ψ.ofLp (Function.update y (A 0) true)) := by
  rw [unitaryEquiv_place_one]
  simp only [gateHTilde_apply]
  cases y (A 0) <;> simp <;> ring

theorem unitaryEquiv_place_gateCX {n : ℕ} (A : Fin 2 ↪ Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    (unitaryEquiv (place A gateCX) ψ).ofLp y =
      ψ.ofLp (Function.update y (A 1) (y (A 1) ^^ y (A 0))) := by
  let f : (Fin n → Bool) → Fin n → Bool :=
    fun x ↦ Function.update x (A 1) (x (A 1) ^^ x (A 0))
  have hA01 : A 0 ≠ A 1 := fun h ↦ by have := A.injective h; simp at this
  have hf : Function.Involutive f := fun x ↦ by
    funext j
    by_cases hj : j = A 1
    · subst hj; simp [f]
    · simp [f, Function.update_of_ne hj]
  have hket (x : Fin n → Bool) : unitaryEquiv (place A gateCX) (ket x) = ket (f x) := by
    let g2 : (Fin 2 → Bool) → Fin 2 → Bool := fun z ↦ Function.update z 1 (z 1 ^^ z 0)
    have hg2 : Function.Involutive g2 := fun z ↦ by
      funext i; fin_cases i <;> simp [g2, Function.update]
    have h := PlacedGate.eval_ofPerm_ket (n := n) (k := 2) (hg2.toPerm g2) A x
    change unitaryEquiv (place A gateCX) (ket x) = _ at h
    rw [h]
    congr 1
    funext j
    by_cases hj0 : j = A 0
    · subst hj0
      rw [splitEquiv_symm_apply_wire]
      change Function.update (x ∘ A) 1 ((x ∘ A) 1 ^^ (x ∘ A) 0) 0 = f x (A 0)
      simp [f, hA01]
    · by_cases hj1 : j = A 1
      · subst hj1
        rw [splitEquiv_symm_apply_wire]
        change Function.update (x ∘ A) 1 ((x ∘ A) 1 ^^ (x ∘ A) 0) 1 = f x (A 1)
        simp [f]
      · have hnot : ¬∃ i, A i = j := by
          rintro ⟨i, rfl⟩
          fin_cases i
          · exact hj0 rfl
          · exact hj1 rfl
        rw [splitEquiv_symm_apply_of_not A _ _ j hnot]
        simp [f, Function.update_of_ne hj1]
  exact PlacedGate.eval_apply_of_involutive (PlacedGate.mk 2 gateCX A) hf hket ψ y

theorem unitaryEquiv_place_gateCS {n : ℕ} (A : Fin 2 ↪ Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    (unitaryEquiv (place A gateCS) ψ).ofLp y =
      (if y (A 0) && y (A 1) then Complex.I else 1) * ψ.ofLp y := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [place_apply, ite_eq_left (fun _ _ ↦ rfl), gateCS_apply, ite_eq_left rfl]
    rfl
  · intro x _ hxy
    rw [place_apply]
    split_ifs with h
    · rw [gateCS_apply]
      have hne : y ∘ A ≠ x ∘ A := by
        intro heq
        apply hxy
        funext j
        by_cases hj : ∃ i, A i = j
        · rcases hj with ⟨i, rfl⟩
          exact (congrFun heq i).symm
        · exact (h j hj).symm
      rw [ite_eq_right hne, zero_mul]
    · rw [zero_mul]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-! ### Finite-Order Generator Inverses and Clifford Induction -/

theorem gateS_pow_four : gateS ^ 4 = 1 := by
  apply Subtype.ext
  ext y x
  change (gateS.1 ^ 4) y x = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  have h4 : gateS.1 ^ 4 = gateS.1 * (gateS.1 * (gateS.1 * gateS.1)) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h4]
  simp only [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool', gateS_apply]
  have hyx : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

theorem gateH_mul_self : gateH * gateH = 1 :=
  Gate.hadamard_mul_self

theorem gateCX_mul_self : gateCX * gateCX = 1 := by
  apply Subtype.ext
  ext y x
  change (gateCX.1 * gateCX.1) y x = (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  let f : (Fin 2 → Bool) → Fin 2 → Bool := fun z ↦ Function.update z 1 (z 1 ^^ z 0)
  have hf : Function.Involutive f := fun z ↦ by funext i; fin_cases i <;> simp [f, Function.update]
  have hcnot (a b : Fin 2 → Bool) : gateCX.1 a b = if a = f b then 1 else 0 :=
    Gate.cnot_apply a b
  simp_rw [hcnot]
  rw [Finset.sum_eq_single (f y)]
  · rw [ite_eq_left (hf y).symm, one_mul,
      if_congr (show f y = f x ↔ y = x from hf.injective.eq_iff) rfl rfl]
  · intro z _ hzy
    rw [ite_eq_right (fun h ↦ hzy (by rw [← hf z, ← h])), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gateHTilde_pow_eight : gateHTilde ^ 8 = 1 := by
  have hsq : gateHTilde.1 * gateHTilde.1 = (-Complex.I) • 1 := by
    ext y x
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, sum_fin1_bool']
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    have hinv2 : (1 + Complex.I)⁻¹ * (1 + Complex.I)⁻¹ = (-Complex.I) / 2 := by
      have h2 : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
        linear_combination Complex.I_sq
      rw [← mul_inv, h2]
      field_simp
      linear_combination Complex.I_sq
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [gateHTilde_apply, hy, hx, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, smul_eq_mul,
        mul_one, mul_zero]
    · linear_combination 2 * hinv2
    · ring
    · ring
    · linear_combination 2 * hinv2
  apply Subtype.ext
  have h2 : (gateHTilde ^ 2).1 = (-Complex.I) • 1 := by
    simpa [pow_two] using hsq
  have h8 : (gateHTilde ^ 8).1 = (gateHTilde ^ 2).1 ^ 4 := by
    change gateHTilde.1 ^ 8 = (gateHTilde.1 ^ 2) ^ 4
    rw [← pow_mul]
  rw [h8, h2]
  simp only [smul_pow, one_pow]
  have hI4 : (-Complex.I) ^ 4 = (1 : ℂ) := by
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
      _ = 1 := by norm_num
  rw [hI4, one_smul]
  rfl

/-- Every element of `cliffordGroup n` lies in `Submonoid.closure (cliffordGenerators n)`. -/
theorem mem_submonoid_closure_cliffordGenerators {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    C ∈ Submonoid.closure (cliffordGenerators n) := by
  have hinv_gen : ∀ U ∈ cliffordGenerators n, U⁻¹ ∈ Submonoid.closure (cliffordGenerators n) := by
    intro U hU
    rcases (mem_cliffordGenerators_iff U).mp hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
    · have h4 : place A gateS ^ 4 = 1 := by rw [← map_pow, gateS_pow_four, map_one]
      have hinv : (place A gateS)⁻¹ = place A gateS ^ 3 :=
        inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h4])
      rw [hinv]
      exact Submonoid.pow_mem _ (Submonoid.subset_closure
        ((mem_cliffordGenerators_iff _).mpr (Or.inl ⟨A, rfl⟩))) 3
    · have h2 : place A gateH * place A gateH = 1 := by rw [← map_mul, gateH_mul_self, map_one]
      rw [inv_eq_of_mul_eq_one_right h2]
      exact Submonoid.subset_closure
        ((mem_cliffordGenerators_iff _).mpr (Or.inr (Or.inl ⟨A, rfl⟩)))
    · have h2 : place A gateCX * place A gateCX = 1 := by rw [← map_mul, gateCX_mul_self, map_one]
      rw [inv_eq_of_mul_eq_one_right h2]
      exact Submonoid.subset_closure
        ((mem_cliffordGenerators_iff _).mpr (Or.inr (Or.inr ⟨A, rfl⟩)))
  rw [cliffordGroup_eq_closure] at hC
  refine (Subgroup.closure_induction
    (p := fun (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) _ ↦
      C ∈ Submonoid.closure (cliffordGenerators n) ∧
      C⁻¹ ∈ Submonoid.closure (cliffordGenerators n))
    ?_ ?_ ?_ ?_ hC).1
  · intro U hU
    exact ⟨Submonoid.subset_closure hU, hinv_gen U hU⟩
  · exact ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rintro U V _ _ ⟨hU, hUi⟩ ⟨hV, hVi⟩
    exact ⟨mul_mem hU hV, by rw [_root_.mul_inv_rev]; exact mul_mem hVi hUi⟩
  · rintro U _ ⟨hU, hUi⟩
    exact ⟨hUi, by rwa [inv_inv]⟩

/-- Every element of `bwCliffordGroup n` lies in `Submonoid.closure (bwCliffordGenerators n)`. -/
theorem mem_submonoid_closure_bwCliffordGenerators {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ bwCliffordGroup n) :
    C ∈ Submonoid.closure (bwCliffordGenerators n) := by
  have hinv_gen : ∀ U ∈ bwCliffordGenerators n,
      U⁻¹ ∈ Submonoid.closure (bwCliffordGenerators n) := by
    intro U hU
    rcases (mem_bwCliffordGenerators_iff U).mp hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
    · have h4 : place A gateS ^ 4 = 1 := by rw [← map_pow, gateS_pow_four, map_one]
      have hinv : (place A gateS)⁻¹ = place A gateS ^ 3 :=
        inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h4])
      rw [hinv]
      exact Submonoid.pow_mem _ (Submonoid.subset_closure
        ((mem_bwCliffordGenerators_iff _).mpr (Or.inl ⟨A, rfl⟩))) 3
    · have h8 : place A gateHTilde ^ 8 = 1 := by
        rw [← map_pow, gateHTilde_pow_eight, map_one]
      have hinv : (place A gateHTilde)⁻¹ = place A gateHTilde ^ 7 :=
        inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h8])
      rw [hinv]
      exact Submonoid.pow_mem _ (Submonoid.subset_closure
        ((mem_bwCliffordGenerators_iff _).mpr (Or.inr (Or.inl ⟨A, rfl⟩)))) 7
    · have h2 : place A gateCX * place A gateCX = 1 := by rw [← map_mul, gateCX_mul_self, map_one]
      rw [inv_eq_of_mul_eq_one_right h2]
      exact Submonoid.subset_closure
        ((mem_bwCliffordGenerators_iff _).mpr (Or.inr (Or.inr ⟨A, rfl⟩)))
  rw [bwCliffordGroup_eq_closure] at hC
  refine (Subgroup.closure_induction
    (p := fun (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) _ ↦
      C ∈ Submonoid.closure (bwCliffordGenerators n) ∧
      C⁻¹ ∈ Submonoid.closure (bwCliffordGenerators n))
    ?_ ?_ ?_ ?_ hC).1
  · intro U hU
    exact ⟨Submonoid.subset_closure hU, hinv_gen U hU⟩
  · exact ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rintro U V _ _ ⟨hU, hUi⟩ ⟨hV, hVi⟩
    exact ⟨mul_mem hU hV, by rw [_root_.mul_inv_rev]; exact mul_mem hVi hUi⟩
  · rintro U _ ⟨hU, hUi⟩
    exact ⟨hUi, by rwa [inv_inv]⟩

/-- Induction principle for `cliffordGroup n` requiring only the three forward generators
`S`, `H`, and `CX`. -/
theorem cliffordGroup_induction {n : ℕ} {P : Qubits n → Prop}
    (hS : ∀ (A : Fin 1 ↪ Fin n) (ψ : Qubits n), P ψ → P (unitaryEquiv (place A gateS) ψ))
    (hH : ∀ (A : Fin 1 ↪ Fin n) (ψ : Qubits n), P ψ → P (unitaryEquiv (place A gateH) ψ))
    (hCX : ∀ (A : Fin 2 ↪ Fin n) (ψ : Qubits n), P ψ → P (unitaryEquiv (place A gateCX) ψ))
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    ∀ ψ, P ψ → P (unitaryEquiv C ψ) := by
  refine Submonoid.closure_induction
    (motive := fun C _ ↦ ∀ ψ, P ψ → P (unitaryEquiv C ψ))
    (mem := fun U hU ψ hψ ↦ by
      rcases (mem_cliffordGenerators_iff U).mp hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
      · exact hS A ψ hψ
      · exact hH A ψ hψ
      · exact hCX A ψ hψ)
    (one := fun ψ hψ ↦ by simpa using hψ)
    (mul := fun U V _ _ ihU ihV ψ hψ ↦ by rw [unitaryEquiv_mul]; exact ihU _ (ihV ψ hψ))
    (mem_submonoid_closure_cliffordGenerators hC)

/-- Induction principle for `bwCliffordGroup n` requiring only the three forward generators. -/
theorem bwCliffordGroup_induction {n : ℕ} {P : Qubits n → Prop}
    (hS : ∀ (A : Fin 1 ↪ Fin n) (ψ : Qubits n), P ψ → P (unitaryEquiv (place A gateS) ψ))
    (hHT : ∀ (A : Fin 1 ↪ Fin n) (ψ : Qubits n), P ψ → P (unitaryEquiv (place A gateHTilde) ψ))
    (hCX : ∀ (A : Fin 2 ↪ Fin n) (ψ : Qubits n), P ψ → P (unitaryEquiv (place A gateCX) ψ))
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ bwCliffordGroup n) :
    ∀ ψ, P ψ → P (unitaryEquiv C ψ) := by
  refine Submonoid.closure_induction
    (motive := fun C _ ↦ ∀ ψ, P ψ → P (unitaryEquiv C ψ))
    (mem := fun U hU ψ hψ ↦ by
      rcases (mem_bwCliffordGenerators_iff U).mp hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
      · exact hS A ψ hψ
      · exact hHT A ψ hψ
      · exact hCX A ψ hψ)
    (one := fun ψ hψ ↦ by simpa using hψ)
    (mul := fun U V _ _ ihU ihV ψ hψ ↦ by rw [unitaryEquiv_mul]; exact ihU _ (ihV ψ hψ))
    (mem_submonoid_closure_bwCliffordGenerators hC)

/-! ### Computational Basis States, Tensor Closure, and Stabilizer Rank API -/

/-- The Pauli `X` gate `Gate.not = H S² H` belongs to `cliffordGroup n` when placed on any wire. -/
theorem place_not_mem_cliffordGroup {n : ℕ} (A : Fin 1 ↪ Fin n) :
    place A Gate.not ∈ cliffordGroup n := by
  have hnot : Gate.not = gateH * gateS * gateS * gateH := by
    apply Subtype.ext
    ext y x
    change Gate.not.1 y x = (gateH.1 * gateS.1 * gateS.1 * gateH.1) y x
    have hnot_app : Gate.not.1 y x = if y = (fun _ ↦ !x 0) then 1 else 0 := Gate.not_apply y x
    rw [hnot_app]
    simp only [Matrix.mul_apply, sum_fin1_bool', gateH_apply, gateS_apply]
    have hinv2 : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hinv2C : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
      rw [sq, ← Complex.ofReal_mul, hinv2]; norm_num
    have hyx : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        Bool.false_and, Bool.true_and, ↓reduceIte, one_mul, mul_one, mul_zero,
        add_zero, zero_add] <;>
      (ring_nf; simp only [Complex.I_sq, hinv2C]; norm_num)
  rw [hnot, map_mul, map_mul, map_mul]
  have hH : place A gateH ∈ cliffordGroup n := place_gateH_mem_cliffordGroup A
  have hS : place A gateS ∈ cliffordGroup n := place_gateS_mem_cliffordGroup A
  exact (cliffordGroup n).mul_mem
    ((cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hH hS) hS) hH

/-- Every computational basis state `|x⟩` is a stabilizer state. -/
theorem isStabilizerState_ket {n : ℕ} (x : Fin n → Bool) : IsStabilizerState (ket x) := by
  have hstep : ∀ (S : Finset (Fin n)),
      IsStabilizerState (ket fun i : Fin n ↦ if i ∈ S then true else false) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa [ketZero_eq_ket] using isStabilizerState_ketZero n
    | insert j S hj ih =>
      let A : Fin 1 ↪ Fin n := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
      have hflip : unitaryEquiv (place A Gate.not)
          (ket fun i : Fin n ↦ if i ∈ S then true else false) =
          ket fun i : Fin n ↦ if i ∈ insert j S then true else false := by
        let g1 : (Fin 1 → Bool) → Fin 1 → Bool := fun z _ ↦ !z 0
        have hg1 : Function.Involutive g1 := fun z ↦ by funext i; fin_cases i; simp [g1]
        have h := PlacedGate.eval_ofPerm_ket (n := n) (k := 1) (hg1.toPerm g1) A
          (fun i : Fin n ↦ if i ∈ S then true else false)
        change unitaryEquiv (place A Gate.not) _ = _ at h
        rw [h]
        congr 1
        funext i
        by_cases hij : i = j
        · subst hij
          have hwire := splitEquiv_symm_apply_wire A
            (hg1.toPerm g1 ((fun k ↦ if k ∈ S then true else false) ∘ A))
            (splitEquiv A (fun k ↦ if k ∈ S then true else false)).2 0
          change (splitEquiv A).symm _ i = _
          rw [show i = A 0 from rfl, hwire]
          change (!(if i ∈ S then true else false)) = if i ∈ insert i S then true else false
          simp [hj]
        · have hnot : ¬∃ k, A k = i := by rintro ⟨k, rfl⟩; exact hij rfl
          rw [splitEquiv_symm_apply_of_not A _ _ i hnot]
          simp [hij]
      rw [← hflip]
      exact ih.clifford_apply (place_not_mem_cliffordGroup A)
  have heq : x = fun i : Fin n ↦
      if i ∈ Finset.univ.filter (fun i ↦ x i = true) then true else false := by
    funext i
    cases hx : x i <;> simp [hx]
  rw [heq]
  exact hstep _

private theorem place_comp_place {k n N : ℕ} (e : Fin n ↪ Fin N) (A : Fin k ↪ Fin n) (U : Gate k) :
    place e (place A U) = place (A.trans e) U := by
  apply Subtype.ext
  ext y x
  rw [place_apply e (place A U), place_apply (A.trans e) U]
  by_cases h1 : ∀ j, (¬∃ i, e i = j) → y j = x j
  · rw [ite_eq_left h1, place_apply A U]
    have hiff : (∀ j, (¬∃ i, A i = j) → (y ∘ e) j = (x ∘ e) j) ↔
        (∀ j, (¬∃ i, (A.trans e) i = j) → y j = x j) := by
      constructor
      · intro h2 j hj
        by_cases hje : ∃ m, e m = j
        · rcases hje with ⟨m, rfl⟩
          exact h2 m fun ⟨i, hi⟩ ↦ hj ⟨i, by simp [hi]⟩
        · exact h1 j hje
      · intro h2 m hm
        exact h2 (e m) fun ⟨i, hi⟩ ↦ hm ⟨i, e.injective hi⟩
    rw [if_congr hiff rfl rfl]
    rfl
  · rw [ite_eq_right h1, ite_eq_right]
    intro h2
    apply h1
    intro j hj
    exact h2 j fun ⟨i, hi⟩ ↦ hj ⟨A i, hi⟩

/-- Embedding a Clifford unitary on `n` qubits into a larger register along `e : Fin n ↪ Fin N`. -/
theorem place_cliffordGroup_mem {n N : ℕ} (e : Fin n ↪ Fin N)
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    place e C ∈ cliffordGroup N := by
  rw [cliffordGroup_eq_closure] at hC
  refine Subgroup.closure_induction
    (p := fun (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) _ ↦ place e C ∈ cliffordGroup N)
    ?_ ?_ ?_ ?_ hC
  · intro U hU
    rcases (mem_cliffordGenerators_iff U).mp hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
    · rw [place_comp_place]; exact place_gateS_mem_cliffordGroup (A.trans e)
    · rw [place_comp_place]; exact place_gateH_mem_cliffordGroup (A.trans e)
    · rw [place_comp_place]; exact place_gateCX_mem_cliffordGroup (A.trans e)
  · rw [map_one]; exact (cliffordGroup N).one_mem
  · intro U V _ _ ihU ihV
    rw [map_mul]; exact (cliffordGroup N).mul_mem ihU ihV
  · intro U _ ihU
    rw [map_inv]; exact (cliffordGroup N).inv_mem ihU

/-- Embedding a `bwCliffordGroup n` unitary into `bwCliffordGroup N` along `e : Fin n ↪ Fin N`. -/
theorem place_bwCliffordGroup_mem {n N : ℕ} (e : Fin n ↪ Fin N)
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ bwCliffordGroup n) :
    place e C ∈ bwCliffordGroup N := by
  rw [bwCliffordGroup_eq_closure] at hC
  refine Subgroup.closure_induction
    (p := fun (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) _ ↦ place e C ∈ bwCliffordGroup N)
    ?_ ?_ ?_ ?_ hC
  · intro U hU
    rcases (mem_bwCliffordGenerators_iff U).mp hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
    · rw [place_comp_place]; exact place_gateS_mem_bwCliffordGroup (A.trans e)
    · rw [place_comp_place]; exact place_gateHTilde_mem_bwCliffordGroup (A.trans e)
    · rw [place_comp_place]; exact place_gateCX_mem_bwCliffordGroup (A.trans e)
  · rw [map_one]; exact (bwCliffordGroup N).one_mem
  · intro U V _ _ ihU ihV
    rw [map_mul]; exact (bwCliffordGroup N).mul_mem ihU ihV
  · intro U _ ihU
    rw [map_inv]; exact (bwCliffordGroup N).inv_mem ihU

/-- Tensor product of two stabilizer states is a stabilizer state. -/
theorem isStabilizerState_tensorState {n m : ℕ} {ψ : Qubits n} {φ : Qubits m}
    (hψ : IsStabilizerState ψ) (hφ : IsStabilizerState φ) :
    IsStabilizerState (tensorState ψ φ) := by
  rcases (isStabilizerState_iff ψ).mp hψ with ⟨C₁, hC₁, rfl⟩
  rcases (isStabilizerState_iff φ).mp hφ with ⟨C₂, hC₂, rfl⟩
  let e₁ : Fin n ↪ Fin (n + m) := Fin.castAddEmb m
  let e₂ : Fin m ↪ Fin (n + m) := Fin.natAddEmb n
  rw [isStabilizerState_iff]
  refine ⟨place e₁ C₁ * place e₂ C₂,
    (cliffordGroup (n + m)).mul_mem (place_cliffordGroup_mem e₁ hC₁)
      (place_cliffordGroup_mem e₂ hC₂), ?_⟩
  have hstep2 : unitaryEquiv (place e₂ C₂) (ketZero (n + m)) =
      tensorState (ketZero n) (unitaryEquiv C₂ (ketZero m)) := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, tensorState_apply]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · rw [place_apply]
      simp only [ketZero_eq_ket, ket_apply, ↓reduceIte, mul_one, unitaryEquiv_apply, mulVec,
        dotProduct]
      rw [Finset.sum_eq_single (fun _ ↦ false) (fun x _ hx ↦ by simp [hx]) (by simp)]
      simp only [↓reduceIte, mul_one]
      have hcond : (∀ j : Fin (n + m), (¬∃ i : Fin m, e₂ i = j) → y j = false) ↔
          (fun i : Fin n ↦ y (Fin.castAdd m i)) = fun _ ↦ false := by
        constructor
        · intro h
          funext i
          exact h (Fin.castAdd m i) fun ⟨k, hk⟩ ↦ by
            have := congrArg Fin.val hk
            simp [e₂] at this
            omega
        · intro h j hj
          exact Fin.addCases
            (motive := fun j ↦ (¬∃ i : Fin m, e₂ i = j) → y j = false)
            (fun i _ ↦ congrFun h i) (fun k hk ↦ absurd ⟨k, rfl⟩ hk) j hj
      rw [if_congr hcond rfl rfl]
      split_ifs with h
      · rw [one_mul]; rfl
      · rw [zero_mul]
    · intro x _ hx; simp [ketZero_eq_ket, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [unitaryEquiv_mul, hstep2]
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, tensorState_apply]
  rw [← (splitFinEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
  have hinner (a : Fin n → Bool) :
      (∑ b : Fin m → Bool,
        (place e₁ C₁).1 y ((splitFinEquiv n m).symm (a, b)) *
          (tensorState (ketZero n) (unitaryEquiv C₂ (ketZero m))).ofLp
            ((splitFinEquiv n m).symm (a, b))) =
      C₁.1 (fun i ↦ y (Fin.castAdd m i)) a * (ketZero n).ofLp a *
        (unitaryEquiv C₂ (ketZero m)).ofLp (fun j ↦ y (Fin.natAdd n j)) := by
    rw [Finset.sum_eq_single (fun j ↦ y (Fin.natAdd n j))]
    · rw [place_apply]
      have hcond : ∀ j : Fin (n + m), (¬∃ i : Fin n, e₁ i = j) →
          y j = (splitFinEquiv n m).symm (a, fun j ↦ y (Fin.natAdd n j)) j := by
        intro j hj
        exact Fin.addCases
          (motive := fun j ↦ (¬∃ i : Fin n, e₁ i = j) →
            y j = (splitFinEquiv n m).symm (a, fun j ↦ y (Fin.natAdd n j)) j)
          (fun i hi ↦ absurd ⟨i, rfl⟩ hi)
          (fun k _ ↦ by simp [splitFinEquiv_symm_apply, Fin.append_right]) j hj
      rw [ite_eq_left hcond, tensorState_apply]
      have ha : (fun i : Fin n ↦
          (splitFinEquiv n m).symm (a, fun j ↦ y (Fin.natAdd n j)) (Fin.castAdd m i)) = a := by
        funext i; simp [splitFinEquiv_symm_apply, Fin.append_left]
      have hb : (fun j : Fin m ↦
          (splitFinEquiv n m).symm (a, fun j ↦ y (Fin.natAdd n j)) (Fin.natAdd n j)) =
          fun j ↦ y (Fin.natAdd n j) := by
        funext j; simp [splitFinEquiv_symm_apply, Fin.append_right]
      have hcomp_y : y ∘ e₁ = fun i ↦ y (Fin.castAdd m i) := rfl
      have hcomp_x : (splitFinEquiv n m).symm (a, fun j ↦ y (Fin.natAdd n j)) ∘ e₁ = a := ha
      rw [hcomp_y, hcomp_x, ha, hb, mul_assoc]
    · intro b _ hb
      rw [place_apply, ite_eq_right]
      · rw [zero_mul]
      · intro hcond
        apply hb
        funext k
        have := hcond (Fin.natAdd n k) fun ⟨i, hi⟩ ↦ by
          have := congrArg Fin.val hi
          simp [e₁] at this
          omega
        simpa [splitFinEquiv_symm_apply, Fin.append_right] using this.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [← Finset.sum_mul]
  rfl

/-- `n`-fold tensor product of a family of `m`-qubit stabilizer states is a stabilizer state. -/
theorem isStabilizerState_piTensor {m n : ℕ} (s : Fin n → Qubits m)
    (hs : ∀ j, IsStabilizerState (s j)) :
    IsStabilizerState (WithLp.toLp 2 fun x : Fin (m * n) → Bool ↦
      ∏ j : Fin n, (s j).ofLp (fun i ↦ x (finProdFinEquiv (i, j)))) := by
  have hstep : ∀ (S : Finset (Fin n)),
      ∃ U ∈ cliffordGroup (m * n),
        (unitaryEquiv U (ketZero (m * n))).ofLp =
          fun x ↦ ∏ j : Fin n,
            (if j ∈ S then s j else ketZero m).ofLp (fun i ↦ x (finProdFinEquiv (i, j))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, (cliffordGroup (m * n)).one_mem, ?_⟩
      funext x
      simp only [unitaryEquiv_one, Finset.notMem_empty, ↓reduceIte, ketZero_eq_ket, ket_apply]
      by_cases hx : x = fun _ ↦ false
      · subst hx; simp
      · rw [ite_eq_right hx]
        have hex : ∃ idx, x idx = true := by
          by_contra h; push Not at h
          exact hx (funext fun idx ↦ by
            cases hk : x idx with
            | false => rfl
            | true => exact absurd hk (h idx))
        rcases hex with ⟨idx, hidx⟩
        obtain ⟨⟨i₀, j₀⟩, hkj⟩ := finProdFinEquiv.surjective idx
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [ite_eq_right]
        intro h0; have := congrFun h0 i₀; rw [hkj, hidx] at this; simp at this
    | insert j₀ S hj₀ ih =>
      rcases ih with ⟨U, hU, hU_eq⟩
      rcases (isStabilizerState_iff (s j₀)).mp (hs j₀) with ⟨C, hC, hC_eq⟩
      let emb : Fin m ↪ Fin (m * n) :=
        ⟨fun i ↦ finProdFinEquiv (i, j₀), fun a b hab ↦
          (Prod.mk.inj (finProdFinEquiv.injective hab)).1⟩
      refine ⟨place emb C * U,
        (cliffordGroup (m * n)).mul_mem (place_cliffordGroup_mem emb hC) hU, ?_⟩
      funext y
      rw [unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct]
      let lift (b : Fin m → Bool) : Fin (m * n) → Bool :=
        fun l ↦ if (finProdFinEquiv.symm l).2 = j₀ then b (finProdFinEquiv.symm l).1 else y l
      have hemb (i : Fin m) : emb i = finProdFinEquiv (i, j₀) := rfl
      have hlift_emb (b : Fin m → Bool) (i : Fin m) : lift b (emb i) = b i := by
        simp only [lift, hemb, Equiv.symm_apply_apply, ↓reduceIte]
      have hlift_off (b : Fin m → Bool) (l : Fin (m * n)) (hl : ¬∃ i, emb i = l) :
          y l = lift b l := by
        simp only [lift]
        rw [ite_eq_right]
        intro h2
        refine hl ⟨(finProdFinEquiv.symm l).1, ?_⟩
        rw [hemb, ← h2, Prod.mk.eta, Equiv.apply_symm_apply]
      have hlift_inj : Function.Injective lift := fun b₁ b₂ h ↦ funext fun i ↦ by
        rw [← hlift_emb b₁ i, ← hlift_emb b₂ i, h]
      have hsum_img :
          (∑ x : Fin (m * n) → Bool,
            (place emb C).1 y x * (unitaryEquiv U (ketZero (m * n))).ofLp x) =
          ∑ b : Fin m → Bool,
            C.1 (y ∘ emb) b * (unitaryEquiv U (ketZero (m * n))).ofLp (lift b) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
        · rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ hlift_inj h)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [place_apply emb C, ite_eq_left (hlift_off b)]
          have hcomp : lift b ∘ emb = b := funext (hlift_emb b)
          rw [hcomp]
        · intro x _ hx
          rw [place_apply emb C, ite_eq_right, zero_mul]
          intro hcond
          apply hx
          rw [Finset.mem_image]
          refine ⟨x ∘ emb, Finset.mem_univ _, ?_⟩
          funext l
          simp only [lift]
          by_cases h2 : (finProdFinEquiv.symm l).2 = j₀
          · rw [ite_eq_left h2]
            change x (finProdFinEquiv ((finProdFinEquiv.symm l).1, j₀)) = x l
            rw [← h2, Prod.mk.eta, Equiv.apply_symm_apply]
          · rw [ite_eq_right h2]
            exact hcond l fun ⟨i, hi⟩ ↦ h2 (by rw [← hi, hemb, Equiv.symm_apply_apply])
      rw [hsum_img]
      have hterm (b : Fin m → Bool) :
          C.1 (y ∘ emb) b * (unitaryEquiv U (ketZero (m * n))).ofLp (lift b) =
          (C.1 (y ∘ emb) b * (ketZero m).ofLp b) *
            ∏ j ∈ Finset.univ.erase j₀,
              (if j ∈ S then s j else ketZero m).ofLp (fun i ↦ y (finProdFinEquiv (i, j))) := by
        have hUb := congrFun hU_eq (lift b)
        rw [hUb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), ite_eq_right hj₀]
        have hcomp : (fun i ↦ lift b (finProdFinEquiv (i, j₀))) = b := funext (hlift_emb b)
        rw [hcomp, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have harg : (fun i ↦ lift b (finProdFinEquiv (i, j))) =
            fun i ↦ y (finProdFinEquiv (i, j)) := by
          funext i
          simp only [lift, Equiv.symm_apply_apply, ite_eq_right hne]
        rw [harg]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ite_eq_left (Finset.mem_insert_self j₀ S), hC_eq]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [hne]
  rcases hstep Finset.univ with ⟨U, hU, hU_eq⟩
  rw [isStabilizerState_iff]
  refine ⟨U, hU, ?_⟩
  ext x
  simpa using (congrFun hU_eq x).symm

/-- `n`-fold tensor power of a stabilizer state is a stabilizer state. -/
theorem isStabilizerState_tensorPower {m : ℕ} {ψ : Qubits m} (hψ : IsStabilizerState ψ) (n : ℕ) :
    IsStabilizerState (tensorPower ψ n) := by
  have heq : tensorPower ψ n = WithLp.toLp 2 fun x : Fin (m * n) → Bool ↦
      ∏ j : Fin n, ψ.ofLp (fun i ↦ x (finProdFinEquiv (i, j))) := by
    ext x; exact tensorPower_apply ψ n x
  rw [heq]
  exact isStabilizerState_piTensor (fun _ ↦ ψ) (fun _ ↦ hψ)

/-- `n`-fold tensor power of a single-qubit stabilizer state is a stabilizer state. -/
theorem isStabilizerState_tensorPow1 {ψ : Qubits 1} (hψ : IsStabilizerState ψ) (n : ℕ) :
    IsStabilizerState (tensorPow1 ψ n) := by
  have h := isStabilizerState_tensorPower hψ n
  rcases (isStabilizerState_iff _).mp h with ⟨U, hU, hU_eq⟩
  let e : Fin (1 * n) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  rw [isStabilizerState_iff]
  refine ⟨place e U, place_cliffordGroup_mem e hU, ?_⟩
  ext x
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hsum : (∑ z : Fin n → Bool, (place e U).1 x z * (ketZero n).ofLp z) =
      (unitaryEquiv U (ketZero (1 * n))).ofLp (x ∘ e) := by
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun z _ hz ↦ by simp [ketZero_eq_ket, hz]) (by simp)]
    rw [place_apply, ite_eq_left (fun j hj ↦ absurd ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩ hj)]
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (fun _ ↦ false)
      (fun z _ hz ↦ by simp [ketZero_eq_ket, hz]) (by simp)]
    simp [ketZero_eq_ket]
  rw [hsum, ← hU_eq, tensorPower_apply, tensorPow1_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have he_val (k : Fin (1 * n)) : (e k).1 = k.1 := rfl
  have harg : (fun _ : Fin 1 ↦ x j) = fun i : Fin 1 ↦ (x ∘ e) (finProdFinEquiv (i, j)) := by
    funext i
    rw [Fin.eq_zero i]
    exact congrArg x (Fin.ext (by simp [he_val, finProdFinEquiv]))
  rw [harg]

/-- Every `n`-qubit state decomposes as a linear combination of the `2^n` computational basis
stabilizer states. -/
theorem hasStabilizerDecomp_two_pow {n : ℕ} (ψ : Qubits n) : HasStabilizerDecomp ψ (2 ^ n) := by
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  rw [hasStabilizerDecomp_iff]
  refine ⟨fun i ↦ ket (e i), fun i ↦ ψ.ofLp (e i), fun i ↦ isStabilizerState_ket (e i), ?_⟩
  rw [Fintype.sum_equiv e (fun i ↦ ψ.ofLp (e i) • ket (e i)) (fun x ↦ ψ.ofLp x • ket x)
    (fun _ ↦ rfl), sum_smul_ket]

theorem stabilizerRank_le_two_pow {n : ℕ} (ψ : Qubits n) : stabilizerRank ψ ≤ 2 ^ n :=
  stabilizerRank_le_of_hasStabilizerDecomp (hasStabilizerDecomp_two_pow ψ)

theorem hasStabilizerDecomp_stabilizerRank {n : ℕ} (ψ : Qubits n) :
    HasStabilizerDecomp ψ (stabilizerRank ψ) :=
  hasStabilizerDecomp_stabilizerRank_of_nonempty ⟨2 ^ n, hasStabilizerDecomp_two_pow ψ⟩

theorem stabilizerRank_pos {n : ℕ} {ψ : Qubits n} (hψ : ψ ≠ 0) : 0 < stabilizerRank ψ := by
  by_contra h
  have h0 : stabilizerRank ψ = 0 := by omega
  rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank ψ) with
    ⟨s, c, -, hsum⟩
  have : IsEmpty (Fin (stabilizerRank ψ)) := ⟨fun i ↦ Nat.not_lt_zero i.1 (h0 ▸ i.2)⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact hψ hsum

theorem stabilizerRank_eq_one_of_isStabilizerState {n : ℕ} {ψ : Qubits n}
    (hψ : IsStabilizerState ψ) : stabilizerRank ψ = 1 := by
  have hle : stabilizerRank ψ ≤ 1 := stabilizerRank_le_of_hasStabilizerDecomp
    ((hasStabilizerDecomp_iff _ _).mpr ⟨fun _ ↦ ψ, fun _ ↦ 1, fun _ ↦ hψ, by simp⟩)
  have hpos : 0 < stabilizerRank ψ := stabilizerRank_pos (by
    intro h0; have := hψ.norm_eq_one; simp [h0] at this)
  omega

theorem stabilizerRank_smul {n : ℕ} {ψ : Qubits n} {c : ℂ} (hc : c ≠ 0) :
    stabilizerRank (c • ψ) = stabilizerRank ψ := by
  have hle (u : Qubits n) (a : ℂ) : stabilizerRank (a • u) ≤ stabilizerRank u := by
    rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank u) with
      ⟨s, coeff, hs, hu⟩
    refine stabilizerRank_le_of_hasStabilizerDecomp ((hasStabilizerDecomp_iff _ _).mpr
      ⟨s, fun i ↦ a * coeff i, hs, ?_⟩)
    conv_lhs => rw [hu]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_smul a (coeff i) (s i)
  refine le_antisymm (hle ψ c) ?_
  have h2 := hle (c • ψ) c⁻¹
  rwa [inv_smul_smul₀ hc] at h2

theorem stabilizerRank_clifford {n : ℕ} {C : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hC : C ∈ cliffordGroup n) (ψ : Qubits n) :
    stabilizerRank (unitaryEquiv C ψ) = stabilizerRank ψ := by
  have hle (D : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hD : D ∈ cliffordGroup n) (u : Qubits n) :
      stabilizerRank (unitaryEquiv D u) ≤ stabilizerRank u := by
    rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank u) with
      ⟨s, c, hs, hu⟩
    refine stabilizerRank_le_of_hasStabilizerDecomp ((hasStabilizerDecomp_iff _ _).mpr
      ⟨fun i ↦ unitaryEquiv D (s i), c, fun i ↦ (hs i).clifford_apply hD, ?_⟩)
    conv_lhs => rw [hu]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  refine le_antisymm (hle C hC ψ) ?_
  have h2 := hle C⁻¹ ((cliffordGroup n).inv_mem hC) (unitaryEquiv C ψ)
  rwa [← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one] at h2

theorem stabilizerRank_add_le {n : ℕ} (ψ φ : Qubits n) :
    stabilizerRank (ψ + φ) ≤ stabilizerRank ψ + stabilizerRank φ := by
  rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank ψ) with
    ⟨s₁, c₁, hs₁, hψ⟩
  rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank φ) with
    ⟨s₂, c₂, hs₂, hφ⟩
  refine stabilizerRank_le_of_hasStabilizerDecomp ((hasStabilizerDecomp_iff _ _).mpr
    ⟨Fin.append s₁ s₂, Fin.append c₁ c₂,
      fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using hs₁ a)
        (fun b ↦ by simpa [Fin.append_right] using hs₂ b) i, ?_⟩)
  rw [Fin.sum_univ_add]
  conv_lhs => rw [hψ, hφ]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left, Fin.append_right]

theorem stabilizerRank_tensorState_le {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) :
    stabilizerRank (tensorState ψ φ) ≤ stabilizerRank ψ * stabilizerRank φ := by
  rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank ψ) with
    ⟨s₁, c₁, hs₁, hψ⟩
  rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank φ) with
    ⟨s₂, c₂, hs₂, hφ⟩
  let e := finProdFinEquiv (m := stabilizerRank ψ) (n := stabilizerRank φ)
  refine stabilizerRank_le_of_hasStabilizerDecomp ((hasStabilizerDecomp_iff _ _).mpr
    ⟨fun k ↦ tensorState (s₁ (e.symm k).1) (s₂ (e.symm k).2),
     fun k ↦ c₁ (e.symm k).1 * c₂ (e.symm k).2,
     fun k ↦ isStabilizerState_tensorState (hs₁ _) (hs₂ _), ?_⟩)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  ext x
  simp only [tensorState_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  conv_lhs => rw [hψ, hφ]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem stabilizerRank_tensorPower_le {m : ℕ} (ψ : Qubits m) (n : ℕ) :
    stabilizerRank (tensorPower ψ n) ≤ stabilizerRank ψ ^ n := by
  rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank ψ) with
    ⟨s, c, hs, hψ⟩
  let k := stabilizerRank ψ
  let e : (Fin n → Fin k) ≃ Fin (k ^ n) := Fintype.equivFinOfCardEq (by simp)
  refine stabilizerRank_le_of_hasStabilizerDecomp ((hasStabilizerDecomp_iff _ _).mpr
    ⟨fun idx ↦ WithLp.toLp 2 fun x : Fin (m * n) → Bool ↦
        ∏ j : Fin n, (s (e.symm idx j)).ofLp (fun i ↦ x (finProdFinEquiv (i, j))),
     fun idx ↦ ∏ j : Fin n, c (e.symm idx j),
     fun idx ↦ isStabilizerState_piTensor (fun j ↦ s (e.symm idx j)) (fun j ↦ hs _), ?_⟩)
  rw [← e.sum_comp]
  ext x
  simp only [tensorPower_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  conv_lhs => rw [hψ]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- Any minimal-size stabilizer decomposition consists of `ℂ`-linearly independent stabilizer
states (used in Section 3, `main.tex:476`). -/
theorem exists_linearIndependent_stabilizerDecomp {n : ℕ} (ψ : Qubits n) :
    ∃ (s : Fin (stabilizerRank ψ) → Qubits n) (c : Fin (stabilizerRank ψ) → ℂ),
      (∀ i, IsStabilizerState (s i)) ∧ LinearIndependent ℂ s ∧ ψ = ∑ i, c i • s i := by
  classical
  rcases (hasStabilizerDecomp_iff _ _).mp (hasStabilizerDecomp_stabilizerRank ψ) with
    ⟨s, c, hs, hψ⟩
  refine ⟨s, c, hs, ?_, hψ⟩
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨g, hgsum, i₀, hgi₀⟩
  have hpos : 0 < stabilizerRank ψ := Nat.pos_of_ne_zero (by
    intro h0; exact Fin.elim0 (h0 ▸ i₀))
  obtain ⟨k, hk⟩ : ∃ k, stabilizerRank ψ = k + 1 := ⟨stabilizerRank ψ - 1, by omega⟩
  let s' : Fin (k + 1) → Qubits n := s ∘ finCongr hk.symm
  let c' : Fin (k + 1) → ℂ := c ∘ finCongr hk.symm
  let g' : Fin (k + 1) → ℂ := g ∘ finCongr hk.symm
  let j₀ : Fin (k + 1) := finCongr hk i₀
  have hgj₀ : g' j₀ ≠ 0 := by simpa [g', j₀] using hgi₀
  have hsum_g' : ∑ j : Fin (k + 1), g' j • s' j = 0 := by
    rw [← (finCongr hk).sum_comp]
    simpa [g', s'] using hgsum
  have hsum_c' : ψ = ∑ j : Fin (k + 1), c' j • s' j := by
    rw [hψ, ← (finCongr hk).sum_comp]
    simp [c', s']
  have hsj₀ : s' j₀ = ∑ j : Fin k, (-(g' (j₀.succAbove j) / g' j₀)) • s' (j₀.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ j₀] at hsum_g'
    have h1 : g' j₀ • s' j₀ = -∑ j : Fin k, g' (j₀.succAbove j) • s' (j₀.succAbove j) :=
      eq_neg_of_add_eq_zero_left hsum_g'
    calc s' j₀ = (g' j₀)⁻¹ • (g' j₀ • s' j₀) := by rw [inv_smul_smul₀ hgj₀]
      _ = (g' j₀)⁻¹ • (-∑ j : Fin k, g' (j₀.succAbove j) • s' (j₀.succAbove j)) := by rw [h1]
      _ = ∑ j : Fin k, (-(g' (j₀.succAbove j) / g' j₀)) • s' (j₀.succAbove j) := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, ← neg_smul]
        congr 1
        ring
  have hψ_k : HasStabilizerDecomp ψ k := by
    rw [hasStabilizerDecomp_iff]
    refine ⟨fun j ↦ s' (j₀.succAbove j),
      fun j ↦ c' (j₀.succAbove j) - c' j₀ * (g' (j₀.succAbove j) / g' j₀),
      fun j ↦ hs _, ?_⟩
    rw [hsum_c', Fin.sum_univ_succAbove _ j₀, hsj₀, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hle : stabilizerRank ψ ≤ k := stabilizerRank_le_of_hasStabilizerDecomp hψ_k
  omega

end Papers.arxiv_2503_04101

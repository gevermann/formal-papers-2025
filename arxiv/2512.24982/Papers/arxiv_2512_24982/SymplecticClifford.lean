module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Bruhat Canonical Form and Eighth-Root Global Phase for Clifford Circuits

This module provides a self-contained proof of the Clifford canonical decomposition used in
Theorem 5 (`thm:ctrlclifford`) of Isaac H. Kim and Tuomas Laakkonen, *"Any Clifford+T circuit can
be controlled with constant T-depth overhead"* (`arXiv:2512.24982`):

- Binary symplectic matrices `SymplecticMat n` over `ZMod 2` and the symplectic action of any
  Clifford circuit (`clifford_symplectic_action`).
- Top-left invertibility via a single Hadamard subset (`exists_hadamard_invertible_topLeft`).
- Congruence of alternating binary matrices to disjoint `CZ` matchings (`alternating_congruence`).
- Schur's lemma on computational-basis Pauli operators (`scalar_of_commute_pauliXZ`).
- Exact eighth-root-of-unity global phase theorem (`clifford_global_phase_eighth_root`): every
  scalar Clifford matrix `λ • 1` has `λ = exp(i π / 4)^r` for some `r : Fin 8`.
- Full canonical decomposition `clifford_canonical_form`: every `n`-qubit Clifford circuit equals
  `(exp(i π / 4)^r • 1) * pauliXZ a b * H_J * S_{d₁} * U_{L₁}⁻¹ * CZ_{p₁} * U_{L₁} * U_{A'} *
    H^{\otimes n} * S_{d₂} * U_{L₂}⁻¹ * CZ_{p₂} * U_{L₂} * H^{\otimes n}`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Pauli-XZ operators and Schur's lemma -/

/-- Unitary Pauli string `X^x Z^z` on `n` qubits: `(pauliXZ x z) y w = (-1)^{z · w}` if
`y = w + x` (over `ZMod 2`), else `0`. -/
noncomputable def pauliXZ {n : ℕ} (x z : Fin n → ZMod 2) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.of fun y w ↦
      if vecBoolToZMod2 y = vecBoolToZMod2 w + x then
        (-1 : ℂ) ^ (∑ i : Fin n, z i * vecBoolToZMod2 w i).val
      else 0,
   by
     rw [Matrix.mem_unitaryGroup_iff]
     ext y w
     rw [Matrix.mul_apply, Matrix.one_apply]
     let u : Fin n → Bool := vecBoolToZMod2.symm (vecBoolToZMod2 w + x)
     have hu_eq : ∀ v : Fin n → Bool, (vecBoolToZMod2 w = vecBoolToZMod2 v + x) ↔ v = u := by
       intro v
       constructor
       · intro h
         apply vecBoolToZMod2.injective
         simp only [u, Equiv.apply_symm_apply]
         have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
         funext i
         have hi : vecBoolToZMod2 w i = vecBoolToZMod2 v i + x i := congrFun h i
         calc vecBoolToZMod2 v i = vecBoolToZMod2 v i + (x i + x i) := by rw [h2, add_zero]
           _ = (vecBoolToZMod2 v i + x i) + x i := by ring
           _ = vecBoolToZMod2 w i + x i := by rw [← hi]
       · intro h; subst h; simp only [u, Equiv.apply_symm_apply]
         funext i; have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
         calc vecBoolToZMod2 w i = vecBoolToZMod2 w i + (x i + x i) := by rw [h2, add_zero]
           _ = (vecBoolToZMod2 w i + x i) + x i := by ring
     rw [Finset.sum_eq_single u]
     · simp only [Matrix.star_apply, Matrix.of_apply, (hu_eq u).mpr rfl, ↓reduceIte]
       have hyw : (vecBoolToZMod2 y = vecBoolToZMod2 u + x) ↔ y = w := by
         have hux : vecBoolToZMod2 u + x = vecBoolToZMod2 w := ((hu_eq u).mpr rfl).symm
         rw [hux, vecBoolToZMod2.injective.eq_iff]
       rw [if_congr hyw rfl rfl]
       by_cases h : y = w
       · subst h; simp only [↓reduceIte]
         have hconj : star ((-1 : ℂ) ^ (∑ i : Fin n, z i * vecBoolToZMod2 u i).val) =
             (-1 : ℂ) ^ (∑ i : Fin n, z i * vecBoolToZMod2 u i).val := by simp
         rw [hconj, ← pow_add, ← two_mul, pow_mul]; norm_num
       · simp [h]
     · intro v _ hv
       simp only [Matrix.star_apply, Matrix.of_apply, (hu_eq v).not.mpr hv, ↓reduceIte,
         star_zero, mul_zero]
     · intro h; exact absurd (Finset.mem_univ u) h⟩

theorem pauliXZ_apply {n : ℕ} (x z : Fin n → ZMod 2) (y w : Fin n → Bool) :
    (pauliXZ x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y w =
      if vecBoolToZMod2 y = vecBoolToZMod2 w + x then
        (-1 : ℂ) ^ (∑ i : Fin n, z i * vecBoolToZMod2 w i).val
      else 0 := by rfl

theorem zmod2_neg_one_pow_add' (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h2 : (2 : ZMod 2).val = 0 := rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [h0, h1, h2]

theorem pauliXZ_mul {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → ZMod 2) :
    (pauliXZ x₁ z₁ * pauliXZ x₂ z₂ : unitaryGroup (Fin n → Bool) ℂ).1 =
      ((-1 : ℂ) ^ (∑ i : Fin n, z₁ i * x₂ i).val) • (pauliXZ (x₁ + x₂) (z₁ + z₂)).1 := by
  ext y w
  rw [Submonoid.coe_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliXZ_apply]
  let u : Fin n → Bool := vecBoolToZMod2.symm (vecBoolToZMod2 w + x₂)
  rw [Finset.sum_eq_single u]
  · simp only [pauliXZ_apply, u, Equiv.apply_symm_apply, ↓reduceIte]
    have hadd : vecBoolToZMod2 w + x₂ + x₁ = vecBoolToZMod2 w + (x₁ + x₂) := by abel
    rw [hadd]
    by_cases hy : vecBoolToZMod2 y = vecBoolToZMod2 w + (x₁ + x₂)
    · rw [ite_eq_left hy, ite_eq_left hy, ← zmod2_neg_one_pow_add', ← zmod2_neg_one_pow_add']
      congr 2
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply]; ring
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul, mul_zero]
  · intro v _ hv
    have hne : vecBoolToZMod2 v ≠ vecBoolToZMod2 w + x₂ := fun h ↦
      hv (vecBoolToZMod2.injective (by simpa [u] using h))
    rw [pauliXZ_apply, pauliXZ_apply, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ u) h

theorem pauliXZ_zero {n : ℕ} : pauliXZ (0 : Fin n → ZMod 2) 0 = 1 := by
  apply Subtype.ext; ext y w
  rw [pauliXZ_apply, OneMemClass.coe_one, Matrix.one_apply]
  simp [add_zero, vecBoolToZMod2.injective.eq_iff]

/-- Single-qubit `X` on qubit `q` equals `pauliXZ (Pi.single q 1) 0`. -/
theorem pauliXZ_singleX {n : ℕ} (q : Fin n) :
    pauliXZ (Pi.single q 1) 0 = place (wire1 q) Gate.not := by
  apply Subtype.ext; ext y w
  rw [pauliXZ_apply, place_apply, Gate.not_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero]
  have hiff : vecBoolToZMod2 y = vecBoolToZMod2 w + Pi.single q 1 ↔
      ((∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = w j) ∧
        y ∘ wire1 q = fun _ ↦ !(w ∘ wire1 q) 0) := by
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjq : j ≠ q := fun heq ↦ hj ⟨0, by simp [wire1_apply, heq]⟩
        have h1 := congrFun h j
        simp only [Pi.add_apply, Pi.single_eq_of_ne hjq, add_zero] at h1
        exact boolToZMod2.injective h1
      · have hq := congrFun h q
        simp only [Pi.add_apply, Pi.single_eq_same] at hq
        change y q = !w q
        change boolToZMod2 (y q) = boolToZMod2 (w q) + 1 at hq
        cases hyq : y q <;> cases hwq : w q <;> simp [hyq, hwq] at hq ⊢
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjq : j = q
      · subst hjq
        have h1 : y j = !w j := by simpa [Function.comp_apply, wire1_apply] using congrFun hon 0
        simp only [Pi.add_apply, Pi.single_eq_same]
        change boolToZMod2 (y j) = boolToZMod2 (w j) + 1
        rw [h1]; cases w j <;> decide
      · have h1 := hoff j (by rintro ⟨i, hi⟩; exact hjq (by simpa [wire1_apply] using hi.symm))
        simp [Pi.add_apply, Pi.single_eq_of_ne hjq, h1]
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Single-qubit `Z` on qubit `q` equals `pauliXZ 0 (Pi.single q 1)`. -/
theorem pauliXZ_singleZ {n : ℕ} (q : Fin n) :
    pauliXZ 0 (Pi.single q 1) = place (wire1 q) Gate.pauliZ := by
  apply Subtype.ext; ext y w
  rw [pauliXZ_apply, place_apply, Gate.pauliZ_apply]
  have hsum : (∑ i : Fin n, (Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) i * vecBoolToZMod2 w i) =
      vecBoolToZMod2 w q := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hiff : vecBoolToZMod2 y = vecBoolToZMod2 w + 0 ↔ y = w := by
    simp [add_zero, vecBoolToZMod2.injective.eq_iff]
  rw [if_congr hiff rfl rfl, hsum]
  by_cases hyw : y = w
  · subst hyw
    simp only [↓reduceIte, Function.comp_apply, wire1_apply, implies_true]
    change (-1 : ℂ) ^ (boolToZMod2 (y q)).val = if y q then -1 else 1
    have h1 : (1 : ZMod 2).val = 1 := rfl
    cases y q <;> simp [h1]
  · rw [ite_eq_right hyw]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = w j
    · rw [ite_eq_left hoff]
      have hne : (y ∘ wire1 q) 0 ≠ (w ∘ wire1 q) 0 := fun hcomp ↦ by
        apply hyw; funext j
        by_cases hjq : j = q
        · subst hjq; simpa [wire1_apply] using hcomp
        · exact hoff j (by rintro ⟨i, hi⟩; exact hjq (by simpa [wire1_apply] using hi.symm))
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

/-- Schur's lemma on the Pauli basis: any matrix commuting with all `X_q` and `Z_q` is scalar. -/
theorem scalar_of_commute_pauliXZ {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hX : ∀ q : Fin n, M * (pauliXZ (Pi.single q 1) 0).1 = (pauliXZ (Pi.single q 1) 0).1 * M)
    (hZ : ∀ q : Fin n, M * (pauliXZ 0 (Pi.single q 1)).1 = (pauliXZ 0 (Pi.single q 1)).1 * M) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  -- Commuting with every `Z_q` forces `M` to be diagonal.
  have hdiag : ∀ y w : Fin n → Bool, y ≠ w → M y w = 0 := by
    intro y w hyw
    have hex : ∃ q : Fin n, y q ≠ w q := by
      by_contra hall; push Not at hall; exact hyw (funext hall)
    obtain ⟨q, hq⟩ := hex
    have hEq := congrFun (congrFun (hZ q) y) w
    simp only [Matrix.mul_apply, pauliXZ_apply, add_zero, vecBoolToZMod2.injective.eq_iff] at hEq
    have hsum (u : Fin n → Bool) :
        (∑ i : Fin n, (Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) i * vecBoolToZMod2 u i) =
          vecBoolToZMod2 u q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [Finset.sum_eq_single w (fun v _ hv ↦ by simp [hv]) (fun h ↦ absurd (Finset.mem_univ w) h),
      Finset.sum_eq_single y (fun v _ hv ↦ by simp [Ne.symm hv])
        (fun h ↦ absurd (Finset.mem_univ y) h)] at hEq
    simp only [↓reduceIte, hsum] at hEq
    change M y w * (-1 : ℂ) ^ (boolToZMod2 (w q)).val =
      (-1 : ℂ) ^ (boolToZMod2 (y q)).val * M y w at hEq
    have ht : (boolToZMod2 true).val = 1 := rfl
    have hf : (boolToZMod2 false).val = 0 := rfl
    cases hyq : y q <;> cases hwq : w q
    · exact absurd (hyq.trans hwq.symm) hq
    · simp only [hyq, hwq, ht, hf, pow_one, pow_zero, mul_neg, mul_one, one_mul] at hEq
      have h2 : (2 : ℂ) * M y w = 0 := by linear_combination -hEq
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · simp only [hyq, hwq, ht, hf, pow_one, pow_zero, mul_one, one_mul, neg_mul] at hEq
      have h2 : (2 : ℂ) * M y w = 0 := by linear_combination hEq
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · exact absurd (hyq.trans hwq.symm) hq
  -- Commuting with every `X_q` forces all diagonal entries equal.
  have hflip : ∀ (q : Fin n) (x : Fin n → Bool),
      M (Function.update x q (!x q)) (Function.update x q (!x q)) = M x x := by
    intro q x
    let x' := Function.update x q (!x q)
    have hEq := congrFun (congrFun (hX q) x') x
    rw [pauliXZ_singleX] at hEq
    have hnot : ∀ u v : Fin n → Bool,
        (place (wire1 q) Gate.not).1 u v = if u = Function.update v q (!v q) then 1 else 0 := by
      intro u v
      rw [← pauliXZ_singleX, pauliXZ_apply]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero]
      have hiff : vecBoolToZMod2 u = vecBoolToZMod2 v + Pi.single q 1 ↔
          u = Function.update v q (!v q) := by
        constructor
        · intro h; funext j; by_cases hjq : j = q
          · subst hjq; simp only [Function.update_self]
            have h1 := congrFun h j
            simp only [Pi.add_apply, Pi.single_eq_same, vecBoolToZMod2_apply] at h1
            cases hu : u j <;> cases hv : v j <;> simp [hu, hv] at h1 ⊢
          · rw [Function.update_of_ne hjq]
            have h1 := congrFun h j
            simp only [Pi.add_apply, Pi.single_eq_of_ne hjq, add_zero] at h1
            exact boolToZMod2.injective h1
        · intro h; subst h; funext j; by_cases hjq : j = q
          · subst hjq; simp only [Pi.add_apply, Pi.single_eq_same]
            change boolToZMod2 (Function.update v j (!v j) j) = boolToZMod2 (v j) + 1
            rw [Function.update_self]; cases v j <;> decide
          · simp [Function.update_of_ne hjq, Pi.single_eq_of_ne hjq]
      exact if_congr hiff rfl rfl
    simp only [Matrix.mul_apply, hnot] at hEq
    have hL : ∑ v : Fin n → Bool, M x' v * (if v = Function.update x q (!x q) then 1 else 0) =
        M x' x' := by
      rw [Finset.sum_eq_single x']
      · simp [x']
      · intro v _ hv; simp [x', hv]
      · intro h; exact absurd (Finset.mem_univ x') h
    have hR : ∑ v : Fin n → Bool, (if x' = Function.update v q (!v q) then 1 else 0) * M v x =
        M x x := by
      rw [Finset.sum_eq_single x]
      · simp [x']
      · intro v _ hv
        have hne : x' ≠ Function.update v q (!v q) := by
          intro h; apply hv; funext j; by_cases hjq : j = q
          · subst hjq
            have h1 := congrFun h j
            simp only [x', Function.update_self] at h1
            cases hxj : x j <;> cases hvj : v j <;> simp [hxj, hvj] at h1 ⊢
          · have h1 := congrFun h j
            simp only [x', Function.update_of_ne hjq] at h1; exact h1.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hL, hR] at hEq
    exact hEq
  have hconst : ∀ x : Fin n → Bool, M x x = M (fun _ ↦ false) (fun _ ↦ false) := by
    have hstep : ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool),
        (∀ i : Fin n, k ≤ i.1 → x i = false) → M x x = M (fun _ ↦ false) (fun _ ↦ false) := by
      intro k
      induction k with
      | zero =>
        intro _ x hx
        have hxeq : x = fun _ ↦ false := funext fun i ↦ hx i (Nat.zero_le _)
        rw [hxeq]
      | succ k ih =>
        intro hk x hx
        let q : Fin n := ⟨k, hk⟩
        cases hxq : x q
        · exact ih (Nat.le_of_succ_le hk) x fun i hi ↦ by
            by_cases hik : i.1 = k
            · have hiq : i = q := Fin.ext hik; rw [hiq, hxq]
            · exact hx i (by omega)
        · rw [← hflip q x]
          refine ih (Nat.le_of_succ_le hk) (Function.update x q (!x q)) fun i hi ↦ ?_
          by_cases hik : i.1 = k
          · have hiq : i = q := Fin.ext hik; rw [hiq, Function.update_self, hxq]; rfl
          · rw [Function.update_of_ne (fun h ↦ hik (congrArg Fin.val h))]
            exact hx i (by omega)
    intro x; exact hstep n le_rfl x (fun i hi ↦ absurd hi (not_le_of_gt i.2))
  refine ⟨M (fun _ ↦ false) (fun _ ↦ false), ?_⟩
  ext y w
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hyw : y = w
  · subst hyw; simp [hconst y]
  · simp [hyw, hdiag y w hyw]

/-! ### Binary symplectic matrices `Sp(2n, ZMod 2)` and Clifford action -/

/-- A `2n × 2n` binary symplectic matrix in block form `[[A, B], [E, D]]` over `ZMod 2`. -/
@[ext]
structure SymplecticMat (n : ℕ) where
  /-- Upper-left `n × n` `X`-to-`X` block of the binary symplectic matrix. -/
  A : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Upper-right `n × n` `Z`-to-`X` block of the binary symplectic matrix. -/
  B : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Lower-left `n × n` `X`-to-`Z` block of the binary symplectic matrix. -/
  E : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Lower-right `n × n` `Z`-to-`Z` block of the binary symplectic matrix. -/
  D : Matrix (Fin n) (Fin n) (ZMod 2)
  sym_AE : (A.transpose * E).transpose = A.transpose * E
  sym_BD : (B.transpose * D).transpose = B.transpose * D
  sym_AB : (A * B.transpose).transpose = A * B.transpose
  sym_ED : (E * D.transpose).transpose = E * D.transpose
  orth_col : A.transpose * D + E.transpose * B = 1
  orth_row : A * D.transpose + B * E.transpose = 1

namespace SymplecticMat

/-- Left multiplication of `SymplecticMat n` by a Hadamard layer on subset `J`. -/
def mulHadamardLeft {n : ℕ} (J : Finset (Fin n)) (M : SymplecticMat n) : SymplecticMat n where
  A := Matrix.of fun i j ↦ if i ∈ J then M.E i j else M.A i j
  B := Matrix.of fun i j ↦ if i ∈ J then M.D i j else M.B i j
  E := Matrix.of fun i j ↦ if i ∈ J then M.A i j else M.E i j
  D := Matrix.of fun i j ↦ if i ∈ J then M.B i j else M.D i j
  sym_AE := by
    ext j k
    have hAE := congrFun (congrFun M.sym_AE j) k
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply] at hAE ⊢
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have hself : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    apply hself
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin n,
        (if i ∈ J then M.E i k else M.A i k) * (if i ∈ J then M.A i j else M.E i j) +
        (if i ∈ J then M.E i j else M.A i j) * (if i ∈ J then M.A i k else M.E i k) =
        M.A i k * M.E i j + M.A i j * M.E i k := by
      intro i
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte]; ring
      · simp only [hi, ↓reduceIte]
    simp_rw [hterm, Finset.sum_add_distrib, hAE, h2]
  sym_BD := by
    ext j k
    have hBD := congrFun (congrFun M.sym_BD j) k
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply] at hBD ⊢
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have hself : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    apply hself
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin n,
        (if i ∈ J then M.D i k else M.B i k) * (if i ∈ J then M.B i j else M.D i j) +
        (if i ∈ J then M.D i j else M.B i j) * (if i ∈ J then M.B i k else M.D i k) =
        M.B i k * M.D i j + M.B i j * M.D i k := by
      intro i
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte]; ring
      · simp only [hi, ↓reduceIte]
    simp_rw [hterm, Finset.sum_add_distrib, hBD, h2]
  sym_AB := by
    ext i k
    have hAB := congrFun (congrFun M.sym_AB i) k
    have hED := congrFun (congrFun M.sym_ED i) k
    have horth := congrFun (congrFun M.orth_row i) k
    have horth' := congrFun (congrFun M.orth_row k) i
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.one_apply] at hAB hED horth horth' ⊢
    by_cases hi : i ∈ J <;> by_cases hk : k ∈ J
    · simp only [hi, hk, ↓reduceIte]; exact hED
    · have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      have hki : k ≠ i := hik.symm
      rw [ite_eq_right hik] at horth; rw [ite_eq_right hki] at horth'
      simp only [hi, hk, ↓reduceIte]
      have hself : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have h1 : (∑ j : Fin n, M.E i j * M.B k j) = ∑ j : Fin n, M.A k j * M.D i j := by
        have h' : (∑ j : Fin n, M.A k j * M.D i j) + (∑ j : Fin n, M.B k j * M.E i j) = 0 := horth'
        have heq := hself _ _ h'
        simpa [mul_comm] using heq.symm
      rw [← h1]
    · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
      have hki : k ≠ i := hik.symm
      rw [ite_eq_right hik] at horth
      simp only [hi, hk, ↓reduceIte]
      have hself : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have heq := hself _ _ horth
      simpa [mul_comm] using heq.symm
    · simp only [hi, hk, ↓reduceIte]; exact hAB
  sym_ED := by
    ext i k
    have hAB := congrFun (congrFun M.sym_AB i) k
    have hED := congrFun (congrFun M.sym_ED i) k
    have horth := congrFun (congrFun M.orth_row i) k
    have horth' := congrFun (congrFun M.orth_row k) i
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.one_apply] at hAB hED horth horth' ⊢
    by_cases hi : i ∈ J <;> by_cases hk : k ∈ J
    · simp only [hi, hk, ↓reduceIte]; exact hAB
    · have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      rw [ite_eq_right hik] at horth
      simp only [hi, hk, ↓reduceIte]
      have hself : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have heq := hself _ _ horth
      simpa [mul_comm] using heq.symm
    · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
      have hki : k ≠ i := hik.symm
      rw [ite_eq_right hki] at horth'
      simp only [hi, hk, ↓reduceIte]
      have hself : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have heq := hself _ _ horth'
      simpa [mul_comm] using heq
    · simp only [hi, hk, ↓reduceIte]; exact hED
  orth_col := by
    ext j k
    have h := congrFun (congrFun M.orth_col j) k
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] at h ⊢
    rw [← Finset.sum_add_distrib] at h ⊢
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte]; ring
    · simp only [hi, ↓reduceIte]
  orth_row := by
    ext i k
    have hAB := congrFun (congrFun M.sym_AB i) k
    have hED := congrFun (congrFun M.sym_ED i) k
    have horth := congrFun (congrFun M.orth_row i) k
    have horth' := congrFun (congrFun M.orth_row k) i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply] at hAB hED horth horth' ⊢
    by_cases hi : i ∈ J <;> by_cases hk : k ∈ J
    · simp only [hi, hk, ↓reduceIte]
      have hself : ∀ x y : ZMod 2, x + y = y + x := add_comm
      have hc : (∑ j : Fin n, M.E i j * M.B k j) + (∑ j : Fin n, M.D i j * M.A k j) =
          (∑ j : Fin n, M.A k j * M.D i j) + (∑ j : Fin n, M.B k j * M.E i j) := by
        rw [add_comm]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hc, horth']
      exact if_congr eq_comm rfl rfl
    · have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      rw [ite_eq_right hik]
      simp only [hi, hk, ↓reduceIte]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      have hc : (∑ j : Fin n, M.D i j * M.E k j) = ∑ j : Fin n, M.E i j * M.D k j := by
        calc (∑ j : Fin n, M.D i j * M.E k j) = ∑ j : Fin n, M.E k j * M.D i j :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = ∑ j : Fin n, M.E i j * M.D k j := hED
      rw [hc, h2]
    · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
      rw [ite_eq_right hik]
      simp only [hi, hk, ↓reduceIte]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      have hc : (∑ j : Fin n, M.B i j * M.A k j) = ∑ j : Fin n, M.A i j * M.B k j := by
        calc (∑ j : Fin n, M.B i j * M.A k j) = ∑ j : Fin n, M.A k j * M.B i j :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = ∑ j : Fin n, M.A i j * M.B k j := hAB
      rw [hc, h2]
    · simp only [hi, hk, ↓reduceIte]; exact horth

@[simp]
theorem mulHadamardLeft_A {n : ℕ} (J : Finset (Fin n)) (M : SymplecticMat n) :
    (M.mulHadamardLeft J).A = Matrix.of fun i j ↦ if i ∈ J then M.E i j else M.A i j := by
  dsimp only [mulHadamardLeft]

@[simp]
theorem mulHadamardLeft_B {n : ℕ} (J : Finset (Fin n)) (M : SymplecticMat n) :
    (M.mulHadamardLeft J).B = Matrix.of fun i j ↦ if i ∈ J then M.D i j else M.B i j := by
  dsimp only [mulHadamardLeft]

@[simp]
theorem mulHadamardLeft_E {n : ℕ} (J : Finset (Fin n)) (M : SymplecticMat n) :
    (M.mulHadamardLeft J).E = Matrix.of fun i j ↦ if i ∈ J then M.A i j else M.E i j := by
  dsimp only [mulHadamardLeft]

@[simp]
theorem mulHadamardLeft_D {n : ℕ} (J : Finset (Fin n)) (M : SymplecticMat n) :
    (M.mulHadamardLeft J).D = Matrix.of fun i j ↦ if i ∈ J then M.B i j else M.D i j := by
  dsimp only [mulHadamardLeft]

/-- **Step A of Bruhat decomposition**: for any `M : SymplecticMat n`, there exists a subset
`J : Finset (Fin n)` such that the top-left block `(M.mulHadamardLeft J).A` is invertible! -/
theorem exists_hadamard_invertible_topLeft {n : ℕ} (M : SymplecticMat n) :
    ∃ J : Finset (Fin n), IsUnit (M.mulHadamardLeft J).A := by
  classical
  -- Choose a maximal linearly independent subset `I ⊆ Fin n` of rows of `M.A`.
  let rowA : Fin n → (Fin n → ZMod 2) := fun i ↦ M.A i
  have hex_max : ∃ I : Finset (Fin n), LinearIndependent (ZMod 2) (fun i : I ↦ rowA i.1) ∧
      ∀ j : Fin n, rowA j ∈ Submodule.span (ZMod 2) (Set.range fun i : I ↦ rowA i.1) := by
    have hne : ({I : Finset (Fin n) | LinearIndependent (ZMod 2) (fun i : I ↦ rowA i.1)} :
        Set (Finset (Fin n))).Nonempty :=
      ⟨∅, linearIndependent_empty_type⟩
    let S : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun I ↦ LinearIndependent (ZMod 2) (fun i : I ↦ rowA i.1)
    have hSne : S.Nonempty := ⟨∅, by simp [S]⟩
    obtain ⟨I, hIS, hImax⟩ := S.exists_max_image Finset.card hSne
    have hIli : LinearIndependent (ZMod 2) (fun i : I ↦ rowA i.1) := (Finset.mem_filter.mp hIS).2
    refine ⟨I, hIli, fun j ↦ ?_⟩
    by_cases hjI : j ∈ I
    · exact Submodule.subset_span ⟨⟨j, hjI⟩, rfl⟩
    · by_contra hnot
      let I' : Finset (Fin n) := insert j I
      have hli_ins : LinearIndependent (ZMod 2) (fun i : I' ↦ rowA i.1) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum_ins : ∑ i : I', g i • rowA i.1 =
            g ⟨j, Finset.mem_insert_self j I⟩ • rowA j +
              ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • rowA i.1 := by
          let eI : Option I ≃ I' :=
            { toFun := fun o ↦ match o with
                | none => ⟨j, Finset.mem_insert_self j I⟩
                | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
              invFun := fun x ↦ if hx : x.1 = j then none
                else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
              left_inv := fun o ↦ by
                cases o with
                | none => simp
                | some i =>
                  have hne : i.1 ≠ j := fun h ↦ hjI (h ▸ i.2)
                  simp [hne]
              right_inv := fun x ↦ by
                by_cases hx : x.1 = j
                · simp only [dite_eq_left hx]; exact Subtype.ext hx.symm
                · simp [hx] }
          rw [← Fintype.sum_equiv eI _ _ (fun _ ↦ rfl), Fintype.sum_option]
          rfl
        have hgj : g ⟨j, Finset.mem_insert_self j I⟩ = 0 := by
          by_contra hnz
          have h1 : g ⟨j, Finset.mem_insert_self j I⟩ = 1 := by
            have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            exact (hz _).resolve_left hnz
          have hsum_split : rowA j + ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • rowA i.1 =
              0 := by
            rw [hsum_ins, h1, one_smul] at hg; exact hg
          have hmem : rowA j ∈ Submodule.span (ZMod 2) (Set.range fun i : I ↦ rowA i.1) := by
            have hneg : rowA j = -(∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • rowA i.1) :=
              eq_neg_of_add_eq_zero_left hsum_split
            rw [hneg]
            exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          exact hnot hmem
        have hrest : ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • rowA i.1 = 0 := by
          rw [hsum_ins, hgj, zero_smul, zero_add] at hg; exact hg
        have hgi0 := Fintype.linearIndependent_iff.mp hIli _ hrest
        rintro ⟨x, hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hxI
        · exact hgj
        · exact hgi0 ⟨x, hxI⟩
      have hcard_le := hImax (insert j I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli_ins⟩)
      rw [Finset.card_insert_of_notMem hjI] at hcard_le
      omega
  obtain ⟨I, hIli, hIspan⟩ := hex_max
  refine ⟨Iᶜ, ?_⟩
  -- Show `(M.mulHadamardLeft Iᶜ).A` is invertible by proving its kernel is trivial!
  let A' := (M.mulHadamardLeft Iᶜ).A
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  -- First, `(M.A *ᵥ u) i = 0` for all `i ∈ I`, hence `M.A *ᵥ u = 0` by `hIspan`!
  have hAu_I : ∀ i ∈ I, (M.A *ᵥ u) i = 0 := by
    intro i hi
    have h1 := congrFun hu0 i
    simpa [A', mulHadamardLeft, Matrix.mulVec, dotProduct, hi] using h1
  have hAu : M.A *ᵥ u = 0 := by
    funext j
    have hmem := hIspan j
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    change dotProduct (rowA j) u = 0
    rw [← hc]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 : ∑ k : Fin n, rowA i.1 k * u k = 0 := hAu_I i.1 i.2
    rw [show (∑ k : Fin n, c i * rowA i.1 k * u k) = c i * ∑ k : Fin n, rowA i.1 k * u k by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring, hi0, mul_zero]
  -- Second, `(M.E *ᵥ u) j = 0` for all `j ∉ I` (`j ∈ Iᶜ`).
  have hEu_J : ∀ j, j ∉ I → (M.E *ᵥ u) j = 0 := by
    intro j hj
    have h1 := congrFun hu0 j
    simpa [A', mulHadamardLeft, Matrix.mulVec, dotProduct, hj] using h1
  -- Third, `M.E *ᵥ u` is orthogonal to `colspace(M.A)` since `Aᵀ E = Eᵀ A` and `A u = 0`!
  have hEu_orth : ∀ y : Fin n → ZMod 2, dotProduct (M.A *ᵥ y) (M.E *ᵥ u) = 0 := by
    intro y
    have hdot_tr (v : Fin n → ZMod 2) :
        dotProduct (M.A *ᵥ y) v = dotProduct y (M.A.transpose *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    calc dotProduct (M.A *ᵥ y) (M.E *ᵥ u)
        = dotProduct y (M.A.transpose *ᵥ (M.E *ᵥ u)) := hdot_tr _
      _ = dotProduct y ((M.A.transpose * M.E) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct y ((M.E.transpose * M.A) *ᵥ u) := by
            rw [← M.sym_AE, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = dotProduct y (M.E.transpose *ᵥ (M.A *ᵥ u)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAu, Matrix.mulVec_zero, dotProduct_zero]
  -- Fourth, since rows `I` of `M.A` are linearly independent, the linear map `y ↦ (M.A *ᵥ y)|_I`
  -- is surjective onto `I → ZMod 2`!
  let fI : (Fin n → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun y i ↦ (M.A *ᵥ y) i.1
      map_add' := fun y₁ y₂ ↦ funext fun i ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c y ↦ funext fun i ↦ by simp [Matrix.mulVec_smul] }
  have hfI_surj : Function.Surjective fI := by
    rw [← LinearMap.range_eq_top]
    -- Show `dualMap fI` is injective (its kernel is trivial by `hIli`), hence `finrank (range fI) =
    -- I.card`.
    have hdual_inj : Function.Injective (LinearMap.dualMap fI) := by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      let g : I → ZMod 2 := fun i ↦ φ (Pi.single i 1)
      have hg_zero : ∑ i : I, g i • rowA i.1 = 0 := by
        funext k
        have hk := LinearMap.congr_fun hφ (Pi.single k 1)
        simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at hk
        have hdecomp : fI (Pi.single k 1) = ∑ i : I, M.A i.1 k • Pi.single i (1 : ZMod 2) := by
          ext i
          simp only [fI, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_single,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hdecomp, map_sum] at hk
        simp only [map_smul, smul_eq_mul] at hk
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, rowA, mul_comm] using hk
      have hg0 := Fintype.linearIndependent_iff.mp hIli g hg_zero
      ext v
      exact hg0 v
    have hrank_le : Module.finrank (ZMod 2) (I → ZMod 2) ≤
        Module.finrank (ZMod 2) (LinearMap.range fI) := by
      -- Restricting `φ` to `range fI` is injective since `dualMap fI` is injective!
      have hsub : LinearMap.ker (Submodule.subtype (LinearMap.range fI)).dualMap = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro φ hφ
        apply hdual_inj
        ext y
        simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearMap.zero_apply]
        have hmem : fI (Pi.single y 1) ∈ LinearMap.range fI := ⟨Pi.single y 1, rfl⟩
        have := LinearMap.congr_fun hφ ⟨fI (Pi.single y 1), hmem⟩
        simpa [LinearMap.dualMap_apply] using this
      have hinj := LinearMap.ker_eq_bot.mp hsub
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simpa [Subspace.dual_finrank_eq] using hle
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) hrank_le)
  -- Hence `M.E *ᵥ u = 0` on `I` as well!
  have hEu : M.E *ᵥ u = 0 := by
    funext i
    by_cases hi : i ∈ I
    · obtain ⟨y, hy⟩ := hfI_surj (Pi.single ⟨i, hi⟩ 1)
      have horth := hEu_orth y
      rw [dotProduct, Finset.sum_eq_single i] at horth
      · have hyi : (M.A *ᵥ y) i = 1 := by
          simpa [fI] using congrFun hy ⟨i, hi⟩
        simpa [hyi] using horth
      · intro j _ hji
        by_cases hjI : j ∈ I
        · have hyj : (M.A *ᵥ y) j = 0 := by
            have := congrFun hy ⟨j, hjI⟩
            simpa [fI, Pi.single_eq_of_ne (show (⟨j, hjI⟩ : I) ≠ ⟨i, hi⟩ from
              fun h ↦ hji (congrArg Subtype.val h))] using this
          rw [hyj, zero_mul]
        · rw [hEu_J j hjI, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · exact hEu_J i hi
  -- Finally, `M.orth_col` gives `u = (Aᵀ D + Eᵀ B)ᵀ u = (Dᵀ A + Bᵀ E) u = 0`, contradicting `u ≠
  -- 0`!
  apply hu
  have h1 : (M.D.transpose * M.A + M.B.transpose * M.E) *ᵥ u = u := by
    have htr : (M.A.transpose * M.D + M.E.transpose * M.B).transpose = 1 := by
      rw [M.orth_col, Matrix.transpose_one]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
    rw [htr, Matrix.one_mulVec]
  rw [← h1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAu, hEu,
    Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

end SymplecticMat

/-! ### Alternating binary matrix congruence to disjoint `CZ` matchings -/

/-- Binary symmetric matrix associated to a list of disjoint pairs `(a, b)`. -/
def matchingMatrix {n : ℕ} (pairs : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (pairs.map fun p ↦ Matrix.single p.1 p.2 (1 : ZMod 2) + Matrix.single p.2 p.1 1).sum

theorem matchingMatrix_nil {n : ℕ} : matchingMatrix ([] : List (Fin n × Fin n)) = 0 := by rfl

theorem matchingMatrix_cons {n : ℕ} (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) :
    matchingMatrix (p :: ps) =
      Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1 + matchingMatrix ps := by rfl

/-- Every alternating binary matrix `Q` (`Qᵀ = Q`, `Q i i = 0`) is congruent over `ZMod 2` to a
disjoint matching matrix: `Q = Lᵀ * matchingMatrix pairs * L` with `L ∈ GL (Fin n) (ZMod 2)` and
`2 * pairs.length ≤ n`. -/
theorem alternating_congruence {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Q.transpose = Q) (hdiag : ∀ i, Q i i = 0) :
    ∃ (L : GL (Fin n) (ZMod 2)) (pairs : List (Fin n × Fin n)),
      (∀ p ∈ pairs, p.1 ≠ p.2) ∧
      (pairs.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      2 * pairs.length ≤ n ∧
      L.val.transpose * matchingMatrix pairs * L.val = Q := by
  classical
  -- Strong induction on the support size `S.card` of `Q` inside `S : Finset (Fin n)`.
  have hind : ∀ (m : ℕ) (S : Finset (Fin n)) (_hm : S.card ≤ m)
      (Q : Matrix (Fin n) (Fin n) (ZMod 2)),
      Q.transpose = Q → (∀ i, Q i i = 0) →
      (∀ i j, (i ∉ S ∨ j ∉ S) → Q i j = 0) →
      ∃ (M : GL (Fin n) (ZMod 2)) (pairs : List (Fin n × Fin n)),
        (∀ p ∈ pairs, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2) ∧
        (pairs.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
        2 * pairs.length ≤ S.card ∧
        (∀ i, i ∉ S → ∀ j, M.val i j = if i = j then 1 else 0) ∧
        (∀ j, j ∉ S → ∀ i, M.val i j = if i = j then 1 else 0) ∧
        M.val.transpose * Q * M.val = matchingMatrix pairs := by
    intro m
    induction m with
    | zero =>
      intro S hm Q _ _ hsupp
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
      refine ⟨1, [], by simp, List.Pairwise.nil, by simp,
        fun i _ j ↦ by simp [Matrix.one_apply], fun j _ i ↦ by simp [Matrix.one_apply], ?_⟩
      simp only [Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
        matchingMatrix_nil]
      ext i j; exact hsupp i j (Or.inl (by simp [hS0]))
    | succ m ih =>
      intro S hm Q hsym hdiag hsupp
      by_cases hQ0 : Q = 0
      · subst hQ0
        refine ⟨1, [], by simp, List.Pairwise.nil, by simp,
          fun i _ j ↦ by simp [Matrix.one_apply], fun j _ i ↦ by simp [Matrix.one_apply], ?_⟩
        simp [matchingMatrix_nil]
      · -- Pick `a, b ∈ S` with `Q a b = 1` (`a ≠ b`).
        have hex : ∃ a b : Fin n, Q a b = 1 := by
          by_contra hall; push Not at hall
          apply hQ0; ext i j
          have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact (hz (Q i j)).resolve_right (hall i j)
        obtain ⟨a, b, hab1⟩ := hex
        have hab : a ≠ b :=
          fun h ↦ by subst h; rw [hdiag a] at hab1; exact (by decide : (0 : ZMod 2) ≠ 1) hab1
        have haS : a ∈ S := by
          by_contra h; rw [hsupp a b (Or.inl h)] at hab1; exact (by decide : (0 : ZMod 2) ≠ 1) hab1
        have hbS : b ∈ S := by
          by_contra h; rw [hsupp a b (Or.inr h)] at hab1; exact (by decide : (0 : ZMod 2) ≠ 1) hab1
        have hba1 : Q b a = 1 := by rw [← hsym]; exact hab1
        let S' : Finset (Fin n) := (S.erase a).erase b
        have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hS'_card : S'.card + 2 = S.card := by
          have h1 : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
          have hc1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h1
          have hc2 := Finset.card_erase_add_one haS
          omega
        -- Build the elementary involution `E` eliminating rows/cols `a, b` on `S'`.
        let Emat : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦
          (if i = j then 1 else 0) +
          (if j ∈ S' then (if i = b then Q a j else 0) + (if i = a then Q b j else 0) else 0)
        have ha_not : a ∉ S' := by simp [S']
        have hb_not : b ∉ S' := by simp [S']
        have hE2 : Emat * Emat = 1 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.one_apply]
          simp only [Emat, Matrix.of_apply]
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          -- Since `N i k` is nonzero only when `i ∈ {a, b}` and `k ∈ S'`, `N * N = 0`!
          have hmul : ∀ k, ((if i = k then (1 : ZMod 2) else 0) +
              if k ∈ S' then (if i = b then Q a k else 0) + (if i = a then Q b k else 0) else 0) *
              ((if k = j then 1 else 0) +
              if j ∈ S' then (if k = b then Q a j else 0) + (if k = a then Q b j else 0) else 0) =
              (if i = k then 1 else 0) * (if k = j then 1 else 0) +
              (if i = k then 1 else 0) *
                (if j ∈ S' then (if k = b then Q a j else 0) + (if k =
                  a then Q b j else 0) else 0) +
              (if k ∈ S' then (if i = b then Q a k else 0) + (if i = a then Q b k else 0) else 0) *
                (if k = j then 1 else 0) := by
            intro k
            have hN2 : (if k ∈ S' then (if i = b then Q a k else 0) +
                (if i = a then Q b k else 0) else 0) *
                (if j ∈ S' then (if k = b then Q a j else 0) + (if k =
                  a then Q b j else 0) else 0) =
                0 := by
              by_cases hkS : k ∈ S'
              · have hka : k ≠ a := fun h ↦ ha_not (h ▸ hkS)
                have hkb : k ≠ b := fun h ↦ hb_not (h ▸ hkS)
                simp [hka, hkb]
              · simp [hkS]
            let x1 : ZMod 2 := if i = k then 1 else 0
            let y1 : ZMod 2 :=
              if k ∈ S' then (if i = b then Q a k else 0) + (if i = a then Q b k else 0) else 0
            let x2 : ZMod 2 := if k = j then 1 else 0
            let y2 : ZMod 2 :=
              if j ∈ S' then (if k = b then Q a j else 0) + (if k = a then Q b j else 0) else 0
            change (x1 + y1) * (x2 + y2) = x1 * x2 + x1 * y2 + y1 * x2
            calc (x1 + y1) * (x2 + y2)
                = (x1 * x2 + x1 * y2 + y1 * x2) + y1 * y2 := by ring
              _ = x1 * x2 + x1 * y2 + y1 * x2 := by rw [show y1 * y2 = 0 from hN2, add_zero]
          simp_rw [hmul, Finset.sum_add_distrib]
          have hs1 : (∑ k : Fin n, (if i = k then (1 : ZMod 2) else 0) * if k = j then 1 else 0) =
              if i = j then 1 else 0 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ i) h
          have hs2 : (∑ k : Fin n, (if i = k then (1 : ZMod 2) else 0) *
              if j ∈ S' then (if k = b then Q a j else 0) + (if k = a then Q b j else 0) else 0) =
              if j ∈ S' then (if i = b then Q a j else 0) + (if i =
                a then Q b j else 0) else 0 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ i) h
          have hs3 : (∑ k : Fin n, (if k ∈ S' then (if i = b then Q a k else 0) +
              (if i = a then Q b k else 0) else 0) * if k = j then 1 else 0) =
              if j ∈ S' then (if i = b then Q a j else 0) + (if i =
                a then Q b j else 0) else 0 := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hs1, hs2, hs3, add_assoc, h2, add_zero]
        let E : GL (Fin n) (ZMod 2) := ⟨Emat, Emat, hE2, hE2⟩
        -- Compute `Q' = Eᵀ * Q * E` and split off `E_{a,b} + E_{b,a}`.
        let Q' : Matrix (Fin n) (Fin n) (ZMod 2) := Emat.transpose * Q * Emat
        have hQE_entry (u v : Fin n) :
            (Q * Emat) u v = Q u v + if v ∈ S' then Q u b * Q a v + Q u a * Q b v else 0 := by
          rw [Matrix.mul_apply]
          simp only [Emat, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
          have h1 : (∑ k : Fin n, Q u k * if k = v then 1 else 0) = Q u v := by
            rw [Finset.sum_eq_single v]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ v) h
          rw [h1]; congr 1
          by_cases hv : v ∈ S'
          · simp only [hv, ↓reduceIte, mul_add, Finset.sum_add_distrib]
            have hb_s : (∑ k : Fin n, Q u k * if k = b then Q a v else 0) = Q u b * Q a v := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ b) h
            have ha_s : (∑ k : Fin n, Q u k * if k = a then Q b v else 0) = Q u a * Q b v := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ a) h
            rw [hb_s, ha_s]
          · simp [hv]
        have hQ'_entry (u v : Fin n) :
            Q' u v = (Q * Emat) u v +
              if u ∈ S' then Q a u * (Q * Emat) b v + Q b u * (Q * Emat) a v else 0 := by
          rw [show Q' u v = (Emat.transpose * (Q * Emat)) u v by simp [Q', Matrix.mul_assoc],
            Matrix.mul_apply]
          simp only [Matrix.transpose_apply, Emat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
          have h1 : (∑ k : Fin n, (if k = u then 1 else 0) * (Q * Emat) k v) = (Q * Emat) u v := by
            rw [Finset.sum_eq_single u]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [h1]; congr 1
          by_cases hu : u ∈ S'
          · simp only [hu, ↓reduceIte, add_mul, Finset.sum_add_distrib]
            have hb_s : (∑ k : Fin n, (if k = b then Q a u else 0) * (Q * Emat) k v) =
                Q a u * (Q * Emat) b v := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ b) h
            have ha_s : (∑ k : Fin n, (if k = a then Q b u else 0) * (Q * Emat) k v) =
                Q b u * (Q * Emat) a v := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ a) h
            rw [hb_s, ha_s]
          · simp [hu]
        let Qrem : Matrix (Fin n) (Fin n) (ZMod 2) :=
          Q' - (Matrix.single a b 1 + Matrix.single b a 1)
        have h2z : ∀ z : ZMod 2, z + z = 0 := by decide
        have hQ'_sym : Q'.transpose = Q' := by
          simp only [Q', Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
        have hQ'_diag : ∀ i, Q' i i = 0 := by
          intro i
          rw [hQ'_entry, hQE_entry, hQE_entry, hQE_entry, hdiag i, hdiag a, hdiag b, hab1, hba1]
          by_cases hi : i ∈ S'
          · simp only [hi, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
            have hQa : Q i a = Q a i := by
              simpa [Matrix.transpose_apply] using congrFun (congrFun hsym a) i
            have hQb : Q i b = Q b i := by
              simpa [Matrix.transpose_apply] using congrFun (congrFun hsym b) i
            rw [hQa, hQb]
            calc Q b i * Q a i + Q a i * Q b i +
                  (Q a i * (Q b i + Q b i) + Q b i * (Q a i + Q a i))
                = (Q b i * Q a i + Q b i * Q a i) +
                    Q a i * (Q b i + Q b i) + Q b i * (Q a i + Q a i) := by ring
              _ = 0 := by simp [h2z]
          · simp [hi]
        have hQ'_ab : Q' a b = 1 ∧ Q' b a = 1 := by
          constructor
          · rw [hQ'_entry, hQE_entry]; simp [ha_not, hb_not, hab1]
          · rw [hQ'_entry, hQE_entry]; simp [ha_not, hb_not, hba1]
        have hQ'_a_zero : ∀ v, v ≠ b → Q' a v = 0 := by
          intro v hv
          rw [hQ'_entry, hQE_entry]
          simp only [ha_not, ↓reduceIte, add_zero, hdiag a, hab1, one_mul, zero_mul]
          by_cases hvS : v ∈ S'
          · simp [hvS, h2z]
          · simp only [hvS, ↓reduceIte, add_zero]
            by_cases hva : v = a
            · rw [hva]; exact hdiag a
            · exact hsupp a v (Or.inr fun h ↦ hvS (Finset.mem_erase.mpr ⟨hv,
                Finset.mem_erase.mpr ⟨hva, h⟩⟩))
        have hQ'_b_zero : ∀ v, v ≠ a → Q' b v = 0 := by
          intro v hv
          rw [hQ'_entry, hQE_entry]
          simp only [hb_not, ↓reduceIte, add_zero, hdiag b, hba1, one_mul, zero_mul]
          by_cases hvS : v ∈ S'
          · simp [hvS, h2z]
          · simp only [hvS, ↓reduceIte, add_zero]
            by_cases hvb : v = b
            · rw [hvb]; exact hdiag b
            · exact hsupp b v (Or.inr fun h ↦ hvS (Finset.mem_erase.mpr ⟨hvb,
                Finset.mem_erase.mpr ⟨hv, h⟩⟩))
        have hQrem_sym : Qrem.transpose = Qrem := by
          ext i j
          have h1 := congrFun (congrFun hQ'_sym i) j
          simp only [Qrem, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.single, Matrix.of_apply] at h1 ⊢
          rw [h1]
          congr 1
          by_cases h1' : a = j ∧ b = i <;> by_cases h2' : b = j ∧ a = i
          · exfalso; exact hab (h1'.1.trans h2'.1.symm)
          · have hn1 : ¬(a = i ∧ b = j) := fun h ↦ hab (h1'.1.trans h.2.symm)
            have hn2 : b = i ∧ a = j := ⟨h1'.2, h1'.1⟩
            rw [ite_eq_left h1', ite_eq_right h2', ite_eq_right hn1, ite_eq_left hn2, add_zero,
              zero_add]
          · have hn1 : a = i ∧ b = j := ⟨h2'.2, h2'.1⟩
            have hn2 : ¬(b = i ∧ a = j) := fun h ↦ hab (h2'.2.trans h.1.symm)
            rw [ite_eq_right h1', ite_eq_left h2', ite_eq_left hn1, ite_eq_right hn2, zero_add,
              add_zero]
          · have hn1 : ¬(a = i ∧ b = j) := fun h ↦ h2' ⟨h.2, h.1⟩
            have hn2 : ¬(b = i ∧ a = j) := fun h ↦ h1' ⟨h.2, h.1⟩
            rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right hn1, ite_eq_right hn2]
        have hQrem_diag : ∀ i, Qrem i i = 0 := by
          intro i
          simp only [Qrem, Matrix.sub_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply,
            hQ'_diag i, zero_sub]
          have h1 : ¬(a = i ∧ b = i) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
          have h2 : ¬(b = i ∧ a = i) := fun ⟨h1, h2⟩ ↦ hab (h2.trans h1.symm)
          simp [h1, h2]
        have hQrem_supp : ∀ i j, (i ∉ S' ∨ j ∉ S') → Qrem i j = 0 := by
          have hleft : ∀ i j, i ∉ S' → Qrem i j = 0 := by
            intro i j hi
            by_cases hia : i = a
            · subst hia
              by_cases hjb : j = b
              · subst hjb; simp [Qrem, hQ'_ab.1, hab]
              · simp only [Qrem, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
                  hQ'_a_zero j hjb, Ne.symm hjb, Ne.symm hab, and_false, false_and, ↓reduceIte,
                  add_zero, sub_self]
            · by_cases hib : i = b
              · subst hib
                by_cases hja : j = a
                · subst hja; simp [Qrem, hQ'_ab.2, hab.symm]
                · simp only [Qrem, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
                    hQ'_b_zero j hja, Ne.symm hja, hab, and_false, false_and, ↓reduceIte, add_zero,
                    sub_self]
              · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_erase.mpr ⟨hib,
                  Finset.mem_erase.mpr ⟨hia, h⟩⟩)
                have hQi : Q' i j = 0 := by
                  rw [hQ'_entry, hQE_entry]
                  simp [hi, hsupp i j (Or.inl hiS), hsupp i b (Or.inl hiS),
                    hsupp i a (Or.inl hiS)]
                simp [Qrem, hQi, Ne.symm hia, Ne.symm hib]
          intro i j hij
          rcases hij with hi | hj
          · exact hleft i j hi
          · rw [← hQrem_sym]; exact hleft j i hj
        -- Apply IH to `(S', Qrem)`!
        obtain ⟨M', pairs', hp'_mem, hp'_pw, hp'_len, hM'_row, hM'_col, hM'_eq⟩ :=
          ih S' (by omega) Qrem hQrem_sym hQrem_diag hQrem_supp
        refine ⟨E * M', (a, b) :: pairs', ?_, ?_, by simp only [List.length_cons]; omega, ?_, ?_,
          ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨haS, hbS, hab⟩
          · obtain ⟨h1, h2, h3⟩ := hp'_mem p hp'
            exact ⟨hS'_sub h1, hS'_sub h2, h3⟩
        · rw [List.pairwise_cons]
          refine ⟨fun p hp ↦ ?_, hp'_pw⟩
          obtain ⟨h1, h2, _⟩ := hp'_mem p hp
          dsimp only
          exact ⟨fun h ↦ ha_not (h ▸ h1), fun h ↦ ha_not (h ▸ h2),
            fun h ↦ hb_not (h ▸ h1), fun h ↦ hb_not (h ▸ h2)⟩
        · intro i hi j
          have hi' : i ∉ S' := fun h ↦ hi (hS'_sub h)
          have hia : i ≠ a := fun h ↦ hi (h ▸ haS)
          have hib : i ≠ b := fun h ↦ hi (h ▸ hbS)
          rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
          · have hEii : E.val i i = 1 := by simp [E, Emat, hia, hib]
            rw [hEii, one_mul, hM'_row i hi' j]
          · intro k _ hki
            have hEik : E.val i k = 0 := by simp [E, Emat, Ne.symm hki, hia, hib]
            rw [hEik, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro j hj i
          have hj' : j ∉ S' := fun h ↦ hj (hS'_sub h)
          rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [hM'_col j hj' j, ite_eq_left rfl, mul_one]
            simp [E, Emat, hj']
          · intro k _ hkj
            rw [hM'_col j hj' k, ite_eq_right hkj, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        · -- Check `(E * M')ᵀ * Q * (E * M') = E_{a,b} + E_{b,a} + matchingMatrix pairs'`.
          have hM'ab : M'.val.transpose * (Matrix.single a b (1 : ZMod 2) + Matrix.single b a 1) *
              M'.val = Matrix.single a b 1 + Matrix.single b a 1 := by
            have hsingle : ∀ u v : Fin n, u ∉ S' → v ∉ S' →
                M'.val.transpose * Matrix.single u v (1 : ZMod 2) * M'.val =
                  Matrix.single u v 1 := by
              intro u v hu hv
              ext i j
              rw [Matrix.mul_apply]
              have h1 : ∀ k, (M'.val.transpose * Matrix.single u v (1 : ZMod 2)) i k =
                  if i = u ∧ k = v then 1 else 0 := by
                intro k
                rw [Matrix.mul_apply, Finset.sum_eq_single u]
                · rw [Matrix.transpose_apply, hM'_row u hu i, Matrix.single_apply]
                  by_cases hiu : u = i <;> by_cases hkv : v = k
                  · subst hiu; subst hkv; simp
                  · subst hiu; simp [hkv, Ne.symm hkv]
                  · subst hkv; simp [hiu, Ne.symm hiu]
                  · simp [hiu, hkv, Ne.symm hiu]
                · intro l _ hl; rw [Matrix.single_apply]; simp [Ne.symm hl]
                · intro h; exact absurd (Finset.mem_univ u) h
              simp_rw [h1]
              rw [Finset.sum_eq_single v]
              · rw [hM'_row v hv j, Matrix.single_apply]
                by_cases hiu : u = i <;> by_cases hvj : v = j
                · subst hiu; subst hvj; simp
                · subst hiu; simp [hvj]
                · subst hvj; simp [hiu, Ne.symm hiu]
                · simp [hiu, hvj, Ne.symm hiu]
              · intro k _ hk; simp [hk]
              · intro h; exact absurd (Finset.mem_univ v) h
            rw [Matrix.mul_add, Matrix.add_mul, hsingle a b ha_not hb_not,
              hsingle b a hb_not ha_not]
          have hQ'_decomp : Q' = (Matrix.single a b 1 + Matrix.single b a 1) + Qrem := by
            simp [Qrem]
          calc (E * M').val.transpose * Q * (E * M').val
              = M'.val.transpose * Q' * M'.val := by
                  simp only [Units.val_mul, Matrix.transpose_mul, Q', E, Matrix.mul_assoc]
            _ = M'.val.transpose * (Matrix.single a b 1 + Matrix.single b a 1) * M'.val +
                  M'.val.transpose * Qrem * M'.val := by
                  rw [hQ'_decomp, Matrix.mul_add, Matrix.add_mul]
            _ = matchingMatrix ((a, b) :: pairs') := by
                  rw [hM'ab, hM'_eq, matchingMatrix_cons]
  obtain ⟨M, pairs, hp_mem, hp_pw, hp_len, _, _, hMeq⟩ :=
    hind n Finset.univ (by simp) Q hsym hdiag (by simp)
  refine ⟨M⁻¹, pairs, fun p hp ↦ (hp_mem p hp).2.2, hp_pw, by simpa using hp_len, ?_⟩
  have hM_val_inv : M.val * (M⁻¹).val = 1 := M.val_inv
  calc (M⁻¹).val.transpose * matchingMatrix pairs * (M⁻¹).val
      = (M⁻¹).val.transpose * (M.val.transpose * Q * M.val) * (M⁻¹).val := by rw [← hMeq]
    _ = ((M.val * (M⁻¹).val).transpose) * Q * (M.val * (M⁻¹).val) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q := by rw [hM_val_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end Papers.arxiv_2512_24982

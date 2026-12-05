module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Conjugation by CNOT, Commuting CX Layers, SWAP, and Hadamard Layers

This module formalizes Section 2 (`main.tex:90-121`) of Shum and Capel (`arXiv:2511.10839`):
Heisenberg-picture conjugation of Pauli `X` and `Z` strings under `CX` gates, commuting `CX`
layers, the 3-`CX` `SWAP` identity, and decoupling diagonalization by Hadamard layers.

## Main definitions

* `Papers.arxiv_2511_10839.cxGate`, `hadamardGate`, `pauliXGate`, `cxPerm`: concrete Clifford
  gates and classical XOR action.
* `Papers.arxiv_2511_10839.CXLayer`, `IsCommutingCXLayer`, `cxLayerUnitary`, `cxLayerMatrix`,
  `cxLayerXAction`, `cxLayerZAction`: commuting `CX` layers and their `𝔽₂`-linear action on
  Pauli `X`/`Z` strings.
* `Papers.arxiv_2511_10839.hadamardLayerOfList`: depth-1 Hadamard layer on a qubit list.

## Main results

* `Papers.arxiv_2511_10839.cxGate_isHermitian`, `cxGate_mul_self` (`main.tex:96`).
* `Papers.arxiv_2511_10839.cxGate_conj_pauliXPow`, `cxGate_conj_pauliZPow`, and the six
  two-qubit rules `cx_conj_IX`, `cx_conj_XX`, `cx_conj_XI`, `cx_conj_ZI`, `cx_conj_ZZ`,
  `cx_conj_IZ` (`main.tex:98-100`).
* `Papers.arxiv_2511_10839.IsCommutingCXLayer.pairwise_commute` (`main.tex:111`) and
  `swap_eq_three_cx` (`main.tex:117`).
* `Papers.arxiv_2511_10839.cxLayerMatrix_conj_pauliXPow`, `cxLayerMatrix_conj_pauliZPow`,
  `hadamardLayerOfList_conj_pauliXPow`, `hadamardLayerOfList_conj_pauliZPow_of_disjoint`,
  `single_true_eq_same`, `single_true_eq_of_ne`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

variable {Q : Type*} [DecidableEq Q]

/-- `CX` (controlled-NOT) gate with control `c` and target `t` (`c ≠ t`). -/
noncomputable def cxGate (c t : Q) (hne : c ≠ t) : LocalGate Q :=
  .two c t hne Gate.cnot

/-- Hadamard gate `H` on qubit `q`. -/
noncomputable def hadamardGate (q : Q) : LocalGate Q :=
  .one q Gate.hadamard

/-- Pauli `X` gate on qubit `q`. -/
noncomputable def pauliXGate (q : Q) : LocalGate Q :=
  .one q Gate.not

omit [DecidableEq Q] in
theorem cxGate_eq (c t : Q) (hne : c ≠ t) :
    cxGate c t hne = LocalGate.two c t hne Gate.cnot := by
  rfl

omit [DecidableEq Q] in
theorem hadamardGate_eq (q : Q) :
    hadamardGate q = LocalGate.one q Gate.hadamard := by
  rfl

omit [DecidableEq Q] in
theorem pauliXGate_eq (q : Q) :
    pauliXGate q = LocalGate.one q Gate.not := by
  rfl

theorem single_true_eq_same (q : Q) : (Pi.single q true : Q → Bool) q = true :=
  Pi.single_eq_same (M := fun _ : Q ↦ Bool) q true

theorem single_true_eq_of_ne {q j : Q} (h : j ≠ q) :
    (Pi.single q true : Q → Bool) j = false :=
  Pi.single_eq_of_ne (M := fun _ : Q ↦ Bool) h true

theorem commute_pauliZAt [Fintype Q] (q₁ q₂ : Q) : Commute (pauliZAt q₁) (pauliZAt q₂) := by
  rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow]
  exact commute_pauliZPow _ _

theorem commute_pauliXAt [Fintype Q] (q₁ q₂ : Q) : Commute (pauliXAt q₁) (pauliXAt q₂) := by
  rw [pauliXAt_eq_pauliXPow, pauliXAt_eq_pauliXPow]
  exact commute_pauliXPow _ _

/-- Classical XOR permutation `x ↦ x[t ↦ x t ^^ x c]` corresponding to `CX(c, t)` (`c ≠ t`). -/
def cxPerm (c t : Q) (hne : c ≠ t) : Equiv.Perm (Q → Bool) where
  toFun x := Function.update x t (xor (x t) (x c))
  invFun x := Function.update x t (xor (x t) (x c))
  left_inv x := by
    funext q
    by_cases hqt : q = t
    · subst hqt
      simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne hqt]
  right_inv x := by
    funext q
    by_cases hqt : q = t
    · subst hqt
      simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne hqt]

/-- `cxPerm` is an involution whenever `c ≠ t`. -/
theorem cxPerm_involutive {c t : Q} (hne : c ≠ t) (x : Q → Bool) :
    cxPerm c t hne (cxPerm c t hne x) = x :=
  (cxPerm c t hne).left_inv x

theorem cxPerm_apply (c t : Q) (hne : c ≠ t) (x : Q → Bool) :
    cxPerm c t hne x = Function.update x t (xor (x t) (x c)) := by
  rfl

/-- Matrix entries of `cxGate c t hne` equal the permutation matrix of `cxPerm c t hne`. -/
theorem cxGate_matrix_apply [Fintype Q] (c t : Q) (hne : c ≠ t) (y x : Q → Bool) :
    (cxGate c t hne).matrix y x = if y = cxPerm c t hne x then 1 else 0 := by
  rw [cxGate, LocalGate.matrix_two_apply, Gate.cnot_apply]
  have h10 : ((if (1 : Fin 2) = 0 then x c else x t) ^^ (if (0 : Fin 2) = 0 then x c else x t)) =
      xor (x t) (x c) := rfl
  by_cases hcond : ∀ j, j ≠ c → j ≠ t → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have heq : ((fun i : Fin 2 ↦ if i = 0 then y c else y t) =
        Function.update (fun i : Fin 2 ↦ if i = 0 then x c else x t) 1
          ((if (1 : Fin 2) = 0 then x c else x t) ^^ (if (0 : Fin 2) = 0 then x c else x t))) ↔
        y = cxPerm c t hne x := by
      rw [h10]
      constructor
      · intro h
        have h0 : y c = x c := by have := congr_fun h 0; simpa using this
        have h1 : y t = xor (x t) (x c) := by have := congr_fun h 1; simpa using this
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [cxPerm, h1]
        · by_cases hjc : j = c
          · subst hjc; simp [cxPerm, Function.update_of_ne hne, h0]
          · simp [cxPerm, Function.update_of_ne hjt, hcond j hjc hjt]
      · intro h
        funext i; fin_cases i
        · simp [h, cxPerm, Function.update_of_ne hne]
        · simp [h, cxPerm]
    by_cases hy : y = cxPerm c t hne x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (heq.mpr hy)),
        ite_eq_left_of_eq_true _ _ (eq_true hy)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt heq.mp hy)),
        ite_eq_right_of_eq_false _ _ (eq_false hy)]
  · have hy : y ≠ cxPerm c t hne x := by
      intro h; apply hcond; intro j hjc hjt
      rw [h]; simp [cxPerm, Function.update_of_ne hjt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
      ite_eq_right_of_eq_false _ _ (eq_false hy)]

/-- `CX` is Hermitian (`CX† = CX`, `main.tex:96`). -/
theorem cxGate_isHermitian [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix.IsHermitian := by
  ext y x
  rw [conjTranspose_apply, cxGate_matrix_apply, cxGate_matrix_apply]
  have hsym : (x = cxPerm c t hne y) ↔ (y = cxPerm c t hne x) :=
    ⟨fun h ↦ by rw [h, cxPerm_involutive hne], fun h ↦ by rw [h, cxPerm_involutive hne]⟩
  by_cases h : y = cxPerm c t hne x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hsym.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h), star_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hsym.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

/-- `CX` squares to the identity (`CX² = I`, `main.tex:96`). -/
theorem cxGate_mul_self [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix * (cxGate c t hne).matrix = 1 := by
  have hu := mem_unitaryGroup_iff.mp (cxGate c t hne).matrix_mem_unitaryGroup
  rw [star_eq_conjTranspose, (cxGate_isHermitian c t hne).eq] at hu
  exact hu

/-- Conjugation of an arbitrary Pauli `X`-string by `CX(c, t)` updates bit `t` by XOR with `c`. -/
theorem cxGate_conj_pauliXPow [Fintype Q] (c t : Q) (hne : c ≠ t) (a : Q → Bool) :
    (cxGate c t hne).matrix * pauliXPow a * (cxGate c t hne).matrixᴴ =
      pauliXPow (cxPerm c t hne a) := by
  rw [(cxGate_isHermitian c t hne).eq]
  ext y z
  rw [Matrix.mul_apply]
  have h1 : ∀ w, ((cxGate c t hne).matrix * pauliXPow a) y w =
      if w = cxPerm c t hne y + a then 1 else 0 := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single (cxPerm c t hne y)
      (fun u _ hu ↦ by
        have hne' : y ≠ cxPerm c t hne u := fun heq ↦ by
          apply hu; rw [heq, cxPerm_involutive hne]
        rw [cxGate_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hne'), zero_mul])
      (by simp)]
    rw [cxGate_matrix_apply, ite_eq_left_of_eq_true _ _ (eq_true (cxPerm_involutive hne y).symm),
      one_mul, pauliXPow_apply]
  simp only [h1]
  rw [Finset.sum_eq_single (cxPerm c t hne y + a)
    (fun w _ hw ↦ by rw [ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul]) (by simp)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, cxGate_matrix_apply, pauliXPow_apply]
  have hlin : ∀ u v : Q → Bool, cxPerm c t hne (u + v) = cxPerm c t hne u + cxPerm c t hne v := by
    intro u v; funext q
    by_cases hqt : q = t
    · subst hqt
      simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Pi.add_apply]
      cases u q <;> cases v q <;> cases u c <;> cases v c <;> rfl
    · simp [cxPerm, Function.update_of_ne hqt]
  have heq : (cxPerm c t hne y + a = cxPerm c t hne z) ↔ (z = y + cxPerm c t hne a) := by
    constructor
    · intro h
      have h' := congr_arg (cxPerm c t hne) h
      rw [hlin, cxPerm_involutive hne, cxPerm_involutive hne] at h'
      exact h'.symm
    · rintro rfl; rw [hlin, cxPerm_involutive hne]
  by_cases hz : z = y + cxPerm c t hne a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (heq.mpr hz)),
      ite_eq_left_of_eq_true _ _ (eq_true hz)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt heq.mp hz)),
      ite_eq_right_of_eq_false _ _ (eq_false hz)]

/-- Conjugation of an arbitrary Pauli `Z`-string by `CX(c, t)` updates bit `c` by XOR with `t`. -/
theorem cxGate_conj_pauliZPow [Fintype Q] (c t : Q) (hne : c ≠ t) (b : Q → Bool) :
    (cxGate c t hne).matrix * pauliZPow b * (cxGate c t hne).matrixᴴ =
      pauliZPow (cxPerm t c hne.symm b) := by
  rw [(cxGate_isHermitian c t hne).eq]
  ext y z
  rw [Matrix.mul_apply]
  have h1 : ∀ w, ((cxGate c t hne).matrix * pauliZPow b) y w =
      if w = cxPerm c t hne y then (signVal (b ⬝ᵥ w) : ℂ) else 0 := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single (cxPerm c t hne y)
      (fun u _ hu ↦ by
        have hne' : y ≠ cxPerm c t hne u := fun heq ↦ by
          apply hu; rw [heq, cxPerm_involutive hne]
        rw [cxGate_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hne'), zero_mul])
      (by simp)]
    rw [cxGate_matrix_apply, ite_eq_left_of_eq_true _ _ (eq_true (cxPerm_involutive hne y).symm),
      one_mul, pauliZPow_apply]
    by_cases hw : w = cxPerm c t hne y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw.symm),
        ite_eq_left_of_eq_true _ _ (eq_true hw)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hw)),
        ite_eq_right_of_eq_false _ _ (eq_false hw)]
  simp only [h1]
  rw [Finset.sum_eq_single (cxPerm c t hne y)
    (fun w _ hw ↦ by rw [ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul]) (by simp)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), cxGate_matrix_apply, pauliZPow_apply]
  have hdot : b ⬝ᵥ cxPerm c t hne z = cxPerm t c hne.symm b ⬝ᵥ z := by
    change ∑ q : Q, b q * cxPerm c t hne z q = ∑ q : Q, cxPerm t c hne.symm b q * z q
    have hsplit : ∀ f : Q → Bool, ∑ q : Q, f q =
        f c + f t + ∑ q ∈ (Finset.univ.erase c).erase t, f q := by
      intro f
      have hc : c ∈ (Finset.univ : Finset Q) := Finset.mem_univ c
      have ht : t ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t⟩
      rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ _ ht, add_assoc]
    rw [hsplit, hsplit]
    have hrest : ∑ q ∈ (Finset.univ.erase c).erase t, b q * cxPerm c t hne z q =
        ∑ q ∈ (Finset.univ.erase c).erase t, cxPerm t c hne.symm b q * z q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqt : q ≠ t := (Finset.mem_erase.mp hq).1
      have hqc : q ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [cxPerm, Function.update_of_ne hqt, Function.update_of_ne hqc]
    rw [hrest]
    congr 1
    simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne,
      Function.update_of_ne hne.symm]
    cases b c <;> cases b t <;> cases z c <;> cases z t <;> rfl
  have hiff : (cxPerm c t hne y = cxPerm c t hne z) ↔ y = z :=
    ⟨fun h ↦ by simpa [cxPerm_involutive hne] using congr_arg (cxPerm c t hne) h,
     fun h ↦ by rw [h]⟩
  by_cases hyz : y = z
  · subst hyz
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, hdot]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hyz)),
      ite_eq_right_of_eq_false _ _ (eq_false hyz), mul_zero]

/-! ### The six basic two-qubit `CX` conjugation rules (`main.tex:98-100`) -/

/-- `CX(c, t) X_t CX(c, t) = X_t` (`main.tex:98`). -/
theorem cx_conj_IX [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix * pauliXAt t * (cxGate c t hne).matrix = pauliXAt t := by
  calc (cxGate c t hne).matrix * pauliXAt t * (cxGate c t hne).matrix
      = (cxGate c t hne).matrix * pauliXPow (Pi.single t true) * (cxGate c t hne).matrixᴴ := by
        rw [(cxGate_isHermitian c t hne).eq, pauliXAt_eq_pauliXPow]
    _ = pauliXPow (cxPerm c t hne (Pi.single t true)) := cxGate_conj_pauliXPow c t hne _
    _ = pauliXAt t := by
        rw [pauliXAt_eq_pauliXPow]; congr 1; funext q
        by_cases hqt : q = t
        · subst hqt
          simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Pi.single_eq_same,
            Pi.single_eq_of_ne hne]
          decide
        · simp [cxPerm, Function.update_of_ne hqt]

/-- `CX(c, t) (X_c X_t) CX(c, t) = X_c` (`main.tex:98`). -/
theorem cx_conj_XX [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix * (pauliXAt c * pauliXAt t) * (cxGate c t hne).matrix =
      pauliXAt c := by
  calc (cxGate c t hne).matrix * (pauliXAt c * pauliXAt t) * (cxGate c t hne).matrix
      = (cxGate c t hne).matrix * pauliXPow (Pi.single c true + Pi.single t true) *
          (cxGate c t hne).matrixᴴ := by
        rw [(cxGate_isHermitian c t hne).eq, pauliXAt_eq_pauliXPow, pauliXAt_eq_pauliXPow,
          pauliXPow_mul]
    _ = pauliXPow (cxPerm c t hne (Pi.single c true + Pi.single t true)) :=
        cxGate_conj_pauliXPow c t hne _
    _ = pauliXAt c := by
        rw [pauliXAt_eq_pauliXPow]; congr 1; funext q
        by_cases hqt : q = t
        · subst hqt
          simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Pi.add_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
          decide
        · by_cases hqc : q = c
          · subst hqc
            simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqt, Pi.add_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne hne]
            decide
          · simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqt, Pi.add_apply,
              Pi.single_eq_of_ne hqc, Pi.single_eq_of_ne hqt]
            decide

/-- `CX(c, t) X_c CX(c, t) = X_c X_t` (`main.tex:99`). -/
theorem cx_conj_XI [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix * pauliXAt c * (cxGate c t hne).matrix =
      pauliXAt c * pauliXAt t := by
  calc (cxGate c t hne).matrix * pauliXAt c * (cxGate c t hne).matrix
      = (cxGate c t hne).matrix * pauliXPow (Pi.single c true) * (cxGate c t hne).matrixᴴ := by
        rw [(cxGate_isHermitian c t hne).eq, pauliXAt_eq_pauliXPow]
    _ = pauliXPow (cxPerm c t hne (Pi.single c true)) := cxGate_conj_pauliXPow c t hne _
    _ = pauliXAt c * pauliXAt t := by
        rw [pauliXAt_eq_pauliXPow, pauliXAt_eq_pauliXPow, pauliXPow_mul]; congr 1; funext q
        by_cases hqt : q = t
        · subst hqt
          simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Pi.add_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
          decide
        · by_cases hqc : q = c
          · subst hqc
            simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqt, Pi.add_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne hne]
            decide
          · simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqt, Pi.add_apply,
              Pi.single_eq_of_ne hqc, Pi.single_eq_of_ne hqt]
            decide

/-- `CX(c, t) Z_c CX(c, t) = Z_c` (`main.tex:99`). -/
theorem cx_conj_ZI [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix * pauliZAt c * (cxGate c t hne).matrix = pauliZAt c := by
  calc (cxGate c t hne).matrix * pauliZAt c * (cxGate c t hne).matrix
      = (cxGate c t hne).matrix * pauliZPow (Pi.single c true) * (cxGate c t hne).matrixᴴ := by
        rw [(cxGate_isHermitian c t hne).eq, pauliZAt_eq_pauliZPow]
    _ = pauliZPow (cxPerm t c hne.symm (Pi.single c true)) := cxGate_conj_pauliZPow c t hne _
    _ = pauliZAt c := by
        rw [pauliZAt_eq_pauliZPow]; congr 1; funext q
        by_cases hqc : q = c
        · subst hqc
          simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Pi.single_eq_same,
            Pi.single_eq_of_ne hne.symm]
          decide
        · simp [cxPerm, Function.update_of_ne hqc]

/-- `CX(c, t) (Z_c Z_t) CX(c, t) = Z_t` (`main.tex:100`). -/
theorem cx_conj_ZZ [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix * (pauliZAt c * pauliZAt t) * (cxGate c t hne).matrix =
      pauliZAt t := by
  calc (cxGate c t hne).matrix * (pauliZAt c * pauliZAt t) * (cxGate c t hne).matrix
      = (cxGate c t hne).matrix * pauliZPow (Pi.single c true + Pi.single t true) *
          (cxGate c t hne).matrixᴴ := by
        rw [(cxGate_isHermitian c t hne).eq, pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow,
          pauliZPow_mul]
    _ = pauliZPow (cxPerm t c hne.symm (Pi.single c true + Pi.single t true)) :=
        cxGate_conj_pauliZPow c t hne _
    _ = pauliZAt t := by
        rw [pauliZAt_eq_pauliZPow]; congr 1; funext q
        by_cases hqc : q = c
        · subst hqc
          simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Pi.add_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
          decide
        · by_cases hqt : q = t
          · subst hqt
            simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqc, Pi.add_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
            decide
          · simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqc, Pi.add_apply,
              Pi.single_eq_of_ne hqc, Pi.single_eq_of_ne hqt]
            decide

/-- `CX(c, t) Z_t CX(c, t) = Z_c Z_t` (`main.tex:100`). -/
theorem cx_conj_IZ [Fintype Q] (c t : Q) (hne : c ≠ t) :
    (cxGate c t hne).matrix * pauliZAt t * (cxGate c t hne).matrix =
      pauliZAt c * pauliZAt t := by
  calc (cxGate c t hne).matrix * pauliZAt t * (cxGate c t hne).matrix
      = (cxGate c t hne).matrix * pauliZPow (Pi.single t true) * (cxGate c t hne).matrixᴴ := by
        rw [(cxGate_isHermitian c t hne).eq, pauliZAt_eq_pauliZPow]
    _ = pauliZPow (cxPerm t c hne.symm (Pi.single t true)) := cxGate_conj_pauliZPow c t hne _
    _ = pauliZAt c * pauliZAt t := by
        rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul]; congr 1; funext q
        by_cases hqc : q = c
        · subst hqc
          simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Pi.add_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hne]
          decide
        · by_cases hqt : q = t
          · subst hqt
            simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqc, Pi.add_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
            decide
          · simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hqc, Pi.add_apply,
              Pi.single_eq_of_ne hqc, Pi.single_eq_of_ne hqt]
            decide

/-- `SWAP(a, b)` implemented as `CX(a, b) CX(b, a) CX(a, b)` (`main.tex:117`). -/
theorem swap_eq_three_cx [Fintype Q] (a b : Q) (hne : a ≠ b) (y x : Q → Bool) :
    ((cxGate a b hne).matrix * (cxGate b a hne.symm).matrix * (cxGate a b hne).matrix) y x =
      if y = x ∘ Equiv.swap a b then 1 else 0 := by
  have hmul_perm : ∀ (p q : Equiv.Perm (Q → Bool)) (M₁ M₂ : Matrix (Q → Bool) (Q → Bool) ℂ),
      (∀ u v, M₁ u v = if u = p v then 1 else 0) →
      (∀ u v, M₂ u v = if u = q v then 1 else 0) →
      ∀ u v, (M₁ * M₂) u v = if u = p (q v) then 1 else 0 := by
    intro p q M₁ M₂ h₁ h₂ u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (q v)
      (fun w _ hw ↦ by rw [h₂, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero]) (by simp)]
    rw [h₁, h₂, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have h12 := hmul_perm (cxPerm a b hne) (cxPerm b a hne.symm) _ _
    (cxGate_matrix_apply a b hne) (cxGate_matrix_apply b a hne.symm)
  have h123 := hmul_perm ((cxPerm b a hne.symm).trans (cxPerm a b hne)) (cxPerm a b hne) _ _
    (fun u v ↦ h12 u v) (cxGate_matrix_apply a b hne) y x
  rw [h123]
  have hswap : cxPerm a b hne (cxPerm b a hne.symm (cxPerm a b hne x)) = x ∘ Equiv.swap a b := by
    funext q
    by_cases hqa : q = a
    · subst hqa
      simp only [cxPerm, Equiv.coe_fn_mk, Function.update_of_ne hne, Function.update_self,
        Function.comp_apply, Equiv.swap_apply_left]
      cases x q <;> cases x b <;> rfl
    · by_cases hqb : q = b
      · subst hqb
        simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne,
          Function.update_of_ne hne.symm, Function.comp_apply, Equiv.swap_apply_right]
        cases x a <;> cases x q <;> rfl
      · simp [cxPerm, Function.update_of_ne hqa, Function.update_of_ne hqb,
          Equiv.swap_apply_of_ne_of_ne hqa hqb]
  simp only [Equiv.trans_apply, hswap]

/-- Two `CX` gates commute whenever neither target equals the other's control (`main.tex:111`). -/
theorem commute_cxGate_of_disjoint_ctrl_tgt [Fintype Q] {c₁ t₁ c₂ t₂ : Q} (h₁ : c₁ ≠ t₁)
    (h₂ : c₂ ≠ t₂) (h12 : t₁ ≠ c₂) (h21 : t₂ ≠ c₁) :
    Commute (cxGate c₁ t₁ h₁).matrix (cxGate c₂ t₂ h₂).matrix := by
  unfold Commute SemiconjBy
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (cxPerm c₂ t₂ h₂ x)
      (fun w _ hw ↦ by
        rw [cxGate_matrix_apply c₂ t₂ h₂ w x, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero])
      (by simp),
    Finset.sum_eq_single (cxPerm c₁ t₁ h₁ x)
      (fun w _ hw ↦ by
        rw [cxGate_matrix_apply c₁ t₁ h₁ w x, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero])
      (by simp)]
  rw [cxGate_matrix_apply c₂ t₂ h₂ (cxPerm c₂ t₂ h₂ x) x, ite_eq_left_of_eq_true _ _ (eq_true rfl),
    mul_one,
    cxGate_matrix_apply c₁ t₁ h₁ (cxPerm c₁ t₁ h₁ x) x, ite_eq_left_of_eq_true _ _ (eq_true rfl),
    mul_one,
    cxGate_matrix_apply, cxGate_matrix_apply]
  have hcomm : cxPerm c₁ t₁ h₁ (cxPerm c₂ t₂ h₂ x) = cxPerm c₂ t₂ h₂ (cxPerm c₁ t₁ h₁ x) := by
    funext q
    by_cases hq1 : q = t₁
    · subst hq1
      by_cases hq2 : q = t₂
      · subst hq2
        simp only [cxPerm, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne h₁,
          Function.update_of_ne h₂]
        cases x q <;> cases x c₁ <;> cases x c₂ <;> rfl
      · simp [cxPerm, Function.update_self, Function.update_of_ne hq2,
          Function.update_of_ne h21.symm]
    · by_cases hq2 : q = t₂
      · subst hq2
        simp [cxPerm, Function.update_self, Function.update_of_ne hq1,
          Function.update_of_ne h12.symm]
      · simp [cxPerm, Function.update_of_ne hq1, Function.update_of_ne hq2]
  rw [hcomm]

/-- A layer of `CX` gates represented as `(control, target)` pairs. -/
abbrev CXLayer (Q : Type*) := List (Q × Q)

/-- A `CXLayer` is a commuting `CX` layer if every gate has distinct control and target, and the
set of controls is disjoint from the set of targets (`main.tex:111`). -/
structure IsCommutingCXLayer (L : CXLayer Q) : Prop where
  /-- Every gate in the layer has distinct control and target. -/
  ne_self : ∀ p ∈ L, p.1 ≠ p.2
  /-- No control qubit of any gate equals a target qubit of any gate in the layer. -/
  disjoint_ctrl_tgt : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2

/-- All `CX` gates in an `IsCommutingCXLayer` pairwise commute (`main.tex:111`). -/
theorem IsCommutingCXLayer.pairwise_commute [Fintype Q] {L : CXLayer Q} (hL : IsCommutingCXLayer L)
    {p q : Q × Q} (hp : p ∈ L) (hq : q ∈ L) :
    Commute (cxGate p.1 p.2 (hL.ne_self p hp)).matrix (cxGate q.1 q.2 (hL.ne_self q hq)).matrix :=
  commute_cxGate_of_disjoint_ctrl_tgt (hL.ne_self p hp) (hL.ne_self q hq)
    (hL.disjoint_ctrl_tgt q hq p hp).symm (hL.disjoint_ctrl_tgt p hp q hq).symm

/-- Unitary matrix of a list of `CX` gates (ignoring any degenerate `c = t` pair via `1`). -/
noncomputable def cxLayerUnitary [Fintype Q] : CXLayer Q → Matrix.unitaryGroup (Q → Bool) ℂ
  | [] => 1
  | (c, t) :: rest =>
    if h : c ≠ t then cxLayerUnitary rest * (cxGate c t h).unitary
    else cxLayerUnitary rest

/-- Matrix of a `CXLayer`. -/
noncomputable def cxLayerMatrix [Fintype Q] (L : CXLayer Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  (cxLayerUnitary L : Matrix (Q → Bool) (Q → Bool) ℂ)

theorem cxLayerMatrix_mem_unitaryGroup [Fintype Q] (L : CXLayer Q) :
    cxLayerMatrix L ∈ Matrix.unitaryGroup (Q → Bool) ℂ :=
  (cxLayerUnitary L).property

@[simp]
theorem cxLayerUnitary_nil [Fintype Q] : cxLayerUnitary ([] : CXLayer Q) = 1 := by rfl

theorem cxLayerUnitary_append [Fintype Q] (L₁ L₂ : CXLayer Q) :
    cxLayerUnitary (L₁ ++ L₂) = cxLayerUnitary L₂ * cxLayerUnitary L₁ := by
  induction L₁ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    simp only [List.cons_append, cxLayerUnitary]
    by_cases h : c ≠ t
    · rw [dite_eq_left h, dite_eq_left h, ih, mul_assoc]
    · rw [dite_eq_right h, dite_eq_right h, ih]

@[simp]
theorem cxLayerMatrix_nil [Fintype Q] : cxLayerMatrix ([] : CXLayer Q) = 1 := by rfl

theorem cxLayerMatrix_cons [Fintype Q] (c t : Q) (rest : CXLayer Q) :
    cxLayerMatrix ((c, t) :: rest) =
      if h : c ≠ t then cxLayerMatrix rest * (cxGate c t h).matrix
      else cxLayerMatrix rest := by
  by_cases h : c ≠ t
  · simp [cxLayerMatrix, cxLayerUnitary, h, LocalGate.coe_unitary]
  · simp [cxLayerMatrix, cxLayerUnitary, h]

theorem cxLayerMatrix_append [Fintype Q] (L₁ L₂ : CXLayer Q) :
    cxLayerMatrix (L₁ ++ L₂) = cxLayerMatrix L₂ * cxLayerMatrix L₁ := by
  rw [cxLayerMatrix, cxLayerUnitary_append]; rfl

/-- Classical action of a `CXLayer` on Pauli `X`-vectors (head applied first). -/
def cxLayerXAction : CXLayer Q → (Q → Bool) → (Q → Bool)
  | [], a => a
  | (c, t) :: rest, a =>
    if h : c ≠ t then cxLayerXAction rest (cxPerm c t h a) else cxLayerXAction rest a

/-- Classical action of a `CXLayer` on Pauli `Z`-vectors (head applied first). -/
def cxLayerZAction : CXLayer Q → (Q → Bool) → (Q → Bool)
  | [], b => b
  | (c, t) :: rest, b =>
    if h : c ≠ t then cxLayerZAction rest (cxPerm t c h.symm b) else cxLayerZAction rest b

@[simp]
theorem cxLayerXAction_nil (a : Q → Bool) : cxLayerXAction [] a = a := by rfl

theorem cxLayerXAction_cons (c t : Q) (rest : CXLayer Q) (a : Q → Bool) :
    cxLayerXAction ((c, t) :: rest) a =
      if h : c ≠ t then cxLayerXAction rest (cxPerm c t h a) else cxLayerXAction rest a := by
  rfl

theorem cxLayerXAction_append (L₁ L₂ : CXLayer Q) (a : Q → Bool) :
    cxLayerXAction (L₁ ++ L₂) a = cxLayerXAction L₂ (cxLayerXAction L₁ a) := by
  induction L₁ generalizing a with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [List.cons_append, cxLayerXAction_cons, cxLayerXAction_cons]
    by_cases h : c ≠ t
    · rw [dite_eq_left h, dite_eq_left h]; exact ih _
    · rw [dite_eq_right h, dite_eq_right h]; exact ih _

@[simp]
theorem cxLayerZAction_nil (b : Q → Bool) : cxLayerZAction [] b = b := by rfl

theorem cxLayerZAction_cons (c t : Q) (rest : CXLayer Q) (b : Q → Bool) :
    cxLayerZAction ((c, t) :: rest) b =
      if h : c ≠ t then cxLayerZAction rest (cxPerm t c h.symm b) else cxLayerZAction rest b := by
  rfl

theorem cxLayerZAction_append (L₁ L₂ : CXLayer Q) (b : Q → Bool) :
    cxLayerZAction (L₁ ++ L₂) b = cxLayerZAction L₂ (cxLayerZAction L₁ b) := by
  induction L₁ generalizing b with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [List.cons_append, cxLayerZAction_cons, cxLayerZAction_cons]
    by_cases h : c ≠ t
    · rw [dite_eq_left h, dite_eq_left h]; exact ih _
    · rw [dite_eq_right h, dite_eq_right h]; exact ih _

/-- Conjugating `pauliXPow a` by `cxLayerMatrix L` equals `pauliXPow (cxLayerXAction L a)`. -/
theorem cxLayerMatrix_conj_pauliXPow [Fintype Q] (L : CXLayer Q) (a : Q → Bool) :
    cxLayerMatrix L * pauliXPow a * (cxLayerMatrix L)ᴴ = pauliXPow (cxLayerXAction L a) := by
  induction L generalizing a with
  | nil => simp [cxLayerMatrix, cxLayerUnitary, cxLayerXAction]
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerMatrix, cxLayerUnitary, cxLayerXAction]
    by_cases h : c ≠ t
    · rw [dite_eq_left h, dite_eq_left h]
      simp only [Submonoid.coe_mul, LocalGate.coe_unitary]
      rw [conjTranspose_mul]
      calc (cxLayerUnitary rest : Matrix _ _ ℂ) * (cxGate c t h).matrix * pauliXPow a *
              ((cxGate c t h).matrixᴴ * (cxLayerUnitary rest : Matrix _ _ ℂ)ᴴ)
          = (cxLayerUnitary rest : Matrix _ _ ℂ) *
              ((cxGate c t h).matrix * pauliXPow a * (cxGate c t h).matrixᴴ) *
              (cxLayerUnitary rest : Matrix _ _ ℂ)ᴴ := by simp [Matrix.mul_assoc]
        _ = (cxLayerUnitary rest : Matrix _ _ ℂ) * pauliXPow (cxPerm c t h a) *
              (cxLayerUnitary rest : Matrix _ _ ℂ)ᴴ := by rw [cxGate_conj_pauliXPow]
        _ = pauliXPow (cxLayerXAction rest (cxPerm c t h a)) := ih (cxPerm c t h a)
    · rw [dite_eq_right h, dite_eq_right h]
      exact ih a

/-- Conjugating `pauliZPow b` by `cxLayerMatrix L` equals `pauliZPow (cxLayerZAction L b)`. -/
theorem cxLayerMatrix_conj_pauliZPow [Fintype Q] (L : CXLayer Q) (b : Q → Bool) :
    cxLayerMatrix L * pauliZPow b * (cxLayerMatrix L)ᴴ = pauliZPow (cxLayerZAction L b) := by
  induction L generalizing b with
  | nil => simp [cxLayerMatrix, cxLayerUnitary, cxLayerZAction]
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerMatrix, cxLayerUnitary, cxLayerZAction]
    by_cases h : c ≠ t
    · rw [dite_eq_left h, dite_eq_left h]
      simp only [Submonoid.coe_mul, LocalGate.coe_unitary]
      rw [conjTranspose_mul]
      calc (cxLayerUnitary rest : Matrix _ _ ℂ) * (cxGate c t h).matrix * pauliZPow b *
              ((cxGate c t h).matrixᴴ * (cxLayerUnitary rest : Matrix _ _ ℂ)ᴴ)
          = (cxLayerUnitary rest : Matrix _ _ ℂ) *
              ((cxGate c t h).matrix * pauliZPow b * (cxGate c t h).matrixᴴ) *
              (cxLayerUnitary rest : Matrix _ _ ℂ)ᴴ := by simp [Matrix.mul_assoc]
        _ = (cxLayerUnitary rest : Matrix _ _ ℂ) * pauliZPow (cxPerm t c h.symm b) *
              (cxLayerUnitary rest : Matrix _ _ ℂ)ᴴ := by rw [cxGate_conj_pauliZPow]
        _ = pauliZPow (cxLayerZAction rest (cxPerm t c h.symm b)) := ih (cxPerm t c h.symm b)
    · rw [dite_eq_right h, dite_eq_right h]
      exact ih b

/-- Single-qubit Hadamard gate is Hermitian. -/
theorem hadamardGate_isHermitian [Fintype Q] (q : Q) : (hadamardGate q).matrix.IsHermitian := by
  ext y x
  rw [conjTranspose_apply, hadamardGate, LocalGate.matrix_one_apply, LocalGate.matrix_one_apply]
  have hsym : (∀ j, j ≠ q → y j = x j) ↔ (∀ j, j ≠ q → x j = y j) :=
    ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
  by_cases h₁ : ∀ j, j ≠ q → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hsym.mp h₁)), ite_eq_left_of_eq_true _ _ (eq_true h₁),
      Gate.hadamard_apply, Gate.hadamard_apply]
    simp only [Bool.and_comm]
    split_ifs <;> simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hsym.mpr h₁)),
      ite_eq_right_of_eq_false _ _ (eq_false h₁), star_zero]

/-- Conjugating `pauliXPow a` by `H_q` leaves it invariant when `a q = false`. -/
theorem hadamardGate_conj_pauliXPow_of_false [Fintype Q] (q : Q) {a : Q → Bool}
    (ha : a q = false) :
    (hadamardGate q).matrix * pauliXPow a * (hadamardGate q).matrixᴴ = pauliXPow a := by
  have hcomm : Commute (hadamardGate q).matrix (pauliXPow a) := by
    unfold Commute SemiconjBy
    ext y z
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (z + a)
        (fun w _ hw ↦ by
          have hne' : z ≠ w + a := fun h ↦ by
            apply hw; rw [h, add_assoc, boolVec_add_self, add_zero]
          rw [pauliXPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hne'), mul_zero])
        (by simp),
      Finset.sum_eq_single (y + a)
        (fun w _ hw ↦ by rw [pauliXPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul])
        (by simp)]
    have hza : z = z + a + a := by rw [add_assoc, boolVec_add_self, add_zero]
    rw [pauliXPow_apply, ite_eq_left_of_eq_true _ _ (eq_true hza), mul_one,
      pauliXPow_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul,
      hadamardGate, LocalGate.matrix_one_apply, LocalGate.matrix_one_apply]
    have hiff : (∀ j, j ≠ q → y j = (z + a) j) ↔ (∀ j, j ≠ q → (y + a) j = z j) := by
      refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
      change (y j = (z j ^^ a j)) ↔ ((y j ^^ a j) = z j)
      cases y j <;> cases z j <;> cases a j <;> decide
    by_cases hc : ∀ j, j ≠ q → y j = (z + a) j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hc))]
      have hyq : (y + a) q = y q := by
        change (y q ^^ a q) = y q; rw [ha]; cases y q <;> rfl
      have hzq : (z + a) q = z q := by
        change (z q ^^ a q) = z q; rw [ha]; cases z q <;> rfl
      rw [hyq, hzq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr hc))]
  rw [hcomm.eq, Matrix.mul_assoc]
  have hu := mem_unitaryGroup_iff.mp (hadamardGate q).matrix_mem_unitaryGroup
  rw [star_eq_conjTranspose] at hu
  rw [hu, Matrix.mul_one]

/-- Conjugating `pauliZPow b` by `H_q` leaves `pauliZPow b` invariant when `b q = false`. -/
theorem hadamardGate_conj_pauliZPow_of_false [Fintype Q] (q : Q) {b : Q → Bool}
    (hb : b q = false) :
    (hadamardGate q).matrix * pauliZPow b * (hadamardGate q).matrixᴴ = pauliZPow b := by
  have hcomm : Commute (hadamardGate q).matrix (pauliZPow b) := by
    unfold Commute SemiconjBy
    ext y z
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single z
        (fun w _ hw ↦ by rw [pauliZPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero])
        (by simp),
      Finset.sum_eq_single y
        (fun w _ hw ↦ by
          rw [pauliZPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hw.symm), zero_mul])
        (by simp)]
    rw [pauliZPow_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      pauliZPow_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      hadamardGate, LocalGate.matrix_one_apply]
    by_cases hc : ∀ j, j ≠ q → y j = z j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      have hdot : b ⬝ᵥ z = b ⬝ᵥ y := by
        change ∑ j : Q, b j * z j = ∑ j : Q, b j * y j
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = q
        · subst hj; rw [hb]; cases z j <;> cases y j <;> decide
        · rw [hc j hj]
      rw [hdot, mul_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), zero_mul, mul_zero]
  rw [hcomm.eq, Matrix.mul_assoc]
  have hu := mem_unitaryGroup_iff.mp (hadamardGate q).matrix_mem_unitaryGroup
  rw [star_eq_conjTranspose] at hu
  rw [hu, Matrix.mul_one]

private theorem single_true_of_ne {q j : Q} (h : j ≠ q) :
    (Pi.single q true : Q → Bool) j = false :=
  Pi.single_eq_of_ne (M := fun _ : Q ↦ Bool) h true

/-- Conjugating `pauliXAt q` by `hadamardGate q` yields `pauliZAt q`. -/
theorem hadamardGate_conj_pauliXAt [Fintype Q] (q : Q) :
    (hadamardGate q).matrix * pauliXAt q * (hadamardGate q).matrixᴴ = pauliZAt q := by
  rw [(hadamardGate_isHermitian q).eq]
  ext y z
  rw [Matrix.mul_apply]
  let eqq : Q → Bool := Pi.single q true
  have h1 : ∀ w, ((hadamardGate q).matrix * pauliXAt q) y w =
      (hadamardGate q).matrix y (w + eqq) := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single (w + eqq)
      (fun u _ hu ↦ by
        have hne' : w ≠ u + eqq := fun h ↦ by
          apply hu; rw [h, add_assoc, boolVec_add_self, add_zero]
        rw [pauliXAt_eq_pauliXPow, pauliXPow_apply,
          ite_eq_right_of_eq_false _ _ (eq_false hne'), mul_zero])
      (by simp)]
    have hw : w = w + eqq + eqq := by rw [add_assoc, boolVec_add_self, add_zero]
    rw [pauliXAt_eq_pauliXPow, pauliXPow_apply, ite_eq_left_of_eq_true _ _ (eq_true hw), mul_one]
  simp only [h1]
  by_cases hc : ∀ j, j ≠ q → y j = z j
  · let w0 : Q → Bool := Function.update z q false
    let w1 : Q → Bool := Function.update z q true
    have hne01 : w0 ≠ w1 := fun h ↦ by
      have := congr_fun h q; simp [w0, w1] at this
    have hzero : ∀ w, w ≠ w0 → w ≠ w1 →
        (hadamardGate q).matrix y (w + eqq) * (hadamardGate q).matrix w z = 0 := by
      intro w h0 h1
      have hdiff : ∃ j, j ≠ q ∧ w j ≠ z j := by
        by_contra h; push Not at h
        cases hwq : w q
        · apply h0; funext j; by_cases hj : j = q
          · subst hj; simp [w0, hwq]
          · simp [w0, Function.update_of_ne hj, h j hj]
        · apply h1; funext j; by_cases hj : j = q
          · subst hj; simp [w1, hwq]
          · simp [w1, Function.update_of_ne hj, h j hj]
      obtain ⟨j, hjq, hjne⟩ := hdiff
      have hnc : ¬ (∀ k, k ≠ q → w k = z k) := fun h ↦ hjne (h j hjq)
      rw [hadamardGate, LocalGate.matrix_one_apply q Gate.hadamard w z,
        ite_eq_right_of_eq_false _ _ (eq_false hnc), mul_zero]
    rw [Finset.sum_eq_add w0 w1 hne01 (fun w _ hne ↦ hzero w hne.1 hne.2)
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hcond0 : ∀ j, j ≠ q → y j = (w0 + eqq) j := fun j hj ↦ by
      change y j = (w0 j ^^ eqq j)
      have he0 : eqq j = false := single_true_of_ne hj
      rw [he0]; simp only [w0, Function.update_of_ne hj, hc j hj]; cases z j <;> decide
    have hcond1 : ∀ j, j ≠ q → y j = (w1 + eqq) j := fun j hj ↦ by
      change y j = (w1 j ^^ eqq j)
      have he0 : eqq j = false := single_true_of_ne hj
      rw [he0]; simp only [w1, Function.update_of_ne hj, hc j hj]; cases z j <;> decide
    have hcondw0 : ∀ j, j ≠ q → w0 j = z j := fun j hj ↦ by simp [w0, Function.update_of_ne hj]
    have hcondw1 : ∀ j, j ≠ q → w1 j = z j := fun j hj ↦ by simp [w1, Function.update_of_ne hj]
    have hm : ∀ (a b : Q → Bool), (∀ j, j ≠ q → a j = b j) →
        (hadamardGate q).matrix a b =
          (if a q && b q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      intro a b hab
      rw [hadamardGate, LocalGate.matrix_one_apply, ite_eq_left_of_eq_true _ _ (eq_true hab)]
      exact Gate.hadamard_apply _ _
    rw [hm _ _ hcond0, hm _ _ hcondw0, hm _ _ hcond1, hm _ _ hcondw1]
    have hw0q : w0 q = false := by simp [w0]
    have hw1q : w1 q = true := by simp [w1]
    have heqq : eqq q = true := by simp [eqq]
    have hw0p : (w0 + eqq) q = true := by
      change (w0 q ^^ eqq q) = true; rw [hw0q, heqq]; rfl
    have hw1p : (w1 + eqq) q = false := by
      change (w1 q ^^ eqq q) = false; rw [hw1q, heqq]; rfl
    rw [hw0q, hw1q, hw0p, hw1p]
    have hdot : Pi.single q true ⬝ᵥ z = z q := by
      change ∑ j : Q, eqq j * z j = z q
      rw [Finset.sum_eq_single q
        (fun j _ hj ↦ by
          have : eqq j = false := single_true_of_ne hj
          rw [this]; cases z j <;> decide)
        (by simp)]
      rw [heqq]; cases z q <;> decide
    have hyz : (y = z) ↔ y q = z q := by
      refine ⟨fun h ↦ by rw [h], fun h ↦ funext fun j ↦ ?_⟩
      by_cases hj : j = q
      · subst hj; exact h
      · exact hc j hj
    rw [pauliZAt_eq_pauliZPow, pauliZPow_apply, hdot]
    have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    cases hyq : y q <;> cases hzq : z q
    · have hyzeq : y = z := hyz.mpr (by rw [hyq, hzq])
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyzeq), signVal_false]
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [hinv]
        _ = 1 := by norm_num
    · have hyzne : y ≠ z := mt hyz.mp (by rw [hyq, hzq]; decide)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyzne)]
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      ring
    · have hyzne : y ≠ z := mt hyz.mp (by rw [hyq, hzq]; decide)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyzne)]
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      ring
    · have hyzeq : y = z := hyz.mpr (by rw [hyq, hzq])
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyzeq), signVal_true]
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      calc (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
              (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
              -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = -((2 : ℂ)⁻¹) + -((2 : ℂ)⁻¹) := by rw [hinv]
        _ = ((-1 : ℝ) : ℂ) := by push_cast; norm_num
  · push Not at hc
    obtain ⟨j, hjq, hjne⟩ := hc
    have hsum0 : ∑ w : Q → Bool,
        (hadamardGate q).matrix y (w + eqq) * (hadamardGate q).matrix w z = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwj : w j = z j
      · have hne' : y j ≠ (w + eqq) j := by
          change y j ≠ (w j ^^ eqq j)
          have he0 : eqq j = false := single_true_of_ne hjq
          rw [he0, hwj]; intro h; apply hjne; rw [h]; cases z j <;> decide
        have hnc : ¬ (∀ k, k ≠ q → y k = (w + eqq) k) := fun h ↦ hne' (h j hjq)
        rw [hadamardGate, LocalGate.matrix_one_apply q Gate.hadamard y (w + eqq),
          ite_eq_right_of_eq_false _ _ (eq_false hnc), zero_mul]
      · have hnc : ¬ (∀ k, k ≠ q → w k = z k) := fun h ↦ hwj (h j hjq)
        rw [hadamardGate, LocalGate.matrix_one_apply q Gate.hadamard w z,
          ite_eq_right_of_eq_false _ _ (eq_false hnc), mul_zero]
    have hyzne : y ≠ z := fun h ↦ hjne (congr_fun h j)
    rw [hsum0, pauliZAt_eq_pauliZPow, pauliZPow_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hyzne)]

/-- Depth-1 layer applying Hadamard `H` to every qubit in a list `qs` (without duplicates). -/
noncomputable def hadamardLayerOfList (qs : List Q) : GateLayer Q :=
  qs.map hadamardGate

/-- `hadamardLayerOfList qs` is a disjoint-qubit layer whenever `qs.Nodup`. -/
theorem isDisjointLayer_hadamardLayerOfList {qs : List Q} (hnd : qs.Nodup) :
    IsDisjointLayer (hadamardLayerOfList qs) := by
  rw [isDisjointLayer_iff, hadamardLayerOfList, List.pairwise_map]
  exact hnd.imp fun h ↦ by simpa [hadamardGate] using h

/-- Conjugating `pauliXPow a` by `hadamardLayerOfList qs` converts every `q ∈ qs` to `Z`
when `a` is supported inside `qs`. -/
theorem hadamardLayerOfList_conj_pauliXPow [Fintype Q] {qs : List Q} (hnd : qs.Nodup)
    {a : Q → Bool} (hsupp : ∀ q, a q = true → q ∈ qs) :
    (hadamardLayerOfList qs).matrix * pauliXPow a * (hadamardLayerOfList qs).matrixᴴ =
      pauliZPow a := by
  induction qs generalizing a with
  | nil =>
    have ha0 : a = 0 := by
      funext q
      cases h : a q
      · rfl
      · exact absurd (hsupp q h) (by simp)
    subst ha0
    simp [hadamardLayerOfList, pauliXPow_zero, pauliZPow_zero]
  | cons q rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hqrest, hnd_rest⟩
    let a' : Q → Bool := Function.update a q false
    let eqq : Q → Bool := Pi.single q true
    have hsupp' : ∀ j, a' j = true → j ∈ rest := by
      intro j hj
      by_cases hjq : j = q
      · subst hjq; simp [a'] at hj
      · simp only [a', Function.update_of_ne hjq] at hj
        rcases List.mem_cons.mp (hsupp j hj) with rfl | hmem
        · exact absurd rfl hjq
        · exact hmem
    have hstep : (hadamardLayerOfList (q :: rest)).matrix =
        (hadamardLayerOfList rest).matrix * (hadamardGate q).matrix := by
      simp [hadamardLayerOfList]
    rw [hstep, conjTranspose_mul]
    have hassoc : ∀ M : Matrix (Q → Bool) (Q → Bool) ℂ,
        (hadamardLayerOfList rest).matrix * (hadamardGate q).matrix * M *
          ((hadamardGate q).matrixᴴ * (hadamardLayerOfList rest).matrixᴴ) =
        (hadamardLayerOfList rest).matrix *
          ((hadamardGate q).matrix * M * (hadamardGate q).matrixᴴ) *
          (hadamardLayerOfList rest).matrixᴴ := fun _ ↦ by simp [Matrix.mul_assoc]
    rw [hassoc]
    cases haq : a q
    · have haeq : a = a' := by
        funext j; by_cases hj : j = q
        · rw [hj]; simp [a', haq]
        · simp [a', Function.update_of_ne hj]
      rw [hadamardGate_conj_pauliXPow_of_false q haq, haeq]
      exact ih hnd_rest hsupp'
    · have ha_split : a = eqq + a' := by
        funext j; by_cases hj : j = q
        · rw [hj]
          change a q = (eqq q ^^ a' q)
          have he : eqq q = true := by simp [eqq]
          rw [he]; simp [a', haq]
        · change a j = (eqq j ^^ a' j)
          have he : eqq j = false := single_true_of_ne hj
          rw [he]; simp only [a', Function.update_of_ne hj]
          cases a j <;> decide
      have ha'q : a' q = false := by simp [a']
      rw [ha_split, ← pauliXPow_mul]
      have hconj_mul : ∀ (U A B : Matrix (Q → Bool) (Q → Bool) ℂ),
          U ∈ Matrix.unitaryGroup (Q → Bool) ℂ →
          U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
        intro U A B hU
        have hUU : Uᴴ * U = 1 := by
          simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
        calc U * (A * B) * Uᴴ = U * A * (1 * B) * Uᴴ := by simp [Matrix.mul_assoc]
          _ = U * A * (Uᴴ * U * B) * Uᴴ := by rw [hUU]
          _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp [Matrix.mul_assoc]
      have hUrest : (hadamardLayerOfList rest).matrix ∈ Matrix.unitaryGroup (Q → Bool) ℂ :=
        (hadamardLayerOfList rest).matrix_mem_unitaryGroup
      rw [hconj_mul _ _ _ (hadamardGate q).matrix_mem_unitaryGroup,
        ← pauliXAt_eq_pauliXPow q, hadamardGate_conj_pauliXAt q,
        hadamardGate_conj_pauliXPow_of_false q ha'q,
        hconj_mul _ _ _ hUrest]
      have hZinv : (hadamardLayerOfList rest).matrix * pauliZAt q *
          (hadamardLayerOfList rest).matrixᴴ = pauliZAt q := by
        clear ih hsupp hsupp' ha_split haq hUrest hstep hassoc
        induction rest with
        | nil => simp [hadamardLayerOfList]
        | cons r rs ihr =>
          have hqr : q ≠ r := fun h ↦ hqrest (by simp [h])
          have hqrs : q ∉ rs := fun h ↦ hqrest (by simp [h])
          have hstep' : (hadamardLayerOfList (r :: rs)).matrix =
              (hadamardLayerOfList rs).matrix * (hadamardGate r).matrix := by
            simp [hadamardLayerOfList]
          rw [hstep', conjTranspose_mul]
          calc (hadamardLayerOfList rs).matrix * (hadamardGate r).matrix * pauliZAt q *
                  ((hadamardGate r).matrixᴴ * (hadamardLayerOfList rs).matrixᴴ)
              = (hadamardLayerOfList rs).matrix *
                  ((hadamardGate r).matrix * pauliZAt q * (hadamardGate r).matrixᴴ) *
                  (hadamardLayerOfList rs).matrixᴴ := by simp [Matrix.mul_assoc]
            _ = (hadamardLayerOfList rs).matrix * pauliZAt q *
                  (hadamardLayerOfList rs).matrixᴴ := by
                rw [pauliZAt_eq_pauliZPow,
                  hadamardGate_conj_pauliZPow_of_false r (single_true_of_ne hqr.symm)]
            _ = pauliZAt q := ihr hqrs (List.nodup_cons.mp hnd_rest).2
      rw [hZinv, ih hnd_rest hsupp', pauliZAt_eq_pauliZPow, pauliZPow_mul]

/-- Conjugating `pauliZPow b` by `hadamardLayerOfList qs` leaves it unchanged when `b` vanishes
on `qs`. -/
theorem hadamardLayerOfList_conj_pauliZPow_of_disjoint [Fintype Q] {qs : List Q}
    {b : Q → Bool} (hdisj : ∀ q ∈ qs, b q = false) :
    (hadamardLayerOfList qs).matrix * pauliZPow b * (hadamardLayerOfList qs).matrixᴴ =
      pauliZPow b := by
  induction qs with
  | nil => simp [hadamardLayerOfList]
  | cons q rest ih =>
    have hstep : (hadamardLayerOfList (q :: rest)).matrix =
        (hadamardLayerOfList rest).matrix * (hadamardGate q).matrix := by
      simp [hadamardLayerOfList]
    rw [hstep, conjTranspose_mul]
    calc (hadamardLayerOfList rest).matrix * (hadamardGate q).matrix * pauliZPow b *
            ((hadamardGate q).matrixᴴ * (hadamardLayerOfList rest).matrixᴴ)
        = (hadamardLayerOfList rest).matrix *
            ((hadamardGate q).matrix * pauliZPow b * (hadamardGate q).matrixᴴ) *
            (hadamardLayerOfList rest).matrixᴴ := by simp [Matrix.mul_assoc]
      _ = (hadamardLayerOfList rest).matrix * pauliZPow b *
            (hadamardLayerOfList rest).matrixᴴ := by
          rw [hadamardGate_conj_pauliZPow_of_false q (hdisj q (List.mem_cons_self ..))]
      _ = pauliZPow b := ih (fun r hr ↦ hdisj r (List.mem_cons_of_mem _ hr))

omit [DecidableEq Q] in
theorem hadamardLayerOfList_eq (qs : List Q) :
    hadamardLayerOfList qs = qs.map hadamardGate := by
  rfl

omit [DecidableEq Q] in
theorem isLocalLayeredCircuit_hadamardLayerOfList {dist : Q → Q → ℕ} {r : ℕ} (qs : List Q) :
    IsLocalLayeredCircuit dist r [hadamardLayerOfList qs] := by
  rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
  rw [List.mem_singleton] at hL; subst hL
  rw [hadamardLayerOfList, List.mem_map] at hg
  obtain ⟨q, _, rfl⟩ := hg; simp [hadamardGate] at hEq

theorem hadamardLayerOfList_conjTranspose [Fintype Q] (qs : List Q) :
    (hadamardLayerOfList qs).matrixᴴ = (hadamardLayerOfList qs).matrix := by
  induction qs with
  | nil => simp [hadamardLayerOfList]
  | cons q rest ih =>
    have hHd : (hadamardGate q).matrixᴴ = (hadamardGate q).matrix := by
      ext y x
      rw [conjTranspose_apply, hadamardGate, LocalGate.matrix_one_apply,
        LocalGate.matrix_one_apply]
      by_cases h : ∀ k, k ≠ q → y k = x k
      · have h' : ∀ k, k ≠ q → x k = y k := fun k hk ↦ (h k hk).symm
        rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
        cases x q <;> cases y q <;>
          simp [Gate.hadamard, Gate.hadamardMatrix, Complex.conj_ofReal]
      · have h' : ¬ (∀ k, k ≠ q → x k = y k) := fun hx ↦ h fun k hk ↦ (hx k hk).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false h'),
          ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]
    have hstep : (hadamardLayerOfList (q :: rest)).matrix =
        (hadamardLayerOfList rest).matrix * (hadamardGate q).matrix := by
      simp [hadamardLayerOfList]
    rw [hstep, conjTranspose_mul, hHd, ih]
    clear ih hstep
    induction rest with
    | nil => simp [hadamardLayerOfList]
    | cons r rs ihr =>
      have hstep' : (hadamardLayerOfList (r :: rs)).matrix =
          (hadamardLayerOfList rs).matrix * (hadamardGate r).matrix := by
        simp [hadamardLayerOfList]
      have hcomm_qr : (hadamardGate q).matrix * (hadamardGate r).matrix =
          (hadamardGate r).matrix * (hadamardGate q).matrix := by
        by_cases hqr : q = r
        · subst hqr; rfl
        · exact (LocalGate.commute_of_disjoint (by simp [hadamardGate, hqr])).eq
      rw [hstep', ← Matrix.mul_assoc, ihr, Matrix.mul_assoc, hcomm_qr, ← Matrix.mul_assoc]

end Papers.arxiv_2511_10839

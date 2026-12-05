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

public import Papers.arxiv_2512_24982.StabilizerNullity
public import Papers.arxiv_2512_24982.ControlledCNOTDepth
public import Papers.arxiv_2512_24982.DepthOneCNOTReduced

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate Optimality of Controlled CNOT Constructions (Lemmas 7–8, Theorems 2, 7, 8)

This module proves the lower-bound and optimality results of Appendix A and Section 3 of
`arXiv:2512.24982`:
- **Lemma 7 (`thm:noxstabs`, `no_x_stabilizers`)**: for any nontrivial CNOT circuit `A ≠ 1`,
  `‖P_{c(U_A)}(a, b)‖ < 1` whenever the control-qubit Pauli of `b` (or `a`) is `X` or `Y`.
- **Lemma 8 (`thm:eigenstabs`)**:
  - Public Case-1 counterexample (`counterexample_eigenstabs_identity`,
    `counterexample_eigenstabs_identity_one`): for `A = 1`, `c(I_n) = I_{n+1}` has `2^(2n+2)`
    generalized stabilizers rather than `2^(2n+1)`.
  - Sharp repair (`card_genStab_controlled_cnot`, `unitaryStabilizerNullity_controlled_cnot`):
    for every `A ≠ 1`, `|genStab c(U_A)| = 2^(2λ + 1)` and `ν(c(U_A)) = 2(n - λ) + 1`, where
    `λ = dim ker (A + I)` is the number of linearly independent eigenvectors of `A` over `𝔽₂`.
- **Theorem 7 (`thm:cnotoptimal`, `controlled_cnot_toffoli_lower_bound`)**: for ALL `A` (including
  `A = 1`), any Clifford+Toffoli circuit implementing `c(U_A)` (ancilla-free, or with clean or
  borrowed ancillas) satisfies `2 * (n - λ) ≤ 3 * toffoliCount W`, so Theorem 2's `n - c`
  construction is optimal within a factor of `3 / 2`.
- **Theorem 2 (`thm:cnotcontrolled`, `controlled_cnot_approx_optimal`)**: combined upper + lower
  bound theorem.
- **Theorem 8 (`thm:depthoptimalapprox`, `depth_constructions_approx_optimal`)**: Theorems 3 and 4
  (reduced-block form) are approximately optimal in Toffoli-count within factors of `6` and `3`
  respectively.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

private lemma zmod2_cases_opt (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma fin_succ_update_zero {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    (Fin.cons b x : Fin (n + 1) → Bool) ∘ Fin.succ = x := by
  funext i; rfl

/-- Exact action of `controlledUnitary (cnotUnitary A)` on a computational basis state
`Fin.cons b x`. -/
private lemma gl_mul_inv {n : ℕ} (A : GL (Fin n) (ZMod 2)) : A.val * A⁻¹.val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel]; rfl

private lemma gl_inv_mul {n : ℕ} (A : GL (Fin n) (ZMod 2)) : A⁻¹.val * A.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel]; rfl

private lemma vecBoolToZMod2_cons_succ {n : ℕ} (b : Bool) (v : Fin n → Bool) (i : Fin n) :
    vecBoolToZMod2 (Fin.cons b v) i.succ = vecBoolToZMod2 v i := rfl

private lemma controlled_cnotUnitary_apply {n : ℕ} (A : GL (Fin n) (ZMod 2))
    (y x : Fin (n + 1) → Bool) :
    (controlledUnitary (cnotUnitary A)).1 y x =
      if y 0 = x 0 ∧ vecBoolToZMod2 (y ∘ Fin.succ) =
          (if x 0 then A.val *ᵥ vecBoolToZMod2 (x ∘ Fin.succ)
            else vecBoolToZMod2 (x ∘ Fin.succ)) then 1 else 0 := by
  rw [controlledUnitary_apply]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0]
    cases hx0 : x 0
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte, h0, true_and]
      have hiff : y ∘ Fin.succ = x ∘ Fin.succ ↔
          vecBoolToZMod2 (y ∘ Fin.succ) = vecBoolToZMod2 (x ∘ Fin.succ) :=
        vecBoolToZMod2.injective.eq_iff.symm
      exact if_congr hiff rfl rfl
    · simp only [hx0, ↓reduceIte, h0, true_and, cnotUnitary_apply]
  · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 h.1)]

/-- `c(U_A)` is a permutation matrix with explicit basis bijection `permCtrl A`. -/
private def permCtrl {n : ℕ} (A : GL (Fin n) (ZMod 2)) (x : Fin (n + 1) → Bool) :
    Fin (n + 1) → Bool :=
  Fin.cons (x 0) (if x 0 then vecBoolToZMod2.symm (A.val *ᵥ vecBoolToZMod2 (x ∘ Fin.succ))
    else x ∘ Fin.succ)

private lemma permCtrl_inv {n : ℕ} (A : GL (Fin n) (ZMod 2)) (x : Fin (n + 1) → Bool) :
    permCtrl A (permCtrl A⁻¹ x) = x := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [permCtrl]
  · cases hx0 : x 0
    · simp [permCtrl, hx0, Function.comp_def]
    · simp only [permCtrl, Fin.cons_zero, Fin.cons_succ, hx0, ↓reduceIte]
      change vecBoolToZMod2.symm (A.val *ᵥ vecBoolToZMod2
        (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 (x ∘ Fin.succ)))) j = x j.succ
      rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, gl_mul_inv A, Matrix.one_mulVec,
        Equiv.symm_apply_apply]
      rfl

private lemma permCtrl_apply_iff {n : ℕ} (A : GL (Fin n) (ZMod 2))
    (y x : Fin (n + 1) → Bool) :
    (controlledUnitary (cnotUnitary A)).1 y x = if y = permCtrl A x then 1 else 0 := by
  rw [controlled_cnotUnitary_apply]
  have hiff : (y 0 = x 0 ∧ vecBoolToZMod2 (y ∘ Fin.succ) =
      if x 0 then A.val *ᵥ vecBoolToZMod2 (x ∘ Fin.succ) else vecBoolToZMod2 (x ∘ Fin.succ)) ↔
      y = permCtrl A x := by
    constructor
    · rintro ⟨h0, hs⟩
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [permCtrl, h0]
      · cases hx0 : x 0
        · simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hs
          simpa [permCtrl, hx0] using congrFun (vecBoolToZMod2.injective hs) j
        · simp only [hx0, ↓reduceIte] at hs
          have h := congrArg vecBoolToZMod2.symm hs
          rw [Equiv.symm_apply_apply] at h
          simpa [permCtrl, hx0] using congrFun h j
    · intro h; subst h
      refine ⟨by simp [permCtrl], ?_⟩
      cases hx0 : x 0 <;> (funext j; simp [permCtrl, hx0, Function.comp_def])
  exact if_congr hiff rfl rfl

private lemma controlled_cnotUnitary_conj_pauli_apply {n : ℕ} (A : GL (Fin n) (ZMod 2))
    (b : PauliLabel (n + 1)) (y x : Fin (n + 1) → Bool) :
    ((controlledUnitary (cnotUnitary A)).1 * pauliStringMat b.1 b.2 *
      (controlledUnitary (cnotUnitary A)).1ᴴ) y x =
      pauliStringMat b.1 b.2 (permCtrl A⁻¹ y) (permCtrl A⁻¹ x) := by
  have hU := permCtrl_apply_iff A
  have hUh : ∀ u v : Fin (n + 1) → Bool,
      (controlledUnitary (cnotUnitary A)).1ᴴ u v = if u = permCtrl A⁻¹ v then 1 else 0 := by
    intro u v
    rw [Matrix.conjTranspose_apply, hU v u]
    have hiff : v = permCtrl A u ↔ u = permCtrl A⁻¹ v := by
      constructor
      · intro h; subst h; exact (permCtrl_inv A⁻¹ u).symm
      · intro h; subst h; exact (permCtrl_inv A v).symm
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (permCtrl A⁻¹ x)]
  · rw [hUh (permCtrl A⁻¹ x) x, ite_eq_left rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (permCtrl A⁻¹ y)]
    · rw [hU y (permCtrl A⁻¹ y), permCtrl_inv, ite_eq_left rfl, one_mul]
    · intro u _ hu
      have hne : y ≠ permCtrl A u := fun h ↦ hu (by rw [h]; exact (permCtrl_inv A⁻¹ u).symm)
      rw [hU y u, ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; rw [hUh u x, ite_eq_right hu, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Lemma 7 (`thm:noxstabs`): No `X` or `Y` on the control qubit when `A ≠ 1` -/

/-- **Lemma 7 (`thm:noxstabs`)**: Given a nontrivial CNOT circuit `A ≠ 1`, we have
`‖P_{c(U_A)}(a, b)‖ < 1` whenever the control-qubit Pauli of `b` is `X` or `Y` (`b.1 0 = 1`). -/
theorem no_x_stabilizers {n : ℕ} {A : GL (Fin n) (ZMod 2)} (hA : A ≠ 1)
    (a b : PauliLabel (n + 1)) (hb0 : b.1 0 = 1) :
    ‖unitaryPauliFn (controlledUnitary (cnotUnitary A)) a b‖ < 1 := by
  have hle := norm_unitaryPauliFn_le_one (controlledUnitary (cnotUnitary A)) a b
  refine lt_of_le_of_ne hle fun h1 ↦ hA ?_
  obtain ⟨s, hs, hconj⟩ :=
    (norm_unitaryPauliFn_eq_one_iff (controlledUnitary (cnotUnitary A)) a b).mp h1
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  -- For every target vector `v : Fin n → ZMod 2`, let `x = Fin.cons false (vecBoolToZMod2.symm v)`
  -- and `y = Fin.cons true (vecBoolToZMod2.symm (A.val *ᵥ (v + b_x)))`.
  -- Then `(c(U_A) P_b c(U_A)ᴴ) y x ≠ 0`, so `(s • P_a) y x ≠ 0`, forcing
  -- `A.val *ᵥ (v + b_x) = v + a_x` for every `v`!
  let bx : Fin n → ZMod 2 := fun i ↦ b.1 i.succ
  let ax : Fin n → ZMod 2 := fun i ↦ a.1 i.succ
  have hlin : ∀ v : Fin n → ZMod 2, A.val *ᵥ (v + bx) = v + ax := by
    intro v
    let x : Fin (n + 1) → Bool := Fin.cons false (vecBoolToZMod2.symm v)
    let y : Fin (n + 1) → Bool := Fin.cons true (vecBoolToZMod2.symm (A.val *ᵥ (v + bx)))
    have hcell := congrFun (congrFun hconj y) x
    rw [controlled_cnotUnitary_conj_pauli_apply, pauliStringMat_apply, Matrix.smul_apply,
      smul_eq_mul, pauliStringMat_apply] at hcell
    have hmatch : vecBoolToZMod2 (permCtrl A⁻¹ y) = vecBoolToZMod2 (permCtrl A⁻¹ x) + b.1 := by
      funext k
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · simp [permCtrl, x, y, boolToZMod2_apply, hb0]
      · have h1' : vecBoolToZMod2 (permCtrl A⁻¹ y) i.succ = (v + bx) i := by
          change boolToZMod2 (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2
            (vecBoolToZMod2.symm (A.val *ᵥ (v + bx)))) i) = (v + bx) i
          rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, gl_inv_mul A, Matrix.one_mulVec]
          exact congrFun (vecBoolToZMod2.apply_symm_apply _) i
        have h2' : vecBoolToZMod2 (permCtrl A⁻¹ x) i.succ = v i := by
          change boolToZMod2 (vecBoolToZMod2.symm v i) = v i
          exact congrFun (vecBoolToZMod2.apply_symm_apply _) i
        rw [Pi.add_apply, h1', h2']; rfl
    rw [ite_eq_left hmatch] at hcell
    have hLHS_ne :
        (Complex.I ^ (∑ q : Fin (n + 1), ((b.1 q * b.2 q).val : ZMod 4)).val) *
          (∏ q : Fin (n + 1), (-1 : ℂ) ^ (b.2 q * vecBoolToZMod2 (permCtrl A⁻¹ x) q).val) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))
    have hmatchA : vecBoolToZMod2 y = vecBoolToZMod2 x + a.1 := by
      by_contra hne
      rw [ite_eq_right hne, mul_zero] at hcell
      exact hLHS_ne hcell
    funext i
    have hi := congrFun hmatchA i.succ
    have hyi : vecBoolToZMod2 y i.succ = (A.val *ᵥ (v + bx)) i :=
      congrFun (vecBoolToZMod2.apply_symm_apply _) i
    have hxi : vecBoolToZMod2 x i.succ = v i :=
      congrFun (vecBoolToZMod2.apply_symm_apply _) i
    rw [Pi.add_apply, hyi, hxi] at hi
    exact hi
  -- Now `A.val *ᵥ (v + bx) = v + ax` for all `v` forces `A.val *ᵥ v = v` for all `v`, so `A = 1`!
  apply Units.ext
  ext i j
  have h0 := hlin 0
  simp only [zero_add] at h0
  have hej := hlin (Pi.single j 1)
  rw [Matrix.mulVec_add, h0] at hej
  have hMv : A.val *ᵥ Pi.single j (1 : ZMod 2) = Pi.single j 1 := by
    funext k
    have hk := congrFun hej k
    simp only [Pi.add_apply] at hk
    exact add_right_cancel hk
  have hki := congrFun hMv i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hki

/-! ### Lemma 8 (`thm:eigenstabs`): Case-1 counterexample (`A = 1`) and sharp repair (`A ≠ 1`) -/

/-- **Case-1 source disproof for Lemma 8 (`thm:eigenstabs`, `main.tex:498-501`)**:
When `A = 1` (`C = I`), `c(I_n) = I_{n+1}` has `4^(n+1) = 2^(2n+2)` generalized stabilizers,
whereas the paper's formula `2^(2λ + 1)` with `λ = dim ker (I + I) = n` evaluates to `2^(2n+1)`.
Thus Lemma 8 strictly requires the omitted hypothesis `C ≠ I` (`A ≠ 1`). -/
theorem counterexample_eigenstabs_identity (n : ℕ) :
    let A : GL (Fin n) (ZMod 2) := 1
    let lam := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))
    lam = n ∧
    (genStab (controlledUnitary (cnotUnitary A))).card = 2 ^ (2 * n + 2) ∧
    (genStab (controlledUnitary (cnotUnitary A))).card ≠ 2 ^ (2 * lam + 1) := by
  intro A lam
  have hA1 : A.val + 1 = 0 := by
    ext i j
    change (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j + (1 : Matrix _ _ (ZMod 2)) i j = 0
    exact CharTwo.add_self_eq_zero _
  have hlam : lam = n := by
    change Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1))) = n
    rw [hA1, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have htop : genStabSubspace (controlledUnitary (cnotUnitary A)) = ⊤ := by
    rw [cnotUnitary_one, controlledUnitary_one, eq_top_iff]
    intro a _
    rw [mem_genStabSubspace_iff]
    refine ⟨a, (norm_unitaryPauliFn_eq_one_iff 1 a a).mpr ⟨1, Or.inl rfl, ?_⟩⟩
    simp
  have hcard : (genStab (controlledUnitary (cnotUnitary A))).card = 2 ^ (2 * n + 2) := by
    rw [card_genStab_eq_two_pow_finrank, htop, finrank_top, finrank_pauliLabel]
    congr 1
  refine ⟨hlam, hcard, ?_⟩
  rw [hcard, hlam]
  intro heq
  have hpow : 2 * n + 2 = 2 * n + 1 := Nat.pow_right_injective (by norm_num) heq
  omega

/-- Concrete `n = 1` ground witness for `counterexample_eigenstabs_identity`: `16 ≠ 8`. -/
theorem counterexample_eigenstabs_identity_one :
    (genStab (controlledUnitary (cnotUnitary (1 : GL (Fin 1) (ZMod 2))))).card = 16 ∧
    2 ^ (2 * Module.finrank (ZMod 2)
      (LinearMap.ker (Matrix.toLin' ((1 : GL (Fin 1) (ZMod 2)).val + 1))) + 1) = 8 := by
  have ⟨hlam, hcard, _⟩ := counterexample_eigenstabs_identity 1
  exact ⟨by simpa using hcard, by rw [hlam]; norm_num⟩

/-- **Sharp repair of Lemma 8 (`thm:eigenstabs`)**: For any nontrivial CNOT circuit `A ≠ 1`,
the generalized stabilizer subspace of `c(U_A)` has dimension `2λ + 1`, its cardinality is
`2^(2λ + 1)`, and its unitary stabilizer nullity is `2(n - λ) + 1`, where
`λ = dim ker (A + I)` is the number of linearly independent eigenvectors of `A` over `𝔽₂`. -/
theorem finrank_genStabSubspace_controlled_cnot {n : ℕ} {A : GL (Fin n) (ZMod 2)} (hA : A ≠ 1) :
    let lam := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))
    Module.finrank (ZMod 2) (genStabSubspace (controlledUnitary (cnotUnitary A))) =
      2 * lam + 1 := by
  intro lam
  -- Characterize membership in `genStabSubspace (c(U_A))`!
  let kerA : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker (Matrix.toLin' (A.val + 1))
  let kerAT : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker (Matrix.toLin' (A.valᵀ + 1))
  have hmem_iff : ∀ a : PauliLabel (n + 1),
      a ∈ genStabSubspace (controlledUnitary (cnotUnitary A)) ↔
        a.1 0 = 0 ∧ (fun i : Fin n ↦ a.1 i.succ) ∈ kerA ∧
          (fun i : Fin n ↦ a.2 i.succ) ∈ kerAT := by
    intro a
    rw [mem_genStabSubspace_iff]
    constructor
    · rintro ⟨b, hb⟩
      have hb0 : b.1 0 = 0 := by
        rcases zmod2_cases_opt (b.1 0) with h | h
        · exact h
        · exact absurd hb (ne_of_lt (no_x_stabilizers hA a b h))
      obtain ⟨s, hs, hconj⟩ :=
        (norm_unitaryPauliFn_eq_one_iff (controlledUnitary (cnotUnitary A)) a b).mp hb
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      -- Evaluate `hconj` on the `x 0 = false` block: `c(U_A)` acts as `I`, so `a.1 0 = 0`,
      -- `b.1 i.succ = a.1 i.succ`, `b.2 i.succ = a.2 i.succ`, and `s = 1`!
      have hfalse_block : ∀ (u v : Fin n → Bool),
          pauliStringMat b.1 b.2 (Fin.cons false u) (Fin.cons false v) =
            s * pauliStringMat a.1 a.2 (Fin.cons false u) (Fin.cons false v) := fun u v ↦ by
        have hc := congrFun (congrFun hconj (Fin.cons false u)) (Fin.cons false v)
        rw [controlled_cnotUnitary_conj_pauli_apply, Matrix.smul_apply, smul_eq_mul] at hc
        have hpu : permCtrl A⁻¹ (Fin.cons false u) = Fin.cons false u := by
          funext k; refine Fin.cases rfl (fun i ↦ rfl) k
        have hpv : permCtrl A⁻¹ (Fin.cons false v) = Fin.cons false v := by
          funext k; refine Fin.cases rfl (fun i ↦ rfl) k
        rwa [hpu, hpv] at hc
      have hfalse_match : ∀ v : Fin n → Bool,
          let u := vecBoolToZMod2.symm (vecBoolToZMod2 v + fun i ↦ b.1 i.succ)
          vecBoolToZMod2 (Fin.cons false u) = vecBoolToZMod2 (Fin.cons false v) + b.1 := by
        intro v u; funext k
        refine Fin.cases ?_ (fun i ↦ ?_) k
        · simp [boolToZMod2_apply, hb0]
        · simp only [Pi.add_apply]
          change boolToZMod2 (vecBoolToZMod2.symm (vecBoolToZMod2 v + fun j ↦ b.1 j.succ) i) =
            vecBoolToZMod2 v i + b.1 i.succ
          exact congrFun (vecBoolToZMod2.apply_symm_apply _) i
      -- Plug `v = 0` into `hfalse_block` to get `a.1 0 = 0` and `a.1 ∘ Fin.succ = b.1 ∘ Fin.succ`!
      have ha0_bx : a.1 0 = 0 ∧ (fun i : Fin n ↦ b.1 i.succ) = (fun i : Fin n ↦ a.1 i.succ) := by
        let v0 : Fin n → Bool := fun _ ↦ false
        let u0 : Fin n → Bool := vecBoolToZMod2.symm (vecBoolToZMod2 v0 + fun i ↦ b.1 i.succ)
        have hfb := hfalse_block u0 v0
        rw [pauliStringMat_apply, pauliStringMat_apply, ite_eq_left (hfalse_match v0)] at hfb
        have hLHS_ne :
            (Complex.I ^ (∑ q : Fin (n + 1), ((b.1 q * b.2 q).val : ZMod 4)).val) *
              (∏ q : Fin (n + 1), (-1 : ℂ) ^ (b.2 q * vecBoolToZMod2 (Fin.cons false v0) q).val) ≠
              0 :=
          mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
            (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))
        have hma : vecBoolToZMod2 (Fin.cons false u0) =
            vecBoolToZMod2 (Fin.cons false v0) + a.1 := by
          by_contra hne; rw [ite_eq_right hne, mul_zero] at hfb; exact hLHS_ne hfb
        have hdiff := (hfalse_match v0).symm.trans hma
        have heq_x : b.1 = a.1 := funext fun k ↦ add_left_cancel (congrFun hdiff k)
        exact ⟨by rw [← heq_x, hb0], funext fun i ↦ congrFun heq_x i.succ⟩
      obtain ⟨ha0, hbx_eq⟩ := ha0_bx
      have hba_x : b.1 = a.1 := funext fun k ↦ Fin.cases (hb0.trans ha0.symm) (congrFun hbx_eq) k
      -- Evaluate `hfalse_block` at `v = 0` and `v = single i` to get `b.2 i.succ = a.2 i.succ`!
      have hbz_eq : ∀ i : Fin n, b.2 i.succ = a.2 i.succ := by
        intro i
        let v0 : Fin n → Bool := fun _ ↦ false
        let v1 : Fin n → Bool := Function.update v0 i true
        let u0 : Fin n → Bool := vecBoolToZMod2.symm (vecBoolToZMod2 v0 + fun j ↦ b.1 j.succ)
        let u1 : Fin n → Bool := vecBoolToZMod2.symm (vecBoolToZMod2 v1 + fun j ↦ b.1 j.succ)
        have hf0 := hfalse_block u0 v0
        have hf1 := hfalse_block u1 v1
        rw [pauliStringMat_apply, pauliStringMat_apply, ite_eq_left (hfalse_match v0),
          ite_eq_left (by rw [← hba_x]; exact hfalse_match v0)] at hf0
        rw [pauliStringMat_apply, pauliStringMat_apply, ite_eq_left (hfalse_match v1),
          ite_eq_left (by rw [← hba_x]; exact hfalse_match v1)] at hf1
        have hp0_b : (∏ q : Fin (n + 1),
            (-1 : ℂ) ^ (b.2 q * vecBoolToZMod2 (Fin.cons false v0) q).val) = 1 :=
          Finset.prod_eq_one fun q _ ↦ by
            refine Fin.cases (by simp [boolToZMod2_apply]) (fun j ↦ ?_) q
            simp [v0, boolToZMod2_apply]
        have hp0_a : (∏ q : Fin (n + 1),
            (-1 : ℂ) ^ (a.2 q * vecBoolToZMod2 (Fin.cons false v0) q).val) = 1 :=
          Finset.prod_eq_one fun q _ ↦ by
            refine Fin.cases (by simp [boolToZMod2_apply]) (fun j ↦ ?_) q
            simp [v0, boolToZMod2_apply]
        have hp1 : ∀ z : Fin (n + 1) → ZMod 2,
            (∏ q : Fin (n + 1), (-1 : ℂ) ^ (z q * vecBoolToZMod2 (Fin.cons false v1) q).val) =
              (-1 : ℂ) ^ (z i.succ).val := fun z ↦ by
          rw [Finset.prod_eq_single i.succ]
          · simp [v1, boolToZMod2_apply]
          · intro q _ hq
            cases q using Fin.cases with
            | zero => simp [boolToZMod2_apply]
            | succ j =>
              have hji : j ≠ i := fun h ↦ hq (by rw [h])
              simp [v1, v0, hji, boolToZMod2_apply]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hp0_b, hp0_a, mul_one, mul_one] at hf0
        rw [hp1 b.2, hp1 a.2] at hf1
        have hI_ne : (Complex.I : ℂ) ^
            (∑ q : Fin (n + 1), ((b.1 q * b.2 q).val : ZMod 4)).val ≠ 0 :=
          pow_ne_zero _ Complex.I_ne_zero
        have heq_sign : (-1 : ℂ) ^ (b.2 i.succ).val = (-1 : ℂ) ^ (a.2 i.succ).val := by
          have h1 : (Complex.I ^ (∑ q, ((b.1 q * b.2 q).val : ZMod 4)).val) *
              (-1 : ℂ) ^ (b.2 i.succ).val =
              (Complex.I ^ (∑ q, ((b.1 q * b.2 q).val : ZMod 4)).val) *
                (-1 : ℂ) ^ (a.2 i.succ).val := by
            calc _ = s * (Complex.I ^ (∑ q, ((a.1 q * a.2 q).val : ZMod 4)).val *
                  (-1 : ℂ) ^ (a.2 i.succ).val) := hf1
              _ = (s * Complex.I ^ (∑ q, ((a.1 q * a.2 q).val : ZMod 4)).val) *
                  (-1 : ℂ) ^ (a.2 i.succ).val := by ring
              _ = _ := by rw [← hf0]
          exact mul_left_cancel₀ hI_ne h1
        rcases zmod2_cases_opt (b.2 i.succ) with hb' | hb' <;>
          rcases zmod2_cases_opt (a.2 i.succ) with ha' | ha' <;>
          simp [hb', ha', ZMod.val_one] at heq_sign ⊢
        · norm_num at heq_sign
        · norm_num at heq_sign
      -- Now evaluate `hconj` on the `x 0 = true` block to get `A a_x = a_x` and `Aᵀ a_z = a_z`!
      have htrue_block : ∀ (u v : Fin n → Bool),
          pauliStringMat b.1 b.2
              (Fin.cons true (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 u)))
              (Fin.cons true (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 v))) =
            s * pauliStringMat a.1 a.2 (Fin.cons true u) (Fin.cons true v) := fun u v ↦ by
        have hc := congrFun (congrFun hconj (Fin.cons true u)) (Fin.cons true v)
        rw [controlled_cnotUnitary_conj_pauli_apply, Matrix.smul_apply, smul_eq_mul] at hc
        simpa [permCtrl, Function.comp_def] using hc
      -- First: `v = 0`, `u = vecBoolToZMod2.symm (A * a_x)` gives `A * a_x = a_x`!
      have hkerA : (fun i : Fin n ↦ a.1 i.succ) ∈ kerA := by
        let v0 : Fin n → Bool := fun _ ↦ false
        let u0 : Fin n → Bool := vecBoolToZMod2.symm (A.val *ᵥ fun i ↦ a.1 i.succ)
        have htb := htrue_block u0 v0
        rw [pauliStringMat_apply, pauliStringMat_apply] at htb
        have hmatchL :
            vecBoolToZMod2 (Fin.cons true (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 u0))) =
            vecBoolToZMod2 (Fin.cons true (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 v0))) +
              b.1 := by
          funext k
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · simp [boolToZMod2_apply, hb0]
          · simp only [Pi.add_apply]
            have hv0 : vecBoolToZMod2 v0 = 0 :=
              funext fun j ↦ by simp [v0, boolToZMod2_apply]
            have hL : vecBoolToZMod2 (Fin.cons true (vecBoolToZMod2.symm
                (A⁻¹.val *ᵥ vecBoolToZMod2 u0))) i.succ = a.1 i.succ := by
              change boolToZMod2 (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2
                (vecBoolToZMod2.symm (A.val *ᵥ fun j ↦ a.1 j.succ))) i) = a.1 i.succ
              rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, gl_inv_mul A, Matrix.one_mulVec]
              exact congrFun (vecBoolToZMod2.apply_symm_apply _) i
            have hR : vecBoolToZMod2 (Fin.cons true (vecBoolToZMod2.symm
                (A⁻¹.val *ᵥ vecBoolToZMod2 v0))) i.succ = 0 := by
              rw [hv0, Matrix.mulVec_zero]
              change boolToZMod2 (vecBoolToZMod2.symm 0 i) = 0
              exact congrFun (vecBoolToZMod2.apply_symm_apply (0 : Fin n → ZMod 2)) i
            rw [hL, hR, zero_add, hba_x]
        rw [ite_eq_left hmatchL] at htb
        have hLHS_ne :
            (Complex.I ^ (∑ q : Fin (n + 1), ((b.1 q * b.2 q).val : ZMod 4)).val) *
              (∏ q : Fin (n + 1), (-1 : ℂ) ^ (b.2 q *
                vecBoolToZMod2 (Fin.cons true
                  (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 v0))) q).val) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
            (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))
        have hmatchR : vecBoolToZMod2 (Fin.cons true u0) =
            vecBoolToZMod2 (Fin.cons true v0) + a.1 := by
          by_contra hne; rw [ite_eq_right hne, mul_zero] at htb; exact hLHS_ne htb
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]
        funext i
        have hi := congrFun hmatchR i.succ
        have hv0i : vecBoolToZMod2 (Fin.cons true v0) i.succ = 0 := by
          simp [v0, boolToZMod2_apply]
        have hu0i : vecBoolToZMod2 (Fin.cons true u0) i.succ =
            (A.val *ᵥ fun j ↦ a.1 j.succ) i := by
          change boolToZMod2 (vecBoolToZMod2.symm (A.val *ᵥ fun j ↦ a.1 j.succ) i) = _
          exact congrFun (vecBoolToZMod2.apply_symm_apply _) i
        simp only [Pi.add_apply] at hi
        rw [hu0i, hv0i, zero_add] at hi
        simp only [Pi.add_apply, Pi.zero_apply, hi]
        exact CharTwo.add_self_eq_zero _
      -- Second: compare signs at `v = 0` and general `v` on `x 0 = true` to get `Aᵀ a_z = a_z`!
      have hAax : A.val *ᵥ (fun j ↦ a.1 j.succ) = (fun j ↦ a.1 j.succ) := by
        have h := LinearMap.mem_ker.mp hkerA
        rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec] at h
        funext i; have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_cases_opt ((A.val *ᵥ fun j ↦ a.1 j.succ) i) with h1 | h1 <;>
          rcases zmod2_cases_opt (a.1 i.succ) with h2 | h2 <;>
          simp_all [show (1 + 1 : ZMod 2) = 0 from rfl]
      have hAinv_ax : A⁻¹.val *ᵥ (fun j ↦ a.1 j.succ) = (fun j ↦ a.1 j.succ) := by
        calc A⁻¹.val *ᵥ (fun j ↦ a.1 j.succ)
            = A⁻¹.val *ᵥ (A.val *ᵥ fun j ↦ a.1 j.succ) := by rw [hAax]
          _ = (A⁻¹.val * A.val) *ᵥ (fun j ↦ a.1 j.succ) := by rw [Matrix.mulVec_mulVec]
          _ = fun j ↦ a.1 j.succ := by rw [gl_inv_mul A, Matrix.one_mulVec]
      have hkerAT : (fun i : Fin n ↦ a.2 i.succ) ∈ kerAT := by
        have hdot : ∀ w : Fin n → ZMod 2,
            (∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i) = ∑ i : Fin n, a.2 i.succ * w i := by
          intro w
          let v0 : Fin n → Bool := fun _ ↦ false
          let vw : Fin n → Bool := vecBoolToZMod2.symm w
          let u0 : Fin n → Bool := vecBoolToZMod2.symm (fun i ↦ a.1 i.succ)
          let uw : Fin n → Bool := vecBoolToZMod2.symm (w + fun i ↦ a.1 i.succ)
          have hmt : ∀ (v : Fin n → Bool),
              let u := vecBoolToZMod2.symm (vecBoolToZMod2 v + fun i ↦ a.1 i.succ)
              vecBoolToZMod2 (Fin.cons true (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 u))) =
                vecBoolToZMod2 (Fin.cons true (vecBoolToZMod2.symm (A⁻¹.val *ᵥ vecBoolToZMod2 v))) +
                  b.1 ∧
              vecBoolToZMod2 (Fin.cons true u) = vecBoolToZMod2 (Fin.cons true v) + a.1 := by
            intro v u
            constructor <;> (funext k; refine Fin.cases ?_ (fun i ↦ ?_) k)
            · simp [boolToZMod2_apply, hb0]
            · rw [Pi.add_apply, vecBoolToZMod2_cons_succ, vecBoolToZMod2_cons_succ,
                Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
                Matrix.mulVec_add, hAinv_ax, hba_x, Pi.add_apply]
            · simp [boolToZMod2_apply, ha0]
            · rw [Pi.add_apply, vecBoolToZMod2_cons_succ, vecBoolToZMod2_cons_succ,
                Equiv.apply_symm_apply, Pi.add_apply]
          have ht0 := htrue_block u0 v0
          have htw := htrue_block uw vw
          have hv0_eq : vecBoolToZMod2 v0 = 0 :=
            funext fun j ↦ by simp [v0, boolToZMod2_apply]
          have hvw_eq : vecBoolToZMod2 vw = w := vecBoolToZMod2.apply_symm_apply w
          have hu0_eq : u0 = vecBoolToZMod2.symm (vecBoolToZMod2 v0 + fun j ↦ a.1 j.succ) := by
            simp [u0, hv0_eq]
          have huw_eq : uw = vecBoolToZMod2.symm (vecBoolToZMod2 vw + fun j ↦ a.1 j.succ) := by
            simp [uw, hvw_eq]
          rw [pauliStringMat_apply, pauliStringMat_apply,
            ite_eq_left (hu0_eq ▸ (hmt v0).1), ite_eq_left (hu0_eq ▸ (hmt v0).2)] at ht0
          rw [pauliStringMat_apply, pauliStringMat_apply,
            ite_eq_left (huw_eq ▸ (hmt vw).1), ite_eq_left (huw_eq ▸ (hmt vw).2)] at htw
          -- Factor out `q = 0` from the `Fin (n + 1)` products!
          have hprod_split : ∀ (z : Fin (n + 1) → ZMod 2) (v : Fin n → Bool),
              (∏ q : Fin (n + 1), (-1 : ℂ) ^ (z q * vecBoolToZMod2 (Fin.cons true v) q).val) =
                (-1 : ℂ) ^ (z 0).val *
                  (-1 : ℂ) ^ (∑ i : Fin n, z i.succ * vecBoolToZMod2 v i).val := by
            intro z v
            rw [Fin.prod_univ_succ]
            congr 1
            · simp [boolToZMod2_apply]
            · have haux : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod 2),
                  (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
                intro s f
                induction s using Finset.induction with
                | empty => simp
                | insert x t hxt ih =>
                  rw [Finset.prod_insert hxt, Finset.sum_insert hxt, ih]
                  rcases zmod2_cases_opt (f x) with h1 | h1 <;>
                    rcases zmod2_cases_opt (∑ i ∈ t, f i) with h2 | h2 <;>
                    simp [h1, h2, ZMod.val_one, show (1 + 1 : ZMod 2) = 0 from rfl]
              exact haux Finset.univ _
          rw [hprod_split b.2, hprod_split a.2, hv0_eq, Matrix.mulVec_zero] at ht0
          rw [hprod_split b.2, hprod_split a.2, hvw_eq] at htw
          have hzero_sum : ∀ z : Fin (n + 1) → ZMod 2,
              (∑ i : Fin n, z i.succ *
                vecBoolToZMod2 (vecBoolToZMod2.symm (0 : Fin n → ZMod 2)) i) = 0 := by
            intro z; simp
          have hzero_sum' : (∑ i : Fin n, a.2 i.succ * (0 : Fin n → ZMod 2) i) = 0 := by simp
          simp only [hzero_sum, hzero_sum', ZMod.val_zero, pow_zero, mul_one] at ht0
          have hsum_b : (∑ i : Fin n, b.2 i.succ *
              vecBoolToZMod2 (vecBoolToZMod2.symm (A⁻¹.val *ᵥ w)) i) =
              ∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hbz_eq i, Equiv.apply_symm_apply]
          rw [hsum_b] at htw
          have hI_ne : (Complex.I ^ (∑ q : Fin (n + 1), ((b.1 q * b.2 q).val : ZMod 4)).val *
              (-1 : ℂ) ^ (b.2 0).val) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (by norm_num))
          have hsign : (-1 : ℂ) ^ (∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i).val =
              (-1 : ℂ) ^ (∑ i : Fin n, a.2 i.succ * w i).val := by
            have h1 : (Complex.I ^ (∑ q, ((b.1 q * b.2 q).val : ZMod 4)).val *
                (-1 : ℂ) ^ (b.2 0).val) *
                (-1 : ℂ) ^ (∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i).val =
                (Complex.I ^ (∑ q, ((b.1 q * b.2 q).val : ZMod 4)).val *
                  (-1 : ℂ) ^ (b.2 0).val) *
                (-1 : ℂ) ^ (∑ i : Fin n, a.2 i.succ * w i).val := by
              calc _ = Complex.I ^ (∑ q, ((b.1 q * b.2 q).val : ZMod 4)).val *
                    ((-1 : ℂ) ^ (b.2 0).val *
                      (-1 : ℂ) ^ (∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i).val) := by ring
                _ = s * (Complex.I ^ (∑ q, ((a.1 q * a.2 q).val : ZMod 4)).val *
                    ((-1 : ℂ) ^ (a.2 0).val *
                      (-1 : ℂ) ^ (∑ i : Fin n, a.2 i.succ * w i).val)) := htw
                _ = (s * (Complex.I ^ (∑ q, ((a.1 q * a.2 q).val : ZMod 4)).val *
                    (-1 : ℂ) ^ (a.2 0).val)) *
                    (-1 : ℂ) ^ (∑ i : Fin n, a.2 i.succ * w i).val := by ring
                _ = _ := by rw [← ht0]
            exact mul_left_cancel₀ hI_ne h1
          rcases zmod2_cases_opt (∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i) with h1 | h1 <;>
            rcases zmod2_cases_opt (∑ i : Fin n, a.2 i.succ * w i) with h2 | h2
          · rw [h1, h2]
          · rw [h1, h2] at hsign; simp [ZMod.val_one] at hsign; norm_num at hsign
          · rw [h1, h2] at hsign; simp [ZMod.val_one] at hsign; norm_num at hsign
          · rw [h1, h2]
        -- Plug `w = A.val *ᵥ Pi.single j 1` into `hdot` to get `(A.valᵀ *ᵥ a_z) j = a_z j`!
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]
        funext j
        have hdj := hdot (A.val *ᵥ Pi.single j 1)
        rw [Matrix.mulVec_mulVec, gl_inv_mul A, Matrix.one_mulVec] at hdj
        have hL : (∑ i : Fin n, a.2 i.succ * (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) i) =
            a.2 j.succ := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hR : (∑ i : Fin n, a.2 i.succ * (A.val *ᵥ Pi.single j 1) i) =
            (A.valᵀ *ᵥ fun i ↦ a.2 i.succ) j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [mul_comm]
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hL, hR] at hdj
        simp only [Pi.add_apply, Pi.zero_apply, ← hdj]
        exact CharTwo.add_self_eq_zero _
      exact ⟨ha0, hkerA, hkerAT⟩
    · -- Converse: `a.1 0 = 0`, `a_x ∈ kerA`, `a_z ∈ kerAT` ⇒ `c(U_A) P_a c(U_A)ᴴ = P_a`.
      rintro ⟨ha0, hkerA, hkerAT⟩
      have hAax : A.val *ᵥ (fun j ↦ a.1 j.succ) = (fun j ↦ a.1 j.succ) := by
        have h := LinearMap.mem_ker.mp hkerA
        rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec] at h
        funext i; have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_cases_opt ((A.val *ᵥ fun j ↦ a.1 j.succ) i) with h1 | h1 <;>
          rcases zmod2_cases_opt (a.1 i.succ) with h2 | h2 <;>
          simp_all [show (1 + 1 : ZMod 2) = 0 from rfl]
      have hAinv_ax : A⁻¹.val *ᵥ (fun j ↦ a.1 j.succ) = (fun j ↦ a.1 j.succ) := by
        calc A⁻¹.val *ᵥ (fun j ↦ a.1 j.succ)
            = A⁻¹.val *ᵥ (A.val *ᵥ fun j ↦ a.1 j.succ) := by rw [hAax]
          _ = (A⁻¹.val * A.val) *ᵥ (fun j ↦ a.1 j.succ) := by rw [Matrix.mulVec_mulVec]
          _ = fun j ↦ a.1 j.succ := by rw [gl_inv_mul A, Matrix.one_mulVec]
      have hATaz : A.valᵀ *ᵥ (fun j ↦ a.2 j.succ) = (fun j ↦ a.2 j.succ) := by
        have h := LinearMap.mem_ker.mp hkerAT
        rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec] at h
        funext i; have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_cases_opt ((A.valᵀ *ᵥ fun j ↦ a.2 j.succ) i) with h1 | h1 <;>
          rcases zmod2_cases_opt (a.2 i.succ) with h2 | h2 <;>
          simp_all [show (1 + 1 : ZMod 2) = 0 from rfl]
      have hdot_inv : ∀ w : Fin n → ZMod 2,
          (∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i) = ∑ i : Fin n, a.2 i.succ * w i := by
        intro w
        calc ∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ w) i
            = dotProduct (fun i ↦ a.2 i.succ) (A⁻¹.val *ᵥ w) := rfl
          _ = dotProduct (A.valᵀ *ᵥ fun i ↦ a.2 i.succ) (A⁻¹.val *ᵥ w) := by rw [hATaz]
          _ = dotProduct (fun i ↦ a.2 i.succ) (A.val *ᵥ (A⁻¹.val *ᵥ w)) := by
              rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          _ = dotProduct (fun i ↦ a.2 i.succ) w := by
              rw [Matrix.mulVec_mulVec, gl_mul_inv A, Matrix.one_mulVec]
      refine ⟨a, (norm_unitaryPauliFn_eq_one_iff (controlledUnitary (cnotUnitary A)) a a).mpr
        ⟨1, Or.inl rfl, ?_⟩⟩
      rw [one_smul]
      ext y x
      rw [controlled_cnotUnitary_conj_pauli_apply, pauliStringMat_apply, pauliStringMat_apply]
      cases hx0 : x 0
      · cases hy0 : y 0
        · have hpy : permCtrl A⁻¹ y = y := by
            funext k; refine Fin.cases rfl (fun i ↦ by simp [permCtrl, hy0, Function.comp_def]) k
          have hpx : permCtrl A⁻¹ x = x := by
            funext k; refine Fin.cases rfl (fun i ↦ by simp [permCtrl, hx0, Function.comp_def]) k
          rw [hpy, hpx]
        · have h1 : vecBoolToZMod2 (permCtrl A⁻¹ y) ≠ vecBoolToZMod2 (permCtrl A⁻¹ x) + a.1 := by
            intro h; have h0 := congrFun h 0
            simp [permCtrl, hy0, hx0, boolToZMod2_apply, ha0] at h0
          have h2 : vecBoolToZMod2 y ≠ vecBoolToZMod2 x + a.1 := by
            intro h; have h0 := congrFun h 0
            simp [hy0, hx0, boolToZMod2_apply, ha0] at h0
          rw [ite_eq_right h1, ite_eq_right h2]
      · cases hy0 : y 0
        · have h1 : vecBoolToZMod2 (permCtrl A⁻¹ y) ≠ vecBoolToZMod2 (permCtrl A⁻¹ x) + a.1 := by
            intro h; have h0 := congrFun h 0
            simp [permCtrl, hy0, hx0, boolToZMod2_apply, ha0] at h0
          have h2 : vecBoolToZMod2 y ≠ vecBoolToZMod2 x + a.1 := by
            intro h; have h0 := congrFun h 0
            simp [hy0, hx0, boolToZMod2_apply, ha0] at h0
          rw [ite_eq_right h1, ite_eq_right h2]
        · have hiff : vecBoolToZMod2 (permCtrl A⁻¹ y) = vecBoolToZMod2 (permCtrl A⁻¹ x) + a.1 ↔
              vecBoolToZMod2 y = vecBoolToZMod2 x + a.1 := by
            constructor <;> intro h <;> funext k <;> refine Fin.cases ?_ (fun i ↦ ?_) k
            · simp [hy0, hx0, boolToZMod2_apply, ha0]
            · have hsub : A⁻¹.val *ᵥ vecBoolToZMod2 (y ∘ Fin.succ) =
                  A⁻¹.val *ᵥ vecBoolToZMod2 (x ∘ Fin.succ) + fun j ↦ a.1 j.succ := by
                funext j; have hj := congrFun h j.succ
                simp only [permCtrl, hy0, hx0, ↓reduceIte, Pi.add_apply] at hj
                change (A⁻¹.val *ᵥ vecBoolToZMod2 (y ∘ Fin.succ)) j = _
                simpa [Equiv.apply_symm_apply] using hj
              have hA := congrArg (A.val *ᵥ ·) hsub
              rw [Matrix.mulVec_mulVec, gl_mul_inv A, Matrix.one_mulVec, Matrix.mulVec_add,
                Matrix.mulVec_mulVec, gl_mul_inv A, Matrix.one_mulVec, hAax] at hA
              exact congrFun hA i
            · simp [permCtrl, hy0, hx0, boolToZMod2_apply, ha0]
            · have hsub : vecBoolToZMod2 (y ∘ Fin.succ) =
                  vecBoolToZMod2 (x ∘ Fin.succ) + fun j ↦ a.1 j.succ :=
                funext fun j ↦ congrFun h j.succ
              have hAi := congrArg (A⁻¹.val *ᵥ ·) hsub
              rw [Matrix.mulVec_add, hAinv_ax] at hAi
              simp only [permCtrl, hy0, hx0, ↓reduceIte, Pi.add_apply]
              have hci := congrFun hAi i
              simpa [Equiv.apply_symm_apply] using hci
          rw [if_congr hiff rfl rfl]
          split_ifs
          · congr 1
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            congr 1
            have haux : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod 2),
                (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
              intro s f
              induction s using Finset.induction with
              | empty => simp
              | insert x' t hxt ih =>
                rw [Finset.prod_insert hxt, Finset.sum_insert hxt, ih]
                rcases zmod2_cases_opt (f x') with h1 | h1 <;>
                  rcases zmod2_cases_opt (∑ i ∈ t, f i) with h2 | h2 <;>
                  simp [h1, h2, ZMod.val_one, show (1 + 1 : ZMod 2) = 0 from rfl]
            rw [haux, haux]
            congr 2
            have hL : (∑ i : Fin n, a.2 i.succ * vecBoolToZMod2 (permCtrl A⁻¹ x) i.succ) =
                ∑ i : Fin n, a.2 i.succ * (A⁻¹.val *ᵥ vecBoolToZMod2 (x ∘ Fin.succ)) i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [permCtrl, hx0, ite_eq_left rfl, vecBoolToZMod2_cons_succ, Equiv.apply_symm_apply]
            rw [hL, hdot_inv]
            rfl
          · rfl
  -- Linear equivalence `genStabSubspace (c(U_A)) ≃ₗ[ZMod 2] ZMod 2 × kerA × kerAT`!
  let e : genStabSubspace (controlledUnitary (cnotUnitary A)) ≃ₗ[ZMod 2]
      ZMod 2 × kerA × kerAT :=
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨a.2 0, ⟨fun i ↦ a.1 i.succ, ((hmem_iff a).mp ha).2.1⟩,
          ⟨fun i ↦ a.2 i.succ, ((hmem_iff a).mp ha).2.2⟩⟩
      invFun := fun ⟨z0, ⟨ax, hax⟩, ⟨az, haz⟩⟩ ↦
        ⟨(Fin.cons 0 ax, Fin.cons z0 az),
          (hmem_iff _).mpr ⟨rfl, by simpa using hax, by simpa using haz⟩⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · funext k; refine Fin.cases ((hmem_iff a).mp ha).1.symm (fun _ ↦ rfl) k
        · funext k; refine Fin.cases rfl (fun _ ↦ rfl) k
      right_inv := fun ⟨z0, ⟨ax, hax⟩, ⟨az, haz⟩⟩ ↦ by
        apply Prod.ext rfl; apply Prod.ext <;> apply Subtype.ext <;> funext i <;> rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_eq : Module.finrank (ZMod 2) kerAT = lam := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A.val + 1))
    have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A.valᵀ + 1))
    have htr : (A.valᵀ + 1).rank = (A.val + 1).rank := by
      rw [show A.valᵀ + 1 = (A.val + 1)ᵀ by simp, Matrix.rank_transpose]
    have hr1 : Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (A.val + 1))) =
        (A.val + 1).rank := rfl
    have hr2 : Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (A.valᵀ + 1))) =
        (A.valᵀ + 1).rank := rfl
    have hfin : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    rw [hr1, hfin] at h1
    rw [hr2, htr, hfin] at h2
    change (A.val + 1).rank + lam = n at h1
    change (A.val + 1).rank + Module.finrank (ZMod 2) kerAT = n at h2
    omega
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hker_eq]
  change 1 + (lam + lam) = 2 * lam + 1
  omega

/-- Sharp cardinality form of Lemma 8 (`thm:eigenstabs`, requiring `A ≠ 1`). -/
theorem card_genStab_controlled_cnot {n : ℕ} {A : GL (Fin n) (ZMod 2)} (hA : A ≠ 1) :
    let lam := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))
    (genStab (controlledUnitary (cnotUnitary A))).card = 2 ^ (2 * lam + 1) := by
  intro lam
  rw [card_genStab_eq_two_pow_finrank, finrank_genStabSubspace_controlled_cnot hA]

/-- Exact unitary stabilizer nullity of `c(U_A)` for `A ≠ 1`: `ν(c(U_A)) = 2(n - λ) + 1`. -/
theorem unitaryStabilizerNullity_controlled_cnot {n : ℕ} {A : GL (Fin n) (ZMod 2)} (hA : A ≠ 1) :
    let lam := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))
    unitaryStabilizerNullity (controlledUnitary (cnotUnitary A)) = 2 * (n - lam) + 1 := by
  intro lam
  rw [unitaryStabilizerNullity_eq, finrank_genStabSubspace_controlled_cnot hA]
  have hle : lam ≤ n := by
    calc lam ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le _
      _ = n := by simp
  omega

/-! ### Theorems 7 (`thm:cnotoptimal`), 2 (`thm:cnotcontrolled`), 8 (`thm:depthoptimalapprox`) -/

private lemma toffoli_lower_bound_of_nullity_le {n : ℕ} (A : GL (Fin n) (ZMod 2)) {k : ℕ}
    (hlb : unitaryStabilizerNullity (controlledUnitary (cnotUnitary A)) ≤ 3 * k) :
    2 * (n - Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))) ≤ 3 * k := by
  by_cases hA : A = 1
  · subst hA
    have hlam := (counterexample_eigenstabs_identity n).1
    rw [hlam, Nat.sub_self, mul_zero]; exact Nat.zero_le _
  · have hnu := unitaryStabilizerNullity_controlled_cnot hA
    omega

/-- **Theorem 7 (`thm:cnotoptimal`, ancilla-free + clean ancillas)**: For ANY `n`-qubit CNOT circuit
`A : GL (Fin n) (ZMod 2)` (including `A = 1`) and ANY Clifford+Toffoli circuit `W` implementing
`c(U_A)` with `a` clean ancillas (hence also ancilla-free when `a = 0`), we have
`2 * (n - λ) ≤ 3 * toffoliCount W`, where `λ = dim ker (A + I)`. Thus Theorem 2's `n - c`
Toffoli-count construction is approximately optimal within a factor of `3 / 2`. -/
theorem controlled_cnot_toffoli_lower_bound {n a : ℕ} (A : GL (Fin n) (ZMod 2))
    {W : Circuit (n + 1 + a)} (hW : Circuit.IsOver cliffordToffoliGateSet W)
    (himpl : ImplementsWithCleanAncillas W.matrix (controlledUnitary (cnotUnitary A))) :
    let lam := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))
    2 * (n - lam) ≤ 3 * toffoliCount W :=
  toffoli_lower_bound_of_nullity_le A
    (unitaryStabilizerNullity_le_three_mul_toffoliCount_clean hW himpl)

/-- Ancilla-free specialization of Theorem 7 (`thm:cnotoptimal`). -/
theorem controlled_cnot_toffoli_lower_bound_no_ancilla {n : ℕ} (A : GL (Fin n) (ZMod 2))
    {W : Circuit (n + 1)} (hW : Circuit.IsOver cliffordToffoliGateSet W)
    (hmat : W.matrix = controlledUnitary (cnotUnitary A)) :
    let lam := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))
    2 * (n - lam) ≤ 3 * toffoliCount W :=
  toffoli_lower_bound_of_nullity_le A
    (hmat ▸ unitaryStabilizerNullity_le_three_mul_toffoliCount hW)

/-- Borrowed-ancilla specialization of Theorem 7 (`thm:cnotoptimal`). -/
theorem controlled_cnot_toffoli_lower_bound_borrowed {n a : ℕ} (A : GL (Fin n) (ZMod 2))
    {W : Circuit (n + 1 + a)} (hW : Circuit.IsOver cliffordToffoliGateSet W)
    (himpl : ImplementsWithBorrowedAncillas W.matrix (controlledUnitary (cnotUnitary A))) :
    let lam := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))
    2 * (n - lam) ≤ 3 * toffoliCount W :=
  toffoli_lower_bound_of_nullity_le A
    (unitaryStabilizerNullity_le_three_mul_toffoliCount_borrowed hW himpl)

private lemma ker_toLin_add_eq_ker_mulVecLin_sub {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    LinearMap.ker (Matrix.toLin' (A.val + 1)) = LinearMap.ker (A.val - 1).mulVecLin := by
  congr 1
  ext v i
  simp [Matrix.toLin'_apply, CharTwo.sub_eq_add]

/-- **Theorem 2 (`thm:cnotcontrolled`, combined upper + approximate optimality)**:
Given any `n`-qubit CNOT parity matrix `A : GL (Fin n) (ZMod 2)` and any primary RCF `rcf` of `A`,
let `c` be the number of `(x + 1)^d` blocks in `rcf`. Then:
1. `c(U_A)` can be constructed without ancillas over `cliffordToffoliGateSet` using exactly
   `n - c` Toffoli gates; and
2. this Toffoli count is approximately optimal within a factor of `3 / 2` against any
   Clifford+Toffoli circuit implementing `c(U_A)` (with arbitrary clean ancillas):
   `2 * toffoliCount W ≤ 3 * toffoliCount W'`. -/
theorem controlled_cnot_approx_optimal {n : ℕ} (A : GL (Fin n) (ZMod 2))
    (rcf : PrimaryRCF A.val) :
    let c := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
      rcf.irred i = Polynomial.X + 1).card
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary A) ∧
      toffoliCount W = n - c ∧
      ∀ {a : ℕ} {W' : Circuit (n + 1 + a)},
        Circuit.IsOver cliffordToffoliGateSet W' →
        ImplementsWithCleanAncillas W'.matrix (controlledUnitary (cnotUnitary A)) →
        2 * toffoliCount W ≤ 3 * toffoliCount W' := by
  intro c
  obtain ⟨W, hW_over, hW_mat, hW_cnt⟩ := controlled_cnot_toffoliCount A
  have hlam : c = Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1))) := by
    rw [ker_toLin_add_eq_ker_mulVecLin_sub]
    exact eigenblocks_eq_finrank_ker A rcf
  have hW_cnt' : toffoliCount W = n - c := by
    rw [hlam, ker_toLin_add_eq_ker_mulVecLin_sub]; exact hW_cnt
  refine ⟨W, hW_over, hW_mat, hW_cnt', ?_⟩
  intro a W' hW'_over hW'_impl
  have hlb := controlled_cnot_toffoli_lower_bound A hW'_over hW'_impl
  change 2 * (n - Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))) ≤
    3 * toffoliCount W' at hlb
  rw [hW_cnt', hlam]
  exact hlb

/-- **Theorem 8 (`thm:depthoptimalapprox`)**:
For any `n`, `A : GL (Fin n) (ZMod 2)`, and primary RCF `rcf` of `A`:
1. The constant-depth ancilla-free construction of Theorem 3 (`toffoliDepth W₃ ≤ 12`) has
   Toffoli-count optimal within a factor of `6` (`toffoliCount W₃ ≤ 6 * toffoliCount W'`)
   against any Clifford+Toffoli circuit implementing `c(U_A)` with arbitrary clean ancillas; and
2. The Toffoli-depth-1 measurement-assisted construction of Theorem 4 (reduced-block form using
   `2n - 1` clean ancillas) has Toffoli-count optimal within a factor of `3`
   (`toffoliCount pre₄ ≤ 3 * toffoliCount W'`) against any Clifford+Toffoli circuit implementing
   `c(U_A)` with arbitrary clean ancillas. -/
theorem depth_constructions_approx_optimal {n : ℕ}
    (A : GL (Fin n) (ZMod 2)) (rcf : PrimaryRCF A.val) :
    (∃ W₃ : Circuit (n + 1),
      Circuit.IsOver cliffordToffoliGateSet W₃ ∧
      Circuit.matrix W₃ = controlledUnitary (cnotUnitary A) ∧
      toffoliDepth W₃ ≤ 12 ∧
      ∀ {a : ℕ} {W' : Circuit (n + 1 + a)},
        Circuit.IsOver cliffordToffoliGateSet W' →
        ImplementsWithCleanAncillas W'.matrix (controlledUnitary (cnotUnitary A)) →
        toffoliCount W₃ ≤ 6 * toffoliCount W') ∧
    (∃ (k : ℕ) (meas : Fin k ↪ Fin (2 * n - 1)) (pre₄ : Circuit (n + 1 + (2 * n - 1)))
      (corr₄ : (Fin k → Bool) → Circuit (n + 1 + (2 * n - 1))),
      Circuit.IsOver cliffordToffoliGateSet pre₄ ∧
      ImplementsWithXMeasurement meas pre₄ corr₄ (controlledUnitary (cnotUnitary A)) ∧
      toffoliDepth pre₄ ≤ 1 ∧
      ∀ {a : ℕ} {W' : Circuit (n + 1 + a)},
        Circuit.IsOver cliffordToffoliGateSet W' →
        ImplementsWithCleanAncillas W'.matrix (controlledUnitary (cnotUnitary A)) →
        toffoliCount pre₄ ≤ 3 * toffoliCount W') := by
  let c := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦ rcf.irred i = Polynomial.X + 1).card
  let c' := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
    (rcf.irred i ^ rcf.exp i).natDegree = 1).card
  have h2x : n - c' ≤ 2 * (n - c) := (sub_oneBlocks_le_two_mul_sub_xp1Blocks A rcf).2
  have hlam : c = Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1))) := by
    rw [ker_toLin_add_eq_ker_mulVecLin_sub]
    exact eigenblocks_eq_finrank_ker A rcf
  constructor
  · obtain ⟨W₃, hW₃_over, hW₃_mat, hW₃_dep, hW₃_cnt⟩ :=
      controlled_cnot_constant_depth_of_rcf A rcf
    refine ⟨W₃, hW₃_over, hW₃_mat, hW₃_dep, fun {a} {W'} hW'_over hW'_impl ↦ ?_⟩
    have hlb := controlled_cnot_toffoli_lower_bound A hW'_over hW'_impl
    change 2 * (n - Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))) ≤
      3 * toffoliCount W' at hlb
    rw [← hlam] at hlb
    change toffoliCount W₃ ≤ 2 * (n - c') at hW₃_cnt
    omega
  · obtain ⟨meas, pre₄, corr₄, hpre_over, himpl, hdep_le, _, hcnt_eq⟩ :=
      controlled_cnot_depth_one_of_rcf A rcf
    refine ⟨n - c', meas, pre₄, corr₄, hpre_over, himpl, hdep_le,
      fun {a} {W'} hW'_over hW'_impl ↦ ?_⟩
    have hlb := controlled_cnot_toffoli_lower_bound A hW'_over hW'_impl
    change 2 * (n - Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A.val + 1)))) ≤
      3 * toffoliCount W' at hlb
    rw [← hlam] at hlb
    change toffoliCount pre₄ = n - c' at hcnt_eq
    omega

end Papers.arxiv_2512_24982

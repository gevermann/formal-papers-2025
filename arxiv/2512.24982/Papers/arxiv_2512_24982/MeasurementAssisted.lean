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

public import Papers.arxiv_2512_24982.ControlledCNOT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Measurement-Assisted Circuit Semantics and Elementary Clifford Matrix Actions

This module defines `ImplementsWithXMeasurement` (exact Kraus-operator semantics for circuits with
mid-circuit $X$-basis measurements and classically conditioned Clifford corrections) and proves the
binary uncomputation identity `zmod2_uncompute_identity` and main-register Clifford conjugation
(`implementsWithXMeasurement_conj_clifford`) used in Theorem 4 and Theorem 8 of `arXiv:2512.24982`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Measurement-assisted circuit semantics -/

/-- A parallel layer of Hadamard gates applied to the wires `meas 0, ..., meas (k - 1)`. -/
noncomputable def hadamardLayer {N k : ℕ} (meas : Fin k ↪ Fin N) : Circuit N :=
  (List.finRange k).map fun j ↦ placedH (meas j)

/-- Orthogonal projector onto measurement outcome `μ : Fin k → Bool` on the wires `meas`. -/
noncomputable def projBasis {N k : ℕ} (meas : Fin k ↪ Fin N) (μ : Fin k → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun z ↦ if (fun j ↦ z (meas j)) = μ then 1 else 0

theorem projBasis_mul_apply {N k : ℕ} (meas : Fin k ↪ Fin N) (μ : Fin k → Bool)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    (projBasis meas μ * M) y x = (if (fun j ↦ y (meas j)) = μ then 1 else 0) * M y x := by
  rw [projBasis, Matrix.mul_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hz; simp [Matrix.diagonal_apply_ne' _ hz]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- Embed a basis string `x : Fin m → Bool` into `Fin (m + a) → Bool` by setting all `a` ancilla
qubits to `false` (`|0⟩`). -/
def padZero {m a : ℕ} (x : Fin m → Bool) : Fin (m + a) → Bool :=
  fun q ↦ if h : q.1 < m then x ⟨q.1, h⟩ else false

theorem padZero_main {m a : ℕ} (x : Fin m → Bool) (i : Fin m) :
    padZero (a := a) x (mainEmb m a i) = x i := by
  simp [padZero, i.2]

theorem padZero_anc {m a : ℕ} (x : Fin m → Bool) (j : Fin a) :
    padZero (a := a) x (ancEmb m a j) = false := by
  have h : ¬(m + j.1 < m) := by omega
  simp [padZero, h]

/-- Exact deterministic implementation of an `m`-qubit unitary `U` using `a` clean ancillas,
pre-measurement circuit `pre`, $X$-basis measurement of `k` ancillas indexed by `meas`, and
outcome-conditioned Clifford correction circuits `corr μ`.

For every measurement outcome `μ : Fin k → Bool`, applying `pre`, measuring the `meas` ancillas
in the $X$-basis (applying `H^{\otimes k}` and projecting onto `|μ⟩`), and applying `corr μ`
maps `|x⟩ ⊗ |0^a⟩` to `(2^{-k/2}) (U |x⟩) ⊗ |0^a⟩`. Thus every outcome succeeds deterministically
with uniform probability `2^{-k}` and leaves all `a` clean ancillas reset to `|0^a⟩`. -/
@[expose] def ImplementsWithXMeasurement {m a k : ℕ} (meas : Fin k ↪ Fin a)
    (pre : Circuit (m + a)) (corr : (Fin k → Bool) → Circuit (m + a))
    (U : unitaryGroup (Fin m → Bool) ℂ) : Prop :=
  (∀ μ : Fin k → Bool, Circuit.IsOver cliffordGateSet (corr μ)) ∧
  ∀ (μ : Fin k → Bool) (z : Fin (m + a) → Bool) (x : Fin m → Bool),
    ((corr μ).matrix.1 * projBasis (meas.trans (ancEmb m a)) μ *
        (hadamardLayer (meas.trans (ancEmb m a))).matrix.1 * pre.matrix.1) z (padZero x) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ k *
        if (∀ j : Fin a, z (ancEmb m a j) = false) then
          U.1 (fun i ↦ z (mainEmb m a i)) x
        else 0

/-! ### Binary algebraic identity for measurement-based uncomputation -/

/-- Over `ZMod 2`, for `A ∈ GL_k(ZMod 2)` and `D = A + I`, setting `y = A^a x` satisfies
`D y + a (A + A⁻¹) y = D x` (`main.tex:323-328`). -/
theorem zmod2_uncompute_identity {k : ℕ} (A : GL (Fin k) (ZMod 2)) (a : Bool)
    (x : Fin k → ZMod 2) :
    let D : Matrix (Fin k) (Fin k) (ZMod 2) := A.val + 1
    let y : Fin k → ZMod 2 := if a then A.val *ᵥ x else x
    D *ᵥ y + (if a then (A.val + A.inv) *ᵥ y else 0) = D *ᵥ x := by
  intro D y
  cases a
  · simp [y]
  · simp only [y, ↓reduceIte, D]
    rw [← Matrix.add_mulVec, Matrix.mulVec_mulVec]
    have hcoeff : ((A.val + 1) + (A.val + A.inv)) * A.val = A.val + 1 := by
      have h2 : ∀ M : Matrix (Fin k) (Fin k) (ZMod 2), M + M = 0 := by
        intro M; ext i j
        change M i j + M i j = 0
        exact CharTwo.add_self_eq_zero _
      have hAA : A.val + 1 + (A.val + A.inv) = 1 + A.inv := by
        calc A.val + 1 + (A.val + A.inv)
            = (A.val + A.val) + (1 + A.inv) := by abel
          _ = 0 + (1 + A.inv) := by rw [h2]
          _ = 1 + A.inv := zero_add _
      rw [hAA, add_mul, Matrix.one_mul, A.inv_val]
    rw [hcoeff]

/-! ### Basis-action lemmas for elementary Clifford, phase, and permutation circuits -/

theorem zmod2_neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h2 : (2 : ZMod 2).val = 0 := rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [h0, h1, h2]

theorem prod_neg_one_pow_zmod2 {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, zmod2_neg_one_pow_add, ih]

theorem neg_one_pow_bool_and (a b : Bool) :
    (if a && b then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (boolToZMod2 a * boolToZMod2 b).val := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  cases a <;> cases b <;> simp [boolToZMod2_apply, h1]

theorem neg_one_pow_bool_val (a : Bool) :
    (if a then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (boolToZMod2 a).val := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  cases a <;> simp [boolToZMod2_apply, h1]

theorem placedH_matrix_apply {N : ℕ} (q : Fin N) (y x : Fin N → Bool) :
    ((placedH q).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if (∀ j, j ≠ q → y j = x j) then
        (Real.sqrt 2 : ℂ)⁻¹ * (if y q && x q then -1 else 1)
      else 0 := by
  rw [placedH_matrix, place_apply, Gate.hadamard_apply]
  have hiff : (∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j) ↔ (∀ j, j ≠ q → y j = x j) := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj (by simpa [wire1_apply] using hi.symm))
    · intro h j hj; exact h j (fun heq ↦ hj ⟨0, by simp [wire1_apply, heq]⟩)
  rw [if_congr hiff rfl rfl]
  by_cases h : ∀ j, j ≠ q → y j = x j
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Function.comp_apply, wire1_apply, Complex.ofReal_inv]
    rw [mul_comm]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem hadamardLayer_matrix_apply {N k : ℕ} (meas : Fin k ↪ Fin N) (y x : Fin N → Bool) :
    ((hadamardLayer meas).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if (∀ q, (¬∃ j : Fin k, meas j = q) → y q = x q) then
        ((Real.sqrt 2 : ℂ)⁻¹) ^ k *
          ∏ j : Fin k, (if y (meas j) && x (meas j) then (-1 : ℂ) else 1)
      else 0 := by
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      ∀ (y x : Fin N → Bool),
        (Circuit.matrix (l.map fun j ↦ placedH (meas j)) : Matrix _ _ ℂ) y x =
          if (∀ q, (¬∃ j ∈ l, meas j = q) → y q = x q) then
            ((Real.sqrt 2 : ℂ)⁻¹) ^ l.length *
              (l.map fun j ↦ if y (meas j) && x (meas j) then (-1 : ℂ) else 1).prod
          else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ y x
      simp only [List.map_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply,
        List.not_mem_nil, false_and, exists_false, not_false_eq_true, forall_const,
        List.length_nil, pow_zero, List.prod_nil, mul_one]
      have hiff : y = x ↔ ∀ q, y q = x q := funext_iff
      exact if_congr hiff rfl rfl
    | cons a l ih =>
      intro hnd y x
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
      simp_rw [ih hlnd, placedH_matrix_apply]
      let z0 : Fin N → Bool := Function.update x (meas a) (y (meas a))
      have hsum : ∑ z : Fin N → Bool,
          (if ∀ q, (¬∃ j ∈ l, meas j = q) → y q = z q then
            ((Real.sqrt 2 : ℂ)⁻¹) ^ l.length *
              (l.map fun j ↦ if y (meas j) && z (meas j) then (-1 : ℂ) else 1).prod else 0) *
          (if ∀ j, j ≠ meas a → z j = x j then
            (Real.sqrt 2 : ℂ)⁻¹ * (if z (meas a) && x (meas a) then -1 else 1) else 0) =
          (if ∀ q, (¬∃ j ∈ l, meas j = q) → y q = z0 q then
            ((Real.sqrt 2 : ℂ)⁻¹) ^ l.length *
              (l.map fun j ↦ if y (meas j) && z0 (meas j) then (-1 : ℂ) else 1).prod else 0) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (if y (meas a) && x (meas a) then -1 else 1)) := by
        rw [Finset.sum_eq_single z0]
        · have hz0_off : ∀ j, j ≠ meas a → z0 j = x j := fun j hj ↦ Function.update_of_ne hj _ _
          rw [ite_eq_left hz0_off]
          simp [z0]
        · intro z _ hz
          by_cases hz_off : ∀ j, j ≠ meas a → z j = x j
          · have hza : z (meas a) ≠ y (meas a) := by
              intro hEq
              apply hz
              funext j
              by_cases hja : j = meas a
              · subst hja; simp [z0, hEq]
              · rw [hz_off j hja]; simp [z0, hja]
            have hnot : ¬∀ q, (¬∃ j ∈ l, meas j = q) → y q = z q := by
              intro hall
              have := hall (meas a) (by
                rintro ⟨j, hjl, hjEq⟩
                exact hanl (meas.injective hjEq ▸ hjl))
              exact hza this.symm
            rw [ite_eq_right hnot, zero_mul]
          · rw [ite_eq_right hz_off, mul_zero]
        · intro h; exact absurd (Finset.mem_univ z0) h
      rw [hsum]
      have hcond : (∀ q, (¬∃ j ∈ l, meas j = q) → y q = z0 q) ↔
          (∀ q, (¬∃ j ∈ a :: l, meas j = q) → y q = x q) := by
        constructor
        · intro h q hq
          have hqa : q ≠ meas a := fun hEq ↦ hq ⟨a, List.mem_cons_self, hEq.symm⟩
          have hql : ¬∃ j ∈ l, meas j = q := fun ⟨j, hjl, hj⟩ ↦
            hq ⟨j, List.mem_cons_of_mem _ hjl, hj⟩
          simpa [z0, Function.update_of_ne hqa] using h q hql
        · intro h q hql
          by_cases hqa : q = meas a
          · subst hqa; simp [z0]
          · simp only [z0, Function.update_of_ne hqa]
            refine h q ?_
            rintro ⟨j, hj, hjEq⟩
            rcases List.mem_cons.mp hj with rfl | hjl
            · exact hqa hjEq.symm
            · exact hql ⟨j, hjl, hjEq⟩
      rw [if_congr hcond rfl rfl]
      by_cases h : ∀ q, (¬∃ j ∈ a :: l, meas j = q) → y q = x q
      · rw [ite_eq_left h, ite_eq_left h]
        have hmap : l.map (fun j ↦ if y (meas j) && z0 (meas j) then (-1 : ℂ) else 1) =
            l.map (fun j ↦ if y (meas j) && x (meas j) then (-1 : ℂ) else 1) := by
          refine List.map_congr_left fun j hjl ↦ ?_
          have hne : meas j ≠ meas a := fun hEq ↦ hanl (meas.injective hEq ▸ hjl)
          simp [z0, Function.update_of_ne hne]
        rw [hmap, List.length_cons, List.map_cons, List.prod_cons, pow_succ]
        ring
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [hadamardLayer, haux (List.finRange k) (List.nodup_finRange k) y x]
  have hcond : (∀ q, (¬∃ j ∈ List.finRange k, meas j = q) → y q = x q) ↔
      (∀ q, (¬∃ j : Fin k, meas j = q) → y q = x q) := by simp
  rw [if_congr hcond rfl rfl, List.length_finRange, ← Fin.prod_univ_def]

theorem circuitZ_matrix_apply {N : ℕ} (q : Fin N) (y x : Fin N → Bool) :
    ((circuitZ q).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x then (if x q then -1 else 1) else 0 := by
  rw [circuitZ_matrix, place_apply, Gate.pauliZ_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [wire1_apply]; rfl
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hne : (y ∘ wire1 q) 0 ≠ (x ∘ wire1 q) 0 := fun hcomp ↦ by
        apply hyx; funext j
        by_cases hjq : j = q
        · subst hjq; simpa [wire1_apply] using hcomp
        · exact hoff j (by rintro ⟨i, hi⟩; exact hjq (by simpa [wire1_apply] using hi.symm))
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

theorem circuitCZ_matrix_apply {N : ℕ} (c t : Fin N) (h : c ≠ t) (y x : Fin N → Bool) :
    ((circuitCZ c t h).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x then (if x c && x t then -1 else 1) else 0 := by
  rw [circuitCZ_matrix, place_apply, czGate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [wire2_zero, wire2_one]
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hne : y ∘ wire2 c t h ≠ x ∘ wire2 c t h := fun hcomp ↦ by
        apply hyx; funext j
        by_cases hjc : j = c
        · subst hjc; simpa [wire2_zero] using congrFun hcomp 0
        · by_cases hjt : j = t
          · subst hjt; simpa [wire2_one] using congrFun hcomp 1
          · exact hoff j (by
              rintro ⟨i, hi⟩; fin_cases i
              · exact hjc (by simpa [wire2_zero] using hi.symm)
              · exact hjt (by simpa [wire2_one] using hi.symm))
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

theorem circuitX_matrix_apply {N : ℕ} (q : Fin N) (y x : Fin N → Bool) :
    ((circuitX q).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = Function.update x q (!x q) then 1 else 0 := by
  rw [circuitX_matrix, place_apply, Gate.not_apply]
  have hiff : ((∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j) ∧
      y ∘ wire1 q = fun _ ↦ !(x ∘ wire1 q) 0) ↔ y = Function.update x q (!x q) := by
    constructor
    · rintro ⟨hoff, hon⟩; funext j
      by_cases hjq : j = q
      · subst hjq; simp only [Function.update_self]
        simpa [wire1_apply] using congrFun hon 0
      · rw [Function.update_of_ne hjq]
        exact hoff j (by rintro ⟨i, hi⟩; exact hjq (by simpa [wire1_apply] using hi.symm))
    · intro hy; subst hy
      refine ⟨fun j hj ↦ Function.update_of_ne (fun h ↦ hj ⟨0, by simp [wire1_apply, h]⟩) _ _, ?_⟩
      funext i; simp [wire1_apply]
  rw [← ite_and, if_congr hiff rfl rfl]

theorem perm_mul_perm_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M₁ M₂ : Matrix α α ℂ) (f₁ f₂ : α → α)
    (h₁ : ∀ y x, M₁ y x = if y = f₁ x then 1 else 0)
    (h₂ : ∀ y x, M₂ y x = if y = f₂ x then 1 else 0) (y x : α) :
    (M₁ * M₂) y x = if y = f₁ (f₂ x) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f₂ x)]
  · rw [h₁, h₂]; simp
  · intro z _ hz; rw [h₂, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem diag_mul_diag_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M₁ M₂ : Matrix α α ℂ) (d₁ d₂ : α → ℂ)
    (h₁ : ∀ y x, M₁ y x = if y = x then d₁ x else 0)
    (h₂ : ∀ y x, M₂ y x = if y = x then d₂ x else 0) (y x : α) :
    (M₁ * M₂) y x = if y = x then d₁ x * d₂ x else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [h₁, h₂]; by_cases hyx : y = x <;> simp [hyx]
  · intro z _ hz; rw [h₂, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Core building blocks for Theorem 4 on a `k`-qubit subset -/


/-- Conjugating a measurement-assisted implementation of `U` by a main-register Clifford circuit
`C` (prepending `C` to `pre` and appending `C⁻¹` to every `corr μ`) implements `C⁻¹ U C`. -/
theorem implementsWithXMeasurement_conj_clifford {m a k : ℕ} {meas : Fin k ↪ Fin a}
    {pre : Circuit (m + a)} {corr : (Fin k → Bool) → Circuit (m + a)}
    {U : unitaryGroup (Fin m → Bool) ℂ}
    (himpl : ImplementsWithXMeasurement meas pre corr U)
    (C Cinv : Circuit m) (_hC_over : Circuit.IsOver cliffordGateSet C)
    (hCinv_over : Circuit.IsOver cliffordGateSet Cinv)
    (hCinv_mat : Cinv.matrix = C.matrix⁻¹) :
    ImplementsWithXMeasurement meas
      (C.mapWires (mainEmb m a) ++ pre)
      (fun μ ↦ corr μ ++ Cinv.mapWires (mainEmb m a))
      (C.matrix⁻¹ * U * C.matrix) := by
  refine ⟨fun μ ↦ isOver_append (himpl.1 μ) (isOver_mapWires _ hCinv_over), fun μ z x ↦ ?_⟩
  simp only [Circuit.matrix_append, Submonoid.coe_mul, circuit_matrix_mapWires_eq_place, hCinv_mat]
  let K : Matrix (Fin (m + a) → Bool) (Fin (m + a) → Bool) ℂ :=
    (corr μ).matrix.1 * projBasis (meas.trans (ancEmb m a)) μ *
      (hadamardLayer (meas.trans (ancEmb m a))).matrix.1 * pre.matrix.1
  have hK (w : Fin (m + a) → Bool) (x' : Fin m → Bool) :
      K w (padZero x') = ((Real.sqrt 2 : ℂ)⁻¹) ^ k *
        if (∀ j : Fin a, w (ancEmb m a j) = false) then
          U.1 (fun i ↦ w (mainEmb m a i)) x'
        else 0 := himpl.2 μ w x'
  have hL : ((place (mainEmb m a) C.matrix⁻¹).1 * (corr μ).matrix.1 *
      projBasis (meas.trans (ancEmb m a)) μ *
      (hadamardLayer (meas.trans (ancEmb m a))).matrix.1 *
      (pre.matrix.1 * (place (mainEmb m a) C.matrix).1)) z (padZero x) =
      ((place (mainEmb m a) C.matrix⁻¹).1 * K * (place (mainEmb m a) C.matrix).1) z (padZero x)
        := by
    simp only [K, Matrix.mul_assoc]
  rw [hL]
  -- Evaluate `(place (mainEmb m a) V) w (padZero x')` cleanly.
  have hplace_pad (V : unitaryGroup (Fin m → Bool) ℂ) (w : Fin (m + a) → Bool) (x' : Fin m → Bool) :
      (place (mainEmb m a) V).1 w (padZero x') =
        if (∀ j : Fin a, w (ancEmb m a j) = false) then
          V.1 (fun i ↦ w (mainEmb m a i)) x'
        else 0 := by
    rw [place_apply]
    have hiff : (∀ q : Fin (m + a), (¬∃ i : Fin m, mainEmb m a i = q) → w q = padZero x' q) ↔
        (∀ j : Fin a, w (ancEmb m a j) = false) := by
      constructor
      · intro h j
        have hnot : ¬∃ i : Fin m, mainEmb m a i = ancEmb m a j := by
          rintro ⟨i, hi⟩; exact mainEmb_ne_ancEmb m a i j hi
        simpa [padZero_anc] using h (ancEmb m a j) hnot
      · intro h q hq
        have hge : ¬(q.1 < m) := fun hlt ↦ hq ⟨⟨q.1, hlt⟩, Fin.ext rfl⟩
        have hqEq : q = ancEmb m a ⟨q.1 - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hqEq, padZero_anc]; exact h _
    rw [if_congr hiff rfl rfl]
    by_cases hanc : ∀ j : Fin a, w (ancEmb m a j) = false
    · rw [ite_eq_left hanc, ite_eq_left hanc]
      have hcomp : (padZero (a := a) x') ∘ mainEmb m a = x' := funext (padZero_main x')
      rw [hcomp]; rfl
    · rw [ite_eq_right hanc, ite_eq_right hanc]
  -- First compute `(K * place (mainEmb m a) C.matrix) w (padZero x)`.
  have hKC (w : Fin (m + a) → Bool) :
      (K * (place (mainEmb m a) C.matrix).1) w (padZero x) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ k *
          if (∀ j : Fin a, w (ancEmb m a j) = false) then
            (U.1 * C.matrix.1) (fun i ↦ w (mainEmb m a i)) x
          else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [hplace_pad]
    -- Restrict the sum to strings `u` with zero ancillas (bijecting via `padZero` with `Fin m →
    -- Bool`).
    let eSplit : ((Fin m → Bool) × (Fin a → Bool)) ≃ (Fin (m + a) → Bool) :=
      { toFun := fun p q ↦ if h : q.1 < m then p.1 ⟨q.1, h⟩ else p.2 ⟨q.1 - m, by omega⟩
        invFun := fun u ↦ (fun i ↦ u (mainEmb m a i), fun j ↦ u (ancEmb m a j))
        left_inv := fun ⟨u₁, u₂⟩ ↦ by
          ext i
          · simp [i.2]
          · have hge : ¬(m + i.1 < m) := by omega
            simp [hge]
        right_inv := fun u ↦ by
          funext q; by_cases hlt : q.1 < m
          · simp only [dite_eq_left hlt]; rfl
          · simp only [dite_eq_right hlt]; congr 1; apply Fin.ext; simp; omega }
    rw [← Fintype.sum_equiv eSplit _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hzero (u₁ : Fin m → Bool) :
        ∑ u₂ : Fin a → Bool,
          K w (eSplit (u₁, u₂)) *
            (if ∀ j : Fin a, eSplit (u₁, u₂) (ancEmb m a j) = false then
              C.matrix.1 (fun i ↦ eSplit (u₁, u₂) (mainEmb m a i)) x else 0) =
          K w (padZero u₁) * C.matrix.1 u₁ x := by
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · have hpad : eSplit (u₁, fun _ ↦ false) = padZero u₁ := by
          funext q; by_cases hlt : q.1 < m <;> simp [eSplit, padZero, hlt]
        rw [hpad, ite_eq_left (fun j ↦ padZero_anc u₁ j)]
        have hm : (fun i ↦ padZero (a := a) u₁ (mainEmb m a i)) = u₁ := funext (padZero_main u₁)
        rw [hm]
      · intro u₂ _ hu₂
        have hnot : ¬∀ j : Fin a, eSplit (u₁, u₂) (ancEmb m a j) = false := by
          intro hall; apply hu₂; funext j
          have hge : ¬(m + j.1 < m) := by omega
          simpa [eSplit, hge] using hall j
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hzero, hK]
    by_cases hanc : ∀ j : Fin a, w (ancEmb m a j) = false
    · simp only [ite_eq_left hanc, mul_assoc, ← Finset.mul_sum, Matrix.mul_apply]
    · simp [hanc]
  -- Now multiply on the left by `place (mainEmb m a) C.matrix⁻¹`.
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hKC]
  let eSplit : ((Fin m → Bool) × (Fin a → Bool)) ≃ (Fin (m + a) → Bool) :=
    { toFun := fun p q ↦ if h : q.1 < m then p.1 ⟨q.1, h⟩ else p.2 ⟨q.1 - m, by omega⟩
      invFun := fun u ↦ (fun i ↦ u (mainEmb m a i), fun j ↦ u (ancEmb m a j))
      left_inv := fun ⟨u₁, u₂⟩ ↦ by
        ext i
        · simp [i.2]
        · have hge : ¬(m + i.1 < m) := by omega
          simp [hge]
      right_inv := fun u ↦ by
        funext q; by_cases hlt : q.1 < m
        · simp only [dite_eq_left hlt]; rfl
        · simp only [dite_eq_right hlt]; congr 1; apply Fin.ext; simp; omega }
  rw [← Fintype.sum_equiv eSplit _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hzero (w₁ : Fin m → Bool) :
      ∑ w₂ : Fin a → Bool,
        (place (mainEmb m a) C.matrix⁻¹).1 z (eSplit (w₁, w₂)) *
          (((Real.sqrt 2 : ℂ)⁻¹) ^ k *
            if ∀ j : Fin a, eSplit (w₁, w₂) (ancEmb m a j) = false then
              (U.1 * C.matrix.1) (fun i ↦ eSplit (w₁, w₂) (mainEmb m a i)) x else 0) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ k *
          if ∀ j : Fin a, z (ancEmb m a j) = false then
            (C.matrix⁻¹).1 (fun i ↦ z (mainEmb m a i)) w₁ * (U.1 * C.matrix.1) w₁ x
          else 0 := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · have hpad : eSplit (w₁, fun _ ↦ false) = padZero w₁ := by
        funext q; by_cases hlt : q.1 < m <;> simp [eSplit, padZero, hlt]
      rw [hpad, ite_eq_left (fun j ↦ padZero_anc w₁ j), hplace_pad]
      have hm : (fun i ↦ padZero (a := a) w₁ (mainEmb m a i)) = w₁ := funext (padZero_main w₁)
      rw [hm]
      by_cases hanc : ∀ j : Fin a, z (ancEmb m a j) = false
      · simp only [ite_eq_left hanc]; ring
      · simp [hanc]
    · intro w₂ _ hw₂
      have hnot : ¬∀ j : Fin a, eSplit (w₁, w₂) (ancEmb m a j) = false := by
        intro hall; apply hw₂; funext j
        have hge : ¬(m + j.1 < m) := by omega
        simpa [eSplit, hge] using hall j
      rw [ite_eq_right hnot, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hzero]
  by_cases hanc : ∀ j : Fin a, z (ancEmb m a j) = false
  · simp only [ite_eq_left hanc, ← Finset.mul_sum, Matrix.mul_assoc]
    rfl
  · simp [hanc]


end Papers.arxiv_2512_24982

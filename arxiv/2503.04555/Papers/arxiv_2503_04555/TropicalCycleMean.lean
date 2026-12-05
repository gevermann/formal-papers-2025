module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "Cryptoanalysis of a
   tropical triad matrix semiring key exchange protocol", arXiv:2503.04555,
   https://arxiv.org/abs/2503.04555v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2503_04555.TriadSemiring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup

/-!
# Maximum Cycle Mean, Critical Cycles, and Kleene Star over Tropical Matrices

This module develops the walk-weight calculus, maximum cycle mean `λ(A)`, simple and critical
cycles, and the finite Kleene star `A*` over max-tropical matrices `Matrix (Fin n) (Fin n)
(TropicalExt R)` for a strictly ordered field `R`, supporting Section 4 (`Arkiv.tex`, lines
167–181) of `arXiv:2503.04555v1`.

## Main declarations

* `Papers.arxiv_2503_04555.matLE`: entrywise matrix order with `matMul_mono`, `matPow_mono`,
  `smul_matLE_smul`, and tropical `Finset.sup` identities `finset_sum_eq_sup`, `matAdd_apply`,
  `matMul_apply_eq_sup`, `matPow_succ_apply`, `matPow_succ'_apply`, `matPow_succ'_apply_eq_sup`.
* `Papers.arxiv_2503_04555.walkEnd`, `Papers.arxiv_2503_04555.walkWeight`: walk endpoint and
  multiplicative walk weight, with `walkWeight_le_pow_apply` and `exists_walk_eq_pow_apply`.
* `Papers.arxiv_2503_04555.tropRoot`, `Papers.arxiv_2503_04555.cycleMean`,
  `Papers.arxiv_2503_04555.cycleMeanInt`: tropical `k`-th root and maximum cycle mean `λ(A)`,
  with `cycleMean_eq_sup_tuples`, `tropRoot_cycle_tuple_le_cycleMean`,
  `isGreatest_cycleMean_tuples`, `closed_walkWeight_le_cycleMean_pow`,
  `pow_diag_le_cycleMean_pow`, `cycleMean_smul`, `cycleMean_inv_smul`, and
  `cycleMeanInt_not_mem_range_witness`.
* `Papers.arxiv_2503_04555.SimpleCycle`, `Papers.arxiv_2503_04555.IsCriticalCycle`: simple
  directed cycles, critical cycle predicate, and `exists_isCriticalCycle_of_cycleMean_ne_zero`.
* `Papers.arxiv_2503_04555.kleeneStar`: finite Kleene star `∑ k : Fin n, A ^ (k : ℕ)` with
  `pow_le_kleeneStar_of_cycleMean_le_one` and `kleeneStar_mul_kleeneStar_of_cycleMean_le_one`.

## Source correspondence

* `Arkiv.tex` (`arXiv:2503.04555v1`):
  * Lines 167–173 (Definition, maximum cycle mean): `tropRoot`, `cycleMean`, `cycleMeanInt`,
    `cycleMean_eq_sup_tuples`, `tropRoot_cycle_tuple_le_cycleMean`,
    `isGreatest_cycleMean_tuples`, `cycleMeanInt_not_mem_range_witness`, `SimpleCycle`,
    `IsCriticalCycle`, `exists_isCriticalCycle_of_cycleMean_ne_zero`.
  * Lines 175–181 (Definition, Kleene star): `kleeneStar`,
    `pow_le_kleeneStar_of_cycleMean_le_one`, `kleeneStar_mul_kleeneStar_of_cycleMean_le_one`.

## Formalization Notes

* In `Arkiv.tex` (`arXiv:2503.04555v1`), lines 167–173 state the definition of `λ(A)` for
  `A ∈ M_n(𝕋)` (`𝕋 = ℤ ∪ {-∞}`), whereas tropical `k`-th roots divide cycle weights by `k` and
  take values in `TropicalExt R` (`ℚ ∪ {-∞}` or `ℝ ∪ {-∞}`, matching line 184) rather than
  `TropicalInt` (`cycleMeanInt_not_mem_range_witness`).
-/

public section

namespace Papers.arxiv_2503_04555

open scoped Papers.arxiv_2503_04555

/-! ### 1. Entrywise Matrix Order and Tropical Matrix Algebra -/

section MatrixOrder
variable {n : ℕ} {S : Type*}

/-- Entrywise partial order `A ≤ B` on square matrices. -/
def matLE [LE S] (A B : Matrix (Fin n) (Fin n) S) : Prop := ∀ i j, A i j ≤ B i j
/-- Definitional unfolding of `matLE`. -/
theorem matLE_def [LE S] (A B : Matrix (Fin n) (Fin n) S) :
    matLE A B = ∀ i j, A i j ≤ B i j := by rfl
/-- Characterization of entrywise matrix order `matLE`. -/
@[simp] theorem matLE_iff [LE S] {A B : Matrix (Fin n) (Fin n) S} :
    matLE A B ↔ ∀ i j, A i j ≤ B i j := by rfl
/-- Reflexivity of `matLE`. -/
@[refl] theorem matLE_refl [Preorder S] (A : Matrix (Fin n) (Fin n) S) : matLE A A :=
  fun _ _ ↦ le_rfl
/-- Transitivity of `matLE`. -/
theorem matLE_trans [Preorder S] {A B C : Matrix (Fin n) (Fin n) S} (h₁ : matLE A B)
    (h₂ : matLE B C) : matLE A C := fun i j ↦ (h₁ i j).trans (h₂ i j)
/-- Antisymmetry of `matLE`. -/
theorem matLE_antisymm [PartialOrder S] {A B : Matrix (Fin n) (Fin n) S} (h₁ : matLE A B)
    (h₂ : matLE B A) : A = B := by ext i j; exact le_antisymm (h₁ i j) (h₂ i j)

private theorem idem_bot_eq_zero [IdemSemiring S] : (⊥ : S) = 0 :=
  le_antisymm bot_le (zero_le (a := (⊥ : S)))

/-- In any `IdemSemiring`, every finite sum equals the finite supremum. -/
theorem finset_sum_eq_sup {ι : Type*} [IdemSemiring S] (s : Finset ι) (f : ι → S) :
    ∑ i ∈ s, f i = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [idem_bot_eq_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sup_insert, ih, IdemSemiring.add_eq_sup]

private lemma mul_finset_sup {ι : Type*} [IdemSemiring S] (c : S) (s : Finset ι) (f : ι → S) :
    c * s.sup f = s.sup fun i ↦ c * f i := by
  rw [← finset_sum_eq_sup, ← finset_sum_eq_sup, Finset.mul_sum]

/-- Entrywise characterization of matrix addition in an `IdemSemiring`. -/
theorem matAdd_apply [IdemSemiring S] (A B : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (A + B) i j = A i j ⊔ B i j := by rw [Matrix.add_apply, IdemSemiring.add_eq_sup]
/-- Entrywise supremum characterization of matrix multiplication in an `IdemSemiring`. -/
theorem matMul_apply_eq_sup [IdemSemiring S] (A B : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (A * B) i j = Finset.univ.sup fun k ↦ A i k * B k j := by
  rw [Matrix.mul_apply, finset_sum_eq_sup]
/-- Entrywise expansion of `A ^ (t + 1)` via `A ^ t * A`. -/
theorem matPow_succ_apply [Semiring S] (A : Matrix (Fin n) (Fin n) S) (t : ℕ) (i j : Fin n) :
    (A ^ (t + 1)) i j = ∑ k : Fin n, (A ^ t) i k * A k j := by rw [pow_succ, Matrix.mul_apply]
/-- Entrywise expansion of `A ^ (t + 1)` via `A * A ^ t`. -/
theorem matPow_succ'_apply [Semiring S] (A : Matrix (Fin n) (Fin n) S) (t : ℕ) (i j : Fin n) :
    (A ^ (t + 1)) i j = ∑ k : Fin n, A i k * (A ^ t) k j := by rw [pow_succ', Matrix.mul_apply]
/-- Entrywise supremum expansion of `A ^ (t + 1)` in an `IdemSemiring`. -/
theorem matPow_succ'_apply_eq_sup [IdemSemiring S] (A : Matrix (Fin n) (Fin n) S) (t : ℕ)
    (i j : Fin n) : (A ^ (t + 1)) i j = Finset.univ.sup fun k ↦ A i k * (A ^ t) k j := by
  rw [matPow_succ'_apply, finset_sum_eq_sup]
/-- Upper-bound characterization of matrix addition under `matLE`. -/
theorem matLE_add_iff [IdemSemiring S] {A B C : Matrix (Fin n) (Fin n) S} :
    matLE (A + B) C ↔ matLE A C ∧ matLE B C := by
  simp only [matLE_iff, matAdd_apply, sup_le_iff, forall_and]
/-- Left summand is bounded above by `A + B` under `matLE`. -/
theorem matLE_add_left [IdemSemiring S] (A B : Matrix (Fin n) (Fin n) S) :
    matLE A (A + B) := fun i j ↦ by rw [matAdd_apply]; exact le_sup_left
/-- Right summand is bounded above by `A + B` under `matLE`. -/
theorem matLE_add_right [IdemSemiring S] (A B : Matrix (Fin n) (Fin n) S) :
    matLE B (A + B) := fun i j ↦ by rw [matAdd_apply]; exact le_sup_right
/-- Monotonicity of matrix multiplication under `matLE`. -/
theorem matMul_mono [IdemSemiring S] {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) S}
    (hA : matLE A₁ A₂) (hB : matLE B₁ B₂) : matLE (A₁ * B₁) (A₂ * B₂) := fun i j ↦ by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul' (hA i k) (hB k j)
/-- Monotonicity of matrix powers under `matLE`. -/
theorem matPow_mono [IdemSemiring S] {A B : Matrix (Fin n) (Fin n) S}
    (h : matLE A B) (t : ℕ) : matLE (A ^ t) (B ^ t) := by
  induction t with
  | zero => simp only [pow_zero, matLE_refl]
  | succ t ih => rw [pow_succ, pow_succ]; exact matMul_mono ih h
/-- Monotonicity of scalar multiplication on matrices under `matLE`. -/
theorem smul_matLE_smul [IdemCommSemiring S] (c : S) {A B : Matrix (Fin n) (Fin n) S}
    (h : matLE A B) : matLE (c • A) (c • B) := fun i j ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_le_mul_right (h i j) c
/-- Matrix powers factor out scalar powers over a commutative semiring. -/
theorem smul_matPow [CommSemiring S] (c : S) (A : Matrix (Fin n) (Fin n) S) (t : ℕ) :
    (c • A) ^ t = c ^ t • A ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]

end MatrixOrder

/-! ### 2. Walk Weight Calculus -/

section WalkWeight

private lemma getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i] = l[j] := by subst h; rfl

/-- Terminal vertex of a walk starting at `i` and following vertex list `steps`. -/
def walkEnd {n : ℕ} (i : Fin n) : List (Fin n) → Fin n
  | [] => i
  | j :: js => walkEnd j js
/-- Empty walk ends at its starting vertex. -/
@[simp, grind =] theorem walkEnd_nil {n : ℕ} (i : Fin n) : walkEnd i [] = i := by rfl
/-- Cons step advances the starting vertex of `walkEnd`. -/
@[simp, grind =] theorem walkEnd_cons {n : ℕ} (i j : Fin n) (js : List (Fin n)) :
    walkEnd i (j :: js) = walkEnd j js := by rfl
/-- Endpoint of a concatenated walk splits sequentially. -/
@[simp] theorem walkEnd_append {n : ℕ} (i : Fin n) (l₁ l₂ : List (Fin n)) :
    walkEnd i (l₁ ++ l₂) = walkEnd (walkEnd i l₁) l₂ := by
  induction l₁ generalizing i with | nil => rfl | cons j js ih => simp [ih]

private lemma walkEnd_eq_getElem {n : ℕ} (i : Fin n) {l : List (Fin n)} (hl : 0 < l.length) :
    walkEnd i l = l[l.length - 1] := by
  induction l generalizing i with
  | nil => simp at hl
  | cons j js ih =>
    cases js with
    | nil => simp
    | cons k ks =>
      simp only [walkEnd_cons, List.length_cons, Nat.add_sub_cancel]; exact ih j (by simp)

/-- Multiplicative weight of a walk starting at `i` along `steps` in `A`. -/
def walkWeight {n : ℕ} {S : Type*} [Mul S] [One S] (A : Matrix (Fin n) (Fin n) S)
    (i : Fin n) : List (Fin n) → S
  | [] => 1
  | j :: js => A i j * walkWeight A j js
/-- Weight of the empty walk is `1`. -/
@[simp, grind =] theorem walkWeight_nil {n : ℕ} {S : Type*} [Mul S] [One S]
    (A : Matrix (Fin n) (Fin n) S) (i : Fin n) : walkWeight A i [] = 1 := by rfl
/-- Weight of a nonempty step `j :: js` multiplies `A i j` by the tail walk weight. -/
@[simp, grind =] theorem walkWeight_cons {n : ℕ} {S : Type*} [Mul S] [One S]
    (A : Matrix (Fin n) (Fin n) S) (i j : Fin n) (js : List (Fin n)) :
    walkWeight A i (j :: js) = A i j * walkWeight A j js := by rfl
/-- Multiplicativity of `walkWeight` under walk concatenation. -/
@[simp] theorem walkWeight_append {n : ℕ} {S : Type*} [Monoid S] (A : Matrix (Fin n) (Fin n) S)
    (i : Fin n) (l₁ l₂ : List (Fin n)) :
    walkWeight A i (l₁ ++ l₂) = walkWeight A i l₁ * walkWeight A (walkEnd i l₁) l₂ := by
  induction l₁ generalizing i with | nil => simp | cons j js ih => simp [ih, mul_assoc]

/-- Every walk weight is bounded above by the corresponding matrix power entry. -/
theorem walkWeight_le_pow_apply {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (i : Fin n)
    (steps : List (Fin n)) :
    walkWeight A i steps ≤ (A ^ steps.length) i (walkEnd i steps) := by
  induction steps generalizing i with
  | nil => simp
  | cons k ks ih =>
    calc walkWeight A i (k :: ks)
      _ = A i k * walkWeight A k ks := rfl
      _ ≤ A i k * (A ^ ks.length) k (walkEnd k ks) := mul_le_mul_right (ih k) (A i k)
      _ ≤ Finset.univ.sup (fun m ↦ A i m * (A ^ ks.length) m (walkEnd k ks)) :=
        Finset.le_sup (f := fun m ↦ A i m * (A ^ ks.length) m (walkEnd k ks)) (Finset.mem_univ k)
      _ = (A ^ (k :: ks).length) i (walkEnd i (k :: ks)) := by
        rw [← matPow_succ'_apply_eq_sup, List.length_cons, walkEnd_cons]

/-- For every positive integer `t` and vertices `i, j`, some `t`-step walk from `i` to `j`
achieves `(A ^ t) i j`. -/
theorem exists_walk_eq_pow_apply {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix (Fin n) (Fin n) (TropicalExt R)) {t : ℕ} (ht : 0 < t)
    (i j : Fin n) : ∃ steps : List (Fin n),
      steps.length = t ∧ walkEnd i steps = j ∧ walkWeight A i steps = (A ^ t) i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  induction m generalizing i with
  | zero => exact ⟨[j], rfl, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
      (fun k ↦ A i k * (A ^ (m + 1)) k j)
    rw [← matPow_succ'_apply_eq_sup] at hk
    obtain ⟨ks, hlen, hend, hw⟩ := ih k (Nat.succ_pos m)
    exact ⟨k :: ks, by simp [hlen], by simpa using hend, by rw [walkWeight_cons, hw, hk]⟩

/-- For any `t : ℕ` and nonzero power entry `(A ^ t) i j ≠ 0`, some `t`-step walk from `i` to `j`
achieves `(A ^ t) i j`. -/
theorem exists_walk_eq_pow_apply_of_ne_zero {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix (Fin n) (Fin n) (TropicalExt R)) {t : ℕ} {i j : Fin n}
    (h : (A ^ t) i j ≠ 0) : ∃ steps : List (Fin n),
      steps.length = t ∧ walkEnd i steps = j ∧ walkWeight A i steps = (A ^ t) i j := by
  cases t with
  | zero =>
    have hij : i = j := by by_contra hne; exact h (by simp [pow_zero, hne])
    subst hij; exact ⟨[], rfl, rfl, by simp⟩
  | succ t => exact exists_walk_eq_pow_apply A (Nat.succ_pos t) i j

private lemma not_nodup_of_length_gt {n : ℕ} {l : List (Fin n)} (h : n < l.length) :
    ¬ l.Nodup := fun hnd ↦ by
  have hcard := Fintype.card_le_of_injective _ (List.nodup_iff_injective_getElem.mp hnd)
  simp only [Fintype.card_fin] at hcard; omega

private lemma exists_split_of_not_nodup {α : Type*} {l : List α} (h : ¬ l.Nodup) :
    ∃ (x : α) (l₁ l₂ l₃ : List α), l = l₁ ++ x :: l₂ ++ x :: l₃ := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.nodup_cons, not_and_or] at h
    rcases h with ha | hnd
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem (not_not.mp ha); exact ⟨a, [], l₂, l₃, rfl⟩
    · obtain ⟨x, l₁, l₂, l₃, rfl⟩ := ih hnd; exact ⟨x, a :: l₁, l₂, l₃, rfl⟩

private lemma exists_cycle_split_of_not_nodup {n : ℕ} {i : Fin n} {steps : List (Fin n)}
    (h : ¬ steps.Nodup) : ∃ (x : Fin n) (p₁ c p₂ : List (Fin n)),
      p₁ ≠ [] ∧ c ≠ [] ∧ steps = p₁ ++ c ++ p₂ ∧ walkEnd i p₁ = x ∧ walkEnd x c = x := by
  obtain ⟨x, l₁, l₂, l₃, hEq⟩ := exists_split_of_not_nodup h
  exact ⟨x, l₁ ++ [x], l₂ ++ [x], l₃, by simp, by simp,
    by simpa [List.append_assoc] using hEq, by simp, by simp⟩

private lemma exists_cons_cycle_split_of_not_nodup {n : ℕ} {i : Fin n} {steps : List (Fin n)}
    (h : ¬ (i :: steps).Nodup) : ∃ (x : Fin n) (p₁ c p₂ : List (Fin n)),
      c ≠ [] ∧ steps = p₁ ++ c ++ p₂ ∧ walkEnd i p₁ = x ∧ walkEnd x c = x := by
  obtain ⟨x, l₁, l₂, l₃, hEq⟩ := exists_split_of_not_nodup h
  cases l₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩; exact ⟨i, [], l₂ ++ [i], l₃, by simp, by simp, rfl, by simp⟩
  | cons a l₁' =>
    simp only [List.cons_append, List.cons.injEq] at hEq
    rcases hEq with ⟨_, rfl⟩
    exact ⟨x, l₁' ++ [x], l₂ ++ [x], l₃, by simp, by simp [List.append_assoc], by simp, by simp⟩

private lemma walk_remove_cycle {n : ℕ} {S : Type*} [CommMonoid S]
    (A : Matrix (Fin n) (Fin n) S) (i x : Fin n) (p₁ c p₂ : List (Fin n))
    (hp1 : walkEnd i p₁ = x) (hc : walkEnd x c = x) :
    walkEnd i (p₁ ++ p₂) = walkEnd i (p₁ ++ c ++ p₂) ∧
      walkWeight A i (p₁ ++ c ++ p₂) = walkWeight A i (p₁ ++ p₂) * walkWeight A x c :=
  ⟨by simp [walkEnd_append, hp1, hc],
   by simp only [walkWeight_append, walkEnd_append, hp1, hc, mul_right_comm]⟩

private lemma walkWeight_eq_fin_prod {n : ℕ} {S : Type*} [CommMonoid S]
    (A : Matrix (Fin n) (Fin n) S) (m : ℕ) (i : Fin n) {l : List (Fin n)} (hm : l.length = m) :
    walkWeight A i l =
      ∏ k : Fin m, A (if k.1 = 0 then i else l[k.1 - 1]'(by omega)) (l[k.1]'(by omega)) := by
  induction m generalizing i l with
  | zero => cases l with | nil => simp | cons => simp at hm
  | succ m ih =>
    cases l with
    | nil => simp at hm
    | cons j js =>
      rw [walkWeight_cons, ih j (by simpa using hm), Fin.prod_univ_succ]
      congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rcases Nat.eq_zero_or_pos k.1 with hk | hk
      · simp [hk]
      · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp [hp]

private lemma walkWeight_eq_cycle_fin_prod {n m : ℕ} {S : Type*} [CommMonoid S]
    (A : Matrix (Fin n) (Fin n) S) (i : Fin n) {l : List (Fin n)} (hm : l.length = m + 1)
    (hend : walkEnd i l = i) : walkWeight A i l = ∏ k : Fin (m + 1), A (l[k.1]'(by omega))
      (l[(k.1 + 1) % (m + 1)]'(by rw [hm]; exact Nat.mod_lt _ (Nat.succ_pos m))) := by
  have hlast : l[m]'(by omega) = i :=
    (getElem_eq_of_eq (by omega) (by omega) (by omega : m = l.length - 1)).trans
      ((walkEnd_eq_getElem i (by omega)).symm.trans hend)
  rw [walkWeight_eq_fin_prod A (m + 1) i hm, Fin.prod_univ_succ]
  symm; rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
  · simp [Nat.mod_self, hlast]
  · exact Finset.prod_congr rfl fun k _ ↦ by simp [Nat.mod_eq_of_lt (by omega : k.1 + 1 < m + 1)]

end WalkWeight

/-! ### 3. Tropical k-th Root and Maximum Cycle Mean -/

section CycleMean

private lemma eq_trop_of_ne_zero {R : Type*} {x : TropicalExt R} (hx : x ≠ 0) :
    ∃ r : R, x = MaxTropical.trop (r : WithBot R) := by
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp (fun h ↦ hx (MaxTropical.untrop_injective h))
  exact ⟨r, MaxTropical.untrop_injective hr.symm⟩

section TropRoot
variable {R : Type*} [Field R]

/-- Tropical `k`-th root `x ^ (1/k)` over `TropicalExt R` (`0` when `k = 0` or `x = 0`). -/
def tropRoot (k : ℕ) (x : TropicalExt R) : TropicalExt R :=
  if k = 0 then 0 else match MaxTropical.untrop x with
    | ⊥ => 0 | (r : R) => MaxTropical.trop ((r / (k : R) : R) : WithBot R)
/-- Definitional unfolding of `tropRoot`. -/
theorem tropRoot_def (k : ℕ) (x : TropicalExt R) :
    tropRoot k x = if k = 0 then 0 else match MaxTropical.untrop x with
      | ⊥ => 0 | (r : R) => MaxTropical.trop ((r / (k : R) : R) : WithBot R) := by rfl
/-- Tropical `k`-th root of `0` (`-∞`) is `0`. -/
@[simp] theorem tropRoot_zero (k : ℕ) : tropRoot k (0 : TropicalExt R) = 0 := by
  simp [tropRoot_def]
/-- Tropical `0`-th root is `0`. -/
@[simp] theorem tropRoot_zero_left (x : TropicalExt R) : tropRoot 0 x = 0 := by
  simp [tropRoot_def]
/-- Evaluation of `tropRoot` on a finite element for `0 < k`. -/
@[simp] theorem tropRoot_trop_coe {k : ℕ} (hk : 0 < k) (r : R) :
    tropRoot k (MaxTropical.trop (r : WithBot R)) =
      MaxTropical.trop ((r / (k : R) : R) : WithBot R) := by simp [tropRoot_def, hk.ne']
/-- Tropical `1`-st root is the identity. -/
@[simp] theorem tropRoot_one (x : TropicalExt R) : tropRoot 1 x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨r, rfl⟩ := eq_trop_of_ne_zero hx; simp

end TropRoot

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma trop_coe_pow (m : R) (k : ℕ) :
    (MaxTropical.trop (m : WithBot R)) ^ k =
      MaxTropical.trop (((k : R) * m : R) : WithBot R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← MaxTropical.trop_add, ← WithBot.coe_add]
    exact congrArg (fun r : R ↦ MaxTropical.trop (r : WithBot R))
      (by simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul])

/-- Adjunction `tropRoot k x ≤ μ ↔ x ≤ μ ^ k` for `0 < k`. -/
theorem tropRoot_le_iff {k : ℕ} (hk : 0 < k) {x μ : TropicalExt R} :
    tropRoot k x ≤ μ ↔ x ≤ μ ^ k := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨r, rfl⟩ := eq_trop_of_ne_zero hx; rw [tropRoot_trop_coe hk]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [zero_pow hk.ne']
    · obtain ⟨m, rfl⟩ := eq_trop_of_ne_zero hμ
      rw [trop_coe_pow, ← MaxTropical.untrop_le_iff, ← MaxTropical.untrop_le_iff]
      simp only [MaxTropical.untrop_trop, WithBot.coe_le_coe]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk), mul_comm]

/-- Characterization `tropRoot k x = μ ↔ x = μ ^ k` for `0 < k`. -/
theorem tropRoot_eq_iff {k : ℕ} (hk : 0 < k) {x μ : TropicalExt R} :
    tropRoot k x = μ ↔ x = μ ^ k := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hk.ne', eq_comm]
  · obtain ⟨r, rfl⟩ := eq_trop_of_ne_zero hx; rw [tropRoot_trop_coe hk]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [zero_pow hk.ne']
    · obtain ⟨m, rfl⟩ := eq_trop_of_ne_zero hμ
      rw [trop_coe_pow, MaxTropical.trop_inj_iff, MaxTropical.trop_inj_iff,
        WithBot.coe_inj, WithBot.coe_inj, div_eq_iff (Nat.cast_ne_zero.mpr hk.ne'), mul_comm]

/-- Taking the `k`-th power of `tropRoot k x` recovers `x` for `0 < k`. -/
theorem tropRoot_pow_self {k : ℕ} (hk : 0 < k) (x : TropicalExt R) : (tropRoot k x) ^ k = x :=
  ((tropRoot_eq_iff hk).mp rfl).symm

/-- Monotonicity of `tropRoot k`. -/
theorem tropRoot_mono (k : ℕ) : Monotone (tropRoot k : TropicalExt R → TropicalExt R) :=
  fun _ _ hxy ↦ by
  cases k with
  | zero => simp
  | succ k => rw [tropRoot_le_iff (Nat.succ_pos k), tropRoot_pow_self (Nat.succ_pos k)]; exact hxy

/-- Scaling rule `tropRoot k (c ^ k * x) = c * tropRoot k x` for `0 < k`. -/
theorem tropRoot_pow_mul {k : ℕ} (hk : 0 < k) (c x : TropicalExt R) :
    tropRoot k (c ^ k * x) = c * tropRoot k x := by
  rw [tropRoot_eq_iff hk, mul_pow, tropRoot_pow_self hk]

/-- Maximum cycle mean `λ(A)` of a square max-tropical matrix `A`. -/
def cycleMean {n : ℕ} (A : Matrix (Fin n) (Fin n) (TropicalExt R)) : TropicalExt R :=
  (Finset.Icc 1 n).sup fun k ↦ Finset.univ.sup fun i : Fin n ↦ tropRoot k ((A ^ k) i i)

/-- Definitional unfolding of `cycleMean`. -/
theorem cycleMean_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (TropicalExt R)) :
    cycleMean A = (Finset.Icc 1 n).sup fun k ↦
      Finset.univ.sup fun i : Fin n ↦ tropRoot k ((A ^ k) i i) := by rfl

/-- Each normalized diagonal power entry lies below `cycleMean A`. -/
theorem tropRoot_pow_diag_le_cycleMean {n : ℕ} (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    tropRoot k ((A ^ k) i i) ≤ cycleMean A := by
  rw [cycleMean_def]
  exact le_trans
    (Finset.le_sup (f := fun i : Fin n ↦ tropRoot k ((A ^ k) i i)) (Finset.mem_univ i))
    (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i : Fin n ↦ tropRoot k ((A ^ k) i i))
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩))

/-- Tuple supremum characterization of `cycleMean A` over cyclic vertex tuples of length
`1 ≤ k ≤ n`. -/
theorem cycleMean_eq_sup_tuples {n : ℕ} (A : Matrix (Fin n) (Fin n) (TropicalExt R)) :
    cycleMean A = (Finset.Icc 1 n).sup fun k ↦ Finset.univ.sup fun v : Fin k → Fin n ↦
      tropRoot k (∏ t : Fin k, A (v t) (v ⟨(t.1 + 1) % k, Nat.mod_lt _ t.pos⟩)) := by
  rw [cycleMean_def]
  refine Finset.sup_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun v _ ↦ ?_)
  · obtain ⟨steps, hlen, hend, hw⟩ := exists_walk_eq_pow_apply A hk_pos i i
    let v : Fin (m + 1) → Fin n := fun t ↦ steps[t.1]'(hlen.symm ▸ t.2)
    rw [← hw, walkWeight_eq_cycle_fin_prod A i hlen hend]
    exact Finset.le_sup (f := fun v : Fin (m + 1) → Fin n ↦ tropRoot (m + 1)
      (∏ t : Fin (m + 1), A (v t) (v ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ t.pos⟩)))
      (Finset.mem_univ v)
  · let i : Fin n := v ⟨m, Nat.lt_succ_self m⟩
    let steps : List (Fin n) := List.ofFn v
    have hlen : steps.length = m + 1 := List.length_ofFn
    have hend : walkEnd i steps = i := by
      rw [walkEnd_eq_getElem i (hlen.symm ▸ hk_pos)]
      simp only [steps, hlen, Nat.add_sub_cancel, List.getElem_ofFn, i]
    have hprod : (∏ t : Fin (m + 1),
          A (v t) (v ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ t.pos⟩)) = walkWeight A i steps := by
      rw [walkWeight_eq_cycle_fin_prod A i hlen hend]
      exact Finset.prod_congr rfl fun t _ ↦ by simp only [steps, List.getElem_ofFn]
    rw [hprod]
    refine (tropRoot_mono (m + 1) (walkWeight_le_pow_apply A i steps)).trans ?_
    rw [hlen, hend]
    exact Finset.le_sup (f := fun i : Fin n ↦ tropRoot (m + 1) ((A ^ (m + 1)) i i))
      (Finset.mem_univ i)

/-- Every nonempty closed walk weight is bounded above by `cycleMean A ^ steps.length`. -/
theorem closed_walkWeight_le_cycleMean_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (i : Fin n) {steps : List (Fin n)} (hne : steps ≠ []) (hend : walkEnd i steps = i) :
    walkWeight A i steps ≤ cycleMean A ^ steps.length := by
  suffices h : ∀ (m : ℕ) (i : Fin n) (steps : List (Fin n)), steps.length = m → steps ≠ [] →
      walkEnd i steps = i → walkWeight A i steps ≤ cycleMean A ^ steps.length from
    h steps.length i steps rfl hne hend
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i steps hm hne hend; subst hm
    by_cases hlen : steps.length ≤ n
    · have hpos : 0 < steps.length := List.length_pos_of_ne_nil hne
      have hw := walkWeight_le_pow_apply A i steps
      rw [hend] at hw
      exact hw.trans ((tropRoot_le_iff hpos).mp (tropRoot_pow_diag_le_cycleMean A hpos hlen i))
    · obtain ⟨x, p₁, c, p₂, hp1, hc, hEq, hp1_end, hc_end⟩ :=
        exists_cycle_split_of_not_nodup (i := i) (not_nodup_of_length_gt (Nat.lt_of_not_ge hlen))
      obtain ⟨hend', hw⟩ := walk_remove_cycle A i x p₁ c p₂ hp1_end hc_end
      let steps' := p₁ ++ p₂
      have hsteps'_ne : steps' ≠ [] := by simp [steps', hp1]
      have hlen_sum : steps.length = steps'.length + c.length := by
        rw [hEq]; simp [steps']; omega
      have hc_pos : 0 < c.length := List.length_pos_of_ne_nil hc
      have hs'_pos : 0 < steps'.length := List.length_pos_of_ne_nil hsteps'_ne
      have h1 := ih c.length (by omega) x c rfl hc hc_end
      have h2 := ih steps'.length (by omega) i steps' rfl hsteps'_ne (hend'.trans (hEq ▸ hend))
      rw [← hEq] at hw
      rw [hw]; exact (mul_le_mul' h2 h1).trans_eq (by rw [← pow_add, ← hlen_sum])

/-- Every positive diagonal power entry `(A ^ k) i i` is bounded above by `cycleMean A ^ k`. -/
theorem pow_diag_le_cycleMean_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) (TropicalExt R)) {k : ℕ}
    (hk : 0 < k) (i : Fin n) : (A ^ k) i i ≤ cycleMean A ^ k := by
  obtain ⟨steps, hlen, hend, hw⟩ := exists_walk_eq_pow_apply A hk i i
  rw [← hw, ← hlen]
  exact closed_walkWeight_le_cycleMean_pow A i (List.ne_nil_of_length_pos (hlen.symm ▸ hk)) hend

/-- Every positive-length cyclic-tuple root `tropRoot k (∏ t : Fin k, A (v t) (v ((t + 1) % k)))`
(for arbitrary `1 ≤ k`, not restricted to `k ≤ n`) is bounded above by `cycleMean A`. -/
theorem tropRoot_cycle_tuple_le_cycleMean {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (TropicalExt R)) {k : ℕ} (hk : 1 ≤ k) (v : Fin k → Fin n) :
    tropRoot k (∏ t : Fin k, A (v t) (v ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩)) ≤ cycleMean A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  let i : Fin n := v ⟨m, Nat.lt_succ_self m⟩
  let steps : List (Fin n) := List.ofFn v
  have hlen : steps.length = m + 1 := List.length_ofFn
  have hend : walkEnd i steps = i := by
    rw [walkEnd_eq_getElem i (hlen.symm ▸ hk)]
    simp only [steps, hlen, Nat.add_sub_cancel, List.getElem_ofFn, i]
  have hprod : (∏ t : Fin (m + 1),
        A (v t) (v ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ hk⟩)) = walkWeight A i steps := by
    rw [walkWeight_eq_cycle_fin_prod A i hlen hend]
    exact Finset.prod_congr rfl fun t _ ↦ by simp only [steps, List.getElem_ofFn]
  rw [hprod, tropRoot_le_iff hk]
  exact (walkWeight_le_pow_apply A i steps).trans
    (by rw [hlen, hend]; exact pow_diag_le_cycleMean_pow A hk i)

/-- For `0 < n`, `cycleMean A` is the greatest element of the set of all positive-length
cyclic-tuple roots across all `k ≥ 1`. -/
theorem isGreatest_cycleMean_tuples {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) (TropicalExt R)) :
    IsGreatest
      {x : TropicalExt R | ∃ (k : ℕ) (hk : 1 ≤ k) (v : Fin k → Fin n),
        x = tropRoot k (∏ t : Fin k, A (v t) (v ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩))}
      (cycleMean A) := by
  refine ⟨?_, ?_⟩
  · have hIcc : (Finset.Icc 1 n).Nonempty := Finset.nonempty_Icc.mpr hn
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n) hIcc
      (fun k ↦ Finset.univ.sup fun v : Fin k → Fin n ↦
        tropRoot k (∏ t : Fin k, A (v t) (v ⟨(t.1 + 1) % k, Nat.mod_lt _ t.pos⟩)))
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    let v₀ : Fin k → Fin n := fun _ ↦ ⟨0, hn⟩
    obtain ⟨v, _, hveq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨v₀, Finset.mem_univ v₀⟩
      (fun v : Fin k → Fin n ↦
        tropRoot k (∏ t : Fin k, A (v t) (v ⟨(t.1 + 1) % k, Nat.mod_lt _ t.pos⟩)))
    refine ⟨k, hk1, v, ?_⟩
    rw [cycleMean_eq_sup_tuples, hkeq, hveq]
  · rintro x ⟨k, hk, v, rfl⟩
    exact tropRoot_cycle_tuple_le_cycleMean A hk v

/-- Monotonicity of `cycleMean` under entrywise matrix order `matLE`. -/
theorem cycleMean_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) (TropicalExt R)} (h : matLE A B) :
    cycleMean A ≤ cycleMean B := by
  rw [cycleMean_def, cycleMean_def]
  exact Finset.sup_mono_fun fun k _ ↦ Finset.sup_mono_fun fun i _ ↦
    tropRoot_mono k (matPow_mono h k i i)

/-- Scaling a matrix by a tropical scalar scales its maximum cycle mean multiplicatively. -/
@[simp] theorem cycleMean_smul {n : ℕ} (c : TropicalExt R)
    (A : Matrix (Fin n) (Fin n) (TropicalExt R)) : cycleMean (c • A) = c * cycleMean A := by
  rw [cycleMean_def, cycleMean_def, mul_finset_sup]
  refine Finset.sup_congr rfl fun k hk ↦ ?_; rw [mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [smul_matPow, Matrix.smul_apply, smul_eq_mul, tropRoot_pow_mul (Finset.mem_Icc.mp hk).1]

/-- Normalizing a matrix with `cycleMean A ≠ 0` by `(cycleMean A)⁻¹` gives cycle mean `1`. -/
theorem cycleMean_inv_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) (TropicalExt R))
    (h : cycleMean A ≠ 0) : cycleMean ((cycleMean A)⁻¹ • A) = 1 := by
  rw [cycleMean_smul, inv_mul_cancel₀ h]

end CycleMean

section CycleMeanInt

/-- Maximum cycle mean of an integer tropical matrix `A : Matrix (Fin n) (Fin n) TropicalInt`
evaluated in `TropicalExt R` along the canonical embedding `tropicalIntToRing`. -/
def cycleMeanInt (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) TropicalInt) : TropicalExt R :=
  cycleMean (A.map (tropicalIntToRing (R := R)))

/-- Definitional unfolding of `cycleMeanInt`. -/
theorem cycleMeanInt_def (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) TropicalInt) :
    cycleMeanInt R A = cycleMean (A.map (tropicalIntToRing (R := R))) := by rfl

/-- Concrete `2 × 2` integer tropical matrix whose maximum cycle mean in `TropicalExt R` equals
`trop (1 / 2)` and hence lies outside the image of `TropicalInt = MaxTropical (WithBot ℤ)`. -/
theorem cycleMeanInt_not_mem_range_witness (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let A : Matrix (Fin 2) (Fin 2) TropicalInt :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then MaxTropical.trop ((1 : ℤ) : WithBot ℤ)
        else if i = 1 ∧ j = 0 then MaxTropical.trop ((0 : ℤ) : WithBot ℤ)
        else 0
    cycleMeanInt R A = MaxTropical.trop (((1 : R) / 2 : R) : WithBot R) ∧
      cycleMeanInt R A ∉ Set.range (tropicalIntToRing (R := R)) := by
  intro A
  let A' := A.map (tropicalIntToRing (R := R))
  have h1ne0 : ¬ ((1 : Fin 2) = 0) := by decide
  have h0ne1 : ¬ ((0 : Fin 2) = 1) := by decide
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hcm : cycleMeanInt R A = MaxTropical.trop (((1 : R) / 2 : R) : WithBot R) := by
    rw [cycleMeanInt_def, cycleMean_def, hIcc, Finset.sup_insert, Finset.sup_singleton]
    have h1 : (Finset.univ.sup fun i : Fin 2 ↦ tropRoot 1 ((A' ^ 1) i i)) = 0 := by
      rw [← finset_sum_eq_sup, Fin.sum_univ_two, pow_one, tropRoot_one, tropRoot_one]
      simp [A', A, h1ne0, h0ne1]
    have hsq0 : (A' ^ 2) 0 0 = MaxTropical.trop ((1 : R) : WithBot R) := by
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [A', A, Matrix.map_apply, Matrix.of_apply, h1ne0, h0ne1, and_self, and_false,
        false_and, ↓reduceIte, map_zero, mul_zero, zero_add, tropicalIntToRing_apply_coe]
      exact MaxTropical.untrop_injective (by simp)
    have hsq1 : (A' ^ 2) 1 1 = MaxTropical.trop ((1 : R) : WithBot R) := by
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [A', A, Matrix.map_apply, Matrix.of_apply, h1ne0, h0ne1, and_self, and_false,
        false_and, ↓reduceIte, map_zero, mul_zero, add_zero, tropicalIntToRing_apply_coe]
      exact MaxTropical.untrop_injective (by simp)
    have h2 : (Finset.univ.sup fun i : Fin 2 ↦ tropRoot 2 ((A' ^ 2) i i)) =
        MaxTropical.trop (((1 : R) / 2 : R) : WithBot R) := by
      rw [← finset_sum_eq_sup, Fin.sum_univ_two, hsq0, hsq1,
        tropRoot_trop_coe (by decide : 0 < 2), Nat.cast_ofNat, IdemSemiring.add_eq_sup, sup_idem]
    rw [h1, h2]
    exact max_eq_right zero_le
  refine ⟨hcm, ?_⟩
  rw [hcm]
  rintro ⟨z, hz⟩
  cases hzu : MaxTropical.untrop z with
  | bot =>
    have h' := congrArg MaxTropical.untrop hz
    simp [tropicalIntToRing_def, hzu] at h'
  | coe m =>
    have h' := congrArg MaxTropical.untrop hz
    simp only [tropicalIntToRing_def, hzu, MaxTropical.untrop_trop, WithBot.map_coe,
      WithBot.coe_inj] at h'
    have h2ne : (2 : R) ≠ 0 := two_ne_zero
    have hm2 : ((2 * m : ℤ) : R) = ((1 : ℤ) : R) := by
      rw [Int.cast_mul, Int.cast_ofNat, h', mul_div_cancel₀ _ h2ne, Int.cast_one]
    have hm_int : 2 * m = 1 := Int.cast_inj.mp hm2
    omega

end CycleMeanInt

/-! ### 4. Simple Cycles and Critical Cycles -/

section SimpleAndCriticalCycles

/-- A simple directed cycle on `Fin n`, represented by its non-empty duplicate-free list of
vertices in cyclic order. -/
@[ext] structure SimpleCycle (n : ℕ) where
  /-- Cyclic sequence of distinct vertices on the cycle. -/
  vertices : List (Fin n)
  /-- A simple cycle visits at least one vertex. -/
  length_pos : 0 < vertices.length
  /-- All vertices along a simple cycle are distinct. -/
  nodup : vertices.Nodup

namespace SimpleCycle
variable {n : ℕ}

/-- Number of vertices (and edges) of a simple cycle. -/
@[expose] def length (Z : SimpleCycle n) : ℕ := Z.vertices.length
/-- Definitional unfolding of `SimpleCycle.length`. -/
theorem length_def (Z : SimpleCycle n) : Z.length = Z.vertices.length := by rfl
/-- Vertex at cyclic index `k` (modulo `Z.length`). -/
def «at» (Z : SimpleCycle n) (k : ℕ) : Fin n :=
  Z.vertices[k % Z.length]'(Nat.mod_lt _ Z.length_pos)
/-- Definitional unfolding of `SimpleCycle.at`. -/
theorem at_def (Z : SimpleCycle n) (k : ℕ) :
    Z.at k = Z.vertices[k % Z.length]'(Nat.mod_lt _ Z.length_pos) := by rfl
/-- Periodicity of `Z.at` under shifting by `Z.length`. -/
@[simp] theorem at_add_length (Z : SimpleCycle n) (k : ℕ) : Z.at (k + Z.length) = Z.at k := by
  simp only [at_def]; exact getElem_eq_of_eq _ _ (Nat.add_mod_right k Z.length)
/-- Reduction of `Z.at` modulo `Z.length`. -/
@[simp] theorem at_mod_length (Z : SimpleCycle n) (k : ℕ) : Z.at (k % Z.length) = Z.at k := by
  simp only [at_def]; exact getElem_eq_of_eq _ _ (Nat.mod_mod k Z.length)
/-- Membership of a vertex `i : Fin n` in a simple cycle `Z`. -/
instance instMembership (n : ℕ) : Membership (Fin n) (SimpleCycle n) := ⟨fun Z i ↦ i ∈ Z.vertices⟩
/-- Decidability of vertex membership in a simple cycle. -/
instance instDecidableMem (i : Fin n) (Z : SimpleCycle n) : Decidable (i ∈ Z) :=
  inferInstanceAs (Decidable (i ∈ Z.vertices))
/-- Characterization of vertex membership in a simple cycle. -/
@[simp] theorem mem_iff (Z : SimpleCycle n) (i : Fin n) : i ∈ Z ↔ i ∈ Z.vertices := by rfl

/-- Vertex membership in terms of cyclic indexing `Z.at`. -/
theorem mem_iff_exists_at (Z : SimpleCycle n) (i : Fin n) :
    i ∈ Z ↔ ∃ k : Fin Z.length, Z.at k.1 = i := by
  rw [mem_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hEq⟩
    exact ⟨⟨k, hk⟩, by
      rw [at_def]; exact (getElem_eq_of_eq _ hk (Nat.mod_eq_of_lt hk)).trans hEq⟩
  · rintro ⟨k, hk⟩; rw [at_def] at hk
    exact ⟨k.1, k.2, (getElem_eq_of_eq (Nat.mod_lt k.1 Z.length_pos) k.2
      (Nat.mod_eq_of_lt k.2)).symm.trans hk⟩

/-- Directed edge predicate `(i, j) ∈ Z` along the simple cycle `Z`. -/
def isEdge (Z : SimpleCycle n) (i j : Fin n) : Prop :=
  ∃ k : Fin Z.length, Z.at k.1 = i ∧ Z.at (k.1 + 1) = j
/-- Definitional unfolding of `SimpleCycle.isEdge`. -/
theorem isEdge_def (Z : SimpleCycle n) (i j : Fin n) :
    Z.isEdge i j = ∃ k : Fin Z.length, Z.at k.1 = i ∧ Z.at (k.1 + 1) = j := by rfl
/-- Characterization of directed edges along `Z`. -/
theorem isEdge_iff (Z : SimpleCycle n) (i j : Fin n) :
    Z.isEdge i j ↔ ∃ k : Fin Z.length, Z.at k.1 = i ∧ Z.at (k.1 + 1) = j := by rfl
/-- Decidability of the directed edge predicate `Z.isEdge i j`. -/
instance instDecidableIsEdge (Z : SimpleCycle n) (i j : Fin n) : Decidable (Z.isEdge i j) :=
  inferInstanceAs (Decidable (∃ k : Fin Z.length, Z.at k.1 = i ∧ Z.at (k.1 + 1) = j))

/-- Multiplicative weight of a simple cycle `Z` in `A`. -/
def cycleWeight {S : Type*} [CommMonoid S] (Z : SimpleCycle n)
    (A : Matrix (Fin n) (Fin n) S) : S :=
  ∏ k : Fin Z.length, A (Z.at k.1) (Z.at (k.1 + 1))
/-- Definitional unfolding of `SimpleCycle.cycleWeight`. -/
theorem cycleWeight_def {S : Type*} [CommMonoid S] (Z : SimpleCycle n)
    (A : Matrix (Fin n) (Fin n) S) :
    Z.cycleWeight A = ∏ k : Fin Z.length, A (Z.at k.1) (Z.at (k.1 + 1)) := by rfl

/-- A simple cycle has length at most `n`. -/
theorem length_le (Z : SimpleCycle n) : Z.length ≤ n := by
  simpa [length_def] using
    Fintype.card_le_of_injective _ (List.nodup_iff_injective_getElem.mp Z.nodup)

/-- The weight of any simple cycle is bounded above by `cycleMean A ^ Z.length`. -/
theorem cycleWeight_le_cycleMean_pow {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (Z : SimpleCycle n) (A : Matrix (Fin n) (Fin n) (TropicalExt R)) :
    Z.cycleWeight A ≤ cycleMean A ^ Z.length := by
  rw [← tropRoot_le_iff (k := Z.length) Z.length_pos, cycleMean_eq_sup_tuples]
  let v : Fin Z.length → Fin n := fun t ↦ Z.at t.1
  have hv : Z.cycleWeight A =
      ∏ t : Fin Z.length, A (v t) (v ⟨(t.1 + 1) % Z.length, Nat.mod_lt _ Z.length_pos⟩) := by
    rw [cycleWeight_def]; exact Finset.prod_congr rfl fun t _ ↦ by simp [v]
  rw [hv]
  exact le_trans (Finset.le_sup (f := fun v : Fin Z.length → Fin n ↦ tropRoot Z.length
      (∏ t : Fin Z.length, A (v t) (v ⟨(t.1 + 1) % Z.length, Nat.mod_lt _ Z.length_pos⟩)))
      (Finset.mem_univ v))
    (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun v : Fin k → Fin n ↦ tropRoot k
      (∏ t : Fin k, A (v t) (v ⟨(t.1 + 1) % k, Nat.mod_lt _ t.pos⟩)))
      (Finset.mem_Icc.mpr ⟨Z.length_pos, Z.length_le⟩))

end SimpleCycle

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Predicate stating that `Z` is a critical cycle of `A`: `cycleMean A ≠ 0` and
`Z.cycleWeight A = cycleMean A ^ Z.length`. -/
def IsCriticalCycle (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) : Prop :=
  cycleMean A ≠ 0 ∧ Z.cycleWeight A = cycleMean A ^ Z.length
/-- Definitional unfolding of `IsCriticalCycle`. -/
theorem isCriticalCycle_def (A : Matrix (Fin n) (Fin n) (TropicalExt R)) (Z : SimpleCycle n) :
    IsCriticalCycle A Z = (cycleMean A ≠ 0 ∧ Z.cycleWeight A = cycleMean A ^ Z.length) := by rfl
/-- Characterization of `IsCriticalCycle`. -/
@[simp] theorem isCriticalCycle_iff {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    {Z : SimpleCycle n} :
    IsCriticalCycle A Z ↔ cycleMean A ≠ 0 ∧ Z.cycleWeight A = cycleMean A ^ Z.length := by rfl

private lemma eq_left_of_le_of_mul_eq {a b c d : TropicalExt R} (hab : a ≤ b) (hcd : c ≤ d)
    (hb : b ≠ 0) (hd : d ≠ 0) (hmul : a * c = b * d) : a = b := by
  refine le_antisymm hab (le_of_not_gt fun hlt ↦ ?_)
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have ha : a ≠ 0 := fun h0 ↦ hbd (by rw [← hmul, h0, zero_mul])
  have hc : c ≠ 0 := fun h0 ↦ hbd (by rw [← hmul, h0, mul_zero])
  obtain ⟨ra, rfl⟩ := eq_trop_of_ne_zero ha; obtain ⟨rb, rfl⟩ := eq_trop_of_ne_zero hb
  obtain ⟨rc, rfl⟩ := eq_trop_of_ne_zero hc; obtain ⟨rd, rfl⟩ := eq_trop_of_ne_zero hd
  have hltR : ra < rb := WithBot.coe_lt_coe.mp (MaxTropical.untrop_lt_iff.mpr hlt)
  have hleR : rc ≤ rd := WithBot.coe_le_coe.mp (MaxTropical.untrop_le_iff.mpr hcd)
  rw [← MaxTropical.trop_add, ← MaxTropical.trop_add, ← WithBot.coe_add, ← WithBot.coe_add,
    MaxTropical.trop_inj_iff, WithBot.coe_inj] at hmul
  exact (add_lt_add_of_lt_of_le hltR hleR).ne hmul

/-- Whenever `cycleMean A ≠ 0`, `A` admits a critical simple cycle `Z`. -/
theorem exists_isCriticalCycle_of_cycleMean_ne_zero
    {A : Matrix (Fin n) (Fin n) (TropicalExt R)} (h : cycleMean A ≠ 0) :
    ∃ Z : SimpleCycle n, IsCriticalCycle A Z := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 n).filter fun k ↦
    ∃ i : Fin n, tropRoot k ((A ^ k) i i) = cycleMean A
  have hS : S.Nonempty := by
    have hIcc : (Finset.Icc 1 n).Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      exact h (by rw [cycleMean_def, hEmp, Finset.sup_empty]; exact idem_bot_eq_zero)
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n) hIcc
      (fun k ↦ Finset.univ.sup fun i : Fin n ↦ tropRoot k ((A ^ k) i i))
    have hUniv : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      exact h (by rw [cycleMean_def, hkeq, hEmp, Finset.sup_empty]; exact idem_bot_eq_zero)
    obtain ⟨i, _, hieq⟩ := Finset.exists_mem_eq_sup Finset.univ hUniv
      (fun i : Fin n ↦ tropRoot k ((A ^ k) i i))
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, i, by rw [← hieq, ← hkeq, cycleMean_def]⟩⟩
  let k := S.min' hS
  have hkS : k ∈ S := Finset.min'_mem S hS
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).2
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hkS).2
  have hpow_eq : (A ^ k) i i = cycleMean A ^ k := (tropRoot_eq_iff hk1).mp hi
  obtain ⟨steps, hlen, hend, hw⟩ := exists_walk_eq_pow_apply A hk1 i i
  have hnd : steps.Nodup := by
    by_contra hnot
    obtain ⟨x, p₁, c, p₂, hp1, hc, hEq, hp1_end, hc_end⟩ :=
      exists_cycle_split_of_not_nodup (i := i) hnot
    obtain ⟨hend', hrem⟩ := walk_remove_cycle A i x p₁ c p₂ hp1_end hc_end
    let steps' := p₁ ++ p₂
    have hsteps'_ne : steps' ≠ [] := by simp [steps', hp1]
    have hs'_pos : 0 < steps'.length := List.length_pos_of_ne_nil hsteps'_ne
    have hlen_sum : k = steps'.length + c.length := by rw [← hlen, hEq]; simp [steps']; omega
    have hc_pos : 0 < c.length := List.length_pos_of_ne_nil hc
    have hrem' : walkWeight A i steps = walkWeight A i steps' * walkWeight A x c := by
      rw [hEq]; exact hrem
    have hmul : walkWeight A x c * walkWeight A i steps' =
        cycleMean A ^ c.length * cycleMean A ^ steps'.length := by
      rw [mul_comm, ← hrem', hw, hpow_eq, hlen_sum, pow_add, mul_comm]
    have hw_c : walkWeight A x c = cycleMean A ^ c.length := eq_left_of_le_of_mul_eq
      (closed_walkWeight_le_cycleMean_pow A x hc hc_end)
      (closed_walkWeight_le_cycleMean_pow A i hsteps'_ne (hend'.trans (hEq ▸ hend)))
      (pow_ne_zero c.length h) (pow_ne_zero steps'.length h) hmul
    have hdiag_eq : (A ^ c.length) x x = cycleMean A ^ c.length := le_antisymm
      (pow_diag_le_cycleMean_pow A hc_pos x)
      (by rw [← hw_c]; simpa [hc_end] using walkWeight_le_pow_apply A x c)
    have hle_min : k ≤ c.length := Finset.min'_le S c.length (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hc_pos, by omega⟩, x, (tropRoot_eq_iff hc_pos).mpr hdiag_eq⟩)
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let Z : SimpleCycle n := ⟨steps, hlen.symm ▸ hk1, hnd⟩
  refine ⟨Z, h, ?_⟩
  have hcw : Z.cycleWeight A = walkWeight A i steps := by
    rw [SimpleCycle.cycleWeight_def, walkWeight_eq_cycle_fin_prod A i (hlen.trans hm) hend]
    have hlen_m : Z.length = m + 1 := hlen.trans hm
    rw [← Equiv.prod_comp (finCongr hlen_m).symm]
    exact Finset.prod_congr rfl fun t _ ↦ by
      simp [Z, SimpleCycle.at_def, hlen_m, Nat.mod_eq_of_lt t.2]
  rw [hcw, hw, hpow_eq, SimpleCycle.length_def, hlen]

end SimpleAndCriticalCycles

/-! ### 5. Kleene Star -/

section KleeneStar

/-- Finite Kleene star `A* = ∑ k : Fin n, A ^ (k : ℕ)` of an `n × n` matrix. -/
def kleeneStar {n : ℕ} {S : Type*} [Semiring S] (A : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin n) (Fin n) S := ∑ k : Fin n, A ^ (k : ℕ)
/-- Definitional unfolding of `kleeneStar`. -/
theorem kleeneStar_def {n : ℕ} {S : Type*} [Semiring S] (A : Matrix (Fin n) (Fin n) S) :
    kleeneStar A = ∑ k : Fin n, A ^ (k : ℕ) := by rfl
/-- Entrywise supremum characterization of `kleeneStar` over an `IdemSemiring`. -/
theorem kleeneStar_apply_eq_sup {n : ℕ} {S : Type*} [IdemSemiring S]
    (A : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (kleeneStar A) i j = Finset.univ.sup fun k : Fin n ↦ (A ^ (k : ℕ)) i j := by
  rw [kleeneStar_def, Matrix.sum_apply, finset_sum_eq_sup]
/-- Every power `A ^ t` with `t < n` is bounded entrywise by `kleeneStar A`. -/
theorem pow_matLE_kleeneStar_of_lt {n : ℕ} {S : Type*} [IdemSemiring S]
    (A : Matrix (Fin n) (Fin n) S) {t : ℕ} (ht : t < n) :
    matLE (A ^ t) (kleeneStar A) := fun i j ↦ by
  rw [kleeneStar_apply_eq_sup]
  exact Finset.le_sup (f := fun k : Fin n ↦ (A ^ (k : ℕ)) i j) (Finset.mem_univ ⟨t, ht⟩)
/-- The identity matrix `1` is bounded entrywise by `kleeneStar A`. -/
theorem one_matLE_kleeneStar {n : ℕ} {S : Type*} [IdemSemiring S]
    (A : Matrix (Fin n) (Fin n) S) : matLE 1 (kleeneStar A) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m => rw [← pow_zero A]; exact pow_matLE_kleeneStar_of_lt A (Nat.succ_pos m)

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- When `cycleMean A ≤ 1`, every walk weight is bounded above by the corresponding entry of
`kleeneStar A`. -/
theorem walkWeight_le_kleeneStar_of_cycleMean_le_one
    {A : Matrix (Fin n) (Fin n) (TropicalExt R)} (h : cycleMean A ≤ 1)
    (i : Fin n) (steps : List (Fin n)) :
    walkWeight A i steps ≤ (kleeneStar A) i (walkEnd i steps) := by
  suffices hgen : ∀ (m : ℕ) (i : Fin n) (steps : List (Fin n)),
      steps.length = m → walkWeight A i steps ≤ (kleeneStar A) i (walkEnd i steps) from
    hgen steps.length i steps rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i steps hm; subst hm
    by_cases hlt : steps.length < n
    · exact (walkWeight_le_pow_apply A i steps).trans
        (pow_matLE_kleeneStar_of_lt A hlt i (walkEnd i steps))
    · obtain ⟨x, p₁, c, p₂, hc, hEq, hp1_end, hc_end⟩ :=
        exists_cons_cycle_split_of_not_nodup (i := i)
          (not_nodup_of_length_gt (l := i :: steps) (by simp; omega))
      obtain ⟨hend', hrem⟩ := walk_remove_cycle A i x p₁ c p₂ hp1_end hc_end
      let steps' := p₁ ++ p₂
      have hlen_lt : steps'.length < steps.length := by
        have := List.length_pos_of_ne_nil hc; rw [hEq]; simp [steps']; omega
      have hc_le : walkWeight A x c ≤ 1 :=
        (closed_walkWeight_le_cycleMean_pow A x hc hc_end).trans
          ((pow_le_pow_left' h c.length).trans (one_pow c.length).le)
      have hw_le : walkWeight A i steps ≤ walkWeight A i steps' := by
        rw [hEq, hrem]; exact (mul_le_mul_right hc_le _).trans_eq (mul_one _)
      exact hw_le.trans ((ih steps'.length hlen_lt i steps' rfl).trans_eq (by rw [hEq, hend']))

/-- When `cycleMean A ≤ 1`, every power `A ^ t` is bounded entrywise by `kleeneStar A`. -/
theorem pow_le_kleeneStar_of_cycleMean_le_one {A : Matrix (Fin n) (Fin n) (TropicalExt R)}
    (h : cycleMean A ≤ 1) (t : ℕ) : matLE (A ^ t) (kleeneStar A) := by
  cases t with
  | zero => rw [pow_zero]; exact one_matLE_kleeneStar A
  | succ t =>
    intro i j
    obtain ⟨steps, _, hend, hw⟩ := exists_walk_eq_pow_apply A (Nat.succ_pos t) i j
    rw [← hw, ← hend]; exact walkWeight_le_kleeneStar_of_cycleMean_le_one h i steps

/-- Idempotence `A* * A* = A*` of the Kleene star whenever `cycleMean A ≤ 1`. -/
theorem kleeneStar_mul_kleeneStar_of_cycleMean_le_one
    {A : Matrix (Fin n) (Fin n) (TropicalExt R)} (h : cycleMean A ≤ 1) :
    kleeneStar A * kleeneStar A = kleeneStar A := by
  refine matLE_antisymm ?_ ?_
  · intro i j
    rw [kleeneStar_def, Finset.sum_mul, Matrix.sum_apply, finset_sum_eq_sup, Finset.sup_le_iff]
    intro k₁ _
    rw [Finset.mul_sum, Matrix.sum_apply, finset_sum_eq_sup, Finset.sup_le_iff]
    intro k₂ _
    rw [← pow_add]
    exact pow_le_kleeneStar_of_cycleMean_le_one h (k₁.1 + k₂.1) i j
  · exact matLE_trans (by rw [mul_one]) (matMul_mono (matLE_refl _) (one_matLE_kleeneStar A))

end KleeneStar

end Papers.arxiv_2503_04555

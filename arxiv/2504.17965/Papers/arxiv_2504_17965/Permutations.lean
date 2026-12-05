module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-!
# Recursive Generation of the Symmetric Group

This module formalizes Lemma 1 (`lemma:RecursiveGenerationOfSymmetricGroup`, `main.tex:301-315`)
of Lennart Binkowski and Marvin Schwiering, *"Quantum Fisher-Yates shuffle: Unifying methods for
generating uniform superpositions of permutations"* (`arXiv:2504.17965`), together with the
inverse-evaluation identities used in the inductive correctness proof (`main.tex:813-819`) and the
resulting monotone factorization bijection for `Equiv.Perm (Fin n)`.

## Main definitions

* `Papers.arxiv_2504_17965.extendPerm`: canonical extension `σ̃ ∈ S_{i+1}` of `σ ∈ S_i`
  fixing `i`.
* `Papers.arxiv_2504_17965.transpositionLast`: transposition `τ_{j, i} = (j i) ∈ S_{i+1}`.
* `Papers.arxiv_2504_17965.recursivePermMap`: the map `(j, σ) ↦ τ_{j, i} * σ̃`.
* `Papers.arxiv_2504_17965.recursivePermEquiv`: the bijection
  `Fin (i + 1) × Equiv.Perm (Fin i) ≃ Equiv.Perm (Fin (i + 1))`.
* `Papers.arxiv_2504_17965.extendPermPrefix`: extension of `σ ∈ S_i` to `S_n` for `i ≤ n`.
* `Papers.arxiv_2504_17965.monotoneFactorEquiv`: unique monotone factorization
  `Equiv.Perm (Fin n) ≃ ∀ i : Fin n, Fin (i.val + 1)`.

## Main results

* `Papers.arxiv_2504_17965.recursivePermMap_bijective`: Lemma 1
  (`lemma:RecursiveGenerationOfSymmetricGroup`).
* `Papers.arxiv_2504_17965.recursivePermMap_inv_apply_eq`,
  `Papers.arxiv_2504_17965.recursivePermMap_inv_apply_last`,
  `Papers.arxiv_2504_17965.recursivePermMap_inv_apply_of_ne`: inverse-evaluation identities
  (`main.tex:815-819`).
-/

public section

namespace Papers.arxiv_2504_17965

/-! ### Canonical extension `σ̃ ∈ S_{i+1}` of `σ ∈ S_i` -/

/-- Canonical extension `σ̃ ∈ S_{i+1}` of a permutation `σ ∈ S_i` acting as `σ` on
`{0, …, i - 1}` and fixing `i = Fin.last i`. -/
def extendPerm {i : ℕ} (σ : Equiv.Perm (Fin i)) : Equiv.Perm (Fin (i + 1)) where
  toFun k := Fin.lastCases (Fin.last i) (fun k' ↦ (σ k').castSucc) k
  invFun k := Fin.lastCases (Fin.last i) (fun k' ↦ (σ.symm k').castSucc) k
  left_inv k := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp
    · simp
  right_inv k := by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp
    · simp

/-- `extendPerm σ` maps `k.castSucc` to `(σ k).castSucc`. -/
@[simp]
theorem extendPerm_castSucc {i : ℕ} (σ : Equiv.Perm (Fin i)) (k : Fin i) :
    extendPerm σ k.castSucc = (σ k).castSucc := by
  simp [extendPerm]

/-- `extendPerm σ` fixes `Fin.last i`. -/
@[simp]
theorem extendPerm_last {i : ℕ} (σ : Equiv.Perm (Fin i)) :
    extendPerm σ (Fin.last i) = Fin.last i := by
  simp [extendPerm]

/-- Inverse of `extendPerm σ` on `k.castSucc`. -/
@[simp]
theorem extendPerm_symm_castSucc {i : ℕ} (σ : Equiv.Perm (Fin i)) (k : Fin i) :
    (extendPerm σ).symm k.castSucc = (σ.symm k).castSucc := by
  simp [extendPerm]

/-- Inverse of `extendPerm σ` fixes `Fin.last i`. -/
@[simp]
theorem extendPerm_symm_last {i : ℕ} (σ : Equiv.Perm (Fin i)) :
    (extendPerm σ).symm (Fin.last i) = Fin.last i := by
  simp [extendPerm]

/-- `extendPerm` is injective on `Equiv.Perm (Fin i)`. -/
theorem extendPerm_injective {i : ℕ} : Function.Injective (@extendPerm i) := by
  intro σ π h
  ext k
  have hk := Equiv.congr_fun h k.castSucc
  simp only [extendPerm_castSucc] at hk
  exact congrArg Fin.val (Fin.castSucc_injective i hk)

/-- `extendPerm` respects permutation inversion. -/
theorem extendPerm_inv {i : ℕ} (σ : Equiv.Perm (Fin i)) :
    (extendPerm σ)⁻¹ = extendPerm σ⁻¹ := by
  ext k
  refine Fin.lastCases ?_ (fun k' ↦ ?_) k
  · simp [Equiv.Perm.inv_def]
  · simp [Equiv.Perm.inv_def]

/-! ### Transpositions `τ_{j, i}` and Lemma 1 -/

/-- The transposition `τ_{j, i} = (j i) ∈ S_{i+1}` swapping `j` and `Fin.last i` (equal to the
identity when `j = Fin.last i`). -/
def transpositionLast {i : ℕ} (j : Fin (i + 1)) : Equiv.Perm (Fin (i + 1)) :=
  Equiv.swap j (Fin.last i)

/-- `τ_{j, i}` sends `Fin.last i` to `j`. -/
@[simp]
theorem transpositionLast_last {i : ℕ} (j : Fin (i + 1)) :
    transpositionLast j (Fin.last i) = j :=
  Equiv.swap_apply_right j (Fin.last i)

/-- `τ_{j, i}` sends `j` to `Fin.last i`. -/
@[simp]
theorem transpositionLast_self {i : ℕ} (j : Fin (i + 1)) :
    transpositionLast j j = Fin.last i :=
  Equiv.swap_apply_left j (Fin.last i)

/-- `τ_{j, i}` is an involution. -/
@[simp]
theorem transpositionLast_mul_self {i : ℕ} (j : Fin (i + 1)) :
    transpositionLast j * transpositionLast j = 1 :=
  Equiv.swap_mul_self j (Fin.last i)

/-- The recursive generation map `(j, σ) ↦ τ_{j, i} * σ̃` from `{0, …, i} × S_i` to `S_{i+1}`. -/
def recursivePermMap {i : ℕ} (p : Fin (i + 1) × Equiv.Perm (Fin i)) :
    Equiv.Perm (Fin (i + 1)) :=
  transpositionLast p.1 * extendPerm p.2

/-- **Lemma 1 (`lemma:RecursiveGenerationOfSymmetricGroup`, `main.tex:301-315`)**:
For every `i : ℕ`, the map `(j, σ) ↦ τ_{j, i} * σ̃` is a bijection from
`Fin (i + 1) × Equiv.Perm (Fin i)` onto `Equiv.Perm (Fin (i + 1))`. -/
theorem recursivePermMap_bijective (i : ℕ) :
    Function.Bijective (@recursivePermMap i) := by
  have hcard :
      Fintype.card (Fin (i + 1) × Equiv.Perm (Fin i)) =
        Fintype.card (Equiv.Perm (Fin (i + 1))) := by
    simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro ⟨j, σ⟩ ⟨k, π⟩ h
  have hjk : j = k := by
    have hlast := Equiv.congr_fun h (Fin.last i)
    simpa [recursivePermMap, Equiv.Perm.mul_apply] using hlast
  subst hjk
  have hExt : extendPerm σ = extendPerm π := by
    have hmul := congrArg (transpositionLast j * ·) h
    simpa [recursivePermMap, ← mul_assoc] using hmul
  exact Prod.ext rfl (extendPerm_injective hExt)

/-- Equivalence form of Lemma 1 (`lemma:RecursiveGenerationOfSymmetricGroup`). -/
noncomputable def recursivePermEquiv (i : ℕ) :
    Fin (i + 1) × Equiv.Perm (Fin i) ≃ Equiv.Perm (Fin (i + 1)) :=
  Equiv.ofBijective (@recursivePermMap i) (recursivePermMap_bijective i)

/-- Forward application of `recursivePermEquiv`. -/
@[simp]
theorem recursivePermEquiv_apply {i : ℕ} (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) :
    recursivePermEquiv i (j, σ) = transpositionLast j * extendPerm σ := by
  rfl

/-- `recursivePermEquiv` agrees with `recursivePermMap`. -/
theorem recursivePermEquiv_eq_map {i : ℕ} (p : Fin (i + 1) × Equiv.Perm (Fin i)) :
    recursivePermEquiv i p = recursivePermMap p := by
  rfl

/-- Inverse evaluation identity at `j` (`main.tex:815`): `(τ_{j, i} * σ̃)⁻¹ j = i`. -/
theorem recursivePermMap_inv_apply_eq {i : ℕ} (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) :
    (recursivePermMap (j, σ))⁻¹ j = Fin.last i := by
  rw [recursivePermMap, mul_inv_rev, Equiv.Perm.mul_apply]
  have hinv : (transpositionLast j)⁻¹ = transpositionLast j :=
    Equiv.symm_swap j (Fin.last i)
  rw [hinv, transpositionLast_self, Equiv.Perm.inv_def, extendPerm_symm_last]

/-- Inverse evaluation identity at `i` (`main.tex:816`): `(τ_{j, i} * σ̃)⁻¹ i = σ̃⁻¹ j`. -/
theorem recursivePermMap_inv_apply_last {i : ℕ} (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) :
    (recursivePermMap (j, σ))⁻¹ (Fin.last i) = (extendPerm σ)⁻¹ j := by
  rw [recursivePermMap, mul_inv_rev, Equiv.Perm.mul_apply]
  have hinv : (transpositionLast j)⁻¹ = transpositionLast j :=
    Equiv.symm_swap j (Fin.last i)
  rw [hinv, transpositionLast_last]

/-- Inverse evaluation identity away from `{j, i}` (`main.tex:819`):
for `k ≠ j` and `k ≠ i`, `(τ_{j, i} * σ̃)⁻¹ k = σ̃⁻¹ k`. -/
theorem recursivePermMap_inv_apply_of_ne {i : ℕ} (j k : Fin (i + 1)) (σ : Equiv.Perm (Fin i))
    (hkj : k ≠ j) (hkl : k ≠ Fin.last i) :
    (recursivePermMap (j, σ))⁻¹ k = (extendPerm σ)⁻¹ k := by
  rw [recursivePermMap, mul_inv_rev, Equiv.Perm.mul_apply]
  have hinv : (transpositionLast j)⁻¹ = transpositionLast j :=
    Equiv.symm_swap j (Fin.last i)
  rw [hinv, transpositionLast, Equiv.swap_apply_of_ne_of_ne hkj hkl]

/-! ### Prefix embeddings and unique monotone factorization -/

/-- Canonical embedding of `σ ∈ S_i` into `S_n` (for `i ≤ n`), acting as `σ` on `{0, …, i - 1}`
and fixing `{i, …, n - 1}`. -/
def extendPermPrefix {i n : ℕ} (h : i ≤ n) (σ : Equiv.Perm (Fin i)) : Equiv.Perm (Fin n) where
  toFun k := if hk : k.val < i then (σ ⟨k.val, hk⟩).castLE h else k
  invFun k := if hk : k.val < i then (σ.symm ⟨k.val, hk⟩).castLE h else k
  left_inv k := by
    by_cases hk : k.val < i
    · have hlt : (σ ⟨k.val, hk⟩).val < i := (σ ⟨k.val, hk⟩).isLt
      simp [hk, hlt]
    · simp [hk]
  right_inv k := by
    by_cases hk : k.val < i
    · have hlt : (σ.symm ⟨k.val, hk⟩).val < i := (σ.symm ⟨k.val, hk⟩).isLt
      simp [hk, hlt]
    · simp [hk]

/-- Evaluation of `(extendPermPrefix h σ)⁻¹` on indices `< i`. -/
theorem extendPermPrefix_inv_of_lt {i n : ℕ} (h : i ≤ n) (σ : Equiv.Perm (Fin i))
    (k : Fin n) (hk : k.val < i) :
    (extendPermPrefix h σ)⁻¹ k = (σ⁻¹ ⟨k.val, hk⟩).castLE h := by
  simp [extendPermPrefix, Equiv.Perm.inv_def, hk]

/-- Evaluation of `(extendPermPrefix h σ)⁻¹` on indices `≥ i`. -/
theorem extendPermPrefix_inv_of_ge {i n : ℕ} (h : i ≤ n) (σ : Equiv.Perm (Fin i))
    (k : Fin n) (hk : i ≤ k.val) :
    (extendPermPrefix h σ)⁻¹ k = k := by
  have hnot : ¬ k.val < i := by omega
  simp [extendPermPrefix, Equiv.Perm.inv_def, hnot]

/-- At `i = n`, `extendPermPrefix (le_refl n) σ = σ`. -/
@[simp]
theorem extendPermPrefix_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPermPrefix (le_refl n) σ = σ := by
  ext k
  simp [extendPermPrefix]

/-- At `i = 1`, every `σ ∈ S_1` extends to the identity permutation in `S_n`. -/
theorem extendPermPrefix_one {n : ℕ} (h : 1 ≤ n) (σ : Equiv.Perm (Fin 1)) :
    extendPermPrefix h σ = 1 := by
  ext k
  by_cases hk : k.val < 1
  · have h0 : k.val = 0 := by omega
    simp [extendPermPrefix, h0]
  · have hne : k.val ≠ 0 := by omega
    simp [extendPermPrefix, hne]

/-- Swapping positions `j` and `i` in `Fin n` transforms `(extendPermPrefix _ σ)⁻¹` into
`(extendPermPrefix _ (τ_{j, i} * σ̃))⁻¹`. -/
theorem extendPermPrefix_recursive_inv {i n : ℕ} (hi : i + 1 ≤ n)
    (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) (k : Fin n) :
    (extendPermPrefix hi (recursivePermMap (j, σ)))⁻¹ k =
      (extendPermPrefix (Nat.le_of_succ_le hi) σ)⁻¹
        (Equiv.swap (j.castLE hi) ⟨i, hi⟩ k) := by
  by_cases hkj : k = j.castLE hi
  · subst hkj
    rw [Equiv.swap_apply_left]
    rw [extendPermPrefix_inv_of_lt hi _ _ j.isLt]
    rw [extendPermPrefix_inv_of_ge (Nat.le_of_succ_le hi) _ _ (le_refl i)]
    have hval : (⟨(j.castLE hi).val, j.isLt⟩ : Fin (i + 1)) = j := Fin.ext rfl
    rw [hval, recursivePermMap_inv_apply_eq]
    ext
    rfl
  · by_cases hki : k = ⟨i, hi⟩
    · subst hki
      rw [Equiv.swap_apply_right]
      have hlt : (⟨i, hi⟩ : Fin n).val < i + 1 := Nat.lt_succ_self i
      rw [extendPermPrefix_inv_of_lt hi _ _ hlt]
      have hlast : (⟨i, hlt⟩ : Fin (i + 1)) = Fin.last i := Fin.ext rfl
      rw [hlast, recursivePermMap_inv_apply_last]
      by_cases hjlt : j.val < i
      · rw [extendPermPrefix_inv_of_lt (Nat.le_of_succ_le hi) _ _ hjlt]
        have hjcast : j = (⟨j.val, hjlt⟩ : Fin i).castSucc := Fin.ext rfl
        have hLHS : (extendPerm σ)⁻¹ j = (σ⁻¹ ⟨j.val, hjlt⟩).castSucc := by
          conv_lhs => rw [hjcast]
          rw [Equiv.Perm.inv_def, extendPerm_symm_castSucc, ← Equiv.Perm.inv_def]
        rw [hLHS]
        rfl
      · have hjval : j.val = i := by have := j.isLt; omega
        have hjlast : j = Fin.last i := Fin.ext hjval
        subst hjlast
        rw [extendPermPrefix_inv_of_ge (Nat.le_of_succ_le hi) _ _ (le_refl i)]
        rw [Equiv.Perm.inv_def, extendPerm_symm_last]
    · rw [Equiv.swap_apply_of_ne_of_ne hkj hki]
      by_cases hklt : k.val < i
      · have hklt1 : k.val < i + 1 := Nat.lt_succ_of_lt hklt
        rw [extendPermPrefix_inv_of_lt hi _ _ hklt1]
        rw [extendPermPrefix_inv_of_lt (Nat.le_of_succ_le hi) _ _ hklt]
        have hne1 : (⟨k.val, hklt1⟩ : Fin (i + 1)) ≠ j := by
          intro h
          apply hkj
          exact Fin.ext (show k.val = j.val from congrArg Fin.val h)
        have hne2 : (⟨k.val, hklt1⟩ : Fin (i + 1)) ≠ Fin.last i := by
          intro h
          apply hki
          exact Fin.ext (show k.val = i from congrArg Fin.val h)
        rw [recursivePermMap_inv_apply_of_ne j _ σ hne1 hne2]
        have hkcast : (⟨k.val, hklt1⟩ : Fin (i + 1)) = (⟨k.val, hklt⟩ : Fin i).castSucc :=
          Fin.ext rfl
        rw [hkcast, Equiv.Perm.inv_def, extendPerm_symm_castSucc]
        rfl
      · have hkge : i + 1 ≤ k.val := by
          have : k.val ≠ i := fun h ↦ hki (Fin.ext h)
          omega
        rw [extendPermPrefix_inv_of_ge hi _ _ hkge]
        rw [extendPermPrefix_inv_of_ge (Nat.le_of_succ_le hi) _ _ (by omega)]

/-- The tuple of monotone-factorization indices `j_0, …, j_{n-1}` with `0 ≤ j_k ≤ k`. -/
abbrev MonotoneTuple (n : ℕ) : Type :=
  ∀ k : Fin n, Fin (k.val + 1)

/-- Appending an index `j : Fin (n + 1)` to a monotone tuple of length `n`. -/
def snocMonotoneTuple {n : ℕ} (j : Fin (n + 1)) (t : MonotoneTuple n) :
    MonotoneTuple (n + 1) :=
  fun k ↦ Fin.lastCases j (fun k' ↦ t k') k

/-- Equivalence splitting the last coordinate off `MonotoneTuple (n + 1)`. -/
def monotoneTupleSplitEquiv (n : ℕ) :
    Fin (n + 1) × MonotoneTuple n ≃ MonotoneTuple (n + 1) where
  toFun p := snocMonotoneTuple p.1 p.2
  invFun t := (t (Fin.last n), fun k ↦ t k.castSucc)
  left_inv p := by
    ext
    · simp [snocMonotoneTuple]
    · simp [snocMonotoneTuple]
  right_inv t := by
    funext k
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp [snocMonotoneTuple]
    · simp [snocMonotoneTuple]

/-- Unique monotone factorization equivalence `Equiv.Perm (Fin n) ≃ MonotoneTuple n`, constructed
recursively from Lemma 1 (`recursivePermEquiv`). For `σ ∈ S_n`, `monotoneFactorEquiv n σ i` is
the unique index `j_i ∈ {0, …, i}` chosen in iteration `i` of the reversed Fisher-Yates shuffle. -/
noncomputable def monotoneFactorEquiv : (n : ℕ) → Equiv.Perm (Fin n) ≃ MonotoneTuple n
  | 0 =>
    { toFun := fun _ k ↦ Fin.elim0 k
      invFun := fun _ ↦ 1
      left_inv := fun σ ↦ by ext k; exact Fin.elim0 k
      right_inv := fun t ↦ by funext k; exact Fin.elim0 k }
  | n + 1 =>
    (recursivePermEquiv n).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin (n + 1))) (monotoneFactorEquiv n)).trans
        (monotoneTupleSplitEquiv n))

/-- Monotone factorization of `recursivePermMap (j, σ)` evaluates to `j` at `Fin.last i`. -/
@[simp]
theorem monotoneFactorEquiv_recursive_last {i : ℕ}
    (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) :
    monotoneFactorEquiv (i + 1) (recursivePermMap (j, σ)) (Fin.last i) = j := by
  have hsymm : (recursivePermEquiv i).symm (recursivePermMap (j, σ)) = (j, σ) :=
    (recursivePermEquiv i).symm_apply_apply (j, σ)
  simp [monotoneFactorEquiv, hsymm, monotoneTupleSplitEquiv, snocMonotoneTuple]

/-- Monotone factorization of `recursivePermMap (j, σ)` agrees with `monotoneFactorEquiv i σ` on
`k.castSucc`. -/
@[simp]
theorem monotoneFactorEquiv_recursive_castSucc {i : ℕ}
    (j : Fin (i + 1)) (σ : Equiv.Perm (Fin i)) (k : Fin i) :
    monotoneFactorEquiv (i + 1) (recursivePermMap (j, σ)) k.castSucc =
      monotoneFactorEquiv i σ k := by
  have hsymm : (recursivePermEquiv i).symm (recursivePermMap (j, σ)) = (j, σ) :=
    (recursivePermEquiv i).symm_apply_apply (j, σ)
  simp [monotoneFactorEquiv, hsymm, monotoneTupleSplitEquiv, snocMonotoneTuple]

/-- Prefix permutation `σ_t ∈ S_t` (`t ≤ n`) retaining the first `t` monotone-factorization
coordinates of `σ ∈ S_n`. -/
noncomputable def partialPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) :
    Equiv.Perm (Fin t) :=
  (monotoneFactorEquiv t).symm fun k ↦ monotoneFactorEquiv n σ (k.castLE ht)

/-- At `t = n`, `partialPerm σ n` recovers `σ`. -/
@[simp]
theorem partialPerm_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    partialPerm σ n (le_refl n) = σ := by
  simp [partialPerm]

/-- Recursive step of `partialPerm`: advancing `t → t + 1` applies `recursivePermMap` with
coordinate `monotoneFactorEquiv n σ ⟨t, ht⟩`. -/
theorem partialPerm_succ {n t : ℕ} (σ : Equiv.Perm (Fin n)) (ht : t + 1 ≤ n) :
    partialPerm σ (t + 1) ht =
      recursivePermMap
        (monotoneFactorEquiv n σ ⟨t, ht⟩, partialPerm σ t (Nat.le_of_succ_le ht)) := by
  apply (monotoneFactorEquiv (t + 1)).injective
  funext k
  simp only [partialPerm, Equiv.apply_symm_apply]
  refine Fin.lastCases ?_ (fun k' ↦ ?_) k
  · rw [monotoneFactorEquiv_recursive_last]
    rfl
  · rw [monotoneFactorEquiv_recursive_castSucc]
    simp only [Equiv.apply_symm_apply]
    rfl

end Papers.arxiv_2504_17965

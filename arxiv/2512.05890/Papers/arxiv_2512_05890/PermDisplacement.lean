module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutations with Restricted Displacements

This module formalizes the permutation-displacement foundations and the displacement-shrinking
lemma in Section 6 of Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with
restricted part sizes* (`arXiv:2512.05890v3`), working directly on `Equiv.Perm (Fin n)`.

## Main declarations

- `Papers.arxiv_2512_05890.permDisplacement`, `Papers.arxiv_2512_05890.displacementList`:
  displacement function `d(π)_i = π(i) - i` and displacement list `d(π)` of
  `π : Equiv.Perm (Fin n)`.
- `Papers.arxiv_2512_05890.sum_permDisplacement`,
  `Papers.arxiv_2512_05890.sum_displacementList`,
  `Papers.arxiv_2512_05890.prefix_sum_permDisplacement_nonneg`,
  `Papers.arxiv_2512_05890.take_displacementList_sum_nonneg`: zero total sum and nonnegativity of
  all displacement prefix sums.
- `Papers.arxiv_2512_05890.IsDisplacementVec`, `Papers.arxiv_2512_05890.isDisplacementVec_iff`,
  `Papers.arxiv_2512_05890.permOfDisplacementVec`, `Papers.arxiv_2512_05890.IsDisplacementList`:
  exact range-and-injectivity characterization of displacement vectors and lists.
- `Papers.arxiv_2512_05890.restrictedDispPerms`, `Papers.arxiv_2512_05890.threeDispSet`,
  `Papers.arxiv_2512_05890.oddDisplacementCount`,
  `Papers.arxiv_2512_05890.even_oddDisplacementCount`: restricted-displacement permutation
  finsets `\Pi_n^J` and the odd-displacement count `N_o(π)`.
- `Papers.arxiv_2512_05890.shrunkDisplacementVec`, `Papers.arxiv_2512_05890.shrinkDispPerm`,
  `Papers.arxiv_2512_05890.displacement_lemma`,
  `Papers.arxiv_2512_05890.eq_pred_and_neg_one_of_no_pos_jump`: complete shrinking lemma for
  `\Pi_n^{\{-2, -1, j - 2\}}` and uniqueness of the single-jump permutation.
- `Papers.arxiv_2512_05890.example_6_2_verification`: concrete verification of the `n = 10, j = 5`
  displacement-shrinking example.

## Source correspondence

- Section 6 (`\label{sec: bijection}`, `lines 1373–1400`, `1558`):
  - `permDisplacement`, `displacementList`, `restrictedDispPerms` (`line 1373`).
  - `oddDisplacementCount`, `oddDisplacementCount_eq_length_filter`,
    `oddDisplacementCount_eq_card_filter` (`line 1558`).
  - `permDisplacement_zero_eq_of_mem_threeDispSet`, `lt_of_minimal_pos_permDisplacement_eq`,
    `permDisplacement_eq_neg_one_of_lt_jump`, `permDisplacement_eq_neg_two_of_gt_jump`,
    `shrunkDisplacementVec`, `shrinkDispPerm`, `displacement_lemma` (`\label{lem:displacement}`,
    `lines 1375–1393`).
  - `example62Perm10`, `example62Perm7`, `example_6_2_verification` (`lines 1397–1400`).
-/

@[expose] public section

namespace Papers.arxiv_2512_05890

/-! ### Displacement function, displacement list, and prefix sums -/

/-- The integer displacement `(π i : ℤ) - (i : ℤ)` of a permutation `π : Equiv.Perm (Fin n)` at
position `i : Fin n`. Because `(a + 1) - (b + 1) = a - b`, this agrees identically with the
1-indexed formula `π_i - i` on `[n] = {1, …, n}`. -/
def permDisplacement {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  (π i : ℤ) - (i : ℤ)

theorem permDisplacement_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permDisplacement π i = (π i : ℤ) - (i : ℤ) :=
  rfl

@[simp]
theorem permDisplacement_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permDisplacement π i = (π i : ℤ) - (i : ℤ) :=
  rfl

theorem permDisplacement_refl {n : ℕ} (i : Fin n) :
    permDisplacement (Equiv.refl (Fin n)) i = 0 := by
  simp

/-- Adding a permutation's displacement at `i` to `i` recovers `(π i : ℤ)`. -/
theorem add_permDisplacement {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (i : ℤ) + permDisplacement π i = (π i : ℤ) := by
  simp

/-- At index `0`, the displacement of any permutation `π : Equiv.Perm (Fin n)` (`1 ≤ n`) is
nonnegative. -/
theorem permDisplacement_nonneg_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    0 ≤ permDisplacement π ⟨0, hn⟩ := by
  simp

/-- For every `i : Fin n`, `(i : ℤ) + permDisplacement π i` lies in `[0, n)`. -/
theorem permDisplacement_bounds {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    0 ≤ (i : ℤ) + permDisplacement π i ∧ (i : ℤ) + permDisplacement π i < n := by
  rw [add_permDisplacement]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (π i).isLt⟩

/-- For every permutation `π : Equiv.Perm (Fin n)`, the map `i ↦ (i : ℤ) + permDisplacement π i` is
injective. -/
theorem injective_add_permDisplacement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (fun i : Fin n ↦ (i : ℤ) + permDisplacement π i) := by
  intro i j hij
  simp only [add_permDisplacement, Nat.cast_inj, Fin.val_inj] at hij
  exact π.injective hij

/-- The sum of all displacements of a permutation is zero. -/
theorem sum_permDisplacement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, permDisplacement π i = 0 := by
  simp only [permDisplacement_apply, Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin n, ((π i : ℕ) : ℤ) = ∑ i : Fin n, ((i : ℕ) : ℤ) :=
    Equiv.sum_comp π (fun x : Fin n ↦ ((x : ℕ) : ℤ))
  linarith

/-- The displacement list `d(π) = (π_1 - 1, …, π_n - n)` of `π : Equiv.Perm (Fin n)`, defined as
`List.ofFn (permDisplacement π)`. -/
def displacementList {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℤ :=
  List.ofFn (permDisplacement π)

theorem displacementList_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    displacementList π = List.ofFn (permDisplacement π) :=
  rfl

@[simp]
theorem length_displacementList {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (displacementList π).length = n := by
  simp [displacementList]

@[simp]
theorem getElem_displacementList {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k < (displacementList π).length) :
    (displacementList π)[k] = permDisplacement π ⟨k, by simpa using hk⟩ := by
  simp [displacementList]

/-- A permutation on `Fin n` is uniquely determined by its displacement list `d(π)`. -/
theorem displacementList_injective {n : ℕ} :
    Function.Injective (displacementList (n := n)) := by
  intro π₁ π₂ h
  simp only [displacementList, List.ofFn_inj] at h
  ext i
  have hi := congr_fun h i
  simp only [permDisplacement_apply, sub_left_inj, Nat.cast_inj] at hi
  exact hi

@[simp]
theorem displacementList_inj {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} :
    displacementList π₁ = displacementList π₂ ↔ π₁ = π₂ :=
  displacementList_injective.eq_iff

/-- The sum of entries in the displacement list `d(π)` is zero. -/
@[simp]
theorem sum_displacementList {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (displacementList π).sum = 0 := by
  rw [displacementList, List.sum_ofFn]
  exact sum_permDisplacement π

private lemma sum_finset_nat_ge_range :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k → ∑ i ∈ Finset.range k, i ≤ ∑ x ∈ S, x
  | 0, S, hS => by simp [Finset.card_eq_zero.mp hS]
  | k + 1, S, hS => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    let S' := S.erase m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hS]
      omega
    have ih := sum_finset_nat_ge_range k S' hcard'
    have hkm : k ≤ m := by
      by_contra hlt
      push Not at hlt
      have hsub : S ⊆ Finset.range k := by
        intro x hx
        rw [Finset.mem_range]
        exact lt_of_le_of_lt (Finset.le_max' S x hx) hlt
      have hle := Finset.card_le_card hsub
      rw [hS, Finset.card_range] at hle
      omega
    rw [Finset.sum_range_succ]
    have hsplit : ∑ x ∈ S', x + m = ∑ x ∈ S, x := Finset.sum_erase_add S id hm_mem
    omega

/-- Any prefix sum of displacements `∑_{i < k} d(π)_i` (for `k ≤ n`) is nonnegative, because any
`k` distinct values in `ℕ` have sum at least `0 + 1 + ⋯ + (k - 1)`. -/
theorem prefix_sum_permDisplacement_nonneg {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    0 ≤ ∑ i : Fin k, permDisplacement π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  let f : Fin k ↪ ℕ :=
    ⟨fun i ↦ (π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val, fun i j hij ↦ by
      have h1 : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) =
          ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ :=
        π.injective (Fin.ext hij)
      exact Fin.ext (Fin.mk.inj h1)⟩
  let S : Finset ℕ := Finset.univ.map f
  have hScard : S.card = k := by simp [S]
  have hnat : ∑ x ∈ Finset.range k, x ≤ ∑ x ∈ S, x := sum_finset_nat_ge_range k S hScard
  have hSsum : ∑ x ∈ S, x = ∑ i : Fin k, (π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val := by
    simp only [S, Finset.sum_map]
    rfl
  have hrsum : ∑ x ∈ Finset.range k, x = ∑ i : Fin k, i.val :=
    (Fin.sum_univ_eq_sum_range (fun x ↦ x) k).symm
  rw [hSsum, hrsum] at hnat
  have hint : (∑ i : Fin k, (i.val : ℤ)) ≤
      ∑ i : Fin k, ((π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val : ℤ) := by
    exact_mod_cast hnat
  simp only [permDisplacement_apply, Finset.sum_sub_distrib]
  linarith

private lemma take_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    (List.ofFn f).take k = List.ofFn (fun i : Fin k ↦ f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2
    simp

/-- Every prefix sum `((displacementList π).take k).sum` of a permutation's displacement list is
nonnegative for arbitrary `k : ℕ`. -/
theorem take_displacementList_sum_nonneg {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    0 ≤ ((displacementList π).take k).sum := by
  by_cases hk : k ≤ n
  · rw [displacementList, take_ofFn_eq _ hk, List.sum_ofFn]
    exact prefix_sum_permDisplacement_nonneg π hk
  · have hge : (displacementList π).length ≤ k := by
      rw [length_displacementList]
      omega
    rw [List.take_of_length_le hge, sum_displacementList]

/-! ### Characterization of displacement vectors and lists -/

/-- A vector `d : Fin n → ℤ` is a permutation displacement vector if `d = permDisplacement π` for
some permutation `π : Equiv.Perm (Fin n)`. -/
def IsDisplacementVec {n : ℕ} (d : Fin n → ℤ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), permDisplacement π = d

theorem isDisplacementVec_def {n : ℕ} (d : Fin n → ℤ) :
    IsDisplacementVec d ↔ ∃ π : Equiv.Perm (Fin n), permDisplacement π = d :=
  Iff.rfl

/-- Exact characterization of displacement vectors: `d : Fin n → ℤ` arises as `permDisplacement π`
for a permutation `π : Equiv.Perm (Fin n)` if and only if every shifted value `(i : ℤ) + d i` lies
in `[0, n)` and the map `i ↦ (i : ℤ) + d i` is injective. -/
theorem isDisplacementVec_iff {n : ℕ} (d : Fin n → ℤ) :
    IsDisplacementVec d ↔
      (∀ i : Fin n, 0 ≤ (i : ℤ) + d i ∧ (i : ℤ) + d i < n) ∧
        Function.Injective (fun i : Fin n ↦ (i : ℤ) + d i) := by
  constructor
  · rintro ⟨π, rfl⟩
    exact ⟨permDisplacement_bounds π, injective_add_permDisplacement π⟩
  · rintro ⟨hbdd, hinj⟩
    let g : Fin n → Fin n := fun i ↦
      ⟨((i : ℤ) + d i).toNat, by
        have h0 := (hbdd i).1
        have h1 := (hbdd i).2
        omega⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have hval : ((i : ℤ) + d i).toNat = ((j : ℤ) + d j).toNat := congr_arg Fin.val hij
      have hi0 := (hbdd i).1
      have hj0 := (hbdd j).1
      have hival : ((i : ℤ) + d i) = ((j : ℤ) + d j) := by omega
      exact hinj hival
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨π, ?_⟩
    ext i
    simp only [permDisplacement_apply, π, Equiv.ofBijective_apply, g]
    have hi0 := (hbdd i).1
    omega

/-- Given `d : Fin n → ℤ` satisfying the range and injectivity bounds, construct the unique
permutation `π : Equiv.Perm (Fin n)` whose displacement vector is `d`. -/
noncomputable def permOfDisplacementVec {n : ℕ} (d : Fin n → ℤ)
    (hbdd : ∀ i : Fin n, 0 ≤ (i : ℤ) + d i ∧ (i : ℤ) + d i < n)
    (hinj : Function.Injective (fun i : Fin n ↦ (i : ℤ) + d i)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n ↦ ⟨((i : ℤ) + d i).toNat, by
      have h0 := (hbdd i).1
      have h1 := (hbdd i).2
      omega⟩)
    (Finite.injective_iff_bijective.mp fun i j hij ↦ by
      have hval : ((i : ℤ) + d i).toNat = ((j : ℤ) + d j).toNat := congr_arg Fin.val hij
      have hi0 := (hbdd i).1
      have hj0 := (hbdd j).1
      have hival : (i : ℤ) + d i = (j : ℤ) + d j := by omega
      exact hinj hival)

@[simp]
theorem val_permOfDisplacementVec_apply {n : ℕ} (d : Fin n → ℤ)
    (hbdd : ∀ i : Fin n, 0 ≤ (i : ℤ) + d i ∧ (i : ℤ) + d i < n)
    (hinj : Function.Injective (fun i : Fin n ↦ (i : ℤ) + d i)) (i : Fin n) :
    ((permOfDisplacementVec d hbdd hinj i : Fin n) : ℤ) = (i : ℤ) + d i := by
  simp only [permOfDisplacementVec, Equiv.ofBijective_apply]
  have hi0 := (hbdd i).1
  omega

@[simp]
theorem permDisplacement_permOfDisplacementVec {n : ℕ} (d : Fin n → ℤ)
    (hbdd : ∀ i : Fin n, 0 ≤ (i : ℤ) + d i ∧ (i : ℤ) + d i < n)
    (hinj : Function.Injective (fun i : Fin n ↦ (i : ℤ) + d i)) :
    permDisplacement (permOfDisplacementVec d hbdd hinj) = d := by
  ext i
  rw [permDisplacement_apply, val_permOfDisplacementVec_apply]
  ring

/-- A list `L : List ℤ` is a displacement list on `n` elements if `L = displacementList π` for some
permutation `π : Equiv.Perm (Fin n)`. -/
def IsDisplacementList (n : ℕ) (L : List ℤ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), displacementList π = L

theorem isDisplacementList_def (n : ℕ) (L : List ℤ) :
    IsDisplacementList n L ↔ ∃ π : Equiv.Perm (Fin n), displacementList π = L :=
  Iff.rfl

@[simp]
theorem isDisplacementList_ofFn_iff {n : ℕ} (d : Fin n → ℤ) :
    IsDisplacementList n (List.ofFn d) ↔ IsDisplacementVec d := by
  simp [IsDisplacementList, IsDisplacementVec, displacementList]

theorem isDisplacementList_iff (n : ℕ) (L : List ℤ) :
    IsDisplacementList n L ↔
      ∃ hlen : L.length = n, IsDisplacementVec (fun i : Fin n ↦ L[i.val]'(by omega)) := by
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨length_displacementList π, π, ?_⟩
    ext i
    simp
  · rintro ⟨hlen, π, hπ⟩
    refine ⟨π, ?_⟩
    apply List.ext_getElem
    · rw [length_displacementList, hlen]
    · intro i h1 h2
      rw [getElem_displacementList, hπ]

/-! ### Permutations with restricted displacements `\Pi_n^J` and odd displacement count `N_o(π)` -/

/-- The finite set `\Pi_n^J` of permutations `π : Equiv.Perm (Fin n)` whose displacements all lie
in `J : Set ℤ`. -/
noncomputable def restrictedDispPerms (J : Set ℤ) (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun π ↦ ∀ i : Fin n, permDisplacement π i ∈ J

@[simp]
theorem mem_restrictedDispPerms_iff {J : Set ℤ} {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ restrictedDispPerms J n ↔ ∀ i : Fin n, permDisplacement π i ∈ J := by
  classical
  unfold restrictedDispPerms
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `restrictedDispPerms J n` expressed via all entries of `displacementList π`. -/
theorem mem_restrictedDispPerms_iff_displacementList {J : Set ℤ} {n : ℕ}
    {π : Equiv.Perm (Fin n)} :
    π ∈ restrictedDispPerms J n ↔ ∀ d ∈ displacementList π, d ∈ J := by
  rw [mem_restrictedDispPerms_iff, displacementList, List.forall_mem_ofFn_iff]

/-- Monotonicity of `\Pi_n^J` with respect to inclusion of the allowed displacement set `J`. -/
theorem restrictedDispPerms_mono {J₁ J₂ : Set ℤ} (hJ : J₁ ⊆ J₂) (n : ℕ) :
    restrictedDispPerms J₁ n ⊆ restrictedDispPerms J₂ n := by
  intro π hπ
  rw [mem_restrictedDispPerms_iff] at hπ ⊢
  exact fun i ↦ hJ (hπ i)

/-- The number `N_o(π)` of odd integers in the displacement list `d(π)` of
`π : Equiv.Perm (Fin n)`. -/
def oddDisplacementCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (displacementList π).countP (fun d : ℤ ↦ decide (Odd d))

theorem oddDisplacementCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oddDisplacementCount π = (displacementList π).countP (fun d : ℤ ↦ decide (Odd d)) :=
  rfl

/-- `oddDisplacementCount π` equals the length of the sublist of non-even entries of `d(π)`. -/
theorem oddDisplacementCount_eq_length_filter {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oddDisplacementCount π =
      ((displacementList π).filter (fun d : ℤ ↦ decide (¬ Even d))).length := by
  rw [oddDisplacementCount, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro d hd
  simp [Int.not_even_iff_odd]

/-- `oddDisplacementCount π` equals the cardinality of
`{i : Fin n | Odd (permDisplacement π i)}`. -/
theorem oddDisplacementCount_eq_card_filter {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oddDisplacementCount π =
      (Finset.univ.filter fun i : Fin n ↦ Odd (permDisplacement π i)).card := by
  have h1 : ∀ m (f : Fin m → ℤ),
      (List.ofFn f).countP (fun d : ℤ ↦ decide (Odd d)) =
        (Finset.univ.filter fun i : Fin m ↦ Odd (f i)).card := by
    intro m
    induction m with
    | zero =>
      intro f
      simp
    | succ m ih =>
      intro f
      rw [List.ofFn_succ, List.countP_cons, ih, Fin.card_filter_univ_succ]
      by_cases h0 : Odd (f 0)
      · simp [h0, Nat.add_comm]
      · simp [h0]
  exact h1 n (permDisplacement π)

private lemma even_card_odd_of_sum_eq {α : Type*} (s : Finset α) (f : α → ℤ) :
    Even (∑ x ∈ s, f x) ↔ Even (s.filter fun x ↦ Odd (f x)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hodd
    · have hnotmem : a ∉ s.filter (fun x ↦ Odd (f x)) := fun hm ↦
        ha (Finset.mem_of_mem_filter a hm)
      rw [Finset.card_insert_of_notMem hnotmem]
      rcases hodd with ⟨k, hk⟩
      constructor
      · rintro ⟨m, hm⟩
        have hev : ¬ Even (∑ x ∈ s, f x) := by
          rintro ⟨q, hq⟩
          omega
        have hncard : ¬ Even (s.filter fun x ↦ Odd (f x)).card := mt ih.mpr hev
        rw [Nat.not_even_iff_odd] at hncard
        rcases hncard with ⟨r, hr⟩
        exact ⟨r + 1, by omega⟩
      · rintro ⟨m, hm⟩
        have hncard : ¬ Even (s.filter fun x ↦ Odd (f x)).card := by
          rintro ⟨q, hq⟩
          omega
        have hnotsum : ¬ Even (∑ x ∈ s, f x) := mt ih.mp hncard
        rw [Int.not_even_iff_odd] at hnotsum
        rcases hnotsum with ⟨r, hr⟩
        exact ⟨k + r + 1, by omega⟩
    · have heva : Even (f a) := Int.not_odd_iff_even.mp hodd
      rcases heva with ⟨k, hk⟩
      constructor
      · rintro ⟨m, hm⟩
        exact ih.mp ⟨m - k, by omega⟩
      · intro hcard
        rcases ih.mpr hcard with ⟨r, hr⟩
        exact ⟨k + r, by omega⟩

/-- In every permutation `π : Equiv.Perm (Fin n)`, the number `N_o(π)` of odd displacements is even,
since the sum of all displacements of `π` is `0` (hence even). -/
theorem even_oddDisplacementCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Even (oddDisplacementCount π) := by
  rw [oddDisplacementCount_eq_card_filter, ← even_card_odd_of_sum_eq]
  rw [sum_permDisplacement]
  exact Even.zero

/-! ### Displacements in `{-2, -1, j - 2}` and `\label{lem:displacement}` -/

/-- The standard 3-element displacement set `{-2, -1, (j : ℤ) - 2}` associated to part size
`j : ℕ`. -/
def threeDispSet (j : ℕ) : Set ℤ :=
  {-2, -1, (j : ℤ) - 2}

theorem threeDispSet_def (j : ℕ) :
    threeDispSet j = ({-2, -1, (j : ℤ) - 2} : Set ℤ) :=
  rfl

@[simp]
theorem mem_threeDispSet_iff {j : ℕ} {d : ℤ} :
    d ∈ threeDispSet j ↔ d = -2 ∨ d = -1 ∨ d = (j : ℤ) - 2 := by
  simp [threeDispSet]

/-- Initial-displacement property: for `n ≥ 1`, any permutation
`π ∈ \Pi_n^{\{-2, -1, j - 2\}}` has initial displacement `d_1 = j - 2`. -/
theorem permDisplacement_zero_eq_of_mem_threeDispSet {n j : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n) :
    permDisplacement π ⟨0, hn⟩ = (j : ℤ) - 2 := by
  have hmem := (mem_restrictedDispPerms_iff.mp hπ) ⟨0, hn⟩
  have hnonneg : 0 ≤ permDisplacement π ⟨0, hn⟩ := permDisplacement_nonneg_zero π hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h2 | h1 | hj
  · omega
  · omega
  · exact hj

/-- Nonemptiness of `\Pi_n^{\{-2, -1, j - 2\}}` for `1 ≤ n` forces `2 ≤ j`. -/
theorem two_le_of_mem_threeDispSet {n j : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n) :
    2 ≤ j := by
  have h0 := permDisplacement_zero_eq_of_mem_threeDispSet hn hπ
  have hnonneg : 0 ≤ permDisplacement π ⟨0, hn⟩ := permDisplacement_nonneg_zero π hn
  omega

/-- Nonemptiness of `\Pi_n^{\{-2, -1, j - 2\}}` for `1 ≤ n` forces `j - 1 ≤ n`. -/
theorem pred_le_of_mem_threeDispSet {n j : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n) :
    j - 1 ≤ n := by
  have h0 := permDisplacement_zero_eq_of_mem_threeDispSet hn hπ
  have hbdd := (permDisplacement_bounds π ⟨0, hn⟩).2
  have h2 := two_le_of_mem_threeDispSet hn hπ
  rw [h0] at hbdd
  change (0 : ℤ) + ((j : ℤ) - 2) < (n : ℤ) at hbdd
  omega

/-- For `1 ≤ n` and `π ∈ \Pi_n^{\{-2, -1, j - 2\}}`, `(π ⟨0, hn⟩).val = j - 2`. -/
theorem val_apply_zero_of_mem_threeDispSet {n j : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n) :
    (π ⟨0, hn⟩).val = j - 2 := by
  have h0 := permDisplacement_zero_eq_of_mem_threeDispSet hn hπ
  have h2 := two_le_of_mem_threeDispSet hn hπ
  rw [permDisplacement_apply] at h0
  change ((π ⟨0, hn⟩).val : ℤ) - (0 : ℤ) = (j : ℤ) - 2 at h0
  omega

/-- When `π ∈ \Pi_n^{\{-2, -1, j - 2\}}` has a positive index `k` with `d(π)_k = j - 2`,
`nextJumpIdx π j h` is the smallest positive index `r₀ < n` (corresponding to `r = r₀ + 1 > 1` in
1-indexed notation) such that `permDisplacement π ⟨r₀, _⟩ = (j : ℤ) - 2`. -/
noncomputable def nextJumpIdx {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (h : ∃ k : Fin n, 0 < k.val ∧ permDisplacement π k = (j : ℤ) - 2) : ℕ := by
  classical
  have hex : ∃ r₀ : ℕ, 0 < r₀ ∧ ∃ hr₀ : r₀ < n, permDisplacement π ⟨r₀, hr₀⟩ = (j : ℤ) - 2 := by
    rcases h with ⟨⟨r₀, hr₀⟩, hpos, heq⟩
    exact ⟨r₀, hpos, hr₀, heq⟩
  exact Nat.find hex

/-- `nextJumpIdx π j h` is strictly positive. -/
theorem nextJumpIdx_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (h : ∃ k : Fin n, 0 < k.val ∧ permDisplacement π k = (j : ℤ) - 2) :
    0 < nextJumpIdx π j h := by
  classical
  unfold nextJumpIdx
  exact (Nat.find_spec (p := fun r₀ ↦
    0 < r₀ ∧ ∃ hr₀ : r₀ < n, permDisplacement π ⟨r₀, hr₀⟩ = (j : ℤ) - 2) _).1

/-- `nextJumpIdx π j h` is strictly less than `n`. -/
theorem nextJumpIdx_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (h : ∃ k : Fin n, 0 < k.val ∧ permDisplacement π k = (j : ℤ) - 2) :
    nextJumpIdx π j h < n := by
  classical
  unfold nextJumpIdx
  exact (Nat.find_spec (p := fun r₀ ↦
    0 < r₀ ∧ ∃ hr₀ : r₀ < n, permDisplacement π ⟨r₀, hr₀⟩ = (j : ℤ) - 2) _).2.1

/-- Evaluating `permDisplacement π` at `nextJumpIdx π j h` yields `(j : ℤ) - 2`. -/
theorem permDisplacement_nextJumpIdx {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (h : ∃ k : Fin n, 0 < k.val ∧ permDisplacement π k = (j : ℤ) - 2) :
    permDisplacement π ⟨nextJumpIdx π j h, nextJumpIdx_lt π j h⟩ = (j : ℤ) - 2 := by
  classical
  unfold nextJumpIdx
  exact (Nat.find_spec (p := fun r₀ ↦
    0 < r₀ ∧ ∃ hr₀ : r₀ < n, permDisplacement π ⟨r₀, hr₀⟩ = (j : ℤ) - 2) _).2.2

/-- Minimality of `nextJumpIdx π j h`: every positive index `i < nextJumpIdx π j h` has
displacement different from `(j : ℤ) - 2`. -/
theorem permDisplacement_ne_of_lt_nextJumpIdx {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (h : ∃ k : Fin n, 0 < k.val ∧ permDisplacement π k = (j : ℤ) - 2)
    {i : ℕ} (hi0 : 0 < i) (hir : i < nextJumpIdx π j h) :
    permDisplacement π ⟨i, lt_trans hir (nextJumpIdx_lt π j h)⟩ ≠ (j : ℤ) - 2 := by
  classical
  intro heq
  unfold nextJumpIdx at hir
  exact Nat.find_min
    (p := fun r₀ ↦ 0 < r₀ ∧ ∃ hr₀ : r₀ < n, permDisplacement π ⟨r₀, hr₀⟩ = (j : ℤ) - 2)
    _ hir ⟨hi0, lt_trans hir (nextJumpIdx_lt π j h), heq⟩

/-- Any positive index `r₀ < n` with `permDisplacement π ⟨r₀, hr₀⟩ = (j : ℤ) - 2` forces `j ≤ n`. -/
theorem le_of_pos_permDisplacement_eq {n j : ℕ} (π : Equiv.Perm (Fin n))
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2) :
    j ≤ n := by
  have hbdd := (permDisplacement_bounds π ⟨r₀, hr₀_lt⟩).2
  rw [hdr] at hbdd
  change (r₀ : ℤ) + ((j : ℤ) - 2) < (n : ℤ) at hbdd
  omega

/-- Upper bound on the first positive jump: if `r₀ > 0` is the
smallest positive index with `d(π)_{r₀} = j - 2` (so 1-indexed `r = r₀ + 1`), then `r₀ < j`
(`r ≤ j`). -/
theorem lt_of_minimal_pos_permDisplacement_eq {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2) :
    r₀ < j := by
  have hn : 1 ≤ n := by omega
  have h2 : 2 ≤ j := two_le_of_mem_threeDispSet hn hπ
  have h0val : (π ⟨0, hn⟩).val = j - 2 := val_apply_zero_of_mem_threeDispSet hn hπ
  by_contra hge
  push Not at hge
  have hjn : j ≤ n := le_of_pos_permDisplacement_eq π hr₀_pos hr₀_lt hdr
  let f : Fin j → Fin (j - 1) := fun i ↦
    ⟨(π ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩).val, by
      by_cases hi0 : i.val = 0
      · have heq : (⟨i.val, lt_of_lt_of_le i.isLt hjn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hi0
        rw [heq, h0val]
        omega
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hir : i.val < r₀ := lt_of_lt_of_le i.isLt hge
        have hmem := (mem_restrictedDispPerms_iff.mp hπ) ⟨i.val, lt_trans hir hr₀_lt⟩
        have hne := hmin i.val hir hipos
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        have hd : permDisplacement π ⟨i.val, lt_trans hir hr₀_lt⟩ = -2 ∨
            permDisplacement π ⟨i.val, lt_trans hir hr₀_lt⟩ = -1 := by
          rcases hmem with h_2 | h_1 | hj'
          · exact Or.inl h_2
          · exact Or.inr h_1
          · exact absurd hj' hne
        have hval := add_permDisplacement π ⟨i.val, lt_trans hir hr₀_lt⟩
        change (i.val : ℤ) + permDisplacement π ⟨i.val, lt_trans hir hr₀_lt⟩ =
          ((π ⟨i.val, lt_trans hir hr₀_lt⟩).val : ℤ) at hval
        have hij := i.isLt
        rcases hd with hd2 | hd1 <;> omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : (f a).val = (f b).val := congr_arg Fin.val hab
    dsimp [f] at hval
    have hfin := π.injective (Fin.ext hval)
    exact Fin.ext (Fin.mk.inj hfin)
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Displacements strictly between index `0` and the first positive jump `r₀`: for `1 ≤ i < r₀`
(matching `2 ≤ i + 1 ≤ r - 1` in 1-indexed
notation), `permDisplacement π ⟨i, _⟩ = -1`. -/
theorem permDisplacement_eq_neg_one_of_lt_jump {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2)
    {i : ℕ} (hi1 : 1 ≤ i) (hir : i < r₀) :
    permDisplacement π ⟨i, lt_trans hir hr₀_lt⟩ = -1 := by
  have hn : 1 ≤ n := by omega
  have h2 : 2 ≤ j := two_le_of_mem_threeDispSet hn hπ
  have hrj : r₀ < j := lt_of_minimal_pos_permDisplacement_eq hπ hr₀_pos hr₀_lt hdr hmin
  -- Every value `< r₀ - 1` has its preimage under `π` strictly inside `{1, …, r₀ - 1}`.
  have h0val : (π ⟨0, hn⟩).val = j - 2 := val_apply_zero_of_mem_threeDispSet hn hπ
  have hpre : ∀ m : ℕ, (hm : m < r₀ - 1) →
      1 ≤ (π.symm ⟨m, by omega⟩).val ∧ (π.symm ⟨m, by omega⟩).val < r₀ := by
    intro m hm
    set k := π.symm ⟨m, by omega⟩
    have hπk : π k = ⟨m, by omega⟩ := π.apply_symm_apply _
    have hkval : (π k).val = m := congr_arg Fin.val hπk
    constructor
    · by_contra hk0
      push Not at hk0
      have hkval0 : k.val = 0 := by omega
      have hkeq : k = ⟨0, hn⟩ := Fin.ext hkval0
      rw [hkeq, h0val] at hkval
      omega
    · by_contra hkr
      push Not at hkr
      by_cases hkeqr : k.val = r₀
      · have hkeq : k = ⟨r₀, hr₀_lt⟩ := Fin.ext hkeqr
        have hdk := hdr
        rw [← hkeq, permDisplacement_apply, hkval] at hdk
        omega
      · have hkgt : r₀ + 1 ≤ k.val := by omega
        have hmem := (mem_restrictedDispPerms_iff.mp hπ) k
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        have hdk := add_permDisplacement π k
        rw [hkval] at hdk
        rcases hmem with h_2 | h_1 | hj' <;> omega
  let embS : {x // x ∈ Finset.range (r₀ - 1)} ↪ Fin n :=
    ⟨fun x ↦ ⟨x.1 + 1, by have hx := Finset.mem_range.mp x.2; omega⟩, fun a b hab ↦ by
      simp only [Fin.mk.injEq] at hab
      exact Subtype.ext (by omega)⟩
  let embT : {x // x ∈ Finset.range (r₀ - 1)} ↪ Fin n :=
    ⟨fun x ↦ π.symm ⟨x.1, by have hx := Finset.mem_range.mp x.2; omega⟩, fun a b hab ↦ by
      have h1 := π.symm.injective hab
      simp only [Fin.mk.injEq] at h1
      exact Subtype.ext h1⟩
  let S : Finset (Fin n) := (Finset.range (r₀ - 1)).attach.map embS
  let T : Finset (Fin n) := (Finset.range (r₀ - 1)).attach.map embT
  have hTsubS : T ⊆ S := by
    intro k hk
    simp only [T, Finset.mem_map, Finset.mem_attach, true_and] at hk
    rcases hk with ⟨⟨m, hm⟩, rfl⟩
    have hm' : m < r₀ - 1 := Finset.mem_range.mp hm
    have hp := hpre m hm'
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨⟨(π.symm ⟨m, by omega⟩).val - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    apply Fin.ext
    change (π.symm ⟨m, by omega⟩).val - 1 + 1 = (π.symm ⟨m, by omega⟩).val
    omega
  have hcardEq : T.card = S.card := by simp [T, S]
  have hTS : T = S := Finset.eq_of_subset_of_card_le hTsubS (le_of_eq hcardEq.symm)
  have hsum_val : ∑ k ∈ S, ((π k).val : ℤ) = ∑ m ∈ Finset.range (r₀ - 1), (m : ℤ) := by
    rw [← hTS]
    simp only [T, Finset.sum_map]
    have heq : ∀ x : {x // x ∈ Finset.range (r₀ - 1)}, ((π (embT x)).val : ℤ) = (x.1 : ℤ) := by
      intro x
      change ((π (π.symm ⟨x.1, _⟩)).val : ℤ) = (x.1 : ℤ)
      rw [Equiv.apply_symm_apply]
    simp_rw [heq]
    exact Finset.sum_attach (Finset.range (r₀ - 1)) (fun x ↦ (x : ℤ))
  have hsum_idx : ∑ k ∈ S, (k.val : ℤ) = ∑ m ∈ Finset.range (r₀ - 1), ((m : ℤ) + 1) := by
    simp only [S, Finset.sum_map]
    have heq : ∀ x : {x // x ∈ Finset.range (r₀ - 1)}, ((embS x).val : ℤ) = (x.1 : ℤ) + 1 := by
      intro x
      change ((x.1 + 1 : ℕ) : ℤ) = (x.1 : ℤ) + 1
      omega
    simp_rw [heq]
    exact Finset.sum_attach (Finset.range (r₀ - 1)) (fun x ↦ (x : ℤ) + 1)
  have hsum_disp : ∑ k ∈ S, (permDisplacement π k + 1) = 0 := by
    have h1 : ∑ k ∈ S, (permDisplacement π k + 1) =
        ∑ k ∈ S, ((π k).val : ℤ) - ∑ k ∈ S, (k.val : ℤ) + ∑ k ∈ S, (1 : ℤ) := by
      simp only [permDisplacement_apply, sub_add, Finset.sum_sub_distrib]
    rw [h1, hsum_val, hsum_idx]
    have hcardS : ∑ k ∈ S, (1 : ℤ) = ∑ m ∈ Finset.range (r₀ - 1), (1 : ℤ) := by
      simp [S]
    rw [hcardS, Finset.sum_add_distrib]
    ring
  have hnonpos : ∀ k ∈ S, permDisplacement π k + 1 ≤ 0 := by
    intro k hk
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and] at hk
    rcases hk with ⟨⟨m, hm⟩, rfl⟩
    have hm' : m < r₀ - 1 := Finset.mem_range.mp hm
    have hmem := (mem_restrictedDispPerms_iff.mp hπ) (embS ⟨m, hm⟩)
    have hne : permDisplacement π (embS ⟨m, hm⟩) ≠ (j : ℤ) - 2 :=
      hmin (m + 1) (by omega) (by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h_2 | h_1 | hj'
    · omega
    · omega
    · exact absurd hj' hne
  have hall_zero : ∀ k ∈ S, permDisplacement π k + 1 = 0 := by
    have hneg : ∑ k ∈ S, -(permDisplacement π k + 1) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_disp, neg_zero]
    have hnn : ∀ k ∈ S, 0 ≤ -(permDisplacement π k + 1) := fun k hk ↦ by
      have := hnonpos k hk
      omega
    intro k hk
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg k hk
    omega
  have hiS : (⟨i, lt_trans hir hr₀_lt⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨⟨i - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    apply Fin.ext
    change i - 1 + 1 = i
    omega
  have hi0 := hall_zero _ hiS
  omega

/-- Displacements immediately following the first positive jump `r₀`:
for `r₀ < ℓ < j` (matching `r + 1 ≤ ℓ + 1 ≤ j` in 1-indexed notation),
`permDisplacement π ⟨ℓ, _⟩ = -2`. -/
theorem permDisplacement_eq_neg_two_of_gt_jump {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2)
    {ℓ : ℕ} (hℓr : r₀ < ℓ) (hℓj : ℓ < j) :
    permDisplacement π
        ⟨ℓ, lt_of_lt_of_le hℓj (le_of_pos_permDisplacement_eq π hr₀_pos hr₀_lt hdr)⟩ =
      -2 := by
  have hn : 1 ≤ n := by omega
  have hjn : j ≤ n := le_of_pos_permDisplacement_eq π hr₀_pos hr₀_lt hdr
  have h2 : 2 ≤ j := two_le_of_mem_threeDispSet hn hπ
  have hrj : r₀ < j := lt_of_minimal_pos_permDisplacement_eq hπ hr₀_pos hr₀_lt hdr hmin
  have h0val : (π ⟨0, hn⟩).val = j - 2 := val_apply_zero_of_mem_threeDispSet hn hπ
  -- Every value in `[r₀ - 1, j - 2)` has its preimage under `π` strictly inside `[r₀ + 1, j)`.
  have hpre : ∀ (m : ℕ) (hmhi : m < j - 2), r₀ - 1 ≤ m →
      r₀ + 1 ≤ (π.symm ⟨m, by omega⟩).val ∧ (π.symm ⟨m, by omega⟩).val < j := by
    intro m hmhi hmlo
    set k := π.symm ⟨m, by omega⟩
    have hπk : π k = ⟨m, by omega⟩ := π.apply_symm_apply _
    have hkval : (π k).val = m := congr_arg Fin.val hπk
    constructor
    · by_contra hkle
      push Not at hkle
      by_cases hk0 : k.val = 0
      · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk0
        rw [hkeq, h0val] at hkval
        omega
      · by_cases hkeqr : k.val = r₀
        · have hkeq : k = ⟨r₀, hr₀_lt⟩ := Fin.ext hkeqr
          have hdk := hdr
          rw [← hkeq, permDisplacement_apply, hkval] at hdk
          omega
        · have hk1 : 1 ≤ k.val := by omega
          have hkr : k.val < r₀ := by omega
          have hdk := permDisplacement_eq_neg_one_of_lt_jump hπ hr₀_pos hr₀_lt hdr hmin hk1 hkr
          have hkeq : (⟨k.val, lt_trans hkr hr₀_lt⟩ : Fin n) = k := Fin.ext rfl
          rw [hkeq, permDisplacement_apply, hkval] at hdk
          omega
    · by_contra hkge
      push Not at hkge
      have hmem := (mem_restrictedDispPerms_iff.mp hπ) k
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hdk := add_permDisplacement π k
      rw [hkval] at hdk
      rcases hmem with h_2 | h_1 | hj' <;> omega
  let len := j - 1 - r₀
  let embS : {x // x ∈ Finset.range len} ↪ Fin n :=
    ⟨fun x ↦ ⟨r₀ + 1 + x.1, by have hx := Finset.mem_range.mp x.2; omega⟩, fun a b hab ↦ by
      simp only [Fin.mk.injEq] at hab
      exact Subtype.ext (by omega)⟩
  let embT : {x // x ∈ Finset.range len} ↪ Fin n :=
    ⟨fun x ↦ π.symm ⟨r₀ - 1 + x.1, by have hx := Finset.mem_range.mp x.2; omega⟩, fun a b hab ↦ by
      have h1 := π.symm.injective hab
      simp only [Fin.mk.injEq] at h1
      exact Subtype.ext (by omega)⟩
  let S : Finset (Fin n) := (Finset.range len).attach.map embS
  let T : Finset (Fin n) := (Finset.range len).attach.map embT
  have hTsubS : T ⊆ S := by
    intro k hk
    simp only [T, Finset.mem_map, Finset.mem_attach, true_and] at hk
    rcases hk with ⟨⟨x, hx⟩, rfl⟩
    have hx' : x < len := Finset.mem_range.mp hx
    have hp := hpre (r₀ - 1 + x) (by omega) (by omega)
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨⟨(π.symm ⟨r₀ - 1 + x, by omega⟩).val - (r₀ + 1), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    apply Fin.ext
    change r₀ + 1 + ((π.symm ⟨r₀ - 1 + x, by omega⟩).val - (r₀ + 1)) =
      (π.symm ⟨r₀ - 1 + x, by omega⟩).val
    omega
  have hcardEq : T.card = S.card := by simp [T, S]
  have hTS : T = S := Finset.eq_of_subset_of_card_le hTsubS (le_of_eq hcardEq.symm)
  have hsum_val : ∑ k ∈ S, ((π k).val : ℤ) =
      ∑ x ∈ Finset.range len, (((r₀ - 1 : ℕ) : ℤ) + (x : ℤ)) := by
    rw [← hTS]
    simp only [T, Finset.sum_map]
    have heq : ∀ x : {x // x ∈ Finset.range len},
        ((π (embT x)).val : ℤ) = ((r₀ - 1 : ℕ) : ℤ) + (x.1 : ℤ) := by
      intro x
      change ((π (π.symm ⟨r₀ - 1 + x.1, _⟩)).val : ℤ) = ((r₀ - 1 : ℕ) : ℤ) + (x.1 : ℤ)
      rw [Equiv.apply_symm_apply]
      change ((r₀ - 1 + x.1 : ℕ) : ℤ) = ((r₀ - 1 : ℕ) : ℤ) + (x.1 : ℤ)
      omega
    simp_rw [heq]
    exact Finset.sum_attach (Finset.range len) (fun x ↦ ((r₀ - 1 : ℕ) : ℤ) + (x : ℤ))
  have hsum_idx : ∑ k ∈ S, (k.val : ℤ) =
      ∑ x ∈ Finset.range len, (((r₀ + 1 : ℕ) : ℤ) + (x : ℤ)) := by
    simp only [S, Finset.sum_map]
    have heq : ∀ x : {x // x ∈ Finset.range len},
        ((embS x).val : ℤ) = ((r₀ + 1 : ℕ) : ℤ) + (x.1 : ℤ) := by
      intro x
      change ((r₀ + 1 + x.1 : ℕ) : ℤ) = ((r₀ + 1 : ℕ) : ℤ) + (x.1 : ℤ)
      omega
    simp_rw [heq]
    exact Finset.sum_attach (Finset.range len) (fun x ↦ ((r₀ + 1 : ℕ) : ℤ) + (x : ℤ))
  have hsum_disp : ∑ k ∈ S, (permDisplacement π k + 2) = 0 := by
    have h1 : ∑ k ∈ S, (permDisplacement π k + 2) =
        ∑ k ∈ S, ((π k).val : ℤ) - ∑ k ∈ S, (k.val : ℤ) + ∑ k ∈ S, (2 : ℤ) := by
      simp only [permDisplacement_apply, sub_add, Finset.sum_sub_distrib]
    rw [h1, hsum_val, hsum_idx]
    have hcardS : ∑ k ∈ S, (2 : ℤ) = ∑ x ∈ Finset.range len, (2 : ℤ) := by
      simp [S]
    rw [hcardS]
    have hr0cast : ((r₀ + 1 : ℕ) : ℤ) = ((r₀ - 1 : ℕ) : ℤ) + 2 := by omega
    rw [hr0cast]
    simp only [Finset.sum_add_distrib]
    ring
  have hnonneg : ∀ k ∈ S, 0 ≤ permDisplacement π k + 2 := by
    intro k hk
    have hmem := (mem_restrictedDispPerms_iff.mp hπ) k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h_2 | h_1 | hj' <;> omega
  have hall_zero : ∀ k ∈ S, permDisplacement π k + 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_disp
  have hℓS : (⟨ℓ, lt_of_lt_of_le hℓj hjn⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨⟨ℓ - (r₀ + 1), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    apply Fin.ext
    change r₀ + 1 + (ℓ - (r₀ + 1)) = ℓ
    omega
  have hℓ0 := hall_zero _ hℓS
  omega

/-- The shrunk displacement vector `d' : Fin (n - r₀) → ℤ` in `\label{lem:displacement}`, with the
forward index shift `i + r₀` (matching `i + r - 1` in 1-indexed notation on `{1, …, n - r + 1}`). -/
def shrunkDisplacementVec {n : ℕ} (π : Equiv.Perm (Fin n)) (j r₀ : ℕ) (hr₀ : r₀ < n) :
    Fin (n - r₀) → ℤ :=
  fun i ↦
    if i.val = 0 then (j : ℤ) - 2
    else if i.val < j - r₀ then -1
    else permDisplacement π ⟨i.val + r₀, by omega⟩

theorem shrunkDisplacementVec_def {n : ℕ} (π : Equiv.Perm (Fin n)) (j r₀ : ℕ) (hr₀ : r₀ < n)
    (i : Fin (n - r₀)) :
    shrunkDisplacementVec π j r₀ hr₀ i =
      if i.val = 0 then (j : ℤ) - 2
      else if i.val < j - r₀ then -1
      else permDisplacement π ⟨i.val + r₀, by omega⟩ :=
  rfl

@[simp]
theorem shrunkDisplacementVec_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (j r₀ : ℕ) (hr₀ : r₀ < n) :
    shrunkDisplacementVec π j r₀ hr₀ ⟨0, by omega⟩ = (j : ℤ) - 2 := by
  simp [shrunkDisplacementVec]

/-- Evaluation of `shrunkDisplacementVec` in the middle block `0 < i < j - r₀`. -/
theorem shrunkDisplacementVec_eq_neg_one {n : ℕ} (π : Equiv.Perm (Fin n)) (j r₀ : ℕ)
    (hr₀ : r₀ < n) {i : Fin (n - r₀)} (hi0 : 0 < i.val) (hij : i.val < j - r₀) :
    shrunkDisplacementVec π j r₀ hr₀ i = -1 := by
  have hne : i.val ≠ 0 := by omega
  simp [shrunkDisplacementVec, hne, hij]

/-- Evaluation of `shrunkDisplacementVec` in the shifted tail `0 < i` and `j - r₀ ≤ i`. -/
theorem shrunkDisplacementVec_eq_shift {n : ℕ} (π : Equiv.Perm (Fin n)) (j r₀ : ℕ)
    (hr₀ : r₀ < n) {i : Fin (n - r₀)} (hi0 : 0 < i.val) (hij : j - r₀ ≤ i.val) :
    shrunkDisplacementVec π j r₀ hr₀ i = permDisplacement π ⟨i.val + r₀, by omega⟩ := by
  have hne : i.val ≠ 0 := by omega
  have hnotlt : ¬ i.val < j - r₀ := by omega
  simp [shrunkDisplacementVec, hne, hnotlt]

/-- Range bounds for `shrunkDisplacementVec` under the hypotheses of `\label{lem:displacement}`. -/
theorem shrunkDisplacementVec_bounds {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2)
    (i : Fin (n - r₀)) :
    0 ≤ (i : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt i ∧
      (i : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt i < (n - r₀ : ℕ) := by
  have hn : 1 ≤ n := by omega
  have h2 : 2 ≤ j := two_le_of_mem_threeDispSet hn hπ
  have hjn : j ≤ n := le_of_pos_permDisplacement_eq π hr₀_pos hr₀_lt hdr
  have hrj : r₀ < j := lt_of_minimal_pos_permDisplacement_eq hπ hr₀_pos hr₀_lt hdr hmin
  by_cases hi0 : i.val = 0
  · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hieq, shrunkDisplacementVec_zero]
    change 0 ≤ (0 : ℤ) + ((j : ℤ) - 2) ∧ (0 : ℤ) + ((j : ℤ) - 2) < ((n - r₀ : ℕ) : ℤ)
    have hr_bdd := (permDisplacement_bounds π ⟨r₀, hr₀_lt⟩).2
    rw [hdr] at hr_bdd
    change (r₀ : ℤ) + ((j : ℤ) - 2) < (n : ℤ) at hr_bdd
    omega
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
    by_cases hij : i.val < j - r₀
    · rw [shrunkDisplacementVec_eq_neg_one π j r₀ hr₀_lt hipos hij]
      have hislt := i.isLt
      omega
    · push Not at hij
      rw [shrunkDisplacementVec_eq_shift π j r₀ hr₀_lt hipos hij]
      have hmem := (mem_restrictedDispPerms_iff.mp hπ) ⟨i.val + r₀, by omega⟩
      have hbdd := permDisplacement_bounds π ⟨i.val + r₀, by omega⟩
      change 0 ≤ ((i.val + r₀ : ℕ) : ℤ) + permDisplacement π ⟨i.val + r₀, by omega⟩ ∧
        ((i.val + r₀ : ℕ) : ℤ) + permDisplacement π ⟨i.val + r₀, by omega⟩ < (n : ℤ) at hbdd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hne_neg2_at_one : i.val = 1 → permDisplacement π ⟨i.val + r₀, by omega⟩ ≠ -2 := by
        intro hi1 hd2
        have hjr : i.val + r₀ = j := by omega
        have h0val : (π ⟨0, hn⟩).val = j - 2 := val_apply_zero_of_mem_threeDispSet hn hπ
        have hjval := add_permDisplacement π ⟨i.val + r₀, by omega⟩
        rw [hd2] at hjval
        change ((i.val + r₀ : ℕ) : ℤ) + (-2) = ((π ⟨i.val + r₀, by omega⟩).val : ℤ) at hjval
        have heqval : (π ⟨i.val + r₀, by omega⟩).val = (π ⟨0, hn⟩).val := by omega
        have hinj := π.injective (Fin.ext heqval)
        have hidx : i.val + r₀ = 0 := Fin.mk.inj hinj
        omega
      rcases hmem with hd2 | hd1 | hdj
      · by_cases hi1 : i.val = 1
        · exact absurd hd2 (hne_neg2_at_one hi1)
        · have hi2 : 2 ≤ i.val := by omega
          have hislt := i.isLt
          omega
      · have hislt := i.isLt
        omega
      · omega

/-- Injectivity of `i ↦ (i : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt i` under the hypotheses of
`\label{lem:displacement}`. -/
theorem shrunkDisplacementVec_injective {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2) :
    Function.Injective (fun i : Fin (n - r₀) ↦
      (i : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt i) := by
  have hn : 1 ≤ n := by omega
  have h2 : 2 ≤ j := two_le_of_mem_threeDispSet hn hπ
  have hjn : j ≤ n := le_of_pos_permDisplacement_eq π hr₀_pos hr₀_lt hdr
  have hrj : r₀ < j := lt_of_minimal_pos_permDisplacement_eq hπ hr₀_pos hr₀_lt hdr hmin
  have h0val : (π ⟨0, hn⟩).val = j - 2 := val_apply_zero_of_mem_threeDispSet hn hπ
  have hval_AC : ∀ i : Fin (n - r₀), (i.val = 0 ∨ j - r₀ ≤ i.val) →
      (i : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt i =
        ((π ⟨i.val + r₀, by omega⟩).val : ℤ) - (r₀ : ℤ) ∧
      (j : ℤ) - 1 - (r₀ : ℤ) ≤ (i : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt i := by
    intro i hiAC
    have hform : (i : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt i =
        ((π ⟨i.val + r₀, by omega⟩).val : ℤ) - (r₀ : ℤ) := by
      by_cases hi0 : i.val = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hidx : (⟨i.val + r₀, by omega⟩ : Fin n) = ⟨r₀, hr₀_lt⟩ := by
          apply Fin.ext
          change i.val + r₀ = r₀
          omega
        rw [hidx, hieq, shrunkDisplacementVec_zero]
        have hrval := add_permDisplacement π ⟨r₀, hr₀_lt⟩
        rw [hdr] at hrval
        change (r₀ : ℤ) + ((j : ℤ) - 2) = ((π ⟨r₀, hr₀_lt⟩).val : ℤ) at hrval
        change (0 : ℤ) + ((j : ℤ) - 2) = ((π ⟨r₀, hr₀_lt⟩).val : ℤ) - (r₀ : ℤ)
        omega
      · rcases hiAC with hi0' | hij
        · exact absurd hi0' hi0
        · rw [shrunkDisplacementVec_eq_shift π j r₀ hr₀_lt (Nat.pos_of_ne_zero hi0) hij]
          have hval := add_permDisplacement π ⟨i.val + r₀, by omega⟩
          change ((i.val + r₀ : ℕ) : ℤ) + permDisplacement π ⟨i.val + r₀, by omega⟩ =
            ((π ⟨i.val + r₀, by omega⟩).val : ℤ) at hval
          omega
    refine ⟨hform, ?_⟩
    rw [hform]
    suffices hge : j - 1 ≤ (π ⟨i.val + r₀, by omega⟩).val by omega
    by_contra hlt
    push Not at hlt
    set m := (π ⟨i.val + r₀, by omega⟩).val
    by_cases hmj : m = j - 2
    · have heq : (π ⟨i.val + r₀, by omega⟩).val = (π ⟨0, hn⟩).val := by omega
      have hinj := π.injective (Fin.ext heq)
      have hidx : i.val + r₀ = 0 := Fin.mk.inj hinj
      omega
    · by_cases hmr : m < r₀ - 1
      · have hm1r : m + 1 < r₀ := by omega
        have hd1 :=
          permDisplacement_eq_neg_one_of_lt_jump hπ hr₀_pos hr₀_lt hdr hmin (by omega) hm1r
        have hv1 := add_permDisplacement π ⟨m + 1, lt_trans hm1r hr₀_lt⟩
        rw [hd1] at hv1
        change ((m + 1 : ℕ) : ℤ) + (-1) = ((π ⟨m + 1, lt_trans hm1r hr₀_lt⟩).val : ℤ) at hv1
        have heq : (π ⟨i.val + r₀, by omega⟩).val =
            (π ⟨m + 1, lt_trans hm1r hr₀_lt⟩).val := by omega
        have hinj := π.injective (Fin.ext heq)
        have hidx : i.val + r₀ = m + 1 := Fin.mk.inj hinj
        omega
      · have hm2j : m + 2 < j := by omega
        have hd2 :=
          permDisplacement_eq_neg_two_of_gt_jump hπ hr₀_pos hr₀_lt hdr hmin (by omega) hm2j
        have hv2 := add_permDisplacement π ⟨m + 2, lt_of_lt_of_le hm2j hjn⟩
        rw [hd2] at hv2
        change ((m + 2 : ℕ) : ℤ) + (-2) =
          ((π ⟨m + 2, lt_of_lt_of_le hm2j hjn⟩).val : ℤ) at hv2
        have heq : (π ⟨i.val + r₀, by omega⟩).val =
            (π ⟨m + 2, lt_of_lt_of_le hm2j hjn⟩).val := by omega
        have hinj := π.injective (Fin.ext heq)
        have hidx : i.val + r₀ = m + 2 := Fin.mk.inj hinj
        rcases hiAC with hi0 | hij <;> omega
  intro a b hab
  dsimp only at hab
  have haB_or_AC : (0 < a.val ∧ a.val < j - r₀) ∨ (a.val = 0 ∨ j - r₀ ≤ a.val) := by omega
  have hbB_or_AC : (0 < b.val ∧ b.val < j - r₀) ∨ (b.val = 0 ∨ j - r₀ ≤ b.val) := by omega
  rcases haB_or_AC with ⟨ha0, haj⟩ | haAC
  · have ha_eq : (a : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt a = (a.val : ℤ) - 1 := by
      rw [shrunkDisplacementVec_eq_neg_one π j r₀ hr₀_lt ha0 haj]
      ring
    rcases hbB_or_AC with ⟨hb0, hbj⟩ | hbAC
    · have hb_eq : (b : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt b = (b.val : ℤ) - 1 := by
        rw [shrunkDisplacementVec_eq_neg_one π j r₀ hr₀_lt hb0 hbj]
        ring
      rw [ha_eq, hb_eq] at hab
      exact Fin.ext (by omega)
    · have hb_ge := (hval_AC b hbAC).2
      rw [ha_eq] at hab
      omega
  · have ha_info := hval_AC a haAC
    rcases hbB_or_AC with ⟨hb0, hbj⟩ | hbAC
    · have hb_eq : (b : ℤ) + shrunkDisplacementVec π j r₀ hr₀_lt b = (b.val : ℤ) - 1 := by
        rw [shrunkDisplacementVec_eq_neg_one π j r₀ hr₀_lt hb0 hbj]
        ring
      have ha_ge := ha_info.2
      rw [hb_eq] at hab
      omega
    · have hb_info := hval_AC b hbAC
      have ha_eq := ha_info.1
      have hb_eq := hb_info.1
      rw [ha_eq, hb_eq] at hab
      have heqval : (π ⟨a.val + r₀, by omega⟩).val = (π ⟨b.val + r₀, by omega⟩).val := by omega
      have hinj := π.injective (Fin.ext heqval)
      have hidx : a.val + r₀ = b.val + r₀ := Fin.mk.inj hinj
      exact Fin.ext (by omega)

/-- The canonical shrunk permutation `π' ∈ \Pi_{n - r₀}^{\{-2, -1, j - 2\}}` constructed in
`\label{lem:displacement}`, where `r₀` corresponds to `r - 1` in 1-indexed notation
(`n - r + 1 = n - r₀`). -/
noncomputable def shrinkDispPerm {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2) :
    Equiv.Perm (Fin (n - r₀)) :=
  permOfDisplacementVec
    (shrunkDisplacementVec π j r₀ hr₀_lt)
    (shrunkDisplacementVec_bounds hπ hr₀_pos hr₀_lt hdr hmin)
    (shrunkDisplacementVec_injective hπ hr₀_pos hr₀_lt hdr hmin)

@[simp]
theorem permDisplacement_shrinkDispPerm {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2) :
    permDisplacement (shrinkDispPerm hπ hr₀_pos hr₀_lt hdr hmin) =
      shrunkDisplacementVec π j r₀ hr₀_lt :=
  permDisplacement_permOfDisplacementVec _ _ _

/-- Membership of `shrinkDispPerm` in `\Pi_{n - r₀}^{\{-2, -1, j - 2\}}`. -/
theorem shrinkDispPerm_mem_restrictedDispPerms {n j : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
    (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2)
    (hmin : ∀ i : ℕ, (hi : i < r₀) → 0 < i →
      permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2) :
    shrinkDispPerm hπ hr₀_pos hr₀_lt hdr hmin ∈
      restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) (n - r₀) := by
  rw [mem_restrictedDispPerms_iff]
  intro i
  rw [permDisplacement_shrinkDispPerm, shrunkDisplacementVec_def]
  split_ifs
  · simp
  · simp
  · exact (mem_restrictedDispPerms_iff.mp hπ) ⟨i.val + r₀, by omega⟩

/-- Complete displacement-shrinking theorem: for `n ≥ 1` and
`π ∈ \Pi_n^{\{-2, -1, j - 2\}}`, the initial displacement is `d(π)_0 = j - 2`; moreover, if `r₀ > 0`
is the least positive 0-based index (`r = r₀ + 1 > 1` in 1-based notation) with `d(π)_{r₀} = j - 2`,
then:
1. `r₀ < j` (`r ≤ j`) and `j ≤ n`;
2. `d(π)_i = -1` for `1 ≤ i < r₀` (`2 ≤ i + 1 ≤ r - 1`) and `d(π)_ℓ = -2` for `r₀ < ℓ < j`
   (`r + 1 ≤ ℓ + 1 ≤ j`);
3. the vector `shrunkDisplacementVec π j r₀ hr₀_lt` (obtained by `d'_0 = j - 2`, `d'_i = -1` for
   `1 ≤ i < j - r₀`, and `d'_i = d(π)_{i + r₀}` for `i ≥ j - r₀`, matching `d'_i = d_{i + r - 1}`
   in 1-based notation) is the displacement vector of some `π' ∈ \Pi_{n - r₀}^{\{-2, -1, j - 2\}}`.
-/
theorem displacement_lemma {n j : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n) :
    permDisplacement π ⟨0, hn⟩ = (j : ℤ) - 2 ∧
      ∀ {r₀ : ℕ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < n)
        (hdr : permDisplacement π ⟨r₀, hr₀_lt⟩ = (j : ℤ) - 2),
        (∀ i : ℕ, (hi : i < r₀) → 0 < i →
          permDisplacement π ⟨i, lt_trans hi hr₀_lt⟩ ≠ (j : ℤ) - 2) →
        r₀ < j ∧ j ≤ n ∧
          (∀ i : ℕ, 1 ≤ i → (hir : i < r₀) →
            permDisplacement π ⟨i, lt_trans hir hr₀_lt⟩ = -1) ∧
          (∀ ℓ : ℕ, r₀ < ℓ → (hℓj : ℓ < j) →
            permDisplacement π
              ⟨ℓ, lt_of_lt_of_le hℓj (le_of_pos_permDisplacement_eq π hr₀_pos hr₀_lt hdr)⟩ = -2) ∧
          ∃ π' ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) (n - r₀),
            permDisplacement π' = shrunkDisplacementVec π j r₀ hr₀_lt := by
  refine ⟨permDisplacement_zero_eq_of_mem_threeDispSet hn hπ, ?_⟩
  intro r₀ hr₀_pos hr₀_lt hdr hmin
  refine ⟨lt_of_minimal_pos_permDisplacement_eq hπ hr₀_pos hr₀_lt hdr hmin,
    le_of_pos_permDisplacement_eq π hr₀_pos hr₀_lt hdr,
    fun i hi1 hir ↦ permDisplacement_eq_neg_one_of_lt_jump hπ hr₀_pos hr₀_lt hdr hmin hi1 hir,
    fun ℓ hℓr hℓj ↦ permDisplacement_eq_neg_two_of_gt_jump hπ hr₀_pos hr₀_lt hdr hmin hℓr hℓj,
    shrinkDispPerm hπ hr₀_pos hr₀_lt hdr hmin,
    shrinkDispPerm_mem_restrictedDispPerms hπ hr₀_pos hr₀_lt hdr hmin,
    permDisplacement_shrinkDispPerm hπ hr₀_pos hr₀_lt hdr hmin⟩

/-- Uniqueness of the single-jump permutation in `\Pi_n^{\{-2, -1, j - 2\}}`: if
`π ∈ \Pi_n^{\{-2, -1, j - 2\}}` (`n ≥ 1`) has no positive index `k` with `d(π)_k = j - 2`, then
`n = j - 1` and `d(π)_i = -1` for every `1 ≤ i < n`. -/
theorem eq_pred_and_neg_one_of_no_pos_jump {n j : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ restrictedDispPerms ({-2, -1, (j : ℤ) - 2} : Set ℤ) n)
    (hno : ∀ k : Fin n, 0 < k.val → permDisplacement π k ≠ (j : ℤ) - 2) :
    n = j - 1 ∧ ∀ (i : Fin n), 0 < i.val → permDisplacement π i = -1 := by
  have h2 : 2 ≤ j := two_le_of_mem_threeDispSet hn hπ
  have hjle : j - 1 ≤ n := pred_le_of_mem_threeDispSet hn hπ
  have hd0 : permDisplacement π ⟨0, hn⟩ = (j : ℤ) - 2 :=
    permDisplacement_zero_eq_of_mem_threeDispSet hn hπ
  -- Every `k > 0` has `d_k ≤ -1`, so `0 = ∑ d_k ≤ (j - 2) - (n - 1)`, forcing `n = j - 1`.
  have hle_neg1 : ∀ k : Fin n, 0 < k.val → permDisplacement π k ≤ -1 := by
    intro k hk
    have hmem := (mem_restrictedDispPerms_iff.mp hπ) k
    have hne := hno k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h_2 | h_1 | hj'
    · omega
    · omega
    · exact absurd hj' hne
  have hsum : ∑ k : Fin n, permDisplacement π k = 0 := sum_permDisplacement π
  have hsplit : permDisplacement π ⟨0, hn⟩ +
      ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), permDisplacement π k = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    exact hsum
  have hcard_erase : (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card = n - 1 := by
    simp
  have hsum_le : ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), permDisplacement π k ≤
      -((n - 1 : ℕ) : ℤ) := by
    calc ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), permDisplacement π k
        ≤ ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (-1 : ℤ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk0 : k ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hk
          have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
          exact hle_neg1 k hkpos
      _ = -((n - 1 : ℕ) : ℤ) := by
          simp [hcard_erase]
  have hnj : n = j - 1 := by
    rw [hd0] at hsplit
    omega
  refine ⟨hnj, ?_⟩
  intro i hipos
  have hi_erase : i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ i⟩
    intro h
    have hval : i.val = 0 := congr_arg Fin.val h
    omega
  have hconst : ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (-1 : ℤ) = -((n - 1 : ℕ) : ℤ) := by
    simp [hcard_erase]
  have hsum_zero : ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (-1 - permDisplacement π k) = 0 := by
    rw [Finset.sum_sub_distrib, hconst]
    have hd0' : (j : ℤ) - 2 +
        ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), permDisplacement π k = 0 := by
      rwa [hd0] at hsplit
    omega
  have hnn : ∀ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), 0 ≤ -1 - permDisplacement π k := by
    intro k hk
    have hk0 : k ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hk
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    have hle := hle_neg1 k hkpos
    omega
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero i hi_erase
  omega

/-! ### Concrete shrinking example -/

/-- The permutation `π = 4 1 2 7 3 5 (10) 6 8 9` in `S_{10}` (`j = 5`, `J = {-2, -1, 3}`),
represented 0-indexed on `Fin 10` as `[3, 0, 1, 6, 2, 4, 9, 5, 7, 8]`. -/
def example62Perm10 : Equiv.Perm (Fin 10) where
  toFun := ![3, 0, 1, 6, 2, 4, 9, 5, 7, 8]
  invFun := ![1, 2, 4, 0, 5, 7, 3, 8, 9, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The shrunk permutation `π' = 4 1 2 7 3 5 6` in `S_7` (`j = 5`, `J = {-2, -1, 3}`),
represented 0-indexed on `Fin 7` as `[3, 0, 1, 6, 2, 4, 5]`. -/
def example62Perm7 : Equiv.Perm (Fin 7) where
  toFun := ![3, 0, 1, 6, 2, 4, 5]
  invFun := ![1, 2, 4, 0, 5, 6, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Concrete verification of the `n = 10, j = 5` shrinking example (`lines 1397–1400`): for `j = 5`
and `J = {-2, -1, 3}`, `example62Perm10 ∈ \Pi_{10}^J` has displacement list
`[3, -1, -1, 3, -2, -1, 3, -2, -1, -1]`, first positive jump `r₀ = 3` (`r = 4`), and shrunk
displacement list `[3, -1, -1, 3, -2, -1, -1] = displacementList example62Perm7` with
`example62Perm7 ∈ \Pi_7^J`. -/
theorem example_6_2_verification :
    example62Perm10 ∈ restrictedDispPerms ({-2, -1, (5 : ℤ) - 2} : Set ℤ) 10 ∧
      displacementList example62Perm10 = [3, -1, -1, 3, -2, -1, 3, -2, -1, -1] ∧
      example62Perm7 ∈ restrictedDispPerms ({-2, -1, (5 : ℤ) - 2} : Set ℤ) 7 ∧
      List.ofFn (shrunkDisplacementVec example62Perm10 5 3 (by decide)) =
        displacementList example62Perm7 ∧
      displacementList example62Perm7 = [3, -1, -1, 3, -2, -1, -1] := by
  refine ⟨?_, by decide, ?_, by decide, by decide⟩
  · rw [mem_restrictedDispPerms_iff]
    intro i
    fin_cases i <;> decide
  · rw [mem_restrictedDispPerms_iff]
    intro i
    fin_cases i <;> decide

end Papers.arxiv_2512_05890
end

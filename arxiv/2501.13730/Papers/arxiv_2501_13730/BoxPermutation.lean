module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Box Permutation Decomposition (`arxiv-2501.13730`, Section 4)

Formalization of the box permutation decomposition theorem and the well-dispersed matrix lemma
from Itai Benjamini, Or Kalifa, and Elad Tzalik, *Hypercube minor-universality*
(`main.tex`, Section 4 and Section 1).

A permutation $\sigma$ of a product space $\prod_{j \in \iota} V_j$ is an $i$-permutation
(`Equiv.Perm.IsCoordPerm i σ`) if it alters only the $i$-th coordinate, and is one-dimensional
(`Equiv.Perm.IsOneDimPerm σ`) if it is an $i$-permutation for some $i \in \iota$. A matrix $A$ is
well-dispersed (`Matrix.IsWellDispersed A`) if every column of $A$ has pairwise distinct entries.

We establish:
1. The Well-dispersed Lemma: if a matrix $A \in M_{\alpha \times \beta}(L)$ with
   $|\alpha| = |L|$ contains every label $\ell \in L$ in exactly $|\beta|$ entries, then one can
   permute the entries within each row to obtain a well-dispersed matrix, via the alternating-chain
   reachability and non-containment lemmas.
2. The upper bound of box permutation decomposition: every permutation of $\alpha \times \beta$
   factors into three coordinate permutations ($\sigma_2 \circ \sigma_1 \circ \sigma'_2$), and by
   induction every permutation of $\prod_{i=1}^d V_i$ admits a palindromic decomposition
   $\sigma_d \circ \dots \circ \sigma_2 \circ \sigma_1 \circ \sigma'_2 \circ \dots \circ \sigma'_d$
   of length $2d - 1$ into one-dimensional permutations.
3. The lower bound of box permutation decomposition: whenever each factor $V_i$ is nontrivial, the
   transposition swapping two points that disagree in every coordinate requires at least $2d - 1$
   one-dimensional permutations in any decomposition.

## Main declarations

- `Equiv.Perm.IsCoordPerm`, `Equiv.Perm.IsOneDimPerm`: $i$-permutations and one-dimensional
  permutations of dependent product types, with `_def`, `_iff`, identity, inverse, and product API.
- `Matrix.IsWellDispersed`, `Matrix.isWellDispersed_def`, `Matrix.isWellDispersed_iff`,
  `Matrix.isWellDispersed_iff_surjective`: well-dispersed matrices.
- `Matrix.dispersalRows`, `Matrix.dispersalLabels`,
  `Matrix.exists_perm_dispersalRows_image_eq`, `Matrix.not_dispersalLabels_subset_colRange`:
  alternating-chain row and label sets, reachability of row labels into the first column, and
  non-containment beyond the initial column range.
- `Matrix.exists_rowPerm_isWellDispersed`, `Matrix.exists_rowPerm_isWellDispersed_fin`:
  the Well-dispersed Lemma in general `Fintype` form and for `Fin m × Fin n` matrices.
- `Equiv.Perm.exists_prod_three_coordPerm`: three-factor coordinate decomposition on `α × β`.
- `Equiv.Perm.exists_palindrome_coordPerm_prod`: palindromic $(2d - 1)$-factor coordinate
  permutation decomposition on finite boxes.
- `Equiv.Perm.exists_list_isOneDimPerm_prod`, `Equiv.Perm.exists_ofFn_isOneDimPerm_prod`:
  upper bound of $2d - 1$ one-dimensional permutations for all $d \ge 1$.
- `Equiv.Perm.exists_not_prod_lt_two_mul_sub_one`: lower bound of $2d - 1$ one-dimensional
  permutations when $d \ge 1$ and all factors are nontrivial.
- `Equiv.Perm.box_permutation_decomposition`: combined box permutation decomposition theorem on
  $\prod_{i : \mathrm{Fin}\,d} \mathrm{Fin}(n_i)$ for $d \ge 1$.

## Source correspondence

Corresponds to `main.tex`:

- `\label{thm: box permutation decomposition}` (Section 1, lines 189–197):
  `Equiv.Perm.IsOneDimPerm`, `Equiv.Perm.box_permutation_decomposition`.
- `\label{sec: Box permutation decomposition}` (Section 4):
  - Definition of $i$-permutation (lines 481–483): `Equiv.Perm.IsCoordPerm`.
  - Definition of well-dispersed matrix (lines 486–488): `Matrix.IsWellDispersed`.
  - Well-dispersed Lemma (lines 489–548): `Matrix.exists_rowPerm_isWellDispersed`,
    `Matrix.exists_rowPerm_isWellDispersed_fin`.
  - Reachability lemma for alternating chains (lines 549–635):
    `Matrix.exists_perm_dispersalRows_image_eq`.
  - Non-containment lemma $L_m \not\subseteq L'$ (lines 637–644):
    `Matrix.not_dispersalLabels_subset_colRange`.
  - Upper bound proposition (lines 647–747): `Equiv.Perm.exists_prod_three_coordPerm`,
    `Equiv.Perm.exists_palindrome_coordPerm_prod`, `Equiv.Perm.exists_list_isOneDimPerm_prod`,
    `Equiv.Perm.exists_ofFn_isOneDimPerm_prod`.
  - Lower bound proposition (lines 749–761): `Equiv.Perm.exists_not_prod_lt_two_mul_sub_one`.
-/

@[expose] public section

namespace Papers.arxiv_2501_13730

namespace Equiv.Perm

section OneDimPerm

variable {ι : Type*} {V : ι → Type*}

/-- A permutation `σ` of `∀ j, V j` is an `i`-permutation if it affects only the `i`-th
coordinate, i.e., `σ x j = x j` for every `x` and every `j ≠ i`. -/
def IsCoordPerm (i : ι) (σ : Equiv.Perm (∀ j, V j)) : Prop :=
  ∀ x j, j ≠ i → σ x j = x j

theorem isCoordPerm_def (i : ι) (σ : Equiv.Perm (∀ j, V j)) :
    IsCoordPerm i σ = ∀ x j, j ≠ i → σ x j = x j :=
  rfl

theorem isCoordPerm_iff (i : ι) (σ : Equiv.Perm (∀ j, V j)) :
    IsCoordPerm i σ ↔ ∀ x j, j ≠ i → σ x j = x j :=
  Iff.rfl

theorem IsCoordPerm.apply_eq_of_ne {i : ι} {σ : Equiv.Perm (∀ j, V j)}
    (h : IsCoordPerm i σ) (x : ∀ j, V j) {j : ι} (hj : j ≠ i) : σ x j = x j :=
  h x j hj

@[simp]
theorem isCoordPerm_one (i : ι) : IsCoordPerm i (1 : Equiv.Perm (∀ j, V j)) :=
  fun _ _ _ ↦ rfl

theorem IsCoordPerm.symm {i : ι} {σ : Equiv.Perm (∀ j, V j)} (h : IsCoordPerm i σ) :
    IsCoordPerm i σ.symm := by
  intro x j hj
  have h1 := h (σ.symm x) j hj
  simpa using h1.symm

theorem IsCoordPerm.inv {i : ι} {σ : Equiv.Perm (∀ j, V j)} (h : IsCoordPerm i σ) :
    IsCoordPerm i σ⁻¹ :=
  h.symm

@[simp]
theorem isCoordPerm_symm_iff {i : ι} {σ : Equiv.Perm (∀ j, V j)} :
    IsCoordPerm i σ.symm ↔ IsCoordPerm i σ :=
  ⟨fun h ↦ by simpa using h.symm, IsCoordPerm.symm⟩

@[simp]
theorem isCoordPerm_inv_iff {i : ι} {σ : Equiv.Perm (∀ j, V j)} :
    IsCoordPerm i σ⁻¹ ↔ IsCoordPerm i σ :=
  isCoordPerm_symm_iff

theorem IsCoordPerm.mul {i : ι} {σ τ : Equiv.Perm (∀ j, V j)}
    (hσ : IsCoordPerm i σ) (hτ : IsCoordPerm i τ) : IsCoordPerm i (σ * τ) := by
  intro x j hj
  rw [Equiv.Perm.mul_apply, hσ _ j hj, hτ x j hj]

/-- A permutation `σ` of `∀ j, V j` is one-dimensional if it is an `i`-permutation for some
coordinate `i`. -/
def IsOneDimPerm (σ : Equiv.Perm (∀ j, V j)) : Prop :=
  ∃ i, IsCoordPerm i σ

theorem isOneDimPerm_def (σ : Equiv.Perm (∀ j, V j)) :
    IsOneDimPerm σ = ∃ i, IsCoordPerm i σ :=
  rfl

theorem isOneDimPerm_iff (σ : Equiv.Perm (∀ j, V j)) :
    IsOneDimPerm σ ↔ ∃ i, IsCoordPerm i σ :=
  Iff.rfl

theorem IsCoordPerm.isOneDimPerm {i : ι} {σ : Equiv.Perm (∀ j, V j)}
    (h : IsCoordPerm i σ) : IsOneDimPerm σ :=
  ⟨i, h⟩

@[simp]
theorem isOneDimPerm_one [Nonempty ι] : IsOneDimPerm (1 : Equiv.Perm (∀ j, V j)) :=
  let ⟨i⟩ := ‹Nonempty ι›
  ⟨i, isCoordPerm_one i⟩

theorem IsOneDimPerm.symm {σ : Equiv.Perm (∀ j, V j)} (h : IsOneDimPerm σ) :
    IsOneDimPerm σ.symm :=
  let ⟨i, hi⟩ := h
  ⟨i, hi.symm⟩

theorem IsOneDimPerm.inv {σ : Equiv.Perm (∀ j, V j)} (h : IsOneDimPerm σ) :
    IsOneDimPerm σ⁻¹ :=
  h.symm

@[simp]
theorem isOneDimPerm_symm_iff {σ : Equiv.Perm (∀ j, V j)} :
    IsOneDimPerm σ.symm ↔ IsOneDimPerm σ :=
  ⟨fun h ↦ by simpa using h.symm, IsOneDimPerm.symm⟩

@[simp]
theorem isOneDimPerm_inv_iff {σ : Equiv.Perm (∀ j, V j)} :
    IsOneDimPerm σ⁻¹ ↔ IsOneDimPerm σ :=
  isOneDimPerm_symm_iff

end OneDimPerm

end Equiv.Perm

namespace Matrix

section WellDispersed

/-- A matrix `A` is well-dispersed if every column has pairwise distinct entries. -/
def IsWellDispersed {α β L : Type*} (A : Matrix α β L) : Prop :=
  ∀ j : β, Function.Injective (fun i : α ↦ A i j)

theorem isWellDispersed_def {α β L : Type*} (A : Matrix α β L) :
    IsWellDispersed A = ∀ j : β, Function.Injective (fun i : α ↦ A i j) :=
  rfl

@[simp, grind =]
theorem isWellDispersed_iff {α β L : Type*} (A : Matrix α β L) :
    IsWellDispersed A ↔ ∀ j : β, Function.Injective (fun i : α ↦ A i j) :=
  Iff.rfl

/-- When the number of rows equals the number of labels, a matrix is well-dispersed if and only if
every column is surjective onto the label set. -/
theorem isWellDispersed_iff_surjective {α β L : Type*} [Fintype α] [Fintype L]
    (hcard : Fintype.card α = Fintype.card L) (A : Matrix α β L) :
    IsWellDispersed A ↔ ∀ j : β, Function.Surjective (fun i : α ↦ A i j) := by
  refine forall_congr' fun j ↦ ?_
  have e : α ≃ L := Fintype.equivOfCardEq hcard
  exact Finite.injective_iff_surjective_of_equiv e

/-- Recursively defined row sets `I_k` in the alternating-chain expansion of a matrix `A` starting
from a pair of rows `{i₀, i₁}` sharing the same label in column `j₀`. -/
def dispersalRows {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α) : ℕ → Set α
  | 0 => {i₀, i₁}
  | k + 1 => {i : α | ∃ a ∈ dispersalRows A j₀ i₀ i₁ k, ∃ b : β, A a b = A i j₀}

/-- Label set `L_k` consisting of all entries appearing in the rows `dispersalRows A j₀ i₀ i₁ k`. -/
def dispersalLabels {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α) (k : ℕ) : Set L :=
  {ℓ : L | ∃ a ∈ dispersalRows A j₀ i₀ i₁ k, ∃ b : β, A a b = ℓ}

@[simp]
theorem dispersalRows_zero {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α) :
    dispersalRows A j₀ i₀ i₁ 0 = {i₀, i₁} :=
  rfl

theorem mem_dispersalRows_succ {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α)
    (k : ℕ) {i : α} :
    i ∈ dispersalRows A j₀ i₀ i₁ (k + 1) ↔ A i j₀ ∈ dispersalLabels A j₀ i₀ i₁ k :=
  Iff.rfl

theorem dispersalLabels_def {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α) (k : ℕ) :
    dispersalLabels A j₀ i₀ i₁ k =
      {ℓ : L | ∃ a ∈ dispersalRows A j₀ i₀ i₁ k, ∃ b : β, A a b = ℓ} :=
  rfl

@[simp]
theorem mem_dispersalLabels_iff {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α)
    (k : ℕ) {ℓ : L} :
    ℓ ∈ dispersalLabels A j₀ i₀ i₁ k ↔
      ∃ a ∈ dispersalRows A j₀ i₀ i₁ k, ∃ b : β, A a b = ℓ :=
  Iff.rfl

theorem dispersalRows_subset_succ {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α)
    (k : ℕ) :
    dispersalRows A j₀ i₀ i₁ k ⊆ dispersalRows A j₀ i₀ i₁ (k + 1) :=
  fun i hi ↦ ⟨i, hi, j₀, rfl⟩

theorem dispersalRows_mono {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α) :
    Monotone (dispersalRows A j₀ i₀ i₁) :=
  monotone_nat_of_le_succ (dispersalRows_subset_succ A j₀ i₀ i₁)

theorem dispersalLabels_mono {α β L : Type*} (A : Matrix α β L) (j₀ : β) (i₀ i₁ : α) :
    Monotone (dispersalLabels A j₀ i₀ i₁) := by
  intro k₁ k₂ hk ℓ ⟨a, ha, b, hab⟩
  exact ⟨a, dispersalRows_mono A j₀ i₀ i₁ hk ha, b, hab⟩

/-- Every label appearing in a row of `dispersalRows A j₀ i₀ i₁ k` can be moved into column `j₀`
by permuting entries within the rows of `dispersalRows A j₀ i₀ i₁ k` without losing any existing
label from column `j₀`. -/
theorem exists_perm_dispersalRows_image_eq {α β L : Type*} (A : Matrix α β L)
    (j₀ : β) {i₀ i₁ : α} (hi : i₀ ≠ i₁) (hcol : A i₀ j₀ = A i₁ j₀) :
    ∀ (k : ℕ) {a : α}, a ∈ dispersalRows A j₀ i₀ i₁ k → ∀ b : β,
      ∃ τ : α → Equiv.Perm β,
        (∀ i, i ∉ dispersalRows A j₀ i₀ i₁ k → τ i = 1) ∧
        (fun i ↦ A i (τ i j₀)) '' dispersalRows A j₀ i₀ i₁ k =
          (fun i ↦ A i j₀) '' dispersalRows A j₀ i₀ i₁ k ∪ {A a b} := by
  classical
  intro k
  induction k with
  | zero =>
    intro a ha b
    refine ⟨fun i ↦ if i = a then Equiv.swap j₀ b else 1, ?_, ?_⟩
    · intro i hi'
      have hia : i ≠ a := fun h ↦ hi' (h ▸ ha)
      simp [hia]
    · simp only [dispersalRows_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with ha0 | ha1
      · ext ℓ
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
        constructor
        · rintro ⟨i, hi_mem, rfl⟩
          rcases hi_mem with hi0 | hi1
          · exact Or.inr (by simp [ha0, hi0])
          · exact Or.inl ⟨i₁, Or.inr rfl, by simp [ha0, hi1, hi.symm]⟩
        · rintro (⟨i, hi_mem, rfl⟩ | rfl)
          · rcases hi_mem with hi0 | hi1
            · exact ⟨i₁, Or.inr rfl, by simp [ha0, hi0, hi.symm, hcol]⟩
            · exact ⟨i₁, Or.inr rfl, by simp [ha0, hi1, hi.symm]⟩
          · exact ⟨i₀, Or.inl rfl, by simp [ha0]⟩
      · ext ℓ
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
        constructor
        · rintro ⟨i, hi_mem, rfl⟩
          rcases hi_mem with hi0 | hi1
          · exact Or.inl ⟨i₀, Or.inl rfl, by simp [ha1, hi0, hi]⟩
          · exact Or.inr (by simp [ha1, hi1])
        · rintro (⟨i, hi_mem, rfl⟩ | rfl)
          · rcases hi_mem with hi0 | hi1
            · exact ⟨i₀, Or.inl rfl, by simp [ha1, hi0, hi]⟩
            · exact ⟨i₀, Or.inl rfl, by simp [ha1, hi1, hi, hcol]⟩
          · exact ⟨i₁, Or.inr rfl, by simp [ha1]⟩
  | succ k ih =>
    intro a ha b
    by_cases hak : a ∈ dispersalRows A j₀ i₀ i₁ k
    · rcases ih hak b with ⟨τ, hsupp, himg⟩
      refine ⟨τ, fun i hi' ↦ hsupp i (fun h ↦ hi' (dispersalRows_subset_succ A j₀ i₀ i₁ k h)), ?_⟩
      ext ℓ
      simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi', rfl⟩
        by_cases hik : i ∈ dispersalRows A j₀ i₀ i₁ k
        · have hmem : A i (τ i j₀) ∈
              (fun x ↦ A x j₀) '' dispersalRows A j₀ i₀ i₁ k ∪ {A a b} := by
            rw [← himg]
            exact ⟨i, hik, rfl⟩
          rcases hmem with ⟨x, hxk, hx⟩ | hEq
          · exact Or.inl ⟨x, dispersalRows_subset_succ A j₀ i₀ i₁ k hxk, hx⟩
          · exact Or.inr hEq
        · rw [hsupp i hik, Equiv.Perm.one_apply]
          exact Or.inl ⟨i, hi', rfl⟩
      · rintro (⟨i, hi', rfl⟩ | rfl)
        · by_cases hik : i ∈ dispersalRows A j₀ i₀ i₁ k
          · have hmem : A i j₀ ∈
                (fun x ↦ A x (τ x j₀)) '' dispersalRows A j₀ i₀ i₁ k := by
              rw [himg]
              exact Or.inl ⟨i, hik, rfl⟩
            rcases hmem with ⟨x, hxk, hx⟩
            exact ⟨x, dispersalRows_subset_succ A j₀ i₀ i₁ k hxk, hx⟩
          · exact ⟨i, hi', by rw [hsupp i hik, Equiv.Perm.one_apply]⟩
        · have hmem : A a b ∈ (fun x ↦ A x (τ x j₀)) '' dispersalRows A j₀ i₀ i₁ k := by
            rw [himg]
            exact Or.inr rfl
          rcases hmem with ⟨x, hxk, hx⟩
          exact ⟨x, dispersalRows_subset_succ A j₀ i₀ i₁ k hxk, hx⟩
    · rcases ha with ⟨a', ha', b', hab'⟩
      rcases ih ha' b' with ⟨τ₀, hsupp₀, himg₀⟩
      let τ : α → Equiv.Perm β := fun i ↦ if i = a then Equiv.swap j₀ b else τ₀ i
      refine ⟨τ, ?_, ?_⟩
      · intro i hi'
        have hia : i ≠ a := fun h ↦ hi' (h ▸ ⟨a', ha', b', hab'⟩)
        have hik : i ∉ dispersalRows A j₀ i₀ i₁ k :=
          fun h ↦ hi' (dispersalRows_subset_succ A j₀ i₀ i₁ k h)
        simp [τ, hia, hsupp₀ i hik]
      · ext ℓ
        simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, hi', rfl⟩
          by_cases hia : i = a
          · subst hia
            exact Or.inr (by simp [τ])
          · by_cases hik : i ∈ dispersalRows A j₀ i₀ i₁ k
            · have hmem : A i (τ₀ i j₀) ∈
                  (fun x ↦ A x j₀) '' dispersalRows A j₀ i₀ i₁ k ∪ {A a' b'} := by
                rw [← himg₀]
                exact ⟨i, hik, rfl⟩
              have hτi : τ i = τ₀ i := ite_eq_right_iff.mpr fun h ↦ absurd h hia
              rw [hτi]
              rcases hmem with ⟨x, hxk, hx⟩ | hEq
              · exact Or.inl ⟨x, dispersalRows_subset_succ A j₀ i₀ i₁ k hxk, hx⟩
              · exact Or.inl ⟨a, ⟨a', ha', b', hab'⟩, by rw [← hab', hEq]⟩
            · have hτi : τ i = 1 := by simp [τ, hia, hsupp₀ i hik]
              rw [hτi, Equiv.Perm.one_apply]
              exact Or.inl ⟨i, hi', rfl⟩
        · rintro (⟨i, hi', rfl⟩ | rfl)
          · by_cases hia : i = a
            · have hmem : A a' b' ∈
                  (fun x ↦ A x (τ₀ x j₀)) '' dispersalRows A j₀ i₀ i₁ k := by
                rw [himg₀]
                exact Or.inr rfl
              rcases hmem with ⟨x, hxk, hx⟩
              have hxa : x ≠ a := fun h ↦ hak (h ▸ hxk)
              refine ⟨x, dispersalRows_subset_succ A j₀ i₀ i₁ k hxk, ?_⟩
              rw [hia]
              simpa [τ, hxa, hab'] using hx
            · by_cases hik : i ∈ dispersalRows A j₀ i₀ i₁ k
              · have hmem : A i j₀ ∈
                    (fun x ↦ A x (τ₀ x j₀)) '' dispersalRows A j₀ i₀ i₁ k := by
                  rw [himg₀]
                  exact Or.inl ⟨i, hik, rfl⟩
                rcases hmem with ⟨x, hxk, hx⟩
                have hxa : x ≠ a := fun h ↦ hak (h ▸ hxk)
                refine ⟨x, dispersalRows_subset_succ A j₀ i₀ i₁ k hxk, ?_⟩
                simp [τ, hxa, hx]
              · refine ⟨i, hi', ?_⟩
                simp [τ, hia, hsupp₀ i hik]
          · exact ⟨a, ⟨a', ha', b', hab'⟩, by simp [τ]⟩

private lemma card_lt_dispersalRows_succ_of_labels_subset {α β L : Type*}
    [Finite α] [Fintype β] (A : Matrix α β L) (j₀ : β) {i₀ i₁ : α}
    (hi : i₀ ≠ i₁) (hcol : A i₀ j₀ = A i₁ j₀)
    (hcount : ∀ ℓ : L, ({p : α × β | A p.1 p.2 = ℓ}).ncard ≤ Fintype.card β) :
    ∀ k : ℕ, dispersalLabels A j₀ i₀ i₁ k ⊆ Set.range (fun i ↦ A i j₀) →
      k + 1 < (dispersalRows A j₀ i₀ i₁ (k + 1)).ncard := by
  classical
  have := Fintype.ofFinite α
  intro k
  induction k with
  | zero =>
    intro _
    have hsub : ({i₀, i₁} : Set α) ⊆ dispersalRows A j₀ i₀ i₁ 1 :=
      dispersalRows_subset_succ A j₀ i₀ i₁ 0
    have hpair : ({i₀, i₁} : Set α).ncard = 2 := Set.ncard_pair hi
    have hle : 2 ≤ (dispersalRows A j₀ i₀ i₁ 1).ncard := by
      rw [← hpair]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact Nat.lt_of_lt_of_le (by decide : 0 + 1 < 2) hle
  | succ k ih =>
    intro hsub
    have hsub_prev : dispersalLabels A j₀ i₀ i₁ k ⊆ Set.range (fun i ↦ A i j₀) :=
      (dispersalLabels_mono A j₀ i₀ i₁ (Nat.le_succ k)).trans hsub
    have hprev : k + 1 < (dispersalRows A j₀ i₀ i₁ (k + 1)).ncard := ih hsub_prev
    let Ik : Finset α := (dispersalRows A j₀ i₀ i₁ (k + 1)).toFinset
    let Lk : Finset L := (Ik ×ˢ (Finset.univ : Finset β)).image (fun p : α × β ↦ A p.1 p.2)
    let Ik1 : Finset α := (dispersalRows A j₀ i₀ i₁ (k + 1 + 1)).toFinset
    have hIk_card : Ik.card = (dispersalRows A j₀ i₀ i₁ (k + 1)).ncard :=
      (Set.ncard_eq_toFinset_card' (dispersalRows A j₀ i₀ i₁ (k + 1))).symm
    have hIk1_card : Ik1.card = (dispersalRows A j₀ i₀ i₁ (k + 1 + 1)).ncard :=
      (Set.ncard_eq_toFinset_card' (dispersalRows A j₀ i₀ i₁ (k + 1 + 1))).symm
    have hIk_le_Lk : Ik.card ≤ Lk.card := by
      have hprod_sub :
          Ik ×ˢ (Finset.univ : Finset β) ⊆
            Lk.biUnion (fun ℓ ↦ Finset.univ.filter (fun p : α × β ↦ A p.1 p.2 = ℓ)) := by
        intro p hp
        refine Finset.mem_biUnion.mpr ⟨A p.1 p.2, ?_, by simp⟩
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hmul_le : Ik.card * Fintype.card β ≤ Lk.card * Fintype.card β := by
        calc
          Ik.card * Fintype.card β
              = (Ik ×ˢ (Finset.univ : Finset β)).card := by
                rw [Finset.card_product, Finset.card_univ]
          _ ≤ (Lk.biUnion (fun ℓ ↦ Finset.univ.filter (fun p : α × β ↦ A p.1 p.2 = ℓ))).card :=
              Finset.card_le_card hprod_sub
          _ ≤ ∑ ℓ ∈ Lk, (Finset.univ.filter (fun p : α × β ↦ A p.1 p.2 = ℓ)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _ℓ ∈ Lk, Fintype.card β := by
              refine Finset.sum_le_sum fun ℓ _ ↦ ?_
              have hEq :
                  (Finset.univ.filter (fun p : α × β ↦ A p.1 p.2 = ℓ)).card =
                    ({p : α × β | A p.1 p.2 = ℓ}).ncard := by
                rw [Set.ncard_eq_toFinset_card']
                congr 1
                ext p
                simp
              rw [hEq]
              exact hcount ℓ
          _ = Lk.card * Fintype.card β := by simp
      have hβpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨j₀⟩
      exact Nat.le_of_mul_le_mul_right hmul_le hβpos
    have hLk_sub : Lk ⊆ (Ik1.erase i₁).image (fun i ↦ A i j₀) := by
      intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨⟨a, b⟩, hab, rfl⟩
      have ha : a ∈ dispersalRows A j₀ i₀ i₁ (k + 1) := by
        simpa [Ik] using (Finset.mem_product.mp hab).1
      have hℓmem : A a b ∈ dispersalLabels A j₀ i₀ i₁ (k + 1) := ⟨a, ha, b, rfl⟩
      rcases hsub hℓmem with ⟨i, hi'⟩
      have hi_eq : A i j₀ = A a b := hi'
      have hi_mem : i ∈ Ik1 := by
        have : i ∈ dispersalRows A j₀ i₀ i₁ (k + 1 + 1) := by
          rw [mem_dispersalRows_succ, hi_eq]
          exact hℓmem
        simpa [Ik1] using this
      by_cases hii₁ : i = i₁
      · have hi₀_mem : i₀ ∈ Ik1 := by
          have : i₀ ∈ dispersalRows A j₀ i₀ i₁ (k + 1 + 1) :=
            dispersalRows_mono A j₀ i₀ i₁ (Nat.zero_le _) (by simp)
          simpa [Ik1] using this
        refine Finset.mem_image.mpr ⟨i₀, Finset.mem_erase.mpr ⟨hi, hi₀_mem⟩, ?_⟩
        rw [hcol, ← hii₁, hi_eq]
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hii₁, hi_mem⟩, hi_eq⟩
    have hi₁_mem : i₁ ∈ Ik1 := by
      have : i₁ ∈ dispersalRows A j₀ i₀ i₁ (k + 1 + 1) :=
        dispersalRows_mono A j₀ i₀ i₁ (Nat.zero_le _) (by simp)
      simpa [Ik1] using this
    have hLk_lt : Lk.card < Ik1.card := by
      calc
        Lk.card ≤ ((Ik1.erase i₁).image (fun i ↦ A i j₀)).card := Finset.card_le_card hLk_sub
        _ ≤ (Ik1.erase i₁).card := Finset.card_image_le
        _ < Ik1.card := Finset.card_erase_lt_of_mem hi₁_mem
    omega

/-- After `Fintype.card α` alternating-chain steps from a repeated label in column `j₀`, the
reachable label set `dispersalLabels A j₀ i₀ i₁ (Fintype.card α)` cannot be contained in the set of
labels already occurring in column `j₀`. -/
theorem not_dispersalLabels_subset_colRange {α β L : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β L) (j₀ : β) {i₀ i₁ : α} (hi : i₀ ≠ i₁) (hcol : A i₀ j₀ = A i₁ j₀)
    (hcount : ∀ ℓ : L, ({p : α × β | A p.1 p.2 = ℓ}).ncard ≤ Fintype.card β) :
    ¬ dispersalLabels A j₀ i₀ i₁ (Fintype.card α) ⊆ Set.range (fun i ↦ A i j₀) := by
  intro hsub
  have hlt :=
    card_lt_dispersalRows_succ_of_labels_subset A j₀ hi hcol hcount (Fintype.card α) hsub
  have hle : (dispersalRows A j₀ i₀ i₁ (Fintype.card α + 1)).ncard ≤ Fintype.card α := by
    calc
      (dispersalRows A j₀ i₀ i₁ (Fintype.card α + 1)).ncard
          ≤ (Set.univ : Set α).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Fintype.card α := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

private lemma ncard_rowPerm_entries {α β L : Type*}
    (A : Matrix α β L) (ρ : α → Equiv.Perm β) (ℓ : L) :
    ({p : α × β | A p.1 (ρ p.1 p.2) = ℓ}).ncard = ({p : α × β | A p.1 p.2 = ℓ}).ncard := by
  let e : α × β ≃ α × β :=
    { toFun := fun p ↦ (p.1, ρ p.1 p.2)
      invFun := fun p ↦ (p.1, (ρ p.1)⁻¹ p.2)
      left_inv := fun ⟨i, j⟩ ↦ by simp
      right_inv := fun ⟨i, j⟩ ↦ by simp }
  have hpre : {p : α × β | A p.1 (ρ p.1 p.2) = ℓ} = e ⁻¹' {p : α × β | A p.1 p.2 = ℓ} := rfl
  rw [hpre]
  exact Set.ncard_congr (fun p _ ↦ e p) (fun _ hp ↦ hp) (fun _ _ _ _ h ↦ e.injective h)
    (fun q hq ↦ ⟨e.symm q, by simpa using hq, by simp⟩)

private lemma exists_rowPerm_col_injective {α β L : Type*} [Finite α] [Fintype β] [Finite L]
    (A : Matrix α β L) (j₀ : β)
    (hcount : ∀ ℓ : L, ({p : α × β | A p.1 p.2 = ℓ}).ncard ≤ Fintype.card β) :
    ∃ ρ : α → Equiv.Perm β, Function.Injective (fun i : α ↦ A i (ρ i j₀)) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite L
  suffices h : ∀ r : ℕ, ∀ B : Matrix α β L,
      (∀ ℓ : L, ({p : α × β | B p.1 p.2 = ℓ}).ncard ≤ Fintype.card β) →
      Fintype.card L - (Set.range (fun i : α ↦ B i j₀)).ncard = r →
      ∃ ρ : α → Equiv.Perm β, Function.Injective (fun i : α ↦ B i (ρ i j₀)) by
    exact h _ A hcount rfl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro B hB hr
    by_cases hinj : Function.Injective (fun i : α ↦ B i j₀)
    · exact ⟨fun _ ↦ 1, by simpa using hinj⟩
    · simp only [Function.Injective] at hinj
      push Not at hinj
      rcases hinj with ⟨i₀, i₁, hcol, hi⟩
      have hnot := not_dispersalLabels_subset_colRange B j₀ hi hcol hB
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨ℓ, hℓmem, hℓnot⟩
      rcases hℓmem with ⟨a, ha, b, rfl⟩
      rcases exists_perm_dispersalRows_image_eq B j₀ hi hcol (Fintype.card α) ha b with
        ⟨τ, hsupp, himg⟩
      let B' : Matrix α β L := fun i j ↦ B i (τ i j)
      have hrange :
          Set.range (fun i : α ↦ B' i j₀) = Set.range (fun i : α ↦ B i j₀) ∪ {B a b} := by
        ext x
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hik : i ∈ dispersalRows B j₀ i₀ i₁ (Fintype.card α)
          · have hmem : B i (τ i j₀) ∈
                (fun y ↦ B y j₀) '' dispersalRows B j₀ i₀ i₁ (Fintype.card α) ∪ {B a b} := by
              rw [← himg]
              exact ⟨i, hik, rfl⟩
            rcases hmem with ⟨y, _, hy⟩ | hEq
            · exact Or.inl ⟨y, hy⟩
            · exact Or.inr hEq
          · exact Or.inl ⟨i, by simp [B', hsupp i hik]⟩
        · rintro (⟨i, rfl⟩ | rfl)
          · by_cases hik : i ∈ dispersalRows B j₀ i₀ i₁ (Fintype.card α)
            · have hmem : B i j₀ ∈
                  (fun y ↦ B y (τ y j₀)) '' dispersalRows B j₀ i₀ i₁ (Fintype.card α) := by
                rw [himg]
                exact Or.inl ⟨i, hik, rfl⟩
              rcases hmem with ⟨y, _, hy⟩
              exact ⟨y, hy⟩
            · exact ⟨i, by simp [B', hsupp i hik]⟩
          · have hmem : B a b ∈
                (fun y ↦ B y (τ y j₀)) '' dispersalRows B j₀ i₀ i₁ (Fintype.card α) := by
              rw [himg]
              exact Or.inr rfl
            rcases hmem with ⟨y, _, hy⟩
            exact ⟨y, hy⟩
      have hncard :
          (Set.range (fun i : α ↦ B' i j₀)).ncard =
            (Set.range (fun i : α ↦ B i j₀)).ncard + 1 := by
        rw [hrange, Set.union_singleton, Set.ncard_insert_of_notMem hℓnot (Set.toFinite _)]
      have hle_card : (Set.range (fun i : α ↦ B' i j₀)).ncard ≤ Fintype.card L := by
        calc
          (Set.range (fun i : α ↦ B' i j₀)).ncard
              ≤ (Set.univ : Set L).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = Fintype.card L := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      have hr' : Fintype.card L - (Set.range (fun i : α ↦ B' i j₀)).ncard < r := by omega
      have hB' : ∀ x : L, ({p : α × β | B' p.1 p.2 = x}).ncard ≤ Fintype.card β := by
        intro x
        rw [ncard_rowPerm_entries B τ x]
        exact hB x
      rcases ih _ hr' B' hB' rfl with ⟨ρ', hρ'⟩
      refine ⟨fun i ↦ τ i * ρ' i, ?_⟩
      simpa [B', Equiv.Perm.mul_apply] using hρ'

/-- The Well-dispersed Lemma: if `A : Matrix α β L` has `Fintype.card α = Fintype.card L` and
every label `ℓ : L` occurs in exactly `Fintype.card β` entries of `A`, then there exist row
permutations `σ : α → Equiv.Perm β` making `Matrix.of fun i j ↦ A i (σ i j)` well-dispersed. -/
theorem exists_rowPerm_isWellDispersed.{u₁, u₂, u₃} {α : Type u₁} {β : Type u₂} {L : Type u₃}
    [Fintype α] [Fintype β] [Fintype L]
    (hcard : Fintype.card α = Fintype.card L) (A : Matrix α β L)
    (hA : ∀ ℓ : L, ({p : α × β | A p.1 p.2 = ℓ}).ncard = Fintype.card β) :
    ∃ σ : α → Equiv.Perm β, Matrix.IsWellDispersed (Matrix.of fun i j ↦ A i (σ i j)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ {β : Type u₂} [Fintype β], Fintype.card β = n →
      ∀ B : Matrix α β L,
        (∀ ℓ : L, ({p : α × β | B p.1 p.2 = ℓ}).ncard = Fintype.card β) →
        ∃ σ : α → Equiv.Perm β, Matrix.IsWellDispersed (Matrix.of fun i j ↦ B i (σ i j)) by
    exact h (Fintype.card β) rfl A hA
  intro n
  induction n with
  | zero =>
    intro β _ hβ B _
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hβ
    exact ⟨fun _ ↦ 1, fun j ↦ isEmptyElim j⟩
  | succ k ih =>
    intro β _ hβ B hB
    have ⟨j₀⟩ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    rcases exists_rowPerm_col_injective B j₀ (fun ℓ ↦ le_of_eq (hB ℓ)) with ⟨ρ, hρ_inj⟩
    let B₁ : Matrix α β L := fun i j ↦ B i (ρ i j)
    have hB₁_count : ∀ ℓ : L, ({p : α × β | B₁ p.1 p.2 = ℓ}).ncard = Fintype.card β := by
      intro ℓ
      rw [ncard_rowPerm_entries B ρ ℓ]
      exact hB ℓ
    have hB₁_bij : Function.Bijective (fun i : α ↦ B₁ i j₀) := by
      have e : α ≃ L := Fintype.equivOfCardEq hcard
      exact ⟨hρ_inj, (Finite.injective_iff_surjective_of_equiv e).mp hρ_inj⟩
    let β' : Type u₂ := {j : β // j ≠ j₀}
    have hβ' : Fintype.card β' = k := by
      have hsub := Fintype.card_subtype_compl (fun j : β ↦ j = j₀)
      change Fintype.card β' = Fintype.card β - Fintype.card {j : β // j = j₀} at hsub
      have huniq : Fintype.card {j : β // j = j₀} = 1 := Fintype.card_unique
      omega
    let B' : Matrix α β' L := fun i j ↦ B₁ i j.1
    have hB'_count : ∀ ℓ : L, ({p : α × β' | B' p.1 p.2 = ℓ}).ncard = Fintype.card β' := by
      intro ℓ
      let S₀ : Set (α × β) := {p : α × β | B₁ p.1 p.2 = ℓ ∧ p.2 = j₀}
      let S₁ : Set (α × β) := {p : α × β | B₁ p.1 p.2 = ℓ ∧ p.2 ≠ j₀}
      have hunion : {p : α × β | B₁ p.1 p.2 = ℓ} = S₀ ∪ S₁ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_union, S₀, S₁]
        tauto
      have hdisj : Disjoint S₀ S₁ := by
        rw [Set.disjoint_left]
        intro p hp₀ hp₁
        exact hp₁.2 hp₀.2
      have hS₀_card : S₀.ncard = 1 := by
        rcases hB₁_bij.2 ℓ with ⟨i, hi⟩
        have hS₀_eq : S₀ = {(i, j₀)} := by
          ext ⟨x, y⟩
          simp only [S₀, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨hxy, rfl⟩
            exact ⟨hB₁_bij.1 (hxy.trans hi.symm), rfl⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨hi, rfl⟩
        rw [hS₀_eq, Set.ncard_singleton]
      have hS₁_card : S₁.ncard = ({p : α × β' | B' p.1 p.2 = ℓ}).ncard := by
        refine Set.ncard_congr
          (fun p hp ↦ (p.1, ⟨p.2, hp.2⟩))
          (fun p hp ↦ hp.1)
          (fun p₁ p₂ _ _ h ↦ ?_)
          (fun q hq ↦ ⟨(q.1, q.2.1), ⟨hq, q.2.2⟩, rfl⟩)
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (congrArg Subtype.val h.2)
      have hsum :
          ({p : α × β | B₁ p.1 p.2 = ℓ}).ncard = S₀.ncard + S₁.ncard := by
        rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      have htotal := hB₁_count ℓ
      omega
    rcases ih hβ' B' hB'_count with ⟨ρ', hρ'⟩
    let ρ'' : α → Equiv.Perm β := fun i ↦ Equiv.Perm.ofSubtype (ρ' i)
    refine ⟨fun i ↦ ρ i * ρ'' i, ?_⟩
    intro j
    by_cases hj : j = j₀
    · have hfun : (fun i : α ↦ B i ((ρ i * ρ'' i) j)) = (fun i : α ↦ B₁ i j₀) := by
        funext i
        rw [hj]
        have hnot : ¬ j₀ ≠ j₀ := not_not.mpr rfl
        simp only [B₁, ρ'', Equiv.Perm.mul_apply]
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem (ρ' i) hnot]
      simpa only [Matrix.of_apply, hfun] using hρ_inj
    · have hfun :
          (fun i : α ↦ B i ((ρ i * ρ'' i) j)) = (fun i : α ↦ B' i (ρ' i ⟨j, hj⟩)) := by
        funext i
        simp only [B₁, B', ρ'', Equiv.Perm.mul_apply]
        rw [Equiv.Perm.ofSubtype_apply_of_mem (ρ' i) hj]
      simpa only [Matrix.of_apply, hfun] using hρ' ⟨j, hj⟩

/-- Specialization of the Well-dispersed Lemma to `m × n` matrices indexed by `Fin m` and `Fin n`
over a finite label type of cardinality `m`. -/
theorem exists_rowPerm_isWellDispersed_fin {m n : ℕ} {L : Type*} [Fintype L]
    (hL : Fintype.card L = m) (A : Matrix (Fin m) (Fin n) L)
    (hA : ∀ ℓ : L, ({p : Fin m × Fin n | A p.1 p.2 = ℓ}).ncard = n) :
    ∃ σ : Fin m → Equiv.Perm (Fin n),
      Matrix.IsWellDispersed (Matrix.of fun i j ↦ A i (σ i j)) := by
  refine exists_rowPerm_isWellDispersed ?_ A ?_
  · rw [Fintype.card_fin, hL]
  · intro ℓ
    rw [Fintype.card_fin]
    exact hA ℓ

end WellDispersed

end Matrix

namespace Equiv.Perm

section UpperBound

/-- Every permutation of a finite binary product `α × β` decomposes as `σ₂ * σ₁ * σ₂'`, where
`σ₂` and `σ₂'` preserve the first coordinate and `σ₁` preserves the second coordinate. -/
theorem exists_prod_three_coordPerm {α β : Type*} [Finite α] [Finite β]
    (σ : Equiv.Perm (α × β)) :
    ∃ σ₂ σ₁ σ₂' : Equiv.Perm (α × β),
      (∀ x, (σ₂ x).1 = x.1) ∧ (∀ x, (σ₁ x).2 = x.2) ∧ (∀ x, (σ₂' x).1 = x.1) ∧
      σ₂ * σ₁ * σ₂' = σ := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let A : Matrix α β α := fun i j ↦ (σ (i, j)).1
  have hA : ∀ ℓ : α, ({p : α × β | A p.1 p.2 = ℓ}).ncard = Fintype.card β := by
    intro ℓ
    have hpre : {p : α × β | A p.1 p.2 = ℓ} = σ ⁻¹' {q : α × β | q.1 = ℓ} := rfl
    rw [hpre]
    have hcongr1 :
        (σ ⁻¹' {q : α × β | q.1 = ℓ}).ncard = ({q : α × β | q.1 = ℓ}).ncard :=
      Set.ncard_congr (fun p _ ↦ σ p) (fun _ hp ↦ hp) (fun _ _ _ _ h ↦ σ.injective h)
        (fun q hq ↦ ⟨σ.symm q, by simpa using hq, by simp⟩)
    have hcongr2 : ({q : α × β | q.1 = ℓ}).ncard = (_root_.Set.univ : Set β).ncard :=
      Set.ncard_congr (fun q _ ↦ q.2) (fun _ _ ↦ _root_.Set.mem_univ _)
        (fun q₁ q₂ (hq₁ : q₁.1 = ℓ) (hq₂ : q₂.1 = ℓ) h ↦ Prod.ext (hq₁.trans hq₂.symm) h)
        (fun b _ ↦ ⟨(ℓ, b), rfl, rfl⟩)
    rw [hcongr1, hcongr2, Set.ncard_univ, Nat.card_eq_fintype_card]
  rcases Matrix.exists_rowPerm_isWellDispersed rfl A hA with ⟨ρ, hρ⟩
  let τ₂' : Equiv.Perm (α × β) :=
    { toFun := fun p ↦ (p.1, ρ p.1 p.2)
      invFun := fun p ↦ (p.1, (ρ p.1)⁻¹ p.2)
      left_inv := fun ⟨i, j⟩ ↦ by simp
      right_inv := fun ⟨i, j⟩ ↦ by simp }
  let φ : β → Equiv.Perm α := fun j ↦
    Equiv.ofBijective (fun i : α ↦ ((σ * τ₂') (i, j)).1)
      (Finite.injective_iff_bijective.mp (by simpa [A, τ₂', Equiv.Perm.mul_apply] using hρ j))
  let τ₁ : Equiv.Perm (α × β) :=
    { toFun := fun p ↦ ((φ p.2)⁻¹ p.1, p.2)
      invFun := fun p ↦ (φ p.2 p.1, p.2)
      left_inv := fun ⟨i, j⟩ ↦ by simp
      right_inv := fun ⟨i, j⟩ ↦ by simp }
  let τ₂ : Equiv.Perm (α × β) := σ * τ₂' * τ₁
  refine ⟨τ₂, τ₁⁻¹, (τ₂')⁻¹, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩
    have h1 : (τ₂ (i, j)).1 = φ j ((φ j)⁻¹ i) := rfl
    exact h1.trans (Equiv.apply_symm_apply (φ j) i)
  · rintro ⟨i, j⟩
    rfl
  · rintro ⟨i, j⟩
    rfl
  · simp [τ₂, mul_assoc]

private lemma list_ofFn_snoc {n : ℕ} {α : Type*} (f : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private def piSnocEquiv {d : ℕ} (V : Fin (d + 2) → Type*) :
    (∀ i : Fin (d + 2), V i) ≃ (∀ i : Fin (d + 1), V i.castSucc) × V (Fin.last (d + 1)) where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last (d + 1)))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simp [Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨y, z⟩
    ext i
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

private def fiberLiftProd {Y Z : Type*} : (Z → Equiv.Perm Y) →* Equiv.Perm (Y × Z) where
  toFun g :=
    { toFun := fun p ↦ (g p.2 p.1, p.2)
      invFun := fun p ↦ ((g p.2)⁻¹ p.1, p.2)
      left_inv := fun ⟨y, z⟩ ↦ by simp
      right_inv := fun ⟨y, z⟩ ↦ by simp }
  map_one' := by
    ext ⟨y, z⟩ <;> rfl
  map_mul' g h := by
    ext ⟨y, z⟩ <;> rfl

/-- Palindromic box permutation decomposition: every permutation of `∀ i : Fin (d + 1), V i`
with finite factors decomposes as `(List.ofFn left).reverse.prod * (List.ofFn right).prod`, where
`left i` is an `i`-permutation and `right i` is an `i.succ`-permutation. -/
theorem exists_palindrome_coordPerm_prod (d : ℕ) (V : Fin (d + 1) → Type*)
    [∀ i, Finite (V i)] (σ : Equiv.Perm (∀ i, V i)) :
    ∃ (left : Fin (d + 1) → Equiv.Perm (∀ i, V i))
      (right : Fin d → Equiv.Perm (∀ i, V i)),
      (∀ i : Fin (d + 1), IsCoordPerm i (left i)) ∧
      (∀ i : Fin d, IsCoordPerm i.succ (right i)) ∧
      (List.ofFn left).reverse.prod * (List.ofFn right).prod = σ := by
  induction d with
  | zero =>
    refine ⟨fun _ ↦ σ, Fin.elim0, ?_, fun i ↦ i.elim0, ?_⟩
    · intro i x j hj
      exact absurd (Fin.ext (by omega)) hj
    · simp
  | succ d ih =>
    let Y := ∀ i : Fin (d + 1), V i.castSucc
    let Z := V (Fin.last (d + 1))
    let e : (∀ i : Fin (d + 2), V i) ≃ Y × Z := piSnocEquiv V
    let σProd : Equiv.Perm (Y × Z) := e.permCongr σ
    rcases exists_prod_three_coordPerm σProd with ⟨τ₂, τ₁, τ₂', hτ₂, hτ₁, hτ₂', hprod⟩
    let σLast : Equiv.Perm (∀ i, V i) := e.symm.permCongr τ₂
    let σLast' : Equiv.Perm (∀ i, V i) := e.symm.permCongr τ₂'
    have hσLast : IsCoordPerm (Fin.last (d + 1)) σLast := by
      intro x j hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have h1 : (τ₂ (e x)).1 k = (e x).1 k := congrArg (fun p : Y ↦ p k) (hτ₂ (e x))
      simpa [σLast, e, piSnocEquiv, Fin.snoc_castSucc] using h1
    have hσLast' : IsCoordPerm (Fin.last (d + 1)) σLast' := by
      intro x j hj
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have h1 : (τ₂' (e x)).1 k = (e x).1 k := congrArg (fun p : Y ↦ p k) (hτ₂' (e x))
      simpa [σLast', e, piSnocEquiv, Fin.snoc_castSucc] using h1
    let fiber : Z → Equiv.Perm Y := fun z ↦
      { toFun := fun y ↦ (τ₁ (y, z)).1
        invFun := fun y ↦ (τ₁⁻¹ (y, z)).1
        left_inv := fun y ↦ by
          dsimp only
          have hpair : ((τ₁ (y, z)).1, z) = τ₁ (y, z) := Prod.ext rfl (hτ₁ (y, z)).symm
          rw [hpair]
          exact congrArg Prod.fst (Equiv.symm_apply_apply τ₁ (y, z))
        right_inv := fun y ↦ by
          dsimp only
          have h2 : (τ₁⁻¹ (y, z)).2 = z := by
            have := hτ₁ (τ₁⁻¹ (y, z))
            simpa using this.symm
          have hpair : ((τ₁⁻¹ (y, z)).1, z) = τ₁⁻¹ (y, z) := Prod.ext rfl h2.symm
          rw [hpair]
          exact congrArg Prod.fst (Equiv.apply_symm_apply τ₁ (y, z)) }
    have hfiber : ∀ z : Z,
        ∃ (l : Fin (d + 1) → Equiv.Perm Y) (r : Fin d → Equiv.Perm Y),
          (∀ i : Fin (d + 1), IsCoordPerm i (l i)) ∧
          (∀ i : Fin d, IsCoordPerm i.succ (r i)) ∧
          (List.ofFn l).reverse.prod * (List.ofFn r).prod = fiber z :=
      fun z ↦ ih (fun i ↦ V i.castSucc) (fiber z)
    let Lz : Z → Fin (d + 1) → Equiv.Perm Y := fun z ↦ Classical.choose (hfiber z)
    let Rz : Z → Fin d → Equiv.Perm Y := fun z ↦ Classical.choose (Classical.choose_spec (hfiber z))
    have hspec : ∀ z : Z,
        (∀ i : Fin (d + 1), IsCoordPerm i (Lz z i)) ∧
        (∀ i : Fin d, IsCoordPerm i.succ (Rz z i)) ∧
        (List.ofFn (Lz z)).reverse.prod * (List.ofFn (Rz z)).prod = fiber z :=
      fun z ↦ Classical.choose_spec (Classical.choose_spec (hfiber z))
    let liftHom : (Z → Equiv.Perm Y) →* Equiv.Perm (∀ i, V i) :=
      { toFun := fun g ↦ e.symm.permCongr (fiberLiftProd g)
        map_one' := by
          rw [map_one]
          ext x
          simp
        map_mul' := fun g h ↦ by simp [map_mul, Equiv.permCongr_mul] }
    have hlift_coord : ∀ {i : Fin (d + 1)} {g : Z → Equiv.Perm Y},
        (∀ z, IsCoordPerm i (g z)) → IsCoordPerm i.castSucc (liftHom g) := by
      intro i g hg x j hj
      refine Fin.lastCases ?_ ?_ j hj
      · intro _
        simp [liftHom, fiberLiftProd, e, piSnocEquiv, Fin.snoc_last]
      · intro k hk
        have hki : k ≠ i := fun h ↦ hk (by rw [h])
        have hcoord := hg (x (Fin.last (d + 1))) (fun m ↦ x m.castSucc) k hki
        simpa [liftHom, fiberLiftProd, e, piSnocEquiv, Fin.snoc_castSucc] using hcoord
    let left : Fin (d + 2) → Equiv.Perm (∀ i, V i) :=
      Fin.snoc (fun i : Fin (d + 1) ↦ liftHom (fun z ↦ Lz z i)) σLast
    let right : Fin (d + 1) → Equiv.Perm (∀ i, V i) :=
      Fin.snoc (fun i : Fin d ↦ liftHom (fun z ↦ Rz z i)) σLast'
    refine ⟨left, right, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [left, Fin.snoc_last] using hσLast
      · intro k
        simpa [left, Fin.snoc_castSucc] using hlift_coord (fun z ↦ (hspec z).1 k)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [right, Fin.snoc_last, Fin.succ_last] using hσLast'
      · intro k
        rw [Fin.succ_castSucc]
        simpa [right, Fin.snoc_castSucc] using hlift_coord (fun z ↦ (hspec z).2.1 k)
    · have hL_ofFn :
          List.ofFn left =
            (List.ofFn fun i : Fin (d + 1) ↦ (fun z ↦ Lz z i)).map liftHom ++ [σLast] := by
        rw [list_ofFn_snoc, List.map_ofFn]
        rfl
      have hR_ofFn :
          List.ofFn right =
            (List.ofFn fun i : Fin d ↦ (fun z ↦ Rz z i)).map liftHom ++ [σLast'] := by
        rw [list_ofFn_snoc, List.map_ofFn]
        rfl
      have hmid_prod :
          (List.ofFn fun i : Fin (d + 1) ↦ (fun z ↦ Lz z i)).reverse.prod *
            (List.ofFn fun i : Fin d ↦ (fun z ↦ Rz z i)).prod = fiber := by
        funext z
        have heval : ∀ (l : List (Z → Equiv.Perm Y)),
            l.prod z = (l.map (fun g ↦ g z)).prod := by
          intro l
          induction l with
          | nil => rfl
          | cons g t iht => simp [iht]
        rw [Pi.mul_apply, heval, heval, List.map_reverse, List.map_ofFn, List.map_ofFn]
        exact (hspec z).2.2
      have hlift_fiber : liftHom fiber = e.symm.permCongr τ₁ := by
        apply Equiv.ext
        intro x
        apply e.injective
        simp only [liftHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
          Equiv.symm_symm, Equiv.apply_symm_apply]
        rcases e x with ⟨y, z⟩
        exact Prod.ext rfl (hτ₁ (y, z)).symm
      rw [hL_ofFn, hR_ofFn, List.reverse_append, List.reverse_singleton, List.prod_append,
        List.prod_append, List.prod_singleton, List.prod_singleton, ← List.map_reverse,
        ← map_list_prod, ← map_list_prod, mul_assoc, ← mul_assoc (liftHom _), ← map_mul,
        hmid_prod, hlift_fiber, ← mul_assoc]
      have hcongr_prod :
          σLast * e.symm.permCongr τ₁ * σLast' = e.symm.permCongr (τ₂ * τ₁ * τ₂') := by
        simp [σLast, σLast', Equiv.permCongr_mul]
      rw [hcongr_prod, hprod]
      ext x
      simp [σProd]

/-- Upper bound of the box permutation decomposition (`List` form): for every `d ≥ 1`, every
permutation of a finite product `∀ i : Fin d, V i` is the product of a list of `2 * d - 1`
one-dimensional permutations. -/
theorem exists_list_isOneDimPerm_prod (d : ℕ) (hd : 1 ≤ d) (V : Fin d → Type*)
    [∀ i, Finite (V i)] (σ : Equiv.Perm (∀ i, V i)) :
    ∃ L : List (Equiv.Perm (∀ i, V i)),
      L.length = 2 * d - 1 ∧ (∀ τ ∈ L, IsOneDimPerm τ) ∧ L.prod = σ := by
  cases d with
  | zero => omega
  | succ k =>
    rcases exists_palindrome_coordPerm_prod k V σ with ⟨left, right, hleft, hright, hprod⟩
    refine ⟨(List.ofFn left).reverse ++ List.ofFn right, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse, List.length_ofFn]
      omega
    · intro τ hτ
      rcases List.mem_append.mp hτ with hL | hR
      · rw [List.mem_reverse, List.mem_ofFn] at hL
        rcases hL with ⟨i, rfl⟩
        exact (hleft i).isOneDimPerm
      · rw [List.mem_ofFn] at hR
        rcases hR with ⟨i, rfl⟩
        exact (hright i).isOneDimPerm
    · rw [List.prod_append, hprod]

/-- Upper bound of the box permutation decomposition (`Fin`-indexed form): for every `d ≥ 1`, every
permutation of a finite product `∀ i : Fin d, V i` is the product of `2 * d - 1` one-dimensional
permutations. -/
theorem exists_ofFn_isOneDimPerm_prod (d : ℕ) (hd : 1 ≤ d) (V : Fin d → Type*)
    [∀ i, Finite (V i)] (σ : Equiv.Perm (∀ i, V i)) :
    ∃ f : Fin (2 * d - 1) → Equiv.Perm (∀ i, V i),
      (∀ k, IsOneDimPerm (f k)) ∧ (List.ofFn f).prod = σ := by
  rcases exists_list_isOneDimPerm_prod d hd V σ with ⟨L, hlen, hmem, hprod⟩
  refine ⟨fun k ↦ L[k.1]'(by omega), ?_, ?_⟩
  · intro k
    exact hmem _ (List.getElem_mem _)
  · have hofFn : List.ofFn (fun k : Fin (2 * d - 1) ↦ L[k.1]'(by omega)) = L := by
      refine List.ext_getElem ?_ ?_
      · simp [hlen]
      · intro i hi₁ hi₂
        simp
    rw [hofFn, hprod]

end UpperBound

section LowerBound

private lemma list_prod_coord_eq {ι : Type*} {V : ι → Type*} (i : ι)
    (L : List (Equiv.Perm (∀ j, V j))) (hL : ∀ τ ∈ L, ∀ x, τ x i = x i) (x : ∀ j, V j) :
    L.prod x i = x i := by
  induction L generalizing x with
  | nil => rfl
  | cons τ t ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, hL τ List.mem_cons_self]
    exact ih (fun σ hσ ↦ hL σ (List.mem_cons_of_mem τ hσ)) x

private lemma card_erase_le_length_of_coord_change {d : ℕ} {V : Fin d → Type*}
    (L : List (Equiv.Perm (∀ j, V j))) (c : Fin L.length → Fin d)
    (hc : ∀ k : Fin L.length, IsCoordPerm (c k) L[k.1])
    (i : Fin d) {u v : ∀ j, V j}
    (huv : ∀ k : Fin d, k ≠ i → u k ≠ v k)
    (himg : ∀ k : Fin d, k ≠ i → L.prod u k = L.prod v k) :
    d - 1 ≤ L.length := by
  classical
  have hsub : Finset.univ.erase i ⊆ Finset.univ.image c := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    by_contra hnot
    have hne : ∀ m : Fin L.length, c m ≠ k := fun m hm ↦
      hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm⟩)
    have hfix : ∀ τ ∈ L, ∀ x, τ x k = x k := by
      intro τ hτ x
      rcases List.mem_iff_getElem.mp hτ with ⟨m, hm, rfl⟩
      exact (hc ⟨m, hm⟩) x k (hne ⟨m, hm⟩).symm
    have hu : L.prod u k = u k := list_prod_coord_eq k L hfix u
    have hv : L.prod v k = v k := list_prod_coord_eq k L hfix v
    exact huv k hki (hu.symm.trans ((himg k hki).trans hv))
  calc
    d - 1 = (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    _ ≤ (Finset.univ.image c).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin L.length)).card := Finset.card_image_le
    _ = L.length := by simp

private lemma list_prod_inv_reverse {G : Type*} [Group G] (l : List G) :
    (l.map (·⁻¹)).reverse.prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, List.prod_append, mul_inv_rev]

private lemma length_ge_of_unique_coordPerm {d : ℕ} {V : Fin d → Type*}
    [DecidableEq (∀ i, V i)]
    {a b : ∀ i : Fin d, V i} (hab : ∀ i : Fin d, a i ≠ b i) (hab_ne : a ≠ b)
    (L : List (Equiv.Perm (∀ i, V i))) (c : Fin L.length → Fin d)
    (hc : ∀ k : Fin L.length, IsCoordPerm (c k) L[k.1])
    (hprod : L.prod = Equiv.swap a b)
    {i : Fin d} {j : Fin L.length} (hcj : c j = i)
    (hc_ne : ∀ k : Fin L.length, k ≠ j → c k ≠ i) :
    2 * d - 1 ≤ L.length := by
  let L₁ : List (Equiv.Perm (∀ m, V m)) := L.take j.1
  let σj : Equiv.Perm (∀ m, V m) := L[j.1]
  let L₂ : List (Equiv.Perm (∀ m, V m)) := L.drop (j.1 + 1)
  have hsplit : L = L₁ ++ σj :: L₂ := by
    rw [← List.take_append_drop j.1 L, List.drop_eq_getElem_cons j.2]
  have hlen_split : L.length = L₁.length + 1 + L₂.length := by
    have := congrArg List.length hsplit
    simp only [List.length_append, List.length_cons] at this
    omega
  have hL₁_len : L₁.length = j.1 := List.length_take_of_le (Nat.le_of_lt j.2)
  have hL₂_len : L₂.length = L.length - (j.1 + 1) := List.length_drop
  let τ' : Equiv.Perm (∀ m, V m) := L₁.prod
  let τ : Equiv.Perm (∀ m, V m) := L₂.prod
  have hprod_split : τ' * σj * τ = Equiv.swap a b := by
    rw [← hprod, hsplit, List.prod_append, List.prod_cons, mul_assoc]
  have hτ'_fix : ∀ x, τ' x i = x i := by
    intro x
    refine list_prod_coord_eq i L₁ (fun ρ hρ y ↦ ?_) x
    rcases List.mem_iff_getElem.mp hρ with ⟨m, hm, rfl⟩
    have hm_lt : m < j.1 := by omega
    have hm_L : m < L.length := lt_trans hm_lt j.2
    rw [List.getElem_take]
    have hmj : (⟨m, hm_L⟩ : Fin L.length) ≠ j := by
      intro h; have hval : m = j.1 := congrArg Fin.val h; omega
    exact (hc ⟨m, hm_L⟩) y i (hc_ne ⟨m, hm_L⟩ hmj).symm
  have hτ_fix : ∀ x, τ x i = x i := by
    intro x
    refine list_prod_coord_eq i L₂ (fun ρ hρ y ↦ ?_) x
    rcases List.mem_iff_getElem.mp hρ with ⟨m, hm, rfl⟩
    have hm_L : j.1 + 1 + m < L.length := by omega
    rw [List.getElem_drop]
    have hmj : (⟨j.1 + 1 + m, hm_L⟩ : Fin L.length) ≠ j := by
      intro h; have hval : j.1 + 1 + m = j.1 := congrArg Fin.val h; omega
    exact (hc ⟨j.1 + 1 + m, hm_L⟩) y i (hc_ne ⟨j.1 + 1 + m, hm_L⟩ hmj).symm
  have hσj_coord : IsCoordPerm i σj := hcj ▸ hc j
  have hσj_fix_compl : ∀ q : ∀ m, V m, q ≠ τ a → q ≠ τ b → σj q = q := by
    intro q hqa hqb
    have hpa : τ⁻¹ q ≠ a := fun h ↦ hqa (by simp [← h])
    have hpb : τ⁻¹ q ≠ b := fun h ↦ hqb (by simp [← h])
    have hfix : σj (τ (τ⁻¹ q)) = τ (τ⁻¹ q) := by
      funext m
      by_cases hm : m = i
      · rw [hm]
        calc
          σj (τ (τ⁻¹ q)) i = τ' (σj (τ (τ⁻¹ q))) i := (hτ'_fix _).symm
          _ = (τ' * σj * τ) (τ⁻¹ q) i := rfl
          _ = Equiv.swap a b (τ⁻¹ q) i := by rw [hprod_split]
          _ = (τ⁻¹ q) i := by rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
          _ = τ (τ⁻¹ q) i := (hτ_fix _).symm
      · exact hσj_coord (τ (τ⁻¹ q)) m hm
    simpa using hfix
  have hσj_a_ne : σj (τ a) ≠ τ a := by
    intro heq
    have hi_eq : σj (τ a) i = τ a i := congrFun heq i
    have h1 : σj (τ a) i = b i := by
      calc
        σj (τ a) i = τ' (σj (τ a)) i := (hτ'_fix _).symm
        _ = (τ' * σj * τ) a i := rfl
        _ = Equiv.swap a b a i := by rw [hprod_split]
        _ = b i := by rw [Equiv.swap_apply_left]
    rw [h1, hτ_fix a] at hi_eq
    exact hab i hi_eq.symm
  have hσj_a : σj (τ a) = τ b := by
    by_contra hne_b
    exact hσj_a_ne (σj.injective (hσj_fix_compl (σj (τ a)) hσj_a_ne hne_b))
  have hσj_b : σj (τ b) = τ a := by
    have hne_b : σj (τ b) ≠ τ b := fun heq ↦
      hab_ne (τ.injective (σj.injective (hσj_a.trans heq.symm)))
    by_contra hne_a
    exact hne_b (σj.injective (hσj_fix_compl (σj (τ b)) hne_a hne_b))
  have hτ_agree : ∀ k : Fin d, k ≠ i → τ a k = τ b k := fun k hki ↦
    (hσj_coord (τ a) k hki).symm.trans (by rw [hσj_a])
  have hL₂_ge : d - 1 ≤ L₂.length := by
    refine card_erase_le_length_of_coord_change L₂ (fun m ↦ c ⟨j.1 + 1 + m.1, by omega⟩)
      (fun m ↦ ?_) i (fun k _ ↦ hab k) hτ_agree
    rw [List.getElem_drop]
    exact hc ⟨j.1 + 1 + m.1, by omega⟩
  have hL₁_ge : d - 1 ≤ L₁.length := by
    let L₁' : List (Equiv.Perm (∀ m, V m)) := (L₁.map (·⁻¹)).reverse
    have hL₁'_len : L₁'.length = L₁.length := by simp [L₁']
    have hL₁'_prod : L₁'.prod = τ'⁻¹ := list_prod_inv_reverse L₁
    have hτ'_inv_a : τ'⁻¹ a = τ a := by
      have h1 : τ' (τ a) = a := by
        calc
          τ' (τ a) = τ' (σj (τ b)) := by rw [hσj_b]
          _ = (τ' * σj * τ) b := rfl
          _ = a := by rw [hprod_split, Equiv.swap_apply_right]
      calc
        τ'⁻¹ a = τ'⁻¹ (τ' (τ a)) := by rw [h1]
        _ = τ a := Equiv.symm_apply_apply τ' (τ a)
    have hτ'_inv_b : τ'⁻¹ b = τ b := by
      have h1 : τ' (τ b) = b := by
        calc
          τ' (τ b) = τ' (σj (τ a)) := by rw [hσj_a]
          _ = (τ' * σj * τ) a := rfl
          _ = b := by rw [hprod_split, Equiv.swap_apply_left]
      calc
        τ'⁻¹ b = τ'⁻¹ (τ' (τ b)) := by rw [h1]
        _ = τ b := Equiv.symm_apply_apply τ' (τ b)
    have himg' : ∀ k : Fin d, k ≠ i → L₁'.prod a k = L₁'.prod b k := fun k hki ↦ by
      rw [hL₁'_prod, hτ'_inv_a, hτ'_inv_b]
      exact hτ_agree k hki
    have hge := card_erase_le_length_of_coord_change L₁'
      (fun m ↦ c ⟨L₁.length - 1 - m.1, by omega⟩) (fun m ↦ ?_) i (fun k _ ↦ hab k) himg'
    · omega
    · have hm_lt : m.1 < L₁.length := by omega
      have hget : L₁'[m.1] = (L₁[L₁.length - 1 - m.1]'(by omega))⁻¹ := by
        simp [L₁', List.getElem_reverse, List.getElem_map]
      rw [hget]
      have htake : L₁[L₁.length - 1 - m.1]'(by omega) = L[L₁.length - 1 - m.1]'(by omega) :=
        List.getElem_take
      rw [htake]
      exact (hc ⟨L₁.length - 1 - m.1, by omega⟩).inv
  omega

/-- Lower bound of the box permutation decomposition: for every `d ≥ 1` and every family `V` of
nontrivial types, there exists a permutation of `∀ i : Fin d, V i` whose decomposition into
one-dimensional permutations requires at least `2 * d - 1` factors. -/
theorem exists_not_prod_lt_two_mul_sub_one (d : ℕ) (hd : 1 ≤ d) (V : Fin d → Type*)
    [∀ i, Nontrivial (V i)] :
    ∃ σ : Equiv.Perm (∀ i, V i),
      ∀ L : List (Equiv.Perm (∀ i, V i)),
        (∀ τ ∈ L, IsOneDimPerm τ) → L.prod = σ → 2 * d - 1 ≤ L.length := by
  classical
  have hpair : ∀ i : Fin d, ∃ p : V i × V i, p.1 ≠ p.2 := fun i ↦
    let ⟨x, y, hxy⟩ := exists_pair_ne (V i)
    ⟨(x, y), hxy⟩
  let a : ∀ i : Fin d, V i := fun i ↦ (Classical.choose (hpair i)).1
  let b : ∀ i : Fin d, V i := fun i ↦ (Classical.choose (hpair i)).2
  have hab : ∀ i : Fin d, a i ≠ b i := fun i ↦ Classical.choose_spec (hpair i)
  have hab_ne : a ≠ b := fun h ↦ hab ⟨0, hd⟩ (congrFun h _)
  refine ⟨Equiv.swap a b, ?_⟩
  intro L hL hprod
  let c : Fin L.length → Fin d := fun k ↦ Classical.choose (hL L[k.1] (List.getElem_mem k.2))
  have hc : ∀ k : Fin L.length, IsCoordPerm (c k) L[k.1] :=
    fun k ↦ Classical.choose_spec (hL L[k.1] (List.getElem_mem k.2))
  let F : Fin d → Finset (Fin L.length) := fun i ↦ Finset.univ.filter (fun k ↦ c k = i)
  have hF_pos : ∀ i : Fin d, 1 ≤ (F i).card := by
    intro i
    by_contra hlt
    have hne : ∀ k : Fin L.length, c k ≠ i := fun k hk ↦ by
      have hmem : k ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      have := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
    have hfix : ∀ τ ∈ L, ∀ x, τ x i = x i := fun τ hτ x ↦ by
      rcases List.mem_iff_getElem.mp hτ with ⟨m, hm, rfl⟩
      exact (hc ⟨m, hm⟩) x i (hne ⟨m, hm⟩).symm
    have ha_fix : L.prod a i = a i := list_prod_coord_eq i L hfix a
    rw [hprod, Equiv.swap_apply_left] at ha_fix
    exact hab i ha_fix.symm
  by_cases hall : ∀ i : Fin d, 2 ≤ (F i).card
  · have hsum : ∑ i : Fin d, (F i).card = L.length := by
      have := Finset.card_eq_sum_card_fiberwise
        (f := c) (s := (Finset.univ : Finset (Fin L.length))) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      simpa [F] using this.symm
    have h2d : 2 * d ≤ L.length := by
      calc
        2 * d = ∑ _i : Fin d, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin d, (F i).card := Finset.sum_le_sum (fun i _ ↦ hall i)
        _ = L.length := hsum
    omega
  · push Not at hall
    rcases hall with ⟨i, hi_lt⟩
    have hi_one : (F i).card = 1 := by have := hF_pos i; omega
    rcases Finset.card_eq_one.mp hi_one with ⟨j, hFj⟩
    have hj_mem : j ∈ F i := by rw [hFj]; exact Finset.mem_singleton_self j
    have hcj : c j = i := (Finset.mem_filter.mp hj_mem).2
    have hc_ne : ∀ k : Fin L.length, k ≠ j → c k ≠ i := fun k hkj hck ↦ by
      have hmem : k ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
      rw [hFj, Finset.mem_singleton] at hmem
      exact hkj hmem
    exact length_ge_of_unique_coordPerm hab hab_ne L c hc hprod hcj hc_ne

end LowerBound

section BoxPermutationDecomposition

/-- Box permutation decomposition: for every `d ≥ 1`, on the finite box
`X := ∀ i : Fin d, Fin (n i)`, every permutation decomposes as a product of `2 * d - 1`
one-dimensional permutations, and if `2 ≤ n i` for all `i`, then there exists a permutation
requiring at least `2 * d - 1` one-dimensional permutations in every decomposition. -/
theorem box_permutation_decomposition (d : ℕ) (hd : 1 ≤ d) (n : Fin d → ℕ) :
    (∀ σ : Equiv.Perm (∀ i : Fin d, Fin (n i)),
      ∃ L : List (Equiv.Perm (∀ i : Fin d, Fin (n i))),
        L.length = 2 * d - 1 ∧ (∀ τ ∈ L, IsOneDimPerm τ) ∧ L.prod = σ) ∧
    ((∀ i : Fin d, 2 ≤ n i) →
      ∃ σ : Equiv.Perm (∀ i : Fin d, Fin (n i)),
        ∀ L : List (Equiv.Perm (∀ i : Fin d, Fin (n i))),
          (∀ τ ∈ L, IsOneDimPerm τ) → L.prod = σ → 2 * d - 1 ≤ L.length) := by
  refine ⟨fun σ ↦ exists_list_isOneDimPerm_prod d hd (fun i ↦ Fin (n i)) σ, ?_⟩
  intro hn
  have : ∀ i : Fin d, Nontrivial (Fin (n i)) := fun i ↦
    ⟨⟨⟨0, by have := hn i; omega⟩, ⟨1, by have := hn i; omega⟩, by simp⟩⟩
  exact exists_not_prod_lt_two_mul_sub_one d hd (fun i ↦ Fin (n i))

end BoxPermutationDecomposition

end Equiv.Perm

end Papers.arxiv_2501_13730

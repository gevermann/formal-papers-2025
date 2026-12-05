module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354 (v1), https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.AuxiliaryAlphabets

/-!
# Run-Length Encoding and Adjacency List Lemmas

Structural lemmas for `Papers.arxiv_2512_12354.runLengthEncode` and generic list helpers used in
the auxiliary alphabet formalization of Brian Hopkins and Aram Tangboonduangjit,
*Arndt and Carlitz Compositions* (`ArndtCarlitz.tex`,
`arXiv:2512.12354`):

- **Run-length encoding properties**: positivity of run lengths (`pos_of_mem_runLengthEncode`,
  `one_le_of_mem_runLengthEncode`), `flatMap` reconstruction (`runLengthEncode_flatMap_replicate`),
  boundary element preservation (`head?_fst_runLengthEncode`, `getLast?_fst_runLengthEncode`),
  adjacent distinctness (`adj_ne_of_runLengthEncode`), replication and concatenation laws
  (`runLengthEncode_replicate*`, `runLengthEncode_append*`, `runLengthEncode_concat*`,
  `dropLast_runLengthEncode*`), prefix/suffix run decomposition
  (`exists_prefix_replicate_of_head?`, `exists_suffix_replicate_of_getLast?`), and functoriality
  under injective maps (`runLengthEncode_map_of_injective`).
- **Generic list helpers**: `length_le_sum_map`, `map_val_sum_eq_zero_iff`, `noAdjPair` and its
  index/append/replicate characterizations, `mem_dropLast_or_eq_getLast?`, and
  `dropLast_runLengthEncode_subset_of_append_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

/-! ### Run-length encoding structural theorems -/

section RunLengthEncode

variable {α : Type*} [DecidableEq α]

/-- Every pair `(a, c)` appearing in `runLengthEncode l` has strictly positive run length `c`. -/
theorem pos_of_mem_runLengthEncode {l : List α} {p : α × ℕ} (hp : p ∈ runLengthEncode l) :
    0 < p.2 := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a t ih => cases h : runLengthEncode t with
    | nil =>
      rw [runLengthEncode_cons_nil h] at hp
      simp only [List.mem_singleton] at hp; subst hp; omega
    | cons q _ =>
      rcases q with ⟨b, c⟩; rw [runLengthEncode_cons_cons h] at hp
      have hq : 0 < c := ih (h ▸ List.mem_cons_self)
      split_ifs at hp <;> rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · exact ih (h ▸ List.mem_cons_of_mem _ hp')
      · omega
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · exact hq
        · exact ih (h ▸ List.mem_cons_of_mem _ hp'')

/-- Every pair `(a, c)` in `runLengthEncode l` satisfies `1 ≤ c`. -/
theorem one_le_of_mem_runLengthEncode {l : List α} {p : α × ℕ} (hp : p ∈ runLengthEncode l) :
    1 ≤ p.2 := pos_of_mem_runLengthEncode hp

/-- Expanding each run `(a, c)` of `runLengthEncode l` into `List.replicate c a` recovers `l`. -/
theorem runLengthEncode_flatMap_replicate (l : List α) :
    (runLengthEncode l).flatMap (fun p ↦ List.replicate p.2 p.1) = l := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : runLengthEncode t with
    | nil => have ht := runLengthEncode_eq_nil_iff.mp h; subst ht; simp
    | cons q _ =>
      rcases q with ⟨b, c⟩; rw [h, List.flatMap_cons] at ih; rw [runLengthEncode_cons_cons h]
      split_ifs with hab
      · subst hab; simpa [List.replicate_succ] using ih
      · simpa using ih

/-- The first coordinate of the head pair of `runLengthEncode l` agrees with `l.head?`. -/
lemma head?_fst_runLengthEncode (l : List α) :
    (runLengthEncode l).head?.map Prod.fst = l.head? := by
  cases l with | nil => simp | cons _ t =>
    cases h : runLengthEncode t with
    | nil => simp [runLengthEncode_cons_nil h]
    | cons q _ => rcases q with ⟨b, c⟩; rw [runLengthEncode_cons_cons h]; split_ifs <;> simp

/-- The first coordinate of the last pair of `runLengthEncode l` agrees with `l.getLast?`. -/
lemma getLast?_fst_runLengthEncode (l : List α) :
    (runLengthEncode l).getLast?.map Prod.fst = l.getLast? := by
  induction l with
  | nil => simp
  | cons _ t ih => cases h : runLengthEncode t with
    | nil => rw [runLengthEncode_eq_nil_iff.mp h]; simp
    | cons q rest =>
      rcases q with ⟨b, c⟩
      rw [List.getLast?_cons_of_ne_nil fun h0 ↦ by simp [h0] at h, runLengthEncode_cons_cons h]
      rw [h] at ih; split_ifs with hab <;> cases rest <;> simpa [hab] using ih

/-- Adjacent pairs in `runLengthEncode l` have distinct first coordinates. -/
theorem adj_ne_of_runLengthEncode (l : List α) {i : ℕ} (hi : i + 1 < (runLengthEncode l).length) :
    (runLengthEncode l)[i].1 ≠ (runLengthEncode l)[i + 1].1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih => cases h : runLengthEncode t with
    | nil => simp [runLengthEncode_cons_nil h] at hi
    | cons q rest =>
      rcases q with ⟨b, c⟩; have hcons := runLengthEncode_cons_cons (a := a) h
      split_ifs at hcons with hab
      · simp only [hcons] at hi ⊢
        have h' := ih (h ▸ show i + 1 < ((b, c) :: rest).length by simpa using hi)
        cases i <;> simpa [h, hab] using h'
      · simp only [hcons] at hi ⊢; cases i with
        | zero => simp [hab]
        | succ j => simpa [h] using ih (by rw [h]; simp only [List.length_cons] at hi ⊢; omega)

lemma runLengthEncode_cons_of_head?_ne {a : α} {t : List α} (h : t.head? ≠ some a) :
    runLengthEncode (a :: t) = (a, 1) :: runLengthEncode t := by
  cases hr : runLengthEncode t with
  | nil => exact runLengthEncode_cons_nil hr
  | cons q _ =>
    rcases q with ⟨b, c⟩; have hh := head?_fst_runLengthEncode t; rw [hr] at hh
    simp only [List.head?_cons, Option.map_some] at hh
    rw [runLengthEncode_cons_cons hr]; simp [show a ≠ b from fun e ↦ h (by rw [← hh, e])]

lemma runLengthEncode_cons_self {a : α} {t : List α} (h : t.head? = some a) :
    ∃ c rest, 1 ≤ c ∧ runLengthEncode t = (a, c) :: rest ∧
      runLengthEncode (a :: t) = (a, c + 1) :: rest := by
  cases hr : runLengthEncode t with
  | nil => exact absurd (runLengthEncode_eq_nil_iff.mp hr) (by rintro rfl; simp at h)
  | cons q rest =>
    rcases q with ⟨b, c⟩; have hh := head?_fst_runLengthEncode t; rw [hr] at hh
    simp only [List.head?_cons, Option.map_some] at hh
    obtain rfl : b = a := Option.some.inj (hh.trans h)
    exact ⟨c, rest, one_le_of_mem_runLengthEncode (hr ▸ List.mem_cons_self), rfl,
      by rw [runLengthEncode_cons_cons hr]; simp⟩

/-- Run-length encoding of `List.replicate g a`. -/
theorem runLengthEncode_replicate (g : ℕ) (a : α) :
    runLengthEncode (List.replicate g a) = if g = 0 then [] else [(a, g)] := by
  induction g with
  | zero => simp
  | succ g ih => rw [List.replicate_succ]; cases g with
    | zero => simp
    | succ k =>
      obtain ⟨c, rest, _, h1, h2⟩ := runLengthEncode_cons_self
        (a := a) (t := List.replicate (k + 1) a) (by simp [List.replicate_succ])
      rw [ih] at h1; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        List.cons.injEq, Prod.mk.injEq, true_and] at h1; rcases h1 with ⟨rfl, rfl⟩; simp [h2]

@[simp, grind =] theorem runLengthEncode_replicate_succ (g : ℕ) (a : α) :
    runLengthEncode (List.replicate (g + 1) a) = [(a, g + 1)] := by
  simp [runLengthEncode_replicate]

/-- Run-length encoding of `List.replicate g a` for `1 ≤ g`. -/
theorem runLengthEncode_replicate_pos {g : ℕ} (hg : 1 ≤ g) (a : α) :
    runLengthEncode (List.replicate g a) = [(a, g)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg; exact runLengthEncode_replicate_succ k a

/-- Prepending `g ≥ 1` copies of `a` to `r` whose head is not `a` prepends `(a, g)`. -/
theorem runLengthEncode_replicate_append {g : ℕ} (hg : 1 ≤ g) (a : α) {r : List α}
    (hr : r.head? ≠ some a) :
    runLengthEncode (List.replicate g a ++ r) = (a, g) :: runLengthEncode r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  induction k with
  | zero => simpa using runLengthEncode_cons_of_head?_ne hr
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, runLengthEncode_cons_cons (ih (by omega))]; simp

/-- Concatenating two lists whose boundary elements differ concatenates their encodings. -/
theorem runLengthEncode_append_of_ne {l₁ l₂ : List α}
    (h : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → a ≠ b) :
    runLengthEncode (l₁ ++ l₂) = runLengthEncode l₁ ++ runLengthEncode l₂ := by
  induction l₁ with
  | nil => simp
  | cons x t ih => cases t with
    | nil => cases l₂ with
      | nil => simp
      | cons _ _ => exact runLengthEncode_cons_of_head?_ne (by simp [Ne.symm (h x _ rfl rfl)])
    | cons z t' =>
      have ih' := ih fun a b ha hb ↦ h a b (by simpa using ha) hb
      cases hr : runLengthEncode (z :: t') with
      | nil => exact absurd (runLengthEncode_eq_nil_iff.mp hr) (by simp)
      | cons q _ =>
        rcases q with ⟨b, c⟩
        rw [List.cons_append, runLengthEncode_cons_cons (by rw [ih', hr]; rfl),
          runLengthEncode_cons_cons hr]; split_ifs <;> simp

/-- Appending `a` distinct from the last element of `l` appends `(a, 1)` to `runLengthEncode l`. -/
theorem runLengthEncode_concat_of_ne {l : List α} {a : α} (h : l.getLast? ≠ some a) :
    runLengthEncode (l ++ [a]) = runLengthEncode l ++ [(a, 1)] :=
  runLengthEncode_append_of_ne fun _ _ hx hy ↦ by
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy; exact fun heq ↦ h (hx ▸ heq ▸ rfl)

/-- Appending `g` copies of `a` to `l` ending in `a` increments the final run length by `g`. -/
theorem runLengthEncode_append_replicate_self {l : List α} {g : ℕ} {a : α}
    (h : l.getLast? = some a) :
    ∃ pre c, 1 ≤ c ∧ runLengthEncode l = pre ++ [(a, c)] ∧
      runLengthEncode (l ++ List.replicate g a) = pre ++ [(a, c + g)] := by
  induction l with
  | nil => simp at h
  | cons x t ih => cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
      exact ⟨[], 1, le_rfl, rfl, by
        simpa [List.replicate_succ, Nat.add_comm] using runLengthEncode_replicate_succ g x⟩
    | cons z t' =>
      obtain ⟨pre, c, hc, h1, h2⟩ := ih (by simpa using h)
      cases pre with
      | nil =>
        simp only [List.nil_append] at h1 h2
        rw [List.cons_append, runLengthEncode_cons_cons h2, runLengthEncode_cons_cons h1]
        split_ifs with hxa
        · subst hxa; exact ⟨[], c + 1, by omega, rfl, by simp [Nat.add_assoc, Nat.add_comm]⟩
        · exact ⟨[(x, 1)], c, hc, rfl, rfl⟩
      | cons p pre' =>
        rcases p with ⟨b, d⟩
        have h1' : runLengthEncode (z :: t') = (b, d) :: (pre' ++ [(a, c)]) := by simpa using h1
        have h2' : runLengthEncode ((z :: t') ++ List.replicate g a) =
            (b, d) :: (pre' ++ [(a, c + g)]) := by simpa using h2
        rw [List.cons_append, runLengthEncode_cons_cons h2', runLengthEncode_cons_cons h1']
        split_ifs
        · exact ⟨(x, d + 1) :: pre', c, hc, rfl, rfl⟩
        · exact ⟨(x, 1) :: (b, d) :: pre', c, hc, rfl, rfl⟩

/-- Appending `a` to `l` ending in `a` increments the final run length by `1`. -/
theorem runLengthEncode_concat_self {l : List α} {a : α} (h : l.getLast? = some a) :
    ∃ pre c, 1 ≤ c ∧ runLengthEncode l = pre ++ [(a, c)] ∧
      runLengthEncode (l ++ [a]) = pre ++ [(a, c + 1)] := by
  simpa using runLengthEncode_append_replicate_self (g := 1) h

@[simp] theorem dropLast_runLengthEncode_concat_of_getLast? {l : List α} {a : α}
    (h : l.getLast? = some a) :
    (runLengthEncode (l ++ [a])).dropLast = (runLengthEncode l).dropLast := by
  obtain ⟨pre, c, _, h1, h2⟩ := runLengthEncode_concat_self h; simp [h1, h2]

/-- Appending `g ≥ 1` copies of `a` to `l` not ending in `a` appends `(a, g)`. -/
theorem runLengthEncode_append_replicate_of_ne {l : List α} {g : ℕ} {a : α} (hg : 1 ≤ g)
    (h : l.getLast? ≠ some a) :
    runLengthEncode (l ++ List.replicate g a) = runLengthEncode l ++ [(a, g)] := by
  rw [runLengthEncode_append_of_ne, runLengthEncode_replicate_pos hg]
  intro _ _ hx hy; obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hg
  simp only [List.replicate_succ, List.head?_cons, Option.some.injEq] at hy
  subst hy; exact fun heq ↦ h (hx ▸ heq ▸ rfl)

/-- Dropping the last run after appending `g ≥ 1` copies of `a` to `l` not ending in `a`. -/
theorem dropLast_runLengthEncode_append_replicate_of_ne {l : List α} {g : ℕ} {a : α}
    (hg : 1 ≤ g) (h : l.getLast? ≠ some a) :
    (runLengthEncode (l ++ List.replicate g a)).dropLast = runLengthEncode l := by
  rw [runLengthEncode_append_replicate_of_ne hg h, List.dropLast_concat]

/-- Dropping the last run after appending `g` copies of `a` to `l` ending in `a`. -/
theorem dropLast_runLengthEncode_append_replicate_of_getLast? {l : List α} {g : ℕ} {a : α}
    (h : l.getLast? = some a) :
    (runLengthEncode (l ++ List.replicate g a)).dropLast = (runLengthEncode l).dropLast := by
  obtain ⟨pre, c, _, h1, h2⟩ := runLengthEncode_append_replicate_self (g := g) h; simp [h1, h2]

/-- Dropping the last run after prepending `g ≥ 1` copies of `a` to nonempty `r`. -/
theorem dropLast_runLengthEncode_replicate_append_of_ne {g : ℕ} (hg : 1 ≤ g) (a : α)
    {r : List α} (hr : r.head? ≠ some a) (hne : r ≠ []) :
    (runLengthEncode (List.replicate g a ++ r)).dropLast =
      (a, g) :: (runLengthEncode r).dropLast := by
  rw [runLengthEncode_replicate_append hg a hr]
  exact List.dropLast_cons_of_ne_nil (runLengthEncode_ne_nil_of_ne_nil hne)

/-- Any list `l` with `l.head? = some a` splits at its leading run of `a`. -/
lemma exists_prefix_replicate_of_head? {α : Type*} {l : List α} {a : α} (h : l.head? = some a) :
    ∃ g rest, 1 ≤ g ∧ rest.head? ≠ some a ∧ l = List.replicate g a ++ rest := by
  classical
  induction l with
  | nil => simp at h
  | cons x t ih =>
    simp only [List.head?_cons, Option.some.injEq] at h; subst h
    by_cases ht : t.head? = some x
    · obtain ⟨g, rest, hg, hr, rfl⟩ := ih ht
      exact ⟨g + 1, rest, by omega, hr, by simp [List.replicate_succ]⟩
    · exact ⟨1, t, le_rfl, ht, by simp⟩

/-- Any list `l` with `l.getLast? = some a` splits at its trailing run of `a`. -/
lemma exists_suffix_replicate_of_getLast? {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) :
    ∃ pre g, 1 ≤ g ∧ pre.getLast? ≠ some a ∧ l = pre ++ List.replicate g a := by
  classical
  obtain ⟨g, rest, hg, hr, hd⟩ :=
    exists_prefix_replicate_of_head? (l := l.reverse) (by simpa [List.head?_reverse] using h)
  have hd' := congrArg List.reverse hd
  exact ⟨rest.reverse, g, hg, by simpa [List.getLast?_reverse] using hr,
    by simpa [List.reverse_replicate] using hd'⟩

/-- Applying an injective map `f` commutes with `runLengthEncode`. -/
theorem runLengthEncode_map_of_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) :
    runLengthEncode (l.map f) = (runLengthEncode l).map (fun p ↦ (f p.1, p.2)) := by
  induction l with
  | nil => simp
  | cons a t ih => cases hr : runLengthEncode t with
    | nil => simp [runLengthEncode_eq_nil_iff.mp hr]
    | cons q _ =>
      rcases q with ⟨b, c⟩; rw [List.map_cons]
      rw [runLengthEncode_cons_cons (by rw [ih, hr]; rfl), runLengthEncode_cons_cons hr]
      simp only [hf.eq_iff]; split_ifs <;> rfl

end RunLengthEncode

/-! ### Generic list and adjacency helpers -/

section Helpers

/-- If `1 ≤ f a` for all `a`, then `l.length ≤ (l.map f).sum`. -/
lemma length_le_sum_map {α : Type*} (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) (l : List α) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a _ ih => have := hf a; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- If `1 ≤ f a` for all `a`, then `(l.map f).sum = 0` iff `l = []`. -/
lemma map_val_sum_eq_zero_iff {α : Type*} (f : α → ℕ) (hf : ∀ a, 1 ≤ f a)
    {l : List α} : (l.map f).sum = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a _ =>
    have := hf a; simp only [List.map_cons, List.sum_cons, List.cons_ne_nil, iff_false]; omega

/-- Predicate asserting that every adjacent pair `(a, b)` in `l` satisfies `R a b`. -/
def noAdjPair {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True | [_] => True | a :: b :: t => R a b ∧ noAdjPair R (b :: t)

lemma noAdjPair_def {α : Type*} (R : α → α → Prop) (l : List α) :
    noAdjPair R l ↔ match l with
      | [] => True
      | [_] => True
      | a :: b :: t => R a b ∧ noAdjPair R (b :: t) := by
  cases l with
  | nil => rfl
  | cons _ t => cases t <;> rfl

@[simp] lemma noAdjPair_nil {α : Type*} (R : α → α → Prop) : noAdjPair R [] := trivial

@[simp] lemma noAdjPair_singleton {α : Type*} (R : α → α → Prop) (a : α) :
    noAdjPair R [a] := trivial

@[simp] lemma noAdjPair_cons_cons {α : Type*} (R : α → α → Prop) (a b : α) (t : List α) :
    noAdjPair R (a :: b :: t) ↔ R a b ∧ noAdjPair R (b :: t) := Iff.rfl

/-- Index-based characterization of `noAdjPair`. -/
lemma noAdjPair_iff_forall_idx {α : Type*} (R : α → α → Prop) (l : List α) :
    noAdjPair R l ↔ ∀ i (hi : i + 1 < l.length), R l[i] l[i + 1] := by
  induction l with
  | nil => simp
  | cons _ t ih => cases t with
    | nil => simp
    | cons _ _ =>
      rw [noAdjPair_cons_cons, ih]
      refine ⟨fun ⟨hab, ht⟩ i hi ↦ ?_, fun h ↦ ⟨h 0 (by simp), fun j hj ↦ ?_⟩⟩
      · cases i with | zero => exact hab | succ j => exact ht j (Nat.lt_of_succ_lt_succ hi)
      · exact h (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)

/-- Append characterization of `noAdjPair`. -/
lemma noAdjPair_append_iff {α : Type*} (R : α → α → Prop) (l₁ l₂ : List α) :
    noAdjPair R (l₁ ++ l₂) ↔ noAdjPair R l₁ ∧ noAdjPair R l₂ ∧
      ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b := by
  induction l₁ with
  | nil => simp
  | cons _ t ih => cases t with
    | nil => cases l₂ with | nil => simp | cons _ _ => simp; tauto
    | cons _ _ =>
      simp only [List.cons_append, noAdjPair_cons_cons, List.getLast?_cons_cons] at ih ⊢
      rw [ih]; tauto

/-- A constant list `List.replicate g a` satisfies `noAdjPair R` whenever `R a a`. -/
lemma noAdjPair_replicate {α : Type*} {R : α → α → Prop}
    (hR : ∀ a, R a a) (g : ℕ) (a : α) : noAdjPair R (List.replicate g a) := by
  rw [noAdjPair_iff_forall_idx]; intro i hi; simp only [List.length_replicate] at hi; simp [hR a]

/-- Every element `p ∈ l` belongs to `l.dropLast` or is `l.getLast?`. -/
lemma mem_dropLast_or_eq_getLast? {α : Type*} {l : List α} {p : α} (hp : p ∈ l) :
    p ∈ l.dropLast ∨ l.getLast? = some p := by
  induction l using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton _ _ _ =>
    rcases List.mem_append.mp hp with h' | h'
    · exact Or.inl (by simpa [List.dropLast_concat] using h')
    · simp only [List.mem_singleton] at h'; subst h'; exact Or.inr (by simp)

/-- Appending a single element preserves membership in `(runLengthEncode l).dropLast`. -/
lemma dropLast_runLengthEncode_subset_of_append_singleton {α : Type*} [DecidableEq α]
    (l : List α) (a : α) :
    ∀ p ∈ (runLengthEncode l).dropLast, p ∈ (runLengthEncode (l ++ [a])).dropLast := by
  by_cases h : l.getLast? = some a
  · rw [dropLast_runLengthEncode_concat_of_getLast? h]; exact fun _ hp ↦ hp
  · rw [runLengthEncode_concat_of_ne h, List.dropLast_concat]
    exact fun _ hp ↦ List.mem_of_mem_dropLast hp

end Helpers

end Papers.arxiv_2512_12354

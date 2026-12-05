module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Bariffi, Antonia Wachter-Zeh, Eitan
   Yaakobi, "Sequence Reconstruction over Coloring Channels for Protein Identification",
   arXiv:2508.02229 (v1), https://arxiv.org/abs/2508.02229v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02229.Defs

import Mathlib.Data.Sym.Card

/-!
# Output Set Cardinality for Two Distinct `(q - 1)`-Colorings

Formalization of Proposition 1 from Section III
(`Sections/InfoRate_colorings.tex`) of Jessica Bariffi, Antonia Wachter-Zeh, and Eitan Yaakobi,
*Sequence Reconstruction over Coloring Channels for Protein Identification* (`arXiv:2508.02229v1`).

## Main declarations

- `Papers.arxiv_2508_02229.twoColoringProfile`,
  `Papers.arxiv_2508_02229.isColoringProfile_twoColoringProfile_iff`: the length-`2` coloring
  profile formed by two colorings $I_1, I_2 \subseteq \mathcal{A}_q$ and its characterization.
- `Papers.arxiv_2508_02229.card_outputSet_two_sub_one`,
  `card_outputSet_two_sub_one_profile`: Proposition 1, proving that for any two distinct $(q -
  1)$-colorings
  $I_1, I_2 \in \mathcal{I}(q, q - 1)$,
  $$|\mathcal{S}_q^{(n)}(I_1, I_2)| = \sum_{i=0}^n \sum_{j=0}^{n-i}
    \binom{n-i}{j}\binom{n-j}{i}(q-2)^{n-i-j}.$$

## Source correspondence

- `Sections/InfoRate_colorings.tex`:
  - Proposition 1 (, lines 22–43): `twoColoringProfile`,
    `isColoringProfile_twoColoringProfile_iff`, `card_outputSet_two_sub_one`,
    `card_outputSet_two_sub_one_profile`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02229

section TwoColoringProfileDefs

/-- The length-`2` coloring profile `(I₁, I₂)` formed by two subsets `I₁, I₂ ⊆ Fin q`. -/
def twoColoringProfile {q : ℕ} (I₁ I₂ : Finset (Fin q)) : Fin 2 → Finset (Fin q) :=
  ![I₁, I₂]

/-- Definitional unfolding of `twoColoringProfile`. -/
lemma twoColoringProfile_def {q : ℕ} (I₁ I₂ : Finset (Fin q)) :
    twoColoringProfile I₁ I₂ = ![I₁, I₂] :=
  rfl

/-- First coloring of `twoColoringProfile`. -/
@[simp, grind =]
lemma twoColoringProfile_zero {q : ℕ} (I₁ I₂ : Finset (Fin q)) :
    twoColoringProfile I₁ I₂ 0 = I₁ :=
  rfl

/-- Second coloring of `twoColoringProfile`. -/
@[simp, grind =]
lemma twoColoringProfile_one {q : ℕ} (I₁ I₂ : Finset (Fin q)) :
    twoColoringProfile I₁ I₂ 1 = I₂ :=
  rfl

/-- `twoColoringProfile I₁ I₂` is a `c`-coloring profile if and only if `I₁ ≠ I₂` and both sets
have cardinality `c`. -/
theorem isColoringProfile_twoColoringProfile_iff {q c : ℕ} {I₁ I₂ : Finset (Fin q)} :
    IsColoringProfile c (twoColoringProfile I₁ I₂) ↔ I₁ ≠ I₂ ∧ I₁.card = c ∧ I₂.card = c := by
  constructor
  · rintro ⟨hinj, hcard⟩
    refine ⟨fun h ↦ ?_, hcard 0, hcard 1⟩
    have h01 : (0 : Fin 2) = 1 := hinj h
    exact absurd (congrArg Fin.val h01) (by omega)
  · rintro ⟨hne, hc₁, hc₂⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp [hc₁, hc₂]

end TwoColoringProfileDefs

section RunInterleavingHelpers

/-- Helper: interleave `r u` copies of `a` before each symbol `w u` (`u : Fin m`) and `r m`
copies of `a` at the end. -/
private def interleaveRuns {q : ℕ} (a : Fin q) :
    ∀ (m : ℕ), (Fin (m + 1) → ℕ) → (Fin m → Fin q) → List (Fin q)
  | 0, r, _ => List.replicate (r 0) a
  | m + 1, r, w =>
    List.replicate (r 0) a ++ w 0 :: interleaveRuns a m (fun u ↦ r u.succ) (fun u ↦ w u.succ)

/-- Helper: `interleaveRuns a m r w` has length `(∑ u : Fin (m + 1), r u) + m`. -/
private lemma length_interleaveRuns {q : ℕ} (a : Fin q) :
    ∀ (m : ℕ) (r : Fin (m + 1) → ℕ) (w : Fin m → Fin q),
      (interleaveRuns a m r w).length = (∑ u : Fin (m + 1), r u) + m
  | 0, r, _ => by simp [interleaveRuns]
  | m + 1, r, w => by
    simp only [interleaveRuns, List.length_append, List.length_replicate, List.length_cons]
    rw [Fin.sum_univ_succ (n := m + 1), length_interleaveRuns a m]
    omega

/-- Helper: deleting all occurrences of `a` from `interleaveRuns a m r w` recovers `List.ofFn w`
whenever `∀ u, w u ≠ a`. -/
private lemma filter_ne_interleaveRuns {q : ℕ} (a : Fin q) :
    ∀ (m : ℕ) (r : Fin (m + 1) → ℕ) (w : Fin m → Fin q),
      (∀ u : Fin m, w u ≠ a) →
      (interleaveRuns a m r w).filter (fun x ↦ decide (x ≠ a)) = List.ofFn w
  | 0, r, w, _ => by
    simp only [interleaveRuns, List.ofFn_zero]
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    simp
  | m + 1, r, w, hw => by
    have h0 : w 0 ≠ a := hw 0
    simp only [interleaveRuns, List.filter_append, List.filter_cons, ne_eq, h0, not_false_eq_true,
      decide_true, ↓reduceIte, List.ofFn_succ]
    have hnil : (List.replicate (r 0) a).filter (fun x ↦ decide (x ≠ a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [(List.mem_replicate.mp hx).2]
      simp
    rw [hnil, List.nil_append, filter_ne_interleaveRuns a m _ _ (fun u ↦ hw u.succ)]

/-- Helper: if `List.replicate k₁ a ++ r₁ :: s₁ = List.replicate k₂ a ++ r₂ :: s₂` with `r₁ ≠ a`
and `r₂ ≠ a`, then `k₁ = k₂`, `r₁ = r₂`, and `s₁ = s₂`. -/
private lemma replicate_append_cons_inj {q : ℕ} {a r₁ r₂ : Fin q} (hr₁ : r₁ ≠ a) (hr₂ : r₂ ≠ a) :
    ∀ (k₁ k₂ : ℕ) (s₁ s₂ : List (Fin q)),
      List.replicate k₁ a ++ r₁ :: s₁ = List.replicate k₂ a ++ r₂ :: s₂ →
      k₁ = k₂ ∧ r₁ = r₂ ∧ s₁ = s₂
  | 0, 0, s₁, s₂, heq => by
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
    exact ⟨rfl, heq.1, heq.2⟩
  | 0, k₂ + 1, s₁, s₂, heq => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at heq
    exact False.elim (hr₁ heq.1)
  | k₁ + 1, 0, s₁, s₂, heq => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at heq
    exact False.elim (hr₂ heq.1.symm)
  | k₁ + 1, k₂ + 1, s₁, s₂, heq => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
    obtain ⟨hk, hr, hs⟩ := replicate_append_cons_inj hr₁ hr₂ k₁ k₂ s₁ s₂ heq
    exact ⟨by omega, hr, hs⟩

/-- Helper: `interleaveRuns a m` is injective on pairs `(r, w)` whenever `∀ u, w u ≠ a`. -/
private lemma interleaveRuns_injective {q : ℕ} (a : Fin q) :
    ∀ (m : ℕ) {r₁ r₂ : Fin (m + 1) → ℕ} {w₁ w₂ : Fin m → Fin q},
      (∀ u : Fin m, w₁ u ≠ a) → (∀ u : Fin m, w₂ u ≠ a) →
      interleaveRuns a m r₁ w₁ = interleaveRuns a m r₂ w₂ → r₁ = r₂ ∧ w₁ = w₂
  | 0, r₁, r₂, w₁, w₂, _, _, heq => by
    simp only [interleaveRuns] at heq
    have hr0 : r₁ 0 = r₂ 0 := by
      have := congrArg List.length heq
      simpa using this
    refine ⟨funext fun u ↦ ?_, funext fun u ↦ Fin.elim0 u⟩
    fin_cases u
    exact hr0
  | m + 1, r₁, r₂, w₁, w₂, hw₁, hw₂, heq => by
    simp only [interleaveRuns] at heq
    obtain ⟨hr0, hw0, htail⟩ :=
      replicate_append_cons_inj (hw₁ 0) (hw₂ 0) (r₁ 0) (r₂ 0) _ _ heq
    obtain ⟨hr_succ, hw_succ⟩ := interleaveRuns_injective a m
      (fun u ↦ hw₁ u.succ) (fun u ↦ hw₂ u.succ) htail
    refine ⟨funext fun u ↦ ?_, funext fun u ↦ ?_⟩
    · refine Fin.cases hr0 ?_ u
      intro k
      exact congrFun hr_succ k
    · refine Fin.cases hw0 ?_ u
      intro k
      exact congrFun hw_succ k

/-- Helper: split a list `L` along its first symbol not equal to `a`. -/
private lemma split_first_ne {q : ℕ} (a r : Fin q) (ws : List (Fin q)) :
    ∀ (L : List (Fin q)),
      L.filter (fun x ↦ decide (x ≠ a)) = r :: ws →
      ∃ (k : ℕ) (L' : List (Fin q)),
        L = List.replicate k a ++ r :: L' ∧
        L'.filter (fun x ↦ decide (x ≠ a)) = ws
  | [], hfilt => by simp at hfilt
  | b :: bs, hfilt => by
    by_cases hba : b = a
    · simp only [List.filter_cons, ne_eq, hba, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hfilt
      obtain ⟨k, L', hbs, hws⟩ := split_first_ne a r ws bs hfilt
      refine ⟨k + 1, L', ?_, hws⟩
      rw [hbs, hba, List.replicate_succ, List.cons_append]
    · simp only [List.filter_cons, ne_eq, hba, not_false_eq_true, decide_true, ↓reduceIte,
        List.cons.injEq] at hfilt
      refine ⟨0, bs, ?_, hfilt.2⟩
      simp [hfilt.1]

/-- Helper: any list `L : List (Fin q)` whose `a`-deleted filter equals `List.ofFn w` arises as
`interleaveRuns a m r w` for some run-length vector `r : Fin (m + 1) → ℕ`. -/
private lemma exists_runs_interleaveRuns_eq {q : ℕ} (a : Fin q) :
    ∀ (m : ℕ) (w : Fin m → Fin q) (L : List (Fin q)),
      L.filter (fun x ↦ decide (x ≠ a)) = List.ofFn w →
      ∃ r : Fin (m + 1) → ℕ, interleaveRuns a m r w = L
  | 0, w, L, hfilt => by
    simp only [List.ofFn_zero] at hfilt
    have hall : ∀ x ∈ L, x = a := by
      intro x hx
      by_contra hne
      have hmem : x ∈ L.filter (fun y ↦ decide (y ≠ a)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true hne⟩
      rw [hfilt] at hmem
      exact List.not_mem_nil hmem
    have hrep : ∀ M : List (Fin q), (∀ x ∈ M, x = a) → List.replicate M.length a = M := by
      intro M
      induction M with
      | nil => intro _; rfl
      | cons b bs ih =>
        intro hallM
        rw [List.length_cons, List.replicate_succ, hallM b List.mem_cons_self,
          ih (fun x hx ↦ hallM x (List.mem_cons_of_mem b hx))]
    exact ⟨fun _ ↦ L.length, hrep L hall⟩
  | m + 1, w, L, hfilt => by
    rw [List.ofFn_succ] at hfilt
    obtain ⟨k, L', hL_eq, hL'_filt⟩ := split_first_ne a (w 0) _ L hfilt
    obtain ⟨r', hr'⟩ := exists_runs_interleaveRuns_eq a m (fun u ↦ w u.succ) L' hL'_filt
    refine ⟨Fin.cons k r', ?_⟩
    simp only [interleaveRuns, Fin.cons_zero, Fin.cons_succ, hr', hL_eq]

/-- Helper: the sum of multiplicities `k.1.count u` over `u : Fin s` for `k : Sym (Fin s) j`
equals `j`. -/
private lemma sum_count_sym_runs {s j : ℕ} (k : Sym (Fin s) j) :
    ∑ u : Fin s, k.1.count u = j := by
  have hsum : ∀ m : Multiset (Fin s), ∑ u : Fin s, m.count u = m.card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a ms ih =>
      simp only [Multiset.count_cons, Finset.sum_add_distrib, ih]
      have h1 : (∑ u : Fin s, if a = u then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro u _ hune
          simp [Ne.symm hune]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))
      rw [Multiset.card_cons]
      have h1' : (∑ u : Fin s, if u = a then 1 else 0) = 1 := by
        simp [eq_comm]
      rw [h1']
  exact (hsum k.1).trans k.2

/-- Helper: splitting a list by equality vs inequality with `b` preserves total length. -/
private lemma length_filter_eq_add_ne {q : ℕ} (b : Fin q) (L : List (Fin q)) :
    (L.filter (fun x ↦ decide (x = b))).length +
      (L.filter (fun x ↦ decide (x ≠ b))).length = L.length := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    rw [List.filter_cons, List.filter_cons]
    split_ifs with h1 h2 <;> simp_all [List.length_cons] <;> omega

end RunInterleavingHelpers

section TwoSubOneCount

/-- Helper: inductive realization of any pair of lists `(L₁, L₂)` over `Finset.univ.erase a₁` and
`Finset.univ.erase a₂` (`a₁ ≠ a₂`) whose common residual subsequence `L₁.filter (· ≠ a₂)` equals
`L₂.filter (· ≠ a₁)` by a word of length `L₁.length + L₂.length - (L₁.filter (· ≠ a₂)).length`. -/
private theorem exists_word_of_compatible_pair {q : ℕ} {a₁ a₂ : Fin q} (ha : a₁ ≠ a₂) :
    ∀ (w L₁ L₂ : List (Fin q)),
      (∀ x ∈ L₁, x ≠ a₁) →
      (∀ x ∈ L₂, x ≠ a₂) →
      L₁.filter (fun x ↦ decide (x ≠ a₂)) = w →
      L₂.filter (fun x ↦ decide (x ≠ a₁)) = w →
      ∃ M : List (Fin q),
        M.length + w.length = L₁.length + L₂.length ∧
        M.filter (fun x ↦ decide (x ≠ a₁)) = L₁ ∧
        M.filter (fun x ↦ decide (x ≠ a₂)) = L₂
  | [], L₁, L₂, _, _, hw₁, hw₂ => by
    have h1 : ∀ x ∈ L₁, x = a₂ := by
      intro x hx
      by_contra hne
      have hmem : x ∈ L₁.filter (fun y ↦ decide (y ≠ a₂)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true hne⟩
      rw [hw₁] at hmem
      exact List.not_mem_nil hmem
    have h2 : ∀ x ∈ L₂, x = a₁ := by
      intro x hx
      by_contra hne
      have hmem : x ∈ L₂.filter (fun y ↦ decide (y ≠ a₁)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true hne⟩
      rw [hw₂] at hmem
      exact List.not_mem_nil hmem
    have hrep_of : ∀ (c : Fin q) (M : List (Fin q)),
        (∀ x ∈ M, x = c) → List.replicate M.length c = M := by
      intro c M
      induction M with
      | nil => intro _; rfl
      | cons b bs ih =>
        intro hallM
        rw [List.length_cons, List.replicate_succ, hallM b List.mem_cons_self,
          ih (fun x hx ↦ hallM x (List.mem_cons_of_mem b hx))]
    have hL₁_rep := hrep_of a₂ L₁ h1
    have hL₂_rep := hrep_of a₁ L₂ h2
    refine ⟨List.replicate L₂.length a₁ ++ List.replicate L₁.length a₂, ?_, ?_, ?_⟩
    · simp [Nat.add_comm]
    · rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun x hx ↦ by
        rw [(List.mem_replicate.mp hx).2]; simp), List.nil_append,
        List.filter_eq_self.mpr (fun x hx ↦ by
          rw [(List.mem_replicate.mp hx).2]; exact decide_eq_true ha.symm), hL₁_rep]
    · rw [List.filter_append, List.filter_eq_self.mpr (fun x hx ↦ by
        rw [(List.mem_replicate.mp hx).2]; exact decide_eq_true ha),
        List.filter_eq_nil_iff.mpr (fun x hx ↦ by
          rw [(List.mem_replicate.mp hx).2]; simp), List.append_nil, hL₂_rep]
  | r :: ws, L₁, L₂, hL₁, hL₂, hw₁, hw₂ => by
    have hr_in_1 : r ∈ L₁.filter (fun x ↦ decide (x ≠ a₂)) := by
      rw [hw₁]
      exact List.mem_cons_self
    have hr_ne_a₂ : r ≠ a₂ := decide_eq_true_iff.mp (List.mem_filter.mp hr_in_1).2
    have hr_in_2 : r ∈ L₂.filter (fun x ↦ decide (x ≠ a₁)) := by
      rw [hw₂]
      exact List.mem_cons_self
    have hr_ne_a₁ : r ≠ a₁ := decide_eq_true_iff.mp (List.mem_filter.mp hr_in_2).2
    obtain ⟨k₁, L₁', hL₁_decomp, hw₁'⟩ := split_first_ne a₂ r ws L₁ hw₁
    obtain ⟨k₂, L₂', hL₂_decomp, hw₂'⟩ := split_first_ne a₁ r ws L₂ hw₂
    have hL₁'_mem : ∀ x ∈ L₁', x ≠ a₁ := fun x hx ↦
      hL₁ x (hL₁_decomp ▸ List.mem_append_right _ (List.mem_cons_of_mem r hx))
    have hL₂'_mem : ∀ x ∈ L₂', x ≠ a₂ := fun x hx ↦
      hL₂ x (hL₂_decomp ▸ List.mem_append_right _ (List.mem_cons_of_mem r hx))
    obtain ⟨M', hlen', hfilt₁', hfilt₂'⟩ :=
      exists_word_of_compatible_pair ha ws L₁' L₂' hL₁'_mem hL₂'_mem hw₁' hw₂'
    refine ⟨List.replicate k₂ a₁ ++ List.replicate k₁ a₂ ++ r :: M', ?_, ?_, ?_⟩
    · rw [hL₁_decomp, hL₂_decomp]
      simp only [List.length_append, List.length_replicate, List.length_cons] at hlen' ⊢
      omega
    · rw [hL₁_decomp]
      simp only [List.filter_append, List.filter_cons, ne_eq, decide_eq_true hr_ne_a₁, ↓reduceIte,
        hfilt₁']
      rw [List.filter_eq_nil_iff.mpr (fun x hx ↦ by rw [(List.mem_replicate.mp hx).2]; simp),
        List.filter_eq_self.mpr (fun x hx ↦ by
          rw [(List.mem_replicate.mp hx).2]; exact decide_eq_true ha.symm),
        List.nil_append]
    · rw [hL₂_decomp]
      simp only [List.filter_append, List.filter_cons, ne_eq, decide_eq_true hr_ne_a₂, ↓reduceIte,
        hfilt₂']
      rw [List.filter_eq_self.mpr (fun x hx ↦ by
          rw [(List.mem_replicate.mp hx).2]; exact decide_eq_true ha),
        List.filter_eq_nil_iff.mpr (fun x hx ↦ by rw [(List.mem_replicate.mp hx).2]; simp),
        List.append_nil]

/-- Helper: combinatorial `(i, j)`-slice of output pairs for two omitted symbols `a₁ ≠ a₂`. -/
private noncomputable def twoColoringSlice {q : ℕ} (a₁ a₂ : Fin q) (n i j : ℕ) :
    Finset (Fin 2 → List (Fin q)) :=
  let m := n - i - j
  let R : Finset (Fin q) := (Finset.univ.erase a₁).erase a₂
  (Finset.univ : Finset ((Sym (Fin (m + 1)) j × Sym (Fin (m + 1)) i) × (Fin m → R))).image
    fun p ↦
      ![interleaveRuns a₂ m (fun u ↦ p.1.1.1.count u) (fun u ↦ (p.2 u).1),
        interleaveRuns a₁ m (fun u ↦ p.1.2.1.count u) (fun u ↦ (p.2 u).1)]

/-- Helper: membership characterization for `twoColoringSlice a₁ a₂ n i j` when `i ≤ n` and
`j ≤ n - i`. -/
private lemma mem_twoColoringSlice_iff {q : ℕ} {a₁ a₂ : Fin q} (ha : a₁ ≠ a₂)
    {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n - i) (y : Fin 2 → List (Fin q)) :
    y ∈ twoColoringSlice a₁ a₂ n i j ↔
      (∀ x ∈ y 0, x ≠ a₁) ∧ (∀ x ∈ y 1, x ≠ a₂) ∧
      (y 0).length = n - i ∧ (y 1).length = n - j ∧
      ((y 0).filter (fun x ↦ decide (x ≠ a₂))).length = n - i - j ∧
      (y 0).filter (fun x ↦ decide (x ≠ a₂)) = (y 1).filter (fun x ↦ decide (x ≠ a₁)) := by
  classical
  let m := n - i - j
  let R : Finset (Fin q) := (Finset.univ.erase a₁).erase a₂
  simp only [twoColoringSlice, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨k₁, k₂⟩, w⟩, rfl⟩
    have hw_ne₁ : ∀ u : Fin m, (w u).1 ≠ a₁ := fun u ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (w u).2).2).1
    have hw_ne₂ : ∀ u : Fin m, (w u).1 ≠ a₂ := fun u ↦
      (Finset.mem_erase.mp (w u).2).1
    have hfilt₁ := filter_ne_interleaveRuns a₂ m (fun u ↦ k₁.1.count u) (fun u ↦ (w u).1) hw_ne₂
    have hfilt₂ := filter_ne_interleaveRuns a₁ m (fun u ↦ k₂.1.count u) (fun u ↦ (w u).1) hw_ne₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a₂
      · exact hxa ▸ ha.symm
      · have hmem : x ∈ (interleaveRuns a₂ m (fun u ↦ k₁.1.count u) (fun u ↦ (w u).1)).filter
            (fun z ↦ decide (z ≠ a₂)) :=
          List.mem_filter.mpr ⟨hx, decide_eq_true hxa⟩
        rw [hfilt₁] at hmem
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hmem
        exact hw_ne₁ u
    · intro x hx
      by_cases hxa : x = a₁
      · exact hxa ▸ ha
      · have hmem : x ∈ (interleaveRuns a₁ m (fun u ↦ k₂.1.count u) (fun u ↦ (w u).1)).filter
            (fun z ↦ decide (z ≠ a₁)) :=
          List.mem_filter.mpr ⟨hx, decide_eq_true hxa⟩
        rw [hfilt₂] at hmem
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hmem
        exact hw_ne₂ u
    · change (interleaveRuns a₂ m (fun u ↦ k₁.1.count u) (fun u ↦ (w u).1)).length = n - i
      rw [length_interleaveRuns, sum_count_sym_runs]
      omega
    · change (interleaveRuns a₁ m (fun u ↦ k₂.1.count u) (fun u ↦ (w u).1)).length = n - j
      rw [length_interleaveRuns, sum_count_sym_runs]
      omega
    · change ((interleaveRuns a₂ m (fun u ↦ k₁.1.count u) (fun u ↦ (w u).1)).filter
          (fun x ↦ decide (x ≠ a₂))).length = n - i - j
      rw [hfilt₁, List.length_ofFn]
    · change (interleaveRuns a₂ m (fun u ↦ k₁.1.count u) (fun u ↦ (w u).1)).filter
          (fun x ↦ decide (x ≠ a₂)) =
        (interleaveRuns a₁ m (fun u ↦ k₂.1.count u) (fun u ↦ (w u).1)).filter
          (fun x ↦ decide (x ≠ a₁))
      rw [hfilt₁, hfilt₂]
  · rintro ⟨hy₀_ne₁, hy₁_ne₂, hy₀_len, hy₁_len, hw₀_len, hfilt_eq⟩
    let w₀ : List (Fin q) := (y 0).filter (fun x ↦ decide (x ≠ a₂))
    have hw₀_eq : w₀.length = m := hw₀_len
    have hw₀_R : ∀ x ∈ w₀, x ∈ R := by
      intro x hx
      obtain ⟨hx0, hxa₂⟩ := List.mem_filter.mp hx
      refine Finset.mem_erase.mpr ⟨decide_eq_true_iff.mp hxa₂,
        Finset.mem_erase.mpr ⟨hy₀_ne₁ x hx0, Finset.mem_univ x⟩⟩
    let w : Fin m → R := fun u ↦ ⟨w₀[u.1]'(by omega), hw₀_R _ (List.getElem_mem _)⟩
    have hofFn : List.ofFn (fun u : Fin m ↦ (w u).1) = w₀ := by
      apply List.ext_getElem (by simp [hw₀_eq])
      intro k hk1 hk2
      simp [w]
    obtain ⟨r₁, hr₁⟩ := exists_runs_interleaveRuns_eq a₂ m (fun u ↦ (w u).1) (y 0) hofFn.symm
    obtain ⟨r₂, hr₂⟩ := exists_runs_interleaveRuns_eq a₁ m (fun u ↦ (w u).1) (y 1)
      (hofFn.trans hfilt_eq).symm
    have hr₁_sum : ∑ u : Fin (m + 1), r₁ u = j := by
      have hlen := length_interleaveRuns a₂ m r₁ (fun u ↦ (w u).1)
      rw [hr₁, hy₀_len] at hlen
      omega
    have hr₂_sum : ∑ u : Fin (m + 1), r₂ u = i := by
      have hlen := length_interleaveRuns a₁ m r₂ (fun u ↦ (w u).1)
      rw [hr₂, hy₁_len] at hlen
      omega
    let k₁ : Sym (Fin (m + 1)) j :=
      ⟨∑ u : Fin (m + 1), Multiset.replicate (r₁ u) u, by simp [hr₁_sum]⟩
    let k₂ : Sym (Fin (m + 1)) i :=
      ⟨∑ u : Fin (m + 1), Multiset.replicate (r₂ u) u, by simp [hr₂_sum]⟩
    have hk₁_count : ∀ u : Fin (m + 1), k₁.1.count u = r₁ u := by
      intro u
      simp only [k₁, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hune
        rw [ite_eq_right (fun h ↦ False.elim (hune h))]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ u))
    have hk₂_count : ∀ u : Fin (m + 1), k₂.1.count u = r₂ u := by
      intro u
      simp only [k₂, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hune
        rw [ite_eq_right (fun h ↦ False.elim (hune h))]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ u))
    refine ⟨⟨⟨k₁, k₂⟩, w⟩, ?_⟩
    funext idx
    fin_cases idx
    · change interleaveRuns a₂ m (fun u ↦ k₁.1.count u) (fun u ↦ (w u).1) = y 0
      have hfun : (fun u ↦ k₁.1.count u) = r₁ := funext hk₁_count
      rw [hfun]
      exact hr₁
    · change interleaveRuns a₁ m (fun u ↦ k₂.1.count u) (fun u ↦ (w u).1) = y 1
      have hfun : (fun u ↦ k₂.1.count u) = r₂ := funext hk₂_count
      rw [hfun]
      exact hr₂

/-- Helper: `twoColoringSlice a₁ a₂ n i j` has cardinality
`(n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j)` whenever `i ≤ n` and `j ≤ n - i`. -/
private lemma card_twoColoringSlice {q : ℕ} {a₁ a₂ : Fin q} (ha : a₁ ≠ a₂)
    {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n - i) :
    (twoColoringSlice a₁ a₂ n i j).card =
      (n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j) := by
  classical
  let m := n - i - j
  let R : Finset (Fin q) := (Finset.univ.erase a₁).erase a₂
  let φ : ((Sym (Fin (m + 1)) j × Sym (Fin (m + 1)) i) × (Fin m → R)) →
      (Fin 2 → List (Fin q)) := fun p ↦
    ![interleaveRuns a₂ m (fun u ↦ p.1.1.1.count u) (fun u ↦ (p.2 u).1),
      interleaveRuns a₁ m (fun u ↦ p.1.2.1.count u) (fun u ↦ (p.2 u).1)]
  have hinj : Function.Injective φ := by
    rintro ⟨⟨k₁, k₂⟩, w₁⟩ ⟨⟨k₁', k₂'⟩, w₂⟩ heq
    have hw₁_ne₂ : ∀ u : Fin m, (w₁ u).1 ≠ a₂ := fun u ↦
      (Finset.mem_erase.mp (w₁ u).2).1
    have hw₂_ne₂ : ∀ u : Fin m, (w₂ u).1 ≠ a₂ := fun u ↦
      (Finset.mem_erase.mp (w₂ u).2).1
    have hw₁_ne₁ : ∀ u : Fin m, (w₁ u).1 ≠ a₁ := fun u ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (w₁ u).2).2).1
    have hw₂_ne₁ : ∀ u : Fin m, (w₂ u).1 ≠ a₁ := fun u ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (w₂ u).2).2).1
    have h0 : interleaveRuns a₂ m (fun u ↦ k₁.1.count u) (fun u ↦ (w₁ u).1) =
        interleaveRuns a₂ m (fun u ↦ k₁'.1.count u) (fun u ↦ (w₂ u).1) := by
      simpa [φ] using congrFun heq 0
    have h1 : interleaveRuns a₁ m (fun u ↦ k₂.1.count u) (fun u ↦ (w₁ u).1) =
        interleaveRuns a₁ m (fun u ↦ k₂'.1.count u) (fun u ↦ (w₂ u).1) := by
      simpa [φ] using congrFun heq 1
    obtain ⟨hr₁_eq, hw_eq⟩ := interleaveRuns_injective a₂ m hw₁_ne₂ hw₂_ne₂ h0
    obtain ⟨hr₂_eq, _⟩ := interleaveRuns_injective a₁ m hw₁_ne₁ hw₂_ne₁ h1
    have hk₁_eq : k₁ = k₁' :=
      Subtype.ext (Multiset.ext.mpr fun u ↦ congrFun hr₁_eq u)
    have hk₂_eq : k₂ = k₂' :=
      Subtype.ext (Multiset.ext.mpr fun u ↦ congrFun hr₂_eq u)
    have hw_sub : w₁ = w₂ := funext fun u ↦ Subtype.ext (congrFun hw_eq u)
    exact Prod.ext (Prod.ext hk₁_eq hk₂_eq) hw_sub
  rw [twoColoringSlice, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp only [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_coe]
  have hR : R.card = q - 2 := by
    simp only [R, Finset.card_erase_of_mem, Finset.mem_erase, ne_eq, ha.symm, not_false_eq_true,
      Finset.mem_univ, and_self, Finset.card_univ, Fintype.card_fin]
    omega
  have hc₁ : (m + 1 + j - 1).choose j = (n - i).choose j := by
    congr 1
    omega
  have hc₂ : (m + 1 + i - 1).choose i = (n - j).choose i := by
    congr 1
    omega
  rw [hR, hc₁, hc₂]

/-- Helper: slices for distinct `(i, j)` pairs are pairwise disjoint. -/
private lemma disjoint_twoColoringSlice {q : ℕ} {a₁ a₂ : Fin q} (ha : a₁ ≠ a₂) {n i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ ≤ n) (hj₁ : j₁ ≤ n - i₁) (hi₂ : i₂ ≤ n) (hj₂ : j₂ ≤ n - i₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (twoColoringSlice a₁ a₂ n i₁ j₁) (twoColoringSlice a₁ a₂ n i₂ j₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨_, _, hlen0₁, hlen1₁, _, _⟩ := (mem_twoColoringSlice_iff ha hi₁ hj₁ y).mp hy₁
  obtain ⟨_, _, hlen0₂, hlen1₂, _, _⟩ := (mem_twoColoringSlice_iff ha hi₂ hj₂ y).mp hy₂
  have hi_eq : i₁ = i₂ := by omega
  have hj_eq : j₁ = j₂ := by omega
  exact hne (Prod.ext hi_eq hj_eq)

/-- Helper: exact output set cardinality when `I₁ = Finset.univ.erase a₁` and
`I₂ = Finset.univ.erase a₂` with `a₁ ≠ a₂`. -/
private theorem card_outputSet_erase_pair {q n : ℕ} {a₁ a₂ : Fin q} (ha : a₁ ≠ a₂) :
    (outputSet q n (twoColoringProfile (Finset.univ.erase a₁) (Finset.univ.erase a₂))).card =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        (n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j) := by
  let S_idx := (Finset.range (n + 1)).sigma (fun i ↦ Finset.range (n - i + 1))
  have heq : outputSet q n (twoColoringProfile (Finset.univ.erase a₁) (Finset.univ.erase a₂)) =
      S_idx.biUnion (fun p ↦ twoColoringSlice a₁ a₂ n p.1 p.2) := by
    ext y
    rw [mem_outputSet_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, rfl⟩
      let L₁ := coloredSubseq (Finset.univ.erase a₁) x
      let L₂ := coloredSubseq (Finset.univ.erase a₂) x
      have hL₁_eq : L₁ = (List.ofFn x).filter (fun z ↦ decide (z ≠ a₁)) := by
        simp [L₁, coloredSubseq_def]
      have hL₂_eq : L₂ = (List.ofFn x).filter (fun z ↦ decide (z ≠ a₂)) := by
        simp [L₂, coloredSubseq_def]
      let i := n - L₁.length
      let j := n - L₂.length
      have hL₁_le : L₁.length ≤ n := length_coloredSubseq_le _ x
      have hL₂_le : L₂.length ≤ n := length_coloredSubseq_le _ x
      have hfilt_comm : L₁.filter (fun z ↦ decide (z ≠ a₂)) =
          L₂.filter (fun z ↦ decide (z ≠ a₁)) := by
        rw [hL₁_eq, hL₂_eq, List.filter_filter, List.filter_filter]
        congr 1
        funext z
        simp [Bool.and_comm]
      have hpart_len : ∀ M : List (Fin q),
          M.length + ((M.filter (fun z ↦ decide (z ≠ a₁))).filter
            (fun z ↦ decide (z ≠ a₂))).length =
            (M.filter (fun z ↦ decide (z ≠ a₁))).length +
              (M.filter (fun z ↦ decide (z ≠ a₂))).length := by
        intro M
        induction M with
        | nil => simp
        | cons b bs ih =>
          rw [List.filter_cons, List.filter_cons, List.length_cons]
          split_ifs with h1 h2
          · simp only [List.filter_cons, h2, ↓reduceIte, List.length_cons]
            omega
          · simp_all; omega
          · simp only [List.length_cons]
            omega
          · simp_all
      have hM_part := hpart_len (List.ofFn x)
      simp only [List.length_ofFn, ← hL₁_eq, ← hL₂_eq] at hM_part
      have hi : i ≤ n := Nat.sub_le n _
      have hj : j ≤ n - i := by omega
      refine ⟨⟨i, j⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, ?_⟩
      rw [mem_twoColoringSlice_iff ha hi hj]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        have hmem := (mem_coloredSubseq_iff.mp hz).2
        exact (Finset.mem_erase.mp hmem).1
      · intro z hz
        have hmem := (mem_coloredSubseq_iff.mp hz).2
        exact (Finset.mem_erase.mp hmem).1
      · simp only [twoColoringProfile_zero, profileSubseq_apply]
        change L₁.length = n - i
        omega
      · simp only [twoColoringProfile_one, profileSubseq_apply]
        change L₂.length = n - j
        omega
      · simp only [twoColoringProfile_zero, profileSubseq_apply]
        change (L₁.filter (fun z ↦ decide (z ≠ a₂))).length = n - i - j
        omega
      · simpa [twoColoringProfile_zero, twoColoringProfile_one, profileSubseq_apply] using
          hfilt_comm
    · rintro ⟨⟨i, j⟩, hp, hy⟩
      have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
      have hj : j ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
      obtain ⟨hy₀_ne₁, hy₁_ne₂, hy₀_len, hy₁_len, hw_len, hfilt_eq⟩ :=
        (mem_twoColoringSlice_iff ha hi hj y).mp hy
      let w := (y 0).filter (fun z ↦ decide (z ≠ a₂))
      obtain ⟨M, hMlen, hMfilt₁, hMfilt₂⟩ :=
        exists_word_of_compatible_pair ha w (y 0) (y 1) hy₀_ne₁ hy₁_ne₂ rfl hfilt_eq.symm
      have hMlen_eq : M.length = n := by
        have hw' : w.length = n - i - j := hw_len
        omega
      let x : Fin n → Fin q := fun k ↦ M.get (k.cast hMlen_eq.symm)
      refine ⟨x, ?_⟩
      have hofFn : List.ofFn x = M := by
        apply List.ext_getElem (by simp [hMlen_eq])
        intro m hm1 hm2
        simp [x]
      funext idx
      fin_cases idx
      · simp only [profileSubseq_apply, coloredSubseq_def, hofFn]
        convert hMfilt₁ using 2
        · funext z
          simp
        · rfl
      · simp only [profileSubseq_apply, coloredSubseq_def, hofFn]
        convert hMfilt₂ using 2
        · funext z
          simp
        · rfl
  rw [heq, Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne ↦
        disjoint_twoColoringSlice ha
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).1))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).2))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).1))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).2))
          (fun h ↦ hne (Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)))),
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  exact card_twoColoringSlice ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- For any two distinct `(q - 1)`-colorings `I₁, I₂` over `Fin q`,
$$|\mathcal{S}_q^{(n)}(I_1, I_2)| = \sum_{i=0}^n \sum_{j=0}^{n-i}
  \binom{n-i}{j}\binom{n-j}{i}(q-2)^{n-i-j}.$$ -/
theorem card_outputSet_two_sub_one {q n : ℕ} {I₁ I₂ : Finset (Fin q)}
    (hI₁ : I₁.card = q - 1) (hI₂ : I₂.card = q - 1) (hne : I₁ ≠ I₂) :
    (outputSet q n (twoColoringProfile I₁ I₂)).card =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        (n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j) := by
  have hq : 2 ≤ q := by
    by_contra hlt
    have hq1 : q ≤ 1 := by omega
    have hc1 : I₁.card = 0 := by omega
    have hc2 : I₂.card = 0 := by omega
    exact hne ((Finset.card_eq_zero.mp hc1).trans (Finset.card_eq_zero.mp hc2).symm)
  have hex_erase : ∀ J : Finset (Fin q), J.card = q - 1 → ∃ a : Fin q, J = Finset.univ.erase a := by
    intro J hJ
    have hcomp : (Finset.univ \ J).card = 1 := by
      rw [Finset.card_sdiff]
      simp [hJ]
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcomp
    refine ⟨a, ?_⟩
    ext x
    have hx := Finset.ext_iff.mp ha x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hx
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    tauto
  obtain ⟨a₁, rfl⟩ := hex_erase I₁ hI₁
  obtain ⟨a₂, rfl⟩ := hex_erase I₂ hI₂
  have ha : a₁ ≠ a₂ := fun h ↦ hne (by rw [h])
  exact card_outputSet_erase_pair ha

/-- For any `(q - 1)`-coloring profile `I : Fin 2 → Finset (Fin q)`,
$$|\mathcal{S}_q^{(n)}(\mathbf{I})| = \sum_{i=0}^n \sum_{j=0}^{n-i}
  \binom{n-i}{j}\binom{n-j}{i}(q-2)^{n-i-j}.$$ -/
theorem card_outputSet_two_sub_one_profile {q n : ℕ} {I : Fin 2 → Finset (Fin q)}
    (hI : IsColoringProfile (q - 1) I) :
    (outputSet q n I).card =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        (n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j) := by
  have heq : I = twoColoringProfile (I 0) (I 1) := by
    ext idx
    fin_cases idx <;> rfl
  obtain ⟨hne, hc₁, hc₂⟩ := isColoringProfile_twoColoringProfile_iff.mp (heq ▸ hI)
  rw [heq]
  exact card_outputSet_two_sub_one hc₁ hc₂ hne

/-- Concrete sanity check at `q = 3`, `I₁ = {0, 1}`, `I₂ = {1, 2}`, `n = 2`:
`|\mathcal{S}_3^{(2)}(I₁, I₂)| = 8`. -/
private theorem example_one_twoColoring_card_two :
    (outputSet 3 2 (twoColoringProfile ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)))).card =
      8 := by
  rw [card_outputSet_two_sub_one (by decide) (by decide) (by decide)]
  decide

end TwoSubOneCount

end Papers.arxiv_2508_02229

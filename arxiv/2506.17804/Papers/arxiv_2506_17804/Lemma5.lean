module

/-
Source paper attribution (adapted work):
- Title: Greedy Gossiping
- Author: Kada K. Williams (2025)
- Source: arXiv:2506.17804v1 (https://arxiv.org/abs/2506.17804v1)
- Copyright: Copyright © 2025 Kada K. Williams
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Warranty disclaimer: Licensed work is provided "as-is" without warranty of any kind
  (CC BY 4.0 §5).
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted from the source
  paper.
- Non-endorsement: The author and licensor do not endorse this adaptation or its use.
-/

public import Papers.arxiv_2506_17804.TreeComponents

/-!
# Section 2.5 (Part 2) — Disjoint Call Swaps and Lemma 5

This module formalizes Lemma 5 and its immediate consequences (`main.tex:113-125`) from Section 2.5
of Kada K. Williams, *Greedy Gossiping* (`arXiv:2506.17804v1`):

1. **Disjoint call swap operations (`main.tex:118-120`)**:
   - `Papers.arxiv_2506_17804.disjointSwapEquiv_append_left`,
     `Papers.arxiv_2506_17804.disjointSwapEquiv_append_right`,
     `Papers.arxiv_2506_17804.disjointSwapEquiv_swap`,
     `Papers.arxiv_2506_17804.disjointSwapEquiv_push_right`,
     `Papers.arxiv_2506_17804.disjointSwapEquiv_pull_left`: structural operations on
     `DisjointSwapEquiv`.
   - `Papers.arxiv_2506_17804.exists_disjointSwapEquiv_last_two_in_components`: moving the last
     edges of two distinct connected components of `pre` to the last two positions of `pre`.
2. **Lemma 5 (`main.tex:113-121`)**:
   - `Papers.arxiv_2506_17804.SuffixConnectedFrom`: predicate stating that in `e₁ :: suf`, every
     call in `suf` intersects at least one preceding call in `e₁ :: suf` (`main.tex:114-118`).
   - `Papers.arxiv_2506_17804.exists_disjointSwapEquiv_isolated_or_suffix_connected`: repaired
     **Lemma 5 (`main.tex:113-121`)**, with starting call $e_{n-2}$ as in `main.tex:118, 123`.
   - `Papers.arxiv_2506_17804.lemma5_literal_printed_counterexample`: counterexample on `Fin 5`
     showing that the literal printed starting index $e_{n-1}$ in `main.tex:114` fails at $i = 1$.
3. **Deduction $a_v \le n - 2$ or $b_v \le n - 2$ (`main.tex:123-125`)**:
   - `Papers.arxiv_2506_17804.hearersCard_le_of_not_mem_take`,
     `Papers.arxiv_2506_17804.knownCard_le_of_not_mem_drop`,
     `Papers.arxiv_2506_17804.exists_hearersCard_le_or_knownCard_le_sub_two`: deduction that in
     any valid call schedule of length $2n - 5$ ($n \ge 5$), either some don has $a_v \le n - 2$ or
     some don has $b_v \le n - 2$.

## Main declarations

- `Papers.arxiv_2506_17804.SuffixConnectedFrom`,
  `Papers.arxiv_2506_17804.exists_disjointSwapEquiv_isolated_or_suffix_connected`,
  `Papers.arxiv_2506_17804.lemma5_literal_printed_counterexample`
- `Papers.arxiv_2506_17804.hearersCard_le_of_not_mem_take`,
  `Papers.arxiv_2506_17804.knownCard_le_of_not_mem_drop`,
  `Papers.arxiv_2506_17804.exists_hearersCard_le_or_knownCard_le_sub_two`

## Source correspondence

- `main.tex`, Section 2.5, Lemma 5 (lines 113--125).

## Formalization Notes

See `README.md#formalization-notes` (Item 2): in Lemma 5 (`main.tex:114`, `arXiv:2506.17804v1`),
the printed list `$e_{n-1}, e_n, \dots, e_{n-3+i}$` omits the starting call $e_{n-2}$ (giving an
empty range at $i = 1$), whereas the proof (`main.tex:118`) and deduction (`main.tex:123`) use
`$e_{n-2}, e_{n-1}, \dots, e_{n-3+i}$`. `lemma5_literal_printed_counterexample` refutes the literal
printed statement on `Fin 5` under all standing hypotheses, and
`exists_disjointSwapEquiv_isolated_or_suffix_connected` proves the intended repaired version.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*}

/-! ### Disjoint Call Swap Operations -/

/-- `DisjointSwapEquiv` is preserved by prepending a common prefix. -/
lemma disjointSwapEquiv_append_left (pre : List (Sym2 V)) {c₁ c₂ : List (Sym2 V)}
    (h : DisjointSwapEquiv c₁ c₂) :
    DisjointSwapEquiv (pre ++ c₁) (pre ++ c₂) := by
  rw [disjointSwapEquiv_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨p, s, e₁, e₂, hdisj⟩
    refine Relation.ReflTransGen.tail ih ?_
    simpa [List.append_assoc] using DisjointSwapStep.swap (pre ++ p) s e₁ e₂ hdisj

/-- `DisjointSwapEquiv` is preserved by appending a common suffix. -/
lemma disjointSwapEquiv_append_right {c₁ c₂ : List (Sym2 V)}
    (h : DisjointSwapEquiv c₁ c₂) (suf : List (Sym2 V)) :
    DisjointSwapEquiv (c₁ ++ suf) (c₂ ++ suf) := by
  rw [disjointSwapEquiv_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨p, s, e₁, e₂, hdisj⟩
    refine Relation.ReflTransGen.tail ih ?_
    simpa [List.append_assoc] using DisjointSwapStep.swap p (s ++ suf) e₁ e₂ hdisj

/-- Swapping two adjacent disjoint calls inside a schedule gives a `DisjointSwapEquiv`. -/
lemma disjointSwapEquiv_swap (pre suf : List (Sym2 V)) (e₁ e₂ : Sym2 V)
    (hdisj : ∀ x, ¬ (x ∈ e₁ ∧ x ∈ e₂)) :
    DisjointSwapEquiv (pre ++ e₁ :: e₂ :: suf) (pre ++ e₂ :: e₁ :: suf) :=
  (disjointSwapEquiv_iff _ _).mpr
    (Relation.ReflTransGen.single (DisjointSwapStep.swap pre suf e₁ e₂ hdisj))

/-- Pushing a call `e` rightwards across a list `xs` of calls disjoint from `e`. -/
lemma disjointSwapEquiv_push_right (e : Sym2 V) (xs : List (Sym2 V))
    (hdisj : ∀ e' ∈ xs, ∀ x, ¬ (x ∈ e ∧ x ∈ e')) :
    DisjointSwapEquiv (e :: xs) (xs ++ [e]) := by
  induction xs with
  | nil => exact DisjointSwapEquiv.refl _
  | cons e' rest ih =>
    have h1 : DisjointSwapEquiv ([] ++ e :: e' :: rest) ([] ++ e' :: e :: rest) :=
      disjointSwapEquiv_swap [] rest e e' (hdisj e' List.mem_cons_self)
    have h2 : DisjointSwapEquiv ([e'] ++ (e :: rest)) ([e'] ++ (rest ++ [e])) :=
      disjointSwapEquiv_append_left [e']
        (ih fun e'' he'' ↦ hdisj e'' (List.mem_cons_of_mem e' he''))
    exact h1.trans h2

/-- Pulling a call `e` leftwards across a list `xs` of calls disjoint from `e`. -/
lemma disjointSwapEquiv_pull_left (xs : List (Sym2 V)) (e : Sym2 V)
    (hdisj : ∀ e' ∈ xs, ∀ x, ¬ (x ∈ e' ∧ x ∈ e)) :
    DisjointSwapEquiv (xs ++ [e]) (e :: xs) :=
  (disjointSwapEquiv_push_right e xs fun e' he' x hx ↦ hdisj e' he' x ⟨hx.2, hx.1⟩).symm

/-- Predicate stating that in `e₁ :: suf`, every call in `suf` shares a vertex with at least one
preceding call in `e₁ :: suf` (`main.tex:114-115`). -/
def SuffixConnectedFrom (e₁ : Sym2 V) (suf : List (Sym2 V)) : Prop :=
  ∀ mid e rest, suf = mid ++ e :: rest → ∃ e' ∈ e₁ :: mid, ∃ x, x ∈ e' ∧ x ∈ e

lemma suffixConnectedFrom_def (e₁ : Sym2 V) (suf : List (Sym2 V)) :
    SuffixConnectedFrom e₁ suf =
      ∀ mid e rest, suf = mid ++ e :: rest → ∃ e' ∈ e₁ :: mid, ∃ x, x ∈ e' ∧ x ∈ e := by rfl

lemma suffixConnectedFrom_iff (e₁ : Sym2 V) (suf : List (Sym2 V)) :
    SuffixConnectedFrom e₁ suf ↔
      ∀ mid e rest, suf = mid ++ e :: rest → ∃ e' ∈ e₁ :: mid, ∃ x, x ∈ e' ∧ x ∈ e := by rfl

/-- Indexed form of `SuffixConnectedFrom` matching `main.tex:114-115`: for each index
`i < suf.length`, `suf[i]` intersects at least one call in `e₁ :: suf.take i`. -/
lemma suffixConnectedFrom_iff_forall_lt (e₁ : Sym2 V) (suf : List (Sym2 V)) :
    SuffixConnectedFrom e₁ suf ↔
      ∀ (i : ℕ) (hi : i < suf.length), ∃ e' ∈ e₁ :: suf.take i, ∃ x, x ∈ e' ∧ x ∈ suf[i] := by
  rw [suffixConnectedFrom_iff]
  constructor
  · intro h i hi
    have hsplit : suf = suf.take i ++ suf[i] :: suf.drop (i + 1) := by
      have h1 := (List.take_append_drop i suf).symm
      rw [List.drop_eq_getElem_cons hi] at h1
      exact h1
    exact h (suf.take i) suf[i] (suf.drop (i + 1)) hsplit
  · intro h mid e rest hsplit
    have hi : mid.length < suf.length := by
      rw [hsplit, List.length_append]
      simp
    have htake : suf.take mid.length = mid := by
      rw [hsplit, List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]
    have hget : suf[mid.length] = e := by
      simp [hsplit]
    simpa [htake, hget] using h mid.length hi

/-- If every edge in `xs` is either wholly inside `S` or wholly outside `S`, and at least one edge
lies in `S`, then the last edge of `xs` in `S` can be swapped to the end of `xs`. -/
lemma exists_disjointSwapEquiv_last_in_set (xs : List (Sym2 V)) (S : Finset V)
    (hcl : ∀ e ∈ xs, (∀ u ∈ e, u ∈ S) ∨ (∀ u ∈ e, u ∉ S))
    (hex : ∃ e ∈ xs, ∀ u ∈ e, u ∈ S) :
    ∃ rest e_last,
      DisjointSwapEquiv xs (rest ++ [e_last]) ∧ ∀ u ∈ e_last, u ∈ S := by
  induction xs using List.reverseRecOn with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | append_singleton prev e ih =>
    by_cases heS : ∀ u ∈ e, u ∈ S
    · exact ⟨prev, e, DisjointSwapEquiv.refl _, heS⟩
    · have he_out : ∀ u ∈ e, u ∉ S := by
        rcases hcl e (List.mem_append_right _ (List.mem_singleton_self e)) with h1 | h2
        · exact absurd h1 heS
        · exact h2
      have hex_prev : ∃ e' ∈ prev, ∀ u ∈ e', u ∈ S := by
        rcases hex with ⟨e', he', he'S⟩
        rcases List.mem_append.mp he' with h_in | h_eq
        · exact ⟨e', h_in, he'S⟩
        · rw [List.mem_singleton] at h_eq
          subst h_eq
          exact absurd he'S heS
      have hcl_prev : ∀ e' ∈ prev, (∀ u ∈ e', u ∈ S) ∨ (∀ u ∈ e', u ∉ S) :=
        fun e' he' ↦ hcl e' (List.mem_append_left _ he')
      rcases ih hcl_prev hex_prev with ⟨rest₀, e_last, hswap₀, hlastS⟩
      have hdisj : ∀ x, ¬ (x ∈ e_last ∧ x ∈ e) :=
        fun x ⟨hx1, hx2⟩ ↦ he_out x hx2 (hlastS x hx1)
      have h1 : DisjointSwapEquiv (prev ++ [e]) (rest₀ ++ [e_last, e]) := by
        simpa [List.append_assoc] using disjointSwapEquiv_append_right hswap₀ [e]
      have h2 : DisjointSwapEquiv (rest₀ ++ e_last :: e :: []) (rest₀ ++ e :: e_last :: []) :=
        disjointSwapEquiv_swap rest₀ [] e_last e hdisj
      refine ⟨rest₀ ++ [e], e_last, ?_, hlastS⟩
      simpa [List.append_assoc] using h1.trans h2

section DecidableEq

variable [DecidableEq V]

/-- Appending calls that do not involve `v` does not change `gossipState _ v`. -/
lemma gossipState_append_eq_of_forall_not_mem (pre suf : List (Sym2 V)) {v : V}
    (hno : ∀ e ∈ suf, v ∉ e) :
    gossipState (pre ++ suf) v = gossipState pre v := by
  induction suf using List.reverseRecOn with
  | nil => simp
  | append_singleton rest e ih =>
    rw [← List.append_assoc, gossipState_concat,
      gossipStep_of_not_mem _ (hno e (List.mem_append_right _ (List.mem_singleton_self e)))]
    exact ih fun e' he' ↦ hno e' (List.mem_append_left _ he')

/-- If `v` does not appear in `calls.drop k`, then `knownCard calls v ≤ k + 1` (`main.tex:123`). -/
lemma knownCard_le_of_not_mem_drop {calls : List (Sym2 V)} {k : ℕ} (hk : k ≤ calls.length)
    {v : V} (hno : ∀ e ∈ calls.drop k, v ∉ e) :
    knownCard calls v ≤ k + 1 := by
  have hsplit : calls = calls.take k ++ calls.drop k := (List.take_append_drop k calls).symm
  rw [knownCard_def, hsplit, gossipState_append_eq_of_forall_not_mem _ _ hno]
  have hle := card_gossipState_le_length_add_one (calls.take k) v
  rw [List.length_take_of_le hk] at hle
  exact hle

/-- If `SuffixConnectedFrom e₁ suf` holds, then every vertex appearing in `e₁ :: suf` belongs to
the single connected component of `e₁` in `e₁ :: suf` (`main.tex:123`). -/
lemma subset_compMap_of_suffixConnectedFrom {e₁ : Sym2 V} {suf : List (Sym2 V)}
    (hsuf : SuffixConnectedFrom e₁ suf) :
    ∃ a : V, ∀ e ∈ e₁ :: suf, ∀ u ∈ e, u ∈ compMap (e₁ :: suf) a := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    refine ⟨a, ?_⟩
    have hpref : ∀ (k : ℕ) (hk : k ≤ suf.length),
        ∀ e ∈ s(a, b) :: suf.take k, ∀ u ∈ e, u ∈ compMap (s(a, b) :: suf.take k) a := by
      intro k
      induction k with
      | zero =>
        intro _ e he u hu
        simp only [List.take_zero, List.mem_singleton] at he ⊢
        subst he
        have hab : compMap [s(a, b)] a = compMap [s(a, b)] u :=
          compMap_eq_of_mem_edge (List.mem_singleton_self _) (Sym2.mem_mk_left a b) hu
        rw [hab]
        exact self_mem_compMap [s(a, b)] u
      | succ k ih =>
        intro hk
        have hk_lt : k < suf.length := by omega
        have htake_succ :
            s(a, b) :: suf.take (k + 1) = (s(a, b) :: suf.take k) ++ [suf[k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
            List.cons_append]
        have hconn := (suffixConnectedFrom_iff_forall_lt s(a, b) suf).mp hsuf k hk_lt
        rcases hconn with ⟨e', he', x, hx_e', hx_ek⟩
        have hx_in : x ∈ compMap (s(a, b) :: suf.take k) a := ih (le_of_lt hk_lt) e' he' x hx_e'
        intro e he u hu
        rw [htake_succ] at he ⊢
        rcases List.mem_append.mp he with he_old | he_new
        · have hu_old : u ∈ compMap (s(a, b) :: suf.take k) a :=
            ih (le_of_lt hk_lt) e he_old u hu
          have hsub :
              compMap (s(a, b) :: suf.take k) a ⊆
                compMap ((s(a, b) :: suf.take k) ++ [suf[k]]) a := by
            generalize suf[k] = ek
            induction ek using Sym2.ind with
            | _ p q =>
              rw [compMap_concat, compStep_mk]
              split_ifs with h
              · simp only [mem_union, compMap_eq_of_mem] at h
                rcases h with hp | hq
                · rw [← hp]; exact subset_union_left
                · rw [← hq]; exact subset_union_right
              · exact Subset.refl _
          exact hsub hu_old
        · rw [List.mem_singleton] at he_new
          subst he_new
          have hux :
              compMap ((s(a, b) :: suf.take k) ++ [suf[k]]) u =
                compMap ((s(a, b) :: suf.take k) ++ [suf[k]]) x :=
            compMap_eq_of_mem_edge (List.mem_append_right _ (List.mem_singleton_self _)) hu hx_ek
          have hxa :
              compMap ((s(a, b) :: suf.take k) ++ [suf[k]]) x =
                compMap ((s(a, b) :: suf.take k) ++ [suf[k]]) a := by
            rw [← compMap_eq_of_mem]
            generalize suf[k] = ek at hx_ek ⊢
            induction ek using Sym2.ind with
            | _ p q =>
              rw [compMap_concat, compStep_mk]
              simp only [Sym2.mem_iff] at hx_ek
              have ha_in :
                  a ∈ compMap (s(a, b) :: suf.take k) p ∪ compMap (s(a, b) :: suf.take k) q := by
                rcases hx_ek with rfl | rfl
                · exact mem_union_left _ (compMap_symm _ hx_in)
                · exact mem_union_right _ (compMap_symm _ hx_in)
              simp only [ha_in, ↓reduceIte]
              rcases hx_ek with rfl | rfl
              · exact mem_union_left _ (self_mem_compMap _ x)
              · exact mem_union_right _ (self_mem_compMap _ x)
          rw [compMap_eq_of_mem]
          exact hux.trans hxa
    have hall := hpref suf.length (le_refl _)
    simpa [List.take_of_length_le (le_refl suf.length)] using hall

section Fintype

variable [Fintype V]

/-- If `v` does not appear in `calls.take k`, then `hearersCard calls v ≤ calls.length - k + 1`
(`main.tex:123`). -/
lemma hearersCard_le_of_not_mem_take {calls : List (Sym2 V)} {k : ℕ} (hk : k ≤ calls.length)
    {v : V} (hno : ∀ e ∈ calls.take k, v ∉ e) :
    hearersCard calls v ≤ calls.length - k + 1 := by
  rw [← knownCard_reverse]
  have hdrop : calls.reverse.drop (calls.length - k) = (calls.take k).reverse := by
    rw [List.drop_reverse, Nat.sub_sub_self hk]
  have hle : calls.length - k ≤ calls.reverse.length := by
    rw [List.length_reverse]; omega
  refine knownCard_le_of_not_mem_drop hle ?_
  rw [hdrop]
  intro e he
  exact hno e (List.mem_reverse.mp he)

/-- If no vertex is isolated in `pre` and `C₁ ≠ C₂` are connected components of `pre`, then `pre`
is `DisjointSwapEquiv`-equivalent to `D ++ [e₂, e₁]` with `e₁` in `C₁` and `e₂` in `C₂`
(`main.tex:120`). -/
lemma exists_disjointSwapEquiv_last_two_in_components {pre : List (Sym2 V)}
    (hno_iso : ∀ v : V, ∃ e ∈ pre, v ∈ e) {C₁ C₂ : Finset V}
    (hC₁ : C₁ ∈ components pre) (hC₂ : C₂ ∈ components pre) (hne : C₁ ≠ C₂) :
    ∃ D e₂ e₁,
      DisjointSwapEquiv pre (D ++ [e₂, e₁]) ∧
        (∀ u ∈ e₁, u ∈ C₁) ∧ (∀ u ∈ e₂, u ∈ C₂) := by
  have hcl : ∀ C ∈ components pre, ∀ e ∈ pre, (∀ u ∈ e, u ∈ C) ∨ (∀ u ∈ e, u ∉ C) := by
    intro C hC e he
    rcases (mem_components_iff pre C).mp hC with ⟨v, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : compMap pre a = compMap pre b :=
        compMap_eq_of_mem_edge he (Sym2.mem_mk_left a b) (Sym2.mem_mk_right a b)
      by_cases ha : a ∈ compMap pre v
      · left
        intro u hu
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact ha
        · rw [compMap_eq_of_mem] at ha ⊢
          exact hab.symm.trans ha
      · right
        intro u hu huC
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact ha huC
        · apply ha
          rw [compMap_eq_of_mem] at huC ⊢
          exact hab.trans huC
  have hex : ∀ C ∈ components pre, ∃ e ∈ pre, ∀ u ∈ e, u ∈ C := by
    intro C hC
    rcases (mem_components_iff pre C).mp hC with ⟨v, rfl⟩
    rcases hno_iso v with ⟨e, he, hve⟩
    refine ⟨e, he, ?_⟩
    rcases hcl (compMap pre v) hC e he with h1 | h2
    · exact h1
    · exact absurd (self_mem_compMap pre v) (h2 v hve)
  rcases exists_disjointSwapEquiv_last_in_set pre C₁ (hcl C₁ hC₁) (hex C₁ hC₁) with
    ⟨pre₁, e₁, hswap₁, he₁_C₁⟩
  have hperm₁ : pre.Perm (pre₁ ++ [e₁]) := hswap₁.perm
  have hcl_pre₁ : ∀ e ∈ pre₁, (∀ u ∈ e, u ∈ C₂) ∨ (∀ u ∈ e, u ∉ C₂) :=
    fun e he ↦ hcl C₂ hC₂ e (hperm₁.mem_iff.mpr (List.mem_append_left _ he))
  have hdisj₁₂ : Disjoint C₁ C₂ := pairwiseDisjoint_components pre hC₁ hC₂ hne
  have hex_pre₁ : ∃ e ∈ pre₁, ∀ u ∈ e, u ∈ C₂ := by
    rcases hex C₂ hC₂ with ⟨e, he, he_C₂⟩
    rcases List.mem_append.mp (hperm₁.mem_iff.mp he) with he_in | he_eq
    · exact ⟨e, he_in, he_C₂⟩
    · rw [List.mem_singleton] at he_eq
      subst he_eq
      induction e with
      | _ a b =>
        have ha₁ : a ∈ C₁ := he₁_C₁ a (Sym2.mem_mk_left a b)
        have ha₂ : a ∈ C₂ := he_C₂ a (Sym2.mem_mk_left a b)
        exact absurd ha₂ (Finset.disjoint_left.mp hdisj₁₂ ha₁)
  rcases exists_disjointSwapEquiv_last_in_set pre₁ C₂ hcl_pre₁ hex_pre₁ with
    ⟨D, e₂, hswap₂, he₂_C₂⟩
  refine ⟨D, e₂, e₁, ?_, he₁_C₁, he₂_C₂⟩
  have hstep₂ : DisjointSwapEquiv (pre₁ ++ [e₁]) ((D ++ [e₂]) ++ [e₁]) :=
    disjointSwapEquiv_append_right hswap₂ [e₁]
  simpa [List.append_assoc] using hswap₁.trans hstep₂

/-- Helper for Lemma 5 Subcase 2: when `s(u, v)` has `u ∈ T_hit` and `v ∉ C₁`, where `C₁` split
into `T_hit` and `T_keep`, `init₁ ++ [s(u, v)]` contains two distinct tree components `A ≠ B` with
strictly smaller potential `(2 * n + 1) * (A.card + B.card) + A.card`. -/
private lemma exists_tree_pair_of_mem_half {n : ℕ} (hcard : Fintype.card V = n)
    (init₁ : List (Sym2 V)) {C₁ C₂ T_hit T_keep : Finset V} {w_keep u v : V}
    (hdisj₁₂ : Disjoint C₁ C₂) (hdisj_hk : Disjoint T_hit T_keep)
    (hcard_hk : T_hit.card + T_keep.card = C₁.card)
    (hpos_hit : 1 ≤ T_hit.card)
    (htree_hit : T_hit ∈ treeComponents init₁) (htree_keep : T_keep ∈ treeComponents init₁)
    (hC₂_init₁ : C₂ ∈ treeComponents init₁)
    (hkeep_sub : T_keep ⊆ C₁) (hw_keep : w_keep ∈ T_keep)
    (hu_C₁ : u ∈ C₁) (hu_hit : u ∈ T_hit) (hv_not_C₁ : v ∉ C₁) :
    ∃ A B, A ∈ treeComponents (init₁ ++ [s(u, v)]) ∧
      B ∈ treeComponents (init₁ ++ [s(u, v)]) ∧
      A ≠ B ∧
      (2 * n + 1) * (A.card + B.card) + A.card <
        (2 * n + 1) * (C₁.card + C₂.card) + C₁.card := by
  have hu_not_keep : u ∉ T_keep := Finset.disjoint_left.mp hdisj_hk hu_hit
  have hv_not_keep : v ∉ T_keep := fun h ↦ hv_not_C₁ (hkeep_sub h)
  have hkeep_new : T_keep ∈ treeComponents (init₁ ++ [s(u, v)]) :=
    tree_unchanged_of_concat init₁ htree_keep hu_not_keep hv_not_keep
  have hkeep_le_n : T_keep.card ≤ n := by rw [← hcard]; exact card_le_univ T_keep
  by_cases hv_C₂ : v ∈ C₂
  · rcases (mem_components_iff init₁ T_hit).mp
      ((mem_treeComponents_iff init₁ T_hit).mp htree_hit).1 with ⟨v_hit, rfl⟩
    rcases (mem_components_iff init₁ C₂).mp
      ((mem_treeComponents_iff init₁ C₂).mp hC₂_init₁).1 with ⟨v₂, rfl⟩
    have hcomp_u : compMap init₁ u = compMap init₁ v_hit := (compMap_eq_of_mem init₁).mp hu_hit
    have hcomp_v : compMap init₁ v = compMap init₁ v₂ := (compMap_eq_of_mem init₁).mp hv_C₂
    have hne_hc : compMap init₁ v_hit ≠ compMap init₁ v₂ := by
      intro heq
      exact Finset.disjoint_left.mp hdisj₁₂ hu_C₁ (heq ▸ hu_hit)
    have hmerge := tree_merge_of_concat init₁
      (by rw [hcomp_u]; exact htree_hit)
      (by rw [hcomp_v]; exact hC₂_init₁)
      (by rw [hcomp_u, hcomp_v]; exact hne_hc)
    rw [hcomp_u, hcomp_v] at hmerge
    have hne_new : T_keep ≠ compMap init₁ v_hit ∪ compMap init₁ v₂ := by
      intro heq
      have hw_not_hit : w_keep ∉ compMap init₁ v_hit :=
        Finset.disjoint_right.mp hdisj_hk hw_keep
      have hw_not_C₂ : w_keep ∉ compMap init₁ v₂ :=
        Finset.disjoint_left.mp hdisj₁₂ (hkeep_sub hw_keep)
      have hw_in : w_keep ∈ compMap init₁ v_hit ∪ compMap init₁ v₂ := heq ▸ hw_keep
      rw [mem_union] at hw_in
      exact hw_in.elim hw_not_hit hw_not_C₂
    refine ⟨T_keep, compMap init₁ v_hit ∪ compMap init₁ v₂, hkeep_new, hmerge.1, hne_new, ?_⟩
    rw [hmerge.2]
    have hsum_eq :
        T_keep.card + ((compMap init₁ v_hit).card + (compMap init₁ v₂).card) =
          C₁.card + (compMap init₁ v₂).card := by omega
    rw [hsum_eq]
    omega
  · have hu_not_C₂ : u ∉ C₂ := Finset.disjoint_left.mp hdisj₁₂ hu_C₁
    have hC₂_new : C₂ ∈ treeComponents (init₁ ++ [s(u, v)]) :=
      tree_unchanged_of_concat init₁ hC₂_init₁ hu_not_C₂ hv_C₂
    have hne_new : T_keep ≠ C₂ := by
      intro heq
      exact Finset.disjoint_left.mp hdisj₁₂ (hkeep_sub hw_keep) (heq ▸ hw_keep)
    refine ⟨T_keep, C₂, hkeep_new, hC₂_new, hne_new, ?_⟩
    have hdiff : C₁.card + C₂.card = (T_keep.card + C₂.card) + T_hit.card := by omega
    have hmul :
        (2 * n + 1) * (C₁.card + C₂.card) =
          (2 * n + 1) * (T_keep.card + C₂.card) + (2 * n + 1) * T_hit.card := by
      rw [hdiff, Nat.mul_add]
    rw [hmul]
    have : 2 * n + 1 ≤ (2 * n + 1) * T_hit.card := Nat.le_mul_of_pos_right _ hpos_hit
    omega

end Fintype

end DecidableEq

section Lemma5Main

variable [Fintype V]

/-- **Repaired Lemma 5 (`main.tex:113-121`)**: For any call sequence `calls` of length $m \ge n - 2$
on $n$ dons ($n \ge 4$), up to consecutive disjoint call swaps (`DisjointSwapEquiv calls c'`),
either there is a don who has not been in any of the first $n - 2$ calls, or the calls after the
first $n - 3$ calls satisfy `SuffixConnectedFrom` (each later call $e_{n-2+i}$ is not disjoint from
all of $e_{n-2}, e_{n-1}, \dots, e_{n-3+i}$, matching `main.tex:118, 123`). -/
theorem exists_disjointSwapEquiv_isolated_or_suffix_connected {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 4 ≤ n) {calls : List (Sym2 V)}
    (hlen : n - 2 ≤ calls.length) :
    ∃ c', DisjointSwapEquiv calls c' ∧
      ((∃ v : V, ∀ e ∈ c'.take (n - 2), v ∉ e) ∨
        ∃ D e₂ e₁ suf,
          c'.take (n - 2) = D ++ [e₂, e₁] ∧
            c'.drop (n - 2) = suf ∧
            SuffixConnectedFrom e₁ suf) := by
  classical
  have hmain : ∀ (k : ℕ) (c₀ : List (Sym2 V)) (C₁ C₂ : Finset V),
      DisjointSwapEquiv calls c₀ →
      C₁ ∈ treeComponents (c₀.take (n - 2)) →
      C₂ ∈ treeComponents (c₀.take (n - 2)) →
      C₁ ≠ C₂ →
      (2 * n + 1) * (C₁.card + C₂.card) + C₁.card = k →
      ∃ c', DisjointSwapEquiv calls c' ∧
        ((∃ v : V, ∀ e ∈ c'.take (n - 2), v ∉ e) ∨
          ∃ D e₂ e₁ suf,
            c'.take (n - 2) = D ++ [e₂, e₁] ∧
              c'.drop (n - 2) = suf ∧
              SuffixConnectedFrom e₁ suf) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro c₀ C₁ C₂ hswap₀ hC₁ hC₂ hne hk
      let pre := c₀.take (n - 2)
      have hlen_c₀ : c₀.length = calls.length := hswap₀.perm.length_eq.symm
      have hlen_pre : pre.length = n - 2 := List.length_take_of_le (by omega)
      by_cases hiso : ∃ v : V, ∀ e ∈ pre, v ∉ e
      · exact ⟨c₀, hswap₀, Or.inl hiso⟩
      · have hno_iso : ∀ v : V, ∃ e ∈ pre, v ∈ e := by
          intro v
          by_contra hnot
          push Not at hnot
          exact hiso ⟨v, hnot⟩
        have hC₁_comp : C₁ ∈ components pre := (mem_treeComponents_iff pre C₁).mp hC₁ |>.1
        have hC₂_comp : C₂ ∈ components pre := (mem_treeComponents_iff pre C₂).mp hC₂ |>.1
        rcases exists_disjointSwapEquiv_last_two_in_components hno_iso hC₁_comp hC₂_comp hne with
          ⟨D, e₂, e₁, hswap_pre, he₁_C₁, he₂_C₂⟩
        let suf := c₀.drop (n - 2)
        let c₁ := (D ++ [e₂, e₁]) ++ suf
        have hc₀_split : c₀ = pre ++ suf := (List.take_append_drop (n - 2) c₀).symm
        have hswap₁ : DisjointSwapEquiv calls c₁ := by
          have hstep : DisjointSwapEquiv (pre ++ suf) ((D ++ [e₂, e₁]) ++ suf) :=
            disjointSwapEquiv_append_right hswap_pre suf
          rw [← hc₀_split] at hstep
          exact hswap₀.trans hstep
        have hlen_D21 : (D ++ [e₂, e₁]).length = n - 2 := by
          rw [← hswap_pre.perm.length_eq, hlen_pre]
        have htake_c₁ : c₁.take (n - 2) = D ++ [e₂, e₁] := by
          dsimp [c₁]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hdrop_c₁ : c₁.drop (n - 2) = suf := by
          dsimp [c₁]
          rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
            List.nil_append]
        by_cases hsuf : SuffixConnectedFrom e₁ suf
        · exact ⟨c₁, hswap₁, Or.inr ⟨D, e₂, e₁, suf, htake_c₁, hdrop_c₁, hsuf⟩⟩
        · rw [suffixConnectedFrom_iff] at hsuf
          push Not at hsuf
          rcases hsuf with ⟨mid, e, rest, hsuf_eq, hdisj_e⟩
          have hperm_pre : pre.Perm (D ++ [e₂, e₁]) := hswap_pre.perm
          have hC₁_pos : 1 ≤ C₁.card := by
            rcases (mem_components_iff pre C₁).mp hC₁_comp with ⟨v, rfl⟩
            exact Finset.card_pos.mpr ⟨v, self_mem_compMap pre v⟩
          have hC₂_pos : 1 ≤ C₂.card := by
            rcases (mem_components_iff pre C₂).mp hC₂_comp with ⟨v, rfl⟩
            exact Finset.card_pos.mpr ⟨v, self_mem_compMap pre v⟩
          have hdisj₁₂ : Disjoint C₁ C₂ := pairwiseDisjoint_components pre hC₁_comp hC₂_comp hne
          let c_rep₁ := (D ++ [e₂, e]) ++ (e₁ :: mid ++ rest)
          have hswap_rep₁ : DisjointSwapEquiv calls c_rep₁ := by
            have hp : DisjointSwapEquiv ((e₁ :: mid) ++ [e]) (e :: e₁ :: mid) :=
              disjointSwapEquiv_pull_left (e₁ :: mid) e fun e' he' x ⟨hx1, hx2⟩ ↦
                hdisj_e e' he' x hx1 hx2
            have hp_full :
                DisjointSwapEquiv
                  ((D ++ [e₂]) ++ ((e₁ :: mid) ++ [e]) ++ rest)
                  ((D ++ [e₂]) ++ (e :: e₁ :: mid) ++ rest) :=
              disjointSwapEquiv_append_right (disjointSwapEquiv_append_left (D ++ [e₂]) hp) rest
            have h1 : c₁ = (D ++ [e₂]) ++ ((e₁ :: mid) ++ [e]) ++ rest := by
              simp [c₁, hsuf_eq, List.append_assoc]
            have h2 : c_rep₁ = (D ++ [e₂]) ++ (e :: e₁ :: mid) ++ rest := by
              simp [c_rep₁, List.append_assoc]
            rw [← h1, ← h2] at hp_full
            exact hswap₁.trans hp_full
          have htake_rep₁ : c_rep₁.take (n - 2) = (D ++ [e₂]) ++ [e] := by
            have hlen_De : (D ++ [e₂, e]).length = n - 2 := by
              simp only [List.length_append, List.length_cons,
                List.length_nil] at hlen_D21 ⊢
              omega
            dsimp [c_rep₁]
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            simp
          let init₁ := D ++ [e₂]
          induction e₁ using Sym2.ind with
          | _ x₁ y₁ =>
            have hx₁_C₁ : x₁ ∈ C₁ := he₁_C₁ x₁ (Sym2.mem_mk_left x₁ y₁)
            have hy₁_C₁ : y₁ ∈ C₁ := he₁_C₁ y₁ (Sym2.mem_mk_right x₁ y₁)
            have hcomp_x₁ : compMap (init₁ ++ [s(x₁, y₁)]) x₁ = C₁ := by
              have hp : pre.Perm (init₁ ++ [s(x₁, y₁)]) := by simpa [init₁] using hperm_pre
              rw [← compMap_of_perm hp]
              rcases (mem_components_iff pre C₁).mp hC₁_comp with ⟨v₁, rfl⟩
              exact (compMap_eq_of_mem pre).mp hx₁_C₁
            have htree_x₁ :
                compMap (init₁ ++ [s(x₁, y₁)]) x₁ ∈ treeComponents (init₁ ++ [s(x₁, y₁)]) := by
              have hp : pre.Perm (init₁ ++ [s(x₁, y₁)]) := by simpa [init₁] using hperm_pre
              rw [hcomp_x₁, ← treeComponents_of_perm hp]
              exact hC₁
            rcases tree_split_of_concat init₁ x₁ y₁ htree_x₁ with
              ⟨hne_ab, hdisj_ab, hunion_ab, hcard_ab, hpos_a, hpos_b, htree_a, htree_b⟩
            rw [hcomp_x₁] at hunion_ab hcard_ab
            have hTa_sub : compMap init₁ x₁ ⊆ C₁ := by
              rw [← hunion_ab]; exact subset_union_left
            have hTb_sub : compMap init₁ y₁ ⊆ C₁ := by
              rw [← hunion_ab]; exact subset_union_right
            have hC₂_init₁ : C₂ ∈ treeComponents init₁ := by
              have hnot_x₁ : x₁ ∉ C₂ := Finset.disjoint_left.mp hdisj₁₂ hx₁_C₁
              rcases (mem_components_iff pre C₂).mp hC₂_comp with ⟨v₂, hv₂⟩
              have hv₂_in : v₂ ∈ C₂ := hv₂ ▸ self_mem_compMap pre v₂
              have hcomp_v₂ : compMap init₁ v₂ = C₂ := by
                have hp : pre.Perm (init₁ ++ [s(x₁, y₁)]) := by simpa [init₁] using hperm_pre
                have h1 : compMap (init₁ ++ [s(x₁, y₁)]) v₂ = C₂ := by
                  rw [← compMap_of_perm hp, hv₂]
                rw [compMap_concat, compStep_mk] at h1
                have hnot : v₂ ∉ compMap init₁ x₁ ∪ compMap init₁ y₁ := by
                  rw [hunion_ab]
                  exact Finset.disjoint_right.mp hdisj₁₂ hv₂_in
                simp only [hnot, ↓reduceIte] at h1
                exact h1
              have hedges_C₂ : edgesIn init₁ C₂ = edgesIn pre C₂ := by
                have hp : pre.Perm (init₁ ++ [s(x₁, y₁)]) := by simpa [init₁] using hperm_pre
                have h1 : edgesIn pre C₂ = edgesIn (init₁ ++ [s(x₁, y₁)]) C₂ :=
                  edgesIn_of_perm hp C₂
                rw [h1, edgesIn_append init₁ [s(x₁, y₁)] C₂]
                have he0 : edgesIn [s(x₁, y₁)] C₂ = 0 := by
                  simp [edgesIn_cons, hnot_x₁]
                rw [he0, add_zero]
              rw [mem_treeComponents_iff]
              refine ⟨(mem_components_iff init₁ C₂).mpr ⟨v₂, hcomp_v₂⟩, ?_⟩
              rw [hedges_C₂]
              exact (mem_treeComponents_iff pre C₂).mp hC₂ |>.2
            induction e using Sym2.ind with
            | _ u v =>
              by_cases hu_C₁ : u ∈ C₁
              · by_cases hv_C₁ : v ∈ C₁
                · -- Subcase 3: Both endpoints `u, v` of `e` lie in `C₁`
                  let c_rep₂ := (D ++ [s(u, v), s(x₁, y₁)]) ++ (e₂ :: mid ++ rest)
                  have hdisj_e₂_e : ∀ z, ¬ (z ∈ e₂ ∧ z ∈ s(u, v)) := by
                    intro z ⟨hz2, hze⟩
                    have hz_C₂ : z ∈ C₂ := he₂_C₂ z hz2
                    have hz_C₁ : z ∈ C₁ := by
                      rw [Sym2.mem_iff] at hze
                      rcases hze with rfl | rfl <;> assumption
                    exact Finset.disjoint_left.mp hdisj₁₂ hz_C₁ hz_C₂
                  have hdisj_e₂_e₁ : ∀ z, ¬ (z ∈ e₂ ∧ z ∈ s(x₁, y₁)) := by
                    intro z ⟨hz2, hze1⟩
                    exact Finset.disjoint_left.mp hdisj₁₂ (he₁_C₁ z hze1) (he₂_C₂ z hz2)
                  have hswap_rep₂ : DisjointSwapEquiv calls c_rep₂ := by
                    have hs1 :
                        DisjointSwapEquiv
                          (D ++ e₂ :: s(u, v) :: s(x₁, y₁) :: (mid ++ rest))
                          (D ++ s(u, v) :: e₂ :: s(x₁, y₁) :: (mid ++ rest)) :=
                      disjointSwapEquiv_swap D (s(x₁, y₁) :: (mid ++ rest)) e₂ s(u, v) hdisj_e₂_e
                    have hs2 :
                        DisjointSwapEquiv
                          ((D ++ [s(u, v)]) ++ e₂ :: s(x₁, y₁) :: (mid ++ rest))
                          ((D ++ [s(u, v)]) ++ s(x₁, y₁) :: e₂ :: (mid ++ rest)) :=
                      disjointSwapEquiv_swap (D ++ [s(u, v)]) (mid ++ rest) e₂ s(x₁, y₁) hdisj_e₂_e₁
                    have h1 : c_rep₁ = D ++ e₂ :: s(u, v) :: s(x₁, y₁) :: (mid ++ rest) := by
                      simp [c_rep₁, List.append_assoc]
                    have h2 :
                        D ++ s(u, v) :: e₂ :: s(x₁, y₁) :: (mid ++ rest) =
                          (D ++ [s(u, v)]) ++ e₂ :: s(x₁, y₁) :: (mid ++ rest) := by
                      simp [List.append_assoc]
                    have h3 :
                        c_rep₂ = (D ++ [s(u, v)]) ++ s(x₁, y₁) :: e₂ :: (mid ++ rest) := by
                      simp [c_rep₂, List.append_assoc]
                    rw [← h1] at hs1
                    rw [← h2] at hs2
                    rw [← h3] at hs2
                    exact (hswap_rep₁.trans hs1).trans hs2
                  have htake_rep₂ : c_rep₂.take (n - 2) = D ++ [s(u, v), s(x₁, y₁)] := by
                    have hlen_D : (D ++ [s(u, v), s(x₁, y₁)]).length = n - 2 := by
                      simp only [List.length_append, List.length_cons,
                        List.length_nil] at hlen_D21 ⊢
                      omega
                    dsimp [c_rep₂]
                    rw [List.take_append_of_le_length (by omega),
                      List.take_of_length_le (by omega)]
                  let init₂ := D ++ [s(x₁, y₁)]
                  induction e₂ using Sym2.ind with
                  | _ x₂ y₂ =>
                    have hx₂_C₂ : x₂ ∈ C₂ := he₂_C₂ x₂ (Sym2.mem_mk_left x₂ y₂)
                    have hp₂ : pre.Perm (init₂ ++ [s(x₂, y₂)]) := by
                      have hswap_last :
                          (D ++ [s(x₂, y₂), s(x₁, y₁)]).Perm (D ++ [s(x₁, y₁), s(x₂, y₂)]) :=
                        List.Perm.append_left D (List.Perm.swap _ _ [])
                      simpa [init₂] using hperm_pre.trans hswap_last
                    have hcomp_x₂ : compMap (init₂ ++ [s(x₂, y₂)]) x₂ = C₂ := by
                      rw [← compMap_of_perm hp₂]
                      rcases (mem_components_iff pre C₂).mp hC₂_comp with ⟨v₂, rfl⟩
                      exact (compMap_eq_of_mem pre).mp hx₂_C₂
                    have htree_x₂ :
                        compMap (init₂ ++ [s(x₂, y₂)]) x₂ ∈
                          treeComponents (init₂ ++ [s(x₂, y₂)]) := by
                      rw [hcomp_x₂, ← treeComponents_of_perm hp₂]
                      exact hC₂
                    rcases tree_split_of_concat init₂ x₂ y₂ htree_x₂ with
                      ⟨hne_s, _, hunion_s, hcard_s, _, _, htree_sa, htree_sb⟩
                    rw [hcomp_x₂] at hunion_s hcard_s
                    have hSa_sub : compMap init₂ x₂ ⊆ C₂ := by
                      rw [← hunion_s]; exact subset_union_left
                    have hSb_sub : compMap init₂ y₂ ⊆ C₂ := by
                      rw [← hunion_s]; exact subset_union_right
                    have hu_not_C₂ : u ∉ C₂ := Finset.disjoint_left.mp hdisj₁₂ hu_C₁
                    have hv_not_C₂ : v ∉ C₂ := Finset.disjoint_left.mp hdisj₁₂ hv_C₁
                    have hperm_take₂ :
                        (c_rep₂.take (n - 2)).Perm (init₂ ++ [s(u, v)]) := by
                      rw [htake_rep₂]
                      simpa [init₂] using
                        List.Perm.append_left D (List.Perm.swap s(x₁, y₁) s(u, v) [])
                    have hSa_new : compMap init₂ x₂ ∈ treeComponents (c_rep₂.take (n - 2)) := by
                      rw [treeComponents_of_perm hperm_take₂]
                      exact tree_unchanged_of_concat init₂ htree_sa
                        (fun h ↦ hu_not_C₂ (hSa_sub h)) (fun h ↦ hv_not_C₂ (hSa_sub h))
                    have hSb_new : compMap init₂ y₂ ∈ treeComponents (c_rep₂.take (n - 2)) := by
                      rw [treeComponents_of_perm hperm_take₂]
                      exact tree_unchanged_of_concat init₂ htree_sb
                        (fun h ↦ hu_not_C₂ (hSb_sub h)) (fun h ↦ hv_not_C₂ (hSb_sub h))
                    have hSa_le_n : (compMap init₂ x₂).card ≤ n := by
                      rw [← hcard]; exact card_le_univ _
                    have hk_lt :
                        (2 * n + 1) * ((compMap init₂ x₂).card + (compMap init₂ y₂).card) +
                          (compMap init₂ x₂).card < k := by
                      rw [← hk, hcard_s, Nat.mul_add]
                      have : 2 * n + 1 ≤ (2 * n + 1) * C₁.card :=
                        Nat.le_mul_of_pos_right _ hC₁_pos
                      omega
                    exact ih _ hk_lt c_rep₂ _ _ hswap_rep₂ hSa_new hSb_new hne_s rfl
                · -- Subcase 2a (`u ∈ C₁`, `v ∉ C₁`)
                  have hu_ab : u ∈ compMap init₁ x₁ ∨ u ∈ compMap init₁ y₁ := by
                    rw [← mem_union, hunion_ab]; exact hu_C₁
                  rcases hu_ab with hu_Ta | hu_Tb
                  · rcases exists_tree_pair_of_mem_half hcard init₁ hdisj₁₂ hdisj_ab hcard_ab
                      hpos_a htree_a htree_b hC₂_init₁ hTb_sub (self_mem_compMap init₁ y₁)
                      hu_C₁ hu_Ta hv_C₁ with ⟨A, B, hA, hB, hAB, hlt⟩
                    rw [← htake_rep₁] at hA hB
                    rw [hk] at hlt
                    exact ih _ hlt c_rep₁ A B hswap_rep₁ hA hB hAB rfl
                  · rcases exists_tree_pair_of_mem_half hcard init₁ hdisj₁₂ hdisj_ab.symm
                      (by omega) hpos_b htree_b htree_a hC₂_init₁ hTa_sub
                      (self_mem_compMap init₁ x₁) hu_C₁ hu_Tb hv_C₁ with ⟨A, B, hA, hB, hAB, hlt⟩
                    rw [← htake_rep₁] at hA hB
                    rw [hk] at hlt
                    exact ih _ hlt c_rep₁ A B hswap_rep₁ hA hB hAB rfl
              · by_cases hv_C₁ : v ∈ C₁
                · -- Subcase 2b (`u ∉ C₁`, `v ∈ C₁`): swap `s(u, v) = s(v, u)`
                  have hv_ab : v ∈ compMap init₁ x₁ ∨ v ∈ compMap init₁ y₁ := by
                    rw [← mem_union, hunion_ab]; exact hv_C₁
                  rcases hv_ab with hv_Ta | hv_Tb
                  · rcases exists_tree_pair_of_mem_half hcard init₁ hdisj₁₂ hdisj_ab hcard_ab
                      hpos_a htree_a htree_b hC₂_init₁ hTb_sub (self_mem_compMap init₁ y₁)
                      hv_C₁ hv_Ta hu_C₁ with ⟨A, B, hA, hB, hAB, hlt⟩
                    rw [Sym2.eq_swap, ← htake_rep₁] at hA hB
                    rw [hk] at hlt
                    exact ih _ hlt c_rep₁ A B hswap_rep₁ hA hB hAB rfl
                  · rcases exists_tree_pair_of_mem_half hcard init₁ hdisj₁₂ hdisj_ab.symm
                      (by omega) hpos_b htree_b htree_a hC₂_init₁ hTa_sub
                      (self_mem_compMap init₁ x₁) hv_C₁ hv_Tb hu_C₁ with ⟨A, B, hA, hB, hAB, hlt⟩
                    rw [Sym2.eq_swap, ← htake_rep₁] at hA hB
                    rw [hk] at hlt
                    exact ih _ hlt c_rep₁ A B hswap_rep₁ hA hB hAB rfl
                · -- Subcase 1 (`u ∉ C₁`, `v ∉ C₁`): both `Ta` and `Tb` remain tree components
                  have hTa_new : compMap init₁ x₁ ∈ treeComponents (c_rep₁.take (n - 2)) := by
                    rw [htake_rep₁]
                    exact tree_unchanged_of_concat init₁ htree_a
                      (fun h ↦ hu_C₁ (hTa_sub h)) (fun h ↦ hv_C₁ (hTa_sub h))
                  have hTb_new : compMap init₁ y₁ ∈ treeComponents (c_rep₁.take (n - 2)) := by
                    rw [htake_rep₁]
                    exact tree_unchanged_of_concat init₁ htree_b
                      (fun h ↦ hu_C₁ (hTb_sub h)) (fun h ↦ hv_C₁ (hTb_sub h))
                  have hTa_le_n : (compMap init₁ x₁).card ≤ n := by
                    rw [← hcard]; exact card_le_univ _
                  have hk_lt :
                      (2 * n + 1) * ((compMap init₁ x₁).card + (compMap init₁ y₁).card) +
                        (compMap init₁ x₁).card < k := by
                    rw [← hk, hcard_ab, Nat.mul_add]
                    have : 2 * n + 1 ≤ (2 * n + 1) * C₂.card :=
                      Nat.le_mul_of_pos_right _ hC₂_pos
                    omega
                  exact ih _ hk_lt c_rep₁ _ _ hswap_rep₁ hTa_new hTb_new hne_ab rfl
  have hlen_take : (calls.take (n - 2)).length = n - 2 := List.length_take_of_le hlen
  have h2le : 2 ≤ (treeComponents (calls.take (n - 2))).card :=
    two_le_card_treeComponents hcard (by omega) hlen_take
  rcases Finset.one_lt_card_iff.mp (by omega : 1 < (treeComponents (calls.take (n - 2))).card) with
    ⟨C₁, C₂, hC₁, hC₂, hne⟩
  exact hmain _ calls C₁ C₂ (DisjointSwapEquiv.refl calls) hC₁ hC₂ hne rfl

end Lemma5Main

section Lemma5Consequence

variable [DecidableEq V] [Fintype V]

/-- **Consequence of Lemma 5 (`main.tex:123-125`)**: In any call schedule `calls` of length
$m = 2n - 5$ on $n \ge 5$ dons, either there is a don $v$ with $a_v \le n - 2$
(`hearersCard calls v ≤ n - 2`) or there is a don $v$ with $b_v \le n - 2$
(`knownCard calls v ≤ n - 2`). -/
theorem exists_hearersCard_le_or_knownCard_le_sub_two {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 5 ≤ n) {calls : List (Sym2 V)}
    (hlen : calls.length = 2 * n - 5) :
    (∃ v : V, hearersCard calls v ≤ n - 2) ∨ (∃ v : V, knownCard calls v ≤ n - 2) := by
  rcases exists_disjointSwapEquiv_isolated_or_suffix_connected hcard (by omega)
    (by omega : n - 2 ≤ calls.length) with ⟨c', hswap, hiso | ⟨D, e₂, e₁, suf, htake, hdrop, hsuf⟩⟩
  · left
    rcases hiso with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have hhear_eq : hearersCard calls v = hearersCard c' v := by
      simp [hearersCard_def, hearersOf_def, hswap.gossipState_eq]
    rw [hhear_eq]
    have hlen_c' : c'.length = 2 * n - 5 := hswap.perm.length_eq.symm.trans hlen
    have hle := hearersCard_le_of_not_mem_take (by omega : n - 2 ≤ c'.length) hv
    omega
  · right
    rcases subset_compMap_of_suffixConnectedFrom hsuf with ⟨a, ha⟩
    have hlen_c' : c'.length = 2 * n - 5 := hswap.perm.length_eq.symm.trans hlen
    have hlen_take : (c'.take (n - 2)).length = n - 2 := List.length_take_of_le (by omega)
    have hlen_D : D.length = n - 4 := by
      rw [htake] at hlen_take
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_take
      omega
    have hlen_suf : suf.length = n - 3 := by
      rw [← hdrop, List.length_drop, hlen_c']
      omega
    have hcard_comp : (compMap (e₁ :: suf) a).card ≤ n - 1 := by
      have h1 := card_compMap_le_length_add_one (e₁ :: suf) a
      simp only [List.length_cons, hlen_suf] at h1
      omega
    have hex_not_mem : ∃ v : V, v ∉ compMap (e₁ :: suf) a := by
      by_contra hall
      push Not at hall
      have huniv : compMap (e₁ :: suf) a = Finset.univ := by
        ext v; simp [hall v]
      have hcard_eq : (compMap (e₁ :: suf) a).card = n := by
        rw [huniv, Finset.card_univ, hcard]
      omega
    rcases hex_not_mem with ⟨v, hv_not⟩
    refine ⟨v, ?_⟩
    have hknown_eq : knownCard calls v = knownCard c' v := by
      simp [knownCard_def, hswap.gossipState_eq]
    rw [hknown_eq]
    have hc'_eq : c' = (D ++ [e₂]) ++ (e₁ :: suf) := by
      have h1 : c' = c'.take (n - 2) ++ c'.drop (n - 2) := (List.take_append_drop (n - 2) c').symm
      rw [h1, htake, hdrop]
      simp [List.append_assoc]
    have hdrop_n3 : c'.drop (n - 3) = e₁ :: suf := by
      have hlen_De2 : (D ++ [e₂]).length = n - 3 := by
        simp [hlen_D]; omega
      rw [hc'_eq, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append]
    have hno_drop : ∀ e ∈ c'.drop (n - 3), v ∉ e := by
      rw [hdrop_n3]
      intro e he hve
      exact hv_not (ha e he v hve)
    have hle := knownCard_le_of_not_mem_drop (by omega : n - 3 ≤ c'.length) hno_drop
    omega

end Lemma5Consequence

/-- **Counterexample witness for Lemma 5 (`main.tex:114`, `arXiv:2506.17804v1`)**: The literal
printed statement of Lemma 5 asserts that either some don is absent from the first $n - 2$ calls,
or the calls can be permuted by disjoint swaps so that for $1 \le i \le n - 3$, $e_{n-2+i}$ is not
disjoint from all of $e_{n-1}, e_n, \dots, e_{n-3+i}$. On $n = 5$ dons, the valid no-self-gossip
schedule `[s(0, 1), s(1, 2), s(3, 4), s(2, 4), s(1, 3)]` of length $2n - 5 = 5$ has no isolated
don in the first $n - 2 = 3$ calls in any disjoint-swap equivalent schedule, while at $i = 1$ the
literal index range `Finset.Icc (5 - 1) (5 - 3 + 1)` is empty. See
`README.md#formalization-notes`. -/
theorem lemma5_literal_printed_counterexample :
    ∃ calls : List (Sym2 (Fin 5)),
      calls.length = 2 * 5 - 5 ∧
        IsValidCallSeq calls ∧
        (∀ v : Fin 5, ¬ HearsOwnGossip calls v) ∧
        ¬ ∃ c', DisjointSwapEquiv calls c' ∧
          ((∃ v : Fin 5, ∀ e ∈ c'.take (5 - 2), v ∉ e) ∨
            ∀ i ∈ Finset.Icc 1 (5 - 3),
              ∃ j ∈ Finset.Icc (5 - 1) (5 - 3 + i),
                ∃ (hi : 5 - 2 + i - 1 < c'.length) (hj : j - 1 < c'.length) (x : Fin 5),
                  x ∈ c'[j - 1] ∧ x ∈ c'[5 - 2 + i - 1]) := by
  let calls : List (Sym2 (Fin 5)) := [s(0, 1), s(1, 2), s(3, 4), s(2, 4), s(1, 3)]
  have hvalid : IsValidCallSeq calls := by
    simp [calls, isValidCallSeq_iff, Sym2.mk_isDiag_iff]
  have hno_self : ∀ v : Fin 5, ¬ HearsOwnGossip calls v := by
    intro v hself
    rw [hearsOwnGossip_iff_exists_split hvalid] at hself
    rcases hself with ⟨k, hk, x, hxv, h1, h2⟩
    have hk5 : k ≤ 5 := by simpa [calls] using hk
    have hcheck : ∀ (k : ℕ), k ≤ 5 → ∀ v x : Fin 5,
        x ≠ v → v ∈ gossipState (calls.take k) x → x ∉ gossipState (calls.drop k) v := by
      intro k hk
      rcases k with _ | _ | _ | _ | _ | _ | k
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · omega
    exact hcheck k hk5 v x hxv h1 h2
  refine ⟨calls, rfl, hvalid, hno_self, ?_⟩
  let L6 : List (List (Sym2 (Fin 5))) :=
    [[s(0, 1), s(1, 2), s(3, 4), s(2, 4), s(1, 3)],
     [s(0, 1), s(3, 4), s(1, 2), s(2, 4), s(1, 3)],
     [s(3, 4), s(0, 1), s(1, 2), s(2, 4), s(1, 3)],
     [s(0, 1), s(1, 2), s(3, 4), s(1, 3), s(2, 4)],
     [s(0, 1), s(3, 4), s(1, 2), s(1, 3), s(2, 4)],
     [s(3, 4), s(0, 1), s(1, 2), s(1, 3), s(2, 4)]]
  have hstep : ∀ {a b : List (Sym2 (Fin 5))}, a ∈ L6 → DisjointSwapStep a b → b ∈ L6 := by
    intro a b ha hst
    rcases hst with ⟨pre, suf, e₁, e₂, hdisj⟩
    have hlen5 : (pre ++ e₁ :: e₂ :: suf).length = 5 := by
      have hlen_L6 : ∀ l ∈ L6, l.length = 5 := by decide
      exact hlen_L6 _ ha
    have hpre_lt : pre.length < 4 := by simp at hlen5; omega
    let swapAt : List (Sym2 (Fin 5)) → Fin 4 → List (Sym2 (Fin 5)) := fun l i ↦
      l.take (i : ℕ) ++ l[(i : ℕ) + 1]! :: l[(i : ℕ)]! :: l.drop ((i : ℕ) + 2)
    have h1 : (pre ++ e₁ :: e₂ :: suf)[pre.length]! = e₁ := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_append_right (le_refl _)]
      simp
    have h2 : (pre ++ e₁ :: e₂ :: suf)[pre.length + 1]! = e₂ := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_append_right (by omega)]
      simp
    have hb_eq :
        pre ++ e₂ :: e₁ :: suf = swapAt (pre ++ e₁ :: e₂ :: suf) ⟨pre.length, hpre_lt⟩ := by
      dsimp [swapAt]
      have ht : (pre ++ e₁ :: e₂ :: suf).take pre.length = pre := by
        rw [List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]
      have hd : (pre ++ e₁ :: e₂ :: suf).drop (pre.length + 2) = suf := by
        have hcat : pre ++ e₁ :: e₂ :: suf = (pre ++ [e₁, e₂]) ++ suf := by simp
        rw [hcat, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
          List.nil_append]
      rw [ht, hd, h1, h2]
    have hdisj' :
        ∀ x : Fin 5,
          ¬ (x ∈ (pre ++ e₁ :: e₂ :: suf)[pre.length]! ∧
            x ∈ (pre ++ e₁ :: e₂ :: suf)[pre.length + 1]!) := by
      simpa [h1, h2] using hdisj
    have hclosed :
        ∀ l ∈ L6, ∀ i : Fin 4,
          (∀ x : Fin 5, ¬ (x ∈ l[(i : ℕ)]! ∧ x ∈ l[(i : ℕ) + 1]!)) → swapAt l i ∈ L6 := by
      decide
    rw [hb_eq]
    exact hclosed _ ha ⟨pre.length, hpre_lt⟩ hdisj'
  have hmem_L6 : ∀ c', DisjointSwapEquiv calls c' → c' ∈ L6 := by
    intro c' hswap
    rw [disjointSwapEquiv_iff] at hswap
    induction hswap with
    | refl => simp [calls, L6]
    | tail _ hst ih => exact hstep ih hst
  rintro ⟨c', hswap, hiso | hlit⟩
  · have hc'_in : c' ∈ L6 := hmem_L6 c' hswap
    have hcover : ∀ l ∈ L6, ∀ v : Fin 5, ∃ e ∈ l.take 3, v ∈ e := by decide
    rcases hiso with ⟨v, hv⟩
    rcases hcover c' hc'_in v with ⟨e, he, hve⟩
    exact hv e he hve
  · rcases hlit 1 (by decide) with ⟨j, hj, _⟩
    simp at hj

end Papers.arxiv_2506_17804

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Anaïs Denis, Bastien
   Cazaux, "Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the
   Extended Burrows-Wheeler Transform", arXiv:2506.04926, https://arxiv.org/abs/2506.04926.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2506_04926.Defs

import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Best $k$-Restricted Decomposition and eBWT Run Upper Bound

Formalizes Section 4 (`sec:special_linear_partition`, `main.tex:308-380`) and Theorem 2
(`thm:best`, `main.tex:245-247`) of *Decomposing Words for Enhanced Compression: Exploring the
Number of Runs in the Extended Burrows-Wheeler Transform* (`arXiv:2506.04926`).

## Main definitions

- `allWords`: the finite set $\Sigma^p$ of all words of length $p$ over a finite alphabet $\Sigma$.
- `sortedAlphabet`: the sorted list $[a_1, \dots, a_\sigma]$ of letters of $\Sigma$.
- `euclideanPartition`: the Euclidean decomposition $A \in \mathcal{D}_{p-1}(w)$ of
  Proposition 4 (`prop:linear_euclidean_partition`, `main.tex:367-374`).

## Main results

- `prop_remove_one_occurrence`: Proposition 3 (`prop:remove_one_occurrence`, `main.tex:314-320`).
- `corollary_remove_duplicates`: Corollary 1 (`corollary:remove_duplicates`, `main.tex:330-332`).
- `corollary_inclusion`: Corollary 2 (`corollary:inclusion`, `main.tex:337-339`).
- `lemma_all_strings_ebwt`: exact eBWT formula in Lemma 2 (`lemma:all_strings`, `main.tex:348-350`).
- `lemma_all_strings_runs_counterexample`: counterexample to the literal $\rho(\Sigma^p) = \sigma^p$
  claim in `main.tex:349` under `main.tex:92`'s run-transition definition (at $\sigma = 2, p = 1$).
- `lemma_all_strings_rho`: sharp repaired identity $\rho(\Sigma^p) = \sigma^p - 1$ (hence
  $\rho(\Sigma^p) \le \sigma^p$).
- `cor_multiset_equal_size`: Corollary 3 (`cor:multiset_equal_size`, `main.tex:358-360`).
- `prop_linear_euclidean_partition`: Proposition 4 (`prop:linear_euclidean_partition`,
  `main.tex:367-374`).
- `thm_best`: Theorem 2 (`thm:best`, `main.tex:245-247`),
  $\min_{W \in \mathcal{D}_k(w)} \rho(W) \le \sigma^{k+1} + 4k + 2$.
-/

public section

namespace Papers.arxiv_2506_04926

/-! ### Removing Occurrences and Monotonicity (`main.tex:312-343`) -/

section RemoveOccurrence

variable {α : Type*} [LinearOrder α]

/-- Inserting an already-present element `a ∈ s` into `s.sort omegaLe` duplicates `a` in place. -/
private theorem sort_cons_of_mem {s : Multiset (List α)} {a : List α} (ha : a ∈ s) :
    ∃ pre suf : List (List α),
      s.sort omegaLe = pre ++ a :: suf ∧
      (a ::ₘ s).sort omegaLe = pre ++ a :: a :: suf := by
  have hmem : a ∈ s.sort omegaLe := (Multiset.mem_sort _).mpr ha
  obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem
  refine ⟨pre, suf, hsplit, ?_⟩
  have hpair_s : (pre ++ a :: suf).Pairwise omegaLe := hsplit ▸ Multiset.pairwise_sort s omegaLe
  have hpair_dup : (pre ++ a :: a :: suf).Pairwise omegaLe := by
    rw [List.pairwise_append] at hpair_s ⊢
    rcases hpair_s with ⟨hpre, ha_suf, hcross⟩
    rw [List.pairwise_cons] at ha_suf
    refine ⟨hpre, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr ha_suf⟩
      rcases List.mem_cons.mp hy with hya | hy'
      · rw [hya]; exact omegaLe_refl a
      · exact ha_suf.1 y hy'
    · intro x hx y hy
      rcases List.mem_cons.mp hy with hya | hy'
      · rw [hya]; exact hcross x hx a List.mem_cons_self
      · exact hcross x hx y hy'
  have hperm : List.Perm ((a ::ₘ s).sort omegaLe) (pre ++ a :: a :: suf) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hcoe : ((pre ++ a :: suf : List (List α)) : Multiset (List α)) = s := by
      rw [← hsplit, Multiset.sort_eq]
    rw [← hcoe]
    exact Multiset.coe_eq_coe.mpr List.perm_middle.symm
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair_dup

/-- Deleting an element `a` from `(a ::ₘ s).sort omegaLe` corresponds to `List.eraseIdx` at some
position. -/
private theorem exists_eraseIdx_sort_cons (s : Multiset (List α)) (a : List α) :
    ∃ i < ((a ::ₘ s).sort omegaLe).length,
      ((a ::ₘ s).sort omegaLe).eraseIdx i = s.sort omegaLe := by
  have hmem : a ∈ (a ::ₘ s).sort omegaLe := (Multiset.mem_sort _).mpr (Multiset.mem_cons_self a s)
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  refine ⟨i, hi, ?_⟩
  have hsub : List.Sublist (((a ::ₘ s).sort omegaLe).eraseIdx i) ((a ::ₘ s).sort omegaLe) :=
    List.eraseIdx_sublist _ _
  have hpair : (((a ::ₘ s).sort omegaLe).eraseIdx i).Pairwise omegaLe :=
    (Multiset.pairwise_sort _ _).sublist hsub
  have hperm : List.Perm (((a ::ₘ s).sort omegaLe).eraseIdx i) (s.sort omegaLe) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    set L := (a ::ₘ s).sort omegaLe with hL
    have h1 : (L : Multiset (List α)) = a ::ₘ s := by rw [hL, Multiset.sort_eq]
    have hsplit : L = L.take i ++ a :: L.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i L, List.drop_eq_getElem_cons hi]
      rw [hget]
    have h2 : a ::ₘ (L.eraseIdx i : Multiset (List α)) = a ::ₘ s := by
      rw [List.eraseIdx_eq_take_drop_succ, ← h1]
      conv_rhs => rw [hsplit]
      exact Multiset.coe_eq_coe.mpr List.perm_middle.symm
    exact (Multiset.cons_inj_right a).mp h2
  exact hperm.eq_of_pairwise' hpair (Multiset.pairwise_sort _ _)

omit [LinearOrder α] in
private theorem filterMap_eraseIdx_of_forall_isSome {β : Type*} (f : List α → Option β)
    {l : List (List α)} (hsome : ∀ u ∈ l, (f u).isSome) :
    ∀ i : ℕ, (l.eraseIdx i).filterMap f = (l.filterMap f).eraseIdx i := by
  induction l with
  | nil => intro _; simp
  | cons u us ih =>
    intro i
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hsome u List.mem_cons_self)
    have hsome' : ∀ x ∈ us, (f x).isSome := fun x hx => hsome x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero => simp [hc]
    | succ k => simp [hc, ih hsome' k]

/-- Adding a list of nonempty rows that already appear in `s` does not change `runs` of the last
column of `s.sort omegaLe`. -/
private theorem runs_filterMap_sort_add_of_subset (s : Multiset (List α))
    (hs_ne : ∀ u ∈ s, u ≠ []) :
    ∀ l : List (List α), (∀ u ∈ l, u ∈ s) →
      runs (((l : Multiset (List α)) + s).sort omegaLe |>.filterMap List.getLast?) =
      runs ((s.sort omegaLe).filterMap List.getLast?) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons u us ih =>
    intro hsub
    have hu_s : u ∈ s := hsub u List.mem_cons_self
    have hus_s : ∀ x ∈ us, x ∈ s := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hu_in : u ∈ (us : Multiset (List α)) + s := Multiset.mem_add.mpr (Or.inr hu_s)
    have hcons : (((u :: us : List (List α)) : Multiset (List α)) + s) =
        u ::ₘ ((us : Multiset (List α)) + s) := Multiset.cons_add u (us : Multiset (List α)) s
    rw [hcons]
    obtain ⟨pre, suf, h1, h2⟩ := sort_cons_of_mem hu_in
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
      (Option.isSome_iff_ne_none.mpr (mt List.getLast?_eq_none_iff.mp (hs_ne u hu_s)))
    rw [h2, ← ih hus_s, h1]
    simp only [List.filterMap_append, List.filterMap_cons, hc]
    exact runs_insert_dup _ c _

/-- Adding `l.length` nonempty rows to `s` can only increase `runs` of the last column, and by at
most `2 * l.length`. -/
private theorem runs_filterMap_sort_add_le (s : Multiset (List α)) (hs_ne : ∀ u ∈ s, u ≠ []) :
    ∀ l : List (List α), (∀ u ∈ l, u ≠ []) →
      runs ((s.sort omegaLe).filterMap List.getLast?) ≤
        runs (((l : Multiset (List α)) + s).sort omegaLe |>.filterMap List.getLast?) ∧
      runs (((l : Multiset (List α)) + s).sort omegaLe |>.filterMap List.getLast?) -
        runs ((s.sort omegaLe).filterMap List.getLast?) ≤ 2 * l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons u us ih =>
    intro hne
    have hu_ne : u ≠ [] := hne u List.mem_cons_self
    have hus_ne : ∀ x ∈ us, x ≠ [] := fun x hx => hne x (List.mem_cons_of_mem _ hx)
    have hih := ih hus_ne
    set t := (us : Multiset (List α)) + s
    have hcons : (((u :: us : List (List α)) : Multiset (List α)) + s) = u ::ₘ t :=
      Multiset.cons_add u (us : Multiset (List α)) s
    rw [hcons]
    obtain ⟨i, _, herase⟩ := exists_eraseIdx_sort_cons t u
    have hsome : ∀ x ∈ (u ::ₘ t).sort omegaLe, x.getLast?.isSome := by
      intro x hx
      have hx' : x ∈ u ::ₘ t := (Multiset.mem_sort _).mp hx
      have hx_ne : x ≠ [] := by
        rcases Multiset.mem_cons.mp hx' with rfl | hxt
        · exact hu_ne
        · rcases Multiset.mem_add.mp hxt with hxu | hxs
          · exact hus_ne x (Multiset.mem_coe.mp hxu)
          · exact hs_ne x hxs
      exact Option.isSome_iff_ne_none.mpr (mt List.getLast?_eq_none_iff.mp hx_ne)
    have hfilt : (t.sort omegaLe).filterMap List.getLast? =
        (((u ::ₘ t).sort omegaLe).filterMap List.getLast?).eraseIdx i := by
      rw [← herase, filterMap_eraseIdx_of_forall_isSome List.getLast? hsome i]
    have hstep := runs_eraseIdx_le (((u ::ₘ t).sort omegaLe).filterMap List.getLast?) i
    rw [← hfilt] at hstep
    simp only [List.length_cons]
    omega

/-- **Proposition 3** (`prop:remove_one_occurrence`, `main.tex:314-320`): removing one occurrence
of `w ∈ A` from a multiset `A` (yielding `B = A.erase w`) leaves `ρ` unchanged if `A.count w ≥ 2`,
and otherwise satisfies `0 ≤ ρ(A) - ρ(B) ≤ 2 * |w|`. -/
theorem prop_remove_one_occurrence {A : Multiset (List α)} {w : List α} (hw : w ∈ A) :
    let B := A.erase w
    (2 ≤ A.count w → rho A = rho B) ∧
    (rho B ≤ rho A ∧ rho A - rho B ≤ 2 * w.length) := by
  dsimp only
  set B := A.erase w
  have hA : A = w ::ₘ B := (Multiset.cons_erase hw).symm
  have hrotA : ebwtRotations A = (rotations w : Multiset (List α)) + ebwtRotations B := by
    rw [hA, ebwtRotations_cons]
  have hneB : ∀ u ∈ ebwtRotations B, u ≠ [] := fun _ => ne_nil_of_mem_ebwtRotations
  have hneW : ∀ u ∈ rotations w, u ≠ [] := fun _ => ne_nil_of_mem_rotations
  constructor
  · intro hm
    have hwB : w ∈ B := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]
      omega
    have hsub : ∀ u ∈ rotations w, u ∈ ebwtRotations B := fun u hu =>
      mem_ebwtRotations_iff.mpr ⟨w, hwB, hu⟩
    rw [rho_eq_runs_ebwt, rho_eq_runs_ebwt, ebwt_eq_filterMap, ebwt_eq_filterMap,
      ebwtMatrix_eq_sort, ebwtMatrix_eq_sort, hrotA]
    exact runs_filterMap_sort_add_of_subset (ebwtRotations B) hneB (rotations w) hsub
  · rw [rho_eq_runs_ebwt, rho_eq_runs_ebwt, ebwt_eq_filterMap, ebwt_eq_filterMap,
      ebwtMatrix_eq_sort, ebwtMatrix_eq_sort, hrotA]
    have h := runs_filterMap_sort_add_le (ebwtRotations B) hneB (rotations w) hneW
    rwa [length_rotations] at h

/-- **Corollary 1** (`corollary:remove_duplicates`, `main.tex:330-332`): deduplicating a multiset
of strings preserves `ρ`. -/
theorem corollary_remove_duplicates (A : Multiset (List α)) : rho A = rho A.dedup := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hnd : A.Nodup
    · rw [Multiset.dedup_eq_self.mpr hnd]
    · have hex : ∃ w ∈ A, 2 ≤ A.count w := by
        rw [Multiset.nodup_iff_count_le_one] at hnd
        push Not at hnd
        obtain ⟨w, hw⟩ := hnd
        exact ⟨w, Multiset.count_pos.mp (by omega), hw⟩
      obtain ⟨w, hw, hcnt⟩ := hex
      have hstep := (prop_remove_one_occurrence hw).1 hcnt
      have hcard_lt : (A.erase w).card < n := by
        rw [← hcard, Multiset.card_erase_of_mem hw, Nat.pred_eq_sub_one]
        have hpos : 0 < A.card := Multiset.card_pos_iff_exists_mem.mpr ⟨w, hw⟩
        omega
      have hdedup : (A.erase w).dedup = A.dedup := by
        ext u
        by_cases hu : u = w
        · subst hu
          have hmemB : u ∈ A.erase u := by
            rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
          simp only [Multiset.count_dedup, hmemB, hw, ↓reduceIte]
        · simp only [Multiset.count_dedup, Multiset.mem_erase_of_ne hu]
      rw [hstep, ih (A.erase w).card hcard_lt (A.erase w) rfl, hdedup]

/-- General multiset monotonicity: if `B ≤ A`, then `ρ(B) ≤ ρ(A)`. -/
theorem rho_le_of_le {A B : Multiset (List α)} (hBA : B ≤ A) : rho B ≤ rho A := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp hBA
  clear hBA
  induction C using Multiset.induction_on with
  | empty => simp
  | cons w C ih =>
    have hmem : w ∈ B + (w ::ₘ C) := by
      rw [Multiset.add_cons]; exact Multiset.mem_cons_self _ _
    have herase : (B + (w ::ₘ C)).erase w = B + C := by
      rw [Multiset.add_cons, Multiset.erase_cons_head]
    have hstep := (prop_remove_one_occurrence hmem).2.1
    rw [herase] at hstep
    exact le_trans ih hstep

/-- **Corollary 2** (`corollary:inclusion`, `main.tex:337-339`): for sets of strings `B ⊆ A`,
`ρ(B) ≤ ρ(A)`. -/
theorem corollary_inclusion {A B : Finset (List α)} (hBA : B ⊆ A) : rho B.val ≤ rho A.val :=
  rho_le_of_le (Multiset.le_iff_subset B.nodup |>.mpr hBA)

end RemoveOccurrence

/-! ### All Words $\Sigma^p$, Lemma 2, and Theorem 2 (`main.tex:344-380, 245-247`) -/

section BestDecomposition

/-- The finite set $\Sigma^p$ of all words of length `p` over `α` (`main.tex:92, 348`). -/
def allWords (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | p + 1 => (Finset.univ : Finset α).biUnion fun a => (allWords α p).image (a :: ·)

/-- The sorted list of all alphabet letters $[a_1, \dots, a_\sigma]$. -/
def sortedAlphabet (α : Type*) [Fintype α] [LinearOrder α] : List α :=
  (Finset.univ : Finset α).sort (· ≤ ·)

variable {α : Type*} [Fintype α] [LinearOrder α]

theorem mem_allWords {p : ℕ} {w : List α} : w ∈ allWords α p ↔ w.length = p := by
  induction p generalizing w with
  | zero => simp [allWords]
  | succ k ih =>
    simp only [allWords, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, u, rfl, rfl⟩; rfl
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons a u => exact ⟨a, u, by simpa using hlen, rfl⟩

theorem card_allWords (p : ℕ) : (allWords α p).card = (Fintype.card α) ^ p := by
  induction p with
  | zero => simp [allWords]
  | succ k ih =>
    rw [allWords, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (List.cons_injective), ih, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, pow_succ']
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨_, _, hcons⟩ := Finset.mem_image.mp hw2
      exact hab (List.cons.inj hcons).1.symm

theorem length_sortedAlphabet : (sortedAlphabet α).length = Fintype.card α := by
  simp [sortedAlphabet]

theorem pairwise_sortedAlphabet : (sortedAlphabet α).Pairwise (· < ·) := by
  have h1 := (Finset.univ : Finset α).pairwise_sort (· ≤ ·)
  have h2 := (Finset.univ : Finset α).sort_nodup (· ≤ ·)
  exact (h1.and h2).imp fun {a b} h => lt_of_le_of_ne h.1 h.2

/-- Every word `u ∈ Σ^p` occurs with multiplicity `p` in `ebwtRotations (allWords α p).val`. -/
private theorem ebwtRotations_allWords (p : ℕ) :
    ebwtRotations (allWords α p).val = p • (allWords α p).val := by
  refine Multiset.ext.mpr fun u => ?_
  rw [ebwtRotations_eq_bind, Multiset.count_bind, Multiset.count_nsmul]
  by_cases hu : u.length = p
  · have hu_mem : u ∈ (allWords α p).val := mem_allWords.mpr hu
    rw [Multiset.count_eq_one_of_mem (allWords α p).nodup hu_mem, mul_one]
    have hsum : (((allWords α p).val.map fun w =>
        Multiset.count u (rotations w : Multiset (List α))).sum) =
        ∑ w ∈ allWords α p, Multiset.count u (rotations w : Multiset (List α)) := rfl
    rw [hsum]
    have hcount_rot : ∀ w ∈ allWords α p,
        Multiset.count u (rotations w : Multiset (List α)) =
        (Finset.univ.filter fun k : Fin p => w.rotate k.val = u).card := by
      intro w hw
      have hlen : w.length = p := mem_allWords.mp hw
      have hcoe : Multiset.count u (rotations w : Multiset (List α)) = (rotations w).count u := by
        have h1 : ∀ (l : List (List α)), Multiset.count u (l : Multiset (List α)) = l.count u := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            change Multiset.count u (x ::ₘ (xs : Multiset _)) = (x :: xs).count u
            rw [Multiset.count_cons, List.count_cons, ih]
            by_cases hxu : x = u
            · subst hxu; simp
            · simp [hxu, Ne.symm hxu]
        exact h1 _
      rw [hcoe, List.count_eq_countP]
      have hbi : (rotations w).countP (· == u) =
          (Finset.univ.filter fun k : Fin p => w.rotate k.val = u).card := by
        have hlen_r : (rotations w).length = p := by rw [length_rotations, hlen]
        have hsum_l : ∀ l : List (List α),
            l.countP (· == u) = ∑ j : Fin l.length, if l[j.val] = u then 1 else 0 := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            rw [List.countP_cons, ih]
            have hstep : (∑ j : Fin (x :: xs).length, if (x :: xs)[j.val] = u then 1 else 0) =
                (if x = u then 1 else 0) + ∑ j : Fin xs.length, if xs[j.val] = u then 1 else 0 :=
              Fin.sum_univ_succ (fun j : Fin (xs.length + 1) =>
                if (x :: xs)[j.val] = u then 1 else 0)
            rw [hstep, Nat.add_comm]
            by_cases hxu : x = u <;> simp [hxu]
        rw [hsum_l, Finset.card_filter]
        refine Finset.sum_equiv (finCongr hlen_r) (fun _ => by simp) fun j _ => ?_
        simp only [finCongr_apply, Fin.val_cast, getElem_rotations]
      exact hbi
    rw [Finset.sum_congr rfl hcount_rot]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin p,
        (∑ w ∈ allWords α p, if w.rotate k.val = u then 1 else 0) = 1 := by
      intro k
      let w₀ := u.rotate (p - k.val)
      have hw₀_mem : w₀ ∈ allWords α p := mem_allWords.mpr (by simp [w₀, hu])
      have hw₀_rot : w₀.rotate k.val = u := by
        simp only [w₀, List.rotate_rotate]
        rw [Nat.sub_add_cancel (le_of_lt k.isLt), ← hu, List.rotate_length]
      rw [Finset.sum_eq_single w₀]
      · simp [hw₀_rot]
      · intro w _ hne
        have hnot : w.rotate k.val ≠ u := fun h =>
          hne (List.rotate_injective k.val (h.trans hw₀_rot.symm))
        simp [hnot]
      · intro hnot; exact absurd hw₀_mem hnot
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    simp
  · have hu_nmem : u ∉ (allWords α p).val := fun h => hu (mem_allWords.mp h)
    rw [Multiset.count_eq_zero_of_notMem hu_nmem, mul_zero]
    have hms_zero : ∀ s : Multiset ℕ, (∀ m ∈ s, m = 0) → s.sum = 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons x xs ih =>
        intro h
        rw [Multiset.sum_cons, h x (Multiset.mem_cons_self _ _),
          ih fun y hy => h y (Multiset.mem_cons_of_mem hy)]
    exact hms_zero
      ((allWords α p).val.map fun w => Multiset.count u (rotations w : Multiset (List α)))
      fun m hm => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hm
        rw [Multiset.count_eq_zero]
        intro hmem
        have hlen := length_of_mem_rotations (Multiset.mem_coe.mp hmem)
        exact hu (hlen.trans (mem_allWords.mp hw))

omit [Fintype α] in
private theorem append_singleton_lt_append_singleton (pref : List α) {c₁ c₂ : α} (h : c₁ < c₂) :
    pref ++ [c₁] < pref ++ [c₂] := by
  induction pref with
  | nil => exact List.cons_lt_cons_iff.mpr (Or.inl h)
  | cons x xs ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

omit [Fintype α] [LinearOrder α] in
private theorem count_flatMap_eq_sum {β : Type*} [DecidableEq α] (u : List α) (l : List β)
    (f : β → List (List α)) :
    (l.flatMap f).count u = (l.map fun x => (f x).count u).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]

omit [Fintype α] [LinearOrder α] in
private theorem sum_map_eq_single {β : Type*} (l : List β) (hnd : l.Nodup)
    (f : β → ℕ) (x₀ : β) (hx₀ : x₀ ∈ l) (hzero : ∀ x ∈ l, x ≠ x₀ → f x = 0) :
    (l.map f).sum = f x₀ := by
  induction l with
  | nil => simp at hx₀
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hx₀'
    · have hrest : (xs.map f).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hzero z (List.mem_cons_of_mem _ hz) (fun heq => hnd.1 (heq ▸ hz))
      rw [hrest, Nat.add_zero]
    · have hfx : f x = 0 := hzero x List.mem_cons_self (fun heq => hnd.1 (heq ▸ hx₀'))
      rw [hfx, Nat.zero_add]
      exact ih hnd.2 hx₀' (fun z hz hne => hzero z (List.mem_cons_of_mem _ hz) hne)

/-- The explicit sorted eBWT matrix of `Σ^p`: for each `pref ∈ Σ^{p-1}` (in lex order) and each
`c ∈ Σ` (in ascending order), `p` copies of `pref ++ [c]`. -/
private theorem ebwtMatrix_allWords {p : ℕ} (hp : 1 ≤ p) :
    ebwtMatrix (allWords α p).val =
      ((allWords α (p - 1)).sort (· ≤ ·)).flatMap fun pref =>
        (sortedAlphabet α).flatMap fun c => List.replicate p (pref ++ [c]) := by
  let L := ((allWords α (p - 1)).sort (· ≤ ·)).flatMap fun pref =>
    (sortedAlphabet α).flatMap fun c => List.replicate p (pref ++ [c])
  rw [ebwtMatrix_eq_sort, ebwtRotations_allWords p]
  have hlen_L : ∀ u ∈ L, u.length = p := by
    intro u hu
    simp only [L, List.mem_flatMap, List.mem_replicate] at hu
    obtain ⟨pref, hpref, c, _, _, rfl⟩ := hu
    have hpl : pref.length = p - 1 := mem_allWords.mp ((Finset.mem_sort _).mp hpref)
    simp [hpl]; omega
  -- Check L is sorted in omegaLe (equivalently lex order since all elements have length p).
  have hpair_L : L.Pairwise omegaLe := by
    have hpair_lex : L.Pairwise (· ≤ ·) := by
      refine List.pairwise_flatMap.mpr ⟨fun pref _ => ?_, ?_⟩
      · refine List.pairwise_flatMap.mpr ⟨fun c _ => ?_, ?_⟩
        · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
        · refine pairwise_sortedAlphabet.imp_of_mem fun {c₁ c₂} _ _ hlt u₁ hu₁ u₂ hu₂ => ?_
          rw [List.mem_replicate] at hu₁ hu₂
          rw [hu₁.2, hu₂.2]
          exact le_of_lt (append_singleton_lt_append_singleton pref hlt)
      · refine (((allWords α (p - 1)).pairwise_sort (· ≤ ·)).and
          ((allWords α (p - 1)).sort_nodup (· ≤ ·))).imp_of_mem
            fun {p₁ p₂} hp₁ hp₂ hlt u₁ hu₁ u₂ hu₂ => ?_
        have hlt' : p₁ < p₂ := lt_of_le_of_ne hlt.1 hlt.2
        have hlen_eq : p₁.length = p₂.length :=
          (mem_allWords.mp ((Finset.mem_sort _).mp hp₁)).trans
            (mem_allWords.mp ((Finset.mem_sort _).mp hp₂)).symm
        simp only [List.mem_flatMap, List.mem_replicate] at hu₁ hu₂
        obtain ⟨c₁, _, _, rfl⟩ := hu₁
        obtain ⟨c₂, _, _, rfl⟩ := hu₂
        exact le_of_lt (List.append_lt_append_of_lt_of_length_eq hlt' hlen_eq [c₁] [c₂])
    refine (List.Pairwise.and_mem.mp hpair_lex).imp ?_
    rintro u v ⟨hu, hv, huv⟩
    exact (omegaLe_iff_le_of_length_eq ((hlen_L u hu).trans (hlen_L v hv).symm)).mpr huv
  -- Check L has the exact same multiset as p • (allWords α p).val.
  have hperm : List.Perm ((p • (allWords α p).val).sort omegaLe) L := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    refine Multiset.ext.mpr fun u => ?_
    rw [Multiset.count_nsmul]
    have hcoe_cnt : Multiset.count u (L : Multiset (List α)) = L.count u := by
      have h1 : ∀ l : List (List α), Multiset.count u (l : Multiset (List α)) = l.count u := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          change Multiset.count u (x ::ₘ (xs : Multiset _)) = (x :: xs).count u
          rw [Multiset.count_cons, List.count_cons, ih]
          by_cases hxu : x = u
          · subst hxu; simp
          · simp [hxu, Ne.symm hxu]
      exact h1 L
    rw [hcoe_cnt]
    by_cases hu : u.length = p
    · have hu_mem : u ∈ (allWords α p).val := mem_allWords.mpr hu
      rw [Multiset.count_eq_one_of_mem (allWords α p).nodup hu_mem, mul_one]
      have hu_ne : u ≠ [] := by intro h; simp [h] at hu; omega
      let pref₀ := u.dropLast
      let c₀ := u.getLast hu_ne
      have hu_split : u = pref₀ ++ [c₀] := (List.dropLast_append_getLast hu_ne).symm
      have hpref₀_mem : pref₀ ∈ (allWords α (p - 1)).sort (· ≤ ·) :=
        (Finset.mem_sort _).mpr (mem_allWords.mpr (by simp [pref₀, hu]))
      have hc₀_mem : c₀ ∈ sortedAlphabet α := (Finset.mem_sort _).mpr (Finset.mem_univ _)
      dsimp only [L]
      rw [count_flatMap_eq_sum]
      have houter := sum_map_eq_single _ ((allWords α (p - 1)).sort_nodup (· ≤ ·))
        (fun pref => ((sortedAlphabet α).flatMap fun c => List.replicate p (pref ++ [c])).count u)
        pref₀ hpref₀_mem fun pref _ hne => by
          rw [List.count_eq_zero]
          intro hmem
          simp only [List.mem_flatMap, List.mem_replicate] at hmem
          obtain ⟨c, _, _, heq⟩ := hmem
          have h1 := congrArg List.dropLast (heq.symm.trans hu_split)
          simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
            List.append_nil] at h1
          exact hne h1
      rw [houter, count_flatMap_eq_sum]
      have hinner := sum_map_eq_single (sortedAlphabet α)
        ((Finset.univ : Finset α).sort_nodup (· ≤ ·))
        (fun c => (List.replicate p (pref₀ ++ [c])).count u)
        c₀ hc₀_mem fun c _ hne => by
          rw [List.count_eq_zero]
          intro hmem
          rw [List.mem_replicate] at hmem
          have h1 := congrArg List.getLast? (hmem.2.symm.trans hu_split)
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.some.injEq] at h1
          exact hne h1
      rw [hinner, hu_split]
      simp
    · have hu_nmem : u ∉ (allWords α p).val := fun h => hu (mem_allWords.mp h)
      rw [Multiset.count_eq_zero_of_notMem hu_nmem, mul_zero]
      exact (List.count_eq_zero.mpr fun hmem => hu (hlen_L u hmem)).symm
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair_L

omit [Fintype α] [LinearOrder α] in
private theorem filterMap_flatMap_getLast? {β : Type*} (l : List β) (f : β → List (List α)) :
    (l.flatMap f).filterMap List.getLast? = l.flatMap fun x => (f x).filterMap List.getLast? := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.filterMap_append, ih]

omit [Fintype α] [LinearOrder α] in
private theorem flatMap_const_eq_wordPow {β : Type*} (l : List β) (v : List α) :
    l.flatMap (fun _ => v) = wordPow v l.length := by
  induction l with
  | nil => simp
  | cons _ xs ih => rw [List.flatMap_cons, ih, List.length_cons, wordPow_succ]

/-- **Lemma 2, Part 1** (`lemma:all_strings`, `main.tex:348-350`): for any $p \ge 1$,
$\texttt{ebwt}(\Sigma^p) = (a_1^p \cdots a_\sigma^p)^{\sigma^{p-1}}$. -/
theorem lemma_all_strings_ebwt {p : ℕ} (hp : 1 ≤ p) :
    ebwt (allWords α p).val =
      wordPow ((sortedAlphabet α).flatMap (List.replicate p)) ((Fintype.card α) ^ (p - 1)) := by
  rw [ebwt_eq_filterMap, ebwtMatrix_allWords hp, filterMap_flatMap_getLast?]
  have hinner : ∀ pref : List α,
      ((sortedAlphabet α).flatMap fun c => List.replicate p (pref ++ [c])).filterMap
        List.getLast? = (sortedAlphabet α).flatMap (List.replicate p) := by
    intro pref
    rw [filterMap_flatMap_getLast?]
    congr 1
    funext c
    have hrep : ∀ m : ℕ, (List.replicate m (pref ++ [c])).filterMap List.getLast? =
        List.replicate m c := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.filterMap_cons,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, ih]
    exact hrep p
  simp_rw [hinner]
  rw [flatMap_const_eq_wordPow, Finset.length_sort, card_allWords]

/-- Counterexample to the literal $\rho(\Sigma^p) = \sigma^p$ claim in Lemma 2
(`lemma:all_strings`, `main.tex:349`) under the paper's explicit run-transition definition
$\texttt{runs}(w) = \sum_{i=1}^{n-1} \mathbf{1}_{a_i \neq a_{i+1}}$ (`main.tex:92`):
for the binary alphabet `Bool` ($\sigma = 2$) and $p = 1$, $\texttt{ebwt}(\Sigma^1) = ab$ has
$\rho(\Sigma^1) = 1 \neq 2^1$. -/
theorem lemma_all_strings_runs_counterexample :
    rho (allWords Bool 1).val = 1 ∧ rho (allWords Bool 1).val ≠ (Fintype.card Bool) ^ 1 := by
  have hebwt := lemma_all_strings_ebwt (α := Bool) (p := 1) le_rfl
  have halpha : sortedAlphabet Bool = [false, true] := by
    have hperm : List.Perm (sortedAlphabet Bool) [false, true] := by
      refine (List.perm_ext_iff_of_nodup ((Finset.univ : Finset Bool).sort_nodup (· ≤ ·))
        (by decide)).mpr fun b => ?_
      cases b <;> simp
    exact hperm.eq_of_pairwise' ((Finset.univ : Finset Bool).pairwise_sort (· ≤ ·)) (by decide)
  rw [rho_eq_runs_ebwt, hebwt, halpha]
  simp

omit [Fintype α] in
private theorem runs_flatMap_replicate_nodup {p : ℕ} (hp : 1 ≤ p) :
    ∀ (l : List α), l.Pairwise (· ≠ ·) →
      runs (l.flatMap (List.replicate p)) = l.length - 1 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    rw [List.flatMap_cons]
    cases t with
    | nil => simp
    | cons b l' =>
      have hab : a ≠ b := hpair.1 b List.mem_cons_self
      have hne1 : List.replicate p a ≠ [] := by simp; omega
      have hne2 : ((b :: l').flatMap (List.replicate p)) ≠ [] := by
        rw [List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil (by simp; omega) _
      rw [runs_append_of_ne_nil hne1 hne2, runs_replicate, ih hpair.2]
      have hlast : (List.replicate p a).getLast hne1 = a := by
        cases p with
        | zero => omega
        | succ k => simp
      have hhead : ((b :: l').flatMap (List.replicate p)).head hne2 = b := by
        cases p with
        | zero => omega
        | succ k => simp [List.flatMap_cons, List.replicate_succ]
      rw [hlast, hhead]
      simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, List.length_cons]
      omega

/-- **Lemma 2, Part 2 (sharp repair)** (`lemma:all_strings`, `main.tex:348-350`): under the
run-transition definition `runs` (`main.tex:92`), $\rho(\Sigma^p) = \sigma^p - 1$ for all $p \ge 1$
(and in particular $\rho(\Sigma^p) \le \sigma^p$). -/
theorem lemma_all_strings_rho {p : ℕ} (hp : 1 ≤ p) :
    rho (allWords α p).val = (Fintype.card α) ^ p - 1 := by
  rw [rho_eq_runs_ebwt, lemma_all_strings_ebwt hp]
  set block := (sortedAlphabet α).flatMap (List.replicate p)
  set m := (Fintype.card α) ^ (p - 1)
  have hpair_ne : (sortedAlphabet α).Pairwise (· ≠ ·) :=
    pairwise_sortedAlphabet.imp fun h => ne_of_lt h
  have hruns_block : runs block = Fintype.card α - 1 := by
    rw [runs_flatMap_replicate_nodup hp (sortedAlphabet α) hpair_ne, length_sortedAlphabet]
  by_cases hcard0 : Fintype.card α = 0
  · have hzero : (Fintype.card α) ^ p = 0 := by rw [hcard0]; exact zero_pow (by omega)
    have hblock_nil : block = [] := by
      have : sortedAlphabet α = [] := List.eq_nil_of_length_eq_zero
        (by rw [length_sortedAlphabet, hcard0])
      simp [block, this]
    rw [hzero, hblock_nil]
    have : wordPow ([] : List α) m = [] := by
      induction m with
      | zero => simp
      | succ k ih => simp [wordPow_succ, ih]
    rw [this]; simp
  · by_cases hcard1 : Fintype.card α = 1
    · have hpow1 : (Fintype.card α) ^ p = 1 := by rw [hcard1]; simp
      have hm1 : m = 1 := by simp [m, hcard1]
      rw [hpow1, hm1, wordPow_one, hruns_block, hcard1]
    · have hcard2 : 2 ≤ Fintype.card α := by omega
      have hlen_alpha : 2 ≤ (sortedAlphabet α).length := by rw [length_sortedAlphabet]; exact hcard2
      have hblock_ne : block ≠ [] := by
        obtain ⟨a, l', halpha⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (by omega : 0 < (sortedAlphabet α).length))
        simp only [block, halpha, List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil (by simp; omega) _
      have hhead_ne_last : block.getLast hblock_ne ≠ block.head hblock_ne := by
        have hlen_pos : 0 < (sortedAlphabet α).length := by omega
        have halpha_ne : sortedAlphabet α ≠ [] := List.ne_nil_of_length_pos hlen_pos
        have hfirst : block.head hblock_ne = (sortedAlphabet α)[0]'hlen_pos := by
          obtain ⟨a, l', halpha⟩ := List.exists_cons_of_ne_nil halpha_ne
          cases p with
          | zero => omega
          | succ k => simp [block, halpha, List.flatMap_cons, List.replicate_succ]
        have hlast : block.getLast hblock_ne =
            (sortedAlphabet α)[(sortedAlphabet α).length - 1]'(by omega) := by
          obtain ⟨l', b, halpha⟩ : ∃ l' b, sortedAlphabet α = l' ++ [b] :=
            ⟨(sortedAlphabet α).dropLast, (sortedAlphabet α).getLast halpha_ne,
              (List.dropLast_append_getLast halpha_ne).symm⟩
          have hrep_ne : List.replicate p b ≠ [] := by simp; omega
          have hb : block.getLast hblock_ne = b := by
            simp only [block, halpha, List.flatMap_append, List.flatMap_singleton]
            rw [List.getLast_append_of_ne_nil _ hrep_ne]
            cases p with
            | zero => omega
            | succ k => simp
          rw [hb]
          simp [halpha]
        rw [hfirst, hlast]
        have hlt := List.pairwise_iff_getElem.mp pairwise_sortedAlphabet
          0 ((sortedAlphabet α).length - 1) hlen_pos (by omega) (by omega)
        exact ne_of_gt hlt
      have hruns_pow : ∀ k : ℕ, 1 ≤ k →
          runs (wordPow block k) = k * runs block + (k - 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero => simp
          | succ j' =>
            have hne_tail : wordPow block (j' + 1) ≠ [] := wordPow_ne_nil hblock_ne (by omega)
            rw [wordPow_succ, runs_append_of_ne_nil hblock_ne hne_tail, ih (by omega)]
            have hhead_pow : (wordPow block (j' + 1)).head hne_tail = block.head hblock_ne := by
              have h1 : (wordPow block (j' + 1)).head? = some (block.head hblock_ne) := by
                rw [wordPow_succ, List.head?_append_of_ne_nil _ hblock_ne,
                  List.head?_eq_some_head hblock_ne]
              rw [List.head?_eq_some_head hne_tail] at h1
              exact Option.some.inj h1
            rw [hhead_pow]
            simp only [hhead_ne_last, ne_eq, not_false_eq_true, ↓reduceIte]
            have hadd : (j' + 1 + 1) * runs block = runs block + (j' + 1) * runs block := by ring
            omega
      have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
      rw [hruns_pow m hm_pos, hruns_block]
      have hpow_eq : (Fintype.card α) ^ p = m * Fintype.card α := by
        have h1 : p = (p - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
      rw [hpow_eq]
      have hmul_sub : m * (Fintype.card α - 1) + (m - 1) = m * Fintype.card α - 1 := by
        have h1 : m * (Fintype.card α - 1) + m = m * Fintype.card α := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        omega
      exact hmul_sub

/-- **Corollary 3** (`cor:multiset_equal_size`, `main.tex:358-360`): if every word in a multiset
`A` has length `p ≥ 1`, then $\rho(A) \le \sigma^p$. -/
theorem cor_multiset_equal_size {p : ℕ} (hp : 1 ≤ p) {A : Multiset (List α)}
    (hA : ∀ w ∈ A, w.length = p) : rho A ≤ (Fintype.card α) ^ p := by
  rw [corollary_remove_duplicates A]
  have hle : A.dedup ≤ (allWords α p).val := by
    rw [Multiset.le_iff_subset (Multiset.nodup_dedup A)]
    intro w hw
    exact mem_allWords.mpr (hA w (Multiset.mem_dedup.mp hw))
  calc rho A.dedup ≤ rho (allWords α p).val := rho_le_of_le hle
    _ = (Fintype.card α) ^ p - 1 := lemma_all_strings_rho hp
    _ ≤ (Fintype.card α) ^ p := Nat.sub_le _ _

omit [Fintype α] [LinearOrder α] in
/-- The Euclidean partition $A = [w_1, \dots, w_q]$ of Proposition 4
(`prop:linear_euclidean_partition`, `main.tex:367-374`): for $n = pq + r$ with $q \ge 1$ and
$0 \le r < p$, the first $q - 1$ factors have length $p$ and the last factor has length $p + r$. -/
def euclideanPartition (p : ℕ) (w : List α) : List (List α) :=
  splitByLengths (List.replicate (w.length / p - 1) p ++ [p + w.length % p]) w

omit [Fintype α] in
theorem euclideanPartition_mem_kRestrictedDecomps {p : ℕ} (hp : 1 ≤ p) {w : List α}
    (hw : p ≤ w.length) :
    euclideanPartition p w ∈ kRestrictedDecomps (p - 1) w := by
  have hq_pos : 1 ≤ w.length / p := Nat.div_pos hw hp
  have hsum : (List.replicate (w.length / p - 1) p ++ [p + w.length % p]).sum = w.length := by
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton]
    have hmul : (w.length / p - 1) * p + p = w.length / p * p := by
      calc (w.length / p - 1) * p + p = (w.length / p - 1 + 1) * p := by ring
        _ = w.length / p * p := by rw [Nat.sub_add_cancel hq_pos]
    have hdm : w.length / p * p + w.length % p = w.length := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod w.length p
    omega
  rw [mem_kRestrictedDecomps]
  refine ⟨flatten_splitByLengths _ w hsum, fun u hu => ?_⟩
  have hlen_mem : u.length ∈ List.replicate (w.length / p - 1) p ++ [p + w.length % p] := by
    rw [← map_length_splitByLengths _ w hsum]
    exact List.mem_map_of_mem hu
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hlen_mem
  rcases hlen_mem with ⟨_, heq⟩ | heq <;> omega

/-- **Proposition 4** (`prop:linear_euclidean_partition`, `main.tex:367-374`): for $p \ge 1$ and
$w \in \Sigma^n$ with $n = pq + r$, $q \ge 1$, $0 \le r < p$, the Euclidean partition
$A \in \mathcal{D}_{p-1}(w)$ satisfies $\rho(A) \le \sigma^p + 2(p + r)$. -/
theorem prop_linear_euclidean_partition {p : ℕ} (hp : 1 ≤ p) {w : List α} (hw : p ≤ w.length) :
    rho (euclideanPartition p w : Multiset (List α)) ≤
      (Fintype.card α) ^ p + 2 * (p + w.length % p) := by
  have hq_pos : 1 ≤ w.length / p := Nat.div_pos hw hp
  set q := w.length / p
  set r := w.length % p
  have hdm : p * q + r = w.length := Nat.div_add_mod w.length p
  have hmul : (q - 1) * p + p = p * q := by
    calc (q - 1) * p + p = (q - 1 + 1) * p := by ring
      _ = q * p := by rw [Nat.sub_add_cancel hq_pos]
      _ = p * q := Nat.mul_comm _ _
  have hsplit_append : ∀ (ts₁ ts₂ : List ℕ) (x : List α),
      splitByLengths (ts₁ ++ ts₂) x =
        splitByLengths ts₁ x ++ splitByLengths ts₂ (x.drop ts₁.sum) := by
    intro ts₁
    induction ts₁ with
    | nil => intro _ _; simp
    | cons t ts ih =>
      intro ts₂ x
      rw [List.cons_append, splitByLengths_cons, ih, splitByLengths_cons, List.sum_cons,
        List.drop_drop, Nat.add_comm t]
      rfl
  let Blist := splitByLengths (List.replicate (q - 1) p) w
  let wq := (w.drop ((q - 1) * p)).take (p + r)
  have hA_eq : euclideanPartition p w = Blist ++ [wq] := by
    rw [euclideanPartition, hsplit_append]
    simp only [List.sum_replicate, smul_eq_mul, splitByLengths_cons, splitByLengths_nil,
      Blist, wq, q, r]
  have hwq_len : wq.length = p + r := by
    simp only [wq, List.length_take, List.length_drop]
    omega
  have hB_len : ∀ u ∈ Blist, u.length = p := by
    intro u hu
    have hle : (List.replicate (q - 1) p).sum ≤ w.length := by
      simp only [List.sum_replicate, smul_eq_mul]
      omega
    have hmap : Blist.map List.length = List.replicate (q - 1) p := by
      have h1 : Blist = splitByLengths (List.replicate (q - 1) p)
          (w.take (List.replicate (q - 1) p).sum) := by
        have htake_eq : ∀ (ts : List ℕ) (x : List α),
            splitByLengths ts (x.take ts.sum) = splitByLengths ts x := by
          intro ts
          induction ts with
          | nil => intro _; simp
          | cons t ts' ih =>
            intro x
            simp only [List.sum_cons, splitByLengths_cons, List.take_take,
              Nat.min_eq_left (Nat.le_add_right t ts'.sum), List.drop_take]
            rw [Nat.add_sub_cancel_left, ih (x.drop t)]
        exact (htake_eq _ _).symm
      have hlen_take : (w.take (List.replicate (q - 1) p).sum).length =
          (List.replicate (q - 1) p).sum := List.length_take_of_le hle
      rw [h1, map_length_splitByLengths _ _ hlen_take.symm]
    have hmem : u.length ∈ List.replicate (q - 1) p := by
      rw [← hmap]; exact List.mem_map_of_mem hu
    exact (List.mem_replicate.mp hmem).2
  have hrhoB : rho (Blist : Multiset (List α)) ≤ (Fintype.card α) ^ p :=
    cor_multiset_equal_size hp (fun u hu => hB_len u (Multiset.mem_coe.mp hu))
  have hA_ms : (euclideanPartition p w : Multiset (List α)) =
      wq ::ₘ (Blist : Multiset (List α)) := by
    rw [hA_eq, ← Multiset.coe_add]
    simp [add_comm]
  have hmem_wq : wq ∈ (euclideanPartition p w : Multiset (List α)) := by
    rw [hA_ms]; exact Multiset.mem_cons_self _ _
  have herase_wq : (euclideanPartition p w : Multiset (List α)).erase wq =
      (Blist : Multiset (List α)) := by
    rw [hA_ms, Multiset.erase_cons_head]
  have hstep := (prop_remove_one_occurrence hmem_wq).2.2
  rw [herase_wq, hwq_len] at hstep
  omega

/-- **Theorem 2** (`thm:best`, `main.tex:245-247`): for any $k \ge 1$ and any word $w \in \Sigma^*$
with $|w| > k$ (so that $\mathcal{D}_k(w)$ is nonempty),
$\min_{W \in \mathcal{D}_k(w)} \rho(W) \le \sigma^{k+1} + 4k + 2$. -/
theorem thm_best {k : ℕ} (hk : 1 ≤ k) (w : List α) (hw : k < w.length) :
    minRho k w (kRestrictedDecomps_nonempty_of_lt hw) ≤
      (Fintype.card α) ^ (k + 1) + 4 * k + 2 := by
  have hp : 1 ≤ k + 1 := by omega
  have hpw : k + 1 ≤ w.length := hw
  have hmem : euclideanPartition (k + 1) w ∈ kRestrictedDecomps k w := by
    simpa using euclideanPartition_mem_kRestrictedDecomps hp hpw
  have hmin := minRho_le (kRestrictedDecomps_nonempty_of_lt hw) hmem
  have hprop := prop_linear_euclidean_partition hp hpw
  have hrem : w.length % (k + 1) ≤ k := by
    have := Nat.mod_lt w.length (by omega : 0 < k + 1)
    omega
  omega

end BestDecomposition

end Papers.arxiv_2506_04926

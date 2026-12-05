module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerry Toft, "A new minor-closed class of
   transversal matroids", arXiv:2511.13089 (v1), https://arxiv.org/abs/2511.13089. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13089.PathCircularContractionDefs

import Mathlib.Data.List.TakeWhile

/-!
# Case B Validity for Contracted Paths

Formalization of Case B (`2 ≤ (P b₀).verts.length` and `∀ v ∈ (P b₀).verts, v ∈ (P b).verts`) and
full `ValidContractedList` verification for `contractedVertsList` in Section 4 (lines 689–791) of
Gerry Toft, *A new minor-closed class of transversal matroids* (`arXiv:2511.13089v1`), building on
`Papers.arxiv_2511_13089.PathCircularContractionDefs` with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_13089.caseB_valid_and_mem`: verifies `ValidContractedList` for
  `contractedVertsSubset (P b₀) (P b)` when `2 ≤ (P b₀).verts.length` and every vertex of `P b₀`
  lies on `P b` (covering contiguous traversals, cyclic wrap-arounds, and external-bridge
  rearrangements).
- `Papers.arxiv_2511_13089.contractedVertsList_valid`: combines `caseA_valid_and_mem` and
  `caseB_valid_and_mem` to establish `ValidContractedList (P b₀) (P b)
  (contractedVertsList (P b₀) (P b))` whenever `2 ≤ (P b₀).verts.length`.

## Source correspondence

In `transversal2.tex` (Section 4, `\label{minorclosed}`): validates
the repaired contracted path construction $\mathcal{P}'$ (line 691) in preparation for Lemma 4.1
(`\label{lem: p' path circular}`, lines 777–791).
-/

public section

namespace Papers.arxiv_2511_13089

open Set Function

/-! ### 1. Case B Analysis and `ValidContractedList` Verification -/

private lemma isChain_cycle_perm_cases {k : ℕ} (hk3 : 3 ≤ k) {l : List ℕ} (hlen : l.length = k)
    (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < k)
    (hch : l.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x ∨
      (x = 0 ∧ y = k - 1) ∨ (x = k - 1 ∧ y = 0)))
    (hne1 : l ≠ List.range k) (hne2 : l ≠ (List.range k).reverse) :
    (∃ (s : ℕ) (hs : s + 1 < l.length), (l[s]'(Nat.lt_of_succ_lt hs) = 0 ∧ l[s + 1]'hs = k - 1) ∨
      (l[s]'(Nat.lt_of_succ_lt hs) = k - 1 ∧ l[s + 1]'hs = 0)) ∧
    ∃ c : ℕ, c + 1 < k ∧
      ((l.head (List.ne_nil_of_length_pos (by omega)) = c ∧
        l.getLast (List.ne_nil_of_length_pos (by omega)) = c + 1) ∨
       (l.head (List.ne_nil_of_length_pos (by omega)) = c + 1 ∧
        l.getLast (List.ne_nil_of_length_pos (by omega)) = c)) := by
  classical
  have hfin : l.toFinset = Finset.range k := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx)))
    (by rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen])
  have h0mem : 0 ∈ l := List.mem_toFinset.mp (hfin ▸ Finset.mem_range.mpr (by omega))
  have hex : ∃ (s : ℕ) (hs : s + 1 < l.length),
      (l[s]'(Nat.lt_of_succ_lt hs) = 0 ∧ l[s + 1]'hs = k - 1) ∨
      (l[s]'(Nat.lt_of_succ_lt hs) = k - 1 ∧ l[s + 1]'hs = 0) := by
    by_contra hno
    have hpm : l.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x) :=
      List.isChain_iff_getElem.mpr fun s hs ↦
        (List.isChain_iff_getElem.mp hch s hs).elim Or.inl fun h ↦ h.elim Or.inr fun h ↦
          h.elim (fun h1 ↦ (hno ⟨s, hs, Or.inl h1⟩).elim) (fun h2 ↦ (hno ⟨s, hs, Or.inr h2⟩).elim)
    obtain ⟨s, hs, hs0⟩ := List.mem_iff_getElem.mp h0mem
    by_cases hsz : s = 0
    · exact hne1 (hlen ▸ isChain_pm_one_nodup_head_zero (List.ne_nil_of_length_pos (by omega))
        hnd (by rw [List.head_eq_getElem_zero]; simpa [hsz] using hs0) hpm)
    · by_cases hst : s = k - 1
      · have hrev := isChain_pm_one_nodup_head_zero (l := l.reverse)
          (List.reverse_ne_nil_iff.mpr (List.ne_nil_of_length_pos (by omega)))
          (List.nodup_reverse.mpr hnd)
          (by rw [List.head_reverse, List.getLast_eq_getElem]; simpa [hlen, hst] using hs0)
          (List.isChain_reverse.mpr (hpm.imp fun _ _ h ↦ h.symm))
        rw [List.length_reverse, hlen] at hrev; exact hne2 (by rw [← List.reverse_reverse l, hrev])
      · have hp1 := List.isChain_iff_getElem.mp hpm (s - 1) (by omega)
        have hp2 := List.isChain_iff_getElem.mp hpm s (by omega)
        simp only [(by omega : s - 1 + 1 = s), hs0] at hp1; rw [hs0] at hp2
        have := (hnd.getElem_inj_iff).mp ((by omega : l[s - 1]'(by omega) = 1).trans
          (by omega : 1 = l[s + 1]'(by omega))); omega
  obtain ⟨s, hs, hwrap⟩ := hex; refine ⟨⟨s, hs, hwrap⟩, ?_⟩
  have hnots (t : ℕ) (ht : t + 1 < l.length) (hne : t ≠ s) :
      l[t]'(Nat.lt_of_succ_lt ht) + 1 = l[t + 1]'ht ∨
      l[t + 1]'ht + 1 = l[t]'(Nat.lt_of_succ_lt ht) := by
    rcases List.isChain_iff_getElem.mp hch t ht with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rcases hwrap with ⟨hw0, hwk⟩ | ⟨hwk, hw0⟩
      · exact absurd ((hnd.getElem_inj_iff).mp (h.1.trans hw0.symm)) hne
      · have := (hnd.getElem_inj_iff).mp (h.1.trans hw0.symm)
        have := (hnd.getElem_inj_iff).mp (h.2.trans hwk.symm); omega
    · rcases hwrap with ⟨hw0, hwk⟩ | ⟨hwk, hw0⟩
      · have := (hnd.getElem_inj_iff).mp (h.1.trans hwk.symm)
        have := (hnd.getElem_inj_iff).mp (h.2.trans hw0.symm); omega
      · exact absurd ((hnd.getElem_inj_iff).mp (h.1.trans hwk.symm)) hne
  let l₁ := l.take (s + 1); let l₂ := l.drop (s + 1)
  have hl₁_len : l₁.length = s + 1 := List.length_take_of_le (le_of_lt hs)
  have hl₂_len : l₂.length = k - (s + 1) := by simp [l₂, hlen]
  have hl₁_ne : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl₂_ne : l₂ ≠ [] := List.ne_nil_of_length_pos (by rw [hl₂_len]; omega)
  have hl₁_ch : l₁.reverse.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x) := List.isChain_reverse.mpr
    (((List.isChain_iff_getElem (R := fun x y ↦ x + 1 = y ∨ y + 1 = x)).mpr fun t ht ↦ by
      simp only [l₁, List.length_take] at ht; simp only [l₁, List.getElem_take]
      exact hnots t (by omega) (by omega)).imp fun _ _ h ↦ h.symm)
  have hl₂_ch : l₂.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x) := List.isChain_iff_getElem.mpr
    fun t ht ↦ by simp only [l₂, List.length_drop] at ht; simp only [l₂, List.getElem_drop]
                  simpa [(by omega : s + 1 + t + 1 = s + 1 + (t + 1))] using
                    hnots (s + 1 + t) (by omega) (by omega)
  have hh1 : l.head (List.ne_nil_of_length_pos (by omega)) =
      l₁.reverse.getLast (List.reverse_ne_nil_iff.mpr hl₁_ne) := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [l₁]
  have hh2 : l.getLast (List.ne_nil_of_length_pos (by omega)) = l₂.getLast hl₂_ne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [l₂, hl₂_len]; congr 1; omega
  rcases hwrap with ⟨hs0, hsk⟩ | ⟨hsk, hs0⟩
  · have hr1' : l₁.reverse = List.range (s + 1) := by
      simpa [hl₁_len] using isChain_pm_one_nodup_head_zero (List.reverse_ne_nil_iff.mpr hl₁_ne)
        (List.nodup_reverse.mpr (hnd.sublist (List.take_sublist _ _)))
        (by rw [List.head_reverse, List.getLast_eq_getElem]; simp [l₁, hl₁_len, hs0]) hl₁_ch
    have hr2' : l₂ = (List.range (k - (s + 1))).map (fun t ↦ k - 1 - t) := by
      simpa [hl₂_len] using isChain_pm_one_nodup_head_top (k := k) hl₂_ne
        (hnd.sublist (List.drop_sublist _ _)) (fun x hx ↦ hlt x (List.mem_of_mem_drop hx))
        (by rw [List.head_eq_getElem_zero]; simp [l₂, hsk]) hl₂_ch
    refine ⟨s, by omega, Or.inl ⟨by rw [hh1]; simp [hr1', List.getLast_eq_getElem],
      by rw [hh2]; simp [hr2', List.getLast_eq_getElem]; omega⟩⟩
  · have hr1' : l₁.reverse = (List.range (s + 1)).map (fun t ↦ k - 1 - t) := by
      simpa [hl₁_len] using isChain_pm_one_nodup_head_top (k := k)
        (List.reverse_ne_nil_iff.mpr hl₁_ne)
        (List.nodup_reverse.mpr (hnd.sublist (List.take_sublist _ _)))
        (fun x hx ↦ hlt x ((List.take_sublist _ _).mem (List.mem_reverse.mp hx)))
        (by rw [List.head_reverse, List.getLast_eq_getElem]; simp [l₁, hl₁_len, hsk]) hl₁_ch
    have hr2' : l₂ = List.range (k - (s + 1)) := by
      simpa [hl₂_len] using isChain_pm_one_nodup_head_zero hl₂_ne
        (hnd.sublist (List.drop_sublist _ _)) (by rw [List.head_eq_getElem_zero]; simp [l₂, hs0])
        hl₂_ch
    refine ⟨k - 2 - s, by omega, Or.inr ⟨by rw [hh1]; simp [hr1', List.getLast_eq_getElem]; omega,
      by rw [hh2]; simp [hr2', List.getLast_eq_getElem]; omega⟩⟩

private lemma takeWhile_append_of_pos_of_neg {α : Type*} (p : α → Bool) {a b : List α}
    (ha : ∀ x ∈ a, p x = true) (hb : ∀ hne : b ≠ [], p (b.head hne) = false) :
    (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b := by
  induction a with
  | nil => rcases b with _ | ⟨y, ys⟩
           · simp
           · have hy : p y = false := hb (List.cons_ne_nil y ys)
             simp [hy]
  | cons x xs ih =>
      have hx := ha x (by simp)
      obtain ⟨ht, hd⟩ := ih fun z hz ↦ ha z (List.mem_cons_of_mem x hz)
      exact ⟨by simp [List.takeWhile_cons_of_pos hx, ht],
        by simp [List.dropWhile_cons_of_pos hx, hd]⟩

private lemma subchain_eq_take {V : Type*} {G : SimpleGraph V} {p' : GraphPath G}
    (hp2 : 2 ≤ p'.verts.length)
    (hdeg_int : ∀ (t : ℕ) (_ : 0 < t) (htl : t + 1 < p'.verts.length),
      (G.neighborSet (p'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    (hdeg0 : (G.neighborSet (p'.verts[0]'(by omega))).ncard = 2)
    (hw : ∃ w, w ∉ p'.verts ∧ G.Adj (p'.verts[0]'(by omega)) w)
    {s : List V} (hs_ne : s ≠ []) (hs_nd : s.Nodup) (hs_ch : s.IsChain G.Adj)
    (hs_sub : ∀ v ∈ s, v ∈ p'.verts) (hhead : s.head hs_ne = p'.verts[0]'(by omega)) :
    s.length ≤ p'.verts.length ∧ s = p'.verts.take s.length := by
  have hs_len : s.length ≤ p'.verts.length := nodup_length_le_of_subset hs_nd hs_sub
  have hget : ∀ t (ht : t < s.length), s[t]'ht = p'.verts[t]'(by omega) := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht; rcases t with _ | _ | m
      · simpa [List.head_eq_getElem_zero] using hhead
      · obtain ⟨w, hwp, hwa⟩ := hw
        have hne : w ≠ s[1]'ht := fun h ↦ hwp (hs_sub _ (h ▸ List.getElem_mem ht))
        have hsub2 : ({w, s[1]'ht} : Set V) ⊆ G.neighborSet (p'.verts[0]'(by omega)) := fun z hz ↦
          hz.elim (fun e ↦ e ▸ hwa) fun e ↦ e ▸ by
            rw [← hhead, List.head_eq_getElem_zero]; exact List.isChain_iff_getElem.mp hs_ch 0 ht
        have heq := eq_of_subset_of_ncard_le hsub2 (by rw [hdeg0, ncard_pair hne])
          (finite_of_ncard_pos (by omega))
        have hp1 : p'.verts[1]'(by omega) ∈ ({w, s[1]'ht} : Set V) :=
          heq ▸ show p'.verts[1]'(by omega) ∈ G.neighborSet (p'.verts[0]'(by omega)) from
            p'.adj_getElem (i := 0) (by omega)
        exact hp1.elim (fun h ↦ absurd (h ▸ List.getElem_mem (by omega)) hwp) Eq.symm
      · have ih1 := ih (m + 1) (by omega) (by omega); have ih0 := ih m (by omega) (by omega)
        have hadj : s[m + 2]'ht ∈ G.neighborSet (p'.verts[m + 1]'(by omega)) := by
          rw [← ih1]; exact List.isChain_iff_getElem.mp hs_ch (m + 1) ht
        rw [p'.neighborSet_getElem_eq_pair (by omega) (by omega)
          (hdeg_int (m + 1) (by omega) (by omega))] at hadj
        exact hadj.elim (fun h ↦
          absurd ((hs_nd.getElem_inj_iff).mp (h.trans ih0.symm)) (by omega)) id
  exact ⟨hs_len, List.ext_getElem (by simp [hs_len]) fun t h1 _ ↦ by simpa using hget t h1⟩

private lemma subchain_between_ext_eq {V : Type*} {G : SimpleGraph V} {p' q' : GraphPath G}
    (hp2 : 2 ≤ p'.verts.length)
    (hdeg_int : ∀ (t : ℕ) (_ : 0 < t) (htl : t + 1 < p'.verts.length),
      (G.neighborSet (p'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    (hq_deg : ∀ (t : ℕ) (_ : 0 < t) (htl : t + 1 < q'.verts.length),
      (G.neighborSet (q'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    {a s b : List V} (hsp : a ++ s ++ b = q'.verts) (ha : a ≠ []) (hs : s ≠ [])
    (ha_out : a.getLast ha ∉ p'.verts) (hs_in : ∀ v ∈ s, v ∈ p'.verts)
    (hs_head : s.head hs = p'.verts[0]'(by omega))
    (hb_out : ∀ hb : b ≠ [], b.head hb ∉ p'.verts) :
    s = p'.verts.take s.length ∧ (b ≠ [] → s = p'.verts) := by
  have hch_all := List.isChain_append.mp (hsp ▸ q'.isChain)
  have hch_12 := List.isChain_append.mp hch_all.1
  have hnd_all := List.nodup_append.mp (hsp ▸ q'.nodup)
  have hnd_12 := List.nodup_append.mp hnd_all.1
  have hadj_as : G.Adj (a.getLast ha) (s.head hs) :=
    hch_12.2.2 _ (List.getLast?_eq_some_getLast ha) _ (List.head?_eq_some_head hs)
  have hq_len : q'.verts.length = a.length + s.length + b.length := by rw [← hsp]; simp; omega
  have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs
  have hs_hd_deg (hmore : 2 ≤ s.length ∨ b ≠ []) :
      (G.neighborSet (p'.verts[0]'(by omega))).ncard = 2 := by
    have ha_pos := List.length_pos_of_ne_nil ha
    have hlt : a.length + 1 < q'.verts.length := by
      rcases hmore with h2 | hb <;> [omega; (have := List.length_pos_of_ne_nil hb; omega)]
    rw [show p'.verts[0]'(by omega) = q'.verts[a.length]'(by omega) by
      rw [← hs_head, List.head_eq_getElem_zero]
      simp [← hsp, List.append_assoc, List.getElem_append_right (le_refl _),
        List.getElem_append_left hs_pos]]
    exact hq_deg a.length ha_pos hlt
  have htake : s = p'.verts.take s.length := by
    by_cases hs1 : s.length = 1
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hs1
      rcases hpv : p'.verts with _ | ⟨x, _⟩ <;> [simp [hpv] at hp2; simpa [hpv] using hs_head]
    · exact (subchain_eq_take hp2 hdeg_int (hs_hd_deg (Or.inl (by omega)))
        ⟨a.getLast ha, ha_out, hs_head ▸ hadj_as.symm⟩ hs hnd_12.2.1 hch_12.2.1 hs_in hs_head).2
  refine ⟨htake, fun hb ↦ ?_⟩
  have hs_len : s.length ≤ p'.verts.length := nodup_length_le_of_subset hnd_12.2.1 hs_in
  by_cases hfull : s.length = p'.verts.length
  · rw [htake, hfull, List.take_length]
  · exfalso
    have hadj_sb : G.Adj (s.getLast hs) (b.head hb) := hch_all.2.2 _
      (by rw [List.getLast?_append, List.getLast?_eq_some_getLast hs, Option.some_or]; rfl)
      _ (List.head?_eq_some_head hb)
    by_cases hs1 : s.length = 1
    · have he_ne : a.getLast ha ≠ b.head hb :=
        hnd_all.2.2 _ (List.mem_append_left _ (List.getLast_mem ha)) _ (List.head_mem hb)
      have hlast_eq : s.getLast hs = p'.verts[0]'(by omega) := by
        rw [List.getLast_eq_getElem, ← hs_head, List.head_eq_getElem_zero]; congr 1; omega
      have hsub2 : ({a.getLast ha, b.head hb} : Set V) ⊆ G.neighborSet (p'.verts[0]'(by omega)) :=
        fun z hz ↦ hz.elim (fun e ↦ e ▸ hs_head ▸ hadj_as.symm) (fun e ↦ e ▸ hlast_eq ▸ hadj_sb)
      have hdeg0 := hs_hd_deg (Or.inr hb)
      have heq := eq_of_subset_of_ncard_le hsub2 (by rw [hdeg0, ncard_pair he_ne])
        (finite_of_ncard_pos (by omega))
      have hp1 : p'.verts[1]'(by omega) ∈ ({a.getLast ha, b.head hb} : Set V) :=
        heq ▸ show p'.verts[1]'(by omega) ∈ G.neighborSet (p'.verts[0]'(by omega)) from
          p'.adj_getElem (i := 0) (by omega)
      rcases hp1 with h1 | h2 <;> [exact absurd (List.getElem_mem (by omega)) (h1 ▸ ha_out);
        exact absurd (List.getElem_mem (by omega)) (h2 ▸ hb_out hb)]
    · have hlast_eq : s.getLast hs = p'.verts[s.length - 1]'(by omega) := by
        rw [List.getLast_eq_getElem, getElem_eq_of_list_eq htake _ (by simp; omega),
          List.getElem_take]
      have hnb : b.head hb ∈ G.neighborSet (p'.verts[s.length - 1]'(by omega)) := hlast_eq ▸ hadj_sb
      rw [p'.neighborSet_getElem_eq_pair (by omega) (by omega)
        (hdeg_int (s.length - 1) (by omega) (by omega))] at hnb
      rcases hnb with h1 | h2 <;>
        [exact absurd (List.getElem_mem (by omega)) (h1 ▸ hb_out hb);
         exact absurd (List.getElem_mem (by omega)) (h2 ▸ hb_out hb)]

private lemma ext_ne_nil_imp_mid_eq {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) {b₀ : β} (hk2 : 2 ≤ (P b₀).verts.length)
    (q : GraphPath G) (hq_sub : ∀ v ∈ (P b₀).verts, v ∈ q.verts)
    (hq_deg : ∀ (t : ℕ) (_ : 0 < t) (htl : t + 1 < q.verts.length),
      (G.neighborSet (q.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    {pOut pIn : V → Bool} (hpOut : ∀ v, pOut v = true ↔ v ∉ (P b₀).verts)
    (hpIn : ∀ v, pIn v = true ↔ v ∈ (P b₀).verts) (hext : q.verts.takeWhile pOut ≠ []) :
    let rest₁ := q.verts.dropWhile pOut
    let mid := rest₁.takeWhile pIn
    let rest₂ := rest₁.dropWhile pIn
    (mid = (P b₀).verts ∨ mid = (P b₀).verts.reverse) ∧ ∀ v ∈ rest₂, v ∉ (P b₀).verts := by
  let ext₁ := q.verts.takeWhile pOut; let rest₁ := q.verts.dropWhile pOut
  let mid := rest₁.takeWhile pIn; let rest₂ := rest₁.dropWhile pIn
  have hsp1 : ext₁ ++ rest₁ = q.verts := List.takeWhile_append_dropWhile
  have hsp2 : mid ++ rest₂ = rest₁ := List.takeWhile_append_dropWhile
  have hq_sp : ext₁ ++ mid ++ rest₂ = q.verts := by rw [← hsp1, ← hsp2, List.append_assoc]
  have hext_out : ∀ v ∈ ext₁, v ∉ (P b₀).verts :=
    fun v hv ↦ (hpOut v).mp (List.mem_takeWhile_imp hv)
  have hmid_in : ∀ v ∈ mid, v ∈ (P b₀).verts := fun v hv ↦ (hpIn v).mp (List.mem_takeWhile_imp hv)
  have hrest₁_ne : rest₁ ≠ [] := fun hr ↦ by
    have hmem := hq_sub _ (List.getElem_mem (by omega : 0 < (P b₀).verts.length))
    rw [← hsp1, hr, List.append_nil] at hmem; exact hext_out _ hmem (List.getElem_mem (by omega))
  have hmid_ne : mid ≠ [] := fun hm ↦ by
    have hd := (hpOut _).not.mp (by simpa using List.head_dropWhile_not (p := pOut) hrest₁_ne)
    rw [not_not] at hd
    exact List.takeWhile_eq_nil_iff.mp hm (List.length_pos_of_ne_nil hrest₁_ne)
      ((hpIn _).mpr (by simpa [List.head_eq_getElem_zero] using hd))
  have hadj_em : G.Adj (ext₁.getLast hext) (mid.head hmid_ne) :=
    (List.isChain_append.mp (List.isChain_append.mp (hq_sp ▸ q.isChain)).1).2.2 _
      (List.getLast?_eq_some_getLast hext) _ (List.head?_eq_some_head hmid_ne)
  have hmid_end : mid.head hmid_ne = (P b₀).verts[0]'(by omega) ∨
      mid.head hmid_ne = (P b₀).verts[(P b₀).verts.length - 1]'(by omega) := by
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hmid_in _ (List.head_mem hmid_ne))
    by_contra hne; rw [not_or] at hne
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h ↦ hne.1 (hj_eq ▸ by simp [h])
    have hjl : j + 1 < (P b₀).verts.length := lt_of_le_of_ne (Nat.lt_iff_add_one_le.mp hj)
      fun h ↦ hne.2 (hj_eq ▸ by congr 1; omega)
    rcases adj_internal_eq hP (b := b₀) hj0 hjl (hj_eq ▸ hadj_em.symm) with h1 | h2 <;>
      exact hext_out _ (List.getLast_mem hext) (by assumption ▸ List.getElem_mem _)
  have h_eq_p' (p' : GraphPath G) (hlen : p'.verts.length = (P b₀).verts.length)
      (heqv : ∀ v, v ∈ p'.verts ↔ v ∈ (P b₀).verts)
      (hdi : ∀ t (_ : 0 < t) (htl : t + 1 < p'.verts.length),
        (G.neighborSet (p'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
      (hh : mid.head hmid_ne = p'.verts[0]'(by omega)) : mid = p'.verts := by
    have hbt := subchain_between_ext_eq (by omega) hdi hq_deg hq_sp hext hmid_ne
      (fun hm ↦ hext_out _ (List.getLast_mem hext) ((heqv _).mp hm))
      (fun v hv ↦ (heqv v).mpr (hmid_in v hv)) hh fun hr2 hm ↦ Bool.false_ne_true
        ((List.head_dropWhile_not (l := rest₁) (p := pIn) hr2).symm.trans
          ((hpIn _).mpr ((heqv _).mp hm)))
    by_cases hr2 : rest₂ = []
    · have hnd_12 := (List.nodup_append.mp (hq_sp ▸ q.nodup)).1
      have hlen_ge : p'.verts.length ≤ mid.length :=
        nodup_length_le_of_subset p'.nodup fun v hv ↦ by
          have hq' := hq_sub v ((heqv v).mp hv)
          rw [← hq_sp, hr2, List.append_nil, List.mem_append] at hq'
          exact hq'.elim (fun hx ↦ (hext_out v hx ((heqv v).mp hv)).elim) id
      have hlen_le : mid.length ≤ p'.verts.length :=
        nodup_length_le_of_subset (List.nodup_append.mp hnd_12).2.1 fun v hv ↦
          (heqv v).mpr (hmid_in v hv)
      rw [hbt.1, (by omega : mid.length = p'.verts.length), List.take_length]
    · exact hbt.2 hr2
  have hmid_res : mid = (P b₀).verts ∨ mid = (P b₀).verts.reverse := by
    rcases hmid_end with hh | hl
    · exact Or.inl (h_eq_p' (P b₀) rfl (fun _ ↦ Iff.rfl)
        (fun t ht0 htl ↦ hP.neighborSet_ncard_eq_two ht0 htl) hh)
    · right; exact h_eq_p' (P b₀).reverse (by simp) (fun v ↦ by simp)
        (fun t ht0 htl ↦ by
          simp only [GraphPath.verts_reverse, List.length_reverse] at htl ⊢
          rw [List.getElem_reverse]; exact hP.neighborSet_ncard_eq_two (by omega) (by omega))
        (by simp [GraphPath.verts_reverse, List.getElem_reverse, hl])
  refine ⟨hmid_res, fun v hv hvp ↦ ?_⟩
  have hvm : v ∈ mid := by rcases hmid_res with h | h <;> [exact h ▸ hvp; simpa [h] using hvp]
  exact absurd rfl ((List.nodup_append.mp (hq_sp ▸ q.nodup)).2.2 v
    (List.mem_append_right _ hvm) v hv)

private lemma caseB1_fwd {V : Type*} {G : SimpleGraph V} (p q : GraphPath G)
    (hk2 : 2 ≤ p.verts.length) (ext₁ rest₂ : List V) (hq_sp : ext₁ ++ p.verts ++ rest₂ = q.verts)
    (hext : ∀ v ∈ ext₁, v ∉ p.verts) (hrest : ∀ v ∈ rest₂, v ∉ p.verts) :
    ValidContractedList p q
      (mapInlSub p ext₁ ++ inrSeg p 0 (p.verts.length - 2) ++ mapInlSub p rest₂) := by
  let E₁ := mapInlSub p ext₁; let S := inrSeg p 0 (p.verts.length - 2); let E₂ := mapInlSub p rest₂
  change ValidContractedList p q (E₁ ++ S ++ E₂)
  have hnd_all := List.nodup_append.mp (hq_sp ▸ q.nodup)
  have hnd_12 := List.nodup_append.mp hnd_all.1
  have hch_all := List.isChain_append.mp (hq_sp ▸ q.isChain)
  have hch_12 := List.isChain_append.mp hch_all.1
  have hS_ne : S ≠ [] :=
    List.ne_nil_of_length_pos (by rw [inrSeg_length (p := p) (by omega)]; omega)
  have hS_hd : S.head hS_ne = .inr ⟨0, by omega⟩ := inrSeg_head (Nat.zero_le _) (by omega)
  have hS_gl : S.getLast hS_ne = .inr ⟨p.verts.length - 2, by omega⟩ :=
    inrSeg_getLast (Nat.zero_le _) (by omega)
  have hp_ne : p.verts ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdisj (l : List V) : ∀ x ∈ mapInlSub p l, ∀ y ∈ S, x ≠ y := fun x hx y hy hxy ↦ by
    obtain ⟨_, _, _, rfl⟩ := mem_mapInlSub_iff.mp hx
    obtain ⟨_, rfl, _⟩ := (mem_inrSeg_iff (p := p) (a := 0) (b := p.verts.length - 2)
      (Nat.zero_le _) (by omega)).mp hy; cases hxy
  have hnd : (E₁ ++ S ++ E₂).Nodup := by
    refine (List.nodup_append.mpr ⟨mapInlSub_nodup hnd_12.1, inrSeg_nodup _ _ _,
      hdisj ext₁⟩).append (mapInlSub_nodup hnd_all.2.1) fun x hx1 hx2 ↦ ?_
    obtain ⟨v, hv2, _, hxv⟩ := mem_mapInlSub_iff.mp hx2
    rcases List.mem_append.mp hx1 with hxE1 | hxS
    · obtain ⟨u, hu1, _, hxu⟩ := mem_mapInlSub_iff.mp hxE1
      exact hnd_all.2.2 u (List.mem_append_left _ hu1) v hv2
        (congrArg Subtype.val (Sum.inl.inj (hxu.symm.trans hxv)))
    · exact absurd (hxv.symm ▸ hxS) fun hm ↦ hdisj rest₂ _ hx2 _ hm rfl
  have hch : (E₁ ++ S ++ E₂).IsChain (contractedGraph G p).Adj := by
    refine isChain_append_of_adj (isChain_append_of_adj (mapInlSub_isChain hch_12.1 hext)
      (inrSeg_isChain _ _ _) fun h1 _ ↦ ?_) (mapInlSub_isChain hch_all.2.1 hrest) fun _ h2 ↦ ?_
    · have hx1 : ext₁ ≠ [] := fun h ↦ by simp [E₁, h] at h1
      obtain ⟨_, _, _, _, hgl⟩ := mapInlSub_head_getLast hx1 hext
      have ha := hch_12.2.2 _ (List.getLast?_eq_some_getLast hx1) (p.verts[0]'(by omega))
        (by rw [List.head?_eq_some_head hp_ne, List.head_eq_getElem_zero]; rfl)
      rw [hgl, hS_hd, contractedGraph_adj_inl_inr]; exact Or.inl ⟨rfl, ha⟩
    · have hx2 : rest₂ ≠ [] := fun h ↦ by simp [E₂, h] at h2
      obtain ⟨_, _, _, hhd, _⟩ := mapInlSub_head_getLast hx2 hrest
      have ha := hch_all.2.2 (p.verts[p.verts.length - 1]'(by omega))
        (by rw [List.getLast?_append, List.getLast?_eq_some_getLast hp_ne, Option.some_or,
          List.getLast_eq_getElem]; rfl) _ (List.head?_eq_some_head hx2)
      rw [List.getLast_append_right hS_ne, hS_gl, hhd, contractedGraph_adj_inr_inl]
      exact Or.inr ⟨by dsimp; omega, ha⟩
  have hmem_inl : ∀ u : {v : V // v ∉ p.verts}, .inl u ∈ E₁ ++ S ++ E₂ ↔ u.1 ∈ q.verts := by
    intro u; dsimp [E₁, S, E₂]
    simp only [List.mem_append, mem_mapInlSub_iff, mem_inrSeg_iff (p := p) (a := 0)
      (b := p.verts.length - 2) (Nat.zero_le _) (by omega), ← hq_sp]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ((⟨v, hv, _, h⟩ | ⟨_, h, _⟩) | ⟨v, hv, _, h⟩)
      · obtain rfl := congrArg Subtype.val (Sum.inl.inj h); exact Or.inl (Or.inl hv)
      · cases h
      · obtain rfl := congrArg Subtype.val (Sum.inl.inj h); exact Or.inr hv
    · rcases h with (hu | hup) | hu
      · exact Or.inl (Or.inl ⟨u.1, hu, u.2, rfl⟩)
      · exact absurd hup u.2
      · exact Or.inr ⟨u.1, hu, u.2, rfl⟩
  have hne : E₁ ++ S ++ E₂ ≠ [] := fun h ↦ by simp [hS_ne] at h
  have hhd_eq (hq_ne : q.verts ≠ []) : (ext₁ = [] → (E₁ ++ S ++ E₂).head hne = .inr ⟨0, by omega⟩ ∧
      q.verts.head hq_ne = p.verts[0]'(by omega)) ∧
      (∀ hx1 : ext₁ ≠ [], (E₁ ++ S ++ E₂).head hne =
        .inl ⟨ext₁.head hx1, hext _ (List.head_mem hx1)⟩ ∧ q.verts.head hq_ne = ext₁.head hx1) := by
    refine ⟨fun hx1 ↦ ⟨by simp [E₁, hx1, List.head_append_left hS_ne, hS_hd],
      Option.some.inj <| by rw [← List.head?_eq_some_head hq_ne, ← hq_sp, hx1, List.nil_append,
        List.head?_append_of_ne_nil _ hp_ne, List.head?_eq_some_head hp_ne,
        List.head_eq_getElem_zero]⟩, fun hx1 ↦ ?_⟩
    obtain ⟨hm1, _, _, hhdE1, _⟩ := mapInlSub_head_getLast hx1 hext
    exact ⟨by rw [List.head_append_left (List.append_ne_nil_of_left_ne_nil hm1 S),
        List.head_append_left hm1]; exact hhdE1, Option.some.inj <| by
      rw [← List.head?_eq_some_head hq_ne, ← hq_sp, List.append_assoc,
        List.head?_append_of_ne_nil _ hx1, List.head?_eq_some_head hx1]⟩
  have hgl_eq (hq_ne : q.verts ≠ []) : (rest₂ = [] → (E₁ ++ S ++ E₂).getLast hne =
      .inr ⟨p.verts.length - 2, by omega⟩ ∧
      q.verts.getLast hq_ne = p.verts[p.verts.length - 1]'(by omega)) ∧
      (∀ hx2 : rest₂ ≠ [], (E₁ ++ S ++ E₂).getLast hne =
        .inl ⟨rest₂.getLast hx2, hrest _ (List.getLast_mem hx2)⟩ ∧
        q.verts.getLast hq_ne = rest₂.getLast hx2) := by
    refine ⟨fun hx2 ↦ ⟨by simp [E₂, hx2, List.getLast_append_right hS_ne, hS_gl],
      Option.some.inj <| by rw [← List.getLast?_eq_some_getLast hq_ne, ← hq_sp, hx2,
        List.append_nil, List.getLast?_append_of_ne_nil _ hp_ne,
        List.getLast?_eq_some_getLast hp_ne, List.getLast_eq_getElem]⟩, fun hx2 ↦ ?_⟩
    obtain ⟨hm2, _, _, _, hglE2⟩ := mapInlSub_head_getLast hx2 hrest
    exact ⟨by rw [List.getLast_append_right hm2]; exact hglE2, Option.some.inj <| by
      rw [← List.getLast?_eq_some_getLast hq_ne, ← hq_sp, List.getLast?_append_of_ne_nil _ hx2,
        List.getLast?_eq_some_getLast hx2]⟩
  refine ⟨hnd, hch, hmem_inl, fun i ↦ ?_, fun hq ↦ ⟨hne, Or.inl ?_, Or.inr ?_⟩, fun t ht0 htl ↦ ?_⟩
  · have hi := i.isLt
    have hm : p.verts[i.1]'(by omega) ∈ q.verts := by
      rw [← hq_sp]; simp [List.getElem_mem (by omega : i.1 < p.verts.length)]
    dsimp [E₁, S, E₂]; simp only [List.mem_append,
      mem_inrSeg_iff (p := p) (a := 0) (b := p.verts.length - 2) (Nat.zero_le _) (by omega)]
    exact ⟨fun _ ↦ Or.inl hm, fun _ ↦ Or.inl (Or.inr ⟨i, rfl, Nat.zero_le _, by omega⟩)⟩
  · by_cases hx1 : ext₁ = []
    · rw [(hhd_eq hq).1 hx1 |>.1, (hhd_eq hq).1 hx1 |>.2]; exact ⟨by omega, Or.inl rfl⟩
    · rw [(hhd_eq hq).2 hx1 |>.1, (hhd_eq hq).2 hx1 |>.2]; rfl
  · by_cases hx2 : rest₂ = []
    · rw [(hgl_eq hq).1 hx2 |>.1, (hgl_eq hq).1 hx2 |>.2]
      exact ⟨by dsimp; omega, Or.inr (by congr 1; dsimp; omega)⟩
    · rw [(hgl_eq hq).2 hx2 |>.1, (hgl_eq hq).2 hx2 |>.2]; rfl
  · have hq_ne : q.verts ≠ [] := by rw [← hq_sp]; simp [hp_ne]
    refine valid_internal_caseB hnd hq_ne hne (fun v hv ↦ by rw [← hq_sp]; simp [hv])
      (fun w hw ↦ (hmem_inl w).mp hw) (fun w hw ↦ ⟨fun h ↦ by
        by_cases hx1 : ext₁ = []
        · exact absurd ((h.trans ((hhd_eq hq_ne).1 hx1).2) ▸ List.getElem_mem _) w.2
        · left; rw [((hhd_eq hq_ne).2 hx1).1]; congr 1; ext
          exact h.trans ((hhd_eq hq_ne).2 hx1).2,
        fun h ↦ by
        by_cases hx2 : rest₂ = []
        · exact absurd ((h.trans ((hgl_eq hq_ne).1 hx2).2) ▸ List.getElem_mem _) w.2
        · right; rw [((hgl_eq hq_ne).2 hx2).1]; congr 1; ext
          exact h.trans ((hgl_eq hq_ne).2 hx2).2⟩)
      (fun _ ↦ ⟨fun h ↦ Or.inl (by
        by_cases hx1 : ext₁ = []
        · exact ((hhd_eq hq_ne).1 hx1).1
        · exact absurd (((hhd_eq hq_ne).2 hx1).2 ▸ h.symm ▸ List.getElem_mem _)
            (hext _ (List.head_mem hx1))), fun h ↦ Or.inl (by
        by_cases hx2 : rest₂ = []
        · exact absurd ((p.nodup.getElem_inj_iff).mp (h.symm.trans ((hgl_eq hq_ne).1 hx2).2))
            (by omega)
        · exact absurd (((hgl_eq hq_ne).2 hx2).2 ▸ h.symm ▸ List.getElem_mem _)
            (hrest _ (List.getLast_mem hx2)))⟩)
      (fun _ ↦ ⟨fun h ↦ Or.inr (by
        by_cases hx1 : ext₁ = []
        · exact absurd ((p.nodup.getElem_inj_iff).mp (h.symm.trans ((hhd_eq hq_ne).1 hx1).2))
            (by omega)
        · exact absurd (((hhd_eq hq_ne).2 hx1).2 ▸ h.symm ▸ List.getElem_mem _)
            (hext _ (List.head_mem hx1))), fun h ↦ Or.inr (by
        by_cases hx2 : rest₂ = []
        · exact ((hgl_eq hq_ne).1 hx2).1
        · exact absurd (((hgl_eq hq_ne).2 hx2).2 ▸ h.symm ▸ List.getElem_mem _)
            (hrest _ (List.getLast_mem hx2)))⟩)
      t ht0 htl

private lemma caseB2_analyze {V : Type*} {G : SimpleGraph V} (p' q : GraphPath G)
    (hp2 : 2 ≤ p'.verts.length)
    (hp'deg : ∀ t (_ : 0 < t) (htl : t + 1 < p'.verts.length),
      (G.neighborSet (p'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    (hq_deg : ∀ t (_ : 0 < t) (htl : t + 1 < q.verts.length),
      (G.neighborSet (q.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    (hq_sub : ∀ v ∈ p'.verts, v ∈ q.verts) {mid bridge R : List V}
    (hsp : mid ++ bridge ++ R = q.verts) (hmid : mid ≠ []) (hbr : bridge ≠ []) (hR : R ≠ [])
    (hmid_in : ∀ v ∈ mid, v ∈ p'.verts) (hbr_out : ∀ v ∈ bridge, v ∉ p'.verts)
    (hmid_last : mid.getLast hmid = p'.verts[0]'(by omega))
    (hR_head : R.head hR = p'.verts[p'.verts.length - 1]'(by omega)) :
    mid.reverse = p'.verts.take mid.length ∧ R = p'.verts.reverse.take R.length ∧
      (∀ v ∈ R, v ∈ p'.verts) ∧ mid.length + R.length = p'.verts.length := by
  classical
  have hrev_sp : (R.reverse ++ bridge.reverse) ++ mid.reverse ++ [] = q.reverse.verts := by
    simp [← hsp, List.append_assoc]
  have hrb_ne : R.reverse ++ bridge.reverse ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.reverse_ne_nil_iff.mpr hbr)
  have hrb_last : (R.reverse ++ bridge.reverse).getLast hrb_ne ∉ p'.verts := by
    rw [List.getLast_append_right (List.reverse_ne_nil_iff.mpr hbr), List.getLast_reverse]
    exact hbr_out _ (List.head_mem hbr)
  have hqrev_deg t (ht0 : 0 < t) (htl : t + 1 < q.reverse.verts.length) :
      (G.neighborSet (q.reverse.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 := by
    simp only [GraphPath.verts_reverse, List.length_reverse] at htl ⊢
    rw [List.getElem_reverse]; exact hq_deg (q.verts.length - 1 - t) (by omega) (by omega)
  have hmid_eq := (subchain_between_ext_eq hp2 hp'deg hqrev_deg hrev_sp hrb_ne
    (List.reverse_ne_nil_iff.mpr hmid) hrb_last (fun v hv ↦ hmid_in v (List.mem_reverse.mp hv))
    (by simpa [List.head_reverse] using hmid_last) (fun h ↦ (h rfl).elim)).1
  simp only [List.length_reverse] at hmid_eq
  let pIn : V → Bool := fun v ↦ decide (v ∈ p'.verts)
  let R₁ := R.takeWhile pIn; let R₂ := R.dropWhile pIn
  have hR_sp : (mid ++ bridge) ++ R₁ ++ R₂ = q.verts := by
    rw [List.append_assoc _ R₁ R₂, List.takeWhile_append_dropWhile, hsp]
  have hmb_ne : mid ++ bridge ≠ [] := List.append_ne_nil_of_right_ne_nil _ hbr
  have hmb_last : (mid ++ bridge).getLast hmb_ne ∉ p'.reverse.verts := by
    rw [List.getLast_append_right hbr, GraphPath.verts_reverse, List.mem_reverse]
    exact hbr_out _ (List.getLast_mem hbr)
  obtain ⟨rx, rxs, hRc⟩ := List.exists_cons_of_ne_nil hR
  have hrx : pIn rx = true := decide_eq_true (by
    rw [show rx = R.head hR by simp [hRc], hR_head]; exact List.getElem_mem (by omega))
  have hR₁_eq : R₁ = rx :: rxs.takeWhile pIn := by
    rw [show R₁ = R.takeWhile pIn from rfl, hRc, List.takeWhile_cons_of_pos hrx]
  have hR1_ne : R₁ ≠ [] := by rw [hR₁_eq]; exact List.cons_ne_nil _ _
  have hR1_hd : R₁.head hR1_ne = R.head hR := by simp [hR₁_eq, hRc]
  have hp'rev_deg (t : ℕ) (ht0 : 0 < t) (htl : t + 1 < p'.reverse.verts.length) :
      (G.neighborSet (p'.reverse.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 := by
    simp only [GraphPath.verts_reverse, List.length_reverse] at htl ⊢
    rw [List.getElem_reverse]; exact hp'deg (p'.verts.length - 1 - t) (by omega) (by omega)
  have hR_bt := subchain_between_ext_eq (by simpa using hp2) hp'rev_deg hq_deg hR_sp hmb_ne hR1_ne
    hmb_last (fun v hv ↦ by simpa [pIn] using List.mem_takeWhile_imp hv)
    (by rw [hR1_hd, hR_head]; simp only [GraphPath.verts_reverse]
        rw [List.getElem_reverse (i := 0) (by simp; omega)]; congr 1)
    fun hR2 hm ↦ Bool.false_ne_true ((List.head_dropWhile_not (l := R) (p := pIn) hR2).symm.trans
      (decide_eq_true (by simpa using hm)))
  have hR2_nil : R₂ = [] := by_contra fun hR2 ↦ by
    have h1 : mid.head hmid ∈ R₁ := by
      rw [hR_bt.2 hR2, GraphPath.verts_reverse, List.mem_reverse]
      exact hmid_in _ (List.head_mem hmid)
    have hm_in_R : mid.head hmid ∈ R := (List.takeWhile_sublist pIn).mem h1
    exact absurd rfl ((List.nodup_append.mp (hsp ▸ q.nodup)).2.2 _
      (List.mem_append_left _ (List.head_mem hmid)) _ hm_in_R)
  have hR_eq_R1 : R = R₁ := by
    have hspR : R₁ ++ R₂ = R := List.takeWhile_append_dropWhile
    rw [← hspR, hR2_nil, List.append_nil]
  have hR_in : ∀ v ∈ R, v ∈ p'.verts := fun v hv ↦ by
    rw [hR_eq_R1] at hv; simpa [pIn] using List.mem_takeWhile_imp hv
  have hnd_mR : (mid ++ R).Nodup := by
    have ha := List.nodup_append.mp (hsp ▸ q.nodup); have ha1 := List.nodup_append.mp ha.1
    exact List.nodup_append.mpr ⟨ha1.1, ha.2.1, fun a ham b hbR ↦
      ha.2.2 a (List.mem_append_left _ ham) b hbR⟩
  have hlen_le : (mid ++ R).length ≤ p'.verts.length :=
    nodup_length_le_of_subset hnd_mR fun v hv ↦ (List.mem_append.mp hv).elim (hmid_in v) (hR_in v)
  have hlen_ge : p'.verts.length ≤ (mid ++ R).length :=
    nodup_length_le_of_subset p'.nodup fun v hv ↦ by
      have hvq := hq_sub v hv; rw [← hsp, List.mem_append, List.mem_append] at hvq
      rcases hvq with (hm | hb) | hr <;>
        [exact List.mem_append_left _ hm; exact absurd hv (hbr_out v hb);
         exact List.mem_append_right _ hr]
  simp only [List.length_append] at hlen_le hlen_ge
  exact ⟨hmid_eq, by simpa [← hR_eq_R1] using hR_bt.1, hR_in, by omega⟩

private lemma caseB2_k2_fwd {V : Type*} {G : SimpleGraph V} (p q : GraphPath G)
    (hk2 : p.verts.length = 2) {mid bridge R : List V}
    (hsp : mid ++ bridge ++ R = q.verts) (hmid : mid ≠ []) (hbr : bridge ≠ []) (hR : R ≠ [])
    (hmid_in : ∀ v ∈ mid, v ∈ p.verts) (hbr_out : ∀ v ∈ bridge, v ∉ p.verts)
    (hR_in : ∀ v ∈ R, v ∈ p.verts)
    (hmid_last : mid.getLast hmid = p.verts[0]'(by omega) ∨
      mid.getLast hmid = p.verts[1]'(by omega)) :
    ValidContractedList p q ([.inr ⟨0, by omega⟩] ++ mapInlSub p bridge) := by
  let brInl := mapInlSub p bridge
  let l : List (ContractedVert G p) := [.inr ⟨0, by omega⟩] ++ brInl
  change ValidContractedList p q l
  have hnd_all := List.nodup_append.mp (hsp ▸ q.nodup)
  have hnd_12 := List.nodup_append.mp hnd_all.1
  have hch_all := List.isChain_append.mp (hsp ▸ q.isChain)
  have hch_12 := List.isChain_append.mp hch_all.1
  have hnd : l.Nodup := by
    simp only [l, List.singleton_append, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, mapInlSub_nodup hnd_12.2.1⟩
    obtain ⟨_, _, _, he⟩ := mem_mapInlSub_iff.mp hm; cases he
  have hch : l.IsChain (contractedGraph G p).Adj := by
    dsimp only [l]; rw [List.singleton_append]
    obtain ⟨hm_br, _, _, hhd_br, _⟩ := mapInlSub_head_getLast hbr hbr_out
    have hch_br : brInl.IsChain (contractedGraph G p).Adj := mapInlSub_isChain hch_12.2.1 hbr_out
    have hadj_mb : G.Adj (mid.getLast hmid) (bridge.head hbr) :=
      hch_12.2.2 _ (List.getLast?_eq_some_getLast hmid) _ (List.head?_eq_some_head hbr)
    have hadj_0 : (contractedGraph G p).Adj (.inr ⟨0, by omega⟩) (brInl.head hm_br) := by
      rw [hhd_br, contractedGraph_adj_inr_inl]
      rcases hmid_last with hm0 | hm1
      · exact Or.inl ⟨rfl, hm0 ▸ hadj_mb⟩
      · exact Or.inr ⟨by dsimp; omega, by simpa [hk2, hm1] using hadj_mb⟩
    cases hbr_eq : brInl with
    | nil => exact absurd hbr_eq hm_br
    | cons x xs =>
        rw [List.isChain_cons_cons]
        have hx : x = brInl.head hm_br := by simp [hbr_eq]
        exact ⟨hx ▸ hadj_0, hbr_eq ▸ hch_br⟩
  have hinl : ∀ u : {v : V // v ∉ p.verts}, .inl u ∈ l ↔ u.1 ∈ q.verts := by
    intro u; simp only [l, List.mem_append, List.mem_singleton, brInl, mem_mapInlSub_iff, ← hsp]
    refine ⟨?_, fun hu ↦ Or.inr ?_⟩
    · rintro (h | ⟨v, hv, _, h⟩)
      · cases h
      · obtain rfl := congrArg Subtype.val (Sum.inl.inj h); exact Or.inl (Or.inr hv)
    · rcases hu with (hm | hb) | hr
      · exact absurd (hmid_in _ hm) u.2
      · exact ⟨u.1, hb, u.2, rfl⟩
      · exact absurd (hR_in _ hr) u.2
  have hinr : ∀ i : Fin (p.verts.length - 1), .inr i ∈ l ↔
      p.verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ q.verts ∨
      p.verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ q.verts := by
    intro i; have hi : i.1 = 0 := by have := i.isLt; omega
    have h0 : p.verts[0]'(by omega) ∈ q.verts ∨ p.verts[1]'(by omega) ∈ q.verts := by
      have hm0 := hmid_in _ (List.head_mem hmid)
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hm0
      have hm_q : mid.head hmid ∈ q.verts := by rw [← hsp]; simp [List.head_mem hmid]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact Or.inl (hj_eq ▸ hm_q)
      · exact Or.inr (hj_eq ▸ hm_q)
    refine ⟨fun _ ↦ by simpa [hi] using h0, fun _ ↦ ?_⟩
    simp only [l, List.mem_append, List.mem_singleton]; left; congr 1; exact Fin.ext hi
  have hp_mem_iff : ∀ v ∈ p.verts,
      v = p.verts[0]'(by omega) ∨ v = p.verts[1]'(by omega) := fun v hv ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hne : l ≠ [] := by simp [l]
  refine ⟨hnd, hch, hinl, hinr, fun hq ↦ ⟨hne, Or.inl ?_, Or.inl ?_⟩, fun t ht0 htl ↦ ?_⟩
  · have hq0 : q.verts.head hq ∈ p.verts := by
      have : q.verts.head hq = mid.head hmid := Option.some.inj <| by
        rw [← List.head?_eq_some_head hq, ← hsp, List.append_assoc,
          List.head?_append_of_ne_nil _ hmid, List.head?_eq_some_head hmid]
      exact this ▸ hmid_in _ (List.head_mem hmid)
    simp only [l, List.singleton_append, List.head_cons, coversVert_inr]
    exact ⟨by omega, (hp_mem_iff _ hq0).imp Eq.symm Eq.symm⟩
  · have hql : q.verts.getLast hq ∈ p.verts := by
      have : q.verts.getLast hq = R.getLast hR := Option.some.inj <| by
        rw [← List.getLast?_eq_some_getLast hq, ← hsp,
          List.getLast?_append_of_ne_nil _ hR, List.getLast?_eq_some_getLast hR]
      exact this ▸ hR_in _ (List.getLast_mem hR)
    simp only [l, List.singleton_append, List.head_cons, coversVert_inr]
    exact ⟨by omega, (hp_mem_iff _ hql).imp Eq.symm Eq.symm⟩
  · simp only [l, List.singleton_append, List.length_cons] at htl
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht0) with ⟨m, rfl⟩
    obtain ⟨hlen_br, hget_br⟩ := mapInlSub_of_disj (p := p) hbr_out
    have hlt_b : m < bridge.length := by dsimp [brInl] at htl; omega
    have hlt_br : m < brInl.length := by dsimp [brInl]; omega
    obtain ⟨hv_out, hget_v⟩ := hget_br m hlt_b hlt_br
    have hget_eq : l[m + 1]'(by simp [l]; omega) = .inl ⟨bridge[m]'hlt_b, hv_out⟩ := by
      simp only [l, List.singleton_append, List.getElem_cons_succ]; exact hget_v
    rw [hget_eq]
    have hq_len_gt : mid.length + m + 1 < q.verts.length := by
      have := List.length_pos_of_ne_nil hR; rw [← hsp]; simp; omega
    refine ⟨mid.length + m, Nat.add_pos_left (List.length_pos_of_ne_nil hmid) _, hq_len_gt, ?_⟩
    simp only [← hsp, List.append_assoc]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]; exact List.getElem_append_left hlt_b

private lemma caseB2_fwd {V : Type*} {G : SimpleGraph V} (p q : GraphPath G)
    (hk3 : 3 ≤ p.verts.length)
    (hp_deg : ∀ t (_ : 0 < t) (htl : t + 1 < p.verts.length),
      (G.neighborSet (p.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    (hq_deg : ∀ t (_ : 0 < t) (htl : t + 1 < q.verts.length),
      (G.neighborSet (q.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2)
    (hq_sub : ∀ v ∈ p.verts, v ∈ q.verts) {mid bridge R : List V}
    (hsp : mid ++ bridge ++ R = q.verts) (hmid : mid ≠ []) (hbr : bridge ≠ []) (hR : R ≠ [])
    (hmid_in : ∀ v ∈ mid, v ∈ p.verts) (hbr_out : ∀ v ∈ bridge, v ∉ p.verts)
    (hmid_last : mid.getLast hmid = p.verts[0]'(by omega))
    (hR_head : R.head hR = p.verts[p.verts.length - 1]'(by omega)) :
    ValidContractedList p q (bridgePath p (mid.length - 1) (mapInlSub p bridge) false) := by
  have ha := caseB2_analyze p q (by omega) hp_deg hq_deg hq_sub hsp hmid hbr hR hmid_in hbr_out
    hmid_last hR_head
  obtain ⟨hmid_take, hR_take, hR_in, hlen_sum⟩ := ha
  have hmid_pos : 0 < mid.length := List.length_pos_of_ne_nil hmid
  have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hR
  let c := mid.length - 1
  have hc : c + 1 < p.verts.length := by omega
  let bridgeInl := mapInlSub p bridge
  let l := bridgePath p c bridgeInl false
  have hnd_all := List.nodup_append.mp (hsp ▸ q.nodup)
  have hnd_12 := List.nodup_append.mp hnd_all.1
  have hch_all := List.isChain_append.mp (hsp ▸ q.isChain)
  have hch_12 := List.isChain_append.mp hch_all.1
  have hnd : l.Nodup := bridgePath_nodup hk3 hc (mapInlSub_nodup hnd_12.2.1)
    (fun x hx ↦ by obtain ⟨v, _, hv, rfl⟩ := mem_mapInlSub_iff.mp hx; exact ⟨⟨v, hv⟩, rfl⟩) false
  obtain ⟨hm_br, _, _, hhd_br, hgl_br⟩ := mapInlSub_head_getLast hbr hbr_out
  have hch : l.IsChain (contractedGraph G p).Adj := by
    refine bridgePath_isChain hk3 hc (mapInlSub_isChain hch_12.2.1 hbr_out)
      (fun h ↦ absurd h hm_br) (fun _ ↦ ⟨?_, ?_⟩) false
    · have hadj := hch_12.2.2 _ (List.getLast?_eq_some_getLast hmid) _ (List.head?_eq_some_head hbr)
      rw [hhd_br, contractedGraph_adj_inr_inl]; exact Or.inl ⟨rfl, hmid_last ▸ hadj⟩
    · have hadj := hch_all.2.2 _ ((List.getLast?_append_of_ne_nil _ hbr).trans
        (List.getLast?_eq_some_getLast hbr)) _ (List.head?_eq_some_head hR)
      rw [hgl_br, contractedGraph_adj_inl_inr]; exact Or.inr ⟨by dsimp; omega, hR_head ▸ hadj⟩
  have hinl : ∀ u : {v : V // v ∉ p.verts}, .inl u ∈ l ↔ u.1 ∈ q.verts := by
    intro u; rw [mem_bridgePath_iff hk3 hc]
    simp only [bridgeInl, mem_mapInlSub_iff, ← hsp, List.mem_append]
    refine ⟨?_, fun hu ↦ Or.inl ?_⟩
    · rintro (⟨v, hv, _, h⟩ | ⟨_, h⟩)
      · obtain rfl := congrArg Subtype.val (Sum.inl.inj h); exact Or.inl (Or.inr hv)
      · cases h
    · rcases hu with (hm | hb) | hr
      · exact absurd (hmid_in _ hm) u.2
      · exact ⟨u.1, hb, u.2, rfl⟩
      · exact absurd (hR_in _ hr) u.2
  have hinr : ∀ i : Fin (p.verts.length - 1), .inr i ∈ l ↔
      p.verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ q.verts ∨
      p.verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ q.verts := fun i ↦
    ⟨fun _ ↦ Or.inl (hq_sub _ (List.getElem_mem _)),
     fun _ ↦ (mem_bridgePath_iff hk3 hc bridgeInl false).mpr (Or.inr ⟨i, rfl⟩)⟩
  obtain ⟨hl, hcov0, hcov1, hl_hd, hl_gl⟩ := bridgePath_ends_covers hk3 hc bridgeInl
  have hq_ne : q.verts ≠ [] := by rw [← hsp]; simp [hR]
  have hq_hd : q.verts.head hq_ne = p.verts[c]'(by omega) := by
    have h1 : q.verts.head hq_ne = mid.head hmid := Option.some.inj <| by
      rw [← List.head?_eq_some_head hq_ne, ← hsp, List.append_assoc,
        List.head?_append_of_ne_nil _ hmid, List.head?_eq_some_head hmid]
    rw [h1, ← List.getLast_reverse (List.reverse_ne_nil_iff.mpr hmid)]
    rw [List.getLast_eq_getElem, getElem_eq_of_list_eq hmid_take _ (by simp; omega),
      List.getElem_take]
    congr 1; simp [c]
  have hq_gl : q.verts.getLast hq_ne = p.verts[c + 1]'hc := by
    have h1 : q.verts.getLast hq_ne = R.getLast hR := Option.some.inj <| by
      rw [← List.getLast?_eq_some_getLast hq_ne, ← hsp,
        List.getLast?_append_of_ne_nil _ hR, List.getLast?_eq_some_getLast hR]
    rw [h1, List.getLast_eq_getElem, getElem_eq_of_list_eq hR_take _ (by simp; omega),
      List.getElem_take, List.getElem_reverse]
    congr 1; omega
  refine ⟨hnd, hch, hinl, hinr, fun _ ↦ ⟨hl, Or.inl (hq_hd ▸ hcov0), Or.inr (hq_gl ▸ hcov1)⟩,
    fun t ht0 htl ↦ ?_⟩
  refine valid_internal_caseB hnd hq_ne hl hq_sub (fun w hw ↦ (hinl w).mp hw)
    (fun w _ ↦ ⟨fun h ↦ absurd ((h.trans hq_hd) ▸ List.getElem_mem _) w.2,
      fun h ↦ absurd ((h.trans hq_gl) ▸ List.getElem_mem _) w.2⟩)
    (fun _ ↦ ⟨fun h ↦ Or.inl (by
      have hc0 : c = 0 := (p.nodup.getElem_inj_iff).mp (hq_hd.symm.trans h)
      rw [hl_hd]; congr 1; exact Fin.ext (by dsimp; omega)),
      fun h ↦ absurd ((p.nodup.getElem_inj_iff).mp (hq_gl.symm.trans h)) (by omega)⟩)
    (fun _ ↦ ⟨fun h ↦ absurd ((p.nodup.getElem_inj_iff).mp (hq_hd.symm.trans h)) (by omega),
      fun h ↦ Or.inr (by
        have hck : c + 1 = p.verts.length - 1 := (p.nodup.getElem_inj_iff).mp (hq_gl.symm.trans h)
        rw [hl_gl]; congr 1; exact Fin.ext (by dsimp; omega))⟩)
    t ht0 htl

private lemma caseB_cycle_fwd {V : Type*} {G : SimpleGraph V} (p q : GraphPath G)
    (hk3 : 3 ≤ p.verts.length)
    (hq_sub : ∀ v ∈ p.verts, v ∈ q.verts) (hsub_p : ∀ v ∈ q.verts, v ∈ p.verts)
    (hadj : G.Adj (p.verts[0]'(by omega)) (p.verts[p.verts.length - 1]'(by omega)))
    {c : ℕ} (hc : c + 1 < p.verts.length) (hq : q.verts ≠ [])
    (hhd : q.verts.head hq = p.verts[c]'(by omega))
    (hgl : q.verts.getLast hq = p.verts[c + 1]'hc) :
    ValidContractedList p q (bridgePath p c [] false) := by
  let l := bridgePath p c [] false
  have hnd : l.Nodup := bridgePath_nodup hk3 hc List.nodup_nil
    (fun _ h ↦ by simp at h) false
  have hch : l.IsChain (contractedGraph G p).Adj :=
    bridgePath_isChain hk3 hc List.IsChain.nil (fun _ ↦ hadj) (fun h ↦ (h rfl).elim) false
  have hinl : ∀ u : {v : V // v ∉ p.verts}, .inl u ∈ l ↔ u.1 ∈ q.verts := fun u ↦ by
    rw [mem_bridgePath_iff hk3 hc]
    refine ⟨?_, fun hu ↦ absurd (hsub_p _ hu) u.2⟩
    rintro (h | ⟨_, h⟩)
    · simp at h
    · cases h
  have hinr : ∀ i : Fin (p.verts.length - 1), .inr i ∈ l ↔
      p.verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ q.verts ∨
      p.verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ q.verts := fun i ↦
    ⟨fun _ ↦ Or.inl (hq_sub _ (List.getElem_mem _)),
     fun _ ↦ (mem_bridgePath_iff hk3 hc [] false).mpr (Or.inr ⟨i, rfl⟩)⟩
  obtain ⟨hl, hcov0, hcov1, hl_hd, hl_gl⟩ := bridgePath_ends_covers hk3 hc []
  refine ⟨hnd, hch, hinl, hinr, fun _ ↦ ⟨hl, Or.inl (hhd ▸ hcov0), Or.inr (hgl ▸ hcov1)⟩,
    fun t ht0 htl ↦ ?_⟩
  refine valid_internal_caseB hnd hq hl hq_sub (fun w hw ↦ (hinl w).mp hw)
    (fun w _ ↦ ⟨fun h ↦ absurd ((h.trans hhd) ▸ List.getElem_mem _) w.2,
      fun h ↦ absurd ((h.trans hgl) ▸ List.getElem_mem _) w.2⟩)
    (fun _ ↦ ⟨fun h ↦ Or.inl (by
      have hc0 : c = 0 := (p.nodup.getElem_inj_iff).mp (hhd.symm.trans h)
      rw [hl_hd]; congr 1; exact Fin.ext (by dsimp; omega)),
      fun h ↦ absurd ((p.nodup.getElem_inj_iff).mp (hgl.symm.trans h)) (by omega)⟩)
    (fun _ ↦ ⟨fun h ↦ absurd ((p.nodup.getElem_inj_iff).mp (hhd.symm.trans h)) (by omega),
      fun h ↦ Or.inr (by
        have hck : c + 1 = p.verts.length - 1 := (p.nodup.getElem_inj_iff).mp (hgl.symm.trans h)
        rw [hl_gl]; congr 1; exact Fin.ext (by dsimp; omega))⟩)
    t ht0 htl

/-- Case B validity lemma: when `2 ≤ (P b₀).verts.length` and every vertex of `P b₀` lies in
`P b`, `contractedVertsSubset (P b₀) (P b)` satisfies `ValidContractedList`. -/
theorem caseB_valid_and_mem {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) {b₀ b : β} (hk2 : 2 ≤ (P b₀).verts.length)
    (hsub : ∀ v ∈ (P b₀).verts, v ∈ (P b).verts) :
    ValidContractedList (P b₀) (P b) (contractedVertsSubset (P b₀) (P b)) := by
  classical
  let p := P b₀; let q := P b
  let k := p.verts.length
  have hk2' : 2 ≤ k := hk2
  let pOut : V → Bool := (· ∉ p.verts)
  let pIn : V → Bool := (· ∈ p.verts)
  have hpOut : ∀ v, pOut v = true ↔ v ∉ p.verts := fun v ↦ decide_eq_true_iff
  have hpIn : ∀ v, pIn v = true ↔ v ∈ p.verts := fun v ↦ decide_eq_true_iff
  let ext₁ := q.verts.takeWhile (· ∉ p.verts)
  let rest₁ := q.verts.dropWhile (· ∉ p.verts)
  let mid := rest₁.takeWhile (· ∈ p.verts)
  let rest₂ := rest₁.dropWhile (· ∈ p.verts)
  have hsp1 : ext₁ ++ rest₁ = q.verts := List.takeWhile_append_dropWhile
  have hsp2 : mid ++ rest₂ = rest₁ := List.takeWhile_append_dropWhile
  have hsp_all : ext₁ ++ mid ++ rest₂ = q.verts := by rw [← hsp1, ← hsp2, List.append_assoc]
  have hext_out : ∀ v ∈ ext₁, v ∉ p.verts := fun v hv ↦ (hpOut v).mp (List.mem_takeWhile_imp hv)
  have hmid_in : ∀ v ∈ mid, v ∈ p.verts := fun v hv ↦ (hpIn v).mp (List.mem_takeWhile_imp hv)
  have hrest₁_ne : rest₁ ≠ [] := fun hr ↦ by
    have hmem := hsub _ (List.getElem_mem (by omega : 0 < k))
    rw [← hsp1, hr, List.append_nil] at hmem; exact hext_out _ hmem (List.getElem_mem (by omega))
  have hmid_ne : mid ≠ [] := fun hm ↦ by
    have hd := List.head_dropWhile_not (l := q.verts) (p := pOut) hrest₁_ne
    have hd_in : rest₁.head hrest₁_ne ∈ p.verts := by
      by_contra hnot; exact Bool.false_ne_true (hd.symm.trans ((hpOut _).mpr hnot))
    exact List.takeWhile_eq_nil_iff.mp hm (List.length_pos_of_ne_nil hrest₁_ne)
      ((hpIn _).mpr (by simpa [List.head_eq_getElem_zero] using hd_in))
  have hrev_Valid_inrSeg (he : ∀ v ∈ rest₂, v ∉ p.verts) (hm_rev : mid = p.verts.reverse) :
      ValidContractedList p q (mapInlSub p ext₁ ++ inrSegRev p 0 (k - 2) ++ mapInlSub p rest₂) := by
    have hq_rev_sp : rest₂.reverse ++ p.verts ++ ext₁.reverse = q.reverse.verts := by
      simp [← hsp_all, hm_rev, List.append_assoc]
    have hrev := (caseB1_fwd p q.reverse hk2 rest₂.reverse ext₁.reverse hq_rev_sp
      (fun v hv ↦ he v (List.mem_reverse.mp hv))
      (fun v hv ↦ hext_out v (List.mem_reverse.mp hv))).reverse
    simpa [mapInlSub_reverse, inrSegRev_def, List.append_assoc] using hrev
  by_cases hall_out : ∀ v ∈ rest₂, v ∉ p.verts
  · have hmid_sub_p : ∀ v ∈ p.verts, v ∈ mid := fun v hv ↦ by
      have hvq := hsub v hv; rw [← hsp_all, List.mem_append, List.mem_append] at hvq
      rcases hvq with (he | hm) | hr
      · exact (hext_out v he hv).elim
      · exact hm
      · exact (hall_out v hr hv).elim
    have hmid_nd : mid.Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp (hsp_all ▸ q.nodup)).1).2.1
    have hmid_len : mid.length = k := le_antisymm
      (nodup_length_le_of_subset hmid_nd hmid_in) (nodup_length_le_of_subset p.nodup hmid_sub_p)
    by_cases hk_eq2 : k = 2
    · have hval : contractedVertsSubset p q =
          mapInlSub p ext₁ ++ [.inr ⟨0, by omega⟩] ++ mapInlSub p rest₂ := by
        change (if ∀ v ∈ rest₂, v ∉ p.verts then
          if _ : k = 2 then mapInlSub p ext₁ ++ [.inr ⟨0, by omega⟩] ++ mapInlSub p rest₂
          else _ else _) = _
        simp only [eq_true hall_out, eq_true hk_eq2, ↓reduceIte, ↓reduceDIte]
      rw [hval]
      have hcases : mid = p.verts ∨ mid = p.verts.reverse := by
        obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hk_eq2
        obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp (hmid_len.trans hk_eq2)
        have hx := hmid_in x (hxy ▸ by simp)
        have hy := hmid_in y (hxy ▸ by simp)
        have hne_xy : x ≠ y := by simpa [hxy] using hmid_nd
        simp only [hab, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hne_xy
        · left; simp [hxy, hab]
        · right; simp [hxy, hab]
        · exact absurd rfl hne_xy
      have hseg : inrSeg p 0 (k - 2) = [Sum.inr ⟨0, by omega⟩] := by
        have hlen : (inrSeg p 0 (k - 2)).length = 1 := by rw [inrSeg_length (by omega)]; omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        have hhd := inrSeg_head (p := p) (a := 0) (b := k - 2) (Nat.zero_le _) (by omega)
        simp only [hx, List.head_cons] at hhd
        rw [hx, hhd]
      rcases hcases with hm | hm
      · rw [← hseg]
        exact caseB1_fwd p q hk2 ext₁ rest₂ (hm ▸ hsp_all) hext_out hall_out
      · have hseg' : inrSegRev p 0 (k - 2) = [Sum.inr ⟨0, by omega⟩] := by
          rw [inrSegRev_def, hseg, List.reverse_singleton]
        rw [← hseg']
        exact hrev_Valid_inrSeg hall_out hm
    · have hk3 : 3 ≤ k := by omega
      by_cases hm_eq : mid = p.verts
      · have hval : contractedVertsSubset p q =
            mapInlSub p ext₁ ++ inrSeg p 0 (k - 2) ++ mapInlSub p rest₂ := by
          change (if ∀ v ∈ rest₂, v ∉ p.verts then
            if _ : k = 2 then _
            else if mid = p.verts then
              mapInlSub p ext₁ ++ inrSeg p 0 (k - 2) ++ mapInlSub p rest₂
            else _ else _) = _
          simp only [eq_true hall_out, eq_false hk_eq2, eq_true hm_eq, ↓reduceIte, ↓reduceDIte]
        rw [hval]
        exact caseB1_fwd p q hk2 ext₁ rest₂ (hm_eq ▸ hsp_all) hext_out hall_out
      · by_cases hm_rev : mid = p.verts.reverse
        · have hval : contractedVertsSubset p q =
              mapInlSub p ext₁ ++ inrSegRev p 0 (k - 2) ++ mapInlSub p rest₂ := by
            change (if ∀ v ∈ rest₂, v ∉ p.verts then
              if _ : k = 2 then _ else if mid = p.verts then _
              else if mid = p.verts.reverse then
                mapInlSub p ext₁ ++ inrSegRev p 0 (k - 2) ++ mapInlSub p rest₂
              else _ else _) = _
            simp only [eq_true hall_out, eq_false hk_eq2, eq_false hm_eq, eq_true hm_rev,
              ↓reduceIte, ↓reduceDIte]
          rw [hval]
          exact hrev_Valid_inrSeg hall_out hm_rev
        · have hkpos : 0 < k := by omega
          have hext_nil : ext₁ = [] := by_contra fun he ↦ by
            have hmid' := (ext_ne_nil_imp_mid_eq hP hk2 q hsub
              (fun t ht0 htl ↦ hP.neighborSet_ncard_eq_two ht0 htl) hpOut hpIn he).1
            exact hmid'.elim hm_eq hm_rev
          have hrest2_nil : rest₂ = [] := by_contra fun hr2 ↦ by
            have hr2_rev_ne : rest₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hr2
            have hm_rev_ne : mid.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hmid_ne
            have hqrev_sp : rest₂.reverse ++ mid.reverse = q.reverse.verts := by
              simp [← hsp_all, hext_nil]
            have htk := takeWhile_append_of_pos_of_neg pOut
              (fun v hv ↦ (hpOut v).mpr (hall_out v (List.mem_reverse.mp hv)))
              fun hm ↦ Bool.eq_false_iff.mpr fun ht ↦
                ((hpOut _).mp ht) (hmid_in _ (List.mem_reverse.mp (List.head_mem hm)))
            rw [hqrev_sp] at htk
            have htk2 := takeWhile_append_of_pos_of_neg pIn
              (fun v hv ↦ (hpIn v).mpr (hmid_in v (List.mem_reverse.mp hv)))
              fun h ↦ (h rfl).elim
            rw [List.append_nil] at htk2
            have hsub_rev : ∀ v ∈ p.verts, v ∈ q.reverse.verts := fun v hv ↦ by
              rw [GraphPath.verts_reverse, List.mem_reverse]; exact hsub v hv
            have hdeg_rev t (ht0 : 0 < t) (htl : t + 1 < q.reverse.verts.length) :
                (G.neighborSet (q.reverse.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 := by
              simp only [GraphPath.verts_reverse, List.length_reverse] at htl ⊢
              rw [List.getElem_reverse]
              have hlt' : t + 1 < (P b).verts.length := htl
              exact hP.neighborSet_ncard_eq_two (b := b) (i := (P b).verts.length - 1 - t)
                (by omega) (by omega)
            have hex' := (ext_ne_nil_imp_mid_eq hP hk2 q.reverse hsub_rev hdeg_rev hpOut hpIn
              (by rw [htk.1]; exact hr2_rev_ne)).1
            simp only [htk.2, htk2.1] at hex'
            rcases hex' with h | h
            · exact hm_rev (by simpa using congrArg List.reverse h)
            · exact hm_eq (by simpa using congrArg List.reverse h)
          have hq_eq_mid : q.verts = mid := by
            rw [← hsp_all, hext_nil, hrest2_nil, List.nil_append, List.append_nil]
          let idx : List ℕ := mid.map (vertIdx p)
          have hidx_len : idx.length = k := by simp [idx, hmid_len]
          have hidx_nd : idx.Nodup := List.Nodup.map_on (fun a ha b hb hab ↦ by
            have h1 := getElem_vertIdx (hmid_in a ha); have h2 := getElem_vertIdx (hmid_in b hb)
            rw [← h1, ← h2]; simp only [hab]) hmid_nd
          have hidx_lt : ∀ x ∈ idx, x < k := fun x hx ↦ by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact vertIdx_lt (hmid_in v hv)
          have hmid_ch : mid.IsChain G.Adj := hq_eq_mid ▸ q.isChain
          have hidx_ch : idx.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x ∨
              (x = 0 ∧ y = k - 1) ∨ (x = k - 1 ∧ y = 0)) := by
            rw [List.isChain_iff_getElem]; intro s hs
            simp only [idx, List.length_map] at hs
            have hget_adj : G.Adj (mid[s]'(Nat.lt_of_succ_lt hs)) (mid[s + 1]'hs) :=
              List.isChain_iff_getElem.mp hmid_ch s hs
            have hs1 := hmid_in _ (List.getElem_mem (Nat.lt_of_succ_lt hs))
            have hs2 := hmid_in _ (List.getElem_mem hs)
            have hx_lt := vertIdx_lt hs1; have hy_lt := vertIdx_lt hs2
            have hne_xy : vertIdx p (mid[s]'(Nat.lt_of_succ_lt hs)) ≠ vertIdx p (mid[s + 1]'hs) :=
              fun heq ↦ hget_adj.ne ((getElem_vertIdx hs1).symm.trans
                (by simp only [heq]; exact getElem_vertIdx hs2))
            have hadj_xy : G.Adj (p.verts[vertIdx p (mid[s]'(Nat.lt_of_succ_lt hs))]'hx_lt)
                (p.verts[vertIdx p (mid[s + 1]'hs)]'hy_lt) := by
              rwa [getElem_vertIdx hs1, getElem_vertIdx hs2]
            simp only [idx, List.getElem_map]
            by_cases hx_int : 0 < vertIdx p (mid[s]'(Nat.lt_of_succ_lt hs)) ∧
                vertIdx p (mid[s]'(Nat.lt_of_succ_lt hs)) + 1 < k
            · have hm := adj_internal_eq hP (b := b₀) hx_int.1 hx_int.2 hadj_xy
              rcases hm with e | e <;> have hE := (p.nodup.getElem_inj_iff).mp e <;> omega
            · by_cases hy_int : 0 < vertIdx p (mid[s + 1]'hs) ∧
                  vertIdx p (mid[s + 1]'hs) + 1 < k
              · have hm := adj_internal_eq hP (b := b₀) hy_int.1 hy_int.2 hadj_xy.symm
                rcases hm with e | e <;> have hE := (p.nodup.getElem_inj_iff).mp e <;> omega
              · omega
          have hne_r1 : idx ≠ List.range k := fun h ↦ hm_eq <| List.ext_getElem
            (by rw [hmid_len]) fun s hs1 hs2 ↦ by
              have hg := getElem_eq_of_list_eq h (i := s) (by omega) (by simp; omega)
              simp only [idx, List.getElem_map, List.getElem_range] at hg
              have hv := getElem_vertIdx (hmid_in _ (List.getElem_mem hs1))
              rw [← hv]; simp only [hg]
          have hne_r2 : idx ≠ (List.range k).reverse := fun h ↦ hm_rev <| List.ext_getElem
            (by simp [hmid_len, k]) fun s hs1 hs2 ↦ by
              have hg := getElem_eq_of_list_eq h (i := s) (by omega) (by simp; omega)
              simp only [idx, List.getElem_map, List.getElem_reverse, List.length_range,
                List.getElem_range] at hg
              have hv := getElem_vertIdx (hmid_in _ (List.getElem_mem hs1))
              rw [← hv, List.getElem_reverse]; simp only [hg, k]
          obtain ⟨⟨s, hs, hwrap⟩, c, hc, hce⟩ :=
            isChain_cycle_perm_cases hk3 hidx_len hidx_nd hidx_lt hidx_ch hne_r1 hne_r2
          have hadj_ends : G.Adj (p.verts[0]'(by omega)) (p.verts[k - 1]'(by omega)) := by
            have hs_lt : s + 1 < mid.length := by simp [idx] at hs; omega
            have hadj_s : G.Adj (mid[s]'(Nat.lt_of_succ_lt hs_lt)) (mid[s + 1]'hs_lt) :=
              List.isChain_iff_getElem.mp hmid_ch s hs_lt
            have hs1 : mid[s]'(Nat.lt_of_succ_lt hs_lt) ∈ p.verts :=
              hmid_in _ (List.getElem_mem (Nat.lt_of_succ_lt hs_lt))
            have hs2 : mid[s + 1]'hs_lt ∈ p.verts := hmid_in _ (List.getElem_mem hs_lt)
            simp only [idx, List.getElem_map] at hwrap
            rcases hwrap with ⟨h0, hk1⟩ | ⟨hk1, h0⟩
            · have h0' : p.verts[0]'(by omega) = mid[s]'(Nat.lt_of_succ_lt hs_lt) := by
                have := getElem_vertIdx hs1; rw [← this]; simp only [h0]
              have hk1' : p.verts[k - 1]'(by omega) = mid[s + 1]'hs_lt := by
                have := getElem_vertIdx hs2; rw [← this]; simp only [hk1]
              exact h0' ▸ hk1' ▸ hadj_s
            · have h0' : p.verts[0]'(by omega) = mid[s + 1]'hs_lt := by
                have := getElem_vertIdx hs2; rw [← this]; simp only [h0]
              have hk1' : p.verts[k - 1]'(by omega) = mid[s]'(Nat.lt_of_succ_lt hs_lt) := by
                have := getElem_vertIdx hs1; rw [← this]; simp only [hk1]
              exact (h0' ▸ hk1' ▸ hadj_s.symm)
          have hmid_hd_eq : mid.headD (p.verts[0]'hkpos) = mid.head hmid_ne := by
            have go : ∀ (l : List V) (hl : l ≠ []) (d : V), l.headD d = l.head hl := by
              rintro (_ | ⟨_, _⟩) hl _
              · exact (hl rfl).elim
              · rfl
            exact go mid hmid_ne _
          have hmid_gl_eq : mid.getLastD (p.verts[0]'hkpos) = mid.getLast hmid_ne := by
            have go : ∀ (l : List V) (hl : l ≠ []) (d : V), l.getLastD d = l.getLast hl := by
              intro l; induction l with
              | nil => intro h; exact (h rfl).elim
              | cons a t ih =>
                  intro _ d
                  cases t with
                  | nil => rfl
                  | cons b s => simpa [List.getLastD_cons] using ih (List.cons_ne_nil b s) d
            exact go mid hmid_ne _
          have hj0_eq : vertIdx p (mid.headD (p.verts[0]'hkpos)) =
              idx.head (List.ne_nil_of_length_pos (by omega)) := by
            rw [hmid_hd_eq]; simp [idx, List.head_map]
          have hj1_eq : vertIdx p (mid.getLastD (p.verts[0]'hkpos)) =
              idx.getLast (List.ne_nil_of_length_pos (by omega)) := by
            rw [hmid_gl_eq]; simp [idx, List.getLast_map]
          have hq_ne : q.verts ≠ [] := hq_eq_mid ▸ hmid_ne
          rcases hce with ⟨h0c, h1c⟩ | ⟨h0c, h1c⟩
          · have hsucc : vertIdx p (mid.headD (p.verts[0]'hkpos)) + 1 =
                vertIdx p (mid.getLastD (p.verts[0]'hkpos)) := by
              rw [hj0_eq, hj1_eq, h0c, h1c]
            have hval : contractedVertsSubset p q = bridgePath p c [] false := by
              change (if ∀ v ∈ rest₂, v ∉ p.verts then
                if _ : k = 2 then _ else if mid = p.verts then _
                else if mid = p.verts.reverse then _
                else if hkpos : 0 < k then
                  let j0 := vertIdx p (mid.headD (p.verts[0]'hkpos))
                  let j1 := vertIdx p (mid.getLastD (p.verts[0]'hkpos))
                  if j0 + 1 = j1 then bridgePath p j0 [] false else bridgePath p j1 [] true
                else [] else _) = _
              simp only [eq_true hall_out, eq_false hk_eq2, eq_false hm_eq, eq_false hm_rev,
                hkpos, ↓reduceIte, ↓reduceDIte]
              rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hsucc).elim), hj0_eq, h0c]
            rw [hval]
            have hq_hd : q.verts.head hq_ne = p.verts[c]'(by omega) := by
              have h1 := getElem_vertIdx (hmid_in _ (List.head_mem hmid_ne))
              have hidx0 : vertIdx p (mid.head hmid_ne) = c := by rw [← hmid_hd_eq, hj0_eq, h0c]
              have hqhd : q.verts.head hq_ne = mid.head hmid_ne := Option.some.inj <| by
                rw [← List.head?_eq_some_head hq_ne, hq_eq_mid, List.head?_eq_some_head hmid_ne]
              rw [hqhd, ← h1]; simp only [hidx0]
            have hq_gl : q.verts.getLast hq_ne = p.verts[c + 1]'hc := by
              have h1 := getElem_vertIdx (hmid_in _ (List.getLast_mem hmid_ne))
              have hidx1 : vertIdx p (mid.getLast hmid_ne) = c + 1 := by
                rw [← hmid_gl_eq, hj1_eq, h1c]
              have hqgl : q.verts.getLast hq_ne = mid.getLast hmid_ne := Option.some.inj <| by
                rw [← List.getLast?_eq_some_getLast hq_ne, hq_eq_mid,
                  List.getLast?_eq_some_getLast hmid_ne]
              rw [hqgl, ← h1]; simp only [hidx1]
            exact caseB_cycle_fwd p q hk3 hsub (fun v hv ↦ hmid_in v (hq_eq_mid ▸ hv))
              hadj_ends hc hq_ne hq_hd hq_gl
          · have hne_succ : ¬ (vertIdx p (mid.headD (p.verts[0]'hkpos)) + 1 =
                vertIdx p (mid.getLastD (p.verts[0]'hkpos))) := by
              rw [hj0_eq, hj1_eq, h0c, h1c]; omega
            have hval : contractedVertsSubset p q = bridgePath p c [] true := by
              change (if ∀ v ∈ rest₂, v ∉ p.verts then
                if _ : k = 2 then _ else if mid = p.verts then _
                else if mid = p.verts.reverse then _
                else if hkpos : 0 < k then
                  let j0 := vertIdx p (mid.headD (p.verts[0]'hkpos))
                  let j1 := vertIdx p (mid.getLastD (p.verts[0]'hkpos))
                  if j0 + 1 = j1 then bridgePath p j0 [] false else bridgePath p j1 [] true
                else [] else _) = _
              simp only [eq_true hall_out, eq_false hk_eq2, eq_false hm_eq, eq_false hm_rev,
                hkpos, ↓reduceIte, ↓reduceDIte]
              rw [ite_eq_right_iff.mpr (fun hpos ↦ (hne_succ hpos).elim), hj1_eq, h1c]
            rw [hval, bridgePath_true_eq]
            have hqrev_sub : ∀ v ∈ p.verts, v ∈ q.reverse.verts := fun v hv ↦ by
              rw [GraphPath.verts_reverse, List.mem_reverse]; exact hsub v hv
            have hqrev_sub_p : ∀ v ∈ q.reverse.verts, v ∈ p.verts := fun v hv ↦ by
              simp only [GraphPath.verts_reverse, List.mem_reverse] at hv
              exact hmid_in v (hq_eq_mid ▸ hv)
            have hqrev_ne : q.reverse.verts ≠ [] := by
              rw [GraphPath.verts_reverse]; exact List.reverse_ne_nil_iff.mpr hq_ne
            have hqrev_hd : q.reverse.verts.head hqrev_ne = p.verts[c]'(by omega) := by
              have h1 := getElem_vertIdx (hmid_in _ (List.getLast_mem hmid_ne))
              have hidx1 : vertIdx p (mid.getLast hmid_ne) = c := by rw [← hmid_gl_eq, hj1_eq, h1c]
              have hqhd : q.reverse.verts.head hqrev_ne = mid.getLast hmid_ne :=
                Option.some.inj <| by
                  rw [← List.head?_eq_some_head hqrev_ne, GraphPath.verts_reverse,
                    List.head?_reverse, hq_eq_mid, List.getLast?_eq_some_getLast hmid_ne]
              rw [hqhd, ← h1]; simp only [hidx1]
            have hqrev_gl : q.reverse.verts.getLast hqrev_ne = p.verts[c + 1]'hc := by
              have h1 := getElem_vertIdx (hmid_in _ (List.head_mem hmid_ne))
              have hidx0 : vertIdx p (mid.head hmid_ne) = c + 1 := by rw [← hmid_hd_eq, hj0_eq, h0c]
              have hqgl : q.reverse.verts.getLast hqrev_ne = mid.head hmid_ne :=
                Option.some.inj <| by
                  rw [← List.getLast?_eq_some_getLast hqrev_ne, GraphPath.verts_reverse,
                    List.getLast?_reverse, hq_eq_mid, List.head?_eq_some_head hmid_ne]
              rw [hqgl, ← h1]; simp only [hidx0]
            exact (caseB_cycle_fwd p q.reverse hk3 hqrev_sub hqrev_sub_p hadj_ends hc
              hqrev_ne hqrev_hd hqrev_gl).reverse
  · obtain ⟨v_in, hv_r2, hv_p⟩ := by simpa [not_forall] using hall_out
    have hrest2_ne : rest₂ ≠ [] := List.ne_nil_of_mem hv_r2
    have hext_nil : ext₁ = [] := by_contra fun he ↦ by
      have hnot := (ext_ne_nil_imp_mid_eq hP hk2 q hsub
        (fun t ht0 htl ↦ hP.neighborSet_ncard_eq_two ht0 htl) hpOut hpIn he).2
      exact hnot v_in hv_r2 hv_p
    let bridge := rest₂.takeWhile (· ∉ p.verts)
    let R := rest₂.dropWhile (· ∉ p.verts)
    have hsp3 : bridge ++ R = rest₂ := List.takeWhile_append_dropWhile
    have hq_sp : mid ++ bridge ++ R = q.verts := by
      rw [← hsp_all, hext_nil, List.nil_append, ← hsp3, List.append_assoc]
    have hbr_out : ∀ v ∈ bridge, v ∉ p.verts := fun v hv ↦
      (hpOut v).mp (List.mem_takeWhile_imp hv)
    have hbr_ne : bridge ≠ [] := fun hb ↦ by
      have hd := List.head_dropWhile_not (l := rest₁) (p := pIn) hrest2_ne
      have hd_out : rest₂.head hrest2_ne ∉ p.verts := fun hin ↦
        Bool.false_ne_true (hd.symm.trans ((hpIn _).mpr hin))
      exact List.takeWhile_eq_nil_iff.mp hb (List.length_pos_of_ne_nil hrest2_ne)
        ((hpOut _).mpr (by simpa [List.head_eq_getElem_zero] using hd_out))
    have hR_ne : R ≠ [] := fun hR0 ↦ by
      have hv_br : v_in ∈ bridge := by simpa [← hsp3, hR0] using hv_r2
      exact hbr_out v_in hv_br hv_p
    have hR_hd_in : R.head hR_ne ∈ p.verts := by
      have hd := List.head_dropWhile_not (l := rest₂) (p := pOut) hR_ne
      by_contra hnot; exact Bool.false_ne_true (hd.symm.trans ((hpOut _).mpr hnot))
    have hch_all := List.isChain_append.mp (hq_sp ▸ q.isChain)
    have hch_12 := List.isChain_append.mp hch_all.1
    have hnd_all := List.nodup_append.mp (hq_sp ▸ q.nodup)
    have hadj_mb : G.Adj (mid.getLast hmid_ne) (bridge.head hbr_ne) :=
      hch_12.2.2 _ (List.getLast?_eq_some_getLast hmid_ne) _ (List.head?_eq_some_head hbr_ne)
    have hadj_bR : G.Adj (bridge.getLast hbr_ne) (R.head hR_ne) :=
      hch_all.2.2 _ ((List.getLast?_append_of_ne_nil _ hbr_ne).trans
        (List.getLast?_eq_some_getLast hbr_ne)) _ (List.head?_eq_some_head hR_ne)
    have hmid_last_end : mid.getLast hmid_ne = p.verts[0]'(by omega) ∨
        mid.getLast hmid_ne = p.verts[k - 1]'(by omega) := by
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hmid_in _ (List.getLast_mem hmid_ne))
      by_contra hne; rw [not_or] at hne
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h ↦ hne.1 (hj_eq ▸ by simp [h])
      have hjl : j + 1 < k := lt_of_le_of_ne (Nat.lt_iff_add_one_le.mp hj)
        fun h ↦ hne.2 (hj_eq ▸ by congr 1; omega)
      rcases adj_internal_eq hP (b := b₀) hj0 hjl (hj_eq ▸ hadj_mb) with h1 | h2 <;>
        exact hbr_out _ (List.head_mem hbr_ne) (by assumption ▸ List.getElem_mem _)
    have hR_hd_end : R.head hR_ne = p.verts[0]'(by omega) ∨
        R.head hR_ne = p.verts[k - 1]'(by omega) := by
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hR_hd_in
      by_contra hne; rw [not_or] at hne
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h ↦ hne.1 (hj_eq ▸ by simp [h])
      have hjl : j + 1 < k := lt_of_le_of_ne (Nat.lt_iff_add_one_le.mp hj)
        fun h ↦ hne.2 (hj_eq ▸ by congr 1; omega)
      rcases adj_internal_eq hP (b := b₀) hj0 hjl (hj_eq ▸ hadj_bR.symm) with h1 | h2 <;>
        exact hbr_out _ (List.getLast_mem hbr_ne) (by assumption ▸ List.getElem_mem _)
    have hne_end : mid.getLast hmid_ne ≠ R.head hR_ne :=
      hnd_all.2.2 _ (List.mem_append_left _ (List.getLast_mem hmid_ne)) _ (List.head_mem hR_ne)
    have h0_ne_k : p.verts[0]'(by omega) ≠ p.verts[k - 1]'(by omega) :=
      fun h ↦ by have := (p.nodup.getElem_inj_iff).mp h; omega
    have hp_deg : ∀ t (_ : 0 < t) (htl : t + 1 < k),
        (G.neighborSet (p.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 :=
      fun _ ht0 htl ↦ hP.neighborSet_ncard_eq_two ht0 htl
    have hq_deg : ∀ t (_ : 0 < t) (htl : t + 1 < q.verts.length),
        (G.neighborSet (q.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 :=
      fun _ ht0 htl ↦ hP.neighborSet_ncard_eq_two ht0 htl
    by_cases hk_eq2 : k = 2
    · have hval : contractedVertsSubset p q = [.inr ⟨0, by omega⟩] ++ mapInlSub p bridge := by
        change (if ∀ v ∈ rest₂, v ∉ p.verts then _ else
          if _ : k = 2 then [.inr ⟨0, by omega⟩] ++ mapInlSub p bridge else _) = _
        simp only [eq_false hall_out, eq_true hk_eq2, ↓reduceIte, ↓reduceDIte]
      rw [hval]
      have hR_in : ∀ v ∈ R, v ∈ p.verts := by
        rcases hmid_last_end with hm0 | hm1
        · have hRh : R.head hR_ne = p.verts[k - 1]'(by omega) :=
            hR_hd_end.elim (fun h0 ↦ (hne_end (hm0.trans h0.symm)).elim) id
          exact (caseB2_analyze p q hk2 hp_deg hq_deg hsub hq_sp hmid_ne hbr_ne hR_ne
            hmid_in hbr_out hm0 hRh).2.2.1
        · have hRh : R.head hR_ne = p.verts[0]'(by omega) :=
            hR_hd_end.elim id (fun hk1 ↦ (hne_end (hm1.trans hk1.symm)).elim)
          have hprev := caseB2_analyze p.reverse q (by simpa using hk2)
            (fun t ht0 htl ↦ by
              simp only [GraphPath.verts_reverse, List.length_reverse] at htl ⊢
              rw [List.getElem_reverse]; exact hp_deg (k - 1 - t) (by omega) (by omega))
            hq_deg (fun v hv ↦ hsub v (by simpa using hv)) hq_sp hmid_ne hbr_ne hR_ne
            (fun v hv ↦ by simpa using hmid_in v hv)
            (fun v hv ↦ by simpa [GraphPath.verts_reverse] using hbr_out v hv)
            (by simpa [GraphPath.verts_reverse, List.getElem_reverse] using hm1)
            (by simpa [GraphPath.verts_reverse, List.getElem_reverse] using hRh)
          exact fun v hv ↦ by simpa using hprev.2.2.1 v hv
      exact caseB2_k2_fwd p q hk_eq2 hq_sp hmid_ne hbr_ne hR_ne hmid_in hbr_out hR_in
        (by simpa [hk_eq2] using hmid_last_end)
    · have hk3 : 3 ≤ k := by omega
      have hkpos : 0 < k := by omega
      by_cases hml : mid.getLast? = some (p.verts[0]'hkpos)
      · have hm0 : mid.getLast hmid_ne = p.verts[0]'(by omega) := Option.some.inj <| by
          rw [← List.getLast?_eq_some_getLast hmid_ne, hml]
        have hRh : R.head hR_ne = p.verts[k - 1]'(by omega) :=
          hR_hd_end.elim (fun h0 ↦ (hne_end (hm0.trans h0.symm)).elim) id
        have hval : contractedVertsSubset p q =
            bridgePath p (mid.length - 1) (mapInlSub p bridge) false := by
          change (if ∀ v ∈ rest₂, v ∉ p.verts then _ else
            if _ : k = 2 then _ else if hkpos : 0 < k then
              if mid.getLast? = some (p.verts[0]'hkpos) then
                bridgePath p (mid.length - 1) (mapInlSub p bridge) false
              else _ else _) = _
          simp only [eq_false hall_out, eq_false hk_eq2, hkpos, ↓reduceIte, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hml).elim)]
        rw [hval]
        exact caseB2_fwd p q hk3 hp_deg hq_deg hsub hq_sp hmid_ne hbr_ne hR_ne
          hmid_in hbr_out hm0 hRh
      · have hmk : mid.getLast hmid_ne = p.verts[k - 1]'(by omega) := by
          rcases hmid_last_end with h0 | hk1
          · exact (hml (by rw [List.getLast?_eq_some_getLast hmid_ne, h0])).elim
          · exact hk1
        have hRh : R.head hR_ne = p.verts[0]'(by omega) :=
          hR_hd_end.elim id (fun hk1 ↦ (hne_end (hmk.trans hk1.symm)).elim)
        have hval : contractedVertsSubset p q =
            bridgePath p (R.length - 1) (mapInlSub p bridge).reverse true := by
          change (if ∀ v ∈ rest₂, v ∉ p.verts then _ else
            if _ : k = 2 then _ else if hkpos : 0 < k then
              if mid.getLast? = some (p.verts[0]'hkpos) then _
              else bridgePath p (R.length - 1) (mapInlSub p bridge).reverse true else _) = _
          simp only [eq_false hall_out, eq_false hk_eq2, hkpos, ↓reduceIte, ↓reduceDIte]
          rw [ite_eq_right_iff.mpr (fun hpos ↦ (hml hpos).elim)]
        rw [hval, bridgePath_true_eq]
        have hR_in : ∀ v ∈ R, v ∈ p.verts := by
          have hprev := caseB2_analyze p.reverse q (by simpa using hk2)
            (fun t ht0 htl ↦ by
              simp only [GraphPath.verts_reverse, List.length_reverse] at htl ⊢
              rw [List.getElem_reverse]; exact hp_deg (k - 1 - t) (by omega) (by omega))
            hq_deg (fun v hv ↦ hsub v (by simpa using hv)) hq_sp hmid_ne hbr_ne hR_ne
            (fun v hv ↦ by simpa using hmid_in v hv)
            (fun v hv ↦ by simpa [GraphPath.verts_reverse] using hbr_out v hv)
            (by simpa [GraphPath.verts_reverse, List.getElem_reverse] using hmk)
            (by simpa [GraphPath.verts_reverse, List.getElem_reverse] using hRh)
          exact fun v hv ↦ by simpa using hprev.2.2.1 v hv
        have hqrev_sp : R.reverse ++ bridge.reverse ++ mid.reverse = q.reverse.verts := by
          simp [← hq_sp, List.append_assoc]
        have hqrev_deg : ∀ t (_ : 0 < t) (htl : t + 1 < q.reverse.verts.length),
            (G.neighborSet (q.reverse.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 := by
          intro t ht0 htl
          simp only [GraphPath.verts_reverse, List.length_reverse] at htl ⊢
          rw [List.getElem_reverse]
          have hlt' : t + 1 < q.verts.length := htl
          exact hq_deg (q.verts.length - 1 - t) (by omega) (by omega)
        have hqrev_sub : ∀ v ∈ p.verts, v ∈ q.reverse.verts := fun v hv ↦ by
          rw [GraphPath.verts_reverse, List.mem_reverse]; exact hsub v hv
        have hrev := caseB2_fwd p q.reverse hk3 hp_deg hqrev_deg hqrev_sub
          hqrev_sp (List.reverse_ne_nil_iff.mpr hR_ne) (List.reverse_ne_nil_iff.mpr hbr_ne)
          (List.reverse_ne_nil_iff.mpr hmid_ne) (fun v hv ↦ hR_in v (List.mem_reverse.mp hv))
          (fun v hv ↦ hbr_out v (List.mem_reverse.mp hv))
          (by simpa [List.getLast_reverse] using hRh) (by simpa [List.head_reverse] using hmk)
        simpa [mapInlSub_reverse, List.length_reverse] using hrev.reverse

/-- Full `ValidContractedList` invariant for `contractedVertsList (P b₀) (P b)` whenever
`2 ≤ (P b₀).verts.length`. -/
theorem contractedVertsList_valid {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) (b₀ b : β) (hk2 : 2 ≤ (P b₀).verts.length) :
    ValidContractedList (P b₀) (P b) (contractedVertsList (P b₀) (P b)) := by
  by_cases hsub : ∀ v ∈ (P b₀).verts, v ∈ (P b).verts
  · rw [contractedVertsList_of_subset hk2 hsub]
    exact caseB_valid_and_mem hP hk2 hsub
  · rw [contractedVertsList_of_not_subset hk2 hsub]
    exact caseA_valid_and_mem hP hk2 hsub

end Papers.arxiv_2511_13089

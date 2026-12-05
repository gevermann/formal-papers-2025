module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.HongZhangTwoTree

/-!
# Isolated-Vertex Elimination and Hong–Zhang–Qin Neighborhood Theorem

This module completes the formalization of the Hong–Zhang–Qin theorem (Theorem 1.5)
on two completely independent spanning trees under the neighborhood-union bound
`|N(u) ∪ N(v)| ≥ |V(G)| / 2` and common-neighborhood bound `|N(u) ∩ N(v)| ≥ 3` for all distinct
nonadjacent pairs in finite graphs of order at least `8`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_11522.bipTreeComps_eq_empty_of_isMinExtremalBipSet`:
  every weight-minimizing bipartition `V₁` (`IsMinExtremalBipSet G V₁`) has no tree connected
  components in `bipartiteCutGraph G V₁ V₁ᶜ`.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_union_ge_of_inter_ge_three`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_union_ge_of_inter_ge_three`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_of_real_union_ge_of_inter_ge_three`,
  `Papers.arxiv_2502_11522.hasCISTs_two_of_real_union_ge_of_inter_ge_three`:
  Theorem 1.5 (`\label{th3}`, Hong–Zhang with the corrected order bound $n \ge 8$ of Qin et al.)
  in both `2`-CIST-partition and `HasCISTs G 2` forms and for both natural-number and real
  half-order neighborhood-union hypotheses.

## Source correspondence

* Theorem 1.5 (`\label{th3}`, citing Hong and Zhang with Qin et al.'s lower bound $n \ge 8$) of
  Jie Ma and Junqing Cai, *Fan's condition for completely independent spanning trees*,
  `arXiv:2502.11522v1` (`CIST.tex`, lines 122–124).

## Formalization Notes

None.
-/

public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Shortest-cycle chordless and exterior-degree bounds -/

private def IsMinCycle {W : Type*} (H : SimpleGraph W) (u : W) (c : H.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ (v : W) (c' : H.Walk v v), c'.IsCycle → c.length ≤ c'.length

private lemma exists_isMinCycle {W : Type*} {H : SimpleGraph W}
    (hex : ∃ (u : W) (c : H.Walk u u), c.IsCycle) :
    ∃ (u : W) (c : H.Walk u u), IsMinCycle H u c := by
  classical
  let P : ℕ → Prop := fun n => ∃ (u : W) (c : H.Walk u u), c.IsCycle ∧ c.length = n
  have hP : ∃ n, P n := by
    obtain ⟨u, c, hc⟩ := hex
    exact ⟨c.length, u, c, hc, rfl⟩
  let n₀ := Nat.find hP
  obtain ⟨u, c, hc, hlen⟩ := Nat.find_spec hP
  refine ⟨u, c, hc, fun v c' hc' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hP ⟨v, c', hc', rfl⟩

private lemma walk_not_nil_of_isCycle {W : Type*} {H : SimpleGraph W} {u : W}
    {c : H.Walk u u} (hc : c.IsCycle) : ¬ c.Nil := by
  rintro ⟨⟩
  simp at hc

private lemma walk_support_eq_cons {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) : p.support = u :: p.support.tail := by
  cases p <;> simp

private lemma isPath_dropUntil_of_isCycle {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {u x : W} {c : H.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) (hne : x ≠ u) :
    (c.dropUntil x hx).IsPath := by
  rw [Walk.isPath_def]
  let p₁ := c.takeUntil x hx
  let p₂ := c.dropUntil x hx
  have hspec : p₁.append p₂ = c := c.take_spec hx
  have hsupp : p₁.support ++ p₂.support.tail = c.support := by
    rw [← hspec]
    exact (Walk.support_append p₁ p₂).symm
  have hp₁_cons : p₁.support = u :: p₁.support.tail := walk_support_eq_cons p₁
  have hp₂_cons : p₂.support = x :: p₂.support.tail := walk_support_eq_cons p₂
  have htail : p₁.support.tail ++ p₂.support.tail = c.support.tail := by
    have h := congrArg List.tail hsupp
    rw [hp₁_cons, List.cons_append, List.tail_cons] at h
    have hc_cons : c.support = u :: c.support.tail := walk_support_eq_cons c
    rw [hc_cons, List.tail_cons] at h
    exact h
  have hnodup : (p₁.support.tail ++ p₂.support.tail).Nodup := htail ▸ hc.support_nodup
  rw [List.nodup_append] at hnodup
  have hx_mem_p₁ : x ∈ p₁.support := p₁.end_mem_support
  rw [hp₁_cons, List.mem_cons] at hx_mem_p₁
  have hx_tail : x ∈ p₁.support.tail := hx_mem_p₁.resolve_left hne
  have hx_not_p₂ : x ∉ p₂.support.tail := fun h => hnodup.2.2 x hx_tail x h rfl
  rw [hp₂_cons]
  exact List.nodup_cons.mpr ⟨hx_not_p₂, hnodup.2.1⟩

private lemma card_neighborFinset_inter_support_le_two_of_isMinCycle {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj] {u₀ a : W} {c₀ : H.Walk u₀ u₀}
    (hc : IsMinCycle H u₀ c₀) (ha : a ∈ c₀.support) :
    (H.neighborFinset a ∩ c₀.support.toFinset).card ≤ 2 := by
  let c := c₀.rotate a ha
  have hc_cyc : c.IsCycle := hc.1.rotate ha
  have hc_len : c.length = c₀.length := Walk.length_rotate c₀ a ha
  have hc_supp : ∀ w, w ∈ c.support ↔ w ∈ c₀.support :=
    fun w => Walk.mem_support_rotate_iff c₀ a ha
  cases hc_eq : c with
  | nil => exact (walk_not_nil_of_isCycle (hc_eq ▸ hc_cyc) .nil).elim
  | @cons _ v₁ _ hadj₁ q =>
    have hc'_cyc : (Walk.cons hadj₁ q).IsCycle := hc_eq ▸ hc_cyc
    let v₂ := (Walk.cons hadj₁ q).reverse.snd
    have hsub : H.neighborFinset a ∩ c₀.support.toFinset ⊆ {v₁, v₂} := by
      intro z hz
      rw [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset] at hz
      obtain ⟨haz, hzc₀⟩ := hz
      have hzc : z ∈ (Walk.cons hadj₁ q).support := hc_eq ▸ (hc_supp z).mpr hzc₀
      by_cases hzv₁ : z = v₁
      · exact hzv₁ ▸ Finset.mem_insert_self _ _
      · by_cases hzv₂ : z = v₂
        · exact hzv₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exfalso
          have hza : z ≠ a := (H.ne_of_adj haz).symm
          let p₁ := (Walk.cons hadj₁ q).takeUntil z hzc
          let p₂ := (Walk.cons hadj₁ q).dropUntil z hzc
          have hp₁_path : p₁.IsPath := hc'_cyc.isPath_takeUntil hzc
          have hzq : z ∈ q.support := by
            rw [Walk.support_cons, List.mem_cons] at hzc
            exact hzc.resolve_left hza
          have hp₁_eq : p₁ = Walk.cons hadj₁ (q.takeUntil z hzq) :=
            Walk.takeUntil_cons hzq hza.symm hadj₁
          have hp₂_two : 2 ≤ p₂.length := by
            cases hp₂_eq : p₂ with
            | nil => exact (hza rfl).elim
            | @cons _ w _ hadj_zw q' =>
              cases hq'_eq : q' with
              | nil =>
                exfalso
                have hrev : (Walk.cons hadj₁ q).reverse =
                    Walk.cons hadj_zw.symm p₁.reverse := by
                  have hspec : p₁.append p₂ = Walk.cons hadj₁ q :=
                    (Walk.cons hadj₁ q).take_spec hzc
                  rw [← hspec, Walk.reverse_append, hp₂_eq, hq'_eq]
                  simp [Walk.reverse_cons]
                have hv₂_eq : v₂ = z := by
                  change (Walk.cons hadj₁ q).reverse.snd = z
                  rw [hrev]
                  simp
                exact hzv₂ hv₂_eq.symm
              | cons _ _ => simp
          have hspec_len : p₁.length + p₂.length = (Walk.cons hadj₁ q).length := by
            have h := congrArg Walk.length ((Walk.cons hadj₁ q).take_spec hzc)
            rwa [Walk.length_append] at h
          have he_not : s(z, a) ∉ p₁.edges := by
            intro hmem
            rw [hp₁_eq, Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hq_edge
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact hza h1
              · exact hzv₁ h2
            · have ha_mem := Walk.snd_mem_support_of_mem_edges _ hq_edge
              have hnodup := hp₁_path.support_nodup
              rw [hp₁_eq, Walk.support_cons, List.nodup_cons] at hnodup
              exact hnodup.1 ha_mem
          have hc'_new : (Walk.cons haz.symm p₁).IsCycle :=
            (Walk.cons_isCycle_iff p₁ haz.symm).mpr ⟨hp₁_path, he_not⟩
          have hlt : (Walk.cons haz.symm p₁).length < c₀.length := by
            rw [← hc_len, hc_eq]
            simp only [Walk.length_cons] at hspec_len ⊢
            omega
          have hle := hc.2 z (Walk.cons haz.symm p₁) hc'_new
          omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma isCycle_shortcut_of_isPath_not_mem {W : Type*} {H : SimpleGraph W} {w a b : W}
    {q : H.Walk a b} (hq : q.IsPath) (hab : a ≠ b) (hwq : w ∉ q.support)
    (hwa : H.Adj w a) (hbw : H.Adj b w) :
    (Walk.cons hwa (q.concat hbw)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨(Walk.isPath_concat (p := q) hbw).mpr ⟨hq, hwq⟩, fun hmem => ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hq_edge | heq
  · exact hwq (Walk.fst_mem_support_of_mem_edges _ hq_edge)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hwq (h1 ▸ q.end_mem_support)
    · exact hab h2

private lemma card_neighborFinset_inter_support_le_two_of_not_mem {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj] {u₀ w : W} {c₀ : H.Walk u₀ u₀}
    (hc : IsMinCycle H u₀ c₀) (h4 : 4 ≤ c₀.length) (hw : w ∉ c₀.support) :
    (H.neighborFinset w ∩ c₀.support.toFinset).card ≤ 2 := by
  by_contra! h3
  obtain ⟨S₃, hS₃sub, hS₃card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤
    (H.neighborFinset w ∩ c₀.support.toFinset).card)
  obtain ⟨x₁, T₂, hx₁T, rfl, hTcard⟩ := Finset.card_eq_succ.mp hS₃card
  obtain ⟨x₂, x₃, hx₂₃, rfl⟩ := Finset.card_eq_two.mp hTcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁T
  have hx₁₂ : x₁ ≠ x₂ := hx₁T.1
  have hx₁₃ : x₁ ≠ x₃ := hx₁T.2
  have hx₁m := hS₃sub (Finset.mem_insert_self _ _)
  have hx₂m := hS₃sub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx₃m :=
    hS₃sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset] at hx₁m hx₂m hx₃m
  obtain ⟨hwx₁, hx₁c₀⟩ := hx₁m
  obtain ⟨hwx₂, hx₂c₀⟩ := hx₂m
  obtain ⟨hwx₃, hx₃c₀⟩ := hx₃m
  let c₁ := c₀.rotate x₁ hx₁c₀
  have hc₁ : c₁.IsCycle := hc.1.rotate hx₁c₀
  have hc₁_len : c₁.length = c₀.length := Walk.length_rotate c₀ x₁ hx₁c₀
  have hc₁_supp : ∀ z, z ∈ c₁.support ↔ z ∈ c₀.support :=
    fun z => Walk.mem_support_rotate_iff c₀ x₁ hx₁c₀
  have hwc₁ : w ∉ c₁.support := fun h => hw ((hc₁_supp w).mp h)
  have hx₂c₁ : x₂ ∈ c₁.support := (hc₁_supp x₂).mpr hx₂c₀
  have hx₃c₁ : x₃ ∈ c₁.support := (hc₁_supp x₃).mpr hx₃c₀
  let Q₁ := c₁.takeUntil x₂ hx₂c₁
  let R := c₁.dropUntil x₂ hx₂c₁
  have hQ₁_path : Q₁.IsPath := hc₁.isPath_takeUntil hx₂c₁
  have hR_path : R.IsPath := isPath_dropUntil_of_isCycle hc₁ hx₂c₁ hx₁₂.symm
  have hQ₁R_len : Q₁.length + R.length = c₀.length := by
    have h := congrArg Walk.length (c₁.take_spec hx₂c₁)
    rw [Walk.length_append, hc₁_len] at h
    exact h
  have check_piece : ∀ {a b : W} (W₀ : H.Walk a b),
      W₀.IsPath → a ≠ b → W₀.support ⊆ c₁.support → H.Adj w a → H.Adj w b →
      W₀.length + 2 < c₀.length → False := by
    intro a b W₀ hWp hab hWsub hwa hwb hlt
    have hwW₀ : w ∉ W₀.support := fun h => hwc₁ (hWsub h)
    have hcyc' := isCycle_shortcut_of_isPath_not_mem hWp hab hwW₀ hwa hwb.symm
    have hle := hc.2 w (Walk.cons hwa (W₀.concat hwb.symm)) hcyc'
    simp only [Walk.length_cons, Walk.length_concat] at hle
    omega
  by_cases hx₃Q : x₃ ∈ Q₁.support
  · let W₁ := Q₁.takeUntil x₃ hx₃Q
    let W₂ := Q₁.dropUntil x₃ hx₃Q
    have hW₁_path : W₁.IsPath := hQ₁_path.takeUntil hx₃Q
    have hW₂_path : W₂.IsPath := hQ₁_path.dropUntil hx₃Q
    have hW₁W₂_len : W₁.length + W₂.length = Q₁.length := by
      have h := congrArg Walk.length (Q₁.take_spec hx₃Q)
      rwa [Walk.length_append] at h
    have hQ₁_sub : Q₁.support ⊆ c₁.support := c₁.support_takeUntil_subset_support hx₂c₁
    have hR_sub : R.support ⊆ c₁.support := c₁.support_dropUntil_subset_support hx₂c₁
    have hW₁_sub : W₁.support ⊆ c₁.support :=
      fun z hz => hQ₁_sub (Q₁.support_takeUntil_subset_support hx₃Q hz)
    have hW₂_sub : W₂.support ⊆ c₁.support :=
      fun z hz => hQ₁_sub (Q₁.support_dropUntil_subset_support hx₃Q hz)
    by_cases h1 : W₁.length + 2 < c₀.length
    · exact check_piece W₁ hW₁_path hx₁₃ hW₁_sub hwx₁ hwx₃ h1
    · by_cases h2 : W₂.length + 2 < c₀.length
      · exact check_piece W₂ hW₂_path hx₂₃.symm hW₂_sub hwx₃ hwx₂ h2
      · by_cases h3' : R.length + 2 < c₀.length
        · exact check_piece R hR_path hx₁₂.symm hR_sub hwx₂ hwx₁ h3'
        · omega
  · have hx₃R : x₃ ∈ R.support := by
      have hsupp : Q₁.support ++ R.support.tail = c₁.support := by
        rw [← c₁.take_spec hx₂c₁]
        exact (Walk.support_append Q₁ R).symm
      rw [← hsupp, List.mem_append] at hx₃c₁
      exact hx₃c₁.elim (fun h => (hx₃Q h).elim) (fun h => List.mem_of_mem_tail h)
    let W₂ := R.takeUntil x₃ hx₃R
    let W₃ := R.dropUntil x₃ hx₃R
    have hW₂_path : W₂.IsPath := hR_path.takeUntil hx₃R
    have hW₃_path : W₃.IsPath := hR_path.dropUntil hx₃R
    have hW₂W₃_len : W₂.length + W₃.length = R.length := by
      have h := congrArg Walk.length (R.take_spec hx₃R)
      rwa [Walk.length_append] at h
    have hQ₁_sub : Q₁.support ⊆ c₁.support := c₁.support_takeUntil_subset_support hx₂c₁
    have hR_sub : R.support ⊆ c₁.support := c₁.support_dropUntil_subset_support hx₂c₁
    have hW₂_sub : W₂.support ⊆ c₁.support :=
      fun z hz => hR_sub (R.support_takeUntil_subset_support hx₃R hz)
    have hW₃_sub : W₃.support ⊆ c₁.support :=
      fun z hz => hR_sub (R.support_dropUntil_subset_support hx₃R hz)
    by_cases h1 : Q₁.length + 2 < c₀.length
    · exact check_piece Q₁ hQ₁_path hx₁₂ hQ₁_sub hwx₁ hwx₂ h1
    · by_cases h2 : W₂.length + 2 < c₀.length
      · exact check_piece W₂ hW₂_path hx₂₃ hW₂_sub hwx₂ hwx₃ h2
      · by_cases h3' : W₃.length + 2 < c₀.length
        · exact check_piece W₃ hW₃_path hx₁₃.symm hW₃_sub hwx₃ hwx₁ h3'
        · omega

/-! ### Component cut-boundary helpers -/

private lemma exists_adj_avoiding_of_not_reachable_induce {W : Type*} {H : SimpleGraph W}
    {S : Set W} (hconn : (H.induce S).Connected) {w u₀ z : W}
    (_hw : w ∈ S) (hu₀ : u₀ ∈ S) (hz : z ∈ S) (huw : u₀ ≠ w) (hzw : z ≠ w)
    (hnr : ¬ (H.induce (S \ {w})).Reachable ⟨u₀, hu₀, huw⟩ ⟨z, hz, hzw⟩) :
    ∃ (a : W) (ha : a ∈ S \ {w}), H.Adj a w ∧
      ¬ (H.induce (S \ {w})).Reachable ⟨u₀, hu₀, huw⟩ ⟨a, ha⟩ := by
  let S' := S \ {w}
  let u₀' : ↥S' := ⟨u₀, hu₀, huw⟩
  let P : ↥S → Prop := fun x =>
    x.1 = w ∨ ∃ hx : x.1 ∈ S', (H.induce S').Reachable u₀' ⟨x.1, hx⟩
  have hPz : ¬ P ⟨z, hz⟩ := by
    rintro (h | ⟨_, hr⟩)
    · exact hzw h
    · exact hnr hr
  have hPu₀ : P ⟨u₀, hu₀⟩ := .inr ⟨⟨hu₀, huw⟩, Reachable.rfl⟩
  obtain ⟨p⟩ := hconn ⟨z, hz⟩ ⟨u₀, hu₀⟩
  have aux : ∀ {a b : ↥S} (q : (H.induce S).Walk a b), ¬ P a → P b →
      ∃ x₁ x₂ : ↥S, ¬ P x₁ ∧ P x₂ ∧ H.Adj x₁.1 x₂.1 := by
    intro a b q hna hPb
    induction q with
    | nil => exact (hna hPb).elim
    | @cons a m b hadj q' ih =>
      by_cases hPm : P m
      · exact ⟨a, m, hna, hPm, hadj⟩
      · exact ih hPm hPb
  obtain ⟨x₁, x₂, hnx₁, hx₂, hadj⟩ := aux p hPz hPu₀
  have hx₁w : x₁.1 ≠ w := fun h => hnx₁ (.inl h)
  have hx₁S' : x₁.1 ∈ S' := ⟨x₁.2, hx₁w⟩
  have hnr₁ : ¬ (H.induce S').Reachable u₀' ⟨x₁.1, hx₁S'⟩ :=
    fun hr => hnx₁ (.inr ⟨hx₁S', hr⟩)
  have hx₂w : x₂.1 = w := by
    rcases hx₂ with h | ⟨hx₂S', hr₂⟩
    · exact h
    · exfalso
      have e : (H.induce S').Adj ⟨x₂.1, hx₂S'⟩ ⟨x₁.1, hx₁S'⟩ := hadj.symm
      exact hnr₁ (hr₂.trans e.reachable)
  exact ⟨x₁.1, hx₁S', hx₂w ▸ hadj, hnr₁⟩

private lemma exists_adj_in_comp_of_induce_connected {W : Type*} {H : SimpleGraph W}
    {S : Set W} (hconn : (H.induce S).Connected) {w u₀ : W}
    (hw : w ∈ S) (hu₀ : u₀ ∈ S) (huw : u₀ ≠ w) :
    ∃ (b : W) (hb : b ∈ S \ {w}), H.Adj b w ∧
      (H.induce (S \ {w})).Reachable ⟨u₀, hu₀, huw⟩ ⟨b, hb⟩ := by
  let S' := S \ {w}
  let u₀' : ↥S' := ⟨u₀, hu₀, huw⟩
  let P : ↥S → Prop := fun x => ∃ hx : x.1 ∈ S', (H.induce S').Reachable u₀' ⟨x.1, hx⟩
  have hPu₀ : P ⟨u₀, hu₀⟩ := ⟨⟨hu₀, huw⟩, Reachable.rfl⟩
  have hnPw : ¬ P ⟨w, hw⟩ := fun ⟨hw', _⟩ => hw'.2 rfl
  obtain ⟨p⟩ := hconn ⟨u₀, hu₀⟩ ⟨w, hw⟩
  have aux : ∀ {a b : ↥S} (q : (H.induce S).Walk a b), P a → ¬ P b →
      ∃ x₁ x₂ : ↥S, P x₁ ∧ ¬ P x₂ ∧ H.Adj x₁.1 x₂.1 := by
    intro a b q hPa hnb
    induction q with
    | nil => exact (hnb hPa).elim
    | @cons a m b hadj q' ih =>
      by_cases hPm : P m
      · exact ih hPm hnb
      · exact ⟨a, m, hPa, hPm, hadj⟩
  obtain ⟨x₁, x₂, hx₁, hnx₂, hadj⟩ := aux p hPu₀ hnPw
  obtain ⟨hx₁S', hr₁⟩ := hx₁
  have hx₂w : x₂.1 = w := by
    by_contra hne
    have hx₂S' : x₂.1 ∈ S' := ⟨x₂.2, hne⟩
    have e : (H.induce S').Adj ⟨x₁.1, hx₁S'⟩ ⟨x₂.1, hx₂S'⟩ := hadj
    exact hnx₂ ⟨hx₂S', hr₁.trans e.reachable⟩
  exact ⟨x₁.1, hx₁S', hx₂w ▸ hadj, hr₁⟩

/-! ### Elimination of isolated-vertex (`|T| = 1`) tree components -/

private lemma compl_tree_transfer_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {V₁ : Finset V}
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T.toSimpleGraph.IsTree) {z : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)}
    (hz : T = (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).connectedComponentMk z) :
    let V₂ := Finset.univ \ V₁
    ((bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ).connectedComponentMk
      (bipVertex V₂ z.1)).toSimpleGraph.IsTree := by
  let B₁ := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let V₂ := Finset.univ \ V₁
  let B₂ := bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ
  let φ := bipartiteCutGraphComplEquiv G V₁
  let T₂ := B₂.connectedComponentMk (φ z)
  have hT_eq : T = B₁.connectedComponentMk z := hz
  let eSub : T.supp ≃ T₂.supp :=
    { toFun := fun y => ⟨φ y.1, by
        have hy : B₁.Reachable z y.1 :=
          (ConnectedComponent.exact (hT_eq ▸ (T.mem_supp_iff y.1).mp y.2)).symm
        exact (T₂.mem_supp_iff (φ y.1)).mpr (ConnectedComponent.sound (hy.map φ.toHom).symm)⟩
      invFun := fun y => ⟨φ.symm y.1, by
        have hy : B₂.Reachable (φ z) y.1 :=
          ConnectedComponent.exact ((T₂.mem_supp_iff y.1).mp y.2).symm
        have hy' : B₁.Reachable z (φ.symm y.1) := by simpa using (hy.map φ.symm.toHom)
        exact (T.mem_supp_iff (φ.symm y.1)).mpr (hT_eq ▸ ConnectedComponent.sound hy'.symm)⟩
      left_inv := fun y => Subtype.ext (φ.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
  let iso : T.toSimpleGraph ≃g T₂.toSimpleGraph :=
    { toEquiv := eSub
      map_rel_iff' := by intro a b; exact φ.map_rel_iff }
  have hT₂_tree : T₂.toSimpleGraph.IsTree := iso.isTree_iff.mp hT
  have hcomp_eq : B₂.connectedComponentMk (bipVertex V₂ z.1) = T₂ :=
    congrArg _ (Subtype.ext (by
      dsimp only [φ]
      rw [bipVertex_coe, bipartiteCutGraphComplEquiv_coe]))
  rw [← hcomp_eq] at hT₂_tree
  exact hT₂_tree

private lemma false_of_isolated_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁)
    {v₀ : V} (hv₀ : v₀ ∉ V₁)
    (hv₀_tree : ((bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).connectedComponentMk
      (bipVertex V₁ v₀)).toSimpleGraph.IsTree)
    (hv₀_iso : ∀ a ∈ V₁, ¬ G.Adj v₀ a) :
    False := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let V₂ := Finset.univ \ V₁
  have hv₀V₂ : v₀ ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀⟩
  let T₀ := B.connectedComponentMk (bipVertex V₁ v₀)
  have hT₀_mem : T₀ ∈ bipTreeComps G V₁ := mem_bipTreeComps.mpr hv₀_tree
  have hT₀_ncard : T₀.supp.ncard = 1 :=
    card_eq_one_of_mem_bipTreeComps_of_isMinExtremalBipSet h4 hinter hmin hT₀_mem
  have hT₀_supp : ∀ z ∈ T₀.supp, z = bipVertex V₁ v₀ := by
    intro z hz
    let _ := Fintype.ofFinite T₀.supp
    have hcard : Fintype.card ↥T₀.supp = 1 := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp hcard
    exact congrArg Subtype.val ((hw ⟨z, hz⟩).trans (hw ⟨bipVertex V₁ v₀, rfl⟩).symm)
  obtain ⟨u_min, c₀, hc₀⟩ := exists_isMinCycle hmin.inFamily.exists_cycle
  have hc₀_len4 : 4 ≤ c₀.length := by
    obtain ⟨⟨a₁, a₂, ha₁₂, _, _, ma₁, ma₂⟩, ⟨b₁, b₂, hb₁₂, hb₁, hb₂, mb₁, mb₂⟩⟩ :=
      exists_two_left_two_right_of_cycle hc₀.1
    have hsub : ({bipVertex V₁ a₁, bipVertex V₁ a₂, bipVertex V₁ b₁, bipVertex V₁ b₂} :
        Finset ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)) ⊆ c₀.support.tail.toFinset := by
      intro z hz
      have hz_supp : z ∈ c₀.support := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hz_tail : z ∈ c₀.support.tail := by
        cases hc₀_eq : c₀ with
        | nil => exact (walk_not_nil_of_isCycle (hc₀_eq ▸ hc₀.1) .nil).elim
        | cons _ q =>
          rw [hc₀_eq] at hz_supp
          rw [Walk.support_cons, List.mem_cons] at hz_supp
          rcases hz_supp with rfl | hz_q
          · simp [q.end_mem_support]
          · simp [hz_q]
      exact List.mem_toFinset.mpr hz_tail
    have hne_ab : ∀ x y : V, x ∈ V₁ → y ∉ V₁ → bipVertex V₁ x ≠ bipVertex V₁ y :=
      fun x y hx hy h => hy ((bipVertex_injective V₁ h) ▸ hx)
    have hna : bipVertex V₁ a₁ ≠ bipVertex V₁ a₂ := fun h => ha₁₂ (bipVertex_injective V₁ h)
    have hnb : bipVertex V₁ b₁ ≠ bipVertex V₁ b₂ := fun h => hb₁₂ (bipVertex_injective V₁ h)
    have ha₁_not : bipVertex V₁ a₁ ∉ ({bipVertex V₁ a₂, bipVertex V₁ b₁, bipVertex V₁ b₂} :
        Finset _) := by
      simp [hna, hne_ab a₁ b₁ ‹_› hb₁, hne_ab a₁ b₂ ‹_› hb₂]
    have ha₂_not : bipVertex V₁ a₂ ∉ ({bipVertex V₁ b₁, bipVertex V₁ b₂} : Finset _) := by
      simp [hne_ab a₂ b₁ ‹_› hb₁, hne_ab a₂ b₂ ‹_› hb₂]
    have hb₁_not : bipVertex V₁ b₁ ∉ ({bipVertex V₁ b₂} : Finset _) := by
      simp [hnb]
    have hc4 : ({bipVertex V₁ a₁, bipVertex V₁ a₂, bipVertex V₁ b₁, bipVertex V₁ b₂} :
        Finset _).card = 4 := by
      simp [ha₁_not, ha₂_not, hb₁_not]
    have hle := hc4 ▸ Finset.card_le_card hsub
    have hle2 : c₀.support.tail.toFinset.card ≤ c₀.support.tail.length :=
      List.toFinset_card_le _
    have htail_len : c₀.support.tail.length = c₀.length := by
      have := c₀.length_support
      rw [List.length_tail]
      omega
    omega
  let H := B.connectedComponentMk u_min
  have hH_nt : ¬ H.toSimpleGraph.IsTree := not_isTree_connectedComponent_of_isCycle hc₀.1
  have hc₀_H : ∀ z ∈ c₀.support, z ∈ H.supp := walk_support_mem_supp rfl c₀
  have hv₀_not_H : bipVertex V₁ v₀ ∉ H.supp := fun h =>
    hH_nt (((T₀.mem_supp_iff (bipVertex V₁ v₀)).mp rfl).symm.trans
      ((H.mem_supp_iff (bipVertex V₁ v₀)).mp h) ▸ hv₀_tree)
  let S_c : Finset V := c₀.support.toFinset.image Subtype.val
  have hmem_S_c : ∀ v : V, v ∈ S_c ↔ bipVertex V₁ v ∈ c₀.support := by
    intro v
    simp only [S_c, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨z, hz, hzv⟩
      exact (Subtype.ext hzv : z = bipVertex V₁ v) ▸ hz
    · intro hz
      exact ⟨bipVertex V₁ v, hz, rfl⟩
  let H_V : Finset V := Finset.univ.filter fun v => bipVertex V₁ v ∈ H.supp
  let W_cand : Finset V := (G.neighborFinset v₀ ∩ H_V) \ S_c
  have hW_ne : W_cand.Nonempty := by
    obtain ⟨⟨a₀, _, _, ha₀V₁, _, ma₀, _⟩, _⟩ := exists_two_left_two_right_of_cycle hc₀.1
    have hv₀_ne_a₀ : v₀ ≠ a₀ := fun h => hv₀ (h ▸ ha₀V₁)
    have hv₀_nadj_a₀ : ¬ G.Adj v₀ a₀ := hv₀_iso a₀ ha₀V₁
    have h3 := hinter hv₀_ne_a₀ hv₀_nadj_a₀
    have hinter_sub : G.neighborFinset v₀ ∩ G.neighborFinset a₀ ⊆
        (G.neighborFinset v₀ ∩ G.neighborFinset a₀ ∩ S_c) ∪ W_cand := by
      intro w hw
      by_cases hwS : w ∈ S_c
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwS⟩)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hwS⟩)
        · exact (Finset.mem_inter.mp hw).1
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hwV₁ : w ∉ V₁ := fun hwV₁ =>
            hv₀_iso w hwV₁ ((G.mem_neighborFinset v₀ w).mp (Finset.mem_inter.mp hw).1)
          have hBa₀w : B.Adj (bipVertex V₁ a₀) (bipVertex V₁ w) :=
            ⟨((G.mem_neighborFinset a₀ w).mp (Finset.mem_inter.mp hw).2), .inl ⟨ha₀V₁, hwV₁⟩⟩
          exact H.mem_supp_of_adj_mem_supp (hc₀_H _ ma₀) hBa₀w
    have hSc_le : (G.neighborFinset v₀ ∩ G.neighborFinset a₀ ∩ S_c).card ≤ 2 := by
      have hcard_B := card_neighborFinset_inter_support_le_two_of_isMinCycle hc₀ ma₀
      refine le_trans (Finset.card_le_card_of_injOn (bipVertex V₁) ?_
        (fun _ _ _ _ h => bipVertex_injective V₁ h)) hcard_B
      intro w hw
      obtain ⟨hwva, hwS⟩ := Finset.mem_inter.mp hw
      obtain ⟨hwv₀, hwa₀⟩ := Finset.mem_inter.mp hwva
      have hwV₁ : w ∉ V₁ := fun h => hv₀_iso w h ((G.mem_neighborFinset v₀ w).mp hwv₀)
      have hB : B.Adj (bipVertex V₁ a₀) (bipVertex V₁ w) :=
        ⟨(G.mem_neighborFinset a₀ w).mp hwa₀, .inl ⟨ha₀V₁, hwV₁⟩⟩
      exact Finset.mem_inter.mpr
        ⟨(B.mem_neighborFinset _ _).mpr hB, List.mem_toFinset.mpr ((hmem_S_c w).mp hwS)⟩
    have hle := (Finset.card_le_card hinter_sub).trans (Finset.card_union_le _ _)
    exact Finset.card_pos.mp (by omega : 0 < W_cand.card)
  let Kset : V → Finset ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) := fun w =>
    if h₀ : u_min ∈ H.supp \ {bipVertex V₁ w} then
      Finset.univ.filter fun v =>
        ∃ hv : v ∈ H.supp \ {bipVertex V₁ w},
          (B.induce (H.supp \ {bipVertex V₁ w})).Reachable ⟨u_min, h₀⟩ ⟨v, hv⟩
    else ∅
  have mem_Kset_iff : ∀ {w : V} (hw : u_min ∈ H.supp \ {bipVertex V₁ w}) {v},
      v ∈ Kset w ↔ ∃ hv : v ∈ H.supp \ {bipVertex V₁ w},
        (B.induce (H.supp \ {bipVertex V₁ w})).Reachable ⟨u_min, hw⟩ ⟨v, hv⟩ := by
    intro w hw v
    dsimp only [Kset]
    split_ifs
    simp
  obtain ⟨w_star, hw_star_mem, hw_star_max⟩ :=
    Finset.exists_max_image W_cand (fun w => (Kset w).card) hW_ne
  obtain ⟨hw_cand, hw_star_not_Sc⟩ := Finset.mem_sdiff.mp hw_star_mem
  obtain ⟨hw_star_v₀, hw_star_H'⟩ := Finset.mem_inter.mp hw_cand
  have hw_star_H : bipVertex V₁ w_star ∈ H.supp := (Finset.mem_filter.mp hw_star_H').2
  have hw_star_adj_v₀ : G.Adj v₀ w_star := (G.mem_neighborFinset v₀ w_star).mp hw_star_v₀
  have hw_star_not_V₁ : w_star ∉ V₁ := fun h => hv₀_iso w_star h hw_star_adj_v₀
  have hw_star_ne_v₀ : w_star ≠ v₀ := (G.ne_of_adj hw_star_adj_v₀).symm
  have hw_star_not_c₀ : bipVertex V₁ w_star ∉ c₀.support :=
    fun h => hw_star_not_Sc ((hmem_S_c w_star).mpr h)
  have hu_min_ne_w : u_min ≠ bipVertex V₁ w_star :=
    fun h => hw_star_not_c₀ (h ▸ c₀.start_mem_support)
  have hu_min_H_minus : u_min ∈ H.supp \ {bipVertex V₁ w_star} :=
    ⟨rfl, hu_min_ne_w⟩
  have hc₀_sub_K : ∀ z ∈ c₀.support, z ∈ Kset w_star := by
    intro z hz
    rw [mem_Kset_iff hu_min_H_minus]
    have hsub : ∀ q ∈ c₀.support, q ∈ H.supp \ {bipVertex V₁ w_star} := fun q hq =>
      ⟨hc₀_H q hq, fun h => hw_star_not_c₀ (h ▸ hq)⟩
    let c_ind := c₀.induce (H.supp \ {bipVertex V₁ w_star}) hsub
    have hz_map : z ∈ (c_ind.map (Embedding.induce (G := B) _).toHom).support := by
      rw [Walk.map_induce]
      exact hz
    rw [Walk.support_map, List.mem_map] at hz_map
    obtain ⟨q, hqc, hqz⟩ := hz_map
    have hq_eq : q = ⟨z, hsub z hz⟩ := Subtype.ext hqz
    exact ⟨hsub z hz, (c_ind.takeUntil ⟨z, hsub z hz⟩ (hq_eq ▸ hqc)).reachable⟩
  have hH_conn : (B.induce H.supp).Connected := H.connected_toSimpleGraph
  have hH_minus_conn : (B.induce (H.supp \ {bipVertex V₁ w_star})).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨u_min, hu_min_H_minus⟩, fun ⟨z, hz⟩ => ?_⟩
    by_contra hnr
    obtain ⟨aB, haB_H, haBw, hnr_aB⟩ := exists_adj_avoiding_of_not_reachable_induce
      hH_conn hw_star_H (rfl : u_min ∈ H.supp) hz.1 hu_min_ne_w hz.2 hnr
    have haB_V₁ : aB.1 ∈ V₁ := by
      rcases haBw.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact (hw_star_not_V₁ h2).elim
    have hv₀_ne_a : v₀ ≠ aB.1 := fun h => hv₀ (h ▸ haB_V₁)
    have hv₀_nadj_a : ¬ G.Adj v₀ aB.1 := hv₀_iso aB.1 haB_V₁
    have h3 := hinter hv₀_ne_a hv₀_nadj_a
    have h2 : 1 ≤ ((G.neighborFinset v₀ ∩ G.neighborFinset aB.1).erase w_star).card := by
      by_cases hw_in : w_star ∈ G.neighborFinset v₀ ∩ G.neighborFinset aB.1
      · have hc_er := Finset.card_erase_add_one hw_in
        omega
      · rw [Finset.erase_eq_of_notMem hw_in]
        omega
    obtain ⟨w', hw'_mem⟩ := Finset.card_pos.mp h2
    have hw'_ne_w : w' ≠ w_star := (Finset.mem_erase.mp hw'_mem).1
    obtain ⟨hw'v₀, hw'a⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hw'_mem).2
    have hGv₀w' : G.Adj v₀ w' := (G.mem_neighborFinset v₀ w').mp hw'v₀
    have hGaw' : G.Adj aB.1 w' := (G.mem_neighborFinset aB.1 w').mp hw'a
    have hw'_not_V₁ : w' ∉ V₁ := fun h => hv₀_iso w' h hGv₀w'
    let w'B := bipVertex V₁ w'
    have hw'B_ne_w : w'B ≠ bipVertex V₁ w_star := fun h => hw'_ne_w (bipVertex_injective V₁ h)
    have hBaBw' : B.Adj aB w'B := ⟨hGaw', .inl ⟨haB_V₁, hw'_not_V₁⟩⟩
    have hw'B_H : w'B ∈ H.supp := H.mem_supp_of_adj_mem_supp haB_H.1 hBaBw'
    have hnr_w'B :
        ¬ (B.induce (H.supp \ {bipVertex V₁ w_star})).Reachable ⟨u_min, hu_min_H_minus⟩
          ⟨w'B, hw'B_H, hw'B_ne_w⟩ := by
      intro hr
      have e : (B.induce (H.supp \ {bipVertex V₁ w_star})).Adj
          ⟨w'B, hw'B_H, hw'B_ne_w⟩ ⟨aB, haB_H⟩ := hBaBw'.symm
      exact hnr_aB (hr.trans e.reachable)
    have hw'B_not_K : w'B ∉ Kset w_star := by
      rw [mem_Kset_iff hu_min_H_minus]
      rintro ⟨_, hr⟩
      exact hnr_w'B hr
    have hw'_not_Sc : w' ∉ S_c := fun h =>
      hw'B_not_K (hc₀_sub_K w'B ((hmem_S_c w').mp h))
    have hw'_W : w' ∈ W_cand := Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨hw'v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'B_H⟩⟩, hw'_not_Sc⟩
    have hu_min_H_minus' : u_min ∈ H.supp \ {bipVertex V₁ w'} :=
      ⟨rfl, fun h => hw'B_not_K (show bipVertex V₁ w' ∈ Kset w_star from
        (Set.mem_singleton_iff.mp h) ▸ hc₀_sub_K u_min c₀.start_mem_support)⟩
    have hK_sub : Kset w_star ⊆ Kset w' := by
      intro v hv
      rw [mem_Kset_iff hu_min_H_minus] at hv
      obtain ⟨hvH, hr_v⟩ := hv
      rw [mem_Kset_iff hu_min_H_minus']
      have hv_ne_w' : v ≠ bipVertex V₁ w' := fun h => by
        cases h
        exact hnr_w'B hr_v
      refine ⟨⟨hvH.1, hv_ne_w'⟩, ?_⟩
      obtain ⟨p⟩ := hr_v
      have hp_avoid : ∀ q ∈ p.support, q.1 ∈ H.supp \ {bipVertex V₁ w'} := by
        intro q hq
        refine ⟨q.2.1, fun hq_eq => ?_⟩
        have hq_eq' : q = ⟨w'B, hw'B_H, hw'B_ne_w⟩ := Subtype.ext hq_eq
        exact hnr_w'B (hq_eq' ▸ (p.takeUntil q hq).reachable)
      let ι : (B.induce (H.supp \ {bipVertex V₁ w_star})).induce
            {q | q.1 ∈ H.supp \ {bipVertex V₁ w'}} →g B.induce (H.supp \ {bipVertex V₁ w'}) :=
        { toFun := fun q => ⟨q.1.1, q.2⟩
          map_rel' := fun h => h }
      exact ((p.induce _ hp_avoid).map ι).reachable
    obtain ⟨bB, hbB_H, hbBw, hr_bB⟩ :=
      exists_adj_in_comp_of_induce_connected hH_conn hw_star_H rfl hu_min_ne_w
    have hbB_K : bB ∈ Kset w_star := (mem_Kset_iff hu_min_H_minus).mpr ⟨hbB_H, hr_bB⟩
    have hw_star_K' : bipVertex V₁ w_star ∈ Kset w' := by
      rw [mem_Kset_iff hu_min_H_minus']
      refine ⟨⟨hw_star_H, hw'B_ne_w.symm⟩, ?_⟩
      have hbB_K' := (mem_Kset_iff hu_min_H_minus').mp (hK_sub hbB_K)
      obtain ⟨hbB_H', hr_bB'⟩ := hbB_K'
      have e : (B.induce (H.supp \ {bipVertex V₁ w'})).Adj
          ⟨bB, hbB_H'⟩ ⟨bipVertex V₁ w_star, hw_star_H, hw'B_ne_w.symm⟩ := hbBw
      exact hr_bB'.trans e.reachable
    have hw_star_not_K : bipVertex V₁ w_star ∉ Kset w_star := by
      rw [mem_Kset_iff hu_min_H_minus]
      rintro ⟨h, _⟩
      exact h.2 rfl
    have hlt_K : (Kset w_star).card < (Kset w').card :=
      Finset.card_lt_card ⟨hK_sub, fun h => hw_star_not_K (h hw_star_K')⟩
    have hmax := hw_star_max w' hw'_W
    omega
  have hconn_V₂_er : (G.induce ((V₂.erase w_star : Finset V) : Set V)).Connected := by
    by_contra hnot_cut
    have hnot_pre : ¬ (G.induce ((V₂.erase w_star : Finset V) : Set V)).Preconnected := by
      intro hpre
      exact hnot_cut (@Connected.mk _ _ hpre
        ⟨⟨v₀, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw_star_ne_v₀.symm, hv₀V₂⟩)⟩⟩)
    obtain ⟨H₂, hH₂_nt, hH₂_all⟩ :=
      mem_same_nonTreeComponent_of_cut_left hinter hnot_pre
    have hv₀_er : v₀ ∈ V₂.erase w_star := Finset.mem_erase.mpr ⟨hw_star_ne_v₀.symm, hv₀V₂⟩
    have heqH₂ := hH₂_all v₀ hv₀_er
    have hT₀₂ : ((bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ).connectedComponentMk
        (bipVertex V₂ v₀)).toSimpleGraph.IsTree :=
      compl_tree_transfer_right hv₀_tree (rfl : T₀ = _)
    rw [heqH₂] at hT₀₂
    exact hH₂_nt hT₀₂
  by_cases hex_p : ∃ p ∈ V₂.erase w_star, p ≠ v₀ ∧ G.Adj w_star p
  · obtain ⟨p, hp_er, hp_ne_v₀, hGwp⟩ := hex_p
    have hp_ne_w : p ≠ w_star := (Finset.mem_erase.mp hp_er).1
    have hpV₂ : p ∈ V₂ := (Finset.mem_erase.mp hp_er).2
    have hp_not_V₁ : p ∉ V₁ := (Finset.mem_sdiff.mp hpV₂).2
    let V₁' := insert w_star V₁
    have hV₁'_2 : 2 ≤ V₁'.card :=
      hmin.inFamily.two_le_card.trans (Finset.card_le_card (Finset.subset_insert w_star V₁))
    have hV₁'_le : V₁'.card ≤ Fintype.card V - 2 := by
      obtain ⟨_, ⟨b₁, b₂, hb₁₂, hb₁, hb₂, mb₁, mb₂⟩⟩ := exists_two_left_two_right_of_cycle hc₀.1
      have hb₁_ne_w : b₁ ≠ w_star := fun h => hw_star_not_c₀ ((congrArg (bipVertex V₁) h) ▸ mb₁)
      have hb₂_ne_w : b₂ ≠ w_star := fun h => hw_star_not_c₀ ((congrArg (bipVertex V₁) h) ▸ mb₂)
      have hsub_c : ({b₁, b₂} : Finset V) ⊆ Finset.univ \ V₁' := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzV₁' => ?_⟩
        rcases Finset.mem_insert.mp hzV₁' with rfl | hzV₁
        · rcases Finset.mem_insert.mp hz with h | h
          · exact hb₁_ne_w h.symm
          · exact hb₂_ne_w (Finset.mem_singleton.mp h).symm
        · rcases Finset.mem_insert.mp hz with rfl | h
          · exact hb₁ hzV₁
          · exact hb₂ ((Finset.mem_singleton.mp h) ▸ hzV₁)
      have hc2 : ({b₁, b₂} : Finset V).card = 2 := Finset.card_pair hb₁₂
      have h2le : 2 ≤ (Finset.univ \ V₁').card := hc2 ▸ Finset.card_le_card hsub_c
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h2le
      omega
    have hconn₁' : (G.induce (V₁' : Set V)).Connected := by
      obtain ⟨b_in, _, hb_adj, _⟩ :=
        exists_adj_in_comp_of_induce_connected hH_conn hw_star_H rfl hu_min_ne_w
      have hb_V₁ : b_in.1 ∈ V₁ := by
        rcases hb_adj.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact (hw_star_not_V₁ h2).elim
      have hb_V₁' : b_in.1 ∈ (V₁' : Set V) := Finset.mem_insert_of_mem hb_V₁
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨b_in.1, hb_V₁'⟩, fun ⟨z, hz⟩ => ?_⟩
      rcases Finset.mem_insert.mp hz with hzw | hzV₁
      · exact Adj.reachable (G := G.induce (V₁' : Set V))
          (show G.Adj b_in.1 z from hzw ▸ (hb_adj.1 : G.Adj b_in.1 w_star))
      · have hr := hmin.inFamily.connected_left ⟨b_in.1, hb_V₁⟩ ⟨z, hzV₁⟩
        let emb : G.induce (V₁ : Set V) →g G.induce (V₁' : Set V) :=
          { toFun := fun q => ⟨q.1, Finset.mem_insert_of_mem q.2⟩
            map_rel' := fun h => h }
        exact hr.map emb
    have hconn₂' : (G.induce (V₁' : Set V)ᶜ).Connected := by
      have hs : (V₁' : Set V)ᶜ = ((V₂.erase w_star : Finset V) : Set V) := by
        ext z
        simp [V₁', V₂, Set.mem_compl_iff]
        tauto
      rw [hs]
      exact hconn_V₂_er
    let B' := bipartiteCutGraph G (V₁' : Set V) (V₁' : Set V)ᶜ
    let toB' : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) → ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) :=
      fun z => bipVertex V₁' z.1
    have hmap_adj : ∀ {u v : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)},
        u.1 ≠ w_star → v.1 ≠ w_star → B.Adj u v → B'.Adj (toB' u) (toB' v) := by
      intro u v hu hv hadj
      refine ⟨hadj.1, ?_⟩
      rcases hadj.2 with ⟨hu₁, hv₂⟩ | ⟨hu₂, hv₁⟩
      · refine .inl ⟨Finset.mem_insert_of_mem hu₁, fun h => ?_⟩
        rcases Finset.mem_insert.mp h with h | h
        · exact hv h
        · exact hv₂ h
      · refine .inr ⟨fun h => ?_, Finset.mem_insert_of_mem hv₁⟩
        rcases Finset.mem_insert.mp h with h | h
        · exact hu h
        · exact hu₂ h
    let c₀_sub := c₀.induce {q | q.1 ≠ w_star} (fun q hq h =>
      hw_star_not_c₀ ((Subtype.ext h : q = bipVertex V₁ w_star) ▸ hq))
    let ι₀ : B.induce {q | q.1 ≠ w_star} →g B' :=
      { toFun := fun q => toB' q.1
        map_rel' := fun {a b} hadj => hmap_adj a.2 b.2 hadj }
    have hc₀_sub_cyc : c₀_sub.IsCycle := by
      let emb := Embedding.induce (G := B) {q : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) | q.1 ≠ w_star}
      have hemb : Function.Injective emb.toHom := Subtype.val_injective
      rw [← Walk.isCycle_map_iff_of_injective hemb, Walk.map_induce]
      exact hc₀.1
    have hinj_ι₀ : Function.Injective ι₀ := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun q : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) => q.1) h))
    let u_min' := ι₀ ⟨u_min, fun h => hu_min_ne_w (Subtype.ext h)⟩
    have hc₀'_cyc : (c₀_sub.map ι₀).IsCycle := hc₀_sub_cyc.map hinj_ι₀
    have hIn' : InExtremalBipFamily G V₁' :=
      inExtremalBipFamily_def.mpr ⟨hV₁'_2, hV₁'_le, hconn₁', hconn₂', ⟨u_min', c₀_sub.map ι₀,
        hc₀'_cyc⟩⟩
    let g : B.ConnectedComponent → B'.ConnectedComponent := fun K =>
      B'.connectedComponentMk (toB' K.out)
    have hH_connB' : ∀ {z : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)}, z ∈ H.supp → z.1 ≠ w_star →
        B'.Reachable u_min' (toB' z) := by
      intro z hz hzw
      have hz_m : z ∈ H.supp \ {bipVertex V₁ w_star} := ⟨hz, fun h => hzw (congrArg Subtype.val h)⟩
      obtain ⟨q⟩ := hH_minus_conn ⟨u_min, hu_min_H_minus⟩ ⟨z, hz_m⟩
      let κ : B.induce (H.supp \ {bipVertex V₁ w_star}) →g B' :=
        { toFun := fun t => toB' t.1
          map_rel' := fun {a b} hadj =>
            hmap_adj (fun h => a.2.2 (Subtype.ext h)) (fun h => b.2.2 (Subtype.ext h)) hadj }
      exact (q.map κ).reachable
    have hsurj : bipTreeComps G V₁' ⊆ ((bipTreeComps G V₁).erase T₀).image g := by
      have hmap_back : ∀ {C' : B'.ConnectedComponent}, C' ∈ bipTreeComps G V₁' →
          ∀ {z : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ)}, z ∈ C'.supp → z.1 ≠ w_star →
          let K := B.connectedComponentMk (bipVertex V₁ z.1)
          K ∈ bipTreeComps G V₁ ∧ g K = C' := by
        intro C' hC' z hz hzw
        rw [mem_bipTreeComps] at hC'
        let K := B.connectedComponentMk (bipVertex V₁ z.1)
        have hK_ne_H : K ≠ H := by
          intro hKH
          have hzH : bipVertex V₁ z.1 ∈ H.supp :=
            (H.mem_supp_iff (bipVertex V₁ z.1)).mpr hKH
          have hr_z := hH_connB' hzH hzw
          have hC'eq : C' = B'.connectedComponentMk u_min' := by
            have h1 : B'.connectedComponentMk (toB' (bipVertex V₁ z.1)) = C' :=
              (C'.mem_supp_iff z).mp hz
            rw [← h1]
            exact ConnectedComponent.sound hr_z.symm
          exact (not_isTree_connectedComponent_of_isCycle hc₀'_cyc) (hC'eq ▸ hC')
        have hw_not_K : bipVertex V₁ w_star ∉ K.supp := fun h =>
          hK_ne_H (((K.mem_supp_iff (bipVertex V₁ w_star)).mp h).symm.trans
            ((H.mem_supp_iff (bipVertex V₁ w_star)).mp hw_star_H))
        let ιK : K.toSimpleGraph →g C'.toSimpleGraph :=
          { toFun := fun t => ⟨toB' t.1, by
              obtain ⟨p⟩ := K.connected_toSimpleGraph ⟨bipVertex V₁ z.1, rfl⟩ t
              have hp_avoid : ∀ q ∈ p.support, q.1.1 ≠ w_star := fun q _ h =>
                hw_not_K ((Subtype.ext h : q.1 = bipVertex V₁ w_star) ▸ q.2)
              let p_B := p.map K.toSimpleGraph_hom
              have hp_B_avoid : ∀ q ∈ p_B.support, q.1 ≠ w_star := by
                intro q hq hqw
                rw [Walk.support_map, List.mem_map] at hq
                obtain ⟨q₀, hq₀, rfl⟩ := hq
                exact hp_avoid q₀ hq₀ hqw
              let p' := (p_B.induce {q | q.1 ≠ w_star} hp_B_avoid).map ι₀
              have hreach : B'.Reachable z (toB' t.1) := by
                have hstart : ι₀ ⟨K.toSimpleGraph_hom ⟨bipVertex V₁ z.1, rfl⟩,
                    hp_B_avoid _ (Walk.start_mem_support _)⟩ = z := Subtype.ext rfl
                have hend : ι₀ ⟨K.toSimpleGraph_hom t,
                    hp_B_avoid _ (Walk.end_mem_support _)⟩ = toB' t.1 := Subtype.ext rfl
                exact hstart ▸ hend ▸ p'.reachable
              exact (C'.mem_supp_iff (toB' t.1)).mpr
                ((ConnectedComponent.sound hreach.symm).trans ((C'.mem_supp_iff z).mp hz))⟩
            map_rel' := fun {a b} hadj =>
              hmap_adj (fun h => hw_not_K ((Subtype.ext h : a.1 = bipVertex V₁ w_star) ▸ a.2))
                (fun h => hw_not_K ((Subtype.ext h : b.1 = bipVertex V₁ w_star) ▸ b.2)) hadj }
        have hinj_ιK : Function.Injective ιK := fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun q : ↥C'.supp => q.1.1) h))
        have hK_tree : K.toSimpleGraph.IsTree := by
          rw [← not_not (a := K.toSimpleGraph.IsTree)]
          intro hnt
          rw [not_isTree_toSimpleGraph_iff_exists_isCycle] at hnt
          obtain ⟨a, ca, hca⟩ := hnt
          have hntC' := (not_isTree_toSimpleGraph_iff_exists_isCycle C').mpr
            ⟨ιK a, ca.map ιK, hca.map hinj_ιK⟩
          exact hntC' hC'
        have hgK : g K = C' := by
          have hr_K : K.toSimpleGraph.Reachable ⟨bipVertex V₁ z.1, rfl⟩ ⟨K.out, K.out_eq⟩ :=
            K.connected_toSimpleGraph _ _
          have hr_C' : C'.toSimpleGraph.Reachable (ιK ⟨bipVertex V₁ z.1, rfl⟩)
              (ιK ⟨K.out, K.out_eq⟩) := hr_K.map ιK
          have hreach_B' := hr_C'.map C'.toSimpleGraph_hom
          exact (ConnectedComponent.sound hreach_B'.symm).trans ((C'.mem_supp_iff z).mp hz)
        exact ⟨mem_bipTreeComps.mpr hK_tree, hgK⟩
      have hT₀_out : T₀.out = bipVertex V₁ v₀ := hT₀_supp T₀.out T₀.out_eq
      have hgT₀ : g T₀ = B'.connectedComponentMk (bipVertex V₁' w_star) := by
        dsimp only [g]
        rw [hT₀_out]
        have ew : B'.Adj (bipVertex V₁' v₀) (bipVertex V₁' w_star) :=
          ⟨hw_star_adj_v₀, .inr ⟨fun h => by
            rcases Finset.mem_insert.mp h with h | h
            · exact hw_star_ne_v₀ h.symm
            · exact hv₀ h, Finset.mem_insert_self _ _⟩⟩
        exact ConnectedComponent.sound ew.reachable
      intro C' hC'
      rw [Finset.mem_image]
      by_cases hC'_eq : C' = g T₀
      · have ep : B'.Adj (bipVertex V₁' w_star) (bipVertex V₁' p) :=
          ⟨hGwp, .inl ⟨Finset.mem_insert_self _ _, fun h => by
            rcases Finset.mem_insert.mp h with h | h
            · exact hp_ne_w h
            · exact hp_not_V₁ h⟩⟩
        have hpC' : bipVertex V₁' p ∈ C'.supp := by
          rw [hC'_eq, hgT₀]
          exact ConnectedComponent.sound ep.reachable.symm
        obtain ⟨hKp_mem, hgKp⟩ := hmap_back hC' hpC' hp_ne_w
        have hKp_ne : B.connectedComponentMk (bipVertex V₁ p) ≠ T₀ := fun h =>
          hp_ne_v₀ (congrArg Subtype.val (hT₀_supp (bipVertex V₁ p)
            ((T₀.mem_supp_iff (bipVertex V₁ p)).mpr h)))
        exact ⟨B.connectedComponentMk (bipVertex V₁ p),
          Finset.mem_erase.mpr ⟨hKp_ne, hKp_mem⟩, hgKp⟩
      · obtain ⟨z, hz⟩ := C'.exists_rep
        have hzw : z.1 ≠ w_star := by
          intro h
          have heq : C' = B'.connectedComponentMk (bipVertex V₁' w_star) := by
            rw [← hz]
            exact congrArg B'.connectedComponentMk (Subtype.ext h)
          exact hC'_eq (heq.trans hgT₀.symm)
        obtain ⟨hKz_mem, hgKz⟩ := hmap_back hC' ((C'.mem_supp_iff z).mpr hz) hzw
        have hKz_ne : B.connectedComponentMk (bipVertex V₁ z.1) ≠ T₀ :=
          fun h => hC'_eq (hgKz.symm.trans (congrArg g h))
        exact ⟨B.connectedComponentMk (bipVertex V₁ z.1),
          Finset.mem_erase.mpr ⟨hKz_ne, hKz_mem⟩, hgKz⟩
    have hcard_lt : (bipTreeComps G V₁').card < (bipTreeComps G V₁).card := by
      calc (bipTreeComps G V₁').card
          ≤ (((bipTreeComps G V₁).erase T₀).image g).card := Finset.card_le_card hsurj
        _ ≤ ((bipTreeComps G V₁).erase T₀).card := Finset.card_image_le
        _ < (bipTreeComps G V₁).card := Finset.card_erase_lt_of_mem hT₀_mem
    have hw_lt := bipExtremalWeight_lt_of_card_lt hcard_lt
    have hle := hmin.le_weight hIn'
    omega
  · push Not at hex_p
    have hnoadj : ∀ p ∈ V₂.erase w_star, p ≠ v₀ → ¬ G.Adj w_star p := hex_p
    have hcommon_right : ∀ p ∈ (V₂.erase v₀).erase w_star,
        2 ≤ (G.neighborFinset p ∩ G.neighborFinset w_star ∩ V₁).card ∧ bipVertex V₁ p ∈ H.supp := by
      intro p hp
      have hpw := (Finset.mem_erase.mp hp).1
      have hp_er := (Finset.mem_erase.mp hp).2
      have hpv₀ := (Finset.mem_erase.mp hp_er).1
      have hpV₂ := (Finset.mem_erase.mp hp_er).2
      have hpV₁ : p ∉ V₁ := (Finset.mem_sdiff.mp hpV₂).2
      have hp_nadj : ¬ G.Adj w_star p := hnoadj p (Finset.mem_erase.mpr ⟨hpw, hpV₂⟩) hpv₀
      have h3 := hinter hpw (fun h => hp_nadj h.symm)
      have hsub : G.neighborFinset p ∩ G.neighborFinset w_star ⊆
          insert v₀ (G.neighborFinset p ∩ G.neighborFinset w_star ∩ V₁) := by
        intro q hq
        by_cases hqv₀ : q = v₀
        · exact hqv₀ ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hq, ?_⟩)
          by_contra hqV₁
          have hqw : G.Adj w_star q :=
            ((G.mem_neighborFinset w_star q).mp (Finset.mem_inter.mp hq).2)
          have hqw_ne : q ≠ w_star := (G.ne_of_adj hqw).symm
          exact hnoadj q (Finset.mem_erase.mpr
            ⟨hqw_ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqV₁⟩⟩) hqv₀ hqw
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have h2 : 2 ≤ (G.neighborFinset p ∩ G.neighborFinset w_star ∩ V₁).card := by omega
      obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h2)
      obtain ⟨haN, haV₁⟩ := Finset.mem_inter.mp ha_mem
      obtain ⟨hap, haw⟩ := Finset.mem_inter.mp haN
      have e1 : B.Adj (bipVertex V₁ w_star) (bipVertex V₁ a) :=
        ⟨((G.mem_neighborFinset w_star a).mp haw), .inr ⟨hw_star_not_V₁, haV₁⟩⟩
      have e2 : B.Adj (bipVertex V₁ a) (bipVertex V₁ p) :=
        ⟨((G.mem_neighborFinset p a).mp hap).symm, .inl ⟨haV₁, hpV₁⟩⟩
      exact ⟨h2, H.mem_supp_of_adj_mem_supp (H.mem_supp_of_adj_mem_supp hw_star_H e1) e2⟩
    have hcommon_left : ∀ a ∈ V₁,
        3 ≤ (G.neighborFinset v₀ ∩ G.neighborFinset a ∩ V₂.erase v₀).card ∧
          bipVertex V₁ a ∈ H.supp := by
      intro a haV₁
      have hv₀a : v₀ ≠ a := fun h => hv₀ (h ▸ haV₁)
      have hv₀a_nadj : ¬ G.Adj v₀ a := hv₀_iso a haV₁
      have h3 := hinter hv₀a hv₀a_nadj
      have hsub : G.neighborFinset v₀ ∩ G.neighborFinset a ⊆
          G.neighborFinset v₀ ∩ G.neighborFinset a ∩ V₂.erase v₀ := by
        intro q hq
        have hqv₀ := (G.mem_neighborFinset v₀ q).mp (Finset.mem_inter.mp hq).1
        have hqV₁ : q ∉ V₁ := fun h => hv₀_iso q h hqv₀
        exact Finset.mem_inter.mpr ⟨hq, Finset.mem_erase.mpr
          ⟨(G.ne_of_adj hqv₀).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqV₁⟩⟩⟩
      have h3' : 3 ≤ (G.neighborFinset v₀ ∩ G.neighborFinset a ∩ V₂.erase v₀).card :=
        h3.trans (Finset.card_le_card hsub)
      obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h3')
      obtain ⟨hqN, hq_er⟩ := Finset.mem_inter.mp hq_mem
      have hqa := ((G.mem_neighborFinset a q).mp (Finset.mem_inter.mp hqN).2).symm
      have hqV₁ : q ∉ V₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq_er).2).2
      have hqH : bipVertex V₁ q ∈ H.supp := by
        by_cases hqw : q = w_star
        · exact hqw ▸ hw_star_H
        · exact (hcommon_right q (Finset.mem_erase.mpr ⟨hqw, hq_er⟩)).2
      exact ⟨h3', H.mem_supp_of_adj_mem_supp hqH ⟨hqa, .inr ⟨hqV₁, haV₁⟩⟩⟩
    have hall_H : ∀ x : V, x ≠ v₀ → bipVertex V₁ x ∈ H.supp := by
      intro x hx
      by_cases hxV₁ : x ∈ V₁
      · exact (hcommon_left x hxV₁).2
      · by_cases hxw : x = w_star
        · exact hxw ▸ hw_star_H
        · exact (hcommon_right x (Finset.mem_erase.mpr
            ⟨hxw, Finset.mem_erase.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxV₁⟩⟩⟩)).2
    have h3_wV₁ : 3 ≤ (G.neighborFinset w_star ∩ V₁).card := by
      have hdeg : 4 ≤ G.degree w_star := le_degree_of_isVertexConnected h4 w_star
      have hsub : G.neighborFinset w_star ⊆ insert v₀ (G.neighborFinset w_star ∩ V₁) := by
        intro q hq
        by_cases hqv₀ : q = v₀
        · exact hqv₀ ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hq, ?_⟩)
          by_contra hqV₁
          have hGwq := (G.mem_neighborFinset w_star q).mp hq
          exact hnoadj q (Finset.mem_erase.mpr
            ⟨(G.ne_of_adj hGwq).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqV₁⟩⟩) hqv₀ hGwq
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [G.card_neighborFinset_eq_degree w_star] at hle
      omega
    let U_cand : Finset V := (G.neighborFinset w_star ∩ V₁) \ S_c
    have hU_ne : U_cand.Nonempty := by
      have hSc_le : (G.neighborFinset w_star ∩ V₁ ∩ S_c).card ≤ 2 := by
        have hcard_B := card_neighborFinset_inter_support_le_two_of_not_mem
          hc₀ hc₀_len4 hw_star_not_c₀
        refine le_trans (Finset.card_le_card_of_injOn (bipVertex V₁) ?_
          (fun _ _ _ _ h => bipVertex_injective V₁ h)) hcard_B
        intro a ha
        obtain ⟨haN, haS⟩ := Finset.mem_inter.mp ha
        obtain ⟨haw, haV₁⟩ := Finset.mem_inter.mp haN
        have hB : B.Adj (bipVertex V₁ w_star) (bipVertex V₁ a) :=
          ⟨(G.mem_neighborFinset w_star a).mp haw, .inr ⟨hw_star_not_V₁, haV₁⟩⟩
        exact Finset.mem_inter.mpr
          ⟨(B.mem_neighborFinset _ _).mpr hB, List.mem_toFinset.mpr ((hmem_S_c a).mp haS)⟩
      have hsub : G.neighborFinset w_star ∩ V₁ ⊆ (G.neighborFinset w_star ∩ V₁ ∩ S_c) ∪ U_cand := by
        intro a ha
        by_cases haS : a ∈ S_c
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, haS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, haS⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact Finset.card_pos.mp (by omega : 0 < U_cand.card)
    let H₁ : Set ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) := H.supp \ {bipVertex V₁ w_star}
    let Kset₂ : V → Finset ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) := fun u =>
      if h₀ : u_min ∈ H₁ \ {bipVertex V₁ u} then
        Finset.univ.filter fun v =>
          ∃ hv : v ∈ H₁ \ {bipVertex V₁ u},
            (B.induce (H₁ \ {bipVertex V₁ u})).Reachable ⟨u_min, h₀⟩ ⟨v, hv⟩
      else ∅
    have mem_Kset₂_iff : ∀ {u : V} (hu : u_min ∈ H₁ \ {bipVertex V₁ u}) {v},
        v ∈ Kset₂ u ↔ ∃ hv : v ∈ H₁ \ {bipVertex V₁ u},
          (B.induce (H₁ \ {bipVertex V₁ u})).Reachable ⟨u_min, hu⟩ ⟨v, hv⟩ := by
      intro u hu v
      dsimp only [Kset₂]
      split_ifs
      simp
    obtain ⟨u_star, hu_star_mem, hu_star_max⟩ :=
      Finset.exists_max_image U_cand (fun u => (Kset₂ u).card) hU_ne
    obtain ⟨hu_cand, hu_star_not_Sc⟩ := Finset.mem_sdiff.mp hu_star_mem
    obtain ⟨hu_star_w, hu_star_V₁⟩ := Finset.mem_inter.mp hu_cand
    have hGwu_star : G.Adj w_star u_star := (G.mem_neighborFinset w_star u_star).mp hu_star_w
    have hu_star_not_c₀ : bipVertex V₁ u_star ∉ c₀.support :=
      fun h => hu_star_not_Sc ((hmem_S_c u_star).mpr h)
    have hu_star_ne_w : u_star ≠ w_star := fun h => hw_star_not_V₁ (h ▸ hu_star_V₁)
    have hu_star_ne_v₀ : u_star ≠ v₀ := fun h => hv₀ (h ▸ hu_star_V₁)
    have hu_star_H₁ : bipVertex V₁ u_star ∈ H₁ :=
      ⟨hall_H u_star hu_star_ne_v₀,
        fun h => hu_star_ne_w (bipVertex_injective V₁ (Set.mem_singleton_iff.mp h))⟩
    have hu_min_ne_u : u_min ≠ bipVertex V₁ u_star :=
      fun h => hu_star_not_c₀ (h ▸ c₀.start_mem_support)
    have hu_min_H₁_minus : u_min ∈ H₁ \ {bipVertex V₁ u_star} :=
      ⟨hu_min_H_minus, hu_min_ne_u⟩
    have hc₀_sub_K₂ : ∀ z ∈ c₀.support, z ∈ Kset₂ u_star := by
      intro z hz
      rw [mem_Kset₂_iff hu_min_H₁_minus]
      have hsub : ∀ q ∈ c₀.support, q ∈ H₁ \ {bipVertex V₁ u_star} := fun q hq =>
        ⟨⟨hc₀_H q hq, fun h => hw_star_not_c₀ (h ▸ hq)⟩, fun h => hu_star_not_c₀ (h ▸ hq)⟩
      let c_ind := c₀.induce (H₁ \ {bipVertex V₁ u_star}) hsub
      have hz_map : z ∈ (c_ind.map (Embedding.induce (G := B) _).toHom).support := by
        rw [Walk.map_induce]
        exact hz
      rw [Walk.support_map, List.mem_map] at hz_map
      obtain ⟨q, hqc, hqz⟩ := hz_map
      have hq_eq : q = ⟨z, hsub z hz⟩ := Subtype.ext hqz
      exact ⟨hsub z hz, (c_ind.takeUntil ⟨z, hsub z hz⟩ (hq_eq ▸ hqc)).reachable⟩
    have hH₁_minus_conn : (B.induce (H₁ \ {bipVertex V₁ u_star})).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr
        ⟨⟨u_min, hu_min_H₁_minus⟩, fun ⟨z, hz⟩ => ?_⟩
      by_contra hnr
      obtain ⟨bB, hbB_H₁, hbBu, hnr_bB⟩ := exists_adj_avoiding_of_not_reachable_induce
        hH_minus_conn hu_star_H₁ hu_min_H_minus hz.1 hu_min_ne_u hz.2 hnr
      have hbB_V₂ : bB.1 ∈ V₂ := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
        rcases hbBu.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 hu_star_V₁
        · exact h1 h
      have hbB_ne_v₀ : bB.1 ≠ v₀ := fun h =>
        hv₀_not_H ((Subtype.ext h : bB = bipVertex V₁ v₀) ▸ hbB_H₁.1.1)
      have hbB_ne_w : bB.1 ≠ w_star := fun h => hbB_H₁.1.2 (Subtype.ext h)
      obtain ⟨h2_b, _⟩ := hcommon_right bB.1
        (Finset.mem_erase.mpr ⟨hbB_ne_w, Finset.mem_erase.mpr ⟨hbB_ne_v₀, hbB_V₂⟩⟩)
      have hpos_er :
          0 < ((G.neighborFinset bB.1 ∩ G.neighborFinset w_star ∩ V₁).erase u_star).card := by
        by_cases hu_in : u_star ∈ G.neighborFinset bB.1 ∩ G.neighborFinset w_star ∩ V₁
        · have hc_er := Finset.card_erase_add_one hu_in
          omega
        · rw [Finset.erase_eq_of_notMem hu_in]
          omega
      obtain ⟨u', hu'_mem⟩ := Finset.card_pos.mp hpos_er
      have hu'_ne_u : u' ≠ u_star := (Finset.mem_erase.mp hu'_mem).1
      obtain ⟨hu'N, hu'V₁⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hu'_mem).2
      obtain ⟨hu'b, hu'w⟩ := Finset.mem_inter.mp hu'N
      have hGbu' : G.Adj bB.1 u' := (G.mem_neighborFinset bB.1 u').mp hu'b
      have hGwu' : G.Adj w_star u' := ((G.mem_neighborFinset w_star u').mp hu'w)
      let u'B := bipVertex V₁ u'
      have hu'B_ne_u : u'B ≠ bipVertex V₁ u_star := fun h => hu'_ne_u (bipVertex_injective V₁ h)
      have hu'B_ne_w : u'B ≠ bipVertex V₁ w_star :=
        fun h => hw_star_not_V₁ (bipVertex_injective V₁ h ▸ hu'V₁)
      have hu'B_ne_v₀ : u' ≠ v₀ := fun h => hv₀ (h ▸ hu'V₁)
      have hu'B_H₁ : u'B ∈ H₁ := ⟨hall_H u' hu'B_ne_v₀, hu'B_ne_w⟩
      have hBbu' : B.Adj bB u'B :=
        ⟨hGbu', .inr ⟨(Finset.mem_sdiff.mp hbB_V₂).2, hu'V₁⟩⟩
      have hnr_u'B :
          ¬ (B.induce (H₁ \ {bipVertex V₁ u_star})).Reachable ⟨u_min, hu_min_H₁_minus⟩
            ⟨u'B, hu'B_H₁, hu'B_ne_u⟩ := by
        intro hr
        have e : (B.induce (H₁ \ {bipVertex V₁ u_star})).Adj ⟨u'B, hu'B_H₁, hu'B_ne_u⟩
            ⟨bB, hbB_H₁⟩ := hBbu'.symm
        exact hnr_bB (hr.trans e.reachable)
      have hu'B_not_K : u'B ∉ Kset₂ u_star := by
        rw [mem_Kset₂_iff hu_min_H₁_minus]
        rintro ⟨_, hr⟩
        exact hnr_u'B hr
      have hu'_not_Sc : u' ∉ S_c := fun h =>
        hu'B_not_K (hc₀_sub_K₂ u'B ((hmem_S_c u').mp h))
      have hu'_U : u' ∈ U_cand := Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w_star u').mpr hGwu', hu'V₁⟩, hu'_not_Sc⟩
      have hu_min_H₁_minus' : u_min ∈ H₁ \ {bipVertex V₁ u'} :=
        ⟨hu_min_H_minus, fun h => hu'B_not_K (show bipVertex V₁ u' ∈ Kset₂ u_star from
          (Set.mem_singleton_iff.mp h) ▸ hc₀_sub_K₂ u_min c₀.start_mem_support)⟩
      have hK_sub : Kset₂ u_star ⊆ Kset₂ u' := by
        intro v hv
        rw [mem_Kset₂_iff hu_min_H₁_minus] at hv
        obtain ⟨hvH, hr_v⟩ := hv
        rw [mem_Kset₂_iff hu_min_H₁_minus']
        have hv_ne_u' : v ≠ bipVertex V₁ u' := fun h => by
          cases h
          exact hnr_u'B hr_v
        refine ⟨⟨hvH.1, hv_ne_u'⟩, ?_⟩
        obtain ⟨p⟩ := hr_v
        have hp_avoid : ∀ q ∈ p.support, q.1 ∈ H₁ \ {bipVertex V₁ u'} := by
          intro q hq
          refine ⟨q.2.1, fun hq_eq => ?_⟩
          have hq_eq' : q = ⟨u'B, hu'B_H₁, hu'B_ne_u⟩ := Subtype.ext hq_eq
          exact hnr_u'B (hq_eq' ▸ (p.takeUntil q hq).reachable)
        let ι : (B.induce (H₁ \ {bipVertex V₁ u_star})).induce
              {q | q.1 ∈ H₁ \ {bipVertex V₁ u'}} →g B.induce (H₁ \ {bipVertex V₁ u'}) :=
          { toFun := fun q => ⟨q.1.1, q.2⟩
            map_rel' := fun h => h }
        exact ((p.induce _ hp_avoid).map ι).reachable
      obtain ⟨cB, hcB_H₁, hcBu, hr_cB⟩ :=
        exists_adj_in_comp_of_induce_connected hH_minus_conn hu_star_H₁ hu_min_H_minus hu_min_ne_u
      have hcB_K : cB ∈ Kset₂ u_star := (mem_Kset₂_iff hu_min_H₁_minus).mpr ⟨hcB_H₁, hr_cB⟩
      have hu_star_K' : bipVertex V₁ u_star ∈ Kset₂ u' := by
        rw [mem_Kset₂_iff hu_min_H₁_minus']
        refine ⟨⟨hu_star_H₁, hu'B_ne_u.symm⟩, ?_⟩
        have hcB_K' := (mem_Kset₂_iff hu_min_H₁_minus').mp (hK_sub hcB_K)
        obtain ⟨hcB_H', hr_cB'⟩ := hcB_K'
        have e : (B.induce (H₁ \ {bipVertex V₁ u'})).Adj
            ⟨cB, hcB_H'⟩ ⟨bipVertex V₁ u_star, hu_star_H₁, hu'B_ne_u.symm⟩ := hcBu
        exact hr_cB'.trans e.reachable
      have hu_star_not_K : bipVertex V₁ u_star ∉ Kset₂ u_star := by
        rw [mem_Kset₂_iff hu_min_H₁_minus]
        rintro ⟨h, _⟩
        exact h.2 rfl
      have hlt_K : (Kset₂ u_star).card < (Kset₂ u').card :=
        Finset.card_lt_card ⟨hK_sub, fun h => hu_star_not_K (h hu_star_K')⟩
      have hmax := hu_star_max u' hu'_U
      omega
    let V₁' := insert w_star (V₁.erase u_star)
    have hw_not_er : w_star ∉ V₁.erase u_star :=
      fun h => hw_star_not_V₁ (Finset.mem_erase.mp h).2
    have hV₁'_card : V₁'.card = V₁.card := by
      rw [Finset.card_insert_of_notMem hw_not_er]
      exact Finset.card_erase_add_one hu_star_V₁
    have hV₁'_2 : 2 ≤ V₁'.card := hV₁'_card ▸ hmin.inFamily.two_le_card
    have hV₁'_le : V₁'.card ≤ Fintype.card V - 2 := hV₁'_card ▸ hmin.inFamily.card_le_sub_two
    have hconn₁' : (G.induce (V₁' : Set V)).Connected := by
      have hw_V₁' : w_star ∈ (V₁' : Set V) := Finset.mem_insert_self _ _
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨w_star, hw_V₁'⟩, fun ⟨a, ha⟩ => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha_er
      · exact Reachable.rfl
      · have ha_ne_u := (Finset.mem_erase.mp ha_er).1
        have haV₁ := (Finset.mem_erase.mp ha_er).2
        by_cases hadj : G.Adj w_star a
        · exact Adj.reachable (G := G.induce (V₁' : Set V)) hadj
        · have hwa_ne : w_star ≠ a := fun h => hw_star_not_V₁ (h ▸ haV₁)
          have h3 := hinter hwa_ne hadj
          have hsub : G.neighborFinset w_star ∩ G.neighborFinset a ⊆
              insert u_star (G.neighborFinset w_star ∩ G.neighborFinset a ∩ V₁.erase u_star) := by
            intro q hq
            by_cases hqu : q = u_star
            · exact hqu ▸ Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                ⟨hq, Finset.mem_erase.mpr ⟨hqu, ?_⟩⟩)
              by_contra hqV₁
              obtain ⟨hqw, hqa⟩ := Finset.mem_inter.mp hq
              have hGqa : G.Adj q a := ((G.mem_neighborFinset a q).mp hqa).symm
              have hGwq : G.Adj w_star q := (G.mem_neighborFinset w_star q).mp hqw
              have hqv₀ : q ≠ v₀ := fun h => hv₀_iso a haV₁ (h ▸ hGqa)
              exact hnoadj q (Finset.mem_erase.mpr
                ⟨(G.ne_of_adj hGwq).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqV₁⟩⟩)
                hqv₀ hGwq
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          obtain ⟨a', ha'_mem⟩ := Finset.card_pos.mp (by omega :
            0 < (G.neighborFinset w_star ∩ G.neighborFinset a ∩ V₁.erase u_star).card)
          obtain ⟨ha'N, ha'_er⟩ := Finset.mem_inter.mp ha'_mem
          obtain ⟨ha'w, ha'a⟩ := Finset.mem_inter.mp ha'N
          have ha'V₁' : a' ∈ (V₁' : Set V) := Finset.mem_insert_of_mem ha'_er
          have e1 : (G.induce (V₁' : Set V)).Adj ⟨w_star, hw_V₁'⟩ ⟨a', ha'V₁'⟩ :=
            (G.mem_neighborFinset w_star a').mp ha'w
          have e2 : (G.induce (V₁' : Set V)).Adj ⟨a', ha'V₁'⟩ ⟨a, ha⟩ :=
            ((G.mem_neighborFinset a a').mp ha'a).symm
          exact e1.reachable.trans e2.reachable
    have hconn₂' : (G.induce (V₁' : Set V)ᶜ).Connected := by
      have hs : (V₁' : Set V)ᶜ = insert u_star ((V₂.erase w_star : Finset V) : Set V) := by
        ext z
        simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_insert_iff, Finset.mem_insert,
          Finset.mem_erase, V₁', V₂, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzw : z = w_star
        · subst hzw
          simp [hu_star_ne_w.symm]
        · by_cases hzu : z = u_star
          · subst hzu
            simp [hzw]
          · simp [hzw, hzu]
      rw [hs]
      obtain ⟨h3_u, _⟩ := hcommon_left u_star hu_star_V₁
      have hsub : G.neighborFinset v₀ ∩ G.neighborFinset u_star ∩ V₂.erase v₀ ⊆
          insert w_star (G.neighborFinset u_star ∩ V₂.erase w_star) := by
        intro q hq
        by_cases hqw : q = w_star
        · exact hqw ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨?_, ?_⟩)
          · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hq).1).2
          · exact Finset.mem_erase.mpr ⟨hqw, (Finset.mem_erase.mp (Finset.mem_inter.mp hq).2).2⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (by omega :
        0 < (G.neighborFinset u_star ∩ V₂.erase w_star).card)
      obtain ⟨hqN, hq_er⟩ := Finset.mem_inter.mp hq_mem
      have hGuq : G.Adj u_star q := (G.mem_neighborFinset u_star q).mp hqN
      refine (connected_iff_exists_forall_reachable _).mpr
        ⟨⟨q, Set.mem_insert_of_mem _ hq_er⟩, fun ⟨z, hz⟩ => ?_⟩
      rcases Set.mem_insert_iff.mp hz with hzu | hz_er
      · exact Adj.reachable (G := G.induce _) (show G.Adj q z from hzu ▸ hGuq.symm)
      · have hr := hconn_V₂_er ⟨q, hq_er⟩ ⟨z, hz_er⟩
        let emb : G.induce ((V₂.erase w_star : Finset V) : Set V) →g
            G.induce (insert u_star ((V₂.erase w_star : Finset V) : Set V)) :=
          { toFun := fun t => ⟨t.1, Set.mem_insert_of_mem _ t.2⟩
            map_rel' := fun h => h }
        exact hr.map emb
    let B' := bipartiteCutGraph G (V₁' : Set V) (V₁' : Set V)ᶜ
    let toB' : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) → ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) :=
      fun z => bipVertex V₁' z.1
    have hmap_adj : ∀ {u v : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)},
        u.1 ≠ w_star → u.1 ≠ u_star → v.1 ≠ w_star → v.1 ≠ u_star →
        B.Adj u v → B'.Adj (toB' u) (toB' v) := by
      intro u v huw huu hvw hvu hadj
      refine ⟨hadj.1, ?_⟩
      rcases hadj.2 with ⟨hu₁, hv₂⟩ | ⟨hu₂, hv₁⟩
      · refine .inl ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huu, hu₁⟩), fun h => ?_⟩
        rcases Finset.mem_insert.mp h with h | h
        · exact hvw h
        · exact hv₂ (Finset.mem_erase.mp h).2
      · refine .inr ⟨fun h => ?_, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, hv₁⟩)⟩
        rcases Finset.mem_insert.mp h with h | h
        · exact huw h
        · exact hu₂ (Finset.mem_erase.mp h).2
    let S_ok : Set ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) :=
      {q | q.1 ≠ w_star ∧ q.1 ≠ u_star}
    let ι₀ : B.induce S_ok →g B' :=
      { toFun := fun q => toB' q.1
        map_rel' := fun {a b} hadj => hmap_adj a.2.1 a.2.2 b.2.1 b.2.2 hadj }
    have hc₀_ok : ∀ q ∈ c₀.support, q ∈ S_ok := fun q hq =>
      ⟨fun h => hw_star_not_c₀ ((Subtype.ext h : q = bipVertex V₁ w_star) ▸ hq),
        fun h => hu_star_not_c₀ ((Subtype.ext h : q = bipVertex V₁ u_star) ▸ hq)⟩
    let c₀_sub := c₀.induce S_ok hc₀_ok
    have hc₀_sub_cyc : c₀_sub.IsCycle := by
      let emb := Embedding.induce (G := B) S_ok
      have hemb : Function.Injective emb.toHom := Subtype.val_injective
      rw [← Walk.isCycle_map_iff_of_injective hemb, Walk.map_induce]
      exact hc₀.1
    have hinj_ι₀ : Function.Injective ι₀ := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun q : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) => q.1) h))
    let u_min' := ι₀ ⟨u_min, hc₀_ok u_min c₀.start_mem_support⟩
    have hc₀'_cyc : (c₀_sub.map ι₀).IsCycle := hc₀_sub_cyc.map hinj_ι₀
    have hconnB' : B'.Connected := by
      have hr_ok : ∀ x : V, x ≠ v₀ → x ≠ w_star → x ≠ u_star →
          B'.Reachable u_min' (bipVertex V₁' x) := by
        intro x hxv hxw hxu
        have hx_m : bipVertex V₁ x ∈ H₁ \ {bipVertex V₁ u_star} :=
          ⟨⟨hall_H x hxv, fun h => hxw (bipVertex_injective V₁ (Set.mem_singleton_iff.mp h))⟩,
            fun h => hxu (bipVertex_injective V₁ (Set.mem_singleton_iff.mp h))⟩
        obtain ⟨q⟩ := hH₁_minus_conn ⟨u_min, hu_min_H₁_minus⟩ ⟨bipVertex V₁ x, hx_m⟩
        let κ : B.induce (H₁ \ {bipVertex V₁ u_star}) →g B' :=
          { toFun := fun t => toB' t.1
            map_rel' := fun {a b} hadj =>
              hmap_adj (fun h => a.2.1.2 (Subtype.ext h)) (fun h => a.2.2 (Subtype.ext h))
                (fun h => b.2.1.2 (Subtype.ext h)) (fun h => b.2.2 (Subtype.ext h)) hadj }
        exact (q.map κ).reachable
      obtain ⟨a₀_er, ha₀_er⟩ : (V₁.erase u_star).Nonempty := by
        have h2 := hmin.inFamily.two_le_card
        have hc_er := Finset.card_erase_add_one hu_star_V₁
        exact Finset.card_pos.mp (by omega : 0 < (V₁.erase u_star).card)
      have ha₀V₁ := (Finset.mem_erase.mp ha₀_er).2
      obtain ⟨p⟩ := hmin.inFamily.connected_left ⟨u_star, hu_star_V₁⟩ ⟨a₀_er, ha₀V₁⟩
      have hex_a : ∃ a ∈ V₁.erase u_star, G.Adj u_star a := by
        cases p with
        | nil => exact ((Finset.mem_erase.mp ha₀_er).1 rfl).elim
        | @cons _ a _ hadj _ =>
          refine ⟨a.1, Finset.mem_erase.mpr ⟨?_, a.2⟩, hadj⟩
          exact (G.ne_of_adj hadj).symm
      obtain ⟨a, ha_er, hGua⟩ := hex_a
      have haV₁ := (Finset.mem_erase.mp ha_er).2
      have ha_ne_u := (Finset.mem_erase.mp ha_er).1
      have ha_ne_v₀ : a ≠ v₀ := fun h => hv₀ (h ▸ haV₁)
      have ha_ne_w : a ≠ w_star := fun h => hw_star_not_V₁ (h ▸ haV₁)
      have haV₁' : a ∈ V₁' := Finset.mem_insert_of_mem ha_er
      have hu_V₁'c : u_star ∉ V₁' := fun h => by
        rcases Finset.mem_insert.mp h with h | h
        · exact hu_star_ne_w h
        · exact (Finset.mem_erase.mp h).1 rfl
      have hv₀_V₁'c : v₀ ∉ V₁' := fun h => by
        rcases Finset.mem_insert.mp h with h | h
        · exact hw_star_ne_v₀ h.symm
        · exact hv₀ (Finset.mem_erase.mp h).2
      have hw_V₁' : w_star ∈ V₁' := Finset.mem_insert_self _ _
      have hr_a : B'.Reachable u_min' (bipVertex V₁' a) :=
        hr_ok a ha_ne_v₀ ha_ne_w ha_ne_u
      have e_au : B'.Adj (bipVertex V₁' a) (bipVertex V₁' u_star) :=
        ⟨hGua.symm, .inl ⟨haV₁', hu_V₁'c⟩⟩
      have hr_u : B'.Reachable u_min' (bipVertex V₁' u_star) := hr_a.trans e_au.reachable
      have e_uw : B'.Adj (bipVertex V₁' u_star) (bipVertex V₁' w_star) :=
        ⟨hGwu_star.symm, .inr ⟨hu_V₁'c, hw_V₁'⟩⟩
      have hr_w : B'.Reachable u_min' (bipVertex V₁' w_star) := hr_u.trans e_uw.reachable
      have e_wv : B'.Adj (bipVertex V₁' w_star) (bipVertex V₁' v₀) :=
        ⟨hw_star_adj_v₀.symm, .inl ⟨hw_V₁', hv₀_V₁'c⟩⟩
      have hr_v₀ : B'.Reachable u_min' (bipVertex V₁' v₀) := hr_w.trans e_wv.reachable
      refine (connected_iff_exists_forall_reachable _).mpr ⟨u_min', fun z => ?_⟩
      have hz_eq : z = bipVertex V₁' z.1 := Subtype.ext rfl
      rw [hz_eq]
      by_cases hzv : z.1 = v₀
      · exact hzv ▸ hr_v₀
      · by_cases hzw : z.1 = w_star
        · exact hzw ▸ hr_w
        · by_cases hzu : z.1 = u_star
          · exact hzu ▸ hr_u
          · exact hr_ok z.1 hzv hzw hzu
    have hIn' : InExtremalBipFamily G V₁' :=
      inExtremalBipFamily_def.mpr ⟨hV₁'_2, hV₁'_le, hconn₁', hconn₂', ⟨u_min', c₀_sub.map ι₀,
        hc₀'_cyc⟩⟩
    have hem : bipTreeComps G V₁' = ∅ := by
      ext C
      simp only [Finset.notMem_empty, iff_false]
      intro hC
      rw [mem_bipTreeComps] at hC
      obtain ⟨z, hz⟩ := C.exists_rep
      have hnt := not_isTree_connectedComponent_of_isCycle hc₀'_cyc
      have hcomp : B'.connectedComponentMk u_min' = C :=
        (ConnectedComponent.sound (hconnB' u_min' z)).trans hz
      exact hnt (hcomp ▸ hC)
    have hw0 := bipExtremalWeight_eq_zero_of_bipTreeComps_eq_empty hem
    have hwpos := bipExtremalWeight_pos_of_mem hT₀_mem
    have hle := hmin.le_weight hIn'
    omega

/-! ### Main Theorem 1.5: Hong–Zhang–Qin neighborhood theorem -/

/-- Every weight-minimizing bipartition `V₁` (`IsMinExtremalBipSet G V₁`) has no tree
connected components in `bipartiteCutGraph G V₁ V₁ᶜ`. -/
theorem bipTreeComps_eq_empty_of_isMinExtremalBipSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁) :
    bipTreeComps G V₁ = ∅ := by
  by_contra hne
  rw [Finset.eq_empty_iff_forall_notMem] at hne
  push Not at hne
  obtain ⟨T, hT_mem⟩ := hne
  have hT_ncard := card_eq_one_of_mem_bipTreeComps_of_isMinExtremalBipSet h4 hinter hmin hT_mem
  have hT_tree := mem_bipTreeComps.mp hT_mem
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  obtain ⟨vB, hvB⟩ := T.exists_rep
  have hT_supp : ∀ z ∈ T.supp, z = vB := by
    intro z hz
    let _ := Fintype.ofFinite T.supp
    have hcard : Fintype.card ↥T.supp = 1 := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp hcard
    exact congrArg Subtype.val ((hw ⟨z, hz⟩).trans (hw ⟨vB, (T.mem_supp_iff vB).mpr hvB⟩).symm)
  by_cases hv₁ : vB.1 ∈ V₁
  · let V₂ := Finset.univ \ V₁
    have hvB_not_V₂ : vB.1 ∉ V₂ := fun h => (Finset.mem_sdiff.mp h).2 hv₁
    have hT₂_tree := compl_tree_transfer_right hT_tree hvB.symm
    have hiso₂ : ∀ a ∈ V₂, ¬ G.Adj vB.1 a := by
      intro a ha hadj
      have haV₁ : a ∉ V₁ := (Finset.mem_sdiff.mp ha).2
      have hB : B.Adj vB (bipVertex V₁ a) := ⟨hadj, .inl ⟨hv₁, haV₁⟩⟩
      have haT : bipVertex V₁ a ∈ T.supp :=
        T.mem_supp_of_adj_mem_supp ((T.mem_supp_iff vB).mpr hvB) hB
      have heq : a = vB.1 := congrArg Subtype.val (hT_supp (bipVertex V₁ a) haT)
      exact haV₁ (heq ▸ hv₁)
    exact false_of_isolated_right h4 hinter hmin.compl hvB_not_V₂ hT₂_tree hiso₂
  · have hiso : ∀ a ∈ V₁, ¬ G.Adj vB.1 a := by
      intro a ha hadj
      have hB : B.Adj vB (bipVertex V₁ a) := ⟨hadj, .inr ⟨hv₁, ha⟩⟩
      have haT : bipVertex V₁ a ∈ T.supp :=
        T.mem_supp_of_adj_mem_supp ((T.mem_supp_iff vB).mpr hvB) hB
      have heq := hT_supp (bipVertex V₁ a) haT
      exact hv₁ ((congrArg Subtype.val heq) ▸ ha)
    have hTeq : B.connectedComponentMk (bipVertex V₁ vB.1) = T :=
      (congrArg B.connectedComponentMk (Subtype.ext rfl)).trans hvB
    exact false_of_isolated_right h4 hinter hmin hv₁ (hTeq ▸ hT_tree) hiso

/-- Partition form of **Theorem 1.5**: every finite graph of order at least `8`
satisfying `|V| ≤ 2 * |N(u) ∪ N(v)|` and `3 ≤ |N(u) ∩ N(v)|` for all distinct nonadjacent
vertices `u` and `v` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_union_ge_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    HasCISTPartition G 2 := by
  classical
  by_cases htop : G = ⊤
  · subst htop
    exact hasCISTPartition_top_two (by omega)
  · by_cases h4 : G.IsVertexConnected 4
    · obtain ⟨V₁, hmin⟩ := exists_isMinExtremalBipSet hn htop h4 hinter
      exact hasCISTPartition_two_of_bipTreeComps_eq_empty hmin.inFamily
        (bipTreeComps_eq_empty_of_isMinExtremalBipSet h4 hinter hmin)
    · obtain ⟨x, y, hxy⟩ := exists_isMinCommonNonadjPair htop
      have hm3 : 3 ≤ (partM G x y).card := hinter hxy.ne hxy.not_adj
      have hm_lt4 : (partM G x y).card < 4 := by
        by_contra! hm4
        have hm_conn := isVertexConnected_card_partM_of_minCommon hxy
        rw [isVertexConnected_iff] at hm_conn
        apply h4
        refine isVertexConnected_iff.mpr ⟨?_, fun s hs => hm_conn.2 (lt_of_lt_of_le hs (by
          exact_mod_cast hm4))⟩
        rw [ENat.card_eq_coe_fintype_card]
        exact_mod_cast (by omega : 4 + 1 ≤ Fintype.card V)
      have hm_eq3 : (partM G x y).card = 3 := by omega
      have hcard_enat : (4 : ℕ∞) + 1 ≤ ENat.card V := by
        rw [ENat.card_eq_coe_fintype_card]
        exact_mod_cast (by omega : 4 + 1 ≤ Fintype.card V)
      rw [isVertexConnected_iff] at h4
      push Not at h4
      obtain ⟨s, hs_lt, hcut⟩ := h4 hcard_enat
      let U : Finset V := s.toFinset
      have hU_eq : (U : Set V) = s := Set.coe_toFinset s
      have hU_lt4 : U.card < 4 := by
        have : (U.card : ℕ∞) < (4 : ℕ) := by rwa [← Set.encard_coe_eq_coe_finsetCard, hU_eq]
        exact_mod_cast this
      have h3conn := isVertexConnected_three_of_inter_ge_three (by omega) hinter
      rw [isVertexConnected_iff] at h3conn
      have hU_ge3 : 3 ≤ U.card := by
        by_contra! hlt3
        apply hcut
        rw [← hU_eq]
        exact h3conn.2 (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt3)
      have hU_card : U.card = (partM G x y).card := by omega
      have hcut' : ¬ (G.induce (U : Set V)ᶜ).Preconnected := by rwa [hU_eq]
      exact hasCISTPartition_two_of_minCommon_of_card_eq_cut hn hunion hxy hm3 hU_card hcut'

/-- Natural-number form of **Theorem 1.5**: every finite graph of order at least
`8` satisfying `|V| ≤ 2 * |N(u) ∪ N(v)|` and `3 ≤ |N(u) ∩ N(v)|` for all distinct nonadjacent
vertices `u` and `v` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_union_ge_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset v).card)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition (connected_of_inter_ge_three (by omega) hinter) (by decide)
    (hasCISTPartition_two_of_union_ge_of_inter_ge_three hn hunion hinter)

/-- Real-division partition form of **Theorem 1.5**: every finite graph of order at
least `8` satisfying `|N(u) ∪ N(v)| ≥ |V| / 2` and `|N(u) ∩ N(v)| ≥ 3` for all distinct
nonadjacent vertices `u` and `v` admits a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_real_union_ge_of_inter_ge_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      (Fintype.card V : ℝ) / 2 ≤ ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ))
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    HasCISTPartition G 2 :=
  hasCISTPartition_two_of_union_ge_of_inter_ge_three hn
    (forall_card_le_two_mul_union_iff.mpr hunion) hinter

/-- Real-division form of **Theorem 1.5**: every finite graph of order at least `8`
satisfying `|N(u) ∪ N(v)| ≥ |V| / 2` and `|N(u) ∩ N(v)| ≥ 3` for all distinct nonadjacent
vertices `u` and `v` has two completely independent spanning trees. -/
theorem hasCISTs_two_of_real_union_ge_of_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V)
    (hunion : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      (Fintype.card V : ℝ) / 2 ≤ ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ))
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    HasCISTs G 2 :=
  hasCISTs_of_hasCISTPartition (connected_of_inter_ge_three (by omega) hinter) (by decide)
    (hasCISTPartition_two_of_real_union_ge_of_inter_ge_three hn hunion hinter)

end Papers.arxiv_2502_11522

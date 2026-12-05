module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.HostileConfig
import Mathlib.Tactic.FinCases

/-!
# Pre-Witness Trails and Refined JMS Structure

Formalization of Section 2.3 (`\label{sec:refined}`, lines 509–643) of Erdős–Lippner–Nevo–Soukup:
pre-witness trail obstructions in $G[K \cup R]$ (Lemma 2.9), the refined partition
$(R_0, R_v, R_\infty)$ of $R$ with $R_N = R \setminus R_0$, independence of $R_\infty$
(Lemma 2.10), absence of edges between distinct $R_v$ and $R_{v'}$ or $R_\infty$ (Lemma 2.11),
the repaired neighborhood bound $|\Gamma_G(v) \cap Y| \le 1$ when $R_v$ has an edge,
conditional equality, and a concrete `Fin 6` counterexample to the paper's unconditional equality
(Lemma 2.12), emptiness of $R_u$ for $u \ne v$ when $R_v$ has an edge (Lemma 2.13), the
Case I / Case II dichotomy, and concrete `[Nontrivial]` witnesses.

## Main declarations

* `Papers.arxiv_2511_13564.no_preWitnessTrail_between_jmsK`,
  `Papers.arxiv_2511_13564.no_preWitnessTrail_self_jmsK`: Lemma 2.9.
* `Papers.arxiv_2511_13564.refinedR0`, `Papers.arxiv_2511_13564.refinedRi`,
  `Papers.arxiv_2511_13564.refinedRInf`, `Papers.arxiv_2511_13564.refinedRN`: the refined
  partition of `jmsR`.
* `Papers.arxiv_2511_13564.isIndepSet_refinedRInf`: Lemma 2.10.
* `Papers.arxiv_2511_13564.not_adj_refinedRi_refinedRN_of_notMem`,
  `Papers.arxiv_2511_13564.not_adj_refinedRi_refinedRi`,
  `Papers.arxiv_2511_13564.not_adj_refinedRi_refinedRInf`: Lemma 2.11.
* `Papers.arxiv_2511_13564.card_inter_jmsY_le_one_of_adj_refinedRi`,
  `Papers.arxiv_2511_13564.card_inter_jmsY_eq_one_of_adj_refinedRi_of_mem_jmsZ`,
  `Papers.arxiv_2511_13564.card_inter_jmsY_eq_one_of_adj_refinedRi_of_ne`,
  `Papers.arxiv_2511_13564.erratum_lm_Ysingleton_fin6_counterexample`: Lemma 2.12
  (`\label{lm:Ysingleton}`, sharp repair, conditional equality, and `Fin 6` disproof).
* `Papers.arxiv_2511_13564.refinedRi_eq_empty_of_adj_refinedRi`: Lemma 2.13.
* `Papers.arxiv_2511_13564.refined_case_dichotomy`: Case I / Case II dichotomy.
* `Papers.arxiv_2511_13564.refined_caseOne_fin7_witness`,
  `Papers.arxiv_2511_13564.refined_caseTwo_fin8_witness`: concrete `[Nontrivial]` witnesses.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, lines 509–643):
* Lemma 2.9 (`\label{lm:sou1-2}`, lines 512–523): `no_preWitnessTrail_between_jmsK`,
  `no_preWitnessTrail_self_jmsK`.
* Refined `R` partition (`\label{figure2}`, lines 525–530): `refinedR0`, `refinedRi`,
  `refinedRInf`, `refinedRN`.
* Lemma 2.10 (`\label{lm:Rinf-free}`, lines 577–583): `isIndepSet_refinedRInf`.
* Lemma 2.11 (`\label{lm:RiRj_free}`, lines 585–594): `not_adj_refinedRi_refinedRi`,
  `not_adj_refinedRi_refinedRInf`.
* Lemma 2.12 (`\label{lm:Ysingleton}`, lines 596–602): `card_inter_jmsY_le_one_of_adj_refinedRi`,
  `card_inter_jmsY_eq_one_of_adj_refinedRi_of_ne`,
  `card_inter_jmsY_eq_one_of_adj_refinedRi_of_mem_jmsZ`,
  `erratum_lm_Ysingleton_fin6_counterexample`.
* Lemma 2.13 (`\label{lm:Ri-empty}`, lines 604–610): `refinedRi_eq_empty_of_adj_refinedRi`.
* Case I / Case II split (lines 640–643): `refined_case_dichotomy`.

## Formalization Notes

* Lemma 2.12 (`\label{lm:Ysingleton}`, lines 596–602) asserts `|\Gamma_G(v_i) \cap Y| = 1`
  whenever `R_i` contains an edge `(a, b)`. When `p = q`, `v_i` may lie in `X` and `Y` can be
  empty, giving `|\Gamma_G(v_i) \cap Y| = 0`. Formalized via
  `card_inter_jmsY_le_one_of_adj_refinedRi`, conditional equality when `p \ne q` or `v_i \in Z`,
  and `erratum_lm_Ysingleton_fin6_counterexample`.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Pre-witness trail obstructions (Lemma 2.9) -/

section PreWitnessTrails

private lemma ne_of_disj {α : Type*} {A B : Finset α} (h : Disjoint A B) {a b : α}
    (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun hab ↦ Finset.disjoint_left.mp h ha (hab ▸ hb)

private lemma sym2_ne_of_adj_of_not_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : ¬ G.Adj c d) : s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcd hab; exact hcd hab.symm]

private lemma sym2_ne_of_mem_left {α : Type*} {S : Finset α} {a b c d : α}
    (ha : a ∈ S) (hc : c ∉ S) (hd : d ∉ S) : s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction

private lemma sym2_ne_of_mem_right {α : Type*} {S : Finset α} {a b c d : α}
    (hb : b ∈ S) (hc : c ∉ S) (hd : d ∉ S) : s(a, b) ≠ s(c, d) :=
  Sym2.eq_swap ▸ sym2_ne_of_mem_left hb hc hd

private lemma exists_ne_mem_of_two_le_card {α : Type*} {t : Finset α}
    (ht : 2 ≤ t.card) (x : α) : ∃ x' ∈ t, x' ≠ x := by
  classical
  have hpos : 0 < (t.erase x).card := by
    by_cases hx : x ∈ t
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  obtain ⟨x', hx'⟩ := Finset.card_pos.mp hpos
  exact ⟨x', (Finset.mem_erase.mp hx').2, (Finset.mem_erase.mp hx').1⟩

private lemma zip_tail_join {V : Type*} :
    ∀ {t₁ r₂ : List V} {m : V}, t₁.getLast? = some m →
      (t₁ ++ r₂).zip (t₁ ++ r₂).tail = t₁.zip t₁.tail ++ (m :: r₂).zip r₂
  | [], _, _, h => by simp at h
  | [a], r₂, m, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; simp
  | a :: b :: rest, r₂, m, h => by
    have h' : (b :: rest).getLast? = some m := by simpa using h
    have ih := zip_tail_join (r₂ := r₂) h'
    simpa [List.cons_append] using ih

private lemma mem_trailEdgeSet_two {V : Type*} {a b : V} {e : Sym2 V} :
    e ∈ trailEdgeSet [a, b] ↔ e = s(a, b) := by
  simp [mem_trailEdgeSet, eq_comm]

private lemma mem_trailEdgeSet_four {V : Type*} {a b c d : V} {e : Sym2 V} :
    e ∈ trailEdgeSet [a, b, c, d] ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) := by
  simp only [mem_trailEdgeSet, List.zip_cons_cons, List.tail_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨(a, b), Or.inl rfl, rfl⟩
    · exact ⟨(b, c), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨(c, d), Or.inr (Or.inr rfl), rfl⟩

private lemma mem_trailEdgeSet_of_mem {V : Type*} {vs : List V} {s : Set V}
    (hs : ∀ v ∈ vs, v ∈ s) {e : Sym2 V} (he : e ∈ trailEdgeSet vs) :
    ∃ u v, u ∈ s ∧ v ∈ s ∧ e = s(u, v) := by
  obtain ⟨pr, hpr, hpr_eq⟩ := mem_trailEdgeSet.mp he
  exact ⟨pr.1, pr.2, hs _ (List.of_mem_zip hpr).1,
    hs _ (List.mem_of_mem_tail (List.of_mem_zip hpr).2), hpr_eq.symm⟩

private lemma isAltTrail_join {V : Type*} {G : SimpleGraph V} {b₁ b₂ : Bool}
    {t₁ t₂ : List V} {m : V} (h₁ : IsAltTrail G b₁ t₁) (h₂ : IsAltTrail G b₂ t₂)
    (hlast₁ : t₁.getLast? = some m) (hhead₂ : t₂.head? = some m)
    (hb₂ : b₂ = if (t₁.length - 1) % 2 = 0 then b₁ else !b₁)
    (hdisj : ∀ e ∈ trailEdgeSet t₁, e ∉ trailEdgeSet t₂) :
    IsAltTrail G b₁ (t₁ ++ t₂.tail) ∧ (t₁ ++ t₂.tail).head? = t₁.head? ∧
      (t₁ ++ t₂.tail).getLast? = t₂.getLast? ∧
      (t₁ ++ t₂.tail).length = t₁.length + t₂.length - 1 ∧
      (∀ e, e ∈ trailEdgeSet (t₁ ++ t₂.tail) ↔ e ∈ trailEdgeSet t₁ ∨ e ∈ trailEdgeSet t₂) := by
  obtain ⟨r₂, rfl⟩ := List.head?_eq_some_iff.mp hhead₂
  simp only [List.tail_cons]
  have hlen₁ := h₁.length_ge; have hlen₂ := h₂.length_ge
  have hzip : (t₁ ++ r₂).zip (t₁ ++ r₂).tail = t₁.zip t₁.tail ++ (m :: r₂).zip r₂ :=
    zip_tail_join hlast₁
  have hr₂_ne : r₂ ≠ [] := by rintro rfl; simp at hlen₂
  have hlen_zip₁ : (t₁.zip t₁.tail).length = t₁.length - 1 := by simp [List.length_zip]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isAltTrail_iff]
    refine ⟨by simp; omega, fun k p hk ↦ ?_, ?_⟩
    · rw [hzip] at hk
      by_cases hk_lt : k < t₁.length - 1
      · rw [List.getElem?_append_left (by omega)] at hk
        exact h₁.step hk
      · rw [List.getElem?_append_right (by omega), hlen_zip₁] at hk
        have hs := h₂.step hk
        refine ⟨hs.1, ?_⟩
        rw [hs.2, hb₂]
        have hpar : ((k - (t₁.length - 1)) % 2 == 0) =
            (if (t₁.length - 1) % 2 = 0 then (k % 2 == 0) else !(k % 2 == 0)) := by
          split_ifs with hp
          · congr 1; omega
          · by_cases hk0 : k % 2 = 0
            · simp [hk0, show (k - (t₁.length - 1)) % 2 = 1 by omega]
            · simp [beq_false_of_ne hk0, show (k - (t₁.length - 1)) % 2 = 0 by omega]
        cases b₁ <;> split_ifs at hpar ⊢ <;> simp_all
    · rw [hzip, List.map_append, List.nodup_append]
      refine ⟨h₁.nodup_edges, h₂.nodup_edges, fun e he₁ e' he₂ he_eq ↦ ?_⟩
      subst he_eq
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := List.mem_map.mp he₁
      obtain ⟨p₂, hp₂, hp₂_eq⟩ := List.mem_map.mp he₂
      exact hdisj _ (mem_trailEdgeSet.mpr ⟨p₁, hp₁, hp₁_eq⟩)
        (mem_trailEdgeSet.mpr ⟨p₂, hp₂, hp₂_eq⟩)
  · cases t₁ with
    | nil => simp at hlen₁
    | cons a as => simp
  · rw [List.getLast?_append_of_ne_nil _ hr₂_ne]
    cases r₂ with
    | nil => contradiction
    | cons c cs => simp
  · simp
  · intro e; simp only [mem_trailEdgeSet, hzip, List.mem_append, List.tail_cons]; constructor
    · rintro ⟨p, hp | hp, rfl⟩
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, hp, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, Or.inl hp, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩

private lemma isAltTrail_two {V : Type*} {G : SimpleGraph V} {b : Bool} {u v : V}
    (hne : u ≠ v) (hadj : G.Adj u v ↔ b = true) : IsAltTrail G b [u, v] := by
  rw [isAltTrail_iff]; refine ⟨by simp, fun k e hk ↦ ?_, by simp⟩
  rcases k with _ | k
  · obtain rfl : (u, v) = e := Option.some.inj hk; exact ⟨hne, by simpa using hadj⟩
  · simp at hk

private lemma isAltTrail_four_true {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (ha0 : G.Adj v₀ v₁) (hne1 : v₁ ≠ v₂) (hn1 : ¬ G.Adj v₁ v₂) (ha2 : G.Adj v₂ v₃)
    (he02 : s(v₀, v₁) ≠ s(v₂, v₃)) : IsAltTrail G true [v₀, v₁, v₂, v₃] := by
  rw [isAltTrail_iff]; refine ⟨by simp, fun k p hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | k
    · obtain rfl : (v₀, v₁) = p := Option.some.inj hk; exact ⟨ha0.ne, by simp [ha0]⟩
    · obtain rfl : (v₁, v₂) = p := Option.some.inj hk; exact ⟨hne1, by simp [hn1]⟩
    · obtain rfl : (v₂, v₃) = p := Option.some.inj hk; exact ⟨ha2.ne, by simp [ha2]⟩
    · simp at hk
  · simp [sym2_ne_of_adj_of_not_adj ha0 hn1, he02, (sym2_ne_of_adj_of_not_adj ha2 hn1).symm]

private lemma isAltTrail_four_false {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (hne0 : v₀ ≠ v₁) (hn0 : ¬ G.Adj v₀ v₁) (ha1 : G.Adj v₁ v₂) (hne2 : v₂ ≠ v₃)
    (hn2 : ¬ G.Adj v₂ v₃) (he02 : s(v₀, v₁) ≠ s(v₂, v₃)) :
    IsAltTrail G false [v₀, v₁, v₂, v₃] := by
  rw [isAltTrail_iff]; refine ⟨by simp, fun k p hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | k
    · obtain rfl : (v₀, v₁) = p := Option.some.inj hk; exact ⟨hne0, by simp [hn0]⟩
    · obtain rfl : (v₁, v₂) = p := Option.some.inj hk; exact ⟨ha1.ne, by simp [ha1]⟩
    · obtain rfl : (v₂, v₃) = p := Option.some.inj hk; exact ⟨hne2, by simp [hn2]⟩
    · simp at hk
  · simp [(sym2_ne_of_adj_of_not_adj ha1 hn0).symm, he02, sym2_ne_of_adj_of_not_adj ha1 hn2]

private lemma isAltTrail_six_true {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} (ha0 : G.Adj v₀ v₁) (hne1 : v₁ ≠ v₂) (hn1 : ¬ G.Adj v₁ v₂)
    (ha2 : G.Adj v₂ v₃) (hne3 : v₃ ≠ v₄) (hn3 : ¬ G.Adj v₃ v₄) (ha4 : G.Adj v₄ v₅)
    (he02 : s(v₀, v₁) ≠ s(v₂, v₃)) (he04 : s(v₀, v₁) ≠ s(v₄, v₅))
    (he24 : s(v₂, v₃) ≠ s(v₄, v₅)) (he13 : s(v₁, v₂) ≠ s(v₃, v₄)) :
    IsAltTrail G true [v₀, v₁, v₂, v₃, v₄, v₅] := by
  rw [isAltTrail_iff]; refine ⟨by simp, fun k p hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k
    · obtain rfl : (v₀, v₁) = p := Option.some.inj hk; exact ⟨ha0.ne, by simp [ha0]⟩
    · obtain rfl : (v₁, v₂) = p := Option.some.inj hk; exact ⟨hne1, by simp [hn1]⟩
    · obtain rfl : (v₂, v₃) = p := Option.some.inj hk; exact ⟨ha2.ne, by simp [ha2]⟩
    · obtain rfl : (v₃, v₄) = p := Option.some.inj hk; exact ⟨hne3, by simp [hn3]⟩
    · obtain rfl : (v₄, v₅) = p := Option.some.inj hk; exact ⟨ha4.ne, by simp [ha4]⟩
    · simp at hk
  · simp [sym2_ne_of_adj_of_not_adj ha0 hn1, he02, sym2_ne_of_adj_of_not_adj ha0 hn3, he04,
      (sym2_ne_of_adj_of_not_adj ha2 hn1).symm, he13, (sym2_ne_of_adj_of_not_adj ha4 hn1).symm,
      sym2_ne_of_adj_of_not_adj ha2 hn3, he24, (sym2_ne_of_adj_of_not_adj ha4 hn3).symm]

private lemma isAltTrail_six_false {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} (hne0 : v₀ ≠ v₁) (hn0 : ¬ G.Adj v₀ v₁) (ha1 : G.Adj v₁ v₂)
    (hne2 : v₂ ≠ v₃) (hn2 : ¬ G.Adj v₂ v₃) (ha3 : G.Adj v₃ v₄) (hne4 : v₄ ≠ v₅)
    (hn4 : ¬ G.Adj v₄ v₅) (he02 : s(v₀, v₁) ≠ s(v₂, v₃)) (he04 : s(v₀, v₁) ≠ s(v₄, v₅))
    (he24 : s(v₂, v₃) ≠ s(v₄, v₅)) (he13 : s(v₁, v₂) ≠ s(v₃, v₄)) :
    IsAltTrail G false [v₀, v₁, v₂, v₃, v₄, v₅] := by
  rw [isAltTrail_iff]; refine ⟨by simp, fun k p hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k
    · obtain rfl : (v₀, v₁) = p := Option.some.inj hk; exact ⟨hne0, by simp [hn0]⟩
    · obtain rfl : (v₁, v₂) = p := Option.some.inj hk; exact ⟨ha1.ne, by simp [ha1]⟩
    · obtain rfl : (v₂, v₃) = p := Option.some.inj hk; exact ⟨hne2, by simp [hn2]⟩
    · obtain rfl : (v₃, v₄) = p := Option.some.inj hk; exact ⟨ha3.ne, by simp [ha3]⟩
    · obtain rfl : (v₄, v₅) = p := Option.some.inj hk; exact ⟨hne4, by simp [hn4]⟩
    · simp at hk
  · simp [(sym2_ne_of_adj_of_not_adj ha1 hn0).symm, he02,
      (sym2_ne_of_adj_of_not_adj ha3 hn0).symm, he04, sym2_ne_of_adj_of_not_adj ha1 hn2, he13,
      sym2_ne_of_adj_of_not_adj ha1 hn4, (sym2_ne_of_adj_of_not_adj ha3 hn2).symm, he24,
      sym2_ne_of_adj_of_not_adj ha3 hn4]

private lemma witnessTrail_contra_of_join {n : ℕ} {G : SimpleGraph (Fin n)} {p q w₁ w₂ : Fin n}
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    {pref vs suf : List (Fin n)} (hpref : IsAltTrail G true pref)
    (hp_head : pref.head? = some p) (hp_last : pref.getLast? = some w₁) (hp_len : pref.length ≤ 4)
    (hp_odd : (pref.length - 1) % 2 = 1) (hvs : IsPreWitnessTrail G w₁ w₂ vs)
    (hsuf : IsAltTrail G true suf) (hs_head : suf.head? = some w₂)
    (hs_last : suf.getLast? = some q) (hs_len : suf.length ≤ 4)
    (hs_odd : (suf.length - 1) % 2 = 1)
    (hdisj_p : ∀ e ∈ trailEdgeSet pref, e ∉ trailEdgeSet vs)
    (hdisj_s : ∀ e ∈ trailEdgeSet vs, e ∉ trailEdgeSet suf)
    (hdisj_ps : ∀ e ∈ trailEdgeSet pref, e ∉ trailEdgeSet suf) : False := by
  rw [isPreWitnessTrail_iff] at hvs
  rcases hvs with ⟨halt, hhead, hlast, hodd, hlen⟩
  have hjoin₁ := isAltTrail_join hpref halt hp_last hhead (by simp [hp_odd]) hdisj_p
  rcases hjoin₁ with ⟨halt₁, hhead₁, hlast₁, hlen₁, hset₁⟩
  have hmod : (pref.length + (vs.length - 1) - 1) % 2 = 0 := by
    have := hpref.length_ge; have := halt.length_ge
    obtain ⟨k, hk⟩ := hodd; omega
  have hjoin₂ := isAltTrail_join halt₁ hsuf (hlast₁.trans hlast) hs_head (by simp [hmod])
    fun e he hes ↦ by
      rw [hset₁] at he
      exact he.elim (fun hp ↦ hdisj_ps e hp hes) (fun hv ↦ hdisj_s e hv hes)
  rcases hjoin₂ with ⟨halt₂, hhead₂, hlast₂, hlen₂, _⟩
  have hodd₂ : Odd (((pref ++ vs.tail) ++ suf.tail).length - 1) := by
    have := hpref.length_ge; have := halt.length_ge; have := hsuf.length_ge
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k + (pref.length - 1) / 2 + (suf.length - 1) / 2 + 1, ?_⟩
    rw [hlen₂, hlen₁]; omega
  refine hno11 ⟨_, (isWitnessTrail_iff _ _ _ _ _).mpr
    ⟨halt₂, hhead₂.trans (hhead₁.trans hp_head), hlast₂.trans hs_last, hodd₂, ?_⟩⟩
  have := hpref.length_ge; have := halt.length_ge; have := hsuf.length_ge
  rw [hlen₂, hlen₁]; omega

private lemma no_preWitnessTrail_four_four {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q w₁ w₂ y₁ y₂ : Fin n} {vs : List (Fin n)} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (hw₁ : w₁ ∈ jmsK G p) (hw₂ : w₂ ∈ jmsK G p)
    (hy₁ : y₁ ∈ jmsY G p) (hy₂ : y₂ ∈ jmsY G p) (hyw₁ : G.Adj y₁ w₁) (hyw₂ : G.Adj w₂ y₂)
    (hne : w₁ ≠ w₂ ∨ y₁ ≠ y₂)
    (hvs : IsPreWitnessTrail G w₁ w₂ vs) (hKR : ∀ v ∈ vs, v ∈ jmsK G p ∪ jmsR G p q) :
    False := by
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  obtain ⟨hSX, hSY, _, hSR, hXY, _, _, _, hYR, _, hSK, hKY, _, _, _, _, _, _, _⟩ :=
    jms_initial_structure hnb hno7
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp
    (by have := mem_jmsY_iff.mp hy₁; omega : 0 < (jmsX G p \ jmsX G y₁).card)
  obtain ⟨x₂, hx₂, hx₂₁⟩ := exists_ne_mem_of_two_le_card (mem_jmsY_iff.mp hy₂) x₁
  rw [Finset.mem_sdiff] at hx₁ hx₂
  have hp_mem : p ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inl rfl)
  have hq_mem : q ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inr rfl)
  have hpx₁ : G.Adj p x₁ := mem_jmsX_iff.mp hx₁.1
  have hnx₁ : ¬ G.Adj x₁ y₁ := fun h ↦ hx₁.2 (mem_jmsX_iff.mpr h.symm)
  have hnx₂ : ¬ G.Adj y₂ x₂ := fun h ↦ hx₂.2 (mem_jmsX_iff.mpr h)
  have hx₂q : G.Adj x₂ q :=
    (mem_jmsX_iff.mp ((jmsX_eq_of_neighborSet_eq hnb) ▸ hx₂.1)).symm
  have hpref := isAltTrail_four_true hpx₁ (ne_of_disj hXY hx₁.1 hy₁) hnx₁ hyw₁
    (sym2_ne_of_mem_left hp_mem (fun h ↦ Finset.disjoint_left.mp hSY h hy₁)
      (fun h ↦ Finset.disjoint_left.mp hSK h hw₁))
  have hsuf := isAltTrail_four_true hyw₂ (ne_of_disj hXY.symm hy₂ hx₂.1) hnx₂ hx₂q
    (sym2_ne_of_mem_right hq_mem (fun h ↦ Finset.disjoint_left.mp hSK h hw₂)
      (fun h ↦ Finset.disjoint_left.mp hSY h hy₂)).symm
  have hnotKR : ∀ s, s ∈ jmsS p q ∨ s ∈ jmsY G p → s ∉ jmsK G p ∪ jmsR G p q := by
    rintro s (hs | hs) h
    · exact Finset.mem_union.mp h |>.elim (Finset.disjoint_left.mp hSK hs)
        (Finset.disjoint_left.mp hSR hs)
    · exact Finset.mem_union.mp h |>.elim (Finset.disjoint_left.mp hKY · hs)
        (Finset.disjoint_left.mp hYR hs)
  refine witnessTrail_contra_of_join hno11 hpref rfl rfl (by simp) (by simp) hvs hsuf rfl rfl
    (by simp) (by simp) ?_ ?_ ?_
  · intro e he hevs
    obtain ⟨u, v, hu, hv, heq⟩ := mem_trailEdgeSet_of_mem hKR hevs
    rw [mem_trailEdgeSet_four] at he
    rcases he with rfl | rfl | rfl
    · exact sym2_ne_of_mem_left hp_mem (fun h ↦ hnotKR u (Or.inl h) hu)
        (fun h ↦ hnotKR v (Or.inl h) hv) heq
    · exact sym2_ne_of_mem_right hy₁ (fun h ↦ hnotKR u (Or.inr h) hu)
        (fun h ↦ hnotKR v (Or.inr h) hv) heq
    · exact sym2_ne_of_mem_left hy₁ (fun h ↦ hnotKR u (Or.inr h) hu)
        (fun h ↦ hnotKR v (Or.inr h) hv) heq
  · intro e hevs he
    obtain ⟨u, v, hu, hv, heq⟩ := mem_trailEdgeSet_of_mem hKR hevs
    rw [mem_trailEdgeSet_four] at he
    rcases he with rfl | rfl | rfl
    · exact sym2_ne_of_mem_right hy₂ (fun h ↦ hnotKR u (Or.inr h) hu)
        (fun h ↦ hnotKR v (Or.inr h) hv) heq
    · exact sym2_ne_of_mem_left hy₂ (fun h ↦ hnotKR u (Or.inr h) hu)
        (fun h ↦ hnotKR v (Or.inr h) hv) heq
    · exact sym2_ne_of_mem_right hq_mem (fun h ↦ hnotKR u (Or.inl h) hu)
        (fun h ↦ hnotKR v (Or.inl h) hv) heq
  · intro e he₁ he₂
    rw [mem_trailEdgeSet_four] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with heq | heq | heq
    · exact sym2_ne_of_mem_left hp_mem (fun h ↦ Finset.disjoint_left.mp hSK h hw₂)
        (fun h ↦ Finset.disjoint_left.mp hSY h hy₂) heq
    · exact sym2_ne_of_mem_left hp_mem (fun h ↦ Finset.disjoint_left.mp hSY h hy₂)
        (fun h ↦ Finset.disjoint_left.mp hSX h hx₂.1) heq
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ne_of_disj hSK hp_mem (mem_jmsK_iff.mpr (Or.inl hx₂.1)) rfl
      · exact hx₂₁ rfl
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnx₁ hyw₂
      · exact ne_of_disj hXY hx₁.1 hy₂ rfl
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ne_of_disj hXY hx₁.1 hy₂ rfl
      · exact hx₂₁ rfl
    · exact sym2_ne_of_mem_right hy₁ (fun h ↦ Finset.disjoint_left.mp hXY.symm h hx₂.1)
        (fun h ↦ Finset.disjoint_left.mp hSY.symm h hq_mem) heq
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ne_of_disj hKY hw₁ hy₂ rfl
      · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnx₂ hyw₁
      · exact ne_of_disj hXY hx₂.1 hy₁ rfl
    · exact sym2_ne_of_mem_left hy₁ (fun h ↦ Finset.disjoint_left.mp hXY.symm h hx₂.1)
        (fun h ↦ Finset.disjoint_left.mp hSY.symm h hq_mem) heq

private lemma no_preWitnessTrail_between_jmsX_left {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q w₁ w₂ : Fin n} {vs : List (Fin n)} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (hw₁ : w₁ ∈ jmsX G p) (hw₂ : w₂ ∈ jmsK G p) (hne : w₁ ≠ w₂)
    (hvs : IsPreWitnessTrail G w₁ w₂ vs) (hKR : ∀ v ∈ vs, v ∈ jmsK G p ∪ jmsR G p q) :
    False := by
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  obtain ⟨hSX, hSY, hSZ, hSR, hXY, _, _, _, hYR, _, hSK, hKY, _, _, _, _, _, _, _⟩ :=
    jms_initial_structure hnb hno7
  have hp_mem : p ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inl rfl)
  have hq_mem : q ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inr rfl)
  have hnotKR : ∀ s, s ∈ jmsS p q ∨ s ∈ jmsY G p → s ∉ jmsK G p ∪ jmsR G p q := by
    rintro s (hs | hs) h
    · exact Finset.mem_union.mp h |>.elim (Finset.disjoint_left.mp hSK hs)
        (Finset.disjoint_left.mp hSR hs)
    · exact Finset.mem_union.mp h |>.elim (Finset.disjoint_left.mp hKY · hs)
        (Finset.disjoint_left.mp hYR hs)
  have hpw₁ : G.Adj p w₁ := mem_jmsX_iff.mp hw₁
  have hpref : IsAltTrail G true [p, w₁] := isAltTrail_two hpw₁.ne (by simp [hpw₁])
  have hdisj_p : ∀ e ∈ trailEdgeSet [p, w₁], e ∉ trailEdgeSet vs := fun e he hevs ↦ by
    rw [mem_trailEdgeSet_two] at he; subst he
    obtain ⟨u, v, hu, hv, heq⟩ := mem_trailEdgeSet_of_mem hKR hevs
    exact sym2_ne_of_mem_left hp_mem (fun h ↦ hnotKR u (Or.inl h) hu)
      (fun h ↦ hnotKR v (Or.inl h) hv) heq
  rcases mem_jmsK_iff.mp hw₂ with hw₂X | hw₂Z
  · have hw₂q : G.Adj w₂ q := (mem_jmsX_iff.mp ((jmsX_eq_of_neighborSet_eq hnb) ▸ hw₂X)).symm
    have hsuf : IsAltTrail G true [w₂, q] := isAltTrail_two hw₂q.ne (by simp [hw₂q])
    refine witnessTrail_contra_of_join hno11 hpref rfl rfl (by simp) (by simp) hvs hsuf rfl rfl
      (by simp) (by simp) hdisj_p ?_ ?_
    · intro e hevs he
      rw [mem_trailEdgeSet_two] at he; subst he
      obtain ⟨u, v, hu, hv, heq⟩ := mem_trailEdgeSet_of_mem hKR hevs
      exact sym2_ne_of_mem_right hq_mem (fun h ↦ hnotKR u (Or.inl h) hu)
        (fun h ↦ hnotKR v (Or.inl h) hv) heq
    · intro e he₁ he₂
      rw [mem_trailEdgeSet_two] at he₁ he₂; subst he₁
      rcases Sym2.eq_iff.mp he₂ with ⟨hpw, _⟩ | ⟨_, hww⟩
      · exact ne_of_disj hSK hp_mem hw₂ hpw
      · exact hne hww
  · obtain ⟨⟨y₂, hy₂, hy₂w₂⟩, _⟩ := mem_jmsZ_iff.mp hw₂Z
    obtain ⟨x₂, hx₂, hx₂w₁⟩ := exists_ne_mem_of_two_le_card (mem_jmsY_iff.mp hy₂) w₁
    rw [Finset.mem_sdiff] at hx₂
    have hnx₂ : ¬ G.Adj y₂ x₂ := fun h ↦ hx₂.2 (mem_jmsX_iff.mpr h)
    have hx₂q : G.Adj x₂ q :=
      (mem_jmsX_iff.mp ((jmsX_eq_of_neighborSet_eq hnb) ▸ hx₂.1)).symm
    have hsuf := isAltTrail_four_true hy₂w₂.symm (ne_of_disj hXY.symm hy₂ hx₂.1) hnx₂ hx₂q
      (sym2_ne_of_mem_right hq_mem (fun h ↦ Finset.disjoint_left.mp hSZ h hw₂Z)
        (fun h ↦ Finset.disjoint_left.mp hSY h hy₂)).symm
    refine witnessTrail_contra_of_join hno11 hpref rfl rfl (by simp) (by simp) hvs hsuf rfl rfl
      (by simp) (by simp) hdisj_p ?_ ?_
    · intro e hevs he
      obtain ⟨u, v, hu, hv, heq⟩ := mem_trailEdgeSet_of_mem hKR hevs
      rw [mem_trailEdgeSet_four] at he
      rcases he with rfl | rfl | rfl
      · exact sym2_ne_of_mem_right hy₂ (fun h ↦ hnotKR u (Or.inr h) hu)
          (fun h ↦ hnotKR v (Or.inr h) hv) heq
      · exact sym2_ne_of_mem_left hy₂ (fun h ↦ hnotKR u (Or.inr h) hu)
          (fun h ↦ hnotKR v (Or.inr h) hv) heq
      · exact sym2_ne_of_mem_right hq_mem (fun h ↦ hnotKR u (Or.inl h) hu)
          (fun h ↦ hnotKR v (Or.inl h) hv) heq
    · intro e he₁ he₂
      rw [mem_trailEdgeSet_two] at he₁; subst he₁; rw [mem_trailEdgeSet_four] at he₂
      rcases he₂ with heq | heq | heq
      · exact sym2_ne_of_mem_left hp_mem (fun h ↦ Finset.disjoint_left.mp hSZ h hw₂Z)
          (fun h ↦ Finset.disjoint_left.mp hSY h hy₂) heq
      · exact sym2_ne_of_mem_left hp_mem (fun h ↦ Finset.disjoint_left.mp hSY h hy₂)
          (fun h ↦ Finset.disjoint_left.mp hSX h hx₂.1) heq
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ne_of_disj hSK hp_mem (mem_jmsK_iff.mpr (Or.inl hx₂.1)) rfl
        · exact hx₂w₁ rfl

/-- There is no pre-witness trail in `G[K ∪ R]` between two distinct vertices of `jmsK G p` when
`G.neighborSet p = G.neighborSet q` and `G` has no `11`-witness trail between `p` and `q`. -/
theorem no_preWitnessTrail_between_jmsK {n : ℕ} {G : SimpleGraph (Fin n)} {p q w₁ w₂ : Fin n}
    {vs : List (Fin n)} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (hw₁ : w₁ ∈ jmsK G p) (hw₂ : w₂ ∈ jmsK G p) (hne : w₁ ≠ w₂)
    (hvs : IsPreWitnessTrail G w₁ w₂ vs) (hKR : ∀ v ∈ vs, v ∈ jmsK G p ∪ jmsR G p q) :
    False := by
  by_cases hw₁X : w₁ ∈ jmsX G p
  · exact no_preWitnessTrail_between_jmsX_left hnb hno11 hw₁X hw₂ hne hvs hKR
  · by_cases hw₂X : w₂ ∈ jmsX G p
    · have hno11' : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 q p t :=
        fun ⟨t, ht⟩ ↦ hno11 ⟨t.reverse, ht.reverse⟩
      have hXeq := jmsX_eq_of_neighborSet_eq hnb
      have hYeq : jmsY G p = jmsY G q := by ext y; simp [mem_jmsY_iff, hXeq]
      have hZeq : jmsZ G p = jmsZ G q := by ext z; simp [mem_jmsZ_iff, hXeq, hYeq]
      have hKeq : jmsK G p = jmsK G q := by ext k; simp [mem_jmsK_iff, hXeq, hZeq]
      have hReq : jmsR G p q = jmsR G q p := by
        ext r; simp only [mem_jmsR_iff, mem_jmsS_iff, hXeq, hYeq, hZeq]; tauto
      exact no_preWitnessTrail_between_jmsX_left hnb.symm hno11' (hXeq ▸ hw₂X) (hKeq ▸ hw₁)
        hne.symm hvs.reverse fun v hv ↦ by
          rw [← hKeq, ← hReq]; exact hKR v (List.mem_reverse.mp hv)
    · obtain ⟨⟨y₁, hy₁, hy₁w₁⟩, _⟩ := mem_jmsZ_iff.mp ((mem_jmsK_iff.mp hw₁).resolve_left hw₁X)
      obtain ⟨⟨y₂, hy₂, hy₂w₂⟩, _⟩ := mem_jmsZ_iff.mp ((mem_jmsK_iff.mp hw₂).resolve_left hw₂X)
      exact no_preWitnessTrail_four_four hnb hno11 hw₁ hw₂ hy₁ hy₂ hy₁w₁ hy₂w₂.symm
        (Or.inl hne) hvs hKR

/-- There is no pre-witness trail in `G[K ∪ R]` from `w ∈ jmsK G p` to itself when
`G.neighborSet p = G.neighborSet q`, `G` has no `11`-witness trail between `p` and `q`, and
`2 ≤ (jmsX G w ∩ jmsY G p).card`. -/
theorem no_preWitnessTrail_self_jmsK {n : ℕ} {G : SimpleGraph (Fin n)} {p q w : Fin n}
    {vs : List (Fin n)} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (hw : w ∈ jmsK G p) (hcard : 2 ≤ (jmsX G w ∩ jmsY G p).card)
    (hvs : IsPreWitnessTrail G w w vs) (hKR : ∀ v ∈ vs, v ∈ jmsK G p ∪ jmsR G p q) :
    False := by
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (jmsX G w ∩ jmsY G p).card)
  obtain ⟨y₂, hy₂, hy₂₁⟩ := exists_ne_mem_of_two_le_card hcard y₁
  rw [Finset.mem_inter] at hy₁ hy₂
  exact no_preWitnessTrail_four_four hnb hno11 hw hw hy₁.2 hy₂.2
    (mem_jmsX_iff.mp hy₁.1).symm (mem_jmsX_iff.mp hy₂.1) (Or.inr hy₂₁.symm) hvs hKR

end PreWitnessTrails

/-! ### Refined partition of `jmsR` (Section 2.3) -/

section RefinedPartition

/-- The subset `R_0 = {r ∈ R : K ⊆ Γ_G(r)}` of `jmsR G p q`. -/
noncomputable def refinedR0 {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) : Finset (Fin n) :=
  (jmsR G p q).filter fun r ↦ jmsK G p ⊆ jmsX G r

/-- Definitional equation for `refinedR0`. -/
theorem refinedR0_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    refinedR0 G p q = (jmsR G p q).filter fun r ↦ jmsK G p ⊆ jmsX G r := by rfl

/-- Membership in `refinedR0 G p q`. -/
@[simp, grind =]
theorem mem_refinedR0_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q r : Fin n} :
    r ∈ refinedR0 G p q ↔ r ∈ jmsR G p q ∧ jmsK G p ⊆ jmsX G r := by
  simp [refinedR0]

/-- The subset `R_v = {r ∈ R : K \ Γ_G(r) = {v}}` of `jmsR G p q`. -/
noncomputable def refinedRi {n : ℕ} (G : SimpleGraph (Fin n)) (p q v : Fin n) :
    Finset (Fin n) :=
  (jmsR G p q).filter fun r ↦ jmsK G p \ jmsX G r = {v}

/-- Definitional equation for `refinedRi`. -/
theorem refinedRi_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q v : Fin n) :
    refinedRi G p q v = (jmsR G p q).filter fun r ↦ jmsK G p \ jmsX G r = {v} := by rfl

/-- Membership in `refinedRi G p q v`. -/
@[simp, grind =]
theorem mem_refinedRi_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q v r : Fin n} :
    r ∈ refinedRi G p q v ↔ r ∈ jmsR G p q ∧ jmsK G p \ jmsX G r = {v} := by
  simp [refinedRi]

/-- The subset `R_\infty = {r ∈ R : |K \ Γ_G(r)| ≥ 2}` of `jmsR G p q`. -/
noncomputable def refinedRInf {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    Finset (Fin n) :=
  (jmsR G p q).filter fun r ↦ 2 ≤ (jmsK G p \ jmsX G r).card

/-- Definitional equation for `refinedRInf`. -/
theorem refinedRInf_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    refinedRInf G p q = (jmsR G p q).filter fun r ↦ 2 ≤ (jmsK G p \ jmsX G r).card := by rfl

/-- Membership in `refinedRInf G p q`. -/
@[simp, grind =]
theorem mem_refinedRInf_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q r : Fin n} :
    r ∈ refinedRInf G p q ↔ r ∈ jmsR G p q ∧ 2 ≤ (jmsK G p \ jmsX G r).card := by
  simp [refinedRInf]

/-- The non-complete remainder `R_N = R \ R_0 = (⋃_{v ∈ K} R_v) ∪ R_\infty`. -/
noncomputable def refinedRN {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) : Finset (Fin n) :=
  jmsR G p q \ refinedR0 G p q

/-- Definitional equation for `refinedRN`. -/
theorem refinedRN_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    refinedRN G p q = jmsR G p q \ refinedR0 G p q := by rfl

/-- Membership in `refinedRN G p q`. -/
@[simp, grind =]
theorem mem_refinedRN_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q r : Fin n} :
    r ∈ refinedRN G p q ↔ r ∈ jmsR G p q ∧ ¬ jmsK G p ⊆ jmsX G r := by
  simp only [refinedRN, Finset.mem_sdiff, mem_refinedR0_iff, not_and]
  exact ⟨fun ⟨hR, hnot⟩ ↦ ⟨hR, hnot hR⟩, fun ⟨hR, hnot⟩ ↦ ⟨hR, fun _ ↦ hnot⟩⟩

/-- `refinedR0 G p q ⊆ jmsR G p q`. -/
theorem refinedR0_subset_jmsR {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    refinedR0 G p q ⊆ jmsR G p q := fun _ h ↦ (mem_refinedR0_iff.mp h).1

/-- `refinedRi G p q v ⊆ jmsR G p q`. -/
theorem refinedRi_subset_jmsR {n : ℕ} (G : SimpleGraph (Fin n)) (p q v : Fin n) :
    refinedRi G p q v ⊆ jmsR G p q := fun _ h ↦ (mem_refinedRi_iff.mp h).1

/-- `refinedRInf G p q ⊆ jmsR G p q`. -/
theorem refinedRInf_subset_jmsR {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    refinedRInf G p q ⊆ jmsR G p q := fun _ h ↦ (mem_refinedRInf_iff.mp h).1

/-- `refinedRN G p q ⊆ jmsR G p q`. -/
theorem refinedRN_subset_jmsR {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    refinedRN G p q ⊆ jmsR G p q := fun _ h ↦ (mem_refinedRN_iff.mp h).1

/-- If `r ∈ refinedRi G p q v`, then `v ∈ jmsK G p`. -/
theorem mem_jmsK_of_mem_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)} {p q v r : Fin n}
    (hr : r ∈ refinedRi G p q v) : v ∈ jmsK G p := by
  have hv : v ∈ jmsK G p \ jmsX G r := by rw [(mem_refinedRi_iff.mp hr).2, Finset.mem_singleton]
  exact (Finset.mem_sdiff.mp hv).1

/-- If `r ∈ refinedRi G p q v`, then `¬ G.Adj r v`. -/
theorem not_adj_of_mem_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)} {p q v r : Fin n}
    (hr : r ∈ refinedRi G p q v) : ¬ G.Adj r v := fun hadj ↦ by
  have hv : v ∈ jmsK G p \ jmsX G r := by rw [(mem_refinedRi_iff.mp hr).2, Finset.mem_singleton]
  exact (Finset.mem_sdiff.mp hv).2 (mem_jmsX_iff.mpr hadj)

/-- If `r ∈ refinedRi G p q v`, `w ∈ jmsK G p`, and `w ≠ v`, then `G.Adj r w`. -/
theorem adj_of_mem_refinedRi_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} {p q v r w : Fin n}
    (hr : r ∈ refinedRi G p q v) (hw : w ∈ jmsK G p) (hwv : w ≠ v) : G.Adj r w := by
  by_contra hn
  have hmem : w ∈ jmsK G p \ jmsX G r :=
    Finset.mem_sdiff.mpr ⟨hw, fun hx ↦ hn (mem_jmsX_iff.mp hx)⟩
  rw [(mem_refinedRi_iff.mp hr).2, Finset.mem_singleton] at hmem
  exact hwv hmem

/-- If `v ∉ jmsK G p`, then `refinedRi G p q v = ∅`. -/
theorem refinedRi_eq_empty_of_notMem {n : ℕ} {G : SimpleGraph (Fin n)} {p q v : Fin n}
    (hv : v ∉ jmsK G p) : refinedRi G p q v = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hr ↦ hv (mem_jmsK_of_mem_refinedRi hr)

/-- `refinedR0 G p q` and `refinedRi G p q v` are disjoint. -/
theorem disjoint_refinedR0_refinedRi {n : ℕ} (G : SimpleGraph (Fin n)) (p q v : Fin n) :
    Disjoint (refinedR0 G p q) (refinedRi G p q v) :=
  Finset.disjoint_left.mpr fun _ h0 hi ↦ by
    have he := Finset.sdiff_eq_empty_iff_subset.mpr (mem_refinedR0_iff.mp h0).2
    rw [(mem_refinedRi_iff.mp hi).2] at he
    exact Finset.singleton_ne_empty v he

/-- `refinedR0 G p q` and `refinedRInf G p q` are disjoint. -/
theorem disjoint_refinedR0_refinedRInf {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    Disjoint (refinedR0 G p q) (refinedRInf G p q) :=
  Finset.disjoint_left.mpr fun _ h0 hinf ↦ by
    have he := Finset.sdiff_eq_empty_iff_subset.mpr (mem_refinedR0_iff.mp h0).2
    have hc := (mem_refinedRInf_iff.mp hinf).2
    rw [he] at hc; simp at hc

/-- `refinedR0 G p q` and `refinedRN G p q` are disjoint. -/
theorem disjoint_refinedR0_refinedRN {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    Disjoint (refinedR0 G p q) (refinedRN G p q) :=
  Finset.disjoint_left.mpr fun _ h0 hN ↦ (mem_refinedRN_iff.mp hN).2 (mem_refinedR0_iff.mp h0).2

/-- Distinct `refinedRi G p q v₁` and `refinedRi G p q v₂` (`v₁ ≠ v₂`) are disjoint. -/
theorem disjoint_refinedRi_refinedRi {n : ℕ} (G : SimpleGraph (Fin n)) {p q v₁ v₂ : Fin n}
    (hne : v₁ ≠ v₂) : Disjoint (refinedRi G p q v₁) (refinedRi G p q v₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have heq : ({v₁} : Finset (Fin n)) = {v₂} :=
      (mem_refinedRi_iff.mp h₁).2.symm.trans (mem_refinedRi_iff.mp h₂).2
    exact hne (Finset.singleton_injective heq)

/-- `refinedRi G p q v` and `refinedRInf G p q` are disjoint. -/
theorem disjoint_refinedRi_refinedRInf {n : ℕ} (G : SimpleGraph (Fin n)) (p q v : Fin n) :
    Disjoint (refinedRi G p q v) (refinedRInf G p q) :=
  Finset.disjoint_left.mpr fun _ hi hinf ↦ by
    have hc := (mem_refinedRInf_iff.mp hinf).2
    rw [(mem_refinedRi_iff.mp hi).2, Finset.card_singleton] at hc; omega

/-- `refinedRi G p q v ⊆ refinedRN G p q`. -/
theorem refinedRi_subset_refinedRN {n : ℕ} (G : SimpleGraph (Fin n)) (p q v : Fin n) :
    refinedRi G p q v ⊆ refinedRN G p q := fun _ hr ↦
  Finset.mem_sdiff.mpr ⟨refinedRi_subset_jmsR G p q v hr,
    Finset.disjoint_right.mp (disjoint_refinedR0_refinedRi G p q v) hr⟩

/-- `refinedRInf G p q ⊆ refinedRN G p q`. -/
theorem refinedRInf_subset_refinedRN {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    refinedRInf G p q ⊆ refinedRN G p q := fun _ hr ↦
  Finset.mem_sdiff.mpr ⟨refinedRInf_subset_jmsR G p q hr,
    Finset.disjoint_right.mp (disjoint_refinedR0_refinedRInf G p q) hr⟩

/-- Decomposition `R_N = (⋃_{v ∈ K} R_v) ∪ R_\infty`. -/
theorem refinedRN_eq_biUnion_refinedRi_union_refinedRInf {n : ℕ} (G : SimpleGraph (Fin n))
    (p q : Fin n) :
    refinedRN G p q = (jmsK G p).biUnion (refinedRi G p q) ∪ refinedRInf G p q := by
  ext r
  simp only [Finset.mem_union, Finset.mem_biUnion, mem_refinedRN_iff, mem_refinedRi_iff,
    mem_refinedRInf_iff]
  constructor
  · rintro ⟨hrR, hnot⟩
    have hne : (jmsK G p \ jmsX G r).Nonempty := Finset.sdiff_nonempty.mpr hnot
    by_cases hcard : 2 ≤ (jmsK G p \ jmsX G r).card
    · exact Or.inr ⟨hrR, hcard⟩
    · have h1 : (jmsK G p \ jmsX G r).card = 1 := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hvK : v ∈ jmsK G p := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).1
      exact Or.inl ⟨v, hvK, hrR, hv⟩
  · rintro (⟨v, _, hrR, hv⟩ | ⟨hrR, hcard⟩)
    · refine ⟨hrR, fun hsub ↦ ?_⟩
      have he := Finset.sdiff_eq_empty_iff_subset.mpr hsub
      rw [he] at hv; exact Finset.singleton_ne_empty v hv.symm
    · refine ⟨hrR, fun hsub ↦ ?_⟩
      have he := Finset.sdiff_eq_empty_iff_subset.mpr hsub
      rw [he] at hcard; simp at hcard

/-- Partition `R = R_0 ∪ R_N`. -/
theorem jmsR_eq_refinedR0_union_refinedRN {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    jmsR G p q = refinedR0 G p q ∪ refinedRN G p q :=
  (Finset.union_sdiff_of_subset (refinedR0_subset_jmsR G p q)).symm

/-- Full refined partition `R = R_0 ∪ (⋃_{v ∈ K} R_v) ∪ R_\infty`. -/
theorem jmsR_eq_refinedR0_union_biUnion_refinedRi_union_refinedRInf {n : ℕ}
    (G : SimpleGraph (Fin n)) (p q : Fin n) :
    jmsR G p q = refinedR0 G p q ∪ (jmsK G p).biUnion (refinedRi G p q) ∪ refinedRInf G p q := by
  rw [jmsR_eq_refinedR0_union_refinedRN, refinedRN_eq_biUnion_refinedRi_union_refinedRInf,
    Finset.union_assoc]

end RefinedPartition

/-! ### Structural properties of the refined partition (Lemmas 2.10–2.13) -/

section RefinedLemmas

private lemma no_edge_of_sdiff_nonadj {n : ℕ} {G : SimpleGraph (Fin n)} {p q v₁ v₂ a b : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (hv₁ : v₁ ∈ jmsK G p) (hv₂ : v₂ ∈ jmsK G p) (hne : v₁ ≠ v₂)
    (ha : a ∈ jmsR G p q) (hb : b ∈ jmsR G p q)
    (hna : ¬ G.Adj a v₁) (hnb_adj : ¬ G.Adj b v₂) (hab : G.Adj a b) : False := by
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  have hKR : Disjoint (jmsK G p) (jmsR G p q) :=
    (jms_initial_structure hnb hno7).2.2.2.2.2.2.2.2.2.2.2.2.1
  have htr : IsPreWitnessTrail G v₁ v₂ [v₁, a, b, v₂] := by
    refine (isPreWitnessTrail_iff _ _ _ _).mpr ⟨isAltTrail_four_false
      (ne_of_disj hKR hv₁ ha) (fun h ↦ hna h.symm) hab (ne_of_disj hKR.symm hb hv₂) hnb_adj
      fun heq ↦ ?_, rfl, rfl, ⟨1, rfl⟩, by simp⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ne_of_disj hKR hv₁ hb h1
    · exact hne h1
  refine no_preWitnessTrail_between_jmsK hnb hno11 hv₁ hv₂ hne htr fun w hw ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp [hv₁, hv₂, ha, hb]

/-- `refinedRInf G p q` is an independent set in `G` when `G.neighborSet p = G.neighborSet q` and
`G` has no `11`-witness trail between `p` and `q`. -/
theorem isIndepSet_refinedRInf {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) :
    G.IsIndepSet (refinedRInf G p q : Set (Fin n)) := fun a ha b hb _ hab ↦ by
  rw [Finset.mem_coe, mem_refinedRInf_iff] at ha hb
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (jmsK G p \ jmsX G a).card)
  obtain ⟨v₂, hv₂, hv₂₁⟩ := exists_ne_mem_of_two_le_card hb.2 v₁
  rw [Finset.mem_sdiff] at hv₁ hv₂
  exact no_edge_of_sdiff_nonadj hnb hno11 hv₁.1 hv₂.1 hv₂₁.symm ha.1 hb.1
    (fun h ↦ hv₁.2 (mem_jmsX_iff.mpr h)) (fun h ↦ hv₂.2 (mem_jmsX_iff.mpr h)) hab

/-- When `G.neighborSet p = G.neighborSet q` and `G` has no `11`-witness trail between `p` and
`q`, there is no edge between `refinedRi G p q v` and `refinedRN G p q \ refinedRi G p q v`. -/
theorem not_adj_refinedRi_refinedRN_of_notMem {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q v a b : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (ha : a ∈ refinedRi G p q v) (hb : b ∈ refinedRN G p q) (hbv : b ∉ refinedRi G p q v) :
    ¬ G.Adj a b := fun hab ↦ by
  have hb' := mem_refinedRN_iff.mp hb
  have hnot_eq : jmsK G p \ jmsX G b ≠ {v} := fun heq ↦ hbv (mem_refinedRi_iff.mpr ⟨hb'.1, heq⟩)
  have hne : (jmsK G p \ jmsX G b).Nonempty := Finset.sdiff_nonempty.mpr hb'.2
  have hex : ∃ v₂ ∈ jmsK G p \ jmsX G b, v₂ ≠ v := by
    by_contra hforall
    push Not at hforall
    apply hnot_eq; ext w; simp only [Finset.mem_singleton]
    refine ⟨fun hw ↦ hforall w hw, fun hw ↦ ?_⟩
    obtain ⟨u, hu⟩ := hne; rwa [hw, ← hforall u hu]
  obtain ⟨v₂, hv₂, hv₂v⟩ := hex
  rw [Finset.mem_sdiff] at hv₂
  exact no_edge_of_sdiff_nonadj hnb hno11 (mem_jmsK_of_mem_refinedRi ha) hv₂.1 hv₂v.symm
    (refinedRi_subset_jmsR G p q v ha) hb'.1 (not_adj_of_mem_refinedRi ha)
    (fun h ↦ hv₂.2 (mem_jmsX_iff.mpr h)) hab

/-- When `G.neighborSet p = G.neighborSet q` and `G` has no `11`-witness trail between `p` and
`q`, there is no edge between `refinedRi G p q v₁` and `refinedRi G p q v₂` when `v₁ ≠ v₂`. -/
theorem not_adj_refinedRi_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)} {p q v₁ v₂ a b : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hne : v₁ ≠ v₂)
    (ha : a ∈ refinedRi G p q v₁) (hb : b ∈ refinedRi G p q v₂) : ¬ G.Adj a b :=
  not_adj_refinedRi_refinedRN_of_notMem hnb hno11 ha
    (refinedRi_subset_refinedRN G p q v₂ hb)
    (Finset.disjoint_right.mp (disjoint_refinedRi_refinedRi G hne) hb)

/-- When `G.neighborSet p = G.neighborSet q` and `G` has no `11`-witness trail between `p` and
`q`, there is no edge between `refinedRi G p q v` and `refinedRInf G p q`. -/
theorem not_adj_refinedRi_refinedRInf {n : ℕ} {G : SimpleGraph (Fin n)} {p q v a b : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (ha : a ∈ refinedRi G p q v) (hb : b ∈ refinedRInf G p q) : ¬ G.Adj a b :=
  not_adj_refinedRi_refinedRN_of_notMem hnb hno11 ha
    (refinedRInf_subset_refinedRN G p q hb)
    (Finset.disjoint_right.mp (disjoint_refinedRi_refinedRInf G p q v) hb)

/-- When `G.neighborSet p = G.neighborSet q` and `G` has no `11`-witness trail between `p` and
`q`, if `refinedRi G p q v` contains an edge `(a, b)`, then `(jmsX G v ∩ jmsY G p).card ≤ 1`.
(Equality `= 1` can fail when `p = q` and `v ∈ jmsX G p`; see
`erratum_lm_Ysingleton_fin6_counterexample`.) -/
theorem card_inter_jmsY_le_one_of_adj_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q v a b : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t)
    (ha : a ∈ refinedRi G p q v) (hb : b ∈ refinedRi G p q v) (hab : G.Adj a b) :
    (jmsX G v ∩ jmsY G p).card ≤ 1 := by
  by_contra hle
  have hcard : 2 ≤ (jmsX G v ∩ jmsY G p).card := by omega
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  have hKR : Disjoint (jmsK G p) (jmsR G p q) :=
    (jms_initial_structure hnb hno7).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvK : v ∈ jmsK G p := mem_jmsK_of_mem_refinedRi ha
  have haR : a ∈ jmsR G p q := refinedRi_subset_jmsR G p q v ha
  have hbR : b ∈ jmsR G p q := refinedRi_subset_jmsR G p q v hb
  have htr : IsPreWitnessTrail G v v [v, a, b, v] := by
    refine (isPreWitnessTrail_iff _ _ _ _).mpr ⟨isAltTrail_four_false
      (ne_of_disj hKR hvK haR) (fun h ↦ not_adj_of_mem_refinedRi ha h.symm) hab
      (ne_of_disj hKR.symm hbR hvK) (not_adj_of_mem_refinedRi hb) fun heq ↦ ?_,
      rfl, rfl, ⟨1, rfl⟩, by simp⟩
    rcases Sym2.eq_iff.mp heq with ⟨hvb, _⟩ | ⟨_, hab'⟩
    · exact ne_of_disj hKR hvK hbR hvb
    · exact hab.ne hab'
  refine no_preWitnessTrail_self_jmsK hnb hno11 hvK hcard htr fun w hw ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp [hvK, haR, hbR]

/-- When `G.neighborSet p = G.neighborSet q`, `G` has no `11`-witness trail between `p` and `q`,
and `v ∈ jmsZ G p`, if `refinedRi G p q v` contains an edge `(a, b)`, then
`(jmsX G v ∩ jmsY G p).card = 1`. -/
theorem card_inter_jmsY_eq_one_of_adj_refinedRi_of_mem_jmsZ {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q v a b : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvZ : v ∈ jmsZ G p)
    (ha : a ∈ refinedRi G p q v) (hb : b ∈ refinedRi G p q v) (hab : G.Adj a b) :
    (jmsX G v ∩ jmsY G p).card = 1 := by
  have hle := card_inter_jmsY_le_one_of_adj_refinedRi hnb hno11 ha hb hab
  obtain ⟨⟨y, hy, hyv⟩, _⟩ := mem_jmsZ_iff.mp hvZ
  have hpos : 0 < (jmsX G v ∩ jmsY G p).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨mem_jmsX_iff.mpr hyv.symm, hy⟩⟩
  omega

/-- When `G.neighborSet p = G.neighborSet q`, `G` has no `11`-witness trail between `p` and `q`,
and `p ≠ q`, if `refinedRi G p q v` contains an edge `(a, b)`, then `v ∈ jmsZ G p` and
`(jmsX G v ∩ jmsY G p).card = 1`. -/
theorem card_inter_jmsY_eq_one_of_adj_refinedRi_of_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q v a b : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hpq : p ≠ q)
    (ha : a ∈ refinedRi G p q v) (hb : b ∈ refinedRi G p q v) (hab : G.Adj a b) :
    v ∈ jmsZ G p ∧ (jmsX G v ∩ jmsY G p).card = 1 := by
  have hvK : v ∈ jmsK G p := mem_jmsK_of_mem_refinedRi ha
  have hv_notX : v ∉ jmsX G p := fun hvX ↦ by
    have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
      fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
    obtain ⟨_, _, _, hSR, _, _, _, _, _, _, hSK, _, hKR, _, _, _, _, _, _⟩ :=
      jms_initial_structure hnb hno7
    have hp_mem : p ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inl rfl)
    have hq_mem : q ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inr rfl)
    have haR : a ∈ jmsR G p q := refinedRi_subset_jmsR G p q v ha
    have hbR : b ∈ jmsR G p q := refinedRi_subset_jmsR G p q v hb
    have hpv : G.Adj p v := mem_jmsX_iff.mp hvX
    have hvq : G.Adj v q := (mem_jmsX_iff.mp ((jmsX_eq_of_neighborSet_eq hnb) ▸ hvX)).symm
    have htr : IsAltTrail G true [p, v, a, b, v, q] := by
      refine isAltTrail_six_true hpv (ne_of_disj hKR hvK haR)
        (fun h ↦ not_adj_of_mem_refinedRi ha h.symm) hab (ne_of_disj hKR.symm hbR hvK)
        (not_adj_of_mem_refinedRi hb) hvq ?_ ?_ ?_ ?_
      · exact sym2_ne_of_mem_left hp_mem (fun h ↦ Finset.disjoint_left.mp hSR h haR)
          (fun h ↦ Finset.disjoint_left.mp hSR h hbR)
      · exact fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨hpv', _⟩ | ⟨hpq', _⟩
          · exact ne_of_disj hSK hp_mem hvK hpv'
          · exact hpq hpq'
      · exact (sym2_ne_of_mem_right hq_mem (fun h ↦ Finset.disjoint_left.mp hSR h haR)
          (fun h ↦ Finset.disjoint_left.mp hSR h hbR)).symm
      · exact fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨hvb, _⟩ | ⟨_, hab'⟩
          · exact ne_of_disj hKR hvK hbR hvb
          · exact hab.ne hab'
    exact hno11 ⟨[p, v, a, b, v, q], (isWitnessTrail_iff _ _ _ _ _).mpr
      ⟨htr, rfl, rfl, ⟨2, rfl⟩, by simp⟩⟩
  have hvZ : v ∈ jmsZ G p := (mem_jmsK_iff.mp hvK).resolve_left hv_notX
  exact ⟨hvZ, card_inter_jmsY_eq_one_of_adj_refinedRi_of_mem_jmsZ hnb hno11 hvZ ha hb hab⟩

/-- When `G.neighborSet p = G.neighborSet q` and `G` has no `11`-witness trail between `p` and
`q`, if `refinedRi G p q v` contains an edge `(a, b)`, then `refinedRi G p q u = ∅` for every
`u ≠ v`. -/
theorem refinedRi_eq_empty_of_adj_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q v u a b : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hne : u ≠ v)
    (ha : a ∈ refinedRi G p q v) (hb : b ∈ refinedRi G p q v) (hab : G.Adj a b) :
    refinedRi G p q u = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  have hKR : Disjoint (jmsK G p) (jmsR G p q) :=
    (jms_initial_structure hnb hno7).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvK : v ∈ jmsK G p := mem_jmsK_of_mem_refinedRi ha
  have huK : u ∈ jmsK G p := mem_jmsK_of_mem_refinedRi hc
  have haR : a ∈ jmsR G p q := refinedRi_subset_jmsR G p q v ha
  have hbR : b ∈ jmsR G p q := refinedRi_subset_jmsR G p q v hb
  have hcR : c ∈ jmsR G p q := refinedRi_subset_jmsR G p q u hc
  have hvc : G.Adj v c := (adj_of_mem_refinedRi_of_ne hc hvK hne.symm).symm
  have htr : IsPreWitnessTrail G v u [v, a, b, v, c, u] := by
    refine (isPreWitnessTrail_iff _ _ _ _).mpr ⟨isAltTrail_six_false
      (ne_of_disj hKR hvK haR) (fun h ↦ not_adj_of_mem_refinedRi ha h.symm) hab
      (ne_of_disj hKR.symm hbR hvK) (not_adj_of_mem_refinedRi hb) hvc
      (ne_of_disj hKR.symm hcR huK) (not_adj_of_mem_refinedRi hc) ?_ ?_ ?_ ?_,
      rfl, rfl, ⟨2, rfl⟩, by simp⟩
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hvb, _⟩ | ⟨_, hab'⟩
        · exact ne_of_disj hKR hvK hbR hvb
        · exact hab.ne hab'
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hvc', _⟩ | ⟨hvu, _⟩
        · exact ne_of_disj hKR hvK hcR hvc'
        · exact hne.symm hvu
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, hvu⟩ | ⟨hbu, _⟩
        · exact hne.symm hvu
        · exact ne_of_disj hKR huK hbR hbu.symm
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hav, _⟩ | ⟨_, hbc⟩
        · exact ne_of_disj hKR hvK haR hav.symm
        · exact ne_of_disj hKR hvK hbR hbc.symm
  refine no_preWitnessTrail_between_jmsK hnb hno11 hvK huK hne.symm htr fun w hw ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hvK, huK, haR, hbR, hcR]

/-- Case I / Case II dichotomy: when `G.neighborSet p = G.neighborSet q` and `G` has no
`11`-witness trail between `p` and `q`, either `refinedRN G p q` is an independent set (Case I),
or there exists `v ∈ jmsK G p` such that `refinedRi G p q v` contains an edge, every other
`refinedRi G p q u` (`u ∈ jmsK G p`, `u ≠ v`) is empty, and
`jmsR G p q = refinedR0 G p q ∪ refinedRi G p q v ∪ refinedRInf G p q` (Case II). -/
theorem refined_case_dichotomy {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) :
    G.IsIndepSet (refinedRN G p q : Set (Fin n)) ∨
      ∃ v ∈ jmsK G p,
        (∃ a ∈ refinedRi G p q v, ∃ b ∈ refinedRi G p q v, G.Adj a b) ∧
        (∀ u ∈ jmsK G p, u ≠ v → refinedRi G p q u = ∅) ∧
        jmsR G p q = refinedR0 G p q ∪ refinedRi G p q v ∪ refinedRInf G p q := by
  by_cases hind : G.IsIndepSet (refinedRN G p q : Set (Fin n))
  · exact Or.inl hind
  · refine Or.inr ?_
    simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall, not_not] at hind
    obtain ⟨a, haN, b, hbN, _, hab⟩ := hind
    have ha' := haN
    rw [refinedRN_eq_biUnion_refinedRi_union_refinedRInf, Finset.mem_union,
      Finset.mem_biUnion] at ha'
    rcases ha' with ⟨v, hvK, ha_v⟩ | ha_inf
    · have hb_v : b ∈ refinedRi G p q v := by
        by_contra hb_not
        exact not_adj_refinedRi_refinedRN_of_notMem hnb hno11 ha_v hbN hb_not hab
      have hempty : ∀ u ∈ jmsK G p, u ≠ v → refinedRi G p q u = ∅ := fun u _ huv ↦
        refinedRi_eq_empty_of_adj_refinedRi hnb hno11 huv ha_v hb_v hab
      have hbi : (jmsK G p).biUnion (refinedRi G p q) = refinedRi G p q v := by
        ext r; simp only [Finset.mem_biUnion]; constructor
        · rintro ⟨u, huK, hr_u⟩
          by_cases huv : u = v
          · exact huv ▸ hr_u
          · rw [hempty u huK huv] at hr_u; simp at hr_u
        · exact fun hr ↦ ⟨v, hvK, hr⟩
      have hunion := jmsR_eq_refinedR0_union_biUnion_refinedRi_union_refinedRInf G p q
      rw [hbi] at hunion
      exact ⟨v, hvK, ⟨a, ha_v, b, hb_v, hab⟩, hempty, hunion⟩
    · have hb' := hbN
      rw [refinedRN_eq_biUnion_refinedRi_union_refinedRInf, Finset.mem_union,
        Finset.mem_biUnion] at hb'
      rcases hb' with ⟨v, _, hb_v⟩ | hb_inf
      · exact False.elim (not_adj_refinedRi_refinedRInf hnb hno11 hb_v ha_inf hab.symm)
      · exact False.elim (isIndepSet_refinedRInf hnb hno11 ha_inf hb_inf hab.ne hab)

end RefinedLemmas

/-! ### Concrete `[Nontrivial]` witnesses and Lemma 2.12 erratum -/

section Witnesses

private lemma ncard_neighborSet_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n → Fin n → Prop) [DecidableRel r] (hr : ∀ v w, G.Adj v w ↔ r v w) (v : Fin n) :
    (G.neighborSet v).ncard = (Finset.univ.filter (r v)).card := by
  rw [show G.neighborSet v = ↑(Finset.univ.filter (r v)) by ext; simp [mem_neighborSet, hr],
    Set.ncard_coe_finset]

private lemma jmsX_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → Fin n → Prop)
    [DecidableRel r] (hr : ∀ a b, G.Adj a b ↔ r a b) (y : Fin n) :
    jmsX G y = Finset.univ.filter (r y) := by
  ext z; simp [mem_jmsX_iff, hr]

private lemma not_isGraphical_of_pair_sum_gt {n : ℕ} {D : Fin n → ℕ} {u v : Fin n}
    {A : Finset (Fin n)} (huv : u ≠ v) (huA : u ∉ A) (hvA : v ∉ A)
    (hsum : ∑ a ∈ A, D a + 2 * n < D u + D v + 2 * A.card + 2) : ¬ IsGraphical D := by
  classical
  intro hgr
  obtain ⟨H, hH⟩ := nonempty_realizations_iff_isGraphical.mpr hgr
  rw [mem_realizations_iff] at hH
  let N : Fin n → Finset (Fin n) := fun w ↦ Finset.univ.filter (H.Adj w ·)
  have hcard : ∀ w, (N w).card = D w := fun w ↦ by
    rw [← Set.ncard_coe_finset, show (N w : Set _) = H.neighborSet w by ext; simp [N], hH w]
  have hbound : ∀ w ∉ A, D w ≤ (N w ∩ A).card + (n - (A.card + 1)) := fun w hwA ↦ by
    have hsplit := Finset.card_inter_add_card_sdiff (N w) A
    have hsub : N w \ A ⊆ Finset.univ \ insert w A := fun z hz ↦ by
      rw [Finset.mem_sdiff] at hz
      have hzw : z ≠ w := fun h ↦
        H.loopless.irrefl w (h ▸ (Finset.mem_filter.mp hz.1).2)
      simp [Finset.mem_sdiff, Finset.mem_insert, hzw, hz.2]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hwA] at hle
    rw [hcard w] at hsplit; omega
  have hsum_le : (N u ∩ A).card + (N v ∩ A).card ≤ ∑ a ∈ A, D a := by
    have hrewrite : ∀ w, (N w ∩ A).card = ∑ a ∈ A, if H.Adj w a then (1 : ℕ) else 0 :=
      fun w ↦ by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [N]
    rw [hrewrite u, hrewrite v, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← hcard a]
    by_cases hua : H.Adj u a <;> by_cases hva : H.Adj v a
    · have hsub : ({u, v} : Finset (Fin n)) ⊆ N a := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [N, hua.symm, hva.symm]
      have hle := Finset.card_le_card hsub; rw [Finset.card_pair huv] at hle; simpa [hua, hva]
    · have hpos : 0 < (N a).card := Finset.card_pos.mpr ⟨u, by simp [N, hua.symm]⟩
      simpa [hua, hva] using Nat.succ_le_of_lt hpos
    · have hpos : 0 < (N a).card := Finset.card_pos.mpr ⟨v, by simp [N, hva.symm]⟩
      simpa [hua, hva] using Nat.succ_le_of_lt hpos
    · simp [hua, hva]
  have hAu := hbound u huA; have hAv := hbound v hvA
  have hAn : A.card + 1 ≤ n := by
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_univ u,
      Finset.subset_univ A⟩)
    rwa [Finset.card_insert_of_notMem huA, Finset.card_univ, Fintype.card_fin] at hle
  omega

private def erratumFin6Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j : Fin 6 ↦
    ((i = 2 ∨ i = 3) ∧ i ≠ j) ∨ (i = 0 ∧ j = 1) ∨ (i = 4 ∧ j = 5)

private lemma erratumFin6Graph_adj {u v : Fin 6} :
    erratumFin6Graph.Adj u v ↔
      u ≠ v ∧ ((((u = 2 ∨ u = 3) ∧ u ≠ v) ∨ (u = 0 ∧ v = 1) ∨ (u = 4 ∧ v = 5)) ∨
        (((v = 2 ∨ v = 3) ∧ v ≠ u) ∨ (v = 0 ∧ u = 1) ∨ (v = 4 ∧ u = 5))) :=
  SimpleGraph.fromRel_adj _ u v

/-- Counterexample witness on `Fin 6` showing that unconditional equality in
`card_inter_jmsY_le_one_of_adj_refinedRi` can fail when `p = q`:
`D = ![1, 3, 5, 5, 3, 3] ∈ simpleRegion 6 20 5 1`, `G = erratumFin6Graph` realizes
`perturbSeq D 0 0` (`p = q = 0`), `G.neighborSet 0 = G.neighborSet 0`, `G` has no `11`-witness
trail between `0` and `0`, `1 ∈ jmsK G 0`, `4, 5 ∈ refinedRi G 0 0 1`, and `G.Adj 4 5`, yet
`|(jmsX G 1 ∩ jmsY G 0)| = 0 ≠ 1`. -/
theorem erratum_lm_Ysingleton_fin6_counterexample :
    Nontrivial (Fin 6) ∧
      ∃ (D : Fin 6 → ℕ) (G : SimpleGraph (Fin 6)),
        D ∈ simpleRegion 6 20 5 1 ∧
        G ∈ realizations (perturbSeq D 0 0) ∧
        G.neighborSet 0 = G.neighborSet 0 ∧
        (¬ ∃ vs : List (Fin 6), IsWitnessTrail G 11 0 0 vs) ∧
        (1 : Fin 6) ∈ jmsK G 0 ∧
        (4 : Fin 6) ∈ refinedRi G 0 0 1 ∧
        (5 : Fin 6) ∈ refinedRi G 0 0 1 ∧
        G.Adj 4 5 ∧
        (jmsX G 1 ∩ jmsY G 0).card ≠ 1 := by
  let D : Fin 6 → ℕ := ![1, 3, 5, 5, 3, 3]
  have hD : D ∈ simpleRegion 6 20 5 1 := by
    rw [mem_simpleRegion_iff, isDegreeSeq_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> decide, ⟨10, by decide⟩⟩,
      fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hG : erratumFin6Graph ∈ realizations (perturbSeq D 0 0) := by
    rw [mem_realizations_iff]; intro v
    rw [perturbSeq_apply,
      ncard_neighborSet_eq_card_filter erratumFin6Graph _ fun _ _ ↦ erratumFin6Graph_adj]
    fin_cases v <;> decide
  have hnot_gr : ¬ IsGraphical D :=
    not_isGraphical_of_pair_sum_gt (u := 2) (v := 3) (A := {0}) (by decide) (by decide)
      (by decide) (by decide)
  have hno11 : ¬ ∃ vs : List (Fin 6), IsWitnessTrail erratumFin6Graph 11 0 0 vs :=
    fun ⟨vs, hvs⟩ ↦ hnot_gr (nonempty_realizations_iff_isGraphical.mp
      ⟨_, flipTrail_mem_realizations_of_isWitnessTrail hG hvs⟩)
  have hX0 : jmsX erratumFin6Graph 0 = {1, 2, 3} := by
    ext v; simp only [mem_jmsX_iff, erratumFin6Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX4 : jmsX erratumFin6Graph 4 = {2, 3, 5} := by
    ext v; simp only [mem_jmsX_iff, erratumFin6Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX5 : jmsX erratumFin6Graph 5 = {2, 3, 4} := by
    ext v; simp only [mem_jmsX_iff, erratumFin6Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hY0 : jmsY erratumFin6Graph 0 = ∅ := by
    ext y; simp only [mem_jmsY_iff, Finset.notMem_empty, iff_false, hX0]
    rw [jmsX_eq_filter erratumFin6Graph _ (fun _ _ ↦ erratumFin6Graph_adj) y]
    fin_cases y <;> decide
  have hK0 : jmsK erratumFin6Graph 0 = {1, 2, 3} := by
    ext v; simp only [mem_jmsK_iff, mem_jmsZ_iff, hY0, Finset.notMem_empty, false_and,
      exists_false, or_false, hX0]
  have hR00 : ∀ r : Fin 6, r ∈ jmsR erratumFin6Graph 0 0 ↔ r = 4 ∨ r = 5 := fun r ↦ by
    simp only [mem_jmsR_iff, mem_jmsS_iff, mem_jmsZ_iff, hX0, hY0, Finset.notMem_empty,
      false_and, exists_false, or_self]
    fin_cases r <;> decide
  refine ⟨inferInstance, D, erratumFin6Graph, hD, hG, rfl, hno11, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hK0]
  · rw [mem_refinedRi_iff]; exact ⟨(hR00 4).mpr (Or.inl rfl), by rw [hK0, hX4]; decide⟩
  · rw [mem_refinedRi_iff]; exact ⟨(hR00 5).mpr (Or.inr rfl), by rw [hK0, hX5]; decide⟩
  · rw [erratumFin6Graph_adj]; decide
  · simp [hY0]

private def caseOneFin7Graph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j : Fin 7 ↦
    ((i = 2 ∨ i = 3) ∧ i ≠ j ∧ j ≠ 4) ∨ (i = 4 ∧ j = 5)

private lemma caseOneFin7Graph_adj {u v : Fin 7} :
    caseOneFin7Graph.Adj u v ↔
      u ≠ v ∧ ((((u = 2 ∨ u = 3) ∧ u ≠ v ∧ v ≠ 4) ∨ (u = 4 ∧ v = 5)) ∨
        (((v = 2 ∨ v = 3) ∧ v ≠ u ∧ u ≠ 4) ∨ (v = 4 ∧ u = 5))) :=
  SimpleGraph.fromRel_adj _ u v

/-- Concrete Case I witness on `Fin 7`: `D = ![1, 1, 5, 5, 1, 3, 2] ∈ simpleRegion 7 18 5 1`,
`p = 0 ≠ q = 1`, `jmsK = {2, 3, 5}`, `jmsY = {4}`, `jmsZ = {5}`, `refinedRi ... 5 = {6}`, and
`refinedRN = {6}` is an independent set with `6 ∈ refinedRN` (`refinedRN` nonempty). -/
theorem refined_caseOne_fin7_witness :
    Nontrivial (Fin 7) ∧
      ∃ (D : Fin 7 → ℕ) (G : SimpleGraph (Fin 7)),
        D ∈ simpleRegion 7 18 5 1 ∧
        G ∈ realizations (perturbSeq D 0 1) ∧
        G.neighborSet 0 = G.neighborSet 1 ∧
        (¬ ∃ vs : List (Fin 7), IsWitnessTrail G 11 0 1 vs) ∧
        G.IsIndepSet (refinedRN G 0 1 : Set (Fin 7)) ∧
        (6 : Fin 7) ∈ refinedRi G 0 1 5 ∧
        (6 : Fin 7) ∈ refinedRN G 0 1 := by
  let D : Fin 7 → ℕ := ![1, 1, 5, 5, 1, 3, 2]
  have hD : D ∈ simpleRegion 7 18 5 1 := by
    rw [mem_simpleRegion_iff, isDegreeSeq_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> decide, ⟨9, by decide⟩⟩,
      fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hG : caseOneFin7Graph ∈ realizations (perturbSeq D 0 1) := by
    rw [mem_realizations_iff]; intro v
    rw [perturbSeq_apply,
      ncard_neighborSet_eq_card_filter caseOneFin7Graph _ fun _ _ ↦ caseOneFin7Graph_adj]
    fin_cases v <;> decide
  have hnb : caseOneFin7Graph.neighborSet 0 = caseOneFin7Graph.neighborSet 1 := by
    ext v; simp only [mem_neighborSet, caseOneFin7Graph_adj]; fin_cases v <;> decide
  have hnot_gr : ¬ IsGraphical D :=
    not_isGraphical_of_pair_sum_gt (u := 2) (v := 3) (A := {0, 1, 4}) (by decide) (by decide)
      (by decide) (by decide)
  have hno11 : ¬ ∃ vs : List (Fin 7), IsWitnessTrail caseOneFin7Graph 11 0 1 vs :=
    fun ⟨vs, hvs⟩ ↦ hnot_gr (nonempty_realizations_iff_isGraphical.mp
      ⟨_, flipTrail_mem_realizations_of_isWitnessTrail hG hvs⟩)
  have hX0 : jmsX caseOneFin7Graph 0 = {2, 3} := by
    ext v; simp only [mem_jmsX_iff, caseOneFin7Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX6 : jmsX caseOneFin7Graph 6 = {2, 3} := by
    ext v; simp only [mem_jmsX_iff, caseOneFin7Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hY0 : jmsY caseOneFin7Graph 0 = {4} := by
    ext y; simp only [mem_jmsY_iff, Finset.mem_singleton, hX0]
    rw [jmsX_eq_filter caseOneFin7Graph _ (fun _ _ ↦ caseOneFin7Graph_adj) y]
    fin_cases y <;> decide
  have hZ0 : jmsZ caseOneFin7Graph 0 = {5} := by
    ext z; simp only [mem_jmsZ_iff, hY0, Finset.mem_singleton, exists_eq_left,
      caseOneFin7Graph_adj, hX0, Finset.mem_insert]
    fin_cases z <;> decide
  have hK0 : jmsK caseOneFin7Graph 0 = {2, 3, 5} := by
    rw [jmsK_def, hX0, hZ0]; decide
  have hR01 : ∀ r : Fin 7, r ∈ jmsR caseOneFin7Graph 0 1 ↔ r = 6 := fun r ↦ by
    simp only [mem_jmsR_iff, mem_jmsS_iff, hX0, hY0, hZ0]
    fin_cases r <;> decide
  have h6Ri : (6 : Fin 7) ∈ refinedRi caseOneFin7Graph 0 1 5 := by
    rw [mem_refinedRi_iff]; exact ⟨(hR01 6).mpr rfl, by rw [hK0, hX6]; decide⟩
  have hRN_sub : ∀ r : Fin 7, r ∈ refinedRN caseOneFin7Graph 0 1 → r = 6 := fun r hr ↦
    (hR01 r).mp (refinedRN_subset_jmsR caseOneFin7Graph 0 1 hr)
  refine ⟨inferInstance, D, caseOneFin7Graph, hD, hG, hnb, hno11, ?_, h6Ri,
    refinedRi_subset_refinedRN caseOneFin7Graph 0 1 5 h6Ri⟩
  intro a ha b hb hne
  have ha6 : a = 6 := hRN_sub a ha
  have hb6 : b = 6 := hRN_sub b hb
  exact False.elim (hne (ha6.trans hb6.symm))

private def caseTwoFin8Graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j : Fin 8 ↦
    ((i = 2 ∨ i = 3) ∧ i ≠ j ∧ j ≠ 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 6 ∧ j = 7)

private lemma caseTwoFin8Graph_adj {u v : Fin 8} :
    caseTwoFin8Graph.Adj u v ↔
      u ≠ v ∧ ((((u = 2 ∨ u = 3) ∧ u ≠ v ∧ v ≠ 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 6 ∧ v = 7)) ∨
        (((v = 2 ∨ v = 3) ∧ v ≠ u ∧ u ≠ 4) ∨ (v = 4 ∧ u = 5) ∨ (v = 6 ∧ u = 7))) :=
  SimpleGraph.fromRel_adj _ u v

/-- Concrete Case II witness on `Fin 8`: `D = ![1, 1, 6, 6, 1, 3, 3, 3] ∈ simpleRegion 8 24 6 1`,
`p = 0 ≠ q = 1`, `5 ∈ jmsZ G 0`, `6, 7 ∈ refinedRi G 0 1 5`, `G.Adj 6 7`, and
`(jmsX G 5 ∩ jmsY G 0).card = 1`. -/
theorem refined_caseTwo_fin8_witness :
    Nontrivial (Fin 8) ∧
      ∃ (D : Fin 8 → ℕ) (G : SimpleGraph (Fin 8)),
        D ∈ simpleRegion 8 24 6 1 ∧
        G ∈ realizations (perturbSeq D 0 1) ∧
        G.neighborSet 0 = G.neighborSet 1 ∧
        (¬ ∃ vs : List (Fin 8), IsWitnessTrail G 11 0 1 vs) ∧
        (5 : Fin 8) ∈ jmsZ G 0 ∧
        (6 : Fin 8) ∈ refinedRi G 0 1 5 ∧
        (7 : Fin 8) ∈ refinedRi G 0 1 5 ∧
        G.Adj 6 7 ∧
        (jmsX G 5 ∩ jmsY G 0).card = 1 := by
  let D : Fin 8 → ℕ := ![1, 1, 6, 6, 1, 3, 3, 3]
  have hD : D ∈ simpleRegion 8 24 6 1 := by
    rw [mem_simpleRegion_iff, isDegreeSeq_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> decide, ⟨12, by decide⟩⟩,
      fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hG : caseTwoFin8Graph ∈ realizations (perturbSeq D 0 1) := by
    rw [mem_realizations_iff]; intro v
    rw [perturbSeq_apply,
      ncard_neighborSet_eq_card_filter caseTwoFin8Graph _ fun _ _ ↦ caseTwoFin8Graph_adj]
    fin_cases v <;> decide
  have hnb : caseTwoFin8Graph.neighborSet 0 = caseTwoFin8Graph.neighborSet 1 := by
    ext v; simp only [mem_neighborSet, caseTwoFin8Graph_adj]; fin_cases v <;> decide
  have hnot_gr : ¬ IsGraphical D :=
    not_isGraphical_of_pair_sum_gt (u := 2) (v := 3) (A := {0, 1, 4}) (by decide) (by decide)
      (by decide) (by decide)
  have hno11 : ¬ ∃ vs : List (Fin 8), IsWitnessTrail caseTwoFin8Graph 11 0 1 vs :=
    fun ⟨vs, hvs⟩ ↦ hnot_gr (nonempty_realizations_iff_isGraphical.mp
      ⟨_, flipTrail_mem_realizations_of_isWitnessTrail hG hvs⟩)
  have hX0 : jmsX caseTwoFin8Graph 0 = {2, 3} := by
    ext v; simp only [mem_jmsX_iff, caseTwoFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX6 : jmsX caseTwoFin8Graph 6 = {2, 3, 7} := by
    ext v; simp only [mem_jmsX_iff, caseTwoFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX7 : jmsX caseTwoFin8Graph 7 = {2, 3, 6} := by
    ext v; simp only [mem_jmsX_iff, caseTwoFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hY0 : jmsY caseTwoFin8Graph 0 = {4} := by
    ext y; simp only [mem_jmsY_iff, Finset.mem_singleton, hX0]
    rw [jmsX_eq_filter caseTwoFin8Graph _ (fun _ _ ↦ caseTwoFin8Graph_adj) y]
    fin_cases y <;> decide
  have hZ0 : jmsZ caseTwoFin8Graph 0 = {5} := by
    ext z; simp only [mem_jmsZ_iff, hY0, Finset.mem_singleton, exists_eq_left,
      caseTwoFin8Graph_adj, hX0, Finset.mem_insert]
    fin_cases z <;> decide
  have hK0 : jmsK caseTwoFin8Graph 0 = {2, 3, 5} := by
    rw [jmsK_def, hX0, hZ0]; decide
  have hR01 : ∀ r : Fin 8, r ∈ jmsR caseTwoFin8Graph 0 1 ↔ r = 6 ∨ r = 7 := fun r ↦ by
    simp only [mem_jmsR_iff, mem_jmsS_iff, hX0, hY0, hZ0]
    fin_cases r <;> decide
  have h5Z : (5 : Fin 8) ∈ jmsZ caseTwoFin8Graph 0 := by simp [hZ0]
  have h6Ri : (6 : Fin 8) ∈ refinedRi caseTwoFin8Graph 0 1 5 := by
    rw [mem_refinedRi_iff]; exact ⟨(hR01 6).mpr (Or.inl rfl), by rw [hK0, hX6]; decide⟩
  have h7Ri : (7 : Fin 8) ∈ refinedRi caseTwoFin8Graph 0 1 5 := by
    rw [mem_refinedRi_iff]; exact ⟨(hR01 7).mpr (Or.inr rfl), by rw [hK0, hX7]; decide⟩
  have h67 : caseTwoFin8Graph.Adj 6 7 := by rw [caseTwoFin8Graph_adj]; decide
  exact ⟨inferInstance, D, caseTwoFin8Graph, hD, hG, hnb, hno11, h5Z, h6Ri, h7Ri, h67,
    card_inter_jmsY_eq_one_of_adj_refinedRi_of_mem_jmsZ hnb hno11 h5Z h6Ri h7Ri h67⟩

end Witnesses

end Papers.arxiv_2511_13564

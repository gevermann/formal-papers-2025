module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.DagClosure
import Mathlib.Tactic.FunProp

/-!
# Polynomial-Time Verification of `Term.<` Rank Tables on Term DAGs

This module provides a polynomial-time checker `dagRankCheck` verifying that a witness list
`rank : List ℕ` represents the exact linear order `Term.<` on `evalDag nodes` for any well-formed
DAG `nodes`. This allows polynomial-time verification that honest-agent substitutions preserve
canonical XOR factor ordering without flattening DAGs to exponential-size term trees.

## Main definitions

* `Papers.arxiv_2506_24072.dagNodeLt`: compares two distinct DAG nodes under `Term.<` given a
  rank table for all strictly earlier nodes.
* `Papers.arxiv_2506_24072.dagRankCheck`: checks that `rank` is an exact `Term.<` rank table on
  `evalDag nodes`.
* `Papers.arxiv_2506_24072.canonicalDagRank`: constructs the exact `Term.<` rank table of a
  well-formed DAG.

## Main results

* `Papers.arxiv_2506_24072.dagRankCheck_sound`: if `DagWellFormed nodes` and
  `dagRankCheck nodes rank = true`, then `rank.getD a 0 < rank.getD b 0 ↔ evalDag[a] < evalDag[b]`
  for all `a, b < nodes.length`.
* `Papers.arxiv_2506_24072.dagRankCheck_canonical`: `canonicalDagRank nodes` passes
  `dagRankCheck`, has length `nodes.length`, and all entries `< nodes.length`.
* `Papers.arxiv_2506_24072.computableInPolyTime_dagRankCheck`: native multi-tape polynomial-time
  certificate for `dagRankCheck`.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM

private theorem list_getD_eq' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Lexicographic order on strictly increasing lists via minimum symmetric difference -/

/-- For two distinct strictly increasing lists `l₁ ≠ l₂` over a linear order,
`List.Lex (· < ·) l₁ l₂` holds iff the minimum element `m` of their symmetric difference either lies
in `l₁ \ l₂` with some larger element in `l₂`, or lies in `l₂ \ l₁` with every element of `l₁`
strictly smaller than `m`. -/
theorem lex_iff_min_symmDiff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ ≠ l₂ →
      (List.Lex (· < ·) l₁ l₂ ↔
        ∃ m ∈ l₁ ++ l₂,
          (m ∈ l₁ ↔ m ∉ l₂) ∧
          (∀ x ∈ l₁ ++ l₂, (x ∈ l₁ ↔ x ∉ l₂) → m ≤ x) ∧
          ((m ∈ l₁ ∧ ∃ x ∈ l₂, m < x) ∨ (m ∈ l₂ ∧ ∀ x ∈ l₁, x < m)))
  | [], [], _, _, hne => absurd rfl hne
  | [], b :: bs, _, _, _ => by
    constructor
    · intro _
      refine ⟨b, by simp, by simp, fun x hx _ => ?_, Or.inr ⟨List.mem_cons_self, by simp⟩⟩
      simp only [List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | hxb
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp ‹_›).1 x hxb)
    · intro _; exact .nil
  | a :: as, [], _, _, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨m, hm, _, hmin, ⟨_, x, hx, _⟩ | ⟨hm2, _⟩⟩
      · cases hx
      · cases hm2
  | a :: as, b :: bs, hp1, hp2, hne => by
    rcases List.pairwise_cons.mp hp1 with ⟨ha, has⟩
    rcases List.pairwise_cons.mp hp2 with ⟨hb, hbs⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · have ha_not2 : a ∉ b :: bs := fun hmem => by
        rcases List.mem_cons.mp hmem with rfl | hbs'
        · exact lt_irrefl _ hab
        · exact lt_asymm hab (hb a hbs')
      constructor
      · intro _
        refine ⟨a, by simp, by simp [ha_not2], ?_,
          Or.inl ⟨List.mem_cons_self, b, List.mem_cons_self, hab⟩⟩
        intro x hx _
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hxa) | (rfl | hxb)
        · exact le_rfl
        · exact le_of_lt (ha x hxa)
        · exact le_of_lt hab
        · exact le_of_lt (lt_trans hab (hb x hxb))
      · intro _; exact .rel hab
    · have hne' : as ≠ bs := fun h => hne (by rw [h])
      have hiff : List.Lex (· < ·) (a :: as) (a :: bs) ↔ List.Lex (· < ·) as bs := by
        constructor
        · intro h
          cases h with
          | rel hlt => exact absurd hlt (lt_irrefl a)
          | cons htail => exact htail
        · exact .cons
      rw [hiff, lex_iff_min_symmDiff has hbs hne']
      have ha_not_as : a ∉ as := fun h => lt_irrefl a (ha a h)
      have ha_not_bs : a ∉ bs := fun h => lt_irrefl a (hb a h)
      constructor
      · rintro ⟨m, hm, hdiff, hmin, hside⟩
        have hma : a < m := by
          rcases List.mem_append.mp hm with h1 | h2
          · exact ha m h1
          · exact hb m h2
        refine ⟨m, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        · simp only [List.mem_cons, ne_of_gt hma, false_or]; exact hdiff
        · intro x hx hxd
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with (rfl | hxa) | (rfl | hxb)
          · exfalso; exact (hxd.mp List.mem_cons_self) List.mem_cons_self
          · refine hmin x (List.mem_append_left _ hxa) ?_
            have hxne : x ≠ a := ne_of_gt (ha x hxa)
            simpa [List.mem_cons, hxne] using hxd
          · exfalso; exact (hxd.mp List.mem_cons_self) List.mem_cons_self
          · refine hmin x (List.mem_append_right _ hxb) ?_
            have hxne : x ≠ a := ne_of_gt (hb x hxb)
            simpa [List.mem_cons, hxne] using hxd
        · rcases hside with ⟨hm1, x, hx2, hmx⟩ | ⟨hm2, hall1⟩
          · exact Or.inl ⟨List.mem_cons_of_mem _ hm1, x, List.mem_cons_of_mem _ hx2, hmx⟩
          · refine Or.inr ⟨List.mem_cons_of_mem _ hm2, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxa
            · exact hma
            · exact hall1 x hxa
      · rintro ⟨m, hm, hdiff, hmin, hside⟩
        have hne_ma : m ≠ a := fun h => by
          subst h; exact (hdiff.mp List.mem_cons_self) List.mem_cons_self
        have hm' : m ∈ as ++ bs := by
          simp only [List.mem_append, List.mem_cons, hne_ma, false_or] at hm ⊢
          exact hm
        have hdiff' : m ∈ as ↔ m ∉ bs := by
          simpa [List.mem_cons, hne_ma] using hdiff
        have hma : a < m := by
          rcases List.mem_append.mp hm' with h1 | h2
          · exact ha m h1
          · exact hb m h2
        refine ⟨m, hm', hdiff', ?_, ?_⟩
        · intro x hx hxd
          have hxa : a < x := by
            rcases List.mem_append.mp hx with h1 | h2
            · exact ha x h1
            · exact hb x h2
          refine hmin x ?_ (by simpa [List.mem_cons, ne_of_gt hxa] using hxd)
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        · rcases hside with ⟨hm1, x, hx2, hmx⟩ | ⟨hm2, hall1⟩
          · rcases List.mem_cons.mp hm1 with rfl | hm1'
            · exact absurd rfl hne_ma
            · rcases List.mem_cons.mp hx2 with rfl | hx2'
              · exact absurd (lt_trans hma hmx) (lt_irrefl _)
              · exact Or.inl ⟨hm1', x, hx2', hmx⟩
          · rcases List.mem_cons.mp hm2 with rfl | hm2'
            · exact absurd rfl hne_ma
            · exact Or.inr ⟨hm2', fun x hx => hall1 x (List.mem_cons_of_mem _ hx)⟩
    · have hb_not1 : b ∉ a :: as := fun hmem => by
        rcases List.mem_cons.mp hmem with rfl | has'
        · exact lt_irrefl _ hba
        · exact lt_asymm hba (ha b has')
      constructor
      · intro h
        cases h with
        | rel hlt => exact absurd hlt (lt_asymm hba)
        | cons _ => exact absurd rfl (ne_of_lt hba)
      · rintro ⟨m, hm, hdiff, hmin, hside⟩
        have hmb : m ≤ b := hmin b (List.mem_append_right _ List.mem_cons_self) (by simp [hb_not1])
        have hbm : b ≤ m := by
          simp only [List.mem_append, List.mem_cons] at hm
          rcases hm with (rfl | hma) | (rfl | hmb')
          · exact le_of_lt hba
          · exact le_of_lt (lt_trans hba (ha m hma))
          · exact le_rfl
          · exact le_of_lt (hb m hmb')
        have hmeq : m = b := le_antisymm hmb hbm
        subst hmeq
        rcases hside with ⟨hm1, _⟩ | ⟨_, hall1⟩
        · exact False.elim (hb_not1 hm1)
        · exact False.elim (lt_asymm hba (hall1 a List.mem_cons_self))

/-! ### Polynomial-time rank-table comparator and checker -/

/-- Compare two distinct DAG nodes `a` and `b` under `Term.<` using a rank table `rank` for all
proper subterms. -/
@[expose] def dagNodeLt (nodes : List DagNode) (rank : List ℕ) (a b : ℕ) : Bool :=
  let na := nodes.getD a defaultDagNode
  let nb := nodes.getD b defaultDagNode
  if decide (na.tag ≠ nb.tag) then
    decide (na.tag < nb.tag)
  else if decide (na.tag = 0) || decide (na.tag = 1) then
    decide (na.arg1 < nb.arg1)
  else if decide (na.tag = 2) then
    decide (rank.getD na.arg1 0 < rank.getD nb.arg1 0)
  else if decide (na.tag = 3) || decide (na.tag = 4) || decide (na.tag = 5) then
    decide (rank.getD na.arg1 0 < rank.getD nb.arg1 0) ||
    (decide (na.arg1 = nb.arg1) && decide (rank.getD na.arg2 0 < rank.getD nb.arg2 0))
  else
    let both := na.factors ++ nb.factors
    both.any (fun m =>
      let inA := na.factors.contains m
      let inB := nb.factors.contains m
      decide (inA ≠ inB) &&
      both.all (fun x =>
        decide (na.factors.contains x = nb.factors.contains x) ||
        decide (rank.getD m 0 < rank.getD x 0) || decide (rank.getD m 0 = rank.getD x 0)) &&
      ((inA && nb.factors.any (fun x => decide (rank.getD m 0 < rank.getD x 0))) ||
       (inB && na.factors.all (fun x => decide (rank.getD x 0 < rank.getD m 0)))))

/-- Check that `rank` is an exact total-order rank table for `evalDag nodes` under `Term.<`. -/
@[expose] def dagRankCheck (nodes : List DagNode) (rank : List ℕ) : Bool :=
  decide (rank.length = nodes.length) &&
  (List.range nodes.length).all (fun a =>
    (List.range nodes.length).all (fun b =>
      decide (a = b) ||
      (decide (rank.getD a 0 ≠ rank.getD b 0) &&
       decide (decide (rank.getD a 0 < rank.getD b 0) = dagNodeLt nodes rank a b))))

/-! ### Soundness and canonical construction -/

private theorem dagNodeLt_iff_lt {nodes : List DagNode} (hwf : DagWellFormed nodes)
    (rank : List ℕ) {a b : ℕ} (ha : a < nodes.length) (hb : b < nodes.length) (hab : a ≠ b)
    (hsub : ∀ c < max a b, ∀ d < max a b,
      (hcl : c < nodes.length) → (hdl : d < nodes.length) →
      (rank.getD c 0 < rank.getD d 0 ↔
        (evalDag nodes)[c]'(by rw [evalDag_length]; exact hcl) <
        (evalDag nodes)[d]'(by rw [evalDag_length]; exact hdl))) :
    dagNodeLt nodes rank a b = true ↔
      (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) <
      (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) := by
  have hsub_le : ∀ c < max a b, ∀ d < max a b,
      (hcl : c < nodes.length) → (hdl : d < nodes.length) →
      (rank.getD c 0 < rank.getD d 0 ∨ rank.getD c 0 = rank.getD d 0 ↔
        (evalDag nodes)[c]'(by rw [evalDag_length]; exact hcl) ≤
        (evalDag nodes)[d]'(by rw [evalDag_length]; exact hdl)) := by
    intro c hc d hd hcl hdl
    have hlt := hsub c hc d hd hcl hdl
    have hgt := hsub d hd c hc hdl hcl
    constructor
    · rintro (h | h)
      · exact le_of_lt (hlt.mp h)
      · exact le_of_not_gt (fun hlt' => by have := hgt.mpr hlt'; omega)
    · intro hle
      rcases lt_or_eq_of_le hle with hlt' | heq
      · exact Or.inl (hlt.mpr hlt')
      · right
        have h1 : ¬ (rank.getD c 0 < rank.getD d 0) := fun h => by
          have := hlt.mp h; rw [heq] at this; exact lt_irrefl _ this
        have h2 : ¬ (rank.getD d 0 < rank.getD c 0) := fun h => by
          have := hgt.mp h; rw [heq] at this; exact lt_irrefl _ this
        omega
  have hct_a := evalDag_ctorTag hwf ha
  have hct_b := evalDag_ctorTag hwf hb
  have htag_a_le := dagWellFormed_tag_le hwf ha
  unfold dagNodeLt
  dsimp only
  rw [list_getD_eq' nodes defaultDagNode ha, list_getD_eq' nodes defaultDagNode hb]
  by_cases htag_ne : nodes[a].tag ≠ nodes[b].tag
  · have hcond : (decide (nodes[a].tag ≠ nodes[b].tag)) = true := by simp [htag_ne]
    rw [hcond]
    simp only [↓reduceIte, decide_eq_true_eq]
    rw [← hct_a, ← hct_b] at htag_ne ⊢
    exact (Term.lt_iff_ctorTag_lt htag_ne).symm
  · push Not at htag_ne
    have hcond : (decide (nodes[a].tag ≠ nodes[b].tag)) = false := by simp [htag_ne]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcases : nodes[a].tag = 0 ∨ nodes[a].tag = 1 ∨ nodes[a].tag = 2 ∨
        nodes[a].tag = 3 ∨ nodes[a].tag = 4 ∨ nodes[a].tag = 5 ∨ nodes[a].tag = 6 := by omega
    rcases hcases with ht | ht | ht | ht | ht | ht | ht
    · have htb : nodes[b].tag = 0 := htag_ne.symm.trans ht
      simp only [ht, decide_true, Bool.true_or, ↓reduceIte, decide_eq_true_eq]
      rw [evalDag_getElem_eq_var ha ht, evalDag_getElem_eq_var hb htb, Term.var_lt_var_iff]
    · have htb : nodes[b].tag = 1 := htag_ne.symm.trans ht
      simp only [ht, decide_true, Bool.or_true, ↓reduceIte, decide_eq_true_eq]
      rw [evalDag_getElem_eq_name ha ht, evalDag_getElem_eq_name hb htb, Term.name_lt_name_iff]
    · have htb : nodes[b].tag = 2 := htag_ne.symm.trans ht
      simp only [ht, Nat.reduceEqDiff, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      rcases evalDag_getElem_eq_pk hwf ha ht with ⟨h1a, ht1a, heqa⟩
      rcases evalDag_getElem_eq_pk hwf hb htb with ⟨h1b, ht1b, heqb⟩
      rw [heqa, heqb, Term.pk_lt_pk_iff]
      have h1al : nodes[a].arg1 < nodes.length := lt_trans h1a ha
      have h1bl : nodes[b].arg1 < nodes.length := lt_trans h1b hb
      rw [hsub _ (lt_of_lt_of_le h1a (le_max_left a b)) _ (lt_of_lt_of_le h1b (le_max_right a b))
        h1al h1bl, evalDag_getElem_eq_name h1al ht1a, evalDag_getElem_eq_name h1bl ht1b,
        Term.name_lt_name_iff]
    · have htb : nodes[b].tag = 3 := htag_ne.symm.trans ht
      simp only [ht, Nat.reduceEqDiff, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        decide_true, Bool.true_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases evalDag_getElem_eq_pair hwf ha ht with ⟨h1a, h2a, heqa⟩
      rcases evalDag_getElem_eq_pair hwf hb htb with ⟨h1b, h2b, heqb⟩
      rw [heqa, heqb, Term.pair_lt_pair_iff]
      have h1al : nodes[a].arg1 < nodes.length := lt_trans h1a ha
      have h2al : nodes[a].arg2 < nodes.length := lt_trans h2a ha
      have h1bl : nodes[b].arg1 < nodes.length := lt_trans h1b hb
      have h2bl : nodes[b].arg2 < nodes.length := lt_trans h2b hb
      rw [hsub _ (lt_of_lt_of_le h1a (le_max_left a b)) _ (lt_of_lt_of_le h1b (le_max_right a b))
        h1al h1bl,
        hsub _ (lt_of_lt_of_le h2a (le_max_left a b)) _ (lt_of_lt_of_le h2b (le_max_right a b))
        h2al h2bl]
      have hinj : nodes[a].arg1 = nodes[b].arg1 ↔
          (evalDag nodes)[nodes[a].arg1]'(by rw [evalDag_length]; exact h1al) =
          (evalDag nodes)[nodes[b].arg1]'(by rw [evalDag_length]; exact h1bl) := by
        constructor
        · intro h; simp [h]
        · intro h
          exact (evalDag_nodup hwf).getElem_inj_iff.mp h
      rw [hinj]
    · have htb : nodes[b].tag = 4 := htag_ne.symm.trans ht
      simp only [ht, Nat.reduceEqDiff, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        decide_true, Bool.false_or, Bool.true_or, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      rcases evalDag_getElem_eq_senc hwf ha ht with ⟨h1a, h2a, heqa⟩
      rcases evalDag_getElem_eq_senc hwf hb htb with ⟨h1b, h2b, heqb⟩
      rw [heqa, heqb, Term.senc_lt_senc_iff]
      have h1al : nodes[a].arg1 < nodes.length := lt_trans h1a ha
      have h2al : nodes[a].arg2 < nodes.length := lt_trans h2a ha
      have h1bl : nodes[b].arg1 < nodes.length := lt_trans h1b hb
      have h2bl : nodes[b].arg2 < nodes.length := lt_trans h2b hb
      rw [hsub _ (lt_of_lt_of_le h1a (le_max_left a b)) _ (lt_of_lt_of_le h1b (le_max_right a b))
        h1al h1bl,
        hsub _ (lt_of_lt_of_le h2a (le_max_left a b)) _ (lt_of_lt_of_le h2b (le_max_right a b))
        h2al h2bl]
      have hinj : nodes[a].arg1 = nodes[b].arg1 ↔
          (evalDag nodes)[nodes[a].arg1]'(by rw [evalDag_length]; exact h1al) =
          (evalDag nodes)[nodes[b].arg1]'(by rw [evalDag_length]; exact h1bl) := by
        constructor
        · intro h; simp [h]
        · intro h
          exact (evalDag_nodup hwf).getElem_inj_iff.mp h
      rw [hinj]
    · have htb : nodes[b].tag = 5 := htag_ne.symm.trans ht
      simp only [ht, Nat.reduceEqDiff, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        decide_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases evalDag_getElem_eq_aenc hwf ha ht with ⟨h1a, h2a, ht2a, hka, htka, heqa⟩
      rcases evalDag_getElem_eq_aenc hwf hb htb with ⟨h1b, h2b, ht2b, hkb, htkb, heqb⟩
      rw [heqa, heqb, Term.aenc_lt_aenc_iff]
      have h1al : nodes[a].arg1 < nodes.length := lt_trans h1a ha
      have h2al : nodes[a].arg2 < nodes.length := lt_trans h2a ha
      have h1bl : nodes[b].arg1 < nodes.length := lt_trans h1b hb
      have h2bl : nodes[b].arg2 < nodes.length := lt_trans h2b hb
      rcases evalDag_getElem_eq_pk hwf h2al ht2a with ⟨_, _, hpk_a⟩
      rcases evalDag_getElem_eq_pk hwf h2bl ht2b with ⟨_, _, hpk_b⟩
      rw [hsub _ (lt_of_lt_of_le h1a (le_max_left a b)) _ (lt_of_lt_of_le h1b (le_max_right a b))
        h1al h1bl,
        hsub _ (lt_of_lt_of_le h2a (le_max_left a b)) _ (lt_of_lt_of_le h2b (le_max_right a b))
        h2al h2bl, hpk_a, hpk_b, Term.pk_lt_pk_iff]
      have hinj : nodes[a].arg1 = nodes[b].arg1 ↔
          (evalDag nodes)[nodes[a].arg1]'(by rw [evalDag_length]; exact h1al) =
          (evalDag nodes)[nodes[b].arg1]'(by rw [evalDag_length]; exact h1bl) := by
        constructor
        · intro h; simp [h]
        · intro h
          exact (evalDag_nodup hwf).getElem_inj_iff.mp h
      rw [hinj]
    · have htb : nodes[b].tag = 6 := htag_ne.symm.trans ht
      simp only [ht, Nat.reduceEqDiff, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hxa := evalDag_getElem_eq_xor hwf ha ht
      have hxb := evalDag_getElem_eq_xor hwf hb htb
      have hnorm_a := isNormalized_evalDag hwf ha
      have hnorm_b := isNormalized_evalDag hwf hb
      have hta_xor : ∃ ts₁, (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) = .xor ts₁ := by
        cases he : (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) with
        | xor ts₁ => exact ⟨ts₁, rfl⟩
        | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
          rw [he] at hct_a; simp at hct_a; omega
      have htb_xor : ∃ ts₂, (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) = .xor ts₂ := by
        cases he : (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) with
        | xor ts₂ => exact ⟨ts₂, rfl⟩
        | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
          rw [he] at hct_b; simp at hct_b; omega
      rcases hta_xor with ⟨ts₁, hts₁⟩
      rcases htb_xor with ⟨ts₂, hts₂⟩
      rw [hts₁, hts₂, Term.xor_lt_xor_iff]
      have hsp₁ := Term.isNormalized_xor_spec (hts₁ ▸ hnorm_a)
      have hsp₂ := Term.isNormalized_xor_spec (hts₂ ▸ hnorm_b)
      have hsf₁ := ((evalDag_injective_and_xor hwf).2 a ha ht).2
      have hsf₂ := ((evalDag_injective_and_xor hwf).2 b hb htb).2
      rw [hts₁] at hsf₁; rw [hts₂] at hsf₂
      have hmem₁ : ∀ t, t ∈ ts₁ ↔ ∃ f ∈ nodes[a].factors, (evalDag nodes).getD f (.name 0) = t := by
        intro t
        rw [← List.mem_toFinset, ← hsp₁.2.2.2, hsf₁, List.mem_toFinset, List.mem_map]
      have hmem₂ : ∀ t, t ∈ ts₂ ↔ ∃ f ∈ nodes[b].factors, (evalDag nodes).getD f (.name 0) = t := by
        intro t
        rw [← List.mem_toFinset, ← hsp₂.2.2.2, hsf₂, List.mem_toFinset, List.mem_map]
      have hne_ts : ts₁ ≠ ts₂ := fun h => by
        have heq : (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) =
            (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) := by rw [hts₁, hts₂, h]
        exact hab ((evalDag_nodup hwf).getElem_inj_iff.mp heq)
      rw [lex_iff_min_symmDiff (Term.isNormalized_xor_pairwise (hts₁ ▸ hnorm_a))
        (Term.isNormalized_xor_pairwise (hts₂ ▸ hnorm_b)) hne_ts]
      have hf_lt : ∀ f ∈ nodes[a].factors ++ nodes[b].factors, f < max a b ∧ f < nodes.length := by
        intro f hf
        rcases List.mem_append.mp hf with hfa | hfb
        · have h1 := (hxa.2.2.1 f hfa).1
          exact ⟨lt_of_lt_of_le h1 (le_max_left a b), lt_trans h1 ha⟩
        · have h1 := (hxb.2.2.1 f hfb).1
          exact ⟨lt_of_lt_of_le h1 (le_max_right a b), lt_trans h1 hb⟩
      have hin_a : ∀ f ∈ nodes[a].factors ++ nodes[b].factors,
          (evalDag nodes).getD f (.name 0) ∈ ts₁ ↔ f ∈ nodes[a].factors := by
        intro f hf
        rw [hmem₁]
        constructor
        · rintro ⟨g, hga, hgeq⟩
          have hfl := (hf_lt f hf).2
          have hgl := lt_trans (hxa.2.2.1 g hga).1 ha
          rw [evalDag_getD_eq_getElem nodes hgl, evalDag_getD_eq_getElem nodes hfl] at hgeq
          have : g = f := (evalDag_nodup hwf).getElem_inj_iff.mp hgeq
          subst this; exact hga
        · intro hfa; exact ⟨f, hfa, rfl⟩
      have hin_b : ∀ f ∈ nodes[a].factors ++ nodes[b].factors,
          (evalDag nodes).getD f (.name 0) ∈ ts₂ ↔ f ∈ nodes[b].factors := by
        intro f hf
        rw [hmem₂]
        constructor
        · rintro ⟨g, hgb, hgeq⟩
          have hfl := (hf_lt f hf).2
          have hgl := lt_trans (hxb.2.2.1 g hgb).1 hb
          rw [evalDag_getD_eq_getElem nodes hgl, evalDag_getD_eq_getElem nodes hfl] at hgeq
          have : g = f := (evalDag_nodup hwf).getElem_inj_iff.mp hgeq
          subst this; exact hgb
        · intro hfb; exact ⟨f, hfb, rfl⟩
      simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, List.contains_iff_mem]
      constructor
      · rintro ⟨m, hm, ⟨hdiff, hmin⟩, hside⟩
        have hm_lt := hf_lt m hm
        have hmt_mem : (evalDag nodes).getD m (.name 0) ∈ ts₁ ++ ts₂ := by
          rcases List.mem_append.mp hm with hma | hmb
          · exact List.mem_append_left _ ((hin_a m hm).mpr hma)
          · exact List.mem_append_right _ ((hin_b m hm).mpr hmb)
        refine ⟨(evalDag nodes).getD m (.name 0), hmt_mem, ?_, ?_, ?_⟩
        · rw [hin_a m hm, hin_b m hm]
          cases ha' : nodes[a].factors.contains m <;> cases hb' : nodes[b].factors.contains m
          · rw [ha', hb'] at hdiff; exact absurd rfl hdiff
          · simp [List.contains_iff_mem.mp hb', show m ∉ nodes[a].factors by
              intro h; have := List.contains_iff_mem.mpr h; rw [ha'] at this; cases this]
          · simp [List.contains_iff_mem.mp ha', show m ∉ nodes[b].factors by
              intro h; have := List.contains_iff_mem.mpr h; rw [hb'] at this; cases this]
          · rw [ha', hb'] at hdiff; exact absurd rfl hdiff
        · intro t ht htd
          have htex : ∃ x ∈ nodes[a].factors ++ nodes[b].factors,
              (evalDag nodes).getD x (.name 0) = t := by
            rcases List.mem_append.mp ht with ht1 | ht2
            · rcases (hmem₁ t).mp ht1 with ⟨x, hxa', rfl⟩
              exact ⟨x, List.mem_append_left _ hxa', rfl⟩
            · rcases (hmem₂ t).mp ht2 with ⟨x, hxb', rfl⟩
              exact ⟨x, List.mem_append_right _ hxb', rfl⟩
          rcases htex with ⟨x, hx, rfl⟩
          have hx_lt := hf_lt x hx
          have hxd : (nodes[a].factors.contains x = nodes[b].factors.contains x) → False := by
            intro heq
            rw [hin_a x hx, hin_b x hx] at htd
            cases ha' : nodes[a].factors.contains x <;> cases hb' : nodes[b].factors.contains x
            · have h1 : x ∉ nodes[a].factors := fun h => by
                have := List.contains_iff_mem.mpr h; rw [ha'] at this; cases this
              have h2 : x ∉ nodes[b].factors := fun h => by
                have := List.contains_iff_mem.mpr h; rw [hb'] at this; cases this
              exact h1 (htd.mpr h2)
            · rw [ha', hb'] at heq; cases heq
            · rw [ha', hb'] at heq; cases heq
            · exact (htd.mp (List.contains_iff_mem.mp ha')) (List.contains_iff_mem.mp hb')
          have hord := hmin x hx
          rcases hord with (heq | hlt) | heq
          · exact absurd (by simpa [List.contains_iff_mem] using heq) hxd
          · rw [evalDag_getD_eq_getElem nodes hm_lt.2, evalDag_getD_eq_getElem nodes hx_lt.2]
            exact (hsub_le m hm_lt.1 x hx_lt.1 hm_lt.2 hx_lt.2).mp (Or.inl hlt)
          · rw [evalDag_getD_eq_getElem nodes hm_lt.2, evalDag_getD_eq_getElem nodes hx_lt.2]
            exact (hsub_le m hm_lt.1 x hx_lt.1 hm_lt.2 hx_lt.2).mp (Or.inr heq)
        · rcases hside with ⟨hma, x, hxb', hmx⟩ | ⟨hmb, hall⟩
          · have hx_lt := hf_lt x (List.mem_append_right _ hxb')
            refine Or.inl ⟨(hin_a m hm).mpr hma, (evalDag nodes).getD x (.name 0),
              (hin_b x (List.mem_append_right _ hxb')).mpr hxb', ?_⟩
            rw [evalDag_getD_eq_getElem nodes hm_lt.2, evalDag_getD_eq_getElem nodes hx_lt.2]
            exact (hsub m hm_lt.1 x hx_lt.1 hm_lt.2 hx_lt.2).mp hmx
          · refine Or.inr ⟨(hin_b m hm).mpr hmb, fun t ht => ?_⟩
            rcases (hmem₁ t).mp ht with ⟨x, hxa', rfl⟩
            have hx_lt := hf_lt x (List.mem_append_left _ hxa')
            rw [evalDag_getD_eq_getElem nodes hx_lt.2, evalDag_getD_eq_getElem nodes hm_lt.2]
            exact (hsub x hx_lt.1 m hm_lt.1 hx_lt.2 hm_lt.2).mp (hall x hxa')
      · rintro ⟨t, ht, hdiff, hmin, hside⟩
        have htex : ∃ m ∈ nodes[a].factors ++ nodes[b].factors,
            (evalDag nodes).getD m (.name 0) = t := by
          rcases List.mem_append.mp ht with ht1 | ht2
          · rcases (hmem₁ t).mp ht1 with ⟨m, hma, rfl⟩
            exact ⟨m, List.mem_append_left _ hma, rfl⟩
          · rcases (hmem₂ t).mp ht2 with ⟨m, hmb, rfl⟩
            exact ⟨m, List.mem_append_right _ hmb, rfl⟩
        rcases htex with ⟨m, hm, rfl⟩
        have hm_lt := hf_lt m hm
        rw [hin_a m hm, hin_b m hm] at hdiff
        refine ⟨m, hm, ⟨?_, ?_⟩, ?_⟩
        · intro heq
          cases ha' : nodes[a].factors.contains m <;> cases hb' : nodes[b].factors.contains m
          · have h1 : m ∉ nodes[a].factors := fun h => by
              have := List.contains_iff_mem.mpr h; rw [ha'] at this; cases this
            have h2 : m ∉ nodes[b].factors := fun h => by
              have := List.contains_iff_mem.mpr h; rw [hb'] at this; cases this
            exact h1 (hdiff.mpr h2)
          · rw [ha', hb'] at heq; cases heq
          · rw [ha', hb'] at heq; cases heq
          · exact (hdiff.mp (List.contains_iff_mem.mp ha')) (List.contains_iff_mem.mp hb')
        · intro x hx
          by_cases h1 : x ∈ nodes[a].factors <;> by_cases h2 : x ∈ nodes[b].factors
          · left; left; simp [h1, h2]
          · have hx_lt := hf_lt x hx
            have hle : (evalDag nodes)[m]'(by rw [evalDag_length]; exact hm_lt.2) ≤
                (evalDag nodes)[x]'(by rw [evalDag_length]; exact hx_lt.2) := by
              rw [← evalDag_getD_eq_getElem nodes hm_lt.2, ← evalDag_getD_eq_getElem nodes hx_lt.2]
              exact hmin _ (List.mem_append_left _ ((hin_a x hx).mpr h1))
                (by rw [hin_a x hx, hin_b x hx]; simp [h1, h2])
            rcases (hsub_le m hm_lt.1 x hx_lt.1 hm_lt.2 hx_lt.2).mpr hle with hlt | heq
            · exact Or.inl (Or.inr hlt)
            · exact Or.inr heq
          · have hx_lt := hf_lt x hx
            have hle : (evalDag nodes)[m]'(by rw [evalDag_length]; exact hm_lt.2) ≤
                (evalDag nodes)[x]'(by rw [evalDag_length]; exact hx_lt.2) := by
              rw [← evalDag_getD_eq_getElem nodes hm_lt.2, ← evalDag_getD_eq_getElem nodes hx_lt.2]
              exact hmin _ (List.mem_append_right _ ((hin_b x hx).mpr h2))
                (by rw [hin_a x hx, hin_b x hx]; simp [h1, h2])
            rcases (hsub_le m hm_lt.1 x hx_lt.1 hm_lt.2 hx_lt.2).mpr hle with hlt | heq
            · exact Or.inl (Or.inr hlt)
            · exact Or.inr heq
          · left; left; simp [h1, h2]
        · rcases hside with ⟨hm1, u, hu2, hmu⟩ | ⟨hm2, hall⟩
          · rcases (hmem₂ u).mp hu2 with ⟨x, hxb', rfl⟩
            have hx_lt := hf_lt x (List.mem_append_right _ hxb')
            rw [evalDag_getD_eq_getElem nodes hm_lt.2, evalDag_getD_eq_getElem nodes hx_lt.2] at hmu
            exact Or.inl ⟨(hin_a m hm).mp hm1, x, hxb',
              (hsub m hm_lt.1 x hx_lt.1 hm_lt.2 hx_lt.2).mpr hmu⟩
          · refine Or.inr ⟨(hin_b m hm).mp hm2, fun x hxa' => ?_⟩
            have hx_lt := hf_lt x (List.mem_append_left _ hxa')
            have hlt := hall _ ((hin_a x (List.mem_append_left _ hxa')).mpr hxa')
            rw [evalDag_getD_eq_getElem nodes hx_lt.2, evalDag_getD_eq_getElem nodes hm_lt.2] at hlt
            exact (hsub x hx_lt.1 m hm_lt.1 hx_lt.2 hm_lt.2).mpr hlt

/-- **Soundness of `dagRankCheck`**: if `DagWellFormed nodes` and `dagRankCheck nodes rank = true`,
then `rank` encodes the exact strict linear order `Term.<` on `evalDag nodes`. -/
theorem dagRankCheck_sound {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {rank : List ℕ} (hchk : dagRankCheck nodes rank = true) :
    rank.length = nodes.length ∧
    ∀ a b, (ha : a < nodes.length) → (hb : b < nodes.length) →
      (rank.getD a 0 < rank.getD b 0 ↔
        (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) <
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb)) := by
  simp only [dagRankCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hchk
  refine ⟨hchk.1, ?_⟩
  suffices h : ∀ M a b, a < M → b < M →
      (ha : a < nodes.length) → (hb : b < nodes.length) →
      (rank.getD a 0 < rank.getD b 0 ↔
        (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) <
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb)) from
    fun a b ha hb => h nodes.length a b ha hb ha hb
  intro M
  induction M with
  | zero => intro a _ ha; omega
  | succ M ih =>
    intro a b haM hbM ha hb
    by_cases hab : a = b
    · subst hab; simp
    · rcases hchk.2 a ha b hb with rfl | ⟨_, heq⟩
      · exact absurd rfl hab
      · have hsub : ∀ c < max a b, ∀ d < max a b,
            (hc : c < nodes.length) → (hd : d < nodes.length) →
            (rank.getD c 0 < rank.getD d 0 ↔
              (evalDag nodes)[c]'(by rw [evalDag_length]; exact hc) <
              (evalDag nodes)[d]'(by rw [evalDag_length]; exact hd)) :=
          fun c hc d hd hcl hdl => ih c d (by omega) (by omega) hcl hdl
        have hlt := dagNodeLt_iff_lt hwf rank ha hb hab hsub
        rw [← decide_eq_true_eq (p := rank.getD a 0 < rank.getD b 0), heq, hlt]

/-- Canonical `Term.<` rank table for a well-formed DAG `nodes`. -/
def canonicalDagRank (nodes : List DagNode) : List ℕ :=
  let sorted := (evalDag nodes).toFinset.sort (· ≤ ·)
  (evalDag nodes).map (fun t => sorted.idxOf t)

/-- `canonicalDagRank nodes` satisfies `dagRankCheck`, has length `nodes.length`, and every entry is
strictly bounded by `nodes.length`. -/
theorem dagRankCheck_canonical {nodes : List DagNode} (hwf : DagWellFormed nodes) :
    dagRankCheck nodes (canonicalDagRank nodes) = true ∧
    (canonicalDagRank nodes).length = nodes.length ∧
    ∀ x ∈ canonicalDagRank nodes, x < nodes.length := by
  let sorted := (evalDag nodes).toFinset.sort (· ≤ ·)
  have hS_nd : sorted.Nodup := Finset.sort_nodup _ _
  have hS_pw : sorted.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (evalDag nodes).toFinset (· ≤ ·)
    exact List.Pairwise.imp_of_mem (fun {x y} _ _ hxy => lt_of_le_of_ne hxy.1 hxy.2)
      (List.Pairwise.and hle hS_nd)
  have hS_len : sorted.length = nodes.length := by
    rw [Finset.length_sort, List.toFinset_card_of_nodup (evalDag_nodup hwf), evalDag_length]
  have hlen : (canonicalDagRank nodes).length = nodes.length := by
    simp [canonicalDagRank, evalDag_length]
  have hget : ∀ a (ha : a < nodes.length),
      (canonicalDagRank nodes).getD a 0 =
        sorted.idxOf ((evalDag nodes)[a]'(by rw [evalDag_length]; exact ha)) := by
    intro a ha
    rw [list_getD_eq' _ _ (by rw [hlen]; exact ha)]
    simp [canonicalDagRank, sorted]
  have hlt_iff : ∀ a b (ha : a < nodes.length) (hb : b < nodes.length),
      (canonicalDagRank nodes).getD a 0 < (canonicalDagRank nodes).getD b 0 ↔
        (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) <
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) := by
    intro a b ha hb
    rw [hget a ha, hget b hb]
    have hma : (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) ∈ sorted := by
      rw [Finset.mem_sort, List.mem_toFinset]; exact List.getElem_mem _
    have hmb : (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) ∈ sorted := by
      rw [Finset.mem_sort, List.mem_toFinset]; exact List.getElem_mem _
    have hia := List.idxOf_lt_length_of_mem hma
    have hib := List.idxOf_lt_length_of_mem hmb
    constructor
    · intro hij
      have h := List.pairwise_iff_getElem.mp hS_pw _ _ hia hib hij
      rwa [List.getElem_idxOf hia, List.getElem_idxOf hib] at h
    · intro hab
      by_contra hge
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with heq | hgt
      · have h1 := List.getElem_idxOf hia
        have h2 := List.getElem_idxOf hib
        have hab_eq : (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) =
            (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) := by
          rw [← h1, ← h2]; congr 1; exact heq.symm
        rw [hab_eq] at hab
        exact lt_irrefl _ hab
      · have h := List.pairwise_iff_getElem.mp hS_pw _ _ hib hia hgt
        rw [List.getElem_idxOf hib, List.getElem_idxOf hia] at h
        exact lt_asymm hab h
  refine ⟨?_, hlen, ?_⟩
  · simp only [dagRankCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    refine ⟨hlen, fun a ha b hb => ?_⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      have hne_t : (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) ≠
          (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) :=
        fun h => hab ((evalDag_nodup hwf).getElem_inj_iff.mp h)
      refine ⟨fun heq => ?_, ?_⟩
      · rcases lt_or_gt_of_ne hne_t with h1 | h2
        · have := (hlt_iff a b ha hb).mpr h1; omega
        · have := (hlt_iff b a hb ha).mpr h2; omega
      · have hdag := dagNodeLt_iff_lt hwf (canonicalDagRank nodes) ha hb hab
          (fun c _ d _ hc hd => hlt_iff c d hc hd)
        have hiff : ((canonicalDagRank nodes).getD a 0 < (canonicalDagRank nodes).getD b 0) ↔
            (dagNodeLt nodes (canonicalDagRank nodes) a b = true) :=
          (hlt_iff a b ha hb).trans hdag.symm
        cases hres : dagNodeLt nodes (canonicalDagRank nodes) a b <;> simp_all
  · intro x hx
    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
    have htS : t ∈ sorted := by rw [Finset.mem_sort, List.mem_toFinset]; exact ht
    rw [← hS_len]
    exact List.idxOf_lt_length_of_mem htS

/-! ### Native multi-tape polynomial-time certificates -/

open ComputableInPolyTime

/-- Computing `dagNodeLt` is computable in polynomial time. -/
theorem computableInPolyTime_dagNodeLt :
    ComputableInPolyTime
      (fun p : ((List DagNode × List ℕ) × ℕ) × ℕ => dagNodeLt p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encDagNode) (encList encNat)) encUnary) encUnary)
      encBool := by
  let encIn := encPair (encPair (encPair (encList encDagNode) (encList encNat)) encUnary) encUnary
  have hnodes : ComputableInPolyTime
      (fun p : ((List DagNode × List ℕ) × ℕ) × ℕ => p.1.1.1) encIn (encList encDagNode) :=
    ((fst _ _).comp (fst _ _)).comp (fst _ _)
  have hrank : ComputableInPolyTime
      (fun p : ((List DagNode × List ℕ) × ℕ) × ℕ => p.1.1.2) encIn (encList encNat) :=
    ((snd _ _).comp (fst _ _)).comp (fst _ _)
  have ha : ComputableInPolyTime
      (fun p : ((List DagNode × List ℕ) × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime
      (fun p : ((List DagNode × List ℕ) × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hna := listGetDWithInput hnodes ha defaultDagNode
  have hnb := listGetDWithInput hnodes hb defaultDagNode
  have hta := encDagNode_tag_polyTime hna
  have htb := encDagNode_tag_polyTime hnb
  have ha1 := encDagNode_arg1_polyTime hna
  have hb1 := encDagNode_arg1_polyTime hnb
  have ha2 := encDagNode_arg2_polyTime hna
  have hb2 := encDagNode_arg2_polyTime hnb
  have hfa := encDagNode_factors_polyTime hna
  have hfb := encDagNode_factors_polyTime hnb
  have hra1 := listGetD_binary (encA := encNat) 0 hrank ha1
  have hrb1 := listGetD_binary (encA := encNat) 0 hrank hb1
  have hra2 := listGetD_binary (encA := encNat) 0 hrank ha2
  have hrb2 := listGetD_binary (encA := encNat) 0 hrank hb2
  have hboth := listAppend' hfa hfb
  have hxor : ComputableInPolyTime
      (fun p : ((List DagNode × List ℕ) × ℕ) × ℕ =>
        let na := p.1.1.1.getD p.1.2 defaultDagNode
        let nb := p.1.1.1.getD p.2 defaultDagNode
        let both := na.factors ++ nb.factors
        both.any (fun m =>
          let inA := na.factors.contains m
          let inB := nb.factors.contains m
          decide (inA ≠ inB) &&
          both.all (fun x =>
            decide (na.factors.contains x = nb.factors.contains x) ||
            decide (p.1.1.2.getD m 0 < p.1.1.2.getD x 0) ||
            decide (p.1.1.2.getD m 0 = p.1.1.2.getD x 0)) &&
          ((inA && nb.factors.any (fun x => decide (p.1.1.2.getD m 0 < p.1.1.2.getD x 0))) ||
           (inB && na.factors.all (fun x => decide (p.1.1.2.getD x 0 < p.1.1.2.getD m 0))))))
      encIn encBool := by
    refine anyWithInput hboth ?_
    let encM := encPair encIn encNat
    have hrankM := hrank.comp (fst encIn encNat)
    have hfaM := hfa.comp (fst encIn encNat)
    have hfbM := hfb.comp (fst encIn encNat)
    have hbothM := hboth.comp (fst encIn encNat)
    have hm : ComputableInPolyTime
        (fun q : (((List DagNode × List ℕ) × ℕ) × ℕ) × ℕ => q.2) encM encNat := snd encIn encNat
    have hinA := contains hfaM hm
    have hinB := contains hfbM hm
    have hrm := listGetD_binary (encA := encNat) 0 hrankM hm
    have hdiff := decide_ne hinA hinB
    have hmin : ComputableInPolyTime
        (fun q : (((List DagNode × List ℕ) × ℕ) × ℕ) × ℕ =>
          let na := q.1.1.1.1.getD q.1.1.2 defaultDagNode
          let nb := q.1.1.1.1.getD q.1.2 defaultDagNode
          (na.factors ++ nb.factors).all (fun x =>
            decide (na.factors.contains x = nb.factors.contains x) ||
            decide (q.1.1.1.2.getD q.2 0 < q.1.1.1.2.getD x 0) ||
            decide (q.1.1.1.2.getD q.2 0 = q.1.1.1.2.getD x 0)))
        encM encBool := by
      refine allWithInput hbothM ?_
      have hx : ComputableInPolyTime
          (fun z : ((((List DagNode × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2)
          (encPair encM encNat) encNat := snd encM encNat
      have hrx := listGetD_binary (encA := encNat) 0 (hrankM.comp (fst encM encNat)) hx
      have hrm' := hrm.comp (fst encM encNat)
      have hcA := contains (hfaM.comp (fst encM encNat)) hx
      have hcB := contains (hfbM.comp (fst encM encNat)) hx
      have hbody := ((decide_eq' hcA hcB).bool_or' (binary_lt' hrm' hrx)).bool_or'
        (decide_eq' hrm' hrx)
      convert hbody using 1
      funext z
      simp only [Function.comp_apply]
    have hsideA : ComputableInPolyTime
        (fun q : (((List DagNode × List ℕ) × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.1.getD q.1.2 defaultDagNode).factors.any (fun x =>
            decide (q.1.1.1.2.getD q.2 0 < q.1.1.1.2.getD x 0)))
        encM encBool := by
      refine anyWithInput hfbM ?_
      have hx := snd encM encNat
      have hrx := listGetD_binary (encA := encNat) 0 (hrankM.comp (fst encM encNat)) hx
      have hbody := binary_lt' (hrm.comp (fst encM encNat)) hrx
      convert hbody using 1
      funext z
      simp only [Function.comp_apply]
    have hsideB : ComputableInPolyTime
        (fun q : (((List DagNode × List ℕ) × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.1.getD q.1.1.2 defaultDagNode).factors.all (fun x =>
            decide (q.1.1.1.2.getD x 0 < q.1.1.1.2.getD q.2 0)))
        encM encBool := by
      refine allWithInput hfaM ?_
      have hx := snd encM encNat
      have hrx := listGetD_binary (encA := encNat) 0 (hrankM.comp (fst encM encNat)) hx
      have hbody := binary_lt' hrx (hrm.comp (fst encM encNat))
      convert hbody using 1
      funext z
      simp only [Function.comp_apply]
    have hbody := (hdiff.bool_and' hmin).bool_and'
      ((hinA.bool_and' hsideA).bool_or' (hinB.bool_and' hsideB))
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have hcNe := decide_ne hta htb
  have hc01 := (decide_eq' hta (const 0)).bool_or' (decide_eq' hta (const 1))
  have hc2 := decide_eq' hta (const 2)
  have hc345 := ((decide_eq' hta (const 3)).bool_or' (decide_eq' hta (const 4))).bool_or'
    (decide_eq' hta (const 5))
  have hbNe := binary_lt' hta htb
  have hb01 := binary_lt' ha1 hb1
  have hb2 := binary_lt' hra1 hrb1
  have hb345 := (binary_lt' hra1 hrb1).bool_or'
    ((decide_eq' ha1 hb1).bool_and' (binary_lt' hra2 hrb2))
  have hite := ite' hcNe hbNe (ite' hc01 hb01 (ite' hc2 hb2 (ite' hc345 hb345 hxor)))
  convert hite using 1
  funext p
  simp only [dagNodeLt]

/-- Computing `dagRankCheck` is computable in polynomial time. -/
theorem computableInPolyTime_dagRankCheck :
    ComputableInPolyTime (fun p : List DagNode × List ℕ => dagRankCheck p.1 p.2)
      (encPair (encList encDagNode) (encList encNat)) encBool := by
  let encIn := encPair (encList encDagNode) (encList encNat)
  have hnodes : ComputableInPolyTime
      (fun p : List DagNode × List ℕ => p.1) encIn (encList encDagNode) := fst _ _
  have hrank : ComputableInPolyTime
      (fun p : List DagNode × List ℕ => p.2) encIn (encList encNat) := snd _ _
  have hnlen := (length_list encDagNode).comp hnodes
  have hrlen := (length_list encNat).comp hrank
  have h1 := decide_eq' (unary_to_binary.comp hrlen) (unary_to_binary.comp hnlen)
  have h2 : ComputableInPolyTime
      (fun p : List DagNode × List ℕ =>
        (List.range p.1.length).all (fun a =>
          (List.range p.1.length).all (fun b =>
            decide (a = b) ||
            (decide (p.2.getD a 0 ≠ p.2.getD b 0) &&
             decide (decide (p.2.getD a 0 < p.2.getD b 0) = dagNodeLt p.1 p.2 a b)))))
      encIn encBool := by
    refine allWithInput (range.comp hnlen) ?_
    let encA := encPair encIn encUnary
    have hnlenA := hnlen.comp (fst encIn encUnary)
    refine allWithInput (range.comp hnlenA) ?_
    let encB := encPair encA encUnary
    have hrankB := hrank.comp ((fst encIn encUnary).comp (fst encA encUnary))
    have haB : ComputableInPolyTime
        (fun z : ((List DagNode × List ℕ) × ℕ) × ℕ => z.1.2) encB encUnary :=
      (snd encIn encUnary).comp (fst encA encUnary)
    have hbB : ComputableInPolyTime
        (fun z : ((List DagNode × List ℕ) × ℕ) × ℕ => z.2) encB encUnary := snd encA encUnary
    have hra := listGetDWithInput hrankB haB 0
    have hrb := listGetDWithInput hrankB hbB 0
    have heq := decide_eq' (unary_to_binary.comp haB) (unary_to_binary.comp hbB)
    have hne := decide_ne hra hrb
    have hcmp := decide_eq' (binary_lt' hra hrb) computableInPolyTime_dagNodeLt
    have hbody := heq.bool_or' (hne.bool_and' hcmp)
    convert hbody using 1
    funext z
    simp only [Function.comp_apply]
  have hall := h1.bool_and' h2
  convert hall using 1
  funext p
  simp only [dagRankCheck, Function.comp_apply]

end Papers.arxiv_2506_24072

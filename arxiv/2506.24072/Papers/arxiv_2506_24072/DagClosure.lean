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

public import Papers.arxiv_2506_24072.DagTerms
import Mathlib.Tactic.FunProp

/-!
# DAG Subterm Reachability, Canonical DAG Construction, and Polytime Certificates

This module builds on `Papers.arxiv_2506_24072.DagTerms` with:
* `Papers.arxiv_2506_24072.downClosure` and `downClosure_getD_iff`: polynomial-time downward
  subterm reachability on a hash-consed DAG.
* `Papers.arxiv_2506_24072.dagOfTermSet` and `dagOfTermSet_spec`: canonical well-formed DAG
  construction for any finite set `S` of normalized terms, of exact node count `|st(S)|`.
* Native multi-tape polynomial-time certificates for `isStdNonZeroNode`, `strictlyIncreasingBool`,
  `nodeWellFormedBool`, `dagWellFormedBool`, `hasStdFactor`, `downStep`, and `downClosure`.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM

/-! ### Subterm reachability closure `downClosure` -/

/-- One downward step propagating a node mask to direct DAG children. -/
@[expose] def downStep (nodes : List DagNode) (mask : List Bool) : List Bool :=
  (List.range nodes.length).map (fun j =>
    mask.getD j false ||
    (List.range nodes.length).any (fun p =>
      mask.getD p false &&
      let nd := nodes.getD p defaultDagNode
      (decide (nd.tag = 2) && decide (nd.arg1 = j)) ||
      ((decide (nd.tag = 3) || decide (nd.tag = 4)) &&
        (decide (nd.arg1 = j) || decide (nd.arg2 = j))) ||
      (decide (nd.tag = 5) && (decide (nd.arg1 = j) || decide (nd.arg2 = j))) ||
      (decide (nd.tag = 6) && nd.factors.contains j)))

/-- Downward subterm-reachability mask on `nodes` from an initial bitmask `init`. -/
@[expose] def downClosure (nodes : List DagNode) (init : List Bool) : List Bool :=
  (downStep nodes)^[nodes.length] init

@[simp] theorem downStep_length (nodes : List DagNode) (mask : List Bool) :
    (downStep nodes mask).length = nodes.length := by
  simp [downStep]

theorem downClosure_length (nodes : List DagNode) (init : List Bool)
    (h : init.length = nodes.length) :
    (downClosure nodes init).length = nodes.length := by
  unfold downClosure
  cases hk : nodes.length with
  | zero => simpa [hk] using h
  | succ k => rw [Function.iterate_succ_apply', downStep_length, hk]

private theorem downStep_mono (nodes : List DagNode) (mask : List Bool) {j : ℕ}
    (hj : j < nodes.length) (hm : mask.getD j false = true) :
    (downStep nodes mask).getD j false = true := by
  simp only [downStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some, Bool.or_eq_true]
  exact Or.inl (by simpa [List.getD_eq_getElem?_getD] using hm)

private theorem downStep_child (nodes : List DagNode) (mask : List Bool)
    {p j : ℕ} (hp : p < nodes.length) (hj : j < nodes.length) (hmp : mask.getD p false = true)
    (hchild :
      (nodes[p].tag = 2 ∧ nodes[p].arg1 = j) ∨
      ((nodes[p].tag = 3 ∨ nodes[p].tag = 4) ∧ (nodes[p].arg1 = j ∨ nodes[p].arg2 = j)) ∨
      (nodes[p].tag = 5 ∧ (nodes[p].arg1 = j ∨ nodes[p].arg2 = j)) ∨
      (nodes[p].tag = 6 ∧ j ∈ nodes[p].factors)) :
    (downStep nodes mask).getD j false = true := by
  simp only [downStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true]
  right
  refine ⟨p, List.mem_range.mpr hp, ?_⟩
  simp only [Bool.and_eq_true, List.getElem?_eq_getElem hp, Option.getD_some, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem]
  exact ⟨by simpa [List.getD_eq_getElem?_getD] using hmp, by tauto⟩

/-- Exact characterization of `downClosure`: bit `j` is `true` iff `evalDag[j]` is a subterm of
some initially marked node. -/
theorem downClosure_getD_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    (init : List Bool) {j : ℕ} (hj : j < nodes.length) :
    (downClosure nodes init).getD j false = true ↔
      (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) ∈
        Term.subtermsSet idKey
          (((List.range nodes.length).filter (fun p => init.getD p false)).map
            (fun p => (evalDag nodes).getD p (.name 0))).toFinset := by
  let roots := (((List.range nodes.length).filter (fun p => init.getD p false)).map
    (fun p => (evalDag nodes).getD p (.name 0))).toFinset
  let S := Term.subtermsSet idKey roots
  have hsound : ∀ k i (hi : i < nodes.length),
      ((downStep nodes)^[k] init).getD i false = true →
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro i hi h0
      refine Term.mem_subtermsSet.mpr ⟨_, ?_, Term.self_mem_subterms _ _⟩
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, h0⟩, evalDag_getD_eq_getElem nodes hi⟩
    | succ k ih =>
      intro i hi hstep
      rw [Function.iterate_succ_apply'] at hstep
      simp only [downStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true] at hstep
      rcases hstep with hold | ⟨p, hp, hrel⟩
      · exact ih i hi hold
      · have hpl : p < nodes.length := List.mem_range.mp hp
        simp only [Bool.and_eq_true, List.getElem?_eq_getElem hpl, Option.getD_some,
          Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrel
        have hpS : (evalDag nodes)[p]'(by rw [evalDag_length]; exact hpl) ∈ S :=
          ih p hpl (by simpa [List.getD_eq_getElem?_getD] using hrel.1)
        have hsub : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) ∈
            Term.subterms idKey ((evalDag nodes)[p]'(by rw [evalDag_length]; exact hpl)) := by
          rcases hrel.2 with (((⟨ht2, rfl⟩ | ⟨ht34, rfl | rfl⟩) | ⟨ht5, rfl | rfl⟩) | ⟨ht6, hmem⟩)
          · rcases evalDag_getElem_eq_pk hwf hpl ht2 with ⟨_, ht1, heq⟩
            rw [heq, Term.subterms_pk, evalDag_getElem_eq_name hi ht1]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · rcases ht34 with ht3 | ht4
            · rcases evalDag_getElem_eq_pair hwf hpl ht3 with ⟨_, _, heq⟩
              rw [heq, Term.subterms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _))
            · rcases evalDag_getElem_eq_senc hwf hpl ht4 with ⟨_, _, heq⟩
              rw [heq, Term.subterms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _))
          · rcases ht34 with ht3 | ht4
            · rcases evalDag_getElem_eq_pair hwf hpl ht3 with ⟨_, _, heq⟩
              rw [heq, Term.subterms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _))
            · rcases evalDag_getElem_eq_senc hwf hpl ht4 with ⟨_, _, heq⟩
              rw [heq, Term.subterms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _))
          · rcases evalDag_getElem_eq_aenc hwf hpl ht5 with ⟨_, _, _, _, _, heq⟩
            rw [heq, Term.subterms_aenc]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Term.self_mem_subterms _ _)))
          · rcases evalDag_getElem_eq_aenc hwf hpl ht5 with ⟨_, _, ht2, _, _, heq⟩
            rcases evalDag_getElem_eq_pk hwf hi ht2 with ⟨_, _, hpk⟩
            rw [heq, Term.subterms_aenc, hpk]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hnorm := isNormalized_evalDag hwf hpl
            have hsf := ((evalDag_injective_and_xor hwf).2 p hpl ht6).2
            have hnz : (evalDag nodes)[p]'(by rw [evalDag_length]; exact hpl) ≠ .name 0 := fun h =>
              ((evalDag_injective_and_xor hwf).2 p hpl ht6).1 (by rw [h]; trivial)
            have hin_sf : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) ∈
                Term.stdFactors 0 ((evalDag nodes)[p]'(by rw [evalDag_length]; exact hpl)) := by
              rw [hsf, List.mem_toFinset, List.mem_map]
              exact ⟨i, hmem, evalDag_getD_eq_getElem nodes hi⟩
            exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors hnorm hnz).mpr hin_sf)
        exact Term.mem_subtermsSet_trans hpS hsub
  constructor
  · exact hsound nodes.length j hj
  · intro hjS
    have hstep_iter : ∀ p (hp : p < nodes.length) (k : ℕ),
        ((downStep nodes)^[k] init).getD p false = true →
        ∀ q (hq : q < nodes.length),
          (evalDag nodes)[q]'(by rw [evalDag_length]; exact hq) ∈
            Term.subterms idKey ((evalDag nodes)[p]'(by rw [evalDag_length]; exact hp)) →
          ((downStep nodes)^[k + (p - q)] init).getD q false = true := by
      intro p
      induction p using Nat.strong_induction_on with
      | ind p ih =>
        intro hp k hmp q hq hqp
        by_cases hqp_eq : q = p
        · subst hqp_eq; simpa using hmp
        · have hmono_add : ∀ a b idx (hidx : idx < nodes.length),
              ((downStep nodes)^[a] init).getD idx false = true →
              ((downStep nodes)^[a + b] init).getD idx false = true := by
            intro a b idx hidx ha
            induction b with
            | zero => exact ha
            | succ b ihb =>
              rw [← Nat.add_assoc, Function.iterate_succ_apply']
              exact downStep_mono nodes _ hidx ihb
          have hstep_from : ∀ c (hc : c < p),
              ((downStep nodes)^[k + 1] init).getD c false = true →
              (evalDag nodes)[q]'(by rw [evalDag_length]; exact hq) ∈
                Term.subterms idKey
                  ((evalDag nodes)[c]'(by rw [evalDag_length]; exact lt_trans hc hp)) →
              ((downStep nodes)^[k + (p - q)] init).getD q false = true := by
            intro c hc hmc hqc
            have hqle : q ≤ c := by
              by_contra hgt
              have hclt : c < q := by omega
              have hsub_idx : ∀ x (hx : x < nodes.length) y (hy : y < nodes.length),
                  (evalDag nodes)[y]'(by rw [evalDag_length]; exact hy) ∈
                    Term.subterms idKey ((evalDag nodes)[x]'(by rw [evalDag_length]; exact hx)) →
                  y ≤ x := by
                intro x
                induction x using Nat.strong_induction_on with
                | ind x ihx =>
                  intro hx y hy hyx
                  by_cases hyx_eq : y = x
                  · omega
                  · have hne_t : (evalDag nodes)[y]'(by rw [evalDag_length]; exact hy) ≠
                        (evalDag nodes)[x]'(by rw [evalDag_length]; exact hx) :=
                      fun heq => hyx_eq ((evalDag_injective_and_xor hwf).1 y x hy hx heq)
                    have hle := dagWellFormed_tag_le hwf hx
                    have hca : nodes[x].tag = 0 ∨ nodes[x].tag = 1 ∨ nodes[x].tag = 2 ∨
                        nodes[x].tag = 3 ∨ nodes[x].tag = 4 ∨ nodes[x].tag = 5 ∨
                        nodes[x].tag = 6 := by omega
                    rcases hca with ht | ht | ht | ht | ht | ht | ht
                    · rw [evalDag_getElem_eq_var hx ht, Term.subterms_var,
                        Finset.mem_singleton] at hyx
                      exact absurd (hyx.trans (evalDag_getElem_eq_var hx ht).symm) hne_t
                    · rw [evalDag_getElem_eq_name hx ht, Term.subterms_name,
                        Finset.mem_singleton] at hyx
                      exact absurd (hyx.trans (evalDag_getElem_eq_name hx ht).symm) hne_t
                    · rcases evalDag_getElem_eq_pk hwf hx ht with ⟨h1, ht1, heq⟩
                      rw [heq, Term.subterms_pk, Finset.mem_insert, Finset.mem_singleton] at hyx
                      rcases hyx with h1e | h2e
                      · exact absurd (h1e.trans heq.symm) hne_t
                      · have hnm := evalDag_getElem_eq_name (lt_trans h1 hx) ht1
                        have hy1 := (evalDag_injective_and_xor hwf).1 y nodes[x].arg1 hy
                          (lt_trans h1 hx) (h2e.trans hnm.symm)
                        omega
                    · rcases evalDag_getElem_eq_pair hwf hx ht with ⟨h1, h2, heq⟩
                      rw [heq, Term.subterms_pair, Finset.mem_insert, Finset.mem_union] at hyx
                      rcases hyx with h0 | h1m | h2m
                      · exact absurd (h0.trans heq.symm) hne_t
                      · have := ihx _ h1 (lt_trans h1 hx) y hy h1m; omega
                      · have := ihx _ h2 (lt_trans h2 hx) y hy h2m; omega
                    · rcases evalDag_getElem_eq_senc hwf hx ht with ⟨h1, h2, heq⟩
                      rw [heq, Term.subterms_senc, Finset.mem_insert, Finset.mem_union] at hyx
                      rcases hyx with h0 | h1m | h2m
                      · exact absurd (h0.trans heq.symm) hne_t
                      · have := ihx _ h1 (lt_trans h1 hx) y hy h1m; omega
                      · have := ihx _ h2 (lt_trans h2 hx) y hy h2m; omega
                    · rcases evalDag_getElem_eq_aenc hwf hx ht with ⟨h1, h2, ht2, hk, htk, heq⟩
                      rw [heq, Term.subterms_aenc, Finset.mem_insert, Finset.mem_insert,
                        Finset.mem_insert] at hyx
                      rcases hyx with h0 | hpk | hnm | hu
                      · exact absurd (h0.trans heq.symm) hne_t
                      · rcases evalDag_getElem_eq_pk hwf (lt_trans h2 hx) ht2 with ⟨_, _, hpk_e⟩
                        have := (evalDag_injective_and_xor hwf).1 y nodes[x].arg2 hy
                          (lt_trans h2 hx) (hpk.trans hpk_e.symm)
                        omega
                      · have hnm_e := evalDag_getElem_eq_name
                          (lt_trans hk (lt_trans h2 hx)) htk
                        have := (evalDag_injective_and_xor hwf).1 y nodes[nodes[x].arg2].arg1 hy
                          (lt_trans hk (lt_trans h2 hx)) (hnm.trans hnm_e.symm)
                        omega
                      · have := ihx _ h1 (lt_trans h1 hx) y hy hu; omega
                    · have hnorm := isNormalized_evalDag hwf hx
                      have hsp := (evalDag_injective_and_xor hwf).2 x hx ht
                      rcases evalDag_getElem_eq_xor hwf hx ht with ⟨_, _, hall, _⟩
                      cases hxe : (evalDag nodes)[x]'(by rw [evalDag_length]; exact hx) with
                      | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
                        exact absurd (hxe ▸ trivial) hsp.1
                      | xor ls =>
                        rw [hxe, Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at hyx
                        rcases hyx with h0 | ⟨u, hu, hyu⟩
                        · exact absurd (h0.trans hxe.symm) hne_t
                        · have huf : u ∈ Term.stdFactors 0 (.xor ls) :=
                            (Term.mem_factors_iff_mem_stdFactors (hxe ▸ hnorm) (by simp)).mp
                              (Multiset.mem_toFinset.mp hu)
                          rw [← hxe, hsp.2, List.mem_toFinset, List.mem_map] at huf
                          rcases huf with ⟨f, hf, rfl⟩
                          have hfl := (hall f hf).1
                          rw [evalDag_getD_eq_getElem nodes (lt_trans hfl hx)] at hyu
                          have := ihx f hfl (lt_trans hfl hx) y hy hyu; omega
              have := hsub_idx c (lt_trans hc hp) q hq hqc; omega
            have h1 := ih c hc (lt_trans hc hp) (k + 1) hmc q hq hqc
            have hdiff : k + (p - q) = (k + 1 + (c - q)) + (p - c - 1) := by omega
            rw [hdiff]
            exact hmono_add _ _ q hq h1
          have hne_t : (evalDag nodes)[q]'(by rw [evalDag_length]; exact hq) ≠
              (evalDag nodes)[p]'(by rw [evalDag_length]; exact hp) :=
            fun heq => hqp_eq ((evalDag_injective_and_xor hwf).1 q p hq hp heq)
          have hle := dagWellFormed_tag_le hwf hp
          have hca : nodes[p].tag = 0 ∨ nodes[p].tag = 1 ∨ nodes[p].tag = 2 ∨
              nodes[p].tag = 3 ∨ nodes[p].tag = 4 ∨ nodes[p].tag = 5 ∨
              nodes[p].tag = 6 := by omega
          rcases hca with ht | ht | ht | ht | ht | ht | ht
          · rw [evalDag_getElem_eq_var hp ht, Term.subterms_var, Finset.mem_singleton] at hqp
            exact absurd (hqp.trans (evalDag_getElem_eq_var hp ht).symm) hne_t
          · rw [evalDag_getElem_eq_name hp ht, Term.subterms_name, Finset.mem_singleton] at hqp
            exact absurd (hqp.trans (evalDag_getElem_eq_name hp ht).symm) hne_t
          · rcases evalDag_getElem_eq_pk hwf hp ht with ⟨h1, ht1, heq⟩
            rw [heq, Term.subterms_pk, Finset.mem_insert, Finset.mem_singleton] at hqp
            rcases hqp with h0 | hnm
            · exact absurd (h0.trans heq.symm) hne_t
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg1 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h1 hp) hmp (Or.inl ⟨ht, rfl⟩)
              refine hstep_from nodes[p].arg1 h1 hmc ?_
              rw [evalDag_getElem_eq_name (lt_trans h1 hp) ht1, Term.subterms_name,
                Finset.mem_singleton]
              exact hnm
          · rcases evalDag_getElem_eq_pair hwf hp ht with ⟨h1, h2, heq⟩
            rw [heq, Term.subterms_pair, Finset.mem_insert, Finset.mem_union] at hqp
            rcases hqp with h0 | h1m | h2m
            · exact absurd (h0.trans heq.symm) hne_t
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg1 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h1 hp) hmp
                  (Or.inr (Or.inl ⟨Or.inl ht, Or.inl rfl⟩))
              exact hstep_from nodes[p].arg1 h1 hmc h1m
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg2 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h2 hp) hmp
                  (Or.inr (Or.inl ⟨Or.inl ht, Or.inr rfl⟩))
              exact hstep_from nodes[p].arg2 h2 hmc h2m
          · rcases evalDag_getElem_eq_senc hwf hp ht with ⟨h1, h2, heq⟩
            rw [heq, Term.subterms_senc, Finset.mem_insert, Finset.mem_union] at hqp
            rcases hqp with h0 | h1m | h2m
            · exact absurd (h0.trans heq.symm) hne_t
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg1 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h1 hp) hmp
                  (Or.inr (Or.inl ⟨Or.inr ht, Or.inl rfl⟩))
              exact hstep_from nodes[p].arg1 h1 hmc h1m
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg2 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h2 hp) hmp
                  (Or.inr (Or.inl ⟨Or.inr ht, Or.inr rfl⟩))
              exact hstep_from nodes[p].arg2 h2 hmc h2m
          · rcases evalDag_getElem_eq_aenc hwf hp ht with ⟨h1, h2, ht2, hk, htk, heq⟩
            rw [heq, Term.subterms_aenc, Finset.mem_insert, Finset.mem_insert,
              Finset.mem_insert] at hqp
            rcases hqp with h0 | hpk | hnm | hu
            · exact absurd (h0.trans heq.symm) hne_t
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg2 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h2 hp) hmp
                  (Or.inr (Or.inr (Or.inl ⟨ht, Or.inr rfl⟩)))
              rcases evalDag_getElem_eq_pk hwf (lt_trans h2 hp) ht2 with ⟨_, _, hpk_e⟩
              refine hstep_from nodes[p].arg2 h2 hmc ?_
              rw [hpk_e, Term.subterms_pk]; exact Finset.mem_insert.mpr (Or.inl hpk)
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg2 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h2 hp) hmp
                  (Or.inr (Or.inr (Or.inl ⟨ht, Or.inr rfl⟩)))
              rcases evalDag_getElem_eq_pk hwf (lt_trans h2 hp) ht2 with ⟨_, _, hpk_e⟩
              refine hstep_from nodes[p].arg2 h2 hmc ?_
              rw [hpk_e, Term.subterms_pk]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hnm)
            · have hmc : ((downStep nodes)^[k + 1] init).getD nodes[p].arg1 false = true := by
                rw [Function.iterate_succ_apply']
                exact downStep_child nodes _ hp (lt_trans h1 hp) hmp
                  (Or.inr (Or.inr (Or.inl ⟨ht, Or.inl rfl⟩)))
              exact hstep_from nodes[p].arg1 h1 hmc hu
          · have hnorm := isNormalized_evalDag hwf hp
            have hsp := (evalDag_injective_and_xor hwf).2 p hp ht
            rcases evalDag_getElem_eq_xor hwf hp ht with ⟨_, _, hall, _⟩
            cases hpe : (evalDag nodes)[p]'(by rw [evalDag_length]; exact hp) with
            | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
              exact absurd (hpe ▸ trivial) hsp.1
            | xor ls =>
              rw [hpe, Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at hqp
              rcases hqp with h0 | ⟨u, hu, hqu⟩
              · exact absurd (h0.trans hpe.symm) hne_t
              · have huf : u ∈ Term.stdFactors 0 (.xor ls) :=
                  (Term.mem_factors_iff_mem_stdFactors (hpe ▸ hnorm) (by simp)).mp
                    (Multiset.mem_toFinset.mp hu)
                rw [← hpe, hsp.2, List.mem_toFinset, List.mem_map] at huf
                rcases huf with ⟨f, hf, rfl⟩
                have hfl := (hall f hf).1
                rw [evalDag_getD_eq_getElem nodes (lt_trans hfl hp)] at hqu
                have hmc : ((downStep nodes)^[k + 1] init).getD f false = true := by
                  rw [Function.iterate_succ_apply']
                  exact downStep_child nodes _ hp (lt_trans hfl hp) hmp
                    (Or.inr (Or.inr (Or.inr ⟨ht, hf⟩)))
                exact hstep_from f hfl hmc hqu
    rcases Term.mem_subtermsSet.mp hjS with ⟨u, hu, hju⟩
    rw [List.mem_toFinset, List.mem_map] at hu
    rcases hu with ⟨p, hp, rfl⟩
    rcases List.mem_filter.mp hp with ⟨hpr, hinitp⟩
    have hpl := List.mem_range.mp hpr
    rw [evalDag_getD_eq_getElem nodes hpl] at hju
    have hreach := hstep_iter p hpl 0 hinitp j hj hju
    have hmono : ∀ a b, ((downStep nodes)^[a] init).getD j false = true →
        ((downStep nodes)^[a + b] init).getD j false = true := by
      intro a b ha
      induction b with
      | zero => exact ha
      | succ b ihb =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact downStep_mono nodes _ hj ihb
    have hdiff : nodes.length = (0 + (p - j)) + (nodes.length - (p - j)) := by omega
    rw [downClosure, hdiff]
    exact hmono _ _ hreach

/-! ### Canonical DAG construction from a finite normalized term set -/

private def topoLE (t₁ t₂ : Term ℕ ℕ ℕ) : Prop :=
  t₁.treeSize < t₂.treeSize ∨ (t₁.treeSize = t₂.treeSize ∧ t₁ ≤ t₂)

private instance instDecidableRelTopoLE : DecidableRel topoLE := fun t₁ t₂ =>
  inferInstanceAs (Decidable (t₁.treeSize < t₂.treeSize ∨ (t₁.treeSize = t₂.treeSize ∧ t₁ ≤ t₂)))

private instance instStdTotalTopoLE : Std.Total topoLE where
  total a b := by
    unfold topoLE
    rcases lt_trichotomy a.treeSize b.treeSize with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hle | hle
      · exact Or.inl (Or.inr ⟨h, hle⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
    · exact Or.inr (Or.inl h)

private instance instIsTransTopoLE : IsTrans (Term ℕ ℕ ℕ) topoLE where
  trans a b c hab hbc := by
    unfold topoLE at hab hbc ⊢
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

private instance instStdAntisymmTopoLE : Std.Antisymm topoLE where
  antisymm a b hab hba := by
    unfold topoLE at hab hba
    rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · omega
    · omega
    · exact le_antisymm l1 l2

private def termToDagNode (L : List (Term ℕ ℕ ℕ)) : Term ℕ ℕ ℕ → DagNode
  | .var x => ⟨0, x, 0, []⟩
  | .name a => ⟨1, a, 0, []⟩
  | .pk k => ⟨2, L.idxOf (.name k), 0, []⟩
  | .pair u v => ⟨3, L.idxOf u, L.idxOf v, []⟩
  | .senc u v => ⟨4, L.idxOf u, L.idxOf v, []⟩
  | .aenc u k => ⟨5, L.idxOf u, L.idxOf (.pk k), []⟩
  | .xor ls => ⟨6, 0, 0, ((ls.map L.idxOf).toFinset).sort (· ≤ ·)⟩

/-- Canonical topologically ordered well-formed DAG representing `Term.subtermsSet idKey S`. -/
def dagOfTermSet (S : Finset (Term ℕ ℕ ℕ)) : List DagNode :=
  let L := (Term.subtermsSet idKey S).sort topoLE
  L.map (termToDagNode L)

/-- Every finite set `S` of normalized terms admits a canonical well-formed DAG `dagOfTermSet S`
of exact length `(Term.subtermsSet idKey S).card = ‖S‖`, evaluating to a permutation of
`Term.subtermsSet idKey S` whose every term in `S` appears as a node. -/
theorem dagOfTermSet_spec {S : Finset (Term ℕ ℕ ℕ)} (hS : ∀ u ∈ S, Term.IsNormalized 0 u) :
    let nodes := dagOfTermSet S
    DagWellFormed nodes ∧
    nodes.length = (Term.subtermsSet idKey S).card ∧
    (evalDag nodes).toFinset = Term.subtermsSet idKey S ∧
    ∀ u ∈ Term.subtermsSet idKey S,
      ∃ i, ∃ hi : i < nodes.length, (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) = u := by
  intro nodes
  let T := Term.subtermsSet idKey S
  let L := T.sort topoLE
  have hnodes_def : nodes = L.map (termToDagNode L) := rfl
  have hL_nd : L.Nodup := T.sort_nodup topoLE
  have hL_pw : L.Pairwise topoLE := T.pairwise_sort topoLE
  have hL_mem : ∀ u, u ∈ L ↔ u ∈ T := fun u => Finset.mem_sort topoLE
  have hL_len : L.length = T.card := T.length_sort topoLE
  have hL_norm : ∀ u ∈ L, Term.IsNormalized 0 u := fun u hu => by
    rcases Term.mem_subtermsSet.mp ((hL_mem u).mp hu) with ⟨v, hv, huv⟩
    exact Term.isNormalized_of_mem_subterms (hS v hv) huv
  have hT_closed : ∀ u ∈ L, ∀ w ∈ Term.subterms idKey u, w ∈ L := fun u hu w hw =>
    (hL_mem w).mpr (Term.mem_subtermsSet_trans ((hL_mem u).mp hu) hw)
  have hidx_lt : ∀ {u v : Term ℕ ℕ ℕ}, u ∈ L → v ∈ L →
      (u.treeSize < v.treeSize ∨ (u.treeSize = v.treeSize ∧ u < v)) →
      L.idxOf u < L.idxOf v := by
    intro u v hu hv hlt
    have hui := List.idxOf_lt_length_iff.mpr hu
    have hvi := List.idxOf_lt_length_iff.mpr hv
    by_contra hge
    have hle : L.idxOf v ≤ L.idxOf u := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with heq | hvl
    · have huv : u = v := by
        have := congrArg (fun k => L[k]?) heq
        simp only [List.getElem?_eq_getElem hui, List.getElem?_eq_getElem hvi,
          List.getElem_idxOf] at this
        exact (Option.some.inj this).symm
      subst huv
      rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    · have hrel := List.pairwise_iff_getElem.mp hL_pw (L.idxOf v) (L.idxOf u) hvi hui hvl
      simp only [List.getElem_idxOf] at hrel
      rcases hrel with h1 | ⟨e1, l1⟩ <;> rcases hlt with h2 | ⟨e2, l2⟩
      · omega
      · omega
      · omega
      · exact absurd (lt_of_le_of_lt l1 l2) (lt_irrefl _)
  have hwf : DagWellFormed nodes := by
    rw [dagWellFormed_iff]
    intro i hi
    have hil : i < L.length := by simpa [hnodes_def] using hi
    have hmem_i : L[i] ∈ L := List.getElem_mem hil
    have hidx_i : L.idxOf L[i] = i := List.Nodup.idxOf_getElem hL_nd i hil
    have hnorm_i := hL_norm L[i] hmem_i
    have hnd_get : nodes.getD i defaultDagNode = termToDagNode L L[i] := by
      simp [hnodes_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hil]
    constructor
    · rw [nodeWellFormedBool_eq, hnd_get]
      cases hu : L[i] with
      | var x => simp [termToDagNode]
      | name a => simp [termToDagNode]
      | pk k =>
        have hkm : Term.name k ∈ L := hT_closed L[i] hmem_i _ (by rw [hu]; simp)
        have hlt : L.idxOf (.name k) < i := by
          rw [← hidx_i]
          refine hidx_lt hkm hmem_i (Or.inr ⟨by simp [hu], ?_⟩)
          have h12 : (Term.name (V := ℕ) (K := ℕ) k).ctorTag <
              (Term.pk (V := ℕ) (N := ℕ) k).ctorTag := by simp
          rw [hu]; exact Term.lt_of_ctorTag_lt h12
        have hkl : L.idxOf (.name k) < L.length := lt_trans hlt hil
        have hget : nodes.getD (L.idxOf (.name k)) defaultDagNode =
            termToDagNode L (Term.name k) := by
          simp [hnodes_def, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hkl, List.getElem_idxOf]
        simp [termToDagNode, hlt]
        simpa [List.getD_eq_getElem?_getD, termToDagNode] using congrArg DagNode.tag hget
      | pair u v =>
        have hum : u ∈ L := hT_closed L[i] hmem_i u (by
          rw [hu, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have hvm : v ∈ L := hT_closed L[i] hmem_i v (by
          rw [hu, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        have h1 : L.idxOf u < i := by
          rw [← hidx_i]; exact hidx_lt hum hmem_i (Or.inl (by rw [hu]; simp; omega))
        have h2 : L.idxOf v < i := by
          rw [← hidx_i]; exact hidx_lt hvm hmem_i (Or.inl (by rw [hu]; simp))
        simp [termToDagNode, h1, h2]
      | senc u v =>
        have hum : u ∈ L := hT_closed L[i] hmem_i u (by
          rw [hu, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have hvm : v ∈ L := hT_closed L[i] hmem_i v (by
          rw [hu, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        have h1 : L.idxOf u < i := by
          rw [← hidx_i]; exact hidx_lt hum hmem_i (Or.inl (by rw [hu]; simp; omega))
        have h2 : L.idxOf v < i := by
          rw [← hidx_i]; exact hidx_lt hvm hmem_i (Or.inl (by rw [hu]; simp))
        simp [termToDagNode, h1, h2]
      | aenc u k =>
        have hum : u ∈ L := hT_closed L[i] hmem_i u (by
          rw [hu, Term.subterms_aenc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Term.self_mem_subterms _ _))))
        have hpkm : Term.pk k ∈ L := hT_closed L[i] hmem_i _ (by rw [hu]; simp)
        have h1 : L.idxOf u < i := by
          rw [← hidx_i]; exact hidx_lt hum hmem_i (Or.inl (by rw [hu]; simp))
        have h2 : L.idxOf (.pk k) < i := by
          rw [← hidx_i]
          have hpos := Term.treeSize_pos u
          exact hidx_lt hpkm hmem_i (Or.inl (by rw [hu]; simp; omega))
        have h2l : L.idxOf (.pk k) < L.length := lt_trans h2 hil
        have hget : nodes.getD (L.idxOf (.pk k)) defaultDagNode =
            termToDagNode L (Term.pk k) := by
          simp [hnodes_def, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem h2l, List.getElem_idxOf]
        simp [termToDagNode, h1, h2]
        simpa [List.getD_eq_getElem?_getD, termToDagNode] using congrArg DagNode.tag hget
      | xor ls =>
        have hspec := Term.isNormalized_xor_spec (hu ▸ hnorm_i)
        let fs := ((ls.map L.idxOf).toFinset).sort (· ≤ ·)
        have hfs_nd : fs.Nodup := Finset.sort_nodup _ _
        have hfs_pw : fs.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have h1 := List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ _) a b ha hb hab
          have h2 : fs[a] ≠ fs[b] := fun heq => by
            have := List.nodup_iff_injective_getElem.mp hfs_nd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
            simp only [Fin.mk.injEq] at this; omega
          exact lt_of_le_of_ne h1 h2
        have hfs_len : 2 ≤ fs.length := by
          rw [Finset.length_sort]
          have hmap_nd : (ls.map L.idxOf).Nodup := by
            refine List.Nodup.map_on (fun a ha b hb hab => ?_) hspec.2.1
            have ham : a ∈ L := hT_closed L[i] hmem_i a (by
              rw [hu]; exact Term.factor_mem_subterms
                ((Term.mem_factors_iff_mem_stdFactors (hu ▸ hnorm_i) (by simp)).mpr
                  (by rw [hspec.2.2.2]; exact List.mem_toFinset.mpr ha)))
            have hbm : b ∈ L := hT_closed L[i] hmem_i b (by
              rw [hu]; exact Term.factor_mem_subterms
                ((Term.mem_factors_iff_mem_stdFactors (hu ▸ hnorm_i) (by simp)).mpr
                  (by rw [hspec.2.2.2]; exact List.mem_toFinset.mpr hb)))
            have h1 := congrArg (fun k => L[k]?) hab
            simp only [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ham),
              List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hbm),
              List.getElem_idxOf] at h1
            exact Option.some.inj h1
          rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]; exact hspec.1
        have hfs_all : ∀ f ∈ fs, f < i ∧ isStdNonZeroNode (nodes.getD f defaultDagNode) = true := by
          intro f hf
          rw [Finset.mem_sort, List.mem_toFinset, List.mem_map] at hf
          rcases hf with ⟨u, hul, rfl⟩
          have hum : u ∈ L := hT_closed L[i] hmem_i u (by
            rw [hu]; exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors (hu ▸ hnorm_i) (by simp)).mpr
                (by rw [hspec.2.2.2]; exact List.mem_toFinset.mpr hul)))
          have hlt : L.idxOf u < i := by
            rw [← hidx_i]
            exact hidx_lt hum hmem_i (Or.inl (by rw [hu]; exact Term.treeSize_lt_xor hul))
          have hfl : L.idxOf u < L.length := lt_trans hlt hil
          have hget : nodes.getD (L.idxOf u) defaultDagNode = termToDagNode L u := by
            simp [hnodes_def, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hfl, List.getElem_idxOf]
          refine ⟨hlt, ?_⟩
          rw [hget]
          have husp := hspec.2.2.1 u hul
          cases u with
          | var _ => simp [termToDagNode, isStdNonZeroNode_eq_true_iff]
          | name a =>
            have ha0 : a ≠ 0 := fun h => husp.2.1 (by simp [h])
            simp [termToDagNode, isStdNonZeroNode_eq_true_iff, ha0]
          | pk _ => simp [termToDagNode, isStdNonZeroNode_eq_true_iff]
          | pair _ _ => simp [termToDagNode, isStdNonZeroNode_eq_true_iff]
          | senc _ _ => simp [termToDagNode, isStdNonZeroNode_eq_true_iff]
          | aenc _ _ => simp [termToDagNode, isStdNonZeroNode_eq_true_iff]
          | xor _ => exact absurd husp.1 not_false
        have hinc : strictlyIncreasingBool fs = true :=
          (strictlyIncreasingBool_eq_true_iff fs).mpr hfs_pw
        simp only [termToDagNode, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl,
          decide_true, Bool.and_self, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true]
        exact ⟨⟨by simpa [fs] using hfs_len, by simpa [fs] using hinc⟩,
          fun f hf => hfs_all f hf⟩
    · intro j hji
      have hjl : j < L.length := lt_trans hji hil
      have hne_term : L[j] ≠ L[i] := fun heq => by
        have := List.nodup_iff_injective_getElem.mp hL_nd (a₁ := ⟨j, hjl⟩) (a₂ := ⟨i, hil⟩) heq
        simp only [Fin.mk.injEq] at this; omega
      have hget_j : nodes.getD j defaultDagNode = termToDagNode L L[j] := by
        simp [hnodes_def, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hjl]
      rw [hnd_get, hget_j]
      intro hnd_eq
      apply hne_term
      have hnorm_j := hL_norm L[j] (List.getElem_mem hjl)
      have hinj_idx : ∀ a b, a ∈ L → b ∈ L → L.idxOf a = L.idxOf b → a = b := by
        intro a b ha hb heq
        have h1 := congrArg (fun k => L[k]?) heq
        simp only [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha),
          List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hb), List.getElem_idxOf] at h1
        exact Option.some.inj h1
      cases hj_e : L[j] <;> cases hi_e : L[i] <;>
        simp only [hj_e, hi_e, termToDagNode, DagNode.mk.injEq, OfNat.ofNat_ne_zero,
          Nat.reduceEqDiff, true_and, and_true, false_and] at hnd_eq
      · rw [hnd_eq]
      · rw [hnd_eq]
      · rename_i k₁ k₂
        have hkj := hT_closed L[j] (List.getElem_mem hjl) (.name k₁) (by rw [hj_e]; simp)
        have hki := hT_closed L[i] hmem_i (.name k₂) (by rw [hi_e]; simp)
        have := hinj_idx _ _ hkj hki hnd_eq
        simp only [Term.name.injEq] at this; rw [this]
      · rename_i u₁ v₁ u₂ v₂
        have hu1 := hT_closed L[j] (List.getElem_mem hjl) u₁ (by
          rw [hj_e, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have hu2 := hT_closed L[i] hmem_i u₂ (by
          rw [hi_e, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have hv1 := hT_closed L[j] (List.getElem_mem hjl) v₁ (by
          rw [hj_e, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        have hv2 := hT_closed L[i] hmem_i v₂ (by
          rw [hi_e, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        rw [hinj_idx _ _ hu1 hu2 hnd_eq.1, hinj_idx _ _ hv1 hv2 hnd_eq.2]
      · rename_i u₁ v₁ u₂ v₂
        have hu1 := hT_closed L[j] (List.getElem_mem hjl) u₁ (by
          rw [hj_e, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have hu2 := hT_closed L[i] hmem_i u₂ (by
          rw [hi_e, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have hv1 := hT_closed L[j] (List.getElem_mem hjl) v₁ (by
          rw [hj_e, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        have hv2 := hT_closed L[i] hmem_i v₂ (by
          rw [hi_e, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        rw [hinj_idx _ _ hu1 hu2 hnd_eq.1, hinj_idx _ _ hv1 hv2 hnd_eq.2]
      · rename_i u₁ k₁ u₂ k₂
        have hu1 := hT_closed L[j] (List.getElem_mem hjl) u₁ (by
          rw [hj_e, Term.subterms_aenc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Term.self_mem_subterms _ _))))
        have hu2 := hT_closed L[i] hmem_i u₂ (by
          rw [hi_e, Term.subterms_aenc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Term.self_mem_subterms _ _))))
        have hk1 := hT_closed L[j] (List.getElem_mem hjl) (.pk k₁) (by rw [hj_e]; simp)
        have hk2 := hT_closed L[i] hmem_i (.pk k₂) (by rw [hi_e]; simp)
        have hkeq := hinj_idx _ _ hk1 hk2 hnd_eq.2
        simp only [Term.pk.injEq] at hkeq
        rw [hinj_idx _ _ hu1 hu2 hnd_eq.1, hkeq]
      · rename_i ls₁ ls₂
        have hn1 : Term.IsNormalized 0 (.xor ls₁) := hj_e ▸ hnorm_j
        have hn2 : Term.IsNormalized 0 (.xor ls₂) := hi_e ▸ hnorm_i
        have hsp1 := Term.isNormalized_xor_spec hn1
        have hsp2 := Term.isNormalized_xor_spec hn2
        rw [← hn1.nf_eq, ← hn2.nf_eq, Term.nf_eq_iff_stdFactors_eq, hn1.nf_eq, hn2.nf_eq,
          hsp1.2.2.2, hsp2.2.2.2]
        ext u
        simp only [List.mem_toFinset]
        have hset_eq : (ls₁.map L.idxOf).toFinset = (ls₂.map L.idxOf).toFinset := by
          ext k
          rw [← Finset.mem_sort (r := (· ≤ ·)), hnd_eq, Finset.mem_sort]
        constructor
        · intro hu1
          have hum : u ∈ L := hT_closed L[j] (List.getElem_mem hjl) u (by
            rw [hj_e]; exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors (hj_e ▸ hnorm_j) (by simp)).mpr
                (by rw [hsp1.2.2.2]; exact List.mem_toFinset.mpr hu1)))
          have hk : L.idxOf u ∈ (ls₂.map L.idxOf).toFinset := by
            rw [← hset_eq, List.mem_toFinset]; exact List.mem_map_of_mem hu1
          rw [List.mem_toFinset, List.mem_map] at hk
          rcases hk with ⟨v, hv2, hvu⟩
          have hvm : v ∈ L := hT_closed L[i] hmem_i v (by
            rw [hi_e]; exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors (hi_e ▸ hnorm_i) (by simp)).mpr
                (by rw [hsp2.2.2.2]; exact List.mem_toFinset.mpr hv2)))
          exact hinj_idx v u hvm hum hvu ▸ hv2
        · intro hu2
          have hum : u ∈ L := hT_closed L[i] hmem_i u (by
            rw [hi_e]; exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors (hi_e ▸ hnorm_i) (by simp)).mpr
                (by rw [hsp2.2.2.2]; exact List.mem_toFinset.mpr hu2)))
          have hk : L.idxOf u ∈ (ls₁.map L.idxOf).toFinset := by
            rw [hset_eq, List.mem_toFinset]; exact List.mem_map_of_mem hu2
          rw [List.mem_toFinset, List.mem_map] at hk
          rcases hk with ⟨v, hv1, hvu⟩
          have hvm : v ∈ L := hT_closed L[j] (List.getElem_mem hjl) v (by
            rw [hj_e]; exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors (hj_e ▸ hnorm_j) (by simp)).mpr
                (by rw [hsp1.2.2.2]; exact List.mem_toFinset.mpr hv1)))
          exact hinj_idx v u hvm hum hvu ▸ hv1
  have hnodes_get : ∀ j (hj : j < L.length),
      nodes[j]'(by simpa [hnodes_def] using hj) = termToDagNode L L[j] := fun j hj => by
    simp [hnodes_def]
  have heval_eq : ∀ i (hi : i < L.length),
      (evalDag nodes)[i]'(by rw [evalDag_length]; simpa [hnodes_def] using hi) = L[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hin : i < nodes.length := by simpa [hnodes_def] using hi
      have hnd : nodes[i] = termToDagNode L L[i] := by simp [hnodes_def]
      have hmem_i : L[i] ∈ L := List.getElem_mem hi
      have hnorm_i := hL_norm L[i] hmem_i
      cases hu : L[i] with
      | var x =>
        have ht : nodes[i].tag = 0 := by rw [hnd, hu]; rfl
        rw [evalDag_getElem_eq_var hin ht]; rw [hnd, hu]; rfl
      | name a =>
        have ht : nodes[i].tag = 1 := by rw [hnd, hu]; rfl
        rw [evalDag_getElem_eq_name hin ht]; rw [hnd, hu]; rfl
      | pk k =>
        have ht : nodes[i].tag = 2 := by rw [hnd, hu]; rfl
        rcases evalDag_getElem_eq_pk hwf hin ht with ⟨h1, _, heq⟩
        rw [heq]
        have ha1 : nodes[i].arg1 = L.idxOf (.name k) := by rw [hnd, hu]; rfl
        have h1l : nodes[i].arg1 < L.length := lt_trans h1 hi
        have hnd1 : nodes[nodes[i].arg1]'(by simpa [hnodes_def] using h1l) =
            termToDagNode L (.name k) := by
          have hL1 : L[nodes[i].arg1]'h1l = .name k := by
            have h1' : L[nodes[i].arg1]? = some (.name k) := by
              rw [ha1, List.getElem?_eq_getElem (by rw [← ha1]; exact h1l), List.getElem_idxOf]
            rw [List.getElem?_eq_getElem h1l] at h1'
            exact Option.some.inj h1'
          rw [hnodes_get _ h1l, hL1]
        rw [hnd1]; rfl
      | pair u v =>
        have ht : nodes[i].tag = 3 := by rw [hnd, hu]; rfl
        rcases evalDag_getElem_eq_pair hwf hin ht with ⟨h1, h2, heq⟩
        rw [heq, ih _ h1 (lt_trans h1 hi), ih _ h2 (lt_trans h2 hi)]
        have ha1 : nodes[i].arg1 = L.idxOf u := by rw [hnd, hu]; rfl
        have ha2 : nodes[i].arg2 = L.idxOf v := by rw [hnd, hu]; rfl
        simp [ha1, ha2, List.getElem_idxOf]
      | senc u v =>
        have ht : nodes[i].tag = 4 := by rw [hnd, hu]; rfl
        rcases evalDag_getElem_eq_senc hwf hin ht with ⟨h1, h2, heq⟩
        rw [heq, ih _ h1 (lt_trans h1 hi), ih _ h2 (lt_trans h2 hi)]
        have ha1 : nodes[i].arg1 = L.idxOf u := by rw [hnd, hu]; rfl
        have ha2 : nodes[i].arg2 = L.idxOf v := by rw [hnd, hu]; rfl
        simp [ha1, ha2, List.getElem_idxOf]
      | aenc u k =>
        have ht : nodes[i].tag = 5 := by rw [hnd, hu]; rfl
        rcases evalDag_getElem_eq_aenc hwf hin ht with ⟨h1, h2, ht2, hk, _, heq⟩
        rw [heq, ih _ h1 (lt_trans h1 hi)]
        have ha1 : nodes[i].arg1 = L.idxOf u := by rw [hnd, hu]; rfl
        have ha2 : nodes[i].arg2 = L.idxOf (.pk k) := by rw [hnd, hu]; rfl
        have h2l : nodes[i].arg2 < L.length := lt_trans h2 hi
        have hnd2 : nodes[nodes[i].arg2]'(by simpa [hnodes_def] using h2l) =
            termToDagNode L (.pk k) := by
          have hL2 : L[nodes[i].arg2]'h2l = .pk k := by
            have h2' : L[nodes[i].arg2]? = some (.pk k) := by
              rw [ha2, List.getElem?_eq_getElem (by rw [← ha2]; exact h2l), List.getElem_idxOf]
            rw [List.getElem?_eq_getElem h2l] at h2'
            exact Option.some.inj h2'
          rw [hnodes_get _ h2l, hL2]
        have ha21 : nodes[nodes[i].arg2].arg1 = L.idxOf (.name k) := by rw [hnd2]; rfl
        have h21l : nodes[nodes[i].arg2].arg1 < L.length := lt_trans hk h2l
        have hnd21 : nodes[nodes[nodes[i].arg2].arg1]'(by simpa [hnodes_def] using h21l) =
            termToDagNode L (.name k) := by
          have hL21 : L[nodes[nodes[i].arg2].arg1]'h21l = .name k := by
            have h21' : L[nodes[nodes[i].arg2].arg1]? = some (.name k) := by
              rw [ha21, List.getElem?_eq_getElem (by rw [← ha21]; exact h21l), List.getElem_idxOf]
            rw [List.getElem?_eq_getElem h21l] at h21'
            exact Option.some.inj h21'
          rw [hnodes_get _ h21l, hL21]
        simp [ha1, hnd21, termToDagNode, List.getElem_idxOf]
      | xor ls =>
        have ht : nodes[i].tag = 6 := by rw [hnd, hu]; rfl
        have hsf := ((evalDag_injective_and_xor hwf).2 i hin ht).2
        have hnorm_xor : Term.IsNormalized 0 (.xor ls) := hu ▸ hnorm_i
        have hsp := Term.isNormalized_xor_spec hnorm_xor
        rw [← (isNormalized_evalDag hwf hin).nf_eq, ← hnorm_xor.nf_eq,
          Term.nf_eq_iff_stdFactors_eq, (isNormalized_evalDag hwf hin).nf_eq,
          hnorm_xor.nf_eq, hsf, hsp.2.2.2]
        have hfac : nodes[i].factors = ((ls.map L.idxOf).toFinset).sort (· ≤ ·) := by
          rw [hnd, hu]; rfl
        have hall := (evalDag_getElem_eq_xor hwf hin ht).2.2.1
        ext w
        simp only [List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨f, hf, rfl⟩
          have hfl := (hall f hf).1
          rw [evalDag_getD_eq_getElem nodes (lt_trans hfl hin), ih f hfl (lt_trans hfl hi)]
          rw [hfac, Finset.mem_sort, List.mem_toFinset, List.mem_map] at hf
          rcases hf with ⟨u, hul, rfl⟩
          simpa [List.getElem_idxOf] using hul
        · intro hw
          have hwm : w ∈ L := hT_closed L[i] hmem_i w (by
            rw [hu]; exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors hnorm_xor (by simp)).mpr
                (by rw [hsp.2.2.2]; exact List.mem_toFinset.mpr hw)))
          have hfm : L.idxOf w ∈ nodes[i].factors := by
            rw [hfac, Finset.mem_sort, List.mem_toFinset]
            exact List.mem_map_of_mem hw
          have hfl := (hall _ hfm).1
          refine ⟨L.idxOf w, hfm, ?_⟩
          rw [evalDag_getD_eq_getElem nodes (lt_trans hfl hin), ih _ hfl (lt_trans hfl hi),
            List.getElem_idxOf]
  refine ⟨hwf, ?_, ?_, ?_⟩
  · simp [hnodes_def, hL_len, T]
  · ext w
    simp only [List.mem_toFinset, List.mem_iff_getElem, evalDag_length]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hil : i < L.length := by simpa [hnodes_def] using hi
      rw [heval_eq i hil]
      exact (hL_mem L[i]).mp (List.getElem_mem hil)
    · intro hw
      have hwm : w ∈ L := (hL_mem w).mpr hw
      have hidx := List.idxOf_lt_length_iff.mpr hwm
      refine ⟨L.idxOf w, by simpa [hnodes_def] using hidx, ?_⟩
      rw [heval_eq _ hidx, List.getElem_idxOf]
  · intro u hu
    have hum : u ∈ L := (hL_mem u).mpr hu
    have hidx := List.idxOf_lt_length_iff.mpr hum
    refine ⟨L.idxOf u, by simpa [hnodes_def] using hidx, ?_⟩
    rw [heval_eq _ hidx, List.getElem_idxOf]

/-! ### Native multi-tape polynomial-time certificates -/

open ComputableInPolyTime

/-- One downward reachability step `downStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_downStep :
    ComputableInPolyTime (fun p : List DagNode × List Bool => downStep p.1 p.2)
      (encPair (encList encDagNode) encBits) encBits := by
  unfold downStep
  refine mapToBitsWithInput (by fun_prop) ?_
  have h1 : ComputableInPolyTime
      (fun q : (List DagNode × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (List DagNode × List Bool) × ℕ =>
        (List.range q.1.1.length).any (fun p =>
          q.1.2.getD p false &&
          let nd := q.1.1.getD p defaultDagNode
          (decide (nd.tag = 2) && decide (nd.arg1 = q.2)) ||
          ((decide (nd.tag = 3) || decide (nd.tag = 4)) &&
            (decide (nd.arg1 = q.2) || decide (nd.arg2 = q.2))) ||
          (decide (nd.tag = 5) && (decide (nd.arg1 = q.2) || decide (nd.arg2 = q.2))) ||
          (decide (nd.tag = 6) && nd.factors.contains q.2)))
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool := by
    refine anyWithInput (by fun_prop) ?_
    have hnd : ComputableInPolyTime
        (fun r : ((List DagNode × List Bool) × ℕ) × ℕ => r.1.1.1.getD r.2 defaultDagNode)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
        encDagNode := by fun_prop
    have hj_bin : ComputableInPolyTime
        (fun r : ((List DagNode × List Bool) × ℕ) × ℕ => r.1.2)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
        encNat :=
      unary_to_binary.comp (by fun_prop)
    have hcont : ComputableInPolyTime
        (fun r : ((List DagNode × List Bool) × ℕ) × ℕ =>
          (r.1.1.1.getD r.2 defaultDagNode).factors.contains r.1.2)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary) encBool :=
      contains (encDagNode_factors_polyTime hnd) hj_bin
    have ha1 : ComputableInPolyTime
        (fun r : ((List DagNode × List Bool) × ℕ) × ℕ =>
          decide ((r.1.1.1.getD r.2 defaultDagNode).arg1 = r.1.2))
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary) encBool :=
      decide_eq' (encDagNode_arg1_polyTime hnd) hj_bin
    have ha2 : ComputableInPolyTime
        (fun r : ((List DagNode × List Bool) × ℕ) × ℕ =>
          decide ((r.1.1.1.getD r.2 defaultDagNode).arg2 = r.1.2))
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary) encBool :=
      decide_eq' (encDagNode_arg2_polyTime hnd) hj_bin
    fun_prop
  exact bool_or' h1 h2

/-- Computing `downClosure` on `(nodes, init)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_downClosure :
    ComputableInPolyTime (fun p : List DagNode × List Bool => downClosure p.1 p.2)
      (encPair (encList encDagNode) encBits) encBits := by
  unfold downClosure
  refine iterateWith (fst _ _) (by fun_prop) (snd _ _) computableInPolyTime_downStep
    (bound := fun p : List DagNode × List Bool => max p.1.length p.2.length) ?_ ?_
  · have h1 : PolyBounded
        (fun p : List DagNode × List Bool => (encPair (encList encDagNode) encBits p).length)
        (fun p => p.1.length) := by
      simpa using (by fun_prop : ComputableInPolyTime
        (fun p : List DagNode × List Bool => p.1.length)
        (encPair (encList encDagNode) encBits) encUnary).polyBounded
    have h2 : PolyBounded
        (fun p : List DagNode × List Bool => (encPair (encList encDagNode) encBits p).length)
        (fun p => p.2.length) := by
      simpa using (by fun_prop : ComputableInPolyTime
        (fun p : List DagNode × List Bool => p.2.length)
        (encPair (encList encDagNode) encBits) encUnary).polyBounded
    exact (h1.add h2).mono (fun _ => by omega)
  · intro p i _
    cases i with
    | zero => simp [encBits]
    | succ i =>
      rw [Function.iterate_succ_apply']
      simp [encBits, downStep_length]

end Papers.arxiv_2506_24072

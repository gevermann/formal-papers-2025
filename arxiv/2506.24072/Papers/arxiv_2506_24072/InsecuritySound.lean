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

public import Papers.arxiv_2506_24072.InsecurityCheck
import Mathlib.Tactic.FinCases

/-!
# Soundness of the NP Verifier for `K`-Bounded Protocol Insecurity

This module proves the soundness direction (`insecurityCheck_sound`) for the polynomial-time
verifier `insecurityCheck` from `Papers.arxiv_2506_24072.InsecurityCheck`, showing that whenever
`insecurityCheck K (dp, w) = true`, the DAG protocol `dp` is well-formed and admits a valid
`K`-bounded attack revealing `Term.name 1` (`dp ∈ dagKBoundedInsecurity K`).

## Main results

* `Papers.arxiv_2506_24072.dpToSessCheck_sound`: `dpToSess` embeds `dp.nodes` identically into
  `sessNodes`.
* `Papers.arxiv_2506_24072.sessionCheck_sound`: each accepted `DagSessionWitness` induces a
  valid `Session` whose instantiated steps match `tauMap`.
* `Papers.arxiv_2506_24072.insecurityCheck_sound`: `insecurityCheck K (dp, w) = true` implies
  `dp ∈ dagKBoundedInsecurity K`.
-/

public section

namespace Papers.arxiv_2506_24072

/-! ### Auxiliary list, XOR, and DAG lemmas -/

private theorem list_getD_eq'' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Two strictly increasing lists over a linear order with equal underlying `Finset`s are equal. -/
theorem list_eq_of_pairwise_lt_of_toFinset_eq {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      l₁.toFinset = l₂.toFinset → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, h => by
    have hb : b ∈ ([] : List α).toFinset := h ▸ List.mem_toFinset.mpr List.mem_cons_self
    simp at hb
  | a :: as, [], _, _, h => by
    have ha : a ∈ ([] : List α).toFinset := h.symm ▸ List.mem_toFinset.mpr List.mem_cons_self
    simp at ha
  | a :: as, b :: bs, h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have ha_in : a ∈ b :: bs := List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr List.mem_cons_self)
    have hb_in : b ∈ a :: as :=
      List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
    have hab : a = b := by
      rcases List.mem_cons.mp ha_in with rfl | habs
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hbas
        · rfl
        · exact absurd (lt_trans (h2.1 a habs) (h1.1 b hbas)) (lt_irrefl b)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt_of_toFinset_eq h1.2 h2.2 ?_
    ext x
    simp only [List.mem_toFinset]
    have hmem : x ∈ a :: as ↔ x ∈ a :: bs := by
      simpa [List.mem_toFinset] using congrArg (fun s => x ∈ s) h
    constructor
    · intro hx
      have hne : x ≠ a := ne_of_gt (h1.1 x hx)
      rcases List.mem_cons.mp (hmem.mp (List.mem_cons_of_mem a hx)) with rfl | hxb
      · exact absurd rfl hne
      · exact hxb
    · intro hx
      have hne : x ≠ a := ne_of_gt (h2.1 x hx)
      rcases List.mem_cons.mp (hmem.mpr (List.mem_cons_of_mem a hx)) with rfl | hxa
      · exact absurd rfl hne
      · exact hxa

/-- Membership in `Term.symmDiffBiFold` over a duplicate-free list equals odd membership parity. -/
theorem mem_symmDiffBiFold_iff_count_odd {α β : Type*} [DecidableEq α] [DecidableEq β]
    {l : List α} (hnd : l.Nodup) (g : α → Finset β) (x : β) :
    x ∈ Term.symmDiffBiFold l.toFinset g ↔
      (l.map (fun a => decide (x ∈ g a))).count true % 2 = 1 := by
  induction l with
  | nil => simp [Term.symmDiffBiFold_empty]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Term.symmDiffBiFold_insert (by simpa using hnd.1),
      Finset.mem_symmDiff, ih hnd.2, List.map_cons, List.count_cons]
    by_cases hxa : x ∈ g a
    · simp only [hxa, decide_true, beq_self_eq_true, ↓reduceIte, true_and, not_true_eq_false,
        and_false, or_false]
      omega
    · simp only [hxa, decide_false, false_and, not_false_eq_true, and_true, false_or]
      simp

/-- Structural characterization of a well-formed `tag = 6` (`xor`) DAG node. -/
theorem evalDag_getElem_eq_xor_list {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (ht6 : nodes[i].tag = 6) :
    ∃ ts : List (Term ℕ ℕ ℕ),
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) = .xor ts ∧
      ts.Pairwise (· < ·) ∧
      2 ≤ ts.length ∧
      ts.toFinset = (nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset ∧
      ∀ u ∈ ts, u.IsStandard ∧ u ≠ .name 0 ∧ Term.IsNormalized 0 u := by
  have hnorm := isNormalized_evalDag hwf hi
  have hspec := (evalDag_injective_and_xor hwf).2 i hi ht6
  cases hte : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) with
  | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
    exact absurd (hte ▸ trivial) hspec.1
  | xor ts =>
    have hxn := Term.isNormalized_xor_spec (hte ▸ hnorm)
    refine ⟨ts, rfl, Term.isNormalized_xor_pairwise (hte ▸ hnorm), hxn.1, ?_, hxn.2.2.1⟩
    rw [← hxn.2.2.2, ← hte, hspec.2]

/-- Strictly increasing lists are duplicate-free. -/
private theorem pairwise_lt_nodup {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· < ·)) : l.Nodup :=
  List.Pairwise.imp (fun hab => ne_of_lt hab) h

/-! ### Soundness of `dpToSessCheck` -/

/-- If `dpToSessCheck` passes on well-formed DAGs `dpNodes` and `sessNodes`, then `dpToSess` maps
every node of `dpNodes` to a node of `sessNodes` with the exact same evaluated term. -/
theorem dpToSessCheck_sound {dpNodes sessNodes : List DagNode} {dpToSess : List ℕ}
    (hwf_dp : DagWellFormed dpNodes) (hwf_sess : DagWellFormed sessNodes)
    (hchk : dpToSessCheck dpNodes sessNodes dpToSess = true) :
    dpToSess.length = dpNodes.length ∧
    (∀ i < dpNodes.length, dpToSess.getD i 0 < sessNodes.length) ∧
    ∀ i (hi : i < dpNodes.length),
      (evalDag sessNodes).getD (dpToSess.getD i 0) (.name 0) =
        (evalDag dpNodes)[i]'(by rw [evalDag_length]; exact hi) := by
  rw [dpToSessCheck_eq_true_iff] at hchk
  rcases hchk with ⟨hlen, hlt_all, hnodes⟩
  have hlt : ∀ i < dpNodes.length, dpToSess.getD i 0 < sessNodes.length := by
    intro i hi
    rw [list_getD_eq'' dpToSess 0 (by omega)]
    exact hlt_all _ (List.getElem_mem (by omega))
  refine ⟨hlen, hlt, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hki : dpToSess.getD i 0 < sessNodes.length := hlt i hi
    rw [evalDag_getD_eq_getElem sessNodes hki]
    have hni := hnodes i hi
    rw [list_getD_eq'' dpNodes defaultDagNode hi,
      list_getD_eq'' sessNodes defaultDagNode hki] at hni
    rcases hni with ⟨htag_eq, hbody⟩
    have hle := dagWellFormed_tag_le hwf_dp hi
    have hc : dpNodes[i].tag = 0 ∨ dpNodes[i].tag = 1 ∨ dpNodes[i].tag = 2 ∨ dpNodes[i].tag = 3 ∨
        dpNodes[i].tag = 4 ∨ dpNodes[i].tag = 5 ∨ dpNodes[i].tag = 6 := by omega
    rcases hc with ht | ht | ht | ht | ht | ht | ht
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 0 := htag_eq.trans ht
      simp only [ht, decide_true, Bool.true_or, ↓reduceIte, decide_eq_true_eq] at hbody
      rw [evalDag_getElem_eq_var hki ht', evalDag_getElem_eq_var hi ht, hbody]
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 1 := htag_eq.trans ht
      simp only [ht, decide_true, Bool.or_true, ↓reduceIte, decide_eq_true_eq] at hbody
      rw [evalDag_getElem_eq_name hki ht', evalDag_getElem_eq_name hi ht, hbody]
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 2 := htag_eq.trans ht
      have hbody : sessNodes[dpToSess.getD i 0].arg1 = dpToSess.getD dpNodes[i].arg1 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_pk hwf_dp hi ht with ⟨h1, ht1, heq⟩
      rcases evalDag_getElem_eq_pk hwf_sess hki ht' with ⟨h1', ht1', heq'⟩
      have h1l : dpNodes[i].arg1 < dpNodes.length := lt_trans h1 hi
      have h1eq := ih _ h1 h1l
      rw [evalDag_getElem_eq_name h1l ht1, ← hbody,
        evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki),
        evalDag_getElem_eq_name (lt_trans h1' hki) ht1'] at h1eq
      simp only [Term.name.injEq] at h1eq
      rw [heq', heq, h1eq]
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 3 := htag_eq.trans ht
      have hbody : sessNodes[dpToSess.getD i 0].arg1 = dpToSess.getD dpNodes[i].arg1 0 ∧
          sessNodes[dpToSess.getD i 0].arg2 = dpToSess.getD dpNodes[i].arg2 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_pair hwf_dp hi ht with ⟨h1, h2, heq⟩
      rcases evalDag_getElem_eq_pair hwf_sess hki ht' with ⟨h1', h2', heq'⟩
      rw [heq', heq, ← evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki),
        ← evalDag_getD_eq_getElem sessNodes (lt_trans h2' hki),
        hbody.1, hbody.2, ih _ h1 (lt_trans h1 hi), ih _ h2 (lt_trans h2 hi)]
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 4 := htag_eq.trans ht
      have hbody : sessNodes[dpToSess.getD i 0].arg1 = dpToSess.getD dpNodes[i].arg1 0 ∧
          sessNodes[dpToSess.getD i 0].arg2 = dpToSess.getD dpNodes[i].arg2 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_senc hwf_dp hi ht with ⟨h1, h2, heq⟩
      rcases evalDag_getElem_eq_senc hwf_sess hki ht' with ⟨h1', h2', heq'⟩
      rw [heq', heq, ← evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki),
        ← evalDag_getD_eq_getElem sessNodes (lt_trans h2' hki),
        hbody.1, hbody.2, ih _ h1 (lt_trans h1 hi), ih _ h2 (lt_trans h2 hi)]
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 5 := htag_eq.trans ht
      have hbody : sessNodes[dpToSess.getD i 0].arg1 = dpToSess.getD dpNodes[i].arg1 0 ∧
          sessNodes[dpToSess.getD i 0].arg2 = dpToSess.getD dpNodes[i].arg2 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_aenc hwf_dp hi ht with ⟨h1, h2, ht2, hk, _, heq⟩
      rcases evalDag_getElem_eq_aenc hwf_sess hki ht' with ⟨h1', h2', ht2', hk', _, heq'⟩
      have h1eq := ih _ h1 (lt_trans h1 hi)
      have h2eq := ih _ h2 (lt_trans h2 hi)
      rcases evalDag_getElem_eq_pk hwf_dp (lt_trans h2 hi) ht2 with ⟨_, _, hpk⟩
      rcases evalDag_getElem_eq_pk hwf_sess (lt_trans h2' hki) ht2' with ⟨_, _, hpk'⟩
      rw [← hbody.2, evalDag_getD_eq_getElem sessNodes (lt_trans h2' hki), hpk', hpk] at h2eq
      simp only [Term.pk.injEq] at h2eq
      rw [heq', heq, ← evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki),
        hbody.1, h1eq, h2eq]
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 6 := htag_eq.trans ht
      have hbody : sessNodes[dpToSess.getD i 0].factors.length = dpNodes[i].factors.length ∧
          ∀ f ∈ dpNodes[i].factors,
            dpToSess.getD f 0 ∈ sessNodes[dpToSess.getD i 0].factors := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_xor hwf_dp hi ht with ⟨_, hinc, hall, _⟩
      rcases evalDag_getElem_eq_xor hwf_sess hki ht' with ⟨_, hinc', hall', _⟩
      have hnd_fac : dpNodes[i].factors.Nodup := pairwise_lt_nodup hinc
      have hnd_fac' : sessNodes[dpToSess.getD i 0].factors.Nodup := pairwise_lt_nodup hinc'
      have hmap_nd : (dpNodes[i].factors.map (fun f => dpToSess.getD f 0)).Nodup := by
        refine List.Nodup.map_on (fun f₁ hf₁ f₂ hf₂ hfeq => ?_) hnd_fac
        have hf1 := (hall f₁ hf₁).1
        have hf2 := (hall f₂ hf₂).1
        have he1 := ih f₁ hf1 (lt_trans hf1 hi)
        have he2 := ih f₂ hf2 (lt_trans hf2 hi)
        rw [hfeq] at he1
        exact (evalDag_nodup hwf_dp).getElem_inj_iff.mp (he1.symm.trans he2)
      have hfac_eq :
          (dpNodes[i].factors.map (fun f => dpToSess.getD f 0)).toFinset =
            sessNodes[dpToSess.getD i 0].factors.toFinset := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨f, hf, rfl⟩
          exact List.mem_toFinset.mpr (hbody.2 f hf)
        · rw [List.toFinset_card_of_nodup hmap_nd, List.toFinset_card_of_nodup hnd_fac',
            List.length_map, hbody.1]
      have hsf := ((evalDag_injective_and_xor hwf_dp).2 i hi ht).2
      have hsf' := ((evalDag_injective_and_xor hwf_sess).2 (dpToSess.getD i 0) hki ht').2
      rw [← (isNormalized_evalDag hwf_sess hki).nf_eq, ← (isNormalized_evalDag hwf_dp hi).nf_eq,
        Term.nf_eq_iff_stdFactors_eq, (isNormalized_evalDag hwf_sess hki).nf_eq,
        (isNormalized_evalDag hwf_dp hi).nf_eq, hsf', hsf]
      ext u
      simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgm : g ∈ (dpNodes[i].factors.map (fun f => dpToSess.getD f 0)).toFinset := by
          rw [hfac_eq]; exact List.mem_toFinset.mpr hg
        rw [List.mem_toFinset, List.mem_map] at hgm
        rcases hgm with ⟨f, hf, rfl⟩
        have hfl := (hall f hf).1
        refine ⟨f, hf, ?_⟩
        rw [evalDag_getD_eq_getElem dpNodes (lt_trans hfl hi), ← ih f hfl (lt_trans hfl hi)]
      · rintro ⟨f, hf, rfl⟩
        have hfl := (hall f hf).1
        refine ⟨dpToSess.getD f 0, hbody.2 f hf, ?_⟩
        rw [evalDag_getD_eq_getElem dpNodes (lt_trans hfl hi), ih f hfl (lt_trans hfl hi)]

/-! ### Soundness of `sessionCheck` -/

/-- Downward subterm closure is preserved under child indices in a well-formed DAG. -/
private theorem downClosure_of_child {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {idxs : List ℕ} (hidxs : ∀ u ∈ idxs, u < nodes.length)
    {i c : ℕ} (hi : i < nodes.length) (hc : c < nodes.length)
    (hreach : (downClosure nodes (initMaskOfIndices nodes.length idxs)).getD i false = true)
    (hsub : (evalDag nodes)[c]'(by rw [evalDag_length]; exact hc) ∈
      Term.subterms idKey ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi))) :
    (downClosure nodes (initMaskOfIndices nodes.length idxs)).getD c false = true := by
  rw [downClosure_initMask_getD_iff hwf hidxs hi] at hreach
  rw [downClosure_initMask_getD_iff hwf hidxs hc]
  rcases Term.mem_subtermsSet.mp hreach with ⟨u, hu, hui⟩
  exact Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui hsub⟩

/-- Soundness of `sessionCheck`: an accepted `DagSessionWitness` defines a valid `Session`
whose `honSubst` agrees with `sw.tauMap` on every node reachable from the role's step terms. -/
theorem sessionCheck_sound {dp : DagProtocol} {sessNodes : List DagNode}
    {dpRank sessRank : List ℕ} {sw : DagSessionWitness}
    (hwf_dp : dp.WellFormed) (hwf_sess : DagWellFormed sessNodes)
    (hdpR : dagRankCheck dp.nodes dpRank = true)
    (hsessR : dagRankCheck sessNodes sessRank = true)
    (hchk : sessionCheck dp.nodes sessNodes dpRank sessRank dp.roles sw = true) :
    ∃ (hri : sw.roleIdx < dp.roles.length) (τ : Subst ℕ ℕ ℕ),
      let r := dp.roles[sw.roleIdx]'hri
      let role := r.toRole dp.nodes
      Session.Valid 0 dp.toProtocol ⟨role, τ⟩ ∧
      sw.tauMap.length = dp.nodes.length ∧
      (∀ i < dp.nodes.length, sw.tauMap.getD i 0 < sessNodes.length) ∧
      (∀ p ∈ r.steps,
        (evalDag sessNodes).getD (sw.tauMap.getD p.1 0) (.name 0) =
          τ.apply ((evalDag dp.nodes).getD p.1 (.name 0)) ∧
        (evalDag sessNodes).getD (sw.tauMap.getD p.2 0) (.name 0) =
          τ.apply ((evalDag dp.nodes).getD p.2 (.name 0))) := by
  have hdpR_snd := (dagRankCheck_sound hwf_dp.1 hdpR).2
  have hsessR_snd := (dagRankCheck_sound hwf_sess hsessR).2
  rw [sessionCheck_eq_true_iff] at hchk
  rcases hchk with ⟨hri, hlen, hlt_all, hnodes⟩
  have hlt : ∀ i < dp.nodes.length, sw.tauMap.getD i 0 < sessNodes.length := by
    intro i hi
    rw [list_getD_eq'' sw.tauMap 0 (by omega)]
    exact hlt_all _ (List.getElem_mem (by omega))
  let r := dp.roles[sw.roleIdx]'hri
  let role := r.toRole dp.nodes
  have hr_valid : r.IndicesValid dp.nodes.length := hwf_dp.2.2.1 r (List.getElem_mem hri)
  have hstep_sub : ∀ k ∈ roleStepIndices r.steps, k < dp.nodes.length :=
    roleStepIndices_subset hr_valid.2
  let reach := downClosure dp.nodes (initMaskOfIndices dp.nodes.length (roleStepIndices r.steps))
  have hreach_iff : ∀ i (hi : i < dp.nodes.length),
      reach.getD i false = true ↔
        (evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi) ∈
          Term.subtermsSet idKey (stepTerms role.steps) := by
    intro i hi
    rw [downClosure_initMask_getD_iff hwf_dp.1 hstep_sub hi, roleStepIndices_eval,
      DagRole.toRole_steps]
  let τ : Subst ℕ ℕ ℕ :=
    Subst.ofFun (role.agVars ∪ role.intVars) (fun x =>
      if h : ∃ v, ∃ hv : v < dp.nodes.length,
          (dp.nodes[v]'hv).tag = 0 ∧ (dp.nodes[v]'hv).arg1 = x then
        (evalDag sessNodes).getD (sw.tauMap.getD h.choose 0) (.name 0)
      else .var x)
  have hvar_unique : ∀ v₁ v₂ (h1 : v₁ < dp.nodes.length) (h2 : v₂ < dp.nodes.length),
      dp.nodes[v₁].tag = 0 → dp.nodes[v₂].tag = 0 → dp.nodes[v₁].arg1 = dp.nodes[v₂].arg1 →
      v₁ = v₂ := by
    intro v₁ v₂ h1 h2 ht1 ht2 haeq
    have heq : (evalDag dp.nodes)[v₁]'(by rw [evalDag_length]; exact h1) =
        (evalDag dp.nodes)[v₂]'(by rw [evalDag_length]; exact h2) := by
      rw [evalDag_getElem_eq_var h1 ht1, evalDag_getElem_eq_var h2 ht2, haeq]
    exact (evalDag_nodup hwf_dp.1).getElem_inj_iff.mp heq
  have hvar_node : ∀ x ∈ Term.varsSet (stepTerms role.steps),
      ∃ v, ∃ hv : v < dp.nodes.length,
        dp.nodes[v].tag = 0 ∧ dp.nodes[v].arg1 = x ∧ reach.getD v false = true := by
    intro x hx
    rcases Term.mem_varsSet.mp hx with ⟨u, hu, hxu⟩
    have hvar_sub : Term.var x ∈ Term.subterms idKey u := Term.var_mem_subterms_of_mem_vars hxu
    have hvar_in_st : Term.var x ∈ Term.subtermsSet idKey (stepTerms role.steps) :=
      Term.mem_subtermsSet.mpr ⟨u, hu, hvar_sub⟩
    have hu_in_dag : u ∈ (evalDag dp.nodes).toFinset := by
      rw [DagRole.toRole_steps, ← roleStepIndices_eval dp.nodes r.steps, List.mem_toFinset,
        List.mem_map] at hu
      rcases hu with ⟨k, hk, rfl⟩
      rw [evalDag_getD_eq_getElem dp.nodes (hstep_sub k hk)]
      exact List.mem_toFinset.mpr (List.getElem_mem _)
    have hvar_in_dag : Term.var x ∈ (evalDag dp.nodes).toFinset := by
      rw [List.mem_toFinset, List.mem_iff_getElem] at hu_in_dag
      rcases hu_in_dag with ⟨k, hk, rfl⟩
      exact subterms_evalDag_subset hwf_dp.1 (by simpa [evalDag_length] using hk) hvar_sub
    rw [List.mem_toFinset, List.mem_iff_getElem] at hvar_in_dag
    rcases hvar_in_dag with ⟨v, hv, hveq⟩
    have hvl : v < dp.nodes.length := by simpa [evalDag_length] using hv
    have ht0 : dp.nodes[v].tag = 0 := by
      have hct := evalDag_ctorTag hwf_dp.1 hvl; rw [hveq] at hct; exact hct.symm
    have harg : dp.nodes[v].arg1 = x := by
      rw [evalDag_getElem_eq_var hvl ht0] at hveq
      exact Term.var.inj hveq
    refine ⟨v, hvl, ht0, harg, (hreach_iff v hvl).mpr (by rw [hveq]; exact hvar_in_st)⟩
  have htau_var_eq : ∀ v (hv : v < dp.nodes.length), dp.nodes[v].tag = 0 →
      dp.nodes[v].arg1 ∈ Term.varsSet (stepTerms role.steps) →
      τ.toFun dp.nodes[v].arg1 = (evalDag sessNodes).getD (sw.tauMap.getD v 0) (.name 0) := by
    intro v hv ht0 hmem
    have hdom : dp.nodes[v].arg1 ∈ role.agVars ∪ role.intVars := by
      rw [Finset.mem_union]
      exact (Role.mem_stepVars_iff_mem_agVars_or_intVars role _).mp hmem
    have hex : ∃ w, ∃ hw : w < dp.nodes.length,
        (dp.nodes[w]'hw).tag = 0 ∧ (dp.nodes[w]'hw).arg1 = dp.nodes[v].arg1 :=
      ⟨v, hv, ht0, rfl⟩
    rw [Subst.ofFun_apply_of_mem hdom]
    simp only [hex, ↓reduceDIte]
    have hch_eq : hex.choose = v :=
      hvar_unique hex.choose v hex.choose_spec.1 hv hex.choose_spec.2.1 ht0 hex.choose_spec.2.2
    rw [hch_eq]
  have htau_eval : ∀ i (hi : i < dp.nodes.length), reach.getD i false = true →
      (evalDag sessNodes).getD (sw.tauMap.getD i 0) (.name 0) =
        τ.apply ((evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hri_reach
      have hki : sw.tauMap.getD i 0 < sessNodes.length := hlt i hi
      have hni := hnodes i hi
      simp only [list_getD_eq'' dp.roles defaultDagRole hri,
        list_getD_eq'' dp.nodes defaultDagNode hi,
        list_getD_eq'' sessNodes defaultDagNode hki,
        Bool.or_eq_true, decide_eq_true_eq] at hni
      rcases hni with hfalse | hbody
      · change reach.getD i false = false at hfalse
        rw [hri_reach] at hfalse; cases hfalse
      have hle := dagWellFormed_tag_le hwf_dp.1 hi
      have hc : dp.nodes[i].tag = 0 ∨ dp.nodes[i].tag = 1 ∨ dp.nodes[i].tag = 2 ∨
          dp.nodes[i].tag = 3 ∨ dp.nodes[i].tag = 4 ∨ dp.nodes[i].tag = 5 ∨
          dp.nodes[i].tag = 6 := by omega
      rcases hc with ht | ht | ht | ht | ht | ht | ht
      · rw [evalDag_getElem_eq_var hi ht, Subst.apply_var]
        have hst := (hreach_iff i hi).mp hri_reach
        rw [evalDag_getElem_eq_var hi ht] at hst
        rcases Term.mem_subtermsSet.mp hst with ⟨u, hu, hvu⟩
        have hmem_v : dp.nodes[i].arg1 ∈ Term.varsSet (stepTerms role.steps) :=
          Term.mem_varsSet.mpr ⟨u, hu, Term.vars_subset_of_mem_subterms hvu (by simp)⟩
        exact (htau_var_eq i hi ht hmem_v).symm
      · have hbody : sessNodes[sw.tauMap.getD i 0].tag = 1 ∧
            sessNodes[sw.tauMap.getD i 0].arg1 = dp.nodes[i].arg1 := by
          simpa [-List.getD_eq_getElem?_getD, ht] using hbody
        rw [evalDag_getD_eq_getElem sessNodes hki, evalDag_getElem_eq_name hki hbody.1,
          evalDag_getElem_eq_name hi ht, Subst.apply_name, hbody.2]
      · have hbody : sessNodes[sw.tauMap.getD i 0].tag = 2 ∧
            sessNodes[sw.tauMap.getD i 0].arg1 = sw.tauMap.getD dp.nodes[i].arg1 0 := by
          simpa [-List.getD_eq_getElem?_getD, ht] using hbody
        rcases evalDag_getElem_eq_pk hwf_dp.1 hi ht with ⟨h1, ht1, heq⟩
        rcases evalDag_getElem_eq_pk hwf_sess hki hbody.1 with ⟨h1', ht1', heq'⟩
        have h1l : dp.nodes[i].arg1 < dp.nodes.length := lt_trans h1 hi
        have h1_reach : reach.getD dp.nodes[i].arg1 false = true :=
          downClosure_of_child hwf_dp.1 hstep_sub hi h1l hri_reach (by
            rw [heq, evalDag_getElem_eq_name h1l ht1]; simp)
        have h1eq := ih _ h1 h1l h1_reach
        rw [evalDag_getElem_eq_name h1l ht1, Subst.apply_name, ← hbody.2,
          evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki),
          evalDag_getElem_eq_name (lt_trans h1' hki) ht1'] at h1eq
        simp only [Term.name.injEq] at h1eq
        rw [evalDag_getD_eq_getElem sessNodes hki, heq', heq, Subst.apply_pk, h1eq]
      · have hbody : (sessNodes[sw.tauMap.getD i 0].tag = 3 ∧
            sessNodes[sw.tauMap.getD i 0].arg1 = sw.tauMap.getD dp.nodes[i].arg1 0) ∧
            sessNodes[sw.tauMap.getD i 0].arg2 = sw.tauMap.getD dp.nodes[i].arg2 0 := by
          simpa [-List.getD_eq_getElem?_getD, ht] using hbody
        rcases evalDag_getElem_eq_pair hwf_dp.1 hi ht with ⟨h1, h2, heq⟩
        rcases evalDag_getElem_eq_pair hwf_sess hki hbody.1.1 with ⟨h1', h2', heq'⟩
        have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
        have h1_reach := downClosure_of_child hwf_dp.1 hstep_sub hi h1l hri_reach (by
          rw [heq, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have h2_reach := downClosure_of_child hwf_dp.1 hstep_sub hi h2l hri_reach (by
          rw [heq, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        rw [evalDag_getD_eq_getElem sessNodes hki, heq', heq, Subst.apply_pair,
          ← evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki),
          ← evalDag_getD_eq_getElem sessNodes (lt_trans h2' hki),
          hbody.1.2, hbody.2, ih _ h1 h1l h1_reach, ih _ h2 h2l h2_reach]
      · have hbody : (sessNodes[sw.tauMap.getD i 0].tag = 4 ∧
            sessNodes[sw.tauMap.getD i 0].arg1 = sw.tauMap.getD dp.nodes[i].arg1 0) ∧
            sessNodes[sw.tauMap.getD i 0].arg2 = sw.tauMap.getD dp.nodes[i].arg2 0 := by
          simpa [-List.getD_eq_getElem?_getD, ht] using hbody
        rcases evalDag_getElem_eq_senc hwf_dp.1 hi ht with ⟨h1, h2, heq⟩
        rcases evalDag_getElem_eq_senc hwf_sess hki hbody.1.1 with ⟨h1', h2', heq'⟩
        have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
        have h1_reach := downClosure_of_child hwf_dp.1 hstep_sub hi h1l hri_reach (by
          rw [heq, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
        have h2_reach := downClosure_of_child hwf_dp.1 hstep_sub hi h2l hri_reach (by
          rw [heq, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        rw [evalDag_getD_eq_getElem sessNodes hki, heq', heq, Subst.apply_senc,
          ← evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki),
          ← evalDag_getD_eq_getElem sessNodes (lt_trans h2' hki),
          hbody.1.2, hbody.2, ih _ h1 h1l h1_reach, ih _ h2 h2l h2_reach]
      · have hbody : (sessNodes[sw.tauMap.getD i 0].tag = 5 ∧
            sessNodes[sw.tauMap.getD i 0].arg1 = sw.tauMap.getD dp.nodes[i].arg1 0) ∧
            sessNodes[sw.tauMap.getD i 0].arg2 = sw.tauMap.getD dp.nodes[i].arg2 0 := by
          simpa [-List.getD_eq_getElem?_getD, ht] using hbody
        rcases evalDag_getElem_eq_aenc hwf_dp.1 hi ht with ⟨h1, h2, ht2, hk, _, heq⟩
        rcases evalDag_getElem_eq_aenc hwf_sess hki hbody.1.1 with ⟨h1', h2', ht2', hk', _, heq'⟩
        have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
        rcases evalDag_getElem_eq_pk hwf_dp.1 h2l ht2 with ⟨_, _, hpk⟩
        rcases evalDag_getElem_eq_pk hwf_sess (lt_trans h2' hki) ht2' with ⟨_, _, hpk'⟩
        have h1_reach := downClosure_of_child hwf_dp.1 hstep_sub hi h1l hri_reach (by
          rw [heq, Term.subterms_aenc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Term.self_mem_subterms _ _))))
        have h2_reach := downClosure_of_child hwf_dp.1 hstep_sub hi h2l hri_reach (by
          rw [heq, hpk]; simp)
        have h1eq := ih _ h1 h1l h1_reach; have h2eq := ih _ h2 h2l h2_reach
        rw [← hbody.2, evalDag_getD_eq_getElem sessNodes (lt_trans h2' hki), hpk', hpk,
          Subst.apply_pk] at h2eq
        simp only [Term.pk.injEq] at h2eq
        rw [evalDag_getD_eq_getElem sessNodes hki, heq', heq, Subst.apply_aenc,
          ← evalDag_getD_eq_getElem sessNodes (lt_trans h1' hki), hbody.1.2, h1eq, h2eq]
      · have hbody : ((sessNodes[sw.tauMap.getD i 0].tag = 6 ∧
            sessNodes[sw.tauMap.getD i 0].factors.length = dp.nodes[i].factors.length) ∧
            ∀ f ∈ dp.nodes[i].factors,
              sw.tauMap.getD f 0 ∈ sessNodes[sw.tauMap.getD i 0].factors) ∧
            ∀ f₁ ∈ dp.nodes[i].factors, ∀ f₂ ∈ dp.nodes[i].factors,
              dpRank.getD f₂ 0 ≤ dpRank.getD f₁ 0 ∨
              sessRank.getD (sw.tauMap.getD f₁ 0) 0 < sessRank.getD (sw.tauMap.getD f₂ 0) 0 := by
          simpa [-List.getD_eq_getElem?_getD, ht] using hbody
        rcases hbody with ⟨⟨⟨ht', hflen⟩, hfmem⟩, hford⟩
        rcases evalDag_getElem_eq_xor_list hwf_dp.1 hi ht with ⟨ts, hts_eq, hts_pw, _, hts_set, _⟩
        rcases evalDag_getElem_eq_xor_list hwf_sess hki ht' with
          ⟨us, hus_eq, hus_pw, _, hus_set, _⟩
        rcases evalDag_getElem_eq_xor hwf_dp.1 hi ht with ⟨_, hinc, hall, _⟩
        rcases evalDag_getElem_eq_xor hwf_sess hki ht' with ⟨_, hinc', _, _⟩
        have hnd_fac : dp.nodes[i].factors.Nodup := pairwise_lt_nodup hinc
        have hnd_fac' : sessNodes[sw.tauMap.getD i 0].factors.Nodup := pairwise_lt_nodup hinc'
        have hfac_reach : ∀ f ∈ dp.nodes[i].factors, reach.getD f false = true := by
          intro f hf
          have hfl := (hall f hf).1
          have hfm_ts : (evalDag dp.nodes)[f]'(by rw [evalDag_length]; exact lt_trans hfl hi) ∈
              ts := by
            rw [← List.mem_toFinset, hts_set, List.mem_toFinset, List.mem_map]
            exact ⟨f, hf, evalDag_getD_eq_getElem dp.nodes (lt_trans hfl hi)⟩
          exact downClosure_of_child hwf_dp.1 hstep_sub hi (lt_trans hfl hi) hri_reach (by
            rw [hts_eq]
            have hnorm_xor := hts_eq ▸ isNormalized_evalDag hwf_dp.1 hi
            have hsp := Term.isNormalized_xor_spec hnorm_xor
            exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors hnorm_xor (by simp)).mpr
                (by rw [hsp.2.2.2]; exact List.mem_toFinset.mpr hfm_ts)))
        have hfac_mono : ∀ f₁ ∈ dp.nodes[i].factors, ∀ f₂ ∈ dp.nodes[i].factors,
            (evalDag dp.nodes).getD f₁ (.name 0) < (evalDag dp.nodes).getD f₂ (.name 0) →
            (evalDag sessNodes).getD (sw.tauMap.getD f₁ 0) (.name 0) <
              (evalDag sessNodes).getD (sw.tauMap.getD f₂ 0) (.name 0) := by
          intro f₁ hf₁ f₂ hf₂ hlt_t
          have h1l := lt_trans (hall f₁ hf₁).1 hi
          have h2l := lt_trans (hall f₂ hf₂).1 hi
          rw [evalDag_getD_eq_getElem dp.nodes h1l, evalDag_getD_eq_getElem dp.nodes h2l] at hlt_t
          have hdr := (hdpR_snd f₁ f₂ h1l h2l).mpr hlt_t
          have hsr : sessRank.getD (sw.tauMap.getD f₁ 0) 0 <
              sessRank.getD (sw.tauMap.getD f₂ 0) 0 := by
            rcases hford f₁ hf₁ f₂ hf₂ with hno | hok
            · omega
            · exact hok
          rw [evalDag_getD_eq_getElem sessNodes (hlt f₁ h1l),
            evalDag_getD_eq_getElem sessNodes (hlt f₂ h2l)]
          exact (hsessR_snd _ _ (hlt f₁ h1l) (hlt f₂ h2l)).mp hsr
        have hmap_nd : (dp.nodes[i].factors.map (fun f => sw.tauMap.getD f 0)).Nodup := by
          refine List.Nodup.map_on (fun f₁ hf₁ f₂ hf₂ heq => ?_) hnd_fac
          by_contra hne
          have h1l := lt_trans (hall f₁ hf₁).1 hi
          have h2l := lt_trans (hall f₂ hf₂).1 hi
          have hne_t : (evalDag dp.nodes)[f₁]'(by rw [evalDag_length]; exact h1l) ≠
              (evalDag dp.nodes)[f₂]'(by rw [evalDag_length]; exact h2l) :=
            fun h => hne ((evalDag_nodup hwf_dp.1).getElem_inj_iff.mp h)
          rcases lt_or_gt_of_ne hne_t with hlt1 | hlt2
          · have := hfac_mono f₁ hf₁ f₂ hf₂ (by
              rw [evalDag_getD_eq_getElem dp.nodes h1l, evalDag_getD_eq_getElem dp.nodes h2l]
              exact hlt1)
            rw [heq] at this; exact lt_irrefl _ this
          · have := hfac_mono f₂ hf₂ f₁ hf₁ (by
              rw [evalDag_getD_eq_getElem dp.nodes h1l, evalDag_getD_eq_getElem dp.nodes h2l]
              exact hlt2)
            rw [heq] at this; exact lt_irrefl _ this
        have hfac_set :
            (dp.nodes[i].factors.map (fun f => sw.tauMap.getD f 0)).toFinset =
              sessNodes[sw.tauMap.getD i 0].factors.toFinset := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rw [List.mem_toFinset, List.mem_map] at hx
            rcases hx with ⟨f, hf, rfl⟩
            exact List.mem_toFinset.mpr (hfmem f hf)
          · rw [List.toFinset_card_of_nodup hmap_nd, List.toFinset_card_of_nodup hnd_fac',
              List.length_map, hflen]
        have hts_map_pw : (ts.map τ.apply).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hts_pw
          have ha_m : a ∈ (dp.nodes[i].factors.map
              (fun f => (evalDag dp.nodes).getD f (.name 0))).toFinset := by
            rw [← hts_set]; exact List.mem_toFinset.mpr ha
          have hb_m : b ∈ (dp.nodes[i].factors.map
              (fun f => (evalDag dp.nodes).getD f (.name 0))).toFinset := by
            rw [← hts_set]; exact List.mem_toFinset.mpr hb
          rw [List.mem_toFinset, List.mem_map] at ha_m hb_m
          rcases ha_m with ⟨f₁, hf₁, rfl⟩
          rcases hb_m with ⟨f₂, hf₂, rfl⟩
          have h1l := (hall f₁ hf₁).1
          have h2l := (hall f₂ hf₂).1
          have he1 := ih f₁ h1l (lt_trans h1l hi) (hfac_reach f₁ hf₁)
          have he2 := ih f₂ h2l (lt_trans h2l hi) (hfac_reach f₂ hf₂)
          rw [evalDag_getD_eq_getElem dp.nodes (lt_trans h1l hi),
            evalDag_getD_eq_getElem dp.nodes (lt_trans h2l hi), ← he1, ← he2]
          exact hfac_mono f₁ hf₁ f₂ hf₂ hab
        have hts_map_set : (ts.map τ.apply).toFinset = us.toFinset := by
          ext w
          rw [hus_set, List.mem_toFinset, List.mem_toFinset, List.mem_map, List.mem_map]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have ham : a ∈ (dp.nodes[i].factors.map
                (fun f => (evalDag dp.nodes).getD f (.name 0))).toFinset := by
              rw [← hts_set]; exact List.mem_toFinset.mpr ha
            rw [List.mem_toFinset, List.mem_map] at ham
            rcases ham with ⟨f, hf, rfl⟩
            have hfl := (hall f hf).1
            refine ⟨sw.tauMap.getD f 0, hfmem f hf, ?_⟩
            rw [ih f hfl (lt_trans hfl hi) (hfac_reach f hf),
              evalDag_getD_eq_getElem dp.nodes (lt_trans hfl hi)]
          · rintro ⟨g, hg, rfl⟩
            have hgm : g ∈ (dp.nodes[i].factors.map (fun f => sw.tauMap.getD f 0)).toFinset := by
              rw [hfac_set]; exact List.mem_toFinset.mpr hg
            rw [List.mem_toFinset, List.mem_map] at hgm
            rcases hgm with ⟨f, hf, rfl⟩
            have hfl := (hall f hf).1
            have hfm : (evalDag dp.nodes).getD f (.name 0) ∈ ts := by
              rw [← List.mem_toFinset, hts_set, List.mem_toFinset, List.mem_map]
              exact ⟨f, hf, rfl⟩
            refine ⟨(evalDag dp.nodes).getD f (.name 0), hfm, ?_⟩
            rw [evalDag_getD_eq_getElem dp.nodes (lt_trans hfl hi),
              ← ih f hfl (lt_trans hfl hi) (hfac_reach f hf)]
        have hus_eq_map : us = ts.map τ.apply :=
          list_eq_of_pairwise_lt_of_toFinset_eq hus_pw hts_map_pw hts_map_set.symm
        rw [evalDag_getD_eq_getElem sessNodes hki, hus_eq, hts_eq, Subst.apply_xor, hus_eq_map]
  have hstep_eval : ∀ p ∈ r.steps,
      (evalDag sessNodes).getD (sw.tauMap.getD p.1 0) (.name 0) =
        τ.apply ((evalDag dp.nodes).getD p.1 (.name 0)) ∧
      (evalDag sessNodes).getD (sw.tauMap.getD p.2 0) (.name 0) =
        τ.apply ((evalDag dp.nodes).getD p.2 (.name 0)) := by
    intro p hp
    have hp1 := (hr_valid.2 p hp).1
    have hp2 := (hr_valid.2 p hp).2
    have hr1 : reach.getD p.1 false = true := by
      rw [hreach_iff p.1 hp1]
      exact Term.subset_subtermsSet _ _ (mem_stepTerms.mpr
        ⟨((evalDag dp.nodes).getD p.1 (.name 0), (evalDag dp.nodes).getD p.2 (.name 0)),
          by rw [DagRole.toRole_steps]; exact List.mem_map_of_mem hp,
          Or.inl (evalDag_getD_eq_getElem dp.nodes hp1).symm⟩)
    have hr2 : reach.getD p.2 false = true := by
      rw [hreach_iff p.2 hp2]
      exact Term.subset_subtermsSet _ _ (mem_stepTerms.mpr
        ⟨((evalDag dp.nodes).getD p.1 (.name 0), (evalDag dp.nodes).getD p.2 (.name 0)),
          by rw [DagRole.toRole_steps]; exact List.mem_map_of_mem hp,
          Or.inr (evalDag_getD_eq_getElem dp.nodes hp2).symm⟩)
    rw [evalDag_getD_eq_getElem dp.nodes hp1, evalDag_getD_eq_getElem dp.nodes hp2]
    exact ⟨htau_eval p.1 hp1 hr1, htau_eval p.2 hp2 hr2⟩
  have hvalid : Session.Valid 0 dp.toProtocol ⟨role, τ⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [DagProtocol.toProtocol_roles]
      exact List.mem_map_of_mem (List.getElem_mem hri)
    · intro x hx
      rcases hvar_node x (role.agVars_subset_stepVars hx) with ⟨v, hv, ht0, harg, hv_reach⟩
      have hnv := hnodes v hv
      simp only [list_getD_eq'' dp.roles defaultDagRole hri,
        list_getD_eq'' dp.nodes defaultDagNode hv,
        list_getD_eq'' sessNodes defaultDagNode (hlt v hv),
        Bool.or_eq_true, decide_eq_true_eq] at hnv
      rcases hnv with hfalse | hbody
      · change reach.getD v false = false at hfalse
        rw [hv_reach] at hfalse; cases hfalse
      have hag : isAgVarNode dp.nodes r.steps v = true := by
        rw [isAgVarNode_eq_true_iff hwf_dp.1 r.initTerms hr_valid.2 hv ht0]
        simpa [role, harg] using hx
      have hbody : (sessNodes[sw.tauMap.getD v 0]'(hlt v hv)).tag = 1 := by
        simpa [-List.getD_eq_getElem?_getD, ht0, r, hag] using hbody
      refine ⟨(sessNodes[sw.tauMap.getD v 0]'(hlt v hv)).arg1, ?_⟩
      rw [← harg, htau_var_eq v hv ht0 (harg ▸ role.agVars_subset_stepVars hx),
        evalDag_getD_eq_getElem sessNodes (hlt v hv), evalDag_getElem_eq_name (hlt v hv) hbody]
    · intro x hx
      have hx_st := ((Role.mem_intVars_iff role x).mp hx).1
      have hx_not_ag := ((Role.mem_intVars_iff role x).mp hx).2
      rcases hvar_node x hx_st with ⟨v, hv, ht0, harg, hv_reach⟩
      have hnv := hnodes v hv
      simp only [list_getD_eq'' dp.roles defaultDagRole hri,
        list_getD_eq'' dp.nodes defaultDagNode hv,
        list_getD_eq'' sessNodes defaultDagNode (hlt v hv),
        Bool.or_eq_true, decide_eq_true_eq] at hnv
      rcases hnv with hfalse | hbody
      · change reach.getD v false = false at hfalse
        rw [hv_reach] at hfalse; cases hfalse
      have hag : isAgVarNode dp.nodes r.steps v = false := by
        cases h : isAgVarNode dp.nodes r.steps v
        · rfl
        · exfalso
          have := (isAgVarNode_eq_true_iff hwf_dp.1 r.initTerms hr_valid.2 hv ht0).mp h
          exact hx_not_ag (by simpa [role, harg] using this)
      have hbody : (sessNodes[sw.tauMap.getD v 0]'(hlt v hv)).tag = 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht0, r, hag] using hbody
      refine ⟨(sessNodes[sw.tauMap.getD v 0]'(hlt v hv)).arg1, ?_⟩
      rw [← harg, htau_var_eq v hv ht0 (harg ▸ hx_st),
        evalDag_getD_eq_getElem sessNodes (hlt v hv), evalDag_getElem_eq_var (hlt v hv) hbody]
    · intro q hq
      rw [Session.instSteps_eq] at hq
      simp only [role, DagRole.toRole_steps, List.map_map, List.mem_map] at hq
      rcases hq with ⟨p, hp, rfl⟩
      simp only [Function.comp_apply]
      rw [← (hstep_eval p hp).1, ← (hstep_eval p hp).2]
      have hp1 := hlt p.1 (hr_valid.2 p hp).1
      have hp2 := hlt p.2 (hr_valid.2 p hp).2
      rw [evalDag_getD_eq_getElem sessNodes hp1, evalDag_getD_eq_getElem sessNodes hp2]
      exact ⟨isNormalized_evalDag hwf_sess hp1, isNormalized_evalDag hwf_sess hp2⟩
  exact ⟨hri, τ, hvalid, hlen, hlt, hstep_eval⟩

/-! ### Soundness of `interleavingCheck` -/

/-- Soundness of `interleavingCheck`: every session projection of `taggedXi` is a contiguous
prefix `0, 1, …, c_s - 1` of that session's step list. -/
private theorem interleavingCheck_proj_range {K : ℕ} {roles : List DagRole}
    {sessions : List DagSessionWitness} {taggedXi : List (ℕ × ℕ)}
    (hchk : interleavingCheck K roles sessions taggedXi = true) :
    sessions.length = K ∧
    (∀ p < taggedXi.length,
      (taggedXi.getD p (0, 0)).1 < K ∧
      (taggedXi.getD p (0, 0)).2 <
        (roles.getD (sessions.getD (taggedXi.getD p (0, 0)).1 defaultDagSessionWitness).roleIdx
          defaultDagRole).steps.length) ∧
    ∀ s < K, ∃ c ≤ (roles.getD (sessions.getD s defaultDagSessionWitness).roleIdx
        defaultDagRole).steps.length,
      (taggedXi.filter (fun e => e.1 == s)).map Prod.snd = List.range c := by
  rw [interleavingCheck_eq_true_iff] at hchk
  rcases hchk with ⟨hlen, hall⟩
  have hbounds : ∀ p < taggedXi.length,
      (taggedXi.getD p (0, 0)).1 < K ∧
      (taggedXi.getD p (0, 0)).2 <
        (roles.getD (sessions.getD (taggedXi.getD p (0, 0)).1 defaultDagSessionWitness).roleIdx
          defaultDagRole).steps.length :=
    fun p hp => ⟨(hall p hp).1, (hall p hp).2.1⟩
  refine ⟨hlen, hbounds, ?_⟩
  suffices htake : ∀ n ≤ taggedXi.length, ∀ s < K,
      ∃ c ≤ (roles.getD (sessions.getD s defaultDagSessionWitness).roleIdx
          defaultDagRole).steps.length,
        ((taggedXi.take n).filter (fun e => e.1 == s)).map Prod.snd = List.range c by
    simpa [List.take_length] using htake taggedXi.length le_rfl
  intro n
  induction n with
  | zero =>
    intro _ s _
    exact ⟨0, Nat.zero_le _, by simp⟩
  | succ n ih =>
    intro hn s hs
    rcases ih (by omega) s hs with ⟨c, hc_le, hc_eq⟩
    have hn_lt : n < taggedXi.length := by omega
    have htake_succ : taggedXi.take (n + 1) = taggedXi.take n ++ [taggedXi[n]] :=
      List.take_succ_eq_append_getElem hn_lt
    rw [htake_succ, List.filter_append, List.map_append, hc_eq]
    by_cases hse : taggedXi[n].1 = s
    · have hpn := hall n hn_lt
      rw [list_getD_eq'' taggedXi (0, 0) hn_lt] at hpn
      have hne_lt : taggedXi[n].2 <
          (roles.getD (sessions.getD s defaultDagSessionWitness).roleIdx
            defaultDagRole).steps.length := by
        simpa [hse] using hpn.2.1
      have hc_eq_e2 : c = taggedXi[n].2 := by
        have hle1 : c ≤ taggedXi[n].2 := by
          by_contra hgt
          have hmem : taggedXi[n].2 ∈ List.range c := List.mem_range.mpr (by omega)
          rw [← hc_eq, List.mem_map] at hmem
          rcases hmem with ⟨e, he, he2⟩
          rw [List.mem_filter] at he
          rcases List.mem_iff_getElem.mp he.1 with ⟨q, hq, hqe⟩
          have hqn : q < n := by rw [List.length_take] at hq; omega
          have hql : q < taggedXi.length := lt_trans hqn hn_lt
          have hqe' : taggedXi[q] = e := by simpa [List.getElem_take] using hqe
          have hq_spec := hpn.2.2.1 q hqn
          rw [list_getD_eq'' taggedXi (0, 0) hql, hqe'] at hq_spec
          have he1 : e.1 = s := by simpa using he.2
          rcases hq_spec with hne1 | hlt2
          · exact hne1 (he1.trans hse.symm)
          · omega
        have hle2 : taggedXi[n].2 ≤ c := by
          rcases hpn.2.2.2 with hz | ⟨q, hqn, hq1, hq2⟩
          · omega
          · have hql : q < taggedXi.length := lt_trans hqn hn_lt
            rw [list_getD_eq'' taggedXi (0, 0) hql] at hq1 hq2
            have hq_in_take : taggedXi[q] ∈ taggedXi.take n := by
              have hq' : q < (taggedXi.take n).length := by rw [List.length_take]; omega
              simpa [List.getElem_take] using List.getElem_mem hq'
            have hmem : taggedXi[q].2 ∈ List.range c := by
              rw [← hc_eq, List.mem_map]
              exact ⟨taggedXi[q], List.mem_filter.mpr ⟨hq_in_take, by simp [hq1, hse]⟩, rfl⟩
            have := List.mem_range.mp hmem
            omega
        omega
      refine ⟨c + 1, by omega, ?_⟩
      simp [hse, hc_eq_e2, List.range_succ]
    · refine ⟨c, hc_le, ?_⟩
      simp [hse]

/-! ### Soundness of `sigmaMapCheck` -/

/-- Soundness of `sigmaMapCheck`: `sigmaNodes` is a well-formed ground DAG, and `sigmaMap`
implements `t ↦ nf(σ(t))` on every `sessNodes` node marked in `xiReach` for a ground normalized
substitution `σ` whose domain equals `Term.varsSet (stepTerms ξ)`. -/
private theorem sigmaMapCheck_sound {sessNodes sigmaNodes : List DagNode}
    {xiRoots sigmaMap : List ℕ} {X₀ : Finset (Term ℕ ℕ ℕ)}
    {ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ)}
    (hwf_sess : DagWellFormed sessNodes)
    (hroots_lt : ∀ i ∈ xiRoots, i < sessNodes.length)
    (hroots_eval : (xiRoots.map (fun i => (evalDag sessNodes).getD i (.name 0))).toFinset =
      X₀ ∪ stepTerms ξ)
    (hX₀_ground : ∀ t ∈ X₀, t.IsGround)
    (hchk : sigmaMapCheck sessNodes sigmaNodes
      (downClosure sessNodes (initMaskOfIndices sessNodes.length xiRoots)) sigmaMap = true) :
    DagWellFormed sigmaNodes ∧
    sigmaMap.length = sessNodes.length ∧
    (∀ j < sessNodes.length, sigmaMap.getD j 0 < sigmaNodes.length) ∧
    ∃ σ : Subst ℕ ℕ ℕ,
      σ.IsNormalized 0 ∧
      σ.IsGround ∧
      σ.dom = Term.varsSet (stepTerms ξ) ∧
      ∀ j (hj : j < sessNodes.length),
        (downClosure sessNodes (initMaskOfIndices sessNodes.length xiRoots)).getD j false = true →
          (evalDag sigmaNodes).getD (sigmaMap.getD j 0) (.name 0) =
            Term.nf 0 (σ.apply ((evalDag sessNodes)[j]'(by rw [evalDag_length]; exact hj))) := by
  let xiReach := downClosure sessNodes (initMaskOfIndices sessNodes.length xiRoots)
  rw [sigmaMapCheck_eq_true_iff] at hchk
  rcases hchk with ⟨hwf_sig, hno_var, hlen, hlt_all, hnodes⟩
  have hlt : ∀ j < sessNodes.length, sigmaMap.getD j 0 < sigmaNodes.length := by
    intro j hj
    rw [list_getD_eq'' sigmaMap 0 (by omega)]
    exact hlt_all _ (List.getElem_mem (by omega))
  have hsig_ground : ∀ k (hk : k < sigmaNodes.length),
      ((evalDag sigmaNodes)[k]'(by rw [evalDag_length]; exact hk)).IsGround := by
    intro k hk
    simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hvar_in : Term.var x ∈ (evalDag sigmaNodes).toFinset :=
      subterms_evalDag_subset hwf_sig hk (Term.var_mem_subterms_of_mem_vars hx)
    rw [List.mem_toFinset, List.mem_iff_getElem] at hvar_in
    rcases hvar_in with ⟨m, hm, hmeq⟩
    have hml : m < sigmaNodes.length := by simpa [evalDag_length] using hm
    have ht0 : sigmaNodes[m].tag = 0 := by
      have hct := evalDag_ctorTag hwf_sig hml; rw [hmeq] at hct; exact hct.symm
    have hnv := hno_var m hml
    rw [list_getD_eq'' sigmaNodes defaultDagNode hml] at hnv
    exact hnv ht0
  have hreach_iff : ∀ j (hj : j < sessNodes.length),
      xiReach.getD j false = true ↔
        (evalDag sessNodes)[j]'(by rw [evalDag_length]; exact hj) ∈
          Term.subtermsSet idKey (X₀ ∪ stepTerms ξ) := by
    intro j hj
    rw [downClosure_initMask_getD_iff hwf_sess hroots_lt hj, hroots_eval]
  let σ : Subst ℕ ℕ ℕ :=
    Subst.ofFun (Term.varsSet (stepTerms ξ)) (fun x =>
      if h : ∃ v, ∃ hv : v < sessNodes.length,
          (sessNodes[v]'hv).tag = 0 ∧ (sessNodes[v]'hv).arg1 = x then
        (evalDag sigmaNodes).getD (sigmaMap.getD h.choose 0) (.name 0)
      else .name 0)
  have hσ_norm : σ.IsNormalized 0 := by
    intro x hx
    rw [Subst.ofFun_dom] at hx
    rw [Subst.ofFun_apply_of_mem hx]
    split_ifs with h
    · rw [evalDag_getD_eq_getElem sigmaNodes (hlt h.choose h.choose_spec.1)]
      exact isNormalized_evalDag hwf_sig (hlt h.choose h.choose_spec.1)
    · exact Term.isNormalized_name 0 0
  have hσ_ground : σ.IsGround := by
    intro x hx
    rw [Subst.ofFun_dom] at hx
    rw [Subst.ofFun_apply_of_mem hx]
    split_ifs with h
    · rw [evalDag_getD_eq_getElem sigmaNodes (hlt h.choose h.choose_spec.1)]
      exact hsig_ground _ (hlt h.choose h.choose_spec.1)
    · exact Term.isGround_name 0
  have hvar_unique : ∀ v₁ v₂ (h1 : v₁ < sessNodes.length) (h2 : v₂ < sessNodes.length),
      sessNodes[v₁].tag = 0 → sessNodes[v₂].tag = 0 → sessNodes[v₁].arg1 = sessNodes[v₂].arg1 →
      v₁ = v₂ := by
    intro v₁ v₂ h1 h2 ht1 ht2 haeq
    have heq : (evalDag sessNodes)[v₁]'(by rw [evalDag_length]; exact h1) =
        (evalDag sessNodes)[v₂]'(by rw [evalDag_length]; exact h2) := by
      rw [evalDag_getElem_eq_var h1 ht1, evalDag_getElem_eq_var h2 ht2, haeq]
    exact (evalDag_nodup hwf_sess).getElem_inj_iff.mp heq
  refine ⟨hwf_sig, hlen, hlt, σ, hσ_norm, hσ_ground, Subst.ofFun_dom _ _, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hj_reach
    have hkj : sigmaMap.getD j 0 < sigmaNodes.length := hlt j hj
    have hnj := hnodes j hj
    simp only [list_getD_eq'' sessNodes defaultDagNode hj,
      list_getD_eq'' sigmaNodes defaultDagNode hkj,
      Bool.or_eq_true, decide_eq_true_eq] at hnj
    rcases hnj with hfalse | hbody
    · change xiReach.getD j false = false at hfalse
      rw [hj_reach] at hfalse; cases hfalse
    have hle := dagWellFormed_tag_le hwf_sess hj
    have hc : sessNodes[j].tag = 0 ∨ sessNodes[j].tag = 1 ∨ sessNodes[j].tag = 2 ∨
        sessNodes[j].tag = 3 ∨ sessNodes[j].tag = 4 ∨ sessNodes[j].tag = 5 ∨
        sessNodes[j].tag = 6 := by omega
    rcases hc with ht | ht | ht | ht | ht | ht | ht
    · rw [evalDag_getElem_eq_var hj ht, Subst.apply_var]
      have hst := (hreach_iff j hj).mp hj_reach
      rw [evalDag_getElem_eq_var hj ht] at hst
      rcases Term.mem_subtermsSet.mp hst with ⟨u, hu, hvu⟩
      have hxu : sessNodes[j].arg1 ∈ u.vars := Term.vars_subset_of_mem_subterms hvu (by simp)
      have hx_dom : sessNodes[j].arg1 ∈ Term.varsSet (stepTerms ξ) := by
        rcases Finset.mem_union.mp hu with hu0 | huxi
        · have hg := hX₀_ground u hu0
          rw [Term.isGround_iff_vars_eq_empty] at hg
          rw [hg] at hxu
          exact absurd hxu (Finset.notMem_empty _)
        · exact Term.mem_varsSet.mpr ⟨u, huxi, hxu⟩
      have hex : ∃ v, ∃ hv : v < sessNodes.length,
          (sessNodes[v]'hv).tag = 0 ∧ (sessNodes[v]'hv).arg1 = sessNodes[j].arg1 :=
        ⟨j, hj, ht, rfl⟩
      have hσ_eq : σ.toFun sessNodes[j].arg1 =
          (evalDag sigmaNodes).getD (sigmaMap.getD j 0) (.name 0) := by
        rw [Subst.ofFun_apply_of_mem hx_dom]
        simp only [hex, ↓reduceDIte]
        have hch := hvar_unique hex.choose j hex.choose_spec.1 hj hex.choose_spec.2.1 ht
          hex.choose_spec.2.2
        rw [hch]
      rw [hσ_eq, evalDag_getD_eq_getElem sigmaNodes hkj,
        (isNormalized_evalDag hwf_sig hkj).nf_eq]
    · have hbody : sigmaNodes[sigmaMap.getD j 0].tag = 1 ∧
          sigmaNodes[sigmaMap.getD j 0].arg1 = sessNodes[j].arg1 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rw [evalDag_getD_eq_getElem sigmaNodes hkj, evalDag_getElem_eq_name hkj hbody.1,
        evalDag_getElem_eq_name hj ht, Subst.apply_name, Term.nf_name, hbody.2]
    · have hbody : sigmaNodes[sigmaMap.getD j 0].tag = 2 ∧
          sigmaNodes[sigmaMap.getD j 0].arg1 = sigmaMap.getD sessNodes[j].arg1 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_pk hwf_sess hj ht with ⟨h1, ht1, heq⟩
      rcases evalDag_getElem_eq_pk hwf_sig hkj hbody.1 with ⟨h1', ht1', heq'⟩
      have h1l := lt_trans h1 hj
      have h1_reach : xiReach.getD sessNodes[j].arg1 false = true :=
        downClosure_of_child hwf_sess hroots_lt hj h1l hj_reach (by
          rw [heq, evalDag_getElem_eq_name h1l ht1]; simp)
      have h1eq := ih _ h1 h1l h1_reach
      rw [evalDag_getElem_eq_name h1l ht1, Subst.apply_name, Term.nf_name, ← hbody.2,
        evalDag_getD_eq_getElem sigmaNodes (lt_trans h1' hkj),
        evalDag_getElem_eq_name (lt_trans h1' hkj) ht1'] at h1eq
      simp only [Term.name.injEq] at h1eq
      rw [evalDag_getD_eq_getElem sigmaNodes hkj, heq', heq, Subst.apply_pk, Term.nf_pk, h1eq]
    · have hbody : (sigmaNodes[sigmaMap.getD j 0].tag = 3 ∧
          sigmaNodes[sigmaMap.getD j 0].arg1 = sigmaMap.getD sessNodes[j].arg1 0) ∧
          sigmaNodes[sigmaMap.getD j 0].arg2 = sigmaMap.getD sessNodes[j].arg2 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_pair hwf_sess hj ht with ⟨h1, h2, heq⟩
      rcases evalDag_getElem_eq_pair hwf_sig hkj hbody.1.1 with ⟨h1', h2', heq'⟩
      have h1l := lt_trans h1 hj
      have h2l := lt_trans h2 hj
      have h1_reach : xiReach.getD sessNodes[j].arg1 false = true :=
        downClosure_of_child hwf_sess hroots_lt hj h1l hj_reach (by
          rw [heq, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have h2_reach : xiReach.getD sessNodes[j].arg2 false = true :=
        downClosure_of_child hwf_sess hroots_lt hj h2l hj_reach (by
          rw [heq, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      rw [evalDag_getD_eq_getElem sigmaNodes hkj, heq', heq, Subst.apply_pair, Term.nf_pair,
        ← evalDag_getD_eq_getElem sigmaNodes (lt_trans h1' hkj),
        ← evalDag_getD_eq_getElem sigmaNodes (lt_trans h2' hkj),
        hbody.1.2, hbody.2, ih _ h1 h1l h1_reach, ih _ h2 h2l h2_reach]
    · have hbody : (sigmaNodes[sigmaMap.getD j 0].tag = 4 ∧
          sigmaNodes[sigmaMap.getD j 0].arg1 = sigmaMap.getD sessNodes[j].arg1 0) ∧
          sigmaNodes[sigmaMap.getD j 0].arg2 = sigmaMap.getD sessNodes[j].arg2 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_senc hwf_sess hj ht with ⟨h1, h2, heq⟩
      rcases evalDag_getElem_eq_senc hwf_sig hkj hbody.1.1 with ⟨h1', h2', heq'⟩
      have h1l := lt_trans h1 hj
      have h2l := lt_trans h2 hj
      have h1_reach : xiReach.getD sessNodes[j].arg1 false = true :=
        downClosure_of_child hwf_sess hroots_lt hj h1l hj_reach (by
          rw [heq, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have h2_reach : xiReach.getD sessNodes[j].arg2 false = true :=
        downClosure_of_child hwf_sess hroots_lt hj h2l hj_reach (by
          rw [heq, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      rw [evalDag_getD_eq_getElem sigmaNodes hkj, heq', heq, Subst.apply_senc, Term.nf_senc,
        ← evalDag_getD_eq_getElem sigmaNodes (lt_trans h1' hkj),
        ← evalDag_getD_eq_getElem sigmaNodes (lt_trans h2' hkj),
        hbody.1.2, hbody.2, ih _ h1 h1l h1_reach, ih _ h2 h2l h2_reach]
    · have hbody : (sigmaNodes[sigmaMap.getD j 0].tag = 5 ∧
          sigmaNodes[sigmaMap.getD j 0].arg1 = sigmaMap.getD sessNodes[j].arg1 0) ∧
          sigmaNodes[sigmaMap.getD j 0].arg2 = sigmaMap.getD sessNodes[j].arg2 0 := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_aenc hwf_sess hj ht with ⟨h1, h2, ht2, hk, _, heq⟩
      rcases evalDag_getElem_eq_aenc hwf_sig hkj hbody.1.1 with ⟨h1', h2', ht2', hk', _, heq'⟩
      have h1l := lt_trans h1 hj
      have h2l := lt_trans h2 hj
      rcases evalDag_getElem_eq_pk hwf_sess h2l ht2 with ⟨_, _, hpk⟩
      rcases evalDag_getElem_eq_pk hwf_sig (lt_trans h2' hkj) ht2' with ⟨_, _, hpk'⟩
      have h1_reach : xiReach.getD sessNodes[j].arg1 false = true :=
        downClosure_of_child hwf_sess hroots_lt hj h1l hj_reach (by
          rw [heq, Term.subterms_aenc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Term.self_mem_subterms _ _))))
      have h2_reach : xiReach.getD sessNodes[j].arg2 false = true :=
        downClosure_of_child hwf_sess hroots_lt hj h2l hj_reach (by
          rw [heq, hpk]; simp)
      have h1eq := ih _ h1 h1l h1_reach
      have h2eq := ih _ h2 h2l h2_reach
      rw [← hbody.2, evalDag_getD_eq_getElem sigmaNodes (lt_trans h2' hkj), hpk', hpk,
        Subst.apply_pk, Term.nf_pk] at h2eq
      simp only [Term.pk.injEq] at h2eq
      rw [evalDag_getD_eq_getElem sigmaNodes hkj, heq', heq, Subst.apply_aenc, Term.nf_aenc,
        ← evalDag_getD_eq_getElem sigmaNodes (lt_trans h1' hkj), hbody.1.2, h1eq, h2eq]
    · have hbody : ∀ r < sigmaNodes.length,
          hasStdFactorBin sigmaNodes (sigmaMap.getD j 0) r =
            xorParity (sessNodes[j].factors.map
              (fun f => hasStdFactorBin sigmaNodes (sigmaMap.getD f 0) r)) := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hbody
      rcases evalDag_getElem_eq_xor_list hwf_sess hj ht with ⟨ts, hts_eq, hts_pw, _, hts_set, _⟩
      rcases evalDag_getElem_eq_xor hwf_sess hj ht with ⟨_, hinc, hall, _⟩
      have hnd_fac : sessNodes[j].factors.Nodup := pairwise_lt_nodup hinc
      have hfac_reach : ∀ f ∈ sessNodes[j].factors, xiReach.getD f false = true := by
        intro f hf
        have hfl := (hall f hf).1
        have hfm_ts : (evalDag sessNodes)[f]'(by rw [evalDag_length]; exact lt_trans hfl hj) ∈
            ts := by
          rw [← List.mem_toFinset, hts_set, List.mem_toFinset, List.mem_map]
          exact ⟨f, hf, evalDag_getD_eq_getElem sessNodes (lt_trans hfl hj)⟩
        exact downClosure_of_child hwf_sess hroots_lt hj (lt_trans hfl hj) hj_reach (by
          rw [hts_eq]
          have hnorm_xor := hts_eq ▸ isNormalized_evalDag hwf_sess hj
          have hsp := Term.isNormalized_xor_spec hnorm_xor
          exact Term.factor_mem_subterms
            ((Term.mem_factors_iff_mem_stdFactors hnorm_xor (by simp)).mpr
              (by rw [hsp.2.2.2]; exact List.mem_toFinset.mpr hfm_ts)))
      have hfac_ih : ∀ f ∈ sessNodes[j].factors,
          (evalDag sigmaNodes).getD (sigmaMap.getD f 0) (.name 0) =
            Term.nf 0 (σ.apply ((evalDag sessNodes).getD f (.name 0))) := by
        intro f hf
        have hfl := (hall f hf).1
        rw [evalDag_getD_eq_getElem sessNodes (lt_trans hfl hj)]
        exact ih f hfl (lt_trans hfl hj) (hfac_reach f hf)
      rw [evalDag_getD_eq_getElem sigmaNodes hkj, hts_eq, Subst.apply_xor,
        ← (isNormalized_evalDag hwf_sig hkj).nf_eq, Term.nf_eq_iff_stdFactors_eq,
        (isNormalized_evalDag hwf_sig hkj).nf_eq, Term.stdFactors_nf_xor]
      have hts_nd : ts.Nodup := pairwise_lt_nodup hts_pw
      rw [Term.nfXorSet_map_eq_symmDiffBiFold_of_nodup σ.apply hts_nd, hts_set]
      have hmap_nd : (sessNodes[j].factors.map
          (fun f => (evalDag sessNodes).getD f (.name 0))).Nodup := by
        refine List.Nodup.map_on (fun f₁ hf₁ f₂ hf₂ heq => ?_) hnd_fac
        have h1l := lt_trans (hall f₁ hf₁).1 hj
        have h2l := lt_trans (hall f₂ hf₂).1 hj
        rw [evalDag_getD_eq_getElem sessNodes h1l, evalDag_getD_eq_getElem sessNodes h2l] at heq
        exact (evalDag_nodup hwf_sess).getElem_inj_iff.mp heq
      have hsub_fold : ∀ w ∈ Term.symmDiffBiFold
          (sessNodes[j].factors.map (fun f => (evalDag sessNodes).getD f (.name 0))).toFinset
          (fun u => Term.stdFactors 0 (Term.nf 0 (σ.apply u))),
          w ∈ (evalDag sigmaNodes).toFinset := by
        intro w hw
        rw [mem_symmDiffBiFold_iff_count_odd hmap_nd] at hw
        have hpos : 0 < ((sessNodes[j].factors.map
            (fun f => (evalDag sessNodes).getD f (.name 0))).map
              (fun u => decide (w ∈ Term.stdFactors 0 (Term.nf 0 (σ.apply u))))).count true := by
          omega
        have hmem_true := List.count_pos_iff.mp hpos
        rw [List.mem_map] at hmem_true
        rcases hmem_true with ⟨u, hu, hwu⟩
        rw [decide_eq_true_eq] at hwu
        rw [List.mem_map] at hu
        rcases hu with ⟨f, hf, rfl⟩
        rw [← hfac_ih f hf] at hwu
        have hkf := hlt f (lt_trans (hall f hf).1 hj)
        rw [evalDag_getD_eq_getElem sigmaNodes hkf] at hwu
        have hw_sub : w ∈ Term.subterms idKey
            ((evalDag sigmaNodes)[sigmaMap.getD f 0]'(by rw [evalDag_length]; exact hkf)) := by
          have hnorm_kf := isNormalized_evalDag hwf_sig hkf
          by_cases hstd : ((evalDag sigmaNodes)[sigmaMap.getD f 0]'(by
              rw [evalDag_length]; exact hkf)).IsStandard
          · by_cases hz : (evalDag sigmaNodes)[sigmaMap.getD f 0]'(by
                rw [evalDag_length]; exact hkf) = .name 0
            · rw [hz, Term.stdFactors_name_zero] at hwu; exact absurd hwu (Finset.notMem_empty _)
            · rw [Term.stdFactors_of_standard_ne_zero hstd hz, Finset.mem_singleton] at hwu
              subst hwu; exact Term.self_mem_subterms _ _
          · exact Term.factor_mem_subterms
              ((Term.mem_factors_iff_mem_stdFactors hnorm_kf (fun h => hstd (h ▸ trivial))).mpr hwu)
        exact subterms_evalDag_subset hwf_sig hkf hw_sub
      ext w
      constructor
      · intro hw
        have hw_in : w ∈ (evalDag sigmaNodes).toFinset := by
          have hnorm_k := isNormalized_evalDag hwf_sig hkj
          have hw_sub : w ∈ Term.subterms idKey
              ((evalDag sigmaNodes)[sigmaMap.getD j 0]'(by rw [evalDag_length]; exact hkj)) := by
            by_cases hstd : ((evalDag sigmaNodes)[sigmaMap.getD j 0]'(by
                rw [evalDag_length]; exact hkj)).IsStandard
            · by_cases hz : (evalDag sigmaNodes)[sigmaMap.getD j 0]'(by
                  rw [evalDag_length]; exact hkj) = .name 0
              · rw [hz, Term.stdFactors_name_zero] at hw; exact absurd hw (Finset.notMem_empty _)
              · rw [Term.stdFactors_of_standard_ne_zero hstd hz, Finset.mem_singleton] at hw
                subst hw; exact Term.self_mem_subterms _ _
            · exact Term.factor_mem_subterms
                ((Term.mem_factors_iff_mem_stdFactors hnorm_k (fun h => hstd (h ▸ trivial))).mpr hw)
          exact subterms_evalDag_subset hwf_sig hkj hw_sub
        rw [List.mem_toFinset, List.mem_iff_getElem] at hw_in
        rcases hw_in with ⟨r, hr, rfl⟩
        have hrl : r < sigmaNodes.length := by simpa [evalDag_length] using hr
        have hhs : hasStdFactorBin sigmaNodes (sigmaMap.getD j 0) r = true := by
          rw [hasStdFactorBin_eq_hasStdFactor sigmaNodes hkj,
            hasStdFactor_eq_true_iff hwf_sig hkj hrl]
          exact hw
        rw [hbody r hrl, xorParity_eq_true_iff] at hhs
        rw [mem_symmDiffBiFold_iff_count_odd hmap_nd, List.map_map]
        have hmap_eq :
            sessNodes[j].factors.map (fun f => hasStdFactorBin sigmaNodes (sigmaMap.getD f 0) r) =
            sessNodes[j].factors.map ((fun u => decide (
              (evalDag sigmaNodes)[r]'(by rw [evalDag_length]; exact hrl) ∈
                Term.stdFactors 0 (Term.nf 0 (σ.apply u)))) ∘
              fun f => (evalDag sessNodes).getD f (.name 0)) := by
          refine List.map_congr_left (fun f hf => ?_)
          have hkf := hlt f (lt_trans (hall f hf).1 hj)
          rw [Function.comp_apply, hasStdFactorBin_eq_hasStdFactor sigmaNodes hkf, ← hfac_ih f hf,
            evalDag_getD_eq_getElem sigmaNodes hkf]
          exact Bool.eq_iff_iff.mpr (by
            rw [hasStdFactor_eq_true_iff hwf_sig hkf hrl, decide_eq_true_eq])
        rwa [← hmap_eq]
      · intro hw
        have hw_in := hsub_fold w hw
        rw [List.mem_toFinset, List.mem_iff_getElem] at hw_in
        rcases hw_in with ⟨r, hr, rfl⟩
        have hrl : r < sigmaNodes.length := by simpa [evalDag_length] using hr
        rw [mem_symmDiffBiFold_iff_count_odd hmap_nd, List.map_map] at hw
        have hmap_eq :
            sessNodes[j].factors.map (fun f => hasStdFactorBin sigmaNodes (sigmaMap.getD f 0) r) =
            sessNodes[j].factors.map ((fun u => decide (
              (evalDag sigmaNodes)[r]'(by rw [evalDag_length]; exact hrl) ∈
                Term.stdFactors 0 (Term.nf 0 (σ.apply u)))) ∘
              fun f => (evalDag sessNodes).getD f (.name 0)) := by
          refine List.map_congr_left (fun f hf => ?_)
          have hkf := hlt f (lt_trans (hall f hf).1 hj)
          rw [Function.comp_apply, hasStdFactorBin_eq_hasStdFactor sigmaNodes hkf, ← hfac_ih f hf,
            evalDag_getD_eq_getElem sigmaNodes hkf]
          exact Bool.eq_iff_iff.mpr (by
            rw [hasStdFactor_eq_true_iff hwf_sig hkf hrl, decide_eq_true_eq])
        rw [← hmap_eq, ← xorParity_eq_true_iff, ← hbody r hrl,
          hasStdFactorBin_eq_hasStdFactor sigmaNodes hkj,
          hasStdFactor_eq_true_iff hwf_sig hkj hrl] at hw
        exact hw

/-! ### Main soundness theorem for `insecurityCheck` -/

/-- **Soundness of `insecurityCheck`** (`main.tex:755–764`): if `insecurityCheck K (dp, w) = true`,
then `dp` is a well-formed DAG protocol admitting a `K`-bounded attack revealing `Term.name 1`. -/
theorem insecurityCheck_sound (K : ℕ) (dp : DagProtocol) (w : AttackWitness)
    (hchk : insecurityCheck K (dp, w) = true) :
    dp ∈ dagKBoundedInsecurity K := by
  rw [insecurityCheck_eq_true_iff] at hchk
  rcases hchk with ⟨hprot_b, hwf_sess, hdpR, hsessR, hdp2s, hsess_all, hcoh, hinter, hsig, hderiv⟩
  have hwf_dp : dp.WellFormed := (protWellFormedBool_eq_true_iff dp).mp hprot_b
  rcases dpToSessCheck_sound hwf_dp.1 hwf_sess hdp2s with ⟨_, hdp2s_lt, hdp2s_eval⟩
  rcases interleavingCheck_proj_range hinter with ⟨hsess_len, htag_bnds, hproj_range⟩
  have hsess_ex : ∀ s : Fin K,
      ∃ (hri : (w.sessions[s.val]'(by omega)).roleIdx < dp.roles.length) (τ : Subst ℕ ℕ ℕ),
        let r := dp.roles[(w.sessions[s.val]'(by omega)).roleIdx]'hri
        Session.Valid 0 dp.toProtocol ⟨r.toRole dp.nodes, τ⟩ ∧
        (w.sessions[s.val]'(by omega)).tauMap.length = dp.nodes.length ∧
        (∀ i < dp.nodes.length,
          (w.sessions[s.val]'(by omega)).tauMap.getD i 0 < w.sessNodes.length) ∧
        (∀ p ∈ r.steps,
          (evalDag w.sessNodes).getD ((w.sessions[s.val]'(by omega)).tauMap.getD p.1 0) (.name 0) =
            τ.apply ((evalDag dp.nodes).getD p.1 (.name 0)) ∧
          (evalDag w.sessNodes).getD ((w.sessions[s.val]'(by omega)).tauMap.getD p.2 0) (.name 0) =
            τ.apply ((evalDag dp.nodes).getD p.2 (.name 0))) := by
    intro s
    exact sessionCheck_sound hwf_dp hwf_sess hdpR hsessR
      (hsess_all _ (List.getElem_mem (by omega)))
  let sessions : Fin K → Session ℕ ℕ ℕ := fun s =>
    let sw := w.sessions[s.val]'(by omega)
    let hri := (hsess_ex s).choose
    let τ := (hsess_ex s).choose_spec.choose
    ⟨(dp.roles[sw.roleIdx]'hri).toRole dp.nodes, τ⟩
  have hvalid : ∀ s : Fin K, (sessions s).Valid 0 dp.toProtocol :=
    fun s => (hsess_ex s).choose_spec.choose_spec.1
  have hsw_tau_lt : ∀ (s : Fin K) (i : ℕ), i < dp.nodes.length →
      (w.sessions[s.val]'(by omega)).tauMap.getD i 0 < w.sessNodes.length :=
    fun s i hi => (hsess_ex s).choose_spec.choose_spec.2.2.1 i hi
  have hsw_step_eval : ∀ (s : Fin K) (m : ℕ)
      (hm : m <
        (dp.roles[(w.sessions[s.val]'(by omega)).roleIdx]'(hsess_ex s).choose).steps.length),
      let r := dp.roles[(w.sessions[s.val]'(by omega)).roleIdx]'(hsess_ex s).choose
      let sw := w.sessions[s.val]'(by omega)
      (sessions s).instSteps[m]'(by
        simp [sessions, Session.instSteps_eq, DagRole.toRole_steps, hm]) =
        ((evalDag w.sessNodes).getD (sw.tauMap.getD r.steps[m].1 0) (.name 0),
         (evalDag w.sessNodes).getD (sw.tauMap.getD r.steps[m].2 0) (.name 0)) := by
    intro s m hm
    have hsp := (hsess_ex s).choose_spec.choose_spec.2.2.2 _ (List.getElem_mem hm)
    simp only [sessions, Session.instSteps_eq, DagRole.toRole_steps, List.getElem_map]
    exact Prod.ext hsp.1.symm hsp.2.symm
  have hsess_step_set : ∀ s : Fin K,
      ((sessionStepIndices dp.roles (w.sessions.getD s.val defaultDagSessionWitness)).map
        (fun j => (evalDag w.sessNodes).getD j (.name 0))).toFinset =
      stepTerms (sessions s).instSteps := by
    intro s
    have hs_lt : s.val < w.sessions.length := by omega
    have hri := (hsess_ex s).choose
    have hsp := (hsess_ex s).choose_spec.choose_spec.2.2.2
    ext t
    simp only [sessionStepIndices_eq, roleStepIndices_eq,
      list_getD_eq'' w.sessions defaultDagSessionWitness hs_lt,
      list_getD_eq'' dp.roles defaultDagRole hri, List.map_append, List.map_map,
      List.mem_toFinset, List.mem_append, List.mem_map, mem_stepTerms, sessions,
      Session.instSteps_eq, DagRole.toRole_steps, Function.comp_apply]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨_, ⟨p, hp, rfl⟩, Or.inl (hsp p hp).1⟩
      · exact ⟨_, ⟨p, hp, rfl⟩, Or.inr (hsp p hp).2⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl | rfl⟩
      · exact Or.inl ⟨p, hp, (hsp p hp).1⟩
      · exact Or.inr ⟨p, hp, (hsp p hp).2⟩
  have hsess_step_lt : ∀ s : Fin K,
      ∀ j ∈ sessionStepIndices dp.roles (w.sessions.getD s.val defaultDagSessionWitness),
        j < w.sessNodes.length := by
    intro s j hj
    have hs_lt : s.val < w.sessions.length := by omega
    have hri := (hsess_ex s).choose
    have hr_val := hwf_dp.2.2.1 _ (List.getElem_mem hri)
    simp only [sessionStepIndices_eq, list_getD_eq'' w.sessions defaultDagSessionWitness hs_lt,
      list_getD_eq'' dp.roles defaultDagRole hri, List.mem_map] at hj
    rcases hj with ⟨k, hk, rfl⟩
    exact hsw_tau_lt s k (roleStepIndices_subset hr_val.2 k hk)
  have hcoh_sound : ∀ s₁ s₂ : Fin K, s₁ ≠ s₂ → Session.Coherent (sessions s₁) (sessions s₂) := by
    intro s₁ s₂ hne
    rw [Session.coherent_iff_disjoint, Finset.disjoint_left]
    intro x hx₁ hx₂
    have hst1 : Term.var x ∈ Term.subtermsSet idKey (stepTerms (sessions s₁).instSteps) := by
      rcases Term.mem_varsSet.mp hx₁ with ⟨u, hu, hxu⟩
      exact Term.mem_subtermsSet.mpr ⟨u, hu, Term.var_mem_subterms_of_mem_vars hxu⟩
    have hst2 : Term.var x ∈ Term.subtermsSet idKey (stepTerms (sessions s₂).instSteps) := by
      rcases Term.mem_varsSet.mp hx₂ with ⟨u, hu, hxu⟩
      exact Term.mem_subtermsSet.mpr ⟨u, hu, Term.var_mem_subterms_of_mem_vars hxu⟩
    have hv_in_dag : Term.var x ∈ (evalDag w.sessNodes).toFinset := by
      rcases Term.mem_subtermsSet.mp hst1 with ⟨u, hu, hvu⟩
      rw [← hsess_step_set s₁, List.mem_toFinset, List.mem_map] at hu
      rcases hu with ⟨k, hk, rfl⟩
      have hkl := hsess_step_lt s₁ k hk
      rw [evalDag_getD_eq_getElem w.sessNodes hkl] at hvu
      exact subterms_evalDag_subset hwf_sess hkl hvu
    rw [List.mem_toFinset, List.mem_iff_getElem] at hv_in_dag
    rcases hv_in_dag with ⟨v, hv, hveq⟩
    have hvl : v < w.sessNodes.length := by simpa [evalDag_length] using hv
    have ht0 : w.sessNodes[v].tag = 0 := by
      have hct := evalDag_ctorTag hwf_sess hvl; rw [hveq] at hct; exact hct.symm
    have hcl1 : (downClosure w.sessNodes (initMaskOfIndices w.sessNodes.length
        (sessionStepIndices dp.roles (w.sessions.getD s₁.val defaultDagSessionWitness)))).getD v
        false = true := by
      rw [downClosure_initMask_getD_iff hwf_sess (hsess_step_lt s₁) hvl, hsess_step_set s₁, hveq]
      exact hst1
    have hcl2 : (downClosure w.sessNodes (initMaskOfIndices w.sessNodes.length
        (sessionStepIndices dp.roles (w.sessions.getD s₂.val defaultDagSessionWitness)))).getD v
        false = true := by
      rw [downClosure_initMask_getD_iff hwf_sess (hsess_step_lt s₂) hvl, hsess_step_set s₂, hveq]
      exact hst2
    rw [coherenceCheck_eq_true_iff] at hcoh
    rcases hcoh s₁.val (by omega) s₂.val (by omega) with heq | hall_v
    · exact hne (Fin.ext heq)
    · rcases hall_v v hvl with htne | hf1 | hf2
      · rw [list_getD_eq'' w.sessNodes defaultDagNode hvl] at htne; exact htne ht0
      · rw [hcl1] at hf1; cases hf1
      · rw [hcl2] at hf2; cases hf2
  let evalXiStep : ℕ × ℕ → Term ℕ ℕ ℕ × Term ℕ ℕ ℕ := fun e =>
    let idx := xiStepIndex dp.roles w.sessions e
    ((evalDag w.sessNodes).getD idx.1 (.name 0), (evalDag w.sessNodes).getD idx.2 (.name 0))
  let ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ) := w.taggedXi.map evalXiStep
  have htag_fst_lt : ∀ p (hp : p < w.taggedXi.length), (w.taggedXi[p]'hp).1 < K := by
    intro p hp
    have h := (htag_bnds p hp).1
    rwa [list_getD_eq'' w.taggedXi (0, 0) hp] at h
  have htag_snd_lt : ∀ p (hp : p < w.taggedXi.length),
      let e := w.taggedXi[p]'hp
      let hs : e.1 < K := htag_fst_lt p hp
      let hri := (hsess_ex ⟨e.1, hs⟩).choose
      e.2 < (dp.roles[(w.sessions[e.1]'(by omega)).roleIdx]'hri).steps.length := by
    intro p hp
    have hs : (w.taggedXi[p]'hp).1 < K := htag_fst_lt p hp
    have hri := (hsess_ex ⟨(w.taggedXi[p]'hp).1, hs⟩).choose
    have hb := (htag_bnds p hp).2
    rw [list_getD_eq'' w.taggedXi (0, 0) hp,
      list_getD_eq'' w.sessions defaultDagSessionWitness (by omega),
      list_getD_eq'' dp.roles defaultDagRole hri] at hb
    exact hb
  have hevalXi_eq : ∀ p (hp : p < w.taggedXi.length),
      let e := w.taggedXi[p]'hp
      have hs : e.1 < K := htag_fst_lt p hp
      have hm : e.2 < (sessions ⟨e.1, hs⟩).instSteps.length := by
        simpa [sessions, Session.instSteps_eq, DagRole.toRole_steps] using htag_snd_lt p hp
      evalXiStep e = (sessions ⟨e.1, hs⟩).instSteps[e.2]'hm := by
    intro p hp e hs hm
    have hri := (hsess_ex ⟨e.1, hs⟩).choose
    have hmb : e.2 < (dp.roles[(w.sessions[e.1]'(by omega)).roleIdx]'hri).steps.length :=
      htag_snd_lt p hp
    rw [hsw_step_eval ⟨e.1, hs⟩ e.2 hmb]
    simp only [evalXiStep, xiStepIndex_eq,
      list_getD_eq'' w.sessions defaultDagSessionWitness (show e.1 < w.sessions.length by omega),
      list_getD_eq'' dp.roles defaultDagRole hri,
      list_getD_eq'' _ (0, 0) hmb]
  have hinter_sound : IsInterleavingPrefix (fun s => (sessions s).instSteps) ξ := by
    let tag : List (Fin K × (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ)) :=
      (List.range w.taggedXi.length).attach.map (fun ⟨p, hp⟩ =>
        let hpl : p < w.taggedXi.length := List.mem_range.mp hp
        let e := w.taggedXi[p]'hpl
        (⟨e.1, htag_fst_lt p hpl⟩, evalXiStep e))
    refine ⟨tag, ?_, ?_⟩
    · refine List.ext_getElem (by simp [tag, ξ]) (fun p hp1 hp2 => ?_)
      simp [tag, ξ]
    · intro s
      have hri := (hsess_ex s).choose
      rcases hproj_range s.val s.isLt with ⟨c, hc_le, hc_eq⟩
      rw [list_getD_eq'' w.sessions defaultDagSessionWitness (by omega),
        list_getD_eq'' dp.roles defaultDagRole hri] at hc_le
      have hc_le' : c ≤ (sessions s).instSteps.length := by
        simpa [sessions, Session.instSteps_eq, DagRole.toRole_steps] using hc_le
      have hfilt_eq : (tag.filter (fun p => p.1 == s)).map Prod.snd =
          (sessions s).instSteps.take c := by
        have hstep_proj : (tag.filter (fun p => p.1 == s)).map Prod.snd =
            ((w.taggedXi.filter (fun e => e.1 == s.val)).map Prod.snd).map
              (fun m => (sessions s).instSteps.getD m (.name 0, .name 0)) := by
          have hgen : ∀ l : List {p : ℕ // p ∈ List.range w.taggedXi.length},
              ((l.map (fun ⟨p, hp⟩ =>
                let hpl : p < w.taggedXi.length := List.mem_range.mp hp
                let e := w.taggedXi[p]'hpl
                (⟨e.1, htag_fst_lt p hpl⟩, evalXiStep e))).filter (fun q => q.1 == s)).map
                Prod.snd =
              (((l.map (fun ⟨p, hp⟩ => w.taggedXi[p]'(List.mem_range.mp hp))).filter
                (fun e => e.1 == s.val)).map Prod.snd).map
                (fun m => (sessions s).instSteps.getD m (.name 0, .name 0)) := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ihx =>
              rcases x with ⟨p, hp⟩
              have hpl : p < w.taggedXi.length := List.mem_range.mp hp
              have hcond : (⟨(w.taggedXi[p]'hpl).1, htag_fst_lt p hpl⟩ == s) =
                  ((w.taggedXi[p]'hpl).1 == s.val) := by
                cases s; simp [BEq.beq]
              simp only [List.map_cons, List.filter_cons, hcond]
              by_cases hse : ((w.taggedXi[p]'hpl).1 == s.val) = true
              · simp only [hse, ↓reduceIte, List.map_cons]
                rw [ihx]
                congr 1
                have hs_eq : (w.taggedXi[p]'hpl).1 = s.val := by simpa using hse
                have hfin : (⟨(w.taggedXi[p]'hpl).1, htag_fst_lt p hpl⟩ : Fin K) = s :=
                  Fin.ext hs_eq
                have hhm : (w.taggedXi[p]'hpl).2 < (sessions s).instSteps.length := by
                  have h1 : (w.taggedXi[p]'hpl).2 <
                      (sessions ⟨(w.taggedXi[p]'hpl).1, htag_fst_lt p hpl⟩).instSteps.length := by
                    simpa [sessions, Session.instSteps_eq, DagRole.toRole_steps] using
                      htag_snd_lt p hpl
                  rwa [hfin] at h1
                rw [list_getD_eq'' (sessions s).instSteps _ hhm, hevalXi_eq p hpl]
                simp [hfin]
              · have hse_f : ((w.taggedXi[p]'hpl).1 == s.val) = false :=
                  Bool.eq_false_iff.mpr hse
                simp only [hse_f, Bool.false_eq_true, ↓reduceIte]
                exact ihx
          have hmap_xi : (List.range w.taggedXi.length).attach.map
              (fun ⟨p, hp⟩ => w.taggedXi[p]'(List.mem_range.mp hp)) = w.taggedXi := by
            refine List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
          simpa [tag, hmap_xi] using hgen (List.range w.taggedXi.length).attach
        rw [hstep_proj, hc_eq]
        refine List.ext_getElem (by simp [List.length_take, Nat.min_eq_left hc_le'])
          (fun m hm1 hm2 => ?_)
        have hmc : m < c := by simpa using hm1
        have hm_lt : m < (sessions s).instSteps.length := lt_of_lt_of_le hmc hc_le'
        simp [hm_lt]
      rw [hfilt_eq]
      exact List.take_prefix c (sessions s).instSteps
  let xiRoots := xiAllSessIndices dp.initKnowledge w.dpToSess dp.roles w.sessions w.taggedXi
  have hroots_lt : ∀ i ∈ xiRoots, i < w.sessNodes.length := by
    intro i hi
    simp only [xiRoots, xiAllSessIndices_eq, List.mem_append, List.mem_map] at hi
    rcases hi with (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact hdp2s_lt u (hwf_dp.2.1 u hu)
    · rcases List.mem_iff_getElem.mp he with ⟨p, hp, rfl⟩
      have hs : w.taggedXi[p].1 < K := htag_fst_lt p hp
      have hri := (hsess_ex ⟨w.taggedXi[p].1, hs⟩).choose
      have hr_val := hwf_dp.2.2.1 _ (List.getElem_mem hri)
      have hm := htag_snd_lt p hp
      simp only [xiStepIndex_eq,
        list_getD_eq'' w.sessions defaultDagSessionWitness (show w.taggedXi[p].1 < w.sessions.length
          by omega),
        list_getD_eq'' dp.roles defaultDagRole hri,
        list_getD_eq'' _ (0, 0) hm]
      exact hsw_tau_lt ⟨w.taggedXi[p].1, hs⟩ _ (hr_val.2 _ (List.getElem_mem hm)).1
    · rcases List.mem_iff_getElem.mp he with ⟨p, hp, rfl⟩
      have hs : w.taggedXi[p].1 < K := htag_fst_lt p hp
      have hri := (hsess_ex ⟨w.taggedXi[p].1, hs⟩).choose
      have hr_val := hwf_dp.2.2.1 _ (List.getElem_mem hri)
      have hm := htag_snd_lt p hp
      simp only [xiStepIndex_eq,
        list_getD_eq'' w.sessions defaultDagSessionWitness (show w.taggedXi[p].1 < w.sessions.length
          by omega),
        list_getD_eq'' dp.roles defaultDagRole hri,
        list_getD_eq'' _ (0, 0) hm]
      exact hsw_tau_lt ⟨w.taggedXi[p].1, hs⟩ _ (hr_val.2 _ (List.getElem_mem hm)).2
  have hroots_eval : (xiRoots.map (fun i => (evalDag w.sessNodes).getD i (.name 0))).toFinset =
      dp.toProtocol.initKnowledge ∪ stepTerms ξ := by
    ext t
    simp only [xiRoots, xiAllSessIndices_eq, List.map_append, List.map_map, List.mem_toFinset,
      List.mem_append, List.mem_map, Finset.mem_union, DagProtocol.toProtocol_initKnowledge,
      mem_stepTerms, ξ, evalXiStep, Function.comp_apply]
    constructor
    · rintro ((⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
      · left
        refine ⟨u, hu, ?_⟩
        rw [evalDag_getD_eq_getElem dp.nodes (hwf_dp.2.1 u hu),
          ← hdp2s_eval u (hwf_dp.2.1 u hu)]
      · exact Or.inr ⟨_, ⟨e, he, rfl⟩, Or.inl rfl⟩
      · exact Or.inr ⟨_, ⟨e, he, rfl⟩, Or.inr rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, rfl | rfl⟩)
      · left; left
        refine ⟨u, hu, ?_⟩
        rw [evalDag_getD_eq_getElem dp.nodes (hwf_dp.2.1 u hu), hdp2s_eval u (hwf_dp.2.1 u hu)]
      · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
      · exact Or.inr ⟨e, he, rfl⟩
  rcases sigmaMapCheck_sound hwf_sess hroots_lt hroots_eval
    (fun t ht => (hwf_dp.2.2.2.1 t ht).1) hsig with
    ⟨hwf_sig, _, hsig_lt, σ, hσ_norm, hσ_ground, hσ_dom, hsig_eval⟩
  have hroot_sigma_eval : ∀ j ∈ xiRoots,
      (evalDag w.sigmaNodes).getD (w.sigmaMap.getD j 0) (.name 0) =
        Term.nf 0 (σ.apply ((evalDag w.sessNodes).getD j (.name 0))) := by
    intro j hj
    have hjl := hroots_lt j hj
    have hj_reach : (downClosure w.sessNodes (initMaskOfIndices w.sessNodes.length xiRoots)).getD j
        false = true := by
      rw [downClosure_initMask_getD_iff hwf_sess hroots_lt hjl]
      exact Term.subset_subtermsSet _ _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨j, hj, evalDag_getD_eq_getElem w.sessNodes hjl⟩))
    rw [evalDag_getD_eq_getElem w.sessNodes hjl]
    exact hsig_eval j hjl hj_reach
  rw [derivStepsCheck_eq_true_iff] at hderiv
  rcases hderiv with ⟨hsec_lt, hsec_t1, hsec_a1, hsteps_der, hsec_der⟩
  let initSigma := dp.initKnowledge.map (fun i => w.sigmaMap.getD (w.dpToSess.getD i 0) 0)
  let sendSigma := w.taggedXi.map (fun e => w.sigmaMap.getD (xiStepIndex dp.roles w.sessions e).2 0)
  let recvSigma := w.taggedXi.map (fun e => w.sigmaMap.getD (xiStepIndex dp.roles w.sessions e).1 0)
  have hprem_eq : ∀ p ≤ w.taggedXi.length,
      ((initSigma ++ (List.range p).map (fun q => sendSigma.getD q 0)).map
        (fun k => (evalDag w.sigmaNodes).getD k (.name 0))).toFinset =
      σ.nfApplySet 0 (knowledgeAt dp.toProtocol.initKnowledge ξ p) := by
    intro p hp
    ext t
    simp only [initSigma, List.map_append, List.map_map, List.mem_toFinset, List.mem_append,
      List.mem_map, List.mem_range, Subst.mem_nfApplySet, mem_knowledgeAt,
      DagProtocol.toProtocol_initKnowledge, Function.comp_apply]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨q, hqp, rfl⟩)
      · have hmem : w.dpToSess.getD i 0 ∈ xiRoots :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))
        refine ⟨(evalDag dp.nodes).getD i (.name 0), Or.inl ⟨i, hi, rfl⟩, ?_⟩
        rw [hroot_sigma_eval _ hmem, evalDag_getD_eq_getElem dp.nodes (hwf_dp.2.1 i hi),
          hdp2s_eval i (hwf_dp.2.1 i hi)]
      · have hql : q < w.taggedXi.length := lt_of_lt_of_le hqp hp
        have hq_take : q < (ξ.take p).length := by simp [ξ, List.length_take]; omega
        have hmem : (xiStepIndex dp.roles w.sessions w.taggedXi[q]).2 ∈ xiRoots :=
          List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hql))
        refine ⟨(ξ.take p)[q].2, Or.inr ⟨(ξ.take p)[q], List.getElem_mem hq_take, rfl⟩, ?_⟩
        rw [list_getD_eq'' sendSigma 0 (by simpa [sendSigma] using hql)]
        simp only [sendSigma, List.getElem_map, List.getElem_take, ξ, evalXiStep]
        exact (hroot_sigma_eval _ hmem).symm
    · rintro ⟨u, ⟨i, hi, rfl⟩ | ⟨step, hstep, rfl⟩, rfl⟩
      · left
        have hmem : w.dpToSess.getD i 0 ∈ xiRoots :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi))
        refine ⟨i, hi, ?_⟩
        rw [hroot_sigma_eval _ hmem, evalDag_getD_eq_getElem dp.nodes (hwf_dp.2.1 i hi),
          hdp2s_eval i (hwf_dp.2.1 i hi)]
      · right
        rcases List.mem_iff_getElem.mp hstep with ⟨q, hq, rfl⟩
        have hqp : q < p := by rw [List.length_take] at hq; omega
        have hql : q < w.taggedXi.length := lt_of_lt_of_le hqp hp
        have hmem : (xiStepIndex dp.roles w.sessions w.taggedXi[q]).2 ∈ xiRoots :=
          List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hql))
        refine ⟨q, hqp, ?_⟩
        rw [list_getD_eq'' sendSigma 0 (by simpa [sendSigma] using hql)]
        simp only [sendSigma, List.getElem_map, List.getElem_take, ξ, evalXiStep]
        exact hroot_sigma_eval _ hmem
  have hsteps_der' : ∀ p (hp : p < ξ.length),
      Derivation.Derives 0 idKey (σ.nfApplySet 0 (knowledgeAt dp.toProtocol.initKnowledge ξ p))
        (Term.nf 0 (σ.apply (ξ[p]).1)) := by
    intro p hp
    have hpl : p < w.taggedXi.length := by simpa [ξ] using hp
    have hder_sem := ((derivCheckCore_eq_true_iff w.sigmaNodes
      (initSigma ++ (List.range p).map (fun q => sendSigma.getD q 0))
      (recvSigma.getD p 0)).mp (hsteps_der p hpl)).2.2.2
    rw [hprem_eq p (le_of_lt hpl)] at hder_sem
    have hmem : (xiStepIndex dp.roles w.sessions w.taggedXi[p]).1 ∈ xiRoots :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hpl)))
    rw [list_getD_eq'' recvSigma 0 (by simpa [recvSigma] using hpl)] at hder_sem
    simp only [recvSigma, List.getElem_map] at hder_sem
    rw [hroot_sigma_eval _ hmem] at hder_sem
    simpa [ξ, evalXiStep] using hder_sem
  have hsec_der' : Derivation.Derives 0 idKey
      (σ.nfApplySet 0 (knowledgeAt dp.toProtocol.initKnowledge ξ ξ.length)) (.name 1) := by
    have hder_sem := ((derivCheckCore_eq_true_iff w.sigmaNodes (initSigma ++ sendSigma)
      w.secretIdx).mp hsec_der).2.2.2
    have hsend_range : (List.range w.taggedXi.length).map (fun q => sendSigma.getD q 0) =
        sendSigma := by
      refine List.ext_getElem (by simp [sendSigma]) (fun q hq1 hq2 => ?_)
      simp [hq2]
    have hprem_full : ((initSigma ++ sendSigma).map
        (fun k => (evalDag w.sigmaNodes).getD k (.name 0))).toFinset =
        σ.nfApplySet 0 (knowledgeAt dp.toProtocol.initKnowledge ξ ξ.length) := by
      have := hprem_eq w.taggedXi.length le_rfl
      rw [hsend_range] at this
      simpa [ξ] using this
    rw [hprem_full, evalDag_getD_eq_getElem w.sigmaNodes hsec_lt] at hder_sem
    rw [list_getD_eq'' w.sigmaNodes defaultDagNode hsec_lt] at hsec_t1 hsec_a1
    rw [evalDag_getElem_eq_name hsec_lt hsec_t1, hsec_a1] at hder_sem
    exact hder_sem
  exact ⟨hwf_dp, ξ, σ, sessions,
    ⟨⟨hvalid, hcoh_sound, hinter_sound, hσ_norm, hσ_ground, hσ_dom, hsteps_der'⟩, hsec_der'⟩⟩

end Papers.arxiv_2506_24072

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.PolyTimeEFG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# Polynomial-Time Validity Checks for Extensive-Form Games

Proves `ComputableInPolyTime` for `EFG.noChanceBool`, `EFG.isTwoPlayerNoChanceBool`,
`EFG.validBool`, and `EFGInstance.validBool`.
-/

public section

namespace Papers.arxiv_2507_11509

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Decidable check for `EFG.NoChance`. -/
@[expose] def EFG.noChanceBool (G : EFG) : Bool :=
  G.nodes.all fun ns =>
    match ns with
    | .chance _ => false
    | _ => true

/-- `EFG.noChanceBool` decides `EFG.NoChance`. -/
theorem EFG.noChanceBool_eq_true_iff (G : EFG) : G.noChanceBool = true ↔ G.NoChance := by
  unfold EFG.noChanceBool; simp only [EFG.noChance_iff]
  rw [List.all_eq_true]
  constructor
  · intro h v edges hv
    have hv' := h (G.nodes[v]) (List.getElem_mem v.2)
    rw [hv] at hv'; cases hv'
  · intro h ns hns
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hns
    cases hnv : G.nodes[v] with
    | leaf _ => rfl
    | decision _ _ _ => rfl
    | chance edges => exact absurd hnv (h ⟨v, hv⟩ edges)

/-- Decidable check for `EFG.IsTwoPlayerNoChance`. -/
@[expose] def EFG.isTwoPlayerNoChanceBool (G : EFG) : Bool :=
  decide (G.numPlayers = 2) && G.noChanceBool

/-- `EFG.isTwoPlayerNoChanceBool` decides `EFG.IsTwoPlayerNoChance`. -/
theorem EFG.isTwoPlayerNoChanceBool_eq_true_iff (G : EFG) :
    G.isTwoPlayerNoChanceBool = true ↔ G.IsTwoPlayerNoChance := by
  simp [EFG.isTwoPlayerNoChanceBool, EFG.isTwoPlayerNoChance_iff, EFG.noChanceBool_eq_true_iff]

/-- Decidable check for `EFGInstance.Valid`. -/
@[expose] def EFGInstance.validBool (inst : EFGInstance) : Bool :=
  inst.game.validBool && decide (inst.objWeights.length = inst.game.numPlayers)

/-- `EFGInstance.validBool` decides `EFGInstance.Valid`. -/
theorem EFGInstance.validBool_eq_true_iff (inst : EFGInstance) :
    inst.validBool = true ↔ inst.Valid := by
  simp [EFGInstance.validBool, EFGInstance.valid_iff, EFG.validBool_eq_true_iff]

/-- `EFG.noChanceBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_noChanceBool :
    ComputableInPolyTime EFG.noChanceBool encEFG encBool := by
  have hpred : ComputableInPolyTime (fun p : EFG × NodeSpec => !encNodeSpec_chance_matches p.2)
      (encPair encEFG encNodeSpec) encBool :=
    bool_not.comp (encNodeSpec_chance_matches_polyTime.comp (snd encEFG encNodeSpec))
  have hres := allWithInput (test := fun (_ : EFG) ns => !encNodeSpec_chance_matches ns)
    (encEFG_nodes_polyTime id') hpred
  refine hres.of_enc_eq fun G => congrArg encBool ?_
  unfold EFG.noChanceBool
  congr 1; funext ns; cases ns <;> rfl

/-- `EFG.isTwoPlayerNoChanceBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isTwoPlayerNoChanceBool :
    ComputableInPolyTime EFG.isTwoPlayerNoChanceBool encEFG encBool :=
  bool_and' (decide_eq' (encEFG_numPlayers_polyTime id') (const 2))
    computableInPolyTime_noChanceBool

private def validCheckOrderStep (G : EFG) (v : ℕ) : Bool :=
  match G.nodes[v]? with
  | none => false
  | some ns => ns.children.all fun c => decide (v < c ∧ c < G.nodes.length)

private def validCheckOrder (G : EFG) : Bool :=
  (List.range G.nodes.length).all (validCheckOrderStep G)

private def validParentCount (G : EFG) (u v : ℕ) : ℕ :=
  match G.nodes[v]? with
  | some ns => ns.children.count u
  | none => 0

private def validCheckParentsStep (G : EFG) (u : ℕ) : Bool :=
  if u = 0 then true
  else decide (((List.range G.nodes.length).map (validParentCount G u)).sum = 1)

private def validCheckParents (G : EFG) : Bool :=
  (List.range G.nodes.length).all (validCheckParentsStep G)

private def validCheckNodesStep (G : EFG) (v : ℕ) : Bool :=
  match G.nodes[v]? with
  | none => false
  | some (.leaf ps) => decide (ps.length = G.numPlayers)
  | some (.chance edges) =>
    !edges.isEmpty && edges.all (fun e => decide (0 ≤ e.1)) &&
    decide ((edges.map Prod.fst).sum = 1)
  | some (.decision p _ edges) => decide (p < G.numPlayers) && !edges.isEmpty

private def validCheckNodes (G : EFG) : Bool :=
  (List.range G.nodes.length).all (validCheckNodesStep G)

private def validInfoPair (G : EFG) (u v : ℕ) : Bool :=
  match G.nodes[u]?, G.nodes[v]? with
  | some (.decision p₁ I₁ e₁), some (.decision p₂ I₂ e₂) =>
    if p₁ = p₂ ∧ I₁ = I₂ then
      decide (e₁.length = e₂.length ∧ G.playerHistoryFast p₁ u = G.playerHistoryFast p₁ v)
    else true
  | _, _ => true

private def validCheckInfoSets (G : EFG) : Bool :=
  (List.range G.nodes.length).all fun u =>
    (List.range G.nodes.length).all (validInfoPair G u)

private theorem validBool_eq_checks (G : EFG) :
    G.validBool =
      (!G.nodes.isEmpty && validCheckOrder G && validCheckParents G &&
        validCheckNodes G && validCheckInfoSets G) := by
  have hiff : G.validBool = true ↔
      (!G.nodes.isEmpty && validCheckOrder G && validCheckParents G &&
        validCheckNodes G && validCheckInfoSets G) = true := by
    rw [G.validBool_eq_true_iff]
    simp only [EFG.valid_iff, EFG.treeValid_iff, EFG.perfectRecall_iff]
    unfold validCheckOrder validCheckOrderStep validCheckParents validCheckParentsStep
      validParentCount validCheckNodes validCheckNodesStep validCheckInfoSets validInfoPair
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨hne, hord, hpar⟩, hnode, harity, hpr⟩
      have hT : G.TreeValid := ⟨hne, hord, hpar⟩
      refine ⟨⟨⟨⟨hne, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro v hv
        rw [List.getElem?_eq_getElem hv, List.all_eq_true]
        exact fun c hc => decide_eq_true (hord ⟨v, hv⟩ c hc)
      · intro u hu
        split_ifs with h0
        · rfl
        · exact decide_eq_true (hpar ⟨u, hu⟩ (Nat.pos_of_ne_zero h0))
      · intro v hv
        rw [List.getElem?_eq_getElem hv]
        have h := hnode ⟨v, hv⟩
        simp only [Fin.getElem_fin] at h
        cases hnv : G.nodes[v] with
        | leaf ps =>
          rw [hnv] at h; exact decide_eq_true h
        | chance edges =>
          rw [hnv] at h
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true, decide_eq_true_eq]
          exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        | decision p I edges =>
          rw [hnv] at h
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            decide_eq_true_eq]
          exact h
      · intro u hu v hv
        rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv]
        cases hnu : G.nodes[u] <;> cases hnv : G.nodes[v] <;> try trivial
        rename_i p₁ I₁ e₁ p₂ I₂ e₂
        dsimp only
        split_ifs with heq
        · rcases heq with ⟨rfl, rfl⟩
          rw [G.playerHistoryFast_eq_playerHistory hT hu,
            G.playerHistoryFast_eq_playerHistory hT hv]
          exact decide_eq_true ⟨harity ⟨u, hu⟩ ⟨v, hv⟩ p₁ I₁ e₁ e₂ hnu hnv,
            hpr ⟨u, hu⟩ ⟨v, hv⟩ p₁ I₁ e₁ e₂ hnu hnv⟩
        · rfl
    · rintro ⟨⟨⟨⟨hne, hord⟩, hpar⟩, hnode⟩, hinfo⟩
      have hT : G.TreeValid := by
        refine ⟨hne, ?_, ?_⟩
        · intro v c hc
          have hv := hord v.1 v.2
          rw [List.getElem?_eq_getElem v.2, List.all_eq_true] at hv
          exact of_decide_eq_true (hv c hc)
        · intro u hu
          have h := hpar u.1 u.2
          simp only [Nat.ne_of_gt hu, ↓reduceIte, decide_eq_true_eq] at h
          exact h
      refine ⟨hT, ?_, ?_, ?_⟩
      · intro v
        have hv := hnode v.1 v.2
        rw [List.getElem?_eq_getElem v.2] at hv
        cases hnv : G.nodes[v.1] with
        | leaf ps =>
          simp only [hnv, decide_eq_true_eq] at hv; exact hv
        | chance edges =>
          simp only [hnv, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true, decide_eq_true_eq] at hv
          exact ⟨hv.1.1, hv.1.2, hv.2⟩
        | decision p I edges =>
          simp only [hnv, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            decide_eq_true_eq] at hv
          exact hv
      · intro u v p I e₁ e₂ hu hv
        have h := hinfo u.1 u.2 v.1 v.2
        have hu' : G.nodes[u.1] = .decision p I e₁ := hu
        have hv' : G.nodes[v.1] = .decision p I e₂ := hv
        rw [List.getElem?_eq_getElem u.2, List.getElem?_eq_getElem v.2, hu', hv'] at h
        simp only [and_self, ↓reduceIte, decide_eq_true_eq] at h
        exact h.1
      · intro u v p I e₁ e₂ hu hv
        have h := hinfo u.1 u.2 v.1 v.2
        have hu' : G.nodes[u.1] = .decision p I e₁ := hu
        have hv' : G.nodes[v.1] = .decision p I e₂ := hv
        rw [List.getElem?_eq_getElem u.2, List.getElem?_eq_getElem v.2, hu', hv'] at h
        dsimp only at h
        rw [G.playerHistoryFast_eq_playerHistory hT u.2,
          G.playerHistoryFast_eq_playerHistory hT v.2] at h
        simp only [and_self, ↓reduceIte, decide_eq_true_eq] at h
        exact h.2
  cases h1 : G.validBool <;> cases h2 : (!G.nodes.isEmpty && validCheckOrder G &&
      validCheckParents G && validCheckNodes G && validCheckInfoSets G) <;> simp_all

private theorem computableInPolyTime_validCheckOrder :
    ComputableInPolyTime validCheckOrder encEFG encBool := by
  have hrange : ComputableInPolyTime (fun G : EFG => List.range G.nodes.length)
      encEFG (encList encUnary) :=
    range.comp ((length encNodeSpec).comp (encEFG_nodes_polyTime id'))
  have hstep : ComputableInPolyTime
      (fun p : EFG × ℕ => validCheckOrderStep p.1 p.2)
      (encPair encEFG encUnary) encBool := by
    let encP := encPair encEFG encUnary
    have hget : ComputableInPolyTime (fun p : EFG × ℕ => p.1.nodes[p.2]?)
        encP (encOption encNodeSpec) :=
      getElem? (encEFG_nodes_polyTime (fst encEFG encUnary)) (snd encEFG encUnary)
    have hsome : ComputableInPolyTime
        (fun q : (EFG × ℕ) × NodeSpec =>
          q.2.children.all fun c => decide (q.1.2 < c) && decide (c < q.1.1.nodes.length))
        (encPair encP encNodeSpec) encBool := by
      have hch := computableInPolyTime_nodeSpec_children.comp (snd encP encNodeSpec)
      have hcpred : ComputableInPolyTime
          (fun r : ((EFG × ℕ) × NodeSpec) × ℕ =>
            decide (r.1.1.2 < r.2) && decide (r.2 < r.1.1.1.nodes.length))
          (encPair (encPair encP encNodeSpec) encNat) encBool := by
        have hr1 := (fst encP encNodeSpec).comp (fst (encPair encP encNodeSpec) encNat)
        have hv := unary_to_binary.comp ((snd encEFG encUnary).comp hr1)
        have hn := unary_to_binary.comp
          ((length encNodeSpec).comp (encEFG_nodes_polyTime ((fst encEFG encUnary).comp hr1)))
        have hc := snd (encPair encP encNodeSpec) encNat
        exact bool_and' (binary_lt' hv hc) (binary_lt' hc hn)
      exact allWithInput
        (test := fun (q : (EFG × ℕ) × NodeSpec) c =>
          decide (q.1.2 < c) && decide (c < q.1.1.nodes.length))
        hch hcpred
    have hres := optionElimWithInput
      (body := fun (p : EFG × ℕ) ns =>
        ns.children.all fun c => decide (p.2 < c) && decide (c < p.1.nodes.length))
      hget (const false) hsome
    refine hres.of_enc_eq fun ⟨G, v⟩ => congrArg encBool ?_
    unfold validCheckOrderStep
    cases G.nodes[v]? <;> simp
  exact allWithInput (test := validCheckOrderStep) hrange hstep

private theorem computableInPolyTime_validCheckParents :
    ComputableInPolyTime validCheckParents encEFG encBool := by
  have hrange : ComputableInPolyTime (fun G : EFG => List.range G.nodes.length)
      encEFG (encList encUnary) :=
    range.comp ((length encNodeSpec).comp (encEFG_nodes_polyTime id'))
  have hstep : ComputableInPolyTime
      (fun p : EFG × ℕ => validCheckParentsStep p.1 p.2)
      (encPair encEFG encUnary) encBool := by
    let encP := encPair encEFG encUnary
    have hrange' : ComputableInPolyTime (fun p : EFG × ℕ => List.range p.1.nodes.length)
        encP (encList encUnary) := hrange.comp (fst encEFG encUnary)
    have hcnt : ComputableInPolyTime
        (fun q : (EFG × ℕ) × ℕ => validParentCount q.1.1 q.1.2 q.2)
        (encPair encP encUnary) encNat := by
      have hget : ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => q.1.1.nodes[q.2]?)
          (encPair encP encUnary) (encOption encNodeSpec) :=
        getElem? (encEFG_nodes_polyTime ((fst encEFG encUnary).comp (fst encP encUnary)))
          (snd encP encUnary)
      have hch : ComputableInPolyTime
          (fun q : (EFG × ℕ) × ℕ => (q.1.1.nodes[q.2]?).elim [] NodeSpec.children)
          (encPair encP encUnary) (encList encNat) :=
        optionElimWithInput (body := fun (_ : (EFG × ℕ) × ℕ) ns => ns.children) hget (const [])
          (computableInPolyTime_nodeSpec_children.comp (snd (encPair encP encUnary) encNodeSpec))
      have hu := unary_to_binary.comp ((snd encEFG encUnary).comp (fst encP encUnary))
      have hres := unary_to_binary.comp (countWithInput hch hu)
      refine hres.of_enc_eq fun ⟨⟨G, u⟩, v⟩ => congrArg encNat ?_
      unfold validParentCount
      dsimp only [Function.comp_def]
      cases G.nodes[v]? <;> simp
    have hsum : ComputableInPolyTime
        (fun p : EFG × ℕ => ((List.range p.1.nodes.length).map (validParentCount p.1 p.2)).sum)
        encP encNat :=
      binary_sum.comp (mapWithInput (f := fun (p : EFG × ℕ) v => validParentCount p.1 p.2 v)
        hrange' hcnt)
    have hres := ite (decide_eq' (snd encEFG encUnary) (const 0)) (const true)
      (decide_eq' hsum (const 1))
    refine hres.of_enc_eq fun ⟨G, u⟩ => congrArg encBool ?_
    unfold validCheckParentsStep
    by_cases hu : u = 0 <;> simp [hu]
  exact allWithInput (test := validCheckParentsStep) hrange hstep

private theorem computableInPolyTime_validCheckNodes :
    ComputableInPolyTime validCheckNodes encEFG encBool := by
  have hrange : ComputableInPolyTime (fun G : EFG => List.range G.nodes.length)
      encEFG (encList encUnary) :=
    range.comp ((length encNodeSpec).comp (encEFG_nodes_polyTime id'))
  have hstep : ComputableInPolyTime
      (fun p : EFG × ℕ => validCheckNodesStep p.1 p.2)
      (encPair encEFG encUnary) encBool := by
    let encP := encPair encEFG encUnary
    have hget : ComputableInPolyTime (fun p : EFG × ℕ => p.1.nodes[p.2]?)
        encP (encOption encNodeSpec) :=
      getElem? (encEFG_nodes_polyTime (fst encEFG encUnary)) (snd encEFG encUnary)
    have h0 : ComputableInPolyTime
        (fun r : (EFG × ℕ) × List ℚ => decide (r.2.length = r.1.1.numPlayers))
        (encPair encP (encList encRat)) encBool :=
      decide_eq' ((length encRat).comp (snd encP (encList encRat)))
        (encEFG_numPlayers_polyTime ((fst encEFG encUnary).comp (fst encP (encList encRat))))
    have h1 : ComputableInPolyTime
        (fun r : (EFG × ℕ) × List (ℚ × ℕ) =>
          !r.2.isEmpty && r.2.all (fun e => decide (0 ≤ e.1)) &&
            decide ((r.2.map Prod.fst).sum = 1))
        (encPair encP (encList (encPair encRat encNat))) encBool := by
      let encE := encList (encPair encRat encNat)
      have hedges := snd encP encE
      have hne := bool_not.comp ((listIsEmpty' (encPair encRat encNat)).comp hedges)
      have hge0 : ComputableInPolyTime
          (fun q : ((EFG × ℕ) × List (ℚ × ℕ)) × (ℚ × ℕ) => decide (0 ≤ q.2.1))
          (encPair (encPair encP encE) (encPair encRat encNat)) encBool := by
        have h := rat_le' (const (0 : ℚ))
          ((fst encRat encNat).comp (snd (encPair encP encE) (encPair encRat encNat)))
        dsimp only [Function.comp_def] at h
        exact h
      have hnonneg := allWithInput
        (test := fun (_ : (EFG × ℕ) × List (ℚ × ℕ)) (e : ℚ × ℕ) => decide (0 ≤ e.1))
        hedges hge0
      have hsum1 := rat_eq'
        (computableInPolyTime_rat_sum.comp ((map (fst encRat encNat)).comp hedges))
        (const (1 : ℚ))
      exact bool_and' (bool_and' hne hnonneg) hsum1
    have h2 : ComputableInPolyTime
        (fun r : (EFG × ℕ) × (ℕ × ℕ × List ℕ) =>
          decide (r.2.1 < r.1.1.numPlayers) && !r.2.2.2.isEmpty)
        (encPair encP (encPair encNat (encPair encNat (encList encNat)))) encBool := by
      let encDec := encPair encNat (encPair encNat (encList encNat))
      have hr1 := fst encP encDec
      have hr2 := snd encP encDec
      have hpl := (fst encNat (encPair encNat (encList encNat))).comp hr2
      have hnp := unary_to_binary.comp (encEFG_numPlayers_polyTime ((fst encEFG encUnary).comp hr1))
      have hedges := (snd encNat (encList encNat)).comp
        ((snd encNat (encPair encNat (encList encNat))).comp hr2)
      exact bool_and' (binary_lt' hpl hnp) (bool_not.comp ((listIsEmpty' encNat).comp hedges))
    have hbody := encNodeSpec_elim_polyTime h0 h1 h2
    have hres := optionElimWithInput
      (body := fun (p : EFG × ℕ) ns =>
        encNodeSpec_elim ns
          (fun a => decide (a.length = p.1.numPlayers))
          (fun a => !a.isEmpty && a.all (fun e => decide (0 ≤ e.1)) &&
            decide ((a.map Prod.fst).sum = 1))
          (fun a => decide (a.1 < p.1.numPlayers) && !a.2.2.isEmpty))
      hget (const false) hbody
    refine hres.of_enc_eq fun ⟨G, v⟩ => congrArg encBool ?_
    unfold validCheckNodesStep
    cases G.nodes[v]? with
    | none => rfl
    | some ns => cases ns <;> rfl
  exact allWithInput (test := validCheckNodesStep) hrange hstep

private theorem computableInPolyTime_validInfoPair :
    ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => validInfoPair q.1.1 q.1.2 q.2)
      (encPair (encPair encEFG encUnary) encUnary) encBool := by
  let encQ := encPair (encPair encEFG encUnary) encUnary
  let encDec := encPair encNat (encPair encNat (encList encNat))
  have hdecU : ComputableInPolyTime
      (fun q : (EFG × ℕ) × ℕ =>
        (q.1.1.nodes[q.1.2]?).elim none encNodeSpec_decision_payload?)
      encQ (encOption encDec) := by
    have hget : ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => q.1.1.nodes[q.1.2]?)
        encQ (encOption encNodeSpec) :=
      getElem?
        (encEFG_nodes_polyTime
          ((fst encEFG encUnary).comp (fst (encPair encEFG encUnary) encUnary)))
        ((snd encEFG encUnary).comp (fst (encPair encEFG encUnary) encUnary))
    exact optionElimWithInput
      (body := fun (_ : (EFG × ℕ) × ℕ) ns => encNodeSpec_decision_payload? ns)
      hget (const none)
      (encNodeSpec_decision_payload?_polyTime.comp (snd encQ encNodeSpec))
  have hdecV : ComputableInPolyTime
      (fun q : (EFG × ℕ) × ℕ =>
        (q.1.1.nodes[q.2]?).elim none encNodeSpec_decision_payload?)
      encQ (encOption encDec) := by
    have hget : ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => q.1.1.nodes[q.2]?)
        encQ (encOption encNodeSpec) :=
      getElem?
        (encEFG_nodes_polyTime
          ((fst encEFG encUnary).comp (fst (encPair encEFG encUnary) encUnary)))
        (snd (encPair encEFG encUnary) encUnary)
    exact optionElimWithInput
      (body := fun (_ : (EFG × ℕ) × ℕ) ns => encNodeSpec_decision_payload? ns)
      hget (const none)
      (encNodeSpec_decision_payload?_polyTime.comp (snd encQ encNodeSpec))
  have hinner : ComputableInPolyTime
      (fun s : (((EFG × ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) × (ℕ × ℕ × List ℕ) =>
        if decide (s.1.2.1 = s.2.1) && decide (s.1.2.2.1 = s.2.2.1) then
          decide (s.1.2.2.2.length = s.2.2.2.length) &&
            decide (s.1.1.1.1.playerHistoryFast s.1.2.1 s.1.1.1.2 =
              s.1.1.1.1.playerHistoryFast s.1.2.1 s.1.1.2)
        else true)
      (encPair (encPair encQ encDec) encDec) encBool := by
    have hs1 := fst (encPair encQ encDec) encDec
    have hq := (fst encQ encDec).comp hs1
    have hd1 := (snd encQ encDec).comp hs1
    have hd2 := snd (encPair encQ encDec) encDec
    have hG := (fst encEFG encUnary).comp ((fst (encPair encEFG encUnary) encUnary).comp hq)
    have hu := (snd encEFG encUnary).comp ((fst (encPair encEFG encUnary) encUnary).comp hq)
    have hv := (snd (encPair encEFG encUnary) encUnary).comp hq
    have hp1 := (fst encNat (encPair encNat (encList encNat))).comp hd1
    have hI1 := (fst encNat (encList encNat)).comp
      ((snd encNat (encPair encNat (encList encNat))).comp hd1)
    have he1 := (snd encNat (encList encNat)).comp
      ((snd encNat (encPair encNat (encList encNat))).comp hd1)
    have hp2 := (fst encNat (encPair encNat (encList encNat))).comp hd2
    have hI2 := (fst encNat (encList encNat)).comp
      ((snd encNat (encPair encNat (encList encNat))).comp hd2)
    have he2 := (snd encNat (encList encNat)).comp
      ((snd encNat (encPair encNat (encList encNat))).comp hd2)
    have hcond := bool_and' (decide_eq' hp1 hp2) (decide_eq' hI1 hI2)
    have hlenEq := decide_eq' ((length encNat).comp he1) ((length encNat).comp he2)
    have hhu := computableInPolyTime_playerHistoryFast.comp (hG.prod (hp1.prod hu))
    have hhv := computableInPolyTime_playerHistoryFast.comp (hG.prod (hp1.prod hv))
    have hhistEq := decide_eq' hhu hhv
    exact ite hcond (bool_and' hlenEq hhistEq) (const true)
  have hmid := optionElimWithInput
    (body := fun (r : ((EFG × ℕ) × ℕ) × (ℕ × ℕ × List ℕ)) (d2 : ℕ × ℕ × List ℕ) =>
      if decide (r.2.1 = d2.1) && decide (r.2.2.1 = d2.2.1) then
        decide (r.2.2.2.length = d2.2.2.length) &&
          decide (r.1.1.1.playerHistoryFast r.2.1 r.1.1.2 =
            r.1.1.1.playerHistoryFast r.2.1 r.1.2)
      else true)
    (hdecV.comp (fst encQ encDec)) (const true) hinner
  have hres := optionElimWithInput
    (body := fun (q : (EFG × ℕ) × ℕ) (d1 : ℕ × ℕ × List ℕ) =>
      ((q.1.1.nodes[q.2]?).elim none encNodeSpec_decision_payload?).elim true fun d2 =>
        if decide (d1.1 = d2.1) && decide (d1.2.1 = d2.2.1) then
          decide (d1.2.2.length = d2.2.2.length) &&
            decide (q.1.1.playerHistoryFast d1.1 q.1.2 = q.1.1.playerHistoryFast d1.1 q.2)
        else true)
    hdecU (const true) hmid
  refine hres.of_enc_eq fun ⟨⟨G, u⟩, v⟩ => congrArg encBool ?_
  unfold validInfoPair
  cases G.nodes[u]? with
  | none => rfl
  | some nsu =>
    cases nsu with
    | leaf _ => rfl
    | chance _ => rfl
    | decision p₁ I₁ e₁ =>
      cases G.nodes[v]? with
      | none => rfl
      | some nsv =>
        cases nsv with
        | leaf _ => rfl
        | chance _ => rfl
        | decision p₂ I₂ e₂ =>
          simp [encNodeSpec_decision_payload?]

private theorem computableInPolyTime_validCheckInfoSets :
    ComputableInPolyTime validCheckInfoSets encEFG encBool := by
  have hrange : ComputableInPolyTime (fun G : EFG => List.range G.nodes.length)
      encEFG (encList encUnary) :=
    range.comp ((length encNodeSpec).comp (encEFG_nodes_polyTime id'))
  have hinner : ComputableInPolyTime
      (fun p : EFG × ℕ => (List.range p.1.nodes.length).all (validInfoPair p.1 p.2))
      (encPair encEFG encUnary) encBool :=
    allWithInput (test := fun (p : EFG × ℕ) v => validInfoPair p.1 p.2 v)
      (hrange.comp (fst encEFG encUnary)) computableInPolyTime_validInfoPair
  exact allWithInput (test := fun G u => (List.range G.nodes.length).all (validInfoPair G u))
    hrange hinner

/-- `EFG.validBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validBool :
    ComputableInPolyTime EFG.validBool encEFG encBool := by
  have hne : ComputableInPolyTime (fun G : EFG => !G.nodes.isEmpty) encEFG encBool :=
    bool_not.comp ((listIsEmpty' encNodeSpec).comp (encEFG_nodes_polyTime id'))
  have hres := bool_and' (bool_and' (bool_and' (bool_and' hne
    computableInPolyTime_validCheckOrder)
    computableInPolyTime_validCheckParents)
    computableInPolyTime_validCheckNodes)
    computableInPolyTime_validCheckInfoSets
  exact hres.of_enc_eq fun G => congrArg encBool (validBool_eq_checks G)

/-- `EFGInstance.validBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_instanceValidBool :
    ComputableInPolyTime EFGInstance.validBool encEFGInstance encBool :=
  bool_and'
    (computableInPolyTime_validBool.comp (encEFGInstance_game_polyTime id'))
    (decide_eq' ((length encRat).comp (encEFGInstance_objWeights_polyTime id'))
      (encEFG_numPlayers_polyTime (encEFGInstance_game_polyTime id')))

end Papers.arxiv_2507_11509

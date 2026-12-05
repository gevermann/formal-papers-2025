module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Guan, Shaohua Zhang, "Optimizing Text
   Search: A Novel Pattern Matching Algorithm Based on Ukkonen's Approach", arXiv:2512.16927,
   https://arxiv.org/abs/2512.16927. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16927.SuffixTreeDefs

/-!
# Ukkonen's Online Suffix Tree Construction Algorithm and Linear Time Bound

Executable formalization of Ukkonen's online linear-time Suffix Tree construction algorithm
(Ukkonen 1995 [14]), the core tree-building engine in Sections I, II, III.B, IV.B.2, and V of
Xinyu Guan and Shaohua Zhang, *"Optimizing Text Search: A Novel Pattern Matching Algorithm Based
on Ukkonen's Approach"* (`arXiv:2512.16927`).

## Main definitions

- `UkkonenState`: state of Ukkonen's online construction tracking the node arena, active point
  `(activeNode, activeLen)`, remaining suffix count `remainder`, and exact primitive operation
  counters (`canonSteps`, `rule2Steps`, `rule3Steps`).
- `StepResult` and `ukkonenExtendStep`: single extension step implementing Rule 2 (leaf attachment
  / edge splitting with suffix-link wiring) and Rule 3 (show-stopper early termination).
- `canonizeAux` and `canonize`: skip-count canonicalization of the active point along internal
  edges.
- `ukkonenPhaseLoopAux`, `ukkonenPhaseLoop`, and `ukkonenPhase`: online phase execution.
- `ukkonenBuildState` and `ukkonenBuild`: end-to-end Suffix Tree construction on `terminated t`.

## Main results

- `ukkonenBuildState_steps_le` and `ukkonenBuild_steps_le`: unconditional exact linear time bound
  `canonSteps + rule2Steps + rule3Steps ≤ 3 * (t.length + 1)` (`O(n)` total tree operations).
- `mississippi_suffixTree_nodeCount`: exact verification of Section IV.B.2 (L167) that the Suffix
  Tree of `"Mississippi$"` uses exactly `19` nodes (compared to `66` for the Suffix Trie).
-/

public section

namespace Papers.arxiv_2512_16927

section UkkonenAlgorithm

/-- State of Ukkonen's online Suffix Tree construction (§I, §II [14], §III.B). -/
@[ext]
structure UkkonenState (β : Type*) where
  /-- Arena of Suffix Tree nodes with root at index `0`. -/
  nodes : Array (STNode β)
  /-- Active node ID in the current active point. -/
  activeNode : ℕ
  /-- Active length offset along the outgoing edge from `activeNode`. -/
  activeLen : ℕ
  /-- Count of remaining implicit suffixes awaiting explicit leaf creation. -/
  remainder : ℕ
  /-- Cumulative skip-count canonicalization transitions performed. -/
  canonSteps : ℕ
  /-- Cumulative Ukkonen Rule 2 (leaf creation / edge split) extensions performed. -/
  rule2Steps : ℕ
  /-- Cumulative Ukkonen Rule 3 (show-stopper) phase terminations performed. -/
  rule3Steps : ℕ

/-- Outcome of a single Ukkonen extension step: either the phase terminates (`done`, Rule 3 or
out-of-bounds guard) or continues to the next shorter suffix (`cont`, Rule 2). -/
inductive StepResult (β : Type*) where
  | done (st : UkkonenState β) : StepResult β
  | cont (lastNew : Option ℕ) (st : UkkonenState β) : StepResult β

variable {β : Type*}

/-- Initial Ukkonen state containing only the root node `0`. -/
@[expose] def UkkonenState.init : UkkonenState β :=
  { nodes := #[⟨0, some 0, 0, []⟩]
    activeNode := 0
    activeLen := 0
    remainder := 0
    canonSteps := 0
    rule2Steps := 0
    rule3Steps := 0 }

/-- Node array of `UkkonenState.init`. -/
@[simp]
theorem UkkonenState.init_nodes :
    (UkkonenState.init : UkkonenState β).nodes = #[⟨0, some 0, 0, []⟩] := rfl

/-- Initial `activeNode` is the root `0`. -/
@[simp]
theorem UkkonenState.init_activeNode :
    (UkkonenState.init : UkkonenState β).activeNode = 0 := rfl

/-- Initial `activeLen` is `0`. -/
@[simp]
theorem UkkonenState.init_activeLen :
    (UkkonenState.init : UkkonenState β).activeLen = 0 := rfl

/-- Initial `remainder` is `0`. -/
@[simp]
theorem UkkonenState.init_remainder :
    (UkkonenState.init : UkkonenState β).remainder = 0 := rfl

/-- Wire the suffix link of a newly created internal node `lastNew` (if any) to `target`. -/
@[expose] def setSuffixLink (nodes : Array (STNode β)) (lastNew : Option ℕ) (target : ℕ) :
    Array (STNode β) :=
  match lastNew with
  | none => nodes
  | some prev =>
    if h : prev < nodes.size then
      nodes.set prev { nodes[prev]'h with suffixLink := target } h
    else nodes

/-- `setSuffixLink` preserves the number of nodes in the arena. -/
@[simp]
theorem size_setSuffixLink (nodes : Array (STNode β)) (lastNew : Option ℕ) (target : ℕ) :
    (setSuffixLink nodes lastNew target).size = nodes.size := by
  cases lastNew with
  | none => rfl
  | some prev =>
    dsimp only [setSuffixLink]
    split_ifs <;> simp

/-- `setSuffixLink` preserves `edgeStart`, `edgeEnd`, and `children` of every node, and updates
only `suffixLink` on `prev` when `lastNew = some prev`. -/
theorem getElem_setSuffixLink_fields (nodes : Array (STNode β)) (lastNew : Option ℕ)
    (target : ℕ) (v : ℕ) (hv : v < nodes.size) :
    ((setSuffixLink nodes lastNew target)[v]'(by rw [size_setSuffixLink]; exact hv)).edgeStart =
        (nodes[v]'hv).edgeStart ∧
      ((setSuffixLink nodes lastNew target)[v]'(by rw [size_setSuffixLink]; exact hv)).edgeEnd =
        (nodes[v]'hv).edgeEnd ∧
      ((setSuffixLink nodes lastNew target)[v]'(by rw [size_setSuffixLink]; exact hv)).children =
        (nodes[v]'hv).children ∧
      ((setSuffixLink nodes lastNew target)[v]'(by rw [size_setSuffixLink]; exact hv)).suffixLink =
        if lastNew = some v then target else (nodes[v]'hv).suffixLink := by
  cases lastNew with
  | none => simp [setSuffixLink]
  | some prev =>
    dsimp only [setSuffixLink]
    by_cases hprev : prev < nodes.size
    · simp only [hprev, ↓reduceDIte]
      by_cases hvp : prev = v
      · subst hvp; simp
      · have hget : (nodes.set prev
            { nodes[prev] with suffixLink := target } hprev)[v]'(by
              rw [Array.size_set]; exact hv) = nodes[v]'hv :=
          Array.getElem_set_ne hprev hv (by omega)
        simp [hget, hvp]
    · simp only [hprev, ↓reduceDIte]
      have hne : prev ≠ v := fun h ↦ hprev (h ▸ hv)
      simp [hne]

/-- Structurally recursive skip-count canonicalization of the active point `(activeNode, activeLen)`
bounded by `fuel` (invoked with `fuel = st.activeLen`). -/
@[expose] def canonizeAux [DecidableEq β] (w : Array β) (i : ℕ) :
    ℕ → UkkonenState β → UkkonenState β
  | 0, st => st
  | fuel + 1, st =>
    if 0 < st.activeLen then
      match w[i - st.activeLen]?, st.nodes[st.activeNode]? with
      | some c, some nd =>
        match nd.lookupChild c with
        | some ch =>
          match st.nodes[ch]? with
          | some chNd =>
            let eLen := chNd.edgeLen (i + 1)
            if 0 < eLen ∧ eLen ≤ st.activeLen then
              canonizeAux w i fuel
                { st with
                  activeNode := ch
                  activeLen := st.activeLen - eLen
                  canonSteps := st.canonSteps + 1 }
            else st
          | none => st
        | none => st
      | _, _ => st
    else st

/-- Skip-count canonicalization of the active point `(activeNode, activeLen)` during phase `i`. -/
@[expose] def canonize [DecidableEq β] (w : Array β) (i : ℕ) (st : UkkonenState β) :
    UkkonenState β :=
  canonizeAux w i st.activeLen st

/-- Single Ukkonen extension step on an already-canonicalized state `st1` during phase `i` for
character `c = w[i]`. Returns `.done` on Rule 3 (show-stopper) or `.cont` on Rule 2 (leaf
attachment or edge split with suffix-link wiring). -/
@[expose] def ukkonenExtendStep [DecidableEq β] (w : Array β) (i : ℕ) (c : β)
    (lastNew : Option ℕ) (st1 : UkkonenState β) : StepResult β :=
  let nodes := st1.nodes
  if hact : st1.activeNode < nodes.size then
    let actNd := nodes[st1.activeNode]'hact
    if st1.activeLen = 0 then
      match actNd.lookupChild c with
      | some _ =>
        let nodes' := setSuffixLink nodes lastNew st1.activeNode
        .done { st1 with nodes := nodes', activeLen := 1, rule3Steps := st1.rule3Steps + 1 }
      | none =>
        let leafId := nodes.size
        let leafNd : STNode β := ⟨i, none, 0, []⟩
        let actNd' := actNd.setChild c leafId
        let nodes1 := (nodes.set st1.activeNode actNd' hact).push leafNd
        let nodes2 := setSuffixLink nodes1 lastNew st1.activeNode
        let nextActive := if st1.activeNode = 0 then 0 else actNd.suffixLink
        .cont none
          { st1 with
            nodes := nodes2
            activeNode := nextActive
            remainder := st1.remainder - 1
            rule2Steps := st1.rule2Steps + 1 }
    else
      match w[i - st1.activeLen]? with
      | none => .done st1
      | some edgeChar =>
        match actNd.lookupChild edgeChar with
        | none => .done st1
        | some ch =>
          if hch : ch < nodes.size then
            let chNd := nodes[ch]'hch
            match w[chNd.edgeStart + st1.activeLen]? with
            | none => .done st1
            | some nextChar =>
              if nextChar = c then
                let nodes' := setSuffixLink nodes lastNew st1.activeNode
                .done
                  { st1 with
                    nodes := nodes'
                    activeLen := st1.activeLen + 1
                    rule3Steps := st1.rule3Steps + 1 }
              else
                let splitPos := chNd.edgeStart + st1.activeLen
                let splitId := nodes.size
                let leafId := nodes.size + 1
                let chNd' : STNode β := { chNd with edgeStart := splitPos }
                let leafNd : STNode β := ⟨i, none, 0, []⟩
                let splitNd : STNode β :=
                  ⟨chNd.edgeStart, some splitPos, 0, [(nextChar, ch), (c, leafId)]⟩
                let actNd' := actNd.setChild edgeChar splitId
                let nodes1 := nodes.set st1.activeNode actNd' hact
                have hch1 : ch < nodes1.size := by simpa [nodes1] using hch
                let nodes2 := ((nodes1.set ch chNd' hch1).push splitNd).push leafNd
                let nodes3 := setSuffixLink nodes2 lastNew splitId
                let nextActive := if st1.activeNode = 0 then 0 else actNd.suffixLink
                let nextLen := if st1.activeNode = 0 then st1.activeLen - 1 else st1.activeLen
                .cont (some splitId)
                  { st1 with
                    nodes := nodes3
                    activeNode := nextActive
                    activeLen := nextLen
                    remainder := st1.remainder - 1
                    rule2Steps := st1.rule2Steps + 1 }
          else .done st1
  else .done st1

/-- Structurally recursive inner extension loop for Ukkonen phase `i` inserting character
`c = w[i]`. Each Rule 2 step decrements `fuel` and `st.remainder` by `1`; Rule 3 terminates
immediately. -/
@[expose] def ukkonenPhaseLoopAux [DecidableEq β] (w : Array β) (i : ℕ) (c : β) :
    ℕ → Option ℕ → UkkonenState β → UkkonenState β
  | 0, _, st => st
  | fuel + 1, lastNew, st =>
    if 0 < st.remainder then
      match ukkonenExtendStep w i c lastNew (canonize w i st) with
      | .done st' => st'
      | .cont nextLast stNext => ukkonenPhaseLoopAux w i c fuel nextLast stNext
    else st

/-- Execute the inner extension loop of Ukkonen phase `i` starting with `fuel = st.remainder`. -/
@[expose] def ukkonenPhaseLoop [DecidableEq β] (w : Array β) (i : ℕ) (c : β)
    (lastNew : Option ℕ) (st : UkkonenState β) : UkkonenState β :=
  ukkonenPhaseLoopAux w i c st.remainder lastNew st

/-- Execute one online phase `i` of Ukkonen's algorithm for character `c = w[i]`. -/
@[expose] def ukkonenPhase [DecidableEq β] (w : Array β) (i : ℕ) (c : β)
    (st : UkkonenState β) : UkkonenState β :=
  ukkonenPhaseLoop w i c none { st with remainder := st.remainder + 1 }

/-- Run the first `k` phases of Ukkonen's online construction on `w`. -/
@[expose] def ukkonenBuildAux [DecidableEq β] (w : Array β) : ℕ → UkkonenState β
  | 0 => UkkonenState.init
  | k + 1 =>
    let st := ukkonenBuildAux w k
    match w[k]? with
    | some c => ukkonenPhase w k c st
    | none => st

/-- Final Ukkonen construction state after processing all `w.size` phases of `w`. -/
@[expose] def ukkonenBuildState [DecidableEq β] (w : Array β) : UkkonenState β :=
  ukkonenBuildAux w w.size

/-- Build the compressed Suffix Tree for text `t` via Ukkonen's online algorithm on `terminated t`
(§I, §II [14], §III.B). -/
@[expose] def ukkonenBuild {α : Type*} [DecidableEq α] (t : List α) : SuffixTree (Option α) :=
  let w := (terminated t).toArray
  ⟨w, (ukkonenBuildState w).nodes⟩

/-- Zero-fuel equation for `canonizeAux`. -/
@[simp]
theorem canonizeAux_zero [DecidableEq β] (w : Array β) (i : ℕ) (st : UkkonenState β) :
    canonizeAux w i 0 st = st := rfl

/-- Successor-fuel equation for `canonizeAux`. -/
theorem canonizeAux_succ [DecidableEq β] (w : Array β) (i f : ℕ) (st : UkkonenState β) :
    canonizeAux w i (f + 1) st =
      if 0 < st.activeLen then
        match w[i - st.activeLen]?, st.nodes[st.activeNode]? with
        | some c, some nd =>
          match nd.lookupChild c with
          | some ch =>
            match st.nodes[ch]? with
            | some chNd =>
              let eLen := chNd.edgeLen (i + 1)
              if 0 < eLen ∧ eLen ≤ st.activeLen then
                canonizeAux w i f
                  { st with
                    activeNode := ch
                    activeLen := st.activeLen - eLen
                    canonSteps := st.canonSteps + 1 }
              else st
            | none => st
          | none => st
        | _, _ => st
      else st := rfl

/-- `ukkonenExtendStep` equation when `activeLen = 0` and child edge `c` already exists (Rule 3). -/
theorem ukkonenExtendStep_zero_some [DecidableEq β] {w : Array β} {i : ℕ} {c : β}
    {lastNew : Option ℕ} {st1 : UkkonenState β}
    (hact : st1.activeNode < st1.nodes.size) (hlen0 : st1.activeLen = 0)
    {ch : ℕ} (hlook : (st1.nodes[st1.activeNode]'hact).lookupChild c = some ch) :
    ukkonenExtendStep w i c lastNew st1 =
      .done
        { st1 with
          nodes := setSuffixLink st1.nodes lastNew st1.activeNode
          activeLen := 1
          rule3Steps := st1.rule3Steps + 1 } := by
  unfold ukkonenExtendStep
  simp only [hact, ↓reduceDIte, hlen0, ↓reduceIte, hlook]

/-- `ukkonenExtendStep` equation when `activeLen = 0` and no child edge `c` exists (Rule 2 leaf). -/
theorem ukkonenExtendStep_zero_none [DecidableEq β] {w : Array β} {i : ℕ} {c : β}
    {lastNew : Option ℕ} {st1 : UkkonenState β}
    (hact : st1.activeNode < st1.nodes.size) (hlen0 : st1.activeLen = 0)
    (hlook : (st1.nodes[st1.activeNode]'hact).lookupChild c = none) :
    ukkonenExtendStep w i c lastNew st1 =
      let leafId := st1.nodes.size
      let leafNd : STNode β := ⟨i, none, 0, []⟩
      let actNd := st1.nodes[st1.activeNode]'hact
      let actNd' := actNd.setChild c leafId
      let nodes1 := (st1.nodes.set st1.activeNode actNd' hact).push leafNd
      let nodes2 := setSuffixLink nodes1 lastNew st1.activeNode
      let nextActive := if st1.activeNode = 0 then 0 else actNd.suffixLink
      .cont none
        { st1 with
          nodes := nodes2
          activeNode := nextActive
          remainder := st1.remainder - 1
          rule2Steps := st1.rule2Steps + 1 } := by
  unfold ukkonenExtendStep
  simp only [hact, ↓reduceDIte, hlen0, ↓reduceIte, hlook]

/-- `ukkonenExtendStep` equation when `activeLen > 0` and next character matches `c` (Rule 3). -/
theorem ukkonenExtendStep_pos_match [DecidableEq β] {w : Array β} {i : ℕ} {c edgeChar : β}
    {lastNew : Option ℕ} {st1 : UkkonenState β}
    (hact : st1.activeNode < st1.nodes.size) (hlen : st1.activeLen ≠ 0)
    (hw_edge : w[i - st1.activeLen]? = some edgeChar)
    {ch : ℕ} (hlook : (st1.nodes[st1.activeNode]'hact).lookupChild edgeChar = some ch)
    (hch : ch < st1.nodes.size)
    (hw_next : w[(st1.nodes[ch]'hch).edgeStart + st1.activeLen]? = some c) :
    ukkonenExtendStep w i c lastNew st1 =
      .done
        { st1 with
          nodes := setSuffixLink st1.nodes lastNew st1.activeNode
          activeLen := st1.activeLen + 1
          rule3Steps := st1.rule3Steps + 1 } := by
  unfold ukkonenExtendStep
  simp only [hact, ↓reduceDIte, hlen, ↓reduceIte, hw_edge, hlook, hch, hw_next]

/-- `ukkonenExtendStep` equation when `activeLen > 0` and next character differs from `c`
(Rule 2 mid-edge split + leaf attachment). -/
theorem ukkonenExtendStep_pos_split [DecidableEq β] {w : Array β} {i : ℕ} {c edgeChar nextChar : β}
    {lastNew : Option ℕ} {st1 : UkkonenState β}
    (hact : st1.activeNode < st1.nodes.size) (hlen : st1.activeLen ≠ 0)
    (hw_edge : w[i - st1.activeLen]? = some edgeChar)
    {ch : ℕ} (hlook : (st1.nodes[st1.activeNode]'hact).lookupChild edgeChar = some ch)
    (hch : ch < st1.nodes.size)
    (hw_next : w[(st1.nodes[ch]'hch).edgeStart + st1.activeLen]? = some nextChar)
    (hne : nextChar ≠ c) :
    ukkonenExtendStep w i c lastNew st1 =
      let actNd := st1.nodes[st1.activeNode]'hact
      let chNd := st1.nodes[ch]'hch
      let splitPos := chNd.edgeStart + st1.activeLen
      let splitId := st1.nodes.size
      let leafId := st1.nodes.size + 1
      let chNd' : STNode β := { chNd with edgeStart := splitPos }
      let leafNd : STNode β := ⟨i, none, 0, []⟩
      let splitNd : STNode β :=
        ⟨chNd.edgeStart, some splitPos, 0, [(nextChar, ch), (c, leafId)]⟩
      let actNd' := actNd.setChild edgeChar splitId
      let nodes1 := st1.nodes.set st1.activeNode actNd' hact
      let nodes2 := ((nodes1.set ch chNd' (by simpa [nodes1] using hch)).push splitNd).push leafNd
      let nodes3 := setSuffixLink nodes2 lastNew splitId
      let nextActive := if st1.activeNode = 0 then 0 else actNd.suffixLink
      let nextLen := if st1.activeNode = 0 then st1.activeLen - 1 else st1.activeLen
      .cont (some splitId)
        { st1 with
          nodes := nodes3
          activeNode := nextActive
          activeLen := nextLen
          remainder := st1.remainder - 1
          rule2Steps := st1.rule2Steps + 1 } := by
  unfold ukkonenExtendStep
  simp only [hact, ↓reduceDIte, hlen, ↓reduceIte, hw_edge, hlook, hch, hw_next, hne]

/-- Zero-fuel equation for `ukkonenPhaseLoopAux`. -/
@[simp]
theorem ukkonenPhaseLoopAux_zero [DecidableEq β] (w : Array β) (i : ℕ) (c : β)
    (lastNew : Option ℕ) (st : UkkonenState β) :
    ukkonenPhaseLoopAux w i c 0 lastNew st = st := rfl

/-- Successor-fuel equation for `ukkonenPhaseLoopAux`. -/
theorem ukkonenPhaseLoopAux_succ [DecidableEq β] (w : Array β) (i : ℕ) (c : β)
    (f : ℕ) (lastNew : Option ℕ) (st : UkkonenState β) :
    ukkonenPhaseLoopAux w i c (f + 1) lastNew st =
      if 0 < st.remainder then
        match ukkonenExtendStep w i c lastNew (canonize w i st) with
        | .done st' => st'
        | .cont nextLast stNext => ukkonenPhaseLoopAux w i c f nextLast stNext
      else st := rfl

/-- Characterization of `ukkonenPhase` in terms of `ukkonenPhaseLoopAux`. -/
theorem ukkonenPhase_eq_loopAux [DecidableEq β] (w : Array β) (i : ℕ) (c : β)
    (st : UkkonenState β) :
    ukkonenPhase w i c st =
      ukkonenPhaseLoopAux w i c (st.remainder + 1) none { st with remainder := st.remainder + 1 } :=
  rfl

/-- Zero-phase equation for `ukkonenBuildAux`. -/
@[simp]
theorem ukkonenBuildAux_zero [DecidableEq β] (w : Array β) :
    ukkonenBuildAux w 0 = UkkonenState.init := rfl

/-- Successor-phase equation for `ukkonenBuildAux`. -/
theorem ukkonenBuildAux_succ [DecidableEq β] (w : Array β) (k : ℕ) :
    ukkonenBuildAux w (k + 1) =
      match w[k]? with
      | some c => ukkonenPhase w k c (ukkonenBuildAux w k)
      | none => ukkonenBuildAux w k := rfl

/-- Text array projection of `ukkonenBuild`. -/
@[simp]
theorem ukkonenBuild_text {α : Type*} [DecidableEq α] (t : List α) :
    (ukkonenBuild t).text = (terminated t).toArray := rfl

/-- Node arena projection of `ukkonenBuild`. -/
theorem ukkonenBuild_nodes {α : Type*} [DecidableEq α] (t : List α) :
    (ukkonenBuild t).nodes = (ukkonenBuildState (terminated t).toArray).nodes := rfl

end UkkonenAlgorithm

section LinearTimeAnalysis

variable {β : Type*} [DecidableEq β]

/-- `canonizeAux` preserves `nodes`, `remainder`, `rule2Steps`, `rule3Steps`, and satisfies the
amortized potential inequality `canonSteps' + activeLen' ≤ canonSteps + activeLen`. -/
theorem canonizeAux_invariants (w : Array β) (i : ℕ) (fuel : ℕ) (st : UkkonenState β) :
    let st' := canonizeAux w i fuel st
    st'.nodes = st.nodes ∧
      st'.remainder = st.remainder ∧
      st'.rule2Steps = st.rule2Steps ∧
      st'.rule3Steps = st.rule3Steps ∧
      st'.canonSteps + st'.activeLen ≤ st.canonSteps + st.activeLen := by
  induction fuel generalizing st with
  | zero => simp [canonizeAux]
  | succ f ih =>
    dsimp only [canonizeAux]
    by_cases hlen : 0 < st.activeLen
    · simp only [hlen, ↓reduceIte]
      cases hw : w[i - st.activeLen]? with
      | none => simp
      | some c =>
        cases hnd : st.nodes[st.activeNode]? with
        | none => simp
        | some nd =>
          simp only
          cases hch : nd.lookupChild c with
          | none => simp
          | some ch =>
            simp only
            cases hchNd : st.nodes[ch]? with
            | none => simp
            | some chNd =>
              simp only
              by_cases he : 0 < chNd.edgeLen (i + 1) ∧ chNd.edgeLen (i + 1) ≤ st.activeLen
              · simp only [he, and_self, ↓reduceIte]
                have hrec := ih
                  { st with
                    activeNode := ch
                    activeLen := st.activeLen - chNd.edgeLen (i + 1)
                    canonSteps := st.canonSteps + 1 }
                dsimp only at hrec
                exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
              · simp [he]
    · simp [hlen]

/-- `canonize` invariants specialized at `fuel = st.activeLen`. -/
theorem canonize_invariants (w : Array β) (i : ℕ) (st : UkkonenState β) :
    let st' := canonize w i st
    st'.nodes = st.nodes ∧
      st'.remainder = st.remainder ∧
      st'.rule2Steps = st.rule2Steps ∧
      st'.rule3Steps = st.rule3Steps ∧
      st'.canonSteps + st'.activeLen ≤ st.canonSteps + st.activeLen :=
  canonizeAux_invariants w i st.activeLen st

/-- Single-step amortized operation accounting for `ukkonenExtendStep`. -/
theorem ukkonenExtendStep_step_bounds (w : Array β) (i : ℕ) (c : β) (lastNew : Option ℕ)
    (st1 : UkkonenState β) (hrem : 0 < st1.remainder) :
    match ukkonenExtendStep w i c lastNew st1 with
    | .done st' =>
      st'.rule2Steps + st'.remainder = st1.rule2Steps + st1.remainder ∧
        st1.rule3Steps ≤ st'.rule3Steps ∧
        st'.rule3Steps ≤ st1.rule3Steps + 1 ∧
        st'.canonSteps + st'.activeLen ≤
          st1.canonSteps + st1.activeLen + (st'.rule3Steps - st1.rule3Steps)
    | .cont _ stNext =>
      stNext.rule2Steps + stNext.remainder = st1.rule2Steps + st1.remainder ∧
        stNext.rule3Steps = st1.rule3Steps ∧
        stNext.canonSteps + stNext.activeLen ≤ st1.canonSteps + st1.activeLen := by
  unfold ukkonenExtendStep
  dsimp only
  by_cases hact : st1.activeNode < st1.nodes.size
  · rw [dite_eq_left_of_eq_true (eq_true hact)]
    by_cases hlen0 : st1.activeLen = 0
    · simp only [hlen0, ↓reduceIte]
      cases (st1.nodes[st1.activeNode]'hact).lookupChild c <;> dsimp only <;> omega
    · simp only [hlen0, ↓reduceIte]
      cases w[i - st1.activeLen]? with
      | none => dsimp only; omega
      | some edgeChar =>
        dsimp only
        cases (st1.nodes[st1.activeNode]'hact).lookupChild edgeChar with
        | none => dsimp only; omega
        | some ch =>
          dsimp only
          by_cases hch : ch < st1.nodes.size
          · rw [dite_eq_left_of_eq_true (eq_true hch)]
            cases w[(st1.nodes[ch]'hch).edgeStart + st1.activeLen]? with
            | none => dsimp only; omega
            | some nextChar =>
              dsimp only
              split_ifs
              · dsimp only; omega
              · dsimp only; omega
              · dsimp only; omega
          · rw [dite_eq_right_of_eq_false (eq_false hch)]; dsimp only; omega
  · rw [dite_eq_right_of_eq_false (eq_false hact)]; dsimp only; omega

/-- Exact amortized step accounting for `ukkonenPhaseLoopAux`. -/
theorem ukkonenPhaseLoopAux_step_bounds (w : Array β) (i : ℕ) (c : β) (fuel : ℕ)
    (lastNew : Option ℕ) (st : UkkonenState β) :
    let st' := ukkonenPhaseLoopAux w i c fuel lastNew st
    st'.rule2Steps + st'.remainder = st.rule2Steps + st.remainder ∧
      st.rule3Steps ≤ st'.rule3Steps ∧
      st'.rule3Steps ≤ st.rule3Steps + 1 ∧
      st'.canonSteps + st'.activeLen ≤
        st.canonSteps + st.activeLen + (st'.rule3Steps - st.rule3Steps) := by
  induction fuel generalizing st lastNew with
  | zero =>
    simp [ukkonenPhaseLoopAux]
  | succ f ih =>
    dsimp only [ukkonenPhaseLoopAux]
    by_cases hrem : 0 < st.remainder
    · simp only [hrem, ↓reduceIte]
      have hcan := canonize_invariants w i st
      have hrem1 : 0 < (canonize w i st).remainder := by omega
      have hstep := ukkonenExtendStep_step_bounds w i c lastNew (canonize w i st) hrem1
      cases hres : ukkonenExtendStep w i c lastNew (canonize w i st) with
      | done st' =>
        rw [hres] at hstep
        dsimp only at hstep hcan ⊢
        omega
      | cont nextLast stNext =>
        rw [hres] at hstep
        have hrec := ih nextLast stNext
        dsimp only at hstep hcan hrec ⊢
        omega
    · simp [hrem]

/-- Inductive linear operation-count invariant after `k` phases of Ukkonen's algorithm. -/
theorem ukkonenBuildAux_step_bounds (w : Array β) (k : ℕ) :
    let st := ukkonenBuildAux w k
    st.rule2Steps + st.remainder ≤ k ∧
      st.rule3Steps ≤ k ∧
      st.canonSteps + st.activeLen ≤ st.rule3Steps := by
  induction k with
  | zero =>
    simp [ukkonenBuildAux, UkkonenState.init]
  | succ k' ih =>
    dsimp only [ukkonenBuildAux]
    cases hw : w[k']? with
    | none =>
      dsimp only
      exact ⟨by omega, by omega, ih.2.2⟩
    | some c =>
      dsimp only [ukkonenPhase, ukkonenPhaseLoop]
      have hloop := ukkonenPhaseLoopAux_step_bounds w k' c ((ukkonenBuildAux w k').remainder + 1)
        none { ukkonenBuildAux w k' with remainder := (ukkonenBuildAux w k').remainder + 1 }
      dsimp only at hloop ih ⊢
      exact ⟨by omega, by omega, by omega⟩

/-- Exact `O(|w|)` linear time complexity theorem for Ukkonen's online Suffix Tree construction
(§I L31, §II [14], §V): across all `w.size` phases, the total number of primitive tree operations
(skip-count canonicalizations + Rule 2 extensions + Rule 3 show-stoppers) is at most `3 * w.size`.
-/
theorem ukkonenBuildState_steps_le (w : Array β) :
    let st := ukkonenBuildState w
    st.canonSteps + st.rule2Steps + st.rule3Steps ≤ 3 * w.size := by
  have h := ukkonenBuildAux_step_bounds w w.size
  dsimp only [ukkonenBuildState] at h ⊢
  omega

/-- Linear time bound specialized to sentinel-terminated texts `terminated t`: total tree
operations in Ukkonen's construction are at most `3 * (t.length + 1)`. -/
theorem ukkonenBuild_steps_le {α : Type*} [DecidableEq α] (t : List α) :
    let st := ukkonenBuildState (terminated t).toArray
    st.canonSteps + st.rule2Steps + st.rule3Steps ≤ 3 * (t.length + 1) := by
  have h := ukkonenBuildState_steps_le (terminated t).toArray
  have hsz : (terminated t).toArray.size = t.length + 1 := by simp
  dsimp only at h ⊢
  omega

end LinearTimeAnalysis

section ConcreteNodeCounts

/-- Exact verification of Section IV.B.2 (L167) of `arXiv:2512.16927`: Ukkonen's Suffix Tree for
`"Mississippi$"` generates exactly `19` nodes (compared to `66` nodes for the Suffix Trie). -/
theorem mississippi_suffixTree_nodeCount :
    (ukkonenBuild "Mississippi".toList).nodes.size = 19 := by
  have hw : (terminated "Mississippi".toList).toArray =
      #[some 'M', some 'i', some 's', some 's', some 'i', some 's', some 's',
        some 'i', some 'p', some 'p', some 'i', none] := by decide
  unfold ukkonenBuild
  rw [hw]
  decide

end ConcreteNodeCounts

end Papers.arxiv_2512_16927

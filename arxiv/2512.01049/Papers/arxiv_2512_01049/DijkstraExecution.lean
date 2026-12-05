module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heman Shakeri, Torben Amtoft, Behnaz
   Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini, "A Fast Algorithm for Finding Minimum
   Weight Cycles in Mining Cyclic Graph Topologies", arXiv:2512.01049 (v1),
   https://arxiv.org/abs/2512.01049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01049.OuterLoopAndCorrectness

/-!
# General Cut-Edge, Potential, and Computable Dijkstra Execution Helpers

This module provides reusable graph-theoretic lower bounds (cut-edge parity, bridge exclusion from
simple cycles, walk-weight lower bounds, and potential-function lower bounds on `weightedDist`)
together with a computable natural-number representation (`NatState`) of Algorithm 1's modified
Dijkstra inner loop and soundness lemmas translating `decide`-verified executions into exact
`Algo1InnerReachable`, `InnerLoopReachable`, and `IsInnerTerminated` proofs under standard Lean
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

/-! ### Cut-Edge Parity, Walk-Weight, and Potential Lower Bounds -/

/-- Number of edges along a walk `p` that cross the Boolean vertex cut `S : V → Bool`. -/
def walkCrossCount {V : Type*} {G : SimpleGraph V} (S : V → Bool) :
    ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := v') _ q => (if S u ≠ S v' then 1 else 0) + walkCrossCount S q

/-- The cut-crossing count of a walk is even if and only if its endpoints lie on the same side of
the cut `S`. -/
lemma even_walkCrossCount_iff {V : Type*} {G : SimpleGraph V} (S : V → Bool)
    {u v : V} (p : G.Walk u v) : Even (walkCrossCount S p) ↔ S u = S v := by
  induction p with
  | nil => simp [walkCrossCount]
  | @cons u u' v _ q ih =>
    simp only [walkCrossCount]
    cases hu : S u <;> cases hu' : S u' <;> cases hv : S v <;> simp_all

/-- If `s(a, b)` is the unique edge of `G` crossing the cut `S`, then `walkCrossCount S p` equals
the multiplicity of `s(a, b)` in `p.edges`. -/
lemma walkCrossCount_eq_count {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : V → Bool) {a b : V}
    (huniq : ∀ u v, G.Adj u v → (S u ≠ S v ↔ s(u, v) = s(a, b)))
    {u v : V} (p : G.Walk u v) :
    walkCrossCount S p = p.edges.count s(a, b) := by
  induction p with
  | nil => simp [walkCrossCount]
  | @cons u u' v hadj q ih =>
    rw [walkCrossCount, ih, Walk.edges_cons, List.count_cons, add_comm]
    congr 1
    by_cases h : S u ≠ S u'
    · simp [h, (huniq u u' hadj).mp h]
    · have hne : s(u, u') ≠ s(a, b) := fun heq ↦ h ((huniq u u' hadj).mpr heq)
      simp [h, hne]

/-- A bridge edge (the unique edge crossing a Boolean cut `S`) cannot belong to any simple cycle. -/
lemma bridge_not_mem_cycle_edges {V : Type*} {G : SimpleGraph V}
    (S : V → Bool) {a b : V}
    (huniq : ∀ u v, G.Adj u v → (S u ≠ S v ↔ s(u, v) = s(a, b)))
    (C : SimpleCycle G) : s(a, b) ∉ C.edges := by
  classical
  obtain ⟨u, w, hw, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
  have heven : Even (w.edges.count s(a, b)) := by
    rw [← walkCrossCount_eq_count S huniq w]
    exact (even_walkCrossCount_iff S w).mpr rfl
  have hle : w.edges.count s(a, b) ≤ 1 :=
    List.nodup_iff_count_le_one.mp hw.isTrail.edges_nodup s(a, b)
  rcases heven with ⟨k, hk⟩
  exact List.count_eq_zero.mp (by omega)

/-- If every edge of a walk `p` crosses the cut `S`, then `walkCrossCount S p = p.length`. -/
lemma walkCrossCount_eq_length {V : Type*} {G : SimpleGraph V} (S : V → Bool)
    {u v : V} (p : G.Walk u v) (hall : ∀ a b, s(a, b) ∈ p.edges → S a ≠ S b) :
    walkCrossCount S p = p.length := by
  induction p with
  | nil => simp [walkCrossCount]
  | @cons u u' v _ q ih =>
    have h1 : S u ≠ S u' := hall u u' (by simp)
    have h2 := ih fun a b hab ↦ hall a b (by simp [hab])
    simp [walkCrossCount, h1, h2, add_comm]

/-- If every edge of a walk `p` has weight at least `c`, then `p.length * c ≤ p.weight w`. -/
lemma walk_length_mul_le_weight {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    {c : ℝ} {u v : V} (p : G.Walk u v)
    (h : ∀ a b, s(a, b) ∈ p.edges → c ≤ w a b) :
    (p.length : ℝ) * c ≤ p.weight w := by
  induction p with
  | nil => simp
  | @cons u u' v _ q ih =>
    have h1 : c ≤ w u u' := h u u' (by simp)
    have h2 := ih fun a b hab ↦ h a b (by simp [hab])
    rw [Walk.length_cons, Walk.weight_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- If every edge of a walk `p` has weight at least `c` and `p` traverses an edge `s(a₀, b₀)`,
then `p.weight w ≥ p.length * c + (w a₀ b₀ - c)`. -/
lemma walk_weight_ge_with_heavy_edge {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ a b, w a b = w b a) {c : ℝ} {a₀ b₀ : V} {u v : V} (p : G.Walk u v)
    (he : s(a₀, b₀) ∈ p.edges)
    (h : ∀ a b, s(a, b) ∈ p.edges → c ≤ w a b) :
    (p.length : ℝ) * c + (w a₀ b₀ - c) ≤ p.weight w := by
  induction p with
  | nil => simp at he
  | @cons u u' v _ q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rw [Walk.length_cons, Walk.weight_cons, Nat.cast_add, Nat.cast_one]
    rcases he with hhead | htail
    · have h2 := walk_length_mul_le_weight q fun a b hab ↦ h a b (by simp [hab])
      rw [Sym2.eq_iff] at hhead
      rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith
      · rw [hw_symm]; linarith
    · have h1 : c ≤ w u u' := h u u' (by simp)
      have h2 := ih htail fun a b hab ↦ h a b (by simp [hab])
      linarith

/-- Any 1-Lipschitz potential `f : V → ℝ` vanishing at `x` lower-bounds `G.weightedDist w x`. -/
lemma weightedDist_ge_of_potential {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (f : V → ℝ) (x : V) (hfx : f x = 0)
    (hlip : ∀ u v, G.Adj u v → f v ≤ f u + w u v) (v : V) :
    f v ≤ G.weightedDist w x v := by
  have hwalk : ∀ {a b : V} (p : G.Walk a b), f b - f a ≤ p.weight w := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj _ ih => rw [Walk.weight_cons]; linarith [hlip _ _ hadj]
  rw [SimpleGraph.weightedDist_def]
  obtain ⟨p₀⟩ := hG x v
  refine le_csInf ⟨p₀.weight w, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  linarith [hwalk p]

/-! ### Computable `Option ℕ` Distance Arithmetic -/

/-- Addition of a finite natural offset to an `Option ℕ` distance (`none` represents `⊤`). -/
def optAdd (a : Option ℕ) (k : ℕ) : Option ℕ := a.map (· + k)

/-- Minimum of two `Option ℕ` distances (`none` represents `⊤`). -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some m, some n => some (min m n)

/-- Computable `≤` test on `Option ℕ` distances (`none` represents `⊤`). -/
def optLe : Option ℕ → Option ℕ → Bool
  | _, none => true
  | none, some _ => false
  | some m, some n => decide (m ≤ n)

/-- Computable `<` test on `Option ℕ` distances (`none` represents `⊤`). -/
def optLt : Option ℕ → Option ℕ → Bool
  | none, _ => false
  | some _, none => true
  | some m, some n => decide (m < n)

/-- Embedding of `Option ℕ` distances into `WithTop ℝ` (`none ↦ ⊤`, `some n ↦ ↑(n : ℝ)`). -/
def toWithTopReal : Option ℕ → WithTop ℝ
  | none => ⊤
  | some n => ↑(n : ℝ)

/-- `toWithTopReal none = ⊤`. -/
@[simp]
lemma toWithTopReal_none : toWithTopReal none = ⊤ := rfl

/-- `toWithTopReal (some n) = ↑(n : ℝ)`. -/
@[simp]
lemma toWithTopReal_some (n : ℕ) : toWithTopReal (some n) = ↑(n : ℝ) := rfl

/-- `optMin none b = b`. -/
@[simp]
lemma optMin_none_left (b : Option ℕ) : optMin none b = b := rfl

/-- `optMin a none = a`. -/
@[simp]
lemma optMin_none_right (a : Option ℕ) : optMin a none = a := by
  cases a <;> rfl

/-- `optMin (some m) (some n) = some (min m n)`. -/
@[simp]
lemma optMin_some_some (m n : ℕ) : optMin (some m) (some n) = some (min m n) := rfl

/-- `toWithTopReal` preserves `optAdd`. -/
lemma toWithTopReal_optAdd (a : Option ℕ) (k : ℕ) :
    toWithTopReal (optAdd a k) = toWithTopReal a + ↑(k : ℝ) := by
  cases a with
  | none => simp [optAdd]
  | some n => simp [optAdd, Nat.cast_add, WithTop.coe_add]

/-- `toWithTopReal` preserves `optMin`. -/
lemma toWithTopReal_optMin (a b : Option ℕ) :
    toWithTopReal (optMin a b) = min (toWithTopReal a) (toWithTopReal b) := by
  cases a with
  | none => simp [optMin, toWithTopReal]
  | some m =>
    cases b with
    | none => simp [optMin, toWithTopReal]
    | some n =>
      simp only [optMin, toWithTopReal, min_def, WithTop.coe_le_coe]
      split_ifs with h1 h2 h2 <;> try rfl
      · exact (h2 (Nat.cast_le.mpr h1)).elim
      · exact (h1 (Nat.cast_le.mp h2)).elim

/-- `optLe a b = true` holds if and only if `toWithTopReal a ≤ toWithTopReal b`. -/
lemma optLe_iff (a b : Option ℕ) :
    optLe a b = true ↔ toWithTopReal a ≤ toWithTopReal b := by
  cases a <;> cases b <;> simp [optLe, toWithTopReal]

/-- `optLt a b = true` holds if and only if `toWithTopReal a < toWithTopReal b`. -/
lemma optLt_iff (a b : Option ℕ) :
    optLt a b = true ↔ toWithTopReal a < toWithTopReal b := by
  cases a <;> cases b <;> simp [optLt, toWithTopReal]

/-! ### Computable `NatState` Representation of Algorithm 1's Inner Loop -/

/-- Computable natural-number representation of the Dijkstra state `(Q, δ, pred)`. -/
structure NatState (V : Type*) where
  /-- List of finalized vertices `Q`. -/
  Q : List V
  /-- Current upper bound `δ(v) ∈ ℕ ∪ {∞}` represented as `Option ℕ`. -/
  δ : V → Option ℕ
  /-- Current shortest-path tree predecessor map. -/
  pred : V → V

/-- Initial computable Dijkstra state rooted at `x`. -/
def NatState.init {V : Type*} [DecidableEq V] (x : V) : NatState V :=
  { Q := [], δ := fun v ↦ if v = x then some 0 else none, pred := fun _ ↦ x }

/-- Lift a `NatState` with no detected cycles to an `InnerState G`. -/
def NatState.toInnerState {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : InnerState G :=
  { Q := {v | v ∈ st.Q}, δ := fun v ↦ toWithTopReal (st.δ v), pred := st.pred,
    γ := toWithTopReal γOpt, detectedCycles := ∅, dPlusMin := ⊤, dToCycle := ⊤, lBest := ⊤ }

/-- `Q` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_Q {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : (st.toInnerState G γOpt).Q = {v | v ∈ st.Q} := rfl

/-- `δ` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_δ {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) (v : V) : (st.toInnerState G γOpt).δ v = toWithTopReal (st.δ v) := rfl

/-- `pred` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_pred {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : (st.toInnerState G γOpt).pred = st.pred := rfl

/-- `γ` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_γ {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : (st.toInnerState G γOpt).γ = toWithTopReal γOpt := rfl

/-- `detectedCycles` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_detectedCycles {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : (st.toInnerState G γOpt).detectedCycles = ∅ := rfl

/-- `dPlusMin` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_dPlusMin {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : (st.toInnerState G γOpt).dPlusMin = ⊤ := rfl

/-- `dToCycle` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_dToCycle {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : (st.toInnerState G γOpt).dToCycle = ⊤ := rfl

/-- `lBest` projection of `NatState.toInnerState`. -/
@[simp]
lemma NatState.toInnerState_lBest {V : Type*} (G : SimpleGraph V) (st : NatState V)
    (γOpt : Option ℕ) : (st.toInnerState G γOpt).lBest = ⊤ := rfl

/-- Lifting `NatState.init x` yields `InnerState.init G x (toWithTopReal γOpt)`. -/
lemma natState_init_toInnerState {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (x : V) (γOpt : Option ℕ) :
    (NatState.init x).toInnerState G γOpt = InnerState.init G x (toWithTopReal γOpt) := by
  classical
  cases h : InnerState.init G x (toWithTopReal γOpt) with
  | mk Q δ pred γ det dpm dtc lb =>
    have hQ : Q = ∅ := by simpa [h] using InnerState.init_Q G x (toWithTopReal γOpt)
    have hδ : ∀ v, δ v = @ite (WithTop ℝ) (v = x) (Classical.propDecidable _) (↑(0 : ℝ)) ⊤ :=
      fun v ↦ by simpa [h] using InnerState.init_δ G x (toWithTopReal γOpt) v
    have hpred : pred = fun _ ↦ x := funext fun v ↦ by
      simpa [h] using InnerState.init_pred G x (toWithTopReal γOpt) v
    have hγ : γ = toWithTopReal γOpt := by
      simpa [h] using InnerState.init_γ G x (toWithTopReal γOpt)
    have hdet : det = ∅ := by
      simpa [h] using InnerState.init_detectedCycles G x (toWithTopReal γOpt)
    have hdpm : dpm = ⊤ := by
      simpa [h] using InnerState.init_dPlusMin G x (toWithTopReal γOpt)
    have hdtc : dtc = ⊤ := by
      simpa [h] using InnerState.init_dToCycle G x (toWithTopReal γOpt)
    have hlb : lb = ⊤ := by
      simpa [h] using InnerState.init_lBest G x (toWithTopReal γOpt)
    subst hQ hpred hγ hdet hdpm hdtc hlb
    simp only [NatState.toInnerState, NatState.init, InnerState.mk.injEq, and_true]
    refine ⟨by ext v; simp, funext fun v ↦ ?_⟩
    rw [hδ v]
    split_ifs <;> simp [toWithTopReal]

/-- Single computable Dijkstra relaxation step popping `y` and relaxing its unfinalized
neighbors. -/
def natStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wNat : V → V → ℕ) (st : NatState V) (y : V) : NatState V where
  Q := y :: st.Q
  δ z := if z ∈ y :: st.Q then st.δ z
    else if G.Adj y z then optMin (st.δ z) (optAdd (st.δ y) (wNat y z)) else st.δ z
  pred z := if z ∉ y :: st.Q ∧ G.Adj y z ∧ optLt (optAdd (st.δ y) (wNat y z)) (st.δ z)
    then y else st.pred z

/-- `Q` projection of `natStep`. -/
@[simp]
lemma natStep_Q {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wNat : V → V → ℕ) (st : NatState V) (y : V) :
    (natStep G wNat st y).Q = y :: st.Q := rfl

/-- Boolean check that popping `y` from `st` satisfies `y ∉ Q`, finiteness of `δ y`, the
`2 * δ y < γ` while-loop guard, and `y = argmin_{v ∉ Q} δ v` over `allV`. -/
def natStepBaseOk {V : Type*} [DecidableEq V] (allV : List V)
    (st : NatState V) (y : V) (γOpt : Option ℕ) : Bool :=
  !(y ∈ st.Q) &&
  match st.δ y with
  | none => false
  | some dy =>
    (match γOpt with | none => true | some g => decide (2 * dy < g)) &&
    allV.all fun v ↦ (v ∈ st.Q) || optLe (st.δ y) (st.δ v)

/-- Boolean check for a Dijkstra step popping `y` with no non-tree back-edges to `st.Q`. -/
def natStepNoCycleOk {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (allV : List V) (st : NatState V) (y : V) (γOpt : Option ℕ) : Bool :=
  natStepBaseOk allV st y γOpt &&
  st.Q.all fun z ↦ (z == st.pred y) || !decide (G.Adj y z)

/-- Execute a list of computable Dijkstra steps sequentially. -/
def runNoCycleSteps {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wNat : V → V → ℕ) : NatState V → List V → NatState V
  | st, [] => st
  | st, y :: ys => runNoCycleSteps G wNat (natStep G wNat st y) ys

/-- Boolean check that every step in `ys` is a valid no-cycle Dijkstra step under `γOpt`. -/
def runNoCycleStepsOk {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wNat : V → V → ℕ) (allV : List V) (γOpt : Option ℕ) : NatState V → List V → Bool
  | _, [] => true
  | st, y :: ys =>
    natStepNoCycleOk G allV st y γOpt &&
      runNoCycleStepsOk G wNat allV γOpt (natStep G wNat st y) ys

/-- Exact `δ` and `pred` transition equations for `natStep`. -/
lemma natStep_delta_pred_ok {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wNat : V → V → ℕ) (st : NatState V) (y z : V) :
    let w : V → V → ℝ := fun u v ↦ (wNat u v : ℝ)
    let st' := natStep G wNat st y
    (z ∈ insert y {v | v ∈ st.Q} → toWithTopReal (st'.δ z) = toWithTopReal (st.δ z)) ∧
    (z ∉ insert y {v | v ∈ st.Q} → G.Adj y z →
      toWithTopReal (st'.δ z) =
        min (toWithTopReal (st.δ z)) (toWithTopReal (st.δ y) + ↑(w y z))) ∧
    (z ∉ insert y {v | v ∈ st.Q} → ¬ G.Adj y z →
      toWithTopReal (st'.δ z) = toWithTopReal (st.δ z)) ∧
    ((z ∉ insert y {v | v ∈ st.Q} ∧ G.Adj y z ∧
        toWithTopReal (st.δ y) + ↑(w y z) < toWithTopReal (st.δ z)) → st'.pred z = y) ∧
    (¬ (z ∉ insert y {v | v ∈ st.Q} ∧ G.Adj y z ∧
        toWithTopReal (st.δ y) + ↑(w y z) < toWithTopReal (st.δ z)) → st'.pred z = st.pred z) := by
  have hlt : optLt (optAdd (st.δ y) (wNat y z)) (st.δ z) = true ↔
      toWithTopReal (st.δ y) + ↑(wNat y z : ℝ) < toWithTopReal (st.δ z) := by
    rw [optLt_iff, toWithTopReal_optAdd]
  have hmem_iff : z ∈ y :: st.Q ↔ z ∈ insert y {v | v ∈ st.Q} := by simp
  refine ⟨fun h ↦ by
      simp only [natStep]
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hmem_iff.mpr h) h'],
    fun h1 h2 ↦ by
      simp only [natStep]
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd (hmem_iff.mp hm) h1,
        ite_eq_left_iff.mpr fun hna ↦ absurd h2 hna,
        toWithTopReal_optMin, toWithTopReal_optAdd],
    fun h1 h2 ↦ by
      simp only [natStep]
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd (hmem_iff.mp hm) h1,
        ite_eq_right_iff.mpr fun ha ↦ absurd ha h2],
    fun ⟨h1, h2, h3⟩ ↦ by
      simp only [natStep]
      exact ite_eq_left_iff.mpr fun h' ↦
        absurd ⟨fun hm ↦ h1 (hmem_iff.mp hm), h2, hlt.mpr h3⟩ h',
    fun h ↦ by
      simp only [natStep]
      exact ite_eq_right_iff.mpr fun h' ↦
        absurd ⟨fun hm ↦ h'.1 (hmem_iff.mpr hm), h'.2.1, hlt.mp h'.2.2⟩ h⟩

/-- Soundness of `natStepBaseOk`: extracts `y ∉ st.Q`, `δ y ≠ ⊤`, `argmin`, and the `γ / 2`
while-loop guard. -/
lemma natStepBaseOk_props {V : Type*} [DecidableEq V] {allV : List V}
    (hall : ∀ v, v ∈ allV) {st : NatState V} {y : V} {γOpt : Option ℕ}
    (hok : natStepBaseOk allV st y γOpt = true) :
    y ∉ st.Q ∧ toWithTopReal (st.δ y) ≠ ⊤ ∧
    (∀ v ∉ st.Q, toWithTopReal (st.δ y) ≤ toWithTopReal (st.δ v)) ∧
    (∀ γ₀ : ℝ, toWithTopReal γOpt = ↑γ₀ → toWithTopReal (st.δ y) < ↑(γ₀ / 2)) := by
  simp only [natStepBaseOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hok
  rcases hok with ⟨hy, hrest⟩
  cases hδy : st.δ y with
  | none => simp [hδy] at hrest
  | some dy =>
    simp only [hδy, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrest
    rcases hrest with ⟨hgd, hmin⟩
    refine ⟨hy, by simp [toWithTopReal], fun v hv ↦ ?_, fun γ₀ hγ₀ ↦ ?_⟩
    · rcases hmin v (hall v) with hmem | hle
      · exact (hv hmem).elim
      · exact (optLe_iff _ _).mp (by simpa [hδy] using hle)
    · cases γOpt with
      | none => simp [toWithTopReal] at hγ₀
      | some g =>
        simp only [toWithTopReal, WithTop.coe_eq_coe] at hγ₀
        simp only [decide_eq_true_eq] at hgd
        rw [← hγ₀, toWithTopReal, WithTop.coe_lt_coe]
        have : (2 * dy : ℝ) < (g : ℝ) := by exact_mod_cast hgd
        linarith

/-- Soundness of `natStepNoCycleOk`: yields an exact `IsAlgo1InnerStep` with no detected cycles. -/
lemma isAlgo1InnerStep_natNoCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wNat : V → V → ℕ) {allV : List V} (hall : ∀ v, v ∈ allV)
    (x : V) (γOpt : Option ℕ) (st : NatState V) (y : V)
    (hok : natStepNoCycleOk G allV st y γOpt = true) :
    IsAlgo1InnerStep G (fun u v ↦ (wNat u v : ℝ)) x
      (st.toInnerState G γOpt) ((natStep G wNat st y).toInnerState G γOpt) y := by
  simp only [natStepNoCycleOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hok
  obtain ⟨hy, hfin, hmin, hgd⟩ := natStepBaseOk_props hall hok.1
  have hdp := natStep_delta_pred_ok G wNat st y
  exact {
    y_not_mem := hy
    delta_y_ne_top := hfin
    y_argmin := hmin
    Q_eq := by ext v; simp [NatState.toInnerState, natStep]
    delta_step := fun z ↦ ⟨(hdp z).1, (hdp z).2.1, (hdp z).2.2.1⟩
    pred_step := fun z ↦ ⟨(hdp z).2.2.2.1, (hdp z).2.2.2.2⟩
    detected_step := ⟨∅, by simp [NatState.toInnerState], fun z hz hne hadj ↦ by
      rcases hok.2 z hz with rfl | hna
      · exact (hne rfl).elim
      · exact (hna hadj).elim,
      le_rfl, by simp, Or.inl rfl, Or.inl ⟨by simp, rfl, rfl, rfl⟩⟩
    while_guard := hgd
    detected_only_lca := fun _ hc hnot ↦ (hnot hc).elim }

private lemma algo1InnerReachable_trans {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    {x : V} {S₁ S₂ S₃ : InnerState G}
    (h1 : Algo1InnerReachable G w x S₁ S₂) (h2 : Algo1InnerReachable G w x S₂ S₃) :
    Algo1InnerReachable G w x S₁ S₃ := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact Algo1InnerReachable.step ih hs

private lemma innerLoopReachable_trans {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    {x : V} {S₁ S₂ S₃ : InnerState G}
    (h1 : InnerLoopReachable G w x S₁ S₂) (h2 : InnerLoopReachable G w x S₂ S₃) :
    InnerLoopReachable G w x S₁ S₃ := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact InnerLoopReachable.step ih hs

/-- Soundness of `runNoCycleStepsOk`: lifts a multi-step no-cycle run to `Algo1InnerReachable`. -/
lemma algo1Reach_of_runNoCycleStepsOk {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wNat : V → V → ℕ) {allV : List V} (hall : ∀ v, v ∈ allV)
    (x : V) (γOpt : Option ℕ) (st : NatState V) (ys : List V)
    (hok : runNoCycleStepsOk G wNat allV γOpt st ys = true) :
    Algo1InnerReachable G (fun u v ↦ (wNat u v : ℝ)) x
      (st.toInnerState G γOpt) ((runNoCycleSteps G wNat st ys).toInnerState G γOpt) := by
  induction ys generalizing st with
  | nil => exact Algo1InnerReachable.refl _
  | cons y ys ih =>
    simp only [runNoCycleStepsOk, Bool.and_eq_true] at hok
    have h1 := isAlgo1InnerStep_natNoCycle G wNat hall x γOpt st y hok.1
    exact algo1InnerReachable_trans
      (Algo1InnerReachable.step (Algo1InnerReachable.refl _) h1)
      (ih (natStep G wNat st y) hok.2)

/-- Soundness of `runNoCycleStepsOk` (without `γ / 2` cutoff): lifts a multi-step no-cycle run to
`InnerLoopReachable` for any incoming `γOpt`. -/
lemma innerReach_of_runNoCycleStepsOk {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wNat : V → V → ℕ) {allV : List V} (hall : ∀ v, v ∈ allV)
    (x : V) (γOpt : Option ℕ) (st : NatState V) (ys : List V)
    (hok : runNoCycleStepsOk G wNat allV none st ys = true) :
    InnerLoopReachable G (fun u v ↦ (wNat u v : ℝ)) x
      (st.toInnerState G γOpt) ((runNoCycleSteps G wNat st ys).toInnerState G γOpt) := by
  induction ys generalizing st with
  | nil => exact InnerLoopReachable.refl _
  | cons y ys ih =>
    simp only [runNoCycleStepsOk, Bool.and_eq_true] at hok
    have hok1 := hok.1
    simp only [natStepNoCycleOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hok1
    obtain ⟨hy, hfin, hmin, _⟩ := natStepBaseOk_props hall hok1.1
    have hdp := natStep_delta_pred_ok G wNat st y
    have h1' : IsInnerLoopStep G (fun u v ↦ (wNat u v : ℝ)) x
        (st.toInnerState G γOpt) ((natStep G wNat st y).toInnerState G γOpt) y :=
      { y_not_mem := hy, delta_y_ne_top := hfin, y_argmin := hmin,
        Q_eq := by ext v; simp [NatState.toInnerState, natStep],
        delta_step := fun z ↦ ⟨(hdp z).1, (hdp z).2.1, (hdp z).2.2.1⟩,
        pred_step := fun z ↦ ⟨(hdp z).2.2.2.1, (hdp z).2.2.2.2⟩,
        detected_step := ⟨∅, by simp [NatState.toInnerState], fun z hz hne ha ↦ by
          rcases hok1.2 z hz with rfl | hna
          · exact (hne rfl).elim
          · exact (hna ha).elim,
          le_rfl, by simp, Or.inl rfl, Or.inl ⟨by simp, rfl, rfl, rfl⟩⟩ }
    exact innerLoopReachable_trans
      (InnerLoopReachable.step (InnerLoopReachable.refl _) h1')
      (ih (natStep G wNat st y) hok.2)

/-- Lift a `NatState` with a single detected cycle `c` to an `InnerState G`. -/
noncomputable def NatState.toInnerStateCycle {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) : InnerState G :=
  { Q := {v | v ∈ st.Q}, δ := fun v ↦ toWithTopReal (st.δ v), pred := st.pred,
    γ := toWithTopReal γOpt, detectedCycles := {c},
    dPlusMin := ↑(compositeDistToCycle G w x c),
    dToCycle := ↑(distToCycle G w x c), lBest := ↑(cycleLength w c) }

/-- `Q` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_Q {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) :
    (st.toInnerStateCycle G w x γOpt c).Q = {v | v ∈ st.Q} := rfl

/-- `δ` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_δ {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) (v : V) :
    (st.toInnerStateCycle G w x γOpt c).δ v = toWithTopReal (st.δ v) := rfl

/-- `pred` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_pred {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) :
    (st.toInnerStateCycle G w x γOpt c).pred = st.pred := rfl

/-- `γ` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_γ {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) :
    (st.toInnerStateCycle G w x γOpt c).γ = toWithTopReal γOpt := rfl

/-- `detectedCycles` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_detectedCycles {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) :
    (st.toInnerStateCycle G w x γOpt c).detectedCycles = {c} := rfl

/-- `dPlusMin` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_dPlusMin {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) :
    (st.toInnerStateCycle G w x γOpt c).dPlusMin = ↑(compositeDistToCycle G w x c) := rfl

/-- `dToCycle` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_dToCycle {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) :
    (st.toInnerStateCycle G w x γOpt c).dToCycle = ↑(distToCycle G w x c) := rfl

/-- `lBest` projection of `NatState.toInnerStateCycle`. -/
@[simp]
lemma NatState.toInnerStateCycle_lBest {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (x : V) (st : NatState V) (γOpt : Option ℕ) (c : SimpleCycle G) :
    (st.toInnerStateCycle G w x γOpt c).lBest = ↑(cycleLength w c) := rfl

/-- Boolean check for a Dijkstra step popping `y` whose unique non-tree back-edge into `st.Q` is
`(y, z₀)`. -/
def natStepFirstCycleOk {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (allV : List V) (st : NatState V) (y z₀ : V) (γOpt : Option ℕ) : Bool :=
  natStepBaseOk allV st y γOpt &&
  (z₀ ∈ st.Q) && (z₀ != st.pred y) && decide (G.Adj y z₀) &&
  st.Q.all fun z ↦ (z == st.pred y) || !decide (G.Adj y z) || (z == z₀)

/-- Soundness of `natStepFirstCycleOk`: yields an exact `IsAlgo1InnerStep` detecting the single
`pred`-tree LCA cycle `c` along `(y, z₀)`. -/
lemma isAlgo1InnerStep_natFirstCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wNat : V → V → ℕ) {allV : List V} (hall : ∀ v, v ∈ allV)
    (x : V) (γOpt : Option ℕ) (st : NatState V) (y z₀ : V)
    (c : SimpleCycle G) (lenC : ℕ) (hlen : cycleLength (fun u v ↦ (wNat u v : ℝ)) c = (lenC : ℝ))
    (hlca : IsPredLcaDetectedCycle G (fun u v ↦ (wNat u v : ℝ)) st.pred x y z₀ c)
    (hok : natStepFirstCycleOk G allV st y z₀ γOpt = true) :
    IsAlgo1InnerStep G (fun u v ↦ (wNat u v : ℝ)) x
      (st.toInnerState G γOpt)
      ((natStep G wNat st y).toInnerStateCycle G (fun u v ↦ (wNat u v : ℝ)) x
        (optMin γOpt (some lenC)) c) y := by
  simp only [natStepFirstCycleOk, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hok
  rcases hok with ⟨⟨⟨⟨hbase, hz₀Q⟩, hz₀ne⟩, hadj⟩, huniq⟩
  obtain ⟨hy, hfin, hmin, hgd⟩ := natStepBaseOk_props hall hbase
  have hdp := natStep_delta_pred_ok G wNat st y
  have hγmin : toWithTopReal (optMin γOpt (some lenC)) =
      min (toWithTopReal γOpt) ↑(cycleLength (fun u v ↦ (wNat u v : ℝ)) c) := by
    rw [toWithTopReal_optMin, hlen]; rfl
  exact {
    y_not_mem := hy
    delta_y_ne_top := hfin
    y_argmin := hmin
    Q_eq := by ext v; simp [NatState.toInnerState, NatState.toInnerStateCycle, natStep]
    delta_step := fun z ↦ ⟨(hdp z).1, (hdp z).2.1, (hdp z).2.2.1⟩
    pred_step := fun z ↦ ⟨(hdp z).2.2.2.1, (hdp z).2.2.2.2⟩
    detected_step := ⟨{c}, by simp [NatState.toInnerState, NatState.toInnerStateCycle],
      fun z hz hne ha ↦ by
        rcases huniq z hz with (rfl | hna) | rfl
        · exact (hne rfl).elim
        · exact (hna ha).elim
        · exact ⟨c, rfl, hlca.toIsLcaDetectedCycle⟩,
      by rw [NatState.toInnerStateCycle_γ, NatState.toInnerState_γ, hγmin]; exact min_le_left _ _,
      fun c' hc' ↦ by
        subst hc'
        rw [NatState.toInnerStateCycle_γ, hγmin]
        exact min_le_right _ _,
      by
        rw [NatState.toInnerStateCycle_γ, NatState.toInnerState_γ, hγmin]
        exact (min_choice _ _).imp id (fun h ↦ ⟨c, rfl, h⟩),
      Or.inr ⟨c, rfl, WithTop.coe_lt_top _, fun _ hc' ↦ hc'.symm ▸ le_rfl, rfl, rfl, rfl⟩⟩
    while_guard := hgd
    detected_only_lca := fun c' hc' _ ↦ by
      rcases hc' with rfl; exact ⟨z₀, hz₀Q, hz₀ne, hadj, hlca⟩ }

/-- Boolean check that every vertex outside `st.Q` satisfies `γN ≤ 2 * δ v` (inner-loop
termination at `γ = γN`). -/
def natTerminatedOk {V : Type*} [DecidableEq V] (allV : List V)
    (st : NatState V) (γN : ℕ) : Bool :=
  allV.all fun v ↦ (v ∈ st.Q) || match st.δ v with | none => true | some d => decide (γN ≤ 2 * d)

/-- Soundness of `natTerminatedOk`: yields `IsInnerTerminated S`. -/
lemma isInnerTerminated_of_ok {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {allV : List V} (hall : ∀ v, v ∈ allV) {st : NatState V} {γN : ℕ} {S : InnerState G}
    (hQ : S.Q = {v | v ∈ st.Q}) (hδ : S.δ = fun v ↦ toWithTopReal (st.δ v))
    (hγ : S.γ = ↑(γN : ℝ)) (hok : natTerminatedOk allV st γN = true) :
    IsInnerTerminated S := by
  simp only [natTerminatedOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  refine ⟨fun h ↦ absurd (hγ.symm.trans h) WithTop.coe_ne_top, fun γ₀ hγ₀ v hv ↦ ?_⟩
  have heq : γ₀ = (γN : ℝ) := WithTop.coe_inj.mp (hγ₀.symm.trans hγ)
  subst heq; rw [hQ] at hv; rw [hδ]; dsimp only
  rcases hok v (hall v) with hmem | hge
  · exact (hv hmem).elim
  · cases hdv : st.δ v with
    | none => simp
    | some d =>
      simp only [hdv, decide_eq_true_eq] at hge
      rw [toWithTopReal_some, WithTop.coe_le_coe]
      have : (γN : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hge
      linarith

end Papers.arxiv_2512_01049

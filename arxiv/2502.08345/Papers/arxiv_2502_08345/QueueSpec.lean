module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jos C. M. Baeten, Bas Luttik, "The Queue
   Automaton Revisited", arXiv:2502.08345, https://arxiv.org/abs/2502.08345. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08345.BCP
public import Papers.arxiv_2502_08345.Examples

import Mathlib.Data.Fintype.Option

/-!
# Example 6: Finite `BCP_τ` Specification of the Queue `Q^{io}`

This module formalizes Example 6 (`main.tex:941-945`) from Section 5 of Baeten and Luttik,
*The Queue Automaton Revisited* (`arXiv:2502.08345`), together with a compiling counterexample
establishing that the literal `o!ε` summand in Example 6 causes `Q^{io}` to differ from both
Example 3 FIFO queue automata.

## Main definitions

- `QueuePort`, `QueueVar`: the three communication ports `i, o, ℓ` and six recursive variables
  `Q^{io}, Q^{iℓ}, Q^{ℓo}, Q^{oℓ}, Q^{ℓi}, Q^{oi}` of Example 6.
- `queueEqOf`, `queueBCPSpec`: the finite `BCP_τ` recursive specification of Example 6 over
  data alphabet `Option D` (`D ∪ {ε}`).
- `ioToBCPAct`: canonical embedding of `IOAction D` (`i?d`, `o!d`, `o!ε`) into `BCPAct`.

## Main results

- `example6_queueSpec_not_branchingBisim_example3`: for every finite non-empty data set `D`,
  the literal Example 6 specification accepts `[i?d₀, i?d₀, o!d₀, o!ε]`, which is rejected by
  both `fifoQueueAlwaysTerm D` and `fifoQueueEmptyTerm D`.
-/

public section

namespace Papers.arxiv_2502_08345

universe u

/-! ## Ports, variables, and recursive specification of Example 6 -/

/-- The three communication ports `i`, `o`, and `ℓ` of Example 6 and Theorem 5. -/
inductive QueuePort : Type u where
  /-- Input port `i`. -/
  | i : QueuePort
  /-- Output port `o`. -/
  | o : QueuePort
  /-- Auxiliary internal port `ℓ`. -/
  | l : QueuePort
  deriving DecidableEq

instance instFiniteQueuePort : Finite QueuePort.{u} := by
  let f : Fin 3 → QueuePort.{u} := fun
    | ⟨0, _⟩ => .i
    | ⟨1, _⟩ => .o
    | ⟨2, _⟩ => .l
  exact Finite.of_surjective f fun
    | .i => ⟨⟨0, by omega⟩, rfl⟩
    | .o => ⟨⟨1, by omega⟩, rfl⟩
    | .l => ⟨⟨2, by omega⟩, rfl⟩

/-- The third port distinct from `x` and `y` when `x ≠ y`. -/
@[expose]
def QueuePort.other : QueuePort.{u} → QueuePort.{u} → QueuePort.{u}
  | .i, .o => .l
  | .o, .i => .l
  | .i, .l => .o
  | .l, .i => .o
  | .l, .o => .i
  | .o, .l => .i
  | _, _ => .l

/-- `QueuePort.other x y` is distinct from `x` whenever `x ≠ y`. -/
theorem QueuePort.other_ne_left {x y : QueuePort.{u}} (h : x ≠ y) : QueuePort.other x y ≠ x := by
  cases x <;> cases y <;> first | exact absurd rfl h | decide

/-- `QueuePort.other x y` is distinct from `y` whenever `x ≠ y`. -/
theorem QueuePort.other_ne_right {x y : QueuePort.{u}} (h : x ≠ y) : QueuePort.other x y ≠ y := by
  cases x <;> cases y <;> first | exact absurd rfl h | decide

/-- The six recursive variables `Q^{io}, Q^{iℓ}, Q^{ℓo}, Q^{oℓ}, Q^{ℓi}, Q^{oi}` of Example 6. -/
inductive QueueVar : Type u where
  /-- Variable `Q^{io}`. -/
  | io : QueueVar
  /-- Variable `Q^{iℓ}`. -/
  | il : QueueVar
  /-- Variable `Q^{ℓo}`. -/
  | lo : QueueVar
  /-- Variable `Q^{oℓ}`. -/
  | ol : QueueVar
  /-- Variable `Q^{ℓi}`. -/
  | li : QueueVar
  /-- Variable `Q^{oi}`. -/
  | oi : QueueVar
  deriving DecidableEq

instance instFiniteQueueVar : Finite QueueVar.{u} := by
  let f : Fin 6 → QueueVar.{u} := fun
    | ⟨0, _⟩ => .io
    | ⟨1, _⟩ => .il
    | ⟨2, _⟩ => .lo
    | ⟨3, _⟩ => .ol
    | ⟨4, _⟩ => .li
    | ⟨5, _⟩ => .oi
  exact Finite.of_surjective f fun
    | .io => ⟨⟨0, by omega⟩, rfl⟩
    | .il => ⟨⟨1, by omega⟩, rfl⟩
    | .lo => ⟨⟨2, by omega⟩, rfl⟩
    | .ol => ⟨⟨3, by omega⟩, rfl⟩
    | .li => ⟨⟨4, by omega⟩, rfl⟩
    | .oi => ⟨⟨5, by omega⟩, rfl⟩

/-- Input port `x` of variable `Q^{xy}`. -/
@[expose]
def QueueVar.src : QueueVar.{u} → QueuePort.{u}
  | .io => .i
  | .il => .i
  | .lo => .l
  | .ol => .o
  | .li => .l
  | .oi => .o

/-- Output port `y` of variable `Q^{xy}`. -/
@[expose]
def QueueVar.dst : QueueVar.{u} → QueuePort.{u}
  | .io => .o
  | .il => .l
  | .lo => .o
  | .ol => .l
  | .li => .i
  | .oi => .i

/-- The input and output ports of every `QueueVar` are distinct. -/
theorem QueueVar.src_ne_dst (v : QueueVar.{u}) : v.src ≠ v.dst := by
  cases v <;> decide

/-- Construct the unique variable `Q^{xy}` from two distinct ports `x ≠ y`. -/
@[expose]
def QueueVar.ofPorts : (x y : QueuePort.{u}) → x ≠ y → QueueVar.{u}
  | .i, .o, _ => .io
  | .i, .l, _ => .il
  | .l, .o, _ => .lo
  | .o, .l, _ => .ol
  | .l, .i, _ => .li
  | .o, .i, _ => .oi
  | .i, .i, h => absurd rfl h
  | .o, .o, h => absurd rfl h
  | .l, .l, h => absurd rfl h

/-- Input port of `QueueVar.ofPorts x y h` is `x`. -/
theorem QueueVar.src_ofPorts {x y : QueuePort.{u}} (h : x ≠ y) :
    (QueueVar.ofPorts x y h).src = x := by
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

/-- Output port of `QueueVar.ofPorts x y h` is `y`. -/
theorem QueueVar.dst_ofPorts {x y : QueuePort.{u}} (h : x ≠ y) :
    (QueueVar.ofPorts x y h).dst = y := by
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

/-- List of all elements of a finite type (via `Classical.choice`). -/
@[expose]
noncomputable def finElems (α : Type u) [Finite α] : List α :=
  (Fintype.ofFinite α).elems.toList

/-- Every element of a finite type belongs to `finElems`. -/
theorem mem_finElems {α : Type u} [Finite α] (a : α) : a ∈ finElems α :=
  Finset.mem_toList.mpr ((Fintype.ofFinite α).complete a)

/-- Defining equation of Example 6 (`main.tex:943`) for variable `v = Q^{xy}`, embedded into a
`BCP_τ` specification with variable type `X` via `emb : QueueVar → X`:
`Q^{xy} ≝ 1 + y!ε.Q^{xy} + ∑_{d ∈ D} x?d.τ_𝒞(∂_z(Q^{xz} ∥ (1 + y!d.Q^{zy})))`. -/
@[expose]
noncomputable def queueEqOf {Ext D X : Type u} [Finite D] (emb : QueueVar.{u} → X)
    (v : QueueVar.{u}) : BCPExpr Ext QueuePort.{u} (Option D) X :=
  let x := v.src
  let y := v.dst
  let z := QueuePort.other x y
  let hxz : x ≠ z := (QueuePort.other_ne_left v.src_ne_dst).symm
  let hzy : z ≠ y := QueuePort.other_ne_right v.src_ne_dst
  .choice .one
    (.choice (.pref (.act (.send y none)) (.var (emb v)))
      (BCPExpr.bigSum ((finElems D).map fun d ↦
        .pref (.act (.recv x (some d)))
          (.abstr (.encap z
            (.par (.var (emb (QueueVar.ofPorts x z hxz)))
              (.choice .one (.pref (.act (.send y (some d)))
                (.var (emb (QueueVar.ofPorts z y hzy)))))))))))

/-- Example 6 (`main.tex:941-945`): Standalone 6-variable `BCP_τ` recursive specification of the
queue over data alphabet `Option D` (`D ∪ {ε}`). -/
@[expose]
noncomputable def queueBCPSpec (Ext D : Type u) [Finite D] :
    BCPSpec Ext QueuePort.{u} (Option D) QueueVar.{u} :=
  queueEqOf id

/-- Canonical injective embedding of `IOAction D` (`i?d`, `o!d`, `o!ε`) into
`BCPAct Ext QueuePort (Option D)`. -/
@[expose]
def ioToBCPAct {Ext D : Type u} : IOAction D → BCPAct Ext QueuePort.{u} (Option D)
  | .inp d => .recv .i (some d)
  | .out d => .send .o (some d)
  | .outEmpty => .send .o none

/-! ## Example 6 discrepancy witness against Example 3 (`main.tex:941-945`) -/

/-- Counterexample for Example 6 (`main.tex:941-945`): for every finite non-empty data set `D`,
the literal `BCP_τ` specification `queueBCPSpec` accepts the trace `[i?d₀, i?d₀, o!d₀, o!ε]`
(the outer `Q^{ℓo}` fires `o!ε` while the inner `Q^{iℓ}` still holds `d₀`), whereas neither
Example 3 FIFO queue automaton accepts that trace. Consequently `Q^{io}` of Example 6 is not
branching bisimilar to either Example 3 automaton. -/
theorem example6_queueSpec_not_branchingBisim_example3 (Ext D : Type u)
    [Finite D] [Nonempty D] :
    ¬ ((queueBCPSpec Ext D).toProcessGraph (.var .io)).BranchingBisim
        ((fifoQueueAlwaysTerm D).toProcessGraph.mapAct ioToBCPAct) ∧
    ¬ ((queueBCPSpec Ext D).toProcessGraph (.var .io)).BranchingBisim
        ((fifoQueueEmptyTerm D).toProcessGraph.mapAct ioToBCPAct) := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  let Γ := queueBCPSpec Ext D
  let w : List (BCPAct Ext QueuePort.{u} (Option D)) :=
    [.recv .i (some d₀), .recv .i (some d₀), .send .o (some d₀), .send .o none]
  have hrecv : ∀ (v : QueueVar.{u}),
      let x := v.src; let y := v.dst; let z := QueuePort.other x y
      let hxz : x ≠ z := (QueuePort.other_ne_left v.src_ne_dst).symm
      let hzy : z ≠ y := QueuePort.other_ne_right v.src_ne_dst
      BCPStep Γ (.var v) (.act (.recv x (some d₀)))
        (.abstr (.encap z (.par (.var (QueueVar.ofPorts x z hxz))
          (.choice .one (.pref (.act (.send y (some d₀)))
            (.var (QueueVar.ofPorts z y hzy))))))) := by
    intro v
    refine .var (.choiceR (.choiceR (bcpStep_bigSum_iff.mpr ?_)))
    exact ⟨_, List.mem_map.mpr ⟨d₀, mem_finElems d₀, rfl⟩, .pref _ _⟩
  have htermVar : ∀ v : QueueVar.{u}, BCPTerm Γ (.var v) := fun v ↦
    .var (.choiceL .one)
  let e_il : BCPExpr Ext QueuePort.{u} (Option D) QueueVar.{u} :=
    .abstr (.encap .o (.par (.var .io) (.choice .one (.pref (.act (.send .l (some d₀)))
      (.var .ol)))))
  let e₁ : BCPExpr Ext QueuePort.{u} (Option D) QueueVar.{u} :=
    .abstr (.encap .l (.par (.var .il) (.choice .one (.pref (.act (.send .o (some d₀)))
      (.var .lo)))))
  let e₂ : BCPExpr Ext QueuePort.{u} (Option D) QueueVar.{u} :=
    .abstr (.encap .l (.par e_il (.choice .one (.pref (.act (.send .o (some d₀)))
      (.var .lo)))))
  let e₃ : BCPExpr Ext QueuePort.{u} (Option D) QueueVar.{u} :=
    .abstr (.encap .l (.par e_il (.var .lo)))
  have hs1 : BCPStep Γ (.var .io) (.act (.recv .i (some d₀))) e₁ := hrecv .io
  have hs_il : BCPStep Γ (.var .il) (.act (.recv .i (some d₀))) e_il := hrecv .il
  have hs2 : BCPStep Γ e₁ (.act (.recv .i (some d₀))) e₂ :=
    .abstrOther (.encap (.parL hs_il) fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
      (fun _ _ h ↦ by cases h)
  have hs3 : BCPStep Γ e₂ (.act (.send .o (some d₀))) e₃ :=
    .abstrOther (.encap (.parR (.choiceR (.pref _ _)))
      fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩) (fun _ _ h ↦ by cases h)
  have hs_lo : BCPStep Γ (.var .lo) (.act (.send .o none)) (.var .lo) :=
    .var (.choiceR (.choiceL (.pref _ _)))
  have hs4 : BCPStep Γ e₃ (.act (.send .o none)) e₃ :=
    .abstrOther (.encap (.parR hs_lo) fun _ ↦ ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩)
      (fun _ _ h ↦ by cases h)
  have hterm3 : BCPTerm Γ e₃ :=
    .abstr (.encap (.par (.abstr (.encap (.par (htermVar .io) (.choiceL .one)))) (htermVar .lo)))
  have hw_in : w ∈ (Γ.toProcessGraph (.var .io)).language :=
    ⟨e₃, .act hs1 (.act hs2 (.act hs3 (.act hs4 (.refl _)))), hterm3⟩
  let f : IOAction D → BCPAct Ext QueuePort.{u} (Option D) := ioToBCPAct
  have hnot_always :
      w ∉ ((fifoQueueAlwaysTerm D).toProcessGraph.mapAct f).language := by
    have htr_inv : ∀ (s t : ULift.{u, 0} Unit × List D)
        (a : ActTau (BCPAct Ext QueuePort (Option D))),
        ((fifoQueueAlwaysTerm D).toProcessGraph.mapAct f).lts.Tr s a t →
        (a ≠ .tau) ∧
        (a = .act (.recv .i (some d₀)) → t.2 = d₀ :: s.2) ∧
        (a = .act (.send .o (some d₀)) → s.2 = t.2 ++ [d₀]) ∧
        (a = .act (.send .o none) → s.2 = []) := by
      intro s t a htr
      cases a with
      | tau =>
        rcases htr with ⟨tr, hm, _, ha, _, _⟩
        rcases hm with (⟨d, _, rfl⟩ | ⟨d, _, rfl⟩) | rfl <;> cases ha
      | act b =>
        rcases htr with ⟨x, rfl, tr, hm, _, ha, _, hsq⟩
        refine ⟨(fun h ↦ by cases h), ?_, ?_, ?_⟩ <;> intro heq
        · rcases hm with (⟨d, _, rfl⟩ | ⟨d, _, rfl⟩) | rfl
          · cases ActTau.act.inj ha; cases heq; simpa using stepQueue_any_iff.mp hsq
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; cases heq
        · rcases hm with (⟨d, _, rfl⟩ | ⟨d, _, rfl⟩) | rfl
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; cases heq
            rcases hsq with ⟨ζ, hs2, rfl⟩; exact hs2
          · cases ActTau.act.inj ha; cases heq
        · rcases hm with (⟨d, _, rfl⟩ | ⟨d, _, rfl⟩) | rfl
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; exact hsq.1
    rintro ⟨sf, hm, _⟩
    have hms_inv : ∀ {s t a v},
        ((fifoQueueAlwaysTerm D).toProcessGraph.mapAct f).lts.MultiStep s (a :: v) t →
        ∃ m, ((fifoQueueAlwaysTerm D).toProcessGraph.mapAct f).lts.Tr s (.act a) m ∧
          ((fifoQueueAlwaysTerm D).toProcessGraph.mapAct f).lts.MultiStep m v t := by
      intro s t a v hm'
      cases hm' with
      | act htr hrest => exact ⟨_, htr, hrest⟩
      | tau htr _ => exact absurd rfl (htr_inv _ _ _ htr).1
    obtain ⟨s₁, h1, hm1⟩ := hms_inv hm
    obtain ⟨s₂, h2, hm2⟩ := hms_inv hm1
    obtain ⟨s₃, h3, hm3⟩ := hms_inv hm2
    obtain ⟨s₄, h4, _⟩ := hms_inv hm3
    have hq1 : s₁.2 = [d₀] := (htr_inv _ _ _ h1).2.1 rfl
    have hq2 : s₂.2 = [d₀, d₀] := by rw [(htr_inv _ _ _ h2).2.1 rfl, hq1]
    have hq3_eq : [d₀, d₀] = s₃.2 ++ [d₀] := by rw [← hq2]; exact (htr_inv _ _ _ h3).2.2.1 rfl
    have hq3 : s₃.2 = [d₀] := List.append_inj_left' hq3_eq.symm rfl
    have hq3_nil : s₃.2 = [] := (htr_inv _ _ _ h4).2.2.2 rfl
    rw [hq3] at hq3_nil; cases hq3_nil
  have hnot_empty :
      w ∉ ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).language := by
    have htr_inv : ∀ (s t : ULift.{u, 0} Bool × List D)
        (a : ActTau (BCPAct Ext QueuePort (Option D))),
        ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).lts.Tr s a t →
        (a = .tau → s.2 = [] ∧ t.2 = []) ∧
        (a = .act (.recv .i (some d₀)) → t.2 = d₀ :: s.2) ∧
        (a = .act (.send .o (some d₀)) → s.2 = t.2 ++ [d₀]) ∧
        (a = .act (.send .o none) → s.2 = []) := by
      intro s t a htr
      cases a with
      | tau =>
        refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
        rcases htr with ⟨tr, hm, _, ha, _, hsq⟩
        rcases hm with (((rfl | rfl) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩ <;> cases ha
        exact hsq
      | act b =>
        rcases htr with ⟨x, rfl, tr, hm, _, ha, _, hsq⟩
        refine ⟨(fun h ↦ by cases h), ?_, ?_, ?_⟩ <;> intro heq
        · rcases hm with (((rfl | rfl) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩
          · cases ActTau.act.inj ha; cases heq
          · cases ha
          · cases ActTau.act.inj ha; cases heq; simpa using stepQueue_any_iff.mp hsq
          · cases ActTau.act.inj ha; cases heq; simpa using stepQueue_any_iff.mp hsq
          · cases ActTau.act.inj ha; cases heq
        · rcases hm with (((rfl | rfl) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩
          · cases ActTau.act.inj ha; cases heq
          · cases ha
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; cases heq
            rcases hsq with ⟨ζ, hs2, rfl⟩; exact hs2
        · rcases hm with (((rfl | rfl) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩
          · cases ActTau.act.inj ha; exact hsq.1
          · cases ha
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; cases heq
          · cases ActTau.act.inj ha; cases heq
    have hms_inv : ∀ {s t a v},
        ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).lts.MultiStep s (a :: v) t →
        ∃ s' m, s'.2 = s.2 ∧
          ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).lts.Tr s' (.act a) m ∧
          ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).lts.MultiStep m v t := by
      intro s t a v hm'
      have hgo : ∀ {s t u},
          ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).lts.MultiStep s u t →
          ∀ {a v}, u = a :: v →
          ∃ s' m, s'.2 = s.2 ∧
            ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).lts.Tr s' (.act a) m ∧
            ((fifoQueueEmptyTerm D).toProcessGraph.mapAct f).lts.MultiStep m v t := by
        intro s t u hm''
        induction hm'' with
        | refl => intro _ _ h; cases h
        | act htr hrest _ =>
          intro _ _ h; cases h; exact ⟨_, _, rfl, htr, hrest⟩
        | tau htr _ ih =>
          intro a v h
          obtain ⟨s', m, hq, hstep, hrest⟩ := ih h
          obtain ⟨hs, ht⟩ := (htr_inv _ _ _ htr).1 rfl
          exact ⟨s', m, by rw [hq, ht, hs], hstep, hrest⟩
      exact hgo hm' rfl
    rintro ⟨sf, hm, _⟩
    obtain ⟨s₀, s₁, hq0, h1, hm1⟩ := hms_inv hm
    obtain ⟨s₁', s₂, hq1', h2, hm2⟩ := hms_inv hm1
    obtain ⟨s₂', s₃, hq2', h3, hm3⟩ := hms_inv hm2
    obtain ⟨s₃', s₄, hq3', h4, _⟩ := hms_inv hm3
    have hq1 : s₁.2 = [d₀] := by rw [(htr_inv _ _ _ h1).2.1 rfl, hq0]; rfl
    have hq2 : s₂.2 = [d₀, d₀] := by rw [(htr_inv _ _ _ h2).2.1 rfl, hq1', hq1]
    have hq3_eq : [d₀, d₀] = s₃.2 ++ [d₀] := by
      rw [← hq2, ← hq2']; exact (htr_inv _ _ _ h3).2.2.1 rfl
    have hq3 : s₃.2 = [d₀] := List.append_inj_left' hq3_eq.symm rfl
    have hq3_nil : s₃'.2 = [] := (htr_inv _ _ _ h4).2.2.2 rfl
    rw [hq3', hq3] at hq3_nil; cases hq3_nil
  constructor
  · intro hbb; exact hnot_always (hbb.language_eq ▸ hw_in)
  · intro hbb; exact hnot_empty (hbb.language_eq ▸ hw_in)

end Papers.arxiv_2502_08345

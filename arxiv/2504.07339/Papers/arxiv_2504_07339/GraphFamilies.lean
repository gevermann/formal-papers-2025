module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.Intersection
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Tape-Representing Graph Families and Local Mod-3 Structure

This module formalizes the graph families used across Sections 3 and 4 of Principato, Esparza, and
Czerner (`arXiv:2504.07339`): numbered linear graphs (`NLG`), numbered circular graphs (`NCG`),
numbered quasi-linear graphs (`NQLG`), and snowball fight linear/circular graphs (`SFNLG`,
`SFNCG`). It also proves the structural path-vs-cycle dichotomy for locally mod-3 valid graphs and
provides the `DA$f` local mod-3 validator `localMod3CountAut` and universe lifting `uliftQ`.

## Main definitions

* `IsNLG`, `nlgGraphLift`, `nlgGraph`: numbered linear graphs (`NLG`).
* `IsNCG`: numbered circular graphs (`NCG`).
* `IsNQLG`: numbered quasi-linear graphs (`NQLG`).
* `SFLabel`, `IsSFNLG`, `IsSFNCG`: snowball fight labelled graphs.
* `DistributedMachine.uliftQ`: state-space universe lifting for distributed machines.
* `IsLocallyMod3Valid`, `localMod3Machine`, `localMod3CountAut`: local mod-3 validity predicate
  and its `DA$f` distributed automaton.

## Main results

* `mod3_locallyValid_dichotomy`: a finite connected locally mod-3 valid graph is either a
  consecutively numbered path or a cycle where every vertex has both predecessor and successor.
* `isNLG_of_locallyMod3Valid_of_origin`: adding an origin node forces the graph to be an `NLG`.
* `localMod3CountAut_spec`: `localMod3CountAut` is a `DA$f`-automaton recognizing locally mod-3
  valid graphs.
-/

public section

namespace Papers.arxiv_2504_07339

universe u

/-! ### Graph Families -/

/-- A `ZMod 3`-labelled graph is a numbered linear graph (`NLG`) iff it is a path
`v₀ - v₁ - ⋯ - v_{m-1}` (`m ≥ 1`) with `λ(v_i) = i mod 3`. -/
def IsNLG (G : LabelledGraph.{u} (ZMod 3)) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (e : Fin m ≃ G.V),
    (∀ i j : Fin m, G.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    ∀ i : Fin m, G.label (e i) = (i.val : ZMod 3)

/-- A `ZMod 3`-labelled graph is a numbered circular graph (`NCG`) iff it is a cycle of length
`3k` (`k ≥ 1`) with `λ(v_i) = i mod 3`. -/
def IsNCG (G : LabelledGraph.{u} (ZMod 3)) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (e : Fin (3 * k) ≃ G.V),
    (∀ i j : Fin (3 * k), G.graph.Adj (e i) (e j) ↔
      (i.val + 1) % (3 * k) = j.val ∨ (j.val + 1) % (3 * k) = i.val) ∧
    ∀ i : Fin (3 * k), G.label (e i) = (i.val : ZMod 3)

/-- A `ZMod 3`-labelled graph is a numbered quasi-linear graph (`NQLG`) iff its vertices admit a
layering `layer : V → Fin m` (`m ≥ 1`) compatible with `λ(v) = layer(v) mod 3` in which every
edge connects consecutive layers, every node in layer `i > 0` has a predecessor in layer `i - 1`,
and every node in layer `i < m - 1` has a successor in layer `i + 1`. -/
def IsNQLG (G : LabelledGraph.{u} (ZMod 3)) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (layer : G.V → Fin m),
    (∀ v : G.V, G.label v = ((layer v).val : ZMod 3)) ∧
    (∀ u w : G.V, G.graph.Adj u w →
      (layer u).val + 1 = (layer w).val ∨ (layer w).val + 1 = (layer u).val) ∧
    (∀ v : G.V, 0 < (layer v).val →
      ∃ u : G.V, G.graph.Adj v u ∧ (layer u).val + 1 = (layer v).val) ∧
    (∀ v : G.V, (layer v).val + 1 < m →
      ∃ w : G.V, G.graph.Adj v w ∧ (layer v).val + 1 = (layer w).val)

/-- Snowball Fight labelling alphabet `Λ^L = ℤ₃ × {-1, +1} × {0, 1}` (`main.tex:346, 476`). -/
abbrev SFLabel : Type := ZMod 3 × Dir × Bool

/-- A snowball fight numbered linear graph (`SFNLG`, `main.tex:347`): a `Λ^L`-labelled graph whose
first-component projection is an `NLG`. -/
def IsSFNLG (G : LabelledGraph.{u} SFLabel) : Prop :=
  IsNLG (G.mapLabel Prod.fst)

/-- A snowball fight numbered circular graph (`SFNCG`, `main.tex:347`). -/
def IsSFNCG (G : LabelledGraph.{u} SFLabel) : Prop :=
  IsNCG (G.mapLabel Prod.fst)

theorem isNLG_iff (G : LabelledGraph.{u} (ZMod 3)) :
    IsNLG G ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (e : Fin m ≃ G.V),
        (∀ i j : Fin m, G.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        ∀ i : Fin m, G.label (e i) = (i.val : ZMod 3) := by rfl

theorem isNCG_iff (G : LabelledGraph.{u} (ZMod 3)) :
    IsNCG G ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (e : Fin (3 * k) ≃ G.V),
        (∀ i j : Fin (3 * k), G.graph.Adj (e i) (e j) ↔
          (i.val + 1) % (3 * k) = j.val ∨ (j.val + 1) % (3 * k) = i.val) ∧
        ∀ i : Fin (3 * k), G.label (e i) = (i.val : ZMod 3) := by rfl

theorem isNQLG_iff (G : LabelledGraph.{u} (ZMod 3)) :
    IsNQLG G ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (layer : G.V → Fin m),
        (∀ v : G.V, G.label v = ((layer v).val : ZMod 3)) ∧
        (∀ u w : G.V, G.graph.Adj u w →
          (layer u).val + 1 = (layer w).val ∨ (layer w).val + 1 = (layer u).val) ∧
        (∀ v : G.V, 0 < (layer v).val →
          ∃ u : G.V, G.graph.Adj v u ∧ (layer u).val + 1 = (layer v).val) ∧
        (∀ v : G.V, (layer v).val + 1 < m →
          ∃ w : G.V, G.graph.Adj v w ∧ (layer v).val + 1 = (layer w).val) := by rfl

theorem isSFNLG_iff (G : LabelledGraph.{u} SFLabel) :
    IsSFNLG G ↔ IsNLG (G.mapLabel Prod.fst) := by rfl

theorem isSFNCG_iff (G : LabelledGraph.{u} SFLabel) :
    IsSFNCG G ↔ IsNCG (G.mapLabel Prod.fst) := by rfl

/-- Every numbered linear graph is a numbered quasi-linear graph. -/
theorem IsNLG.isNQLG {G : LabelledGraph.{u} (ZMod 3)} (h : IsNLG G) : IsNQLG G := by
  rcases (isNLG_iff G).mp h with ⟨m, hm, e, hadj, hlab⟩
  rw [isNQLG_iff]
  refine ⟨m, hm, e.symm, ?_, ?_, ?_, ?_⟩
  · intro v
    have := hlab (e.symm v)
    simpa only [Equiv.apply_symm_apply] using this
  · intro u w hwu
    exact (hadj (e.symm u) (e.symm w)).mp (by simpa only [Equiv.apply_symm_apply] using hwu)
  · intro v hv
    let u := e ⟨(e.symm v).val - 1, by omega⟩
    refine ⟨u, ?_, ?_⟩
    · have h1 : G.graph.Adj (e (e.symm v)) (e ⟨(e.symm v).val - 1, by omega⟩) :=
        (hadj _ _).mpr (Or.inr (by dsimp only []; omega))
      simpa only [Equiv.apply_symm_apply] using h1
    · simp only [u, Equiv.symm_apply_apply]
      omega
  · intro v hv
    let w := e ⟨(e.symm v).val + 1, hv⟩
    refine ⟨w, ?_, ?_⟩
    · have h1 : G.graph.Adj (e (e.symm v)) (e ⟨(e.symm v).val + 1, hv⟩) :=
        (hadj _ _).mpr (Or.inl rfl)
      simpa only [Equiv.apply_symm_apply] using h1
    · simp only [w, Equiv.symm_apply_apply]

private def nlgSimpleGraph (m : ℕ) : SimpleGraph (ULift.{u} (Fin m)) where
  Adj a b := a.down.val + 1 = b.down.val ∨ b.down.val + 1 = a.down.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Canonical numbered linear graph of length `m ≥ 1` on `ULift.{u} (Fin m)`. -/
def nlgGraphLift (m : ℕ) (hm : 1 ≤ m) : LabelledGraph.{u} (ZMod 3) where
  V := ULift.{u} (Fin m)
  finiteV := inferInstance
  graph := nlgSimpleGraph.{u} m
  connected := by
    have : Nonempty (ULift.{u} (Fin m)) := ⟨ULift.up ⟨0, hm⟩⟩
    have hreach0 : ∀ k : ℕ, (hk : k < m) →
        (nlgSimpleGraph.{u} m).Reachable (ULift.up ⟨0, hm⟩) (ULift.up ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hstep : (nlgSimpleGraph.{u} m).Adj (ULift.up ⟨k, by omega⟩) (ULift.up ⟨k + 1, hk⟩) :=
          Or.inl rfl
        exact (ih (by omega)).trans hstep.reachable
    exact ⟨fun a b ↦ (hreach0 a.down.val a.down.isLt).symm.trans
      (hreach0 b.down.val b.down.isLt)⟩
  label a := (a.down.val : ZMod 3)

theorem isNLG_nlgGraphLift (m : ℕ) (hm : 1 ≤ m) : IsNLG (nlgGraphLift.{u} m hm) := by
  rw [isNLG_iff]
  exact ⟨m, hm, Equiv.ulift.symm, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

/-- Canonical numbered linear graph of length `m ≥ 1` on `ULift.{0} (Fin m)`. -/
abbrev nlgGraph (m : ℕ) (hm : 1 ≤ m) : LabelledGraph.{0} (ZMod 3) :=
  nlgGraphLift.{0} m hm

/-! ### `ZMod 3` Arithmetic Helpers -/

theorem zmod3_ne_iff_add_or_sub (a b : ZMod 3) :
    a ≠ b ↔ b = a + 1 ∨ b = a - 1 := by
  revert a b; decide

theorem zmod3_add_one_ne_sub_one (a : ZMod 3) : a + 1 ≠ a - 1 := by
  revert a; decide

theorem zmod3_ne_add_one (a : ZMod 3) : a ≠ a + 1 := by
  revert a; decide

theorem zmod3_ne_sub_one (a : ZMod 3) : a ≠ a - 1 := by
  revert a; decide

theorem zmod3_ne_iff_dir (dir : Dir) (a b : ZMod 3) :
    a ≠ b ↔ a = b + (-dir.toZMod3) ∨ b = a + (-dir.toZMod3) := by
  revert dir a b; decide

theorem zmod3_add_neg_dir_ne_self (dir : Dir) (a : ZMod 3) : a + (-dir.toZMod3) ≠ a := by
  revert dir a; decide

theorem zmod3_add_neg_dir_ne_add_dir (dir : Dir) (a : ZMod 3) :
    a + (-dir.toZMod3) ≠ a + dir.toZMod3 := by
  revert dir a; decide

/-! ### State-Space Universe Lifting -/

/-- Lift the state space of a distributed machine from `Type w` to `Type (max w u')`. -/
def DistributedMachine.uliftQ.{w, u', v'} {Λ : Type v'} {Q : Type w}
    (M : DistributedMachine Λ Q) : DistributedMachine Λ (ULift.{u'} Q) where
  beta := M.beta
  beta_pos := M.beta_pos
  finiteQ := by
    have := M.finiteQ
    exact Equiv.ulift.finite_iff.mpr inferInstance
  init l := ULift.up (M.init l)
  delta s N := ULift.up (M.delta s.down (fun q ↦ N (ULift.up q)))
  accept := ULift.down ⁻¹' M.accept
  reject := ULift.down ⁻¹' M.reject
  disjoint_accept_reject := M.disjoint_accept_reject.preimage ULift.down

theorem DistributedMachine.uliftQ_inducedRun.{w, u', v', g} {Λ : Type v'} {Q : Type w}
    (M : DistributedMachine Λ Q) (G : LabelledGraph.{g, v'} Λ) (σ : ℕ → Set G.V)
    (i : ℕ) (v : G.V) :
    inducedRun M.uliftQ.{w, u', v'} G σ i v = ULift.up (inducedRun M G σ i v) := by
  induction i generalizing v with
  | zero =>
    rw [inducedRun_zero, inducedRun_zero]
    rfl
  | succ i ih =>
    rw [inducedRun_succ, inducedRun_succ]
    by_cases hv : v ∈ σ i
    · rw [stepConfig_of_mem _ G hv, stepConfig_of_mem _ G hv, ih v]
      change ULift.up (M.delta (inducedRun M G σ i v)
        (fun q ↦ nbhdCount M.uliftQ G (inducedRun M.uliftQ G σ i) v (ULift.up q))) = _
      congr 1
      congr 1
      funext q
      apply Fin.ext
      rw [nbhdCount_val, nbhdCount_val]
      change min (Nat.card { w : G.V // G.graph.Adj v w ∧
        inducedRun M.uliftQ G σ i w = ULift.up q }) M.beta = _
      congr 1
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨w, hadj, hw⟩ ↦ ⟨w, hadj, ULift.up.inj ((ih w).symm.trans hw)⟩
          invFun := fun ⟨w, hadj, hw⟩ ↦ ⟨w, hadj, (ih w).trans (congrArg ULift.up hw)⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    · rw [stepConfig_of_not_mem _ G hv, stepConfig_of_not_mem _ G hv, ih v]

theorem DistributedMachine.uliftQ_syncRun.{w, u', v', g} {Λ : Type v'} {Q : Type w}
    (M : DistributedMachine Λ Q) (G : LabelledGraph.{g, v'} Λ) (i : ℕ) (v : G.V) :
    syncRun M.uliftQ.{w, u', v'} G i v = ULift.up (syncRun M G i v) := by
  rw [syncRun_eq_inducedRun, syncRun_eq_inducedRun]
  exact M.uliftQ_inducedRun G (syncSchedule G) i v

theorem DistributedMachine.uliftQ_isAcceptingRun_iff.{w, u', v', g} {Λ : Type v'} {Q : Type w}
    (M : DistributedMachine Λ Q) (G : LabelledGraph.{g, v'} Λ) (σ : ℕ → Set G.V) :
    IsAcceptingRun M.uliftQ.{w, u', v'} (inducedRun M.uliftQ.{w, u', v'} G σ) ↔
      IsAcceptingRun M (inducedRun M G σ) := by
  rw [isAcceptingRun_iff, isAcceptingRun_iff]
  simp only [uliftQ_inducedRun]
  rfl

theorem DistributedMachine.uliftQ_isRejectingRun_iff.{w, u', v', g} {Λ : Type v'} {Q : Type w}
    (M : DistributedMachine Λ Q) (G : LabelledGraph.{g, v'} Λ) (σ : ℕ → Set G.V) :
    IsRejectingRun M.uliftQ.{w, u', v'} (inducedRun M.uliftQ.{w, u', v'} G σ) ↔
      IsRejectingRun M (inducedRun M G σ) := by
  rw [isRejectingRun_iff, isRejectingRun_iff]
  simp only [uliftQ_inducedRun]
  rfl

theorem DistributedMachine.uliftQ_matchesClass_iff.{w, u', v'} {Λ : Type v'} {Q : Type w}
    (M : DistributedMachine Λ Q) (det : Detection) (acc : Acceptance) :
    MachineMatchesClass M.uliftQ.{w, u', v'} det acc ↔ MachineMatchesClass M det acc := by
  rw [machineMatchesClass_iff, machineMatchesClass_iff]
  have hdet : MachineMatchesDet M.uliftQ.{w, u', v'} det ↔ MachineMatchesDet M det := by
    cases det
    · rw [machineMatchesDet_exist_iff, machineMatchesDet_exist_iff]; rfl
    · rw [machineMatchesDet_count_iff, machineMatchesDet_count_iff]; rfl
  have hacc : MachineMatchesAcc M.uliftQ.{w, u', v'} acc ↔ MachineMatchesAcc M acc := by
    cases acc
    · rw [machineMatchesAcc_halt_iff, machineMatchesAcc_halt_iff]
      constructor
      · intro h q hq N
        exact congrArg ULift.down (h (ULift.up q) hq (fun s ↦ N s.down))
      · intro h q hq N
        apply ULift.ext
        exact h q.down hq (fun r ↦ N (ULift.up r))
    · exact ⟨fun _ ↦ machineMatchesAcc_stable M, fun _ ↦ machineMatchesAcc_stable M.uliftQ⟩
  exact and_congr hdet hacc

/-! ### Structural Dichotomy for Locally Valid Mod-3 Graphs -/

/-- A `ZMod 3`-labelled graph is locally mod-3 valid if no edge connects equal labels and no node
has two distinct neighbours with the same label (`L-error` / `SF-error` condition). -/
def IsLocallyMod3Valid (G : LabelledGraph.{u} (ZMod 3)) : Prop :=
  (∀ u w : G.V, G.graph.Adj u w → G.label u ≠ G.label w) ∧
  (∀ v w₁ w₂ : G.V, G.graph.Adj v w₁ → G.graph.Adj v w₂ → G.label w₁ = G.label w₂ → w₁ = w₂)

theorem isLocallyMod3Valid_iff (G : LabelledGraph.{u} (ZMod 3)) :
    IsLocallyMod3Valid G ↔
      (∀ u w : G.V, G.graph.Adj u w → G.label u ≠ G.label w) ∧
      (∀ v w₁ w₂ : G.V, G.graph.Adj v w₁ → G.graph.Adj v w₂ →
        G.label w₁ = G.label w₂ → w₁ = w₂) := by rfl

/-- Fundamental structural dichotomy: any finite connected locally mod-3 valid graph is either
a consecutively numbered path `v₀ - ⋯ - v_{m-1}` with `λ(v_i) = c + i mod 3`, or a cycle in
which every vertex has both a unique predecessor (`λ - 1`) and a unique successor (`λ + 1`). -/
theorem mod3_locallyValid_dichotomy {G : LabelledGraph.{u} (ZMod 3)}
    (hvalid : IsLocallyMod3Valid G) :
    (∃ (m : ℕ) (_ : 1 ≤ m) (c : ZMod 3) (e : Fin m ≃ G.V),
      (∀ i j : Fin m, G.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      ∀ i : Fin m, G.label (e i) = c + (i.val : ZMod 3)) ∨
    (∀ v : G.V,
      (∃ u : G.V, G.graph.Adj v u ∧ G.label u = G.label v - 1) ∧
      (∃ w : G.V, G.graph.Adj v w ∧ G.label w = G.label v + 1)) := by
  classical
  rcases (isLocallyMod3Valid_iff G).mp hvalid with ⟨hno_eq, huniq⟩
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  let next? : G.V → Option G.V := fun v ↦
    if h : ∃ w : G.V, G.graph.Adj v w ∧ G.label w = G.label v + 1 then some h.choose else none
  let prev? : G.V → Option G.V := fun v ↦
    if h : ∃ u : G.V, G.graph.Adj v u ∧ G.label u = G.label v - 1 then some h.choose else none
  have hnext_some : ∀ {u w}, next? u = some w ↔ G.graph.Adj u w ∧ G.label w = G.label u + 1 := by
    intro u w
    dsimp only [next?]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hw; exact huniq u h.choose w h.choose_spec.1 hw.1 (h.choose_spec.2.trans hw.2.symm)
    · simp only [false_iff]
      intro hw; exact h ⟨w, hw⟩
  have hprev_some : ∀ {w u}, prev? w = some u ↔ G.graph.Adj w u ∧ G.label u = G.label w - 1 := by
    intro w u
    dsimp only [prev?]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hu; exact huniq w h.choose u h.choose_spec.1 hu.1 (h.choose_spec.2.trans hu.2.symm)
    · simp only [false_iff]
      intro hu; exact h ⟨u, hu⟩
  have hnext_iff_prev : ∀ {u w}, next? u = some w ↔ prev? w = some u := by
    intro u w
    rw [hnext_some, hprev_some]
    constructor
    · rintro ⟨hadj, hlab⟩
      exact ⟨hadj.symm, by rw [hlab, add_sub_cancel_right]⟩
    · rintro ⟨hadj, hlab⟩
      exact ⟨hadj.symm, by rw [hlab, sub_add_cancel]⟩
  by_cases hstart : ∃ v₀ : G.V, prev? v₀ = none
  · left
    rcases hstart with ⟨v₀, hv₀⟩
    let step : ℕ → Option G.V := Nat.rec (some v₀) (fun _ o ↦ o.bind next?)
    have hstep_zero : step 0 = some v₀ := rfl
    have hstep_succ : ∀ k, step (k + 1) = (step k).bind next? := fun _ ↦ rfl
    have hstep_inj : ∀ {i j : ℕ} {x : G.V},
        step i = some x → step j = some x → i = j := by
      intro i
      induction i with
      | zero =>
        intro j x hi hj
        rw [hstep_zero, Option.some.injEq] at hi
        subst hi
        cases j with
        | zero => rfl
        | succ j' =>
          rw [hstep_succ] at hj
          cases hprev : step j' with
          | none => simp [hprev] at hj
          | some u =>
            simp only [hprev, Option.bind_some] at hj
            have hp : prev? v₀ = some u := hnext_iff_prev.mp hj
            rw [hv₀] at hp
            cases hp
      | succ i' ih =>
        intro j x hi hj
        cases j with
        | zero =>
          rw [hstep_zero, Option.some.injEq] at hj
          subst hj
          rw [hstep_succ] at hi
          cases hprev : step i' with
          | none => simp [hprev] at hi
          | some u =>
            simp only [hprev, Option.bind_some] at hi
            have hp : prev? v₀ = some u := hnext_iff_prev.mp hi
            rw [hv₀] at hp
            cases hp
        | succ j' =>
          rw [hstep_succ] at hi hj
          cases hpi : step i' with
          | none => simp [hpi] at hi
          | some ui =>
            cases hpj : step j' with
            | none => simp [hpj] at hj
            | some uj =>
              simp only [hpi, Option.bind_some] at hi
              simp only [hpj, Option.bind_some] at hj
              have hui : prev? x = some ui := hnext_iff_prev.mp hi
              have huj : prev? x = some uj := hnext_iff_prev.mp hj
              have hu_eq : ui = uj := Option.some.inj (hui.symm.trans huj)
              subst hu_eq
              exact congrArg Nat.succ (ih hpi hpj)
    have hstep_none : ∃ k, step k = none := by
      by_contra hall
      push Not at hall
      let g : Fin (Fintype.card G.V + 1) → G.V :=
        fun i ↦ (Option.ne_none_iff_exists'.mp (hall i.val)).choose
      have hg : ∀ i, step i.val = some (g i) :=
        fun i ↦ (Option.ne_none_iff_exists'.mp (hall i.val)).choose_spec
      obtain ⟨i, j, hij, hge⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt g (by simp)
      have hval := hstep_inj (hg i) (hge ▸ hg j)
      exact hij (Fin.ext hval)
    let m := @Nat.find (fun k ↦ step k = none) (Classical.decPred _) hstep_none
    have hm_none : step m = none :=
      @Nat.find_spec (fun k ↦ step k = none) (Classical.decPred _) hstep_none
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, hstep_zero] at hm_none
      cases hm_none
    have hm_some : ∀ i : Fin m, ∃ x, step i.val = some x := fun i ↦
      Option.ne_none_iff_exists'.mp
        (@Nat.find_min (fun k ↦ step k = none) (Classical.decPred _) hstep_none i.val i.isLt)
    let f : Fin m → G.V := fun i ↦ (hm_some i).choose
    have hf : ∀ i : Fin m, step i.val = some (f i) := fun i ↦ (hm_some i).choose_spec
    have hf_inj : Function.Injective f := fun i j h ↦
      Fin.ext (hstep_inj (hf i) (h ▸ hf j))
    have hf_adj_succ : ∀ (i : Fin m) (h : i.val + 1 < m),
        next? (f i) = some (f ⟨i.val + 1, h⟩) := by
      intro i h
      have h1 := hf ⟨i.val + 1, h⟩
      rw [hstep_succ, hf i, Option.bind_some] at h1
      exact h1
    have hf_last_none : next? (f ⟨m - 1, by omega⟩) = none := by
      have h1 : step ((m - 1) + 1) = none := by rwa [Nat.sub_add_cancel hm_pos]
      rw [hstep_succ, hf ⟨m - 1, by omega⟩, Option.bind_some] at h1
      exact h1
    have hf_first : f ⟨0, hm_pos⟩ = v₀ :=
      Option.some.inj ((hf ⟨0, hm_pos⟩).symm.trans hstep_zero)
    have hf_closed : ∀ i : Fin m, ∀ w : G.V, G.graph.Adj (f i) w → ∃ j : Fin m, f j = w := by
      intro i w hadj
      rcases (zmod3_ne_iff_add_or_sub (G.label (f i)) (G.label w)).mp (hno_eq _ _ hadj) with
        hplus | hminus
      · have hnw : next? (f i) = some w := hnext_some.mpr ⟨hadj, hplus⟩
        by_cases hlt : i.val + 1 < m
        · have hsucc := hf_adj_succ i hlt
          exact ⟨⟨i.val + 1, hlt⟩, Option.some.inj (hsucc.symm.trans hnw)⟩
        · have heq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
          rw [heq, hf_last_none] at hnw
          cases hnw
      · have hpw : prev? (f i) = some w := hprev_some.mpr ⟨hadj, hminus⟩
        by_cases hgt : 0 < i.val
        · have hprev_eq : prev? (f i) = some (f ⟨i.val - 1, by omega⟩) := by
            have := hf_adj_succ ⟨i.val - 1, by omega⟩ (by dsimp only []; omega)
            have hi_eq : (⟨(i.val - 1) + 1, by omega⟩ : Fin m) = i :=
              Fin.ext (by dsimp only []; omega)
            rw [hi_eq] at this
            exact hnext_iff_prev.mp this
          exact ⟨⟨i.val - 1, by omega⟩, Option.some.inj (hprev_eq.symm.trans hpw)⟩
        · have hi0 : i = ⟨0, hm_pos⟩ := Fin.ext (by dsimp only []; omega)
          rw [hi0, hf_first, hv₀] at hpw
          cases hpw
    have hf_surj : Function.Surjective f := by
      intro w
      obtain ⟨p⟩ := G.connected v₀ w
      have hwalk : ∀ {a b : G.V}, G.graph.Walk a b → (∃ i, f i = a) → ∃ j, f j = b := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          rintro ⟨i, rfl⟩
          exact ih (hf_closed i y hxy)
      exact hwalk p ⟨⟨0, hm_pos⟩, hf_first⟩
    let e : Fin m ≃ G.V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    refine ⟨m, hm_pos, G.label v₀, e, ?_, ?_⟩
    · intro i j
      constructor
      · intro hadj
        rcases (zmod3_ne_iff_add_or_sub (G.label (e i)) (G.label (e j))).mp (hno_eq _ _ hadj) with
          hplus | hminus
        · have hnw : next? (f i) = some (f j) := hnext_some.mpr ⟨hadj, hplus⟩
          by_cases hlt : i.val + 1 < m
          · left
            have heq : (⟨i.val + 1, hlt⟩ : Fin m) = j :=
              hf_inj (Option.some.inj ((hf_adj_succ i hlt).symm.trans hnw))
            exact congrArg Fin.val heq
          · have hi_last : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
            rw [hi_last, hf_last_none] at hnw
            cases hnw
        · have hpw : prev? (f i) = some (f j) := hprev_some.mpr ⟨hadj, hminus⟩
          have hnw : next? (f j) = some (f i) := hnext_iff_prev.mpr hpw
          by_cases hlt : j.val + 1 < m
          · right
            have heq : (⟨j.val + 1, hlt⟩ : Fin m) = i :=
              hf_inj (Option.some.inj ((hf_adj_succ j hlt).symm.trans hnw))
            exact congrArg Fin.val heq
          · have hj_last : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
            rw [hj_last, hf_last_none] at hnw
            cases hnw
      · rintro (h | h)
        · have hlt : i.val + 1 < m := by omega
          have h1 := (hnext_some.mp (hf_adj_succ i hlt)).1
          have hj_eq : (⟨i.val + 1, hlt⟩ : Fin m) = j := Fin.ext h
          rw [hj_eq] at h1
          exact h1
        · have hlt : j.val + 1 < m := by omega
          have h1 := (hnext_some.mp (hf_adj_succ j hlt)).1
          have hi_eq : (⟨j.val + 1, hlt⟩ : Fin m) = i := Fin.ext h
          rw [hi_eq] at h1
          exact h1.symm
    · intro i
      rcases i with ⟨k, hk⟩
      induction k with
      | zero =>
        change G.label (f ⟨0, hk⟩) = G.label v₀ + (0 : ZMod 3)
        rw [hf_first, add_zero]
      | succ k ih =>
        have hstep := (hnext_some.mp (hf_adj_succ ⟨k, by omega⟩ hk)).2
        have hih : G.label (f ⟨k, by omega⟩) = G.label v₀ + (k : ZMod 3) := ih (by omega)
        change G.label (f ⟨k + 1, hk⟩) = G.label v₀ + ((k + 1 : ℕ) : ZMod 3)
        rw [hstep, hih]
        push_cast
        rw [add_assoc]
  · right
    push Not at hstart
    have hprev_ex : ∀ v : G.V, ∃ u : G.V, prev? v = some u :=
      fun v ↦ Option.ne_none_iff_exists'.mp (hstart v)
    let prevFun : G.V → G.V := fun v ↦ (hprev_ex v).choose
    have hprevFun : ∀ v : G.V, prev? v = some (prevFun v) := fun v ↦ (hprev_ex v).choose_spec
    have hprev_inj : Function.Injective prevFun := by
      intro v₁ v₂ heq
      have h1 : next? (prevFun v₁) = some v₁ := hnext_iff_prev.mpr (hprevFun v₁)
      have h2 : next? (prevFun v₂) = some v₂ := hnext_iff_prev.mpr (hprevFun v₂)
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hprev_surj : Function.Surjective prevFun := Finite.injective_iff_surjective.mp hprev_inj
    intro v
    refine ⟨hprev_some.mp (hprevFun v) |> fun h ↦ ⟨prevFun v, h⟩, ?_⟩
    obtain ⟨w, hw⟩ := hprev_surj v
    have hnw : next? v = some w := hnext_iff_prev.mpr (hw ▸ hprevFun w)
    exact ⟨w, hnext_some.mp hnw⟩

/-- If a locally mod-3 valid graph has an origin node (`λ(v₀) = 0` with no `2`-labelled
neighbour), then it is a numbered linear graph (`NLG`). -/
theorem isNLG_of_locallyMod3Valid_of_origin {G : LabelledGraph.{u} (ZMod 3)}
    (hvalid : IsLocallyMod3Valid G)
    (horig : ∃ v₀ : G.V, G.label v₀ = 0 ∧ ∀ w : G.V, G.graph.Adj v₀ w → G.label w ≠ 2) :
    IsNLG G := by
  rcases horig with ⟨v₀, hv₀_lab, hv₀_no2⟩
  rcases mod3_locallyValid_dichotomy hvalid with ⟨m, hm, c, e, hadj, hlab⟩ | hcyc
  · have hi0 : (e.symm v₀).val = 0 := by
      by_contra hpos
      have hgt : 0 < (e.symm v₀).val := by omega
      let u := e ⟨(e.symm v₀).val - 1, by omega⟩
      have hadj_u : G.graph.Adj v₀ u := by
        have h1 : G.graph.Adj (e (e.symm v₀)) u :=
          (hadj _ _).mpr (Or.inr (by dsimp only []; omega))
        simpa only [Equiv.apply_symm_apply] using h1
      have hlab_v₀ : c + ((e.symm v₀).val : ZMod 3) = 0 := by
        have h1 := hlab (e.symm v₀)
        rw [Equiv.apply_symm_apply, hv₀_lab] at h1
        exact h1.symm
      have hlab_u : G.label u = 2 := by
        rw [hlab]
        have hnat : (e.symm v₀).val - 1 + 1 = (e.symm v₀).val := by omega
        have hcast : (((e.symm v₀).val - 1 : ℕ) : ZMod 3) + 1 = ((e.symm v₀).val : ZMod 3) := by
          have := congrArg (Nat.cast : ℕ → ZMod 3) hnat
          simpa using this
        have hsum : (c + (((e.symm v₀).val - 1 : ℕ) : ZMod 3)) + 1 = 0 := by
          rw [add_assoc, hcast, hlab_v₀]
        have hsub := congrArg (fun x : ZMod 3 ↦ x - 1) hsum
        rw [add_sub_cancel_right] at hsub
        exact hsub.trans (by decide)
      exact hv₀_no2 u hadj_u hlab_u
    have hc : c = 0 := by
      have h1 := hlab (e.symm v₀)
      rw [Equiv.apply_symm_apply, hv₀_lab, hi0] at h1
      simpa using h1.symm
    rw [isNLG_iff]
    refine ⟨m, hm, e, hadj, fun i ↦ ?_⟩
    rw [hlab i, hc, zero_add]
  · exfalso
    obtain ⟨⟨u, hadj_u, hlab_u⟩, _⟩ := hcyc v₀
    rw [hv₀_lab] at hlab_u
    have h2 : (0 : ZMod 3) - 1 = 2 := by decide
    exact hv₀_no2 u hadj_u (hlab_u.trans h2)

/-! ### `DA$f` Local Mod-3 Validator -/

/-- State type of the local mod-3 degree/label validator (`β = 2`, stable consensus `A`). -/
inductive LocalMod3State : Type
  /-- Initial state holding the vertex's `ZMod 3` label. -/
  | init (n : ZMod 3)
  /-- Locally valid state (accepting unless an error signal arrives). -/
  | ok
  /-- Absorbing propagating error state. -/
  | err
  deriving DecidableEq, Repr

private instance : Finite LocalMod3State := by
  let f : ZMod 3 ⊕ Bool → LocalMod3State
    | .inl n => .init n
    | .inr true => .ok
    | .inr false => .err
  refine Finite.of_surjective f ?_
  rintro (n | _ | _)
  · exact ⟨.inl n, rfl⟩
  · exact ⟨.inr true, rfl⟩
  · exact ⟨.inr false, rfl⟩

/-- `DA$f` machine (`β = 2`) checking `IsLocallyMod3Valid` in one step and propagating errors. -/
def localMod3Machine : DistributedMachine (ZMod 3) LocalMod3State where
  beta := 2
  beta_pos := by omega
  finiteQ := inferInstance
  init n := .init n
  delta s N :=
    match s with
    | .err => .err
    | .init n =>
      if 0 < (N (.init n)).val ∨ 2 ≤ (N (.init 0)).val ∨
          2 ≤ (N (.init 1)).val ∨ 2 ≤ (N (.init 2)).val then .err
      else .ok
    | .ok =>
      if 0 < (N .err).val then .err else .ok
  accept := {.ok}
  reject := {.err}
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    rintro s rfl h
    cases h

private theorem localMod3Machine_init (n : ZMod 3) :
    localMod3Machine.init n = .init n := rfl

private theorem localMod3Machine_delta_err (N : LocalMod3State → Fin (localMod3Machine.beta + 1)) :
    localMod3Machine.delta .err N = .err := rfl

private theorem localMod3Machine_delta_ok (N : LocalMod3State → Fin (localMod3Machine.beta + 1)) :
    localMod3Machine.delta .ok N = if 0 < (N .err).val then .err else .ok := rfl

private theorem localMod3Machine_delta_init (n : ZMod 3)
    (N : LocalMod3State → Fin (localMod3Machine.beta + 1)) :
    localMod3Machine.delta (.init n) N =
      if 0 < (N (.init n)).val ∨ 2 ≤ (N (.init 0)).val ∨
          2 ≤ (N (.init 1)).val ∨ 2 ≤ (N (.init 2)).val then .err
      else .ok := rfl

private theorem localMod3Machine_valid_accepts {G : LabelledGraph.{u} (ZMod 3)}
    (hv : IsLocallyMod3Valid G) :
    IsAcceptingRun localMod3Machine (syncRun localMod3Machine G) := by
  rcases (isLocallyMod3Valid_iff G).mp hv with ⟨hno_eq, huniq⟩
  have hbeta : 2 ≤ localMod3Machine.beta := le_refl 2
  have hall_ok : ∀ i ≥ 1, ∀ v : G.V, syncRun localMod3Machine G i v = .ok := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro v
      rw [syncRun_succ, syncRun_zero, localMod3Machine_init, localMod3Machine_delta_init]
      have hcond : ¬ (0 < (nbhdCount localMod3Machine G
          (syncRun localMod3Machine G 0) v (.init (G.label v))).val ∨
          2 ≤ (nbhdCount localMod3Machine G
            (syncRun localMod3Machine G 0) v (.init 0)).val ∨
          2 ≤ (nbhdCount localMod3Machine G
            (syncRun localMod3Machine G 0) v (.init 1)).val ∨
          2 ≤ (nbhdCount localMod3Machine G
            (syncRun localMod3Machine G 0) v (.init 2)).val) := by
        rintro (h | h | h | h)
        · obtain ⟨w, hadj, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
          rw [syncRun_zero, localMod3Machine_init] at hw
          exact hno_eq v w hadj (LocalMod3State.init.inj hw).symm
        · obtain ⟨w₁, w₂, hne, h1, h2, hl1, hl2⟩ := (nbhdCount_ge_two_iff _ hbeta G _ v _).mp h
          rw [syncRun_zero, localMod3Machine_init] at hl1 hl2
          exact hne (huniq v w₁ w₂ h1 h2
            ((LocalMod3State.init.inj hl1).trans (LocalMod3State.init.inj hl2).symm))
        · obtain ⟨w₁, w₂, hne, h1, h2, hl1, hl2⟩ := (nbhdCount_ge_two_iff _ hbeta G _ v _).mp h
          rw [syncRun_zero, localMod3Machine_init] at hl1 hl2
          exact hne (huniq v w₁ w₂ h1 h2
            ((LocalMod3State.init.inj hl1).trans (LocalMod3State.init.inj hl2).symm))
        · obtain ⟨w₁, w₂, hne, h1, h2, hl1, hl2⟩ := (nbhdCount_ge_two_iff _ hbeta G _ v _).mp h
          rw [syncRun_zero, localMod3Machine_init] at hl1 hl2
          exact hne (huniq v w₁ w₂ h1 h2
            ((LocalMod3State.init.inj hl1).trans (LocalMod3State.init.inj hl2).symm))
      simp only [hcond, ↓reduceIte]
    | succ k _ ih =>
      intro v
      rw [syncRun_succ, ih v, localMod3Machine_delta_ok]
      have hnoerr : ¬ 0 < (nbhdCount localMod3Machine G
          (syncRun localMod3Machine G k) v .err).val := by
        intro hpos
        obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp hpos
        rw [ih w] at hw; cases hw
      simp only [hnoerr, ↓reduceIte]
  rw [isAcceptingRun_iff]
  exact ⟨1, fun i hi v ↦ hall_ok i hi v⟩

private theorem localMod3Machine_invalid_rejects {G : LabelledGraph.{u} (ZMod 3)}
    (hv : ¬ IsLocallyMod3Valid G) :
    IsRejectingRun localMod3Machine (syncRun localMod3Machine G) := by
  have hbeta : 2 ≤ localMod3Machine.beta := le_refl 2
  have hex_err : ∃ v₀ : G.V, syncRun localMod3Machine G 1 v₀ = .err := by
    rw [isLocallyMod3Valid_iff] at hv
    by_cases h1 : ∀ u w, G.graph.Adj u w → G.label u ≠ G.label w
    · have h2 : ¬ ∀ v w₁ w₂ : G.V, G.graph.Adj v w₁ → G.graph.Adj v w₂ →
          G.label w₁ = G.label w₂ → w₁ = w₂ := fun h2 ↦ hv ⟨h1, h2⟩
      push Not at h2
      rcases h2 with ⟨v₀, w₁, w₂, ha₁, ha₂, hleq, hne⟩
      refine ⟨v₀, ?_⟩
      rw [syncRun_succ, syncRun_zero, localMod3Machine_init, localMod3Machine_delta_init]
      have hge : 2 ≤ (nbhdCount localMod3Machine G
          (syncRun localMod3Machine G 0) v₀ (.init (G.label w₁))).val :=
        (nbhdCount_ge_two_iff _ hbeta G _ v₀ _).mpr
          ⟨w₁, w₂, hne, ha₁, ha₂, by rw [syncRun_zero, localMod3Machine_init],
            by rw [syncRun_zero, localMod3Machine_init, hleq]⟩
      have hcases : G.label w₁ = 0 ∨ G.label w₁ = 1 ∨ G.label w₁ = 2 := by
        generalize G.label w₁ = x; revert x; decide
      have hdisj : 0 < (nbhdCount localMod3Machine G
          (syncRun localMod3Machine G 0) v₀ (.init (G.label v₀))).val ∨
          2 ≤ (nbhdCount localMod3Machine G
            (syncRun localMod3Machine G 0) v₀ (.init 0)).val ∨
          2 ≤ (nbhdCount localMod3Machine G
            (syncRun localMod3Machine G 0) v₀ (.init 1)).val ∨
          2 ≤ (nbhdCount localMod3Machine G
            (syncRun localMod3Machine G 0) v₀ (.init 2)).val := by
        rcases hcases with h | h | h
        · rw [h] at hge; exact Or.inr (Or.inl hge)
        · rw [h] at hge; exact Or.inr (Or.inr (Or.inl hge))
        · rw [h] at hge; exact Or.inr (Or.inr (Or.inr hge))
      simp only [hdisj, ↓reduceIte]
    · push Not at h1
      rcases h1 with ⟨v₀, w, hadj, heq⟩
      refine ⟨v₀, ?_⟩
      rw [syncRun_succ, syncRun_zero, localMod3Machine_init, localMod3Machine_delta_init]
      have hpos : 0 < (nbhdCount localMod3Machine G
          (syncRun localMod3Machine G 0) v₀ (.init (G.label v₀))).val :=
        (nbhdCount_pos_iff _ G _ v₀ _).mpr
          ⟨w, hadj, by rw [syncRun_zero, localMod3Machine_init, heq]⟩
      simp only [hpos, true_or, ↓reduceIte]
  rcases hex_err with ⟨v₀, hv₀⟩
  have hnot_init : ∀ t ≥ 1, ∀ v n, syncRun localMod3Machine G t v ≠ .init n := by
    intro t ht v n
    cases t with
    | zero => omega
    | succ k =>
      rw [syncRun_succ]
      cases syncRun localMod3Machine G k v with
      | init m => rw [localMod3Machine_delta_init]; split_ifs <;> simp
      | ok => rw [localMod3Machine_delta_ok]; split_ifs <;> simp
      | err => rw [localMod3Machine_delta_err]; simp
  have herr_stay : ∀ v t, syncRun localMod3Machine G t v = .err →
      ∀ j ≥ t, syncRun localMod3Machine G j v = .err := by
    intro v t ht j hjt
    induction j, hjt using Nat.le_induction with
    | base => exact ht
    | succ k _ ih => rw [syncRun_succ, ih, localMod3Machine_delta_err]
  have herr_step : ∀ {u w : G.V} {t : ℕ}, 1 ≤ t → G.graph.Adj u w →
      syncRun localMod3Machine G t w = .err →
      syncRun localMod3Machine G (t + 1) u = .err := by
    intro u w t ht hadj htw
    have hpos : 0 < (nbhdCount localMod3Machine G
        (syncRun localMod3Machine G t) u LocalMod3State.err).val :=
      (nbhdCount_pos_iff _ G _ u LocalMod3State.err).mpr ⟨w, hadj, htw⟩
    rw [syncRun_succ]
    cases hu : syncRun localMod3Machine G t u with
    | init n => exact (hnot_init t ht u n hu).elim
    | err => rw [localMod3Machine_delta_err]
    | ok => rw [localMod3Machine_delta_ok]; simp only [hpos, ↓reduceIte]
  have hwalk : ∀ {a b : G.V} (p : G.graph.Walk a b),
      syncRun localMod3Machine G 1 b = .err →
      syncRun localMod3Machine G (1 + p.length) a = .err := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy p' ih =>
      intro hz
      rw [SimpleGraph.Walk.length_cons, ← Nat.add_assoc]
      exact herr_step (by omega) hxy (ih hz)
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  have hreach : ∀ v : G.V, ∃ t, ∀ j ≥ t, syncRun localMod3Machine G j v = .err := by
    intro v
    obtain ⟨p⟩ := G.connected v v₀
    exact ⟨1 + p.length, fun j hj ↦ herr_stay v (1 + p.length) (hwalk p hv₀) j hj⟩
  let I := Finset.univ.sup fun v : G.V ↦ (hreach v).choose
  rw [isRejectingRun_iff]
  refine ⟨I, fun j hj v ↦ ?_⟩
  exact (hreach v).choose_spec j
    (le_trans (Finset.le_sup (f := fun v ↦ (hreach v).choose) (Finset.mem_univ v)) hj)

/-- `DA$f` distributed automaton checking `IsLocallyMod3Valid`. -/
def localMod3CountAut : DistributedAutomaton.{u} (ZMod 3) where
  Q := ULift.{u} LocalMod3State
  machine := localMod3Machine.uliftQ.{0, u, 0}
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G _
    rw [syncRun_eq_inducedRun, DistributedMachine.uliftQ_isAcceptingRun_iff,
      DistributedMachine.uliftQ_isRejectingRun_iff, ← syncRun_eq_inducedRun]
    by_cases hv : IsLocallyMod3Valid G
    · exact Or.inl (localMod3Machine_valid_accepts hv)
    · exact Or.inr (localMod3Machine_invalid_rejects hv)

theorem localMod3CountAut_spec :
    localMod3CountAut.{u}.InClass ⟨.count, .stable, .sync, .weak⟩ ∧
    localMod3CountAut.{u}.language = { G | IsLocallyMod3Valid G } := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    dsimp only [localMod3CountAut]
    rw [DistributedMachine.uliftQ_matchesClass_iff, machineMatchesClass_iff,
      machineMatchesDet_count_iff]
    exact ⟨⟨by change 1 < 2; omega, machineMatchesAcc_stable _⟩, rfl⟩
  · ext G
    rw [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.accepts_iff]
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, localMod3CountAut]
    constructor
    · intro h
      have hacc : IsAcceptingRun localMod3Machine (syncRun localMod3Machine G) := by
        rw [syncRun_eq_inducedRun]
        exact (DistributedMachine.uliftQ_isAcceptingRun_iff localMod3Machine G _).mp
          (h (syncSchedule G) (syncSchedule_mem_fair .weak G))
      by_contra hnv
      exact not_acceptingRun_and_rejectingRun localMod3Machine hacc
        (localMod3Machine_invalid_rejects hnv)
    · intro hv σ hσ
      rw [sync_fair_eq_syncSchedule .weak G hσ, DistributedMachine.uliftQ_isAcceptingRun_iff,
        ← syncRun_eq_inducedRun]
      exact localMod3Machine_valid_accepts hv

end Papers.arxiv_2504_07339

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Qudit Circuits, Phase Gadgets, and Linear-Phase Tracking (`arXiv:2504.12710`)

Layered parallel qudit quantum circuits, exact 3-layer circuit adjoints, clean-ancilla
implementation semantics, qudit phase gadgets `P_{α,s,t}`, projective string representatives
`𝒜_{n,i}`, and the compositional linear-phase wire-state tracker `Tracks`.

## Main definitions
* `QuditGate`, `QuditLayer`, `QuditCircuit`: layered parallel circuit model with `depth`, `size`,
  `sumCount`, `singleCount`, `eval`, `adjoint`, `sumInv`, and `mapWires`.
* `ImplementsUnitaryOnData`, `PreparesStateOnData`: clean-ancilla circuit semantics.
* `phaseGadget`, `IsProjRep`, `projReps`, `projRepsAt`: qudit phase gadgets and projective sets.
* `initWireState`, `Tracks`: compositional linear-phase tracker for reversible-plus-diagonal
  circuits.
-/

public section

namespace Papers.arxiv_2504_12710

open scoped Matrix
open Matrix

/-! ### 1. Elementary gates and layered parallel qudit quantum circuits -/

/-- Elementary qudit quantum gate on `N` wires: either an arbitrary single-qudit unitary `U ∈ U(d)`
or a two-qudit `SUM_d` gate. -/
inductive QuditGate (d N : ℕ) [NeZero d] where
  | single (w : Fin N) (U : Matrix.unitaryGroup (ZMod d) ℂ)
  | sum (ctrl tgt : Fin N) (hne : ctrl ≠ tgt)

namespace QuditGate

/-- Wire support of an elementary qudit gate. -/
def support {d N : ℕ} [NeZero d] : QuditGate d N → Finset (Fin N)
  | single w _ => {w}
  | sum ctrl tgt _ => {ctrl, tgt}

@[simp]
theorem support_single {d N : ℕ} [NeZero d] (w : Fin N) (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    (QuditGate.single w U).support = {w} := by rfl

@[simp]
theorem support_sum {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    (QuditGate.sum (d := d) ctrl tgt hne).support = {ctrl, tgt} := by rfl

/-- Unitary matrix semantics of a `QuditGate`. -/
noncomputable def eval {d N : ℕ} [NeZero d] :
    QuditGate d N → Matrix.unitaryGroup (Fin N → ZMod d) ℂ
  | single w U => placeSingle w U
  | sum ctrl tgt hne => sumGateMat ctrl tgt hne

@[simp]
theorem eval_single {d N : ℕ} [NeZero d] (w : Fin N) (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    (QuditGate.single w U).eval = placeSingle w U := by rfl

@[simp]
theorem eval_sum {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    (QuditGate.sum (d := d) ctrl tgt hne).eval = sumGateMat ctrl tgt hne := by rfl

/-- Whether a gate is a `SUM_d` gate. -/
def isSum {d N : ℕ} [NeZero d] : QuditGate d N → Bool
  | single _ _ => false
  | sum _ _ _ => true

@[simp]
theorem isSum_single {d N : ℕ} [NeZero d] (w : Fin N) (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    (QuditGate.single w U).isSum = false := by rfl

@[simp]
theorem isSum_sum {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    (QuditGate.sum (d := d) ctrl tgt hne).isSum = true := by rfl

/-- Whether a gate is either `SUM_d` or an `R_{d,z}` gate (the gate set of Lemma 2). -/
def IsPhaseGadgetGate {d N : ℕ} [NeZero d] : QuditGate d N → Prop
  | single _ U => ∃ θ : ZMod d → ℝ, U = rzGate θ
  | sum _ _ _ => True

/-- Whether a gate respects the adjacency relation of a connectivity graph `G`. -/
def IsNearestNeighbor {d N : ℕ} [NeZero d] (G : SimpleGraph (Fin N)) : QuditGate d N → Prop
  | single _ _ => True
  | sum ctrl tgt _ => G.Adj ctrl tgt

@[simp]
theorem isNearestNeighbor_single {d N : ℕ} [NeZero d] (G : SimpleGraph (Fin N)) (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    IsNearestNeighbor G (QuditGate.single w U) := trivial

@[simp]
theorem isNearestNeighbor_sum {d N : ℕ} [NeZero d] (G : SimpleGraph (Fin N))
    (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    IsNearestNeighbor G (QuditGate.sum (d := d) ctrl tgt hne) ↔ G.Adj ctrl tgt := Iff.rfl

/-- Embed a gate from `M` wires into `N` wires via an injection `f : Fin M ↪ Fin N`. -/
def mapWires {d M N : ℕ} [NeZero d] (f : Fin M ↪ Fin N) : QuditGate d M → QuditGate d N
  | single w U => single (f w) U
  | sum ctrl tgt hne => sum (f ctrl) (f tgt) (fun h ↦ hne (f.injective h))

@[simp]
theorem support_mapWires {d M N : ℕ} [NeZero d] (f : Fin M ↪ Fin N) (g : QuditGate d M) :
    (g.mapWires f).support = g.support.map f := by
  cases g with
  | single w U => simp [mapWires]
  | sum c t hne =>
    ext i
    simp [mapWires]

/-- Any two gates with disjoint wire supports commute. -/
theorem eval_comm_of_disjoint {d N : ℕ} [NeZero d] {g₁ g₂ : QuditGate d N}
    (hdisj : Disjoint g₁.support g₂.support) :
    g₁.eval * g₂.eval = g₂.eval * g₁.eval := by
  have hket : ∀ x : Fin N → ZMod d,
      Cslib.Quantum.unitaryEquiv (g₁.eval * g₂.eval) (Cslib.Quantum.ket x) =
      Cslib.Quantum.unitaryEquiv (g₂.eval * g₁.eval) (Cslib.Quantum.ket x) := by
    intro x
    cases g₁ with
    | single w₁ U₁ =>
      cases g₂ with
      | single w₂ U₂ =>
        have hne : w₁ ≠ w₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : w₁ ∈ (QuditGate.single w₁ U₁).support)
            (by simp [h])
        simp only [eval_single, Cslib.Quantum.unitaryEquiv_mul, unitaryEquiv_placeSingle_ket,
          map_sum, map_smul, Function.update_of_ne hne, Function.update_of_ne hne.symm,
          Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [smul_smul, smul_smul, mul_comm, Function.update_comm hne]
      | sum c₂ t₂ hc₂ =>
        have hw1c : w₁ ≠ c₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : w₁ ∈ (QuditGate.single w₁ U₁).support)
            (by simp [h])
        have hw1t : w₁ ≠ t₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : w₁ ∈ (QuditGate.single w₁ U₁).support)
            (by simp [h])
        simp only [eval_single, eval_sum, Cslib.Quantum.unitaryEquiv_mul,
          unitaryEquiv_placeSingle_ket, unitaryEquiv_sumGateMat_ket, map_sum, map_smul,
          Function.update_of_ne hw1t, Function.update_of_ne hw1c.symm,
          Function.update_of_ne hw1t.symm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Function.update_comm hw1t]
    | sum c₁ t₁ hc₁ =>
      cases g₂ with
      | single w₂ U₂ =>
        have hcw2 : c₁ ≠ w₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : c₁ ∈ (QuditGate.sum (d := d) c₁ t₁ hc₁).support)
            (by simp [h])
        have htw2 : t₁ ≠ w₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : t₁ ∈ (QuditGate.sum (d := d) c₁ t₁ hc₁).support)
            (by simp [h])
        simp only [eval_single, eval_sum, Cslib.Quantum.unitaryEquiv_mul,
          unitaryEquiv_placeSingle_ket, unitaryEquiv_sumGateMat_ket, map_sum, map_smul,
          Function.update_of_ne htw2.symm, Function.update_of_ne hcw2,
          Function.update_of_ne htw2]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Function.update_comm htw2]
      | sum c₂ t₂ hc₂ =>
        have hc1c2 : c₁ ≠ c₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : c₁ ∈ (QuditGate.sum (d := d) c₁ t₁ hc₁).support)
            (by simp [h])
        have hc1t2 : c₁ ≠ t₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : c₁ ∈ (QuditGate.sum (d := d) c₁ t₁ hc₁).support)
            (by simp [h])
        have ht1c2 : t₁ ≠ c₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : t₁ ∈ (QuditGate.sum (d := d) c₁ t₁ hc₁).support)
            (by simp [h])
        have ht1t2 : t₁ ≠ t₂ := fun h ↦
          Finset.disjoint_left.mp hdisj (by simp : t₁ ∈ (QuditGate.sum (d := d) c₁ t₁ hc₁).support)
            (by simp [h])
        simp only [eval_sum, Cslib.Quantum.unitaryEquiv_mul, unitaryEquiv_sumGateMat_ket,
          Function.update_of_ne hc1t2, Function.update_of_ne ht1t2,
          Function.update_of_ne ht1c2.symm, Function.update_of_ne ht1t2.symm]
        rw [Function.update_comm ht1t2]
  ext y x
  have h1 := congr_arg (fun v : QuditState d N ↦ v.ofLp y) (hket x)
  simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using h1

end QuditGate

/-- A single parallel layer of qudit gates with pairwise disjoint wire supports. -/
structure QuditLayer (d N : ℕ) [NeZero d] where
  /-- Gates applied in parallel during this layer. -/
  gates : List (QuditGate d N)
  /-- All gates in the layer act on pairwise disjoint wires. -/
  disjoint : gates.Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support

namespace QuditLayer

/-- Empty parallel layer. -/
def empty {d N : ℕ} [NeZero d] : QuditLayer d N := ⟨[], List.Pairwise.nil⟩

/-- Singleton layer containing one gate. -/
def singleton {d N : ℕ} [NeZero d] (g : QuditGate d N) : QuditLayer d N :=
  ⟨[g], List.pairwise_singleton _ _⟩

/-- Unitary matrix of a parallel layer (head applied first). -/
noncomputable def eval {d N : ℕ} [NeZero d] (L : QuditLayer d N) :
    Matrix.unitaryGroup (Fin N → ZMod d) ℂ :=
  L.gates.foldl (fun acc g ↦ g.eval * acc) 1

private theorem foldl_gate_mul_shift {d N : ℕ} [NeZero d] (gs : List (QuditGate d N))
    (acc : Matrix.unitaryGroup (Fin N → ZMod d) ℂ) :
    gs.foldl (fun a x ↦ x.eval * a) acc = gs.foldl (fun a x ↦ x.eval * a) 1 * acc := by
  induction gs generalizing acc with
  | nil => simp
  | cons g' gs' ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (g'.eval * acc), ih g'.eval, mul_assoc]

theorem eval_gates_cons {d N : ℕ} [NeZero d] (g : QuditGate d N) (gs : List (QuditGate d N))
    (h : (g :: gs).Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) :
    (QuditLayer.mk (g :: gs) h).eval =
      (QuditLayer.mk gs (List.pairwise_cons.mp h).2).eval * g.eval := by
  simp only [eval, List.foldl_cons, mul_one]
  exact foldl_gate_mul_shift gs g.eval

@[simp]
theorem eval_empty {d N : ℕ} [NeZero d] : (QuditLayer.empty (d := d) (N := N)).eval = 1 := by rfl

@[simp]
theorem eval_mk_nil {d N : ℕ} [NeZero d] (h : ([] : List (QuditGate d N)).Pairwise
    fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) :
    (QuditLayer.mk [] h).eval = 1 := by rfl

@[simp]
theorem eval_singleton {d N : ℕ} [NeZero d] (g : QuditGate d N) :
    (QuditLayer.singleton g).eval = g.eval := by
  simp [QuditLayer.singleton, eval]

@[simp]
theorem gates_singleton {d N : ℕ} [NeZero d] (g : QuditGate d N) :
    (QuditLayer.singleton g).gates = [g] := by rfl

/-- Total wire support of a layer. -/
def support {d N : ℕ} [NeZero d] (L : QuditLayer d N) : Finset (Fin N) :=
  L.gates.foldr (fun g s ↦ g.support ∪ s) ∅

/-- Embed a layer from `M` wires into `N` wires via an injection `f : Fin M ↪ Fin N`. -/
def mapWires {d M N : ℕ} [NeZero d] (f : Fin M ↪ Fin N) (L : QuditLayer d M) : QuditLayer d N where
  gates := L.gates.map (QuditGate.mapWires f)
  disjoint := by
    rw [List.pairwise_map]
    exact L.disjoint.imp fun h ↦ by
      simp only [QuditGate.support_mapWires, Finset.disjoint_map]
      exact h

/-- Number of `SUM_d` gates in a layer. -/
def sumCount {d N : ℕ} [NeZero d] (L : QuditLayer d N) : ℕ :=
  (L.gates.filter fun g ↦ g.isSum).length

theorem sumCount_eq {d N : ℕ} [NeZero d] (L : QuditLayer d N) :
    L.sumCount = (L.gates.filter fun g ↦ g.isSum).length := by rfl

/-- Number of single-qudit gates in a layer. -/
def singleCount {d N : ℕ} [NeZero d] (L : QuditLayer d N) : ℕ :=
  (L.gates.filter fun g ↦ !g.isSum).length

@[simp]
theorem sumCount_singleton_sum {d N : ℕ} [NeZero d] (c t : Fin N) (h : c ≠ t) :
    (QuditLayer.singleton (QuditGate.sum (d := d) c t h)).sumCount = 1 := by
  simp [sumCount, singleton, QuditGate.isSum]

@[simp]
theorem sumCount_singleton_single {d N : ℕ} [NeZero d] (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    (QuditLayer.singleton (QuditGate.single w U)).sumCount = 0 := by
  simp [sumCount, singleton, QuditGate.isSum]

@[simp]
theorem singleCount_singleton_sum {d N : ℕ} [NeZero d] (c t : Fin N) (h : c ≠ t) :
    (QuditLayer.singleton (QuditGate.sum (d := d) c t h)).singleCount = 0 := by
  simp [singleCount, singleton, QuditGate.isSum]

@[simp]
theorem singleCount_singleton_single {d N : ℕ} [NeZero d] (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    (QuditLayer.singleton (QuditGate.single w U)).singleCount = 1 := by
  simp [singleCount, singleton, QuditGate.isSum]

private theorem pairwise_filterMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → Option β}
    (hf : ∀ a₁ a₂, R a₁ a₂ → ∀ b₁, f a₁ = some b₁ → ∀ b₂, f a₂ = some b₂ → S b₁ b₂) :
    ∀ {l : List α}, l.Pairwise R → (l.filterMap f).Pairwise S
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    have h' := List.pairwise_cons.mp h
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa]
      exact pairwise_filterMap hf h'.2
    | some b =>
      simp only [List.filterMap_cons, hfa, List.pairwise_cons]
      refine ⟨?_, pairwise_filterMap hf h'.2⟩
      intro b' hb'
      rcases List.mem_filterMap.mp hb' with ⟨a', ha', hfa'⟩
      exact hf a a' (h'.1 a' ha') b hfa b' hfa'

private noncomputable def negCtrlOfGate {d N : ℕ} [NeZero d] :
    QuditGate d N → Option (QuditGate d N)
  | QuditGate.single _ _ => none
  | QuditGate.sum c _ _ => some (QuditGate.single c (quditNeg d))

/-- Pre- and post-negation layer used to invert all `SUM_d` gates in `L` simultaneously. -/
noncomputable def sumCtrlNegLayer {d N : ℕ} [NeZero d] (L : QuditLayer d N) : QuditLayer d N where
  gates := L.gates.filterMap negCtrlOfGate
  disjoint := by
    refine pairwise_filterMap ?_ L.disjoint
    intro g₁ g₂ hd a ha b hb
    cases g₁ with
    | single _ _ => simp [negCtrlOfGate] at ha
    | sum c₁ t₁ h₁ =>
      cases g₂ with
      | single _ _ => simp [negCtrlOfGate] at hb
      | sum c₂ t₂ h₂ =>
        simp only [negCtrlOfGate, Option.some.injEq] at ha hb
        subst ha; subst hb
        refine Finset.disjoint_of_subset_left ?_ (Finset.disjoint_of_subset_right ?_ hd) <;>
          simp [QuditGate.support]

/-- Core inverse layer: inverts every single-qudit gate and keeps every `SUM_d` gate. -/
noncomputable def invertCoreLayer {d N : ℕ} [NeZero d] (L : QuditLayer d N) : QuditLayer d N where
  gates := L.gates.map fun
    | QuditGate.single w U => QuditGate.single w U⁻¹
    | QuditGate.sum c t hne => QuditGate.sum c t hne
  disjoint := by
    rw [List.pairwise_map]
    refine L.disjoint.imp fun {g₁ g₂} h ↦ ?_
    cases g₁ <;> cases g₂ <;> simpa [QuditGate.support] using h

private theorem eval_comm_of_disjoint_list {d N : ℕ} [NeZero d] (g : QuditGate d N)
    (gs : List (QuditGate d N))
    (hdisj : ∀ g' ∈ gs, Disjoint g.support g'.support)
    (hpw : gs.Pairwise fun a b ↦ Disjoint a.support b.support) :
    g.eval * (QuditLayer.mk gs hpw).eval = (QuditLayer.mk gs hpw).eval * g.eval := by
  induction gs with
  | nil => simp [eval]
  | cons g' gs' ih =>
    rw [eval_gates_cons g' gs' hpw]
    have h1 : Disjoint g.support g'.support := hdisj g' List.mem_cons_self
    have h2 : ∀ x ∈ gs', Disjoint g.support x.support := fun x hx ↦
      hdisj x (List.mem_cons_of_mem _ hx)
    rw [← mul_assoc, ih h2 (List.pairwise_cons.mp hpw).2, mul_assoc,
      QuditGate.eval_comm_of_disjoint h1, ← mul_assoc]

/-- The 3-layer adjoint of a single layer evaluates to `L.eval⁻¹`. -/
theorem eval_adjoint_three_layers {d N : ℕ} [NeZero d] (L : QuditLayer d N) :
    L.sumCtrlNegLayer.eval * L.invertCoreLayer.eval * L.sumCtrlNegLayer.eval = L.eval⁻¹ := by
  rcases L with ⟨gs, hpw⟩
  induction gs with
  | nil => simp [sumCtrlNegLayer, invertCoreLayer, eval]
  | cons g gs ih =>
    have hpw' := List.pairwise_cons.mp hpw
    let L' : QuditLayer d N := ⟨gs, hpw'.2⟩
    have hL : (QuditLayer.mk (g :: gs) hpw).eval = L'.eval * g.eval :=
      eval_gates_cons g gs hpw
    have hcore : (QuditLayer.mk (g :: gs) hpw).invertCoreLayer.eval =
        L'.invertCoreLayer.eval * (match g with
          | QuditGate.single w U => QuditGate.single w U⁻¹
          | QuditGate.sum c t hne => QuditGate.sum c t hne).eval :=
      eval_gates_cons _ _ _
    have hdisj_g_L' : ∀ x ∈ gs, Disjoint g.support x.support := hpw'.1
    have hdisj_neg : ∀ x ∈ L'.sumCtrlNegLayer.gates, Disjoint g.support x.support := by
      intro x hx
      simp only [sumCtrlNegLayer, List.mem_filterMap] at hx
      rcases hx with ⟨y, hy, hxy⟩
      cases y with
      | single _ _ => simp [negCtrlOfGate] at hxy
      | sum c t hne =>
        simp only [negCtrlOfGate, Option.some.injEq] at hxy
        subst hxy
        exact Finset.disjoint_of_subset_right (by simp) (hdisj_g_L' _ hy)
    have hdisj_core : ∀ x ∈ L'.invertCoreLayer.gates, Disjoint g.support x.support := by
      intro x hx
      simp only [invertCoreLayer, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      cases y <;> simpa [QuditGate.support] using hdisj_g_L' _ hy
    cases g with
    | single w U =>
      have hneg : (QuditLayer.mk (QuditGate.single w U :: gs) hpw).sumCtrlNegLayer =
          L'.sumCtrlNegLayer := rfl
      rw [hL, hneg, hcore, _root_.mul_inv_rev]
      have hcomm1 : (QuditGate.single w U⁻¹).eval * L'.sumCtrlNegLayer.eval =
          L'.sumCtrlNegLayer.eval * (QuditGate.single w U⁻¹).eval := by
        apply eval_comm_of_disjoint_list
        intro x hx
        simpa [QuditGate.support] using hdisj_neg x hx
      have hcomm2 : (QuditGate.single w U).eval * L'.eval =
          L'.eval * (QuditGate.single w U).eval :=
        eval_comm_of_disjoint_list _ _ hdisj_g_L' hpw'.2
      have hinv : (QuditGate.single w U⁻¹).eval = (QuditGate.single w U).eval⁻¹ := by
        simp [placeSingle_inv]
      have hstep : L'.sumCtrlNegLayer.eval * (L'.invertCoreLayer.eval *
          (QuditGate.single w U⁻¹).eval) * L'.sumCtrlNegLayer.eval =
          (L'.sumCtrlNegLayer.eval * L'.invertCoreLayer.eval * L'.sumCtrlNegLayer.eval) *
            (QuditGate.single w U⁻¹).eval := by
        rw [mul_assoc L'.sumCtrlNegLayer.eval, mul_assoc L'.invertCoreLayer.eval, hcomm1]
        simp only [mul_assoc]
      rw [hstep, ih hpw'.2, hinv, ← _root_.mul_inv_rev, hcomm2, _root_.mul_inv_rev]
    | sum c t hne =>
      let gNeg : QuditGate d N := QuditGate.single c (quditNeg d)
      let gSum : QuditGate d N := QuditGate.sum c t hne
      have hneg : (QuditLayer.mk (gSum :: gs) hpw).sumCtrlNegLayer.eval =
          L'.sumCtrlNegLayer.eval * gNeg.eval := eval_gates_cons gNeg _ _
      rw [hL, hneg, hcore, _root_.mul_inv_rev]
      have hcomm_neg_core : gNeg.eval * L'.invertCoreLayer.eval =
          L'.invertCoreLayer.eval * gNeg.eval := by
        apply eval_comm_of_disjoint_list
        intro x hx
        exact Finset.disjoint_of_subset_left (by simp [gNeg]) (hdisj_core x hx)
      have hcomm_sum_negL : gSum.eval * L'.sumCtrlNegLayer.eval =
          L'.sumCtrlNegLayer.eval * gSum.eval :=
        eval_comm_of_disjoint_list gSum _ hdisj_neg _
      have hcomm_neg_negL : gNeg.eval * L'.sumCtrlNegLayer.eval =
          L'.sumCtrlNegLayer.eval * gNeg.eval := by
        apply eval_comm_of_disjoint_list
        intro x hx
        exact Finset.disjoint_of_subset_left (by simp [gNeg]) (hdisj_neg x hx)
      have htri : gNeg.eval * gSum.eval * gNeg.eval = gSum.eval⁻¹ := by
        simpa [gNeg, gSum] using placeSingle_quditNeg_mul_sum_mul_quditNeg (d := d) c t hne
      have hcomm_g_L' : gSum.eval * L'.eval = L'.eval * gSum.eval :=
        eval_comm_of_disjoint_list gSum _ hdisj_g_L' hpw'.2
      have hrearr : L'.sumCtrlNegLayer.eval * gNeg.eval * (L'.invertCoreLayer.eval * gSum.eval) *
          (L'.sumCtrlNegLayer.eval * gNeg.eval) =
          (L'.sumCtrlNegLayer.eval * L'.invertCoreLayer.eval * L'.sumCtrlNegLayer.eval) *
            (gNeg.eval * gSum.eval * gNeg.eval) := by
        calc
          L'.sumCtrlNegLayer.eval * gNeg.eval * (L'.invertCoreLayer.eval * gSum.eval) *
              (L'.sumCtrlNegLayer.eval * gNeg.eval)
              = L'.sumCtrlNegLayer.eval * (gNeg.eval * L'.invertCoreLayer.eval) *
                (gSum.eval * L'.sumCtrlNegLayer.eval) * gNeg.eval := by
                  simp only [mul_assoc]
          _ = L'.sumCtrlNegLayer.eval * (L'.invertCoreLayer.eval * gNeg.eval) *
                (L'.sumCtrlNegLayer.eval * gSum.eval) * gNeg.eval := by
                  rw [hcomm_neg_core, hcomm_sum_negL]
          _ = L'.sumCtrlNegLayer.eval * L'.invertCoreLayer.eval *
                (gNeg.eval * L'.sumCtrlNegLayer.eval) * gSum.eval * gNeg.eval := by
                  simp only [mul_assoc]
          _ = L'.sumCtrlNegLayer.eval * L'.invertCoreLayer.eval *
                (L'.sumCtrlNegLayer.eval * gNeg.eval) * gSum.eval * gNeg.eval := by
                  rw [hcomm_neg_negL]
          _ = (L'.sumCtrlNegLayer.eval * L'.invertCoreLayer.eval * L'.sumCtrlNegLayer.eval) *
                (gNeg.eval * gSum.eval * gNeg.eval) := by
                  simp only [mul_assoc]
      rw [hrearr, ih hpw'.2, htri, ← _root_.mul_inv_rev, hcomm_g_L', _root_.mul_inv_rev]

end QuditLayer

/-- A layered parallel qudit quantum circuit on `N` wires. -/
abbrev QuditCircuit (d N : ℕ) [NeZero d] : Type := List (QuditLayer d N)

namespace QuditCircuit

/-- Circuit depth (number of parallel layers). -/
def depth {d N : ℕ} [NeZero d] (C : QuditCircuit d N) : ℕ := C.length

/-- Total gate count (size) of a circuit. -/
def size {d N : ℕ} [NeZero d] (C : QuditCircuit d N) : ℕ :=
  (C.map fun L ↦ L.gates.length).sum

/-- Total number of `SUM_d` gates in a circuit. -/
def sumCount {d N : ℕ} [NeZero d] (C : QuditCircuit d N) : ℕ :=
  (C.map QuditLayer.sumCount).sum

/-- Total number of single-qudit gates in a circuit. -/
def singleCount {d N : ℕ} [NeZero d] (C : QuditCircuit d N) : ℕ :=
  (C.map QuditLayer.singleCount).sum

/-- Unitary matrix semantics of a layered circuit (head layer applied first). -/
noncomputable def eval {d N : ℕ} [NeZero d] (C : QuditCircuit d N) :
    Matrix.unitaryGroup (Fin N → ZMod d) ℂ :=
  C.foldl (fun acc L ↦ L.eval * acc) 1

private theorem foldl_layer_mul_shift {d N : ℕ} [NeZero d] (C : QuditCircuit d N)
    (acc : Matrix.unitaryGroup (Fin N → ZMod d) ℂ) :
    C.foldl (fun a x ↦ x.eval * a) acc = C.foldl (fun a x ↦ x.eval * a) 1 * acc := by
  induction C generalizing acc with
  | nil => simp
  | cons L' C' ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (L'.eval * acc), ih L'.eval, mul_assoc]

@[simp]
theorem eval_nil {d N : ℕ} [NeZero d] : eval ([] : QuditCircuit d N) = 1 := by rfl

theorem eval_cons {d N : ℕ} [NeZero d] (L : QuditLayer d N) (C : QuditCircuit d N) :
    eval (L :: C) = eval C * L.eval := by
  simp only [eval, List.foldl_cons, mul_one]
  exact foldl_layer_mul_shift C L.eval

@[simp]
theorem eval_append {d N : ℕ} [NeZero d] (C₁ C₂ : QuditCircuit d N) :
    eval (C₁ ++ C₂) = eval C₂ * eval C₁ := by
  induction C₁ with
  | nil => simp
  | cons L C ih =>
    simp only [List.cons_append, eval_cons, ih, mul_assoc]

@[simp]
theorem depth_nil {d N : ℕ} [NeZero d] : depth ([] : QuditCircuit d N) = 0 := by rfl

theorem depth_eq_length {d N : ℕ} [NeZero d] (C : QuditCircuit d N) : depth C = C.length := by rfl

@[simp]
theorem depth_cons {d N : ℕ} [NeZero d] (L : QuditLayer d N) (C : QuditCircuit d N) :
    depth (L :: C) = depth C + 1 := by rfl

@[simp]
theorem depth_append {d N : ℕ} [NeZero d] (C₁ C₂ : QuditCircuit d N) :
    depth (C₁ ++ C₂) = depth C₁ + depth C₂ := by
  exact List.length_append

@[simp]
theorem size_nil {d N : ℕ} [NeZero d] : size ([] : QuditCircuit d N) = 0 := by rfl

@[simp]
theorem size_cons {d N : ℕ} [NeZero d] (L : QuditLayer d N) (C : QuditCircuit d N) :
    size (L :: C) = L.gates.length + size C := by
  simp [size]

@[simp]
theorem size_append {d N : ℕ} [NeZero d] (C₁ C₂ : QuditCircuit d N) :
    size (C₁ ++ C₂) = size C₁ + size C₂ := by
  simp [size]

@[simp]
theorem sumCount_nil {d N : ℕ} [NeZero d] : sumCount ([] : QuditCircuit d N) = 0 := by rfl

@[simp]
theorem sumCount_cons {d N : ℕ} [NeZero d] (L : QuditLayer d N) (C : QuditCircuit d N) :
    sumCount (L :: C) = L.sumCount + sumCount C := by
  simp [sumCount]

@[simp]
theorem sumCount_append {d N : ℕ} [NeZero d] (C₁ C₂ : QuditCircuit d N) :
    sumCount (C₁ ++ C₂) = sumCount C₁ + sumCount C₂ := by
  simp [sumCount]

@[simp]
theorem singleCount_nil {d N : ℕ} [NeZero d] : singleCount ([] : QuditCircuit d N) = 0 := by rfl

@[simp]
theorem singleCount_cons {d N : ℕ} [NeZero d] (L : QuditLayer d N) (C : QuditCircuit d N) :
    singleCount (L :: C) = L.singleCount + singleCount C := by
  simp [singleCount]

@[simp]
theorem singleCount_append {d N : ℕ} [NeZero d] (C₁ C₂ : QuditCircuit d N) :
    singleCount (C₁ ++ C₂) = singleCount C₁ + singleCount C₂ := by
  simp [singleCount]

/-- Single-gate circuit of depth 1 and size 1. -/
def ofGate {d N : ℕ} [NeZero d] (g : QuditGate d N) : QuditCircuit d N :=
  [QuditLayer.singleton g]

theorem ofGate_eq {d N : ℕ} [NeZero d] (g : QuditGate d N) :
    ofGate g = [QuditLayer.singleton g] := by rfl

@[simp]
theorem depth_ofGate {d N : ℕ} [NeZero d] (g : QuditGate d N) : depth (ofGate g) = 1 := by rfl

@[simp]
theorem size_ofGate {d N : ℕ} [NeZero d] (g : QuditGate d N) : size (ofGate g) = 1 := by
  simp [ofGate]

@[simp]
theorem sumCount_ofGate_sum {d N : ℕ} [NeZero d] (c t : Fin N) (h : c ≠ t) :
    sumCount (ofGate (QuditGate.sum (d := d) c t h)) = 1 := by
  simp [ofGate]

@[simp]
theorem sumCount_ofGate_single {d N : ℕ} [NeZero d] (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    sumCount (ofGate (QuditGate.single w U)) = 0 := by
  simp [ofGate]

@[simp]
theorem singleCount_ofGate_sum {d N : ℕ} [NeZero d] (c t : Fin N) (h : c ≠ t) :
    singleCount (ofGate (QuditGate.sum (d := d) c t h)) = 0 := by
  simp [ofGate]

@[simp]
theorem singleCount_ofGate_single {d N : ℕ} [NeZero d] (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    singleCount (ofGate (QuditGate.single w U)) = 1 := by
  simp [ofGate]

@[simp]
theorem eval_ofGate {d N : ℕ} [NeZero d] (g : QuditGate d N) :
    eval (ofGate g) = g.eval := by
  simp [ofGate, eval_cons]

/-- Sequential circuit built from a list of gates (one gate per layer). -/
def ofGates {d N : ℕ} [NeZero d] (gs : List (QuditGate d N)) : QuditCircuit d N :=
  gs.map QuditLayer.singleton

@[simp]
theorem ofGates_nil {d N : ℕ} [NeZero d] :
    ofGates ([] : List (QuditGate d N)) = [] := by rfl

theorem ofGates_singleton {d N : ℕ} [NeZero d] (g : QuditGate d N) :
    ofGates [g] = ofGate g := by rfl

@[simp]
theorem ofGates_cons {d N : ℕ} [NeZero d] (g : QuditGate d N) (gs : List (QuditGate d N)) :
    ofGates (g :: gs) = QuditLayer.singleton g :: ofGates gs := by rfl

@[simp]
theorem ofGates_append {d N : ℕ} [NeZero d] (gs₁ gs₂ : List (QuditGate d N)) :
    ofGates (gs₁ ++ gs₂) = ofGates gs₁ ++ ofGates gs₂ := by
  simp [ofGates]

@[simp]
theorem depth_ofGates {d N : ℕ} [NeZero d] (gs : List (QuditGate d N)) :
    depth (ofGates gs) = gs.length := by
  simp [ofGates, depth]

@[simp]
theorem size_ofGates {d N : ℕ} [NeZero d] (gs : List (QuditGate d N)) :
    size (ofGates gs) = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp [QuditLayer.singleton, ih]; omega

/-- Predicate that every gate in a circuit satisfies `P`. -/
def AllGates {d N : ℕ} [NeZero d] (P : QuditGate d N → Prop) (C : QuditCircuit d N) : Prop :=
  ∀ L ∈ C, ∀ g ∈ L.gates, P g

theorem allGates_iff {d N : ℕ} [NeZero d] (P : QuditGate d N → Prop) (C : QuditCircuit d N) :
    AllGates P C ↔ ∀ L ∈ C, ∀ g ∈ L.gates, P g := Iff.rfl

theorem allGates_nil {d N : ℕ} [NeZero d] (P : QuditGate d N → Prop) :
    AllGates P ([] : QuditCircuit d N) := by
  intro L hL; simp at hL

theorem allGates_ofGate {d N : ℕ} [NeZero d] {P : QuditGate d N → Prop} {g : QuditGate d N} :
    AllGates P (ofGate g) ↔ P g := by
  simp [AllGates, ofGate, QuditLayer.singleton]

theorem allGates_append {d N : ℕ} [NeZero d] {P : QuditGate d N → Prop}
    {C₁ C₂ : QuditCircuit d N} (h₁ : AllGates P C₁) (h₂ : AllGates P C₂) :
    AllGates P (C₁ ++ C₂) := by
  intro L hL g hg
  rcases List.mem_append.mp hL with h1 | h2
  · exact h₁ L h1 g hg
  · exact h₂ L h2 g hg

/-- Embed a circuit on `M` wires into `N` wires via an injection `f : Fin M ↪ Fin N`. -/
def mapWires {d M N : ℕ} [NeZero d] (f : Fin M ↪ Fin N) (C : QuditCircuit d M) :
    QuditCircuit d N :=
  C.map (QuditLayer.mapWires f)

@[simp]
theorem depth_mapWires {d M N : ℕ} [NeZero d] (f : Fin M ↪ Fin N) (C : QuditCircuit d M) :
    depth (mapWires f C) = depth C := by
  exact List.length_map _

@[simp]
theorem size_mapWires {d M N : ℕ} [NeZero d] (f : Fin M ↪ Fin N) (C : QuditCircuit d M) :
    size (mapWires f C) = size C := by
  simp [size, mapWires, QuditLayer.mapWires, Function.comp_def]

/-- Exact adjoint circuit using only `single` and `sum` gates (at most `3 * depth C` layers). -/
noncomputable def adjoint {d N : ℕ} [NeZero d] : QuditCircuit d N → QuditCircuit d N
  | [] => []
  | L :: C =>
    adjoint C ++ [L.sumCtrlNegLayer, L.invertCoreLayer, L.sumCtrlNegLayer]

theorem eval_adjoint {d N : ℕ} [NeZero d] (C : QuditCircuit d N) :
    eval (adjoint C) = (eval C)⁻¹ := by
  induction C with
  | nil => simp [adjoint]
  | cons L C ih =>
    rw [adjoint, eval_append, eval_cons L C, ih, _root_.mul_inv_rev]
    have h3 : eval [L.sumCtrlNegLayer, L.invertCoreLayer, L.sumCtrlNegLayer] =
        L.sumCtrlNegLayer.eval * L.invertCoreLayer.eval * L.sumCtrlNegLayer.eval := by
      simp only [eval_cons, eval_nil, one_mul, mul_assoc]
    rw [h3, L.eval_adjoint_three_layers]

theorem sumCount_adjoint {d N : ℕ} [NeZero d] (C : QuditCircuit d N) :
    sumCount (adjoint C) = sumCount C := by
  induction C with
  | nil => simp [adjoint]
  | cons L C ih =>
    have hneg : L.sumCtrlNegLayer.sumCount = 0 := by
      simp only [QuditLayer.sumCount, QuditLayer.sumCtrlNegLayer, List.length_eq_zero_iff,
        List.filter_eq_nil_iff]
      intro g hg
      rcases List.mem_filterMap.mp hg with ⟨g', _, hopt⟩
      cases g' with
      | single _ _ => simp only [QuditLayer.negCtrlOfGate, reduceCtorEq] at hopt
      | sum _ _ _ =>
        simp only [QuditLayer.negCtrlOfGate, Option.some.injEq] at hopt
        subst hopt
        simp [QuditGate.isSum]
    have hcore : L.invertCoreLayer.sumCount = L.sumCount := by
      simp only [QuditLayer.sumCount, QuditLayer.invertCoreLayer, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun g _ ↦ ?_
      cases g <;> rfl
    simp only [adjoint, sumCount_append, sumCount_cons, sumCount_nil, ih, hneg, hcore]
    omega

theorem depth_adjoint {d N : ℕ} [NeZero d] (C : QuditCircuit d N) :
    depth (adjoint C) = 3 * depth C := by
  induction C with
  | nil => simp [adjoint]
  | cons L C ih =>
    simp only [adjoint, depth_append, depth_cons, depth_nil, ih]
    omega

theorem size_adjoint_le {d N : ℕ} [NeZero d] (C : QuditCircuit d N) :
    size (adjoint C) ≤ 3 * size C := by
  induction C with
  | nil => simp [adjoint]
  | cons L C ih =>
    have hcore : L.invertCoreLayer.gates.length = L.gates.length := List.length_map _
    have hneg : L.sumCtrlNegLayer.gates.length ≤ L.gates.length := List.length_filterMap_le _ _
    simp only [adjoint, size_append, size_cons, size_nil]
    omega

theorem allGates_adjoint_nearestNeighbor {d N : ℕ} [NeZero d] {G : SimpleGraph (Fin N)}
    {C : QuditCircuit d N} (hC : AllGates (QuditGate.IsNearestNeighbor G) C) :
    AllGates (QuditGate.IsNearestNeighbor G) (adjoint C) := by
  induction C with
  | nil => intro L hL; simp [adjoint] at hL
  | cons L C ih =>
    apply allGates_append
    · exact ih fun L' hL' ↦ hC L' (List.mem_cons_of_mem _ hL')
    · intro L' hL' g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL'
      rcases hL' with rfl | rfl | rfl
      · simp only [QuditLayer.sumCtrlNegLayer, List.mem_filterMap] at hg
        rcases hg with ⟨y, _, hy⟩
        cases y with
        | single _ _ => simp [QuditLayer.negCtrlOfGate] at hy
        | sum c _ _ =>
          simp only [QuditLayer.negCtrlOfGate, Option.some.injEq] at hy
          subst hy; trivial
      · simp only [QuditLayer.invertCoreLayer, List.mem_map] at hg
        rcases hg with ⟨y, hy, rfl⟩
        have hyG := hC L List.mem_cons_self y hy
        cases y with
        | single _ _ => trivial
        | sum _ _ _ => exact hyG
      · simp only [QuditLayer.sumCtrlNegLayer, List.mem_filterMap] at hg
        rcases hg with ⟨y, _, hy⟩
        cases y with
        | single _ _ => simp [QuditLayer.negCtrlOfGate] at hy
        | sum c _ _ =>
          simp only [QuditLayer.negCtrlOfGate, Option.some.injEq] at hy
          subst hy; trivial

/-- Depth-3 circuit implementing `SUM_{ctrl,tgt}⁻¹` using `N_d` and one `SUM_d` gate. -/
noncomputable def sumInv {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    QuditCircuit d N :=
  ofGates
    [QuditGate.single ctrl (quditNeg d),
     QuditGate.sum ctrl tgt hne,
     QuditGate.single ctrl (quditNeg d)]

theorem eval_sumInv {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    eval (sumInv (d := d) ctrl tgt hne) = (sumGateMat ctrl tgt hne)⁻¹ := by
  simp only [sumInv, ofGates, List.map, eval_cons, eval_nil, one_mul, QuditLayer.eval_singleton,
    QuditGate.eval_single, QuditGate.eval_sum]
  exact placeSingle_quditNeg_mul_sum_mul_quditNeg ctrl tgt hne

@[simp]
theorem depth_sumInv {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    depth (sumInv (d := d) ctrl tgt hne) = 3 := by
  simp [sumInv]

@[simp]
theorem size_sumInv {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    size (sumInv (d := d) ctrl tgt hne) = 3 := by
  simp [sumInv]

@[simp]
theorem sumCount_sumInv {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    sumCount (sumInv (d := d) ctrl tgt hne) = 1 := by
  simp [sumInv, ofGates]

theorem allGates_sumInv_nearestNeighbor {d N : ℕ} [NeZero d] {G : SimpleGraph (Fin N)}
    (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) (hadj : G.Adj ctrl tgt) :
    AllGates (QuditGate.IsNearestNeighbor G) (sumInv (d := d) ctrl tgt hne) := by
  intro L hL g hg
  simp only [sumInv, ofGates, List.map, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl <;>
    simp only [QuditLayer.gates_singleton, List.mem_singleton] at hg <;> subst hg
  · exact QuditGate.isNearestNeighbor_single _ _ _
  · exact hadj
  · exact QuditGate.isNearestNeighbor_single _ _ _

end QuditCircuit

/-! ### 2. Clean-ancilla semantics -/

/-- A circuit `C` on `n + m` qudits cleanly implements an `n`-qudit unitary `U` if
`C (ψ ⊗ |0^m⟩) = (U ψ) ⊗ |0^m⟩` for every `n`-qudit state `ψ`. -/
def ImplementsUnitaryOnData {d n m : ℕ} [NeZero d]
    (C : QuditCircuit d (n + m)) (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ) : Prop :=
  ∀ ψ : QuditState d n,
    Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C) (embedState (m := m) ψ) =
      embedState (m := m) (Cslib.Quantum.unitaryEquiv U ψ)

theorem implementsUnitaryOnData_iff {d n m : ℕ} [NeZero d]
    {C : QuditCircuit d (n + m)} {U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ} :
    ImplementsUnitaryOnData C U ↔
      ∀ ψ : QuditState d n,
        Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C) (embedState (m := m) ψ) =
          embedState (m := m) (Cslib.Quantum.unitaryEquiv U ψ) := Iff.rfl

/-- A circuit `C` on `n + m` qudits cleanly prepares an `n`-qudit state `ψ` if
`C |0^{n+m}⟩ = ψ ⊗ |0^m⟩`. -/
def PreparesStateOnData {d n m : ℕ} [NeZero d]
    (C : QuditCircuit d (n + m)) (ψ : QuditState d n) : Prop :=
  Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C) (Cslib.Quantum.ket (0 : Fin (n + m) → ZMod d)) =
    embedState (m := m) ψ

theorem preparesStateOnData_iff {d n m : ℕ} [NeZero d]
    {C : QuditCircuit d (n + m)} {ψ : QuditState d n} :
    PreparesStateOnData C ψ ↔
      Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C)
        (Cslib.Quantum.ket (0 : Fin (n + m) → ZMod d)) = embedState (m := m) ψ := Iff.rfl

theorem implementsUnitaryOnData_nil {d n m : ℕ} [NeZero d] :
    ImplementsUnitaryOnData ([] : QuditCircuit d (n + m)) 1 := fun ψ ↦ by
  simp [Cslib.Quantum.unitaryEquiv_one]

theorem implementsUnitaryOnData_append {d n m : ℕ} [NeZero d]
    {C₁ C₂ : QuditCircuit d (n + m)} {U₁ U₂ : Matrix.unitaryGroup (Fin n → ZMod d) ℂ}
    (h₁ : ImplementsUnitaryOnData C₁ U₁) (h₂ : ImplementsUnitaryOnData C₂ U₂) :
    ImplementsUnitaryOnData (C₁ ++ C₂) (U₂ * U₁) := fun ψ ↦ by
  rw [QuditCircuit.eval_append, Cslib.Quantum.unitaryEquiv_mul, h₁ ψ, h₂ _,
    ← Cslib.Quantum.unitaryEquiv_mul]

theorem implementsUnitaryOnData_adjoint {d n m : ℕ} [NeZero d]
    {C : QuditCircuit d (n + m)} {U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ}
    (h : ImplementsUnitaryOnData C U) :
    ImplementsUnitaryOnData (QuditCircuit.adjoint C) U⁻¹ := fun ψ ↦ by
  have h1 := h (Cslib.Quantum.unitaryEquiv U⁻¹ ψ)
  rw [← Cslib.Quantum.unitaryEquiv_mul, mul_inv_cancel, Cslib.Quantum.unitaryEquiv_one] at h1
  rw [QuditCircuit.eval_adjoint, ← h1, ← Cslib.Quantum.unitaryEquiv_mul, inv_mul_cancel,
    Cslib.Quantum.unitaryEquiv_one]

theorem preparesStateOnData_of_implementsUnitary {d n m : ℕ} [NeZero d]
    {C : QuditCircuit d (n + m)} {U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ}
    {ψ : QuditState d n} (hC : ImplementsUnitaryOnData C U)
    (hU : Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket 0) = ψ) :
    PreparesStateOnData C ψ := by
  have h0 : zeroPad (m := m) (0 : Fin n → ZMod d) = 0 := by
    ext i; simp [zeroPad_apply]
  rw [PreparesStateOnData, ← h0, ← embedState_ket, hC _, hU]

theorem implementsUnitaryOnData_of_ket {d n m : ℕ} [NeZero d]
    {C : QuditCircuit d (n + m)} {U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ}
    (h : ∀ x : Fin n → ZMod d,
      Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C) (Cslib.Quantum.ket (zeroPad (m := m) x)) =
        embedState (m := m) (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x))) :
    ImplementsUnitaryOnData C U := by
  intro ψ
  rw [← Cslib.Quantum.sum_smul_ket ψ, embedState_sum, map_sum, map_sum, embedState_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [embedState_smul, map_smul, map_smul, embedState_smul, embedState_ket, h x]

theorem ImplementsUnitaryOnData.comp {d n m : ℕ} [NeZero d]
    {C₁ C₂ : QuditCircuit d (n + m)} {U₁ U₂ : Matrix.unitaryGroup (Fin n → ZMod d) ℂ}
    (h₁ : ImplementsUnitaryOnData C₁ U₁) (h₂ : ImplementsUnitaryOnData C₂ U₂) :
    ImplementsUnitaryOnData (C₁ ++ C₂) (U₂ * U₁) := by
  intro ψ
  rw [QuditCircuit.eval_append, Cslib.Quantum.unitaryEquiv_mul, h₁ ψ, h₂,
    Cslib.Quantum.unitaryEquiv_mul]

theorem ImplementsUnitaryOnData.adjoint {d n m : ℕ} [NeZero d]
    {C : QuditCircuit d (n + m)} {U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ}
    (h : ImplementsUnitaryOnData C U) :
    ImplementsUnitaryOnData (QuditCircuit.adjoint C) U⁻¹ := by
  intro ψ
  have h1 := h (Cslib.Quantum.unitaryEquiv U⁻¹ ψ)
  rw [← Cslib.Quantum.unitaryEquiv_mul, mul_inv_cancel, Cslib.Quantum.unitaryEquiv_one] at h1
  rw [← h1, QuditCircuit.eval_adjoint, ← Cslib.Quantum.unitaryEquiv_mul, inv_mul_cancel,
    Cslib.Quantum.unitaryEquiv_one]

theorem ImplementsUnitaryOnData.one {d n m : ℕ} [NeZero d] :
    ImplementsUnitaryOnData ([] : QuditCircuit d (n + m)) 1 := by
  intro ψ
  simp [Cslib.Quantum.unitaryEquiv_one]

private theorem implementsUnitaryOnData_gate_castAdd {d n m : ℕ} [NeZero d]
    (g : QuditGate d n) :
    ImplementsUnitaryOnData (QuditCircuit.ofGate (g.mapWires (Fin.castAddEmb m))) g.eval := by
  apply implementsUnitaryOnData_of_ket
  intro x
  cases g with
  | single w U =>
    simp only [QuditGate.mapWires, QuditCircuit.eval_ofGate, QuditGate.eval_single,
      unitaryEquiv_placeSingle_ket, embedState_sum, embedState_smul, embedState_ket,
      Fin.castAddEmb_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hvec : Function.update (zeroPad (m := m) x) (Fin.castAdd m w) a =
        zeroPad (m := m) (Function.update x w a) := by
      ext i
      by_cases hi : i.1 < n
      · by_cases hiw : i = Fin.castAdd m w
        · subst hiw; simp [zeroPad_apply]
        · have hne : (⟨i.1, hi⟩ : Fin n) ≠ w := fun h ↦
            hiw (Fin.ext (by simpa using congr_arg Fin.val h))
          simp [zeroPad_apply, hi, hiw, hne]
      · have hiw : i ≠ Fin.castAdd m w := fun h ↦ hi (by rw [h]; exact w.2)
        simp [zeroPad_apply, hi, hiw]
    rw [hvec, zeroPad_castAdd]
  | sum c t hne =>
    simp only [QuditGate.mapWires, QuditCircuit.eval_ofGate, QuditGate.eval_sum,
      unitaryEquiv_sumGateMat_ket, embedState_ket, Fin.castAddEmb_apply]
    congr 1
    ext i
    by_cases hi : i.1 < n
    · by_cases hit : i = Fin.castAdd m t
      · subst hit; simp [zeroPad_apply]
      · have hne' : (⟨i.1, hi⟩ : Fin n) ≠ t := fun h ↦
          hit (Fin.ext (by simpa using congr_arg Fin.val h))
        simp [zeroPad_apply, hi, hit, hne']
    · have hit : i ≠ Fin.castAdd m t := fun h ↦ hi (by rw [h]; exact t.2)
      simp [zeroPad_apply, hi, hit]

private theorem implementsUnitaryOnData_layer_castAdd {d n m : ℕ} [NeZero d]
    (L : QuditLayer d n) :
    ImplementsUnitaryOnData [L.mapWires (Fin.castAddEmb m)] L.eval := by
  rcases L with ⟨gs, hpw⟩
  induction gs with
  | nil =>
    intro ψ
    simp [QuditLayer.mapWires, QuditCircuit.eval_cons, QuditLayer.eval,
      Cslib.Quantum.unitaryEquiv_one]
  | cons g gs ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hL := QuditLayer.eval_gates_cons g gs hpw
    intro ψ
    rw [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, hL,
      Cslib.Quantum.unitaryEquiv_mul]
    have hLm : ((QuditLayer.mk (g :: gs) hpw).mapWires (Fin.castAddEmb m)).eval =
        ((QuditLayer.mk gs hpw'.2).mapWires (Fin.castAddEmb m)).eval *
          (g.mapWires (Fin.castAddEmb m)).eval :=
      QuditLayer.eval_gates_cons (g.mapWires (Fin.castAddEmb m))
        (gs.map (QuditGate.mapWires (Fin.castAddEmb m)))
        ((QuditLayer.mk (g :: gs) hpw).mapWires (Fin.castAddEmb m)).disjoint
    rw [hLm, Cslib.Quantum.unitaryEquiv_mul]
    have hg := implementsUnitaryOnData_gate_castAdd (m := m) g ψ
    simp only [QuditCircuit.eval_ofGate] at hg
    rw [hg]
    have hrest := ih hpw'.2 (Cslib.Quantum.unitaryEquiv g.eval ψ)
    simpa only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul] using hrest

/-- Embedding a data-only circuit `C` on `n` wires into `n + m` wires via `Fin.castAdd m`
cleanly implements `QuditCircuit.eval C`. -/
theorem implementsUnitaryOnData_mapWires_castAdd {d n m : ℕ} [NeZero d]
    (C : QuditCircuit d n) :
    ImplementsUnitaryOnData (QuditCircuit.mapWires (Fin.castAddEmb m) C) (QuditCircuit.eval C) := by
  induction C with
  | nil => exact ImplementsUnitaryOnData.one
  | cons L C ih =>
    have hcons : QuditCircuit.mapWires (Fin.castAddEmb m) (L :: C) =
        [L.mapWires (Fin.castAddEmb m)] ++ QuditCircuit.mapWires (Fin.castAddEmb m) C := rfl
    rw [hcons, QuditCircuit.eval_cons]
    exact (implementsUnitaryOnData_layer_castAdd (m := m) L).comp ih

/-! ### 3. Qudit phase gadgets and projective string representatives -/

/-- Qudit phase gadget `P_{α,s,t}` mapping `|x⟩ ↦ e^{i α δ_t(⟨x, s⟩)} |x⟩` (Section 3.2). -/
noncomputable def phaseGadget {d n : ℕ} [NeZero d] (α : ℝ) (s : Fin n → ZMod d) (t : ZMod d) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  diagUnitary fun x ↦ if dotProduct x s = t then α else 0

theorem phaseGadget_eq_diagUnitary {d n : ℕ} [NeZero d] (α : ℝ) (s : Fin n → ZMod d)
    (t : ZMod d) :
    phaseGadget α s t = diagUnitary fun x ↦ if dotProduct x s = t then α else 0 := by
  rfl

theorem unitaryEquiv_phaseGadget_ket {d n : ℕ} [NeZero d] (α : ℝ) (s : Fin n → ZMod d)
    (t : ZMod d) (x : Fin n → ZMod d) :
    Cslib.Quantum.unitaryEquiv (phaseGadget α s t) (Cslib.Quantum.ket x) =
      Complex.exp (Complex.I * (if dotProduct x s = t then α else 0)) • Cslib.Quantum.ket x :=
  unitaryEquiv_diagUnitary_ket _ x

/-- Predicate characterizing projective representatives `v = s 1 0^i ∈ (ZMod d)^n` whose last
nonzero coordinate equals `1` (the string representatives of `𝒜_{n,i}` in Section 3.3). -/
def IsProjRep {d n : ℕ} (v : Fin n → ZMod d) : Prop :=
  ∃ m : Fin n, v m = 1 ∧ ∀ j : Fin n, m < j → v j = 0

theorem isProjRep_iff {d n : ℕ} {v : Fin n → ZMod d} :
    IsProjRep v ↔ ∃ m : Fin n, v m = 1 ∧ ∀ j : Fin n, m < j → v j = 0 := by
  rfl

instance instDecidablePredIsProjRep {d n : ℕ} : DecidablePred (@IsProjRep d n) :=
  fun v ↦ decidable_of_iff (∃ m : Fin n, v m = 1 ∧ ∀ j : Fin n, m < j → v j = 0) (by rfl)

/-- Finite set of all projective representatives in `(ZMod d)^n`. -/
def projReps (d n : ℕ) [NeZero d] : Finset (Fin n → ZMod d) :=
  Finset.univ.filter IsProjRep

theorem mem_projReps {d n : ℕ} [NeZero d] {v : Fin n → ZMod d} :
    v ∈ projReps d n ↔ IsProjRep v := by
  simp [projReps]

/-- Projective representatives with last nonzero coordinate at index `m` (`𝒜_{n, n-1-m}`). -/
def projRepsAt (d n : ℕ) [NeZero d] (m : Fin n) : Finset (Fin n → ZMod d) :=
  Finset.univ.filter fun v ↦ v m = 1 ∧ ∀ j : Fin n, m < j → v j = 0

theorem mem_projRepsAt {d n : ℕ} [NeZero d] {m : Fin n} {v : Fin n → ZMod d} :
    v ∈ projRepsAt d n m ↔ v m = 1 ∧ ∀ j : Fin n, m < j → v j = 0 := by
  simp [projRepsAt]

theorem projRepsAt_card {d n : ℕ} [NeZero d] (m : Fin n) :
    (projRepsAt d n m).card = d ^ m.1 := by
  let f : (Fin m.1 → ZMod d) → (Fin n → ZMod d) := fun u j ↦
    if h : j.1 < m.1 then u ⟨j.1, h⟩ else if j = m then 1 else 0
  have hf_mem : ∀ u, f u ∈ projRepsAt d n m := by
    intro u
    simp only [projRepsAt, Finset.mem_filter, Finset.mem_univ, true_and, f]
    constructor
    · simp
    · intro j hj
      have h1 : ¬ j.1 < m.1 := not_lt.mpr (le_of_lt hj)
      have h2 : j ≠ m := ne_of_gt hj
      simp [h1, h2]
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    ext i
    have hi := congr_fun h ⟨i.1, lt_trans i.2 m.2⟩
    dsimp only [f] at hi
    simpa [i.2] using hi
  have hf_surj : ∀ v ∈ projRepsAt d n m, ∃ u, f u = v := by
    intro v hv
    simp only [projRepsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨fun i ↦ v ⟨i.1, lt_trans i.2 m.2⟩, ?_⟩
    ext j
    simp only [f]
    split_ifs with h1 h2
    · rfl
    · subst h2; exact hv.1.symm
    · have hgt : m < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      exact (hv.2 j hgt).symm
  have hcard : (projRepsAt d n m).card = (Finset.univ : Finset (Fin m.1 → ZMod d)).card := by
    symm
    refine Finset.card_bij (fun u _ ↦ f u) (fun u _ ↦ hf_mem u) (fun _ _ _ _ h ↦ hf_inj h) ?_
    intro v hv
    rcases hf_surj v hv with ⟨u, rfl⟩
    exact ⟨u, Finset.mem_univ u, rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem projReps_eq_biUnion_projRepsAt (d n : ℕ) [NeZero d] :
    projReps d n = Finset.univ.biUnion (projRepsAt d n) := by
  ext v
  simp [projReps, projRepsAt, IsProjRep]

theorem projRepsAt_pairwiseDisjoint (d n : ℕ) [NeZero d] (hd : 1 < d) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) (projRepsAt d n) := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (ne_of_gt hd)
  intro m₁ _ m₂ _ hne
  change Disjoint (projRepsAt d n m₁) (projRepsAt d n m₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [projRepsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 := hv₁.2 m₂ hlt
    rw [hv₂.1] at h0
    exact one_ne_zero h0
  · have h0 := hv₂.2 m₁ hgt
    rw [hv₁.1] at h0
    exact one_ne_zero h0

/-- The number of projective representatives in `(ZMod d)^n` satisfies
`(d - 1) * |projReps d n| = d^n - 1`. -/
theorem mul_projReps_card (d n : ℕ) [NeZero d] (hd : 1 < d) :
    (d - 1) * (projReps d n).card = d ^ n - 1 := by
  rw [projReps_eq_biUnion_projRepsAt, Finset.card_biUnion (projRepsAt_pairwiseDisjoint d n hd)]
  have hsum : ∑ m : Fin n, (projRepsAt d n m).card = ∑ k ∈ Finset.range n, d ^ k := by
    simp_rw [projRepsAt_card]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ d ^ k) n
  rw [hsum]
  clear hsum
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    have hmul : (d - 1) * d ^ k = d ^ (k + 1) - d ^ k := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rw [hmul]
    have hle : d ^ k ≤ d ^ (k + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem projReps_card (d n : ℕ) [NeZero d] (hd : 1 < d) :
    (projReps d n).card = (d ^ n - 1) / (d - 1) := by
  have h := mul_projReps_card d n hd
  have hpos : 0 < d - 1 := by omega
  rw [← h, Nat.mul_div_cancel_left _ hpos]

/-! ### 4. Compositional linear-phase wire-state tracker -/

/-- Initial linear wire state on `n + m` qudits: wire `i < n` holds `x_i`, ancillas hold `0`. -/
def initWireState (d n m : ℕ) : Fin (n + m) → (Fin n → ZMod d) :=
  fun w ↦ if h : w.1 < n then Pi.single ⟨w.1, h⟩ 1 else 0

theorem initWireState_apply {d n m : ℕ} (w : Fin (n + m)) :
    initWireState d n m w = if h : w.1 < n then Pi.single ⟨w.1, h⟩ 1 else 0 := by rfl

theorem initWireState_dot {d n m : ℕ} (x : Fin n → ZMod d) :
    (fun w : Fin (n + m) ↦ dotProduct (initWireState d n m w) x) = zeroPad (m := m) x := by
  ext w
  simp only [initWireState, zeroPad_apply]
  split_ifs with h
  · simp [dotProduct, Pi.single_apply]
  · simp [dotProduct]

/-- `Tracks C st₀ st₁ Φ` means that for every data basis state `x`, applying `C` to the
computational basis state `|w ↦ st₀ w ⬝ᵥ x⟩` produces `e^{i Φ(x)} |w ↦ st₁ w ⬝ᵥ x⟩`. -/
def Tracks {d n m : ℕ} [NeZero d] (C : QuditCircuit d (n + m))
    (st₀ st₁ : Fin (n + m) → (Fin n → ZMod d)) (Φ : (Fin n → ZMod d) → ℝ) : Prop :=
  ∀ x : Fin n → ZMod d,
    Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C)
        (Cslib.Quantum.ket fun w ↦ dotProduct (st₀ w) x) =
      Complex.exp (Complex.I * Φ x) • Cslib.Quantum.ket fun w ↦ dotProduct (st₁ w) x

theorem Tracks.apply {d n m : ℕ} [NeZero d] {C : QuditCircuit d (n + m)}
    {st₀ st₁ : Fin (n + m) → (Fin n → ZMod d)} {Φ : (Fin n → ZMod d) → ℝ}
    (h : Tracks C st₀ st₁ Φ) (x : Fin n → ZMod d) :
    Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C)
        (Cslib.Quantum.ket fun w ↦ dotProduct (st₀ w) x) =
      Complex.exp (Complex.I * Φ x) • Cslib.Quantum.ket fun w ↦ dotProduct (st₁ w) x :=
  h x

theorem tracks_of_forall {d n m : ℕ} [NeZero d] {C : QuditCircuit d (n + m)}
    {st₀ st₁ : Fin (n + m) → (Fin n → ZMod d)} {Φ : (Fin n → ZMod d) → ℝ}
    (h : ∀ x : Fin n → ZMod d,
      Cslib.Quantum.unitaryEquiv (QuditCircuit.eval C)
          (Cslib.Quantum.ket fun w ↦ dotProduct (st₀ w) x) =
        Complex.exp (Complex.I * Φ x) • Cslib.Quantum.ket fun w ↦ dotProduct (st₁ w) x) :
    Tracks C st₀ st₁ Φ :=
  h

theorem tracks_of_eval_eq {d n m : ℕ} [NeZero d] {C₁ C₂ : QuditCircuit d (n + m)}
    {st₀ st₁ : Fin (n + m) → (Fin n → ZMod d)} {Φ : (Fin n → ZMod d) → ℝ}
    (heq : QuditCircuit.eval C₁ = QuditCircuit.eval C₂) (h : Tracks C₁ st₀ st₁ Φ) :
    Tracks C₂ st₀ st₁ Φ := fun x ↦ by
  rw [← heq]; exact h x

theorem tracks_nil {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d)) :
    Tracks ([] : QuditCircuit d (n + m)) st st 0 := by
  intro x
  simp [Cslib.Quantum.unitaryEquiv_one]

theorem tracks_append {d n m : ℕ} [NeZero d] {C₁ C₂ : QuditCircuit d (n + m)}
    {st₀ st₁ st₂ : Fin (n + m) → (Fin n → ZMod d)} {Φ₁ Φ₂ : (Fin n → ZMod d) → ℝ}
    (h₁ : Tracks C₁ st₀ st₁ Φ₁) (h₂ : Tracks C₂ st₁ st₂ Φ₂) :
    Tracks (C₁ ++ C₂) st₀ st₂ (Φ₁ + Φ₂) := by
  intro x
  rw [QuditCircuit.eval_append, Cslib.Quantum.unitaryEquiv_mul, h₁ x, map_smul, h₂ x,
    smul_smul, ← Complex.exp_add]
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add]

theorem tracks_congr {d n m : ℕ} [NeZero d] {C : QuditCircuit d (n + m)}
    {st₀ st₁ st₁' : Fin (n + m) → (Fin n → ZMod d)} {Φ Φ' : (Fin n → ZMod d) → ℝ}
    (h : Tracks C st₀ st₁ Φ) (hst : st₁ = st₁') (hΦ : Φ = Φ') :
    Tracks C st₀ st₁' Φ' := by
  subst hst; subst hΦ; exact h

theorem tracks_of_implementsDiag {d n m : ℕ} [NeZero d] {C : QuditCircuit d (n + m)}
    {Φ : (Fin n → ZMod d) → ℝ}
    (h : Tracks C (initWireState d n m) (initWireState d n m) Φ) :
    ImplementsUnitaryOnData C (diagUnitary Φ) := by
  apply implementsUnitaryOnData_of_ket
  intro x
  rw [← initWireState_dot (m := m) x, h x, initWireState_dot (m := m) x,
    unitaryEquiv_diagUnitary_ket, embedState_smul, embedState_ket]

/-- Single-gate tracking for `SUM_{ctrl,tgt}`. -/
theorem tracks_sum {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (ctrl tgt : Fin (n + m)) (hne : ctrl ≠ tgt) :
    Tracks (QuditCircuit.ofGate (QuditGate.sum ctrl tgt hne))
      st (Function.update st tgt (st tgt + st ctrl)) 0 := by
  intro x
  simp only [QuditCircuit.eval_ofGate, QuditGate.eval_sum, unitaryEquiv_sumGateMat_ket,
    Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  congr 1
  ext w
  by_cases hw : w = tgt
  · subst hw; simp [add_dotProduct]
  · simp [hw]

/-- Single-gate tracking for `phaseGate θ` on wire `w`. -/
theorem tracks_phaseGate {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (w : Fin (n + m)) (θ : ZMod d → ℝ) :
    Tracks (QuditCircuit.ofGate (QuditGate.single w (phaseGate θ)))
      st st (fun x ↦ θ (dotProduct (st w) x)) := by
  intro x
  simp only [QuditCircuit.eval_ofGate, QuditGate.eval_single, placeSingle_phaseGate,
    unitaryEquiv_diagUnitary_ket]

/-- Single-gate tracking for `rzGate θ` on wire `w`. -/
theorem tracks_rzGate {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (w : Fin (n + m)) (θ : ZMod d → ℝ) :
    Tracks (QuditCircuit.ofGate (QuditGate.single w (rzGate θ)))
      st st (fun x ↦ if dotProduct (st w) x = 0 then 0 else θ (dotProduct (st w) x)) := by
  intro x
  simp only [QuditCircuit.eval_ofGate, QuditGate.eval_single, placeSingle_rzGate,
    unitaryEquiv_diagUnitary_ket]

/-- Single-gate tracking for `quditMul c` on wire `w`. -/
theorem tracks_quditMul {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (w : Fin (n + m)) (c : (ZMod d)ˣ) :
    Tracks (QuditCircuit.ofGate (QuditGate.single w (quditMul c)))
      st (Function.update st w ((c : ZMod d) • st w)) 0 := by
  intro x
  simp only [QuditCircuit.eval_ofGate, QuditGate.eval_single,
    unitaryEquiv_placeSingle_quditMul_ket, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul]
  congr 1
  ext i
  by_cases hi : i = w
  · subst hi; simp [smul_dotProduct, smul_eq_mul]
  · simp [hi]

/-- Single-gate tracking for `quditNeg` on wire `w`. -/
theorem tracks_quditNeg {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (w : Fin (n + m)) :
    Tracks (QuditCircuit.ofGate (QuditGate.single w (quditNeg d)))
      st (Function.update st w (-st w)) 0 := by
  intro x
  simp only [QuditCircuit.eval_ofGate, QuditGate.eval_single,
    unitaryEquiv_placeSingle_quditNeg_ket, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul]
  congr 1
  ext i
  by_cases hi : i = w
  · subst hi; simp [neg_dotProduct]
  · simp [hi]

/-- Tracking for depth-3 `sumInv ctrl tgt` (subtracts `st ctrl` from `st tgt`). -/
theorem tracks_sumInv {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (ctrl tgt : Fin (n + m)) (hne : ctrl ≠ tgt) :
    Tracks (QuditCircuit.sumInv ctrl tgt hne)
      st (Function.update st tgt (st tgt - st ctrl)) 0 := by
  intro x
  simp only [QuditCircuit.eval_sumInv, unitaryEquiv_sumGateMat_inv_ket, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  congr 1
  ext w
  by_cases hw : w = tgt
  · subst hw; simp [sub_dotProduct]
  · simp [hw]

/-- Tracking a parallel layer of `phaseGate` gates on pairwise distinct wires. -/
theorem tracks_phaseLayer {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (ws : List (Fin (n + m))) (hnodup : ws.Nodup) (θ : Fin (n + m) → ZMod d → ℝ) :
    let L : QuditLayer d (n + m) :=
      ⟨ws.map fun w ↦ QuditGate.single w (phaseGate (θ w)), by
        rw [List.pairwise_map]
        exact hnodup.imp fun h ↦ by simp [h]⟩
    Tracks [L] st st (fun x ↦ (ws.map fun w ↦ θ w (dotProduct (st w) x)).sum) := by
  induction ws with
  | nil =>
    intro L x
    simp [L, QuditCircuit.eval_cons, QuditLayer.eval, Cslib.Quantum.unitaryEquiv_one]
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp hnodup
    intro L x
    have hL : L.eval =
        (QuditLayer.mk (ws.map fun w' ↦ QuditGate.single w' (phaseGate (θ w')))
          (by rw [List.pairwise_map]; exact hnd.2.imp fun h ↦ by simp [h])).eval *
        (QuditGate.single w (phaseGate (θ w))).eval :=
      QuditLayer.eval_gates_cons _ _ _
    simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, hL,
      Cslib.Quantum.unitaryEquiv_mul]
    have h1 := tracks_phaseGate st w (θ w) x
    simp only [QuditCircuit.eval_ofGate] at h1
    rw [h1, map_smul]
    have h2 := ih hnd.2 x
    simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul] at h2
    rw [h2, smul_smul, ← Complex.exp_add]
    simp [mul_add]

private theorem pairwise_attach {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) :
    l.attach.Pairwise fun a b ↦ R a.1 b.1 := by
  rw [← List.pairwise_map (f := Subtype.val)]
  simpa using h

/-- Tracking a parallel layer of `SUM_d` gates on pairwise disjoint `(ctrl, tgt)` pairs. -/
theorem tracks_sumLayer {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (pairs : List (Fin (n + m) × Fin (n + m)))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hdisj : pairs.Pairwise fun p q ↦
      Disjoint ({p.1, p.2} : Finset (Fin (n + m))) {q.1, q.2}) :
    let gs : List (QuditGate d (n + m)) :=
      pairs.attach.map fun ⟨p, hp⟩ ↦ QuditGate.sum p.1 p.2 (hne p hp)
    let L : QuditLayer d (n + m) := ⟨gs, by
      rw [List.pairwise_map]
      exact (pairwise_attach hdisj).imp fun h ↦ h⟩
    Tracks [L] st
      (pairs.foldl (fun s p ↦ Function.update s p.2 (s p.2 + s p.1)) st) 0 := by
  induction pairs generalizing st with
  | nil =>
    intro gs L x
    simp [L, gs, QuditCircuit.eval_cons, QuditLayer.eval, Cslib.Quantum.unitaryEquiv_one]
  | cons p ps ih =>
    have hpw := List.pairwise_cons.mp hdisj
    have hne' : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)
    intro gs L x
    have hgs : gs = QuditGate.sum p.1 p.2 (hne p List.mem_cons_self) ::
        ps.attach.map fun ⟨q, hq⟩ ↦ QuditGate.sum q.1 q.2 (hne' q hq) := by
      simp only [gs, List.attach_cons, List.map_cons, List.map_map]
      rfl
    have hL : L.eval =
        (QuditLayer.mk (ps.attach.map fun ⟨q, hq⟩ ↦ QuditGate.sum q.1 q.2 (hne' q hq))
          (by
            rw [List.pairwise_map]
            exact (pairwise_attach hpw.2).imp fun h ↦ h)).eval *
        (QuditGate.sum p.1 p.2 (hne p List.mem_cons_self)).eval := by
      simp only [L, QuditLayer.eval, hgs, List.foldl_cons, mul_one]
      exact QuditLayer.foldl_gate_mul_shift _ _
    simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, hL,
      Cslib.Quantum.unitaryEquiv_mul, List.foldl_cons]
    have h1 := tracks_sum st p.1 p.2 (hne p List.mem_cons_self) x
    simp only [QuditCircuit.eval_ofGate, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul] at h1
    rw [h1]
    have h2 := ih (Function.update st p.2 (st p.2 + st p.1)) hne' hpw.2 x
    simpa only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul] using h2

/-- Tracking a parallel layer of `quditMul` gates on pairwise distinct wires. -/
theorem tracks_mulLayer {d n m : ℕ} [NeZero d] (st : Fin (n + m) → (Fin n → ZMod d))
    (ws : List (Fin (n + m))) (hnodup : ws.Nodup) (c : Fin (n + m) → (ZMod d)ˣ) :
    let L : QuditLayer d (n + m) :=
      ⟨ws.map fun w ↦ QuditGate.single w (quditMul (c w)), by
        rw [List.pairwise_map]
        exact hnodup.imp fun h ↦ by simp [h]⟩
    Tracks [L] st
      (ws.foldl (fun s w ↦ Function.update s w ((c w : ZMod d) • s w)) st) 0 := by
  induction ws generalizing st with
  | nil =>
    intro L x
    simp [L, QuditCircuit.eval_cons, QuditLayer.eval, Cslib.Quantum.unitaryEquiv_one]
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp hnodup
    intro L x
    have hL : L.eval =
        (QuditLayer.mk (ws.map fun w' ↦ QuditGate.single w' (quditMul (c w')))
          (by rw [List.pairwise_map]; exact hnd.2.imp fun h ↦ by simp [h])).eval *
        (QuditGate.single w (quditMul (c w))).eval :=
      QuditLayer.eval_gates_cons _ _ _
    simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, hL,
      Cslib.Quantum.unitaryEquiv_mul, List.foldl_cons]
    have h1 := tracks_quditMul st w (c w) x
    simp only [QuditCircuit.eval_ofGate, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_smul] at h1
    rw [h1]
    have h2 := ih (Function.update st w ((c w : ZMod d) • st w)) hnd.2 x
    simpa only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul] using h2

end Papers.arxiv_2504_12710

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16420.CliffordAffine
public import Papers.arxiv_2510_16420.ReductionPolyTime
public import Papers.arxiv_2510_16420.IdentityUpperBound
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Theorem 1 and Corollary 1

This module establishes the main results of Kjelstrøm, Pavlogiannis, and van de Pol
(`arXiv:2510.16420`, *"Exact Quantum Circuit Optimization is co-NQP-hard"*):

1. **Gate-set compilation (`FiniteGateSet.ImplementsHAndTOF`, `compileHTOF`)**: Any finite gate
   set `A` capable of implementing `H` and `TOF` (up to global phase) accepts a polynomial-time
   circuit compiler `compileHTOF : HTOFCircuit → CircuitDesc A` preserving well-formedness and
   semantic equivalence (`CircuitEquiv`).
2. **Concrete gate sets (`htofFiniteGateSet`, `cliffordTFiniteGateSet`)**: Explicit realizations
   of both `{H, TOF}` and Clifford+T (`{S, H, CX, T}`, with an exact 24-gate Toffoli
   decomposition) implementing `H` and `TOF` and admitting exact dyadic presentations over
   `ℤ[1/2, e^{iπ/4}]`.
3. **Theorem 1 (`theorem_1_promiseIsIdentity_coNQPHard`,
   `theorem_1_promiseIsIdentity_coNQPComplete`)**:
   For any finite gate set `A` implementing `H` and `TOF`, the promise identity-testing problem
   `PromiseIsIdentity A` (distinguishing exact identity circuits from circuits that generate both
   superposition and non-affine measurement correlations) is `co-NQP`-hard; when `A` is exact
   dyadic, it is `co-NQP`-complete.
4. **Corollary 1 (`corollary_1_*`)**: For any finite input gate set `A` implementing `H` and `TOF`
   and any target gate set `B`, exact optimization of count or depth of non-identity,
   non-Clifford, superposition-generating, or entanglement-generating gates is `co-NQP`-hard
   (including concrete instantiations to T-count/T-depth over Clifford+T and H-count/H-depth
   over `{H, TOF}`).
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Logic.PL Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Section 1: Gate-Set Compilation from Pure `{H, TOF}` -/

/-- A finite gate set `A` implements `H` and `TOF` when it has well-formed constant-size
circuits over `A` semantically equivalent (up to global phase) to `Gate.hadamard` on 1 qubit
and `Gate.toffoli` on 3 qubits. -/
structure FiniteGateSet.ImplementsHAndTOF (A : FiniteGateSet) where
  /-- Constant-size 1-qubit gadget over `A` implementing Hadamard. -/
  hGadget : List (PlacedGateDesc A)
  /-- Well-formedness of `hGadget` on 1 qubit. -/
  hGadget_wf : (CircuitDesc.mk 1 hGadget).WellFormed
  /-- Semantic equivalence of `hGadget` to `Gate.hadamard` up to global phase. -/
  hGadget_equiv : CircuitEquiv (CircuitDesc.mk 1 hGadget).toCircuit
    [⟨1, Gate.hadamard, Function.Embedding.refl _⟩]
  /-- Constant-size 3-qubit gadget over `A` implementing Toffoli. -/
  tofGadget : List (PlacedGateDesc A)
  /-- Well-formedness of `tofGadget` on 3 qubits. -/
  tofGadget_wf : (CircuitDesc.mk 3 tofGadget).WellFormed
  /-- Semantic equivalence of `tofGadget` to `Gate.toffoli` up to global phase. -/
  tofGadget_equiv : CircuitEquiv (CircuitDesc.mk 3 tofGadget).toCircuit
    [⟨3, Gate.toffoli, Function.Embedding.refl _⟩]

/-- Remap wire indices of a syntactic gate placement through `wireMap`. -/
@[expose] def remapPlacedGateDesc {A : FiniteGateSet} (wireMap : List ℕ)
    (g : PlacedGateDesc A) : PlacedGateDesc A :=
  ⟨g.idx, g.wires.map fun i => wireMap.getD i 0⟩

/-- Compile a single `HTOFGate` into a gate list over `A` using the constant-size gadgets in
`hA`. -/
@[expose] def compileHTOFGate (A : FiniteGateSet) (hA : A.ImplementsHAndTOF) :
    HTOFGate → List (PlacedGateDesc A)
  | .h t => hA.hGadget.map (remapPlacedGateDesc [t])
  | .tof c₁ c₂ t => hA.tofGadget.map (remapPlacedGateDesc [c₁, c₂, t])

/-- Compile a pure `{H, TOF}` circuit into a `CircuitDesc A` over any finite gate set `A`
implementing `H` and `TOF`. -/
@[expose] def compileHTOF (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (C : HTOFCircuit) : CircuitDesc A :=
  ⟨C.width, C.gates.flatMap (compileHTOFGate A hA)⟩

private theorem remapPlacedGateDesc_wellFormed {A : FiniteGateSet} {m W : ℕ}
    {wireMap : List ℕ} (e : Fin m ↪ Fin W)
    (he : ∀ i : Fin m, wireMap.getD i.1 0 = (e i).1)
    {g : PlacedGateDesc A} (hg : g.WellFormed m) :
    (remapPlacedGateDesc wireMap g).WellFormed W := by
  obtain ⟨hlen, hnodup, hlt⟩ := hg
  refine ⟨by simp [remapPlacedGateDesc, hlen], ?_, ?_⟩
  · simp only [remapPlacedGateDesc]
    rw [List.nodup_map_iff_inj_on hnodup]
    intro a ha b hb hab
    have ha' : a < m := hlt a ha
    have hb' : b < m := hlt b hb
    have h1 := he ⟨a, ha'⟩
    have h2 := he ⟨b, hb'⟩
    rw [h1, h2] at hab
    exact congrArg Fin.val (e.injective (Fin.ext hab))
  · intro w hw
    simp only [remapPlacedGateDesc, List.mem_map] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    rw [he ⟨i, hlt i hi⟩]
    exact (e ⟨i, hlt i hi⟩).isLt

private theorem remap_toCircuit_eq_mapWires {A : FiniteGateSet} {m W : ℕ}
    {wireMap : List ℕ} (e : Fin m ↪ Fin W)
    (he : ∀ i : Fin m, wireMap.getD i.1 0 = (e i).1)
    (gs : List (PlacedGateDesc A)) (hwf : (CircuitDesc.mk m gs).WellFormed) :
    (CircuitDesc.mk W (gs.map (remapPlacedGateDesc wireMap))).toCircuit =
      ((CircuitDesc.mk m gs).toCircuit).mapWires e := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.WellFormed m := hwf g (List.mem_cons_self ..)
    have hgs : (CircuitDesc.mk m gs).WellFormed :=
      fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg')
    have hg' : (remapPlacedGateDesc wireMap g).WellFormed W :=
      remapPlacedGateDesc_wellFormed e he hg
    simp only [CircuitDesc.toCircuit_def, List.map_cons, List.filterMap_cons]
    classical
    have h1 : PlacedGateDesc.toPlacedGate? m g = some ⟨A.arity g.idx, A.gate g.idx,
        ⟨fun q => ⟨g.wires[q.1]'(by have := hg.1; omega), hg.2.2 _ (List.getElem_mem _)⟩,
         fun a b hab => by
           have hval : g.wires[a.1]'(by have := hg.1; omega) =
               g.wires[b.1]'(by have := hg.1; omega) := congrArg Fin.val hab
           have hfin := (List.nodup_iff_injective_getElem.mp hg.2.1)
             (a₁ := ⟨a.1, by have := hg.1; omega⟩) (a₂ := ⟨b.1, by have := hg.1; omega⟩) hval
           exact Fin.ext (congrArg (Fin.val : Fin g.wires.length → ℕ) hfin)⟩⟩ := by
      rw [PlacedGateDesc.toPlacedGate?_def]; simp only [hg, ↓reduceDIte]
    have h2 : PlacedGateDesc.toPlacedGate? W (remapPlacedGateDesc wireMap g) =
        some ⟨A.arity (remapPlacedGateDesc wireMap g).idx,
          A.gate (remapPlacedGateDesc wireMap g).idx,
          ⟨fun q => ⟨(remapPlacedGateDesc wireMap g).wires[q.1]'(by have := hg'.1; omega),
              hg'.2.2 _ (List.getElem_mem _)⟩,
           fun a b hab => by
             have hval := congrArg Fin.val hab
             have hfin := (List.nodup_iff_injective_getElem.mp hg'.2.1)
               (a₁ := ⟨a.1, by have := hg'.1; omega⟩)
               (a₂ := ⟨b.1, by have := hg'.1; omega⟩) hval
             exact Fin.ext (congrArg
               (Fin.val : Fin (remapPlacedGateDesc wireMap g).wires.length → ℕ) hfin)⟩⟩ := by
      rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hg']
    rw [h1, h2]
    change _ :: (CircuitDesc.mk W (gs.map (remapPlacedGateDesc wireMap))).toCircuit =
      _ :: ((CircuitDesc.mk m gs).toCircuit).mapWires e
    rw [ih hgs]
    congr 1
    simp only [PlacedGate.mapWires]
    change PlacedGate.mk (A.arity g.idx) (A.gate g.idx) _ =
      PlacedGate.mk (A.arity g.idx) (A.gate g.idx) _
    congr 1
    ext q
    have hq : q.1 < A.arity g.idx := q.2
    simp only [remapPlacedGateDesc, List.getElem_map]
    exact he ⟨g.wires[q.1]'(by have := hg.1; omega), hg.2.2 _ (List.getElem_mem _)⟩

theorem compileHTOF_wellFormed (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    {C : HTOFCircuit} (hC : C.WellFormed) : (compileHTOF A hA C).WellFormed := by
  intro d hd
  simp only [compileHTOF, List.mem_flatMap] at hd
  obtain ⟨g, hg_mem, hd_mem⟩ := hd
  have hgw := hC g hg_mem
  cases g with
  | h t =>
    simp only [compileHTOFGate, List.mem_map] at hd_mem
    obtain ⟨g0, hg0, rfl⟩ := hd_mem
    let e : Fin 1 ↪ Fin C.width := ⟨fun _ => ⟨t, hgw⟩, fun a b _ => Subsingleton.elim a b⟩
    exact remapPlacedGateDesc_wellFormed e (fun i => by fin_cases i; rfl) (hA.hGadget_wf g0 hg0)
  | tof c₁ c₂ t =>
    simp only [compileHTOFGate, List.mem_map] at hd_mem
    obtain ⟨g0, hg0, rfl⟩ := hd_mem
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hgw
    let e : Fin 3 ↪ Fin C.width :=
      ⟨![⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨t, h3⟩], fun a b hab => by
        fin_cases a <;> fin_cases b <;> first | rfl | (simp [Fin.ext_iff] at hab; omega)⟩
    refine remapPlacedGateDesc_wellFormed e (fun i => ?_) (hA.tofGadget_wf g0 hg0)
    fin_cases i <;> rfl

theorem compileHTOF_circuitEquiv (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    {C : HTOFCircuit} (hC : C.WellFormed) :
    CircuitEquiv (compileHTOF A hA C).toCircuit C.toCircuit := by
  rcases C with ⟨W, gs⟩
  rw [HTOFCircuit.wellFormed_iff] at hC
  induction gs with
  | nil => exact CircuitEquiv.refl []
  | cons g gs ih =>
    have hg : g.WellFormed W := hC g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed W := fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    have hstep : CircuitEquiv (CircuitDesc.mk W (compileHTOFGate A hA g)).toCircuit
        (Circuit.ofCodes W [g.toGateCode]) := by
      cases g with
      | h t =>
        rw [HTOFGate.wellFormed_h] at hg
        let e : Fin 1 ↪ Fin W := ⟨![⟨t, hg⟩], fun a b _ => Subsingleton.elim a b⟩
        have he_apply : ∀ i : Fin 1, e i = ⟨t, hg⟩ := fun i => by fin_cases i; rfl
        have hmap := remap_toCircuit_eq_mapWires (wireMap := [t]) e
          (fun i => by fin_cases i; rfl) hA.hGadget hA.hGadget_wf
        have heq_code : CircuitEquiv
            (Circuit.mapWires e ([⟨1, Gate.hadamard, Function.Embedding.refl _⟩] : Circuit 1))
            (Circuit.ofCodes W [(HTOFGate.h t).toGateCode]) := by
          apply CircuitEquiv.of_matrix_eq
          apply Subtype.ext; ext y x
          rw [← Circuit.eval_ket_apply, ← Circuit.eval_ket_apply]
          obtain ⟨gH, hgH⟩ : ∃ gH, GateCode.toPlacedGate? W (true, t, []) = some gH :=
            Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨hg, rfl⟩)
          have hrhs : Circuit.eval (Circuit.ofCodes W [(HTOFGate.h t).toGateCode]) (ket x) =
              gH.eval (ket x) := by
            simp [HTOFGate.toGateCode_h, Circuit.ofCodes, hgH, Circuit.eval, PlacedGate.eval]
          rw [hrhs, GateCode.eval_toPlacedGate_hadamard_ket hgH hg]
          simp only [Circuit.mapWires, List.map_cons, List.map_nil, PlacedGate.mapWires,
            Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply,
            Gate.hadamard_apply, Function.comp_apply, Function.Embedding.trans_apply,
            Function.Embedding.refl_apply, Fintype.sum_bool, WithLp.ofLp_add, WithLp.ofLp_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, Bool.and_false, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, one_mul, he_apply]
          set qt : Fin W := ⟨t, hg⟩
          have hout : (∀ j : Fin W, (¬ ∃ _ : Fin 1, qt = j) → y j = x j) ↔
              (∀ j : Fin W, j ≠ qt → y j = x j) :=
            ⟨fun h1 j hj => h1 j fun ⟨_, hi⟩ => hj hi.symm,
             fun h1 j hj => h1 j fun hEq => hj ⟨0, hEq.symm⟩⟩
          rw [if_congr hout rfl rfl]
          by_cases h1 : ∀ j : Fin W, j ≠ qt → y j = x j
          · rw [ite_eq_left h1]
            have hyb (b : Bool) : (y = Function.update x qt b) ↔ y qt = b :=
              ⟨fun hEq => by rw [hEq, Function.update_self], fun hb => funext fun j => by
                by_cases hj : j = qt
                · subst hj; simpa [Function.update_self] using hb
                · rw [Function.update_of_ne hj]; exact h1 j hj⟩
            cases hy : y qt <;> simp [hyb, hy]
          · rw [ite_eq_right h1]
            have hne (b : Bool) : y ≠ Function.update x qt b := fun hEq => h1 fun j hj => by
              rw [hEq, Function.update_of_ne hj]
            simp [hne false, hne true]
        rw [compileHTOFGate, hmap]
        exact (CircuitEquiv.mapWires e hA.hGadget_equiv).trans heq_code
      | tof c₁ c₂ t =>
        obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hg
        let e : Fin 3 ↪ Fin W :=
          ⟨![⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨t, h3⟩], fun a b hab => by
            fin_cases a <;> fin_cases b <;> first | rfl | (simp [Fin.ext_iff] at hab; omega)⟩
        have he0 : e 0 = ⟨c₁, h1⟩ := rfl
        have he1 : e 1 = ⟨c₂, h2⟩ := rfl
        have he2 : e 2 = ⟨t, h3⟩ := rfl
        have hmap := remap_toCircuit_eq_mapWires (wireMap := [c₁, c₂, t]) e
          (fun i => by fin_cases i <;> rfl) hA.tofGadget hA.tofGadget_wf
        have heq_code : CircuitEquiv
            (Circuit.mapWires e ([⟨3, Gate.toffoli, Function.Embedding.refl _⟩] : Circuit 3))
            (Circuit.ofCodes W [(HTOFGate.tof c₁ c₂ t).toGateCode]) := by
          apply CircuitEquiv.of_matrix_eq
          apply Subtype.ext; ext y x
          rw [← Circuit.eval_ket_apply, ← Circuit.eval_ket_apply]
          have hcl : GateCode.IsClassical W [(HTOFGate.tof c₁ c₂ t).toGateCode] :=
            HTOFGate.WellFormed.isClassical_tof ⟨h1, h2, h3, h12, h13, h23⟩
          rw [Circuit.eval_ofCodes_ket hcl]
          have hlhs : Circuit.eval
              (Circuit.mapWires e ([⟨3, Gate.toffoli, Function.Embedding.refl _⟩] : Circuit 3))
              (ket x) =
              ket (Function.update x ⟨t, h3⟩ (x ⟨t, h3⟩ ^^ (x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩))) := by
            simp only [Circuit.mapWires, List.map_cons, List.map_nil, PlacedGate.mapWires,
              Circuit.eval_cons, Circuit.eval_nil]
            have h := PlacedGate.eval_ofPerm_ket_of_update
              (σ := (show Function.Involutive
                (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1))) from
                fun z => by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
              ((Function.Embedding.refl (Fin 3)).trans e) (2 : Fin 3)
              (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x
            simpa [Gate.toffoli, Gate.ofInvolutive, Function.Embedding.trans_apply,
              Function.Embedding.refl_apply, he0, he1, he2] using h
          rw [hlhs]
          have hrun : GateCode.classicalRun [(HTOFGate.tof c₁ c₂ t).toGateCode] x =
              Function.update x ⟨t, h3⟩ (x ⟨t, h3⟩ ^^ (x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩)) := by
            refine funext_readBit fun q => ?_
            rw [HTOFGate.toGateCode_tof, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
              GateCode.readBit_classicalStep]
            by_cases hqt : q = t
            · subst hqt
              simp [GateCode.target, GateCode.controls, h3, readBit_of_lt _ h1, readBit_of_lt _ h2,
                readBit_of_lt _ h3]
            · by_cases hqW : q < W
              · simp [GateCode.target, hqt, readBit_of_lt _ hqW]
              · simp [GateCode.target, hqt, readBit_of_le _ (not_lt.mp hqW)]
          rw [hrun]
        rw [compileHTOFGate, hmap]
        exact (CircuitEquiv.mapWires e hA.tofGadget_equiv).trans heq_code
    have hhead_append : (compileHTOF A hA ⟨W, g :: gs⟩).toCircuit =
        List.append (α := PlacedGate W) (CircuitDesc.mk W (compileHTOFGate A hA g)).toCircuit
          (compileHTOF A hA ⟨W, gs⟩).toCircuit := by
      simp [compileHTOF, CircuitDesc.toCircuit_def, List.flatMap_cons, List.filterMap_append]
    have hrhs_append : (HTOFCircuit.mk W (g :: gs)).toCircuit =
        List.append (α := PlacedGate W) (Circuit.ofCodes W [g.toGateCode])
          (HTOFCircuit.mk W gs).toCircuit := by
      simpa [HTOFCircuit.toCircuit_def] using
        Circuit.ofCodes_append [g.toGateCode] (gs.map HTOFGate.toGateCode)
    rw [hhead_append, hrhs_append]
    exact CircuitEquiv.append hstep (ih hgs)

private theorem poly_of_encOut_eq' {α β β' : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encB' : β' ↪ List Bool}
    {f : α → β} {g : α → β'} (h : ∀ a, encB (f a) = encB' (g a))
    (hg : ComputableInPolyTime g encA encB') : ComputableInPolyTime f encA encB := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, S, hfin, tm, fun a => by rw [h a]; exact htm a⟩

private theorem poly_placedGateDesc_mk (A : FiniteGateSet) {γ : Type} {encIn : γ ↪ List Bool}
    {idx : γ → A.Index} {wires : γ → List ℕ}
    (hidx : ComputableInPolyTime idx encIn A.encIndex)
    (hwires : ComputableInPolyTime wires encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => PlacedGateDesc.mk (A := A) (idx x) (wires x))
      encIn (encPlacedGateDesc A) :=
  poly_of_encOut_eq' (g := fun x => (idx x, wires x))
    (encB' := encPair A.encIndex (encList encUnary)) (fun _ => rfl) (hidx.prod hwires)

private theorem poly_circuitDesc_mk (A : FiniteGateSet) {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {gs : γ → List (PlacedGateDesc A)}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hgs : ComputableInPolyTime gs encIn (encList (encPlacedGateDesc A))) :
    ComputableInPolyTime (fun x => CircuitDesc.mk (A := A) (w x) (gs x))
      encIn (encCircuitDesc A) :=
  poly_of_encOut_eq' (g := fun x => (w x, gs x))
    (encB' := encPair encUnary (encList (encPlacedGateDesc A))) (fun _ => rfl) (hw.prod hgs)

private theorem poly_remap_const_list (A : FiniteGateSet) {γ : Type} {encIn : γ ↪ List Bool}
    (gs : List (PlacedGateDesc A)) {wireMap : γ → List ℕ}
    (hw : ComputableInPolyTime wireMap encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => gs.map (remapPlacedGateDesc (wireMap x)))
      encIn (encList (encPlacedGateDesc A)) := by
  have hsingle (g : PlacedGateDesc A) :
      ComputableInPolyTime (fun x => remapPlacedGateDesc (wireMap x) g)
        encIn (encPlacedGateDesc A) := by
    have hmapW : ∀ (ws : List ℕ),
        ComputableInPolyTime (fun x => ws.map fun i => (wireMap x).getD i 0)
          encIn (encList encUnary) := by
      intro ws
      induction ws with
      | nil => exact ComputableInPolyTime.const []
      | cons w ws ih =>
        have hhd : ComputableInPolyTime (fun x => (wireMap x).getD w 0) encIn encUnary :=
          ComputableInPolyTime.listGetDWithInput hw (ComputableInPolyTime.const w) 0
        exact ComputableInPolyTime.cons' hhd ih
    exact poly_placedGateDesc_mk A (ComputableInPolyTime.const g.idx) (hmapW g.wires)
  induction gs with
  | nil => exact ComputableInPolyTime.const []
  | cons g gs ih =>
    simp only [List.map_cons]
    exact ComputableInPolyTime.cons' (hsingle g) ih

theorem computableInPolyTime_compileHTOF (A : FiniteGateSet) (hA : A.ImplementsHAndTOF) :
    ComputableInPolyTime (compileHTOF A hA) HTOFCircuit.enc (encCircuitDesc A) := by
  have hgate : ComputableInPolyTime (compileHTOFGate A hA) HTOFGate.enc
      (encList (encPlacedGateDesc A)) := by
    have hprod : ComputableInPolyTime HTOFGate.toProd HTOFGate.enc
        (encPair encBool (encPair encUnary (encPair encUnary encUnary))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hisH : ComputableInPolyTime (fun g => g.toProd.1) HTOFGate.enc encBool := hprod.fst'
    have hc1 : ComputableInPolyTime (fun g => g.toProd.2.1) HTOFGate.enc encUnary :=
      hprod.snd'.fst'
    have hc2 : ComputableInPolyTime (fun g => g.toProd.2.2.1) HTOFGate.enc encUnary :=
      hprod.snd'.snd'.fst'
    have ht : ComputableInPolyTime (fun g => g.toProd.2.2.2) HTOFGate.enc encUnary :=
      hprod.snd'.snd'.snd'
    have hnil : ComputableInPolyTime (fun _ : HTOFGate => ([] : List ℕ))
        HTOFGate.enc (encList encUnary) := ComputableInPolyTime.const []
    have hmapH : ComputableInPolyTime (fun g : HTOFGate => [g.toProd.2.2.2])
        HTOFGate.enc (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp (ht.prod hnil)
    have hmapT : ComputableInPolyTime
        (fun g : HTOFGate => [g.toProd.2.1, g.toProd.2.2.1, g.toProd.2.2.2])
        HTOFGate.enc (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp
        (hc1.prod ((ComputableInPolyTime.cons encUnary).comp (hc2.prod hmapH)))
    have hbrH := poly_remap_const_list A hA.hGadget hmapH
    have hbrT := poly_remap_const_list A hA.tofGadget hmapT
    have hite := hisH.ite hbrH hbrT
    have heq : (fun g : HTOFGate => if g.toProd.1 = true then
          hA.hGadget.map (remapPlacedGateDesc [g.toProd.2.2.2])
        else hA.tofGadget.map
          (remapPlacedGateDesc [g.toProd.2.1, g.toProd.2.2.1, g.toProd.2.2.2])) =
        compileHTOFGate A hA := by
      funext g; cases g <;> rfl
    rwa [heq] at hite
  have hcprod : ComputableInPolyTime (fun C : HTOFCircuit => (C.width, C.gates))
      HTOFCircuit.enc (encPair encUnary (encList HTOFGate.enc)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hgs : ComputableInPolyTime (fun C : HTOFCircuit => C.gates.flatMap (compileHTOFGate A hA))
      HTOFCircuit.enc (encList (encPlacedGateDesc A)) :=
    ComputableInPolyTime.flatMapWithInput hcprod.snd'
      (hgate.comp (ComputableInPolyTime.snd HTOFCircuit.enc HTOFGate.enc))
  exact poly_circuitDesc_mk A hcprod.fst' hgs

/-! ### Section 2: Concrete Gate Sets `{H, TOF}` and Clifford+T -/

private def dyadicZero : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => none
private def dyadicOne : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => some (false, 0)
private def dyadicI : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => some (false, 2)
private def dyadicOmega : (Fin 1 → Bool) → Option (Bool × Fin 4) := fun _ => some (false, 1)
private def dyadicInvSqrt2 : (Fin 1 → Bool) → Option (Bool × Fin 4) :=
  fun r => if r 0 then some (true, 3) else some (false, 1)
private def dyadicNegInvSqrt2 : (Fin 1 → Bool) → Option (Bool × Fin 4) :=
  fun r => if r 0 then some (true, 1) else some (false, 3)

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    (∑ r : Fin 1 → Bool, f r) = f (fun _ => false) + f (fun _ => true) := by
  have heq : (∑ r : Fin 1 → Bool, f r) = ∑ b : Bool, f (fun _ => b) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun r => by
      congr 1; funext i; rw [Fin.eq_zero i]; rfl
  rw [heq, Fintype.sum_bool, add_comm]

private theorem sum_dyadicZero : ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicZero r) = 0 := by
  simp [dyadicZero, dyadicTermVal_none]

private theorem sum_dyadicOne : ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicOne r) = 2 := by
  rw [sum_fin1_bool]; simp [dyadicOne, dyadicTermVal_some]; ring

private theorem sum_dyadicI :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicI r) = 2 * Complex.I := by
  rw [sum_fin1_bool]; simp [dyadicI, dyadicTermVal_some, omega8_sq]; ring

private theorem sum_dyadicOmega :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicOmega r) = 2 * omega8 := by
  rw [sum_fin1_bool]; simp [dyadicOmega, dyadicTermVal_some]; ring

private theorem two_mul_inv_sqrt_two :
    (2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  norm_cast
  have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hpos]
  exact (Real.sq_sqrt (by norm_num)).symm

private theorem sum_dyadicInvSqrt2 :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicInvSqrt2 r) = (2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) := by
  rw [sum_fin1_bool, two_mul_inv_sqrt_two]
  change 1 * omega8 ^ 1 + (-1 : ℂ) * omega8 ^ 3 = ((Real.sqrt 2 : ℝ) : ℂ)
  rw [pow_one, omega8_cube, omega8_eq]
  push_cast; ring

private theorem sum_dyadicNegInvSqrt2 :
    ∑ r : Fin 1 → Bool, dyadicTermVal (dyadicNegInvSqrt2 r) =
      (2 : ℂ) * (-((Real.sqrt 2)⁻¹ : ℝ)) := by
  rw [sum_fin1_bool]
  rw [show (2 : ℂ) * (-((Real.sqrt 2)⁻¹ : ℝ)) = -((2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ)) by ring,
    two_mul_inv_sqrt_two]
  change 1 * omega8 ^ 3 + (-1 : ℂ) * omega8 ^ 1 = -((Real.sqrt 2 : ℝ) : ℂ)
  rw [pow_one, omega8_cube, omega8_eq]
  push_cast; ring

/-- The concrete finite gate set `{H, TOF}` (`true ↦ H`, `false ↦ TOF`). -/
noncomputable abbrev htofFiniteGateSet : FiniteGateSet where
  Index := Bool
  fintypeIndex := inferInstance
  decidableEqIndex := inferInstance
  encIndex := encBool
  arity := fun b => if b then 1 else 3
  gate := fun b => match b with
    | true => Gate.hadamard
    | false => Gate.toffoli

theorem htofFiniteGateSet_toSet : htofFiniteGateSet.toSet = htofGateSet := by
  ext ⟨k, G⟩
  simp only [FiniteGateSet.toSet_def, htofGateSet_def, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb.symm
    · exact Or.inl hb.symm
  · rintro (h | h)
    · exact ⟨true, h.symm⟩
    · exact ⟨false, h.symm⟩

/-- `{H, TOF}` trivially implements `H` and `TOF`. -/
noncomputable def htofFiniteGateSet_implementsHAndTOF :
    htofFiniteGateSet.ImplementsHAndTOF where
  hGadget := [⟨true, [0]⟩]
  hGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, fun w hw => by dsimp only; simp at hw; omega⟩
  hGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := htofFiniteGateSet) true [0]).WellFormed 1 :=
      ⟨rfl, by simp, fun w hw => by simp at hw; omega⟩
    have hcirc : (CircuitDesc.mk (A := htofFiniteGateSet) 1 [⟨true, [0]⟩]).toCircuit =
        [⟨1, Gate.hadamard, Function.Embedding.refl _⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i; rfl
    rw [hcirc]
  tofGadget := [⟨false, [0, 1, 2]⟩]
  tofGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by decide, fun w hw => by
      dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      omega⟩
  tofGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := htofFiniteGateSet) false [0, 1, 2]).WellFormed 3 :=
      ⟨rfl, by decide, fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        omega⟩
    have hcirc : (CircuitDesc.mk (A := htofFiniteGateSet) 3 [⟨false, [0, 1, 2]⟩]).toCircuit =
        [⟨3, Gate.toffoli, Function.Embedding.refl _⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i <;> rfl
    rw [hcirc]

private theorem gate_toffoli_apply (v u : Fin 3 → Bool) :
    (Gate.toffoli : Matrix _ _ ℂ) v u =
      if v = Function.update u 2 (u 2 ^^ (u 0 && u 1)) then 1 else 0 :=
  Gate.ofPerm_apply _ v u

private theorem gate_cnot_apply (v u : Fin 2 → Bool) :
    (Gate.cnot : Matrix _ _ ℂ) v u =
      if v = Function.update u 1 (u 1 ^^ u 0) then 1 else 0 :=
  Gate.ofPerm_apply _ v u

/-- `{H, TOF}` has an exact dyadic presentation over `ℤ[1/2, e^{iπ/4}]`. -/
noncomputable def htofFiniteGateSet_isExactDyadic : htofFiniteGateSet.IsExactDyadic where
  dyadicShift _ := 1
  branchBits := 1
  term := fun i => match i with
    | true => fun v u => if v 0 && u 0 then dyadicNegInvSqrt2 else dyadicInvSqrt2
    | false => fun v u =>
      if v = Function.update u 2 (u 2 ^^ (u 0 && u 1)) then dyadicOne else dyadicZero
  entry_eq := fun i v u => by
    cases i with
    | true =>
      dsimp only [htofFiniteGateSet]
      rw [pow_one, Gate.hadamard_apply]
      cases v 0 <;> cases u 0 <;> simp [sum_dyadicNegInvSqrt2, sum_dyadicInvSqrt2]
    | false =>
      dsimp only [htofFiniteGateSet]
      rw [pow_one, gate_toffoli_apply]
      split_ifs
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm

/-- Fixed-width 2-bit encoding of `Fin 4`. -/
@[expose] def encFin4 : Fin 4 ↪ List Bool :=
  ⟨fun i => [decide (i.1 ≥ 2), decide (i.1 % 2 = 1)], fun a b h => by
    fin_cases a <;> fin_cases b <;> first | rfl | cases h⟩

/-- The concrete Clifford+T finite gate set `{S, H, CX, T}` indexed by `Fin 4`
(`0 ↦ S`, `1 ↦ H`, `2 ↦ CX`, `3 ↦ T`). -/
noncomputable abbrev cliffordTFiniteGateSet : FiniteGateSet where
  Index := Fin 4
  fintypeIndex := inferInstance
  decidableEqIndex := inferInstance
  encIndex := encFin4
  arity := fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
  gate := fun i => match i with
    | ⟨0, _⟩ => phaseS
    | ⟨1, _⟩ => Gate.hadamard
    | ⟨2, _⟩ => Gate.cnot
    | ⟨3, _⟩ => Gate.phaseT

theorem cliffordTFiniteGateSet_toSet : cliffordTFiniteGateSet.toSet = cliffordTGateSet := by
  ext ⟨k, G⟩
  simp only [FiniteGateSet.toSet_def, cliffordTGateSet_def, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr (Or.inl hi.symm))
    · exact Or.inr (Or.inr (Or.inr hi.symm))
  · rintro (h | h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩

/-- Clifford+T has an exact dyadic presentation over `ℤ[1/2, e^{iπ/4}]`. -/
noncomputable def cliffordTFiniteGateSet_isExactDyadic : cliffordTFiniteGateSet.IsExactDyadic where
  dyadicShift _ := 1
  branchBits := 1
  term := fun i => match i with
    | ⟨0, _⟩ => fun v u =>
      if v 0 = u 0 then (if u 0 then dyadicI else dyadicOne) else dyadicZero
    | ⟨1, _⟩ => fun v u =>
      if v 0 && u 0 then dyadicNegInvSqrt2 else dyadicInvSqrt2
    | ⟨2, _⟩ => fun v u =>
      if v = Function.update u 1 (u 1 ^^ u 0) then dyadicOne else dyadicZero
    | ⟨3, _⟩ => fun v u =>
      if v 0 = u 0 then (if u 0 then dyadicOmega else dyadicOne) else dyadicZero
  entry_eq := fun i v u => by
    fin_cases i
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, phaseS_apply]
      split_ifs
      · exact sum_dyadicI.symm
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, Gate.hadamard_apply]
      cases v 0 <;> cases u 0 <;> simp [sum_dyadicNegInvSqrt2, sum_dyadicInvSqrt2]
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, gate_cnot_apply]
      split_ifs
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm
    · dsimp only [cliffordTFiniteGateSet]
      rw [pow_one, Gate.phaseT_apply]
      split_ifs
      · exact sum_dyadicOmega.symm
      · rw [mul_one]; exact sum_dyadicOne.symm
      · rw [mul_zero]; exact sum_dyadicZero.symm

/-! #### Exact 24-Gate Toffoli Decomposition over Clifford+T (`{S, H, CX, T}`) -/

private def emb1 {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩

private theorem emb1_apply {n : ℕ} (j : Fin n) (i : Fin 1) : emb1 j i = j := rfl

private def emb2 {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hab | exact absurd hij.symm hab⟩

private theorem emb2_apply_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) : emb2 hab 0 = a := rfl
private theorem emb2_apply_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) : emb2 hab 1 = b := rfl

private theorem eval_phaseS_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 phaseS (emb1 j)).eval (ket x) =
      (if x j then omega8 ^ 2 else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one, phaseS_apply, Function.comp_apply, emb1_apply, omega8_sq,
      implies_true]; rfl
  · rw [ite_eq_right hyx, mul_zero]
    split_ifs with h1
    · rw [phaseS_apply]
      simp only [Function.comp_apply, emb1_apply]
      by_cases h2 : y j = x j
      · exfalso; apply hyx; funext k
        by_cases hk : k = j
        · subst hk; exact h2
        · exact h1 k fun ⟨_, hi⟩ => hk hi.symm
      · exact ite_eq_right h2
    · rfl

private theorem eval_phaseT_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 Gate.phaseT (emb1 j)).eval (ket x) =
      (if x j then omega8 else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one, Gate.phaseT_apply, Function.comp_apply, emb1_apply,
      implies_true]; rfl
  · rw [ite_eq_right hyx, mul_zero]
    split_ifs with h1
    · rw [Gate.phaseT_apply]
      simp only [Function.comp_apply, emb1_apply]
      by_cases h2 : y j = x j
      · exfalso; apply hyx; funext k
        by_cases hk : k = j
        · subst hk; exact h2
        · exact h1 k fun ⟨_, hi⟩ => hk hi.symm
      · exact ite_eq_right h2
    · rfl

private theorem eval_cnot_ket {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    (PlacedGate.mk 2 Gate.cnot (emb2 hab)).eval (ket x) =
      ket (Function.update x b (x b ^^ x a)) := by
  have h := PlacedGate.eval_ofPerm_ket_of_update
    (σ := (show Function.Involutive (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0)) from
      fun z => by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
    (emb2 hab) (1 : Fin 2) (fun z => z 1 ^^ z 0) (fun _ => rfl) x
  simpa [Gate.cnot, Gate.ofInvolutive, emb2_apply_zero, emb2_apply_one] using h

private theorem eval_hadamard_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 Gate.hadamard (emb1 j)).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x j false) +
          (if x j then (-1 : ℂ) else 1) • ket (Function.update x j true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  by_cases hoff : ∀ k : Fin n,
      (¬ ∃ i : Fin 1, (PlacedGate.mk 1 Gate.hadamard (emb1 j)).wires i = k) → y k = x k
  · rw [ite_eq_left hoff]
    simp only [PiLp.smul_apply, PiLp.add_apply, ket_apply, smul_eq_mul, Gate.hadamard_apply,
      Function.comp_apply, emb1_apply]
    have hcase : y = Function.update x j (y j) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk, hoff k fun ⟨_, hi⟩ => hk hi.symm]
    rcases Bool.dichotomy (y j) with hyj | hyj
    · have h1 : y = Function.update x j false := by rw [← hyj]; exact hcase
      have h2 : y ≠ Function.update x j true := fun h => by
        have := congrFun h j; simp [hyj] at this
      rw [ite_eq_left h1, ite_eq_right h2]; simp [hyj]
    · have h1 : y ≠ Function.update x j false := fun h => by
        have := congrFun h j; simp [hyj] at this
      have h2 : y = Function.update x j true := by rw [← hyj]; exact hcase
      rw [ite_eq_right h1, ite_eq_left h2]; simp [hyj, mul_comm]
  · rw [ite_eq_right hoff]
    simp only [PiLp.smul_apply, PiLp.add_apply, ket_apply, smul_eq_mul]
    have hne : ∀ b : Bool, y ≠ Function.update x j b := fun b h => by
      apply hoff; intro k hk
      have hkj : k ≠ j := fun h' => hk ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne hkj]
    simp [hne false, hne true]

/-- Middle 22-gate `{S, CX, T}` phase circuit implementing `CCZ` on 3 qubits (`0, 1, 2`). -/
private def cliffordTCczDesc : List (PlacedGateDesc cliffordTFiniteGateSet) :=
  [⟨2, [1, 2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨3, [2]⟩,
   ⟨2, [0, 2]⟩, ⟨3, [2]⟩,
   ⟨2, [1, 2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨0, [2]⟩, ⟨3, [2]⟩,
   ⟨2, [0, 2]⟩, ⟨3, [2]⟩,
   ⟨3, [1]⟩, ⟨2, [0, 1]⟩, ⟨3, [0]⟩,
   ⟨0, [1]⟩, ⟨0, [1]⟩, ⟨0, [1]⟩, ⟨3, [1]⟩, ⟨2, [0, 1]⟩]

/-- Exact 24-gate Clifford+T Toffoli decomposition `H 2; CCZ; H 2` on wires `[0, 1, 2]`. -/
private def cliffordTToffoliDesc : List (PlacedGateDesc cliffordTFiniteGateSet) :=
  [⟨1, [2]⟩] ++ cliffordTCczDesc ++ [⟨1, [2]⟩]

private noncomputable def cliffordTCczCircuit : Circuit 3 :=
  let gS (j : Fin 3) : PlacedGate 3 := ⟨1, phaseS, emb1 j⟩
  let gT (j : Fin 3) : PlacedGate 3 := ⟨1, Gate.phaseT, emb1 j⟩
  let gCX {a b : Fin 3} (h : a ≠ b) : PlacedGate 3 := ⟨2, Gate.cnot, emb2 h⟩
  [gCX (a := 1) (b := 2) (by decide), gS 2, gS 2, gS 2, gT 2,
   gCX (a := 0) (b := 2) (by decide), gT 2,
   gCX (a := 1) (b := 2) (by decide), gS 2, gS 2, gS 2, gT 2,
   gCX (a := 0) (b := 2) (by decide), gT 2,
   gT 1, gCX (a := 0) (b := 1) (by decide), gT 0,
   gS 1, gS 1, gS 1, gT 1, gCX (a := 0) (b := 1) (by decide)]

private theorem update_vec3_1 (a b c d : Bool) : Function.update ![a, b, c] 1 d = ![a, d, c] := by
  funext i; fin_cases i <;> rfl

private theorem update_vec3_2 (a b c d : Bool) : Function.update ![a, b, c] 2 d = ![a, b, d] := by
  funext i; fin_cases i <;> rfl

private theorem cliffordTCczCircuit_eval_ket (x : Fin 3 → Bool) :
    cliffordTCczCircuit.eval (ket x) =
      (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) • ket x := by
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rcases Bool.dichotomy (x 0) with h0 | h0 <;>
  rcases Bool.dichotomy (x 1) with h1 | h1 <;>
  rcases Bool.dichotomy (x 2) with h2 | h2
  all_goals
    rw [hx, h0, h1, h2]
    simp only [cliffordTCczCircuit, Circuit.eval_cons, Circuit.eval_nil,
      eval_cnot_ket, eval_phaseS_ket, eval_phaseT_ket, map_smul, smul_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte,
      update_vec3_1, update_vec3_2, one_mul, mul_one]
  all_goals
    congr 1; ring_nf; rw [omega8_pow_eq_sign_mul]; norm_num

private theorem cliffordTToffoli_desc_toCircuit :
    (CircuitDesc.mk 3 cliffordTToffoliDesc).toCircuit =
      [⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩] ++ cliffordTCczCircuit ++
        [⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩] := by
  have hS (k : ℕ) (hk : k < 3) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨0, [k]⟩ =
        some ⟨1, phaseS, emb1 ⟨k, hk⟩⟩ := by
    classical
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 0 [k]).WellFormed 3 :=
      ⟨rfl, by simp, fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hk⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q; rfl
  have hH (k : ℕ) (hk : k < 3) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨1, [k]⟩ =
        some ⟨1, Gate.hadamard, emb1 ⟨k, hk⟩⟩ := by
    classical
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 1 [k]).WellFormed 3 :=
      ⟨rfl, by simp, fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hk⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q; rfl
  have hT (k : ℕ) (hk : k < 3) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨3, [k]⟩ =
        some ⟨1, Gate.phaseT, emb1 ⟨k, hk⟩⟩ := by
    classical
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 3 [k]).WellFormed 3 :=
      ⟨rfl, by simp, fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hk⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q; rfl
  have hCX (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : (⟨a, ha⟩ : Fin 3) ≠ ⟨b, hb⟩) :
      PlacedGateDesc.toPlacedGate? (A := cliffordTFiniteGateSet) 3 ⟨2, [a, b]⟩ =
        some ⟨2, Gate.cnot, emb2 hab⟩ := by
    classical
    have hne : a ≠ b := fun h => hab (Fin.ext h)
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 2 [a, b]).WellFormed 3 :=
      ⟨rfl, by simp [hne], fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> [exact ha; exact hb]⟩
    rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hwf]
    congr 1; congr 1; ext q; fin_cases q <;> rfl
  simp only [cliffordTToffoliDesc, cliffordTCczDesc, cliffordTCczCircuit, CircuitDesc.toCircuit_def,
    List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil,
    hS 1 (by omega), hS 2 (by omega), hH 2 (by omega),
    hT 0 (by omega), hT 1 (by omega), hT 2 (by omega),
    hCX 1 2 (by omega) (by omega) (by decide),
    hCX 0 2 (by omega) (by omega) (by decide),
    hCX 0 1 (by omega) (by omega) (by decide)]
  rfl

/-- Clifford+T implements both `H` and `TOF` (via the exact 24-gate Toffoli circuit). -/
noncomputable def cliffordTFiniteGateSet_implementsHAndTOF :
    cliffordTFiniteGateSet.ImplementsHAndTOF where
  hGadget := [⟨1, [0]⟩]
  hGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp, fun w hw => by dsimp only; simp at hw; omega⟩
  hGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 1 [0]).WellFormed 1 :=
      ⟨rfl, by simp, fun w hw => by simp at hw; omega⟩
    have hcirc : (CircuitDesc.mk (A := cliffordTFiniteGateSet) 1 [⟨1, [0]⟩]).toCircuit =
        [⟨1, Gate.hadamard, Function.Embedding.refl _⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i; rfl
    rw [hcirc]
  tofGadget := cliffordTToffoliDesc
  tofGadget_wf := by
    intro g hg
    simp only [cliffordTToffoliDesc, cliffordTCczDesc, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, by decide, fun w hw => by
        dsimp only
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        omega⟩
  tofGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    apply Subtype.ext
    ext y x
    have heval :
        (Circuit.eval (CircuitDesc.mk 3 cliffordTToffoliDesc).toCircuit (ket x)).ofLp y =
        (Circuit.eval ([⟨3, Gate.toffoli, Function.Embedding.refl _⟩] : Circuit 3)
          (ket x)).ofLp y := by
      rw [cliffordTToffoli_desc_toCircuit]
      have hH2_sq : ∀ ψ : Qubits 3,
          (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval
            ((PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval ψ) = ψ := fun ψ => by
        have h := congrArg (fun M : Gate 3 => (unitaryEquiv M) ψ)
          (show (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).matrix *
              (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).matrix = 1 by
            simp [PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self])
        simpa [PlacedGate.eval, unitaryEquiv_mul] using h
      have hccz :
          cliffordTCczCircuit.eval
            ((PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval (ket x)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (Function.update x 2 false) +
              (if (x 2 ^^ (x 0 && x 1)) = true then (-1 : ℂ) else 1) •
                ket (Function.update x 2 true)) := by
        rw [eval_hadamard_ket, map_smul, map_add, map_smul,
          cliffordTCczCircuit_eval_ket, cliffordTCczCircuit_eval_ket]
        have hu0 : Function.update x 2 false 0 = x 0 := by simp
        have hu1 : Function.update x 2 false 1 = x 1 := by simp
        have hu2 : Function.update x 2 false 2 = false := by simp
        have hv0 : Function.update x 2 true 0 = x 0 := by simp
        have hv1 : Function.update x 2 true 1 = x 1 := by simp
        have hv2 : Function.update x 2 true 2 = true := by simp
        rw [hu0, hu1, hu2, hv0, hv1, hv2]
        simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul,
          smul_smul]
        have hsign : (if x 2 = true then (-1 : ℂ) else 1) *
            (if (x 0 && x 1) = true then (-1 : ℂ) else 1) =
            (if (x 2 ^^ (x 0 && x 1)) = true then (-1 : ℂ) else 1) := by
          cases x 2 <;> cases x 0 <;> cases x 1 <;> simp
        rw [hsign]
      have hstep :
          Circuit.eval ([⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩] ++ cliffordTCczCircuit ++
              [⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩]) (ket x) =
            ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
        simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
        rw [hccz]
        have hback : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (Function.update x 2 false) +
              (if (x 2 ^^ (x 0 && x 1)) = true then (-1 : ℂ) else 1) •
                ket (Function.update x 2 true)) =
            (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval
              (ket (Function.update x 2 (x 2 ^^ (x 0 && x 1)))) := by
          rw [eval_hadamard_ket]
          simp only [Function.update_idem, Function.update_self]
        rw [hback, hH2_sq]
      rw [hstep]
      have htof : Circuit.eval ([⟨3, Gate.toffoli, Function.Embedding.refl _⟩] : Circuit 3)
          (ket x) = ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
        simp only [Circuit.eval_cons, Circuit.eval_nil]
        have h := PlacedGate.eval_ofPerm_ket_of_update
          (σ := (show Function.Involutive
            (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1))) from
            fun z => by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
          (Function.Embedding.refl (Fin 3)) (2 : Fin 3)
          (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x
        simpa [Gate.toffoli, Gate.ofInvolutive] using h
      rw [htof]
    simpa [Circuit.eval_ket_apply, PlacedGate.eval_ket_apply] using heval

/-! ### Section 3: Theorem 1 — `co-NQP`-Hardness and Completeness of Promise Identity Testing -/

/-- **Theorem 1 Promise Problem (`sections_introduction.tex:60-72`)**:
- Yes-instances: well-formed circuits over `A` semantically equivalent to the identity.
- No-instances: well-formed circuits over `A` that generate both superposition and non-affine
  measurement correlations. -/
@[expose] def PromiseIsIdentity (A : FiniteGateSet) : PromiseProblem (CircuitDesc A) where
  yes := {C | C.WellFormed ∧ IsIdentityCircuit C.toCircuit}
  no := {C | C.WellFormed ∧ CircuitGeneratesSuperposition C.toCircuit ∧
    CircuitGeneratesNonAffineCorrelation C.toCircuit}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 =>
    not_generatesSuperposition_of_isIdentity h1.2 h2.2.1

/-- **Theorem 1 (Hardness, `sections_introduction.tex:60-72`)**: For every finite gate set `A`
implementing `H` and `TOF`, the promise identity-testing problem `PromiseIsIdentity A` is
`co-NQP`-hard. -/
theorem theorem_1_promiseIsIdentity_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF) :
    CoNQPHard (encCircuitDesc A) (PromiseIsIdentity A) := by
  refine coNQPHard_of_polyTimeReducible_IsBalancedCNF
    ⟨fun φ => compileHTOF A hA (reductionCircuitHTOF φ),
     (computableInPolyTime_compileHTOF A hA).comp computableInPolyTime_reductionCircuitHTOF,
     ?_, ?_⟩
  · intro φ hbal
    have hwf := reductionCircuitHTOF_wellFormed φ
    have heq := compileHTOF_circuitEquiv A hA hwf
    refine ⟨compileHTOF_wellFormed A hA hwf,
      heq.trans (reductionCircuitHTOF_isIdentity_of_balanced hbal)⟩
  · intro φ hunbal
    have hwf := reductionCircuitHTOF_wellFormed φ
    have heq := compileHTOF_circuitEquiv A hA hwf
    obtain ⟨hsup, hna⟩ := reductionCircuitHTOF_resources_of_not_balanced hunbal
    exact ⟨compileHTOF_wellFormed A hA hwf,
      heq.generatesSuperposition_iff.mpr hsup,
      heq.generatesNonAffineCorrelation_iff.mpr hna⟩

/-- **Theorem 1 (Completeness, `sections_introduction.tex:60-72`)**: For every finite gate set `A`
implementing `H` and `TOF` with an exact dyadic presentation over `ℤ[1/2, e^{iπ/4}]`,
`PromiseIsIdentity A` is `co-NQP`-complete. -/
theorem theorem_1_promiseIsIdentity_coNQPComplete (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) (hd : A.IsExactDyadic) :
    CoNQPComplete (encCircuitDesc A) (PromiseIsIdentity A) :=
  ⟨mem_PromiseCoNQP_of_sep (isIdentityLang_mem_coNQP A hd) (fun _ h => h)
    (Set.disjoint_left.mpr fun _ h1 h2 => not_generatesSuperposition_of_isIdentity h1.2 h2.2.1),
   theorem_1_promiseIsIdentity_coNQPHard A hA⟩

/-- Theorem 1 instantiated to the `{H, TOF}` gate set. -/
theorem theorem_1_htof_coNQPComplete :
    CoNQPComplete (encCircuitDesc htofFiniteGateSet) (PromiseIsIdentity htofFiniteGateSet) :=
  theorem_1_promiseIsIdentity_coNQPComplete htofFiniteGateSet
    htofFiniteGateSet_implementsHAndTOF htofFiniteGateSet_isExactDyadic

/-- Theorem 1 instantiated to the Clifford+T gate set `{S, H, CX, T}`. -/
theorem theorem_1_cliffordT_coNQPComplete :
    CoNQPComplete (encCircuitDesc cliffordTFiniteGateSet)
      (PromiseIsIdentity cliffordTFiniteGateSet) :=
  theorem_1_promiseIsIdentity_coNQPComplete cliffordTFiniteGateSet
    cliffordTFiniteGateSet_implementsHAndTOF cliffordTFiniteGateSet_isExactDyadic

/-! ### Section 4: Corollary 1 — `co-NQP`-Hardness of Exact Quantum Circuit Optimization -/

/-- Exact `P`-count optimization decision problem (`sections_introduction.tex:74-88`): given a
circuit `C` over `A` and a budget `k : ℕ`, does there exist an equivalent circuit `C'` over `B`
with `resourceCount P C' ≤ k`? -/
@[expose] def OptResourceCount (A : FiniteGateSet) (B : Set (Σ k, Gate k))
    (P : ∀ {n}, PlacedGate n → Prop) : Set (CircuitDesc A × ℕ) :=
  {p | p.1.WellFormed ∧ ∃ C' : Circuit p.1.width,
    C'.IsOver B ∧ CircuitEquiv p.1.toCircuit C' ∧ resourceCount P C' ≤ p.2}

/-- Exact `P`-depth optimization decision problem (`sections_introduction.tex:74-88`): given a
circuit `C` over `A` and a budget `k : ℕ`, does there exist an equivalent circuit `C'` over `B`
with `resourceDepth P C' ≤ k`? -/
@[expose] def OptResourceDepth (A : FiniteGateSet) (B : Set (Σ k, Gate k))
    (P : ∀ {n}, PlacedGate n → Prop) : Set (CircuitDesc A × ℕ) :=
  {p | p.1.WellFormed ∧ ∃ C' : Circuit p.1.width,
    C'.IsOver B ∧ CircuitEquiv p.1.toCircuit C' ∧ resourceDepth P C' ≤ p.2}

/-- Unified `co-NQP`-hardness criterion for exact `P`-count optimization: any resource predicate `P`
whose absence rules out at least one of superposition or non-affine measurement correlations yields
a `co-NQP`-hard count-optimization problem for every input gate set `A` implementing `H` and `TOF`
and every target gate set `B`. -/
theorem optResourceCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) (P : ∀ {n}, PlacedGate n → Prop)
    (hsound : ∀ {n} (C' : Circuit n), (∀ g ∈ C', ¬ P g) →
      ¬ (CircuitGeneratesSuperposition C' ∧ CircuitGeneratesNonAffineCorrelation C')) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat) (OptResourceCount A B P) := by
  rw [← coNQPHard_ofSet_iff]
  refine (theorem_1_promiseIsIdentity_coNQPHard A hA).trans
    ⟨fun C => (C, 0),
     ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0),
     ?_, ?_⟩
  · rintro C ⟨hwf, hid⟩
    exact ⟨hwf, ([] : Circuit C.width), (fun _ hg => nomatch hg), hid, by simp⟩
  · rintro C ⟨_, hsup, hna⟩ ⟨_, C', _, heq, hle⟩
    have hnone : ∀ g ∈ C', ¬ P g :=
      (resourceCount_eq_zero_iff P C').mp (Nat.eq_zero_of_le_zero hle)
    exact hsound C' hnone
      ⟨heq.generatesSuperposition_iff.mp hsup, heq.generatesNonAffineCorrelation_iff.mp hna⟩

/-- Unified `co-NQP`-hardness criterion for exact `P`-depth optimization. -/
theorem optResourceDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) (P : ∀ {n}, PlacedGate n → Prop)
    (harity : ∀ {n} (g : PlacedGate n), P g → 0 < g.arity)
    (hsound : ∀ {n} (C' : Circuit n), (∀ g ∈ C', ¬ P g) →
      ¬ (CircuitGeneratesSuperposition C' ∧ CircuitGeneratesNonAffineCorrelation C')) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat) (OptResourceDepth A B P) := by
  rw [← coNQPHard_ofSet_iff]
  refine (theorem_1_promiseIsIdentity_coNQPHard A hA).trans
    ⟨fun C => (C, 0),
     ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0),
     ?_, ?_⟩
  · rintro C ⟨hwf, hid⟩
    exact ⟨hwf, ([] : Circuit C.width), (fun _ hg => nomatch hg), hid, by simp⟩
  · rintro C ⟨_, hsup, hna⟩ ⟨_, C', _, heq, hle⟩
    have hnone : ∀ g ∈ C', ¬ P g :=
      (resourceDepth_eq_zero_iff fun g _ hPg => harity g hPg).mp (Nat.eq_zero_of_le_zero hle)
    exact hsound C' hnone
      ⟨heq.generatesSuperposition_iff.mp hsup, heq.generatesNonAffineCorrelation_iff.mp hna⟩

/-- **Corollary 1 (Non-identity gate count)**: Exact non-identity gate count optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonIdentityCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isNonIdentityGate) :=
  optResourceCount_coNQPHard A hA B isNonIdentityGate fun _ hnone ⟨hsup, _⟩ =>
    not_generatesSuperposition_of_isIdentity
      (isIdentityCircuit_of_forall_isIdentityGate fun g hg =>
        by_contra fun hni => hnone g hg hni) hsup

/-- **Corollary 1 (Non-identity gate depth)**: Exact non-identity gate depth optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonIdentityDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isNonIdentityGate) :=
  optResourceDepth_coNQPHard A hA B isNonIdentityGate
    (fun _ h => arity_pos_of_isNonIdentityGate h)
    fun _ hnone ⟨hsup, _⟩ =>
      not_generatesSuperposition_of_isIdentity
        (isIdentityCircuit_of_forall_isIdentityGate fun g hg =>
          by_contra fun hni => hnone g hg hni) hsup

/-- **Corollary 1 (Non-Clifford gate count)**: Exact non-Clifford gate count optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonCliffordCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isNonCliffordGate) :=
  optResourceCount_coNQPHard A hA B isNonCliffordGate fun _ hnone ⟨_, hna⟩ =>
    not_generatesNonAffineCorrelation_of_forall_clifford
      (fun g hg => by_contra fun hnc => hnone g hg hnc) hna

/-- **Corollary 1 (Non-Clifford gate depth)**: Exact non-Clifford gate depth optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonCliffordDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isNonCliffordGate) :=
  optResourceDepth_coNQPHard A hA B isNonCliffordGate
    (fun _ h => arity_pos_of_isNonCliffordGate h)
    fun _ hnone ⟨_, hna⟩ =>
      not_generatesNonAffineCorrelation_of_forall_clifford
        (fun g hg => by_contra fun hnc => hnone g hg hnc) hna

/-- **Corollary 1 (Superposition gate count)**: Exact superposition-generating gate count
optimization is `co-NQP`-hard. -/
theorem corollary_1_superpositionCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isSuperpositionGate) :=
  optResourceCount_coNQPHard A hA B isSuperpositionGate fun _ hnone ⟨hsup, _⟩ =>
    not_generatesSuperposition_of_forall_not hnone hsup

/-- **Corollary 1 (Superposition gate depth)**: Exact superposition-generating gate depth
optimization is `co-NQP`-hard. -/
theorem corollary_1_superpositionDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isSuperpositionGate) :=
  optResourceDepth_coNQPHard A hA B isSuperpositionGate
    (fun _ h => arity_pos_of_isSuperpositionGate h)
    fun _ hnone ⟨hsup, _⟩ =>
      not_generatesSuperposition_of_forall_not hnone hsup

/-- **Corollary 1 (Entanglement gate count)**: Exact entanglement-generating gate count
optimization is `co-NQP`-hard. -/
theorem corollary_1_entanglementCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isEntanglementGate) :=
  optResourceCount_coNQPHard A hA B isEntanglementGate fun _ hnone ⟨_, hna⟩ =>
    not_generatesEntanglement_of_forall_not hnone hna.generatesEntanglement

/-- **Corollary 1 (Entanglement gate depth)**: Exact entanglement-generating gate depth
optimization is `co-NQP`-hard. -/
theorem corollary_1_entanglementDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isEntanglementGate) :=
  optResourceDepth_coNQPHard A hA B isEntanglementGate
    (fun _ h => arity_pos_of_isEntanglementGate h)
    fun _ hnone ⟨_, hna⟩ =>
      not_generatesEntanglement_of_forall_not hnone hna.generatesEntanglement

/-! #### Concrete Examples: T-Count/T-Depth (Clifford+T) and H-Count/H-Depth (`{H, TOF}`) -/

private theorem place_refl_eq {k : ℕ} (G : Gate k) :
    place (Function.Embedding.refl (Fin k)) G = G := by
  apply Subtype.ext; ext y x
  simp [place_apply]; rfl

private theorem isCliffordGate_of_mem {k : ℕ} {G : Gate k}
    (hG : (⟨k, G⟩ : Σ m, Gate m) ∈ cliffordGateSet) : IsCliffordGate G := by
  refine ⟨[⟨k, G, Function.Embedding.refl _⟩], ?_, 0, ?_⟩
  · intro g hg; obtain rfl := List.mem_singleton.mp hg; exact hG
  · simp [Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix, place_refl_eq]

theorem isCliffordGate_phaseS : IsCliffordGate phaseS :=
  isCliffordGate_of_mem (Or.inl rfl)

theorem isCliffordGate_hadamard : IsCliffordGate Gate.hadamard :=
  isCliffordGate_of_mem (Or.inr (Or.inl rfl))

theorem isCliffordGate_cnot : IsCliffordGate Gate.cnot :=
  isCliffordGate_of_mem (Or.inr (Or.inr rfl))

/-- The `T` gate is non-Clifford (`T |+⟩` is not an affine-quadratic stabilizer state). -/
theorem not_isCliffordGate_phaseT : ¬ IsCliffordGate Gate.phaseT := by
  intro hT
  have hplus : IsAffineQuadratic (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3))) :=
    isAffineQuadratic_cliffordProductVec _
  have hTplus : IsAffineQuadratic
      ((PlacedGate.mk 1 Gate.phaseT (Function.Embedding.refl _)).eval
        (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3)))) :=
    hplus.eval_cliffordGate hT
  set ψ := (PlacedGate.mk 1 Gate.phaseT (Function.Embedding.refl _)).eval
    (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3)))
  have hamp (b : Bool) : ψ.ofLp (fun _ => b) =
      (if b then omega8 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    change (((PlacedGate.mk 1 Gate.phaseT (Function.Embedding.refl _)).matrix :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).mulVec
      (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3))).ofLp) (fun _ => b) = _
    rw [PlacedGate.matrix, place_refl_eq, Matrix.mulVec, dotProduct, sum_fin1_bool]
    simp only [Gate.phaseT_apply, cliffordProductVec_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]
    cases b <;> simp [omega8_def]
  have h0 : ψ.ofLp (fun _ => false) ≠ 0 := by
    simp only [hamp false, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  have h1 : ψ.ofLp (fun _ => true) ≠ 0 := by
    simp only [hamp true, ↓reduceIte]
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))))
    rw [omega8_def]; exact Complex.exp_ne_zero _
  obtain ⟨c, a, K, _, _, _, _, hform⟩ := hTplus
  have hpow4 : ∀ z : Fin 1 → Bool, ψ.ofLp z ≠ 0 → ψ.ofLp z ^ 4 = c ^ 4 := fun z hz => by
    have hfz := hform z
    by_cases hmem : vecToZ2 z + a ∈ K
    · rw [ite_eq_left hmem] at hfz
      rw [hfz, mul_pow]
      have hi4 : ∀ b : ZMod 4, iPow b ^ 4 = 1 := fun b => by
        rw [iPow_def, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
      rw [hi4, mul_one]
    · rw [ite_eq_right hmem] at hfz; exact absurd hfz hz
  have heq4 : ψ.ofLp (fun _ => true) ^ 4 = ψ.ofLp (fun _ => false) ^ 4 := by
    rw [hpow4 _ h1, hpow4 _ h0]
  simp only [hamp true, hamp false, Bool.false_eq_true, ↓reduceIte, mul_pow, one_mul,
    omega8_pow_four] at heq4
  have hnz : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4) ≠ 0 :=
    pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))))
  have hneg : (-1 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 =
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 := by simpa using heq4
  have h1m1 : (-1 : ℂ) = 1 := mul_right_cancel₀ hnz hneg
  norm_num at h1m1

/-- Predicate matching `T` gates (`Gate.phaseT`). -/
@[expose] def isTGate {n : ℕ} (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.phaseT⟩

/-- Predicate matching Hadamard gates (`Gate.hadamard`). -/
@[expose] def isHGate {n : ℕ} (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩

theorem isNonCliffordGate_iff_isTGate_of_mem_cliffordT {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordTGateSet) :
    isNonCliffordGate g ↔ isTGate g := by
  simp only [cliffordTGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isNonCliffordGate_iff, isTGate] at hg ⊢
  rcases hg with h | h | h | h
  · cases h
    have hne : phaseS ≠ Gate.phaseT :=
      fun he => not_isCliffordGate_phaseT (he ▸ isCliffordGate_phaseS)
    simp [isCliffordGate_phaseS, hne]
  · cases h
    have hne : Gate.hadamard ≠ Gate.phaseT :=
      fun he => not_isCliffordGate_phaseT (he ▸ isCliffordGate_hadamard)
    simp [isCliffordGate_hadamard, hne]
  · cases h
    simp [isCliffordGate_cnot]
  · cases h
    simp [not_isCliffordGate_phaseT]

theorem isSuperpositionGate_iff_isHGate_of_mem_htof {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ htofGateSet) :
    isSuperpositionGate g ↔ isHGate g := by
  simp only [htofGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isSuperpositionGate_iff, isHGate] at hg ⊢
  rcases hg with h | h
  · cases h; simp [hadamard_generatesSuperposition]
  · cases h; simp [not_generatesSuperposition_toffoli]

/-- **Corollary 1 (T-count over Clifford+T, `sections_introduction.tex:87-88`)**: Exact T-count
optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_tCount_cliffordT_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc cliffordTFiniteGateSet) encNat)
      (OptResourceCount cliffordTFiniteGateSet cliffordTGateSet isTGate) := by
  have heq : OptResourceCount cliffordTFiniteGateSet cliffordTGateSet isTGate =
      OptResourceCount cliffordTFiniteGateSet cliffordTGateSet isNonCliffordGate := by
    ext ⟨C, k⟩
    simp only [OptResourceCount, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun C' => and_congr_right fun hOver =>
      and_congr_right fun _ => ?_
    have hrc : resourceCount isTGate C' = resourceCount isNonCliffordGate C' := by
      classical
      rw [resourceCount_def, resourceCount_def]
      refine List.countP_congr fun g hg => ?_
      simp only [isNonCliffordGate_iff_isTGate_of_mem_cliffordT (hOver g hg)]
    rw [hrc]
  rw [heq]
  exact corollary_1_nonCliffordCount_coNQPHard cliffordTFiniteGateSet
    cliffordTFiniteGateSet_implementsHAndTOF cliffordTGateSet

/-- **Corollary 1 (T-depth over Clifford+T, `sections_introduction.tex:87-88`)**: Exact T-depth
optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_tDepth_cliffordT_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc cliffordTFiniteGateSet) encNat)
      (OptResourceDepth cliffordTFiniteGateSet cliffordTGateSet isTGate) := by
  have heq : OptResourceDepth cliffordTFiniteGateSet cliffordTGateSet isTGate =
      OptResourceDepth cliffordTFiniteGateSet cliffordTGateSet isNonCliffordGate := by
    ext ⟨C, k⟩
    simp only [OptResourceDepth, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun C' => and_congr_right fun hOver =>
      and_congr_right fun _ => ?_
    have hrd : resourceDepth isTGate C' = resourceDepth isNonCliffordGate C' := by
      rw [resourceDepth_def, resourceDepth_def]
      have hfold : ∀ (L : Circuit C.width) (d : Fin C.width → ℕ), L.IsOver cliffordTGateSet →
          L.foldl (resourceDepthStep isTGate) d =
            L.foldl (resourceDepthStep isNonCliffordGate) d := by
        intro L
        induction L with
        | nil => intro _ _; rfl
        | cons g L ih =>
          intro d hL
          have hstep : resourceDepthStep isTGate d g = resourceDepthStep isNonCliffordGate d g := by
            classical
            funext q
            simp only [resourceDepthStep_def,
              isNonCliffordGate_iff_isTGate_of_mem_cliffordT (hL g (List.mem_cons_self ..))]
          rw [List.foldl_cons, List.foldl_cons, hstep]
          exact ih _ fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
      rw [hfold C' _ hOver]
    rw [hrd]
  rw [heq]
  exact corollary_1_nonCliffordDepth_coNQPHard cliffordTFiniteGateSet
    cliffordTFiniteGateSet_implementsHAndTOF cliffordTGateSet

/-- **Corollary 1 (H-count over `{H, TOF}`, `sections_introduction.tex:87-88`)**: Exact H-count
optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_hCount_htof_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc htofFiniteGateSet) encNat)
      (OptResourceCount htofFiniteGateSet htofGateSet isHGate) := by
  have heq : OptResourceCount htofFiniteGateSet htofGateSet isHGate =
      OptResourceCount htofFiniteGateSet htofGateSet isSuperpositionGate := by
    ext ⟨C, k⟩
    simp only [OptResourceCount, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun C' => and_congr_right fun hOver =>
      and_congr_right fun _ => ?_
    have hrc : resourceCount isHGate C' = resourceCount isSuperpositionGate C' := by
      classical
      rw [resourceCount_def, resourceCount_def]
      refine List.countP_congr fun g hg => ?_
      simp only [isSuperpositionGate_iff_isHGate_of_mem_htof (hOver g hg)]
    rw [hrc]
  rw [heq]
  exact corollary_1_superpositionCount_coNQPHard htofFiniteGateSet
    htofFiniteGateSet_implementsHAndTOF htofGateSet

/-- **Corollary 1 (H-depth over `{H, TOF}`, `sections_introduction.tex:87-88`)**: Exact H-depth
optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_hDepth_htof_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc htofFiniteGateSet) encNat)
      (OptResourceDepth htofFiniteGateSet htofGateSet isHGate) := by
  have heq : OptResourceDepth htofFiniteGateSet htofGateSet isHGate =
      OptResourceDepth htofFiniteGateSet htofGateSet isSuperpositionGate := by
    ext ⟨C, k⟩
    simp only [OptResourceDepth, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun C' => and_congr_right fun hOver =>
      and_congr_right fun _ => ?_
    have hrd : resourceDepth isHGate C' = resourceDepth isSuperpositionGate C' := by
      rw [resourceDepth_def, resourceDepth_def]
      have hfold : ∀ (L : Circuit C.width) (d : Fin C.width → ℕ), L.IsOver htofGateSet →
          L.foldl (resourceDepthStep isHGate) d =
            L.foldl (resourceDepthStep isSuperpositionGate) d := by
        intro L
        induction L with
        | nil => intro _ _; rfl
        | cons g L ih =>
          intro d hL
          have hstep : resourceDepthStep isHGate d g =
              resourceDepthStep isSuperpositionGate d g := by
            classical
            funext q
            simp only [resourceDepthStep_def,
              isSuperpositionGate_iff_isHGate_of_mem_htof (hL g (List.mem_cons_self ..))]
          rw [List.foldl_cons, List.foldl_cons, hstep]
          exact ih _ fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
      rw [hfold C' _ hOver]
    rw [hrd]
  rw [heq]
  exact corollary_1_superpositionDepth_coNQPHard htofFiniteGateSet
    htofFiniteGateSet_implementsHAndTOF htofGateSet

end Papers.arxiv_2510_16420

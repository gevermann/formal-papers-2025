module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a009.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Binary Circuit Conversion and Complexity Measures (Section 2.3)

This module proves the binary conversion results of Section 2.3 (`toBinSemigroupCircuit`,
`ofBinSemigroupCircuit`, `toBinaryDAG` with wire size `≤ 2 * C.wireSize`), constructs the direct
`oneCount`-wire circuit `directOfMatrix`, and defines the complexity measures
`linearOpComplexity`, `binaryLinearOpComplexity`, and `binaryRangeComplexity`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

namespace SemigroupDAGCircuit

/-! ### Section 2.3: Binary Circuit Conversion (factor `≤ 2` wire overhead) -/

/-- Append a fold of a nonempty list of wires using binary `mul` gates onto an existing
`Program semigroupBinarySig n k`. Returns the extended program size, program, result wire,
and embedding of prior gate indices. -/
private def foldWiresAux {n : ℕ} :
    ∀ {k : ℕ} (_p : Program semigroupBinarySig n k) (ws : List (Wire n k)), ws ≠ [] →
      Σ k' : ℕ, Program semigroupBinarySig n k' × Wire n k' × (Fin k → Fin k')
  | k, _p, [], h => absurd rfl h
  | k, p, [w], _ => ⟨k, p, w, id⟩
  | k, p, w₁ :: w₂ :: t, _ =>
    let line : Line semigroupBinarySig n k := ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
    let p₁ : Program semigroupBinarySig n (k + 1) := p.gate line
    let res := foldWiresAux p₁ (.gate (Fin.last k) :: t.map Wire.castSucc) (List.cons_ne_nil _ _)
    ⟨res.1, res.2.1, res.2.2.1, fun g ↦ res.2.2.2 (Fin.castSucc g)⟩
termination_by _ _ ws _ => ws.length

private theorem listProd_congr {S : Type*} [Semigroup S] {l₁ l₂ : List S} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : listProd l₁ h₁ = listProd l₂ h₂ := by
  subst h; rfl

private theorem foldWiresAux_size {n : ℕ} :
    ∀ (len : ℕ) {k : ℕ} (p : Program semigroupBinarySig n k) (ws : List (Wire n k))
      (_hlen : ws.length = len) (hws : ws ≠ []),
      (foldWiresAux p ws hws).1 = k + (ws.length - 1) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro k p ws hlen hws
    cases ws with
    | nil => exact absurd rfl hws
    | cons w₁ t =>
      cases t with
      | nil =>
        rw [foldWiresAux]
        simp
      | cons w₂ t' =>
        let line : Line semigroupBinarySig n k := ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
        let p₁ : Program semigroupBinarySig n (k + 1) := p.gate line
        let ws₁ : List (Wire n (k + 1)) := .gate (Fin.last k) :: t'.map Wire.castSucc
        have hlt : ws₁.length < len := by
          simp only [ws₁, List.length_cons, List.length_map]
          simp only [List.length_cons] at hlen
          omega
        have h1 := ih ws₁.length hlt p₁ ws₁ rfl (List.cons_ne_nil _ _)
        rw [foldWiresAux]
        dsimp only
        rw [h1]
        simp only [ws₁, List.length_cons, List.length_map]
        omega

private theorem foldWiresAux_eval {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) :
    ∀ (len : ℕ) {k : ℕ} (p : Program semigroupBinarySig n k) (ws : List (Wire n k))
      (_hlen : ws.length = len) (hws : ws ≠ []),
      let res := foldWiresAux p ws hws
      (∀ g : Fin k,
        res.2.1.trace (binSemigroupInterp S) x (.gate (res.2.2.2 g)) =
          p.trace (binSemigroupInterp S) x (.gate g)) ∧
      res.2.1.trace (binSemigroupInterp S) x res.2.2.1 =
        listProd (ws.map (p.trace (binSemigroupInterp S) x)) (by simpa using hws) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro k p ws hlen hws
    cases ws with
    | nil => exact absurd rfl hws
    | cons w₁ t =>
      cases t with
      | nil =>
        refine ⟨fun g ↦ ?_, ?_⟩
        · rw [foldWiresAux]; rfl
        · rw [foldWiresAux]
          exact (listProd_singleton (p.trace (binSemigroupInterp S) x w₁)).symm
      | cons w₂ t' =>
        let line : Line semigroupBinarySig n k := ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
        let p₁ : Program semigroupBinarySig n (k + 1) := p.gate line
        let ws₁ : List (Wire n (k + 1)) := .gate (Fin.last k) :: t'.map Wire.castSucc
        have hlt : ws₁.length < len := by
          simp only [ws₁, List.length_cons, List.length_map]
          simp only [List.length_cons] at hlen
          omega
        have hih := ih ws₁.length hlt p₁ ws₁ rfl (List.cons_ne_nil _ _)
        refine ⟨fun g ↦ ?_, ?_⟩
        · rw [foldWiresAux]
          dsimp only
          have h1 := hih.1 (Fin.castSucc g)
          have hcs := Program.trace_gate_castSucc p line (binSemigroupInterp S) x (.gate g)
          exact h1.trans hcs
        · rw [foldWiresAux]
          dsimp only
          have h2 := hih.2
          have hstep : p₁.trace (binSemigroupInterp S) x (.gate (Fin.last k)) =
              p.trace (binSemigroupInterp S) x w₁ * p.trace (binSemigroupInterp S) x w₂ := by
            rw [Program.trace_gate_last]
            simp [line, binSemigroupInterp_mul]
          have hweak : ∀ w : Wire n k,
              p₁.trace (binSemigroupInterp S) x w.castSucc =
                p.trace (binSemigroupInterp S) x w :=
            fun w ↦ Program.trace_gate_castSucc p line (binSemigroupInterp S) x w
          have hmap_t' : (t'.map Wire.castSucc).map (p₁.trace (binSemigroupInterp S) x) =
              t'.map (p.trace (binSemigroupInterp S) x) := by
            rw [List.map_map]
            exact List.map_congr_left fun w _ ↦ hweak w
          rw [h2]
          cases t' with
          | nil =>
            simp only [ws₁, List.map_cons, List.map_nil, listProd_singleton, hstep,
              listProd_cons_cons]
          | cons w₃ t'' =>
            have hmap_eq : ws₁.map (p₁.trace (binSemigroupInterp S) x) =
                (p.trace (binSemigroupInterp S) x w₁ * p.trace (binSemigroupInterp S) x w₂) ::
                  (w₃ :: t'').map (p.trace (binSemigroupInterp S) x) := by
              rw [show ws₁ = .gate (Fin.last k) :: (w₃ :: t'').map Wire.castSucc from rfl,
                List.map_cons, hstep, hmap_t']
            have hres := listProd_congr hmap_eq (by simp [ws₁]) (List.cons_ne_nil _ _)
            rw [hres]
            have hcons := listProd_cons_cons
              (p.trace (binSemigroupInterp S) x w₁ * p.trace (binSemigroupInterp S) x w₂)
              (p.trace (binSemigroupInterp S) x w₃)
              (t''.map (p.trace (binSemigroupInterp S) x))
            calc
              listProd ((p.trace (binSemigroupInterp S) x w₁ *
                  p.trace (binSemigroupInterp S) x w₂) ::
                (w₃ :: t'').map (p.trace (binSemigroupInterp S) x)) (List.cons_ne_nil _ _)
                  = (p.trace (binSemigroupInterp S) x w₁ * p.trace (binSemigroupInterp S) x w₂) *
                      listProd ((w₃ :: t'').map (p.trace (binSemigroupInterp S) x))
                        (List.cons_ne_nil _ _) := hcons
              _ = p.trace (binSemigroupInterp S) x w₁ *
                    (p.trace (binSemigroupInterp S) x w₂ *
                      listProd ((w₃ :: t'').map (p.trace (binSemigroupInterp S) x))
                        (List.cons_ne_nil _ _)) := mul_assoc _ _ _
              _ = listProd ((w₁ :: w₂ :: w₃ :: t'').map (p.trace (binSemigroupInterp S) x))
                    (by simp) := by
                  simp only [List.map_cons, listProd_cons_cons]

private def buildPrefixBinProg {n m : ℕ} (C : SemigroupDAGCircuit n m) :
    (r : ℕ) → r ≤ C.numInternal →
      Σ k : ℕ, Program semigroupBinarySig n k × (Fin r → Wire n k)
  | 0, _ => ⟨0, .empty, fun g ↦ g.elim0⟩
  | r + 1, hr =>
    let prev := buildPrefixBinProg C r (Nat.le_of_succ_le hr)
    let g : Fin C.numInternal := ⟨r, hr⟩
    let ws : List (Wire n prev.1) := (C.gateInputs g).map fun w ↦
      match w with
      | .inl j => .input j
      | .inr p => prev.2.2 p
    let res := foldWiresAux prev.2.1 ws (by simpa [ws] using C.gateInputs_ne_nil g)
    let liftWire : Wire n prev.1 → Wire n res.1 := fun w ↦
      match w with
      | .input j => .input j
      | .gate q => .gate (res.2.2.2 q)
    ⟨res.1, res.2.1, fun idx ↦
      if h : idx.val < r then liftWire (prev.2.2 ⟨idx.val, h⟩) else res.2.2.1⟩

private theorem buildPrefixBinProg_size {n m : ℕ} (C : SemigroupDAGCircuit n m) :
    ∀ (r : ℕ) (hr : r ≤ C.numInternal),
      (buildPrefixBinProg C r hr).1 =
        ∑ g : Fin r, ((C.gateInputs ⟨g.val, lt_of_lt_of_le g.isLt hr⟩).length - 1) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hprev := ih (Nat.le_of_succ_le hr)
    let prev := buildPrefixBinProg C r (Nat.le_of_succ_le hr)
    let g : Fin C.numInternal := ⟨r, hr⟩
    let ws : List (Wire n prev.1) := (C.gateInputs g).map fun w ↦
      match w with
      | .inl j => .input j
      | .inr p => prev.2.2 p
    have hfold := foldWiresAux_size ws.length prev.2.1 ws rfl
      (by simpa [ws] using C.gateInputs_ne_nil g)
    have hlen : ws.length = (C.gateInputs g).length := List.length_map _
    change (foldWiresAux prev.2.1 ws _).1 = _
    rw [hfold, hlen, hprev, Fin.sum_univ_castSucc]
    rfl

private theorem buildPrefixBinProg_eval {S : Type*} [Semigroup S] {n m : ℕ}
    (C : SemigroupDAGCircuit n m) (x : Fin n → S) :
    ∀ (r : ℕ) (hr : r ≤ C.numInternal) (idx : Fin r),
      (buildPrefixBinProg C r hr).2.1.trace (binSemigroupInterp S) x
          ((buildPrefixBinProg C r hr).2.2 idx) =
        C.evalInternal x idx.val (lt_of_lt_of_le idx.isLt hr) := by
  intro r
  induction r with
  | zero => intro _ idx; exact idx.elim0
  | succ r ih =>
    intro hr idx
    have hprev := ih (Nat.le_of_succ_le hr)
    let prev := buildPrefixBinProg C r (Nat.le_of_succ_le hr)
    let g : Fin C.numInternal := ⟨r, hr⟩
    let ws : List (Wire n prev.1) := (C.gateInputs g).map fun w ↦
      match w with
      | .inl j => .input j
      | .inr p => prev.2.2 p
    have hws_ne : ws ≠ [] := by simpa [ws] using C.gateInputs_ne_nil g
    let res := foldWiresAux prev.2.1 ws hws_ne
    have hfold := foldWiresAux_eval x ws.length prev.2.1 ws rfl hws_ne
    by_cases hlt : idx.val < r
    · change res.2.1.trace (binSemigroupInterp S) x
          (if h : idx.val < r then _ else _) = _
      simp only [hlt, ↓reduceDIte]
      have htr : ∀ w : Wire n prev.1,
          res.2.1.trace (binSemigroupInterp S) x
            (match w with
             | .input j => .input j
             | .gate q => .gate (res.2.2.2 q)) =
            prev.2.1.trace (binSemigroupInterp S) x w := by
        intro w
        cases w with
        | input j => rfl
        | gate q => exact hfold.1 q
      rw [htr, hprev ⟨idx.val, hlt⟩]
    · have heq : idx.val = r := by omega
      change res.2.1.trace (binSemigroupInterp S) x
          (if h : idx.val < r then _ else _) = _
      simp only [hlt, ↓reduceDIte]
      rw [hfold.2]
      have heval : C.evalInternal x idx.val (lt_of_lt_of_le idx.isLt hr) =
          C.evalInternal x r hr := by
        cases idx with
        | mk iv hiv =>
          dsimp only at heq
          subst heq
          rfl
      rw [heval, evalInternal_eq]
      apply listProd_congr _ _ _
      simp only [ws, g, List.map_map]
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl j => rfl
      | inr p => exact hprev p

private def addOutputsBinProg {n m : ℕ} (C : SemigroupDAGCircuit n m)
    {k : ℕ} (p : Program semigroupBinarySig n k) (gWires : Fin C.numInternal → Wire n k) :
    (r : ℕ) → r ≤ m →
      Σ k' : ℕ, Program semigroupBinarySig n k' × (Fin r → Wire n k') × (Fin k → Fin k')
  | 0, _ => ⟨k, p, fun i ↦ i.elim0, id⟩
  | r + 1, hr =>
    let prev := addOutputsBinProg C p gWires r (Nat.le_of_succ_le hr)
    let liftPrev : Wire n k → Wire n prev.1 := fun w ↦
      match w with
      | .input j => .input j
      | .gate q => .gate (prev.2.2.2 q)
    let i : Fin m := ⟨r, hr⟩
    let ws : List (Wire n prev.1) := (C.outInputs i).map fun w ↦
      match w with
      | .inl j => .input j
      | .inr g => liftPrev (gWires g)
    let res := foldWiresAux prev.2.1 ws (by simpa [ws] using C.outInputs_ne_nil i)
    let liftRes : Wire n prev.1 → Wire n res.1 := fun w ↦
      match w with
      | .input j => .input j
      | .gate q => .gate (res.2.2.2 q)
    ⟨res.1, res.2.1,
      fun idx ↦ if h : idx.val < r then liftRes (prev.2.2.1 ⟨idx.val, h⟩) else res.2.2.1,
      fun q ↦ res.2.2.2 (prev.2.2.2 q)⟩

private theorem addOutputsBinProg_size {n m : ℕ} (C : SemigroupDAGCircuit n m)
    {k : ℕ} (p : Program semigroupBinarySig n k) (gWires : Fin C.numInternal → Wire n k) :
    ∀ (r : ℕ) (hr : r ≤ m),
      (addOutputsBinProg C p gWires r hr).1 =
        k + ∑ i : Fin r, ((C.outInputs ⟨i.val, lt_of_lt_of_le i.isLt hr⟩).length - 1) := by
  intro r
  induction r with
  | zero => intro _; simp [addOutputsBinProg]
  | succ r ih =>
    intro hr
    have hprev := ih (Nat.le_of_succ_le hr)
    let prev := addOutputsBinProg C p gWires r (Nat.le_of_succ_le hr)
    let liftPrev : Wire n k → Wire n prev.1 := fun w ↦
      match w with
      | .input j => .input j
      | .gate q => .gate (prev.2.2.2 q)
    let i : Fin m := ⟨r, hr⟩
    let ws : List (Wire n prev.1) := (C.outInputs i).map fun w ↦
      match w with
      | .inl j => .input j
      | .inr g => liftPrev (gWires g)
    have hfold := foldWiresAux_size ws.length prev.2.1 ws rfl
      (by simpa [ws] using C.outInputs_ne_nil i)
    have hlen : ws.length = (C.outInputs i).length := List.length_map _
    change (foldWiresAux prev.2.1 ws _).1 = _
    rw [hfold, hlen, hprev, Fin.sum_univ_castSucc, add_assoc]
    rfl

private theorem addOutputsBinProg_eval {S : Type*} [Semigroup S] {n m : ℕ}
    (C : SemigroupDAGCircuit n m) (x : Fin n → S)
    {k : ℕ} (p : Program semigroupBinarySig n k) (gWires : Fin C.numInternal → Wire n k)
    (hg : ∀ g : Fin C.numInternal,
      p.trace (binSemigroupInterp S) x (gWires g) = C.evalInternal x g.val g.isLt) :
    ∀ (r : ℕ) (hr : r ≤ m),
      let res := addOutputsBinProg C p gWires r hr
      (∀ q : Fin k,
        res.2.1.trace (binSemigroupInterp S) x (.gate (res.2.2.2 q)) =
          p.trace (binSemigroupInterp S) x (.gate q)) ∧
      (∀ idx : Fin r,
        res.2.1.trace (binSemigroupInterp S) x (res.2.2.1 idx) =
          C.eval x ⟨idx.val, lt_of_lt_of_le idx.isLt hr⟩) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun _ ↦ rfl, fun idx ↦ idx.elim0⟩
  | succ r ih =>
    intro hr
    have hprev := ih (Nat.le_of_succ_le hr)
    let prev := addOutputsBinProg C p gWires r (Nat.le_of_succ_le hr)
    let liftPrev : Wire n k → Wire n prev.1 := fun w ↦
      match w with
      | .input j => .input j
      | .gate q => .gate (prev.2.2.2 q)
    let i : Fin m := ⟨r, hr⟩
    let ws : List (Wire n prev.1) := (C.outInputs i).map fun w ↦
      match w with
      | .inl j => .input j
      | .inr g => liftPrev (gWires g)
    have hws_ne : ws ≠ [] := by simpa [ws] using C.outInputs_ne_nil i
    let res := foldWiresAux prev.2.1 ws hws_ne
    have hfold := foldWiresAux_eval x ws.length prev.2.1 ws rfl hws_ne
    refine ⟨fun q ↦ (hfold.1 (prev.2.2.2 q)).trans (hprev.1 q), fun idx ↦ ?_⟩
    by_cases hlt : idx.val < r
    · change res.2.1.trace (binSemigroupInterp S) x
          (if h : idx.val < r then _ else _) = _
      simp only [hlt, ↓reduceDIte]
      have htr : ∀ w : Wire n prev.1,
          res.2.1.trace (binSemigroupInterp S) x
            (match w with
             | .input j => .input j
             | .gate q => .gate (res.2.2.2 q)) =
            prev.2.1.trace (binSemigroupInterp S) x w := by
        intro w
        cases w with
        | input j => rfl
        | gate q => exact hfold.1 q
      rw [htr, hprev.2 ⟨idx.val, hlt⟩]
    · have heq : idx.val = r := by omega
      change res.2.1.trace (binSemigroupInterp S) x
          (if h : idx.val < r then _ else _) = _
      simp only [hlt, ↓reduceDIte]
      rw [hfold.2]
      have htrPrev : ∀ w : Wire n k,
          prev.2.1.trace (binSemigroupInterp S) x (liftPrev w) =
            p.trace (binSemigroupInterp S) x w := by
        intro w
        cases w with
        | input j => rfl
        | gate q => exact hprev.1 q
      have hmap : ws.map (prev.2.1.trace (binSemigroupInterp S) x) =
          (C.outInputs i).map (C.evalWire x) := by
        simp only [ws, List.map_map]
        refine List.map_congr_left fun w _ ↦ ?_
        cases w with
        | inl j => simp
        | inr g =>
          simp only [Function.comp_apply, evalWire_inr, htrPrev]
          exact hg g
      have heval : C.eval x ⟨idx.val, lt_of_lt_of_le idx.isLt hr⟩ = C.eval x i := by
        congr 1; exact Fin.ext heq
      rw [heval, eval_eq]
      exact listProd_congr hmap _ _

/-- Convert any general fan-in `SemigroupDAGCircuit n m` into an equivalent
`BinSemigroupCircuit n m` (`Cslib.Circuits.Circuit`) with at most `C.wireSize` binary gates
(Section 2.3). -/
def toBinSemigroupCircuit {n m : ℕ} (C : SemigroupDAGCircuit n m) : BinSemigroupCircuit n m :=
  let pref := buildPrefixBinProg C C.numInternal (le_refl _)
  let res := addOutputsBinProg C pref.2.1 pref.2.2 m (le_refl _)
  ⟨res.2.1, res.2.2.1⟩

theorem size_toBinSemigroupCircuit_le {n m : ℕ} (C : SemigroupDAGCircuit n m) :
    C.toBinSemigroupCircuit.size ≤ C.wireSize := by
  have h1 := buildPrefixBinProg_size C C.numInternal (le_refl _)
  have h2 := addOutputsBinProg_size C (buildPrefixBinProg C C.numInternal (le_refl _)).2.1
    (buildPrefixBinProg C C.numInternal (le_refl _)).2.2 m (le_refl _)
  change (addOutputsBinProg C _ _ m (le_refl _)).1 ≤ C.wireSize
  rw [h2, h1, wireSize_eq]
  simp only [Fin.eta]
  have ha : (∑ g : Fin C.numInternal, ((C.gateInputs g).length - 1)) ≤
      ∑ g : Fin C.numInternal, (C.gateInputs g).length :=
    Finset.sum_le_sum fun g _ ↦ Nat.sub_le _ _
  have hb : (∑ i : Fin m, ((C.outInputs i).length - 1)) ≤
      ∑ i : Fin m, (C.outInputs i).length :=
    Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _
  omega

theorem eval_toBinSemigroupCircuit {S : Type*} [Semigroup S] {n m : ℕ}
    (C : SemigroupDAGCircuit n m) (x : Fin n → S) :
    C.toBinSemigroupCircuit.eval (binSemigroupInterp S) x = C.eval x := by
  funext i
  exact (addOutputsBinProg_eval C x (buildPrefixBinProg C C.numInternal (le_refl _)).2.1
    (buildPrefixBinProg C C.numInternal (le_refl _)).2.2
    (buildPrefixBinProg_eval C x C.numInternal (le_refl _)) m (le_refl _)).2 i

/-- Convert a `Wire n k` to `Fin n ⊕ Fin k`. -/
@[expose] def progWireToSum {n k : ℕ} : Wire n k → Fin n ⊕ Fin k
  | .input j => .inl j
  | .gate q => .inr q

/-- Extract typed incoming wire lists directly from a `Program semigroupBinarySig n k`. -/
@[expose] def progGateInputs {n : ℕ} :
    ∀ {k : ℕ}, Program semigroupBinarySig n k → (g : Fin k) → List (Fin n ⊕ Fin g.val)
  | 0, .empty, g => g.elim0
  | k + 1, .gate p l, g =>
    if h : g.val < k then
      progGateInputs p ⟨g.val, h⟩
    else
      have heq : k = g.val := by have := g.isLt; omega
      match l with
      | ⟨.mul, wires⟩ =>
        [progWireToSum (heq ▸ wires 0), progWireToSum (heq ▸ wires 1)]

theorem progGateInputs_gate_lt {n k : ℕ} (p : Program semigroupBinarySig n k)
    (l : Line semigroupBinarySig n k) (r : ℕ) (hr : r < k) :
    progGateInputs (p.gate l) ⟨r, Nat.lt_succ_of_lt hr⟩ = progGateInputs p ⟨r, hr⟩ := by
  rw [progGateInputs]
  simp only [hr, ↓reduceDIte]

theorem progGateInputs_gate_last {n k : ℕ} (p : Program semigroupBinarySig n k)
    (wires : Fin 2 → Wire n k) :
    progGateInputs (p.gate ⟨.mul, wires⟩) (Fin.last k) =
      [progWireToSum (wires 0), progWireToSum (wires 1)] := by
  rw [progGateInputs]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

theorem progGateInputs_length {n : ℕ} :
    ∀ {k : ℕ} (p : Program semigroupBinarySig n k) (g : Fin k),
      (progGateInputs p g).length = 2
  | 0, .empty, g => g.elim0
  | k + 1, .gate p l, g => by
    rw [progGateInputs]
    split_ifs with h
    · exact progGateInputs_length p ⟨g.val, h⟩
    · cases l with
      | mk op wires => cases op; rfl

/-- Convert any `BinSemigroupCircuit n m` into an equivalent binary `SemigroupDAGCircuit n m`
with `wireSize = 2 * c.size + m`. -/
@[expose] def ofBinSemigroupCircuit {n m : ℕ} (c : BinSemigroupCircuit n m) :
    SemigroupDAGCircuit n m where
  numInternal := c.size
  gateInputs := progGateInputs c.program
  gateInputs_ne_nil := fun g ↦ by
    intro h
    have := progGateInputs_length c.program g
    rw [h] at this
    cases this
  outInputs := fun i ↦ [progWireToSum (c.outputs i)]
  outInputs_ne_nil := fun _ ↦ List.cons_ne_nil _ _

theorem isBinary_ofBinSemigroupCircuit {n m : ℕ} (c : BinSemigroupCircuit n m) :
    (ofBinSemigroupCircuit c).IsBinary := by
  refine ⟨fun g ↦ ?_, fun _ ↦ by dsimp only [ofBinSemigroupCircuit]; simp⟩
  exact le_of_eq (progGateInputs_length c.program g)

theorem wireSize_ofBinSemigroupCircuit {n m : ℕ} (c : BinSemigroupCircuit n m) :
    (ofBinSemigroupCircuit c).wireSize = 2 * c.size + m := by
  rw [wireSize_eq]
  change (∑ g : Fin c.size, (progGateInputs c.program g).length) +
      (∑ i : Fin m, ([progWireToSum (c.outputs i)]).length) = 2 * c.size + m
  simp only [progGateInputs_length, List.length_singleton, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, mul_comm]

private theorem progGateInputs_trace {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) :
    ∀ {k : ℕ} (p : Program semigroupBinarySig n k) (r : ℕ) (hr : r < k),
      listProd ((progGateInputs p ⟨r, hr⟩).map fun w ↦
        match w with
        | .inl j => x j
        | .inr q => p.trace (binSemigroupInterp S) x (.gate ⟨q.val, lt_trans q.isLt hr⟩))
        (by
          have h := progGateInputs_length p ⟨r, hr⟩
          intro hm
          rw [List.map_eq_nil_iff] at hm
          rw [hm] at h
          cases h) =
      p.trace (binSemigroupInterp S) x (.gate ⟨r, hr⟩)
  | 0, .empty, _, hr => by omega
  | k + 1, .gate p l, r, hr => by
    by_cases hlt : r < k
    · have hrec : progGateInputs (p.gate l) ⟨r, hr⟩ = progGateInputs p ⟨r, hlt⟩ := by
        rw [progGateInputs]
        simp only [hlt, ↓reduceDIte]
      have hcs : (p.gate l).trace (binSemigroupInterp S) x (.gate ⟨r, hr⟩) =
          p.trace (binSemigroupInterp S) x (.gate ⟨r, hlt⟩) :=
        Program.trace_gate_castSucc p l (binSemigroupInterp S) x (.gate ⟨r, hlt⟩)
      rw [hcs]
      have hih := progGateInputs_trace x p r hlt
      rw [← hih]
      apply listProd_congr _ _ _
      rw [hrec]
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr q =>
        exact Program.trace_gate_castSucc p l (binSemigroupInterp S) x
          (.gate ⟨q.val, lt_trans q.isLt hlt⟩)
    · have heq : r = k := by omega
      subst heq
      have hlast : (⟨r, hr⟩ : Fin (r + 1)) = Fin.last r := rfl
      conv_rhs => rw [hlast, Program.trace_gate_last]
      cases l with
      | mk op wires =>
        cases op
        have hrec : progGateInputs (p.gate ⟨.mul, wires⟩) ⟨r, hr⟩ =
            [progWireToSum (wires 0), progWireToSum (wires 1)] := by
          rw [progGateInputs]
          simp only [hlt, ↓reduceDIte]
        have hl :
            ((progGateInputs (p.gate ⟨.mul, wires⟩) ⟨r, hr⟩).map fun w ↦
              match w with
              | .inl j => x j
              | .inr q => (p.gate ⟨.mul, wires⟩).trace (binSemigroupInterp S) x
                  (.gate ⟨q.val, lt_trans q.isLt hr⟩)) =
              [p.trace (binSemigroupInterp S) x (wires 0),
               p.trace (binSemigroupInterp S) x (wires 1)] := by
          rw [hrec, List.map_cons, List.map_cons, List.map_nil]
          refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
          · cases wires 0 with
            | input j => rfl
            | gate q =>
              exact Program.trace_gate_castSucc p ⟨.mul, wires⟩ (binSemigroupInterp S) x (.gate q)
          · cases wires 1 with
            | input j => rfl
            | gate q =>
              exact Program.trace_gate_castSucc p ⟨.mul, wires⟩ (binSemigroupInterp S) x (.gate q)
        refine (listProd_congr
            (l₂ := [p.trace (binSemigroupInterp S) x (wires 0),
                    p.trace (binSemigroupInterp S) x (wires 1)])
            ?_ _ (List.cons_ne_nil _ _)).trans ?_
        · exact (List.map_congr_left fun w _ ↦ by cases w <;> rfl).trans hl
        · rw [listProd_cons_cons, listProd_singleton]
          rfl

theorem eval_ofBinSemigroupCircuit {S : Type*} [Semigroup S] {n m : ℕ}
    (c : BinSemigroupCircuit n m) (x : Fin n → S) :
    (ofBinSemigroupCircuit c).eval x = c.eval (binSemigroupInterp S) x := by
  have hint : ∀ (r : ℕ) (hr : r < c.size),
      (ofBinSemigroupCircuit c).evalInternal x r hr =
        c.program.trace (binSemigroupInterp S) x (.gate ⟨r, hr⟩) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      have hr' : r < (ofBinSemigroupCircuit c).numInternal := hr
      rw [evalInternal_eq (ofBinSemigroupCircuit c) x r hr']
      have htr := progGateInputs_trace x c.program r hr
      rw [← htr]
      apply listProd_congr _ _ _
      change (progGateInputs c.program ⟨r, hr⟩).map _ = (progGateInputs c.program ⟨r, hr⟩).map _
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr q => exact ih q.val q.isLt (lt_trans q.isLt hr)
  funext i
  rw [eval_eq]
  have hout : (ofBinSemigroupCircuit c).outInputs i =
      [progWireToSum (c.outputs i)] := rfl
  have hlp : listProd (((ofBinSemigroupCircuit c).outInputs i).map
        ((ofBinSemigroupCircuit c).evalWire x))
      (by simpa using (ofBinSemigroupCircuit c).outInputs_ne_nil i) =
      (ofBinSemigroupCircuit c).evalWire x (progWireToSum (c.outputs i)) := by
    have h1 : ((ofBinSemigroupCircuit c).outInputs i).map ((ofBinSemigroupCircuit c).evalWire x) =
        [(ofBinSemigroupCircuit c).evalWire x (progWireToSum (c.outputs i))] := by
      rw [hout]; rfl
    exact (listProd_congr h1 _ (List.cons_ne_nil _ _)).trans (listProd_singleton _)
  rw [hlp]
  change (ofBinSemigroupCircuit c).evalWire x (progWireToSum (c.outputs i)) =
    c.program.trace (binSemigroupInterp S) x (c.outputs i)
  cases hw : c.outputs i with
  | input j =>
    dsimp only [progWireToSum]
    exact evalWire_inl (ofBinSemigroupCircuit c) x j
  | gate g =>
    dsimp only [progWireToSum]
    exact (evalWire_inr (ofBinSemigroupCircuit c) x g).trans (hint g.val g.isLt)

/-- **Section 2.3 Binary Conversion**: any `SemigroupDAGCircuit n m` converts into an equivalent
binary `SemigroupDAGCircuit n m` of wire size at most `2 * C.wireSize`. -/
def toBinaryDAG {n m : ℕ} (C : SemigroupDAGCircuit n m) : SemigroupDAGCircuit n m :=
  ofBinSemigroupCircuit C.toBinSemigroupCircuit

theorem isBinary_toBinaryDAG {n m : ℕ} (C : SemigroupDAGCircuit n m) :
    C.toBinaryDAG.IsBinary :=
  isBinary_ofBinSemigroupCircuit _

theorem wireSize_toBinaryDAG_le {n m : ℕ} (C : SemigroupDAGCircuit n m) :
    C.toBinaryDAG.wireSize ≤ 2 * C.wireSize := by
  rw [toBinaryDAG, wireSize_ofBinSemigroupCircuit]
  have h1 := buildPrefixBinProg_size C C.numInternal (le_refl _)
  have h2 := addOutputsBinProg_size C (buildPrefixBinProg C C.numInternal (le_refl _)).2.1
    (buildPrefixBinProg C C.numInternal (le_refl _)).2.2 m (le_refl _)
  have hsz : C.toBinSemigroupCircuit.size =
      (∑ g : Fin C.numInternal, ((C.gateInputs g).length - 1)) +
      (∑ i : Fin m, ((C.outInputs i).length - 1)) := by
    change (addOutputsBinProg C _ _ m (le_refl _)).1 = _
    rw [h2, h1]
  rw [hsz, wireSize_eq]
  have ha : (∑ g : Fin C.numInternal, ((C.gateInputs g).length - 1)) ≤
      ∑ g : Fin C.numInternal, (C.gateInputs g).length :=
    Finset.sum_le_sum fun g _ ↦ Nat.sub_le _ _
  have hb :
      2 * (∑ i : Fin m, ((C.outInputs i).length - 1)) + m ≤
        2 * (∑ i : Fin m, (C.outInputs i).length) := by
    have hm : m = ∑ _ : Fin m, 1 := by simp
    calc
      2 * (∑ i : Fin m, ((C.outInputs i).length - 1)) + m
          = (∑ i : Fin m, 2 * ((C.outInputs i).length - 1)) + (∑ _ : Fin m, 1) := by
            rw [Finset.mul_sum, ← hm]
      _ = ∑ i : Fin m, (2 * ((C.outInputs i).length - 1) + 1) :=
            (Finset.sum_add_distrib).symm
      _ ≤ ∑ i : Fin m, 2 * (C.outInputs i).length := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpos : 0 < (C.outInputs i).length := List.length_pos_iff.mpr (C.outInputs_ne_nil i)
            omega
      _ = 2 * (∑ i : Fin m, (C.outInputs i).length) := (Finset.mul_sum _ _ _).symm
  omega

theorem eval_toBinaryDAG {S : Type*} [Semigroup S] {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (x : Fin n → S) :
    C.toBinaryDAG.eval x = C.eval x := by
  rw [toBinaryDAG, eval_ofBinSemigroupCircuit, eval_toBinSemigroupCircuit]

/-- Direct single-level circuit computing `A x` over any semigroup in wire size `oneCount A`. -/
def directOfMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    SemigroupDAGCircuit n m where
  numInternal := 0
  gateInputs := fun g ↦ g.elim0
  gateInputs_ne_nil := fun g ↦ g.elim0
  outInputs := fun i ↦ (rowTrueList A i).map Sum.inl
  outInputs_ne_nil := fun i ↦ by simpa using rowTrueList_ne_nil (hA i)

theorem directOfMatrix_computes {S : Type*} [Semigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    (directOfMatrix A hA).ComputesMatrix (S := S) A hA := by
  intro x
  funext i
  rw [eval_eq, linearOp_apply, rowWord_eq, lift_freeSemigroupOfList]
  change listProd (((rowTrueList A i).map Sum.inl).map ((directOfMatrix A hA).evalWire x)) _ = _
  congr 1
  rw [List.map_map]
  exact List.map_congr_left fun j _ ↦ by simp only [Function.comp_apply, evalWire_inl]

theorem directOfMatrix_regular {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) :
    (directOfMatrix A hA).IsRegularFor A := by
  intro i j
  rw [outPathCount_eq]
  change (((rowTrueList A i).map Sum.inl).map ((directOfMatrix A hA).wirePathCount j)).sum = _
  have h1 :
      (((rowTrueList A i).map Sum.inl).map ((directOfMatrix A hA).wirePathCount j)).sum =
        ((rowTrueList A i).map fun j' ↦ if j' = j then 1 else 0).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun j' _ ↦ by simp only [Function.comp_apply, wirePathCount_inl]
  have hsum : ∀ (l : List (Fin n)),
      (l.map fun j' ↦ if j' = j then 1 else 0).sum = l.count j := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
  rw [h1, hsum, List.Nodup.count (rowTrueList_nodup A i)]
  by_cases hij : A i j = true
  · simp [hij, mem_rowTrueList]
  · have hij' : A i j = false := Bool.eq_false_iff.mpr hij
    simp [hij', mem_rowTrueList]

theorem wireSize_directOfMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) :
    (directOfMatrix A hA).wireSize = oneCount A := by
  rw [wireSize_eq]
  change (∑ g : Fin 0, ((directOfMatrix A hA).gateInputs g).length) +
      (∑ i : Fin m, ((rowTrueList A i).map Sum.inl).length) = oneCount A
  rw [Fin.sum_univ_zero, zero_add, oneCount_eq_sum_rowOneCount]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.length_map, length_rowTrueList]

end SemigroupDAGCircuit

/-! ### Circuit Complexity Measures `C(A)` and Range Query Complexity -/

/-- Minimum wire size `C_S(A)` of a `SemigroupDAGCircuit` computing `A x` over `(S, *)`
(Section 2.3). -/
noncomputable def linearOpComplexity (S : Type*) [Semigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) : ℕ :=
  sInf { s : ℕ | ∃ C : SemigroupDAGCircuit n m, C.ComputesMatrix (S := S) A hA ∧ C.wireSize = s }

/-- Minimum binary gate count of a `BinSemigroupCircuit` computing `A x` over `(S, *)`. -/
noncomputable def binaryLinearOpComplexity (S : Type*) [Semigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) : ℕ :=
  sInf { s : ℕ | ∃ c : BinSemigroupCircuit n m, c.ComputesMatrix (S := S) A hA ∧ c.size = s }

/-- Minimum binary gate count of a `BinSemigroupCircuit` computing range queries `qs` over `S`. -/
noncomputable def binaryRangeComplexity (S : Type*) [Semigroup S] {m n : ℕ}
    (qs : Fin m → Range n) : ℕ :=
  sInf { s : ℕ | ∃ c : BinSemigroupCircuit n m, c.ComputesRanges (S := S) qs ∧ c.size = s }

theorem linearOpComplexity_le_of_circuit {S : Type*} [Semigroup S] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) Bool} {hA : HasNonemptyRows A}
    (C : SemigroupDAGCircuit n m) (hC : C.ComputesMatrix (S := S) A hA) :
    linearOpComplexity S A hA ≤ C.wireSize :=
  Nat.sInf_le ⟨C, hC, rfl⟩

theorem binaryLinearOpComplexity_le_of_circuit {S : Type*} [Semigroup S] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) Bool} {hA : HasNonemptyRows A}
    (c : BinSemigroupCircuit n m) (hc : c.ComputesMatrix (S := S) A hA) :
    binaryLinearOpComplexity S A hA ≤ c.size :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- Every matrix with nonempty rows admits a binary semigroup circuit achieving
`binaryLinearOpComplexity S A hA`. -/
theorem exists_binSemigroupCircuit_eq_binaryLinearOpComplexity (S : Type*) [Semigroup S]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    ∃ c : BinSemigroupCircuit n m,
      c.ComputesMatrix (S := S) A hA ∧ c.size = binaryLinearOpComplexity S A hA := by
  have hne : { s : ℕ | ∃ c : BinSemigroupCircuit n m,
      c.ComputesMatrix (S := S) A hA ∧ c.size = s }.Nonempty := by
    let D := SemigroupDAGCircuit.directOfMatrix A hA
    refine ⟨D.toBinSemigroupCircuit.size, D.toBinSemigroupCircuit, fun x ↦ ?_, rfl⟩
    rw [D.eval_toBinSemigroupCircuit x]
    exact SemigroupDAGCircuit.directOfMatrix_computes (S := S) A hA x
  exact Nat.sInf_mem hne

theorem binaryRangeComplexity_le_of_circuit {S : Type*} [Semigroup S] {m n : ℕ}
    {qs : Fin m → Range n}
    (c : BinSemigroupCircuit n m) (hc : c.ComputesRanges (S := S) qs) :
    binaryRangeComplexity S qs ≤ c.size :=
  Nat.sInf_le ⟨c, hc, rfl⟩

theorem linearOpComplexity_le_oneCount (S : Type*) [Semigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    linearOpComplexity S A hA ≤ oneCount A := by
  have h := linearOpComplexity_le_of_circuit (SemigroupDAGCircuit.directOfMatrix A hA)
    (SemigroupDAGCircuit.directOfMatrix_computes (S := S) A hA)
  rwa [SemigroupDAGCircuit.wireSize_directOfMatrix] at h

theorem binaryLinearOpComplexity_le_linearOpComplexity (S : Type*) [Semigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    binaryLinearOpComplexity S A hA ≤ linearOpComplexity S A hA := by
  have hne : { s : ℕ | ∃ C : SemigroupDAGCircuit n m,
      C.ComputesMatrix (S := S) A hA ∧ C.wireSize = s }.Nonempty :=
    ⟨_, SemigroupDAGCircuit.directOfMatrix A hA,
      SemigroupDAGCircuit.directOfMatrix_computes (S := S) A hA, rfl⟩
  obtain ⟨C, hC, hsz⟩ := Nat.sInf_mem hne
  have hc : C.toBinSemigroupCircuit.ComputesMatrix (S := S) A hA := by
    intro x
    rw [C.eval_toBinSemigroupCircuit x, hC x]
  have hle := binaryLinearOpComplexity_le_of_circuit C.toBinSemigroupCircuit hc
  have hsz' := C.size_toBinSemigroupCircuit_le
  rw [hsz] at hsz'
  exact hle.trans hsz'

theorem linearOpComplexity_le_two_mul_binary_add (S : Type*) [Semigroup S] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    linearOpComplexity S A hA ≤ 2 * binaryLinearOpComplexity S A hA + m := by
  have hne : { s : ℕ | ∃ c : BinSemigroupCircuit n m,
      c.ComputesMatrix (S := S) A hA ∧ c.size = s }.Nonempty := by
    let D := SemigroupDAGCircuit.directOfMatrix A hA
    refine ⟨D.toBinSemigroupCircuit.size, D.toBinSemigroupCircuit, fun x ↦ ?_, rfl⟩
    rw [D.eval_toBinSemigroupCircuit x]
    exact SemigroupDAGCircuit.directOfMatrix_computes (S := S) A hA x
  obtain ⟨c, hc, hsz⟩ := Nat.sInf_mem hne
  have hD : (SemigroupDAGCircuit.ofBinSemigroupCircuit c).ComputesMatrix (S := S) A hA := by
    intro x
    rw [SemigroupDAGCircuit.eval_ofBinSemigroupCircuit c x, hc x]
  have hle := linearOpComplexity_le_of_circuit (SemigroupDAGCircuit.ofBinSemigroupCircuit c) hD
  rw [SemigroupDAGCircuit.wireSize_ofBinSemigroupCircuit, hsz] at hle
  exact hle

end Papers.toc_v021a009

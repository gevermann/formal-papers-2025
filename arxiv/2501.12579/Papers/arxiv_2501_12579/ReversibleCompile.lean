module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import Papers.arxiv_2501_12579.BitEncoding
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Bennett Reversible Compilation and PolyTime Fixed-Width Bit Encodings

This module supplies two reusable tools for Lemma 3 (`lemma:subset_state`,
`main.tex:652-659, 754-900`) of Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`):

* **Bennett uncomputation (`bennettCircuit`, `embedBennett`)**: compiles any De Morgan Boolean
  circuit `C : Cslib.Circuits.Circuit signature n m` into `≤ 6 * C.size + m` elementary classical
  gates of arity `≤ 3` mapping `|x, 0^{C.size + 1}, y⟩ ↦ |x, 0^{C.size + 1}, y ⊕ C(x)⟩` for
  arbitrary output bits `y`, and embeds it onto arbitrary pairwise-disjoint wire blocks via
  `Circuit.mapWires`.
* **Polynomial-time fixed-width tuple coding (`decodeTupleList`, `encodeTupleList`)**: converts
  between `permBits n`-bit little-endian strings and `List ℕ` (`encList encUnary`) in polynomial
  time, ready for `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`.

## Main definitions

* `bennettWidth`, `bennettCodes`, `bennettCircuit`, `xorOn`, `embedBennett`.
* `unaryDiv2`, `unaryTestBit`, `decodeChunkUnary`, `decodeTupleList`, `encodeTupleList`.

## Main results

* `bennettCircuit_length_le`, `bennettCircuit_arity_le`, `bennettCircuit_eval_ket`.
* `embedBennett_length_le`, `embedBennett_arity_le`, `embedBennett_eval_ket`.
* `exists_polySize_bennettFamily`.
* `computableInPolyTime_elemBits`, `computableInPolyTime_permBits`,
  `computableInPolyTime_decodeTupleList`, `computableInPolyTime_encodeTupleList`.
-/

public section

namespace Papers.arxiv_2501_12579

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 1: Exact Bennett uncomputation for arbitrary De Morgan circuits -/

/-- Register width for Bennett compilation of a De Morgan circuit `C` (`n + C.size + 1 + m`). -/
def bennettWidth {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m) : ℕ :=
  samplerWidth n C.code

theorem bennettWidth_eq {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m) :
    bennettWidth C = n + C.size + 1 + m := by
  have h1 : C.code.1.length = C.size := Cslib.Circuits.Circuit.length_code_fst C
  have h2 : C.code.2.length = m := by simp [Cslib.Circuits.Circuit.code]
  simp [bennettWidth, samplerWidth, samplerOutputStart, samplerZero, h1, h2]

/-- Bennett gate-code sequence: compute `codes`, copy outputs via CNOTs, then uncompute
`codes.reverse`. -/
def bennettCodes (n : ℕ) (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  codes n (samplerZero n code) code.1 ++
    outputCopyCodes (samplerZero n code) (samplerOutputStart n code) code.2 ++
    (codes n (samplerZero n code) code.1).reverse

/-- Bennett reversible quantum circuit compiling a De Morgan Boolean circuit `C`. -/
noncomputable def bennettCircuit {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m) :
    Circuit (bennettWidth C) :=
  Circuit.ofCodes (bennettWidth C) (bennettCodes n C.code)

private theorem length_gateCodes_le (z t : ℕ) (g : Op × List ℕ) :
    (gateCodes z t g).length ≤ 3 := by
  rcases g with ⟨op, args⟩
  cases op <;> simp only [gateCodes] <;> (try split_ifs) <;> simp

private theorem length_codes_le (n z : ℕ) (gates : List (Op × List ℕ)) :
    (codes n z gates).length ≤ 3 * gates.length := by
  unfold codes
  have hgen : ∀ l : List ((Op × List ℕ) × ℕ),
      (l.flatMap fun p => gateCodes z (n + p.2) p.1).length ≤ 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := length_gateCodes_le z (n + a.2) a.1
      omega
  simpa using hgen gates.zipIdx

private theorem arity_le_three_of_toPlacedGate? {W : ℕ} {g : GateCode} {pg : PlacedGate W}
    (h : toPlacedGate? W g = some pg) : pg.arity ≤ 3 := by
  rcases g with ⟨b, t, cs⟩
  rcases b with _ | _ <;> rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;>
    simp only [toPlacedGate?] at h <;> (try split_ifs at h) <;> cases h <;> dsimp <;> omega

theorem isClassical_bennettCodes {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m) :
    IsClassical (bennettWidth C) (bennettCodes n C.code) := by
  have h1 := isClassical_samplerClassicalCodes n C.code
  have h2 : IsClassical (bennettWidth C) (codes n (samplerZero n C.code) C.code.1) :=
    (IsClassical.append.mp h1).1
  rw [bennettCodes, IsClassical.append]
  exact ⟨h1, h2.reverse⟩

theorem bennettCircuit_length_le {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m) :
    (bennettCircuit C).length ≤ 6 * C.size + m := by
  unfold bennettCircuit
  have hfm : (Circuit.ofCodes (bennettWidth C) (bennettCodes n C.code)).length ≤
      (bennettCodes n C.code).length := List.length_filterMap_le _ _
  refine hfm.trans ?_
  simp only [bennettCodes, List.length_append, List.length_reverse, length_outputCopyCodes]
  have hc := length_codes_le n (samplerZero n C.code) C.code.1
  have h1 : C.code.1.length = C.size := Cslib.Circuits.Circuit.length_code_fst C
  have h2 : C.code.2.length = m := by simp [Cslib.Circuits.Circuit.code]
  omega

theorem bennettCircuit_arity_le {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m) :
    ∀ g ∈ bennettCircuit C, g.arity ≤ 3 := by
  intro g hg
  rcases List.mem_filterMap.mp hg with ⟨code, _, hcode⟩
  exact arity_le_three_of_toPlacedGate? hcode

private theorem gateCodes_wires_le {z t : ℕ} (htz : t < z) (g : Op × List ℕ) :
    ∀ c ∈ gateCodes z t g, c.2.1 ≤ z ∧ ∀ u ∈ c.2.2, u ≤ z := by
  have harg (i : ℕ) : argQubit z t g.2 i ≤ z := by
    rcases argQubit_lt_or_eq z t g.2 i with h | h <;> omega
  intro c hc
  rcases g with ⟨op, args⟩
  cases op with
  | const b =>
    cases b with
    | false => simp [gateCodes] at hc
    | true =>
      simp only [gateCodes, ↓reduceIte, List.mem_singleton] at hc
      subst hc; exact ⟨htz.le, fun _ hu => by simp at hu⟩
  | not =>
    simp only [gateCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨htz.le, fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact harg 0⟩
    · exact ⟨htz.le, fun _ hu => by simp at hu⟩
  | and =>
    simp only [gateCodes] at hc
    split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;> subst hc
    · exact ⟨htz.le, fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact harg 0⟩
    · exact ⟨htz.le, fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> exact harg _⟩
  | or =>
    simp only [gateCodes] at hc
    split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    · subst hc
      exact ⟨htz.le, fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact harg 0⟩
    · rcases hc with rfl | rfl | rfl
      · exact ⟨htz.le, fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact harg 0⟩
      · exact ⟨htz.le, fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact harg 1⟩
      · exact ⟨htz.le, fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> exact harg _⟩

private theorem codes_wires_le {n z : ℕ} {gates : List (Op × List ℕ)}
    (hz : n + gates.length ≤ z) :
    ∀ c ∈ codes n z gates, c.2.1 ≤ z ∧ ∀ u ∈ c.2.2, u ≤ z := by
  intro c hc
  rcases List.mem_flatMap.mp hc with ⟨p, hp, hpc⟩
  have hlt : n + p.2 < z := by
    have := (List.mem_zipIdx hp).2.1
    omega
  exact gateCodes_wires_le hlt p.1 c hpc

private theorem readBit_classicalRun_congr_le {W z : ℕ} {gs : List GateCode}
    (hgs : ∀ c ∈ gs, c.2.1 ≤ z ∧ ∀ u ∈ c.2.2, u ≤ z)
    {X Y : Fin W → Bool} (hXY : ∀ p ≤ z, readBit X p = readBit Y p) :
    ∀ p ≤ z, readBit (classicalRun gs X) p = readBit (classicalRun gs Y) p := by
  induction gs generalizing X Y with
  | nil => exact hXY
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    refine ih (fun c hc => hgs c (List.mem_cons_of_mem _ hc)) fun p hp => ?_
    rw [readBit_classicalStep, readBit_classicalStep, hXY p hp]
    congr 2
    have hall : ∀ cs : List ℕ, (∀ u ∈ cs, u ≤ z) → cs.all (readBit X) = cs.all (readBit Y) := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons a tl ihtl =>
        intro hcs
        simp only [List.all_cons, hXY a (hcs a (List.mem_cons_self ..)),
          ihtl (fun u hu => hcs u (List.mem_cons_of_mem _ hu))]
    exact hall (controls g) hg.2

/-- Expected post-state of `bennettCircuit C` on input/scratch/output string `X`. -/
def bennettTarget {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (X : Fin (bennettWidth C) → Bool) : Fin (bennettWidth C) → Bool :=
  fun i =>
    let base := samplerOutputStart n C.code
    if h : base ≤ i.val then
      let j : Fin m := ⟨i.val - base, by
        have := i.isLt
        have hW : bennettWidth C = base + m := by
          simp [bennettWidth, samplerWidth, base, Cslib.Circuits.Circuit.code]
        omega⟩
      let x : Fin n → Bool := fun k => X ⟨k.val, by
        have := k.isLt; rw [bennettWidth_eq]; omega⟩
      X i ^^ C.eval interpretation x j
    else X i

/-- **Exact basis-state action of Bennett uncomputation**: whenever the `C.size + 1` scratch qubits
(`n .. n + C.size`) are initially `false`, `bennettCircuit C` preserves input qubits `0 .. n-1`,
restores all scratch qubits to `false`, and XORs `C(x)` into arbitrary output qubits `y`. -/
theorem bennettCircuit_eval_ket {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (X : Fin (bennettWidth C) → Bool)
    (hscr : ∀ k : ℕ, n ≤ k → k ≤ samplerZero n C.code → readBit X k = false) :
    Circuit.eval (bennettCircuit C) (ket X) = ket (bennettTarget C X) := by
  rw [bennettCircuit, Circuit.eval_ofCodes_ket (isClassical_bennettCodes C)]
  congr 1
  let W := bennettWidth C
  let z := samplerZero n C.code
  let base := samplerOutputStart n C.code
  let gs := codes n z C.code.1
  let cp := outputCopyCodes z base C.code.2
  have hz : z = n + C.code.1.length := rfl
  have hbase : base = z + 1 := rfl
  have hm_eq : C.code.2.length = m := by simp [Cslib.Circuits.Circuit.code]
  have hW : W = base + m := by
    simp [W, bennettWidth, samplerWidth, base, hm_eq]
  have hzW : z < W := by omega
  have hgs_cl : IsClassical W gs := isClassical_codes le_rfl hzW
  have hgs_le : ∀ c ∈ gs, c.2.1 ≤ z ∧ ∀ u ∈ c.2.2, u ≤ z := codes_wires_le le_rfl
  have hgs_rev_le : ∀ c ∈ gs.reverse, c.2.1 ≤ z ∧ ∀ u ∈ c.2.2, u ≤ z :=
    fun c hc => hgs_le c (List.mem_reverse.mp hc)
  let x : Fin n → Bool := fun k => X ⟨k.val, by have := k.isLt; omega⟩
  let X0 : Fin W → Bool := inputState W (List.ofFn x)
  have hXX0 : ∀ p ≤ z, readBit X p = readBit X0 p := by
    intro p hp
    rw [readBit_inputState (by simp; omega)]
    by_cases hpn : p < n
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hpn, ↓reduceDIte,
        Option.getD_some, x]
      exact readBit_of_lt X (by omega)
    · rw [hscr p (by omega) hp]
      exact (List.getD_eq_default _ _ (by simp; omega)).symm
  let X1 := classicalRun gs X
  let X2 := classicalRun cp X1
  let X3 := classicalRun gs.reverse X2
  have hrun : classicalRun (bennettCodes n C.code) X = X3 := by
    simp [bennettCodes, classicalRun_append, X3, X2, X1, gs, cp, z, base]
  rw [hrun]
  have hX1_X0 : ∀ p ≤ z, readBit X1 p =
      (Cslib.Circuits.evalCode interpretation false (List.ofFn x) C.code.1).getD p false := by
    intro p hp
    rw [readBit_classicalRun_congr_le hgs_le hXX0 p hp]
    exact readBit_classicalRun_codes le_rfl hzW List.length_ofFn
      (readBit_inputState (by simp; omega)) p
  have hX1_hi : ∀ p, base ≤ p → readBit X1 p = readBit X p := by
    intro p hp
    exact readBit_classicalRun_of_forall_ne
      (fun c hc => by have hle : target c ≤ z := (hgs_le c hc).1; omega) X
  have hX2_lo : ∀ p ≤ z, readBit X2 p = readBit X1 p := by
    intro p hp
    refine readBit_classicalRun_of_forall_ne (fun c hc => ?_) X1
    rcases List.mem_map.mp hc with ⟨q, _, rfl⟩
    dsimp only [target_mk]; omega
  have hX3_hi : ∀ p, base ≤ p → readBit X3 p = readBit X2 p := by
    intro p hp
    exact readBit_classicalRun_of_forall_ne
      (fun c hc => by have hle : target c ≤ z := (hgs_rev_le c hc).1; omega) X2
  have hX3_lo : ∀ p ≤ z, readBit X3 p = readBit X p := by
    intro p hp
    rw [readBit_classicalRun_congr_le hgs_rev_le hX2_lo p hp]
    change readBit (classicalRun gs.reverse (classicalRun gs X)) p = readBit X p
    rw [← classicalUnrun_eq_classicalRun_reverse, classicalUnrun_classicalRun hgs_cl]
  have hcp_lt : ∀ g ∈ cp, target g < W := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
    have := (List.mem_zipIdx hq).2.1
    dsimp only [target_mk]; omega
  have hcp_nd : (cp.map target).Nodup := by
    rw [show cp = outputCopyCodes z base C.code.2 from rfl, outputCopyCodes, List.map_map]
    have hmap : (C.code.2.zipIdx.map fun p => base + p.2) =
        (List.range C.code.2.length).map (fun i => base + i) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2; simp
    change (C.code.2.zipIdx.map fun p => base + p.2).Nodup
    rw [hmap]
    exact List.nodup_range.map fun i j h => by omega
  have hcp_read : ∀ g ∈ cp, ∀ g' ∈ cp, target g ∉ controls g' := by
    intro g hg g' hg'
    rcases List.mem_map.mp hg with ⟨q, _, rfl⟩
    rcases List.mem_map.mp hg' with ⟨q', _, rfl⟩
    have hout : outQubit z q'.1 ≤ z := by unfold outQubit; omega
    simp only [target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false]; omega
  refine funext_readBit fun p => ?_
  by_cases hpW : p < W
  · rw [readBit_of_lt (bennettTarget C X) hpW]
    unfold bennettTarget
    by_cases hpb : base ≤ p
    · rw [dite_eq_left hpb, hX3_hi p hpb]
      let j : Fin m := ⟨p - base, by omega⟩
      have hjp : base + j.val = p := by dsimp [j]; omega
      have hjlen : j.val < C.code.2.length := by rw [hm_eq]; exact j.isLt
      have hmem : ((false, base + j.val, [outQubit z (C.code.2.getD j.val 0)]) : GateCode) ∈ cp :=
        List.mem_map.mpr ⟨(C.code.2[j.val], j.val),
          List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hjlen),
          by simp [List.getD_eq_getElem?_getD, hjlen]⟩
      have hbit := readBit_classicalRun_of_mem hcp_lt hcp_nd hcp_read X1 hmem
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true] at hbit
      rw [hjp] at hbit
      change readBit X2 p = _
      rw [hbit, hX1_hi p hpb, readBit_of_lt X hpW]
      congr 1
      have hout : C.code.2.getD j.val 0 = (C.outputs j).toNat := by
        simp [Cslib.Circuits.Circuit.code, List.getD_eq_getElem?_getD]
      have houtz : (C.outputs j).toNat ≤ z := by
        rw [hz, Cslib.Circuits.Circuit.length_code_fst]
        exact (C.outputs j).toNat_lt.le
      rw [hout, outQubit, min_eq_right houtz, hX1_X0 _ houtz,
        Cslib.Circuits.Circuit.eval_eq_evalOutput]
      rfl
    · rw [dite_eq_right hpb, hX3_lo p (by omega), readBit_of_lt X hpW]
  · rw [readBit_of_le _ (not_lt.mp hpW), readBit_of_le _ (not_lt.mp hpW)]

/-- Combine three pairwise-disjoint wire embeddings `(eIn, eScr, eOut)` into a single embedding
of `Fin (bennettWidth C)` into `Fin W`. -/
def bennettEmb {n m W : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (eIn : Fin n ↪ Fin W) (eScr : Fin (C.size + 1) ↪ Fin W) (eOut : Fin m ↪ Fin W)
    (hIS : ∀ i k, eIn i ≠ eScr k) (hIO : ∀ i j, eIn i ≠ eOut j)
    (hSO : ∀ k j, eScr k ≠ eOut j) :
    Fin (bennettWidth C) ↪ Fin W :=
  { toFun := fun p =>
      if h1 : p.val < n then eIn ⟨p.val, h1⟩
      else if h2 : p.val < n + (C.size + 1) then eScr ⟨p.val - n, by omega⟩
      else eOut ⟨p.val - (n + (C.size + 1)), by
        have hlt : p.val < n + C.size + 1 + m := bennettWidth_eq C ▸ p.isLt; omega⟩
    inj' := by
      intro p₁ p₂ hEq
      dsimp only at hEq
      split_ifs at hEq with h1 h2 h3 h4 h5 h6
      · have hval := congrArg Fin.val (eIn.injective hEq)
        exact Fin.ext (by simpa using hval)
      · exact absurd hEq (hIS _ _)
      · exact absurd hEq (hIO _ _)
      · exact absurd hEq.symm (hIS _ _)
      · have hsub := congrArg Fin.val (eScr.injective hEq)
        exact Fin.ext (by dsimp at hsub; omega)
      · exact absurd hEq (hSO _ _)
      · exact absurd hEq.symm (hIO _ _)
      · exact absurd hEq.symm (hSO _ _)
      · have hsub := congrArg Fin.val (eOut.injective hEq)
        exact Fin.ext (by dsimp at hsub; omega) }

/-- XOR a bitstring `v : Fin m → Bool` onto the wires `eOut : Fin m ↪ Fin W` of `X`. -/
noncomputable def xorOn {m W : ℕ} (eOut : Fin m ↪ Fin W) (v : Fin m → Bool)
    (X : Fin W → Bool) : Fin W → Bool :=
  fun q => if h : ∃ j : Fin m, eOut j = q then (X q ^^ v h.choose) else X q

theorem xorOn_apply_emb {m W : ℕ} (eOut : Fin m ↪ Fin W) (v : Fin m → Bool)
    (X : Fin W → Bool) (j : Fin m) :
    xorOn eOut v X (eOut j) = (X (eOut j) ^^ v j) := by
  have h : ∃ j', eOut j' = eOut j := ⟨j, rfl⟩
  rw [xorOn, dite_eq_left h, eOut.injective h.choose_spec]

theorem xorOn_of_not {m W : ℕ} (eOut : Fin m ↪ Fin W) (v : Fin m → Bool)
    (X : Fin W → Bool) {q : Fin W} (hq : ∀ j, eOut j ≠ q) :
    xorOn eOut v X q = X q := by
  rw [xorOn, dite_eq_right (by simpa using hq)]

theorem xorOn_xorOn {m W : ℕ} (eOut : Fin m ↪ Fin W) (v : Fin m → Bool) (X : Fin W → Bool) :
    xorOn eOut v (xorOn eOut v X) = X := by
  funext q
  by_cases h : ∃ j : Fin m, eOut j = q
  · rcases h with ⟨j, rfl⟩
    rw [xorOn_apply_emb, xorOn_apply_emb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have hq : ∀ j, eOut j ≠ q := fun j hj => h ⟨j, hj⟩
    rw [xorOn_of_not _ _ _ hq, xorOn_of_not _ _ _ hq]

/-- Wire-mapped Bennett circuit acting on disjoint registers `(eIn, eScr, eOut)` inside `Fin W`. -/
noncomputable def embedBennett {n m W : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (eIn : Fin n ↪ Fin W) (eScr : Fin (C.size + 1) ↪ Fin W) (eOut : Fin m ↪ Fin W)
    (hIS : ∀ i k, eIn i ≠ eScr k) (hIO : ∀ i j, eIn i ≠ eOut j)
    (hSO : ∀ k j, eScr k ≠ eOut j) : Circuit W :=
  Circuit.mapWires (bennettEmb C eIn eScr eOut hIS hIO hSO) (bennettCircuit C)

theorem embedBennett_length_le {n m W : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (eIn : Fin n ↪ Fin W) (eScr : Fin (C.size + 1) ↪ Fin W) (eOut : Fin m ↪ Fin W)
    (hIS : ∀ i k, eIn i ≠ eScr k) (hIO : ∀ i j, eIn i ≠ eOut j)
    (hSO : ∀ k j, eScr k ≠ eOut j) :
    (embedBennett C eIn eScr eOut hIS hIO hSO).length ≤ 6 * C.size + m := by
  unfold embedBennett Circuit.mapWires
  rw [List.length_map]
  exact bennettCircuit_length_le C

theorem embedBennett_arity_le {n m W : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (eIn : Fin n ↪ Fin W) (eScr : Fin (C.size + 1) ↪ Fin W) (eOut : Fin m ↪ Fin W)
    (hIS : ∀ i k, eIn i ≠ eScr k) (hIO : ∀ i j, eIn i ≠ eOut j)
    (hSO : ∀ k j, eScr k ≠ eOut j) :
    ∀ g ∈ embedBennett C eIn eScr eOut hIS hIO hSO, g.arity ≤ 3 := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
  exact bennettCircuit_arity_le C g' hg'

private theorem bennettEmb_apply {n m W : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (eIn : Fin n ↪ Fin W) (eScr : Fin (C.size + 1) ↪ Fin W) (eOut : Fin m ↪ Fin W)
    (hIS : ∀ i k, eIn i ≠ eScr k) (hIO : ∀ i j, eIn i ≠ eOut j)
    (hSO : ∀ k j, eScr k ≠ eOut j) (p : Fin (bennettWidth C)) :
    bennettEmb C eIn eScr eOut hIS hIO hSO p =
      if h1 : p.val < n then eIn ⟨p.val, h1⟩
      else if h2 : p.val < n + (C.size + 1) then eScr ⟨p.val - n, by omega⟩
      else eOut ⟨p.val - (n + (C.size + 1)), by
        have hlt : p.val < n + C.size + 1 + m := bennettWidth_eq C ▸ p.isLt; omega⟩ := rfl

/-- **Action of `embedBennett` on any computational basis state `ket X` with zero scratch**:
leaves every wire outside `eOut` unchanged (including restoring `eScr` to zero) and XORs
`C.eval interpretation (X ∘ eIn)` onto `eOut`. -/
theorem embedBennett_eval_ket {n m W : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (eIn : Fin n ↪ Fin W) (eScr : Fin (C.size + 1) ↪ Fin W) (eOut : Fin m ↪ Fin W)
    (hIS : ∀ i k, eIn i ≠ eScr k) (hIO : ∀ i j, eIn i ≠ eOut j)
    (hSO : ∀ k j, eScr k ≠ eOut j) (X : Fin W → Bool)
    (hscr : ∀ k : Fin (C.size + 1), X (eScr k) = false) :
    Circuit.eval (embedBennett C eIn eScr eOut hIS hIO hSO) (ket X) =
      ket (xorOn eOut (C.eval interpretation (X ∘ eIn)) X) := by
  let e := bennettEmb C eIn eScr eOut hIS hIO hSO
  have hcode1 : C.code.1.length = C.size := Cslib.Circuits.Circuit.length_code_fst C
  have hsz : samplerZero n C.code = n + C.size := by simp [samplerZero, hcode1]
  have hbase : samplerOutputStart n C.code = n + (C.size + 1) := by
    simp [samplerOutputStart, hsz]; omega
  rw [embedBennett, eval_mapWires_ket]
  have hscr_loc : ∀ k : ℕ, n ≤ k → k ≤ samplerZero n C.code → readBit (X ∘ e) k = false := by
    intro k hk1 hk2
    have hlt : k < bennettWidth C := by rw [bennettWidth_eq]; omega
    rw [readBit_of_lt _ hlt]
    simp only [Function.comp_apply, e, bennettEmb_apply]
    have hlt2 : k < n + (C.size + 1) := by omega
    rw [dite_eq_right (by omega : ¬ k < n), dite_eq_left hlt2]
    exact hscr ⟨k - n, by omega⟩
  rw [bennettCircuit_eval_ket C (X ∘ e) hscr_loc]
  have hket_val : ∀ z : Fin (bennettWidth C) → Bool,
      (ket (bennettTarget C (X ∘ e))).ofLp z =
        if z = bennettTarget C (X ∘ e) then (1 : ℂ) else 0 :=
    fun z => by simp [ket, EuclideanSpace.single, PiLp.single_apply]
  simp_rw [hket_val]
  rw [Finset.sum_eq_single (bennettTarget C (X ∘ e))]
  · simp only [↓reduceIte, one_smul]
    congr 1
    funext q
    by_cases hq : ∃ j : Fin m, eOut j = q
    · rcases hq with ⟨j, rfl⟩
      rw [xorOn_apply_emb]
      let p : Fin (bennettWidth C) := ⟨n + (C.size + 1) + j.val, by
        have := j.isLt; rw [bennettWidth_eq]; omega⟩
      have hep : e p = eOut j := by
        simp only [e, bennettEmb_apply, p]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg eOut (Fin.ext (show n + (C.size + 1) + j.val - (n + (C.size + 1)) = j.val
          by omega))
      rw [← hep, glue_apply_emb]
      unfold bennettTarget
      have hge : samplerOutputStart n C.code ≤ p.val := by dsimp [p]; omega
      rw [dite_eq_left hge, Function.comp_apply, hep]
      have hjeq : (⟨p.val - samplerOutputStart n C.code, by
        have hlt : p.val < n + C.size + 1 + m := bennettWidth_eq C ▸ p.isLt; omega⟩ : Fin m) = j :=
        Fin.ext (by dsimp [p]; omega)
      have hxeq : (fun k : Fin n => (X ∘ e) ⟨k.val, by
          have := k.isLt; rw [bennettWidth_eq]; omega⟩) = X ∘ eIn := by
        funext k
        simp only [Function.comp_apply, e, bennettEmb_apply, dite_eq_left k.isLt]
      rw [hjeq, hxeq]
    · have hno : ∀ j : Fin m, eOut j ≠ q := fun j hj => hq ⟨j, hj⟩
      rw [xorOn_of_not _ _ _ hno]
      by_cases hp : ∃ p : Fin (bennettWidth C), e p = q
      · rcases hp with ⟨p, rfl⟩
        rw [glue_apply_emb]
        unfold bennettTarget
        have hlt : ¬ samplerOutputStart n C.code ≤ p.val := by
          intro hge
          have hplt : p.val < n + C.size + 1 + m := bennettWidth_eq C ▸ p.isLt
          apply hno ⟨p.val - (n + (C.size + 1)), by omega⟩
          simp only [e, bennettEmb_apply]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [dite_eq_right hlt, Function.comp_apply]
      · exact glue_of_not e _ X (fun p hp' => hp ⟨p, hp'⟩)
  · intro z _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniform polynomial-size De Morgan circuit family from `exists_uniformCircuitFamily`,
extracting an explicit polynomial size bound `C.size ≤ c * ((enc a).length + 1) ^ d`. -/
theorem exists_polySize_circuitFamily {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits) :
    ∃ (circuits : (a : α) → Cslib.Circuits.Circuit signature (n a) (m a)) (c d : ℕ),
      (∀ a, (circuits a).size ≤ c * ((enc a).length + 1) ^ d) ∧
      (∀ a (x : Fin (n a) → Bool) (j : Fin (m a)),
        (circuits a).eval interpretation x j = (F (a, List.ofFn x)).getD j.val false) := by
  obtain ⟨circuits, hcode, hsem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hn hm hF
  have hsize : ComputableInPolyTime (fun a => (circuits a).size) enc encUnary := by
    have hlen := (ComputableInPolyTime.length encGate).comp hcode.fst'
    exact hlen.of_enc_eq fun a => by
      change encUnary ((circuits a).size) = encUnary ((circuits a).code.1.length)
      rw [Cslib.Circuits.Circuit.length_code_fst]
  obtain ⟨c, d, hbound⟩ := hsize.polyBounded.exists_le
  exact ⟨circuits, c, d, hbound, hsem⟩

/-! ### Part 2: Polynomial-time unary division, bit tests, and fixed-width tuple coding -/

/-- Exact unary integer division by 2: `y / 2` computed by filtering `List.range y`. -/
def unaryDiv2 (y : ℕ) : ℕ :=
  ((List.range y).filter fun t => decide (t + t + 2 ≤ y)).length

theorem unaryDiv2_eq (y : ℕ) : unaryDiv2 y = y / 2 := by
  have hmem : ∀ t, t ∈ (List.range y).filter (fun t => decide (t + t + 2 ≤ y)) ↔ t < y / 2 := by
    intro t; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
  have hnd1 : ((List.range y).filter fun t => decide (t + t + 2 ≤ y)).Nodup :=
    List.nodup_range.filter _
  have hperm : ((List.range y).filter fun t => decide (t + t + 2 ≤ y)).Perm (List.range (y / 2)) :=
    (List.perm_ext_iff_of_nodup hnd1 List.nodup_range).mpr fun t => by simp [hmem]
  rw [unaryDiv2, hperm.length_eq, List.length_range]

theorem computableInPolyTime_unaryDiv2 : ComputableInPolyTime unaryDiv2 encUnary encUnary := by
  unfold unaryDiv2
  fun_prop

theorem computableInPolyTime_div2 :
    ComputableInPolyTime (fun y : ℕ => y / 2) encUnary encUnary :=
  computableInPolyTime_unaryDiv2.of_enc_eq fun y => by rw [unaryDiv2_eq]

private theorem iterate_div2_eq (k y : ℕ) : (fun t => t / 2)^[k] y = y / 2 ^ k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem computableInPolyTime_shiftRight :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2)
      (encPair encUnary encUnary) encUnary := by
  have hit := ComputableInPolyTime.iterate
    (encIn := encPair encUnary encUnary) (encState := encUnary)
    (count := Prod.snd) (init := Prod.fst) (step := fun y => y / 2)
    (by fun_prop) (by fun_prop) computableInPolyTime_div2
    (bound := fun p => p.1)
    ((ComputableInPolyTime.fst encUnary encUnary).polyBounded)
    (fun p i _ => by
      simp only [encUnary_apply, List.length_replicate, iterate_div2_eq]
      exact Nat.div_le_self _ _)
  exact hit.of_enc_eq fun p => by rw [iterate_div2_eq]

theorem computableInPolyTime_testBit :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encUnary encUnary) encBool := by
  have hodd : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (p.1 / 2 ^ p.2 - ((p.1 / 2 ^ p.2) / 2 + (p.1 / 2 ^ p.2) / 2) = 1))
      (encPair encUnary encUnary) encBool := by
    have hq := computableInPolyTime_shiftRight
    have hq2 := computableInPolyTime_div2.comp hq
    fun_prop
  exact hodd.of_enc_eq fun p => by
    congr 1
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hiff : (p.1 / 2 ^ p.2 - (p.1 / 2 ^ p.2 / 2 + p.1 / 2 ^ p.2 / 2) = 1) ↔
        p.1 / 2 ^ p.2 % 2 = 1 := by omega
    simp [hiff]

theorem computableInPolyTime_elemBits : ComputableInPolyTime elemBits encUnary encUnary := by
  have hdef : ∀ n : ℕ, elemBits n =
      max 1 ((List.range (n + 1)).filter fun k => decide (0 < n / 2 ^ k)).length := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [elemBits_eq]; simp
    · have hmem : ∀ k, k ∈ (List.range (n + 1)).filter (fun k => decide (0 < n / 2 ^ k)) ↔
          k < Nat.log 2 n + 1 := by
        intro k
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨_, hpos⟩
          have hle : 2 ^ k ≤ n := by
            by_contra hgt
            have : n / 2 ^ k = 0 := Nat.div_eq_of_lt (not_le.mp hgt)
            omega
          have := Nat.le_log_of_pow_le (by decide : 1 < 2) hle
          omega
        · intro hk
          have hk_le : k ≤ Nat.log 2 n := by omega
          have hpow : 2 ^ k ≤ n :=
            le_trans (Nat.pow_le_pow_right (by decide) hk_le) (Nat.pow_log_le_self 2 hn.ne')
          have hk_lt : k < n + 1 := lt_of_le_of_lt (le_trans (Nat.lt_two_pow_self.le) hpow)
            (Nat.lt_succ_self n)
          exact ⟨hk_lt, Nat.div_pos hpow (by positivity)⟩
      have hnd1 : ((List.range (n + 1)).filter fun k => decide (0 < n / 2 ^ k)).Nodup :=
        List.nodup_range.filter _
      have hperm : ((List.range (n + 1)).filter fun k => decide (0 < n / 2 ^ k)).Perm
          (List.range (Nat.log 2 n + 1)) :=
        (List.perm_ext_iff_of_nodup hnd1 List.nodup_range).mpr fun k => by
          rw [hmem k, List.mem_range]
      rw [hperm.length_eq, List.length_range, elemBits_eq]
      omega
  have hraw : ComputableInPolyTime
      (fun n => max 1 ((List.range (n + 1)).filter fun k => decide (0 < n / 2 ^ k)).length)
      encUnary encUnary := by
    have hfilt : ComputableInPolyTime
        (fun n => (List.range (n + 1)).filter fun k => decide (0 < n / 2 ^ k))
        encUnary (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (by fun_prop) (by
        have hsh := computableInPolyTime_shiftRight
        fun_prop)
    have hlen := (ComputableInPolyTime.length encUnary).comp hfilt
    have hpair := (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1).prod hlen
    exact ComputableInPolyTime.unary_max.comp hpair
  exact hraw.of_enc_eq fun n => by rw [hdef]

theorem computableInPolyTime_permBits : ComputableInPolyTime permBits encUnary encUnary := by
  have h : ComputableInPolyTime (fun n => n * elemBits n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).prod computableInPolyTime_elemBits)
  exact h.of_enc_eq fun n => by rw [permBits_eq]

/-- Little-endian binary decoding of a bit list to `ℕ` via `foldl` on the reversed list. -/
def decodeChunkUnary (bits : List Bool) : ℕ :=
  bits.reverse.foldl (fun acc bit => acc + acc + bit.toNat) 0

theorem decodeChunkUnary_le (bits : List Bool) : decodeChunkUnary bits < 2 ^ bits.length := by
  unfold decodeChunkUnary
  have hgen : ∀ l : List Bool, l.foldl (fun acc bit => acc + acc + bit.toNat) 0 < 2 ^ l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, pow_succ]
      cases b <;> simp <;> omega
  simpa using hgen bits.reverse

theorem decodeChunkUnary_ofFn {b : ℕ} (f : Fin b → Bool) :
    decodeChunkUnary (List.ofFn f) = decodeNat f := by
  unfold decodeChunkUnary
  induction b with
  | zero => simp [decodeNat_eq_sum]
  | succ b ih =>
    have hrev : (List.ofFn f).reverse =
        (List.ofFn (fun k : Fin b => f k.succ)).reverse ++ [f 0] := by
      rw [List.ofFn_succ, List.reverse_cons]
    rw [hrev, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (fun k => f k.succ),
      decodeNat_eq_sum f, Fin.sum_univ_succ, decodeNat_eq_sum]
    have hlow :
        (∑ k : Fin b, if f k.succ = true then 2 ^ k.succ.val else 0) =
          (∑ k : Fin b, if f k.succ = true then 2 ^ k.val else 0) +
          (∑ k : Fin b, if f k.succ = true then 2 ^ k.val else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.val_succ, pow_succ']
      cases f k.succ
      · simp
      · simp; omega
    rw [hlow]
    cases f 0
    · simp
    · simp; omega

/-- Decode `n` little-endian `elemBits n`-bit chunks from `bits : List Bool` into a `List ℕ`. -/
def decodeTupleList (n : ℕ) (bits : List Bool) : List ℕ :=
  (List.range n).map fun i =>
    decodeChunkUnary ((bits.drop (i * elemBits n)).take (elemBits n))

/-- Encode `vals : List ℕ` (length `n`) into `permBits n` little-endian bits. -/
def encodeTupleList (n : ℕ) (vals : List ℕ) : List Bool :=
  (List.range n).flatMap fun i =>
    (List.range (elemBits n)).map fun k => (vals.getD i 0).testBit k

theorem decodeTupleList_encodeTuple (n : ℕ) (f : Fin n → ℕ)
    (hf : ∀ i : Fin n, f i < 2 ^ elemBits n) :
    decodeTupleList n (List.ofFn (encodeTuple n f)) = List.ofFn f := by
  apply List.ext_getElem
  · simp [decodeTupleList]
  · intro i h1 h2
    simp only [decodeTupleList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : i < n := by simpa using h2
    have hchunk :
        ((List.ofFn (encodeTuple n f)).drop (i * elemBits n)).take (elemBits n) =
          List.ofFn (encodeNat (elemBits n) (f ⟨i, hi⟩)) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        have hmul : (i + 1) * elemBits n ≤ n * elemBits n := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at hmul
        rw [permBits_eq]; omega
      · intro k hk1 hk2
        have hk : k < elemBits n := by simpa using hk2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, encodeNat_apply]
        exact encodeTuple_apply_block n f ⟨i, hi⟩ ⟨k, hk⟩
    rw [hchunk, decodeChunkUnary_ofFn, decodeNat_encodeNat (hf ⟨i, hi⟩)]

theorem encodeTupleList_ofFn (n : ℕ) (f : Fin n → ℕ) :
    encodeTupleList n (List.ofFn f) = List.ofFn (encodeTuple n f) := by
  apply List.ext_getElem
  · simp only [encodeTupleList, List.length_flatMap, List.length_ofFn, List.length_map,
      List.length_range, permBits_eq, List.map_const', List.sum_replicate, smul_eq_mul]
  · intro p hp1 hp2
    have hp : p < permBits n := by simpa using hp2
    have hb : 0 < elemBits n := elemBits_pos n
    let q := p / elemBits n
    let r := p % elemBits n
    have hq : q < n := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← permBits_eq]; exact hp)
    have hr : r < elemBits n := Nat.mod_lt p hb
    have hflat : ∀ (l : List ℕ) (b : ℕ) (g : ℕ → ℕ → Bool) (idx : ℕ)
        (hidx : idx < (l.flatMap fun a => (List.range b).map (g a)).length),
        0 < b →
        (l.flatMap fun a => (List.range b).map (g a))[idx]'hidx =
          g (l[idx / b]'(by
            have hlen : (l.flatMap fun a => (List.range b).map (g a)).length = l.length * b := by
              simp [List.length_flatMap]
            rw [hlen] at hidx
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx))) (idx % b) := by
      intro l b g
      induction l with
      | nil => intro idx hidx _; simp at hidx
      | cons a tl ih =>
        intro idx hidx hb'
        simp only [List.flatMap_cons]
        by_cases hlt : idx < b
        · rw [List.getElem_append_left (by simp [hlt])]
          simp only [List.getElem_map, List.getElem_range]
          have hdiv0 : idx / b = 0 := Nat.div_eq_of_lt hlt
          have hmod : idx % b = idx := Nat.mod_eq_of_lt hlt
          simp [hdiv0, hmod]
        · rw [List.getElem_append_right (by simp; omega)]
          have hsub : idx - b < (tl.flatMap fun a => (List.range b).map (g a)).length := by
            simp only [List.flatMap_cons, List.length_append, List.length_map,
              List.length_range] at hidx
            omega
          have hrec := ih (idx - b) hsub hb'
          simp only [List.length_map, List.length_range]
          rw [hrec]
          have hdiv : idx / b = (idx - b) / b + 1 := by
            have := Nat.div_eq_sub_div hb' (not_lt.mp hlt); omega
          have hmod : idx % b = (idx - b) % b := by
            have := Nat.mod_eq_sub_mod (not_lt.mp hlt); omega
          simp [hdiv, hmod]
    have h1 := hflat (List.range n) (elemBits n) (fun i k => ((List.ofFn f).getD i 0).testBit k)
      p hp1 hb
    change ((List.range n).flatMap fun i =>
      (List.range (elemBits n)).map fun k => ((List.ofFn f).getD i 0).testBit k)[p]'hp1 = _
    rw [h1]
    simp only [List.getElem_range, List.getElem_ofFn, encodeTuple_apply]
    have hget : (List.ofFn f).getD q 0 = f ⟨q, hq⟩ := by
      simp [List.getD_eq_getElem?_getD, hq]
    exact congrArg (fun x => x.testBit r) hget

theorem computableInPolyTime_decodeTupleList :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeTupleList p.1 p.2)
      (encPair encUnary encBits) (encList encUnary) := by
  have hchunk : ComputableInPolyTime
      (fun q : ℕ × List Bool => decodeChunkUnary (q.2.take (elemBits q.1)))
      (encPair encUnary encBits) encUnary := by
    unfold decodeChunkUnary
    have hrev : ComputableInPolyTime
        (fun q : ℕ × List Bool => (q.2.take (elemBits q.1)).reverse)
        (encPair encUnary encBits) encBits := by
      have htake : ComputableInPolyTime
          (fun q : ℕ × List Bool => q.2.take (elemBits q.1))
          (encPair encUnary encBits) encBits :=
        ComputableInPolyTime.bitsTakeWithInput (by fun_prop)
          (computableInPolyTime_elemBits.comp (ComputableInPolyTime.fst encUnary encBits))
      have hlist := (Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp htake
      have hrevL := (ComputableInPolyTime.listReverse encBool).comp hlist
      have hback := (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hrevL
      exact hback.of_enc_eq fun q => rfl
    have hstep : ComputableInPolyTime (fun s : ℕ × Bool => s.1 + s.1 + s.2.toNat)
        (encPair encUnary encBool) encUnary := by fun_prop
    refine ComputableInPolyTime.foldl' (encA := encBool) (encB := encUnary) (encL := encBits)
      hrev (ComputableInPolyTime.const 0) hstep (B := fun q => 2 * q.1 + 2)
      (by
        have hb : ComputableInPolyTime (fun q : ℕ × List Bool => 2 * q.1 + 2)
            (encPair encUnary encBits) encUnary := by fun_prop
        exact hb.polyBounded) ?_
    intro q i _
    simp only [encUnary_apply, List.length_replicate]
    have hlen : (((q.2.take (elemBits q.1)).reverse).take i).length ≤ elemBits q.1 := by
      calc (((q.2.take (elemBits q.1)).reverse).take i).length
          ≤ ((q.2.take (elemBits q.1)).reverse).length := by
            simp only [List.length_take]; exact Nat.min_le_right _ _
        _ = (q.2.take (elemBits q.1)).length := List.length_reverse
        _ ≤ elemBits q.1 := List.length_take_le _ _
    have hpow : 2 ^ (((q.2.take (elemBits q.1)).reverse).take i).length ≤ 2 ^ elemBits q.1 :=
      Nat.pow_le_pow_right (by decide) hlen
    have hlt := decodeChunkUnary_le ((((q.2.take (elemBits q.1)).reverse).take i).reverse)
    simp only [decodeChunkUnary, List.reverse_reverse, List.length_reverse] at hlt
    exact le_trans hlt.le (le_trans hpow (two_pow_elemBits_le q.1))
  unfold decodeTupleList
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have hdrop : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × ℕ => r.1.2.drop (r.2 * elemBits r.1.1))
      (encPair (encPair encUnary encBits) encUnary) encBits := by
    have hmul : ComputableInPolyTime (fun r : (ℕ × List Bool) × ℕ => r.2 * elemBits r.1.1)
        (encPair (encPair encUnary encBits) encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.snd _ _).prod
          (computableInPolyTime_elemBits.comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.bitsDropWithInput (by fun_prop) hmul
  exact hchunk.comp
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod hdrop)

theorem computableInPolyTime_encodeTupleList :
    ComputableInPolyTime (fun p : ℕ × List ℕ => encodeTupleList p.1 p.2)
      (encPair encUnary (encList encUnary)) encBits := by
  have hinner : ComputableInPolyTime
      (fun r : (ℕ × List ℕ) × ℕ =>
        (List.range (elemBits r.1.1)).map fun k => (r.1.2.getD r.2 0).testBit k)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (computableInPolyTime_elemBits.comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
    have hget : ComputableInPolyTime
        (fun s : ((ℕ × List ℕ) × ℕ) × ℕ => s.1.1.2.getD s.1.2 0)
        (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encUnary := by
      fun_prop
    exact computableInPolyTime_testBit.comp (hget.prod (ComputableInPolyTime.snd _ _))
  have hflat : ComputableInPolyTime (fun p : ℕ × List ℕ => encodeTupleList p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encBool) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop) hinner
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hflat

end Papers.arxiv_2501_12579

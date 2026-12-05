module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Reductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Raw Minor Condition Builders and Binary Climb Sequences

This module provides reusable polynomial-time infrastructure shared across the `AIP`, `BLP`, and
`BLP+AIP` pattern constructions (Sections 6.2–6.4 of Larrauri, `arXiv:2504.04639`):

- `minorConditionOfRaw` and `computableInPolyTime_minorConditionOfRaw`: construct a
  `MinorCondition h` directly from raw arity and equation lists `(ars, eqs)` with an exact
  `minorConditionToRaw` round-trip.
- `binSteps`, `binStepsEval`, `binStepsEval_binSteps`, and `computableInPolyTime_binSteps`:
  compute an `O(log n)` sequence of `× 2` (`false`) and `+ 1` (`true`) steps from `1` to any
  positive integer `n ≥ 1` in polynomial time.
- `RawVarRef`, `RawGadgetEq`, `RawGadget`, and `computableInPolyTime_rawGadget_instEqs`:
  constant-size minor-condition gadget templates instantiated in polynomial time at binary variable
  indices `(anchor, ref, base)`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section RawMinorConditions

/-! ### Raw-to-Structured `MinorCondition h` Bridge -/

/-- Raw minor equation triple `((lhs, rhs), map)`. -/
abbrev RawMinorEq : Type := (ℕ × ℕ) × List ℕ

/-- Validity predicate for raw minor condition lists `(ars, eqs)` of arity bound `h`. -/
@[expose] def RawMCValid (h : ℕ+) (ars : List ℕ) (eqs : List RawMinorEq) : Prop :=
  (∀ a ∈ ars, 1 ≤ a ∧ a ≤ h.val) ∧
  (∀ e ∈ eqs, e.1.1 < ars.length ∧ e.1.2 < ars.length ∧
    e.2.length = ars.getD e.1.2 0 ∧
    ∀ y ∈ e.2, y < ars.getD e.1.1 0)

/-- Construct a `MinorCondition h` from validated raw lists `(ars, eqs)`. -/
@[expose] def minorConditionOfRaw (h : ℕ+) (ars : List ℕ) (eqs : List RawMinorEq)
    (hv : RawMCValid h ars eqs) : MinorCondition h where
  numVars := ars.length
  varAr i :=
    let ha := hv.1 ars[i.val] (List.getElem_mem i.isLt)
    ⟨⟨ars[i.val], ha.1⟩, ha.2⟩
  eqns := eqs.attach.map fun ⟨e, he⟩ =>
    let hev := hv.2 e he
    { lhs := ⟨e.1.1, hev.1⟩
      rhs := ⟨e.1.2, hev.2.1⟩
      map := fun k =>
        have hk : k.val < e.2.length := by
          have hk' := k.isLt
          have hget : ars.getD e.1.2 0 = ars[e.1.2]'hev.2.1 :=
            List.getD_eq_getElem ars 0 hev.2.1
          change k.val < ars[e.1.2]'hev.2.1 at hk'
          omega
        have hlt : e.2[k.val]'hk < ars[e.1.1]'hev.1 := by
          have hget : ars.getD e.1.1 0 = ars[e.1.1]'hev.1 :=
            List.getD_eq_getElem ars 0 hev.1
          have := hev.2.2.2 e.2[k.val] (List.getElem_mem hk)
          omega
        ⟨e.2[k.val]'hk, hlt⟩ }

/-- `minorConditionOfRaw` has `numVars = ars.length`. -/
@[simp] theorem minorConditionOfRaw_numVars (h : ℕ+) (ars : List ℕ) (eqs : List RawMinorEq)
    (hv : RawMCValid h ars eqs) :
    (minorConditionOfRaw h ars eqs hv).numVars = ars.length := rfl

/-- `minorConditionOfRaw` has `varAr i = ars[i]`. -/
@[simp] theorem minorConditionOfRaw_varAr (h : ℕ+) (ars : List ℕ) (eqs : List RawMinorEq)
    (hv : RawMCValid h ars eqs) (i : Fin ars.length) :
    ((minorConditionOfRaw h ars eqs hv).varAr i).val.val = ars[i.val] := rfl

/-- Round-trip identity: `minorConditionToRaw (minorConditionOfRaw h ars eqs hv) = (ars, eqs)`. -/
theorem minorConditionToRaw_ofRaw (h : ℕ+) (ars : List ℕ) (eqs : List RawMinorEq)
    (hv : RawMCValid h ars eqs) :
    minorConditionToRaw (minorConditionOfRaw h ars eqs hv) = (ars, eqs) := by
  apply Prod.ext
  · rw [minorConditionToRaw_fst]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [minorConditionOfRaw]
  · rw [minorConditionToRaw_snd]
    simp only [minorConditionOfRaw, List.map_map]
    have hmap : eqs.attach.map (fun (x : { e // e ∈ eqs }) =>
        (((x.val.1.1, x.val.1.2),
          (List.finRange (⟨ars[x.val.1.2]'(hv.2 x.val x.prop).2.1,
              (hv.1 _ (List.getElem_mem (hv.2 x.val x.prop).2.1)).1⟩ : ℕ+).val).map
            fun (r : Fin (⟨ars[x.val.1.2]'(hv.2 x.val x.prop).2.1,
                (hv.1 _ (List.getElem_mem (hv.2 x.val x.prop).2.1)).1⟩ : ℕ+).val) =>
              have hk : r.val < x.val.2.length := by
                have hk' : r.val < ars[x.val.1.2]'(hv.2 x.val x.prop).2.1 := r.isLt
                have hlen := (hv.2 x.val x.prop).2.2.1
                have hget := List.getD_eq_getElem ars 0 (hv.2 x.val x.prop).2.1
                rw [hget] at hlen
                omega
              x.val.2[r.val]'hk))) = eqs.attach.map Subtype.val := by
      refine List.map_congr_left fun ⟨e, he⟩ _ => ?_
      refine Prod.ext (Prod.ext rfl rfl) ?_
      have hev := hv.2 e he
      have hget : ars.getD e.1.2 0 = ars[e.1.2]'hev.2.1 := List.getD_eq_getElem ars 0 hev.2.1
      have hlen : e.2.length = ars[e.1.2]'hev.2.1 := by rw [← hget]; exact hev.2.2.1
      refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
      simp [List.getElem_map, List.getElem_finRange]
    exact hmap.trans ((List.attach_map_val (l := eqs) (f := id)).trans (List.map_id eqs))

/-- Any polynomial-time raw builder `(ars, eqs)` induces a polynomial-time `MinorCondition h`
builder under `encMinorCondition h`. -/
theorem computableInPolyTime_minorConditionOfRaw {α : Type} {enc : α ↪ List Bool}
    (h : ℕ+) (ars : α → List ℕ) (eqs : α → List RawMinorEq)
    (hv : ∀ a, RawMCValid h (ars a) (eqs a))
    (hars : ComputableInPolyTime ars enc (encList encUnary))
    (heqs : ComputableInPolyTime eqs enc
      (encList (encPair (encPair encNat encNat) (encList encUnary)))) :
    ComputableInPolyTime (fun a => minorConditionOfRaw h (ars a) (eqs a) (hv a))
      enc (encMinorCondition h) :=
  (hars.prod heqs).of_enc_eq fun a => by
    rw [encMinorCondition_apply, minorConditionToRaw_ofRaw]; rfl

/-- Extract the minor identity enforced by a raw equation `e ∈ eqs` on any assignment of
`minorConditionOfRaw h ars eqs hv`. -/
theorem minorAssignment_ofRaw_mem {h : ℕ+} {ars : List ℕ} {eqs : List RawMinorEq}
    {hv : RawMCValid h ars eqs} {M : Minion}
    (a : MinorAssignment (minorConditionOfRaw h ars eqs hv) M)
    {e : RawMinorEq} (he : e ∈ eqs) :
    let hev := hv.2 e he
    a.val ⟨e.1.1, hev.1⟩ =
      M.minor (a.val ⟨e.1.2, hev.2.1⟩) (fun k =>
        have hk : k.val < e.2.length := by
          have hk' := k.isLt
          have hget : ars.getD e.1.2 0 = ars[e.1.2]'hev.2.1 :=
            List.getD_eq_getElem ars 0 hev.2.1
          change k.val < ars[e.1.2]'hev.2.1 at hk'
          omega
        have hlt : e.2[k.val]'hk < ars[e.1.1]'hev.1 := by
          have hget : ars.getD e.1.1 0 = ars[e.1.1]'hev.1 :=
            List.getD_eq_getElem ars 0 hev.1
          have := hev.2.2.2 e.2[k.val] (List.getElem_mem hk)
          omega
        ⟨e.2[k.val]'hk, hlt⟩) := by
  have hmem : (⟨⟨e.1.1, (hv.2 e he).1⟩, ⟨e.1.2, (hv.2 e he).2.1⟩, fun k =>
      have hk : k.val < e.2.length := by
        have hk' := k.isLt
        have hlen := (hv.2 e he).2.2.1
        have hget : ars.getD e.1.2 0 = ars[e.1.2]'(hv.2 e he).2.1 :=
          List.getD_eq_getElem ars 0 (hv.2 e he).2.1
        change k.val < ars[e.1.2]'(hv.2 e he).2.1 at hk'
        omega
      have hlt : e.2[k.val]'hk < ars[e.1.1]'(hv.2 e he).1 := by
        have hget : ars.getD e.1.1 0 = ars[e.1.1]'(hv.2 e he).1 :=
          List.getD_eq_getElem ars 0 (hv.2 e he).1
        have := (hv.2 e he).2.2.2 e.2[k.val] (List.getElem_mem hk)
        omega
      ⟨e.2[k.val]'hk, hlt⟩⟩ :
      MinorEq (fun i : Fin (minorConditionOfRaw h ars eqs hv).numVars =>
        ((minorConditionOfRaw h ars eqs hv).varAr i).val)) ∈
      (minorConditionOfRaw h ars eqs hv).eqns :=
    List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩
  exact a.sat _ hmem

/-- Construct a `MinorAssignment` on `minorConditionOfRaw h ars eqs hv` by checking every raw
equation `e ∈ eqs`. -/
def minorAssignment_mkRaw {h : ℕ+} {ars : List ℕ} {eqs : List RawMinorEq}
    {hv : RawMCValid h ars eqs} {M : Minion}
    (val : (i : Fin (minorConditionOfRaw h ars eqs hv).numVars) →
      M.Elem ((minorConditionOfRaw h ars eqs hv).varAr i).val)
    (hsat : ∀ (e : RawMinorEq) (he : e ∈ eqs),
      let hev := hv.2 e he
      val ⟨e.1.1, hev.1⟩ =
        M.minor (val ⟨e.1.2, hev.2.1⟩) (fun k =>
          have hk : k.val < e.2.length := by
            have hk' := k.isLt
            have hget : ars.getD e.1.2 0 = ars[e.1.2]'hev.2.1 :=
              List.getD_eq_getElem ars 0 hev.2.1
            change k.val < ars[e.1.2]'hev.2.1 at hk'
            omega
          have hlt : e.2[k.val]'hk < ars[e.1.1]'hev.1 := by
            have hget : ars.getD e.1.1 0 = ars[e.1.1]'hev.1 :=
              List.getD_eq_getElem ars 0 hev.1
            have := hev.2.2.2 e.2[k.val] (List.getElem_mem hk)
            omega
          ⟨e.2[k.val]'hk, hlt⟩)) :
    MinorAssignment (minorConditionOfRaw h ars eqs hv) M where
  val := val
  sat e he := by
    obtain ⟨⟨raw, hraw⟩, _, rfl⟩ := List.mem_map.mp he
    exact hsat raw hraw

/-! ### Binary Climb Sequences (`1 ↦ n` via `× 2` and `+ 1`) -/

/-- Binary climb step list from `1` to `n ≥ 1`: `false` denotes `x ↦ 2 * x` and `true` denotes
`x ↦ x + 1`. Computed from `Nat.bits n` in `O(log n)` steps. -/
@[expose] def binSteps (n : ℕ) : List Bool :=
  (Nat.bits n).reverse.tail.flatMap fun b => if b then [false, true] else [false]

/-- Evaluate a `binSteps` list starting from `init`. -/
@[expose] def binStepsEval (init : ℕ) (steps : List Bool) : ℕ :=
  steps.foldl (fun acc b => if b then acc + 1 else 2 * acc) init

@[simp] theorem binStepsEval_nil (init : ℕ) : binStepsEval init [] = init := rfl

@[simp] theorem binStepsEval_cons (init : ℕ) (b : Bool) (steps : List Bool) :
    binStepsEval init (b :: steps) = binStepsEval (if b then init + 1 else 2 * init) steps := rfl

/-- `binStepsEval` distributes across list append. -/
theorem binStepsEval_append (init : ℕ) (l₁ l₂ : List Bool) :
    binStepsEval init (l₁ ++ l₂) = binStepsEval (binStepsEval init l₁) l₂ :=
  List.foldl_append

private theorem binStepsEval_bitsAux (l : List Bool) (acc : ℕ) :
    binStepsEval acc (l.flatMap fun b => if b then [false, true] else [false]) =
      l.foldl (fun a b => 2 * a + if b then 1 else 0) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, binStepsEval, List.foldl_cons, add_zero]
      exact ih _
    · simp only [List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
        binStepsEval, List.foldl_cons]
      exact ih _

private theorem foldl_bin_reverse (n : ℕ) :
    (Nat.bits n).reverse.foldl (fun a b => 2 * a + if b then 1 else 0) 0 = n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : b = false ∧ n = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hne : Nat.bit b n ≠ 0 := by
        intro h
        cases b
        · simp only [Nat.bit_false] at h
          exact h0 ⟨rfl, by omega⟩
        · simp only [Nat.bit_true] at h
          omega
      rw [Nat.bits_append_bit n b (fun hn => by
        subst hn; cases b <;> simp_all)]
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      cases b <;> simp [Nat.bit]

/-- For every `n ≥ 1`, `binSteps n` climbs from `1` to `n`. -/
theorem binStepsEval_binSteps {n : ℕ} (hn : 1 ≤ n) :
    binStepsEval 1 (binSteps n) = n := by
  have hbitsNe : Nat.bits n ≠ [] := by
    intro h
    have := foldl_bin_reverse n
    rw [h] at this; simp at this; omega
  have hlastAux : ∀ m : ℕ, 1 ≤ m → ∀ l : List Bool, l = Nat.bits m → (hl : l ≠ []) →
      l.getLast hl = true := by
    intro m; induction m using Nat.binaryRec with
    | zero => intro h0; omega
    | bit b m ih =>
      intro hpos l hl hne
      by_cases hm : m = 0
      · subst hm
        cases b
        · simp only [Nat.bit_false] at hpos; omega
        · have hb : l = [true] := by simpa [Nat.bit] using hl
          subst hb; rfl
      · have hneM : Nat.bits m ≠ [] := by
          intro h; have := foldl_bin_reverse m; rw [h] at this; simp at this; exact hm this.symm
        have hEq : l = b :: Nat.bits m := hl.trans (Nat.bits_append_bit m b (fun h => (hm h).elim))
        subst hEq
        rw [List.getLast_cons hneM]
        exact ih (by omega) (Nat.bits m) rfl hneM
  have hlast : (Nat.bits n).getLast hbitsNe = true := hlastAux n hn (Nat.bits n) rfl hbitsNe
  cases hrev : (Nat.bits n).reverse with
  | nil => exact (hbitsNe (List.reverse_eq_nil_iff.mp hrev)).elim
  | cons hd tl =>
    have hhd : hd = true := by
      have h1 : (Nat.bits n).reverse.head (List.reverse_ne_nil_iff.mpr hbitsNe) =
          (Nat.bits n).getLast hbitsNe := List.head_reverse (List.reverse_ne_nil_iff.mpr hbitsNe)
      rw [hlast] at h1
      simpa [hrev] using h1
    subst hhd
    have hfold := foldl_bin_reverse n
    rw [hrev] at hfold
    simp only [List.foldl_cons, mul_zero, zero_add, ↓reduceIte] at hfold
    dsimp only [binSteps]
    rw [hrev, List.tail_cons, binStepsEval_bitsAux, hfold]

private theorem bits_length_eq_size (n : ℕ) : (Nat.bits n).length = n.size := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    by_cases h0 : b = false ∧ m = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hne : Nat.bit b m ≠ 0 := by
        cases b
        · simp only [Nat.bit_false]; intro h; exact h0 ⟨rfl, by omega⟩
        · simp only [Nat.bit_true]; omega
      rw [Nat.bits_append_bit m b (fun hm => by subst hm; cases b <;> simp_all),
        List.length_cons, ih, Nat.size_bit hne]

/-- Length of `binSteps n` is at most `2 * n.size`. -/
theorem length_binSteps_le (n : ℕ) : (binSteps n).length ≤ 2 * n.size := by
  have hflat : ∀ (l : List Bool),
      (l.flatMap fun b => if b then [false, true] else [false]).length ≤ 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons b rest ih =>
      cases b <;> simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> omega
  have h1 := hflat (Nat.bits n).reverse.tail
  have h2 : (Nat.bits n).reverse.tail.length ≤ (Nat.bits n).length := by
    have := List.length_tail (l := (Nat.bits n).reverse)
    rw [List.length_reverse] at this
    omega
  have h3 : (Nat.bits n).length = n.size := bits_length_eq_size n
  unfold binSteps
  omega

/-- Computing `binSteps` runs in polynomial time from binary `ℕ`. -/
theorem computableInPolyTime_binSteps :
    ComputableInPolyTime binSteps encNat (encList encBool) := by
  have hbitsList : ComputableInPolyTime (fun l : List Bool => l) encBits (encList encBool) := by
    have hmap : ComputableInPolyTime
        (fun l : List Bool => (List.range l.length).map fun i => l.getD i false)
        encBits (encList encBool) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp ComputableInPolyTime.length_bits)
        (ComputableInPolyTime.bitsGetD false)
    exact hmap.of_enc_eq fun l => congrArg (encList encBool) <| by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp [List.getElem?_eq_getElem hi1]
  have hrev : ComputableInPolyTime (fun n : ℕ => (Nat.bits n).reverse) encNat (encList encBool) :=
    (ComputableInPolyTime.listReverse encBool).comp
      (hbitsList.comp ComputableInPolyTime.natBits)
  have htail : ComputableInPolyTime (fun n : ℕ => (Nat.bits n).reverse.tail)
      encNat (encList encBool) :=
    (ComputableInPolyTime.listTail encBool).comp hrev
  refine ComputableInPolyTime.flatMapWithInput htail ?_
  have hb : ComputableInPolyTime (fun p : ℕ × Bool => p.2) (encPair encNat encBool) encBool :=
    ComputableInPolyTime.snd encNat encBool
  exact ComputableInPolyTime.ite' hb
    (ComputableInPolyTime.const [false, true]) (ComputableInPolyTime.const [false])

/-! ### Constant-Size Minor-Condition Gadgets -/

/-- Symbolic variable reference inside a constant-size minor-condition gadget. -/
inductive RawVarRef where
  /-- The anchor variable `x` being constrained. -/
  | anchor
  /-- An optional shared global reference variable (e.g. `w_j` for BLP super-grid). -/
  | ref
  /-- The `k`-th local auxiliary variable allocated at `base + k`. -/
  | aux (k : ℕ)
  deriving DecidableEq

/-- Resolve a `RawVarRef` to a concrete variable index given `(anchor, ref, base)`. -/
@[expose] def RawVarRef.resolve (anchor ref base : ℕ) : RawVarRef → ℕ
  | .anchor => anchor
  | .ref => ref
  | .aux k => base + k

/-- A symbolic minor equation inside a constant-size gadget. -/
structure RawGadgetEq where
  /-- Left-hand variable reference. -/
  lhs : RawVarRef
  /-- Right-hand variable reference. -/
  rhs : RawVarRef
  /-- Minor map list (entries `< ar(lhs)`, length `= ar(rhs)`). -/
  map : List ℕ

/-- A constant-size minor-condition gadget template with `auxArs` fresh auxiliary variables. -/
structure RawGadget where
  /-- Arities of the local auxiliary variables allocated at `base, base + 1, ...`. -/
  auxArs : List ℕ
  /-- Symbolic minor equations instantiated at `(anchor, ref, base)`. -/
  eqs : List RawGadgetEq

/-- Instantiate a `RawGadget`'s equations at concrete variable indices `(anchor, ref, base)`. -/
@[expose] def RawGadget.instEqs (g : RawGadget) (anchor ref base : ℕ) : List RawMinorEq :=
  g.eqs.map fun e => ((e.lhs.resolve anchor ref base, e.rhs.resolve anchor ref base), e.map)

private theorem computableInPolyTime_resolve (r : RawVarRef) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => r.resolve p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  cases r with
  | anchor =>
    exact (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  | ref =>
    exact (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  | aux k =>
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.snd (encPair encNat encNat) encNat)
      (ComputableInPolyTime.const k)

/-- Instantiating any fixed `RawGadget` at binary `(anchor, ref, base)` runs in polynomial time. -/
theorem computableInPolyTime_rawGadget_instEqs (g : RawGadget) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => g.instEqs p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat)
      (encList (encPair (encPair encNat encNat) (encList encUnary))) := by
  unfold RawGadget.instEqs
  refine ComputableInPolyTime.mapConst g.eqs fun e _ => ?_
  exact ((computableInPolyTime_resolve e.lhs).prod (computableInPolyTime_resolve e.rhs)).prod
    (ComputableInPolyTime.const e.map)

/-! ### Symbolic Step and Relation Gadgets (`StepGadget`) -/

/-- Symbolic variable reference inside a constant-size gadget instantiated at
`(prev, next, ref, base)` with global prefix variables `glob k`. -/
inductive StepVarRef where
  /-- Primary/previous anchor variable (`x_{R, r}` for relations, `node 0` for origin, `node s`
  for step `s`). -/
  | prev
  /-- Target/next anchor variable (`node (s + 1)` for step `s`). -/
  | next
  /-- Dynamic global reference variable (`refIdx J.size`). -/
  | ref
  /-- Fixed global prefix variable at index `k`. -/
  | glob (k : ℕ)
  /-- Local auxiliary variable at `base + k`. -/
  | aux (k : ℕ)
  deriving DecidableEq

/-- Resolve a `StepVarRef` to a concrete variable index. -/
@[expose] def StepVarRef.resolve (prev next ref base : ℕ) : StepVarRef → ℕ
  | .prev => prev
  | .next => next
  | .ref => ref
  | .glob k => k
  | .aux k => base + k

@[simp] theorem StepVarRef.resolve_prev (p n r b : ℕ) :
    StepVarRef.prev.resolve p n r b = p := rfl
@[simp] theorem StepVarRef.resolve_next (p n r b : ℕ) :
    StepVarRef.next.resolve p n r b = n := rfl
@[simp] theorem StepVarRef.resolve_ref (p n r b : ℕ) :
    StepVarRef.ref.resolve p n r b = r := rfl
@[simp] theorem StepVarRef.resolve_glob (p n r b k : ℕ) :
    (StepVarRef.glob k).resolve p n r b = k := rfl
@[simp] theorem StepVarRef.resolve_aux (p n r b k : ℕ) :
    (StepVarRef.aux k).resolve p n r b = b + k := rfl

/-- Expected arity of a `StepVarRef` given local and global arity parameters. -/
@[expose] def StepVarRef.ar (prevAr nextAr refAr : ℕ) (globAr : ℕ → ℕ) (auxArs : List ℕ) :
    StepVarRef → ℕ
  | .prev => prevAr
  | .next => nextAr
  | .ref => refAr
  | .glob k => globAr k
  | .aux k => auxArs.getD k 0

@[simp] theorem StepVarRef.ar_prev (p n r : ℕ) (g : ℕ → ℕ) (a : List ℕ) :
    StepVarRef.prev.ar p n r g a = p := rfl
@[simp] theorem StepVarRef.ar_next (p n r : ℕ) (g : ℕ → ℕ) (a : List ℕ) :
    StepVarRef.next.ar p n r g a = n := rfl
@[simp] theorem StepVarRef.ar_ref (p n r : ℕ) (g : ℕ → ℕ) (a : List ℕ) :
    StepVarRef.ref.ar p n r g a = r := rfl
@[simp] theorem StepVarRef.ar_glob (p n r : ℕ) (g : ℕ → ℕ) (a : List ℕ) (k : ℕ) :
    (StepVarRef.glob k).ar p n r g a = g k := rfl
@[simp] theorem StepVarRef.ar_aux (p n r : ℕ) (g : ℕ → ℕ) (a : List ℕ) (k : ℕ) :
    (StepVarRef.aux k).ar p n r g a = a.getD k 0 := rfl

/-- Bounds check ensuring a `StepVarRef` refers to a valid global or local auxiliary slot. -/
@[expose] def StepVarRef.InBounds (globLen auxLen : ℕ) : StepVarRef → Prop
  | .prev => True
  | .next => True
  | .ref => True
  | .glob k => k < globLen
  | .aux k => k < auxLen

@[simp] theorem StepVarRef.inBounds_prev (g a : ℕ) : StepVarRef.prev.InBounds g a := trivial
@[simp] theorem StepVarRef.inBounds_next (g a : ℕ) : StepVarRef.next.InBounds g a := trivial
@[simp] theorem StepVarRef.inBounds_ref (g a : ℕ) : StepVarRef.ref.InBounds g a := trivial
@[simp] theorem StepVarRef.inBounds_glob (g a k : ℕ) :
    (StepVarRef.glob k).InBounds g a ↔ k < g := Iff.rfl
@[simp] theorem StepVarRef.inBounds_aux (g a k : ℕ) :
    (StepVarRef.aux k).InBounds g a ↔ k < a := Iff.rfl

/-- A symbolic minor equation inside a `StepGadget`. -/
structure StepGadgetEq where
  /-- Left-hand variable reference. -/
  lhs : StepVarRef
  /-- Right-hand variable reference. -/
  rhs : StepVarRef
  /-- Minor map entries (`< ar(lhs)`, length `= ar(rhs)`). -/
  map : List ℕ

/-- A constant-size minor-condition gadget with `auxArs` local auxiliary variables. -/
structure StepGadget where
  /-- Arities of the local auxiliary variables allocated at `base, base + 1, ...`. -/
  auxArs : List ℕ
  /-- Symbolic minor equations instantiated at `(prev, next, ref, base)`. -/
  eqs : List StepGadgetEq

/-- Instantiate a `StepGadget`'s equations at concrete indices `(prev, next, ref, base)`. -/
@[expose] def StepGadget.instEqs (g : StepGadget) (prev next ref base : ℕ) : List RawMinorEq :=
  g.eqs.map fun e =>
    ((e.lhs.resolve prev next ref base, e.rhs.resolve prev next ref base), e.map)

@[simp] theorem StepGadget.instEqs_mk (auxArs : List ℕ) (eqs : List StepGadgetEq)
    (prev next ref base : ℕ) :
    (StepGadget.mk auxArs eqs).instEqs prev next ref base =
      eqs.map fun e =>
        ((e.lhs.resolve prev next ref base, e.rhs.resolve prev next ref base), e.map) := rfl

/-- Local validity of a `StepGadget` against arity bound `h` and contextual arities. -/
@[expose] def StepGadget.Valid (h : ℕ+) (globLen : ℕ) (globAr : ℕ → ℕ)
    (refAr prevAr nextAr : ℕ) (g : StepGadget) : Prop :=
  (∀ a ∈ g.auxArs, 1 ≤ a ∧ a ≤ h.val) ∧
  ∀ e ∈ g.eqs,
    e.lhs.InBounds globLen g.auxArs.length ∧
    e.rhs.InBounds globLen g.auxArs.length ∧
    e.map.length = e.rhs.ar prevAr nextAr refAr globAr g.auxArs ∧
    ∀ y ∈ e.map, y < e.lhs.ar prevAr nextAr refAr globAr g.auxArs

private theorem computableInPolyTime_stepResolve (r : StepVarRef) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => r.resolve p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat := by
  let encP := encPair encNat encNat
  cases r with
  | prev => exact (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst encP encP)
  | next => exact (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst encP encP)
  | ref => exact (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd encP encP)
  | glob k => exact ComputableInPolyTime.const k
  | aux k =>
    exact ComputableInPolyTime.binary_add'
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd encP encP))
      (ComputableInPolyTime.const k)

/-- Instantiating any fixed `StepGadget` at binary `(prev, next, ref, base)` runs in polynomial
time. -/
theorem computableInPolyTime_stepGadget_instEqs (g : StepGadget) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => g.instEqs p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encList (encPair (encPair encNat encNat) (encList encUnary))) := by
  unfold StepGadget.instEqs
  refine ComputableInPolyTime.mapConst g.eqs fun e _ => ?_
  exact ((computableInPolyTime_stepResolve e.lhs).prod
    (computableInPolyTime_stepResolve e.rhs)).prod (ComputableInPolyTime.const e.map)

end RawMinorConditions

end Papers.arxiv_2504_04639

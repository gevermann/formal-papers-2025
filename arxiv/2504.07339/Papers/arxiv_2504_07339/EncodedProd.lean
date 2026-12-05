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
public import Papers.arxiv_2504_07339.GraphFamilies
public import Papers.arxiv_2504_07339.TM0Bridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic

/-!
# Primitive-Recursive Product Combinators on Encoded Distributed Machines

This module constructs primitive-recursive table-level implementations of neighbourhood-count
projection and the stable-consensus / halting-preserving product machines (`lem:intersection`)
for Principato, Esparza, and Czerner (`arXiv:2504.07339`).

## Main definitions

* `zmod3EquivFin3`, `sfLabelEquivFin12`: canonical finite-index bijections for `ZMod 3` and
  `SFLabel`.
* `projNbhdCode`: base-`(β + 1)` neighbourhood-count projection along an encoded partial state map.
* `EncodedMachine.prodStable`, `EncodedMachine.prodHalt`: primitive-recursive product machines.

## Main results

* `mul_right_add_div`, `mul_right_add_mod`: row-major quotient and remainder identities.
* `primrec_projNbhdCode`, `projNbhdCode_eq_encodeNbhd`.
* `EncodedMachine.primrec_prodStable`, `prodStable_wellFormed`, `prodStable_iso`.
* `EncodedMachine.primrec_prodHalt`, `prodHalt_wellFormed`, `prodHalt_iso`.
-/

public section

namespace Papers.arxiv_2504_07339

/-! ### Arithmetic & Canonical Bijection Helpers -/

/-- Row-major quotient identity `(a * b + c) / b = a` for `c < b`. -/
theorem mul_right_add_div {a b c : ℕ} (hb : 0 < b) (hc : c < b) :
    (a * b + c) / b = a := by
  rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

/-- Row-major remainder identity `(a * b + c) % b = c` for `c < b`. -/
theorem mul_right_add_mod {a b c : ℕ} (hc : c < b) :
    (a * b + c) % b = c := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- Canonical equivalence `ZMod 3 ≃ Fin 3`. -/
def zmod3EquivFin3 : ZMod 3 ≃ Fin 3 where
  toFun z := ⟨z.val, ZMod.val_lt z⟩
  invFun i := (i.val : ZMod 3)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv i := by
    apply Fin.ext
    dsimp only []
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

/-- Underlying natural-number value of `zmod3EquivFin3`. -/
theorem zmod3EquivFin3_val (z : ZMod 3) : (zmod3EquivFin3 z).val = z.val := by rfl

/-- Canonical equivalence `SFLabel = ZMod 3 × Dir × Bool ≃ Fin 12` with `i / 4 = z.val`. -/
def sfLabelEquivFin12 : SFLabel ≃ Fin 12 where
  toFun l :=
    ⟨l.1.val * 4 + (match l.2.1 with | .left => 0 | .right => 2) + l.2.2.toNat, by
      have hz := ZMod.val_lt l.1
      have hb := Bool.toNat_le l.2.2
      cases l.2.1 <;> dsimp only [] <;> omega⟩
  invFun i :=
    (((i.val / 4 : ℕ) : ZMod 3),
     if (i.val / 2) % 2 = 0 then .left else .right,
     decide (i.val % 2 = 1))
  left_inv l := by
    rcases l with ⟨z, d, b⟩
    fin_cases z <;> cases d <;> cases b <;> decide
  right_inv i := by
    fin_cases i <;> decide

/-- First-component projection property of `sfLabelEquivFin12`. -/
theorem sfLabelEquivFin12_div_four (l : SFLabel) :
    (sfLabelEquivFin12 l).val / 4 = (zmod3EquivFin3 l.1).val := by
  rcases l with ⟨z, d, b⟩
  fin_cases z <;> cases d <;> cases b <;> decide

/-- Row-major equivalence `Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂)`. -/
def prodFinEquiv (n₁ n₂ : ℕ) : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) where
  toFun p := ⟨p.1.val * n₂ + p.2.val, by
    have h1 : p.1.val + 1 ≤ n₁ := p.1.isLt
    have h2 : p.2.val < n₂ := p.2.isLt
    have hmul : (p.1.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ h1
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  invFun q :=
    have hpos : 0 < n₂ := by
      by_contra h0
      have hq : q.val < n₁ * n₂ := q.isLt
      have hmul0 : n₁ * n₂ = 0 := by
        have : n₂ = 0 := by omega
        rw [this, Nat.mul_zero]
      omega
    (⟨q.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.isLt (Nat.mul_comm n₁ n₂))⟩,
     ⟨q.val % n₂, Nat.mod_lt _ hpos⟩)
  left_inv p := by
    have hpos : 0 < n₂ := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only []
    · exact mul_right_add_div hpos p.2.isLt
    · exact mul_right_add_mod p.2.isLt
  right_inv q := by
    apply Fin.ext
    dsimp only []
    rw [Nat.mul_comm (q.val / n₂), Nat.div_add_mod]

/-- Value formula for `prodFinEquiv`. -/
theorem prodFinEquiv_val (n₁ n₂ : ℕ) (p : Fin n₁ × Fin n₂) :
    (prodFinEquiv n₁ n₂ p).val = p.1.val * n₂ + p.2.val := by rfl

/-- Inverse first coordinate of `prodFinEquiv`. -/
theorem prodFinEquiv_symm_fst_val (n₁ n₂ : ℕ) (q : Fin (n₁ * n₂)) :
    ((prodFinEquiv n₁ n₂).symm q).1.val = q.val / n₂ := by rfl

/-- Inverse second coordinate of `prodFinEquiv`. -/
theorem prodFinEquiv_symm_snd_val (n₁ n₂ : ℕ) (q : Fin (n₁ * n₂)) :
    ((prodFinEquiv n₁ n₂).symm q).2.val = q.val % n₂ := by rfl

/-- Equivalence `Option (Fin n₁ × Fin n₂) ≃ Fin (n₁ * n₂ + 1)` placing `none` at `0`. -/
private def optProdFinEquiv (n₁ n₂ : ℕ) : Option (Fin n₁ × Fin n₂) ≃ Fin (n₁ * n₂ + 1) where
  toFun
    | none => ⟨0, Nat.succ_pos _⟩
    | some p => ⟨(prodFinEquiv n₁ n₂ p).val + 1, Nat.succ_lt_succ (prodFinEquiv n₁ n₂ p).isLt⟩
  invFun q :=
    if h : q.val = 0 then none
    else some ((prodFinEquiv n₁ n₂).symm ⟨q.val - 1, by have := q.isLt; omega⟩)
  left_inv s := by
    cases s with
    | none => simp
    | some p =>
      dsimp only []
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
        Equiv.symm_apply_apply]
  right_inv q := by
    by_cases h : q.val = 0
    · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
      apply Fin.ext; dsimp only []; omega

private theorem optProdFinEquiv_symm_zero (n₁ n₂ : ℕ) {s : Fin (n₁ * n₂ + 1)} (hs : s.val = 0) :
    (optProdFinEquiv n₁ n₂).symm s = none := by
  dsimp only [optProdFinEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  simp only [hs, ↓reduceDIte]

private theorem optProdFinEquiv_symm_ne_zero (n₁ n₂ : ℕ) {s : Fin (n₁ * n₂ + 1)} (hs : s.val ≠ 0) :
    (optProdFinEquiv n₁ n₂).symm s =
      some ((prodFinEquiv n₁ n₂).symm ⟨s.val - 1, by have := s.isLt; omega⟩) := by
  dsimp only [optProdFinEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  simp only [hs, ↓reduceDIte]

/-! ### Neighbourhood-Count Projection on Encoded Vectors -/

/-- Sum over `List.range m` expressed via `List.foldl`. -/
theorem foldl_range_add (m : ℕ) (g : ℕ → ℕ) (init : ℕ) :
    (List.range m).foldl (fun acc i ↦ acc + g i) init =
      init + ∑ i : Fin m, g i.val := by
  induction m generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih init, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_assoc]

/-- Inner fiber-sum helper for `projNbhdCode`. -/
private def projFiberSum (tbl : List ℕ) (β' nc q : ℕ) : ℕ :=
  (List.range tbl.length).foldl
    (fun sum q' ↦ sum + if tbl.getD q' 0 = q + 1 then nbhdDigit β' nc q' else 0) 0

private theorem primrec_projFiberSum :
    Primrec fun x : (List ℕ × ℕ) × (ℕ × ℕ) ↦ projFiberSum x.1.1 x.1.2 x.2.1 x.2.2 := by
  dsimp only [projFiberSum]
  let A := (List ℕ × ℕ) × (ℕ × ℕ)
  have hstep : Primrec₂ fun (a : A) (sq : ℕ × ℕ) ↦
      sq.1 + if a.1.1.getD sq.2 0 = a.2.2 + 1 then nbhdDigit a.1.2 a.2.1 sq.2 else 0 := by
    have hcond : PrimrecPred fun z : A × ℕ × ℕ ↦ z.1.1.1.getD z.2.2 0 = z.1.2.2 + 1 :=
      Primrec.eq.comp
        ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hdig : Primrec fun z : A × ℕ × ℕ ↦ nbhdDigit z.1.1.2 z.1.2.1 z.2.2 :=
      primrec_nbhdDigit.comp
        (Primrec.pair
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd))
    exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.ite hcond hdig (Primrec.const 0))).to₂
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.const 0) hstep

/-- Compute the base-`(β + 1)` code of a projected neighbourhood vector from `nc` (base `β' + 1`,
length `tbl.length`) along projection table `tbl : List ℕ` (`0 = none`, `q + 1 = some q`). -/
def projNbhdCode (tbl : List ℕ) (nQ β β' nc : ℕ) : ℕ :=
  (List.range nQ).foldl (fun acc q ↦ acc + min (projFiberSum tbl β' nc q) β * (β + 1) ^ q) 0

/-- `projNbhdCode` is primitive recursive in all five arguments. -/
theorem primrec_projNbhdCode :
    Primrec fun x : (List ℕ × ℕ) × (ℕ × ℕ) × ℕ ↦
      projNbhdCode x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2 := by
  dsimp only [projNbhdCode]
  let X := (List ℕ × ℕ) × (ℕ × ℕ) × ℕ
  have hstep : Primrec₂ fun (x : X) (aq : ℕ × ℕ) ↦
      aq.1 + min (projFiberSum x.1.1 x.2.1.2 x.2.2 aq.2) x.2.1.1 * (x.2.1.1 + 1) ^ aq.2 := by
    have hfib : Primrec fun y : X × ℕ × ℕ ↦
        projFiberSum y.1.1.1 y.1.2.1.2 y.1.2.2 y.2.2 :=
      primrec_projFiberSum.comp
        (Primrec.pair
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)))
    have hβ : Primrec fun y : X × ℕ × ℕ ↦ y.1.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hpow : Primrec fun y : X × ℕ × ℕ ↦ (y.1.2.1.1 + 1) ^ y.2.2 :=
      primrec_nat_pow.comp (Primrec.succ.comp hβ) (Primrec.snd.comp Primrec.snd)
    exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.nat_min.comp hfib hβ) hpow)).to₂
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0) hstep

/-- `projNbhdCode` matches `encodeNbhd` of `projNbhdCount` whenever `tbl` represents `f`. -/
theorem projNbhdCode_eq_encodeNbhd {nQ' nQ β β' : ℕ}
    (f : Fin nQ' → Option (Fin nQ)) (tbl : List ℕ) (hlen : tbl.length = nQ')
    (htbl : ∀ q' : Fin nQ', tbl.getD q'.val 0 =
      match f q' with | none => 0 | some q => q.val + 1)
    (N : Fin nQ' → Fin (β' + 1)) :
    projNbhdCode tbl nQ β β' (encodeNbhd β' N) =
      encodeNbhd β (projNbhdCount inferInstance f β β' N) := by
  dsimp only [projNbhdCode, projFiberSum]
  rw [foldl_range_add, Nat.zero_add]
  change ∑ i : Fin nQ, _ =
    ∑ r : Fin nQ, (projNbhdCount inferInstance f β β' N r).val * (β + 1) ^ r.val
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [projNbhdCount_val, hlen, foldl_range_add, Nat.zero_add]
  congr 2
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [htbl q', nbhdDigit_encodeNbhd]
  cases hf : f q' with
  | none => simp
  | some r => simp only [Option.some.injEq, Nat.succ_inj, Fin.ext_iff]

/-- Evaluation of `toMachine.init` on an `EncodedMachine.mkFromFn`. -/
theorem mkFromFn_toMachine_init_val {α : Type*} {nQ nΛ β : α → ℕ}
    {initFn : α → ℕ → ℕ} {accFn rejFn : α → ℕ → Bool} {deltaFn : α → ℕ × ℕ → ℕ} {a : α}
    (h : (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).WellFormed)
    (l : Fin (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).numΛ) :
    (((EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).toMachine h).init l).val =
      initFn a l.val := by
  rw [EncodedMachine.toMachine_init_val]
  simp only [EncodedMachine.mkFromFn_initTable, List.getElem_map, List.getElem_range]

/-- Evaluation of `toMachine.delta` on an `EncodedMachine.mkFromFn`. -/
theorem mkFromFn_toMachine_delta_val {α : Type*} {nQ nΛ β : α → ℕ}
    {initFn : α → ℕ → ℕ} {accFn rejFn : α → ℕ → Bool} {deltaFn : α → ℕ × ℕ → ℕ} {a : α}
    (h : (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).WellFormed)
    (q : Fin (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).numQ)
    (N : Fin (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).numQ →
      Fin ((EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).beta + 1)) :
    (((EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).toMachine h).delta q N).val =
      deltaFn a (q.val, encodeNbhd (β a) N) := by
  have h1 := EncodedMachine.evalDelta_eq_toMachine h q N
  rw [← h1]
  let N' : Fin (nQ a) → Fin (β a + 1) := N
  have hq_lt : q.val < nQ a := q.isLt
  have hq : q.val < ((List.range (nQ a)).map fun q' ↦
      (List.range ((β a + 1) ^ nQ a)).map fun nc ↦ deltaFn a (q', nc)).length := by
    simp [hq_lt]
  have hnc_lt : encodeNbhd (β a) N' < (β a + 1) ^ nQ a := encodeNbhd_lt (β a) N'
  have hnc : encodeNbhd (β a) N' < ((List.range ((β a + 1) ^ nQ a)).map
      fun nc ↦ deltaFn a (q.val, nc)).length := by simp [hnc_lt]
  change (((List.range (nQ a)).map fun q' ↦
      (List.range ((β a + 1) ^ nQ a)).map fun nc ↦ deltaFn a (q', nc)).getD q.val []).getD
      (encodeNbhd (β a) N') 0 = deltaFn a (q.val, encodeNbhd (β a) N')
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem hnc]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]

/-- Evaluation of `toMachine.accept` on an `EncodedMachine.mkFromFn`. -/
theorem mkFromFn_toMachine_mem_accept_iff {α : Type*} {nQ nΛ β : α → ℕ}
    {initFn : α → ℕ → ℕ} {accFn rejFn : α → ℕ → Bool} {deltaFn : α → ℕ × ℕ → ℕ} {a : α}
    (h : (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).WellFormed)
    (q : Fin (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).numQ) :
    q ∈ ((EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).toMachine h).accept ↔
      accFn a q.val = true := by
  change ((List.range (nQ a)).map (accFn a)).getD q.val false = true ↔ accFn a q.val = true
  have hq_lt : q.val < nQ a := q.isLt
  have hq : q.val < ((List.range (nQ a)).map (accFn a)).length := by simp [hq_lt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]

/-- Evaluation of `toMachine.reject` on an `EncodedMachine.mkFromFn`. -/
theorem mkFromFn_toMachine_mem_reject_iff {α : Type*} {nQ nΛ β : α → ℕ}
    {initFn : α → ℕ → ℕ} {accFn rejFn : α → ℕ → Bool} {deltaFn : α → ℕ × ℕ → ℕ} {a : α}
    (h : (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).WellFormed)
    (q : Fin (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).numQ) :
    q ∈ ((EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).toMachine h).reject ↔
      rejFn a q.val = true := by
  change ((List.range (nQ a)).map (rejFn a)).getD q.val false = true ↔ rejFn a q.val = true
  have hq_lt : q.val < nQ a := q.isLt
  have hq : q.val < ((List.range (nQ a)).map (rejFn a)).length := by simp [hq_lt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]

/-- Helper for evaluating `((List.range n).map g).getD i 0` at `i < n`. -/
theorem getD_map_range {n i : ℕ} (g : ℕ → ℕ) (hi : i < n) :
    ((List.range n).map g).getD i 0 = g i := by
  have hlt : i < ((List.range n).map g).length := by simp [hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, List.getElem_map, List.getElem_range]

/-- Helper for `e.initTable.getD l 0 < e.numQ` on a well-formed machine. -/
theorem getD_initTable_lt {e : EncodedMachine} (h : e.WellFormed) {l : ℕ}
    (hl : l < e.numΛ) : e.initTable.getD l 0 < e.numQ := by
  have hlt : l < e.initTable.length := by rw [h.initTable_length]; exact hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact h.initTable_lt _ (List.getElem_mem hlt)

/-- Helper for `e.evalDelta q nc < e.numQ` on a well-formed machine. -/
theorem evalDelta_lt {e : EncodedMachine} (h : e.WellFormed) {q nc : ℕ}
    (hq : q < e.numQ) (hnc : nc < (e.beta + 1) ^ e.numQ) :
    e.evalDelta q nc < e.numQ := by
  have hql : q < e.deltaTable.length := by rw [h.deltaTable_length]; exact hq
  have hrow := h.deltaTable_spec _ (List.getElem_mem hql)
  have hncl : nc < (e.deltaTable[q]'hql).length := by rw [hrow.1]; exact hnc
  rw [EncodedMachine.evalDelta_eq]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hql, Option.getD_some,
    List.getElem?_eq_getElem hncl, Option.getD_some]
  exact hrow.2 _ (List.getElem_mem hncl)

/-- Every projected neighbourhood code is strictly less than `(β + 1) ^ nQ`. -/
theorem projNbhdCode_lt (tbl : List ℕ) (nQ β β' nc : ℕ) :
    projNbhdCode tbl nQ β β' nc < (β + 1) ^ nQ := by
  let N : Fin nQ → Fin (β + 1) := fun q ↦
    ⟨min (projFiberSum tbl β' nc q.val) β, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have heq : projNbhdCode tbl nQ β β' nc = encodeNbhd β N := by
    rw [encodeNbhd_eq]
    dsimp only [projNbhdCode, N]
    rw [foldl_range_add, Nat.zero_add]
  rw [heq]
  exact encodeNbhd_lt β N

/-! ### Stable-Consensus Product Combinator (`prodStable`) -/

private def prodStableTbl₁ (p : EncodedMachine × EncodedMachine) : List ℕ :=
  (List.range (p.1.numQ * p.2.numQ)).map fun q' ↦ q' / p.2.numQ + 1

private def prodStableTbl₂ (p : EncodedMachine × EncodedMachine) : List ℕ :=
  (List.range (p.1.numQ * p.2.numQ)).map fun q' ↦ q' % p.2.numQ + 1

private def prodStableDelta (p : EncodedMachine × EncodedMachine) (qnc : ℕ × ℕ) : ℕ :=
  let β := max p.1.beta p.2.beta
  let nc₁ := projNbhdCode (prodStableTbl₁ p) p.1.numQ p.1.beta β qnc.2
  let nc₂ := projNbhdCode (prodStableTbl₂ p) p.2.numQ p.2.beta β qnc.2
  p.1.evalDelta (qnc.1 / p.2.numQ) nc₁ * p.2.numQ + p.2.evalDelta (qnc.1 % p.2.numQ) nc₂

/-- Primitive-recursive stable-consensus product of two `EncodedMachine`s. -/
def EncodedMachine.prodStable (e₁ e₂ : EncodedMachine) : EncodedMachine :=
  EncodedMachine.mkFromFn
    (fun p : EncodedMachine × EncodedMachine ↦ p.1.numQ * p.2.numQ)
    (fun p ↦ p.1.numΛ)
    (fun p ↦ max p.1.beta p.2.beta)
    (fun p l ↦ p.1.initTable.getD l 0 * p.2.numQ + p.2.initTable.getD l 0)
    (fun p q ↦ p.1.acceptTable.getD (q / p.2.numQ) false &&
      p.2.acceptTable.getD (q % p.2.numQ) false)
    (fun p q ↦ p.1.rejectTable.getD (q / p.2.numQ) false ||
      p.2.rejectTable.getD (q % p.2.numQ) false)
    prodStableDelta
    (e₁, e₂)

private theorem primrec_prodStableTbl₁ : Primrec prodStableTbl₁ :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_mul.comp
      (EncodedMachine.primrec_numQ.comp Primrec.fst)
      (EncodedMachine.primrec_numQ.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd
      (EncodedMachine.primrec_numQ.comp (Primrec.snd.comp Primrec.fst)))).to₂

private theorem primrec_prodStableTbl₂ : Primrec prodStableTbl₂ :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_mul.comp
      (EncodedMachine.primrec_numQ.comp Primrec.fst)
      (EncodedMachine.primrec_numQ.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.nat_mod.comp Primrec.snd
      (EncodedMachine.primrec_numQ.comp (Primrec.snd.comp Primrec.fst)))).to₂

private theorem primrec_prodStableDelta : Primrec₂ prodStableDelta := by
  let Y := (EncodedMachine × EncodedMachine) × ℕ × ℕ
  change Primrec fun y : Y ↦
    y.1.1.evalDelta (y.2.1 / y.1.2.numQ)
      (projNbhdCode (prodStableTbl₁ y.1) y.1.1.numQ y.1.1.beta (max y.1.1.beta y.1.2.beta) y.2.2) *
      y.1.2.numQ +
    y.1.2.evalDelta (y.2.1 % y.1.2.numQ)
      (projNbhdCode (prodStableTbl₂ y.1) y.1.2.numQ y.1.2.beta (max y.1.1.beta y.1.2.beta) y.2.2)
  have hQ₁ : Primrec fun y : Y ↦ y.1.1.numQ :=
    EncodedMachine.primrec_numQ.comp (Primrec.fst.comp Primrec.fst)
  have hQ₂ : Primrec fun y : Y ↦ y.1.2.numQ :=
    EncodedMachine.primrec_numQ.comp (Primrec.snd.comp Primrec.fst)
  have hβ₁ : Primrec fun y : Y ↦ y.1.1.beta :=
    EncodedMachine.primrec_beta.comp (Primrec.fst.comp Primrec.fst)
  have hβ₂ : Primrec fun y : Y ↦ y.1.2.beta :=
    EncodedMachine.primrec_beta.comp (Primrec.snd.comp Primrec.fst)
  have hβ : Primrec fun y : Y ↦ max y.1.1.beta y.1.2.beta := Primrec.nat_max.comp hβ₁ hβ₂
  have hnc₁ : Primrec fun y : Y ↦
      projNbhdCode (prodStableTbl₁ y.1) y.1.1.numQ y.1.1.beta (max y.1.1.beta y.1.2.beta) y.2.2 :=
    (primrec_projNbhdCode.comp
      (Primrec.pair (Primrec.pair (primrec_prodStableTbl₁.comp Primrec.fst) hQ₁)
        (Primrec.pair (Primrec.pair hβ₁ hβ) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
  have hnc₂ : Primrec fun y : Y ↦
      projNbhdCode (prodStableTbl₂ y.1) y.1.2.numQ y.1.2.beta (max y.1.1.beta y.1.2.beta) y.2.2 :=
    (primrec_projNbhdCode.comp
      (Primrec.pair (Primrec.pair (primrec_prodStableTbl₂.comp Primrec.fst) hQ₂)
        (Primrec.pair (Primrec.pair hβ₂ hβ) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
  have hd₁ : Primrec fun y : Y ↦
      y.1.1.evalDelta (y.2.1 / y.1.2.numQ)
        (projNbhdCode (prodStableTbl₁ y.1) y.1.1.numQ y.1.1.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) :=
    (EncodedMachine.primrec_evalDelta.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) hQ₂) hnc₁))).of_eq
      fun _ ↦ rfl
  have hd₂ : Primrec fun y : Y ↦
      y.1.2.evalDelta (y.2.1 % y.1.2.numQ)
        (projNbhdCode (prodStableTbl₂ y.1) y.1.2.numQ y.1.2.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) :=
    (EncodedMachine.primrec_evalDelta.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.pair (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) hQ₂) hnc₂))).of_eq
      fun _ ↦ rfl
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hd₁ hQ₂) hd₂).of_eq fun _ ↦ rfl

/-- `EncodedMachine.prodStable` is primitive recursive. -/
theorem EncodedMachine.primrec_prodStable : Primrec₂ EncodedMachine.prodStable := by
  let P := EncodedMachine × EncodedMachine
  have hQ₁ : Primrec fun p : P ↦ p.1.numQ := primrec_numQ.comp Primrec.fst
  have hQ₂ : Primrec fun p : P ↦ p.2.numQ := primrec_numQ.comp Primrec.snd
  have hΛ₁ : Primrec fun p : P ↦ p.1.numΛ := primrec_numΛ.comp Primrec.fst
  have hβ : Primrec fun p : P ↦ max p.1.beta p.2.beta :=
    Primrec.nat_max.comp (primrec_beta.comp Primrec.fst) (primrec_beta.comp Primrec.snd)
  refine (EncodedMachine.primrec_mkFromFn (Primrec.nat_mul.comp hQ₁ hQ₂) hΛ₁ hβ ?_ ?_ ?_
    primrec_prodStableDelta).to₂
  · exact (Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        ((Primrec.list_getD 0).comp (primrec_initTable.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd)
        (hQ₂.comp Primrec.fst))
      ((Primrec.list_getD 0).comp (primrec_initTable.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd)).to₂
  · exact (Primrec.and.comp
      ((Primrec.list_getD false).comp (primrec_acceptTable.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_div.comp Primrec.snd (hQ₂.comp Primrec.fst)))
      ((Primrec.list_getD false).comp (primrec_acceptTable.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_mod.comp Primrec.snd (hQ₂.comp Primrec.fst)))).to₂
  · exact (Primrec.or.comp
      ((Primrec.list_getD false).comp (primrec_rejectTable.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_div.comp Primrec.snd (hQ₂.comp Primrec.fst)))
      ((Primrec.list_getD false).comp (primrec_rejectTable.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_mod.comp Primrec.snd (hQ₂.comp Primrec.fst)))).to₂

/-- Well-formedness of `EncodedMachine.prodStable`. -/
theorem EncodedMachine.prodStable_wellFormed {e₁ e₂ : EncodedMachine}
    (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed) (hΛ : e₁.numΛ = e₂.numΛ) :
    (e₁.prodStable e₂).WellFormed where
  numQ_pos := Nat.mul_pos h₁.numQ_pos h₂.numQ_pos
  beta_pos := lt_of_lt_of_le h₁.beta_pos (le_max_left _ _)
  initTable_length := by simp only [prodStable, mkFromFn_initTable, mkFromFn_numΛ,
    List.length_map, List.length_range]
  initTable_lt x hx := by
    simp only [prodStable, mkFromFn_initTable, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨l, hl, rfl⟩
    have ha := getD_initTable_lt h₁ hl
    have hb := getD_initTable_lt h₂ (hΛ ▸ hl)
    have hmul : (e₁.initTable.getD l 0 + 1) * e₂.numQ ≤ e₁.numQ * e₂.numQ :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul] at hmul
    change _ < e₁.numQ * e₂.numQ; omega
  acceptTable_length := by simp only [prodStable, mkFromFn_acceptTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  rejectTable_length := by simp only [prodStable, mkFromFn_rejectTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  disjoint_accept_reject q := by
    let q' : Fin (e₁.numQ * e₂.numQ) := q
    have hlt1 : q'.val < ((List.range (e₁.numQ * e₂.numQ)).map fun x ↦
        e₁.acceptTable.getD (x / e₂.numQ) false &&
        e₂.acceptTable.getD (x % e₂.numQ) false).length := by simp [q'.isLt]
    have hlt2 : q'.val < ((List.range (e₁.numQ * e₂.numQ)).map fun x ↦
        e₁.rejectTable.getD (x / e₂.numQ) false ||
        e₂.rejectTable.getD (x % e₂.numQ) false).length := by simp [q'.isLt]
    change ¬ (((List.range (e₁.numQ * e₂.numQ)).map fun x ↦
        e₁.acceptTable.getD (x / e₂.numQ) false &&
        e₂.acceptTable.getD (x % e₂.numQ) false).getD q'.val false = true ∧
      ((List.range (e₁.numQ * e₂.numQ)).map fun x ↦
        e₁.rejectTable.getD (x / e₂.numQ) false ||
        e₂.rejectTable.getD (x % e₂.numQ) false).getD q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range, Bool.and_eq_true,
      Bool.or_eq_true]
    rintro ⟨⟨ha₁, ha₂⟩, hr₁ | hr₂⟩
    · exact h₁.disjoint_accept_reject
        ⟨q'.val / e₂.numQ,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q'.isLt (Nat.mul_comm _ _))⟩ ⟨ha₁, hr₁⟩
    · exact h₂.disjoint_accept_reject ⟨q'.val % e₂.numQ, Nat.mod_lt _ h₂.numQ_pos⟩ ⟨ha₂, hr₂⟩
  deltaTable_length := by simp only [prodStable, mkFromFn_deltaTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  deltaTable_spec row hrow := by
    simp only [prodStable, mkFromFn_deltaTable, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp only [prodStable, mkFromFn_numQ, mkFromFn_beta, List.length_map,
      List.length_range], fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨nc, _, rfl⟩
    dsimp only [prodStableDelta]
    have hq₁ : q / e₂.numQ < e₁.numQ :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    have hq₂ : q % e₂.numQ < e₂.numQ := Nat.mod_lt _ h₂.numQ_pos
    have hd₁ := evalDelta_lt h₁ hq₁
      (projNbhdCode_lt (prodStableTbl₁ (e₁, e₂)) e₁.numQ e₁.beta (max e₁.beta e₂.beta) nc)
    have hd₂ := evalDelta_lt h₂ hq₂
      (projNbhdCode_lt (prodStableTbl₂ (e₁, e₂)) e₂.numQ e₂.beta (max e₁.beta e₂.beta) nc)
    have hmul : (e₁.evalDelta (q / e₂.numQ)
        (projNbhdCode (prodStableTbl₁ (e₁, e₂)) e₁.numQ e₁.beta (max e₁.beta e₂.beta) nc) + 1) *
        e₂.numQ ≤ e₁.numQ * e₂.numQ := Nat.mul_le_mul_right _ hd₁
    rw [Nat.add_mul, Nat.one_mul] at hmul
    change _ < e₁.numQ * e₂.numQ; omega

/-- Canonical isomorphism between `prodStableMachine M₁ M₂` and `(e₁.prodStable e₂).toMachine`. -/
noncomputable def EncodedMachine.prodStable_iso {Λ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ Q₁} {M₂ : DistributedMachine Λ Q₂}
    {e₁ e₂ : EncodedMachine} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
    (i₁ : M₁.Iso (e₁.toMachine h₁)) (i₂ : M₂.Iso (e₂.toMachine h₂))
    (hΛ : e₁.numΛ = e₂.numΛ) (hΛ_eq : ∀ l : Λ, (i₁.eΛ l).val = (i₂.eΛ l).val) :
    (prodStableMachine M₁ M₂).Iso
      ((e₁.prodStable e₂).toMachine (prodStable_wellFormed h₁ h₂ hΛ)) where
  eΛ := i₁.eΛ
  eQ := (i₁.eQ.prodCongr i₂.eQ).trans (prodFinEquiv e₁.numQ e₂.numQ)
  map_beta := by rw [prodStableMachine_beta, i₁.map_beta, i₂.map_beta]; rfl
  map_init l := by
    apply Fin.ext
    rw [prodStableMachine_init]
    refine Eq.trans ?_ (mkFromFn_toMachine_init_val (prodStable_wellFormed h₁ h₂ hΛ) (i₁.eΛ l)).symm
    change (i₁.eQ (M₁.init l)).val * e₂.numQ + (i₂.eQ (M₂.init l)).val =
      e₁.initTable.getD (i₁.eΛ l).val 0 * e₂.numQ + e₂.initTable.getD (i₁.eΛ l).val 0
    have hi₁ := congrArg Fin.val (i₁.map_init l)
    have hi₂ := congrArg Fin.val (i₂.map_init l)
    have hl₁ : (i₁.eΛ l).val < e₁.initTable.length := by
      rw [h₁.initTable_length]; exact (i₁.eΛ l).isLt
    have hl₂ : (i₂.eΛ l).val < e₂.initTable.length := by
      rw [h₂.initTable_length]; exact (i₂.eΛ l).isLt
    rw [toMachine_init_val] at hi₁ hi₂
    have hg₁ : e₁.initTable.getD (i₁.eΛ l).val 0 = (i₁.eQ (M₁.init l)).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl₁, Option.getD_some, hi₁]
    have hg₂ : e₂.initTable.getD (i₁.eΛ l).val 0 = (i₂.eQ (M₂.init l)).val := by
      rw [hΛ_eq l, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl₂, Option.getD_some, hi₂]
    rw [hg₁, hg₂]
  map_delta q N₁ N₂ hN := by
    rcases q with ⟨q₁, q₂⟩
    apply Fin.ext
    rw [prodStableMachine_delta]
    refine Eq.trans ?_ (mkFromFn_toMachine_delta_val (prodStable_wellFormed h₁ h₂ hΛ) _ N₂).symm
    let β := max e₁.beta e₂.beta
    let N₂' : Fin (e₁.numQ * e₂.numQ) → Fin (β + 1) := N₂
    set qIdx := (i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val
    change (i₁.eQ _).val * e₂.numQ + (i₂.eQ _).val =
      prodStableDelta (e₁, e₂) (qIdx, encodeNbhd β N₂')
    dsimp only [prodStableDelta]
    have hq₁_div : qIdx / e₂.numQ = (i₁.eQ q₁).val :=
      mul_right_add_div h₂.numQ_pos (i₂.eQ q₂).isLt
    have hq₂_mod : qIdx % e₂.numQ = (i₂.eQ q₂).val := mul_right_add_mod (i₂.eQ q₂).isLt
    rw [hq₁_div, hq₂_mod]
    let f₁ : Fin (e₁.numQ * e₂.numQ) → Option (Fin e₁.numQ) :=
      fun s ↦ some ((prodFinEquiv e₁.numQ e₂.numQ).symm s).1
    let f₂ : Fin (e₁.numQ * e₂.numQ) → Option (Fin e₂.numQ) :=
      fun s ↦ some ((prodFinEquiv e₁.numQ e₂.numQ).symm s).2
    have hnc₁ : projNbhdCode (prodStableTbl₁ (e₁, e₂)) e₁.numQ e₁.beta β (encodeNbhd β N₂') =
        encodeNbhd e₁.beta (projNbhdCount inferInstance f₁ e₁.beta β N₂') :=
      projNbhdCode_eq_encodeNbhd f₁ _ (by simp [prodStableTbl₁]) (fun s ↦ by
        simp only [prodStableTbl₁, getD_map_range _ s.isLt, f₁, prodFinEquiv_symm_fst_val]) N₂'
    have hnc₂ : projNbhdCode (prodStableTbl₂ (e₁, e₂)) e₂.numQ e₂.beta β (encodeNbhd β N₂') =
        encodeNbhd e₂.beta (projNbhdCount inferInstance f₂ e₂.beta β N₂') :=
      projNbhdCode_eq_encodeNbhd f₂ _ (by simp [prodStableTbl₂]) (fun s ↦ by
        simp only [prodStableTbl₂, getD_map_range _ s.isLt, f₂, prodFinEquiv_symm_snd_val]) N₂'
    rw [hnc₁, hnc₂, evalDelta_eq_toMachine h₁, evalDelta_eq_toMachine h₂]
    have hm₁ : i₁.eQ (M₁.delta q₁ (projNbhdCount (prodStableMachine M₁ M₂).finiteQ
        (fun p : Q₁ × Q₂ ↦ some p.1) M₁.beta (prodStableMachine M₁ M₂).beta N₁)) =
        (e₁.toMachine h₁).delta (i₁.eQ q₁) (projNbhdCount inferInstance f₁ e₁.beta β N₂') := by
      refine i₁.map_delta q₁ _ _ fun r₁ ↦ ?_
      let _ : Fintype Q₁ := Fintype.ofEquiv _ i₁.eQ.symm
      let _ : Fintype Q₂ := Fintype.ofEquiv _ i₂.eQ.symm
      classical
      rw [projNbhdCount_val, projNbhdCount_val, i₁.map_beta]
      congr 1
      let eP := (i₁.eQ.prodCongr i₂.eQ).trans (prodFinEquiv e₁.numQ e₂.numQ)
      refine Finset.sum_bij (fun p _ ↦ eP p) ?_ ?_ ?_ ?_
      · rintro ⟨p₁, p₂⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq] at hp ⊢
        dsimp only [f₁, eP]; rw [Equiv.trans_apply, Equiv.symm_apply_apply]
        simp only [Equiv.prodCongr_apply, Prod.map_apply, hp]
      · intro a _ b _ hab; exact eP.injective hab
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨eP.symm s, ?_, eP.apply_symm_apply s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq]
        apply i₁.eQ.injective
        dsimp only [eP, f₁] at hs ⊢
        rw [Equiv.symm_trans_apply]
        rcases h : (prodFinEquiv e₁.numQ e₂.numQ).symm s with ⟨a₁, a₂⟩
        rw [h] at hs
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.apply_symm_apply]
        exact Option.some.inj hs
      · intro p _; exact hN p
    have hm₂ : i₂.eQ (M₂.delta q₂ (projNbhdCount (prodStableMachine M₁ M₂).finiteQ
        (fun p : Q₁ × Q₂ ↦ some p.2) M₂.beta (prodStableMachine M₁ M₂).beta N₁)) =
        (e₂.toMachine h₂).delta (i₂.eQ q₂) (projNbhdCount inferInstance f₂ e₂.beta β N₂') := by
      refine i₂.map_delta q₂ _ _ fun r₂ ↦ ?_
      let _ : Fintype Q₁ := Fintype.ofEquiv _ i₁.eQ.symm
      let _ : Fintype Q₂ := Fintype.ofEquiv _ i₂.eQ.symm
      classical
      rw [projNbhdCount_val, projNbhdCount_val, i₂.map_beta]
      congr 1
      let eP := (i₁.eQ.prodCongr i₂.eQ).trans (prodFinEquiv e₁.numQ e₂.numQ)
      refine Finset.sum_bij (fun p _ ↦ eP p) ?_ ?_ ?_ ?_
      · rintro ⟨p₁, p₂⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq] at hp ⊢
        dsimp only [f₂, eP]; rw [Equiv.trans_apply, Equiv.symm_apply_apply]
        simp only [Equiv.prodCongr_apply, Prod.map_apply, hp]
      · intro a _ b _ hab; exact eP.injective hab
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨eP.symm s, ?_, eP.apply_symm_apply s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq]
        apply i₂.eQ.injective
        dsimp only [eP, f₂] at hs ⊢
        rw [Equiv.symm_trans_apply]
        rcases h : (prodFinEquiv e₁.numQ e₂.numQ).symm s with ⟨a₁, a₂⟩
        rw [h] at hs
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.apply_symm_apply]
        exact Option.some.inj hs
      · intro p _; exact hN p
    rw [hm₁, hm₂]
  map_accept q := by
    rcases q with ⟨q₁, q₂⟩
    rw [prodStableMachine_mem_accept_iff, i₁.map_accept, i₂.map_accept]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_accept_iff (prodStable_wellFormed h₁ h₂ hΛ) _).symm
    change (e₁.acceptTable.getD (i₁.eQ q₁).val false = true ∧
      e₂.acceptTable.getD (i₂.eQ q₂).val false = true) ↔
      (e₁.acceptTable.getD (((i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val) / e₂.numQ) false &&
        e₂.acceptTable.getD (((i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val) % e₂.numQ) false) = true
    rw [mul_right_add_div h₂.numQ_pos (i₂.eQ q₂).isLt, mul_right_add_mod (i₂.eQ q₂).isLt,
      Bool.and_eq_true]
  map_reject q := by
    rcases q with ⟨q₁, q₂⟩
    rw [prodStableMachine_mem_reject_iff, i₁.map_reject, i₂.map_reject]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_reject_iff (prodStable_wellFormed h₁ h₂ hΛ) _).symm
    change (e₁.rejectTable.getD (i₁.eQ q₁).val false = true ∨
      e₂.rejectTable.getD (i₂.eQ q₂).val false = true) ↔
      (e₁.rejectTable.getD (((i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val) / e₂.numQ) false ||
        e₂.rejectTable.getD (((i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val) % e₂.numQ) false) = true
    rw [mul_right_add_div h₂.numQ_pos (i₂.eQ q₂).isLt, mul_right_add_mod (i₂.eQ q₂).isLt,
      Bool.or_eq_true]

/-! ### Halting-Preserving Product Combinator (`prodHalt`) -/

private def prodHaltTbl₁ (p : EncodedMachine × EncodedMachine) : List ℕ :=
  (List.range (p.1.numQ * p.2.numQ + 1)).map fun q' ↦ if q' = 0 then 0 else (q' - 1) / p.2.numQ + 1

private def prodHaltTbl₂ (p : EncodedMachine × EncodedMachine) : List ℕ :=
  (List.range (p.1.numQ * p.2.numQ + 1)).map fun q' ↦ if q' = 0 then 0 else (q' - 1) % p.2.numQ + 1

private def prodHaltDelta (p : EncodedMachine × EncodedMachine) (qnc : ℕ × ℕ) : ℕ :=
  if qnc.1 = 0 then 0
  else
    let q₁ := (qnc.1 - 1) / p.2.numQ
    let q₂ := (qnc.1 - 1) % p.2.numQ
    let β := max p.1.beta p.2.beta
    if p.1.acceptTable.getD q₁ false && p.2.acceptTable.getD q₂ false then qnc.1
    else if p.1.rejectTable.getD q₁ false || p.2.rejectTable.getD q₂ false ||
        decide (0 < nbhdDigit β qnc.2 0) then 0
    else
      let nc₁ := projNbhdCode (prodHaltTbl₁ p) p.1.numQ p.1.beta β qnc.2
      let nc₂ := projNbhdCode (prodHaltTbl₂ p) p.2.numQ p.2.beta β qnc.2
      p.1.evalDelta q₁ nc₁ * p.2.numQ + p.2.evalDelta q₂ nc₂ + 1

/-- Primitive-recursive halting-preserving product of two `EncodedMachine`s. -/
def EncodedMachine.prodHalt (e₁ e₂ : EncodedMachine) : EncodedMachine :=
  EncodedMachine.mkFromFn
    (fun p : EncodedMachine × EncodedMachine ↦ p.1.numQ * p.2.numQ + 1)
    (fun p ↦ p.1.numΛ)
    (fun p ↦ max p.1.beta p.2.beta)
    (fun p l ↦ p.1.initTable.getD l 0 * p.2.numQ + p.2.initTable.getD l 0 + 1)
    (fun p q ↦ if q = 0 then false
      else p.1.acceptTable.getD ((q - 1) / p.2.numQ) false &&
        p.2.acceptTable.getD ((q - 1) % p.2.numQ) false)
    (fun _ q ↦ decide (q = 0))
    prodHaltDelta
    (e₁, e₂)

private theorem primrec_prodHaltTbl₁ : Primrec prodHaltTbl₁ :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp
      (EncodedMachine.primrec_numQ.comp Primrec.fst)
      (EncodedMachine.primrec_numQ.comp Primrec.snd))))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.nat_div.comp
        (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
        (EncodedMachine.primrec_numQ.comp (Primrec.snd.comp Primrec.fst))))).to₂

private theorem primrec_prodHaltTbl₂ : Primrec prodHaltTbl₂ :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp
      (EncodedMachine.primrec_numQ.comp Primrec.fst)
      (EncodedMachine.primrec_numQ.comp Primrec.snd))))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.nat_mod.comp
        (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
        (EncodedMachine.primrec_numQ.comp (Primrec.snd.comp Primrec.fst))))).to₂

private theorem primrec_prodHaltDelta : Primrec₂ prodHaltDelta := by
  let Y := (EncodedMachine × EncodedMachine) × ℕ × ℕ
  change Primrec fun y : Y ↦
    if y.2.1 = 0 then 0
    else if (y.1.1.acceptTable.getD ((y.2.1 - 1) / y.1.2.numQ) false &&
        y.1.2.acceptTable.getD ((y.2.1 - 1) % y.1.2.numQ) false) = true then y.2.1
    else if (y.1.1.rejectTable.getD ((y.2.1 - 1) / y.1.2.numQ) false ||
        y.1.2.rejectTable.getD ((y.2.1 - 1) % y.1.2.numQ) false ||
        decide (0 < nbhdDigit (max y.1.1.beta y.1.2.beta) y.2.2 0)) = true then 0
    else
      y.1.1.evalDelta ((y.2.1 - 1) / y.1.2.numQ)
        (projNbhdCode (prodHaltTbl₁ y.1) y.1.1.numQ y.1.1.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) * y.1.2.numQ +
      y.1.2.evalDelta ((y.2.1 - 1) % y.1.2.numQ)
        (projNbhdCode (prodHaltTbl₂ y.1) y.1.2.numQ y.1.2.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) + 1
  have hQ₁ : Primrec fun y : Y ↦ y.1.1.numQ :=
    EncodedMachine.primrec_numQ.comp (Primrec.fst.comp Primrec.fst)
  have hQ₂ : Primrec fun y : Y ↦ y.1.2.numQ :=
    EncodedMachine.primrec_numQ.comp (Primrec.snd.comp Primrec.fst)
  have hβ₁ : Primrec fun y : Y ↦ y.1.1.beta :=
    EncodedMachine.primrec_beta.comp (Primrec.fst.comp Primrec.fst)
  have hβ₂ : Primrec fun y : Y ↦ y.1.2.beta :=
    EncodedMachine.primrec_beta.comp (Primrec.snd.comp Primrec.fst)
  have hβ : Primrec fun y : Y ↦ max y.1.1.beta y.1.2.beta := Primrec.nat_max.comp hβ₁ hβ₂
  have hk : Primrec fun y : Y ↦ y.2.1 - 1 :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
  have hq₁ : Primrec fun y : Y ↦ (y.2.1 - 1) / y.1.2.numQ := Primrec.nat_div.comp hk hQ₂
  have hq₂ : Primrec fun y : Y ↦ (y.2.1 - 1) % y.1.2.numQ := Primrec.nat_mod.comp hk hQ₂
  have hacc : Primrec fun y : Y ↦
      y.1.1.acceptTable.getD ((y.2.1 - 1) / y.1.2.numQ) false &&
      y.1.2.acceptTable.getD ((y.2.1 - 1) % y.1.2.numQ) false :=
    (Primrec.and.comp
      ((Primrec.list_getD false).comp
        (EncodedMachine.primrec_acceptTable.comp (Primrec.fst.comp Primrec.fst)) hq₁)
      ((Primrec.list_getD false).comp
        (EncodedMachine.primrec_acceptTable.comp (Primrec.snd.comp Primrec.fst)) hq₂)).of_eq
      fun _ ↦ rfl
  have hdig0 : Primrec fun y : Y ↦ nbhdDigit (max y.1.1.beta y.1.2.beta) y.2.2 0 :=
    (primrec_nbhdDigit.comp
      (Primrec.pair (Primrec.pair hβ (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))).of_eq
      fun _ ↦ rfl
  have hrej : Primrec fun y : Y ↦
      y.1.1.rejectTable.getD ((y.2.1 - 1) / y.1.2.numQ) false ||
      y.1.2.rejectTable.getD ((y.2.1 - 1) % y.1.2.numQ) false ||
      decide (0 < nbhdDigit (max y.1.1.beta y.1.2.beta) y.2.2 0) :=
    (Primrec.or.comp
      (Primrec.or.comp
        ((Primrec.list_getD false).comp
          (EncodedMachine.primrec_rejectTable.comp (Primrec.fst.comp Primrec.fst)) hq₁)
        ((Primrec.list_getD false).comp
          (EncodedMachine.primrec_rejectTable.comp (Primrec.snd.comp Primrec.fst)) hq₂))
      ((Primrec.nat_lt.comp (Primrec.const 0) hdig0).decide)).of_eq fun _ ↦ rfl
  have hnc₁ : Primrec fun y : Y ↦
      projNbhdCode (prodHaltTbl₁ y.1) y.1.1.numQ y.1.1.beta (max y.1.1.beta y.1.2.beta) y.2.2 :=
    (primrec_projNbhdCode.comp
      (Primrec.pair (Primrec.pair (primrec_prodHaltTbl₁.comp Primrec.fst) hQ₁)
        (Primrec.pair (Primrec.pair hβ₁ hβ) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
  have hnc₂ : Primrec fun y : Y ↦
      projNbhdCode (prodHaltTbl₂ y.1) y.1.2.numQ y.1.2.beta (max y.1.1.beta y.1.2.beta) y.2.2 :=
    (primrec_projNbhdCode.comp
      (Primrec.pair (Primrec.pair (primrec_prodHaltTbl₂.comp Primrec.fst) hQ₂)
        (Primrec.pair (Primrec.pair hβ₂ hβ) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
  have hd₁ : Primrec fun y : Y ↦
      y.1.1.evalDelta ((y.2.1 - 1) / y.1.2.numQ)
        (projNbhdCode (prodHaltTbl₁ y.1) y.1.1.numQ y.1.1.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) :=
    (EncodedMachine.primrec_evalDelta.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair hq₁ hnc₁))).of_eq fun _ ↦ rfl
  have hd₂ : Primrec fun y : Y ↦
      y.1.2.evalDelta ((y.2.1 - 1) % y.1.2.numQ)
        (projNbhdCode (prodHaltTbl₂ y.1) y.1.2.numQ y.1.2.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) :=
    (EncodedMachine.primrec_evalDelta.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pair hq₂ hnc₂))).of_eq fun _ ↦ rfl
  have hstep : Primrec fun y : Y ↦
      y.1.1.evalDelta ((y.2.1 - 1) / y.1.2.numQ)
        (projNbhdCode (prodHaltTbl₁ y.1) y.1.1.numQ y.1.1.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) * y.1.2.numQ +
      y.1.2.evalDelta ((y.2.1 - 1) % y.1.2.numQ)
        (projNbhdCode (prodHaltTbl₂ y.1) y.1.2.numQ y.1.2.beta
          (max y.1.1.beta y.1.2.beta) y.2.2) + 1 :=
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hd₁ hQ₂) hd₂)).of_eq fun _ ↦ rfl
  exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp hacc (Primrec.const true)) (Primrec.fst.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp hrej (Primrec.const true)) (Primrec.const 0) hstep))).of_eq
    fun _ ↦ rfl

/-- `EncodedMachine.prodHalt` is primitive recursive. -/
theorem EncodedMachine.primrec_prodHalt : Primrec₂ EncodedMachine.prodHalt := by
  let P := EncodedMachine × EncodedMachine
  have hQ₁ : Primrec fun p : P ↦ p.1.numQ := primrec_numQ.comp Primrec.fst
  have hQ₂ : Primrec fun p : P ↦ p.2.numQ := primrec_numQ.comp Primrec.snd
  have hΛ₁ : Primrec fun p : P ↦ p.1.numΛ := primrec_numΛ.comp Primrec.fst
  have hβ : Primrec fun p : P ↦ max p.1.beta p.2.beta :=
    Primrec.nat_max.comp (primrec_beta.comp Primrec.fst) (primrec_beta.comp Primrec.snd)
  refine (EncodedMachine.primrec_mkFromFn
    (Primrec.succ.comp (Primrec.nat_mul.comp hQ₁ hQ₂)) hΛ₁ hβ ?_ ?_ ?_
    primrec_prodHaltDelta).to₂
  · exact (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        ((Primrec.list_getD 0).comp (primrec_initTable.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd)
        (hQ₂.comp Primrec.fst))
      ((Primrec.list_getD 0).comp (primrec_initTable.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd))).to₂
  · have hsub : Primrec fun y : P × ℕ ↦ y.2 - 1 :=
      Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
    exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const false)
      (Primrec.and.comp
        ((Primrec.list_getD false).comp (primrec_acceptTable.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_div.comp hsub (hQ₂.comp Primrec.fst)))
        ((Primrec.list_getD false).comp (primrec_acceptTable.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_mod.comp hsub (hQ₂.comp Primrec.fst))))).to₂
  · exact ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide).to₂

/-- Well-formedness of `EncodedMachine.prodHalt`. -/
theorem EncodedMachine.prodHalt_wellFormed {e₁ e₂ : EncodedMachine}
    (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed) (hΛ : e₁.numΛ = e₂.numΛ) :
    (e₁.prodHalt e₂).WellFormed where
  numQ_pos := Nat.succ_pos _
  beta_pos := lt_of_lt_of_le h₁.beta_pos (le_max_left _ _)
  initTable_length := by simp only [prodHalt, mkFromFn_initTable, mkFromFn_numΛ,
    List.length_map, List.length_range]
  initTable_lt x hx := by
    simp only [prodHalt, mkFromFn_initTable, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨l, hl, rfl⟩
    have ha := getD_initTable_lt h₁ hl
    have hb := getD_initTable_lt h₂ (hΛ ▸ hl)
    have hmul : (e₁.initTable.getD l 0 + 1) * e₂.numQ ≤ e₁.numQ * e₂.numQ :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul] at hmul
    change _ < e₁.numQ * e₂.numQ + 1; omega
  acceptTable_length := by simp only [prodHalt, mkFromFn_acceptTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  rejectTable_length := by simp only [prodHalt, mkFromFn_rejectTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  disjoint_accept_reject q := by
    let q' : Fin (e₁.numQ * e₂.numQ + 1) := q
    have hlt1 : q'.val < ((List.range (e₁.numQ * e₂.numQ + 1)).map fun x ↦
        if x = 0 then false else
          e₁.acceptTable.getD ((x - 1) / e₂.numQ) false &&
          e₂.acceptTable.getD ((x - 1) % e₂.numQ) false).length := by simp [q'.isLt]
    have hlt2 : q'.val < ((List.range (e₁.numQ * e₂.numQ + 1)).map fun x ↦
        decide (x = 0)).length := by simp [q'.isLt]
    change ¬ (((List.range (e₁.numQ * e₂.numQ + 1)).map fun x ↦
        if x = 0 then false else
          e₁.acceptTable.getD ((x - 1) / e₂.numQ) false &&
          e₂.acceptTable.getD ((x - 1) % e₂.numQ) false).getD q'.val false = true ∧
      ((List.range (e₁.numQ * e₂.numQ + 1)).map fun x ↦
        decide (x = 0)).getD q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range, decide_eq_true_eq]
    rintro ⟨ha, h0⟩
    simp only [h0, ↓reduceIte, Bool.false_eq_true] at ha
  deltaTable_length := by simp only [prodHalt, mkFromFn_deltaTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  deltaTable_spec row hrow := by
    simp only [prodHalt, mkFromFn_deltaTable, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp only [prodHalt, mkFromFn_numQ, mkFromFn_beta, List.length_map,
      List.length_range], fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨nc, _, rfl⟩
    dsimp only [prodHaltDelta]
    change _ < e₁.numQ * e₂.numQ + 1
    by_cases h0 : q = 0
    · simp only [h0, ↓reduceIte]; exact Nat.succ_pos _
    · simp only [h0, ↓reduceIte]
      split_ifs
      · exact hq
      · exact Nat.succ_pos _
      · have hq₁ : (q - 1) / e₂.numQ < e₁.numQ :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hq₂ : (q - 1) % e₂.numQ < e₂.numQ := Nat.mod_lt _ h₂.numQ_pos
        have hd₁ := evalDelta_lt h₁ hq₁
          (projNbhdCode_lt (prodHaltTbl₁ (e₁, e₂)) e₁.numQ e₁.beta (max e₁.beta e₂.beta) nc)
        have hd₂ := evalDelta_lt h₂ hq₂
          (projNbhdCode_lt (prodHaltTbl₂ (e₁, e₂)) e₂.numQ e₂.beta (max e₁.beta e₂.beta) nc)
        have hmul : (e₁.evalDelta ((q - 1) / e₂.numQ)
            (projNbhdCode (prodHaltTbl₁ (e₁, e₂)) e₁.numQ e₁.beta (max e₁.beta e₂.beta) nc) + 1) *
            e₂.numQ ≤ e₁.numQ * e₂.numQ := Nat.mul_le_mul_right _ hd₁
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega

/-- Canonical isomorphism between `prodHaltMachine M₁ M₂` and `(e₁.prodHalt e₂).toMachine`. -/
noncomputable def EncodedMachine.prodHalt_iso {Λ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ Q₁} {M₂ : DistributedMachine Λ Q₂}
    {e₁ e₂ : EncodedMachine} (h₁ : e₁.WellFormed) (h₂ : e₂.WellFormed)
    (i₁ : M₁.Iso (e₁.toMachine h₁)) (i₂ : M₂.Iso (e₂.toMachine h₂))
    (hΛ : e₁.numΛ = e₂.numΛ) (hΛ_eq : ∀ l : Λ, (i₁.eΛ l).val = (i₂.eΛ l).val) :
    (prodHaltMachine M₁ M₂).Iso
      ((e₁.prodHalt e₂).toMachine (prodHalt_wellFormed h₁ h₂ hΛ)) where
  eΛ := i₁.eΛ
  eQ := (Equiv.optionCongr (i₁.eQ.prodCongr i₂.eQ)).trans (optProdFinEquiv e₁.numQ e₂.numQ)
  map_beta := by rw [prodHaltMachine_beta, i₁.map_beta, i₂.map_beta]; rfl
  map_init l := by
    apply Fin.ext
    rw [prodHaltMachine_init]
    refine Eq.trans ?_ (mkFromFn_toMachine_init_val (prodHalt_wellFormed h₁ h₂ hΛ) (i₁.eΛ l)).symm
    change (i₁.eQ (M₁.init l)).val * e₂.numQ + (i₂.eQ (M₂.init l)).val + 1 =
      e₁.initTable.getD (i₁.eΛ l).val 0 * e₂.numQ + e₂.initTable.getD (i₁.eΛ l).val 0 + 1
    have hi₁ := congrArg Fin.val (i₁.map_init l)
    have hi₂ := congrArg Fin.val (i₂.map_init l)
    have hl₁ : (i₁.eΛ l).val < e₁.initTable.length := by
      rw [h₁.initTable_length]; exact (i₁.eΛ l).isLt
    have hl₂ : (i₂.eΛ l).val < e₂.initTable.length := by
      rw [h₂.initTable_length]; exact (i₂.eΛ l).isLt
    rw [toMachine_init_val] at hi₁ hi₂
    have hg₁ : e₁.initTable.getD (i₁.eΛ l).val 0 = (i₁.eQ (M₁.init l)).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl₁, Option.getD_some, hi₁]
    have hg₂ : e₂.initTable.getD (i₁.eΛ l).val 0 = (i₂.eQ (M₂.init l)).val := by
      rw [hΛ_eq l, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl₂, Option.getD_some, hi₂]
    rw [hg₁, hg₂]
  map_delta s N₁ N₂ hN := by
    let eP := (Equiv.optionCongr (i₁.eQ.prodCongr i₂.eQ)).trans (optProdFinEquiv e₁.numQ e₂.numQ)
    let β := max e₁.beta e₂.beta
    let N₂' : Fin (e₁.numQ * e₂.numQ + 1) → Fin (β + 1) := N₂
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_delta_val (prodHalt_wellFormed h₁ h₂ hΛ) _ N₂).symm
    cases s with
    | none =>
      rw [prodHaltMachine_delta_none]
      change 0 = prodHaltDelta (e₁, e₂) (0, encodeNbhd β N₂')
      simp [prodHaltDelta]
    | some p =>
      rcases p with ⟨q₁, q₂⟩
      set qIdx := (i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val + 1
      have hqne : qIdx ≠ 0 := Nat.succ_ne_zero _
      have hq₁_div : (qIdx - 1) / e₂.numQ = (i₁.eQ q₁).val := by
        dsimp only [qIdx]; rw [Nat.add_sub_cancel]
        exact mul_right_add_div h₂.numQ_pos (i₂.eQ q₂).isLt
      have hq₂_mod : (qIdx - 1) % e₂.numQ = (i₂.eQ q₂).val := by
        dsimp only [qIdx]; rw [Nat.add_sub_cancel]; exact mul_right_add_mod (i₂.eQ q₂).isLt
      have hacc_iff : (q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept) ↔
          (e₁.acceptTable.getD (i₁.eQ q₁).val false &&
            e₂.acceptTable.getD (i₂.eQ q₂).val false) = true := by
        rw [i₁.map_accept, i₂.map_accept, Bool.and_eq_true]; rfl
      have hnone_val : (N₁ none).val = nbhdDigit β (encodeNbhd β N₂') 0 := by
        rw [hN none]
        exact (nbhdDigit_encodeNbhd β N₂' ⟨0, Nat.succ_pos _⟩).symm
      have hrej_iff : (q₁ ∈ M₁.reject ∨ q₂ ∈ M₂.reject ∨ 0 < (N₁ none).val) ↔
          (e₁.rejectTable.getD (i₁.eQ q₁).val false ||
            e₂.rejectTable.getD (i₂.eQ q₂).val false ||
            decide (0 < nbhdDigit β (encodeNbhd β N₂') 0)) = true := by
        rw [i₁.map_reject, i₂.map_reject, hnone_val, Bool.or_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, or_assoc]; rfl
      by_cases hacc : q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept
      · rw [prodHaltMachine_delta_some_acc M₁ M₂ hacc]
        change qIdx = prodHaltDelta (e₁, e₂) (qIdx, encodeNbhd β N₂')
        dsimp only [prodHaltDelta]
        rw [hq₁_div, hq₂_mod]; simp only [hqne, ↓reduceIte, hacc_iff.mp hacc]
      · by_cases hrej : q₁ ∈ M₁.reject ∨ q₂ ∈ M₂.reject ∨ 0 < (N₁ none).val
        · rw [prodHaltMachine_delta_some_rej M₁ M₂ hacc _ hrej]
          change 0 = prodHaltDelta (e₁, e₂) (qIdx, encodeNbhd β N₂')
          dsimp only [prodHaltDelta]
          rw [hq₁_div, hq₂_mod]
          have hna : (e₁.acceptTable.getD (i₁.eQ q₁).val false &&
              e₂.acceptTable.getD (i₂.eQ q₂).val false) = false :=
            Bool.eq_false_iff.mpr (mt hacc_iff.mpr hacc)
          have hrt : (e₁.rejectTable.getD (i₁.eQ q₁).val false ||
              e₂.rejectTable.getD (i₂.eQ q₂).val false ||
              decide (0 < nbhdDigit (max e₁.beta e₂.beta) (encodeNbhd β N₂') 0)) = true :=
            hrej_iff.mp hrej
          simp only [hqne, ↓reduceIte, hna, hrt, Bool.false_eq_true]
        · rw [prodHaltMachine_delta_some_step M₁ M₂ hacc _ hrej]
          let f₁ : Fin (e₁.numQ * e₂.numQ + 1) → Option (Fin e₁.numQ) :=
            fun s ↦ ((optProdFinEquiv e₁.numQ e₂.numQ).symm s).map Prod.fst
          let f₂ : Fin (e₁.numQ * e₂.numQ + 1) → Option (Fin e₂.numQ) :=
            fun s ↦ ((optProdFinEquiv e₁.numQ e₂.numQ).symm s).map Prod.snd
          have hna : (e₁.acceptTable.getD (i₁.eQ q₁).val false &&
              e₂.acceptTable.getD (i₂.eQ q₂).val false) = false :=
            Bool.eq_false_iff.mpr (mt hacc_iff.mpr hacc)
          have hnr : (e₁.rejectTable.getD (i₁.eQ q₁).val false ||
              e₂.rejectTable.getD (i₂.eQ q₂).val false ||
              decide (0 < nbhdDigit (max e₁.beta e₂.beta) (encodeNbhd β N₂') 0)) = false :=
            Bool.eq_false_iff.mpr (mt hrej_iff.mpr hrej)
          have hrhs : prodHaltDelta (e₁, e₂) (qIdx, encodeNbhd β N₂') =
              e₁.evalDelta (i₁.eQ q₁).val
                (projNbhdCode (prodHaltTbl₁ (e₁, e₂)) e₁.numQ e₁.beta β (encodeNbhd β N₂')) *
                e₂.numQ +
              e₂.evalDelta (i₂.eQ q₂).val
                (projNbhdCode (prodHaltTbl₂ (e₁, e₂)) e₂.numQ e₂.beta β (encodeNbhd β N₂')) +
                  1 := by
            dsimp only [prodHaltDelta]
            rw [hq₁_div, hq₂_mod]; simp only [hqne, ↓reduceIte, hna, hnr, Bool.false_eq_true]; rfl
          change (i₁.eQ _).val * e₂.numQ + (i₂.eQ _).val + 1 =
            prodHaltDelta (e₁, e₂) (qIdx, encodeNbhd β N₂')
          rw [hrhs]
          have hnc₁ : projNbhdCode (prodHaltTbl₁ (e₁, e₂)) e₁.numQ e₁.beta β (encodeNbhd β N₂') =
              encodeNbhd e₁.beta (projNbhdCount inferInstance f₁ e₁.beta β N₂') :=
            projNbhdCode_eq_encodeNbhd f₁ _ (by simp [prodHaltTbl₁]) (fun s ↦ by
              rw [prodHaltTbl₁, getD_map_range _ s.isLt]
              dsimp only [f₁]
              by_cases hs : s.val = 0
              · rw [optProdFinEquiv_symm_zero _ _ hs]; simp only [hs, ↓reduceIte, Option.map_none]
              · rw [optProdFinEquiv_symm_ne_zero _ _ hs]
                simp only [hs, ↓reduceIte, Option.map_some, prodFinEquiv_symm_fst_val]) N₂'
          have hnc₂ : projNbhdCode (prodHaltTbl₂ (e₁, e₂)) e₂.numQ e₂.beta β (encodeNbhd β N₂') =
              encodeNbhd e₂.beta (projNbhdCount inferInstance f₂ e₂.beta β N₂') :=
            projNbhdCode_eq_encodeNbhd f₂ _ (by simp [prodHaltTbl₂]) (fun s ↦ by
              rw [prodHaltTbl₂, getD_map_range _ s.isLt]
              dsimp only [f₂]
              by_cases hs : s.val = 0
              · rw [optProdFinEquiv_symm_zero _ _ hs]; simp only [hs, ↓reduceIte, Option.map_none]
              · rw [optProdFinEquiv_symm_ne_zero _ _ hs]
                simp only [hs, ↓reduceIte, Option.map_some, prodFinEquiv_symm_snd_val]) N₂'
          rw [hnc₁, hnc₂, evalDelta_eq_toMachine h₁, evalDelta_eq_toMachine h₂]
          have hm₁ : i₁.eQ (M₁.delta q₁ (projNbhdCount (prodHaltMachine M₁ M₂).finiteQ
              (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.fst)
              M₁.beta (prodHaltMachine M₁ M₂).beta N₁)) =
              (e₁.toMachine h₁).delta (i₁.eQ q₁)
                (projNbhdCount inferInstance f₁ e₁.beta β N₂') := by
            refine i₁.map_delta q₁ _ _ fun r₁ ↦ ?_
            let _ : Fintype Q₁ := Fintype.ofEquiv _ i₁.eQ.symm
            let _ : Fintype Q₂ := Fintype.ofEquiv _ i₂.eQ.symm
            classical
            rw [projNbhdCount_val, projNbhdCount_val, i₁.map_beta]
            congr 1
            refine Finset.sum_bij (fun x _ ↦ eP x) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              cases x with
              | none => cases hx
              | some p =>
                rcases p with ⟨p₁, p₂⟩
                simp only [Option.map_some, Option.some.injEq] at hx
                dsimp only [f₁, eP]; rw [Equiv.trans_apply, Equiv.symm_apply_apply]
                simp only [Equiv.optionCongr_apply, Option.map_some, Equiv.prodCongr_apply,
                  Prod.map_apply, hx]
            · intro a _ b _ hab; exact eP.injective hab
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨eP.symm y, ?_, eP.apply_symm_apply y⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases ho : (optProdFinEquiv e₁.numQ e₂.numQ).symm y with
              | none => simp only [f₁, ho, Option.map_none] at hy; cases hy
              | some p =>
                rcases p with ⟨a₁, a₂⟩
                simp only [f₁, ho, Option.map_some, Option.some.injEq] at hy
                dsimp only [eP]
                rw [Equiv.symm_trans_apply, ho]
                dsimp only [Equiv.optionCongr, Equiv.prodCongr, Equiv.symm, Equiv.coe_fn_mk]
                simp only [Option.map_some, Prod.map_apply, Option.some.injEq]
                apply i₁.eQ.injective; exact (i₁.eQ.right_inv a₁).trans hy
            · intro x _; exact hN x
          have hm₂ : i₂.eQ (M₂.delta q₂ (projNbhdCount (prodHaltMachine M₁ M₂).finiteQ
              (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.snd)
              M₂.beta (prodHaltMachine M₁ M₂).beta N₁)) =
              (e₂.toMachine h₂).delta (i₂.eQ q₂)
                (projNbhdCount inferInstance f₂ e₂.beta β N₂') := by
            refine i₂.map_delta q₂ _ _ fun r₂ ↦ ?_
            let _ : Fintype Q₁ := Fintype.ofEquiv _ i₁.eQ.symm
            let _ : Fintype Q₂ := Fintype.ofEquiv _ i₂.eQ.symm
            classical
            rw [projNbhdCount_val, projNbhdCount_val, i₂.map_beta]
            congr 1
            refine Finset.sum_bij (fun x _ ↦ eP x) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              cases x with
              | none => cases hx
              | some p =>
                rcases p with ⟨p₁, p₂⟩
                simp only [Option.map_some, Option.some.injEq] at hx
                dsimp only [f₂, eP]; rw [Equiv.trans_apply, Equiv.symm_apply_apply]
                simp only [Equiv.optionCongr_apply, Option.map_some, Equiv.prodCongr_apply,
                  Prod.map_apply, hx]
            · intro a _ b _ hab; exact eP.injective hab
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨eP.symm y, ?_, eP.apply_symm_apply y⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases ho : (optProdFinEquiv e₁.numQ e₂.numQ).symm y with
              | none => simp only [f₂, ho, Option.map_none] at hy; cases hy
              | some p =>
                rcases p with ⟨a₁, a₂⟩
                simp only [f₂, ho, Option.map_some, Option.some.injEq] at hy
                dsimp only [eP]
                rw [Equiv.symm_trans_apply, ho]
                dsimp only [Equiv.optionCongr, Equiv.prodCongr, Equiv.symm, Equiv.coe_fn_mk]
                simp only [Option.map_some, Prod.map_apply, Option.some.injEq]
                apply i₂.eQ.injective; exact (i₂.eQ.right_inv a₂).trans hy
            · intro x _; exact hN x
          rw [hm₁, hm₂]
  map_accept s := by
    rw [prodHaltMachine_mem_accept_iff]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_accept_iff (prodHalt_wellFormed h₁ h₂ hΛ) _).symm
    cases s with
    | none =>
      change (∃ q₁ q₂, none = some (q₁, q₂) ∧ q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept) ↔
        (if 0 = 0 then false else _) = true
      simp
    | some p =>
      rcases p with ⟨q₁, q₂⟩
      set qIdx := (i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val + 1
      have hne : qIdx ≠ 0 := Nat.succ_ne_zero _
      have hdiv : (qIdx - 1) / e₂.numQ = (i₁.eQ q₁).val := by
        dsimp only [qIdx]; rw [Nat.add_sub_cancel]
        exact mul_right_add_div h₂.numQ_pos (i₂.eQ q₂).isLt
      have hmod : (qIdx - 1) % e₂.numQ = (i₂.eQ q₂).val := by
        dsimp only [qIdx]; rw [Nat.add_sub_cancel]; exact mul_right_add_mod (i₂.eQ q₂).isLt
      change (∃ a b, some (q₁, q₂) = some (a, b) ∧ a ∈ M₁.accept ∧ b ∈ M₂.accept) ↔
        (if qIdx = 0 then false
          else e₁.acceptTable.getD ((qIdx - 1) / e₂.numQ) false &&
            e₂.acceptTable.getD ((qIdx - 1) % e₂.numQ) false) = true
      simp only [hne, ↓reduceIte, hdiv, hmod, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, ⟨rfl, rfl⟩, ha, hb⟩
        exact ⟨(i₁.map_accept q₁).mp ha, (i₂.map_accept q₂).mp hb⟩
      · rintro ⟨ha, hb⟩
        exact ⟨q₁, q₂, ⟨rfl, rfl⟩, (i₁.map_accept q₁).mpr ha, (i₂.map_accept q₂).mpr hb⟩
  map_reject s := by
    rw [prodHaltMachine_mem_reject_iff]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_reject_iff (prodHalt_wellFormed h₁ h₂ hΛ) _).symm
    cases s with
    | none => change (none : Option (Q₁ × Q₂)) = none ↔ decide (0 = 0) = true; simp
    | some p =>
      rcases p with ⟨q₁, q₂⟩
      change (some (q₁, q₂) : Option (Q₁ × Q₂)) = none ↔
        decide ((i₁.eQ q₁).val * e₂.numQ + (i₂.eQ q₂).val + 1 = 0) = true
      simp

end Papers.arxiv_2504_07339

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Papers.arxiv_2510_19276.LinearCRA

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational CRA Encoding, Linearization, and Exact Graph Trimming

Supporting encoding and exact trimming infrastructure for **Theorem `thm:affine-decidable`**
(`main.tex:464-484`) of *Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`).

## Main definitions

* `Papers.arxiv_2510_19276.NNRatFrac`: concrete `Primcodable` nonnegative rational fractions
  `num / (denPred + 1)`.
* `RatNonnegAffineCRA`, `RatNonnegAffineCRA.toCRA`: concrete `Primcodable` presentation of
  nonnegative rational affine CRAs.
* `activeIndices`, `trimLamList`, `trimMatList`, `trimGamList`, `trimWFA`: primitive-recursive
  exact linearization and graph trimming of a rational nonnegative affine CRA.

## Main results

* `RatNonnegAffineCRA.toCRA_isNonnegAffine`: every `RatNonnegAffineCRA` denotes a nonnegative
  affine CRA.
* `trimWFA_spec`: exact correspondence between the trimmed WFA `trimWFA A` and the primitive
  recursive lists `trimLamList A`, `trimMatList A`, `trimGamList A`.
* `primrec_activeIndices`, `primrec_trimLamList`, `primrec_trimMatList`, `primrec_trimGamList`:
  primitive recursiveness of the linearization and trimming pipeline.
-/

public section

namespace Papers.arxiv_2510_19276

open Finset Matrix
open scoped BigOperators

/-! ### Concrete `Primcodable` nonnegative rational fractions -/

section NNRatFracSection

/-- A concrete nonnegative rational fraction `num / (denPred + 1)` with a canonical `Primcodable`
instance via `ℕ × ℕ`. -/
@[ext]
structure NNRatFrac where
  /-- Numerator. -/
  num : ℕ
  /-- Denominator minus one (`den = denPred + 1 ≥ 1`). -/
  denPred : ℕ
  deriving DecidableEq

/-- Rational value of an `NNRatFrac`. -/
def NNRatFrac.toRat (r : NNRatFrac) : ℚ :=
  (r.num : ℚ) / ((r.denPred + 1 : ℕ) : ℚ)

/-- Real value of an `NNRatFrac`. -/
noncomputable def NNRatFrac.toReal (r : NNRatFrac) : ℝ :=
  (r.toRat : ℝ)

theorem NNRatFrac.toReal_eq_cast (r : NNRatFrac) : r.toReal = (r.toRat : ℝ) := by
  rw [NNRatFrac.toReal]

theorem NNRatFrac.toRat_nonneg (r : NNRatFrac) : 0 ≤ r.toRat := by
  rw [NNRatFrac.toRat]; positivity

theorem NNRatFrac.toReal_nonneg (r : NNRatFrac) : 0 ≤ r.toReal := by
  rw [NNRatFrac.toReal]; exact_mod_cast r.toRat_nonneg

/-- Embed a natural number as an `NNRatFrac`. -/
def NNRatFrac.ofNat (n : ℕ) : NNRatFrac := ⟨n, 0⟩

@[simp]
theorem NNRatFrac.toRat_ofNat (n : ℕ) : (NNRatFrac.ofNat n).toRat = (n : ℚ) := by
  simp [NNRatFrac.ofNat, NNRatFrac.toRat]

@[simp]
theorem NNRatFrac.toReal_ofNat (n : ℕ) : (NNRatFrac.ofNat n).toReal = (n : ℝ) := by
  simp [NNRatFrac.toReal]

/-- Represent any nonnegative rational `q ≥ 0` as an `NNRatFrac`. -/
def NNRatFrac.ofRat (q : ℚ) : NNRatFrac := ⟨q.num.toNat, q.den - 1⟩

theorem NNRatFrac.toRat_ofRat {q : ℚ} (hq : 0 ≤ q) : (NNRatFrac.ofRat q).toRat = q := by
  rw [NNRatFrac.ofRat, NNRatFrac.toRat]
  have hden : 1 ≤ q.den := q.den_pos
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  rw [Nat.sub_add_cancel hden]
  have hcast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  rw [hcast, Rat.num_div_den]

/-- Addition on `NNRatFrac`. -/
def NNRatFrac.add (a b : NNRatFrac) : NNRatFrac :=
  ⟨a.num * (b.denPred + 1) + b.num * (a.denPred + 1),
    (a.denPred + 1) * (b.denPred + 1) - 1⟩

/-- Multiplication on `NNRatFrac`. -/
def NNRatFrac.mul (a b : NNRatFrac) : NNRatFrac :=
  ⟨a.num * b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩

/-- Boolean strict positivity test `a > 0`. -/
def NNRatFrac.isPos (a : NNRatFrac) : Bool := decide (0 < a.num)

/-- Boolean rational equality test `a.toRat = b.toRat`. -/
def NNRatFrac.eqb (a b : NNRatFrac) : Bool :=
  decide (a.num * (b.denPred + 1) = b.num * (a.denPred + 1))

/-- Boolean strict rational inequality test `a.toRat < b.toRat`. -/
def NNRatFrac.ltb (a b : NNRatFrac) : Bool :=
  decide (a.num * (b.denPred + 1) < b.num * (a.denPred + 1))

theorem NNRatFrac.toRat_add (a b : NNRatFrac) : (a.add b).toRat = a.toRat + b.toRat := by
  rw [NNRatFrac.add, NNRatFrac.toRat, NNRatFrac.toRat, NNRatFrac.toRat]
  have hpos : 1 ≤ (a.denPred + 1) * (b.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel hpos]
  have ha : ((a.denPred + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hb : ((b.denPred + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  push_cast
  field_simp [ha, hb]

theorem NNRatFrac.toRat_mul (a b : NNRatFrac) : (a.mul b).toRat = a.toRat * b.toRat := by
  rw [NNRatFrac.mul, NNRatFrac.toRat, NNRatFrac.toRat, NNRatFrac.toRat]
  have hpos : 1 ≤ (a.denPred + 1) * (b.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel hpos]
  have ha : ((a.denPred + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hb : ((b.denPred + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  push_cast
  field_simp [ha, hb]

theorem NNRatFrac.isPos_eq_true_iff (a : NNRatFrac) : a.isPos = true ↔ 0 < a.toRat := by
  rw [NNRatFrac.isPos, decide_eq_true_iff, NNRatFrac.toRat]
  have hd : (0 : ℚ) < ((a.denPred + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [div_pos_iff_of_pos_right hd]
  exact_mod_cast Iff.rfl

theorem NNRatFrac.eqb_eq_true_iff (a b : NNRatFrac) : a.eqb b = true ↔ a.toRat = b.toRat := by
  rw [NNRatFrac.eqb, decide_eq_true_iff, NNRatFrac.toRat, NNRatFrac.toRat]
  have ha : ((a.denPred + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hb : ((b.denPred + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [div_eq_div_iff ha hb]
  exact_mod_cast Iff.rfl

theorem NNRatFrac.ltb_eq_true_iff (a b : NNRatFrac) : a.ltb b = true ↔ a.toRat < b.toRat := by
  rw [NNRatFrac.ltb, decide_eq_true_iff, NNRatFrac.toRat, NNRatFrac.toRat]
  have ha : (0 : ℚ) < ((a.denPred + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hb : (0 : ℚ) < ((b.denPred + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [div_lt_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

/-- Equivalence `NNRatFrac ≃ ℕ × ℕ`. -/
def NNRatFrac.equivProd : NNRatFrac ≃ ℕ × ℕ where
  toFun r := (r.num, r.denPred)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable NNRatFrac :=
  Primcodable.ofEquiv (ℕ × ℕ) NNRatFrac.equivProd

private theorem primrec_nnNum : Primrec NNRatFrac.num :=
  Primrec.fst.comp (Primrec.of_equiv (e := NNRatFrac.equivProd))

private theorem primrec_nnDenPred : Primrec NNRatFrac.denPred :=
  Primrec.snd.comp (Primrec.of_equiv (e := NNRatFrac.equivProd))

private theorem primrec_nnMk : Primrec₂ NNRatFrac.mk :=
  (Primrec.of_equiv_symm (e := NNRatFrac.equivProd)).to₂

private theorem primrec_nnFstNum : Primrec (fun p : NNRatFrac × NNRatFrac ↦ p.1.num) :=
  primrec_nnNum.comp Primrec.fst

private theorem primrec_nnFstDen1 : Primrec (fun p : NNRatFrac × NNRatFrac ↦ p.1.denPred + 1) :=
  Primrec.succ.comp (primrec_nnDenPred.comp Primrec.fst)

private theorem primrec_nnSndNum : Primrec (fun p : NNRatFrac × NNRatFrac ↦ p.2.num) :=
  primrec_nnNum.comp Primrec.snd

private theorem primrec_nnSndDen1 : Primrec (fun p : NNRatFrac × NNRatFrac ↦ p.2.denPred + 1) :=
  Primrec.succ.comp (primrec_nnDenPred.comp Primrec.snd)

/-- Primitive recursiveness of `NNRatFrac.add`. -/
theorem primrec_nnAdd : Primrec₂ NNRatFrac.add :=
  primrec_nnMk.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp primrec_nnFstNum primrec_nnSndDen1)
      (Primrec.nat_mul.comp primrec_nnSndNum primrec_nnFstDen1))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp primrec_nnFstDen1 primrec_nnSndDen1)
      (Primrec.const 1))

/-- Primitive recursiveness of `NNRatFrac.mul`. -/
theorem primrec_nnMul : Primrec₂ NNRatFrac.mul :=
  primrec_nnMk.comp
    (Primrec.nat_mul.comp primrec_nnFstNum primrec_nnSndNum)
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp primrec_nnFstDen1 primrec_nnSndDen1)
      (Primrec.const 1))

/-- Primitive recursiveness of `NNRatFrac.isPos`. -/
theorem primrec_nnIsPos : Primrec NNRatFrac.isPos :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) primrec_nnNum)
    (Primrec.const true) (Primrec.const false) |>.of_eq fun a ↦ by
      simp [NNRatFrac.isPos]

/-- Primitive recursiveness of `NNRatFrac.eqb`. -/
theorem primrec_nnEqb : Primrec₂ NNRatFrac.eqb :=
  (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mul.comp primrec_nnFstNum primrec_nnSndDen1)
      (Primrec.nat_mul.comp primrec_nnSndNum primrec_nnFstDen1))
    (Primrec.const true) (Primrec.const false)).of_eq fun ⟨a, b⟩ ↦ by
      simp [NNRatFrac.eqb]

/-- Primitive recursiveness of `NNRatFrac.ltb`. -/
theorem primrec_nnLtb : Primrec₂ NNRatFrac.ltb :=
  (Primrec.ite
    (Primrec.nat_lt.comp (Primrec.nat_mul.comp primrec_nnFstNum primrec_nnSndDen1)
      (Primrec.nat_mul.comp primrec_nnSndNum primrec_nnFstDen1))
    (Primrec.const true) (Primrec.const false)).of_eq fun ⟨a, b⟩ ↦ by
      simp [NNRatFrac.ltb]

end NNRatFracSection

/-! ### Concrete `Primcodable` nonnegative rational affine CRAs -/

section RatNonnegAffineCRASection

/-- Concrete finite presentation of a nonnegative affine CRA with rational parameters
(`thm:affine-decidable`, `main.tex:464-484`). -/
@[ext]
structure RatNonnegAffineCRA where
  /-- Alphabet size `|Σ|`. -/
  alphSize : ℕ
  /-- Number of states minus one (`Q = Fin (numStatesPred + 1)`). -/
  numStatesPred : ℕ
  /-- Number of registers (`X = Fin numRegs`). -/
  numRegs : ℕ
  /-- Initial state index (taken modulo `numStatesPred + 1`). -/
  initState : ℕ
  /-- Initial register valuation list (missing entries default to `0`). -/
  initVal : List NNRatFrac
  /-- Deterministic state transitions `trans[q][a]` (taken modulo `numStatesPred + 1`). -/
  trans : List (List ℕ)
  /-- Nonnegative rational update matrices `mat[q][a][i][j]`. -/
  mat : List (List (List (List NNRatFrac)))
  /-- Nonnegative rational additive update biases `bias[q][a][i]`. -/
  bias : List (List (List NNRatFrac))
  /-- Nonnegative rational output linear weights `outVec[q][i]`. -/
  outVec : List (List NNRatFrac)
  /-- Nonnegative rational output additive biases `outBias[q]`. -/
  outBias : List NNRatFrac
  deriving DecidableEq

/-- Nested-product carrier equivalence for `Primcodable RatNonnegAffineCRA`. -/
abbrev RatNonnegAffineCRARep :=
  ((ℕ × ℕ) × (ℕ × ℕ)) ×
  ((List NNRatFrac × List (List ℕ)) ×
   ((List (List (List (List NNRatFrac))) × List (List (List NNRatFrac))) ×
    (List (List NNRatFrac) × List NNRatFrac)))

/-- Equivalence `RatNonnegAffineCRA ≃ RatNonnegAffineCRARep`. -/
def RatNonnegAffineCRA.equivRep : RatNonnegAffineCRA ≃ RatNonnegAffineCRARep where
  toFun A := (((A.alphSize, A.numStatesPred), (A.numRegs, A.initState)),
    ((A.initVal, A.trans), ((A.mat, A.bias), (A.outVec, A.outBias))))
  invFun p :=
    { alphSize := p.1.1.1
      numStatesPred := p.1.1.2
      numRegs := p.1.2.1
      initState := p.1.2.2
      initVal := p.2.1.1
      trans := p.2.1.2
      mat := p.2.2.1.1
      bias := p.2.2.1.2
      outVec := p.2.2.2.1
      outBias := p.2.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RatNonnegAffineCRA :=
  Primcodable.ofEquiv RatNonnegAffineCRARep RatNonnegAffineCRA.equivRep

/-- Safe `NNRatFrac` list indexing with default `0`. -/
def getNN (l : List NNRatFrac) (i : ℕ) : NNRatFrac :=
  l[i]?.getD (NNRatFrac.ofNat 0)

theorem getNN_eq (l : List NNRatFrac) (i : ℕ) :
    getNN l i = l[i]?.getD (NNRatFrac.ofNat 0) := by
  rw [getNN]

private def getNat (l : List ℕ) (i : ℕ) : ℕ :=
  l[i]?.getD 0

private def getBool (l : List Bool) (i : ℕ) : Bool :=
  l[i]?.getD false

/-- Safe 2D `NNRatFrac` list indexing with default `0`. -/
def getNN2 (M : List (List NNRatFrac)) (i j : ℕ) : NNRatFrac :=
  getNN (M[i]?.getD []) j

theorem getNN2_eq (M : List (List NNRatFrac)) (i j : ℕ) :
    getNN2 M i j = getNN (M[i]?.getD []) j := by
  rw [getNN2]

private def RatNonnegAffineCRA.transIdx (A : RatNonnegAffineCRA) (q a : ℕ) : ℕ :=
  getNat (A.trans[q]?.getD []) a % (A.numStatesPred + 1)

private def RatNonnegAffineCRA.matEntry (A : RatNonnegAffineCRA) (q a i j : ℕ) : NNRatFrac :=
  getNN2 ((A.mat[q]?.getD [])[a]?.getD []) i j

private def RatNonnegAffineCRA.biasEntry (A : RatNonnegAffineCRA) (q a i : ℕ) : NNRatFrac :=
  getNN ((A.bias[q]?.getD [])[a]?.getD []) i

private def RatNonnegAffineCRA.outVecEntry (A : RatNonnegAffineCRA) (q i : ℕ) : NNRatFrac :=
  getNN (A.outVec[q]?.getD []) i

private def RatNonnegAffineCRA.outBiasEntry (A : RatNonnegAffineCRA) (q : ℕ) : NNRatFrac :=
  getNN A.outBias q

/-- Real-valued CRA denoted by a `RatNonnegAffineCRA`. -/
noncomputable def RatNonnegAffineCRA.toCRA (A : RatNonnegAffineCRA) :
    CRA (Fin A.alphSize) (Fin (A.numStatesPred + 1)) (Fin A.numRegs) where
  initState := ⟨A.initState % (A.numStatesPred + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  initVal i := (getNN A.initVal i.1).toReal
  trans q a := ⟨A.transIdx q.1 a.1, Nat.mod_lt _ (Nat.succ_pos _)⟩
  update q a x :=
    (Matrix.of fun i j : Fin A.numRegs ↦ (A.matEntry q.1 a.1 i.1 j.1).toReal) *ᵥ x +
      fun i : Fin A.numRegs ↦ (A.biasEntry q.1 a.1 i.1).toReal
  output q x :=
    (fun i : Fin A.numRegs ↦ (A.outVecEntry q.1 i.1).toReal) ⬝ᵥ x +
      (A.outBiasEntry q.1).toReal

/-- Every `RatNonnegAffineCRA` denotes a nonnegative affine CRA (`A.toCRA.IsNonnegAffine`). -/
theorem RatNonnegAffineCRA.toCRA_isNonnegAffine (A : RatNonnegAffineCRA) :
    A.toCRA.IsNonnegAffine := by
  rw [CRA.isNonnegAffine_iff]
  exact ⟨fun i ↦ (getNN A.initVal i.1).toReal_nonneg,
    fun q a ↦ Matrix.of fun i j ↦ (A.matEntry q.1 a.1 i.1 j.1).toReal,
    fun q a i ↦ (A.biasEntry q.1 a.1 i.1).toReal,
    fun q i ↦ (A.outVecEntry q.1 i.1).toReal,
    fun q ↦ (A.outBiasEntry q.1).toReal,
    fun q a i j ↦ (A.matEntry q.1 a.1 i.1 j.1).toReal_nonneg,
    fun q a i ↦ (A.biasEntry q.1 a.1 i.1).toReal_nonneg,
    fun q i ↦ (A.outVecEntry q.1 i.1).toReal_nonneg,
    fun q ↦ (A.outBiasEntry q.1).toReal_nonneg,
    fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end RatNonnegAffineCRASection

/-! ### List primitives, linearization, and exact graph trimming -/

section LinearizationAndTrimming

/-- Sum of a list of `NNRatFrac` values. -/
def nnSumList (l : List NNRatFrac) : NNRatFrac :=
  l.foldl NNRatFrac.add (NNRatFrac.ofNat 0)

theorem nnSumList_toRat (l : List NNRatFrac) :
    (nnSumList l).toRat = (l.map NNRatFrac.toRat).sum := by
  have hgen : ∀ (acc : NNRatFrac) (l : List NNRatFrac),
      (l.foldl NNRatFrac.add acc).toRat = acc.toRat + (l.map NNRatFrac.toRat).sum := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, NNRatFrac.toRat_add, add_assoc]
  simpa [nnSumList] using hgen (NNRatFrac.ofNat 0) l

/-- Boolean conjunction over a list. -/
def listAll (l : List Bool) : Bool :=
  l.foldl (fun acc b ↦ acc && b) true

/-- Boolean disjunction over a list. -/
def listAny (l : List Bool) : Bool :=
  l.foldl (fun acc b ↦ acc || b) false

theorem listAll_eq_true_iff (l : List Bool) : listAll l = true ↔ ∀ b ∈ l, b = true := by
  have hgen : ∀ (acc : Bool) (l : List Bool),
      l.foldl (fun x y ↦ x && y) acc = true ↔ acc = true ∧ ∀ b ∈ l, b = true := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]
  simpa [listAll] using hgen true l

theorem listAny_eq_true_iff (l : List Bool) : listAny l = true ↔ ∃ b ∈ l, b = true := by
  have hgen : ∀ (acc : Bool) (l : List Bool),
      l.foldl (fun x y ↦ x || y) acc = true ↔ acc = true ∨ ∃ b ∈ l, b = true := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h1 | h2) | ⟨b, hb, hbt⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨a, Or.inl rfl, h2⟩
        · exact Or.inr ⟨b, Or.inr hb, hbt⟩
      · rintro (h1 | ⟨b, rfl | hb, hbt⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr hbt)
        · exact Or.inr ⟨b, hb, hbt⟩
  simpa [listAny] using hgen false l

/-- Primitive-recursive range `[0, 1, ..., n - 1]`. -/
def listRange (n : ℕ) : List ℕ :=
  Nat.rec [] (fun k acc ↦ acc ++ [k]) n

theorem listRange_eq_range (n : ℕ) : listRange n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change listRange n ++ [n] = List.range (n + 1)
    rw [ih, List.range_succ]

/-- Sum of `List.range k` mapped by `f` equals `∑ i : Fin k, f i.1`. -/
theorem list_map_range_sum {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private def linStateCount (A : RatNonnegAffineCRA) : ℕ :=
  (A.numStatesPred + 1) * (A.numRegs + 1)

private def linLamEntry (A : RatNonnegAffineCRA) (idx : ℕ) : NNRatFrac :=
  let R := A.numRegs + 1
  let q := idx / R
  let r := idx % R
  if q = A.initState % (A.numStatesPred + 1) then
    if r = A.numRegs then NNRatFrac.ofNat 1 else getNN A.initVal r
  else NNRatFrac.ofNat 0

private def linMuComb (q' t s r regs : ℕ) (b m : NNRatFrac) : NNRatFrac :=
  if q' = t then
    if s = regs then
      if r = regs then NNRatFrac.ofNat 1 else NNRatFrac.ofNat 0
    else
      if r = regs then b else m
  else NNRatFrac.ofNat 0

private def linMuEntry (A : RatNonnegAffineCRA) (a i j : ℕ) : NNRatFrac :=
  linMuComb (j / (A.numRegs + 1)) (A.transIdx (i / (A.numRegs + 1)) a)
    (j % (A.numRegs + 1)) (i % (A.numRegs + 1)) A.numRegs
    (A.biasEntry (i / (A.numRegs + 1)) a (j % (A.numRegs + 1)))
    (A.matEntry (i / (A.numRegs + 1)) a (j % (A.numRegs + 1)) (i % (A.numRegs + 1)))

private def linTotEntry (A : RatNonnegAffineCRA) (i j : ℕ) : NNRatFrac :=
  nnSumList ((listRange A.alphSize).map fun a ↦ linMuEntry A a i j)

private def linGamEntry (A : RatNonnegAffineCRA) (idx : ℕ) : NNRatFrac :=
  let R := A.numRegs + 1
  let q := idx / R
  let r := idx % R
  if r = A.numRegs then A.outBiasEntry q else A.outVecEntry q r

private def linLamList (A : RatNonnegAffineCRA) : List NNRatFrac :=
  (listRange (linStateCount A)).map (linLamEntry A)

private def linMatList (A : RatNonnegAffineCRA) : List (List NNRatFrac) :=
  (listRange (linStateCount A)).map fun i ↦
    (listRange (linStateCount A)).map fun j ↦ linTotEntry A i j

private def linGamList (A : RatNonnegAffineCRA) : List NNRatFrac :=
  (listRange (linStateCount A)).map (linGamEntry A)

private def reachStep (N : ℕ) (M : List (List NNRatFrac)) (v : List Bool) : List Bool :=
  (listRange N).map fun j ↦
    getBool v j || listAny ((listRange N).map fun i ↦ getBool v i && (getNN2 M i j).isPos)

private def coReachStep (N : ℕ) (M : List (List NNRatFrac)) (v : List Bool) : List Bool :=
  (listRange N).map fun i ↦
    getBool v i || listAny ((listRange N).map fun j ↦ (getNN2 M i j).isPos && getBool v j)

private def activeIndicesAux (N : ℕ) (M : List (List NNRatFrac)) (r0 c0 : List Bool) : List ℕ :=
  let rN := (reachStep N M)^[N] r0
  let cN := (coReachStep N M)^[N] c0
  (listRange N).foldr (fun i acc ↦ if getBool rN i && getBool cN i then i :: acc else acc) []

/-- Exact list of active (reachable and co-reachable) linearized state indices. -/
def activeIndices (A : RatNonnegAffineCRA) : List ℕ :=
  activeIndicesAux (linStateCount A) (linMatList A)
    ((linLamList A).map NNRatFrac.isPos) ((linGamList A).map NNRatFrac.isPos)

/-- Trimmed initial weight list of `A`. -/
def trimLamList (A : RatNonnegAffineCRA) : List NNRatFrac :=
  (activeIndices A).map (linLamEntry A)

/-- Trimmed total transition matrix list of `A`. -/
def trimMatList (A : RatNonnegAffineCRA) : List (List NNRatFrac) :=
  let act := activeIndices A
  act.map fun i ↦ act.map fun j ↦ linTotEntry A i j

/-- Trimmed final weight list of `A`. -/
def trimGamList (A : RatNonnegAffineCRA) : List NNRatFrac :=
  (activeIndices A).map (linGamEntry A)

/-! ### Semantic correspondence between the linearized rational WFA and `A.toCRA` -/

private noncomputable def linWFA (A : RatNonnegAffineCRA) :
    WFA (Fin A.alphSize) (Fin (linStateCount A)) where
  lam i := (linLamEntry A i.1).toReal
  mu a := Matrix.of fun i j ↦ (linMuEntry A a.1 i.1 j.1).toReal
  gam i := (linGamEntry A i.1).toReal

private theorem linWFA_isNonneg (A : RatNonnegAffineCRA) : (linWFA A).IsNonneg := by
  rw [WFA.isNonneg_iff]
  exact ⟨fun i ↦ (linLamEntry A i.1).toReal_nonneg,
    fun a i j ↦ (linMuEntry A a.1 i.1 j.1).toReal_nonneg,
    fun i ↦ (linGamEntry A i.1).toReal_nonneg⟩

private theorem linWFA_totalMatrix_apply (A : RatNonnegAffineCRA)
    (i j : Fin (linStateCount A)) :
    (linWFA A).totalMatrix i j = (linTotEntry A i.1 j.1).toReal := by
  rw [WFA.totalMatrix_apply, linTotEntry, NNRatFrac.toReal, nnSumList_toRat, listRange_eq_range,
    List.map_map]
  have hsum : ((List.range A.alphSize).map (fun a ↦ (linMuEntry A a i.1 j.1).toRat)).sum =
      ∑ a : Fin A.alphSize, (linMuEntry A a.1 i.1 j.1).toRat :=
    list_map_range_sum A.alphSize (fun a ↦ (linMuEntry A a i.1 j.1).toRat)
  change ∑ a : Fin A.alphSize, ((linMuEntry A a.1 i.1 j.1).toRat : ℝ) = _
  rw [← Rat.cast_sum]
  exact congrArg Rat.cast hsum.symm

private def linIdxEquiv (A : RatNonnegAffineCRA) :
    (Fin (A.numStatesPred + 1) × Fin (A.numRegs + 1)) ≃ Fin (linStateCount A) where
  toFun p := ⟨p.1.1 * (A.numRegs + 1) + p.2.1, by
    have h1 : p.1.1 + 1 ≤ A.numStatesPred + 1 := p.1.2
    have h2 : p.2.1 < A.numRegs + 1 := p.2.2
    have hmul : (p.1.1 + 1) * (A.numRegs + 1) ≤ linStateCount A :=
      Nat.mul_le_mul_right (A.numRegs + 1) h1
    dsimp [linStateCount] at hmul ⊢
    nlinarith⟩
  invFun k := (⟨k.1 / (A.numRegs + 1), Nat.div_lt_of_lt_mul (by
      have := k.2; dsimp [linStateCount] at this; linarith)⟩,
    ⟨k.1 % (A.numRegs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  left_inv p := by
    ext
    · dsimp
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by
    apply Fin.ext
    dsimp
    rw [mul_comm]
    exact Nat.div_add_mod k.1 (A.numRegs + 1)

private theorem linWFA_series (A : RatNonnegAffineCRA) :
    (linWFA A).series = A.toCRA.semantics := by
  let evalReg : (Fin A.numRegs → ℝ) → Fin (A.numRegs + 1) → ℝ := fun x r ↦
    if h : r.1 < A.numRegs then x ⟨r.1, h⟩ else 1
  have hdiv : ∀ (q : Fin (A.numStatesPred + 1)) (r : Fin (A.numRegs + 1)),
      (linIdxEquiv A (q, r)).1 / (A.numRegs + 1) = q.1 := fun q r ↦ by
    dsimp [linIdxEquiv]
    rw [mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt r.2, add_zero]
  have hmod : ∀ (q : Fin (A.numStatesPred + 1)) (r : Fin (A.numRegs + 1)),
      (linIdxEquiv A (q, r)).1 % (A.numRegs + 1) = r.1 := fun q r ↦ by
    dsimp [linIdxEquiv]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have htail : ∀ (w : List (Fin A.alphSize)) (q : Fin (A.numStatesPred + 1))
      (x : Fin A.numRegs → ℝ),
      ∑ r : Fin (A.numRegs + 1), evalReg x r * (linWFA A).tail w (linIdxEquiv A (q, r)) =
        A.toCRA.output (A.toCRA.runFrom q x w).1 (A.toCRA.runFrom q x w).2 := by
    intro w
    induction w with
    | nil =>
      intro q x
      rw [CRA.runFrom_nil, Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin A.numRegs,
          evalReg x i.castSucc * (linWFA A).tail [] (linIdxEquiv A (q, i.castSucc)) =
            (A.outVecEntry q.1 i.1).toReal * x i := fun i ↦ by
        have hne : i.1 ≠ A.numRegs := Nat.ne_of_lt i.2
        change (if h : i.1 < A.numRegs then x ⟨i.1, h⟩ else 1) *
          (linGamEntry A (linIdxEquiv A (q, i.castSucc)).1).toReal = _
        rw [linGamEntry, hdiv, hmod]
        simp only [i.2, ↓reduceDIte, Fin.val_castSucc, hne, ↓reduceIte]
        ring
      have hlast : evalReg x (Fin.last A.numRegs) *
            (linWFA A).tail [] (linIdxEquiv A (q, Fin.last A.numRegs)) =
          (A.outBiasEntry q.1).toReal := by
        change (if h : (Fin.last A.numRegs).1 < A.numRegs then _ else 1) *
          (linGamEntry A (linIdxEquiv A (q, Fin.last A.numRegs)).1).toReal = _
        rw [linGamEntry, hdiv, hmod]
        simp
      simp_rw [hcast, hlast]
      rfl
    | cons a w ih =>
      intro q x
      rw [CRA.runFrom_cons, ← ih (A.toCRA.trans q a) (A.toCRA.update q a x)]
      have hstep : ∀ r : Fin (A.numRegs + 1),
          (linWFA A).tail (a :: w) (linIdxEquiv A (q, r)) =
            ∑ s : Fin (A.numRegs + 1),
              (linMuEntry A a.1 (linIdxEquiv A (q, r)).1
                (linIdxEquiv A (A.toCRA.trans q a, s)).1).toReal *
                (linWFA A).tail w (linIdxEquiv A (A.toCRA.trans q a, s)) := fun r ↦ by
        rw [Cslib.Automata.Weighted.Rep.tail]
        simp only [mulVec, dotProduct]
        rw [← Fintype.sum_equiv (linIdxEquiv A) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (A.toCRA.trans q a)]
        · rfl
        · intro q' _ hq'
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hne : q'.1 ≠ A.transIdx q.1 a.1 := fun h ↦ hq' (Fin.ext h)
          change (linMuEntry A a.1 _ _).toReal * _ = 0
          rw [linMuEntry, linMuComb, hdiv, hdiv]
          simp [hne]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      simp_rw [hstep, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      refine Fin.lastCases ?_ ?_ s
      · rw [Fin.sum_univ_castSucc]
        have hzero : ∀ j : Fin A.numRegs,
            evalReg x j.castSucc *
              (linMuEntry A a.1 (linIdxEquiv A (q, j.castSucc)).1
                (linIdxEquiv A (A.toCRA.trans q a, Fin.last A.numRegs)).1).toReal = 0 := fun j ↦ by
          have hne : j.1 ≠ A.numRegs := Nat.ne_of_lt j.2
          rw [linMuEntry, linMuComb, hdiv, hdiv, hmod, hmod]
          simp [RatNonnegAffineCRA.toCRA, hne]
        simp_rw [hzero, Finset.sum_const_zero, zero_add]
        rw [linMuEntry, linMuComb, hdiv, hdiv, hmod, hmod]
        simp [evalReg, RatNonnegAffineCRA.toCRA]
      · intro i
        rw [Fin.sum_univ_castSucc]
        have hcast : ∀ j : Fin A.numRegs,
            evalReg x j.castSucc *
              (linMuEntry A a.1 (linIdxEquiv A (q, j.castSucc)).1
                (linIdxEquiv A (A.toCRA.trans q a, i.castSucc)).1).toReal =
              (A.matEntry q.1 a.1 i.1 j.1).toReal * x j := fun j ↦ by
          have hnej : j.1 ≠ A.numRegs := Nat.ne_of_lt j.2
          have hnei : i.1 ≠ A.numRegs := Nat.ne_of_lt i.2
          change (if h : j.1 < A.numRegs then x ⟨j.1, h⟩ else 1) * _ = _
          rw [linMuEntry, linMuComb, hdiv, hdiv, hmod, hmod]
          simp only [j.2, ↓reduceDIte, RatNonnegAffineCRA.toCRA, Fin.val_castSucc, ↓reduceIte,
            hnei, hnej]
          ring
        have hlast : evalReg x (Fin.last A.numRegs) *
              (linMuEntry A a.1 (linIdxEquiv A (q, Fin.last A.numRegs)).1
                (linIdxEquiv A (A.toCRA.trans q a, i.castSucc)).1).toReal =
            (A.biasEntry q.1 a.1 i.1).toReal := by
          have hnei : i.1 ≠ A.numRegs := Nat.ne_of_lt i.2
          rw [linMuEntry, linMuComb, hdiv, hdiv, hmod, hmod]
          simp [evalReg, RatNonnegAffineCRA.toCRA, hnei]
        simp_rw [hcast, hlast]
        change _ = if h : i.1 < A.numRegs then
            (A.toCRA.update q a x) ⟨i.1, h⟩ else 1
        simp only [i.2, ↓reduceDIte]
        rfl
  funext w
  rw [CRA.semantics_apply, CRA.run_eq, ← htail w A.toCRA.initState A.toCRA.initVal]
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct]
  rw [← Fintype.sum_equiv (linIdxEquiv A) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single A.toCRA.initState]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    refine Fin.lastCases ?_ ?_ r
    · change (linLamEntry A (linIdxEquiv A (A.toCRA.initState, Fin.last A.numRegs)).1).toReal = _
      rw [linLamEntry, hdiv, hmod]
      simp [evalReg, RatNonnegAffineCRA.toCRA]
    · intro i
      have hnei : i.1 ≠ A.numRegs := Nat.ne_of_lt i.2
      change (linLamEntry A (linIdxEquiv A (A.toCRA.initState, i.castSucc)).1).toReal =
        if h : i.1 < A.numRegs then A.toCRA.initVal ⟨i.1, h⟩ else 1
      rw [linLamEntry, hdiv, hmod]
      simp only [i.2, ↓reduceDIte, RatNonnegAffineCRA.toCRA, Fin.val_castSucc, ↓reduceIte, hnei]
  · intro q _ hq
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : q.1 ≠ A.initState % (A.numStatesPred + 1) := fun h ↦ hq (Fin.ext h)
    change (linLamEntry A (linIdxEquiv A (q, r)).1).toReal * _ = 0
    rw [linLamEntry, hdiv]
    simp [hne]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-! ### Graph-reachability fixed-point equivalence for `activeIndices` -/

private theorem monotone_finset_iterate_fixed {N : ℕ} (T : Finset (Fin N) → Finset (Fin N))
    (hinc : ∀ S, S ⊆ T S) (S₀ : Finset (Fin N)) : T (T^[N] S₀) = T^[N] S₀ := by
  by_contra hne
  have hneq : ∀ t ≤ N, T^[t] S₀ ≠ T^[t + 1] S₀ := by
    intro t ht heq
    have hconst : ∀ m : ℕ, T^[t + m] S₀ = T^[t] S₀ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using heq.symm
    have hN1 := hconst (N - t)
    have hN2 := hconst (N - t + 1)
    have h1 : t + (N - t) = N := by omega
    have h2 : t + (N - t + 1) = N + 1 := by omega
    rw [h1] at hN1
    rw [h2, Function.iterate_succ_apply'] at hN2
    exact hne (hN2.trans hN1.symm)
  have hcard : ∀ t ≤ N + 1, S₀.card + t ≤ (T^[t] S₀).card := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hsub : T^[t] S₀ ⊂ T^[t + 1] S₀ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨by rw [Function.iterate_succ_apply']; exact hinc _, hneq t (by omega)⟩
      have hlt := Finset.card_lt_card hsub
      have hprev := ih (by omega)
      omega
  have hge := hcard (N + 1) le_rfl
  have hle : (T^[N + 1] S₀).card ≤ N := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (T^[N + 1] S₀)
  omega

private theorem getBool_reachStep_iterate (A : RatNonnegAffineCRA) (t : ℕ)
    (j : Fin (linStateCount A)) :
    getBool ((reachStep (linStateCount A) (linMatList A))^[t]
        ((linLamList A).map NNRatFrac.isPos)) j.1 = true ↔
      ∃ k ≤ t, ∃ p : Fin (linStateCount A), 0 < (linWFA A).lam p ∧
        0 < ((linWFA A).totalMatrix ^ k) p j := by
  have hM : ∀ i r : Fin (linStateCount A),
      (getNN2 (linMatList A) i.1 r.1).isPos = true ↔ 0 < (linWFA A).totalMatrix i r := by
    intro i r
    have hget : getNN2 (linMatList A) i.1 r.1 = linTotEntry A i.1 r.1 := by
      simp [linMatList, getNN2, getNN, listRange_eq_range]
    rw [hget, NNRatFrac.isPos_eq_true_iff, linWFA_totalMatrix_apply, NNRatFrac.toReal]
    exact_mod_cast Iff.rfl
  induction t generalizing j with
  | zero =>
    have hget : getBool ((linLamList A).map NNRatFrac.isPos) j.1 =
        (linLamEntry A j.1).isPos := by
      simp [getBool, linLamList, listRange_eq_range]
    rw [Function.iterate_zero, id_eq, hget, NNRatFrac.isPos_eq_true_iff]
    constructor
    · intro hpos
      refine ⟨0, le_rfl, j, ?_, by simp⟩
      change 0 < ((linLamEntry A j.1).toRat : ℝ)
      exact_mod_cast hpos
    · rintro ⟨k, hk0, p, hlam, hpow⟩
      have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
      subst hk
      rw [pow_zero, Matrix.one_apply] at hpow
      by_cases hpj : p = j
      · subst hpj
        change 0 < ((linLamEntry A p.1).toRat : ℝ) at hlam
        exact_mod_cast hlam
      · simp [hpj] at hpow
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep : getBool (reachStep (linStateCount A) (linMatList A)
          ((reachStep (linStateCount A) (linMatList A))^[t]
            ((linLamList A).map NNRatFrac.isPos))) j.1 = true ↔
        getBool ((reachStep (linStateCount A) (linMatList A))^[t]
            ((linLamList A).map NNRatFrac.isPos)) j.1 = true ∨
        ∃ i : Fin (linStateCount A),
          getBool ((reachStep (linStateCount A) (linMatList A))^[t]
            ((linLamList A).map NNRatFrac.isPos)) i.1 = true ∧
          0 < (linWFA A).totalMatrix i j := by
      simp only [reachStep, getBool, listRange_eq_range, List.getElem?_map,
        List.getElem?_range j.2, Option.map_some, Option.getD_some, Bool.or_eq_true,
        listAny_eq_true_iff, List.mem_map, List.mem_range]
      constructor
      · rintro (h | ⟨_, ⟨i, hi, rfl⟩, hbt⟩)
        · exact Or.inl h
        · rw [Bool.and_eq_true] at hbt
          exact Or.inr ⟨⟨i, hi⟩, hbt.1, (hM ⟨i, hi⟩ j).mp hbt.2⟩
      · rintro (h | ⟨i, hv, hm⟩)
        · exact Or.inl h
        · exact Or.inr ⟨true, ⟨i.1, i.2, by rw [hv, (hM i j).mpr hm]; rfl⟩, rfl⟩
    refine hstep.trans ?_
    constructor
    · rintro (h | ⟨i, hi, hm⟩)
      · obtain ⟨k, hk, p, hlam, hpow⟩ := (ih j).mp h
        exact ⟨k, Nat.le_succ_of_le hk, p, hlam, hpow⟩
      · obtain ⟨k, hk, p, hlam, hpow⟩ := (ih i).mp hi
        refine ⟨k + 1, Nat.succ_le_succ hk, p, hlam, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos hpow hm)
          (Finset.single_le_sum (fun r _ ↦ mul_nonneg
            (pow_nonneg_of_nonneg ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A)) k p r)
            ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A) r j)) (Finset.mem_univ i))
    · rintro ⟨k, hk, p, hlam, hpow⟩
      cases k with
      | zero => exact Or.inl ((ih j).mpr ⟨0, Nat.zero_le t, p, hlam, hpow⟩)
      | succ k =>
        rw [pow_succ, Matrix.mul_apply] at hpow
        have hex : ∃ i : Fin (linStateCount A),
            0 < ((linWFA A).totalMatrix ^ k) p i * (linWFA A).totalMatrix i j := by
          by_contra hno
          push Not at hno
          have hle : ∑ i : Fin (linStateCount A),
              ((linWFA A).totalMatrix ^ k) p i * (linWFA A).totalMatrix i j ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ hno i
          linarith
        obtain ⟨i, hi⟩ := hex
        have h1 : 0 < ((linWFA A).totalMatrix ^ k) p i := by
          rcases (pow_nonneg_of_nonneg ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A)) k p i
            ).eq_or_lt with h0 | hp
          · rw [← h0, zero_mul] at hi; exact (lt_irrefl 0 hi).elim
          · exact hp
        have h2 : 0 < (linWFA A).totalMatrix i j := by
          rcases ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A) i j).eq_or_lt with h0 | hp
          · rw [← h0, mul_zero] at hi; exact (lt_irrefl 0 hi).elim
          · exact hp
        exact Or.inr ⟨i, (ih i).mpr ⟨k, Nat.le_of_succ_le_succ hk, p, hlam, h1⟩, h2⟩

private theorem getBool_coReachStep_iterate (A : RatNonnegAffineCRA) (t : ℕ)
    (i : Fin (linStateCount A)) :
    getBool ((coReachStep (linStateCount A) (linMatList A))^[t]
        ((linGamList A).map NNRatFrac.isPos)) i.1 = true ↔
      ∃ k ≤ t, ∃ r : Fin (linStateCount A), 0 < ((linWFA A).totalMatrix ^ k) i r ∧
        0 < (linWFA A).gam r := by
  have hM : ∀ p q : Fin (linStateCount A),
      (getNN2 (linMatList A) p.1 q.1).isPos = true ↔ 0 < (linWFA A).totalMatrix p q := by
    intro p q
    have hget : getNN2 (linMatList A) p.1 q.1 = linTotEntry A p.1 q.1 := by
      simp [linMatList, getNN2, getNN, listRange_eq_range]
    rw [hget, NNRatFrac.isPos_eq_true_iff, linWFA_totalMatrix_apply, NNRatFrac.toReal]
    exact_mod_cast Iff.rfl
  induction t generalizing i with
  | zero =>
    have hget : getBool ((linGamList A).map NNRatFrac.isPos) i.1 =
        (linGamEntry A i.1).isPos := by
      simp [getBool, linGamList, listRange_eq_range]
    rw [Function.iterate_zero, id_eq, hget, NNRatFrac.isPos_eq_true_iff]
    constructor
    · intro hpos
      refine ⟨0, le_rfl, i, by simp, ?_⟩
      change 0 < ((linGamEntry A i.1).toRat : ℝ)
      exact_mod_cast hpos
    · rintro ⟨k, hk0, r, hpow, hgam⟩
      have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
      subst hk
      rw [pow_zero, Matrix.one_apply] at hpow
      by_cases hir : i = r
      · subst hir
        change 0 < ((linGamEntry A i.1).toRat : ℝ) at hgam
        exact_mod_cast hgam
      · simp [hir] at hpow
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep : getBool (coReachStep (linStateCount A) (linMatList A)
          ((coReachStep (linStateCount A) (linMatList A))^[t]
            ((linGamList A).map NNRatFrac.isPos))) i.1 = true ↔
        getBool ((coReachStep (linStateCount A) (linMatList A))^[t]
            ((linGamList A).map NNRatFrac.isPos)) i.1 = true ∨
        ∃ j : Fin (linStateCount A), 0 < (linWFA A).totalMatrix i j ∧
          getBool ((coReachStep (linStateCount A) (linMatList A))^[t]
            ((linGamList A).map NNRatFrac.isPos)) j.1 = true := by
      simp only [coReachStep, getBool, listRange_eq_range, List.getElem?_map,
        List.getElem?_range i.2, Option.map_some, Option.getD_some, Bool.or_eq_true,
        listAny_eq_true_iff, List.mem_map, List.mem_range]
      constructor
      · rintro (h | ⟨_, ⟨j, hj, rfl⟩, hbt⟩)
        · exact Or.inl h
        · rw [Bool.and_eq_true] at hbt
          exact Or.inr ⟨⟨j, hj⟩, (hM i ⟨j, hj⟩).mp hbt.1, hbt.2⟩
      · rintro (h | ⟨j, hm, hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨true, ⟨j.1, j.2, by rw [(hM i j).mpr hm, hv]; rfl⟩, rfl⟩
    refine hstep.trans ?_
    constructor
    · rintro (h | ⟨j, hm, hj⟩)
      · obtain ⟨k, hk, r, hpow, hgam⟩ := (ih i).mp h
        exact ⟨k, Nat.le_succ_of_le hk, r, hpow, hgam⟩
      · obtain ⟨k, hk, r, hpow, hgam⟩ := (ih j).mp hj
        refine ⟨k + 1, Nat.succ_le_succ hk, r, ?_, hgam⟩
        rw [pow_succ', Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos hm hpow)
          (Finset.single_le_sum (fun x _ ↦ mul_nonneg
            ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A) i x)
            (pow_nonneg_of_nonneg ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A)) k x r))
            (Finset.mem_univ j))
    · rintro ⟨k, hk, r, hpow, hgam⟩
      cases k with
      | zero => exact Or.inl ((ih i).mpr ⟨0, Nat.zero_le t, r, hpow, hgam⟩)
      | succ k =>
        rw [pow_succ', Matrix.mul_apply] at hpow
        have hex : ∃ j : Fin (linStateCount A),
            0 < (linWFA A).totalMatrix i j * ((linWFA A).totalMatrix ^ k) j r := by
          by_contra hno
          push Not at hno
          have hle : ∑ j : Fin (linStateCount A),
              (linWFA A).totalMatrix i j * ((linWFA A).totalMatrix ^ k) j r ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ hno j
          linarith
        obtain ⟨j, hj⟩ := hex
        have h1 : 0 < (linWFA A).totalMatrix i j := by
          rcases ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A) i j).eq_or_lt with h0 | hp
          · rw [← h0, zero_mul] at hj; exact (lt_irrefl 0 hj).elim
          · exact hp
        have h2 : 0 < ((linWFA A).totalMatrix ^ k) j r := by
          rcases (pow_nonneg_of_nonneg ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A)) k j r
            ).eq_or_lt with h0 | hp
          · rw [← h0, mul_zero] at hj; exact (lt_irrefl 0 hj).elim
          · exact hp
        exact Or.inr ⟨j, h1, (ih j).mpr ⟨k, Nat.le_of_succ_le_succ hk, r, h2, hgam⟩⟩

private theorem exists_pow_pos_le_card {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (v : Fin N → ℝ) (i : Fin N) :
    (∃ k ≤ N, ∃ r : Fin N, 0 < (M ^ k) i r ∧ 0 < v r) ↔
      ∃ (k : ℕ) (r : Fin N), 0 < (M ^ k) i r ∧ 0 < v r := by
  classical
  let T : Finset (Fin N) → Finset (Fin N) := fun S ↦
    S ∪ Finset.univ.filter (fun x ↦ ∃ y ∈ S, 0 < M x y)
  let S₀ : Finset (Fin N) := Finset.univ.filter (fun r ↦ 0 < v r)
  have hT_iter : ∀ t : ℕ, ∀ x : Fin N, x ∈ T^[t] S₀ ↔
      ∃ k ≤ t, ∃ r : Fin N, 0 < (M ^ k) x r ∧ 0 < v r := by
    intro t
    induction t with
    | zero =>
      intro x
      simp only [Function.iterate_zero, id_eq, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨0, le_rfl, x, by simp, h⟩
      · rintro ⟨k, hk, r, hpow, hv⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; rw [pow_zero, Matrix.one_apply] at hpow
        by_cases hxr : x = r
        · subst hxr; exact hv
        · simp [hxr] at hpow
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply']
      simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ih]
      constructor
      · rintro (⟨k, hk, r, hpow, hv⟩ | ⟨y, ⟨k, hk, r, hpow, hv⟩, hm⟩)
        · exact ⟨k, Nat.le_succ_of_le hk, r, hpow, hv⟩
        · refine ⟨k + 1, Nat.succ_le_succ hk, r, ?_, hv⟩
          rw [pow_succ', Matrix.mul_apply]
          exact lt_of_lt_of_le (mul_pos hm hpow)
            (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hM x z)
              (pow_nonneg_of_nonneg hM k z r)) (Finset.mem_univ y))
      · rintro ⟨k, hk, r, hpow, hv⟩
        cases k with
        | zero => exact Or.inl ⟨0, Nat.zero_le t, r, hpow, hv⟩
        | succ k =>
          rw [pow_succ', Matrix.mul_apply] at hpow
          have hex : ∃ y : Fin N, 0 < M x y * (M ^ k) y r := by
            by_contra hno; push Not at hno
            linarith [Finset.sum_nonpos (s := Finset.univ) fun y _ ↦ hno y]
          obtain ⟨y, hy⟩ := hex
          have h1 : 0 < M x y := by
            rcases (hM x y).eq_or_lt with h0 | hp
            · rw [← h0, zero_mul] at hy; exact (lt_irrefl 0 hy).elim
            · exact hp
          have h2 : 0 < (M ^ k) y r := by
            rcases (pow_nonneg_of_nonneg hM k y r).eq_or_lt with h0 | hp
            · rw [← h0, mul_zero] at hy; exact (lt_irrefl 0 hy).elim
            · exact hp
          exact Or.inr ⟨y, ⟨k, Nat.le_of_succ_le_succ hk, r, h2, hv⟩, h1⟩
  have hfix : T (T^[N] S₀) = T^[N] S₀ :=
    monotone_finset_iterate_fixed T (fun S ↦ Finset.subset_union_left) S₀
  have hconst : ∀ m : ℕ, T^[N + m] S₀ = T^[N] S₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  constructor
  · rintro ⟨k, _, r, hpow, hv⟩; exact ⟨k, r, hpow, hv⟩
  · rintro ⟨k, r, hpow, hv⟩
    have hmem : i ∈ T^[N + k] S₀ :=
      (hT_iter (N + k) i).mpr ⟨k, Nat.le_add_left k N, r, hpow, hv⟩
    rw [hconst k] at hmem
    exact (hT_iter N i).mp hmem

private theorem reach_eq_isReachable (A : RatNonnegAffineCRA) (j : Fin (linStateCount A)) :
    getBool ((reachStep (linStateCount A) (linMatList A))^[linStateCount A]
        ((linLamList A).map NNRatFrac.isPos)) j.1 = true ↔ (linWFA A).IsReachable j := by
  rw [getBool_reachStep_iterate, WFA.isReachable_iff]
  have hMnn : ∀ x y, 0 ≤ (linWFA A).totalMatrixᵀ x y := fun x y ↦
    (linWFA A).totalMatrix_nonneg (linWFA_isNonneg A) y x
  have htr : ∀ (k : ℕ) (p : Fin (linStateCount A)),
      ((linWFA A).totalMatrixᵀ ^ k) j p = ((linWFA A).totalMatrix ^ k) p j := fun k p ↦ by
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  simpa [htr, and_comm] using exists_pow_pos_le_card hMnn (linWFA A).lam j

private theorem coReach_eq_isCoReachable (A : RatNonnegAffineCRA) (i : Fin (linStateCount A)) :
    getBool ((coReachStep (linStateCount A) (linMatList A))^[linStateCount A]
        ((linGamList A).map NNRatFrac.isPos)) i.1 = true ↔ (linWFA A).IsCoReachable i := by
  rw [getBool_coReachStep_iterate, WFA.isCoReachable_iff]
  exact exists_pow_pos_le_card ((linWFA A).totalMatrix_nonneg (linWFA_isNonneg A)) (linWFA A).gam i

private theorem activeIndices_spec (A : RatNonnegAffineCRA) :
    (activeIndices A).Nodup ∧
    ∀ i : ℕ, i ∈ activeIndices A ↔
      ∃ h : i < linStateCount A,
        (linWFA A).IsReachable ⟨i, h⟩ ∧ (linWFA A).IsCoReachable ⟨i, h⟩ := by
  have hfold_filter : ∀ (p : ℕ → Bool) (l : List ℕ),
      l.foldr (fun i acc ↦ if p i then i :: acc else acc) [] = l.filter p := by
    intro p l
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.foldr_cons, List.filter_cons, ih]
  have hact : activeIndices A = (List.range (linStateCount A)).filter (fun i ↦
      getBool ((reachStep (linStateCount A) (linMatList A))^[linStateCount A]
        ((linLamList A).map NNRatFrac.isPos)) i &&
      getBool ((coReachStep (linStateCount A) (linMatList A))^[linStateCount A]
        ((linGamList A).map NNRatFrac.isPos)) i) := by
    dsimp only [activeIndices, activeIndicesAux]
    rw [listRange_eq_range, hfold_filter]
  rw [hact]
  refine ⟨(List.nodup_range (n := linStateCount A)).filter _, fun i ↦ ?_⟩
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨hi, hr, hc⟩
    exact ⟨hi, (reach_eq_isReachable A ⟨i, hi⟩).mp hr, (coReach_eq_isCoReachable A ⟨i, hi⟩).mp hc⟩
  · rintro ⟨hi, hr, hc⟩
    exact ⟨hi, (reach_eq_isReachable A ⟨i, hi⟩).mpr hr, (coReach_eq_isCoReachable A ⟨i, hi⟩).mpr hc⟩

private noncomputable def activeEquiv (A : RatNonnegAffineCRA) :
    (linWFA A).ActiveState ≃ Fin (activeIndices A).length :=
  let hspec := activeIndices_spec A
  let f : Fin (activeIndices A).length → (linWFA A).ActiveState := fun idx ↦
    let i := (activeIndices A)[idx.1]
    have hmem : i ∈ activeIndices A := List.getElem_mem idx.2
    have hact := (hspec.2 i).mp hmem
    ⟨⟨i, hact.1⟩, hact.2⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hval : (activeIndices A)[a.1] = (activeIndices A)[b.1] :=
      congrArg (fun s : (linWFA A).ActiveState ↦ s.1.1) hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hspec.1).mp hval)
  have hf_surj : Function.Surjective f := fun s ↦ by
    have hmem : s.1.1 ∈ activeIndices A := (hspec.2 s.1.1).mpr ⟨s.1.2, s.2⟩
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, ?_⟩
    apply Subtype.ext; apply Fin.ext
    exact heq
  (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

/-- Trimmed WFA on `Fin (activeIndices A).length` matching `trimLamList`, `trimMatList`, and
`trimGamList`. -/
noncomputable def trimWFA (A : RatNonnegAffineCRA) :
    WFA (Fin A.alphSize) (Fin (activeIndices A).length) :=
  (linWFA A).trim.reindex (activeEquiv A)

/-- Exact correspondence between `trimWFA A` and the primitive-recursive lists
`trimLamList A`, `trimMatList A`, `trimGamList A`. -/
theorem trimWFA_spec (A : RatNonnegAffineCRA) :
    (trimWFA A).IsNonneg ∧ (trimWFA A).IsTrim ∧ (trimWFA A).series = A.toCRA.semantics ∧
    (∀ i : Fin (activeIndices A).length,
      (trimWFA A).lam i = (getNN (trimLamList A) i.1).toReal) ∧
    (∀ i j : Fin (activeIndices A).length,
      (trimWFA A).totalMatrix i j = (getNN2 (trimMatList A) i.1 j.1).toReal) ∧
    (∀ i : Fin (activeIndices A).length,
      (trimWFA A).gam i = (getNN (trimGamList A) i.1).toReal) := by
  classical
  have hlin_nn := linWFA_isNonneg A
  have hsymm : ∀ idx : Fin (activeIndices A).length,
      ((activeEquiv A).symm idx).1.1 = (activeIndices A)[idx.1] := fun _ ↦ rfl
  have hnn : (trimWFA A).IsNonneg :=
    (linWFA A).trim.reindex_isNonneg ((linWFA A).trim_isNonneg hlin_nn) (activeEquiv A)
  have hser : (trimWFA A).series = A.toCRA.semantics := by
    funext w
    rw [trimWFA, (linWFA A).trim.reindex_series (activeEquiv A) w,
      (linWFA A).trim_series hlin_nn w, linWFA_series]
  have htrim : (trimWFA A).IsTrim := by
    have hMpow : ∀ (k : ℕ) (i j : Fin (activeIndices A).length),
        ((trimWFA A).totalMatrix ^ k) i j =
          ((linWFA A).trim.totalMatrix ^ k) ((activeEquiv A).symm i) ((activeEquiv A).symm j) := by
      intro k
      induction k with
      | zero =>
        intro i j
        rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, (activeEquiv A).symm.injective.ne h]
      | succ k ih =>
        intro i j
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        have hstep : ∀ x, (trimWFA A).totalMatrix x j =
            (linWFA A).trim.totalMatrix ((activeEquiv A).symm x) ((activeEquiv A).symm j) :=
          fun x ↦ by
            rw [WFA.totalMatrix_apply, WFA.totalMatrix_apply]
            exact Finset.sum_congr rfl fun a _ ↦ (linWFA A).trim.reindex_mu (activeEquiv A) a x j
        simp_rw [ih, hstep]
        exact Fintype.sum_equiv (activeEquiv A).symm _ _ fun _ ↦ rfl
    rw [WFA.isTrim_iff]
    intro q
    rcases WFA.isTrim_iff.mp ((linWFA A).trim_isTrim hlin_nn) ((activeEquiv A).symm q) with
      ⟨hR, hC⟩
    rcases WFA.isReachable_iff.mp hR with ⟨k₁, p₁, hlam₁, hpos₁⟩
    rcases WFA.isCoReachable_iff.mp hC with ⟨k₂, r₂, hpos₂, hgam₂⟩
    rw [WFA.isReachable_iff, WFA.isCoReachable_iff]
    refine ⟨⟨k₁, activeEquiv A p₁, ?_, ?_⟩, ⟨k₂, activeEquiv A r₂, ?_, ?_⟩⟩
    · rw [trimWFA, (linWFA A).trim.reindex_lam]; simpa using hlam₁
    · rw [hMpow]; simpa using hpos₁
    · rw [hMpow]; simpa using hpos₂
    · rw [trimWFA, (linWFA A).trim.reindex_gam]; simpa using hgam₂
  have hlam : ∀ i : Fin (activeIndices A).length,
      (trimWFA A).lam i = (getNN (trimLamList A) i.1).toReal := fun i ↦ by
    rw [trimWFA, (linWFA A).trim.reindex_lam, (linWFA A).trim_lam]
    change (linLamEntry A ((activeEquiv A).symm i).1.1).toReal = _
    rw [hsymm i]
    simp [trimLamList, getNN, i.2]
  have hgam : ∀ i : Fin (activeIndices A).length,
      (trimWFA A).gam i = (getNN (trimGamList A) i.1).toReal := fun i ↦ by
    rw [trimWFA, (linWFA A).trim.reindex_gam, (linWFA A).trim_gam]
    change (linGamEntry A ((activeEquiv A).symm i).1.1).toReal = _
    rw [hsymm i]
    simp [trimGamList, getNN, i.2]
  have hmat : ∀ i j : Fin (activeIndices A).length,
      (trimWFA A).totalMatrix i j = (getNN2 (trimMatList A) i.1 j.1).toReal := fun i j ↦ by
    rw [WFA.totalMatrix_apply]
    have h1 : ∑ a : Fin A.alphSize, (trimWFA A).mu a i j =
        (linWFA A).totalMatrix ((activeEquiv A).symm i).1 ((activeEquiv A).symm j).1 := by
      rw [WFA.totalMatrix_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [trimWFA, (linWFA A).trim.reindex_mu, (linWFA A).trim_mu]
    rw [h1, linWFA_totalMatrix_apply, hsymm i, hsymm j]
    simp [trimMatList, getNN2, getNN, i.2, j.2]
  exact ⟨hnn, htrim, hser, hlam, hmat, hgam⟩

/-! ### `Primrec` proofs for list primitives and trimming -/

/-- Primitive recursiveness of `listRange`. -/
theorem primrec_listRange : Primrec listRange := by
  have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) ↦ p.2 ++ [p.1]) :=
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))).to₂
  exact (Primrec.nat_rec (Primrec.const ([] : List ℕ)) hstep).comp (Primrec.const ()) Primrec.id

/-- Primitive recursiveness of `getNN`. -/
theorem primrec_getNN : Primrec₂ getNN :=
  Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const (NNRatFrac.ofNat 0))

private theorem primrec_getNat : Primrec₂ getNat :=
  Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0)

private theorem primrec_getBool : Primrec₂ getBool :=
  Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const false)

/-- Primitive recursiveness of `getNN2`. -/
theorem primrec_getNN2 :
    Primrec (fun p : List (List NNRatFrac) × (ℕ × ℕ) ↦ getNN2 p.1 p.2.1 p.2.2) :=
  primrec_getNN.comp
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const ([] : List NNRatFrac)))
    (Primrec.snd.comp Primrec.snd)

/-- Primitive recursiveness of `nnSumList`. -/
theorem primrec_nnSumList : Primrec nnSumList :=
  Primrec.list_foldl Primrec.id (Primrec.const (NNRatFrac.ofNat 0))
    (primrec_nnAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Primitive recursiveness of `listAll`. -/
theorem primrec_listAll : Primrec listAll :=
  Primrec.list_foldl Primrec.id (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Primitive recursiveness of `listAny`. -/
theorem primrec_listAny : Primrec listAny :=
  Primrec.list_foldl Primrec.id (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private theorem primrec_cra_alphSize : Primrec RatNonnegAffineCRA.alphSize :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep))))

private theorem primrec_cra_numStatesPred : Primrec RatNonnegAffineCRA.numStatesPred :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep))))

private theorem primrec_cra_numRegs : Primrec RatNonnegAffineCRA.numRegs :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep))))

private theorem primrec_cra_initState : Primrec RatNonnegAffineCRA.initState :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep))))

private theorem primrec_cra_initVal : Primrec RatNonnegAffineCRA.initVal :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep))))

private theorem primrec_cra_trans : Primrec RatNonnegAffineCRA.trans :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep))))

private theorem primrec_cra_mat : Primrec RatNonnegAffineCRA.mat :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep)))))

private theorem primrec_cra_bias : Primrec RatNonnegAffineCRA.bias :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep)))))

private theorem primrec_cra_outVec : Primrec RatNonnegAffineCRA.outVec :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep)))))

private theorem primrec_cra_outBias : Primrec RatNonnegAffineCRA.outBias :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := RatNonnegAffineCRA.equivRep)))))

private theorem primrec_linStateCount : Primrec linStateCount :=
  Primrec.nat_mul.comp (Primrec.succ.comp primrec_cra_numStatesPred)
    (Primrec.succ.comp primrec_cra_numRegs)

private theorem primrec_transIdx :
    Primrec (fun p : RatNonnegAffineCRA × (ℕ × ℕ) ↦ p.1.transIdx p.2.1 p.2.2) :=
  Primrec.nat_mod.comp
    (primrec_getNat.comp
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (primrec_cra_trans.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd))
        (Primrec.const ([] : List ℕ)))
      (Primrec.snd.comp Primrec.snd))
    (Primrec.succ.comp (primrec_cra_numStatesPred.comp Primrec.fst))

private theorem primrec_matEntry :
    Primrec (fun p : RatNonnegAffineCRA × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      p.1.matEntry p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) :=
  primrec_getNN2.comp (Primrec.pair
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (primrec_cra_mat.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.const []))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const []))
    (Primrec.snd.comp Primrec.snd))

private theorem primrec_biasEntry :
    Primrec (fun p : RatNonnegAffineCRA × ((ℕ × ℕ) × ℕ) ↦
      p.1.biasEntry p.2.1.1 p.2.1.2 p.2.2) :=
  primrec_getNN.comp
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (primrec_cra_bias.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.const []))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const []))
    (Primrec.snd.comp Primrec.snd)

private theorem primrec_outVecEntry :
    Primrec (fun p : RatNonnegAffineCRA × (ℕ × ℕ) ↦ p.1.outVecEntry p.2.1 p.2.2) :=
  primrec_getNN.comp
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (primrec_cra_outVec.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.const []))
    (Primrec.snd.comp Primrec.snd)

private theorem primrec_outBiasEntry :
    Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ p.1.outBiasEntry p.2) :=
  primrec_getNN.comp (primrec_cra_outBias.comp Primrec.fst) Primrec.snd

private theorem primrec_linLamEntry : Primrec₂ linLamEntry := by
  have hR : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ p.1.numRegs + 1) :=
    Primrec.succ.comp (primrec_cra_numRegs.comp Primrec.fst)
  have hq : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ p.2 / (p.1.numRegs + 1)) :=
    Primrec.nat_div.comp Primrec.snd hR
  have hr : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ p.2 % (p.1.numRegs + 1)) :=
    Primrec.nat_mod.comp Primrec.snd hR
  have hinit : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦
      p.1.initState % (p.1.numStatesPred + 1)) :=
    Primrec.nat_mod.comp (primrec_cra_initState.comp Primrec.fst)
      (Primrec.succ.comp (primrec_cra_numStatesPred.comp Primrec.fst))
  exact (Primrec.ite (Primrec.eq.comp hq hinit)
    (Primrec.ite (Primrec.eq.comp hr (primrec_cra_numRegs.comp Primrec.fst))
      (Primrec.const (NNRatFrac.ofNat 1))
      (primrec_getNN.comp (primrec_cra_initVal.comp Primrec.fst) hr))
    (Primrec.const (NNRatFrac.ofNat 0))).to₂

private theorem primrec_linGamEntry : Primrec₂ linGamEntry := by
  have hR : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ p.1.numRegs + 1) :=
    Primrec.succ.comp (primrec_cra_numRegs.comp Primrec.fst)
  have hq : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ p.2 / (p.1.numRegs + 1)) :=
    Primrec.nat_div.comp Primrec.snd hR
  have hr : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ p.2 % (p.1.numRegs + 1)) :=
    Primrec.nat_mod.comp Primrec.snd hR
  exact (Primrec.ite (Primrec.eq.comp hr (primrec_cra_numRegs.comp Primrec.fst))
    (primrec_outBiasEntry.comp (Primrec.pair Primrec.fst hq))
    (primrec_outVecEntry.comp (Primrec.pair Primrec.fst (Primrec.pair hq hr)))).to₂

private theorem primrec_linMuComb :
    Primrec (fun p : ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × (NNRatFrac × NNRatFrac) ↦
      linMuComb p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  let T := ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × (NNRatFrac × NNRatFrac)
  have hq' : Primrec (fun p : T ↦ p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec (fun p : T ↦ p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun p : T ↦ p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun p : T ↦ p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hregs : Primrec (fun p : T ↦ p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec (fun p : T ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hm : Primrec (fun p : T ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp hq' ht)
    (Primrec.ite (Primrec.eq.comp hs hregs)
      (Primrec.ite (Primrec.eq.comp hr hregs)
        (Primrec.const (NNRatFrac.ofNat 1)) (Primrec.const (NNRatFrac.ofNat 0)))
      (Primrec.ite (Primrec.eq.comp hr hregs) hb hm))
    (Primrec.const (NNRatFrac.ofNat 0))

private theorem primrec_linMuEntry :
    Primrec (fun p : (RatNonnegAffineCRA × (ℕ × ℕ)) × ℕ ↦
      linMuEntry p.1.1 p.2 p.1.2.1 p.1.2.2) := by
  let T := (RatNonnegAffineCRA × (ℕ × ℕ)) × ℕ
  have hA : Primrec (fun p : T ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun p : T ↦ p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun p : T ↦ p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec (fun p : T ↦ p.2) := Primrec.snd
  have hregs : Primrec (fun p : T ↦ p.1.1.numRegs) := primrec_cra_numRegs.comp hA
  have hR : Primrec (fun p : T ↦ p.1.1.numRegs + 1) := Primrec.succ.comp hregs
  have hq : Primrec (fun p : T ↦ p.1.2.1 / (p.1.1.numRegs + 1)) := Primrec.nat_div.comp hi hR
  have hr : Primrec (fun p : T ↦ p.1.2.1 % (p.1.1.numRegs + 1)) := Primrec.nat_mod.comp hi hR
  have hq' : Primrec (fun p : T ↦ p.1.2.2 / (p.1.1.numRegs + 1)) := Primrec.nat_div.comp hj hR
  have hs : Primrec (fun p : T ↦ p.1.2.2 % (p.1.1.numRegs + 1)) := Primrec.nat_mod.comp hj hR
  have hqa := Primrec.pair hq ha
  have htr := primrec_transIdx.comp (Primrec.pair hA hqa)
  have hbias := primrec_biasEntry.comp (Primrec.pair hA (Primrec.pair hqa hs))
  have hmat := primrec_matEntry.comp (Primrec.pair hA (Primrec.pair hqa (Primrec.pair hs hr)))
  refine (primrec_linMuComb.comp
    (Primrec.pair (Primrec.pair (Primrec.pair hq' htr) (Primrec.pair hs (Primrec.pair hr hregs)))
      (Primrec.pair hbias hmat))).of_eq fun p ↦ ?_
  rfl

private theorem primrec_linTotEntry :
    Primrec (fun p : RatNonnegAffineCRA × (ℕ × ℕ) ↦ linTotEntry p.1 p.2.1 p.2.2) :=
  primrec_nnSumList.comp (Primrec.list_map
    (primrec_listRange.comp (primrec_cra_alphSize.comp Primrec.fst))
    primrec_linMuEntry.to₂)

private theorem primrec_linLamList : Primrec linLamList :=
  Primrec.list_map (primrec_listRange.comp primrec_linStateCount) primrec_linLamEntry

private theorem primrec_linGamList : Primrec linGamList :=
  Primrec.list_map (primrec_listRange.comp primrec_linStateCount) primrec_linGamEntry

private theorem primrec_linMatList : Primrec linMatList :=
  Primrec.list_map (primrec_listRange.comp primrec_linStateCount)
    (Primrec.list_map (primrec_listRange.comp (primrec_linStateCount.comp Primrec.fst))
      (primrec_linTotEntry.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂

private theorem primrec_reachStep :
    Primrec₂ (fun (p : ℕ × List (List NNRatFrac)) (v : List Bool) ↦ reachStep p.1 p.2 v) := by
  have hinner : Primrec₂ (fun (q : ((ℕ × List (List NNRatFrac)) × List Bool) × ℕ) (i : ℕ) ↦
      getBool q.1.2 i && (getNN2 q.1.1.2 i q.2).isPos) :=
    (Primrec.and.comp
      (primrec_getBool.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (primrec_nnIsPos.comp (primrec_getNN2.comp
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))))).to₂
  have houter : Primrec₂ (fun (p : (ℕ × List (List NNRatFrac)) × List Bool) (j : ℕ) ↦
      getBool p.2 j || listAny ((listRange p.1.1).map fun i ↦
        getBool p.2 i && (getNN2 p.1.2 i j).isPos)) :=
    (Primrec.or.comp
      (primrec_getBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_listAny.comp (Primrec.list_map
        (primrec_listRange.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hinner))).to₂
  exact (Primrec.list_map (primrec_listRange.comp (Primrec.fst.comp Primrec.fst)) houter).to₂

private theorem primrec_coReachStep :
    Primrec₂ (fun (p : ℕ × List (List NNRatFrac)) (v : List Bool) ↦ coReachStep p.1 p.2 v) := by
  have hinner : Primrec₂ (fun (q : ((ℕ × List (List NNRatFrac)) × List Bool) × ℕ) (j : ℕ) ↦
      (getNN2 q.1.1.2 q.2 j).isPos && getBool q.1.2 j) :=
    (Primrec.and.comp
      (primrec_nnIsPos.comp (primrec_getNN2.comp
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))
      (primrec_getBool.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
  have houter : Primrec₂ (fun (p : (ℕ × List (List NNRatFrac)) × List Bool) (i : ℕ) ↦
      getBool p.2 i || listAny ((listRange p.1.1).map fun j ↦
        (getNN2 p.1.2 i j).isPos && getBool p.2 j)) :=
    (Primrec.or.comp
      (primrec_getBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_listAny.comp (Primrec.list_map
        (primrec_listRange.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hinner))).to₂
  exact (Primrec.list_map (primrec_listRange.comp (Primrec.fst.comp Primrec.fst)) houter).to₂

private theorem primrec_activeIndicesAux :
    Primrec (fun p : (ℕ × List (List NNRatFrac)) × (List Bool × List Bool) ↦
      activeIndicesAux p.1.1 p.1.2 p.2.1 p.2.2) := by
  let S := (ℕ × List (List NNRatFrac)) × (List Bool × List Bool)
  have hN : Primrec (fun p : S ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have hNM : Primrec (fun p : S ↦ p.1) := Primrec.fst
  have hrN : Primrec (fun p : S ↦ (reachStep p.1.1 p.1.2)^[p.1.1] p.2.1) :=
    Primrec.nat_iterate hN (Primrec.fst.comp Primrec.snd)
      (primrec_reachStep.comp (hNM.comp Primrec.fst) Primrec.snd).to₂
  have hcN : Primrec (fun p : S ↦ (coReachStep p.1.1 p.1.2)^[p.1.1] p.2.2) :=
    Primrec.nat_iterate hN (Primrec.snd.comp Primrec.snd)
      (primrec_coReachStep.comp (hNM.comp Primrec.fst) Primrec.snd).to₂
  have hstep1 : Primrec (fun x : S × (ℕ × List ℕ) ↦
      if getBool ((reachStep x.1.1.1 x.1.1.2)^[x.1.1.1] x.1.2.1) x.2.1 &&
        getBool ((coReachStep x.1.1.1 x.1.1.2)^[x.1.1.1] x.1.2.2) x.2.1
      then x.2.1 :: x.2.2 else x.2.2) :=
    (Primrec.ite
      (Primrec.eq.comp
        (Primrec.and.comp
          (primrec_getBool.comp (hrN.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (primrec_getBool.comp (hcN.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
        (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).of_eq fun _ ↦ by simp
  exact Primrec.list_foldr (primrec_listRange.comp hN) (Primrec.const []) hstep1.to₂

/-- Primitive recursiveness of `activeIndices`. -/
theorem primrec_activeIndices : Primrec activeIndices := by
  have hr0 : Primrec (fun A : RatNonnegAffineCRA ↦ (linLamList A).map NNRatFrac.isPos) :=
    Primrec.list_map primrec_linLamList (primrec_nnIsPos.comp Primrec.snd).to₂
  have hc0 : Primrec (fun A : RatNonnegAffineCRA ↦ (linGamList A).map NNRatFrac.isPos) :=
    Primrec.list_map primrec_linGamList (primrec_nnIsPos.comp Primrec.snd).to₂
  refine (primrec_activeIndicesAux.comp
    (Primrec.pair (Primrec.pair primrec_linStateCount primrec_linMatList)
      (Primrec.pair hr0 hc0))).of_eq fun A ↦ ?_
  rfl

/-- Primitive recursiveness of `trimLamList`. -/
theorem primrec_trimLamList : Primrec trimLamList :=
  Primrec.list_map primrec_activeIndices primrec_linLamEntry

/-- Primitive recursiveness of `trimGamList`. -/
theorem primrec_trimGamList : Primrec trimGamList :=
  Primrec.list_map primrec_activeIndices primrec_linGamEntry

/-- Primitive recursiveness of `trimMatList`. -/
theorem primrec_trimMatList : Primrec trimMatList :=
  Primrec.list_map primrec_activeIndices
    (Primrec.list_map (primrec_activeIndices.comp Primrec.fst)
      (primrec_linTotEntry.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂

end LinearizationAndTrimming

end Papers.arxiv_2510_19276

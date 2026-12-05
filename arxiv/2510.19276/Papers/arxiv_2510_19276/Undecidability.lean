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

public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RE
public import Papers.arxiv_2510_19276.Defs

import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Undecidability of Convergence and Stochasticity for CRAs

Formalization of Section 4.1 (*Undecidability of the Stochasticity Decision Problem*,
`main.tex:322-420`) of *Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`).

## Main definitions

* `Papers.arxiv_2510_19276.RatFrac`: concrete `Primcodable` rational fractions
  `±numAbs / (denPred + 1)`.
* `AffineEqCRA`, `AffineEqCRA.toCRA`, `pcpToAffineEqCRA`: concrete `Primcodable` affine CRAs with
  equality-test output and the base-10 PCP reduction (`main.tex:335-364`, Fig. 2).
* `IsCauchyCode`: dyadic rational Cauchy-sequence representation of a computable real number.
* `AffineBranch4`, `tm0PiecewiseAffine`, `tm0InitVec4`: finite-branch rational piecewise-affine
  map on `ℝ^4` directly simulating `Turing.TM0.Universal.M₀'`.

## Main results

* `cra_convergence_undecidable` (`thm:cra-undecidability`): undecidability of `IsFiniteMass` for
  CRAs with affine register updates, by many-one reduction from `Cslib.PostCorrespondence.Solvable`.
* `cra_stochasticity_undecidable`: undecidability of `IsStochastic` for affine CRAs.
* `summable_sq_dist_iff_eventually_eq`: the series convergence criterion for `g(x) = ‖x - q‖²`
  (`main.tex:406-411`).
* `polySeries_undecidable_computableReal` (`thm:poly-cra-undecidability`, computable-real
  formulation): undecidability of `∑ g(p^[n](x₀))` for polynomials `p(x) = x²`, `g(x) = x²` and
  computable real initial point `x₀ ∈ ℝ`.
* `piecewiseAffineSeries_undecidable_rat` (`thm:poly-cra-undecidability`, rational-vector
  piecewise-affine TM simulation): undecidability of `∑ ‖P^[n](x₀) - q‖²` for a fixed rational
  piecewise-affine map `P : ℝ⁴ → ℝ⁴`, `q ∈ ℚ⁴`, and rational initial vector `x₀ ∈ ℚ⁴`.
-/

public section

namespace Papers.arxiv_2510_19276

open Cslib.PostCorrespondence Finset Matrix

/-! ### Concrete `Primcodable` rational fractions -/

/-- A concrete rational fraction `(if signNeg then -numAbs else numAbs) / (denPred + 1)`, equipped
with a canonical `Primcodable` instance via `(Bool × ℕ) × ℕ`. -/
@[ext]
structure RatFrac where
  /-- Sign flag (`true` for negative). -/
  signNeg : Bool
  /-- Numerator magnitude. -/
  numAbs : ℕ
  /-- Denominator minus one (`den = denPred + 1 ≥ 1`). -/
  denPred : ℕ
  deriving DecidableEq

/-- The rational value of a `RatFrac`. -/
def RatFrac.toRat (r : RatFrac) : ℚ :=
  (if r.signNeg then -(r.numAbs : ℚ) else (r.numAbs : ℚ)) / ((r.denPred + 1 : ℕ) : ℚ)

/-- The real value of a `RatFrac`. -/
noncomputable def RatFrac.toReal (r : RatFrac) : ℝ :=
  (r.toRat : ℝ)

/-- Embed a natural number as a `RatFrac` with denominator `1`. -/
def RatFrac.ofNat (n : ℕ) : RatFrac :=
  ⟨false, n, 0⟩

@[simp]
theorem RatFrac.toRat_ofNat (n : ℕ) : (RatFrac.ofNat n).toRat = (n : ℚ) := by
  simp [RatFrac.ofNat, RatFrac.toRat]

@[simp]
theorem RatFrac.toReal_ofNat (n : ℕ) : (RatFrac.ofNat n).toReal = (n : ℝ) := by
  simp [RatFrac.toReal]

/-- Equivalence `RatFrac ≃ (Bool × ℕ) × ℕ`. -/
def RatFrac.equivProd : RatFrac ≃ (Bool × ℕ) × ℕ where
  toFun r := ((r.signNeg, r.numAbs), r.denPred)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RatFrac :=
  Primcodable.ofEquiv ((Bool × ℕ) × ℕ) RatFrac.equivProd

theorem RatFrac.primrec_ofNonneg : Primrec₂ (fun a d : ℕ ↦ RatFrac.mk false a d) :=
  (Primrec.of_equiv_symm (e := RatFrac.equivProd) |>.comp
    (Primrec.pair (Primrec.pair (Primrec.const false) Primrec.fst) Primrec.snd))

theorem RatFrac.primrec_ofNat : Primrec RatFrac.ofNat :=
  RatFrac.primrec_ofNonneg.comp Primrec.id (Primrec.const 0)

/-! ### Theorem 1 (`thm:cra-undecidability`): PCP reduction for affine CRAs -/

/-- Concrete finite presentation of an affine CRA with equality-test output
(`thm:cra-undecidability`, `main.tex:327-364`). -/
@[ext]
structure AffineEqCRA where
  /-- Alphabet size `|Σ|`. -/
  alphSize : ℕ
  /-- Number of states minus one (`Q = Fin (numStatesPred + 1)`). -/
  numStatesPred : ℕ
  /-- Number of registers (`X = Fin numRegs`). -/
  numRegs : ℕ
  /-- Initial state index (taken modulo `numStatesPred + 1`). -/
  initState : ℕ
  /-- Initial register valuation list (missing entries default to `0`). -/
  initVal : List RatFrac
  /-- Deterministic state transitions `trans[q][a]`. -/
  trans : List (List ℕ)
  /-- Linear update matrices `mat[q][a][i][j]`. -/
  mat : List (List (List (List RatFrac)))
  /-- Additive update bias vectors `bias[q][a][i]`. -/
  bias : List (List (List RatFrac))
  /-- First register compared by the equality-test output. -/
  outReg₁ : ℕ
  /-- Second register compared by the equality-test output. -/
  outReg₂ : ℕ

/-- Tuple encoding of `AffineEqCRA` for `Primcodable`. -/
abbrev AffineEqCRATuple :=
  ((((ℕ × ℕ) × (ℕ × ℕ)) × (List RatFrac × List (List ℕ))) ×
    ((List (List (List (List RatFrac))) × List (List (List RatFrac))) × (ℕ × ℕ)))

/-- Equivalence between `AffineEqCRA` and its nested product type. -/
def AffineEqCRA.equivTuple : AffineEqCRA ≃ AffineEqCRATuple where
  toFun A :=
    ((((A.alphSize, A.numStatesPred), (A.numRegs, A.initState)), (A.initVal, A.trans)),
      ((A.mat, A.bias), (A.outReg₁, A.outReg₂)))
  invFun t :=
    ⟨t.1.1.1.1, t.1.1.1.2, t.1.1.2.1, t.1.1.2.2, t.1.2.1, t.1.2.2,
      t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable AffineEqCRA :=
  Primcodable.ofEquiv AffineEqCRATuple AffineEqCRA.equivTuple

private noncomputable def getFracReal (l : List RatFrac) (i : ℕ) : ℝ :=
  match l[i]? with
  | some r => r.toReal
  | none => 0

private def getNatMod (n : ℕ) (l : List ℕ) (i : ℕ) : Fin (n + 1) :=
  ⟨(l[i]?.getD 0) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Update matrix of an `AffineEqCRA` at state `q` and symbol `a`. -/
noncomputable def AffineEqCRA.updateMatrix (A : AffineEqCRA) (q : Fin (A.numStatesPred + 1))
    (a : Fin A.alphSize) : Matrix (Fin A.numRegs) (Fin A.numRegs) ℝ :=
  Matrix.of fun i j ↦
    getFracReal (((A.mat[q.1]?.getD [])[a.1]?.getD [])[i.1]?.getD []) j.1

/-- Update bias vector of an `AffineEqCRA` at state `q` and symbol `a`. -/
noncomputable def AffineEqCRA.updateBias (A : AffineEqCRA) (q : Fin (A.numStatesPred + 1))
    (a : Fin A.alphSize) : Fin A.numRegs → ℝ :=
  fun i ↦ getFracReal ((A.bias[q.1]?.getD [])[a.1]?.getD []) i.1

/-- Interpret a concrete `AffineEqCRA` as a real-valued `CRA`. -/
noncomputable def AffineEqCRA.toCRA (A : AffineEqCRA) :
    CRA (Fin A.alphSize) (Fin (A.numStatesPred + 1)) (Fin A.numRegs) where
  initState := ⟨A.initState % (A.numStatesPred + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  initVal i := getFracReal A.initVal i.1
  trans q a := getNatMod A.numStatesPred (A.trans[q.1]?.getD []) a.1
  update q a x := A.updateMatrix q a *ᵥ x + A.updateBias q a
  output _ x := by
    classical
    exact if (if h₁ : A.outReg₁ < A.numRegs then x ⟨A.outReg₁, h₁⟩ else 0) =
        (if h₂ : A.outReg₂ < A.numRegs then x ⟨A.outReg₂, h₂⟩ else 0)
      then 1 else 0

/-- Every `AffineEqCRA` defines a `CRA` with affine register updates. -/
theorem AffineEqCRA.toCRA_hasAffineUpdates (A : AffineEqCRA) : A.toCRA.HasAffineUpdates :=
  CRA.hasAffineUpdates_iff.mpr ⟨A.updateMatrix, A.updateBias, fun _ _ _ ↦ rfl⟩

/-- Map binary PCP symbols `Bool` to nonzero decimal digits `{1, 2} ⊆ {1, ..., 9}`. -/
def pcpDigit (b : Bool) : ℕ :=
  if b then 2 else 1

/-- Little-endian base-10 numeric value of a binary word using digits `{1, 2}`
(`main.tex:343-352`). -/
def pcpVal : List Bool → ℕ
  | [] => 0
  | b :: s => pcpDigit b + 10 * pcpVal s

theorem pcpVal_append (u v : List Bool) :
    pcpVal (u ++ v) = pcpVal u + 10 ^ u.length * pcpVal v := by
  induction u with
  | nil => simp [pcpVal]
  | cons b u ih =>
    simp only [List.cons_append, pcpVal, ih, List.length_cons, pow_succ]
    ring

theorem pcpVal_injective : Function.Injective pcpVal := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v' =>
      simp only [pcpVal] at hv
      have hd : 1 ≤ pcpDigit b := by cases b <;> decide
      omega
  | cons a u ih =>
    intro v hv
    cases v with
    | nil =>
      simp only [pcpVal] at hv
      have hd : 1 ≤ pcpDigit a := by cases a <;> decide
      omega
    | cons b v' =>
      simp only [pcpVal] at hv
      have ha : pcpDigit a = 1 ∨ pcpDigit a = 2 := by cases a <;> simp [pcpDigit]
      have hb : pcpDigit b = 1 ∨ pcpDigit b = 2 := by cases b <;> simp [pcpDigit]
      have hmod : pcpDigit a = pcpDigit b := by omega
      have hdiv : pcpVal u = pcpVal v' := by omega
      have hab : a = b := by cases a <;> cases b <;> simp [pcpDigit] at hmod <;> rfl
      rw [hab, ih hdiv]

/-- The `4 × 4` update matrix for a single PCP domino `d` (`main.tex:341-348`, Fig. 2). -/
def pcpDominoMatrix (d : Domino Bool) : List (List RatFrac) :=
  [ [RatFrac.ofNat 1, RatFrac.ofNat (pcpVal d.top), RatFrac.ofNat 0, RatFrac.ofNat 0],
    [RatFrac.ofNat 0, RatFrac.ofNat (10 ^ d.top.length), RatFrac.ofNat 0, RatFrac.ofNat 0],
    [RatFrac.ofNat 0, RatFrac.ofNat 0, RatFrac.ofNat 1, RatFrac.ofNat (pcpVal d.bottom)],
    [RatFrac.ofNat 0, RatFrac.ofNat 0, RatFrac.ofNat 0, RatFrac.ofNat (10 ^ d.bottom.length)] ]

/-- Reduction from binary PCP `List (Domino Bool)` to a single-state 4-register affine CRA
(`main.tex:335-364`, Fig. 2). Marked `@[expose]` so dependent `Fin (pcpToAffineEqCRA P).alphSize`
reduces directly to `Fin P.length` in public signatures. -/
@[expose] def pcpToAffineEqCRA (P : List (Domino Bool)) : AffineEqCRA where
  alphSize := P.length
  numStatesPred := 0
  numRegs := 4
  initState := 0
  initVal := [RatFrac.ofNat 0, RatFrac.ofNat 1, RatFrac.ofNat 0, RatFrac.ofNat 1]
  trans := [List.replicate P.length 0]
  mat := [P.map pcpDominoMatrix]
  bias := []
  outReg₁ := 0
  outReg₂ := 2

private theorem primrec_pcpVal : Primrec pcpVal := by
  have hfold : ∀ l : List Bool,
      pcpVal l = l.foldr (fun b acc ↦ pcpDigit b + 10 * acc) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp [pcpVal, ih]
  have hd : Primrec pcpDigit :=
    (Primrec.cond Primrec.id (Primrec.const 2) (Primrec.const 1)).of_eq fun b ↦ by
      cases b <;> rfl
  have hstep : Primrec (fun p : List Bool × (Bool × ℕ) ↦ pcpDigit p.2.1 + 10 * p.2.2) :=
    Primrec.nat_add.comp (hd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep.to₂).of_eq
    fun l ↦ (hfold l).symm

private theorem primrec_pcpDominoMatrix : Primrec pcpDominoMatrix := by
  have htop : Primrec (fun d : Domino Bool ↦ d.top) := Domino.primrec_top
  have hbot : Primrec (fun d : Domino Bool ↦ d.bottom) := Domino.primrec_bottom
  have h0 : Primrec (fun _ : Domino Bool ↦ RatFrac.ofNat 0) := Primrec.const (RatFrac.ofNat 0)
  have h1 : Primrec (fun _ : Domino Bool ↦ RatFrac.ofNat 1) := Primrec.const (RatFrac.ofNat 1)
  have hvalTop : Primrec (fun d : Domino Bool ↦ RatFrac.ofNat (pcpVal d.top)) :=
    RatFrac.primrec_ofNat.comp (primrec_pcpVal.comp htop)
  have hvalBot : Primrec (fun d : Domino Bool ↦ RatFrac.ofNat (pcpVal d.bottom)) :=
    RatFrac.primrec_ofNat.comp (primrec_pcpVal.comp hbot)
  have hpowTop : Primrec (fun d : Domino Bool ↦ RatFrac.ofNat (10 ^ d.top.length)) :=
    RatFrac.primrec_ofNat.comp (Primrec.nat_pow.comp (Primrec.const 10)
      (Primrec.list_length.comp htop))
  have hpowBot : Primrec (fun d : Domino Bool ↦ RatFrac.ofNat (10 ^ d.bottom.length)) :=
    RatFrac.primrec_ofNat.comp (Primrec.nat_pow.comp (Primrec.const 10)
      (Primrec.list_length.comp hbot))
  have mk4 {β : Type} [Primcodable β] {a b c e : Domino Bool → β}
      (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (he : Primrec e) :
      Primrec (fun d ↦ [a d, b d, c d, e d]) :=
    Primrec.list_cons.comp ha
      (Primrec.list_cons.comp hb
        (Primrec.list_cons.comp hc
          (Primrec.list_cons.comp he (Primrec.const []))))
  have r0 := mk4 h1 hvalTop h0 h0
  have r1 := mk4 h0 hpowTop h0 h0
  have r2 := mk4 h0 h0 h1 hvalBot
  have r3 := mk4 h0 h0 h0 hpowBot
  exact mk4 r0 r1 r2 r3

/-- The PCP-to-CRA reduction is primitive recursive. -/
theorem primrec_pcpToAffineEqCRA : Primrec pcpToAffineEqCRA := by
  have hlen : Primrec (fun P : List (Domino Bool) ↦ P.length) := Primrec.list_length
  have hrep : Primrec (fun P : List (Domino Bool) ↦ [List.replicate P.length 0]) :=
    Primrec.list_cons.comp (Primrec.list_replicate.comp hlen (Primrec.const 0)) (Primrec.const [])
  have hmat : Primrec (fun P : List (Domino Bool) ↦ [P.map pcpDominoMatrix]) :=
    Primrec.list_cons.comp
      (Primrec.list_map Primrec.id (primrec_pcpDominoMatrix.comp Primrec.snd))
      (Primrec.const [])
  have htuple : Primrec (fun P : List (Domino Bool) ↦
      AffineEqCRA.equivTuple (pcpToAffineEqCRA P)) :=
    Primrec.pair
      (Primrec.pair
        (Primrec.pair (Primrec.pair hlen (Primrec.const 0))
          (Primrec.pair (Primrec.const 4) (Primrec.const 0)))
        (Primrec.pair
          (Primrec.const [RatFrac.ofNat 0, RatFrac.ofNat 1, RatFrac.ofNat 0, RatFrac.ofNat 1])
          hrep))
      (Primrec.pair (Primrec.pair hmat (Primrec.const []))
        (Primrec.pair (Primrec.const 0) (Primrec.const 2)))
  exact ((Primrec.of_equiv_symm (e := AffineEqCRA.equivTuple)).comp htuple).of_eq fun _ ↦ rfl

/-- Direct CRA over `Fin P.length`, `Fin 1`, `Fin 4` definitionally equal to
`(pcpToAffineEqCRA P).toCRA`. -/
private noncomputable def pcpDirectCRA (P : List (Domino Bool)) :
    CRA (Fin P.length) (Fin 1) (Fin 4) :=
  (pcpToAffineEqCRA P).toCRA

private theorem pcpDirectCRA_update (P : List (Domino Bool)) (q : Fin 1) (a : Fin P.length)
    (x : Fin 4 → ℝ) :
    (pcpDirectCRA P).update q a x =
      ![x 0 + (pcpVal (P[a.1].top) : ℝ) * x 1,
        ((10 ^ (P[a.1].top).length : ℕ) : ℝ) * x 1,
        x 2 + (pcpVal (P[a.1].bottom) : ℝ) * x 3,
        ((10 ^ (P[a.1].bottom).length : ℕ) : ℝ) * x 3] := by
  have hq : q.1 = 0 := Subsingleton.elim q 0 ▸ rfl
  have hbias : ∀ i : Fin 4, (pcpToAffineEqCRA P).updateBias q a i = 0 := fun i ↦ by
    simp [AffineEqCRA.updateBias, pcpToAffineEqCRA, getFracReal]
  have hmat : ∀ i j : Fin 4, (pcpToAffineEqCRA P).updateMatrix q a i j =
      getFracReal ((pcpDominoMatrix P[a.1])[i.1]?.getD []) j.1 := fun i j ↦ by
    simp only [AffineEqCRA.updateMatrix, pcpToAffineEqCRA, hq, List.getElem?_cons_zero,
      Option.getD_some, List.getElem?_map, List.getElem?_eq_getElem a.2, Option.map_some]
    rfl
  ext i
  change ((pcpToAffineEqCRA P).updateMatrix q a *ᵥ x) i +
      (pcpToAffineEqCRA P).updateBias q a i = _
  rw [hbias i, add_zero]
  change (∑ j : Fin 4, (pcpToAffineEqCRA P).updateMatrix q a i j * x j) = _
  simp only [Fin.sum_univ_four, hmat, pcpDominoMatrix]
  fin_cases i <;> simp [getFracReal]

private theorem pcpDirectCRA_run (P : List (Domino Bool)) (w : List (Fin P.length)) :
    ((pcpDirectCRA P).run w).2 =
      ![(pcpVal (tops (w.map P.get)) : ℝ),
        ((10 ^ (tops (w.map P.get)).length : ℕ) : ℝ),
        (pcpVal (bottoms (w.map P.get)) : ℝ),
        ((10 ^ (bottoms (w.map P.get)).length : ℕ) : ℝ)] := by
  have hgen : ∀ (u v : List (Fin P.length)),
      ((pcpDirectCRA P).runFrom 0
        ![(pcpVal (tops (u.map P.get)) : ℝ),
          ((10 ^ (tops (u.map P.get)).length : ℕ) : ℝ),
          (pcpVal (bottoms (u.map P.get)) : ℝ),
          ((10 ^ (bottoms (u.map P.get)).length : ℕ) : ℝ)] v).2 =
        ![(pcpVal (tops ((u ++ v).map P.get)) : ℝ),
          ((10 ^ (tops ((u ++ v).map P.get)).length : ℕ) : ℝ),
          (pcpVal (bottoms ((u ++ v).map P.get)) : ℝ),
          ((10 ^ (bottoms ((u ++ v).map P.get)).length : ℕ) : ℝ)] := by
    intro u v
    induction v generalizing u with
    | nil => rw [CRA.runFrom_nil]; simp
    | cons a v ih =>
      rw [CRA.runFrom_cons]
      have htr : (pcpDirectCRA P).trans 0 a = 0 := Subsingleton.elim _ _
      rw [htr, pcpDirectCRA_update]
      have happ : (u ++ a :: v) = (u ++ [a]) ++ v := by simp
      rw [happ, ← ih (u ++ [a])]
      congr 2
      ext i
      have htops : tops ((u ++ [a]).map P.get) = tops (u.map P.get) ++ (P[a.1]).top := by
        simp [tops_append, tops_cons, tops_nil]
      have hbots : bottoms ((u ++ [a]).map P.get) = bottoms (u.map P.get) ++ (P[a.1]).bottom := by
        simp [bottoms_append, bottoms_cons, bottoms_nil]
      fin_cases i
      · rw [htops]; simp [pcpVal_append, Nat.cast_add, Nat.cast_mul, mul_comm]
      · rw [htops]; simp [List.length_append, pow_add, Nat.cast_mul, mul_comm]
      · rw [hbots]; simp [pcpVal_append, Nat.cast_add, Nat.cast_mul, mul_comm]
      · rw [hbots]; simp [List.length_append, pow_add, Nat.cast_mul, mul_comm]
  have hinit : (pcpDirectCRA P).initVal =
      ![(pcpVal (tops (([] : List (Fin P.length)).map P.get)) : ℝ),
        ((10 ^ (tops (([] : List (Fin P.length)).map P.get)).length : ℕ) : ℝ),
        (pcpVal (bottoms (([] : List (Fin P.length)).map P.get)) : ℝ),
        ((10 ^ (bottoms (([] : List (Fin P.length)).map P.get)).length : ℕ) : ℝ)] := by
    ext i
    change getFracReal [RatFrac.ofNat 0, RatFrac.ofNat 1, RatFrac.ofNat 0, RatFrac.ofNat 1] i.1 = _
    fin_cases i <;> simp [getFracReal, tops_nil, bottoms_nil, pcpVal]
  have hst : (pcpDirectCRA P).initState = 0 := Subsingleton.elim _ _
  rw [CRA.run_eq, hst, hinit]
  simpa using hgen [] w

private theorem pcpDirectCRA_semantics (P : List (Domino Bool)) (w : List (Fin P.length)) :
    (pcpDirectCRA P).semantics w =
      by classical exact if tops (w.map P.get) = bottoms (w.map P.get) then 1 else 0 := by
  classical
  rw [CRA.semantics_apply, pcpDirectCRA_run]
  change (if (if h₁ : 0 < 4 then
      (![(pcpVal (tops (w.map P.get)) : ℝ),
        ((10 ^ (tops (w.map P.get)).length : ℕ) : ℝ),
        (pcpVal (bottoms (w.map P.get)) : ℝ),
        ((10 ^ (bottoms (w.map P.get)).length : ℕ) : ℝ)] : Fin 4 → ℝ) ⟨0, h₁⟩ else 0) =
      (if h₂ : 2 < 4 then
      (![(pcpVal (tops (w.map P.get)) : ℝ),
        ((10 ^ (tops (w.map P.get)).length : ℕ) : ℝ),
        (pcpVal (bottoms (w.map P.get)) : ℝ),
        ((10 ^ (bottoms (w.map P.get)).length : ℕ) : ℝ)] : Fin 4 → ℝ) ⟨2, h₂⟩ else 0)
    then 1 else 0) = _
  have hiff : (pcpVal (tops (w.map P.get)) : ℝ) = (pcpVal (bottoms (w.map P.get)) : ℝ) ↔
      tops (w.map P.get) = bottoms (w.map P.get) := by
    rw [Nat.cast_inj]
    exact pcpVal_injective.eq_iff
  simp [hiff]

/-- Semantics of `pcpToAffineEqCRA P`: `1` on words where top and bottom concatenations agree,
`0` otherwise (`main.tex:353`). -/
theorem pcpToAffineEqCRA_semantics (P : List (Domino Bool)) (w : List (Fin P.length)) :
    (pcpToAffineEqCRA P).toCRA.semantics w =
      by classical exact if tops (w.map P.get) = bottoms (w.map P.get) then 1 else 0 :=
  pcpDirectCRA_semantics P w

private theorem tops_replicate_flatten (P : List (Domino Bool)) (w : List (Fin P.length))
    (h : tops (w.map P.get) = bottoms (w.map P.get)) (k : ℕ) :
    tops (((List.replicate k w).flatten).map P.get) =
      bottoms (((List.replicate k w).flatten).map P.get) := by
  induction k with
  | zero => simp [tops_nil, bottoms_nil]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, tops_append,
      bottoms_append, h, ih]

/-- The PCP-reduction CRA has finite total mass iff the PCP instance is unsolvable
(`main.tex:355-363`). -/
theorem isFiniteMass_pcpToAffineEqCRA_iff (P : List (Domino Bool)) :
    IsFiniteMass (pcpToAffineEqCRA P).toCRA.semantics ↔ ¬Solvable P := by
  classical
  change IsFiniteMass (pcpDirectCRA P).semantics ↔ ¬Solvable P
  rw [isFiniteMass_iff, solvable_iff_exists_indices]
  constructor
  · intro hfin ⟨w, hne, hmatch⟩
    have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hne
    let seq : ℕ → List (Fin P.length) := fun k ↦ (List.replicate (k + 1) w).flatten
    have hinj : Function.Injective seq := by
      intro k₁ k₂ hseq
      have hlen := congrArg List.length hseq
      simp only [seq, List.length_flatten, List.map_replicate, List.sum_replicate,
        smul_eq_mul] at hlen
      have := Nat.mul_right_cancel hlen_pos hlen
      omega
    have hsub : Summable (fun k ↦ (pcpDirectCRA P).semantics (seq k)) :=
      hfin.comp_injective hinj
    have hone : ∀ k, (pcpDirectCRA P).semantics (seq k) = 1 := fun k ↦ by
      rw [pcpDirectCRA_semantics]
      have hrep := tops_replicate_flatten P w hmatch (k + 1)
      simp only [seq, hrep, ↓reduceIte]
    have hlim := hsub.tendsto_atTop_zero
    simp_rw [hone] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  · intro hnosol
    have hdirac : (pcpDirectCRA P).semantics = dirac [] := by
      funext w
      rw [pcpDirectCRA_semantics]
      cases w with
      | nil => simp [tops_nil, bottoms_nil, dirac_self]
      | cons a w' =>
        have hne : a :: w' ≠ [] := List.cons_ne_nil a w'
        have hnm : tops ((a :: w').map P.get) ≠ bottoms ((a :: w').map P.get) :=
          fun hm ↦ hnosol ⟨a :: w', hne, hm⟩
        simp only [hnm, ↓reduceIte, dirac_of_ne hne]
    rw [hdirac]
    exact (dirac_isStochastic []).summable

/-- The PCP-reduction CRA defines a stochastic language iff the PCP instance is unsolvable. -/
theorem isStochastic_pcpToAffineEqCRA_iff (P : List (Domino Bool)) :
    IsStochastic (pcpToAffineEqCRA P).toCRA.semantics ↔ ¬Solvable P := by
  constructor
  · intro hst
    exact (isFiniteMass_pcpToAffineEqCRA_iff P).mp (isFiniteMass_iff.mpr hst.summable)
  · intro hnosol
    classical
    change IsStochastic (pcpDirectCRA P).semantics
    have hdirac : (pcpDirectCRA P).semantics = dirac [] := by
      funext w
      rw [pcpDirectCRA_semantics]
      cases w with
      | nil => simp [tops_nil, bottoms_nil, dirac_self]
      | cons a w' =>
        have hne : a :: w' ≠ [] := List.cons_ne_nil a w'
        have hnm : tops ((a :: w').map P.get) ≠ bottoms ((a :: w').map P.get) :=
          fun hm ↦ hnosol ((solvable_iff_exists_indices P).mpr ⟨a :: w', hne, hm⟩)
        simp only [hnm, ↓reduceIte, dirac_of_ne hne]
    rw [hdirac]
    exact dirac_isStochastic []

/-- **Theorem 1** (`thm:cra-undecidability`, `main.tex:327-330`): given a CRA with affine register
updates, it is undecidable whether its total mass converges (`IsFiniteMass`). -/
theorem cra_convergence_undecidable :
    ¬ComputablePred (fun A : AffineEqCRA ↦ IsFiniteMass A.toCRA.semantics) := by
  intro hcomp
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀
      (fun A : AffineEqCRA ↦ ¬IsFiniteMass A.toCRA.semantics) := by
    refine ⟨pcpToAffineEqCRA, primrec_pcpToAffineEqCRA.to_comp, fun P ↦ ?_⟩
    dsimp only
    rw [isFiniteMass_pcpToAffineEqCRA_iff, not_not]
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcomp.not)

/-- Corollary of Theorem 1 (`prob:stochasticity`, `main.tex:322-364`): deciding whether an affine
CRA defines a stochastic language is undecidable. -/
theorem cra_stochasticity_undecidable :
    ¬ComputablePred (fun A : AffineEqCRA ↦ IsStochastic A.toCRA.semantics) := by
  intro hcomp
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀
      (fun A : AffineEqCRA ↦ ¬IsStochastic A.toCRA.semantics) := by
    refine ⟨pcpToAffineEqCRA, primrec_pcpToAffineEqCRA.to_comp, fun P ↦ ?_⟩
    dsimp only
    rw [isStochastic_pcpToAffineEqCRA_iff, not_not]
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcomp.not)

/-! ### Theorem 2 (`thm:poly-cra-undecidability`): Dynamical series convergence -/

/-- Exact convergence criterion from the proof of `thm:poly-cra-undecidability`
(`main.tex:406-411`): for `g(x) = ∑ i, (x i - q i) ^ 2`, if `p^[n] x₀` either hits and stays at
`q` or remains at squared distance `≥ 1` from `q`, then `∑ g(p^[n] x₀)` converges iff `p^[n] x₀`
eventually equals `q`. -/
theorem summable_sq_dist_iff_eventually_eq {d : ℕ} (p : (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ q : Fin d → ℝ)
    (hsep : (∃ N, ∀ n ≥ N, p^[n] x₀ = q) ∨ (∀ n, 1 ≤ ∑ i : Fin d, (p^[n] x₀ i - q i) ^ 2)) :
    Summable (fun n ↦ ∑ i : Fin d, (p^[n] x₀ i - q i) ^ 2) ↔
      ∃ N, ∀ n ≥ N, p^[n] x₀ = q := by
  constructor
  · intro hsum
    rcases hsep with hhit | hfar
    · exact hhit
    · exfalso
      have hlim := hsum.tendsto_atTop_zero
      have hge : ∀ᶠ n in Filter.atTop, (1 : ℝ) ≤ ∑ i : Fin d, (p^[n] x₀ i - q i) ^ 2 :=
        Filter.Eventually.of_forall hfar
      have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hge
      linarith
  · rintro ⟨N, hN⟩
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
    have hge : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
    simp [hN n hge]

/-- A `Nat.Partrec.Code` `c` is a dyadic rational Cauchy code for `x : ℝ` if on every precision
`m : ℕ` it halts with a `RatFrac` code whose real value lies within `2⁻ᵐ` of `x`. -/
def IsCauchyCode (c : Nat.Partrec.Code) (x : ℝ) : Prop :=
  ∀ m : ℕ, ∃ r : RatFrac, Encodable.encode r ∈ c.eval m ∧ |r.toReal - x| ≤ (2 : ℝ)⁻¹ ^ m

private def haltFind (e : Nat.Partrec.Code) : ℕ → Option ℕ
  | 0 => if (Nat.Partrec.Code.evaln 0 e 0).isSome then some 0 else none
  | m + 1 =>
    match haltFind e m with
    | some k => some k
    | none => if (Nat.Partrec.Code.evaln (m + 1) e 0).isSome then some (m + 1) else none

private theorem haltFind_eq_find? (e : Nat.Partrec.Code) (m : ℕ) :
    haltFind e m =
      (List.range (m + 1)).find? (fun k ↦ (Nat.Partrec.Code.evaln k e 0).isSome) := by
  induction m with
  | zero => simp [haltFind, List.range_succ]
  | succ m ih =>
    rw [List.range_succ, List.find?_append, ← ih]
    rw [haltFind]
    cases haltFind e m with
    | some k => simp
    | none => simp

private def haltApproxRat (e : Nat.Partrec.Code) (m : ℕ) : RatFrac :=
  match haltFind e m with
  | some k => ⟨false, 2 ^ k - 1, 2 ^ k - 1⟩
  | none => RatFrac.ofNat 1

private theorem haltApproxRat_toReal_some (k : ℕ) :
    (⟨false, 2 ^ k - 1, 2 ^ k - 1⟩ : RatFrac).toReal = 1 - (2 : ℝ)⁻¹ ^ k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hsub : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpow : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  simp only [RatFrac.toReal, RatFrac.toRat, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_add_cancel hpos, Rat.cast_div, Rat.cast_natCast, hsub, hpow, inv_pow]
  field_simp [h2ne]

private theorem primrec₂_haltApproxRat : Primrec₂ haltApproxRat := by
  have hbase : Primrec (fun e : Nat.Partrec.Code ↦
      if (Nat.Partrec.Code.evaln 0 e 0).isSome = true then some 0 else (none : Option ℕ)) := by
    have hp : PrimrecPred (fun e : Nat.Partrec.Code ↦
        (Nat.Partrec.Code.evaln 0 e 0).isSome = true) :=
      Primrec.eq.comp
        (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair (Primrec.const 0) Primrec.id) (Primrec.const 0))))
        (Primrec.const true)
    exact Primrec.ite hp (Primrec.const (some 0)) (Primrec.const none)
  have hstep : Primrec₂ (fun (e : Nat.Partrec.Code) (p : ℕ × Option ℕ) ↦
      Option.casesOn (motive := fun _ ↦ Option ℕ) p.2
        (if (Nat.Partrec.Code.evaln (p.1 + 1) e 0).isSome = true then some (p.1 + 1) else none)
        some) := by
    have hcond : PrimrecPred (fun q : Nat.Partrec.Code × (ℕ × Option ℕ) ↦
        (Nat.Partrec.Code.evaln (q.2.1 + 1) q.1 0).isSome = true) :=
      Primrec.eq.comp
        (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
            Primrec.fst) (Primrec.const 0))))
        (Primrec.const true)
    have hnone : Primrec (fun q : Nat.Partrec.Code × (ℕ × Option ℕ) ↦
        if (Nat.Partrec.Code.evaln (q.2.1 + 1) q.1 0).isSome = true
        then some (q.2.1 + 1) else (none : Option ℕ)) :=
      Primrec.ite hcond
        (Primrec.option_some.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const none)
    have hsome : Primrec₂ (fun (_ : Nat.Partrec.Code × (ℕ × Option ℕ)) (k : ℕ) ↦ some k) :=
      (Primrec.option_some.comp Primrec.snd).to₂
    exact (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) hnone hsome).to₂
  have hfind : Primrec₂ haltFind :=
    Primrec.of_eq (Primrec.nat_rec hbase hstep) fun ⟨e, m⟩ ↦ by
      dsimp only
      induction m with
      | zero => rfl
      | succ m ih =>
        change Option.casesOn (motive := fun _ ↦ Option ℕ) (Nat.rec _ _ m)
          (if (Nat.Partrec.Code.evaln (m + 1) e 0).isSome = true then some (m + 1) else none)
          some = haltFind e (m + 1)
        rw [ih, haltFind]
        cases haltFind e m <;> rfl
  have hpow : Primrec (fun k : ℕ ↦ 2 ^ k - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  have hsome_rat : Primrec₂ (fun (_ : Nat.Partrec.Code × ℕ) (k : ℕ) ↦
      RatFrac.mk false (2 ^ k - 1) (2 ^ k - 1)) :=
    (RatFrac.primrec_ofNonneg.comp (hpow.comp Primrec.snd) (hpow.comp Primrec.snd)).to₂
  exact (Primrec.option_casesOn hfind (Primrec.const (RatFrac.ofNat 1)) hsome_rat).of_eq
    fun ⟨e, m⟩ ↦ by
      dsimp only
      unfold haltApproxRat
      cases haltFind e m <;> rfl

/-- **Theorem 2** (`thm:poly-cra-undecidability`, `main.tex:387-395`, computable-real formulation):
even for the fixed polynomials `p(x) = x²` and `g(x) = x²`, no computable predicate decides
convergence of `∑_{n=0}^∞ g(p^[n](x₀))` from a dyadic rational Cauchy code for `x₀ ∈ ℝ`. -/
theorem polySeries_undecidable_computableReal :
    let p : ℝ → ℝ := fun x ↦ x ^ 2
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    ¬∃ D : Nat.Partrec.Code → Prop, ComputablePred D ∧
      ∀ (c : Nat.Partrec.Code) (x : ℝ), IsCauchyCode c x →
        (D c ↔ Summable (fun n ↦ g (p^[n] x))) := by
  classical
  intro p g
  rintro ⟨D, hD, hspec⟩
  have hcomp_enc : Computable (fun p : ℕ × ℕ ↦
      Encodable.encode (haltApproxRat (Denumerable.ofNat Nat.Partrec.Code p.1) p.2)) :=
    ((Primrec.encode.comp₂ primrec₂_haltApproxRat).comp
      ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst) Primrec.snd).to_comp
  obtain ⟨c_all, hc_all⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (hcomp_enc.comp Computable.unpair).partrec)
  have hreduce : Computable (fun e : Nat.Partrec.Code ↦
      c_all.curry (Encodable.encode e)) :=
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c_all) Primrec.encode).to_comp
  have heval_red : ∀ (e : Nat.Partrec.Code) (m : ℕ),
      Encodable.encode (haltApproxRat e m) ∈ (c_all.curry (Encodable.encode e)).eval m := by
    intro e m
    rw [Nat.Partrec.Code.eval_curry, hc_all]
    change Encodable.encode (haltApproxRat e m) ∈
      Part.some (Encodable.encode (haltApproxRat
        (Denumerable.ofNat Nat.Partrec.Code (Nat.unpair (Nat.pair (Encodable.encode e) m)).1)
        (Nat.unpair (Nat.pair (Encodable.encode e) m)).2))
    rw [Nat.unpair_pair, Denumerable.ofNat_encode]
    exact Part.mem_some _
  have hiff : ∀ e : Nat.Partrec.Code, (e.eval 0).Dom ↔ D (c_all.curry (Encodable.encode e)) := by
    intro e
    by_cases hdom : (e.eval 0).Dom
    · have hex : ∃ k, (Nat.Partrec.Code.evaln k e 0).isSome := by
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
        exact ⟨k, Option.isSome_iff_exists.mpr ⟨y, Option.mem_def.mp hk⟩⟩
      let N := Nat.find hex
      have hN : (Nat.Partrec.Code.evaln N e 0).isSome := Nat.find_spec hex
      have hN_min : ∀ k < N, ¬(Nat.Partrec.Code.evaln k e 0).isSome :=
        fun k hk ↦ Nat.find_min hex hk
      let x : ℝ := 1 - (2 : ℝ)⁻¹ ^ N
      have hcode : IsCauchyCode (c_all.curry (Encodable.encode e)) x := by
        intro m
        refine ⟨haltApproxRat e m, heval_red e m, ?_⟩
        by_cases hNm : N ≤ m
        · have hfind_eq : haltFind e m = some N := by
            rw [haltFind_eq_find?, List.find?_eq_some_iff_append]
            refine ⟨hN, List.range N, List.range' (N + 1) (m - N), ?_, ?_⟩
            · have hcons : N :: List.range' (N + 1) (m - N) =
                  List.range' N (m - N + 1) := by
                rw [List.range'_succ]
              have hlen : m + 1 = N + (m - N + 1) := by omega
              have happ := (List.range'_append (s := 0) (m := N) (n := m - N + 1) (step := 1)).symm
              simp only [one_mul, Nat.zero_add] at happ
              rw [hcons, List.range_eq_range', List.range_eq_range', hlen]
              exact happ
            · intro k hk
              rw [List.mem_range] at hk
              rw [Bool.not_eq_true', Bool.eq_false_iff]
              exact hN_min k hk
          simp only [haltApproxRat, hfind_eq, haltApproxRat_toReal_some, x, sub_self, abs_zero]
          positivity
        · have hfind_none : haltFind e m = none := by
            rw [haltFind_eq_find?, List.find?_eq_none]
            intro k hk
            rw [List.mem_range] at hk
            exact hN_min k (by omega)
          have h2pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
          have hdiff : (haltApproxRat e m).toReal - x = (2 : ℝ)⁻¹ ^ N := by
            simp only [haltApproxRat, hfind_none, RatFrac.toReal_ofNat, Nat.cast_one, x]
            ring
          rw [hdiff, abs_of_nonneg h2pos]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hiter : ∀ n, p^[n] x = x ^ (2 ^ n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          change (x ^ (2 ^ n)) ^ 2 = x ^ (2 ^ (n + 1))
          rw [← pow_mul, pow_succ]
      have hx0 : 0 ≤ x := by
        dsimp only [x]
        have hle : (2 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      have hx1 : x < 1 := by
        dsimp only [x]
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
        linarith
      have hsum : Summable (fun n ↦ g (p^[n] x)) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
          (summable_geometric_of_lt_one hx0 hx1)
        change (p^[n] x) ^ 2 ≤ x ^ n
        rw [hiter n, ← pow_mul]
        have hle : n ≤ 2 ^ n * 2 := by
          have := Nat.lt_two_pow_self (n := n)
          omega
        exact pow_le_pow_of_le_one hx0 hx1.le hle
      exact ⟨fun _ ↦ (hspec _ x hcode).mpr hsum, fun _ ↦ hdom⟩
    · have hnone : ∀ k, ¬(Nat.Partrec.Code.evaln k e 0).isSome := by
        intro k hk
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
        exact hdom (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)
      have hcode : IsCauchyCode (c_all.curry (Encodable.encode e)) 1 := by
        intro m
        refine ⟨haltApproxRat e m, heval_red e m, ?_⟩
        have hfind_none : haltFind e m = none := by
          rw [haltFind_eq_find?, List.find?_eq_none]
          intro k _
          exact hnone k
        simp only [haltApproxRat, hfind_none, RatFrac.toReal_ofNat, Nat.cast_one, sub_self,
          abs_zero]
        positivity
      have hiter : ∀ n, p^[n] (1 : ℝ) = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih]; change (1 : ℝ) ^ 2 = 1; norm_num
      have hnsum : ¬Summable (fun n ↦ g (p^[n] (1 : ℝ))) := by
        intro h
        have hlim := h.tendsto_atTop_zero
        have hone : ∀ n, g (p^[n] (1 : ℝ)) = 1 := fun n ↦ by
          change (p^[n] (1 : ℝ)) ^ 2 = 1; rw [hiter n]; norm_num
        simp_rw [hone] at hlim
        exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
      exact ⟨fun hd ↦ (hdom hd).elim, fun hD' ↦ (hnsum ((hspec _ 1 hcode).mp hD')).elim⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨_, hreduce, hiff⟩ hD)

/-! ### Rational-vector piecewise-affine simulation of `TM0` (`main.tex:397-412`) -/

section TM0PiecewiseAffine

open Turing Turing.TM0 Turing.TM0.Universal

/-- Tape alphabet of the universal `TM0` machine `M₀'`. -/
abbrev UΓ := TM2to1.Γ' PartrecToTM2.K' fun _ ↦ PartrecToTM2.Γ'

/-- Finite state set of the universal `TM0` machine `M₀'`. -/
noncomputable abbrev UQ := (S₀ : Set (TM1to0.Λ' M₁))

private noncomputable def symEquiv : UΓ ≃ Fin (Fintype.card UΓ) := by
  classical
  let e0 := Fintype.equivFin UΓ
  have hpos : 0 < Fintype.card UΓ := Fintype.card_pos
  exact e0.trans (Equiv.swap (e0 default) ⟨0, hpos⟩)

private theorem symEquiv_default : (symEquiv default).1 = 0 := by
  have h : symEquiv default = ⟨0, Fintype.card_pos⟩ := by
    unfold symEquiv
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  rw [h]

private noncomputable def symCode (a : UΓ) : ℕ :=
  (symEquiv a).1

private theorem symCode_default : symCode default = 0 :=
  symEquiv_default

private theorem symCode_lt (a : UΓ) : symCode a < Fintype.card UΓ :=
  (symEquiv a).2

private noncomputable def stateEquiv : UQ ≃ Fin (Fintype.card UQ) := by
  classical exact Fintype.equivFin UQ

private noncomputable def stateCode (q : UQ) : ℕ :=
  (stateEquiv q).1

/-- Base `B = 2 * |UΓ|` for encoding half-tapes as rational numbers in `[0, 1)`. -/
def tapeBase : ℕ :=
  2 * Fintype.card UΓ

private theorem tapeBase_pos : 0 < tapeBase := by
  have : 0 < Fintype.card UΓ := Fintype.card_pos
  unfold tapeBase; omega

private noncomputable def encListRat : List UΓ → ℚ
  | [] => 0
  | a :: l => ((symCode a : ℚ) + encListRat l) / (tapeBase : ℚ)

private theorem encListRat_nil : encListRat [] = 0 := rfl

private theorem encListRat_cons (a : UΓ) (l : List UΓ) :
    encListRat (a :: l) = ((symCode a : ℚ) + encListRat l) / (tapeBase : ℚ) := rfl

private theorem encListRat_replicate_default (i : ℕ) :
    encListRat (List.replicate i (default : UΓ)) = 0 := by
  induction i with
  | zero => exact encListRat_nil
  | succ i ih =>
    rw [List.replicate_succ, encListRat_cons, symCode_default, ih, Nat.cast_zero, add_zero,
      zero_div]

private theorem encListRat_append_replicate_default (l : List UΓ) (i : ℕ) :
    encListRat (l ++ List.replicate i (default : UΓ)) = encListRat l := by
  induction l with
  | nil =>
    rw [List.nil_append, encListRat_nil]
    exact encListRat_replicate_default i
  | cons a l ih =>
    rw [List.cons_append, encListRat_cons, encListRat_cons, ih]

private theorem encListRat_bounds (l : List UΓ) :
    0 ≤ encListRat l ∧ encListRat l < 1 := by
  induction l with
  | nil =>
    rw [encListRat_nil]
    exact ⟨le_rfl, zero_lt_one⟩
  | cons a l ih =>
    have hB : (0 : ℚ) < (tapeBase : ℚ) := Nat.cast_pos.mpr tapeBase_pos
    have ha : (symCode a : ℚ) + 1 ≤ (Fintype.card UΓ : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt (symCode_lt a)
    have hBval : (tapeBase : ℚ) = 2 * (Fintype.card UΓ : ℚ) := by
      unfold tapeBase; push_cast; rfl
    have hcard : (1 : ℚ) ≤ (Fintype.card UΓ : ℚ) := by
      exact_mod_cast Fintype.card_pos (α := UΓ)
    rw [encListRat_cons]
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ih.1) hB.le, ?_⟩
    rw [div_lt_one hB]
    linarith

/-- Rational encoding of a `ListBlank UΓ` half-tape into `[0, 1) ∩ ℚ`. -/
noncomputable def encTape (l : ListBlank UΓ) : ℚ :=
  l.liftOn encListRat (by
    rintro a _ ⟨i, rfl⟩
    exact (encListRat_append_replicate_default a i).symm)

private theorem encTape_mk (l : List UΓ) : encTape (ListBlank.mk l) = encListRat l := rfl

private theorem encTape_cons (a : UΓ) (l : ListBlank UΓ) :
    encTape (l.cons a) = ((symCode a : ℚ) + encTape l) / (tapeBase : ℚ) := by
  refine ListBlank.induction_on l fun s ↦ ?_
  rw [ListBlank.cons_mk, encTape_mk, encTape_mk, encListRat_cons]

private theorem encTape_bounds (l : ListBlank UΓ) : 0 ≤ encTape l ∧ encTape l < 1 :=
  ListBlank.induction_on l fun s ↦ encListRat_bounds s

private theorem encTape_head_floor (l : ListBlank UΓ) :
    ⌊(tapeBase : ℝ) * (encTape l : ℝ)⌋ = (symCode l.head : ℤ) := by
  have hcons := encTape_cons l.head l.tail
  rw [ListBlank.cons_head_tail] at hcons
  have hBne : (tapeBase : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr tapeBase_pos.ne'
  have hq : (tapeBase : ℚ) * encTape l = (symCode l.head : ℚ) + encTape l.tail := by
    rw [hcons, mul_div_cancel₀ _ hBne]
  have hmul : (tapeBase : ℝ) * (encTape l : ℝ) =
      (symCode l.head : ℝ) + (encTape l.tail : ℝ) := by exact_mod_cast hq
  rw [hmul, Int.floor_eq_iff]
  have hb := encTape_bounds l.tail
  have hb0 : (0 : ℝ) ≤ (encTape l.tail : ℝ) := by exact_mod_cast hb.1
  have hb1 : (encTape l.tail : ℝ) < 1 := by exact_mod_cast hb.2
  rw [Int.cast_natCast]
  constructor <;> linarith

private theorem encTape_tail_eq (l : ListBlank UΓ) :
    (encTape l.tail : ℝ) = (tapeBase : ℝ) * (encTape l : ℝ) - (symCode l.head : ℝ) := by
  have hcons := encTape_cons l.head l.tail
  rw [ListBlank.cons_head_tail] at hcons
  have hBne : (tapeBase : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr tapeBase_pos.ne'
  have hq : (tapeBase : ℚ) * encTape l = (symCode l.head : ℚ) + encTape l.tail := by
    rw [hcons, mul_div_cancel₀ _ hBne]
  have hr : (tapeBase : ℝ) * (encTape l : ℝ) =
      (symCode l.head : ℝ) + (encTape l.tail : ℝ) := by exact_mod_cast hq
  linarith

/-- Encode a `TM0` configuration of `M₀'` as a 4D rational vector `(q, head, L, R)`. -/
noncomputable def encCfg (c : Cfg UΓ UQ) : Fin 4 → ℝ :=
  ![(stateCode c.q : ℝ), (symCode c.Tape.head : ℝ),
    (encTape c.Tape.left : ℝ), (encTape c.Tape.right : ℝ)]

/-- Fixed rational halting point `q_halt = (-1, 0, 0, 0) ∈ ℚ⁴`. -/
def tm0HaltVec : Fin 4 → ℝ :=
  ![-1, 0, 0, 0]

/-- A single affine branch `(A, b)` on `ℝ⁴`, used to build finite-branch piecewise-affine maps. -/
@[ext]
structure AffineBranch4 where
  /-- Rational linear matrix `A ∈ ℚ^{4×4}`. -/
  mat : Matrix (Fin 4) (Fin 4) ℚ
  /-- Rational bias vector `b ∈ ℚ⁴`. -/
  bias : Fin 4 → ℚ

/-- Evaluate a rational affine branch on `x : Fin 4 → ℝ`. -/
noncomputable def AffineBranch4.eval (br : AffineBranch4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (br.mat.map (algebraMap ℚ ℝ)) *ᵥ x + fun i ↦ (br.bias i : ℝ)

/-- Index of the finite partition cell for `(x 0, x 1, x 2, x 3) ∈ ℝ⁴` (halted cell `none` when
`x 0 < 0` or out of range; active cell `some (q, a, cL, cR)` otherwise). -/
noncomputable def tm0Cell (x : Fin 4 → ℝ) : Option (UQ × UΓ × UΓ × UΓ) :=
  let qi := ⌊x 0⌋
  let ai := ⌊x 1⌋
  let li := ⌊(tapeBase : ℝ) * x 2⌋
  let ri := ⌊(tapeBase : ℝ) * x 3⌋
  if h : 0 ≤ qi ∧ qi < Fintype.card UQ ∧ 0 ≤ ai ∧ ai < Fintype.card UΓ ∧
      0 ≤ li ∧ li < Fintype.card UΓ ∧ 0 ≤ ri ∧ ri < Fintype.card UΓ then
    some (stateEquiv.symm ⟨qi.toNat, by omega⟩,
          symEquiv.symm ⟨ai.toNat, by omega⟩,
          symEquiv.symm ⟨li.toNat, by omega⟩,
          symEquiv.symm ⟨ri.toNat, by omega⟩)
  else
    none

private def diag23 (d₂ d₃ : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    if i = 2 ∧ j = 2 then d₂ else if i = 3 ∧ j = 3 then d₃ else 0

private theorem eval_diag23 (d₂ d₃ : ℚ) (b : Fin 4 → ℚ) (x : Fin 4 → ℝ) :
    (AffineBranch4.mk (diag23 d₂ d₃) b).eval x =
      ![(b 0 : ℝ), (b 1 : ℝ), (d₂ : ℝ) * x 2 + (b 2 : ℝ), (d₃ : ℝ) * x 3 + (b 3 : ℝ)] := by
  ext i
  simp only [AffineBranch4.eval, diag23, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.map_apply, Matrix.of_apply]
  fin_cases i <;> simp

/-- The rational affine branch corresponding to a partition cell of `M₀'`. -/
noncomputable def tm0Branch : Option (UQ × UΓ × UΓ × UΓ) → AffineBranch4
  | none => ⟨0, ![-1, 0, 0, 0]⟩
  | some (q, a, cL, cR) =>
    match M₀' q a with
    | none => ⟨0, ![-1, 0, 0, 0]⟩
    | some (q', Stmt.write b) =>
      ⟨diag23 1 1, ![(stateCode q' : ℚ), (symCode b : ℚ), 0, 0]⟩
    | some (q', Stmt.move Dir.left) =>
      ⟨diag23 (tapeBase : ℚ) ((tapeBase : ℚ))⁻¹,
        ![(stateCode q' : ℚ), (symCode cL : ℚ), -(symCode cL : ℚ),
          (symCode a : ℚ) / (tapeBase : ℚ)]⟩
    | some (q', Stmt.move Dir.right) =>
      ⟨diag23 ((tapeBase : ℚ))⁻¹ (tapeBase : ℚ),
        ![(stateCode q' : ℚ), (symCode cR : ℚ),
          (symCode a : ℚ) / (tapeBase : ℚ), -(symCode cR : ℚ)]⟩

/-- Fixed finite-branch rational piecewise-affine map `P : ℝ⁴ → ℝ⁴` simulating `M₀'`. -/
noncomputable def tm0PiecewiseAffine (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (tm0Branch (tm0Cell x)).eval x

private theorem tm0Cell_halt : tm0Cell tm0HaltVec = none := by
  unfold tm0Cell
  have hneg : ¬(0 ≤ ⌊tm0HaltVec 0⌋) := by
    change ¬(0 ≤ ⌊(-1 : ℝ)⌋)
    norm_num
  exact dite_eq_right_iff.mpr fun h ↦ (hneg h.1).elim

private theorem tm0PiecewiseAffine_halt : tm0PiecewiseAffine tm0HaltVec = tm0HaltVec := by
  rw [tm0PiecewiseAffine, tm0Cell_halt, tm0Branch]
  ext i
  fin_cases i <;> simp [AffineBranch4.eval, tm0HaltVec]

private theorem tm0Cell_encCfg (c : Cfg UΓ UQ) :
    tm0Cell (encCfg c) = some (c.q, c.Tape.head, c.Tape.left.head, c.Tape.right.head) := by
  have hq : ⌊(encCfg c) 0⌋ = (stateCode c.q : ℤ) := by
    change ⌊(stateCode c.q : ℝ)⌋ = (stateCode c.q : ℤ)
    rw [Int.floor_natCast]
  have ha : ⌊(encCfg c) 1⌋ = (symCode c.Tape.head : ℤ) := by
    change ⌊(symCode c.Tape.head : ℝ)⌋ = (symCode c.Tape.head : ℤ)
    rw [Int.floor_natCast]
  have hl : ⌊(tapeBase : ℝ) * (encCfg c) 2⌋ = (symCode c.Tape.left.head : ℤ) :=
    encTape_head_floor c.Tape.left
  have hr : ⌊(tapeBase : ℝ) * (encCfg c) 3⌋ = (symCode c.Tape.right.head : ℤ) :=
    encTape_head_floor c.Tape.right
  have hcond : 0 ≤ ⌊encCfg c 0⌋ ∧ ⌊encCfg c 0⌋ < Fintype.card UQ ∧
      0 ≤ ⌊encCfg c 1⌋ ∧ ⌊encCfg c 1⌋ < Fintype.card UΓ ∧
      0 ≤ ⌊(tapeBase : ℝ) * encCfg c 2⌋ ∧ ⌊(tapeBase : ℝ) * encCfg c 2⌋ < Fintype.card UΓ ∧
      0 ≤ ⌊(tapeBase : ℝ) * encCfg c 3⌋ ∧ ⌊(tapeBase : ℝ) * encCfg c 3⌋ < Fintype.card UΓ := by
    rw [hq, ha, hl, hr]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (stateEquiv c.q).2,
      Int.natCast_nonneg _, by exact_mod_cast symCode_lt _,
      Int.natCast_nonneg _, by exact_mod_cast symCode_lt _,
      Int.natCast_nonneg _, by exact_mod_cast symCode_lt _⟩
  have hcell : tm0Cell (encCfg c) =
      some (stateEquiv.symm ⟨⌊encCfg c 0⌋.toNat, Int.toNat_lt hcond.1 |>.mpr hcond.2.1⟩,
        symEquiv.symm ⟨⌊encCfg c 1⌋.toNat, Int.toNat_lt hcond.2.2.1 |>.mpr hcond.2.2.2.1⟩,
        symEquiv.symm ⟨⌊(tapeBase : ℝ) * encCfg c 2⌋.toNat,
          Int.toNat_lt hcond.2.2.2.2.1 |>.mpr hcond.2.2.2.2.2.1⟩,
        symEquiv.symm ⟨⌊(tapeBase : ℝ) * encCfg c 3⌋.toNat,
          Int.toNat_lt hcond.2.2.2.2.2.2.1 |>.mpr hcond.2.2.2.2.2.2.2⟩) := by
    unfold tm0Cell
    extract_lets qi ai li ri
    split_ifs with h
    · rfl
    · exact (h hcond).elim
  rw [hcell]
  congr 1
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply stateEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [hq, Int.toNat_natCast, stateCode]
  · apply symEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [ha, Int.toNat_natCast, symCode]
  · apply symEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [hl, Int.toNat_natCast, symCode]
  · apply symEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [hr, Int.toNat_natCast, symCode]

private theorem tm0PiecewiseAffine_encCfg (c : Cfg UΓ UQ) :
    tm0PiecewiseAffine (encCfg c) =
      match step M₀' c with
      | some c' => encCfg c'
      | none => tm0HaltVec := by
  rw [tm0PiecewiseAffine, tm0Cell_encCfg, tm0Branch, step]
  rcases c with ⟨q, ⟨a, L, R⟩⟩
  cases hM : M₀' q a with
  | none =>
    simp only [Option.map_none]
    ext i; fin_cases i <;> simp [AffineBranch4.eval, tm0HaltVec]
  | some p =>
    rcases p with ⟨q', st⟩
    cases st with
    | write b =>
      simp only [Option.map_some, Tape.write]
      rw [eval_diag23]
      ext i
      fin_cases i
      · change ((stateCode q' : ℚ) : ℝ) = (stateCode q' : ℝ); rw [Rat.cast_natCast]
      · change ((symCode b : ℚ) : ℝ) = (symCode b : ℝ); rw [Rat.cast_natCast]
      · change ((1 : ℚ) : ℝ) * (encTape L : ℝ) + ((0 : ℚ) : ℝ) = (encTape L : ℝ)
        rw [Rat.cast_one, Rat.cast_zero, one_mul, add_zero]
      · change ((1 : ℚ) : ℝ) * (encTape R : ℝ) + ((0 : ℚ) : ℝ) = (encTape R : ℝ)
        rw [Rat.cast_one, Rat.cast_zero, one_mul, add_zero]
    | move d =>
      cases d with
      | left =>
        simp only [Option.map_some, Tape.move]
        rw [eval_diag23]
        ext i
        fin_cases i
        · change ((stateCode q' : ℚ) : ℝ) = (stateCode q' : ℝ); rw [Rat.cast_natCast]
        · change ((symCode L.head : ℚ) : ℝ) = (symCode L.head : ℝ); rw [Rat.cast_natCast]
        · change ((tapeBase : ℚ) : ℝ) * (encTape L : ℝ) + ((-(symCode L.head : ℚ) : ℚ) : ℝ) =
            (encTape L.tail : ℝ)
          rw [Rat.cast_natCast, Rat.cast_neg, Rat.cast_natCast, encTape_tail_eq L]; ring
        · change (((tapeBase : ℚ)⁻¹ : ℚ) : ℝ) * (encTape R : ℝ) +
              (((symCode a : ℚ) / (tapeBase : ℚ) : ℚ) : ℝ) =
            (encTape (R.cons a) : ℝ)
          rw [encTape_cons a R, Rat.cast_inv, Rat.cast_natCast, Rat.cast_div, Rat.cast_div,
            Rat.cast_add, Rat.cast_natCast, Rat.cast_natCast]
          ring
      | right =>
        simp only [Option.map_some, Tape.move]
        rw [eval_diag23]
        ext i
        fin_cases i
        · change ((stateCode q' : ℚ) : ℝ) = (stateCode q' : ℝ); rw [Rat.cast_natCast]
        · change ((symCode R.head : ℚ) : ℝ) = (symCode R.head : ℝ); rw [Rat.cast_natCast]
        · change (((tapeBase : ℚ)⁻¹ : ℚ) : ℝ) * (encTape L : ℝ) +
              (((symCode a : ℚ) / (tapeBase : ℚ) : ℚ) : ℝ) =
            (encTape (L.cons a) : ℝ)
          rw [encTape_cons a L, Rat.cast_inv, Rat.cast_natCast, Rat.cast_div, Rat.cast_div,
            Rat.cast_add, Rat.cast_natCast, Rat.cast_natCast]
          ring
        · change ((tapeBase : ℚ) : ℝ) * (encTape R : ℝ) + ((-(symCode R.head : ℚ) : ℚ) : ℝ) =
            (encTape R.tail : ℝ)
          rw [Rat.cast_natCast, Rat.cast_neg, Rat.cast_natCast, encTape_tail_eq R]; ring

private def stepOpt (f : Cfg UΓ UQ → Option (Cfg UΓ UQ)) :
    Option (Cfg UΓ UQ) → Option (Cfg UΓ UQ)
  | none => none
  | some c => f c

private theorem tm0PiecewiseAffine_iterate_encCfg (c : Cfg UΓ UQ) (n : ℕ) :
    tm0PiecewiseAffine^[n] (encCfg c) =
      match (stepOpt (step M₀'))^[n] (some c) with
      | some c' => encCfg c'
      | none => tm0HaltVec := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (stepOpt (step M₀'))^[n] (some c) with
    | none => exact tm0PiecewiseAffine_halt
    | some c' => exact tm0PiecewiseAffine_encCfg c'

private theorem reaches_iff_exists_stepOpt (c c' : Cfg UΓ UQ) :
    StateTransition.Reaches (step M₀') c c' ↔
      ∃ n : ℕ, (stepOpt (step M₀'))^[n] (some c) = some c' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply', hn]
      exact hstep
  · rintro ⟨n, hn⟩
    induction n generalizing c' with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hn
      subst hn; exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hn
      cases hprev : (stepOpt (step M₀'))^[n] (some c) with
      | none => rw [hprev] at hn; simp [stepOpt] at hn
      | some c0 =>
        rw [hprev] at hn
        exact (ih c0 hprev).tail hn

private theorem eval_dom_iff_exists_stepOpt_none (c : Cfg UΓ UQ) :
    (StateTransition.eval (step M₀') c).Dom ↔
      ∃ N : ℕ, (stepOpt (step M₀'))^[N] (some c) = none := by
  constructor
  · intro hdom
    obtain ⟨cf, hcf⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.mp hcf
    obtain ⟨n, hn⟩ := (reaches_iff_exists_stepOpt c cf).mp hreach
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', hn, stepOpt, hnone]
  · intro hex
    classical
    have hN : (stepOpt (step M₀'))^[Nat.find hex] (some c) = none := Nat.find_spec hex
    cases hNeq : Nat.find hex with
    | zero =>
      rw [hNeq] at hN
      simp at hN
    | succ n =>
      have hlt : n < Nat.find hex := by rw [hNeq]; exact Nat.lt_succ_self n
      have hne : (stepOpt (step M₀'))^[n] (some c) ≠ none := Nat.find_min hex hlt
      obtain ⟨cf, hcf⟩ := Option.ne_none_iff_exists'.mp hne
      have hstep : step M₀' cf = none := by
        rw [hNeq, Function.iterate_succ_apply', hcf] at hN
        exact hN
      have hreach : StateTransition.Reaches (step M₀') c cf :=
        (reaches_iff_exists_stepOpt c cf).mpr ⟨n, hcf⟩
      exact Part.dom_iff_mem.mpr ⟨cf, StateTransition.mem_eval.mpr ⟨hreach, hstep⟩⟩

private theorem stepOpt_none_ge {c : Cfg UΓ UQ} {N : ℕ}
    (hN : (stepOpt (step M₀'))^[N] (some c) = none) :
    ∀ n ≥ N, (stepOpt (step M₀'))^[n] (some c) = none := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right N k)]
    rfl

private noncomputable def encListNum : List UΓ → ℕ
  | [] => 0
  | a :: l => symCode a * tapeBase ^ l.length + encListNum l

private theorem encListRat_eq_div_pow (l : List UΓ) :
    encListRat l = (encListNum l : ℚ) / (tapeBase ^ l.length : ℚ) := by
  have hB : (tapeBase : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr tapeBase_pos.ne'
  induction l with
  | nil =>
    rw [encListRat_nil]
    change (0 : ℚ) = (0 : ℚ) / (tapeBase : ℚ) ^ 0
    rw [zero_div]
  | cons a l ih =>
    rw [encListRat_cons, ih]
    change ((symCode a : ℚ) + (encListNum l : ℚ) / (tapeBase : ℚ) ^ l.length) / (tapeBase : ℚ) =
      ((symCode a * tapeBase ^ l.length + encListNum l : ℕ) : ℚ) / (tapeBase : ℚ) ^ (l.length + 1)
    have hBp : (tapeBase : ℚ) ^ l.length ≠ 0 := pow_ne_zero _ hB
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
    rw [div_eq_div_iff hB (mul_ne_zero hBp hB)]
    have hcancel : (encListNum l : ℚ) * ((tapeBase : ℚ) ^ l.length * (tapeBase : ℚ)) /
        (tapeBase : ℚ) ^ l.length = (encListNum l : ℚ) * (tapeBase : ℚ) := by
      rw [← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ hBp]
    rw [add_mul, div_mul_eq_mul_div, hcancel]
    ring

private noncomputable def encListFrac (l : List UΓ) : RatFrac :=
  ⟨false, encListNum l, tapeBase ^ l.length - 1⟩

private theorem encListFrac_toReal (l : List UΓ) :
    (encListFrac l).toReal = (encListRat l : ℝ) := by
  have hpos : 1 ≤ tapeBase ^ l.length := Nat.one_le_pow _ _ tapeBase_pos
  simp only [RatFrac.toReal, RatFrac.toRat, encListFrac, encListRat_eq_div_pow,
    Bool.false_eq_true, ↓reduceIte, Nat.sub_add_cancel hpos, Rat.cast_div, Rat.cast_natCast,
    Nat.cast_pow]

/-- Four-tuple of `RatFrac`s encoding a rational initial vector in `ℚ⁴`. -/
abbrev RatVec4 := (RatFrac × RatFrac) × (RatFrac × RatFrac)

/-- Real vector represented by a `RatVec4`. -/
noncomputable def RatVec4.toRealVec (v : RatVec4) : Fin 4 → ℝ :=
  ![v.1.1.toReal, v.1.2.toReal, v.2.1.toReal, v.2.2.toReal]

/-- Primitive recursive rational initial vector in `ℚ⁴` encoding `M₀'` on `input (encode c)`. -/
noncomputable def tm0InitVec4 (c : Nat.Partrec.Code) : RatVec4 :=
  let l := input (Encodable.encode c)
  ((RatFrac.ofNat (stateCode default), RatFrac.ofNat (symCode l.headI)),
    (RatFrac.ofNat 0, encListFrac l.tail))

private theorem tm0InitVec4_toRealVec (c : Nat.Partrec.Code) :
    (tm0InitVec4 c).toRealVec = encCfg (init (input (Encodable.encode c))) := by
  have hmk : Tape.mk₁ (input (Encodable.encode c)) =
      Tape.mk (input (Encodable.encode c)).headI (ListBlank.mk [])
        (ListBlank.mk (input (Encodable.encode c)).tail) := rfl
  ext i
  fin_cases i
  · change (RatFrac.ofNat (stateCode default)).toReal = (stateCode default : ℝ)
    exact RatFrac.toReal_ofNat _
  · change (RatFrac.ofNat (symCode (input (Encodable.encode c)).headI)).toReal =
      (symCode (Tape.mk₁ (input (Encodable.encode c))).head : ℝ)
    rw [hmk, RatFrac.toReal_ofNat]
  · change (RatFrac.ofNat 0).toReal = (encTape (Tape.mk₁ (input (Encodable.encode c))).left : ℝ)
    rw [hmk, RatFrac.toReal_ofNat, Nat.cast_zero]
    change (0 : ℝ) = (encTape (ListBlank.mk []) : ℝ)
    rw [encTape_mk, encListRat_nil, Rat.cast_zero]
  · change (encListFrac (input (Encodable.encode c)).tail).toReal =
      (encTape (Tape.mk₁ (input (Encodable.encode c))).right : ℝ)
    rw [hmk, encListFrac_toReal]
    change (encListRat (input (Encodable.encode c)).tail : ℝ) =
      (encTape (ListBlank.mk (input (Encodable.encode c)).tail) : ℝ)
    rw [encTape_mk]

private theorem primrec_encListNum : Primrec encListNum := by
  have hsym : Primrec symCode := Primrec.dom_finite symCode
  have hfold : ∀ l : List UΓ,
      encListNum l = (l.foldr (fun a p ↦ (symCode a * p.2 + p.1, tapeBase * p.2)) (0, 1)).1 ∧
      tapeBase ^ l.length =
        (l.foldr (fun a p ↦ (symCode a * p.2 + p.1, tapeBase * p.2)) (0, 1)).2 := by
    intro l
    induction l with
    | nil =>
      exact ⟨rfl, by rw [List.length_nil, pow_zero]; rfl⟩
    | cons a l ih =>
      have h1 : encListNum (a :: l) =
          ((a :: l).foldr (fun a p ↦ (symCode a * p.2 + p.1, tapeBase * p.2)) (0, 1)).1 := by
        change symCode a * tapeBase ^ l.length + encListNum l =
          symCode a * (l.foldr (fun a p ↦ (symCode a * p.2 + p.1, tapeBase * p.2)) (0, 1)).2 +
          (l.foldr (fun a p ↦ (symCode a * p.2 + p.1, tapeBase * p.2)) (0, 1)).1
        rw [ih.1, ih.2]
      have h2 : tapeBase ^ (a :: l).length =
          ((a :: l).foldr (fun a p ↦ (symCode a * p.2 + p.1, tapeBase * p.2)) (0, 1)).2 := by
        change tapeBase ^ (l.length + 1) =
          tapeBase * (l.foldr (fun a p ↦ (symCode a * p.2 + p.1, tapeBase * p.2)) (0, 1)).2
        rw [pow_succ', ih.2]
      exact ⟨h1, h2⟩
  have ha : Primrec (fun p : List UΓ × (UΓ × (ℕ × ℕ)) ↦ symCode p.2.1) :=
    hsym.comp (Primrec.fst.comp Primrec.snd)
  have hp1 : Primrec (fun p : List UΓ × (UΓ × (ℕ × ℕ)) ↦ p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp2 : Primrec (fun p : List UΓ × (UΓ × (ℕ × ℕ)) ↦ p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec (fun p : List UΓ × (UΓ × (ℕ × ℕ)) ↦
      (symCode p.2.1 * p.2.2.2 + p.2.2.1, tapeBase * p.2.2.2)) :=
    Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hp2) hp1)
      (Primrec.nat_mul.comp (Primrec.const tapeBase) hp2)
  exact (Primrec.fst.comp (Primrec.list_foldr Primrec.id (Primrec.const (0, 1)) hstep.to₂)).of_eq
    fun l ↦ (hfold l).1.symm

private theorem primrec_tm0InitVec4 : Primrec tm0InitVec4 := by
  have hl : Primrec (fun c : Nat.Partrec.Code ↦ input (Encodable.encode c)) :=
    primrec_input.comp Primrec.encode
  have hsym : Primrec symCode := Primrec.dom_finite symCode
  have hhead : Primrec (fun c : Nat.Partrec.Code ↦
      RatFrac.ofNat (symCode (input (Encodable.encode c)).headI)) :=
    RatFrac.primrec_ofNat.comp (hsym.comp (Primrec.list_headI.comp hl))
  have htail : Primrec (fun c : Nat.Partrec.Code ↦ (input (Encodable.encode c)).tail) :=
    Primrec.list_tail.comp hl
  have hfrac : Primrec (fun c : Nat.Partrec.Code ↦
      encListFrac (input (Encodable.encode c)).tail) :=
    RatFrac.primrec_ofNonneg.comp
      (primrec_encListNum.comp htail)
      (Primrec.nat_sub.comp
        (Primrec.nat_pow.comp (Primrec.const tapeBase) (Primrec.list_length.comp htail))
        (Primrec.const 1))
  exact Primrec.pair
    (Primrec.pair (Primrec.const (RatFrac.ofNat (stateCode default))) hhead)
    (Primrec.pair (Primrec.const (RatFrac.ofNat 0)) hfrac)

/-- **Theorem 2** (`thm:poly-cra-undecidability`, rational-vector piecewise-affine TM simulation,
`main.tex:397-412`): for the fixed rational finite-branch piecewise-affine map
`tm0PiecewiseAffine : ℝ⁴ → ℝ⁴` and quadratic polynomial `g(x) = ∑ i, (x i - q i)²` with
`q = (-1, 0, 0, 0) ∈ ℚ⁴`, deciding convergence of `∑_{n=0}^∞ g(P^[n](x₀))` from a rational
initial vector `x₀ ∈ ℚ⁴` is undecidable. -/
theorem piecewiseAffineSeries_undecidable_rat :
    ¬ComputablePred (fun v : RatVec4 ↦
      Summable (fun n ↦ ∑ i : Fin 4,
        (tm0PiecewiseAffine^[n] v.toRealVec i - tm0HaltVec i) ^ 2)) := by
  intro hcomp
  have hred : (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) ≤₀
      (fun v : RatVec4 ↦
        Summable (fun n ↦ ∑ i : Fin 4,
          (tm0PiecewiseAffine^[n] v.toRealVec i - tm0HaltVec i) ^ 2)) := by
    refine ⟨tm0InitVec4, primrec_tm0InitVec4.to_comp, fun c ↦ ?_⟩
    dsimp only
    rw [tm0InitVec4_toRealVec]
    have hdom_iff : (c.eval 0).Dom ↔
        (StateTransition.eval (step M₀') (init (input (Encodable.encode c)))).Dom := by
      have h1 := eval_dom_iff (Encodable.encode c)
      rw [Denumerable.ofNat_encode] at h1
      rw [← h1, TM0.eval, Part.map_Dom]
    rw [hdom_iff, eval_dom_iff_exists_stepOpt_none]
    have hsep : (∃ N, ∀ n ≥ N,
          tm0PiecewiseAffine^[n] (encCfg (init (input (Encodable.encode c)))) = tm0HaltVec) ∨
        (∀ n, 1 ≤ ∑ i : Fin 4,
          (tm0PiecewiseAffine^[n] (encCfg (init (input (Encodable.encode c)))) i -
            tm0HaltVec i) ^ 2) := by
      by_cases hex : ∃ N,
          (stepOpt (step M₀'))^[N] (some (init (input (Encodable.encode c)))) = none
      · left
        obtain ⟨N, hN⟩ := hex
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [tm0PiecewiseAffine_iterate_encCfg, stepOpt_none_ge hN n hn]
      · right
        intro n
        have hne : (stepOpt (step M₀'))^[n] (some (init (input (Encodable.encode c)))) ≠ none :=
          fun h ↦ hex ⟨n, h⟩
        obtain ⟨cf, hcf⟩ := Option.ne_none_iff_exists'.mp hne
        rw [tm0PiecewiseAffine_iterate_encCfg, hcf]
        have h0 : (1 : ℝ) ≤ (encCfg cf 0 - tm0HaltVec 0) ^ 2 := by
          simp only [encCfg, tm0HaltVec, Matrix.cons_val_zero, sub_neg_eq_add]
          have hnn : (0 : ℝ) ≤ (stateCode cf.q : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hsum : (encCfg cf 0 - tm0HaltVec 0) ^ 2 ≤
            ∑ i : Fin 4, (encCfg cf i - tm0HaltVec i) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 4 ↦ (encCfg cf i - tm0HaltVec i) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0)
        linarith
    rw [summable_sq_dist_iff_eventually_eq tm0PiecewiseAffine _ tm0HaltVec hsep]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [tm0PiecewiseAffine_iterate_encCfg, stepOpt_none_ge hN n hn]
    · rintro ⟨N, hN⟩
      refine ⟨N, ?_⟩
      by_contra hne
      obtain ⟨cf, hcf⟩ := Option.ne_none_iff_exists'.mp hne
      have heq := hN N le_rfl
      rw [tm0PiecewiseAffine_iterate_encCfg, hcf] at heq
      have h0 := congrFun heq 0
      simp only [encCfg, tm0HaltVec, Matrix.cons_val_zero] at h0
      have hnn : (0 : ℝ) ≤ (stateCode cf.q : ℝ) := Nat.cast_nonneg _
      linarith
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hred hcomp)

end TM0PiecewiseAffine

end Papers.arxiv_2510_19276

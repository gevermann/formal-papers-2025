module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2502_00680.DiophantineTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Reduction
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.NumberTheory.Dioph
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hilbert's Tenth Problem and Undecidability

This module formalizes Hilbert's Tenth Problem (`Hilbert10`) over `ℤ` and proves its Turing
undecidability unconditionally under standard Lean axioms, providing the undecidable problem in
`∃ℝ^ℤ` used in Theorem 2(b) of Meer and Wurm (`arXiv:2502.00680`).

Building on `Papers.arxiv_2502_00680.dioph_selfHaltingProblem`, every unary Diophantine set
over `ℕ` is translated into an explicit finite-variable integer polynomial `Q : IntPoly` using
Lagrange's four-square theorem to eliminate nonnegativity constraints, yielding a polynomial-time
mapping reduction from `Turing.MultiTapeTM.selfHaltingProblem` to `Hilbert10`.

## Main definitions

* `Papers.arxiv_2502_00680.IntTerm`: an integer monomial `c * ∏_{i ∈ vars} x_i`.
* `Papers.arxiv_2502_00680.IntPoly`: an integer multivariate polynomial represented as a sum of
  monomials.
* `Papers.arxiv_2502_00680.encIntPoly`: canonical binary encoding of `IntPoly`.
* `Papers.arxiv_2502_00680.Hilbert10`: binary encodings of integer polynomials admitting an
  integer root `x* ∈ ℤ^n`.

## Main results

* `Papers.arxiv_2502_00680.hilbert10_undecidable`: `Hilbert10` is Turing-undecidable.
* `Papers.arxiv_2502_00680.hilbert10_nontrivial_witness`: non-degenerate solvable and unsolvable
  instances of `Hilbert10`.
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Dioph

/-! ### Integer polynomials and Hilbert's Tenth Problem -/

/-- A monomial term `coeff * ∏_{i ∈ vars} x_i` with integer coefficient. -/
@[ext]
structure IntTerm where
  /-- Integer coefficient. -/
  coeff : ℤ
  /-- List of variable indices multiplied in this monomial. -/
  vars : List ℕ
  deriving DecidableEq, Repr

/-- An integer multivariate polynomial `f ∈ ℤ[x_0, ..., x_{numVars - 1}]` given as a sum of
monomials. -/
@[ext]
structure IntPoly where
  /-- Number of variables. -/
  numVars : ℕ
  /-- List of monomial terms summed together. -/
  terms : List IntTerm
  deriving DecidableEq, Repr

/-- Evaluation of an `IntPoly` over `ℤ`. Variable indices `≥ numVars` evaluate to `0`. -/
@[expose] def IntPoly.evalZ (p : IntPoly) (x : Fin p.numVars → ℤ) : ℤ :=
  (p.terms.map fun t =>
    t.coeff * (t.vars.map fun i => if h : i < p.numVars then x ⟨i, h⟩ else 0).prod).sum

/-- Evaluation of an `IntPoly` over `ℝ`. Variable indices `≥ numVars` evaluate to `0`. -/
@[expose] def IntPoly.evalR (p : IntPoly) (x : Fin p.numVars → ℝ) : ℝ :=
  (p.terms.map fun t =>
    (t.coeff : ℝ) * (t.vars.map fun i => if h : i < p.numVars then x ⟨i, h⟩ else 0).prod).sum

/-- Real evaluation at an integer vector coincides with the cast of integer evaluation. -/
theorem IntPoly.evalR_intCast (p : IntPoly) (x : Fin p.numVars → ℤ) :
    p.evalR (fun i => (x i : ℝ)) = (p.evalZ x : ℝ) := by
  unfold IntPoly.evalR IntPoly.evalZ
  push_cast
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_def]
  push_cast
  congr 1
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  by_cases h : i < p.numVars <;> simp [h]

/-- `p : IntPoly` has an integer zero `x* ∈ ℤ^n`. -/
@[expose] def IntPoly.HasIntRoot (p : IntPoly) : Prop :=
  ∃ x : Fin p.numVars → ℤ, p.evalZ x = 0

/-- Characterization of `IntPoly.HasIntRoot`. -/
theorem IntPoly.hasIntRoot_iff (p : IntPoly) :
    p.HasIntRoot ↔ ∃ x : Fin p.numVars → ℤ, p.evalZ x = 0 :=
  Iff.rfl

private def intTermEquiv : IntTerm ≃ ℤ × List ℕ where
  toFun t := (t.coeff, t.vars)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def intPolyEquiv : IntPoly ≃ ℕ × List IntTerm where
  toFun p := (p.numVars, p.terms)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of an `IntTerm`. -/
def encIntTerm : IntTerm ↪ List Bool :=
  intTermEquiv.toEmbedding.trans (encPair encIntBin (encList encUnary))

/-- Explicit pair-encoding formula for `encIntTerm`. -/
theorem encIntTerm_apply (t : IntTerm) :
    encIntTerm t = encPair encIntBin (encList encUnary) (t.coeff, t.vars) := by
  rfl

/-- Binary encoding of an `IntPoly`. -/
def encIntPoly : IntPoly ↪ List Bool :=
  intPolyEquiv.toEmbedding.trans (encPair encUnary (encList encIntTerm))

/-- Explicit pair-encoding formula for `encIntPoly`. -/
theorem encIntPoly_apply (p : IntPoly) :
    encIntPoly p = encPair encUnary (encList encIntTerm) (p.numVars, p.terms) := by
  rfl

/-- **Hilbert's Tenth Problem**: binary encodings of integer polynomials `f ∈ ℤ[x_1, ..., x_n]`
admitting an integer zero `x* ∈ ℤ^n`. -/
@[expose] def Hilbert10 : Set (List Bool) :=
  {w | ∃ p : IntPoly, encIntPoly p = w ∧ p.HasIntRoot}

/-- Membership characterization of `Hilbert10`. -/
theorem mem_Hilbert10_iff (w : List Bool) :
    w ∈ Hilbert10 ↔ ∃ p : IntPoly, encIntPoly p = w ∧ p.HasIntRoot := Iff.rfl

/-- An encoded `IntPoly` lies in `Hilbert10` iff it has an integer root. -/
theorem encIntPoly_mem_Hilbert10_iff (p : IntPoly) :
    encIntPoly p ∈ Hilbert10 ↔ p.HasIntRoot :=
  ⟨fun ⟨_, hq, hr⟩ => encIntPoly.injective hq ▸ hr, fun hr => ⟨p, rfl, hr⟩⟩

/-! ### Polynomial algebra on `IntPoly` and conversion from Mathlib `Poly` -/

private def IntPoly.zero (n : ℕ) : IntPoly := ⟨n, []⟩

private def IntPoly.const (n : ℕ) (c : ℤ) : IntPoly := ⟨n, [⟨c, []⟩]⟩

private def IntPoly.var (n i : ℕ) : IntPoly := ⟨n, [⟨1, [i]⟩]⟩

private def IntPoly.neg (p : IntPoly) : IntPoly :=
  ⟨p.numVars, p.terms.map fun t => ⟨-t.coeff, t.vars⟩⟩

private def IntPoly.add (p q : IntPoly) : IntPoly :=
  ⟨max p.numVars q.numVars, p.terms ++ q.terms⟩

private def IntPoly.sub (p q : IntPoly) : IntPoly :=
  p.add q.neg

private def IntPoly.mul (p q : IntPoly) : IntPoly :=
  ⟨max p.numVars q.numVars,
    p.terms.flatMap fun t₁ => q.terms.map fun t₂ => ⟨t₁.coeff * t₂.coeff, t₁.vars ++ t₂.vars⟩⟩

private def IntPoly.VarsBounded (p : IntPoly) : Prop :=
  ∀ t ∈ p.terms, ∀ i ∈ t.vars, i < p.numVars

private theorem IntPoly.evalZ_const (n : ℕ) (c : ℤ) (x : Fin n → ℤ) :
    (IntPoly.const n c).evalZ x = c := by
  simp [IntPoly.const, IntPoly.evalZ]

private theorem IntPoly.evalZ_neg (p : IntPoly) (x : Fin p.numVars → ℤ) :
    p.neg.evalZ x = -p.evalZ x := by
  unfold IntPoly.neg IntPoly.evalZ
  rw [List.map_map]
  have : ∀ l : List IntTerm,
      (l.map fun t => -t.coeff *
        (t.vars.map fun i => if h : i < p.numVars then x ⟨i, h⟩ else 0).prod).sum =
      -(l.map fun t => t.coeff *
        (t.vars.map fun i => if h : i < p.numVars then x ⟨i, h⟩ else 0).prod).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  simpa [Function.comp_def] using this p.terms

private theorem IntPoly.evalZ_congr {n : ℕ} {p q : IntPoly} (h : p = q)
    (hp : p.numVars = n) (hq : q.numVars = n) (x : Fin n → ℤ) :
    p.evalZ (x ∘ Fin.cast hp) = q.evalZ (x ∘ Fin.cast hq) := by
  subst h; rfl

private theorem list_mul_sum_int (c : ℤ) (l : List ℤ) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

private theorem evalZ_cast_eq (p : IntPoly) {m : ℕ} (h : p.numVars = m) (x : Fin m → ℤ) :
    p.evalZ (x ∘ Fin.cast h) = (IntPoly.mk m p.terms).evalZ x := by
  cases p; dsimp only at h; subst h; rfl

private theorem IntPoly.evalZ_add_same {n : ℕ} {p q : IntPoly}
    (hp : p.numVars = n) (hq : q.numVars = n) (x : Fin n → ℤ) :
    (p.add q).evalZ (x ∘ Fin.cast (by simp [IntPoly.add, hp, hq])) =
      p.evalZ (x ∘ Fin.cast hp) + q.evalZ (x ∘ Fin.cast hq) := by
  rw [evalZ_cast_eq (p.add q), evalZ_cast_eq p, evalZ_cast_eq q]
  simp [IntPoly.add, IntPoly.evalZ, List.map_append, List.sum_append]

private theorem IntPoly.evalZ_sub_same {n : ℕ} {p q : IntPoly}
    (hp : p.numVars = n) (hq : q.numVars = n) (x : Fin n → ℤ) :
    (p.sub q).evalZ (x ∘ Fin.cast (by simp [IntPoly.sub, IntPoly.add, IntPoly.neg, hp, hq])) =
      p.evalZ (x ∘ Fin.cast hp) - q.evalZ (x ∘ Fin.cast hq) := by
  rw [evalZ_cast_eq (p.sub q), evalZ_cast_eq p, evalZ_cast_eq q]
  simp only [IntPoly.sub, IntPoly.add, IntPoly.neg, IntPoly.evalZ, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, neg_mul]
  have hns : ∀ l : List ℤ, (l.map Neg.neg).sum = -l.sum := by
    intro l; induction l with | nil => simp | cons a t ih => simp [ih]; ring
  have hmap : (List.map (fun t : IntTerm =>
      -(t.coeff * (List.map (fun i => if h : i < n then x ⟨i, h⟩ else 0) t.vars).prod)) q.terms) =
      List.map Neg.neg (List.map (fun t : IntTerm =>
        t.coeff *
          (List.map (fun i => if h : i < n then x ⟨i, h⟩ else 0) t.vars).prod) q.terms) := by
    rw [List.map_map]; rfl
  rw [hmap, hns]; ring

private theorem IntPoly.evalZ_mul_same {n : ℕ} {p q : IntPoly}
    (hp : p.numVars = n) (hq : q.numVars = n) (x : Fin n → ℤ) :
    (p.mul q).evalZ (x ∘ Fin.cast (by simp [IntPoly.mul, hp, hq])) =
      p.evalZ (x ∘ Fin.cast hp) * q.evalZ (x ∘ Fin.cast hq) := by
  rw [evalZ_cast_eq (p.mul q), evalZ_cast_eq p, evalZ_cast_eq q]
  simp only [IntPoly.mul, IntPoly.evalZ]
  generalize p.terms = tp
  induction tp with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, add_mul, ih]
    congr 1
    rw [List.map_map, list_mul_sum_int, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    simp only [Function.comp_def, List.map_append, List.prod_append]
    ring

/-- Substitute a 4-square sum `z_{4*j}^2 + z_{4*j+1}^2 + z_{4*j+2}^2 + z_{4*j+3}^2` for every
variable `j ≥ 1`, keeping variable `0` intact. -/
private def substFourSquares (p : IntPoly) : IntPoly :=
  let m := 1 + 4 * (p.numVars - 1)
  let sqSum (k : ℕ) : IntPoly :=
    let base := 1 + 4 * k
    (((IntPoly.var m base).mul (IntPoly.var m base)).add
      ((IntPoly.var m (base + 1)).mul (IntPoly.var m (base + 1)))).add
      (((IntPoly.var m (base + 2)).mul (IntPoly.var m (base + 2))).add
        ((IntPoly.var m (base + 3)).mul (IntPoly.var m (base + 3))))
  let varPoly (i : ℕ) : IntPoly :=
    if i = 0 then IntPoly.var m 0
    else if i < p.numVars then sqSum (i - 1)
    else IntPoly.zero m
  let termPoly (t : IntTerm) : IntPoly :=
    t.vars.foldl (fun acc i => acc.mul (varPoly i)) (IntPoly.const m t.coeff)
  p.terms.foldl (fun acc t => acc.add (termPoly t)) (IntPoly.zero m)

private theorem numVars_substFourSquares (p : IntPoly) :
    (substFourSquares p).numVars = 1 + 4 * (p.numVars - 1) := by
  unfold substFourSquares
  set m := 1 + 4 * (p.numVars - 1)
  let sqSum (k : ℕ) : IntPoly :=
    let base := 1 + 4 * k
    (((IntPoly.var m base).mul (IntPoly.var m base)).add
      ((IntPoly.var m (base + 1)).mul (IntPoly.var m (base + 1)))).add
      (((IntPoly.var m (base + 2)).mul (IntPoly.var m (base + 2))).add
        ((IntPoly.var m (base + 3)).mul (IntPoly.var m (base + 3))))
  let varPoly (i : ℕ) : IntPoly :=
    if i = 0 then IntPoly.var m 0
    else if i < p.numVars then sqSum (i - 1)
    else IntPoly.zero m
  have hvar (i : ℕ) : (varPoly i).numVars = m := by
    dsimp only [varPoly, sqSum]
    split_ifs <;> simp [IntPoly.var, IntPoly.zero, IntPoly.mul, IntPoly.add]
  have hterm (t : IntTerm) :
      (t.vars.foldl (fun acc i => acc.mul (varPoly i)) (IntPoly.const m t.coeff)).numVars = m := by
    have hfold : ∀ (l : List ℕ) (acc : IntPoly), acc.numVars = m →
        (l.foldl (fun acc i => acc.mul (varPoly i)) acc).numVars = m := by
      intro l
      induction l with
      | nil => intro acc ha; exact ha
      | cons i l ih =>
        intro acc ha
        refine ih _ ?_
        change max acc.numVars (varPoly i).numVars = m
        rw [ha, hvar i, max_self]
    exact hfold t.vars (IntPoly.const m t.coeff) rfl
  have houter : ∀ (l : List IntTerm) (acc : IntPoly), acc.numVars = m →
      (l.foldl (fun acc t => acc.add
        (t.vars.foldl (fun acc i => acc.mul (varPoly i)) (IntPoly.const m t.coeff))) acc).numVars =
        m := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons t l ih =>
      intro acc ha
      refine ih _ ?_
      change max acc.numVars _ = m
      rw [ha, hterm t, max_self]
  exact houter p.terms (IntPoly.zero m) rfl

private theorem evalZ_substFourSquares {n : ℕ} (p : IntPoly) (hp : p.numVars = n + 1)
    (z : Fin (1 + 4 * n) → ℤ) :
    (substFourSquares p).evalZ
      (z ∘ Fin.cast (by rw [numVars_substFourSquares, hp]; omega)) =
      p.evalZ (fun i =>
        if h0 : i.val = 0 then z ⟨0, by omega⟩
        else
          let k := i.val - 1
          z ⟨1 + 4 * k, by have := i.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k + 1, by have := i.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k + 2, by have := i.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k + 3, by have := i.isLt; omega⟩ ^ 2) := by
  cases p with
  | mk numVars terms =>
    dsimp only at hp
    subst hp
    let m := 1 + 4 * n
    let val : Fin (n + 1) → ℤ := fun i =>
      if h0 : i.val = 0 then z ⟨0, by omega⟩
      else
        let k := i.val - 1
        z ⟨1 + 4 * k, by have := i.isLt; omega⟩ ^ 2 +
          z ⟨1 + 4 * k + 1, by have := i.isLt; omega⟩ ^ 2 +
          z ⟨1 + 4 * k + 2, by have := i.isLt; omega⟩ ^ 2 +
          z ⟨1 + 4 * k + 3, by have := i.isLt; omega⟩ ^ 2
    let sqSum (k : ℕ) : IntPoly :=
      let base := 1 + 4 * k
      (((IntPoly.var m base).mul (IntPoly.var m base)).add
        ((IntPoly.var m (base + 1)).mul (IntPoly.var m (base + 1)))).add
        (((IntPoly.var m (base + 2)).mul (IntPoly.var m (base + 2))).add
          ((IntPoly.var m (base + 3)).mul (IntPoly.var m (base + 3))))
    let varPoly (i : ℕ) : IntPoly :=
      if i = 0 then IntPoly.var m 0
      else if i < n + 1 then sqSum (i - 1)
      else IntPoly.zero m
    have hvar_nv (i : ℕ) : (varPoly i).numVars = m := by
      dsimp only [varPoly, sqSum]
      split_ifs <;> simp [IntPoly.var, IntPoly.zero, IntPoly.mul, IntPoly.add]
    have hvar_eval (i : ℕ) :
        (varPoly i).evalZ (z ∘ Fin.cast (hvar_nv i)) =
          if h : i < n + 1 then val ⟨i, h⟩ else 0 := by
      have hvarAt (j : ℕ) (hj : j < m) : (IntPoly.var m j).evalZ z = z ⟨j, hj⟩ := by
        simp [IntPoly.var, IntPoly.evalZ, hj]
      by_cases h0 : i = 0
      · subst h0
        have heq : varPoly 0 = IntPoly.var m 0 := rfl
        have hcast : (varPoly 0).evalZ (z ∘ Fin.cast (hvar_nv 0)) =
            (IntPoly.var m 0).evalZ z :=
          IntPoly.evalZ_congr heq (hvar_nv 0) rfl z
        rw [hcast, hvarAt 0 (by omega)]
        simp [val]
      · by_cases hi : i < n + 1
        · have h1 : 1 + 4 * (i - 1) < m := by omega
          have h2 : 1 + 4 * (i - 1) + 1 < m := by omega
          have h3 : 1 + 4 * (i - 1) + 2 < m := by omega
          have h4 : 1 + 4 * (i - 1) + 3 < m := by omega
          have heq : varPoly i = sqSum (i - 1) := by simp only [varPoly, h0, hi, ↓reduceIte]
          have hsqEval : ∀ k, (sqSum k).numVars = m := fun k => by
            simp [sqSum, IntPoly.var, IntPoly.mul, IntPoly.add]
          have hcast : (varPoly i).evalZ (z ∘ Fin.cast (hvar_nv i)) =
              (sqSum (i - 1)).evalZ (z ∘ Fin.cast (hsqEval (i - 1))) :=
            IntPoly.evalZ_congr heq (hvar_nv i) (hsqEval (i - 1)) z
          rw [hcast]
          simp only [hi, ↓reduceDIte, val, h0]
          dsimp only [sqSum]
          have hsqOne (j : ℕ) (hj : j < m) :
              ((IntPoly.var m j).mul (IntPoly.var m j)).evalZ
                (z ∘ Fin.cast (by simp [IntPoly.var, IntPoly.mul, m])) = z ⟨j, hj⟩ ^ 2 := by
            have hm := IntPoly.evalZ_mul_same (n := m) (p := IntPoly.var m j)
              (q := IntPoly.var m j) (by simp [IntPoly.var]) (by simp [IntPoly.var]) z
            have hvc : (IntPoly.var m j).evalZ (z ∘ Fin.cast (by simp [IntPoly.var, m])) =
                z ⟨j, hj⟩ := by
              simp [IntPoly.var, IntPoly.evalZ, hj]
            rw [hm, hvc, sq]
          have hA1 := IntPoly.evalZ_add_same (n := m)
            (p := (IntPoly.var m (1 + 4 * (i - 1))).mul (IntPoly.var m (1 + 4 * (i - 1))))
            (q := (IntPoly.var m (1 + 4 * (i - 1) + 1)).mul
              (IntPoly.var m (1 + 4 * (i - 1) + 1)))
            (by simp [IntPoly.var, IntPoly.mul]) (by simp [IntPoly.var, IntPoly.mul]) z
          have hA2 := IntPoly.evalZ_add_same (n := m)
            (p := (IntPoly.var m (1 + 4 * (i - 1) + 2)).mul (IntPoly.var m (1 + 4 * (i - 1) + 2)))
            (q := (IntPoly.var m (1 + 4 * (i - 1) + 3)).mul
              (IntPoly.var m (1 + 4 * (i - 1) + 3)))
            (by simp [IntPoly.var, IntPoly.mul]) (by simp [IntPoly.var, IntPoly.mul]) z
          have hA := IntPoly.evalZ_add_same (n := m)
            (p := ((IntPoly.var m (1 + 4 * (i - 1))).mul (IntPoly.var m (1 + 4 * (i - 1)))).add
              ((IntPoly.var m (1 + 4 * (i - 1) + 1)).mul (IntPoly.var m (1 + 4 * (i - 1) + 1))))
            (q := ((IntPoly.var m (1 + 4 * (i - 1) + 2)).mul
                (IntPoly.var m (1 + 4 * (i - 1) + 2))).add
              ((IntPoly.var m (1 + 4 * (i - 1) + 3)).mul (IntPoly.var m (1 + 4 * (i - 1) + 3))))
            (by simp [IntPoly.var, IntPoly.mul, IntPoly.add])
            (by simp [IntPoly.var, IntPoly.mul, IntPoly.add]) z
          rw [hA, hA1, hA2, hsqOne _ h1, hsqOne _ h2, hsqOne _ h3, hsqOne _ h4]
          ring
        · have heq : varPoly i = IntPoly.zero m := by simp only [varPoly, h0, hi, ↓reduceIte]
          have hcast : (varPoly i).evalZ (z ∘ Fin.cast (hvar_nv i)) =
              (IntPoly.zero m).evalZ (z ∘ Fin.cast rfl) :=
            IntPoly.evalZ_congr heq (hvar_nv i) rfl z
          rw [hcast]
          simp [IntPoly.zero, IntPoly.evalZ, hi]
    have hterm_fold (l : List ℕ) (acc : IntPoly) (hacc : acc.numVars = m) :
        ∃ hnv : (l.foldl (fun a i => a.mul (varPoly i)) acc).numVars = m,
          (l.foldl (fun a i => a.mul (varPoly i)) acc).evalZ (z ∘ Fin.cast hnv) =
            acc.evalZ (z ∘ Fin.cast hacc) *
              (l.map fun i => if h : i < n + 1 then val ⟨i, h⟩ else 0).prod := by
      induction l generalizing acc with
      | nil => exact ⟨hacc, by simp⟩
      | cons i l ih =>
        have hnv1 : (acc.mul (varPoly i)).numVars = m := by simp [IntPoly.mul, hacc, hvar_nv i]
        obtain ⟨hnv, heval⟩ := ih (acc.mul (varPoly i)) hnv1
        refine ⟨by simpa only [List.foldl_cons] using hnv, ?_⟩
        change (l.foldl (fun a i => a.mul (varPoly i)) (acc.mul (varPoly i))).evalZ
            (z ∘ Fin.cast hnv) = _
        rw [heval, IntPoly.evalZ_mul_same hacc (hvar_nv i) z, hvar_eval i]
        simp [List.map_cons, List.prod_cons, mul_assoc]
    have houter (l : List IntTerm) (acc : IntPoly) (hacc : acc.numVars = m) :
        ∃ hnv : (l.foldl (fun a t =>
            a.add (t.vars.foldl (fun b i => b.mul (varPoly i)) (IntPoly.const m t.coeff)))
            acc).numVars = m,
          (l.foldl (fun a t =>
            a.add (t.vars.foldl (fun b i => b.mul (varPoly i)) (IntPoly.const m t.coeff)))
            acc).evalZ (z ∘ Fin.cast hnv) =
            acc.evalZ (z ∘ Fin.cast hacc) +
              (l.map fun t => t.coeff *
                (t.vars.map fun i => if h : i < n + 1 then val ⟨i, h⟩ else 0).prod).sum := by
      induction l generalizing acc with
      | nil => exact ⟨hacc, by simp⟩
      | cons t l ih =>
        obtain ⟨htnv, hteval⟩ := hterm_fold t.vars (IntPoly.const m t.coeff) rfl
        have hnv1 :
            (acc.add (t.vars.foldl (fun b i => b.mul (varPoly i))
              (IntPoly.const m t.coeff))).numVars = m := by
          simp [IntPoly.add, hacc, htnv]
        obtain ⟨hnv, heval⟩ := ih _ hnv1
        refine ⟨by simpa only [List.foldl_cons] using hnv, ?_⟩
        change (l.foldl (fun a t =>
            a.add (t.vars.foldl (fun b i => b.mul (varPoly i)) (IntPoly.const m t.coeff)))
            (acc.add (t.vars.foldl (fun b i => b.mul (varPoly i)) (IntPoly.const m t.coeff)))).evalZ
            (z ∘ Fin.cast hnv) = _
        rw [heval, IntPoly.evalZ_add_same hacc htnv z, hteval]
        have hce : (IntPoly.const m t.coeff).evalZ (z ∘ Fin.cast rfl) = t.coeff := by
          simp [IntPoly.const, IntPoly.evalZ]
        rw [hce]
        simp [List.map_cons, List.sum_cons, add_assoc]
    obtain ⟨hnv, heval⟩ := houter terms (IntPoly.zero m) rfl
    have hzero : (IntPoly.zero m).evalZ (z ∘ Fin.cast rfl) = 0 := by
      simp [IntPoly.zero, IntPoly.evalZ]
    rw [hzero, zero_add] at heval
    have hcast : (substFourSquares ⟨n + 1, terms⟩).evalZ
        (z ∘ Fin.cast (by rw [numVars_substFourSquares]; dsimp only; omega)) =
        (terms.foldl (fun a t =>
          a.add (t.vars.foldl (fun b i => b.mul (varPoly i)) (IntPoly.const m t.coeff)))
          (IntPoly.zero m)).evalZ (z ∘ Fin.cast hnv) := rfl
    rw [hcast, heval]
    rfl

/-- Extract a finite-variable `IntPoly` representing any Mathlib `Poly (Fin 1 ⊕ β)` with variable
`0` standing for `Sum.inl 0` and all variable indices strictly below `numVars`. -/
private theorem exists_intPoly_of_poly {β : Type} (p : Poly (Fin 1 ⊕ β)) :
    ∃ (m : ℕ) (vars : Fin m → β) (q : IntPoly) (hq : q.numVars = m + 1),
      q.VarsBounded ∧
      ∀ (x : ℕ) (t : β → ℕ),
        p (Sum.elim (fun _ : Fin 1 => x) t) =
          q.evalZ (fun i =>
            if h : i.val = 0 then (x : ℤ)
            else (t (vars ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)) := by
  induction p using Poly.induction with
  | H1 i =>
    rcases i with ⟨i0, hi0⟩ | b
    · have hi : i0 = 0 := by omega
      subst hi
      refine ⟨0, Fin.elim0, IntPoly.var 1 0, rfl, ?_, fun x t => ?_⟩
      · intro tm htm k hk
        simp only [IntPoly.var, List.mem_singleton] at htm ⊢
        subst htm
        simp only [List.mem_singleton] at hk
        omega
      · simp [IntPoly.var, IntPoly.evalZ, Poly.proj_apply]
    · refine ⟨1, fun _ => b, IntPoly.var 2 1, rfl, ?_, fun x t => ?_⟩
      · intro tm htm k hk
        simp only [IntPoly.var, List.mem_singleton] at htm ⊢
        subst htm
        simp only [List.mem_singleton] at hk
        omega
      · simp [IntPoly.var, IntPoly.evalZ, Poly.proj_apply]
  | H2 c =>
    refine ⟨0, Fin.elim0, IntPoly.const 1 c, rfl, ?_, fun x t => ?_⟩
    · intro tm htm k hk
      simp only [IntPoly.const, List.mem_singleton] at htm
      subst htm
      simp at hk
    · simp [IntPoly.const, IntPoly.evalZ, Poly.const_apply]
  | H3 f g ihf ihg =>
    obtain ⟨mf, vf, qf, hqf, hbf, hevf⟩ := ihf
    obtain ⟨mg, vg, qg, hqg, hbg, hevg⟩ := ihg
    let liftLeft (p : IntPoly) : IntPoly := ⟨mf + mg + 1, p.terms⟩
    let liftRight (p : IntPoly) : IntPoly :=
      ⟨mf + mg + 1, p.terms.map fun tm =>
        ⟨tm.coeff, tm.vars.map fun i => if i = 0 then 0 else i + mf⟩⟩
    let v : Fin (mf + mg) → β := fun j =>
      if h : j.val < mf then vf ⟨j.val, h⟩
      else vg ⟨j.val - mf, by have := j.isLt; omega⟩
    have hl_eval (x : ℕ) (t : β → ℕ) :
        (liftLeft qf).evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (v ⟨i.val - 1, by have := i.isLt; dsimp only [liftLeft] at this; omega⟩) : ℤ)) =
        qf.evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (vf ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)) := by
      unfold liftLeft IntPoly.evalZ
      refine congrArg List.sum (List.map_congr_left fun tm htm => ?_)
      congr 1
      refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
      have hkf : k < qf.numVars := hbf tm htm k hk
      have hkf' : k < mf + mg + 1 := by omega
      simp only [hkf, hkf', ↓reduceDIte]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hlt : k - 1 < mf := by omega
        simp [hk0, v, hlt]
    have hr_eval (x : ℕ) (t : β → ℕ) :
        (liftRight qg).evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (v ⟨i.val - 1, by have := i.isLt; dsimp only [liftRight] at this; omega⟩) : ℤ)) =
        qg.evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (vg ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)) := by
      unfold liftRight IntPoly.evalZ
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun tm htm => ?_)
      simp only [Function.comp_def]
      congr 1
      rw [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
      have hkg : k < qg.numVars := hbg tm htm k hk
      simp only [Function.comp_def, hkg, ↓reduceDIte]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hk' : k + mf < mf + mg + 1 := by omega
        have hnot : ¬ k + mf - 1 < mf := by omega
        have hsub : k + mf - 1 - mf = k - 1 := by omega
        simp only [hk0, ↓reduceIte, hk', ↓reduceDIte, show k + mf ≠ 0 by omega, v, hnot, hsub]
    refine ⟨mf + mg, v, (liftLeft qf).sub (liftRight qg), ?_, ?_, fun x t => ?_⟩
    · simp [IntPoly.sub, IntPoly.add, IntPoly.neg, liftLeft, liftRight]
    · intro tm htm k hk
      simp only [IntPoly.sub, IntPoly.add, IntPoly.neg, liftLeft, liftRight, max_self,
        List.mem_append, List.mem_map] at htm ⊢
      rcases htm with htm | ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      · have := hbf tm htm k hk; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        have := hbg w hw j hj
        split_ifs <;> omega
    · let vals : Fin (mf + mg + 1) → ℤ := fun i =>
        if h : i.val = 0 then (x : ℤ)
        else (t (v ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)
      have hsub := IntPoly.evalZ_sub_same (p := liftLeft qf) (q := liftRight qg) rfl rfl vals
      have hveq : (vals ∘ Fin.cast
            (by simp [IntPoly.sub, IntPoly.add, IntPoly.neg, liftLeft, liftRight])) =
          (fun i : Fin ((liftLeft qf).sub (liftRight qg)).numVars =>
            if h : i.val = 0 then (x : ℤ)
            else (t (v ⟨i.val - 1, by
              have := i.isLt
              simp [IntPoly.sub, IntPoly.add, IntPoly.neg, liftLeft, liftRight] at this
              omega⟩) : ℤ)) := by
        funext i; dsimp only [Function.comp_def, vals]; simp only [Fin.val_cast]
      change f (Sum.elim (fun _ : Fin 1 => x) t) - g (Sum.elim (fun _ : Fin 1 => x) t) = _
      rw [hevf, hevg, ← hl_eval x t, ← hr_eval x t, ← hveq, hsub]
      rfl
  | H4 f g ihf ihg =>
    obtain ⟨mf, vf, qf, hqf, hbf, hevf⟩ := ihf
    obtain ⟨mg, vg, qg, hqg, hbg, hevg⟩ := ihg
    let liftLeft (p : IntPoly) : IntPoly := ⟨mf + mg + 1, p.terms⟩
    let liftRight (p : IntPoly) : IntPoly :=
      ⟨mf + mg + 1, p.terms.map fun tm =>
        ⟨tm.coeff, tm.vars.map fun i => if i = 0 then 0 else i + mf⟩⟩
    let v : Fin (mf + mg) → β := fun j =>
      if h : j.val < mf then vf ⟨j.val, h⟩
      else vg ⟨j.val - mf, by have := j.isLt; omega⟩
    have hl_eval (x : ℕ) (t : β → ℕ) :
        (liftLeft qf).evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (v ⟨i.val - 1, by have := i.isLt; dsimp only [liftLeft] at this; omega⟩) : ℤ)) =
        qf.evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (vf ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)) := by
      unfold liftLeft IntPoly.evalZ
      refine congrArg List.sum (List.map_congr_left fun tm htm => ?_)
      congr 1
      refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
      have hkf : k < qf.numVars := hbf tm htm k hk
      have hkf' : k < mf + mg + 1 := by omega
      simp only [hkf, hkf', ↓reduceDIte]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hlt : k - 1 < mf := by omega
        simp [hk0, v, hlt]
    have hr_eval (x : ℕ) (t : β → ℕ) :
        (liftRight qg).evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (v ⟨i.val - 1, by have := i.isLt; dsimp only [liftRight] at this; omega⟩) : ℤ)) =
        qg.evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (vg ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)) := by
      unfold liftRight IntPoly.evalZ
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun tm htm => ?_)
      simp only [Function.comp_def]
      congr 1
      rw [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
      have hkg : k < qg.numVars := hbg tm htm k hk
      simp only [Function.comp_def, hkg, ↓reduceDIte]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hk' : k + mf < mf + mg + 1 := by omega
        have hnot : ¬ k + mf - 1 < mf := by omega
        have hsub : k + mf - 1 - mf = k - 1 := by omega
        simp only [hk0, ↓reduceIte, hk', ↓reduceDIte, show k + mf ≠ 0 by omega, v, hnot, hsub]
    refine ⟨mf + mg, v, (liftLeft qf).mul (liftRight qg), ?_, ?_, fun x t => ?_⟩
    · simp [IntPoly.mul, liftLeft, liftRight]
    · intro tm htm k hk
      simp only [IntPoly.mul, liftLeft, liftRight, max_self, List.mem_flatMap, List.mem_map]
        at htm ⊢
      obtain ⟨t₁, ht₁, t₂, ⟨w, hw, rfl⟩, rfl⟩ := htm
      simp only [List.mem_append] at hk
      rcases hk with hk | hk
      · have := hbf t₁ ht₁ k hk; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        have := hbg w hw j hj
        split_ifs <;> omega
    · let vals : Fin (mf + mg + 1) → ℤ := fun i =>
        if h : i.val = 0 then (x : ℤ)
        else (t (v ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)
      have hmul := IntPoly.evalZ_mul_same (p := liftLeft qf) (q := liftRight qg) rfl rfl vals
      have hveq : (vals ∘ Fin.cast (by simp [IntPoly.mul, liftLeft, liftRight])) =
          (fun i : Fin ((liftLeft qf).mul (liftRight qg)).numVars =>
            if h : i.val = 0 then (x : ℤ)
            else (t (v ⟨i.val - 1, by
              have := i.isLt; simp [IntPoly.mul, liftLeft, liftRight] at this; omega⟩) : ℤ)) := by
        funext i; dsimp only [Function.comp_def, vals]; simp only [Fin.val_cast]
      change f (Sum.elim (fun _ : Fin 1 => x) t) * g (Sum.elim (fun _ : Fin 1 => x) t) = _
      rw [hevf, hevg, ← hl_eval x t, ← hr_eval x t, ← hveq, hmul]
      rfl

/-- Deduplicate the variable map `vars : Fin m → β` in `exists_intPoly_of_poly`, making `vars`
injective. -/
private theorem exists_inj_intPoly_of_poly {β : Type} (p : Poly (Fin 1 ⊕ β)) :
    ∃ (m : ℕ) (vars : Fin m → β) (q : IntPoly) (hq : q.numVars = m + 1),
      Function.Injective vars ∧
      ∀ (x : ℕ) (t : β → ℕ),
        p (Sum.elim (fun _ : Fin 1 => x) t) =
          q.evalZ (fun i =>
            if h : i.val = 0 then (x : ℤ)
            else (t (vars ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)) := by
  classical
  obtain ⟨m₀, vars₀, q₀, hq₀, hbd₀, hev₀⟩ := exists_intPoly_of_poly p
  let u : List β := ((List.finRange m₀).map vars₀).dedup
  have hnodup : u.Nodup := List.nodup_dedup _
  let m : ℕ := u.length
  let vars : Fin m → β := fun i => u[i.val]'i.isLt
  have hinj : Function.Injective vars := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  have hmem (j : Fin m₀) : vars₀ j ∈ u := by
    rw [List.mem_dedup]
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hidx (j : Fin m₀) : ∃ k : Fin m, vars k = vars₀ j := by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hmem j)
    exact ⟨⟨k, hk⟩, hget⟩
  choose remap hremap using hidx
  let renameIdx (i : ℕ) : ℕ :=
    if i = 0 then 0
    else if h : i - 1 < m₀ then (remap ⟨i - 1, h⟩).val + 1
    else 0
  let q : IntPoly := ⟨m + 1, q₀.terms.map fun tm => ⟨tm.coeff, tm.vars.map renameIdx⟩⟩
  refine ⟨m, vars, q, rfl, hinj, fun x t => ?_⟩
  rw [hev₀ x t]
  unfold q IntPoly.evalZ
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun tm htm => ?_)
  simp only [Function.comp_def]
  congr 1
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  have hi_lt : i < q₀.numVars := hbd₀ tm htm i hi
  simp only [Function.comp_def, hi_lt, ↓reduceDIte]
  by_cases hi0 : i = 0
  · subst hi0
    simp [renameIdx]
  · have hm₀ : i - 1 < m₀ := by omega
    have hrm_lt : (remap ⟨i - 1, hm₀⟩).val + 1 < m + 1 := by
      have := (remap ⟨i - 1, hm₀⟩).isLt; omega
    simp only [hi0, ↓reduceDIte, renameIdx, ↓reduceIte, hm₀, hrm_lt, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Nat.add_sub_cancel]
    have hval : vars ⟨(remap ⟨i - 1, hm₀⟩).val, (remap ⟨i - 1, hm₀⟩).isLt⟩ = vars₀ ⟨i - 1, hm₀⟩ :=
      hremap ⟨i - 1, hm₀⟩
    rw [hval]

/-- From any unary Diophantine set `S ⊆ ℕ` (over `ℕ` witnesses), obtain a single fixed `IntPoly`
`Q` such that `x ∈ S ↔ ∃ z : Fin m → ℤ, Q(x, z) = 0`, and hence `Q(x_0, z)^2 + (x_0 - x)^2` has
an integer root iff `x ∈ S`. -/
private theorem exists_intPoly_of_dioph {S : Set ℕ}
    (hS : Dioph {v : Fin 1 → ℕ | v 0 ∈ S}) :
    ∃ (n : ℕ) (Q : IntPoly), Q.numVars = n + 1 ∧
      ∀ x : ℕ, x ∈ S ↔
        (Q.add ⟨n + 1, [⟨1, [0, 0]⟩, ⟨-2 * (x : ℤ), [0]⟩, ⟨(x : ℤ) ^ 2, []⟩]⟩).HasIntRoot := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨m, vars, q, hq, hinj, hev⟩ := exists_inj_intPoly_of_poly p
  let Q0 := substFourSquares q
  let Q := Q0.mul Q0
  have hQ0 : Q0.numVars = 1 + 4 * m := by
    rw [numVars_substFourSquares, hq]; omega
  have hQ : Q.numVars = 4 * m + 1 := by
    simp [Q, IntPoly.mul, hQ0]; omega
  refine ⟨4 * m, Q, hQ, fun x => ?_⟩
  let eqX : IntPoly := ⟨4 * m + 1, [⟨1, [0, 0]⟩, ⟨-2 * (x : ℤ), [0]⟩, ⟨(x : ℤ) ^ 2, []⟩]⟩
  have hadd_nv : (Q.add eqX).numVars = 4 * m + 1 := by simp [IntPoly.add, hQ, eqX]
  have heqX_eval (z : Fin (4 * m + 1) → ℤ) :
      eqX.evalZ z = (z ⟨0, by omega⟩ - (x : ℤ)) ^ 2 := by
    simp [eqX, IntPoly.evalZ]
    ring
  have hQ_eval (z : Fin (4 * m + 1) → ℤ) :
      Q.evalZ (z ∘ Fin.cast hQ) =
        (q.evalZ (fun i =>
          if h0 : i.val = 0 then z ⟨0, by omega⟩
          else
            let k := i.val - 1
            z ⟨1 + 4 * k, by have := i.isLt; omega⟩ ^ 2 +
              z ⟨1 + 4 * k + 1, by have := i.isLt; omega⟩ ^ 2 +
              z ⟨1 + 4 * k + 2, by have := i.isLt; omega⟩ ^ 2 +
              z ⟨1 + 4 * k + 3, by have := i.isLt; omega⟩ ^ 2)) ^ 2 := by
    have hcomm : 1 + 4 * m = 4 * m + 1 := by omega
    have hm1 := IntPoly.evalZ_mul_same (n := 1 + 4 * m) (p := Q0) (q := Q0) hQ0 hQ0
      (z ∘ Fin.cast hcomm)
    have hsf := evalZ_substFourSquares q hq (z ∘ Fin.cast hcomm)
    have hQeq : Q.evalZ (z ∘ Fin.cast hQ) =
        (Q0.mul Q0).evalZ ((z ∘ Fin.cast hcomm) ∘
          Fin.cast (by simp [IntPoly.mul, hQ0])) := rfl
    rw [hQeq, hm1, hsf, sq]
    rfl
  constructor
  · intro hx
    have hx' : (fun _ : Fin 1 => x) ∈ {v : Fin 1 → ℕ | v 0 ∈ S} := hx
    obtain ⟨t, ht⟩ := (hp (fun _ => x)).mp hx'
    rw [hev x t] at ht
    have h4 : ∀ k : Fin m, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = t (vars k) :=
      fun k => Nat.sum_four_squares (t (vars k))
    choose a b c d habcd using h4
    let z : Fin (4 * m + 1) → ℤ := fun j =>
      if h0 : j.val = 0 then (x : ℤ)
      else
        let idx : Fin m := ⟨(j.val - 1) / 4, by have := j.isLt; omega⟩
        match (j.val - 1) % 4 with
        | 0 => (a idx : ℤ)
        | 1 => (b idx : ℤ)
        | 2 => (c idx : ℤ)
        | _ => (d idx : ℤ)
    refine ⟨z ∘ Fin.cast hadd_nv, ?_⟩
    rw [IntPoly.evalZ_add_same hQ (rfl : eqX.numVars = 4 * m + 1) z, hQ_eval z]
    simp only [Fin.cast_refl, Function.comp_id, heqX_eval z]
    have hz0 : z ⟨0, by omega⟩ = (x : ℤ) := by simp [z]
    have hq_eq : q.evalZ (fun i =>
        if h0 : i.val = 0 then z ⟨0, by omega⟩
        else
          let k := i.val - 1
          z ⟨1 + 4 * k, by have := i.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k + 1, by have := i.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k + 2, by have := i.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k + 3, by have := i.isLt; omega⟩ ^ 2) =
        q.evalZ (fun i =>
          if h : i.val = 0 then (x : ℤ)
          else (t (vars ⟨i.val - 1, by have := i.isLt; omega⟩) : ℤ)) := by
      congr 1
      funext i
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, hz0]
      · simp only [hi0, ↓reduceDIte]
        have hk : i.val - 1 < m := by have := i.isLt; omega
        have hzAt (j : ℕ) (hj : j < 4 * m + 1) (hj0 : j ≠ 0) :
            z ⟨j, hj⟩ = match (j - 1) % 4 with
              | 0 => (a ⟨(j - 1) / 4, by omega⟩ : ℤ)
              | 1 => (b ⟨(j - 1) / 4, by omega⟩ : ℤ)
              | 2 => (c ⟨(j - 1) / 4, by omega⟩ : ℤ)
              | _ => (d ⟨(j - 1) / 4, by omega⟩ : ℤ) := by
          simp only [z, hj0, ↓reduceDIte]
        have h1 : (1 + 4 * (i.val - 1) - 1) / 4 = i.val - 1 := by omega
        have h2 : (1 + 4 * (i.val - 1) + 1 - 1) / 4 = i.val - 1 := by omega
        have h3 : (1 + 4 * (i.val - 1) + 2 - 1) / 4 = i.val - 1 := by omega
        have h4' : (1 + 4 * (i.val - 1) + 3 - 1) / 4 = i.val - 1 := by omega
        have hm0 : (1 + 4 * (i.val - 1) - 1) % 4 = 0 := by omega
        have hm1 : (1 + 4 * (i.val - 1) + 1 - 1) % 4 = 1 := by omega
        have hm2 : (1 + 4 * (i.val - 1) + 2 - 1) % 4 = 2 := by omega
        have hm3 : (1 + 4 * (i.val - 1) + 3 - 1) % 4 = 3 := by omega
        have hsum : ((a ⟨i.val - 1, hk⟩ : ℤ) ^ 2 + (b ⟨i.val - 1, hk⟩ : ℤ) ^ 2 +
            (c ⟨i.val - 1, hk⟩ : ℤ) ^ 2 + (d ⟨i.val - 1, hk⟩ : ℤ) ^ 2) =
            (t (vars ⟨i.val - 1, hk⟩) : ℤ) := by
          exact_mod_cast habcd ⟨i.val - 1, hk⟩
        rw [hzAt _ _ (by omega), hzAt _ _ (by omega), hzAt _ _ (by omega), hzAt _ _ (by omega)]
        simp only [h1, h2, h3, h4', hm0, hm1, hm2, hm3]
        exact hsum
    rw [hq_eq, ht, hz0]
    ring
  · rintro ⟨z', hz'⟩
    let z : Fin (4 * m + 1) → ℤ := z' ∘ Fin.cast hadd_nv.symm
    have hz : (Q.add eqX).evalZ (z ∘ Fin.cast hadd_nv) = 0 := by
      have : z ∘ Fin.cast hadd_nv = z' := by funext i; simp [z]
      rwa [this]
    rw [IntPoly.evalZ_add_same hQ (rfl : eqX.numVars = 4 * m + 1) z, hQ_eval z] at hz
    simp only [Fin.cast_refl, Function.comp_id, heqX_eval z] at hz
    let zVal : Fin q.numVars → ℤ := fun i =>
      if h0 : i.val = 0 then z ⟨0, by omega⟩
      else
        let k := i.val - 1
        z ⟨1 + 4 * k, by have := i.isLt; omega⟩ ^ 2 +
          z ⟨1 + 4 * k + 1, by have := i.isLt; omega⟩ ^ 2 +
          z ⟨1 + 4 * k + 2, by have := i.isLt; omega⟩ ^ 2 +
          z ⟨1 + 4 * k + 3, by have := i.isLt; omega⟩ ^ 2
    have hsq1 : 0 ≤ (q.evalZ zVal) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (z ⟨0, by omega⟩ - (x : ℤ)) ^ 2 := sq_nonneg _
    have hzero1 : (q.evalZ zVal) ^ 2 = 0 := by linarith
    have hzero2 : (z ⟨0, by omega⟩ - (x : ℤ)) ^ 2 = 0 := by linarith
    have hz0 : z ⟨0, by omega⟩ = (x : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero2)
    have hq0 : q.evalZ zVal = 0 := sq_eq_zero_iff.mp hzero1
    let sqVal (k : Fin m) : ℕ :=
      (z ⟨1 + 4 * k.val, by have := k.isLt; omega⟩ ^ 2 +
        z ⟨1 + 4 * k.val + 1, by have := k.isLt; omega⟩ ^ 2 +
        z ⟨1 + 4 * k.val + 2, by have := k.isLt; omega⟩ ^ 2 +
        z ⟨1 + 4 * k.val + 3, by have := k.isLt; omega⟩ ^ 2).toNat
    have hsqVal_cast (k : Fin m) :
        (sqVal k : ℤ) =
          z ⟨1 + 4 * k.val, by have := k.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k.val + 1, by have := k.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k.val + 2, by have := k.isLt; omega⟩ ^ 2 +
            z ⟨1 + 4 * k.val + 3, by have := k.isLt; omega⟩ ^ 2 := by
      refine Int.toNat_of_nonneg ?_
      have := sq_nonneg (z ⟨1 + 4 * k.val, by have := k.isLt; omega⟩)
      have := sq_nonneg (z ⟨1 + 4 * k.val + 1, by have := k.isLt; omega⟩)
      have := sq_nonneg (z ⟨1 + 4 * k.val + 2, by have := k.isLt; omega⟩)
      have := sq_nonneg (z ⟨1 + 4 * k.val + 3, by have := k.isLt; omega⟩)
      linarith
    let t : β → ℕ := fun b =>
      if h : ∃ k : Fin m, vars k = b then sqVal h.choose else 0
    have ht_vars (k : Fin m) : t (vars k) = sqVal k := by
      have hex : ∃ k' : Fin m, vars k' = vars k := ⟨k, rfl⟩
      simp only [t, hex, ↓reduceDIte]
      have heq : hex.choose = k := hinj hex.choose_spec
      rw [heq]
    have hmem : (fun _ : Fin 1 => x) ∈ {v : Fin 1 → ℕ | v 0 ∈ S} := by
      rw [hp]
      refine ⟨t, ?_⟩
      rw [hev x t]
      convert hq0 using 2
      funext i
      dsimp only [zVal]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        exact hz0.symm
      · simp only [hi0, ↓reduceDIte]
        rw [ht_vars ⟨i.val - 1, by have := i.isLt; omega⟩, hsqVal_cast]
    exact hmem

/-! ### Undecidability of Hilbert's Tenth Problem -/

private theorem wordToNat_eq_foldr (w : List Bool) :
    wordToNat w = w.foldr Nat.bit 1 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_wordToNat]
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_nil, List.foldr_nil, Nat.not_lt_zero, ↓reduceDIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero i))]
      rfl
  | cons b bs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.foldr_cons, Nat.testBit_bit_succ, ih i, List.length_cons,
        Nat.add_lt_add_iff_right, List.getElem_cons_succ, Nat.add_right_cancel_iff]

/-- **Hilbert's Tenth Problem is Turing-undecidable** (`¬IsDecidable Hilbert10 encBits`), proved
unconditionally under standard Lean axioms by polynomial-time mapping reduction from
`Turing.MultiTapeTM.selfHaltingProblem`. -/
theorem hilbert10_undecidable : ¬IsDecidable Hilbert10 encBits := by
  have hS : Dioph {v : Fin 1 → ℕ |
      v 0 ∈ {n : ℕ | ∃ w : List Bool, wordToNat w = n ∧ w ∈ selfHaltingProblem}} :=
    dioph_selfHaltingProblem
  obtain ⟨n, Q, hQ, hiff⟩ := exists_intPoly_of_dioph hS
  let mkPoly (w : List Bool) : IntPoly :=
    Q.add ⟨n + 1,
      [⟨1, [0, 0]⟩, ⟨-2 * (wordToNat w : ℤ), [0]⟩, ⟨(wordToNat w : ℤ) ^ 2, []⟩]⟩
  have hword : ComputableInPolyTime wordToNat encBits encNat := by
    have happ : ComputableInPolyTime (fun w : List Bool => w ++ [true]) encBits encBits :=
      ComputableInPolyTime.bitsAppend .id' (ComputableInPolyTime.const [true])
    have henc (w : List Bool) : encNat (wordToNat w) = w ++ [true] := by
      rw [wordToNat_eq_foldr, encNat_apply, Nat.bits_foldr_bit_one]
    exact happ.of_enc_eq fun w => by simp [henc]
  have hZ : ComputableInPolyTime (fun w : List Bool => (wordToNat w : ℤ)) encBits encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hword
  have hterm1 : ComputableInPolyTime (fun _ : List Bool => (⟨1, [0, 0]⟩ : IntTerm))
      encBits encIntTerm := ComputableInPolyTime.const _
  have hterm2 : ComputableInPolyTime
      (fun w : List Bool => (⟨-2 * (wordToNat w : ℤ), [0]⟩ : IntTerm))
      encBits encIntTerm := by
    have hc : ComputableInPolyTime (fun w : List Bool => (-2 : ℤ) * (wordToNat w : ℤ))
        encBits encIntBin :=
      ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (-2 : ℤ)).prod hZ)
    have hp : ComputableInPolyTime
        (fun w : List Bool => ((-2 : ℤ) * (wordToNat w : ℤ), ([0] : List ℕ)))
        encBits (encPair encIntBin (encList encUnary)) :=
      hc.prod (ComputableInPolyTime.const [0])
    exact hp.of_enc_eq fun w => encIntTerm_apply ⟨-2 * (wordToNat w : ℤ), [0]⟩
  have hterm3 : ComputableInPolyTime
      (fun w : List Bool => (⟨(wordToNat w : ℤ) ^ 2, []⟩ : IntTerm))
      encBits encIntTerm := by
    have hc : ComputableInPolyTime (fun w : List Bool => (wordToNat w : ℤ) * (wordToNat w : ℤ))
        encBits encIntBin :=
      ComputableInPolyTime.intBin_mul.comp (hZ.prod hZ)
    have hp : ComputableInPolyTime
        (fun w : List Bool => ((wordToNat w : ℤ) ^ 2, ([] : List ℕ)))
        encBits (encPair encIntBin (encList encUnary)) :=
      (hc.of_enc_eq fun w => by simp [sq]).prod (ComputableInPolyTime.const [])
    exact hp.of_enc_eq fun w => encIntTerm_apply ⟨(wordToNat w : ℤ) ^ 2, []⟩
  have hterms : ComputableInPolyTime (fun w : List Bool => (mkPoly w).terms)
      encBits (encList encIntTerm) := by
    have ht3 : ComputableInPolyTime
        (fun w : List Bool => ([⟨(wordToNat w : ℤ) ^ 2, []⟩] : List IntTerm))
        encBits (encList encIntTerm) :=
      ((ComputableInPolyTime.cons encIntTerm).comp
        (hterm3.prod (ComputableInPolyTime.const ([] : List IntTerm)))).of_enc_eq fun _ => rfl
    have ht2 : ComputableInPolyTime
        (fun w : List Bool =>
          ([⟨-2 * (wordToNat w : ℤ), [0]⟩, ⟨(wordToNat w : ℤ) ^ 2, []⟩] : List IntTerm))
        encBits (encList encIntTerm) :=
      ((ComputableInPolyTime.cons encIntTerm).comp (hterm2.prod ht3)).of_enc_eq fun _ => rfl
    have htail : ComputableInPolyTime
        (fun w : List Bool =>
          ([⟨1, [0, 0]⟩, ⟨-2 * (wordToNat w : ℤ), [0]⟩, ⟨(wordToNat w : ℤ) ^ 2, []⟩] :
            List IntTerm))
        encBits (encList encIntTerm) :=
      ((ComputableInPolyTime.cons encIntTerm).comp (hterm1.prod ht2)).of_enc_eq fun _ => rfl
    exact ((ComputableInPolyTime.listAppend encIntTerm).comp
      ((ComputableInPolyTime.const Q.terms).prod htail)).of_enc_eq fun _ => rfl
  have hmk : ComputableInPolyTime mkPoly encBits encIntPoly := by
    have hnv : ComputableInPolyTime (fun w : List Bool => (mkPoly w).numVars) encBits encUnary :=
      ComputableInPolyTime.const (max Q.numVars (n + 1))
    exact (hnv.prod hterms).of_enc_eq fun w => encIntPoly_apply (mkPoly w)
  have hred : MappingReducible encBits encBits selfHaltingProblem Hilbert10 := by
    refine ⟨fun w => encIntPoly (mkPoly w),
      (ComputableInPolyTime.encoding_comp hmk).isComputable, fun w => ?_⟩
    rw [encIntPoly_mem_Hilbert10_iff, ← hiff (wordToNat w)]
    constructor
    · intro hw; exact ⟨w, rfl, hw⟩
    · rintro ⟨w', hw', hmem⟩
      exact (wordToNat_injective hw') ▸ hmem
  exact hred.not_isDecidable not_isDecidable_selfHaltingProblem

/-- Non-degenerate solvable (`x_0^2 - 4 = 0`) and unsolvable (`x_0^2 + 1 = 0`) instances of
`Hilbert10`. -/
theorem hilbert10_nontrivial_witness :
    encIntPoly ⟨1, [⟨1, [0, 0]⟩, ⟨-4, []⟩]⟩ ∈ Hilbert10 ∧
      encIntPoly ⟨1, [⟨1, [0, 0]⟩, ⟨1, []⟩]⟩ ∉ Hilbert10 := by
  constructor
  · rw [encIntPoly_mem_Hilbert10_iff]
    refine ⟨fun _ => 2, ?_⟩
    simp [IntPoly.evalZ]
  · rw [encIntPoly_mem_Hilbert10_iff]
    rintro ⟨x, hx⟩
    simp only [IntPoly.evalZ, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, zero_lt_one, ↓reduceDIte, mul_one, one_mul, add_zero] at hx
    nlinarith [sq_nonneg (x 0)]

end Papers.arxiv_2502_00680

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateResultantExt
public import Papers.arxiv_2511_05176.LocalFactors
public import Papers.arxiv_2511_05176.UnivarGcdProg

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Bivariate Polynomial Arithmetic, Reduction, Primitive Part, and Exact Division

Deterministic bivariate polynomial primitives over `F[X][Y]` in `FieldProg F`, with exact `.eval`
specifications and explicit polynomial `.cost` bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.bivarOfRows`, `Papers.arxiv_2511_05176.bivarAddProg`,
  `Papers.arxiv_2511_05176.bivarSubProg`, `Papers.arxiv_2511_05176.bivarMulProg`: row assembly
  and bivariate ring operations.
* `Papers.arxiv_2511_05176.bivarEvalXProg`, `Papers.arxiv_2511_05176.bivarEvalEvalProg`,
  `Papers.arxiv_2511_05176.bivarSubstYProg`, `Papers.arxiv_2511_05176.bivarFindDegYProg`,
  `Papers.arxiv_2511_05176.bivarIsZeroProg`, `Papers.arxiv_2511_05176.bivarHasseDerivProg`:
  specialization, evaluation, `Y`-substitution, `Y`-degree, zero test, and Hasse derivative.
* `Papers.arxiv_2511_05176.bivarModXSubCPowProg`, `Papers.arxiv_2511_05176.bivarPrimPartProg`,
  `Papers.arxiv_2511_05176.bivarExactDivProg`: reduction modulo `(X - C α) ^ M`, pure-`X`
  content / primitive part, and swell-free exact division in `F[X][Y]`.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`): Section 3
  ("Hasse derivatives and multiplicities", "Computing with polynomials") and Section 5.2
  (`\label{algo:det-gs-algo}`, pure-`X` content removal).
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate
universe u

/-! ### 1. Dense Bivariate Row Assembly -/

/-- Assembles `P ∈ F[X][Y]` from its ascending list of `Y`-coefficient rows `[p₀, p₁, ...]`. -/
noncomputable def bivarOfRows {F : Type u} [Field F] : List F[X] → F[X][Y]
  | [] => 0
  | p :: ps => C p + Y * bivarOfRows ps
private theorem bivarOfRows_eq_polyOfList {F : Type u} [Field F] :
    ∀ rows : List F[X], bivarOfRows rows = polyOfList rows
  | [] => by rw [bivarOfRows, polyOfList_nil]
  | p :: ps => by simp [bivarOfRows, bivarOfRows_eq_polyOfList ps]
@[simp] theorem bivarOfRows_nil {F : Type u} [Field F] : bivarOfRows ([] : List F[X]) = 0 := by rfl
@[simp] theorem bivarOfRows_cons {F : Type u} [Field F] (p : F[X]) (ps : List F[X]) :
    bivarOfRows (p :: ps) = C p + Y * bivarOfRows ps := by rfl
/-- The `j`-th `Y`-coefficient of `bivarOfRows rows` equals `rows.getD j 0`. -/
@[simp] theorem coeff_bivarOfRows {F : Type u} [Field F] (rows : List F[X]) (j : ℕ) :
    (bivarOfRows rows).coeff j = rows.getD j 0 := by
  rw [bivarOfRows_eq_polyOfList, coeff_polyOfList]
/-- Assembling `n` zero rows yields `0 : F[X][Y]`. -/
theorem bivarOfRows_replicate_zero {F : Type u} [Field F] (n : ℕ) :
    bivarOfRows (List.replicate n (0 : F[X])) = 0 := by
  rw [bivarOfRows_eq_polyOfList, polyOfList_replicate_zero]
/-- Incrementing row `k` of `rows` by `δ` adds `monomial k δ` to `bivarOfRows rows`. -/
theorem bivarOfRows_set_add {F : Type u} [Field F] (rows : List F[X]) (k : ℕ) (δ : F[X])
    (hk : k < rows.length) :
    bivarOfRows (rows.set k (rows.getD k 0 + δ)) = bivarOfRows rows + Polynomial.monomial k δ := by
  rw [bivarOfRows_eq_polyOfList, bivarOfRows_eq_polyOfList, polyOfList_set_add rows k δ hk]
/-- Assembling the first `dY + 1` `Y`-coefficient rows recovers `P` when `P.natDegree ≤ dY`. -/
theorem bivarOfRows_map_coeff {F : Type u} [Field F] (P : F[X][Y]) (dY : ℕ)
    (hP : P.natDegree ≤ dY) : bivarOfRows ((List.range (dY + 1)).map P.coeff) = P := by
  rw [bivarOfRows_eq_polyOfList, polyOfList_map_coeff P dY hP]
/-- Outer `Y`-degree bound for `bivarOfRows rows` from `rows.length ≤ dY + 1`. -/
theorem natDegree_bivarOfRows_le {F : Type u} [Field F] (rows : List F[X]) {dY : ℕ}
    (hlen : rows.length ≤ dY + 1) : (bivarOfRows rows).natDegree ≤ dY := by
  rw [bivarOfRows_eq_polyOfList]; exact natDegree_polyOfList_le rows hlen
/-- Inner `X`-degree bound for `bivarOfRows rows` from rowwise `natDegree ≤ dX`. -/
theorem degX_bivarOfRows_le {F : Type u} [Field F] (rows : List F[X]) {dX : ℕ}
    (hrows : ∀ p ∈ rows, p.natDegree ≤ dX) : degX (bivarOfRows rows) ≤ dX := by
  refine degX_le_iff.mpr fun j ↦ ?_; rw [coeff_bivarOfRows, List.getD_eq_getElem?_getD]
  cases h : rows[j]? with
  | none => simp
  | some p => exact hrows p (List.mem_of_getElem? h)
private lemma coeff_polyOfList_range_map {R : Type*} [Semiring R] (d : ℕ) (f : ℕ → R) (i : ℕ) :
    (polyOfList ((List.range (d + 1)).map f)).coeff i = if i ≤ d then f i else 0 := by
  rw [coeff_polyOfList, List.getD_eq_getElem?_getD]
  by_cases hi : i ≤ d
  · have hi' : i < d + 1 := by omega
    simp [hi, hi']
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi]
private lemma coeff_bivarOfRows_range_map {F : Type u} [Field F] (dY : ℕ) (f : ℕ → F[X]) (j : ℕ) :
    (bivarOfRows ((List.range (dY + 1)).map f)).coeff j = if j ≤ dY then f j else 0 := by
  rw [bivarOfRows_eq_polyOfList, coeff_polyOfList_range_map]

/-! ### 2. Bivariate Addition, Subtraction, and Multiplication -/

/-- Deterministic bivariate polynomial addition `P + Q` for `degX ≤ dX` and `natDegree ≤ dY`. -/
noncomputable def bivarAddProg {F : Type u} [Field F] (P Q : F[X][Y]) (dX dY : ℕ) :
    FieldProg F F[X][Y] :=
  (FieldProg.listMapProg (fun j ↦ polyAddProg (P.coeff j) (Q.coeff j) dX)
    (List.range (dY + 1))).map bivarOfRows
/-- Correctness of `bivarAddProg` when `degX P, degX Q ≤ dX` and `P.natDegree, Q.natDegree ≤ dY`. -/
theorem eval_bivarAddProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y]) (dX dY : ℕ)
    (hdXP : degX P ≤ dX) (hdYP : P.natDegree ≤ dY) (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY) :
    (bivarAddProg P Q dX dY).eval = P + Q := by
  simp only [bivarAddProg, FieldProg.eval_map, FieldProg.eval_listMapProg]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
  rw [coeff_bivarOfRows_range_map, coeff_add]
  split_ifs with hj
  · exact eval_polyAddProg _ _ dX ((coeff_natDegree_le_degX P j).trans hdXP)
      ((coeff_natDegree_le_degX Q j).trans hdXQ)
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
/-- Coefficientwise bivariate addition uses at most `(dX + 1) * (dY + 1)` field operations. -/
theorem cost_bivarAddProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y]) (dX dY : ℕ) :
    (bivarAddProg P Q dX dY).cost ≤ (dX + 1) * (dY + 1) := by
  have h := FieldProg.cost_listMapProg_le (fun j ↦ polyAddProg (P.coeff j) (Q.coeff j) dX)
    (List.range (dY + 1)) (dX + 1) (fun j _ ↦ cost_polyAddProg (P.coeff j) (Q.coeff j) dX)
  simp only [bivarAddProg, FieldProg.cost_map]; simp only [List.length_range] at h; nlinarith

/-- Deterministic bivariate polynomial subtraction `P - Q` for `degX ≤ dX` and `natDegree ≤ dY`. -/
noncomputable def bivarSubProg {F : Type u} [Field F] (P Q : F[X][Y]) (dX dY : ℕ) :
    FieldProg F F[X][Y] :=
  (FieldProg.listMapProg (fun j ↦ polySubProg (P.coeff j) (Q.coeff j) dX)
    (List.range (dY + 1))).map bivarOfRows
/-- Correctness of `bivarSubProg` when `degX P, degX Q ≤ dX` and `P.natDegree, Q.natDegree ≤ dY`. -/
theorem eval_bivarSubProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y]) (dX dY : ℕ)
    (hdXP : degX P ≤ dX) (hdYP : P.natDegree ≤ dY) (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY) :
    (bivarSubProg P Q dX dY).eval = P - Q := by
  simp only [bivarSubProg, FieldProg.eval_map, FieldProg.eval_listMapProg]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
  rw [coeff_bivarOfRows_range_map, coeff_sub]
  split_ifs with hj
  · exact eval_polySubProg _ _ dX ((coeff_natDegree_le_degX P j).trans hdXP)
      ((coeff_natDegree_le_degX Q j).trans hdXQ)
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
/-- Coefficientwise bivariate subtraction uses at most `(dX + 1) * (dY + 1)` field operations. -/
theorem cost_bivarSubProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y]) (dX dY : ℕ) :
    (bivarSubProg P Q dX dY).cost ≤ (dX + 1) * (dY + 1) := by
  have h := FieldProg.cost_listMapProg_le (fun j ↦ polySubProg (P.coeff j) (Q.coeff j) dX)
    (List.range (dY + 1)) (dX + 1) (fun j _ ↦ cost_polySubProg (P.coeff j) (Q.coeff j) dX)
  simp only [bivarSubProg, FieldProg.cost_map]; simp only [List.length_range] at h; nlinarith

private noncomputable def bivarMulMonomialProg {F : Type u} [Field F] (p : F[X]) (Q : F[X][Y])
    (i dX₁ dX₂ dY₂ : ℕ) : FieldProg F F[X][Y] :=
  (FieldProg.listMapProg (fun j ↦ polyMulProg p (Q.coeff j) dX₁ dX₂)
    (List.range (dY₂ + 1))).map fun rs ↦ Polynomial.monomial i (1 : F[X]) * bivarOfRows rs
private theorem eval_bivarMulMonomialProg {F : Type u} [Field F] [DecidableEq F] (p : F[X])
    (Q : F[X][Y]) (i dX₁ dX₂ dY₂ : ℕ) (hp : p.natDegree ≤ dX₁) (hdXQ : degX Q ≤ dX₂)
    (hdYQ : Q.natDegree ≤ dY₂) :
    (bivarMulMonomialProg p Q i dX₁ dX₂ dY₂).eval = Polynomial.monomial i p * Q := by
  simp only [bivarMulMonomialProg, FieldProg.eval_map, FieldProg.eval_listMapProg]
  have hrows : bivarOfRows ((List.range (dY₂ + 1)).map
      fun j ↦ (polyMulProg p (Q.coeff j) dX₁ dX₂).eval) = C p * Q := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    rw [coeff_bivarOfRows_range_map, coeff_C_mul]
    split_ifs with hj
    · exact eval_polyMulProg p (Q.coeff j) dX₁ dX₂ hp ((coeff_natDegree_le_degX Q j).trans hdXQ)
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
  have hmon : Polynomial.monomial i (1 : F[X]) * C p = Polynomial.monomial i p := by
    rw [← Polynomial.monomial_zero_left (a := p), Polynomial.monomial_mul_monomial,
      add_zero, one_mul]
  rw [hrows, ← mul_assoc, hmon]
private theorem cost_bivarMulMonomialProg {F : Type u} [Field F] [DecidableEq F] (p : F[X])
    (Q : F[X][Y]) (i dX₁ dX₂ dY₂ : ℕ) :
    (bivarMulMonomialProg p Q i dX₁ dX₂ dY₂).cost ≤ 2 * (dX₁ + 1) * (dX₂ + 1) * (dY₂ + 1) := by
  have h := FieldProg.cost_listMapProg_le (fun j ↦ polyMulProg p (Q.coeff j) dX₁ dX₂)
    (List.range (dY₂ + 1)) (2 * (dX₁ + 1) * (dX₂ + 1))
    (fun j _ ↦ cost_polyMulProg p (Q.coeff j) dX₁ dX₂)
  simp only [bivarMulMonomialProg, FieldProg.cost_map]; simp only [List.length_range] at h
  linarith [mul_comm (dY₂ + 1) (2 * (dX₁ + 1) * (dX₂ + 1))]
/-- Deterministic bivariate polynomial multiplication `P * Q` via convolution in `Y`. -/
noncomputable def bivarMulProg {F : Type u} [Field F] (P Q : F[X][Y]) (dX₁ dY₁ dX₂ dY₂ : ℕ) :
    FieldProg F F[X][Y] :=
  FieldProg.rangeFoldProg (dY₁ + 1)
    (fun i acc ↦ (bivarMulMonomialProg (P.coeff i) Q i dX₁ dX₂ dY₂).bind fun term ↦
      bivarAddProg acc term (dX₁ + dX₂) (dY₁ + dY₂)) 0
/-- Correctness of `bivarMulProg` under componentwise `(dX₁, dY₁)` and `(dX₂, dY₂)` bounds. -/
theorem eval_bivarMulProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y])
    (dX₁ dY₁ dX₂ dY₂ : ℕ) (hdXP : degX P ≤ dX₁) (hdYP : P.natDegree ≤ dY₁)
    (hdXQ : degX Q ≤ dX₂) (hdYQ : Q.natDegree ≤ dY₂) :
    (bivarMulProg P Q dX₁ dY₁ dX₂ dY₂).eval = P * Q := by
  have hfold : ∀ m ≤ dY₁ + 1,
      let acc := (FieldProg.rangeFoldProg m
        (fun i a ↦ (bivarMulMonomialProg (P.coeff i) Q i dX₁ dX₂ dY₂).bind fun term ↦
          bivarAddProg a term (dX₁ + dX₂) (dY₁ + dY₂)) 0).eval
      degX acc ≤ dX₁ + dX₂ ∧ acc.natDegree ≤ dY₁ + dY₂ ∧
        acc = ∑ i ∈ Finset.range m, Polynomial.monomial i (P.coeff i) * Q := by
    intro m hm; induction m with
    | zero => simp
    | succ i ih =>
      obtain ⟨hdXa, hdYa, heqa⟩ := ih (Nat.le_of_succ_le hm)
      have hPi : (P.coeff i).natDegree ≤ dX₁ := (coeff_natDegree_le_degX P i).trans hdXP
      have htermX : degX (Polynomial.monomial i (P.coeff i) * Q) ≤ dX₁ + dX₂ :=
        (degX_mul_le _ _).trans (Nat.add_le_add ((degX_monomial_le i _).trans hPi) hdXQ)
      have htermY : (Polynomial.monomial i (P.coeff i) * Q).natDegree ≤ dY₁ + dY₂ :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          ((Polynomial.natDegree_monomial_le (P.coeff i)).trans (by omega)) hdYQ)
      simp only [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind,
        eval_bivarMulMonomialProg (P.coeff i) Q i dX₁ dX₂ dY₂ hPi hdXQ hdYQ,
        eval_bivarAddProg _ _ (dX₁ + dX₂) (dY₁ + dY₂) hdXa hdYa htermX htermY]
      exact ⟨(degX_add_le _ _).trans (max_le hdXa htermX),
        (Polynomial.natDegree_add_le _ _).trans (max_le hdYa htermY),
        by rw [heqa, Finset.sum_range_succ]⟩
  rw [bivarMulProg, (hfold (dY₁ + 1) le_rfl).2.2, ← Finset.sum_mul,
    ← Polynomial.as_sum_range' P (dY₁ + 1) (Nat.lt_succ_of_le hdYP)]
/-- Bivariate multiplication uses at most `3 * (dX₁ + dX₂ + 1) ^ 2 * (dY₁ + dY₂ + 1) ^ 2` ops. -/
theorem cost_bivarMulProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y])
    (dX₁ dY₁ dX₂ dY₂ : ℕ) :
    (bivarMulProg P Q dX₁ dY₁ dX₂ dY₂).cost ≤ 3 * (dX₁ + dX₂ + 1) ^ 2 * (dY₁ + dY₂ + 1) ^ 2 := by
  set BX := dX₁ + dX₂ + 1; set BY := dY₁ + dY₂ + 1
  have hx : 2 * (dX₁ + 1) * (dX₂ + 1) ≤ 2 * BX ^ 2 := by dsimp [BX]; nlinarith
  have hy : dY₂ + 1 ≤ BY := by dsimp [BY]; omega
  have h := FieldProg.cost_rangeFoldProg_le_of_inv (fun _ ↦ True) (dY₁ + 1)
    (fun i acc ↦ (bivarMulMonomialProg (P.coeff i) Q i dX₁ dX₂ dY₂).bind fun term ↦
      bivarAddProg acc term (dX₁ + dX₂) (dY₁ + dY₂)) 0 (3 * BX ^ 2 * BY) trivial
    (fun i _ acc _ ↦ ⟨trivial, by
      rw [FieldProg.cost_bind]
      have h1 := (cost_bivarMulMonomialProg (P.coeff i) Q i dX₁ dX₂ dY₂).trans
        (Nat.mul_le_mul hx hy)
      have h2 := (cost_bivarAddProg acc
        (bivarMulMonomialProg (P.coeff i) Q i dX₁ dX₂ dY₂).eval (dX₁ + dX₂) (dY₁ + dY₂)).trans
        (Nat.mul_le_mul_right BY (show BX ≤ BX ^ 2 by nlinarith))
      change _ + _ ≤ 3 * BX ^ 2 * BY; linarith⟩)
  rw [bivarMulProg]
  exact h.2.trans (by
    calc (dY₁ + 1) * (3 * BX ^ 2 * BY) = 3 * BX ^ 2 * ((dY₁ + 1) * BY) := by ring
      _ ≤ 3 * BX ^ 2 * BY ^ 2 := Nat.mul_le_mul_left _ (by dsimp [BY]; nlinarith))

/-! ### 3. Partial `X`-Specialization, Point Evaluation, and `Y`-Substitution -/

/-- Deterministic partial specialization `evalBivarXRingHom α P = P(α, Y) ∈ F[X]`. -/
noncomputable def bivarEvalXProg {F : Type u} [Field F] (P : F[X][Y]) (α : F) (dX dY : ℕ) :
    FieldProg F F[X] :=
  (FieldProg.listMapProg (fun j ↦ polyEvalProg (P.coeff j) α dX)
    (List.range (dY + 1))).map polyOfList
/-- Correctness of `bivarEvalXProg` when `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
theorem eval_bivarEvalXProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α : F)
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (bivarEvalXProg P α dX dY).eval = evalBivarXRingHom α P := by
  have hspec : (evalBivarXRingHom α P).natDegree ≤ dY := by
    rw [evalBivarXRingHom_apply]; exact Polynomial.natDegree_map_le.trans hdY
  simp only [bivarEvalXProg, FieldProg.eval_map, FieldProg.eval_listMapProg]
  have hmap : ((List.range (dY + 1)).map fun j ↦ (polyEvalProg (P.coeff j) α dX).eval) =
      (List.range (dY + 1)).map (evalBivarXRingHom α P).coeff := List.map_congr_left fun j _ ↦ by
    rw [eval_polyEvalProg (P.coeff j) α dX ((coeff_natDegree_le_degX P j).trans hdX),
      coeff_evalBivarXRingHom]
  rw [hmap, polyOfList_map_coeff (evalBivarXRingHom α P) dY hspec]
/-- Partial specialization `bivarEvalXProg P α dX dY` uses at most `2 * (dX + 1) * (dY + 1)` ops. -/
theorem cost_bivarEvalXProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α : F)
    (dX dY : ℕ) : (bivarEvalXProg P α dX dY).cost ≤ 2 * (dX + 1) * (dY + 1) := by
  have h := FieldProg.cost_listMapProg_le (fun j ↦ polyEvalProg (P.coeff j) α dX)
    (List.range (dY + 1)) (2 * (dX + 1)) (fun j _ ↦ cost_polyEvalProg (P.coeff j) α dX)
  simp only [bivarEvalXProg, FieldProg.cost_map]; simp only [List.length_range] at h; linarith

/-- Deterministic bivariate point evaluation `P.evalEval α β = P(α, β) ∈ F`. -/
noncomputable def bivarEvalEvalProg {F : Type u} [Field F] (P : F[X][Y]) (α β : F) (dX dY : ℕ) :
    FieldProg F F :=
  (bivarEvalXProg P α dX dY).bind fun pα ↦ polyEvalProg pα β dY
/-- Correctness of `bivarEvalEvalProg` when `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
theorem eval_bivarEvalEvalProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (bivarEvalEvalProg P α β dX dY).eval = P.evalEval α β := by
  have hspec : (evalBivarXRingHom α P).natDegree ≤ dY := by
    rw [evalBivarXRingHom_apply]; exact Polynomial.natDegree_map_le.trans hdY
  rw [bivarEvalEvalProg, FieldProg.eval_bind, eval_bivarEvalXProg P α dX dY hdX hdY,
    eval_polyEvalProg _ β dY hspec, eval_evalBivarXRingHom]
/-- Point evaluation `bivarEvalEvalProg P α β dX dY` uses at most `4 * (dX + 1) * (dY + 1)` ops. -/
theorem cost_bivarEvalEvalProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) : (bivarEvalEvalProg P α β dX dY).cost ≤ 4 * (dX + 1) * (dY + 1) := by
  rw [bivarEvalEvalProg, FieldProg.cost_bind]
  nlinarith [cost_bivarEvalXProg P α dX dY, cost_polyEvalProg (bivarEvalXProg P α dX dY).eval β dY]

private noncomputable def substHornerAux {F : Type u} [Field F] (P : F[X][Y]) (φ : F[X])
    (D dφ : ℕ) : ℕ → F[X] → FieldProg F F[X]
  | 0, acc => .pure acc
  | k + 1, acc =>
      (polyMulProg acc φ D dφ).bind fun prod ↦
        (polyAddProg prod (P.coeff k) D).bind fun acc' ↦ substHornerAux P φ D dφ k acc'
private theorem eval_substHornerAux {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y])
    (φ : F[X]) (dX dY dφ k : ℕ) (hdX : degX P ≤ dX) (hdφ : φ.natDegree ≤ dφ) (hk : k ≤ dY)
    (acc : F[X]) (hacc : acc.natDegree ≤ dX + (dY - k) * dφ) :
    (substHornerAux P φ (dX + dY * dφ) dφ k acc).eval =
      acc * φ ^ k + ∑ j ∈ Finset.range k, P.coeff j * φ ^ j := by
  set D := dX + dY * dφ; induction k generalizing acc with
  | zero => simp [substHornerAux]
  | succ j ih =>
    have haccD : acc.natDegree ≤ D :=
      hacc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right dφ (by omega)) dX)
    have hsub : dY - (j + 1) + 1 = dY - j := by omega
    have hprod_deg : (acc * φ).natDegree ≤ dX + (dY - j) * dφ :=
      Polynomial.natDegree_mul_le.trans (by nlinarith [hacc, hdφ, hsub])
    have hprodD : (acc * φ).natDegree ≤ D :=
      hprod_deg.trans (Nat.add_le_add_left (Nat.mul_le_mul_right dφ (by omega)) dX)
    have hPj : (P.coeff j).natDegree ≤ dX := (coeff_natDegree_le_degX P j).trans hdX
    have hacc' : (acc * φ + P.coeff j).natDegree ≤ dX + (dY - j) * dφ :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hprod_deg (hPj.trans (Nat.le_add_right _ _)))
    simp only [substHornerAux, FieldProg.eval_bind, eval_polyMulProg acc φ D dφ haccD hdφ,
      eval_polyAddProg _ (P.coeff j) D hprodD (hPj.trans (Nat.le_add_right _ _)),
      ih (by omega) _ hacc', Finset.sum_range_succ, pow_succ]
    ring
private theorem cost_substHornerAux {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y])
    (φ : F[X]) (D dφ k : ℕ) (acc : F[X]) :
    (substHornerAux P φ D dφ k acc).cost ≤ k * (3 * (D + 1) * (dφ + 1)) := by
  induction k generalizing acc with
  | zero => simp [substHornerAux]
  | succ j ih =>
    rw [substHornerAux, FieldProg.cost_bind, FieldProg.cost_bind]
    nlinarith [cost_polyMulProg acc φ D dφ,
      cost_polyAddProg (polyMulProg acc φ D dφ).eval (P.coeff j) D,
      ih (polyAddProg (polyMulProg acc φ D dφ).eval (P.coeff j) D).eval]
/-- Deterministic `Y`-substitution `P.eval φ = P(X, φ(X)) ∈ F[X]` via Horner's rule in `Y`. -/
noncomputable def bivarSubstYProg {F : Type u} [Field F] (P : F[X][Y]) (φ : F[X])
    (dX dY dφ : ℕ) : FieldProg F F[X] :=
  substHornerAux P φ (dX + dY * dφ) dφ dY (P.coeff dY)
/-- Correctness of `bivarSubstYProg` when `degX P ≤ dX`, `P.natDegree ≤ dY`, `φ.natDegree ≤ dφ`. -/
theorem eval_bivarSubstYProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (φ : F[X])
    (dX dY dφ : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) (hdφ : φ.natDegree ≤ dφ) :
    (bivarSubstYProg P φ dX dY dφ).eval = P.eval φ := by
  have hinit : (P.coeff dY).natDegree ≤ dX + (dY - dY) * dφ := by
    simpa using (coeff_natDegree_le_degX P dY).trans hdX
  rw [bivarSubstYProg, eval_substHornerAux P φ dX dY dφ dY hdX hdφ le_rfl (P.coeff dY) hinit,
    add_comm, ← Finset.sum_range_succ, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdY)]
/-- Horner `Y`-substitution uses at most `3 * (dY + 1) ^ 2 * (dX + (dY + 1) * dφ + 1) ^ 2` ops. -/
theorem cost_bivarSubstYProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (φ : F[X])
    (dX dY dφ : ℕ) :
    (bivarSubstYProg P φ dX dY dφ).cost ≤ 3 * (dY + 1) ^ 2 * (dX + (dY + 1) * dφ + 1) ^ 2 := by
  set D := dX + dY * dφ; set B := dX + (dY + 1) * dφ + 1
  have hDB : D + 1 ≤ B := by dsimp [D, B]; nlinarith
  have hdφB : dφ + 1 ≤ B := by dsimp [B]; nlinarith
  rw [bivarSubstYProg]
  calc (substHornerAux P φ D dφ dY (P.coeff dY)).cost
      ≤ dY * (3 * (D + 1) * (dφ + 1)) := cost_substHornerAux P φ D dφ dY (P.coeff dY)
    _ ≤ (dY + 1) ^ 2 * (3 * B ^ 2) := Nat.mul_le_mul (by nlinarith) (by nlinarith)
    _ = 3 * (dY + 1) ^ 2 * B ^ 2 := by ring

/-! ### 4. Bivariate `Y`-Degree Detection, Zero Check, and Hasse Derivative -/

/-- Deterministically locates `some P.natDegree` (or `none` if `P = 0`) when `degX P ≤ dX` and
`P.natDegree ≤ dY`. -/
noncomputable def bivarFindDegYProg {F : Type u} [Field F] (P : F[X][Y]) (dX : ℕ) :
    ℕ → FieldProg F (Option ℕ)
  | 0 => (polyFindDegProg (P.coeff 0) dX).map fun opt ↦ if opt.isNone then none else some 0
  | k + 1 =>
      (polyFindDegProg (P.coeff (k + 1)) dX).bind fun opt ↦
        if opt.isNone then bivarFindDegYProg P dX k else .pure (some (k + 1))
/-- Correctness of `bivarFindDegYProg` when `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
theorem eval_bivarFindDegYProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (dX dY : ℕ)
    (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (bivarFindDegYProg P dX dY).eval = if P = 0 then none else some P.natDegree := by
  induction dY with
  | zero =>
    have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdY
    rw [bivarFindDegYProg, FieldProg.eval_map,
      eval_polyFindDegProg (P.coeff 0) dX ((coeff_natDegree_le_degX P 0).trans hdX)]
    by_cases hc0 : P.coeff 0 = 0
    · simp [show P = 0 by rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, hc0, map_zero]]
    · simp [hc0, show P ≠ 0 from fun h ↦ hc0 (by simp [h]), hP0]
  | succ k ih =>
    rw [bivarFindDegYProg, FieldProg.eval_bind,
      eval_polyFindDegProg _ dX ((coeff_natDegree_le_degX P (k + 1)).trans hdX)]
    by_cases hck : P.coeff (k + 1) = 0
    · have hPk : P.natDegree ≤ k := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
        by_cases hnk : n = k + 1
        · exact hnk ▸ hck
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hck, ih hPk]
    · simp [hck, show P ≠ 0 from fun h ↦ hck (by simp [h]),
        le_antisymm hdY (Polynomial.le_natDegree_of_ne_zero hck)]
/-- Outer `Y`-degree detection uses at most `(dX + 1) * (dY + 1)` zero-test operations. -/
theorem cost_bivarFindDegYProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (dX dY : ℕ) :
    (bivarFindDegYProg P dX dY).cost ≤ (dX + 1) * (dY + 1) := by
  induction dY with
  | zero => simpa [bivarFindDegYProg] using cost_polyFindDegProg (P.coeff 0) dX
  | succ k ih =>
    rw [bivarFindDegYProg, FieldProg.cost_bind]
    have h1 := cost_polyFindDegProg (P.coeff (k + 1)) dX
    by_cases h : (polyFindDegProg (P.coeff (k + 1)) dX).eval.isNone <;> simp [h] <;> nlinarith

/-- Deterministic bivariate zero test `decide (P = 0)` for `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
noncomputable def bivarIsZeroProg {F : Type u} [Field F] (P : F[X][Y]) (dX dY : ℕ) :
    FieldProg F Bool :=
  (bivarFindDegYProg P dX dY).map Option.isNone
/-- Correctness of `bivarIsZeroProg` when `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
theorem eval_bivarIsZeroProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (dX dY : ℕ)
    (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (bivarIsZeroProg P dX dY).eval = decide (P = 0) := by
  rw [bivarIsZeroProg, FieldProg.eval_map, eval_bivarFindDegYProg P dX dY hdX hdY]
  by_cases h : P = 0 <;> simp [h]
/-- Bivariate zero check `bivarIsZeroProg P dX dY` uses at most `(dX + 1) * (dY + 1)` operations. -/
theorem cost_bivarIsZeroProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (dX dY : ℕ) :
    (bivarIsZeroProg P dX dY).cost ≤ (dX + 1) * (dY + 1) := by
  simpa [bivarIsZeroProg] using cost_bivarFindDegYProg P dX dY

/-- Deterministic bivariate Hasse derivative `bivarHasseDeriv e₁ e₂ P` via `FieldProg.mulOp`. -/
noncomputable def bivarHasseDerivProg {F : Type u} [Field F] (e₁ e₂ : ℕ) (P : F[X][Y])
    (dX dY : ℕ) : FieldProg F F[X][Y] :=
  (FieldProg.listMapProg
    (fun j ↦ (FieldProg.listMapProg
      (fun i ↦ FieldProg.mulOp ((((j + e₂).choose e₂ * (i + e₁).choose e₁ : ℕ) : F))
        ((P.coeff (j + e₂)).coeff (i + e₁)))
      (List.range (dX + 1))).map polyOfList)
    (List.range (dY + 1))).map bivarOfRows
/-- Correctness of `bivarHasseDerivProg` when `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
theorem eval_bivarHasseDerivProg {F : Type u} [Field F] [DecidableEq F] (e₁ e₂ : ℕ) (P : F[X][Y])
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (bivarHasseDerivProg e₁ e₂ P dX dY).eval = bivarHasseDeriv e₁ e₂ P := by
  have hdY' : (bivarHasseDeriv e₁ e₂ P).natDegree ≤ dY :=
    (natDegree_bivarHasseDeriv_le e₁ e₂ P).trans (by omega)
  have hdX' : degX (bivarHasseDeriv e₁ e₂ P) ≤ dX :=
    (degX_bivarHasseDeriv_le e₁ e₂ P).trans (by omega)
  simp only [bivarHasseDerivProg, FieldProg.eval_map, FieldProg.eval_listMapProg,
    FieldProg.eval_mulOp]
  ext j i
  rw [coeff_bivarOfRows_range_map]
  split_ifs with hj
  · rw [coeff_polyOfList_range_map]
    split_ifs with hi
    · rw [coeff_coeff_bivarHasseDeriv, Nat.cast_mul]; ring
    · have hdeg_j := (coeff_natDegree_le_degX (bivarHasseDeriv e₁ e₂ P) j).trans hdX'
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · have hj0 : (bivarHasseDeriv e₁ e₂ P).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hj0]
/-- Bivariate Hasse derivative uses at most `(dX + 1) * (dY + 1)` field multiplications. -/
theorem cost_bivarHasseDerivProg {F : Type u} [Field F] [DecidableEq F] (e₁ e₂ : ℕ) (P : F[X][Y])
    (dX dY : ℕ) : (bivarHasseDerivProg e₁ e₂ P dX dY).cost ≤ (dX + 1) * (dY + 1) := by
  have h := FieldProg.cost_listMapProg_le
    (fun j ↦ (FieldProg.listMapProg
      (fun i ↦ FieldProg.mulOp ((((j + e₂).choose e₂ * (i + e₁).choose e₁ : ℕ) : F))
        ((P.coeff (j + e₂)).coeff (i + e₁)))
      (List.range (dX + 1))).map polyOfList) (List.range (dY + 1)) (dX + 1)
    (fun j _ ↦ by
      simpa using FieldProg.cost_listMapProg_le _ (List.range (dX + 1)) 1
        (fun _ _ ↦ (FieldProg.cost_mulOp _ _).le))
  simp only [bivarHasseDerivProg, FieldProg.cost_map]; simp only [List.length_range] at h; nlinarith

/-! ### 5. Bivariate Modular Reduction Modulo `(X - C α) ^ M` -/

/-- Deterministic coefficientwise reduction of `P ∈ F[X][Y]` modulo `(X - C α) ^ M`. -/
noncomputable def bivarModXSubCPowProg {F : Type u} [Field F] (P : F[X][Y]) (α : F)
    (M dX dY : ℕ) : FieldProg F F[X][Y] :=
  (FieldProg.listMapProg (fun j ↦ polyModMonicPowProg (P.coeff j) α M dX)
    (List.range (dY + 1))).map bivarOfRows
/-- Rowwise remainder identity for `bivarModXSubCPowProg` under `(dX, dY)` degree bounds. -/
theorem coeff_eval_bivarModXSubCPowProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y])
    (α : F) (M dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) (j : ℕ) :
    (bivarModXSubCPowProg P α M dX dY).eval.coeff j =
      P.coeff j %ₘ ((Polynomial.X - Polynomial.C α) ^ M) := by
  simp only [bivarModXSubCPowProg, FieldProg.eval_map, FieldProg.eval_listMapProg,
    coeff_bivarOfRows_range_map]
  split_ifs with hj
  · exact eval_polyModMonicPowProg (P.coeff j) α M dX ((coeff_natDegree_le_degX P j).trans hdX)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.zero_modByMonic]
/-- Congruence, `Y`-degree, and `X`-degree guarantees for `bivarModXSubCPowProg`. -/
theorem bivarModXSubCPowProg_spec {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α : F)
    (M dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    let R := (bivarModXSubCPowProg P α M dX dY).eval
    C ((Polynomial.X - Polynomial.C α) ^ M) ∣ (P - R) ∧
      R.natDegree ≤ P.natDegree ∧ (1 ≤ M → degX R ≤ M - 1) := by
  have hm_monic : ((Polynomial.X - Polynomial.C α) ^ M).Monic := (Polynomial.monic_X_sub_C α).pow M
  have hm_deg : ((Polynomial.X - Polynomial.C α) ^ M).natDegree = M := by
    simp [(Polynomial.monic_X_sub_C α).natDegree_pow]
  have hcoeff := coeff_eval_bivarModXSubCPowProg P α M dX dY hdX hdY
  refine ⟨?_, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_,
    fun hM ↦ degX_le_iff.mpr fun j ↦ ?_⟩
  · rw [Polynomial.C_dvd_iff_dvd_coeff]; intro j; rw [coeff_sub, hcoeff j]
    exact ⟨P.coeff j /ₘ ((Polynomial.X - Polynomial.C α) ^ M), by
      have hd := Polynomial.modByMonic_add_div (P.coeff j) ((Polynomial.X - Polynomial.C α) ^ M)
      linear_combination -hd⟩
  · rw [hcoeff j, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.zero_modByMonic]
  · rw [hcoeff j]
    by_cases hrem0 : P.coeff j %ₘ ((Polynomial.X - Polynomial.C α) ^ M) = 0
    · simp [hrem0]
    · have hlt := Polynomial.degree_modByMonic_lt (P.coeff j) hm_monic
      rw [Polynomial.degree_eq_natDegree hrem0, Polynomial.degree_eq_natDegree hm_monic.ne_zero,
        hm_deg, Nat.cast_lt] at hlt; omega
/-- Modular reduction modulo `(X - C α) ^ M` uses at most `10 * (dY + 1) * (dX + M + 1) ^ 3` ops. -/
theorem cost_bivarModXSubCPowProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α : F)
    (M dX dY : ℕ) : (bivarModXSubCPowProg P α M dX dY).cost ≤ 10 * (dY + 1) * (dX + M + 1) ^ 3 := by
  have h := FieldProg.cost_listMapProg_le (fun j ↦ polyModMonicPowProg (P.coeff j) α M dX)
    (List.range (dY + 1)) (10 * (dX + M + 1) ^ 3)
    (fun j _ ↦ cost_polyModMonicPowProg (P.coeff j) α M dX)
  simp only [bivarModXSubCPowProg, FieldProg.cost_map]; simp only [List.length_range] at h; linarith

/-! ### 6. Bivariate `X`-Content and Primitive Part (`bivarPrimPartProg`) -/

/-- Deterministic computation of the monic pure-`X` content `c` and primitive part `P'` of
`P ∈ F[X][Y]` when `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
noncomputable def bivarPrimPartProg {F : Type u} [Field F] (P : F[X][Y]) (dX dY : ℕ) :
    FieldProg F (F[X] × F[X][Y]) :=
  let rows := (List.range (dY + 1)).map P.coeff
  (polyListGcdProg rows dX).bind fun c ↦
    (polyFindDegProg c dX).bind fun optC ↦
      if optC.isNone then .pure (0, 0)
      else (FieldProg.listMapProg (fun p ↦ (polyDivModBoundedProg p c dX dX).map Prod.fst)
        rows).map fun qrows ↦ (c, bivarOfRows qrows)
/-- Full specification of `bivarPrimPartProg` when `degX P ≤ dX` and `P.natDegree ≤ dY`. -/
theorem bivarPrimPartProg_spec {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (dX dY : ℕ)
    (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    let res := (bivarPrimPartProg P dX dY).eval
    if P = 0 then res = (0, 0)
    else
      res.1.Monic ∧ C res.1 * res.2 = P ∧ res.2.IsPrimitive ∧
        Associated res.2 P.primPart ∧ res.2.natDegree = P.natDegree ∧ degX res.2 ≤ degX P := by
  set rows := (List.range (dY + 1)).map P.coeff
  have hrows : ∀ p ∈ rows, p.natDegree ≤ dX := fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact (coeff_natDegree_le_degX P j).trans hdX
  obtain ⟨hc_deg, hc_dvd, hc_univ, hc_zero, hc_mon⟩ := polyListGcdProg_spec rows dX hrows
  set c := (polyListGcdProg rows dX).eval
  by_cases hP0 : P = 0
  · subst hP0
    have hc0 : c = 0 := hc_zero.mpr fun p hp ↦ by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; simp
    rw [bivarPrimPartProg, FieldProg.eval_bind, show (polyListGcdProg _ dX).eval = c from rfl,
      FieldProg.eval_bind, eval_polyFindDegProg c dX hc_deg]; simp [hc0]
  · simp only [hP0, ↓reduceIte]
    have hex_nz : ∃ p ∈ rows, p ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hP0
      rw [← bivarOfRows_map_coeff P dY hdY]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rw [coeff_bivarOfRows_range_map, coeff_zero]
      split_ifs with hj
      · exact hnot _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
      · rfl
    have hc_monic : c.Monic := hc_mon hex_nz
    have hc0 : c ≠ 0 := hc_monic.ne_zero
    set P' := bivarOfRows (rows.map fun p ↦ p / c)
    have hev : (bivarPrimPartProg P dX dY).eval = (c, P') := by
      rw [bivarPrimPartProg, FieldProg.eval_bind, show (polyListGcdProg rows dX).eval = c from rfl,
        FieldProg.eval_bind, eval_polyFindDegProg c dX hc_deg]
      simp only [hc0, ↓reduceIte, Option.isNone_some, Bool.false_eq_true, FieldProg.eval_map,
        FieldProg.eval_listMapProg]
      exact Prod.ext rfl (congrArg bivarOfRows (List.map_congr_left fun p hp ↦ by
        rw [eval_polyDivModBoundedProg p c dX dX (hrows p hp) hc_deg hc0]))
    rw [hev]; dsimp only
    have hmul_eq : C c * P' = P := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rw [coeff_C_mul, show P' = bivarOfRows ((List.range (dY + 1)).map fun i ↦ P.coeff i / c) by
        simp [P', rows, List.map_map, Function.comp_def], coeff_bivarOfRows_range_map]
      split_ifs with hj
      · exact EuclideanDomain.mul_div_cancel' hc0
          (hc_dvd _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))
      · rw [mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hP'0 : P' ≠ 0 := fun h0 ↦ hP0 (by rw [← hmul_eq, h0, mul_zero])
    have hP'_prim : P'.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦ by
      rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
      exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hc0).mp (by
        simpa using hc_univ (c * r) fun p hp ↦ by
          rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
          have hcj : c * P'.coeff j = P.coeff j := by
            simpa [coeff_C_mul] using congrArg (fun Q : F[X][Y] ↦ Q.coeff j) hmul_eq
          exact hcj ▸ mul_dvd_mul_left c (hr j)))
    have hassoc : Associated P' P.primPart := by
      obtain ⟨u, hu⟩ := associated_of_dvd_dvd
        (Polynomial.dvd_content_iff_C_dvd.mpr ⟨P', hmul_eq.symm⟩)
        (hc_univ P.content fun p hp ↦ by
          rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact Polynomial.content_dvd_coeff j)
      have hP'_eq : P' = C (u : F[X]) * P.primPart :=
        mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hc0) (by
          calc C c * P' = P := hmul_eq
            _ = C P.content * P.primPart := P.eq_C_content_mul_primPart
            _ = C c * (C (u : F[X]) * P.primPart) := by rw [← hu, map_mul, mul_assoc])
      exact Associated.symm ⟨Units.map Polynomial.C.toMonoidHom u, by simp [hP'_eq, mul_comm]⟩
    have hdeg_eq : P'.natDegree = P.natDegree := by
      rw [← hmul_eq, Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc0) hP'0,
        Polynomial.natDegree_C, zero_add]
    exact ⟨hc_monic, hmul_eq, hP'_prim, hassoc, hdeg_eq,
      degX_of_dvd ⟨C c, by rw [mul_comm]; exact hmul_eq.symm⟩ hP0⟩
/-- Primitive-part computation uses at most `490 * (dY + 1) * (dX + 1) ^ 3` field operations. -/
theorem cost_bivarPrimPartProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (dX dY : ℕ)
    (hdX : degX P ≤ dX) : (bivarPrimPartProg P dX dY).cost ≤ 490 * (dY + 1) * (dX + 1) ^ 3 := by
  set rows := (List.range (dY + 1)).map P.coeff
  have hrows : ∀ p ∈ rows, p.natDegree ≤ dX := fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact (coeff_natDegree_le_degX P j).trans hdX
  obtain ⟨hc_deg, _, _, _, _⟩ := polyListGcdProg_spec rows dX hrows
  have hgcd_cost := cost_polyListGcdProg rows dX hrows
  set c := (polyListGcdProg rows dX).eval
  have hfind_cost := cost_polyFindDegProg c dX
  rw [bivarPrimPartProg, FieldProg.cost_bind, show (polyListGcdProg rows dX).eval = c from rfl,
    FieldProg.cost_bind, eval_polyFindDegProg c dX hc_deg]
  have hrem_cost :
      (if (if c = 0 then none else some c.natDegree).isNone then FieldProg.pure (0, 0)
       else (FieldProg.listMapProg (fun p ↦ (polyDivModBoundedProg p c dX dX).map Prod.fst)
         rows).map fun qrows ↦ (c, bivarOfRows qrows)).cost ≤
      rows.length * (6 * (dX + 1) * (dX + 1)) := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · simp only [hc0, ↓reduceIte, Option.isNone_some, Bool.false_eq_true, FieldProg.cost_map]
      exact FieldProg.cost_listMapProg_le _ rows (6 * (dX + 1) * (dX + 1))
        (fun p _ ↦ by simpa using cost_polyDivModBoundedProg p c dX dX hc_deg hc0)
  simp only [rows, List.length_map, List.length_range] at hgcd_cost hrem_cost
  have hcube : (2 * dX + 1) ^ 3 ≤ 8 * (dX + 1) ^ 3 :=
    (Nat.pow_le_pow_left (by omega : 2 * dX + 1 ≤ 2 * (dX + 1)) 3).trans_eq (by ring)
  have hsq_cu : (dX + 1) ^ 2 ≤ (dX + 1) ^ 3 := by
    calc (dX + 1) ^ 2 = 1 * (dX + 1) ^ 2 := by ring
      _ ≤ (dX + 1) * (dX + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.succ_pos dX)
      _ = (dX + 1) ^ 3 := by ring
  nlinarith

/-! ### 7. Swell-Free Bivariate Exact Division (`bivarExactDivProg`) -/

private noncomputable def exactDivLoop {F : Type u} [Field F] (Q : F[X][Y]) (kQ : ℕ)
    (qLead : F[X]) (dX dY : ℕ) : ℕ → List F[X] × F[X][Y] → FieldProg F (List F[X] × F[X][Y])
  | 0, state => .pure state
  | r + 1, (qRows, R) =>
      (polyDivModBoundedProg (R.coeff (kQ + r)) qLead dX dX).bind fun qr ↦
        (bivarMulMonomialProg qr.1 Q r dX dX dY).bind fun term ↦
          (bivarSubProg R term dX dY).bind fun R' ↦
            exactDivLoop Q kQ qLead dX dY r (qRows.set r (qRows.getD r 0 + qr.1), R')
private lemma degX_sum_monomial_le {F : Type u} [Field F] (H : F[X][Y]) :
    ∀ k, degX (∑ j ∈ Finset.range k, Polynomial.monomial j (H.coeff j)) ≤ degX H
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ]
    exact (degX_add_le _ _).trans (max_le (degX_sum_monomial_le H j)
      ((degX_monomial_le j _).trans (coeff_natDegree_le_degX H j)))
private lemma natDegree_sum_monomial_le {F : Type u} [Field F] (H : F[X][Y]) :
    ∀ k, (∑ j ∈ Finset.range (k + 1), Polynomial.monomial j (H.coeff j)).natDegree ≤ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((natDegree_sum_monomial_le H k).trans (Nat.le_succ k))
        (Polynomial.natDegree_monomial_le (H.coeff (k + 1))))
private lemma degX_add_eq_of_mul_ne_zero {F : Type u} [Field F] {Q H : F[X][Y]}
    (hQ : Q ≠ 0) (hH : H ≠ 0) : degX (Q * H) = degX Q + degX H := by
  rw [← natDegree_swap (Q * H), map_mul,
    Polynomial.natDegree_mul (fun h ↦ hQ (swap.injective (by simpa using h)))
      (fun h ↦ hH (swap.injective (by simpa using h))), natDegree_swap, natDegree_swap]
private theorem exactDivLoop_cost {F : Type u} [Field F] [DecidableEq F] (Q : F[X][Y]) (kQ : ℕ)
    (qLead : F[X]) (dX dY : ℕ) (hqLead_deg : qLead.natDegree ≤ dX) (hqLead0 : qLead ≠ 0)
    (k : ℕ) (state : List F[X] × F[X][Y]) :
    (exactDivLoop Q kQ qLead dX dY k state).cost ≤ k * (9 * (dX + 1) ^ 2 * (dY + 1)) := by
  induction k generalizing state with
  | zero => simp [exactDivLoop]
  | succ r ih =>
    rcases state with ⟨qRows, R⟩
    rw [exactDivLoop, FieldProg.cost_bind, FieldProg.cost_bind, FieldProg.cost_bind]
    set qr := (polyDivModBoundedProg (R.coeff (kQ + r)) qLead dX dX).eval
    set term := (bivarMulMonomialProg qr.1 Q r dX dX dY).eval
    have hdiv_le : 6 * (dX + 1) * (dX + 1) ≤ 6 * (dX + 1) ^ 2 * (dY + 1) := by
      calc 6 * (dX + 1) * (dX + 1) = 6 * (dX + 1) ^ 2 * 1 := by ring
        _ ≤ 6 * (dX + 1) ^ 2 * (dY + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos dY)
    have hsub_le : (dX + 1) * (dY + 1) ≤ (dX + 1) ^ 2 * (dY + 1) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    nlinarith [cost_polyDivModBoundedProg (R.coeff (kQ + r)) qLead dX dX hqLead_deg hqLead0,
      cost_bivarMulMonomialProg qr.1 Q r dX dX dY, cost_bivarSubProg R term dX dY,
      ih (qRows.set r (qRows.getD r 0 + qr.1), (bivarSubProg R term dX dY).eval)]
private theorem exactDivLoop_eval {F : Type u} [Field F] [DecidableEq F] (Q H : F[X][Y])
    (dX dY : ℕ) (hQ0 : Q ≠ 0) (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY)
    (hdX_QH : degX (Q * H) ≤ dX) :
    ∀ k ≤ dY - Q.natDegree + 1, ∀ (qRows : List F[X]) (R : F[X][Y]),
      qRows.length = dY + 1 →
      R = Q * (∑ j ∈ Finset.range k, Polynomial.monomial j (H.coeff j)) →
      bivarOfRows qRows + (∑ j ∈ Finset.range k, Polynomial.monomial j (H.coeff j)) = H →
      bivarOfRows (exactDivLoop Q Q.natDegree Q.leadingCoeff dX dY k (qRows, R)).eval.1 = H := by
  set kQ := Q.natDegree; set qLead := Q.leadingCoeff
  have hqLead0 : qLead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hqLead_deg : qLead.natDegree ≤ dX := (coeff_natDegree_le_degX Q kQ).trans hdXQ
  have hdXH : degX H ≤ dX := by
    by_cases hH0 : H = 0
    · simp [hH0]
    · have hadd := degX_add_eq_of_mul_ne_zero hQ0 hH0; omega
  have hdegX_Qmul : ∀ {T : F[X][Y]}, (H = 0 → T = 0) → degX T ≤ degX H → degX (Q * T) ≤ dX := by
    intro T hT0 hTH; by_cases hH0 : H = 0
    · simp [hT0 hH0]
    · exact (degX_mul_le Q T).trans ((Nat.add_le_add_left hTH _).trans
        ((degX_add_eq_of_mul_ne_zero hQ0 hH0).symm.trans_le hdX_QH))
  intro k hk; induction k with
  | zero => intro qRows R _ _ hsum; simpa [exactDivLoop] using hsum
  | succ r ih =>
    intro qRows R hlen hR hsum
    set trunc_r := ∑ j ∈ Finset.range r, Polynomial.monomial j (H.coeff j)
    have hR_split : R = Q * trunc_r + Polynomial.monomial r (H.coeff r) * Q := by
      rw [hR, Finset.sum_range_succ, mul_add, mul_comm Q (Polynomial.monomial r (H.coeff r))]
    have hdegX_R : degX R ≤ dX :=
      hR ▸ hdegX_Qmul (fun h0 ↦ by simp [h0]) (degX_sum_monomial_le H (r + 1))
    have hdegY_R : R.natDegree ≤ dY := hR ▸ Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add le_rfl (natDegree_sum_monomial_le H r)).trans (by omega))
    have hlow_zero : (Q * trunc_r).coeff (kQ + r) = 0 := by
      cases r with
      | zero => simp [trunc_r]
      | succ s =>
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_mul_le.trans_lt
          ((Nat.add_le_add le_rfl (natDegree_sum_monomial_le H s)).trans_lt (by omega)))
    have htop_coeff : R.coeff (kQ + r) = qLead * H.coeff r := by
      rw [hR_split, coeff_add, hlow_zero, zero_add, Polynomial.coeff_monomial_mul, mul_comm]; rfl
    have hdiv_hr : (polyDivModBoundedProg (R.coeff (kQ + r)) qLead dX dX).eval.1 = H.coeff r := by
      rw [eval_polyDivModBoundedProg _ qLead dX dX
        ((coeff_natDegree_le_degX R (kQ + r)).trans hdegX_R) hqLead_deg hqLead0, htop_coeff]
      exact mul_left_cancel₀ hqLead0 (EuclideanDomain.mul_div_cancel' hqLead0 (dvd_mul_right _ _))
    have hterm_degX : degX (Polynomial.monomial r (H.coeff r) * Q) ≤ dX := by
      rw [mul_comm]
      exact hdegX_Qmul (fun h0 ↦ by simp [h0])
        ((degX_monomial_le r _).trans (coeff_natDegree_le_degX H r))
    have hterm_degY : (Polynomial.monomial r (H.coeff r) * Q).natDegree ≤ dY :=
      Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (Polynomial.natDegree_monomial_le (H.coeff r)) le_rfl).trans (by omega))
    have hev_step : (exactDivLoop Q kQ qLead dX dY (r + 1) (qRows, R)).eval =
        (exactDivLoop Q kQ qLead dX dY r
          (qRows.set r (qRows.getD r 0 + H.coeff r), Q * trunc_r)).eval := by
      rw [exactDivLoop, FieldProg.eval_bind, hdiv_hr, FieldProg.eval_bind,
        eval_bivarMulMonomialProg (H.coeff r) Q r dX dX dY
          ((coeff_natDegree_le_degX H r).trans hdXH) hdXQ hdYQ, FieldProg.eval_bind,
        eval_bivarSubProg R _ dX dY hdegX_R hdegY_R hterm_degX hterm_degY,
        show R - Polynomial.monomial r (H.coeff r) * Q = Q * trunc_r by
          linear_combination hR_split]
    rw [hev_step]; refine ih (by omega) _ (Q * trunc_r) (by simp [hlen]) rfl ?_
    rw [bivarOfRows_set_add qRows r (H.coeff r) (by omega), add_assoc]
    simpa [trunc_r, Finset.sum_range_succ, add_comm (Polynomial.monomial r (H.coeff r))] using hsum
/-- Swell-free deterministic exact division in `F[X][Y]`: given `degX P, degX Q ≤ dX`,
`P.natDegree, Q.natDegree ≤ dY`, `Q ≠ 0`, and `Q ∣ P`, computes `H` satisfying `Q * H = P`. -/
noncomputable def bivarExactDivProg {F : Type u} [Field F] (P Q : F[X][Y]) (dX dY : ℕ) :
    FieldProg F F[X][Y] :=
  (bivarFindDegYProg Q dX dY).bind fun optKQ ↦
    match optKQ with
    | none => .pure 0
    | some kQ =>
        if dY < kQ then .pure 0
        else (exactDivLoop Q kQ (Q.coeff kQ) dX dY (dY - kQ + 1)
          (List.replicate (dY + 1) 0, P)).map fun res ↦ bivarOfRows res.1
/-- Exact-division correctness and quotient degree bounds for `bivarExactDivProg`. -/
theorem eval_bivarExactDivProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y])
    (dX dY : ℕ) (hdXP : degX P ≤ dX) (hdYP : P.natDegree ≤ dY)
    (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY) (hQ0 : Q ≠ 0) (hdvd : Q ∣ P) :
    let H := (bivarExactDivProg P Q dX dY).eval
    Q * H = P ∧ H * Q = P ∧ H.natDegree ≤ P.natDegree - Q.natDegree ∧ degX H ≤ degX P := by
  rcases hdvd with ⟨H₀, hP_eq⟩
  have hnot_lt : ¬ dY < Q.natDegree := not_lt_of_ge hdYQ
  have hH0_degY : H₀.natDegree ≤ P.natDegree - Q.natDegree := by
    by_cases hH0z : H₀ = 0
    · simp [hH0z]
    · have hmul := Polynomial.natDegree_mul hQ0 hH0z; rw [← hP_eq] at hmul; omega
  have hH0_degX : degX H₀ ≤ degX P := by
    by_cases hP0 : P = 0
    · simp [(mul_eq_zero.mp (hP_eq.symm.trans hP0)).resolve_left hQ0]
    · exact degX_of_dvd ⟨Q, by rw [mul_comm]; exact hP_eq⟩ hP0
  have hsum_H0 : ∑ j ∈ Finset.range (dY - Q.natDegree + 1), Polynomial.monomial j (H₀.coeff j) =
      H₀ := (Polynomial.as_sum_range' H₀ (dY - Q.natDegree + 1) (by omega)).symm
  have hev_loop := exactDivLoop_eval Q H₀ dX dY hQ0 hdXQ hdYQ (hP_eq ▸ hdXP)
    (dY - Q.natDegree + 1) le_rfl (List.replicate (dY + 1) 0) P (by simp)
    (by rw [hsum_H0, hP_eq]) (by rw [bivarOfRows_replicate_zero, zero_add, hsum_H0])
  have hev : (bivarExactDivProg P Q dX dY).eval = H₀ := by
    rw [bivarExactDivProg, FieldProg.eval_bind, eval_bivarFindDegYProg Q dX dY hdXQ hdYQ]
    simp only [hQ0, ↓reduceIte, hnot_lt, FieldProg.eval_map]; exact hev_loop
  rw [hev]; exact ⟨hP_eq.symm, by rw [mul_comm, hP_eq], hH0_degY, hH0_degX⟩
/-- Swell-free bivariate exact division uses at most `10 * (dX + 1) ^ 2 * (dY + 1) ^ 2` ops. -/
theorem cost_bivarExactDivProg {F : Type u} [Field F] [DecidableEq F] (P Q : F[X][Y])
    (dX dY : ℕ) (hdXQ : degX Q ≤ dX) (hdYQ : Q.natDegree ≤ dY) :
    (bivarExactDivProg P Q dX dY).cost ≤ 10 * (dX + 1) ^ 2 * (dY + 1) ^ 2 := by
  have hfc := cost_bivarFindDegYProg Q dX dY
  have h1 : (dX + 1) * (dY + 1) ≤ (dX + 1) ^ 2 * (dY + 1) ^ 2 :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  rw [bivarExactDivProg, FieldProg.cost_bind, eval_bivarFindDegYProg Q dX dY hdXQ hdYQ]
  by_cases hQ0 : Q = 0
  · subst hQ0; simp only [↓reduceIte, FieldProg.cost_pure]; linarith
  · have hnot_lt : ¬ dY < Q.natDegree := not_lt_of_ge hdYQ
    simp only [hQ0, ↓reduceIte, hnot_lt, FieldProg.cost_map]
    have hqLead0 : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    have hqLead_deg : (Q.coeff Q.natDegree).natDegree ≤ dX :=
      (coeff_natDegree_le_degX Q Q.natDegree).trans hdXQ
    have hloop := (exactDivLoop_cost Q Q.natDegree (Q.coeff Q.natDegree) dX dY hqLead_deg hqLead0
      (dY - Q.natDegree + 1) (List.replicate (dY + 1) 0, P)).trans (by
        calc (dY - Q.natDegree + 1) * (9 * (dX + 1) ^ 2 * (dY + 1))
            ≤ (dY + 1) * (9 * (dX + 1) ^ 2 * (dY + 1)) := Nat.mul_le_mul_right _ (by omega)
          _ = 9 * (dX + 1) ^ 2 * (dY + 1) ^ 2 := by ring)
    linarith

end Papers.arxiv_2511_05176

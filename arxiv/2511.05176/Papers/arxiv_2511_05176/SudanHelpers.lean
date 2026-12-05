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
public import PaperLib.Algebra.Polynomial.HenselLift
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2511_05176.BivarProg

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newton Iteration and Inseparable Frobenius Descent for Sudan List Decoding

Formalizes Lemma 2.1 (`\label{lem:NI}`, power-series Newton iteration), deterministic shifted
polynomial Newton lifting (`newtonStepPolyProg`, `newtonIterPolyProg`), weighted-degree component
bounds (`deg_bounds_of_weightedDeg_le`), deterministic inseparable Frobenius descent
(`insepReduceProg`) over finite fields, and the degree-one base-case solver (`degOneCandProg`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.newton_iteration_lemma`: Lemma 2.1, power-series
  Newton root lifting and uniqueness on `F[X][Y]`.
* `Papers.arxiv_2511_05176.newtonStepPolyProg`,
  `Papers.arxiv_2511_05176.eval_newtonStepPolyProg`: single deterministic shifted polynomial
  Newton step in `FieldProg F`.
* `Papers.arxiv_2511_05176.newtonIterPolyProg`,
  `Papers.arxiv_2511_05176.eval_newtonIterPolyProg`,
  `Papers.arxiv_2511_05176.cost_newtonIterPolyProg`: iterated shifted Newton root lifting and
  polynomial operation-count bound.
* `Papers.arxiv_2511_05176.deg_bounds_of_weightedDeg_le`: componentwise `X`- and `Y`-degree
  bounds from `(1, k - 1)`-weighted degree (`2 ≤ k`).
* `Papers.arxiv_2511_05176.insepReduceProg`, `Papers.arxiv_2511_05176.insepReduceProg_spec`:
  deterministic Frobenius `p`-th root slice reduction when `derivative Q = 0` over a finite field.
* `Papers.arxiv_2511_05176.degOneCandProg`, `Papers.arxiv_2511_05176.degOneCandProg_spec`:
  deterministic solver for the `deg_Y(Q) = 1` base case.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  Section 2.1 and Section 4 (`\label{sec:sudan}`, Algorithm 1).
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

/-! ### 1. Lemma 2.1: Power-Series Newton Iteration -/

/-- Power-series Newton iteration: if `φ : PowerSeries F` satisfies
`X ^ m ∣ evalPowerSeries φ Q` (`1 ≤ m`) and `(bivarHasseDeriv 0 1 Q).evalEval 0 (φ.constantCoeff)`
is nonzero, then `φ' := newtonStepPowerSeries Q φ` lifts the root modulo `X ^ (m + 1)`, agrees with
`φ` modulo `X ^ m`, and is unique modulo `X ^ (m + 1)` (hence modulo `X ^ m`). -/
theorem newton_iteration_lemma {F : Type*} [Field F] (Q : F[X][Y]) (φ : PowerSeries F)
    {m : ℕ} (hm : 1 ≤ m)
    (hmod : (PowerSeries.X : PowerSeries F) ^ m ∣ evalPowerSeries φ Q)
    (hderiv : (bivarHasseDeriv 0 1 Q).evalEval 0 (PowerSeries.constantCoeff φ) ≠ 0) :
    let φ' := newtonStepPowerSeries Q φ
    (PowerSeries.X : PowerSeries F) ^ (m + 1) ∣ evalPowerSeries φ' Q ∧
      (PowerSeries.X : PowerSeries F) ^ m ∣ (φ' - φ) ∧
      (∀ φ'' : PowerSeries F,
        (PowerSeries.X : PowerSeries F) ^ (m + 1) ∣ evalPowerSeries φ'' Q →
        (PowerSeries.X : PowerSeries F) ^ m ∣ (φ'' - φ) →
        (PowerSeries.X : PowerSeries F) ^ (m + 1) ∣ (φ'' - φ') ∧
          (PowerSeries.X : PowerSeries F) ^ m ∣ (φ'' - φ')) := by
  rw [bivarHasseDeriv_zero_one_eq_derivative] at hderiv
  exact ⟨X_pow_succ_dvd_evalPowerSeries_newtonStep hm hmod hderiv,
    X_pow_dvd_newtonStepPowerSeries_sub hmod, fun φ'' hev'' hsub ↦
      ⟨X_pow_succ_dvd_sub_newtonStepPowerSeries_of_lift hm hderiv hev'' hsub,
       X_pow_dvd_sub_newtonStepPowerSeries_of_lift hm hderiv hev'' hsub⟩⟩

/-! ### 2. Deterministic Polynomial Newton Root Lifting (`newtonIterPolyProg`) -/

/-- Single shifted polynomial Newton step around `α : F` modulo `(X - C α) ^ (m + 1)` in
`FieldProg F`, given `D_deriv = Polynomial.derivative Q`. -/
noncomputable def newtonStepPolyProg {F : Type u} [Field F] (Q D_deriv : F[X][Y]) (α : F)
    (dX dY m : ℕ) (φ : F[X]) : FieldProg F F[X] :=
  let dRaw := dX + dY * m + m
  (polyEvalProg φ α m).bind fun y₀ ↦
    (bivarEvalEvalProg D_deriv α y₀ dX dY).bind fun dval ↦
      (FieldProg.invOp dval).bind fun invD ↦
        (bivarSubstYProg Q φ dX dY m).bind fun qEval ↦
          (polySmulProg invD qEval dRaw).bind fun scaled ↦
            (polySubProg φ scaled dRaw).bind fun raw ↦
              polyModMonicPowProg raw α (m + 1) dRaw

private lemma natDegree_eval_le_of_degX_natDegree {F : Type u} [Field F] (Q : F[X][Y]) (φ : F[X])
    {dX dY m : ℕ} (hdX : degX Q ≤ dX) (hdY : Q.natDegree ≤ dY) (hdφ : φ.natDegree ≤ m) :
    (Q.eval φ).natDegree ≤ dX + dY * m := by
  refine (natDegree_eval_le_weightedDeg Q hdφ).trans (weightedDeg_le_iff.mpr fun j hj ↦ ?_)
  have hj_le : j ≤ dY := (Polynomial.le_natDegree_of_mem_supp j hj).trans hdY
  have hcj : (Q.coeff j).natDegree ≤ dX := (coeff_natDegree_le_degX Q j).trans hdX
  nlinarith

/-- Correctness of `newtonStepPolyProg` when `D_deriv = Polynomial.derivative Q`, `degX Q ≤ dX`,
`Q.natDegree ≤ dY`, and `φ.natDegree ≤ m`. -/
theorem eval_newtonStepPolyProg {F : Type u} [Field F] [DecidableEq F] (Q : F[X][Y]) (α : F)
    (dX dY m : ℕ) (φ : F[X]) (hdX : degX Q ≤ dX) (hdY : Q.natDegree ≤ dY)
    (hdφ : φ.natDegree ≤ m) :
    (newtonStepPolyProg Q (Polynomial.derivative Q) α dX dY m φ).eval =
      newtonStepPoly Q α m φ := by
  set dRaw := dX + dY * m + m
  have hdXD : degX (Polynomial.derivative Q) ≤ dX := by
    rw [← bivarHasseDeriv_zero_one_eq_derivative]
    exact (degX_bivarHasseDeriv_le 0 1 Q).trans (by omega)
  have hdYD : (Polynomial.derivative Q).natDegree ≤ dY := by
    rw [← bivarHasseDeriv_zero_one_eq_derivative]
    exact (natDegree_bivarHasseDeriv_le 0 1 Q).trans (by omega)
  have hq_deg : (Q.eval φ).natDegree ≤ dRaw :=
    (natDegree_eval_le_of_degX_natDegree Q φ hdX hdY hdφ).trans (by omega)
  have hφ_raw : φ.natDegree ≤ dRaw := hdφ.trans (by omega)
  set invD := ((Polynomial.derivative Q).evalEval α (φ.eval α))⁻¹
  have hsc_deg : (C invD * Q.eval φ).natDegree ≤ dRaw :=
    (Polynomial.natDegree_C_mul_le invD (Q.eval φ)).trans hq_deg
  have hraw_deg : (φ - C invD * Q.eval φ).natDegree ≤ dRaw :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hφ_raw hsc_deg)
  rw [newtonStepPolyProg, FieldProg.eval_bind, eval_polyEvalProg φ α m hdφ,
    FieldProg.eval_bind, eval_bivarEvalEvalProg _ α _ dX dY hdXD hdYD,
    FieldProg.eval_bind, FieldProg.eval_invOp,
    FieldProg.eval_bind, eval_bivarSubstYProg Q φ dX dY m hdX hdY hdφ,
    FieldProg.eval_bind, eval_polySmulProg invD _ dRaw hq_deg,
    FieldProg.eval_bind, eval_polySubProg φ _ dRaw hφ_raw hsc_deg,
    eval_polyModMonicPowProg _ α (m + 1) dRaw hraw_deg, newtonStepPoly_apply]

private theorem cost_newtonStepPolyProg {F : Type u} [Field F] [DecidableEq F]
    (Q D_deriv : F[X][Y]) (α : F) (dX dY m : ℕ) (φ : F[X]) :
    (newtonStepPolyProg Q D_deriv α dX dY m φ).cost ≤
      95 * (dY + 1) ^ 2 * (dX + (dY + 1) * (m + 1) + 1) ^ 3 := by
  set dRaw := dX + dY * m + m
  set B := dX + (dY + 1) * (m + 1) + 1
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hdR_B : dRaw + (m + 1) + 1 ≤ 2 * B := by dsimp [dRaw, B]; nlinarith
  have hc1 := cost_polyEvalProg φ α m
  set y₀ := (polyEvalProg φ α m).eval
  have hc2 := cost_bivarEvalEvalProg D_deriv α y₀ dX dY
  set invD := ((bivarEvalEvalProg D_deriv α y₀ dX dY).eval)⁻¹
  have hc4 := cost_bivarSubstYProg Q φ dX dY m
  set qEval := (bivarSubstYProg Q φ dX dY m).eval
  have hc5 := cost_polySmulProg invD qEval dRaw
  set scaled := (polySmulProg invD qEval dRaw).eval
  have hc6 := cost_polySubProg φ scaled dRaw
  set raw := (polySubProg φ scaled dRaw).eval
  have hc7 := cost_polyModMonicPowProg raw α (m + 1) dRaw
  rw [newtonStepPolyProg]
  simp only [FieldProg.cost_bind, FieldProg.cost_invOp, FieldProg.eval_invOp]
  have h7 : 10 * (dRaw + (m + 1) + 1) ^ 3 ≤ 80 * (dY + 1) ^ 2 * B ^ 3 := by
    calc 10 * (dRaw + (m + 1) + 1) ^ 3 ≤ 10 * (2 * B) ^ 3 :=
          Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hdR_B 3)
      _ = 1 * (80 * B ^ 3) := by ring
      _ ≤ (dY + 1) ^ 2 * (80 * B ^ 3) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 80 * (dY + 1) ^ 2 * B ^ 3 := by ring
  have h4 : 3 * (dY + 1) ^ 2 * (dX + (dY + 1) * m + 1) ^ 2 ≤ 3 * (dY + 1) ^ 2 * B ^ 3 := by
    have hle : dX + (dY + 1) * m + 1 ≤ B := by dsimp [B]; nlinarith
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hle 2).trans (Nat.pow_le_pow_right hB1 (by decide)))
  have hB_B3 : B ≤ B ^ 3 := by
    simpa using Nat.pow_le_pow_right hB1 (by decide : 1 ≤ 3)
  have hrest : 2 * (m + 1) + 4 * (dX + 1) * (dY + 1) + 1 + 2 * (dRaw + 1) ≤
      12 * (dY + 1) ^ 2 * B ^ 3 := by
    have hm_B : m + 1 ≤ B := by dsimp [B]; nlinarith
    have hdX_B : dX + 1 ≤ B := by dsimp [B]; omega
    have hdR_B' : dRaw + 1 ≤ 2 * B := by dsimp [dRaw, B]; nlinarith
    have h1 : 2 * (m + 1) ≤ 2 * (dY + 1) ^ 2 * B := by
      calc 2 * (m + 1) ≤ 2 * B := by omega
        _ = 1 * (2 * B) := (one_mul _).symm
        _ ≤ (dY + 1) ^ 2 * (2 * B) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 2 * (dY + 1) ^ 2 * B := by ring
    have h2 : 4 * (dX + 1) * (dY + 1) ≤ 4 * (dY + 1) ^ 2 * B := by
      calc 4 * (dX + 1) * (dY + 1) ≤ 4 * B * (dY + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hdX_B)
        _ ≤ 4 * B * (dY + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ = 4 * (dY + 1) ^ 2 * B := by ring
    have h3 : 1 + 2 * (dRaw + 1) ≤ 6 * (dY + 1) ^ 2 * B := by
      calc 1 + 2 * (dRaw + 1) ≤ 1 + 2 * (2 * B) := by omega
        _ ≤ 6 * B := by omega
        _ = 1 * (6 * B) := (one_mul _).symm
        _ ≤ (dY + 1) ^ 2 * (6 * B) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 6 * (dY + 1) ^ 2 * B := by ring
    have hlin : 2 * (m + 1) + 4 * (dX + 1) * (dY + 1) + 1 + 2 * (dRaw + 1) ≤
        12 * (dY + 1) ^ 2 * B := by
      calc 2 * (m + 1) + 4 * (dX + 1) * (dY + 1) + 1 + 2 * (dRaw + 1)
          = 2 * (m + 1) + 4 * (dX + 1) * (dY + 1) + (1 + 2 * (dRaw + 1)) := by ring
        _ ≤ 2 * (dY + 1) ^ 2 * B + 4 * (dY + 1) ^ 2 * B + 6 * (dY + 1) ^ 2 * B := by omega
        _ = 12 * (dY + 1) ^ 2 * B := by ring
    exact hlin.trans (Nat.mul_le_mul_left _ hB_B3)
  linarith

/-- Iterated polynomial Newton root lifting in `FieldProg F` computing `newtonIterPoly Q α β steps`
when `degX Q ≤ dX` and `Q.natDegree ≤ dY`. -/
noncomputable def newtonIterPolyProg {F : Type u} [Field F] (Q : F[X][Y]) (α β : F)
    (dX dY steps : ℕ) : FieldProg F F[X] :=
  (bivarHasseDerivProg 0 1 Q dX dY).bind fun D_deriv ↦
    FieldProg.rangeFoldProg steps
      (fun i φ ↦ newtonStepPolyProg Q D_deriv α dX dY (i + 1) φ) (C β)

/-- Correctness of `newtonIterPolyProg` under `degX Q ≤ dX` and `Q.natDegree ≤ dY`. -/
theorem eval_newtonIterPolyProg {F : Type u} [Field F] [DecidableEq F] (Q : F[X][Y]) (α β : F)
    (dX dY steps : ℕ) (hdX : degX Q ≤ dX) (hdY : Q.natDegree ≤ dY) :
    (newtonIterPolyProg Q α β dX dY steps).eval = newtonIterPoly Q α β steps := by
  rw [newtonIterPolyProg, FieldProg.eval_bind, eval_bivarHasseDerivProg 0 1 Q dX dY hdX hdY,
    bivarHasseDeriv_zero_one_eq_derivative]
  induction steps with
  | zero => simp
  | succ i ih =>
    rw [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind, ih, newtonIterPoly_succ]
    exact eval_newtonStepPolyProg Q α dX dY (i + 1) _ hdX hdY
      ((natDegree_newtonIterPoly_le Q α β i).trans (Nat.le_succ i))

/-- Polynomial cost bound for `newtonIterPolyProg`. -/
theorem cost_newtonIterPolyProg {F : Type u} [Field F] [DecidableEq F] (Q : F[X][Y]) (α β : F)
    (dX dY steps : ℕ) :
    (newtonIterPolyProg Q α β dX dY steps).cost ≤
      100 * (steps + 1) * (dY + 1) ^ 2 * (dX + (dY + 1) * (steps + 1) + 1) ^ 3 := by
  set B := dX + (dY + 1) * (steps + 1) + 1
  set stepB := 95 * (dY + 1) ^ 2 * B ^ 3
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hfold := (FieldProg.cost_rangeFoldProg_le_of_inv (fun _ ↦ True) steps
    (fun i φ ↦ newtonStepPolyProg Q (bivarHasseDerivProg 0 1 Q dX dY).eval α dX dY (i + 1) φ)
    (C β) stepB trivial fun i hi φ _ ↦ ⟨trivial, by
      refine (cost_newtonStepPolyProg _ _ α dX dY (i + 1) φ).trans ?_
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 3)
      dsimp [B]; nlinarith⟩).2
  have hhd : (bivarHasseDerivProg 0 1 Q dX dY).cost ≤ (dY + 1) ^ 2 * B ^ 3 := by
    have h1 := cost_bivarHasseDerivProg 0 1 Q dX dY
    have h2 : dX + 1 ≤ B ^ 3 := by
      calc dX + 1 ≤ B := by dsimp [B]; omega
        _ = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by decide)
    calc (bivarHasseDerivProg 0 1 Q dX dY).cost ≤ (dX + 1) * (dY + 1) := h1
      _ ≤ B ^ 3 * (dY + 1) ^ 2 := Nat.mul_le_mul h2 (by nlinarith)
      _ = (dY + 1) ^ 2 * B ^ 3 := by ring
  rw [newtonIterPolyProg, FieldProg.cost_bind]
  dsimp only [stepB] at hfold; nlinarith

/-! ### 3. Inseparable Frobenius Descent (`derivative Q = 0` over Finite Fields) -/

/-- Bounds `degX Q ≤ D` and `Q.natDegree ≤ D` from `weightedDeg 1 (k - 1) Q ≤ D` when `2 ≤ k`. -/
lemma deg_bounds_of_weightedDeg_le {F : Type*} [Semiring F] {Q : F[X][Y]} {k D : ℕ}
    (hk : 2 ≤ k) (hQ : weightedDeg 1 (k - 1) Q ≤ D) :
    degX Q ≤ D ∧ Q.natDegree ≤ D := by
  have hb : 1 ≤ k - 1 := by omega
  refine ⟨degX_le_iff.mpr fun j ↦ ?_, ?_⟩
  · by_cases hcj : Q.coeff j = 0
    · simp [hcj]
    · have hw := le_weightedDeg_of_mem_support 1 (k - 1) (Polynomial.mem_support_iff.mpr hcj)
      omega
  · have hm := (mul_natDegree_le_weightedDeg 1 (k - 1) Q).trans hQ
    have hle : Q.natDegree ≤ (k - 1) * Q.natDegree := Nat.le_mul_of_pos_left _ hb
    omega

private def findCharFrom {F : Type u} [Field F] : ℕ → ℕ → FieldProg F ℕ
  | _, 0 => .pure 2
  | cur, fuel + 1 =>
      (FieldProg.isZeroOp (cur : F)).bind fun z ↦
        if z then .pure cur else findCharFrom (cur + 1) fuel

private def findCharProg {F : Type u} [Field F] (D : ℕ) : FieldProg F ℕ :=
  findCharFrom 2 D

private theorem findCharProg_spec {F : Type u} [Field F] [DecidableEq F] {D : ℕ}
    (hp : (ringChar F).Prime) (hpD : ringChar F ≤ D) :
    (findCharProg (F := F) D).eval = ringChar F ∧ (findCharProg (F := F) D).cost ≤ D := by
  have hcost : ∀ cur fuel : ℕ, (findCharFrom (F := F) cur fuel).cost ≤ fuel := by
    intro cur fuel; induction fuel generalizing cur with
    | zero => simp [findCharFrom]
    | succ t ih =>
      rw [findCharFrom, FieldProg.cost_bind, FieldProg.cost_isZeroOp, FieldProg.eval_isZeroOp]
      by_cases h : (cur : F) = 0
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        have := ih (cur + 1)
        omega
  have hev : ∀ cur fuel : ℕ, 2 ≤ cur → cur ≤ ringChar F → ringChar F - cur < fuel →
      (findCharFrom (F := F) cur fuel).eval = ringChar F := by
    intro cur fuel; induction fuel generalizing cur with
    | zero => intro _ _ h; omega
    | succ t ih =>
      intro hcur2 hcur_le hlt
      by_cases heq : cur = ringChar F
      · subst heq
        rw [findCharFrom, FieldProg.eval_bind, FieldProg.eval_isZeroOp,
          CharP.cast_eq_zero F (ringChar F)]
        simp
      · have hcur_lt : cur < ringChar F := lt_of_le_of_ne hcur_le heq
        have hndvd : ¬ (ringChar F ∣ cur) :=
          Nat.not_dvd_of_pos_of_lt (by omega) hcur_lt
        have hne0 : (cur : F) ≠ 0 := mt (ringChar.spec F cur).mp hndvd
        simp [findCharFrom, hne0, ih (cur + 1) (by omega) (by omega) (by omega)]
  have hp2 : 2 ≤ ringChar F := hp.two_le
  exact ⟨hev 2 D le_rfl hp2 (by omega), hcost 2 D⟩

private noncomputable def frobSlice {F : Type u} [Field F] (Q : F[X][Y])
    (p e D r : ℕ) : F[X][Y] :=
  bivarOfRows <| (List.range (D / p + 1)).map fun ℓ ↦
    polyOfList <| (List.range (D / p + 1)).map fun i ↦
      ((Q.coeff (p * ℓ)).coeff (p * i + r)) ^ e

private noncomputable def frobSliceProg {F : Type u} [Field F] (Q : F[X][Y])
    (p e D r : ℕ) : FieldProg F F[X][Y] :=
  (FieldProg.listMapProg (fun ℓ ↦
    (FieldProg.listMapProg (fun i ↦ fieldPowProg ((Q.coeff (p * ℓ)).coeff (p * i + r)) e)
      (List.range (D / p + 1))).map polyOfList)
    (List.range (D / p + 1))).map bivarOfRows

private theorem frobSliceProg_spec {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (Q : F[X][Y]) (p D r : ℕ) :
    let e := Fintype.card F / p
    (frobSliceProg Q p e D r).eval = frobSlice Q p e D r ∧
      (frobSliceProg Q p e D r).cost ≤ 4 * (D + 1) ^ 2 * fieldBitLen F := by
  set e := Fintype.card F / p
  refine ⟨by simp [frobSliceProg, frobSlice], ?_⟩
  have he_le : e ≤ Fintype.card F := Nat.div_le_self _ _
  have hlog : Nat.log 2 e + 1 ≤ fieldBitLen F := by
    rw [fieldBitLen_def]
    exact Nat.add_le_add_right
      ((Nat.log_mono_right he_le).trans (Nat.log_le_clog 2 (Fintype.card F))) 1
  have hdp : D / p + 1 ≤ D + 1 := Nat.add_le_add_right (Nat.div_le_self D p) 1
  rw [frobSliceProg, FieldProg.cost_map]
  have houter := FieldProg.cost_listMapProg_le
    (fun ℓ ↦ (FieldProg.listMapProg
      (fun i ↦ fieldPowProg ((Q.coeff (p * ℓ)).coeff (p * i + r)) e)
      (List.range (D / p + 1))).map polyOfList)
    (List.range (D / p + 1)) ((D + 1) * (4 * fieldBitLen F)) fun ℓ _ ↦ by
      rw [FieldProg.cost_map]
      have hin := FieldProg.cost_listMapProg_le
        (fun i ↦ fieldPowProg ((Q.coeff (p * ℓ)).coeff (p * i + r)) e)
        (List.range (D / p + 1)) (4 * fieldBitLen F)
        fun i _ ↦ (cost_fieldPowProg _ e).trans (Nat.mul_le_mul_left 4 hlog)
      simp only [List.length_range] at hin
      exact hin.trans (Nat.mul_le_mul_right _ hdp)
  simp only [List.length_range] at houter
  calc (FieldProg.listMapProg _ (List.range (D / p + 1))).cost
      ≤ (D / p + 1) * ((D + 1) * (4 * fieldBitLen F)) := houter
    _ ≤ (D + 1) * ((D + 1) * (4 * fieldBitLen F)) := Nat.mul_le_mul_right _ hdp
    _ = 4 * (D + 1) ^ 2 * fieldBitLen F := by ring

private lemma coeff_pow_char {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : p.Prime)
    (g : F[X]) (n : ℕ) :
    (g ^ p).coeff n = if p ∣ n then (g.coeff (n / p)) ^ p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F[X] p := ⟨fun m ↦ by
    rw [← Polynomial.C_eq_natCast, Polynomial.C_eq_zero, CharP.cast_eq_zero_iff F p m]⟩
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    rw [add_pow_char, Polynomial.coeff_add, h₁, h₂, Polynomial.coeff_add]
    split_ifs with hdvd
    · exact (add_pow_char (g₁.coeff (n / p)) (g₂.coeff (n / p)) p).symm
    · simp
  | monomial i c =>
    rw [Polynomial.monomial_pow]
    by_cases hdvd : p ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hp.pos,
        Polynomial.coeff_monomial_apply]
      by_cases him : i = m
      · subst him; simp [mul_comm]
      · have hne : i * p ≠ p * m := fun h ↦ him (by nlinarith [hp.pos])
        simp [hne, him, zero_pow hp.ne_zero]
    · have hne : i * p ≠ n := fun h ↦ hdvd ⟨i, by linarith⟩
      simp [hdvd, hne]

private lemma sum_pow_char_poly {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : p.Prime)
    {ι : Type*} (s : Finset ι) (g : ι → F[X]) :
    (∑ x ∈ s, g x) ^ p = ∑ x ∈ s, (g x) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F[X] p := ⟨fun m ↦ by
    rw [← Polynomial.C_eq_natCast, Polynomial.C_eq_zero, CharP.cast_eq_zero_iff F p m]⟩
  induction s using Finset.cons_induction with
  | empty => simp [zero_pow hp.ne_zero]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_pow_char, ih]

private lemma sum_range_mul_of_not_dvd_zero {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p)
    (g : ℕ → M) (hz : ∀ j, ¬ (p ∣ j) → g j = 0) :
    ∀ K : ℕ, ∑ j ∈ Finset.range (p * K), g j = ∑ ℓ ∈ Finset.range K, g (p * ℓ)
  | 0 => by simp
  | K + 1 => by
    have hsplit : p * (K + 1) = p * K + p := by ring
    rw [hsplit, Finset.sum_range_add, sum_range_mul_of_not_dvd_zero hp g hz K,
      Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro rem hrem hne0
      have hlt : rem < p := Finset.mem_range.mp hrem
      refine hz (p * K + rem) fun hdvd ↦ hne0 ?_
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod; exact hmod
    · intro hnot; exact absurd (Finset.mem_range.mpr hp) hnot

private theorem frobSlice_props {F : Type u} [Field F] [Fintype F] {Q : F[X][Y]} {k D : ℕ}
    (hk : 2 ≤ k) (hQ_deg : weightedDeg 1 (k - 1) Q ≤ D)
    (hQ_deg2 : 2 ≤ Q.natDegree) (hderiv0 : Polynomial.derivative Q = 0) :
    let p := ringChar F
    let e := Fintype.card F / p
    let r₀ := (Q.coeff Q.natDegree).natDegree % p
    let S := frobSlice Q p e D r₀
    p.Prime ∧ p ≤ D ∧
      1 ≤ S.natDegree ∧ S.natDegree < Q.natDegree ∧
      weightedDeg 1 (k - 1) S ≤ D ∧
      (∀ f : F[X], Q.eval f = 0 → S.eval f = 0) := by
  set p := ringChar F
  have hchar : CharP F p := ringChar.of_eq rfl
  obtain ⟨m_exp, hp_prime, hcard_pow⟩ := FiniteField.card (K := F) p
  obtain ⟨hdXQ, hdYQ⟩ := deg_bounds_of_weightedDeg_le hk hQ_deg
  have hQ_ne0 : Q ≠ 0 := fun h ↦ by simp [h] at hQ_deg2
  have hcoeff_dvd : ∀ j : ℕ, Q.coeff j ≠ 0 → p ∣ j := by
    intro j hj_ne
    rcases j with _ | j'
    · exact dvd_zero p
    · have hd := congr_arg (fun P : F[X][Y] ↦ P.coeff j') hderiv0
      simp only [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hd
      have hcast0 : ((j' + 1 : ℕ) : F[X]) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using (mul_eq_zero.mp hd).resolve_left hj_ne
      rw [← Polynomial.C_eq_natCast, Polynomial.C_eq_zero] at hcast0
      exact (ringChar.spec F (j' + 1)).mp hcast0
  have hp_dvd_dY : p ∣ Q.natDegree :=
    hcoeff_dvd Q.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0)
  have hp_le_dY : p ≤ Q.natDegree := Nat.le_of_dvd (by omega) hp_dvd_dY
  have hp_le_D : p ≤ D := hp_le_dY.trans hdYQ
  set e := Fintype.card F / p
  have hp_dvd_card : p ∣ Fintype.card F := by
    rw [hcard_pow]; exact dvd_pow_self p (m_exp.prop.ne')
  have hep_mul : e * p = Fintype.card F := Nat.div_mul_cancel hp_dvd_card
  have he_ne0 : e ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hep_mul; exact Fintype.card_ne_zero hep_mul.symm
  have hep_pow : ∀ a : F, (a ^ e) ^ p = a := fun a ↦ by
    rw [← pow_mul, hep_mul, FiniteField.pow_card]
  have hcoeff_S : ∀ (r ℓ i : ℕ),
      ((frobSlice Q p e D r).coeff ℓ).coeff i =
        ((Q.coeff (p * ℓ)).coeff (p * i + r)) ^ e := by
    intro r ℓ i
    simp only [frobSlice, coeff_bivarOfRows, List.getD_eq_getElem?_getD]
    by_cases hℓ : ℓ < D / p + 1
    · simp only [List.getElem?_map, List.getElem?_range hℓ, Option.map_some, Option.getD_some,
        coeff_polyOfList, List.getD_eq_getElem?_getD]
      by_cases hi : i < D / p + 1
      · simp [List.getElem?_range hi]
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp only [Option.map_none, Option.getD_none]
        have hp_gt : D < p * i + r := by
          have h1 : D / p + 1 ≤ i := by omega
          have h2 := Nat.div_add_mod D p
          have h3 := Nat.mod_lt D hp_prime.pos
          nlinarith
        have hc0 : (Q.coeff (p * ℓ)).coeff (p * i + r) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt ((coeff_natDegree_le_degX Q _).trans hdXQ) hp_gt)
        rw [hc0, zero_pow he_ne0]
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none, Polynomial.coeff_zero]
      have hp_gt : D < p * ℓ := by
        have h1 : D / p + 1 ≤ ℓ := by omega
        have h2 := Nat.div_add_mod D p
        have h3 := Nat.mod_lt D hp_prime.pos
        nlinarith
      have hc0 : Q.coeff (p * ℓ) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdYQ hp_gt)
      rw [hc0, Polynomial.coeff_zero, zero_pow he_ne0]
  have hwdeg_S : ∀ r : ℕ, weightedDeg 1 (k - 1) (frobSlice Q p e D r) ≤ D := fun r ↦ by
    rw [weightedDeg_le_iff]
    intro ℓ hℓ_supp
    have hSℓ_ne : (frobSlice Q p e D r).coeff ℓ ≠ 0 := Polynomial.mem_support_iff.mp hℓ_supp
    set i := ((frobSlice Q p e D r).coeff ℓ).natDegree
    have hci_ne : ((frobSlice Q p e D r).coeff ℓ).coeff i ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hSℓ_ne
    rw [hcoeff_S] at hci_ne
    have hQci_ne : (Q.coeff (p * ℓ)).coeff (p * i + r) ≠ 0 :=
      fun h0 ↦ hci_ne (by rw [h0, zero_pow he_ne0])
    have hQℓ_mem : p * ℓ ∈ Q.support :=
      Polynomial.mem_support_iff.mpr fun h0 ↦ hQci_ne (by simp [h0])
    have hi_le : p * i + r ≤ (Q.coeff (p * ℓ)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hQci_ne
    have hw := (le_weightedDeg_of_mem_support 1 (k - 1) hQℓ_mem).trans hQ_deg
    have hp2 := hp_prime.two_le
    nlinarith
  set r₀ := (Q.coeff Q.natDegree).natDegree % p
  set S₀ := frobSlice Q p e D r₀
  have hS_deg_lt : S₀.natDegree < Q.natDegree := by
    have hle : S₀.natDegree ≤ Q.natDegree / p := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun ℓ hℓ ↦
        AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
      rw [Polynomial.coeff_zero, hcoeff_S]
      have hgt : Q.natDegree < p * ℓ := by
        have := Nat.div_mul_cancel hp_dvd_dY
        nlinarith [hp_prime.two_le]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_zero, zero_pow he_ne0]
    exact lt_of_le_of_lt hle (Nat.div_lt_self (by omega) hp_prime.one_lt)
  have hS_deg_pos : 1 ≤ S₀.natDegree := by
    set ℓ₀ := Q.natDegree / p
    set i_max := (Q.coeff Q.natDegree).natDegree
    set i₀ := i_max / p
    have hℓ₀_pos : 1 ≤ ℓ₀ := Nat.div_pos hp_le_dY hp_prime.pos
    have hpℓ₀ : p * ℓ₀ = Q.natDegree := by rw [mul_comm]; exact Nat.div_mul_cancel hp_dvd_dY
    have hpi₀ : p * i₀ + r₀ = i_max := Nat.div_add_mod i_max p
    have hQdY_ne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0
    have hci_ne : (Q.coeff Q.natDegree).coeff i_max ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hQdY_ne
    have hSci_ne : (S₀.coeff ℓ₀).coeff i₀ ≠ 0 := by
      rw [hcoeff_S, hpℓ₀, hpi₀]; exact pow_ne_zero e hci_ne
    have hSℓ_ne : S₀.coeff ℓ₀ ≠ 0 := fun h0 ↦ hSci_ne (by simp [h0])
    exact hℓ₀_pos.trans (Polynomial.le_natDegree_of_ne_zero hSℓ_ne)
  have hQ_row_decomp : ∀ ℓ : ℕ,
      Q.coeff (p * ℓ) = ∑ r ∈ Finset.range p, X ^ r * ((frobSlice Q p e D r).coeff ℓ) ^ p := by
    intro ℓ; ext n
    rw [Polynomial.finsetSum_coeff]
    set r_n := n % p
    set i_n := n / p
    have hr_lt : r_n < p := Nat.mod_lt n hp_prime.pos
    have hn_eq : p * i_n + r_n = n := Nat.div_add_mod n p
    rw [Finset.sum_eq_single r_n]
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      have hsub : n - r_n = p * i_n := by omega
      rw [hsub, coeff_pow_char hp_prime, ite_eq_left_iff.mpr fun h ↦ absurd ⟨i_n, rfl⟩ h,
        Nat.mul_div_cancel_left i_n hp_prime.pos, hcoeff_S, hep_pow, hn_eq]
    · intro r hr hne
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hrn
      · rw [coeff_pow_char hp_prime, ite_eq_right_iff.mpr]
        rintro ⟨q, hq⟩
        have hr_lt' : r < p := Finset.mem_range.mp hr
        have hn2 : n = p * q + r := by omega
        have hmod : n % p = r := by rw [hn2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt']
        exact absurd hmod.symm hne
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr hr_lt) hnot
  have heval_decomp : ∀ f : F[X],
      Q.eval f = ∑ r ∈ Finset.range p, X ^ r * ((frobSlice Q p e D r).eval f) ^ p := by
    intro f
    set K := D / p + 1
    have hQ_lt : Q.natDegree < p * K := by
      have h1 := Nat.div_add_mod D p
      have h2 := Nat.mod_lt D hp_prime.pos
      have h3 : D < p * K := by dsimp [K]; nlinarith
      exact lt_of_le_of_lt hdYQ h3
    rw [Polynomial.eval_eq_sum_range' hQ_lt,
      sum_range_mul_of_not_dvd_zero hp_prime.pos (fun j ↦ Q.coeff j * f ^ j)
        (fun j hnd ↦ by
          have hc0 : Q.coeff j = 0 := by by_contra hne; exact hnd (hcoeff_dvd j hne)
          simp [hc0]) K]
    have hS_lt : ∀ r : ℕ, (frobSlice Q p e D r).natDegree < K := fun r ↦ by
      dsimp only [frobSlice]
      exact Nat.lt_succ_of_le (natDegree_bivarOfRows_le _ (by simp))
    calc ∑ ℓ ∈ Finset.range K, Q.coeff (p * ℓ) * f ^ (p * ℓ)
        = ∑ ℓ ∈ Finset.range K,
            ∑ r ∈ Finset.range p, X ^ r * ((frobSlice Q p e D r).coeff ℓ * f ^ ℓ) ^ p := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [hQ_row_decomp ℓ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_pow, ← pow_mul, mul_comm ℓ p, mul_assoc]
      _ = ∑ r ∈ Finset.range p,
            X ^ r * (∑ ℓ ∈ Finset.range K, (frobSlice Q p e D r).coeff ℓ * f ^ ℓ) ^ p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sum_pow_char_poly hp_prime, Finset.mul_sum]
      _ = ∑ r ∈ Finset.range p, X ^ r * ((frobSlice Q p e D r).eval f) ^ p := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Polynomial.eval_eq_sum_range' (hS_lt r)]
  refine ⟨hp_prime, hp_le_D, hS_deg_pos, hS_deg_lt, hwdeg_S r₀, fun f hf0 ↦ ?_⟩
  have hr₀_lt : r₀ < p := Nat.mod_lt _ hp_prime.pos
  ext m
  rw [Polynomial.coeff_zero]
  have hc := congr_arg (fun g : F[X] ↦ g.coeff (p * m + r₀)) (hf0.symm.trans (heval_decomp f))
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
  rw [Finset.sum_eq_single r₀] at hc
  · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      Nat.add_sub_cancel, coeff_pow_char hp_prime,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h,
      Nat.mul_div_cancel_left m hp_prime.pos] at hc
    by_contra hne
    exact pow_ne_zero p hne hc.symm
  · intro r hr hne
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hrn
    · rw [coeff_pow_char hp_prime, ite_eq_right_iff.mpr]
      rintro ⟨q, hq⟩
      have hr_lt' : r < p := Finset.mem_range.mp hr
      have heq_n : p * m + r₀ = p * q + r := by omega
      have hmod : (p * m + r₀) % p = (p * q + r) % p := by rw [heq_n]
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt,
        Nat.mod_eq_of_lt hr_lt'] at hmod
      exact absurd hmod.symm hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr hr₀_lt) hnot

/-- Deterministic Frobenius `p`-th root reduction step when `Polynomial.derivative Q = 0`
over a finite field `F`. -/
noncomputable def insepReduceProg {F : Type u} [Field F] [Fintype F]
    (Q : F[X][Y]) (dY D : ℕ) : FieldProg F F[X][Y] :=
  (findCharProg D).bind fun p ↦
    (polyFindDegProg (Q.coeff dY) D).bind fun optI ↦
      let r₀ := (optI.getD 0) % p
      frobSliceProg Q p (Fintype.card F / p) D r₀

/-- Correctness and bit-weighted operation-count bound for `insepReduceProg` when
`2 ≤ Q.natDegree` and `Polynomial.derivative Q = 0`. -/
theorem insepReduceProg_spec {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {Q : F[X][Y]} {k D : ℕ} (hk : 2 ≤ k) (hQ_deg : weightedDeg 1 (k - 1) Q ≤ D)
    (hQ_deg2 : 2 ≤ Q.natDegree) (hderiv0 : Polynomial.derivative Q = 0) :
    let S := (insepReduceProg Q Q.natDegree D).eval
    1 ≤ S.natDegree ∧ S.natDegree < Q.natDegree ∧
      weightedDeg 1 (k - 1) S ≤ D ∧
      (∀ f : F[X], Q.eval f = 0 → S.eval f = 0) ∧
      (insepReduceProg Q Q.natDegree D).cost ≤ 6 * (D + 1) ^ 2 * fieldBitLen F := by
  obtain ⟨hp_prime, hp_le_D, hS_pos, hS_lt, hwdeg, hf_zero⟩ :=
    frobSlice_props hk hQ_deg hQ_deg2 hderiv0
  obtain ⟨hdXQ, _⟩ := deg_bounds_of_weightedDeg_le hk hQ_deg
  have hQ_ne0 : Q ≠ 0 := fun h ↦ by simp [h] at hQ_deg2
  have hQdY_ne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0
  have hQdY_deg : (Q.coeff Q.natDegree).natDegree ≤ D :=
    (coeff_natDegree_le_degX Q Q.natDegree).trans hdXQ
  obtain ⟨hp_ev, hp_cost⟩ := findCharProg_spec (F := F) hp_prime hp_le_D
  obtain ⟨hfrob_ev, hfrob_cost⟩ :=
    frobSliceProg_spec Q (ringChar F) D ((Q.coeff Q.natDegree).natDegree % ringChar F)
  have hev : (insepReduceProg Q Q.natDegree D).eval =
      frobSlice Q (ringChar F) (Fintype.card F / ringChar F) D
        ((Q.coeff Q.natDegree).natDegree % ringChar F) := by
    rw [insepReduceProg, FieldProg.eval_bind, hp_ev, FieldProg.eval_bind,
      eval_polyFindDegProg _ D hQdY_deg, ite_eq_right_iff.mpr fun h ↦ absurd h hQdY_ne,
      Option.getD_some, hfrob_ev]
  refine ⟨hev ▸ hS_pos, hev ▸ hS_lt, hev ▸ hwdeg, fun f hf ↦ hev ▸ hf_zero f hf, ?_⟩
  rw [insepReduceProg, FieldProg.cost_bind, hp_ev, FieldProg.cost_bind,
    eval_polyFindDegProg _ D hQdY_deg, ite_eq_right_iff.mpr fun h ↦ absurd h hQdY_ne,
    Option.getD_some]
  have hfd_cost := cost_polyFindDegProg (Q.coeff Q.natDegree) D
  have hL_pos : 1 ≤ fieldBitLen F := fieldBitLen_pos F
  have hsmall : D + (D + 1) ≤ 2 * (D + 1) ^ 2 * fieldBitLen F := by
    have h1 : D + (D + 1) ≤ 2 * (D + 1) ^ 2 := by nlinarith
    calc D + (D + 1) ≤ (2 * (D + 1) ^ 2) * 1 := by linarith
      _ ≤ (2 * (D + 1) ^ 2) * fieldBitLen F := Nat.mul_le_mul_left _ hL_pos
      _ = 2 * (D + 1) ^ 2 * fieldBitLen F := by ring
  linarith

/-! ### 4. Degree-One Base Case (`degOneCandProg`) -/

/-- Deterministic solver for the degree-1 bivariate polynomial base case
`Q(X, Y) = q₀(X) + q₁(X) Y`. -/
noncomputable def degOneCandProg {F : Type u} [Field F] (Q : F[X][Y]) (k D : ℕ) :
    FieldProg F (List F[X]) :=
  (polySubProg 0 (Q.coeff 0) D).bind fun negQ0 ↦
    (polyDivModBoundedProg negQ0 (Q.coeff 1) D D).bind fun qr ↦
      (polyFindDegProg qr.2 D).bind fun optRem ↦
        if optRem.isNone then
          (polyFindDegProg qr.1 D).map fun optQ ↦
            match optQ with
            | none => [0]
            | some d => if d < k then [qr.1] else []
        else .pure []

private lemma bivar_deg_one_eq {F : Type*} [CommRing F] {Q : F[X][Y]} (hQ1 : Q.natDegree = 1) :
    Q = C (Q.coeff 0) + C (Q.coeff 1) * Y := by
  have hsum := Polynomial.as_sum_range' Q 2 (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one, Polynomial.monomial_zero_left,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_one] at hsum
  exact hsum

/-- Correctness, length bound (`≤ 1`), and quadratic operation-count bound for `degOneCandProg`. -/
theorem degOneCandProg_spec {F : Type u} [Field F] [DecidableEq F]
    (Q : F[X][Y]) {k D : ℕ} (hk : 2 ≤ k) (hQ_deg : weightedDeg 1 (k - 1) Q ≤ D)
    (hQ1 : Q.natDegree = 1) :
    let cands := (degOneCandProg Q k D).eval
    (∀ g ∈ cands, g ∈ Polynomial.degreeLT F k) ∧
      cands.length ≤ 1 ∧
      (∀ f ∈ Polynomial.degreeLT F k, Q.eval f = 0 → f ∈ cands) ∧
      (degOneCandProg Q k D).cost ≤ 10 * (D + 1) ^ 2 := by
  obtain ⟨hdXQ, _⟩ := deg_bounds_of_weightedDeg_le hk hQ_deg
  set q₀ := Q.coeff 0
  set q₁ := Q.coeff 1
  have hq₀_deg : q₀.natDegree ≤ D := (coeff_natDegree_le_degX Q 0).trans hdXQ
  have hq₁_deg : q₁.natDegree ≤ D := (coeff_natDegree_le_degX Q 1).trans hdXQ
  have hq₁_ne : q₁ ≠ 0 := by
    change Q.coeff 1 ≠ 0
    rw [← hQ1]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hQ1
  have hneg_ev : (polySubProg 0 q₀ D).eval = -q₀ := by
    simpa using eval_polySubProg 0 q₀ D (by simp) hq₀_deg
  have hneg_deg : (-q₀).natDegree ≤ D := by simpa using hq₀_deg
  have hdiv_ev : (polyDivModBoundedProg (-q₀) q₁ D D).eval = ((-q₀) / q₁, (-q₀) % q₁) :=
    eval_polyDivModBoundedProg (-q₀) q₁ D D hneg_deg hq₁_deg hq₁_ne
  have hrem_deg : ((-q₀) % q₁).natDegree ≤ D := by
    by_cases hr0 : (-q₀) % q₁ = 0
    · simp [hr0]
    · exact (Nat.le_of_lt (Polynomial.natDegree_lt_natDegree hr0
        (Polynomial.degree_mod_lt (-q₀) hq₁_ne))).trans hq₁_deg
  have hcost : (degOneCandProg Q k D).cost ≤ 10 * (D + 1) ^ 2 := by
    rw [degOneCandProg, FieldProg.cost_bind, hneg_ev, FieldProg.cost_bind, hdiv_ev,
      FieldProg.cost_bind]
    have hc1 := cost_polySubProg 0 q₀ D
    have hc2 := cost_polyDivModBoundedProg (-q₀) q₁ D D hq₁_deg hq₁_ne
    have hc3 := cost_polyFindDegProg ((-q₀) % q₁) D
    have hc4 := cost_polyFindDegProg ((-q₀) / q₁) D
    by_cases h : (polyFindDegProg ((-q₀) % q₁) D).eval.isNone
    · simp only [h, ↓reduceIte, FieldProg.cost_map]; nlinarith
    · simp only [h, Bool.false_eq_true, ↓reduceIte, FieldProg.cost_pure]; nlinarith
  have hQ_eq : Q = C q₀ + C q₁ * Y := bivar_deg_one_eq hQ1
  by_cases hrem0 : (-q₀) % q₁ = 0
  · have hq_deg : ((-q₀) / q₁).natDegree ≤ D := by
      have hdm := EuclideanDomain.div_add_mod (-q₀) q₁
      rw [hrem0, add_zero] at hdm
      by_cases hq0 : (-q₀) / q₁ = 0
      · simp [hq0]
      · have hdvd : (-q₀) / q₁ ∣ -q₀ := ⟨q₁, hdm.symm.trans (mul_comm _ _)⟩
        have hneg_ne : -q₀ ≠ 0 := by rw [← hdm]; exact mul_ne_zero hq₁_ne hq0
        exact (Polynomial.natDegree_le_of_dvd hdvd hneg_ne).trans hneg_deg
    have hev_base : (degOneCandProg Q k D).eval =
        match (polyFindDegProg ((-q₀) / q₁) D).eval with
        | none => [0]
        | some d => if d < k then [(-q₀) / q₁] else [] := by
      rw [degOneCandProg, FieldProg.eval_bind, hneg_ev, FieldProg.eval_bind, hdiv_ev,
        FieldProg.eval_bind, eval_polyFindDegProg _ D hrem_deg]
      simp [hrem0]
    rw [eval_polyFindDegProg _ D hq_deg] at hev_base
    refine ⟨?_, ?_, ?_, hcost⟩
    · intro g hg; rw [hev_base] at hg
      by_cases hq0 : (-q₀) / q₁ = 0
      · simp only [hq0, ↓reduceIte, List.mem_singleton] at hg
        rw [hg]; exact (Polynomial.degreeLT F k).zero_mem
      · simp only [hq0, ↓reduceIte] at hg
        split_ifs at hg with hlt
        · simp only [List.mem_singleton] at hg; rw [hg, Polynomial.mem_degreeLT,
            Polynomial.degree_eq_natDegree hq0]; exact_mod_cast hlt
        · simp at hg
    · rw [hev_base]
      by_cases hq0 : (-q₀) / q₁ = 0 <;> simp [hq0]
      split_ifs <;> simp
    · intro f hf_mem hf_ev
      have hf_lin : q₀ + q₁ * f = 0 := by
        simpa [hQ_eq] using congr_arg (Polynomial.eval f) hQ_eq |>.symm.trans hf_ev
      have hdm := EuclideanDomain.div_add_mod (-q₀) q₁
      rw [hrem0, add_zero] at hdm
      have hquot_eq : (-q₀) / q₁ = f :=
        mul_left_cancel₀ hq₁_ne (by linear_combination hdm - hf_lin)
      rw [hev_base, hquot_eq]
      by_cases hf0 : f = 0
      · simp [hf0]
      · have hlt : f.natDegree < k := by
          have hd := Polynomial.mem_degreeLT.mp hf_mem
          rwa [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hd
        simp [hf0, hlt]
  · have hev0 : (degOneCandProg Q k D).eval = [] := by
      rw [degOneCandProg, FieldProg.eval_bind, hneg_ev, FieldProg.eval_bind, hdiv_ev,
        FieldProg.eval_bind, eval_polyFindDegProg _ D hrem_deg]
      simp [hrem0]
    refine ⟨by simp [hev0], by simp [hev0], fun f _ hf_ev ↦ ?_, hcost⟩
    exfalso
    have hf_lin : q₀ + q₁ * f = 0 := by
      simpa [hQ_eq] using congr_arg (Polynomial.eval f) hQ_eq |>.symm.trans hf_ev
    have hdm := EuclideanDomain.div_add_mod (-q₀) q₁
    have hdvd : q₁ ∣ (-q₀) % q₁ := ⟨f - (-q₀) / q₁, by linear_combination hdm - hf_lin⟩
    have hlt := Polynomial.natDegree_lt_natDegree hrem0 (Polynomial.degree_mod_lt (-q₀) hq₁_ne)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hrem0
    omega

end Papers.arxiv_2511_05176

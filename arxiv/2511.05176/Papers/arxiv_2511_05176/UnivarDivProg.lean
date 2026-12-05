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

public import Papers.arxiv_2511_05176.FieldProgram

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Univariate Degree Detection, Long Division, and Modular Reduction

This module formalizes deterministic univariate degree detection (`polyFindDegProg`), bounded and
unbounded Euclidean long division (`polyDivModBoundedProg`, `polyDivModProg`), monic normalization
(`polyMonicNormalizeProg`), and modular reduction modulo powers `(X - C α) ^ m`
(`polyModMonicPowProg`) over a field `F` inside `FieldProg F`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.polyFindDegProg`: exact degree detection `some p.natDegree` (or `none`
  when `p = 0`) for `p.natDegree ≤ d` in at most `d + 1` zero tests.
* `Papers.arxiv_2511_05176.polyDivModBoundedProg`, `Papers.arxiv_2511_05176.polyDivModProg`:
  deterministic univariate Euclidean division `(a / b, a % b)` in `O((da + 1) * (db + 1))` field
  operations.
* `Papers.arxiv_2511_05176.polyMonicNormalizeProg`: monic rescaling of nonzero univariate
  polynomials with explicit leading-coefficient inverse witness.
* `Papers.arxiv_2511_05176.polyModMonicPowProg`: deterministic reduction `p %ₘ ((X - C α) ^ m)`
  in `O((d + m + 1) ^ 3)` field operations (`eval_polyModMonicPowProg`,
  `cost_polyModMonicPowProg`).

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 3, Preliminaries ("Computing with polynomials") and Section 4:
    `polyFindDegProg`, `polyDivModBoundedProg`, `polyDivModProg`, `polyMonicNormalizeProg`,
    `polyModMonicPowProg`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial

universe u

/-! ### Deterministic Univariate Degree Detection -/

/-- Deterministically locates the exact degree `some p.natDegree` of `p` (or `none` if `p = 0`)
when `p.natDegree ≤ d`, by testing coefficients from `d` down to `0` via `isZeroOp`. -/
noncomputable def polyFindDegProg {F : Type u} [Field F] (p : F[X]) :
    ℕ → FieldProg F (Option ℕ)
  | 0 => (FieldProg.isZeroOp (p.coeff 0)).map fun z ↦ if z then none else some 0
  | k + 1 =>
      (FieldProg.isZeroOp (p.coeff (k + 1))).bind fun z ↦
        if z then polyFindDegProg p k else .pure (some (k + 1))

/-- Correctness of `polyFindDegProg` when `p.natDegree ≤ d`. -/
theorem eval_polyFindDegProg {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) :
    (polyFindDegProg p d).eval = if p = 0 then none else some p.natDegree := by
  induction d with
  | zero =>
    have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hp
    by_cases hc0 : p.coeff 0 = 0
    · have hpz : p = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, hc0, map_zero]
      simp [polyFindDegProg, hpz]
    · have hpnz : p ≠ 0 := fun h ↦ hc0 (by simp [h])
      simp [polyFindDegProg, hc0, hpnz, hp0]
  | succ k ih =>
    by_cases hck : p.coeff (k + 1) = 0
    · have hpk : p.natDegree ≤ k := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        by_cases hnk : n = k + 1
        · exact hnk ▸ hck
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [polyFindDegProg, hck, ih hpk]
    · have hpnz : p ≠ 0 := fun h ↦ hck (by simp [h])
      have hdeg : p.natDegree = k + 1 :=
        le_antisymm hp (Polynomial.le_natDegree_of_ne_zero hck)
      simp [polyFindDegProg, hck, hpnz, hdeg]

/-- Degree detection `polyFindDegProg p d` executes at most `d + 1` zero-test operations. -/
theorem cost_polyFindDegProg {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (d : ℕ) :
    (polyFindDegProg p d).cost ≤ d + 1 := by
  induction d with
  | zero => simp [polyFindDegProg]
  | succ k ih =>
    by_cases hck : p.coeff (k + 1) = 0
    · simp only [polyFindDegProg, FieldProg.cost_bind, FieldProg.cost_isZeroOp,
        FieldProg.eval_isZeroOp, decide_eq_true_eq.mpr hck, ↓reduceIte]
      omega
    · simp [polyFindDegProg, hck]

/-! ### Deterministic Univariate Long Division -/

private noncomputable def divSubInnerStep {F : Type u} [Field F] (b : F[X]) (s : ℕ) (c : F)
    (j : ℕ) (rcs : List F) : FieldProg F (List F) :=
  (FieldProg.mulOp c (b.coeff j)).bind fun prod ↦
    (FieldProg.subOp (rcs.getD (s + j) 0) prod).map fun upd ↦ rcs.set (s + j) upd

private theorem divSubInner_spec {F : Type u} [Field F] [DecidableEq F] (b : F[X])
    (da m s : ℕ) (hms : m + s ≤ da) (hb : b.natDegree ≤ m) (c : F)
    (rcs : List F) (hlen : rcs.length = da + 1) :
    (FieldProg.rangeFoldProg (m + 1) (divSubInnerStep b s c) rcs).eval.length = da + 1 ∧
      polyOfList (FieldProg.rangeFoldProg (m + 1) (divSubInnerStep b s c) rcs).eval =
        polyOfList rcs - Polynomial.monomial s c * b ∧
      (FieldProg.rangeFoldProg (m + 1) (divSubInnerStep b s c) rcs).cost ≤ 2 * (m + 1) := by
  have hfold : ∀ k ≤ m + 1,
      (FieldProg.rangeFoldProg k (divSubInnerStep b s c) rcs).eval.length = da + 1 ∧
        polyOfList (FieldProg.rangeFoldProg k (divSubInnerStep b s c) rcs).eval =
          polyOfList rcs +
            ∑ j ∈ Finset.range k, Polynomial.monomial (s + j) (-(c * b.coeff j)) ∧
        (FieldProg.rangeFoldProg k (divSubInnerStep b s c) rcs).cost ≤ 2 * k := by
    intro k hk
    induction k with
    | zero => simp [hlen]
    | succ j ih =>
      obtain ⟨hlenj, hpolyj, hcostj⟩ := ih (Nat.le_of_succ_le hk)
      set csj := (FieldProg.rangeFoldProg j (divSubInnerStep b s c) rcs).eval
      have hsj : s + j < csj.length := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind, divSubInnerStep,
          FieldProg.eval_mulOp, FieldProg.eval_map, FieldProg.eval_subOp, List.length_set]
        exact hlenj
      · simp only [FieldProg.rangeFoldProg_succ, divSubInnerStep, FieldProg.eval_bind,
          FieldProg.eval_mulOp, FieldProg.eval_map, FieldProg.eval_subOp, sub_eq_add_neg]
        rw [polyOfList_set_add csj (s + j) _ hsj, hpolyj, Finset.sum_range_succ, add_assoc]
      · simp only [FieldProg.rangeFoldProg_succ, FieldProg.cost_bind, divSubInnerStep,
          FieldProg.cost_mulOp, FieldProg.eval_mulOp, FieldProg.cost_map, FieldProg.cost_subOp]
        omega
  obtain ⟨h1, h2, h3⟩ := hfold (m + 1) le_rfl
  refine ⟨h1, ?_, h3⟩
  have hb_sum : Polynomial.monomial s c * b =
      ∑ j ∈ Finset.range (m + 1), Polynomial.monomial (s + j) (c * b.coeff j) := by
    conv_lhs => rw [Polynomial.as_sum_range' b (m + 1) (Nat.lt_succ_of_le hb), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.monomial_mul_monomial]
  rw [h2, hb_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (polyOfList rcs + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.monomial_neg]

private noncomputable def divModSteps {F : Type u} [Field F] (b : F[X]) (m : ℕ) (invLead : F) :
    ℕ → List F × List F → FieldProg F (List F × List F)
  | 0, qr => .pure qr
  | s + 1, (qcs, rcs) =>
      (FieldProg.mulOp (rcs.getD (m + s) 0) invLead).bind fun c ↦
        (FieldProg.addOp (qcs.getD s 0) c).bind fun qUpd ↦
          (FieldProg.rangeFoldProg (m + 1) (divSubInnerStep b s c) rcs).bind fun rcs' ↦
            divModSteps b m invLead s (qcs.set s qUpd, rcs')

private theorem divModSteps_spec {F : Type u} [Field F] [DecidableEq F] (a b : F[X])
    (da m : ℕ) (hbm : b.natDegree = m) (hb0 : b ≠ 0) :
    ∀ k, m + k ≤ da + 1 → ∀ qcs rcs : List F,
      qcs.length = da + 1 → rcs.length = da + 1 →
      b * polyOfList qcs + polyOfList rcs = a →
      (∀ i ≥ m + k, (polyOfList rcs).coeff i = 0) →
      b * polyOfList (divModSteps b m (b.coeff m)⁻¹ k (qcs, rcs)).eval.1 +
          polyOfList (divModSteps b m (b.coeff m)⁻¹ k (qcs, rcs)).eval.2 = a ∧
        (∀ i ≥ m, (polyOfList (divModSteps b m (b.coeff m)⁻¹ k (qcs, rcs)).eval.2).coeff i = 0) ∧
        (divModSteps b m (b.coeff m)⁻¹ k (qcs, rcs)).cost ≤ k * (4 * (m + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _ qcs rcs _ _ hinv htop
    simpa [divModSteps] using ⟨hinv, htop⟩
  | succ s ih =>
    intro hms qcs rcs hqlen hrlen hinv htop
    set c := rcs.getD (m + s) 0 * (b.coeff m)⁻¹
    have hs_lt : s < qcs.length := by omega
    obtain ⟨hrlen', hrpoly', hrcost'⟩ :=
      divSubInner_spec b da m s (by omega) hbm.le c rcs hrlen
    set rcs' := (FieldProg.rangeFoldProg (m + 1) (divSubInnerStep b s c) rcs).eval
    set qcs' := qcs.set s (qcs.getD s 0 + c)
    have hqpoly' : polyOfList qcs' = polyOfList qcs + Polynomial.monomial s c :=
      polyOfList_set_add qcs s c hs_lt
    have hinv' : b * polyOfList qcs' + polyOfList rcs' = a := by
      rw [hqpoly', hrpoly']
      linear_combination hinv
    have hbm_ne : b.coeff m ≠ 0 := by
      rw [← hbm]
      exact Polynomial.leadingCoeff_ne_zero.mpr hb0
    have htop' : ∀ i ≥ m + s, (polyOfList rcs').coeff i = 0 := by
      intro i hi
      rw [hrpoly', coeff_sub]
      by_cases his : i = m + s
      · subst his
        rw [Polynomial.coeff_monomial_mul, coeff_polyOfList]
        simp [c, mul_assoc, inv_mul_cancel₀ hbm_ne]
      · have hi_gt : i ≥ m + (s + 1) := by omega
        have hr_i : (polyOfList rcs).coeff i = 0 := htop i hi_gt
        have hb_i : (Polynomial.monomial s c * b).coeff i = 0 := by
          have his_le : s ≤ i := by omega
          rw [← Nat.sub_add_cancel his_le, Polynomial.coeff_monomial_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        rw [hr_i, hb_i, sub_zero]
    obtain ⟨hfinal_eq, hfinal_top, hfinal_cost⟩ :=
      ih (by omega) qcs' rcs' (by simp [qcs', hqlen]) hrlen' hinv' htop'
    refine ⟨?_, ?_, ?_⟩
    · simpa [divModSteps, c, qcs', rcs'] using hfinal_eq
    · simpa [divModSteps, c, qcs', rcs'] using hfinal_top
    · simp only [divModSteps, FieldProg.cost_bind, FieldProg.cost_mulOp, FieldProg.eval_mulOp,
        FieldProg.cost_addOp, FieldProg.eval_addOp]
      calc 1 + (1 + ((FieldProg.rangeFoldProg (m + 1) (divSubInnerStep b s c) rcs).cost +
              (divModSteps b m (b.coeff m)⁻¹ s (qcs', rcs')).cost))
          ≤ 1 + (1 + (2 * (m + 1) + s * (4 * (m + 1)))) := by omega
        _ ≤ (s + 1) * (4 * (m + 1)) := by nlinarith

private theorem eq_div_mod_of_deg_lt {F : Type u} [Field F] {a b q r : F[X]} (hb : b ≠ 0)
    (heq : b * q + r = a) (hr : ∀ i ≥ b.natDegree, r.coeff i = 0) :
    (q, r) = (a / b, a % b) := by
  have hr_deg : r.degree < b.degree := by
    rw [Polynomial.degree_eq_natDegree hb]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt]
      by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hr0 (hr r.natDegree (by omega))
  have hdiv : b * (a / b) + a % b = a := EuclideanDomain.div_add_mod a b
  have hmod : (a % b).degree < b.degree := Polynomial.degree_mod_lt a hb
  have hq : q = a / b := by
    by_contra hne
    have hsub : b * (q - a / b) = a % b - r := by linear_combination heq - hdiv
    have hle : b.degree ≤ (b * (q - a / b)).degree :=
      Polynomial.degree_le_mul_left b (sub_ne_zero.mpr hne)
    have hlt : (a % b - r).degree < b.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hmod hr_deg)
    exact not_lt_of_ge hle (hsub ▸ hlt)
  subst hq
  exact Prod.ext rfl (by linear_combination heq - hdiv)

/-- Deterministic univariate polynomial long division `(a / b, a % b)` when `a.natDegree ≤ da`,
`b.natDegree ≤ db`, and `b ≠ 0`, executing all degree checks and field arithmetic inside
`FieldProg F`. -/
noncomputable def polyDivModBoundedProg {F : Type u} [Field F] (a b : F[X]) (da db : ℕ) :
    FieldProg F (F[X] × F[X]) :=
  let rInit := (List.range (da + 1)).map a.coeff
  (polyFindDegProg b db).bind fun optDeg ↦
    match optDeg with
    | none => .pure (0, polyOfList rInit)
    | some m =>
        if da < m then
          .pure (0, polyOfList rInit)
        else
          (FieldProg.invOp (b.coeff m)).bind fun invLead ↦
            (divModSteps b m invLead (da - m + 1)
              (List.replicate (da + 1) 0, rInit)).map fun qr ↦
                (polyOfList qr.1, polyOfList qr.2)

/-- Correctness of `polyDivModBoundedProg` when `a.natDegree ≤ da`, `b.natDegree ≤ db`, and
`b ≠ 0`. -/
theorem eval_polyDivModBoundedProg {F : Type u} [Field F] [DecidableEq F] (a b : F[X])
    (da db : ℕ) (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) (hb0 : b ≠ 0) :
    (polyDivModBoundedProg a b da db).eval = (a / b, a % b) := by
  have ha_init : polyOfList ((List.range (da + 1)).map a.coeff) = a :=
    polyOfList_map_coeff a da ha
  simp only [polyDivModBoundedProg, FieldProg.eval_bind, eval_polyFindDegProg b db hb, hb0,
    ↓reduceIte]
  by_cases hlt : da < b.natDegree
  · simp only [hlt, ↓reduceIte, FieldProg.eval_pure, ha_init]
    exact eq_div_mod_of_deg_lt hb0 (by ring) fun i hi ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · simp only [hlt, ↓reduceIte, FieldProg.eval_bind, FieldProg.eval_invOp, FieldProg.eval_map]
    obtain ⟨heq, htop, _⟩ := divModSteps_spec a b da b.natDegree rfl hb0 (da - b.natDegree + 1)
      (by omega) (List.replicate (da + 1) 0) ((List.range (da + 1)).map a.coeff)
      (by simp) (by simp)
      (by rw [polyOfList_replicate_zero, ha_init]; ring)
      (fun i hi ↦ by
        rw [ha_init]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    exact eq_div_mod_of_deg_lt hb0 heq htop

/-- Bounded long division `polyDivModBoundedProg a b da db` executes at most
`6 * (da + 1) * (db + 1)` field operations when `b.natDegree ≤ db` and `b ≠ 0`. -/
theorem cost_polyDivModBoundedProg {F : Type u} [Field F] [DecidableEq F] (a b : F[X])
    (da db : ℕ) (hb : b.natDegree ≤ db) (hb0 : b ≠ 0) :
    (polyDivModBoundedProg a b da db).cost ≤ 6 * (da + 1) * (db + 1) := by
  have hfind := cost_polyFindDegProg b db
  simp only [polyDivModBoundedProg, FieldProg.cost_bind, eval_polyFindDegProg b db hb, hb0,
    ↓reduceIte]
  by_cases hlt : da < b.natDegree
  · simp only [hlt, ↓reduceIte, FieldProg.cost_pure]
    nlinarith
  · simp only [hlt, ↓reduceIte, FieldProg.cost_bind, FieldProg.cost_invOp, FieldProg.eval_invOp,
      FieldProg.cost_map]
    obtain ⟨_, _, hscost⟩ := divModSteps_spec
      (polyOfList ((List.range (da + 1)).map a.coeff)) b da b.natDegree rfl hb0
      (da - b.natDegree + 1) (by omega) (List.replicate (da + 1) 0)
      ((List.range (da + 1)).map a.coeff) (by simp) (by simp)
      (by rw [polyOfList_replicate_zero]; ring)
      (fun i hi ↦ by
        rw [coeff_polyOfList, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega), Option.getD_none])
    have hstep_le : (da - b.natDegree + 1) * (4 * (b.natDegree + 1)) ≤
        4 * (da + 1) * (db + 1) := by
      have h1 : da - b.natDegree + 1 ≤ da + 1 := by omega
      have h2 : 4 * (b.natDegree + 1) ≤ 4 * (db + 1) := by omega
      calc (da - b.natDegree + 1) * (4 * (b.natDegree + 1))
          ≤ (da + 1) * (4 * (db + 1)) := Nat.mul_le_mul h1 h2
        _ = 4 * (da + 1) * (db + 1) := by ring
    nlinarith

/-- Deterministic univariate polynomial long division `(a / b, a % b)` when `a.natDegree ≤ da`
and `b ≠ 0`, with operation cost `O((da + 1) * (b.natDegree + 1))`. -/
noncomputable def polyDivModProg {F : Type u} [Field F] (a b : F[X]) (da : ℕ) :
    FieldProg F (F[X] × F[X]) :=
  polyDivModBoundedProg a b da b.natDegree

/-- Correctness of `polyDivModProg` when `a.natDegree ≤ da` and `b ≠ 0`. -/
theorem eval_polyDivModProg {F : Type u} [Field F] [DecidableEq F] (a b : F[X]) (da : ℕ)
    (ha : a.natDegree ≤ da) (hb0 : b ≠ 0) :
    (polyDivModProg a b da).eval = (a / b, a % b) :=
  eval_polyDivModBoundedProg a b da b.natDegree ha le_rfl hb0

/-- Long division `polyDivModProg a b da` uses at most `6 * (da + 1) * (b.natDegree + 1)` field
operations when `b ≠ 0`. -/
theorem cost_polyDivModProg {F : Type u} [Field F] [DecidableEq F] (a b : F[X]) (da : ℕ)
    (hb0 : b ≠ 0) :
    (polyDivModProg a b da).cost ≤ 6 * (da + 1) * (b.natDegree + 1) :=
  cost_polyDivModBoundedProg a b da b.natDegree le_rfl hb0

/-! ### Monic Normalization and Modular Reduction Modulo `(X - C α) ^ m` -/

/-- Deterministically normalizes a univariate polynomial `p` of degree at most `d` to monic form,
returning `none` when `p = 0` and `some (invL, C invL * p)` with `(C invL * p).Monic` when
`p ≠ 0`. -/
noncomputable def polyMonicNormalizeProg {F : Type u} [Field F] (p : F[X]) (d : ℕ) :
    FieldProg F (Option (F × F[X])) :=
  (polyFindDegProg p d).bind fun optM ↦
    match optM with
    | none => .pure none
    | some m =>
        (FieldProg.invOp (p.coeff m)).bind fun invL ↦
          (polySmulProg invL p d).map fun pm ↦ some (invL, pm)

/-- Specification and operation-cost bound for `polyMonicNormalizeProg`. -/
theorem polyMonicNormalizeProg_spec {F : Type u} [Field F] [DecidableEq F] (p : F[X])
    (d : ℕ) (hp : p.natDegree ≤ d) :
    ((polyMonicNormalizeProg p d).cost ≤ 2 * d + 3) ∧
      (if p = 0 then (polyMonicNormalizeProg p d).eval = none
       else ∃ invL pm, (polyMonicNormalizeProg p d).eval = some (invL, pm) ∧
         invL ≠ 0 ∧ pm.Monic ∧ Polynomial.C invL * p = pm ∧ pm.natDegree = p.natDegree) := by
  have hfc := cost_polyFindDegProg p d
  by_cases hp0 : p = 0
  · subst hp0
    have hev0 : (polyFindDegProg (0 : F[X]) d).eval = none := by
      simp [eval_polyFindDegProg (0 : F[X]) d (by simp)]
    refine ⟨?_, ?_⟩
    · rw [polyMonicNormalizeProg, FieldProg.cost_bind, hev0, FieldProg.cost_pure]
      omega
    · simp [polyMonicNormalizeProg, hev0]
  · have hsc := cost_polySmulProg (p.coeff p.natDegree)⁻¹ p d
    refine ⟨?_, ?_⟩
    · simp only [polyMonicNormalizeProg, FieldProg.cost_bind, eval_polyFindDegProg p d hp, hp0,
        ↓reduceIte, FieldProg.cost_invOp, FieldProg.eval_invOp, FieldProg.cost_map]
      omega
    · simp only [hp0, ↓reduceIte, polyMonicNormalizeProg, FieldProg.eval_bind,
        eval_polyFindDegProg p d hp, FieldProg.eval_invOp, FieldProg.eval_map,
        eval_polySmulProg _ p d hp]
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      refine ⟨p.leadingCoeff⁻¹, Polynomial.C p.leadingCoeff⁻¹ * p, rfl, inv_ne_zero hlc, ?_,
        rfl, Polynomial.natDegree_C_mul (inv_ne_zero hlc)⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]

/-- Assembling `[-α, 1]` yields the monic linear polynomial `X - C α`. -/
theorem polyOfList_neg_one_eq_X_sub_C {F : Type u} [Field F] (α : F) :
    polyOfList [-α, (1 : F)] = Polynomial.X - Polynomial.C α := by
  ext i
  rcases i with _ | _ | i <;> simp [sub_eq_add_neg, add_comm]

private theorem monicPowFold_spec {F : Type u} [Field F] [DecidableEq F] (α : F) (m : ℕ) :
    let lin := Polynomial.X - Polynomial.C α
    (FieldProg.rangeFoldProg m (fun k acc ↦ polyMulProg acc lin k 1) 1).eval = lin ^ m ∧
      (FieldProg.rangeFoldProg m (fun k acc ↦ polyMulProg acc lin k 1) 1).cost ≤ 4 * m ^ 2 := by
  set lin := Polynomial.X - Polynomial.C α
  have hlin_monic : lin.Monic := Polynomial.monic_X_sub_C α
  have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C α
  suffices ∀ k ≤ m,
      (FieldProg.rangeFoldProg k (fun j acc ↦ polyMulProg acc lin j 1) 1).eval = lin ^ k ∧
        (FieldProg.rangeFoldProg k (fun j acc ↦ polyMulProg acc lin j 1) 1).cost ≤ 4 * k * m by
    obtain ⟨hev, hc⟩ := this m le_rfl
    exact ⟨hev, by nlinarith⟩
  intro k hk
  induction k with
  | zero => simp
  | succ j ih =>
    obtain ⟨hevj, hcj⟩ := ih (Nat.le_of_succ_le hk)
    have hpow_deg : (lin ^ j).natDegree ≤ j := by
      rw [hlin_monic.natDegree_pow, hlin_deg, mul_one]
    refine ⟨?_, ?_⟩
    · simp only [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind, hevj,
        eval_polyMulProg (lin ^ j) lin j 1 hpow_deg hlin_deg.le, pow_succ]
    · simp only [FieldProg.rangeFoldProg_succ, FieldProg.cost_bind, hevj]
      have hmulc := cost_polyMulProg (lin ^ j) lin j 1
      nlinarith

/-- Deterministic modular reduction `p %ₘ ((X - C α) ^ m)` over `F[X]` for `p.natDegree ≤ d`,
constructing `(X - C α) ^ m` via repeated multiplication and dividing via
`polyDivModBoundedProg`. -/
noncomputable def polyModMonicPowProg {F : Type u} [Field F] (p : F[X]) (α : F) (m d : ℕ) :
    FieldProg F F[X] :=
  (FieldProg.negOp α).bind fun negAlpha ↦
    let lin := polyOfList [negAlpha, 1]
    (FieldProg.rangeFoldProg m (fun k acc ↦ polyMulProg acc lin k 1) 1).bind fun monicPow ↦
      (polyDivModBoundedProg p monicPow d m).map Prod.snd

/-- Correctness of `polyModMonicPowProg`: when `p.natDegree ≤ d`, evaluates to
`p %ₘ ((X - C α) ^ m)`. -/
theorem eval_polyModMonicPowProg {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (α : F)
    (m d : ℕ) (hp : p.natDegree ≤ d) :
    (polyModMonicPowProg p α m d).eval = p %ₘ ((Polynomial.X - Polynomial.C α) ^ m) := by
  set lin := Polynomial.X - Polynomial.C α
  have hpow_monic : (lin ^ m).Monic := (Polynomial.monic_X_sub_C α).pow m
  have hpow_deg : (lin ^ m).natDegree ≤ m := by
    rw [(Polynomial.monic_X_sub_C α).natDegree_pow m, Polynomial.natDegree_X_sub_C, mul_one]
  obtain ⟨hfold_ev, _⟩ := monicPowFold_spec α m
  simp only [polyModMonicPowProg, FieldProg.eval_bind, FieldProg.eval_negOp,
    polyOfList_neg_one_eq_X_sub_C]
  rw [hfold_ev, FieldProg.eval_map,
    eval_polyDivModBoundedProg p (lin ^ m) d m hp hpow_deg hpow_monic.ne_zero,
    Polynomial.modByMonic_eq_mod p hpow_monic]

/-- Modular reduction `polyModMonicPowProg p α m d` executes at most `10 * (d + m + 1) ^ 3`
elementary field operations. -/
theorem cost_polyModMonicPowProg {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (α : F)
    (m d : ℕ) :
    (polyModMonicPowProg p α m d).cost ≤ 10 * (d + m + 1) ^ 3 := by
  set lin := Polynomial.X - Polynomial.C α
  have hpow_monic : (lin ^ m).Monic := (Polynomial.monic_X_sub_C α).pow m
  have hpow_deg : (lin ^ m).natDegree ≤ m := by
    rw [(Polynomial.monic_X_sub_C α).natDegree_pow m, Polynomial.natDegree_X_sub_C, mul_one]
  obtain ⟨hfold_ev, hfold_cost⟩ := monicPowFold_spec α m
  have hdiv_cost := cost_polyDivModBoundedProg p (lin ^ m) d m hpow_deg hpow_monic.ne_zero
  simp only [polyModMonicPowProg, FieldProg.cost_bind, FieldProg.cost_negOp, FieldProg.eval_negOp,
    polyOfList_neg_one_eq_X_sub_C]
  rw [hfold_ev, FieldProg.cost_map]
  have hsq_le_cu : (d + m + 1) ^ 2 ≤ (d + m + 1) ^ 3 := by
    calc (d + m + 1) ^ 2 = 1 * (d + m + 1) ^ 2 := by ring
      _ ≤ (d + m + 1) * (d + m + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (d + m + 1) ^ 3 := by ring
  have hsum : 1 + (4 * m ^ 2 + 6 * (d + 1) * (m + 1)) ≤ 10 * (d + m + 1) ^ 2 := by nlinarith
  linarith

end Papers.arxiv_2511_05176

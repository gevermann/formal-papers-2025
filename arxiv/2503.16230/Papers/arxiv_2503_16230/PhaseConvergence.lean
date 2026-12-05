module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.GroundStates
public import Papers.arxiv_2503_16230.BlockDecomposition
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Twisted Phase Profiles, Jump Calculus, and `L^1`/`L^p` Metric Equivalence

This module formalizes left-continuous piecewise-constant phase profiles on `ℝ` with twisted
`1`-periodicity `r(x + 1) = r(x) + j` in `ZMod m` (`TwistedStepProfile`), proves the jump-sum
identity `∑ x ∈ r.jumpPoints, r.jumpSize x = j` (and Erratum #3 showing literal `1`-periodic
functions have zero total jump), and equips `TwistedStepProfile m j` with the `L^1((0, 1])` metric
and its bilipschitz `L^p((0, 1])` comparison and twist transport.

## Main declarations

* `periodicWrap`, `IsValidStepsFrom`, `IsValidSteps`, `evalSteps`, `stepLowerFrom`: `(0, 1]`
  wrapping and finite left-continuous step-list evaluation.
* `TwistedStepProfile`, `TwistedStepProfile.ofSteps`, `TwistedStepProfile.ofSingle`,
  `TwistedStepProfile.rightLim`, `TwistedStepProfile.jumpPoints`, `TwistedStepProfile.jumpSize`:
  twisted `1`-periodic left-continuous step functions and their jump calculus on `(0, 1]`.
* `twisted_jump_sum_eq`, `periodic_jump_sum_eq_zero`,
  `erratum3_no_periodic_profile_with_nonzero_jump_sum`: total jump identity `j` and Erratum #3
  vanishing for literal `1`-periodicity (`j = 0`).
* `twistedDist`, `instMetricSpaceTwistedStepProfile`, `TwistedStepProfile.dist_le_integral_rpow`,
  `TwistedStepProfile.integral_rpow_le_mul_dist`, `TwistedStepProfile.castTwist`: `L^1((0, 1])`
  metric space with bilipschitz equivalence to `L^p((0, 1])` (`1 ≤ q`) and twist transport.

## Source correspondence

* Compiled lines 342–356 and 639–644 of `BraCar.tex`
  (`arXiv:2503.16230v1`): twisted `1`-periodic step profiles on `(0, 1]`, jump points `J(r)`
  and jump sizes `Δr(x)`, and `L^p(0, 1)` metric equivalence.

## Formalization Notes

* In `arXiv:2503.16230v1`, Section 3 (lines 342–354 and 640–644) models limit phase profiles
  `r : ℝ/ℤ → ℤ/2h*ℤ` as literally `1`-periodic; `periodic_jump_sum_eq_zero` and
  `erratum3_no_periodic_profile_with_nonzero_jump_sum` prove that any literal `1`-periodic
  piecewise-constant function has zero total jump sum modulo `2h*`, so for `j ≠ 0` the jump-sum
  constraint in `F^j_∞` would be unsatisfiable without the twisted `1`-periodicity
  `r(x + 1) = r(x) + j` induced by `N`-periodicity of `σ`.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter MeasureTheory Set
open scoped Topology

/-! ### Periodic wrapping, step evaluation, and `TwistedStepProfile` -/

/-- Wrap any real number `x` into `(0, 1]` by subtracting `⌈x⌉ - 1`. -/
noncomputable def periodicWrap (x : ℝ) : ℝ :=
  x - ((Int.ceil x - 1 : ℤ) : ℝ)

/-- Unfolding lemma for `periodicWrap`. -/
theorem periodicWrap_def (x : ℝ) :
    periodicWrap x = x - ((Int.ceil x - 1 : ℤ) : ℝ) := by rfl

/-- `periodicWrap x` always belongs to `Set.Ioc 0 1`. -/
theorem periodicWrap_mem_Ioc (x : ℝ) : periodicWrap x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [periodicWrap_def, Set.mem_Ioc]
  have h1 : (Int.ceil x : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have h2 : x ≤ (Int.ceil x : ℝ) := Int.le_ceil x
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- On `Set.Ioc 0 1`, `periodicWrap` is the identity. -/
@[simp] theorem periodicWrap_eq_self {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    periodicWrap x = x := by
  have hceil : Int.ceil x = 1 := Int.ceil_eq_iff.mpr ⟨by simp [hx.1], by simp [hx.2]⟩
  simp [periodicWrap_def, hceil]

/-- `periodicWrap` is `1`-periodic. -/
@[simp] theorem periodicWrap_add_one (x : ℝ) :
    periodicWrap (x + 1) = periodicWrap x := by
  simp only [periodicWrap_def, Int.ceil_add_one]
  push_cast
  ring

/-- `periodicWrap` is invariant under integer shifts. -/
@[simp] theorem periodicWrap_add_int (x : ℝ) (n : ℤ) :
    periodicWrap (x + n) = periodicWrap x := by
  simp only [periodicWrap_def, Int.ceil_add_intCast]
  push_cast
  ring

/-- Validity predicate for a strictly increasing list of right endpoints `(a_i, v_i)` partitioning
`(lo, 1]` with final endpoint `1`. -/
def IsValidStepsFrom {m : ℕ} (lo : ℝ) : List (ℝ × ZMod m) → Prop
  | [] => False
  | [(a, _)] => lo < a ∧ a = 1
  | (a, _) :: b :: rest => lo < a ∧ IsValidStepsFrom a (b :: rest)

/-- Validity predicate for a strictly increasing step partition `(0, a_1], ..., (a_{k-1}, 1]`. -/
def IsValidSteps {m : ℕ} (steps : List (ℝ × ZMod m)) : Prop :=
  IsValidStepsFrom 0 steps

/-- Unfolding lemma for `IsValidSteps`. -/
theorem isValidSteps_def {m : ℕ} (steps : List (ℝ × ZMod m)) :
    IsValidSteps steps = IsValidStepsFrom 0 steps := by rfl

/-- Base unfolding for `IsValidStepsFrom` on the empty list. -/
@[simp] theorem isValidStepsFrom_nil {m : ℕ} (lo : ℝ) :
    IsValidStepsFrom (m := m) lo [] = False := by rfl

/-- Base unfolding for `IsValidStepsFrom` on a singleton list. -/
@[simp] theorem isValidStepsFrom_singleton {m : ℕ} (lo a : ℝ) (v : ZMod m) :
    IsValidStepsFrom lo [(a, v)] = (lo < a ∧ a = 1) := by rfl

/-- Step unfolding for `IsValidStepsFrom` on a list of length at least `2`. -/
@[simp] theorem isValidStepsFrom_cons_cons {m : ℕ} (lo a b : ℝ) (u v : ZMod m)
    (rest : List (ℝ × ZMod m)) :
    IsValidStepsFrom lo ((a, u) :: (b, v) :: rest) =
      (lo < a ∧ IsValidStepsFrom a ((b, v) :: rest)) := by rfl

theorem isValidStepsFrom_ne_nil {m : ℕ} {lo : ℝ} {steps : List (ℝ × ZMod m)}
    (h : IsValidStepsFrom lo steps) : steps ≠ [] := by
  cases steps <;> simp_all

/-- Every valid step list is non-empty. -/
theorem isValidSteps_ne_nil {m : ℕ} {steps : List (ℝ × ZMod m)} (h : IsValidSteps steps) :
    steps ≠ [] :=
  isValidStepsFrom_ne_nil h

private theorem isValidStepsFrom_bounds {m : ℕ} :
    ∀ {lo : ℝ} {steps : List (ℝ × ZMod m)}, IsValidStepsFrom lo steps →
      ∀ i (hi : i < steps.length), lo < steps[i].1 ∧ steps[i].1 ≤ 1
  | lo, [], h, _, _ => by simp at h
  | lo, [(a, v)], h, 0, _ => by
    simp only [isValidStepsFrom_singleton] at h
    simp only [List.getElem_cons_zero]
    exact ⟨h.1, h.2.le⟩
  | lo, (a, u) :: (b, v) :: rest, h, 0, _ => by
    simp only [isValidStepsFrom_cons_cons] at h
    have h0 := isValidStepsFrom_bounds h.2 0 (by simp)
    simp only [List.getElem_cons_zero] at h0 ⊢
    exact ⟨h.1, h0.1.le.trans h0.2⟩
  | lo, (a, u) :: (b, v) :: rest, h, i + 1, hi => by
    simp only [isValidStepsFrom_cons_cons] at h
    have hi' : i < ((b, v) :: rest).length := by
      simp only [List.length_cons] at hi ⊢; omega
    have hrec := isValidStepsFrom_bounds h.2 i hi'
    simp only [List.getElem_cons_succ]
    exact ⟨h.1.trans hrec.1, hrec.2⟩

private theorem isValidStepsFrom_strictMono {m : ℕ} :
    ∀ {lo : ℝ} {steps : List (ℝ × ZMod m)}, IsValidStepsFrom lo steps →
      ∀ i j (hij : i < j) (hj : j < steps.length), steps[i].1 < steps[j].1
  | _, [], h, _, _, _, _ => by simp at h
  | _, [(_, _)], _, i, j, hij, hj => by simp only [List.length_singleton] at hj; omega
  | lo, (a, u) :: (b, v) :: rest, h, 0, j + 1, _, hj => by
    simp only [isValidStepsFrom_cons_cons] at h
    have hj' : j < ((b, v) :: rest).length := by
      simp only [List.length_cons] at hj ⊢; omega
    have hbd := isValidStepsFrom_bounds h.2 j hj'
    simpa using hbd.1
  | lo, (a, u) :: (b, v) :: rest, h, i + 1, j + 1, hij, hj => by
    simp only [isValidStepsFrom_cons_cons] at h
    have hj' : j < ((b, v) :: rest).length := by
      simp only [List.length_cons] at hj ⊢; omega
    exact isValidStepsFrom_strictMono h.2 i j (Nat.lt_of_succ_lt_succ hij) hj'

private theorem isValidStepsFrom_last_eq {m : ℕ} :
    ∀ {lo : ℝ} {steps : List (ℝ × ZMod m)} (h : IsValidStepsFrom lo steps),
      (steps[steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil
        (isValidStepsFrom_ne_nil h)) Nat.one_pos)).1 = 1
  | _, [], h => by simp at h
  | _, [(a, _)], h => by simp only [isValidStepsFrom_singleton] at h; simp [h.2]
  | _, (a, u) :: (b, v) :: rest, h => by
    simp only [isValidStepsFrom_cons_cons] at h
    have hrec := isValidStepsFrom_last_eq h.2
    simpa [List.length_cons] using hrec

/-- Evaluate a step list `[(a_1, v_1), ..., (a_k, v_k)]` on `x` by selecting the first pair with
`x ≤ a_i`. -/
noncomputable def evalSteps {m : ℕ} : List (ℝ × ZMod m) → ℝ → ZMod m
  | [], _ => 0
  | (a, v) :: rest, x => if x ≤ a then v else evalSteps rest x

/-- Base unfolding for `evalSteps` on the empty list. -/
@[simp] theorem evalSteps_nil {m : ℕ} (x : ℝ) : evalSteps (m := m) [] x = 0 := by rfl

/-- Step unfolding for `evalSteps`. -/
@[simp] theorem evalSteps_cons {m : ℕ} (a : ℝ) (v : ZMod m) (rest : List (ℝ × ZMod m))
    (x : ℝ) :
    evalSteps ((a, v) :: rest) x = if x ≤ a then v else evalSteps rest x := by rfl

/-- Left endpoint of the `i`-th step interval in `steps`, starting from `lo`. -/
noncomputable def stepLowerFrom {m : ℕ} (lo : ℝ) (steps : List (ℝ × ZMod m)) (i : ℕ) : ℝ :=
  if i = 0 then lo
  else if hi : i - 1 < steps.length then (steps[i - 1]'hi).1 else 1

/-- Unfolding lemma for `stepLowerFrom`. -/
theorem stepLowerFrom_def {m : ℕ} (lo : ℝ) (steps : List (ℝ × ZMod m)) (i : ℕ) :
    stepLowerFrom lo steps i =
      if i = 0 then lo
      else if hi : i - 1 < steps.length then (steps[i - 1]'hi).1 else 1 := by rfl

private theorem stepLowerFrom_succ_cons {m : ℕ} (lo a : ℝ) (u : ZMod m)
    (rest : List (ℝ × ZMod m)) {i : ℕ} (hi : i < rest.length) :
    stepLowerFrom lo ((a, u) :: rest) (i + 1) = stepLowerFrom a rest i := by
  cases i with
  | zero => simp [stepLowerFrom_def]
  | succ k =>
    have hk : k < rest.length := by omega
    simp [stepLowerFrom_def, hk]

private theorem evalSteps_eq_getElem_aux {m : ℕ} :
    ∀ {lo : ℝ} {steps : List (ℝ × ZMod m)}, IsValidStepsFrom lo steps →
      ∀ {i : ℕ} (hi : i < steps.length) {x : ℝ},
        stepLowerFrom lo steps i < x → x ≤ steps[i].1 → evalSteps steps x = steps[i].2
  | _, [], h, _, _, _, _, _ => by simp at h
  | lo, [(a, v)], h, 0, _, x, _, hhi => by
    simp only [evalSteps_cons, List.getElem_cons_zero] at hhi ⊢
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hhi)
  | _, [(_, _)], _, i + 1, hi, _, _, _ => by simp only [List.length_singleton] at hi; omega
  | lo, (a, u) :: (b, v) :: rest, h, 0, _, x, _, hhi => by
    simp only [evalSteps_cons, List.getElem_cons_zero] at hhi ⊢
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hhi)
  | lo, (a, u) :: (b, v) :: rest, h, i + 1, hi, x, hlo, hhi => by
    simp only [isValidStepsFrom_cons_cons] at h
    have hi' : i < ((b, v) :: rest).length := by
      simp only [List.length_cons] at hi ⊢; omega
    rw [stepLowerFrom_succ_cons lo a u ((b, v) :: rest) hi'] at hlo
    have hprev : a < x := by
      cases i with
      | zero => simpa [stepLowerFrom_def] using hlo
      | succ k =>
        have hk : k < ((b, v) :: rest).length := by
          simp only [List.length_cons] at hi' ⊢; omega
        have hstep_eq : stepLowerFrom a ((b, v) :: rest) (k + 1) =
            (((b, v) :: rest)[k]'hk).1 := by
          have hk' : k ≤ rest.length := by simpa using hk
          simp [stepLowerFrom_def, hk']
        have hlt : a < stepLowerFrom a ((b, v) :: rest) (k + 1) := by
          rw [hstep_eq]
          exact (isValidStepsFrom_bounds h.2 k hk).1
        exact hlt.trans hlo
    have hnot : ¬ x ≤ a := not_le.mpr hprev
    rw [evalSteps_cons, ite_eq_right_iff.mpr fun hx ↦ False.elim (hnot hx)]
    exact evalSteps_eq_getElem_aux h.2 hi' hlo (by simpa using hhi)

private theorem exists_step_interval_aux {m : ℕ} :
    ∀ {lo : ℝ} {steps : List (ℝ × ZMod m)}, IsValidStepsFrom lo steps →
      ∀ {x : ℝ}, lo < x → x ≤ 1 →
        ∃ (i : ℕ) (hi : i < steps.length),
          stepLowerFrom lo steps i < x ∧ x ≤ steps[i].1
  | _, [], h, _, _, _ => by simp at h
  | lo, [(a, v)], h, x, hlo, hhi => by
    simp only [isValidStepsFrom_singleton] at h
    refine ⟨0, by simp, ?_, ?_⟩
    · simpa [stepLowerFrom_def] using hlo
    · simpa [h.2] using hhi
  | lo, (a, u) :: (b, v) :: rest, h, x, hlo, hhi => by
    simp only [isValidStepsFrom_cons_cons] at h
    by_cases hxa : x ≤ a
    · exact ⟨0, by simp, by simpa [stepLowerFrom_def] using hlo, hxa⟩
    · have hax : a < x := lt_of_not_ge hxa
      obtain ⟨i, hi, h1, h2⟩ := exists_step_interval_aux h.2 hax hhi
      refine ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, ?_, by simpa using h2⟩
      rw [stepLowerFrom_succ_cons lo a u ((b, v) :: rest) hi]
      exact h1

private theorem evalSteps_comp_measurable {m : ℕ} (steps : List (ℝ × ZMod m))
    (h : ZMod m → ℝ → ℝ) (hh : ∀ v : ZMod m, Measurable (h v)) :
    Measurable (fun x : ℝ ↦ h (evalSteps steps x) x) := by
  induction steps with
  | nil => simpa using hh 0
  | cons p rest ih =>
    rcases p with ⟨a, v⟩
    have heq : (fun x : ℝ ↦ h (evalSteps ((a, v) :: rest) x) x) =
        fun x : ℝ ↦ if x ≤ a then h v x else h (evalSteps rest x) x := by
      ext x; by_cases hx : x ≤ a <;> simp [hx]
    rw [heq]
    exact Measurable.ite measurableSet_Iic (hh v) ih

/-- Left-continuous piecewise-constant functions `ℝ → ZMod m` with twisted `1`-periodicity
`r(x + 1) = r(x) + j`, represented on `(0, 1]` by finitely many half-open steps `(a_{i-1}, a_i]`.
-/
structure TwistedStepProfile (m : ℕ) [NeZero m] (j : ZMod m) where
  /-- Underlying function `ℝ → ZMod m`. -/
  toFun : ℝ → ZMod m
  /-- Twisted `1`-periodicity `r(x + 1) = r(x) + j`. -/
  twist_add_one' : ∀ x : ℝ, toFun (x + 1) = toFun x + j
  /-- Existence of a finite step representation on `Set.Ioc 0 1`. -/
  exists_steps' : ∃ steps : List (ℝ × ZMod m),
    IsValidSteps steps ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, toFun x = evalSteps steps x

/-- Extensionality for `TwistedStepProfile`. -/
@[ext] theorem TwistedStepProfile.ext {m : ℕ} [NeZero m] {j : ZMod m}
    {r s : TwistedStepProfile m j} (h : ∀ x : ℝ, r.toFun x = s.toFun x) : r = s := by
  cases r; cases s; congr 1; exact funext h

/-- Twisted `1`-periodicity `r(x + 1) = r(x) + j`. -/
theorem TwistedStepProfile.twist_add_one {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) : r.toFun (x + 1) = r.toFun x + j :=
  r.twist_add_one' x

/-- Twisted natural-shift formula `r(x + n) = r(x) + n * j`. -/
theorem TwistedStepProfile.twist_add_nat {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) (n : ℕ) :
    r.toFun (x + n) = r.toFun x + (n : ZMod m) * j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 := by push_cast; ring
    rw [h1, r.twist_add_one, ih]
    push_cast
    ring

/-- Twisted integer-shift formula `r(x + n) = r(x) + n * j`. -/
theorem TwistedStepProfile.twist_add_int {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) (n : ℤ) :
    r.toFun (x + n) = r.toFun x + (n : ZMod m) * j := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using r.twist_add_nat x k
  · have h := r.twist_add_nat (x - k) k
    have hx : x - (k : ℝ) + (k : ℝ) = x := by ring
    rw [hx] at h
    push_cast
    linear_combination -h

/-- Reduction of `r.toFun x` to `(0, 1]` via `periodicWrap x`. -/
theorem TwistedStepProfile.toFun_eq_periodicWrap {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) :
    r.toFun x = r.toFun (periodicWrap x) + ((Int.ceil x - 1 : ℤ) : ZMod m) * j := by
  have hx : x = periodicWrap x + ((Int.ceil x - 1 : ℤ) : ℝ) := by
    rw [periodicWrap_def]; ring
  conv_lhs => rw [hx]
  exact r.twist_add_int (periodicWrap x) (Int.ceil x - 1)

/-- Canonical constructor for `TwistedStepProfile m j` from a valid step partition `steps` on
`(0, 1]`, extended to `ℝ` via twisted `1`-periodicity. -/
noncomputable def TwistedStepProfile.ofSteps (m : ℕ) [NeZero m] (j : ZMod m)
    (steps : List (ℝ × ZMod m)) (hvalid : IsValidSteps steps) : TwistedStepProfile m j where
  toFun := fun x ↦ evalSteps steps (periodicWrap x) + ((Int.ceil x - 1 : ℤ) : ZMod m) * j
  twist_add_one' := fun x ↦ by
    simp only [periodicWrap_add_one, Int.ceil_add_one]
    push_cast
    ring
  exists_steps' := ⟨steps, hvalid, fun x hx ↦ by
    have hceil : Int.ceil x = 1 := Int.ceil_eq_iff.mpr ⟨by simp [hx.1], by simp [hx.2]⟩
    simp [hx, hceil]⟩

/-- Unapplied unfolding lemma for `(ofSteps ...).toFun`. -/
theorem TwistedStepProfile.ofSteps_toFun_def (m : ℕ) [NeZero m] (j : ZMod m)
    (steps : List (ℝ × ZMod m)) (hvalid : IsValidSteps steps) :
    (TwistedStepProfile.ofSteps m j steps hvalid).toFun =
      fun x ↦ evalSteps steps (periodicWrap x) + ((Int.ceil x - 1 : ℤ) : ZMod m) * j := by rfl

/-- Evaluation of `ofSteps` on `(0, 1]`. -/
@[simp] theorem TwistedStepProfile.ofSteps_apply_Ioc {m : ℕ} [NeZero m] {j : ZMod m}
    {steps : List (ℝ × ZMod m)} (hvalid : IsValidSteps steps) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (TwistedStepProfile.ofSteps m j steps hvalid).toFun x = evalSteps steps x := by
  have hceil : Int.ceil x = 1 := Int.ceil_eq_iff.mpr ⟨by simp [hx.1], by simp [hx.2]⟩
  simp [ofSteps_toFun_def, hx, hceil]

/-- Exact evaluation of `ofSteps` on the `i`-th half-open interval `(stepLowerFrom 0 steps i, a_i]`.
-/
theorem TwistedStepProfile.ofSteps_apply_interval {m : ℕ} [NeZero m] {j : ZMod m}
    {steps : List (ℝ × ZMod m)} (hvalid : IsValidSteps steps) {i : ℕ} (hi : i < steps.length)
    {x : ℝ} (hlo : stepLowerFrom 0 steps i < x) (hhi : x ≤ steps[i].1) :
    (TwistedStepProfile.ofSteps m j steps hvalid).toFun x = steps[i].2 := by
  have hx_pos : 0 < x := by
    by_cases hi0 : i = 0
    · subst hi0; simpa [stepLowerFrom_def] using hlo
    · have hi1 : i - 1 < steps.length := by omega
      have h0 := (isValidStepsFrom_bounds hvalid (i - 1) hi1).1
      simp only [stepLowerFrom_def, hi0, ↓reduceIte, hi1, ↓reduceDIte] at hlo
      exact h0.trans hlo
  have hx_le1 : x ≤ 1 := hhi.trans (isValidStepsFrom_bounds hvalid i hi).2
  rw [ofSteps_apply_Ioc hvalid ⟨hx_pos, hx_le1⟩]
  exact evalSteps_eq_getElem_aux hvalid hi hlo hhi

/-- Constant-value `TwistedStepProfile` on `(0, 1]` with twisted `1`-periodicity. -/
noncomputable def TwistedStepProfile.ofSingle (m : ℕ) [NeZero m] (j v : ZMod m) :
    TwistedStepProfile m j :=
  TwistedStepProfile.ofSteps m j [(1, v)] (by simp [isValidSteps_def])

/-- Unfolding lemma for `TwistedStepProfile.ofSingle`. -/
theorem TwistedStepProfile.ofSingle_def (m : ℕ) [NeZero m] (j v : ZMod m) :
    TwistedStepProfile.ofSingle m j v =
      TwistedStepProfile.ofSteps m j [(1, v)] (by simp [isValidSteps_def]) := by rfl

/-- Evaluation of `ofSingle` on `(0, 1]`. -/
@[simp] theorem TwistedStepProfile.ofSingle_apply_Ioc {m : ℕ} [NeZero m] (j v : ZMod m)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (TwistedStepProfile.ofSingle m j v).toFun x = v := by
  rw [ofSingle_def, ofSteps_apply_Ioc _ hx, evalSteps_cons, ite_eq_left_iff.mpr (by
    intro hnot; exact False.elim (hnot hx.2))]

/-! ### Left-constancy, right limits, jump points, and jump sizes -/

/-- Every `TwistedStepProfile` is locally constant from the left at every `x : ℝ`. -/
theorem TwistedStepProfile.exists_left_const {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, x - δ < y → y ≤ x → r.toFun y = r.toFun x := by
  obtain ⟨steps, hvalid, hev⟩ := r.exists_steps'
  let n : ℤ := Int.ceil x - 1
  let x₀ : ℝ := periodicWrap x
  have hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1 := periodicWrap_mem_Ioc x
  obtain ⟨i, hi, hlo, hhi⟩ := exists_step_interval_aux hvalid hx₀.1 hx₀.2
  let δ : ℝ := x₀ - stepLowerFrom 0 steps i
  have hδ : 0 < δ := sub_pos.mpr hlo
  refine ⟨δ, hδ, fun y hy1 hy2 ↦ ?_⟩
  have hy_sub_lo : stepLowerFrom 0 steps i < y - (n : ℝ) := by
    have : x₀ = x - (n : ℝ) := rfl
    linarith
  have hy_sub_hi : y - (n : ℝ) ≤ steps[i].1 := by
    have : x₀ = x - (n : ℝ) := rfl
    linarith
  have hy_pos : 0 < y - (n : ℝ) := by
    by_cases hi0 : i = 0
    · subst hi0; simpa [stepLowerFrom_def] using hy_sub_lo
    · have hi1 : i - 1 < steps.length := by omega
      have h0 := (isValidStepsFrom_bounds hvalid (i - 1) hi1).1
      simp only [stepLowerFrom_def, hi0, ↓reduceIte, hi1, ↓reduceDIte] at hy_sub_lo
      exact h0.trans hy_sub_lo
  have hy_le1 : y - (n : ℝ) ≤ 1 := hy_sub_hi.trans (isValidStepsFrom_bounds hvalid i hi).2
  have hstep_y : r.toFun (y - (n : ℝ)) = steps[i].2 := by
    rw [hev _ ⟨hy_pos, hy_le1⟩]
    exact evalSteps_eq_getElem_aux hvalid hi hy_sub_lo hy_sub_hi
  have hstep_x : r.toFun x₀ = steps[i].2 := by
    rw [hev _ hx₀]
    exact evalSteps_eq_getElem_aux hvalid hi hlo hhi
  have hy_eq : y = (y - (n : ℝ)) + (n : ℝ) := by ring
  have hx_eq : x = x₀ + (n : ℝ) := by dsimp [x₀, n]; rw [periodicWrap_def]; ring
  rw [hy_eq, r.twist_add_int (y - (n : ℝ)) n, hstep_y]
  conv_rhs => rw [hx_eq, r.twist_add_int x₀ n, hstep_x]

private theorem exists_first_gt_aux {m : ℕ} :
    ∀ {lo : ℝ} {steps : List (ℝ × ZMod m)}, IsValidStepsFrom lo steps →
      ∀ {x : ℝ}, lo ≤ x → x < 1 →
        ∃ (i : ℕ) (hi : i < steps.length),
          (if _ : i = 0 then lo else (steps[i - 1]'(by omega)).1) ≤ x ∧ x < steps[i].1
  | _, [], h, _, _, _ => by simp at h
  | lo, [(a, v)], h, x, hlo, hhi => by
    simp only [isValidStepsFrom_singleton] at h
    exact ⟨0, by simp, by simpa using hlo, by simpa [h.2] using hhi⟩
  | lo, (a, u) :: (b, v) :: rest, h, x, hlo, hhi => by
    simp only [isValidStepsFrom_cons_cons] at h
    by_cases hxa : x < a
    · exact ⟨0, by simp, by simpa using hlo, by simpa using hxa⟩
    · have hax : a ≤ x := le_of_not_gt hxa
      obtain ⟨i, hi, h1, h2⟩ := exists_first_gt_aux h.2 hax hhi
      refine ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, ?_, by simpa using h2⟩
      cases i with
      | zero => simpa using hax
      | succ k => simpa using h1

/-- Every `TwistedStepProfile` is locally constant from the right at every `x : ℝ`. -/
theorem TwistedStepProfile.exists_right_const {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) :
    ∃ (v : ZMod m) (δ : ℝ), 0 < δ ∧ ∀ y : ℝ, x < y → y ≤ x + δ → r.toFun y = v := by
  obtain ⟨steps, hvalid, hev⟩ := r.exists_steps'
  let n : ℤ := Int.floor x
  let x₀ : ℝ := x - (n : ℝ)
  have hx₀_ge : 0 ≤ x₀ := sub_nonneg.mpr (Int.floor_le x)
  have hx₀_lt : x₀ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  obtain ⟨i, hi, hlo, hhi⟩ := exists_first_gt_aux hvalid hx₀_ge hx₀_lt
  let δ : ℝ := steps[i].1 - x₀
  have hδ : 0 < δ := sub_pos.mpr hhi
  refine ⟨steps[i].2 + (n : ZMod m) * j, δ, hδ, fun y hy1 hy2 ↦ ?_⟩
  have hy_sub_lo : stepLowerFrom 0 steps i < y - (n : ℝ) := by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceDIte] at hlo
      simp only [stepLowerFrom_def, ↓reduceIte]
      dsimp [x₀] at hlo hy1 ⊢
      linarith
    · simp only [dite_eq_right hi0] at hlo
      have hi1 : i - 1 < steps.length := by omega
      simp only [stepLowerFrom_def, hi0, ↓reduceIte, hi1, ↓reduceDIte]
      dsimp [x₀] at hlo hy1 ⊢
      linarith
  have hy_sub_hi : y - (n : ℝ) ≤ steps[i].1 := by
    dsimp [x₀, δ] at hy2
    linarith
  have hy_pos : 0 < y - (n : ℝ) := by dsimp [x₀] at hx₀_ge hy1; linarith
  have hy_le1 : y - (n : ℝ) ≤ 1 := hy_sub_hi.trans (isValidStepsFrom_bounds hvalid i hi).2
  have hstep_y : r.toFun (y - (n : ℝ)) = steps[i].2 := by
    rw [hev _ ⟨hy_pos, hy_le1⟩]
    exact evalSteps_eq_getElem_aux hvalid hi hy_sub_lo hy_sub_hi
  have hy_eq : y = (y - (n : ℝ)) + (n : ℝ) := by ring
  rw [hy_eq, r.twist_add_int (y - (n : ℝ)) n, hstep_y]

/-- Right limit `r(x⁺)` of a `TwistedStepProfile` at `x : ℝ`. -/
noncomputable def TwistedStepProfile.rightLim {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) : ZMod m :=
  Classical.choose (r.exists_right_const x)

/-- Specification of `rightLim`: `r.toFun` equals `r.rightLim x` on `(x, x + δ]` for some
`δ > 0`. -/
theorem TwistedStepProfile.rightLim_spec {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, x < y → y ≤ x + δ → r.toFun y = r.rightLim x :=
  Classical.choose_spec (r.exists_right_const x)

/-- Uniqueness characterization of `rightLim` from any right neighborhood `(x, x + δ]`. -/
theorem TwistedStepProfile.rightLim_eq_of_eventually {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) {x : ℝ} {v : ZMod m} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y : ℝ, x < y → y ≤ x + δ → r.toFun y = v) :
    r.rightLim x = v := by
  obtain ⟨δ', hδ', h'⟩ := r.rightLim_spec x
  let y := x + min δ δ' / 2
  have hy1 : x < y := by dsimp [y]; linarith [lt_min hδ hδ']
  have hy_d : y ≤ x + δ := by dsimp [y]; linarith [min_le_left δ δ', lt_min hδ hδ']
  have hy_d' : y ≤ x + δ' := by dsimp [y]; linarith [min_le_right δ δ', lt_min hδ hδ']
  rw [← h' y hy1 hy_d', h y hy1 hy_d]

/-- Twisted `1`-periodicity of `rightLim`: `r.rightLim (x + 1) = r.rightLim x + j`. -/
@[simp] theorem TwistedStepProfile.rightLim_add_one {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) :
    r.rightLim (x + 1) = r.rightLim x + j := by
  obtain ⟨δ, hδ, hspec⟩ := r.rightLim_spec x
  refine r.rightLim_eq_of_eventually hδ fun y hy1 hy2 ↦ ?_
  have hy' : y = (y - 1) + 1 := by ring
  rw [hy', r.twist_add_one, hspec (y - 1) (by linarith) (by linarith)]

/-- On the open interior of a step `(a_{i-1}, a_i)`, `rightLim` equals the step value. -/
theorem TwistedStepProfile.rightLim_ofSteps_interior {m : ℕ} [NeZero m] {j : ZMod m}
    {steps : List (ℝ × ZMod m)} (hvalid : IsValidSteps steps) {i : ℕ} (hi : i < steps.length)
    {x : ℝ} (hlo : stepLowerFrom 0 steps i < x) (hhi : x < steps[i].1) :
    (TwistedStepProfile.ofSteps m j steps hvalid).rightLim x = steps[i].2 := by
  refine (TwistedStepProfile.ofSteps m j steps hvalid).rightLim_eq_of_eventually
    (sub_pos.mpr hhi) fun y hy1 hy2 ↦ ?_
  exact TwistedStepProfile.ofSteps_apply_interval hvalid hi (hlo.trans hy1) (by linarith)

/-- At an interior breakpoint `steps[i].1` (`i + 1 < steps.length`), `rightLim` equals
`steps[i + 1].2`. -/
theorem TwistedStepProfile.rightLim_ofSteps_step {m : ℕ} [NeZero m] {j : ZMod m}
    {steps : List (ℝ × ZMod m)} (hvalid : IsValidSteps steps) {i : ℕ}
    (hi : i + 1 < steps.length) :
    (TwistedStepProfile.ofSteps m j steps hvalid).rightLim steps[i].1 = steps[i + 1].2 := by
  have hlt : steps[i].1 < steps[i + 1].1 :=
    isValidStepsFrom_strictMono hvalid i (i + 1) (Nat.lt_succ_self i) hi
  refine (TwistedStepProfile.ofSteps m j steps hvalid).rightLim_eq_of_eventually
    (sub_pos.mpr hlt) fun y hy1 hy2 ↦ ?_
  have hstep : stepLowerFrom 0 steps (i + 1) = steps[i].1 := by
    simp [stepLowerFrom_def, show i < steps.length by omega]
  exact TwistedStepProfile.ofSteps_apply_interval hvalid hi (hstep ▸ hy1) (by linarith)

/-- At `x = 1`, `rightLim` of `ofSteps` equals `steps[0].2 + j`. -/
theorem TwistedStepProfile.rightLim_ofSteps_one {m : ℕ} [NeZero m] {j : ZMod m}
    {steps : List (ℝ × ZMod m)} (hvalid : IsValidSteps steps) :
    (TwistedStepProfile.ofSteps m j steps hvalid).rightLim 1 =
      (steps[0]'(List.length_pos_of_ne_nil (isValidSteps_ne_nil hvalid))).2 + j := by
  have h0pos : 0 < steps.length := List.length_pos_of_ne_nil (isValidSteps_ne_nil hvalid)
  have hbd := (isValidStepsFrom_bounds hvalid 0 h0pos).1
  refine (TwistedStepProfile.ofSteps m j steps hvalid).rightLim_eq_of_eventually hbd
    fun y hy1 hy2 ↦ ?_
  have hy_sub : y = (y - 1) + 1 := by ring
  rw [hy_sub, (TwistedStepProfile.ofSteps m j steps hvalid).twist_add_one]
  congr 1
  exact TwistedStepProfile.ofSteps_apply_interval hvalid h0pos
    (by simpa [stepLowerFrom_def] using sub_pos.mpr hy1) (by linarith)

/-- Finite set of jump discontinuities of `r` in `(0, 1]`. -/
noncomputable def TwistedStepProfile.jumpPoints {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) : Finset ℝ :=
  ((Classical.choose r.exists_steps').map Prod.fst).toFinset.filter
    fun x ↦ r.rightLim x ≠ r.toFun x

private theorem not_mem_jumpPoints_of_steps {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) {steps : List (ℝ × ZMod m)}
    (hvalid : IsValidSteps steps) (hev : ∀ x ∈ Set.Ioc (0 : ℝ) 1, r.toFun x = evalSteps steps x)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hx_not : x ∉ (steps.map Prod.fst).toFinset) :
    r.rightLim x = r.toFun x := by
  obtain ⟨i, hi, hlo, hhi⟩ := exists_step_interval_aux hvalid hx.1 hx.2
  have hne : x ≠ steps[i].1 := fun hxeq ↦ by
    apply hx_not
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨steps[i], List.getElem_mem hi, hxeq.symm⟩
  have hx_lt : x < steps[i].1 := lt_of_le_of_ne hhi hne
  have hrx : r.toFun x = steps[i].2 := by
    rw [hev x hx]
    exact evalSteps_eq_getElem_aux hvalid hi hlo hhi
  refine r.rightLim_eq_of_eventually (sub_pos.mpr hx_lt) fun y hy1 hy2 ↦ ?_
  have hy_pos : 0 < y := hx.1.trans hy1
  have hy_le1 : y ≤ 1 :=
    (by linarith : y ≤ steps[i].1).trans (isValidStepsFrom_bounds hvalid i hi).2
  rw [hev y ⟨hy_pos, hy_le1⟩]
  exact (evalSteps_eq_getElem_aux hvalid hi (hlo.trans hy1) (by linarith)).trans hrx.symm

/-- Membership characterization for `r.jumpPoints`: `x ∈ r.jumpPoints` iff `x ∈ Set.Ioc 0 1` and
`r.rightLim x ≠ r.toFun x`. -/
theorem TwistedStepProfile.mem_jumpPoints_iff {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) :
    x ∈ r.jumpPoints ↔ x ∈ Set.Ioc (0 : ℝ) 1 ∧ r.rightLim x ≠ r.toFun x := by
  classical
  have hspec := Classical.choose_spec r.exists_steps'
  let steps := Classical.choose r.exists_steps'
  change x ∈ (steps.map Prod.fst).toFinset.filter (fun x ↦ r.rightLim x ≠ r.toFun x) ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx_mem, hne⟩
    rw [List.mem_toFinset, List.mem_map] at hx_mem
    obtain ⟨p, hp_mem, rfl⟩ := hx_mem
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp_mem
    have hbd := isValidStepsFrom_bounds hspec.1 i hi
    rw [hpi] at hbd
    exact ⟨⟨hbd.1, hbd.2⟩, hne⟩
  · rintro ⟨hx, hne⟩
    refine ⟨?_, hne⟩
    by_contra hx_not
    exact hne (not_mem_jumpPoints_of_steps r hspec.1 hspec.2 hx hx_not)

/-- Every jump point of `r` lies in `Set.Ioc 0 1`. -/
theorem TwistedStepProfile.jumpPoints_subset_Ioc {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) : ↑r.jumpPoints ⊆ Set.Ioc (0 : ℝ) 1 :=
  fun x hx ↦ ((r.mem_jumpPoints_iff x).mp hx).1

/-- Any valid step representation of `r` contains `r.jumpPoints` among its step endpoints. -/
theorem TwistedStepProfile.jumpPoints_subset_steps {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) {steps : List (ℝ × ZMod m)} (hvalid : IsValidSteps steps)
    (hev : ∀ x ∈ Set.Ioc (0 : ℝ) 1, r.toFun x = evalSteps steps x) :
    r.jumpPoints ⊆ (steps.map Prod.fst).toFinset := by
  intro x hx
  rw [r.mem_jumpPoints_iff] at hx
  by_contra hnot
  exact hx.2 (not_mem_jumpPoints_of_steps r hvalid hev hx.1 hnot)

/-- Jump size `Δr(x) = r(x⁺) - r(x)` of a `TwistedStepProfile`. -/
noncomputable def TwistedStepProfile.jumpSize {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) : ZMod m :=
  r.rightLim x - r.toFun x

/-- Unapplied unfolding lemma for `TwistedStepProfile.jumpSize`. -/
theorem TwistedStepProfile.jumpSize_def {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) :
    r.jumpSize = fun x ↦ r.rightLim x - r.toFun x := by rfl

/-- Applied unfolding lemma for `TwistedStepProfile.jumpSize`. -/
@[simp] theorem TwistedStepProfile.jumpSize_apply {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) (x : ℝ) :
    r.jumpSize x = r.rightLim x - r.toFun x := by rfl

/-- On `(0, 1]`, `jumpSize` vanishes outside `r.jumpPoints`. -/
theorem TwistedStepProfile.jumpSize_eq_zero_of_notMem {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hnot : x ∉ r.jumpPoints) :
    r.jumpSize x = 0 := by
  rw [r.mem_jumpPoints_iff] at hnot
  push Not at hnot
  simp [hnot hx]

private theorem eq_ofSteps_of_steps {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) {steps : List (ℝ × ZMod m)} (hvalid : IsValidSteps steps)
    (hev : ∀ x ∈ Set.Ioc (0 : ℝ) 1, r.toFun x = evalSteps steps x) :
    r = TwistedStepProfile.ofSteps m j steps hvalid := by
  refine TwistedStepProfile.ext fun x ↦ ?_
  rw [r.toFun_eq_periodicWrap x,
    (TwistedStepProfile.ofSteps m j steps hvalid).toFun_eq_periodicWrap x,
    TwistedStepProfile.ofSteps_apply_Ioc hvalid (periodicWrap_mem_Ioc x),
    hev (periodicWrap x) (periodicWrap_mem_Ioc x)]

/-- If `(a, b)` contains no jump points of `r`, then `r.toFun` is constant on `(a, b]`. -/
theorem TwistedStepProfile.eq_on_Ioc_of_disjoint_jumpPoints {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hdisj : ∀ x ∈ Set.Ioo a b, x ∉ r.jumpPoints) :
    ∀ x ∈ Set.Ioc a b, r.toFun x = r.toFun b := by
  obtain ⟨steps, hvalid, hev⟩ := r.exists_steps'
  have hr_eq := eq_ofSteps_of_steps r hvalid hev
  subst hr_eq
  let r₀ := TwistedStepProfile.ofSteps m j steps hvalid
  have hstep_eq : ∀ (k i s : ℕ) (hle : i ≤ s), s - i = k → (hs : s < steps.length) →
      (∀ t, i ≤ t → (ht2 : t < s) → (steps[t]'(by omega)).1 ∉ r₀.jumpPoints) →
      (steps[i]'(by omega)).2 = steps[s].2 := by
    intro k
    induction k with
    | zero =>
      intro i s hle his _ _
      have heq : i = s := by omega
      subst heq
      rfl
    | succ k ih =>
      intro i s hle his hs hno
      have hi_lt : i < steps.length := by omega
      have hi_not : steps[i].1 ∉ r₀.jumpPoints := hno i le_rfl (by omega)
      have hbd := isValidStepsFrom_bounds hvalid i hi_lt
      rw [r₀.mem_jumpPoints_iff] at hi_not
      push Not at hi_not
      have hreq := hi_not ⟨hbd.1, hbd.2⟩
      have hl : r₀.toFun steps[i].1 = steps[i].2 := by
        refine TwistedStepProfile.ofSteps_apply_interval hvalid hi_lt ?_ le_rfl
        by_cases hi0 : i = 0
        · subst hi0; simpa [stepLowerFrom_def] using hbd.1
        · have hi1 : i - 1 < steps.length := by omega
          simp only [stepLowerFrom_def, hi0, ↓reduceIte, hi1, ↓reduceDIte]
          exact isValidStepsFrom_strictMono hvalid (i - 1) i (by omega) hi_lt
      rw [← hl, ← hreq, TwistedStepProfile.rightLim_ofSteps_step hvalid (by omega)]
      exact ih (i + 1) s (by omega) (by omega) hs fun t ht1 ht2 ↦ hno t (by omega) ht2
  intro x hx
  have hx_Ioc : x ∈ Set.Ioc 0 1 := ⟨ha0.trans_lt hx.1, hx.2.trans hb1⟩
  have hb_Ioc : b ∈ Set.Ioc 0 1 := ⟨ha0.trans_lt hab, hb1⟩
  obtain ⟨i, hi, hlo_x, hhi_x⟩ := exists_step_interval_aux hvalid hx_Ioc.1 hx_Ioc.2
  obtain ⟨s, hs, hlo_b, hhi_b⟩ := exists_step_interval_aux hvalid hb_Ioc.1 hb_Ioc.2
  have his : i ≤ s := by
    by_contra hsi
    have hsi' : s < i := Nat.lt_of_not_ge hsi
    have hi0 : i ≠ 0 := by omega
    have hi1 : i - 1 < steps.length := by omega
    have hle_step : steps[s].1 ≤ stepLowerFrom 0 steps i := by
      simp only [stepLowerFrom_def, hi0, ↓reduceIte, hi1, ↓reduceDIte]
      rcases eq_or_lt_of_le (by omega : s ≤ i - 1) with rfl | hslt
      · rfl
      · exact (isValidStepsFrom_strictMono hvalid s (i - 1) hslt hi1).le
    linarith [hx.2, hhi_b, hlo_x]
  rw [TwistedStepProfile.ofSteps_apply_Ioc hvalid hx_Ioc,
    evalSteps_eq_getElem_aux hvalid hi hlo_x hhi_x,
    TwistedStepProfile.ofSteps_apply_Ioc hvalid hb_Ioc,
    evalSteps_eq_getElem_aux hvalid hs hlo_b hhi_b]
  refine hstep_eq (s - i) i s his rfl hs fun t ht1 ht2 ↦ hdisj _ ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht1 with rfl | hit
    · exact hx.1.trans_le hhi_x
    · exact hx.1.trans_le (hhi_x.trans (isValidStepsFrom_strictMono hvalid i t hit (by omega)).le)
  · have hs0 : s ≠ 0 := by omega
    have hs1 : s - 1 < steps.length := by omega
    have hstep_s : stepLowerFrom 0 steps s = steps[s - 1].1 := by
      simp [stepLowerFrom_def, hs0, hs1]
    rcases eq_or_lt_of_le (by omega : t ≤ s - 1) with rfl | hts
    · exact hstep_s ▸ hlo_b
    · exact (isValidStepsFrom_strictMono hvalid t (s - 1) hts hs1).trans (hstep_s ▸ hlo_b)

/-! ### Jump-sum identity and Erratum #3 -/

private theorem list_ofFn_getElem_fst_map {α β : Type*} (L : List (ℝ × α)) (f : ℝ → β) :
    (List.ofFn fun i : Fin L.length ↦ f L[i.val].1) = (L.map Prod.fst).map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- For any twisted `1`-periodic step profile `r : TwistedStepProfile m j`, the sum of jump sizes
in `(0, 1]` equals the twist `j`. -/
theorem twisted_jump_sum_eq {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) :
    (∑ x ∈ r.jumpPoints, r.jumpSize x) = j := by
  classical
  obtain ⟨steps, hvalid, hev⟩ := r.exists_steps'
  let S_pts : Finset ℝ := (steps.map Prod.fst).toFinset
  have hsub : r.jumpPoints ⊆ S_pts := r.jumpPoints_subset_steps hvalid hev
  have hsum_eq : (∑ x ∈ r.jumpPoints, r.jumpSize x) = ∑ x ∈ S_pts, r.jumpSize x := by
    refine Finset.sum_subset hsub fun x hxS hxJ ↦ ?_
    rw [List.mem_toFinset, List.mem_map] at hxS
    obtain ⟨p, hp_mem, rfl⟩ := hxS
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp_mem
    have hbd := isValidStepsFrom_bounds hvalid i hi
    rw [hpi] at hbd
    exact r.jumpSize_eq_zero_of_notMem ⟨hbd.1, hbd.2⟩ hxJ
  rw [hsum_eq]
  have hnodup : (steps.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i k hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := isValidStepsFrom_strictMono hvalid i.val k.val hlt (by simpa using k.isLt)
      simp only [List.getElem_map] at hij
      linarith
    · have h1 := isValidStepsFrom_strictMono hvalid k.val i.val hlt (by simpa using i.isLt)
      simp only [List.getElem_map] at hij
      linarith
  have hlen : 0 < steps.length := List.length_pos_of_ne_nil (isValidStepsFrom_ne_nil hvalid)
  let r₀ := TwistedStepProfile.ofSteps m j steps hvalid
  have hr_eq : r = r₀ := TwistedStepProfile.ext fun x ↦ by
    rw [r.toFun_eq_periodicWrap x, r₀.toFun_eq_periodicWrap x]
    congr 1
    rw [TwistedStepProfile.ofSteps_apply_Ioc hvalid (periodicWrap_mem_Ioc x)]
    exact hev (periodicWrap x) (periodicWrap_mem_Ioc x)
  subst hr_eq
  have hS_sum : (∑ x ∈ S_pts, r₀.jumpSize x) =
      ∑ i : Fin steps.length, r₀.jumpSize steps[i.val].1 := by
    rw [List.sum_toFinset _ hnodup, ← list_ofFn_getElem_fst_map steps r₀.jumpSize,
      List.sum_ofFn]
  rw [hS_sum]
  have hfun_eq : (∑ i : Fin steps.length, r₀.jumpSize steps[i.val].1) =
      ∑ i : Fin steps.length, r₀.jumpSize (steps[i.val]?.elim 0 Prod.fst) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hfun_eq, Fin.sum_univ_eq_sum_range
    (fun i ↦ r₀.jumpSize (steps[i]?.elim 0 Prod.fst)) steps.length]
  have hsplit : (∑ i ∈ Finset.range steps.length,
        r₀.jumpSize (steps[i]?.elim 0 Prod.fst)) =
      (∑ i ∈ Finset.range (steps.length - 1),
        (steps[i + 1]?.elim 0 Prod.snd - steps[i]?.elim 0 Prod.snd)) +
      r₀.jumpSize steps[steps.length - 1].1 := by
    have hlen_eq : steps.length = (steps.length - 1) + 1 := (Nat.sub_add_cancel hlen).symm
    conv_lhs => rw [hlen_eq, Finset.sum_range_succ]
    have hlast : steps[steps.length - 1]?.elim 0 Prod.fst = steps[steps.length - 1].1 := by
      simp [List.getElem?_eq_getElem (Nat.sub_lt hlen Nat.one_pos)]
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi1 : i + 1 < steps.length := by omega
    have hi0 : i < steps.length := by omega
    simp only [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1, Option.elim_some]
    rw [r₀.jumpSize_apply, TwistedStepProfile.rightLim_ofSteps_step hvalid hi1]
    have hval_i : r₀.toFun steps[i].1 = steps[i].2 := by
      refine TwistedStepProfile.ofSteps_apply_interval hvalid hi0 ?_ le_rfl
      by_cases hi_z : i = 0
      · subst hi_z; simpa [stepLowerFrom_def] using (isValidStepsFrom_bounds hvalid 0 hi0).1
      · have hi_p : i - 1 < steps.length := by omega
        simp only [stepLowerFrom_def, hi_z, ↓reduceIte, hi_p, ↓reduceDIte]
        exact isValidStepsFrom_strictMono hvalid (i - 1) i (by omega) hi0
    rw [hval_i]
  rw [hsplit]
  have htel := Finset.sum_range_sub (fun i ↦ (steps[i]?.elim 0 Prod.snd : ZMod m))
    (steps.length - 1)
  rw [htel]
  have hlast_pt : steps[steps.length - 1].1 = 1 := isValidStepsFrom_last_eq hvalid
  have hlast_val : r₀.toFun 1 = steps[steps.length - 1].2 := by
    refine TwistedStepProfile.ofSteps_apply_interval hvalid (Nat.sub_lt hlen Nat.one_pos)
      ?_ hlast_pt.ge
    by_cases h1 : steps.length - 1 = 0
    · simp only [h1, stepLowerFrom_def, ↓reduceIte]; norm_num
    · have hp : steps.length - 1 - 1 < steps.length := by omega
      simp only [stepLowerFrom_def, h1, ↓reduceIte, hp, ↓reduceDIte]
      have hlt := isValidStepsFrom_strictMono hvalid (steps.length - 1 - 1) (steps.length - 1)
        (by omega) (Nat.sub_lt hlen Nat.one_pos)
      rwa [hlast_pt] at hlt
  have hj_last : r₀.jumpSize steps[steps.length - 1].1 =
      steps[0].2 + j - steps[steps.length - 1].2 := by
    rw [hlast_pt, r₀.jumpSize_apply, TwistedStepProfile.rightLim_ofSteps_one hvalid, hlast_val]
  rw [hj_last]
  have h0_elim : steps[0]?.elim 0 Prod.snd = steps[0].2 := by
    simp [List.getElem?_eq_getElem hlen]
  have hlast_elim : steps[steps.length - 1]?.elim 0 Prod.snd = steps[steps.length - 1].2 := by
    simp [List.getElem?_eq_getElem (Nat.sub_lt hlen Nat.one_pos)]
  rw [h0_elim, hlast_elim]
  ring

/-- Vanishing total jump for literal `1`-periodicity: every literal `1`-periodic
piecewise-constant profile `r : TwistedStepProfile m 0` has zero total jump sum modulo `m`. -/
theorem periodic_jump_sum_eq_zero {m : ℕ} [NeZero m] (r : TwistedStepProfile m 0) :
    (∑ x ∈ r.jumpPoints, r.jumpSize x) = 0 :=
  twisted_jump_sum_eq r

/-- Counterexample showing that for any `j ≠ 0` in `ZMod m`, no literal `1`-periodic
piecewise-constant profile can have total jump sum equal to `j`. -/
theorem erratum3_no_periodic_profile_with_nonzero_jump_sum {m : ℕ} [NeZero m] {j : ZMod m}
    (hj : j ≠ 0) :
    ¬ ∃ r : TwistedStepProfile m 0, (∑ x ∈ r.jumpPoints, r.jumpSize x) = j := by
  rintro ⟨r, hr⟩
  exact hj ((hr.symm).trans (periodic_jump_sum_eq_zero r))

/-! ### `L^1((0, 1])` metric space, `L^p((0, 1])` equivalence, and twist transport -/

private theorem twistedStepProfile_integrableOn {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (r : TwistedStepProfile m j₁) (s : TwistedStepProfile m j₂) (g : ZMod m → ZMod m → ℝ)
    (B : ℝ) (hB : ∀ a b, ‖g a b‖ ≤ B) :
    IntegrableOn (fun x : ℝ ↦ g (r.toFun x) (s.toFun x)) (Set.Ioc 0 1) := by
  obtain ⟨steps_r, _, hev_r⟩ := r.exists_steps'
  obtain ⟨steps_s, _, hev_s⟩ := s.exists_steps'
  let f : ℝ → ℝ := fun x ↦ g (evalSteps steps_r x) (evalSteps steps_s x)
  have hf_meas : Measurable f := by
    refine evalSteps_comp_measurable steps_r (fun a x ↦ g a (evalSteps steps_s x)) fun a ↦ ?_
    exact evalSteps_comp_measurable steps_s (fun b _ ↦ g a b) fun _ ↦ measurable_const
  have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hf_int : IntegrableOn f (Set.Ioc 0 1) :=
    IntegrableOn.of_bound hfin hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ hB (evalSteps steps_r x) (evalSteps steps_s x))
  refine hf_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  simp [f, hev_r x hx, hev_s x hx]

/-- `L^1((0, 1])` distance between two `TwistedStepProfile`s. -/
noncomputable def twistedDist {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) : ℝ :=
  ∫ x : ℝ in Set.Ioc 0 1, |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)|

/-- Unfolding lemma for `twistedDist`. -/
theorem twistedDist_def {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) :
    twistedDist r s =
      ∫ x : ℝ in Set.Ioc 0 1, |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| := by rfl

private theorem twistedDist_integrable {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) :
    IntegrableOn (fun x : ℝ ↦ |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)|)
      (Set.Ioc 0 1) := by
  refine twistedStepProfile_integrableOn r s
    (fun a b ↦ |((a.val : ℝ) - (b.val : ℝ))|) (m : ℝ) fun a b ↦ ?_
  rw [Real.norm_eq_abs, abs_abs]
  have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have ha_lt : (a.val : ℝ) ≤ m := (Nat.cast_lt.mpr (ZMod.val_lt a)).le
  have hb_lt : (b.val : ℝ) ≤ m := (Nat.cast_lt.mpr (ZMod.val_lt b)).le
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem twistedDist_eq_zero_iff {m : ℕ} [NeZero m] {j : ZMod m}
    {r s : TwistedStepProfile m j} (h0 : twistedDist r s = 0) : r = s := by
  have hIoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, r.toFun x = s.toFun x := by
    intro x hx
    by_contra hne
    obtain ⟨δr, hδr, hr_left⟩ := r.exists_left_const x
    obtain ⟨δs, hδs, hs_left⟩ := s.exists_left_const x
    let δ := min x (min δr δs)
    have hδ_pos : 0 < δ := lt_min hx.1 (lt_min hδr hδs)
    have hsub : Set.Ioc (x - δ) x ⊆ Set.Ioc 0 1 := fun y hy ↦ by
      have h1 : 0 ≤ x - δ := sub_nonneg.mpr (min_le_left _ _)
      exact ⟨h1.trans_lt hy.1, hy.2.trans hx.2⟩
    have hint_ge : δ ≤ twistedDist r s := by
      have hconst : δ = ∫ _ : ℝ in Set.Ioc (x - δ) x, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith),
          sub_sub_cancel]
      rw [hconst, twistedDist_def]
      have hmono1 : (∫ _ : ℝ in Set.Ioc (x - δ) x, (1 : ℝ)) ≤
          ∫ y : ℝ in Set.Ioc (x - δ) x,
            |((r.toFun y).val : ℝ) - ((s.toFun y).val : ℝ)| := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          ((twistedDist_integrable r s).mono_set hsub) measurableSet_Ioc fun y hy ↦ ?_
        have hy_r : x - δr < y := by
          have : δ ≤ δr := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hy.1]
        have hy_s : x - δs < y := by
          have : δ ≤ δs := (min_le_right _ _).trans (min_le_right _ _)
          linarith [hy.1]
        rw [hr_left y hy_r hy.2, hs_left y hy_s hy.2]
        have hval_ne : r.toFun x ≠ s.toFun x := hne
        have hnat_ne : (r.toFun x).val ≠ (s.toFun x).val :=
          fun hv ↦ hval_ne (ZMod.val_injective m hv)
        rcases lt_or_gt_of_ne hnat_ne with hlt | hlt
        · have h1 : (r.toFun x).val + 1 ≤ (s.toFun x).val := hlt
          have h1r : ((r.toFun x).val : ℝ) + 1 ≤ ((s.toFun x).val : ℝ) := by exact_mod_cast h1
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (s.toFun x).val + 1 ≤ (r.toFun x).val := hlt
          have h1r : ((s.toFun x).val : ℝ) + 1 ≤ ((r.toFun x).val : ℝ) := by exact_mod_cast h1
          rw [abs_of_pos (by linarith)]; linarith
      have hmono2 : (∫ y : ℝ in Set.Ioc (x - δ) x,
            |((r.toFun y).val : ℝ) - ((s.toFun y).val : ℝ)|) ≤
          ∫ y : ℝ in Set.Ioc 0 1,
            |((r.toFun y).val : ℝ) - ((s.toFun y).val : ℝ)| := by
        refine setIntegral_mono_set (twistedDist_integrable r s)
          (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)
      exact hmono1.trans hmono2
    linarith
  refine TwistedStepProfile.ext fun x ↦ ?_
  rw [r.toFun_eq_periodicWrap x, s.toFun_eq_periodicWrap x, hIoc _ (periodicWrap_mem_Ioc x)]

/-- `L^1((0, 1])` metric space structure on `TwistedStepProfile m j`. -/
noncomputable instance instMetricSpaceTwistedStepProfile (m : ℕ) [NeZero m] (j : ZMod m) :
    MetricSpace (TwistedStepProfile m j) where
  dist := twistedDist
  dist_self r := by simp [twistedDist_def]
  dist_comm r s := by
    simp only [twistedDist_def]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ abs_sub_comm _ _
  dist_triangle r s t := by
    simp only [twistedDist_def]
    have hadd : (∫ x : ℝ in Set.Ioc 0 1, |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)|) +
        (∫ x : ℝ in Set.Ioc 0 1, |((s.toFun x).val : ℝ) - ((t.toFun x).val : ℝ)|) =
        ∫ x : ℝ in Set.Ioc 0 1,
          (|((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| +
           |((s.toFun x).val : ℝ) - ((t.toFun x).val : ℝ)|) :=
      (integral_add (twistedDist_integrable r s) (twistedDist_integrable s t)).symm
    rw [hadd]
    refine setIntegral_mono_on (twistedDist_integrable r t)
      ((twistedDist_integrable r s).add (twistedDist_integrable s t)) measurableSet_Ioc
      fun x _ ↦ abs_sub_le _ _ _
  eq_of_dist_eq_zero := by intro r s h; exact twistedDist_eq_zero_iff h

/-- Characterization of the metric distance on `TwistedStepProfile m j` as the `L^1((0, 1])`
integral. -/
theorem TwistedStepProfile.dist_eq {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) :
    dist r s = ∫ x : ℝ in Set.Ioc 0 1, |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| := by rfl

/-- Integrability of the disagreement indicator `if r.toFun x = s.toFun x then 0 else 1` on
`(0, 1]`. -/
theorem TwistedStepProfile.integrableOn_indicator {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (r : TwistedStepProfile m j₁) (s : TwistedStepProfile m j₂) :
    IntegrableOn (fun x : ℝ ↦ if r.toFun x = s.toFun x then (0 : ℝ) else 1) (Set.Ioc 0 1) := by
  refine twistedStepProfile_integrableOn r s
    (fun a b ↦ if a = b then (0 : ℝ) else 1) 1 fun a b ↦ ?_
  split_ifs <;> norm_num

/-- Integrability of `|r(x).val - s(x).val| ^ q` on `(0, 1]` for any `q : ℝ`. -/
theorem TwistedStepProfile.integrableOn_rpow {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) (q : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ^ q)
      (Set.Ioc 0 1) := by
  refine twistedStepProfile_integrableOn r s
    (fun a b ↦ |((a.val : ℝ) - (b.val : ℝ))| ^ q) ((m : ℝ) ^ q + 1) fun a b ↦ ?_
  have hnonneg : 0 ≤ |((a.val : ℝ) - (b.val : ℝ))| ^ q := Real.rpow_nonneg (abs_nonneg _) q
  rw [Real.norm_of_nonneg hnonneg]
  by_cases hq : 0 ≤ q
  · have hle : |((a.val : ℝ) - (b.val : ℝ))| ≤ m := by
      have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      have ha_lt : (a.val : ℝ) ≤ m := (Nat.cast_lt.mpr (ZMod.val_lt a)).le
      have hb_lt : (b.val : ℝ) ≤ m := (Nat.cast_lt.mpr (ZMod.val_lt b)).le
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    exact (Real.rpow_le_rpow (abs_nonneg _) hle hq).trans (by linarith)
  · have hq_neg : q ≤ 0 := le_of_not_ge hq
    by_cases hab : a = b
    · subst hab; simp only [sub_self, abs_zero]
      by_cases hq0 : q = 0
      · subst hq0; simp
      · rw [Real.zero_rpow hq0]; positivity
    · have hge1 : 1 ≤ |((a.val : ℝ) - (b.val : ℝ))| := by
        have hnat : a.val ≠ b.val := fun hv ↦ hab (ZMod.val_injective m hv)
        rcases lt_or_gt_of_ne hnat with hlt | hlt
        · have : ((a.val : ℝ) + 1) ≤ (b.val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((b.val : ℝ) + 1) ≤ (a.val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_pos (by linarith)]; linarith
      have hrpow1 : |((a.val : ℝ) - (b.val : ℝ))| ^ q ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hge1 hq_neg
      linarith [Real.rpow_nonneg (Nat.cast_nonneg m) q]

private theorem abs_sub_val_ge_one {m : ℕ} [NeZero m] {a b : ZMod m} (hne : a ≠ b) :
    1 ≤ |((a.val : ℝ) - (b.val : ℝ))| := by
  have hnat : a.val ≠ b.val := fun hv ↦ hne (ZMod.val_injective m hv)
  rcases lt_or_gt_of_ne hnat with hlt | hlt
  · have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hlt
    rw [abs_of_pos (by linarith)]; linarith

private theorem abs_sub_val_le_nat {m : ℕ} [NeZero m] (a b : ZMod m) :
    |((a.val : ℝ) - (b.val : ℝ))| ≤ m := by
  have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have ha_lt : (a.val : ℝ) ≤ m := (Nat.cast_lt.mpr (ZMod.val_lt a)).le
  have hb_lt : (b.val : ℝ) ≤ m := (Nat.cast_lt.mpr (ZMod.val_lt b)).le
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Lower bilipschitz bound comparing the disagreement indicator integral with `dist`. -/
theorem TwistedStepProfile.integral_indicator_le_dist {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) :
    (∫ x : ℝ in Set.Ioc 0 1, if r.toFun x = s.toFun x then (0 : ℝ) else 1) ≤ dist r s := by
  rw [TwistedStepProfile.dist_eq]
  refine setIntegral_mono_on (r.integrableOn_indicator s) (twistedDist_integrable r s)
    measurableSet_Ioc fun x _ ↦ ?_
  by_cases heq : r.toFun x = s.toFun x
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    exact abs_sub_val_ge_one heq

/-- Upper bilipschitz bound comparing `dist` with `m` times the disagreement indicator integral.
-/
theorem TwistedStepProfile.dist_le_mul_integral_indicator {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) :
    dist r s ≤ (m : ℝ) * ∫ x : ℝ in Set.Ioc 0 1, if r.toFun x = s.toFun x then (0 : ℝ) else 1 := by
  rw [TwistedStepProfile.dist_eq, ← integral_const_mul]
  refine setIntegral_mono_on (twistedDist_integrable r s)
    ((r.integrableOn_indicator s).const_mul (m : ℝ)) measurableSet_Ioc fun x _ ↦ ?_
  by_cases heq : r.toFun x = s.toFun x
  · simp [heq]
  · simp only [heq, ↓reduceIte, mul_one]
    exact abs_sub_val_le_nat (r.toFun x) (s.toFun x)

/-- Lower `L^p` comparison bound (`1 ≤ q`): `dist r s` is bounded above by the `L^q` integral.
-/
theorem TwistedStepProfile.dist_le_integral_rpow {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) {q : ℝ} (hq : 1 ≤ q) :
    dist r s ≤ ∫ x : ℝ in Set.Ioc 0 1, |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ^ q := by
  rw [TwistedStepProfile.dist_eq]
  refine setIntegral_mono_on (twistedDist_integrable r s) (r.integrableOn_rpow s q)
    measurableSet_Ioc fun x _ ↦ ?_
  by_cases heq : r.toFun x = s.toFun x
  · have hq0 : q ≠ 0 := by linarith
    simp [heq, Real.zero_rpow hq0]
  · have hge1 : 1 ≤ |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| := abs_sub_val_ge_one heq
    calc |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)|
        = |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ^ q :=
          Real.rpow_le_rpow_of_exponent_le hge1 hq

/-- Upper `L^p` comparison bound (`1 ≤ q`): the `L^q` integral is bounded above by `m ^ q * dist`.
-/
theorem TwistedStepProfile.integral_rpow_le_mul_dist {m : ℕ} [NeZero m] {j : ZMod m}
    (r s : TwistedStepProfile m j) {q : ℝ} (hq : 1 ≤ q) :
    (∫ x : ℝ in Set.Ioc 0 1, |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ^ q) ≤
      (m : ℝ) ^ q * dist r s := by
  rw [TwistedStepProfile.dist_eq, ← integral_const_mul]
  refine setIntegral_mono_on (r.integrableOn_rpow s q)
    ((twistedDist_integrable r s).const_mul ((m : ℝ) ^ q)) measurableSet_Ioc fun x _ ↦ ?_
  by_cases heq : r.toFun x = s.toFun x
  · have hq0 : q ≠ 0 := by linarith
    simp [heq, Real.zero_rpow hq0]
  · have hge1 : 1 ≤ |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| := abs_sub_val_ge_one heq
    have hle_m : |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ≤ m :=
      abs_sub_val_le_nat (r.toFun x) (s.toFun x)
    have hrpow_le : |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ^ q ≤ (m : ℝ) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) hle_m (by linarith)
    calc |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| ^ q
        ≤ (m : ℝ) ^ q * 1 := by linarith
      _ ≤ (m : ℝ) ^ q * |((r.toFun x).val : ℝ) - ((s.toFun x).val : ℝ)| :=
          mul_le_mul_of_nonneg_left hge1 (Real.rpow_nonneg (Nat.cast_nonneg m) q)

/-- Twist transport `castTwist h` along an equality `h : j₁ = j₂` of twist parameters in
`ZMod m`. -/
def TwistedStepProfile.castTwist {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m} (h : j₁ = j₂)
    (r : TwistedStepProfile m j₁) : TwistedStepProfile m j₂ where
  toFun := r.toFun
  twist_add_one' := fun x ↦ h ▸ r.twist_add_one' x
  exists_steps' := r.exists_steps'

/-- Unapplied function preservation under `castTwist`. -/
@[simp] theorem TwistedStepProfile.castTwist_toFun {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (h : j₁ = j₂) (r : TwistedStepProfile m j₁) :
    (r.castTwist h).toFun = r.toFun := by rfl

/-- Pointwise evaluation preservation under `castTwist`. -/
@[simp] theorem TwistedStepProfile.castTwist_toFun_apply {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (h : j₁ = j₂) (r : TwistedStepProfile m j₁) (x : ℝ) :
    (r.castTwist h).toFun x = r.toFun x := by rfl

/-- Identity simplification for `castTwist rfl`. -/
@[simp] theorem TwistedStepProfile.castTwist_rfl {m : ℕ} [NeZero m] {j : ZMod m}
    (r : TwistedStepProfile m j) :
    r.castTwist rfl = r := by
  ext x; rfl

/-- Right-limit preservation under `castTwist`. -/
@[simp] theorem TwistedStepProfile.castTwist_rightLim {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (h : j₁ = j₂) (r : TwistedStepProfile m j₁) (x : ℝ) :
    (r.castTwist h).rightLim x = r.rightLim x := by
  obtain ⟨δ, hδ, hspec⟩ := r.rightLim_spec x
  exact (r.castTwist h).rightLim_eq_of_eventually hδ fun y hy1 hy2 ↦ by
    rw [castTwist_toFun_apply]; exact hspec y hy1 hy2

/-- Jump-set preservation under `castTwist`. -/
@[simp] theorem TwistedStepProfile.castTwist_jumpPoints {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (h : j₁ = j₂) (r : TwistedStepProfile m j₁) :
    (r.castTwist h).jumpPoints = r.jumpPoints := by
  ext x
  rw [TwistedStepProfile.mem_jumpPoints_iff, TwistedStepProfile.mem_jumpPoints_iff,
    castTwist_rightLim, castTwist_toFun_apply]

/-- Jump-size preservation under `castTwist`. -/
theorem TwistedStepProfile.castTwist_jumpSize {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (h : j₁ = j₂) (r : TwistedStepProfile m j₁) (x : ℝ) :
    (r.castTwist h).jumpSize x = r.jumpSize x := by
  simp [TwistedStepProfile.jumpSize_apply]

/-- Metric distance preservation under `castTwist`. -/
@[simp] theorem TwistedStepProfile.castTwist_dist {m : ℕ} [NeZero m] {j₁ j₂ : ZMod m}
    (h : j₁ = j₂) (r s : TwistedStepProfile m j₁) :
    dist (r.castTwist h) (s.castTwist h) = dist r s := by
  simp [TwistedStepProfile.dist_eq]

end Papers.arxiv_2503_16230

end

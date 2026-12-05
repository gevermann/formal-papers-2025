module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcom Mohamed, "Protocols for Univariate
   Sumcheck", arXiv:2505.00554, https://arxiv.org/abs/2505.00554. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Computability.Interactive.Sequential
public import Papers.arxiv_2505_00554.Defs

import CslibFrontier.Computability.Interactive.Plain
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Direct Reduction (`proto:direct`) and Analysis of Proposition 3 (`prop:direct`)

Formalization of Section 4.3 of Malcom Mohamed, *Protocols for Univariate Sumcheck*
(`arXiv:2505.00554`, `main.tex:784-900`):

- **Prover interpolation identity** (`mlin_eval_interp`, `main.tex:878`) and recursive evaluation
  folding (`directStepVec`, `directStepVec_eq_mlin`, `iterDirectStepVec`, `directFold`,
  `main.tex:795-812`).
- **Protocol 4 (`proto:direct`, `main.tex:795-810`)** as an iterated `Cslib.Interactive.Reduction`
  (`directReduction`) with verifier `directVerifier`:
  - Positive reduction to the recursively folded target `directFold`
    (`directReduction_fold_complete`, `directReduction_fold_sound` with error `m * d / |F|`).
  - Positive `m = 1` case of Proposition 3 (`prop_direct_complete_one`, `prop_direct_sound_one`).
  - Exact characterization of `directVerifier` as the `{-1, 1}^m` hypercube sumcheck verifier
    (`directHyperReduction_complete`, `directVerifier_hypercube_sound`).
- **Refutation of Proposition 3 (`prop:direct`, `main.tex:815-838`) for all `m ≥ 2`**:
  Proposition 3 claims that `m` steps of Protocol 4 reduce univariate sumcheck over `{w^i}` (`R`)
  to `g(mlin[f₁](r), ..., mlin[f_q](r)) = s'` (`R'`). For every `m ≥ 2` and every finite field `F`
  with a primitive `2^m`-th root of unity `w`:
  - `prop_direct_not_sound`: a cheating prover makes `directVerifier 2 m` accept a false input
    `claim₀ ∉ R` and output a valid `R'` claim with **exact probability `1`**.
  - `prop_direct_not_complete` / `prop_direct_not_complete_two`: on a valid input `claim₀ ∈ R`,
    **every** prover strategy makes `directVerifier 2 m` output a valid `R'` claim with
    probability at most `2 * m / |F|` (strictly `< 1` whenever `2 * m < |F|`, automatically
    for all fields at `m = 2`).
  - `prop_direct_honest_not_complete_linear`: even for linear `g(u) = u` (`d = 1`) at `m = 2`,
    the honest recursive Protocol 4 fails `R'` on every `(r₀, r₁)` with `r₀ ≠ 0 ∧ r₁ ≠ 1`.
  - `directFold_not_mlin_eval`: at `m = 2`, for `r₀ ≠ 0` and `r₁ ∉ {1, -1}`, the recursively
    folded functional `f ↦ directFold w 2 f r` is not equal to `f ↦ mlin[f](z)` for any `z ∈ F²`.
  - `direct_standing_hypotheses_nonvacuous`: concrete witness on `ZMod 5` with `w = 2`, `m = 2`.
-/

public section

namespace Papers.arxiv_2505_00554

open Polynomial MvPolynomial Cslib Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp
open scoped BigOperators ENNReal

/-! ### Prover interpolation and recursive table folding (`main.tex:795-812, 878`) -/

section DirectStepAlgebra

variable {F : Type*} [Field F]

/-- **Prover interpolation formula (`main.tex:878`)**: since `mlin (m + 1) f` is linear in its
first coordinate, for `(2 : F) ≠ 0` and `ω ≠ 0`,
`mlin[f](y, z) = ((1 + ω⁻¹ y) / 2) * mlin[f](ω, z) + ((1 - ω⁻¹ y) / 2) * mlin[f](-ω, z)`. -/
theorem mlin_eval_interp {m : ℕ} (h2 : (2 : F) ≠ 0) {ω : F} (hω : ω ≠ 0)
    (f : Polynomial F) (y : F) (z : Fin m → F) :
    MvPolynomial.eval (Fin.cons y z) (mlin (m + 1) f) =
      ((1 + ω⁻¹ * y) / 2) * MvPolynomial.eval (Fin.cons ω z) (mlin (m + 1) f) +
      ((1 - ω⁻¹ * y) / 2) * MvPolynomial.eval (Fin.cons (-ω) z) (mlin (m + 1) f) := by
  rw [eval_mlin_cons, eval_mlin_cons, eval_mlin_cons]
  field_simp [h2, hω]
  ring

/-- Single evaluation-table folding step of Protocol 4 (`main.tex:800, 812, 878, 882`):
pairs index `i` (at `+w^i`) with `i + 2^n` (at `-w^i`) using weights `(1 + y) / 2` and
`(1 - y) / 2`. -/
noncomputable def directStepVec {n : ℕ} (v : Fin (2 ^ (n + 1)) → F) (y : F) : Fin (2 ^ n) → F :=
  fun i =>
    ((1 + y) / 2) * v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ +
    ((1 - y) / 2) * v ⟨i.val + 2 ^ n, by rw [pow_succ']; omega⟩

/-- At `y = 1`, `directStepVec v 1 i = v i` (provided `2 ≠ 0`). -/
theorem directStepVec_one {n : ℕ} (h2 : (2 : F) ≠ 0) (v : Fin (2 ^ (n + 1)) → F) (i : Fin (2 ^ n)) :
    directStepVec v 1 i =
      v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩ := by
  rw [directStepVec]
  field_simp [h2]
  ring

/-- At `y = -1`, `directStepVec v (-1) i = v (i + 2^n)` (provided `2 ≠ 0`). -/
theorem directStepVec_neg_one {n : ℕ} (h2 : (2 : F) ≠ 0) (v : Fin (2 ^ (n + 1)) → F)
    (i : Fin (2 ^ n)) :
    directStepVec v (-1) i = v ⟨i.val + 2 ^ n, by rw [pow_succ']; omega⟩ := by
  rw [directStepVec]
  field_simp [h2]
  ring

/-- **Exact agreement of `directStepVec` with Round 1 of Protocol 4 (`main.tex:800, 812`)**:
for a primitive `2^(n+1)`-th root `ω` and `deg(f) < 2^(n+1)`,
`directStepVec (fun t => f(ω^t)) y i = mlin[f](y * ω^i, ω^(2i), ..., ω^(2^n i))`. -/
theorem directStepVec_eq_mlin {n : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (2 ^ (n + 1)))
    {f : Polynomial F} (hf : f.degree < (2 ^ (n + 1) : ℕ)) (y : F) (i : Fin (2 ^ n)) :
    directStepVec (fun t : Fin (2 ^ (n + 1)) => f.eval (ω ^ t.val)) y i =
      MvPolynomial.eval
        (Fin.cons (y * ω ^ i.val) (fun j : Fin n => (ω ^ i.val) ^ (2 ^ (j.val + 1))))
        (mlin (n + 1) f) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hω
  have hω0 : ω ≠ 0 := hω.ne_zero (by positivity)
  have hωi : ω ^ i.val ≠ 0 := pow_ne_zero i.val hω0
  have hneg : ω ^ (i.val + 2 ^ n) = -(ω ^ i.val) := by
    rw [pow_add, pow_two_pow_eq_neg_one hω]; ring
  have hpos_eval : f.eval (ω ^ i.val) =
      MvPolynomial.eval
        (Fin.cons (ω ^ i.val) (fun j : Fin n => (ω ^ i.val) ^ (2 ^ (j.val + 1))))
        (mlin (n + 1) f) := by
    rw [eval_eq_eval_mlin_pow (n + 1) hf (ω ^ i.val)]
    refine congrArg (fun x => MvPolynomial.eval x (mlin (n + 1) f)) (funext fun j => ?_)
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp
  have hneg_eval : f.eval (ω ^ (i.val + 2 ^ n)) =
      MvPolynomial.eval
        (Fin.cons (-(ω ^ i.val)) (fun j : Fin n => (ω ^ i.val) ^ (2 ^ (j.val + 1))))
        (mlin (n + 1) f) := by
    rw [hneg, eval_eq_eval_mlin_pow (n + 1) hf (-(ω ^ i.val))]
    refine congrArg (fun x => MvPolynomial.eval x (mlin (n + 1) f)) (funext fun j => ?_)
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ, Fin.val_succ]
      rw [pow_succ', pow_mul, neg_sq, ← pow_mul, ← pow_succ']
  rw [directStepVec, hpos_eval, hneg_eval, mlin_eval_interp h2 hωi f (y * ω ^ i.val)]
  have hcancel : (ω ^ i.val)⁻¹ * (y * ω ^ i.val) = y := by field_simp [hωi]
  rw [hcancel]

/-- Iterated Protocol-4 evaluation-table folding over `i ≤ m` challenges `r : Fin i → F`. -/
noncomputable def iterDirectStepVec {m : ℕ} (v : Fin (2 ^ m) → F) :
    (i : ℕ) → (Fin i → F) → (Fin (2 ^ (m - i)) → F)
  | 0, _ => v
  | i + 1, r =>
    if h : i < m then
      directStepVec
        (fun t : Fin (2 ^ (m - (i + 1) + 1)) =>
          iterDirectStepVec v i (Fin.init r)
            ⟨t.val, lt_of_lt_of_eq t.isLt (congrArg (2 ^ ·) (by omega))⟩)
        (r (Fin.last i))
    else fun _ => 0

/-- Zero-step `iterDirectStepVec` is the initial table `v`. -/
theorem iterDirectStepVec_zero {m : ℕ} (v : Fin (2 ^ m) → F) (r : Fin 0 → F) :
    iterDirectStepVec v 0 r = v := by
  rfl

/-- Appending one challenge `y` applies one `directStepVec` step (for `i < m`). -/
theorem iterDirectStepVec_snoc {m i : ℕ} (hi : i < m) (v : Fin (2 ^ m) → F)
    (c : Fin i → F) (y : F) :
    iterDirectStepVec v (i + 1) (Fin.snoc c y) =
      directStepVec
        (fun t : Fin (2 ^ (m - (i + 1) + 1)) =>
          iterDirectStepVec v i c
            ⟨t.val, lt_of_lt_of_eq t.isLt (congrArg (2 ^ ·) (by omega))⟩)
        y := by
  change (if h : i < m then
    directStepVec
      (fun t : Fin (2 ^ (m - (i + 1) + 1)) =>
        iterDirectStepVec v i (Fin.init (Fin.snoc c y : Fin (i + 1) → F))
          ⟨t.val, lt_of_lt_of_eq t.isLt (congrArg (2 ^ ·) (by omega))⟩)
      ((Fin.snoc c y : Fin (i + 1) → F) (Fin.last i))
    else fun _ => 0) = _
  rw [dite_eq_left hi, Fin.init_snoc, Fin.snoc_last]

/-- Final recursively folded scalar produced by `m` rounds of Protocol 4 on polynomial `f`
over the `2^m`-th roots of unity generated by `w`. -/
noncomputable def directFold (w : F) (m : ℕ) (f : Polynomial F) (r : Fin m → F) : F :=
  iterDirectStepVec (fun t : Fin (2 ^ m) => f.eval (w ^ t.val)) m r ⟨0, by simp⟩

/-- At `m = 1`, `directFold w 1 f r` agrees exactly with `mlin[f](r₀)` whenever `deg(f) < 2`. -/
theorem directFold_one_eq_eval_mlin {w : F} (hw : IsPrimitiveRoot w (2 ^ 1))
    {f : Polynomial F} (hf : f.degree < (2 ^ 1 : ℕ)) (r : Fin 1 → F) :
    directFold w 1 f r = MvPolynomial.eval r (mlin 1 f) := by
  have hr : r = Fin.snoc Fin.elim0 (r 0) := by
    funext j; fin_cases j; simp [Fin.snoc]
  rw [directFold, hr, iterDirectStepVec_snoc (by omega : 0 < 1)]
  have h0 : (fun t : Fin (2 ^ 1) =>
      iterDirectStepVec (fun a : Fin (2 ^ 1) => f.eval (w ^ a.val)) 0 Fin.elim0
        ⟨t.val, lt_of_lt_of_eq t.isLt (congrArg (2 ^ ·) rfl)⟩) =
      fun t : Fin (2 ^ 1) => f.eval (w ^ t.val) := by
    funext t; rfl
  rw [h0, directStepVec_eq_mlin hw hf (r 0) ⟨0, by simp⟩]
  refine congrArg (fun x => MvPolynomial.eval x (mlin 1 f)) (funext fun j => ?_)
  fin_cases j
  simp [Fin.snoc]

/-- Helper: `natDegree` of `MvPolynomial.aeval h g` when every `h k` has `natDegree ≤ 1`. -/
private theorem natDegree_aeval_linear_le {q : ℕ} (g : MvPolynomial (Fin q) F)
    (h : Fin q → Polynomial F) (hh : ∀ k, (h k).natDegree ≤ 1) :
    (MvPolynomial.aeval h g).natDegree ≤ g.totalDegree := by
  classical
  conv_lhs => rw [g.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans (MvPolynomial.le_totalDegree hs)
  refine Polynomial.natDegree_pow_le.trans ?_
  have hk := hh k
  nlinarith

/-- Honest round polynomial `p(y)` for one step of Protocol 4 (`main.tex:800`). -/
noncomputable def directStepPoly {q n : ℕ} (g : MvPolynomial (Fin q) F)
    (v : Fin q → Fin (2 ^ (n + 1)) → F) : Polynomial F :=
  ∑ i : Fin (2 ^ n),
    MvPolynomial.aeval
      (fun k =>
        Polynomial.C (v k ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by omega) (by omega))⟩) *
          (Polynomial.C (2 : F)⁻¹ * (1 + Polynomial.X)) +
        Polynomial.C (v k ⟨i.val + 2 ^ n, by rw [pow_succ']; omega⟩) *
          (Polynomial.C (2 : F)⁻¹ * (1 - Polynomial.X)))
      g

/-- Degree bound for `directStepPoly g v`: `natDegree ≤ g.totalDegree`. -/
theorem natDegree_directStepPoly_le {q n : ℕ} (g : MvPolynomial (Fin q) F)
    (v : Fin q → Fin (2 ^ (n + 1)) → F) :
    (directStepPoly g v).natDegree ≤ g.totalDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine natDegree_aeval_linear_le g _ fun k => ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (Polynomial.natDegree_X_le))
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (Polynomial.natDegree_X_le))

/-- Evaluating `directStepPoly g v` at `y` gives the folded sum
`∑ i < 2^n, g(directStepVec (v 1) y i, ..., directStepVec (v q) y i)`. -/
theorem eval_directStepPoly {q n : ℕ} (g : MvPolynomial (Fin q) F)
    (v : Fin q → Fin (2 ^ (n + 1)) → F) (y : F) :
    (directStepPoly g v).eval y =
      ∑ i : Fin (2 ^ n), MvPolynomial.eval (fun k => directStepVec (v k) y i) g := by
  rw [directStepPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun x => MvPolynomial.eval x g) (funext fun k => ?_)
  simp only [Polynomial.coe_aeval_eq_eval, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_sub, directStepVec]
  ring

/-- Sumcheck consistency of `directStepPoly`: `p(1) + p(-1) = ∑ i < 2^(n+1), g(v 1 i, ..., v q i)`
(`main.tex:802, 847`). -/
theorem eval_directStepPoly_one_add_neg_one {q n : ℕ} (h2 : (2 : F) ≠ 0)
    (g : MvPolynomial (Fin q) F) (v : Fin q → Fin (2 ^ (n + 1)) → F) :
    (directStepPoly g v).eval 1 + (directStepPoly g v).eval (-1) =
      ∑ i : Fin (2 ^ (n + 1)), MvPolynomial.eval (fun k => v k i) g := by
  rw [eval_directStepPoly, eval_directStepPoly]
  have h1 : (∑ i : Fin (2 ^ n), MvPolynomial.eval (fun k => directStepVec (v k) 1 i) g) =
      ∑ i : Fin (2 ^ n), MvPolynomial.eval
        (fun k => v k ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by omega) (by omega))⟩) g :=
    Finset.sum_congr rfl fun i _ =>
      congrArg (fun x => MvPolynomial.eval x g) (funext fun k => directStepVec_one h2 (v k) i)
  have hneg1 : (∑ i : Fin (2 ^ n), MvPolynomial.eval (fun k => directStepVec (v k) (-1) i) g) =
      ∑ i : Fin (2 ^ n), MvPolynomial.eval
        (fun k => v k ⟨i.val + 2 ^ n, by rw [pow_succ']; omega⟩) g :=
    Finset.sum_congr rfl fun i _ =>
      congrArg (fun x => MvPolynomial.eval x g) (funext fun k => directStepVec_neg_one h2 (v k) i)
  rw [h1, hneg1]
  let φ (t : ℕ) : F :=
    if h : t < 2 ^ (n + 1) then MvPolynomial.eval (fun k => v k ⟨t, h⟩) g else 0
  have hsum_full : (∑ i : Fin (2 ^ (n + 1)), MvPolynomial.eval (fun k => v k i) g) =
      ∑ t ∈ Finset.range (2 ^ (n + 1)), φ t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [φ, i.isLt]
  have hsum_lo : (∑ i : Fin (2 ^ n), MvPolynomial.eval
      (fun k => v k ⟨i.val, lt_of_lt_of_le i.isLt
        (Nat.pow_le_pow_right (by omega) (by omega))⟩) g) =
      ∑ t ∈ Finset.range (2 ^ n), φ t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : i.val < 2 ^ (n + 1) :=
      lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    simp [φ, hlt]
  have hsum_hi : (∑ i : Fin (2 ^ n), MvPolynomial.eval
      (fun k => v k ⟨i.val + 2 ^ n, by rw [pow_succ']; omega⟩) g) =
      ∑ t ∈ Finset.range (2 ^ n), φ (2 ^ n + t) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : 2 ^ n + i.val < 2 ^ (n + 1) := by rw [pow_succ']; omega
    simp only [φ, dite_eq_left hlt]
    exact congrArg (fun x => MvPolynomial.eval x g)
      (funext fun k => congrArg (v k) (Fin.ext (by simp [add_comm])))
  rw [hsum_full, hsum_lo, hsum_hi, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ']; omega,
    Finset.sum_range_add]

/-- Explicit closed form of `directFold w 2 f r` for `m = 2`. -/
private theorem directFold_two_formula {w : F} (hw : IsPrimitiveRoot w (2 ^ 2))
    (f : Polynomial F) (r : Fin 2 → F) :
    directFold w 2 f r =
      ((1 + r 1) / 2) * (((1 + r 0) / 2) * f.eval 1 + ((1 - r 0) / 2) * f.eval (-1)) +
      ((1 - r 1) / 2) * (((1 + r 0) / 2) * f.eval w + ((1 - r 0) / 2) * f.eval (-w)) := by
  have hw2 : w ^ 2 = -1 := pow_two_pow_eq_neg_one (m := 1) hw
  have hw3 : w ^ 3 = -w := by rw [pow_succ, hw2]; ring
  have hr2 : r = Fin.snoc (Fin.init r) (r 1) := by
    funext j; fin_cases j <;> simp [Fin.snoc, Fin.init]
  have hr1 : Fin.init r = Fin.snoc Fin.elim0 (r 0) := by
    funext j; fin_cases j; simp [Fin.snoc, Fin.init]
  rw [directFold]
  conv_lhs => rw [hr2]
  rw [iterDirectStepVec_snoc (by omega : 1 < 2), directStepVec]
  dsimp only
  rw [hr1, iterDirectStepVec_snoc (by omega : 0 < 2), directStepVec, directStepVec]
  dsimp only [iterDirectStepVec]
  have h01 : (0 + 2 ^ (2 - (0 + 1)) : ℕ) = 2 := by norm_num
  have h02 : (0 + 2 ^ (2 - (1 + 1)) : ℕ) = 1 := by norm_num
  have h12 : (1 + 2 ^ (2 - (0 + 1)) : ℕ) = 3 := by norm_num
  rw [h01, h02, h12, pow_zero, pow_one, hw2, hw3]

/-- **Irreparability of Proposition 3 for `m = 2`** (`prop:direct`, `main.tex:815-838`):
for any field `F` with a primitive 4th root of unity `w` and any challenge pair `r` with
`r 0 ≠ 0`, `r 1 ≠ 1`, `r 1 ≠ -1`, there exists NO evaluation point `z : Fin 2 → F` such that
`directFold w 2 f r = MvPolynomial.eval z (mlin 2 f)` for all polynomials `f` of degree `< 4`. -/
theorem directFold_not_mlin_eval {w : F} (hw : IsPrimitiveRoot w (2 ^ 2)) (r : Fin 2 → F)
    (hr0 : r 0 ≠ 0) (hr1 : r 1 ≠ 1) (hr1' : r 1 ≠ -1) :
    ¬ ∃ z : Fin 2 → F, ∀ f : Polynomial F, f.degree < (4 : ℕ) →
      directFold w 2 f r = MvPolynomial.eval z (mlin 2 f) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hw
  have hw2 : w ^ 2 = -1 := pow_two_pow_eq_neg_one (m := 1) hw
  have hw_ne1 : w ≠ 1 := by
    intro h1
    have h1eq : (1 : F) = -1 := by simpa [h1] using hw2
    exact h2 (by linear_combination h1eq)
  rintro ⟨z, hz⟩
  have hdegX : (Polynomial.X : Polynomial F).degree < (4 : ℕ) := by
    rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by omega)
  have hdegX2 : (Polynomial.X ^ 2 : Polynomial F).degree < (4 : ℕ) := by
    rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
  have hdegX3 : (Polynomial.X ^ 3 : Polynomial F).degree < (4 : ℕ) := by
    rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
  have hzcons : z = Fin.cons (z 0) (Fin.cons (z 1) Fin.elim0) := by
    funext j; fin_cases j <;> simp
  have h0ev : evenPart (0 : Polynomial F) = 0 := by ext t; simp [coeff_evenPart]
  have h0od : oddPart (0 : Polynomial F) = 0 := by ext t; simp [coeff_oddPart]
  have h1ev : evenPart (1 : Polynomial F) = 1 := by
    ext t; rw [coeff_evenPart, Polynomial.coeff_one, Polynomial.coeff_one]
    rcases t with _ | t <;> simp
  have h1od : oddPart (1 : Polynomial F) = 0 := by
    ext t; rw [coeff_oddPart, Polynomial.coeff_one, Polynomial.coeff_zero]; simp
  have hXev : evenPart (Polynomial.X : Polynomial F) = 0 := by
    ext t; rw [coeff_evenPart, Polynomial.coeff_X, Polynomial.coeff_zero]; simp; omega
  have hXod : oddPart (Polynomial.X : Polynomial F) = 1 := by
    ext t; rw [coeff_oddPart, Polynomial.coeff_X, Polynomial.coeff_one]
    rcases t with _ | t <;> simp
  have hmlinX : MvPolynomial.eval z (mlin 2 Polynomial.X) = z 0 := by
    rw [hzcons, eval_mlin_cons, hXev, hXod, eval_mlin_cons, eval_mlin_cons,
      h0ev, h0od, h1ev, h1od]
    simp [eval_mlin_zero]
  have hmlinX2 : MvPolynomial.eval z (mlin 2 (Polynomial.X ^ 2)) = z 1 := by
    have hev : evenPart (Polynomial.X ^ 2 : Polynomial F) = Polynomial.X := by
      ext t; rw [coeff_evenPart, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      rcases t with _ | t
      · simp
      · rcases t with _ | t <;> simp
    have hod : oddPart (Polynomial.X ^ 2 : Polynomial F) = 0 := by
      ext t; rw [coeff_oddPart, Polynomial.coeff_X_pow, Polynomial.coeff_zero]; simp
    rw [hzcons, eval_mlin_cons, hev, hod, eval_mlin_cons, eval_mlin_cons,
      hXev, hXod, h0ev, h0od]
    simp [eval_mlin_zero]
  have hmlinX3 : MvPolynomial.eval z (mlin 2 (Polynomial.X ^ 3)) = z 0 * z 1 := by
    have hev : evenPart (Polynomial.X ^ 3 : Polynomial F) = 0 := by
      ext t; rw [coeff_evenPart, Polynomial.coeff_X_pow, Polynomial.coeff_zero]; simp; omega
    have hod : oddPart (Polynomial.X ^ 3 : Polynomial F) = Polynomial.X := by
      ext t; rw [coeff_oddPart, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      rcases t with _ | t
      · simp
      · rcases t with _ | t <;> simp
    rw [hzcons, eval_mlin_cons, hev, hod, eval_mlin_cons, eval_mlin_cons,
      hXev, hXod, h0ev, h0od]
    simp [eval_mlin_zero]
  have hX := (hz Polynomial.X hdegX).trans hmlinX
  have hX2 := (hz (Polynomial.X ^ 2) hdegX2).trans hmlinX2
  have hX3 := (hz (Polynomial.X ^ 3) hdegX3).trans hmlinX3
  rw [directFold_two_formula hw] at hX hX2 hX3
  simp only [Polynomial.eval_X, Polynomial.eval_pow, one_pow, neg_one_sq, hw2] at hX hX2 hX3
  have hw3 : w ^ 3 = -w := by rw [pow_succ, hw2]; ring
  have hnw3 : (-w) ^ 3 = w := by rw [Odd.neg_pow (by decide), hw3, neg_neg]
  have hnw2 : (-w) ^ 2 = -1 := by rw [neg_sq, hw2]
  have hno3 : (-1 : F) ^ 3 = -1 := by ring
  rw [hw3, hnw3, hno3] at hX3
  rw [hnw2] at hX2
  have hprod : r 0 * ((1 - w) / 2) * (1 - r 1) * (1 + r 1) = 0 := by
    have hcal : directFold w 2 (Polynomial.X ^ 3) r -
        directFold w 2 Polynomial.X r * directFold w 2 (Polynomial.X ^ 2) r = 0 := by
      rw [directFold_two_formula hw, directFold_two_formula hw, directFold_two_formula hw]
      simp only [Polynomial.eval_X, Polynomial.eval_pow, one_pow, neg_one_sq, hw2, hw3, hnw3,
        hnw2, hno3]
      rw [hX, hX2, hX3]; ring
    rw [directFold_two_formula hw, directFold_two_formula hw, directFold_two_formula hw] at hcal
    simp only [Polynomial.eval_X, Polynomial.eval_pow, one_pow, neg_one_sq, hw2, hw3, hnw3,
      hnw2, hno3] at hcal
    have hfactor :
        (((1 + r 1) / 2) * (((1 + r 0) / 2) * 1 + ((1 - r 0) / 2) * -1) +
          ((1 - r 1) / 2) * (((1 + r 0) / 2) * -w + ((1 - r 0) / 2) * w)) -
        (((1 + r 1) / 2) * (((1 + r 0) / 2) * 1 + ((1 - r 0) / 2) * -1) +
          ((1 - r 1) / 2) * (((1 + r 0) / 2) * w + ((1 - r 0) / 2) * -w)) *
        (((1 + r 1) / 2) * (((1 + r 0) / 2) * 1 + ((1 - r 0) / 2) * 1) +
          ((1 - r 1) / 2) * (((1 + r 0) / 2) * -1 + ((1 - r 0) / 2) * -1)) =
        r 0 * ((1 - w) / 2) * (1 - r 1) * (1 + r 1) := by
      field_simp [h2]
      ring
    rw [← hfactor]
    exact hcal
  have h1w : (1 - w) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hw_ne1.symm) h2
  have h1r : 1 - r 1 ≠ 0 := sub_ne_zero.mpr hr1.symm
  have h1r' : 1 + r 1 ≠ 0 := by
    intro h0; exact hr1' (by linear_combination h0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr0 h1w) h1r) h1r' hprod

end DirectStepAlgebra

/-! ### Claims, relations, and algebraic hypercube helpers (`main.tex:795-838`) -/

/-- Claim at round `i` of Protocol 4 (`proto:direct`, `main.tex:796, 807`): the `i` challenges
`(r₀, ..., r_{i-1})` sampled so far and the current claimed sum `s`. -/
@[ext]
public structure DirectClaim (F : Type) (i : ℕ) where
  /-- Verifier challenges sampled in rounds `0, ..., i - 1`. -/
  challenges : Fin i → F
  /-- Current claimed sum `s`. -/
  s : F

/-- Specification of one round of Protocol 4 (`proto:direct`, `main.tex:795-810`): prover sends a
degree-`≤ d` univariate polynomial `p`, verifier samples uniform `r : F`. -/
abbrev directRoundSpec (F : Type) [Field F] (d : ℕ) : Spec :=
  [.prover (BoundedPoly F d) (OracleInterface.full _), .verifier F]

section DirectRelations

variable {F : Type} [Field F]

/-- Input univariate sumcheck relation `R` of Proposition 3 (`main.tex:818-820`):
`∑_{i < 2^m} g(f₁(w^i), ..., f_q(w^i)) = s`. -/
def directInputRel (w : F) {q : ℕ} (m : ℕ) (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) : DirectClaim F 0 → Unit → Prop :=
  fun claim _ =>
    claim.s = ∑ i : Fin (2 ^ m), MvPolynomial.eval (fun k => (f k).eval (w ^ i.val)) g

/-- Claimed output relation `R'` of Proposition 3 (`main.tex:823-827`):
`g(mlin[f₁](r), ..., mlin[f_q](r)) = s'`. -/
def directClaimedOutputRel {q : ℕ} (m : ℕ) (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) : DirectClaim F m → Unit → Prop :=
  fun claim _ =>
    claim.s = MvPolynomial.eval (fun k => MvPolynomial.eval claim.challenges (mlin m (f k))) g

/-- True stage-`i` intermediate relation of recursive Protocol 4 (`main.tex:807-812`):
`claim.s = ∑ t < 2^(m - i), g(v^{(i)}_1(t), ..., v^{(i)}_q(t))`. -/
def directFoldRel (w : F) {q : ℕ} (m : ℕ) (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) (i : ℕ) : DirectClaim F i → Unit → Prop :=
  fun claim _ =>
    claim.s = ∑ t : Fin (2 ^ (m - i)),
      MvPolynomial.eval
        (fun k => iterDirectStepVec (fun a : Fin (2 ^ m) => (f k).eval (w ^ a.val))
          i claim.challenges t) g

/-- At `i = 0`, `directFoldRel` is identically the input relation `R`. -/
theorem directFoldRel_zero_iff (w : F) {q : ℕ} (m : ℕ) (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) (claim : DirectClaim F 0) :
    directFoldRel w m g f 0 claim () ↔ directInputRel w m g f claim () := by
  rfl

/-- At `i = m`, `directFoldRel` asserts `claim.s = g(directFold w m (f_k) r)`. -/
theorem directFoldRel_last_iff (w : F) {q : ℕ} (m : ℕ) (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) (claim : DirectClaim F m) :
    directFoldRel w m g f m claim () ↔
      claim.s = MvPolynomial.eval (fun k => directFold w m (f k) claim.challenges) g := by
  dsimp only [directFoldRel, directFold]
  have hsub : 2 ^ (m - m) = 1 := by simp
  have h1 : (Finset.univ : Finset (Fin (2 ^ (m - m)))) = {⟨0, by simp⟩} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have hlt : t.val < 1 := lt_of_lt_of_eq t.isLt hsub; omega)
  rw [h1, Finset.sum_singleton]

/-- Honest round-`i` polynomial generator for recursive Protocol 4 (`proto:direct`). -/
noncomputable def directHonestPoly (w : F) {q d : ℕ} (m : ℕ) {g : MvPolynomial (Fin q) F}
    (hg : g.totalDegree ≤ d) (f : Fin q → Polynomial F) (i : ℕ) (claim : DirectClaim F i) :
    BoundedPoly F d :=
  if hi : i < m then
    ⟨directStepPoly g (fun k (t : Fin (2 ^ (m - (i + 1) + 1))) =>
        iterDirectStepVec (fun a : Fin (2 ^ m) => (f k).eval (w ^ a.val)) i claim.challenges
          ⟨t.val, lt_of_lt_of_eq t.isLt (congrArg (2 ^ ·) (by omega))⟩),
      (natDegree_directStepPoly_le _ _).trans hg⟩
  else BoundedPoly.zero d

/-- The `{-1, 1}^m` hypercube sumcheck relation at stage `i ≤ m` for an `m`-variate polynomial
`Q`: `claim.s = ∑ b : Fin (m - i) → Bool, Q(r₀, ..., r_{i-1}, ±1, ..., ±1)`. -/
def hypercubeRel {m : ℕ} (Q : MvPolynomial (Fin m) F) (i : ℕ) : DirectClaim F i → Unit → Prop :=
  fun claim _ =>
    claim.s = ∑ b : Fin (m - i) → Bool,
      MvPolynomial.eval
        (fun j : Fin m =>
          if h : j.val < i then claim.challenges ⟨j.val, h⟩
          else if b ⟨j.val - i, by have := j.isLt; omega⟩ then (1 : F) else -1)
        Q

/-- Honest hypercube sumcheck round polynomial for `Q` at stage `i < m`. -/
noncomputable def hypercubeRoundPoly {m d : ℕ} (Q : MvPolynomial (Fin m) F)
    (hQ : Q.totalDegree ≤ d) (i : ℕ) (claim : DirectClaim F i) : BoundedPoly F d :=
  if hi : i < m then
    ⟨∑ b : Fin (m - (i + 1)) → Bool,
      MvPolynomial.aeval
        (fun j : Fin m =>
          if h : j.val < i then Polynomial.C (claim.challenges ⟨j.val, h⟩)
          else if h2 : j.val = i then Polynomial.X
          else Polynomial.C
            (if b ⟨j.val - (i + 1), by have := j.isLt; omega⟩ then (1 : F) else -1))
        Q,
      by
        refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_).trans hQ
        refine natDegree_aeval_linear_le Q _ fun j => ?_
        split_ifs
        · simp
        · exact Polynomial.natDegree_X_le
        · simp
        · simp⟩
  else BoundedPoly.zero d

/-- Evaluating `hypercubeRoundPoly Q hQ i claim` at `y` gives the sum with coordinate `i` fixed
to `y`. -/
private theorem eval_hypercubeRoundPoly {m d i : ℕ} (hi : i < m)
    (Q : MvPolynomial (Fin m) F) (hQ : Q.totalDegree ≤ d) (claim : DirectClaim F i) (y : F) :
    (hypercubeRoundPoly Q hQ i claim).poly.eval y =
      ∑ b : Fin (m - (i + 1)) → Bool,
        MvPolynomial.eval
          (fun j : Fin m =>
            if h : j.val < i then claim.challenges ⟨j.val, h⟩
            else if h2 : j.val = i then y
            else if b ⟨j.val - (i + 1), by have := j.isLt; omega⟩ then (1 : F) else -1)
          Q := by
  simp only [hypercubeRoundPoly, dite_eq_left hi, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun x => MvPolynomial.eval x Q) (funext fun j => ?_)
  simp only [Polynomial.coe_aeval_eq_eval]
  split_ifs <;> simp

/-- `hypercubeRoundPoly` sums over `y ∈ {1, -1}` to the stage-`i` hypercube sum. -/
private theorem eval_hypercubeRoundPoly_sum {m d i : ℕ} (hi : i < m)
    (Q : MvPolynomial (Fin m) F) (hQ : Q.totalDegree ≤ d) (claim : DirectClaim F i) :
    (hypercubeRoundPoly Q hQ i claim).poly.eval 1 +
      (hypercubeRoundPoly Q hQ i claim).poly.eval (-1) =
      ∑ b : Fin (m - i) → Bool,
        MvPolynomial.eval
          (fun j : Fin m =>
            if h : j.val < i then claim.challenges ⟨j.val, h⟩
            else if b ⟨j.val - i, by have := j.isLt; omega⟩ then (1 : F) else -1)
          Q := by
  rw [eval_hypercubeRoundPoly hi, eval_hypercubeRoundPoly hi]
  let e1 : (Fin (m - i) → Bool) ≃ (Fin (m - (i + 1) + 1) → Bool) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  let e2 : (Fin (m - (i + 1) + 1) → Bool) ≃ Bool × (Fin (m - (i + 1)) → Bool) :=
    (Fin.consEquiv (fun _ : Fin (m - (i + 1) + 1) => Bool)).symm
  rw [Fintype.sum_equiv (e1.trans e2) _ (fun p =>
    MvPolynomial.eval
      (fun j : Fin m =>
        if h : j.val < i then claim.challenges ⟨j.val, h⟩
        else if h2 : j.val = i then (if p.1 then (1 : F) else -1)
        else if p.2 ⟨j.val - (i + 1), by have := j.isLt; omega⟩ then (1 : F) else -1) Q)]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · intro b
    refine congrArg (fun x => MvPolynomial.eval x Q) (funext fun j => ?_)
    have hj := j.isLt
    by_cases hjlt : j.val < i
    · simp [hjlt]
    · by_cases hjeq : j.val = i
      · rw [dite_eq_right hjlt, dite_eq_right hjlt, dite_eq_left hjeq]
        have h0 : b ⟨j.val - i, by omega⟩ = ((e1.trans e2) b).1 := by
          simp only [Equiv.trans_apply, e1, e2, Equiv.arrowCongr_apply, Fin.consEquiv_symm_apply]
          congr 1
          exact Fin.ext (by simp [finCongr]; omega)
        rw [h0]
      · rw [dite_eq_right hjlt, dite_eq_right hjlt, dite_eq_right hjeq]
        have hidx : b ⟨j.val - i, by omega⟩ = ((e1.trans e2) b).2 ⟨j.val - (i + 1), by omega⟩ := by
          simp only [Equiv.trans_apply, e1, e2, Equiv.arrowCongr_apply, Fin.consEquiv_symm_apply]
          congr 1
          exact Fin.ext (by simp [finCongr]; omega)
        rw [hidx]

/-- Helper: `eval_hypercubeRoundPoly` at `r` matches the stage-`(i + 1)` hypercube sum. -/
private theorem eval_hypercubeRoundPoly_next {m d i : ℕ} (hi : i < m)
    (Q : MvPolynomial (Fin m) F) (hQ : Q.totalDegree ≤ d) (claim : DirectClaim F i) (r : F) :
    (hypercubeRoundPoly Q hQ i claim).poly.eval r =
      ∑ b : Fin (m - (i + 1)) → Bool,
        MvPolynomial.eval
          (fun j : Fin m =>
            if h : j.val < i + 1 then (Fin.snoc claim.challenges r : Fin (i + 1) → F) ⟨j.val, h⟩
            else if b ⟨j.val - (i + 1), by have := j.isLt; omega⟩ then (1 : F) else -1)
          Q := by
  rw [eval_hypercubeRoundPoly hi]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (fun x => MvPolynomial.eval x Q) (funext fun j => ?_)
  by_cases hjlt : j.val < i
  · have hj1 : j.val < i + 1 := by omega
    simp [hjlt, hj1, Fin.snoc]
  · by_cases hjeq : j.val = i
    · have hj1 : j.val < i + 1 := by omega
      simp [hjeq, Fin.snoc]
    · have hj1 : ¬ j.val < i + 1 := by omega
      simp [hjlt, hjeq, hj1]

/-- Helper: `eval x (mlin m X) = x 0` for `m ≥ 1`. -/
private theorem eval_mlin_X {m : ℕ} (hm : 1 ≤ m) (x : Fin m → F) :
    MvPolynomial.eval x (mlin m Polynomial.X) = x ⟨0, by omega⟩ := by
  rw [eval_mlin]
  let b0 : Fin m → Bool := fun j => decide (j.val = 0)
  have hb0_val : (Cslib.BitString.equivFin m b0).val = 1 := by
    rw [Cslib.BitString.val_equivFin_eq_sum, Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp [b0]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [b0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [Finset.sum_eq_single b0]
  · rw [hb0_val, Polynomial.coeff_X_one, one_mul, Finset.prod_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp [b0]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [b0, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro b _ hb
    have hne1 : (Cslib.BitString.equivFin m b).val ≠ 1 := by
      intro heq
      apply hb
      exact (Cslib.BitString.equivFin m).injective (Fin.ext (heq.trans hb0_val.symm))
    simp [Polynomial.coeff_X, hne1.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Helper: `hypercubeRel (X 0 ^ 2) m` equals `directClaimedOutputRel m (X 0 ^ 2) (fun _ => X)`. -/
private theorem hypercubeRel_X0_sq_last {m : ℕ} (hm : 1 ≤ m) :
    hypercubeRel (MvPolynomial.X (⟨0, by omega⟩ : Fin m) ^ 2 : MvPolynomial (Fin m) F) m =
      directClaimedOutputRel m (MvPolynomial.X (0 : Fin 1) ^ 2) (fun _ => Polynomial.X) := by
  funext claim u
  cases u
  dsimp only [hypercubeRel, directClaimedOutputRel]
  let bEmpty : Fin (m - m) → Bool := fun j => False.elim (by have := j.isLt; omega)
  have h1 : (Finset.univ : Finset (Fin (m - m) → Bool)) = {bEmpty} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext j; exact False.elim (by have := j.isLt; omega)
  rw [h1, Finset.sum_singleton]
  simp only [map_pow, MvPolynomial.eval_X, show (0 : ℕ) < m by omega, ↓reduceDIte,
    eval_mlin_X hm claim.challenges]

/-- Helper: `(X 0 ^ 2 : MvPolynomial (Fin m) F).totalDegree ≤ 2`. -/
private theorem totalDegree_X0_sq_le {m : ℕ} (hm : 1 ≤ m) :
    (MvPolynomial.X (⟨0, by omega⟩ : Fin m) ^ 2 : MvPolynomial (Fin m) F).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  rw [MvPolynomial.totalDegree_X]

/-- Helper: over `{-1, 1}^m`, `∑ b, (if b 0 then 1 else -1)^2 = (2 ^ m : F)`. -/
private theorem hypercube_sum_X0_sq {m : ℕ} (hm : 1 ≤ m) (c : Fin 0 → F) :
    (∑ b : Fin m → Bool,
      MvPolynomial.eval
        (fun j : Fin m => if h : j.val < 0 then c ⟨j.val, h⟩
          else if b ⟨j.val - 0, by have := j.isLt; omega⟩ then (1 : F) else -1)
        (MvPolynomial.X (⟨0, by omega⟩ : Fin m) ^ 2 : MvPolynomial (Fin m) F)) =
      (2 ^ m : F) := by
  have hterm : ∀ b : Fin m → Bool,
      MvPolynomial.eval
        (fun j : Fin m => if h : j.val < 0 then c ⟨j.val, h⟩
          else if b ⟨j.val - 0, by have := j.isLt; omega⟩ then (1 : F) else -1)
        (MvPolynomial.X (⟨0, by omega⟩ : Fin m) ^ 2 : MvPolynomial (Fin m) F) = 1 := by
    intro b
    simp only [map_pow, MvPolynomial.eval_X, Nat.not_lt_zero, ↓reduceDIte]
    cases b ⟨0, by omega⟩ <;> simp
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Helper: over `{w^i | i < 2^m}` with `m ≥ 2`, `∑ i, (w^i)^2 = 0`. -/
private theorem roots_sum_sq_eq_zero {w : F} {m : ℕ} (hm : 2 ≤ m)
    (hw : IsPrimitiveRoot w (2 ^ m)) :
    (∑ i : Fin (2 ^ m),
      MvPolynomial.eval (fun _ : Fin 1 => (Polynomial.X : Polynomial F).eval (w ^ i.val))
        (MvPolynomial.X (0 : Fin 1) ^ 2)) = 0 := by
  have hndvd : ¬ 2 ^ m ∣ 2 := by
    have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hpow : ∀ i : Fin (2 ^ m), (w ^ i.val) ^ 2 = (w ^ 2) ^ i.val := fun i => by
    rw [← pow_mul, mul_comm, pow_mul]
  simpa [map_pow, MvPolynomial.eval_X, Polynomial.eval_X, hpow] using
    sum_pow_eq_zero_of_not_dvd hw hndvd

/-- **Refutation of Proposition 3 — Honest Prover Completeness Failure Even for Linear
`g(u) = u`** (`prop:direct`, `main.tex:815-838`): at `m = 2`, for `q = 1`, `g(u) = u` (`d = 1`),
`f₁(X) = X`, `s = 0` (`(claim₀, ()) ∈ R`), the honest recursive Protocol 4 produces a claim
violating `R'` on every challenge pair `(r₀, r₁)` with `r₀ ≠ 0 ∧ r₁ ≠ 1` (exact failure
probability `((|F| - 1) / |F|)² > 0`). -/
theorem prop_direct_honest_not_complete_linear {w : F} (hw : IsPrimitiveRoot w (2 ^ 2)) :
    let g : MvPolynomial (Fin 1) F := MvPolynomial.X 0
    let f : Fin 1 → Polynomial F := fun _ => Polynomial.X
    let claim₀ : DirectClaim F 0 := ⟨Fin.elim0, 0⟩
    directInputRel w 2 g f claim₀ () ∧
    ∀ r : Fin 2 → F, r 0 ≠ 0 → r 1 ≠ 1 →
      directFold w 2 (f 0) r ≠ MvPolynomial.eval r (mlin 2 (f 0)) := by
  intro g f claim₀
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hw
  have hw2 : w ^ 2 = -1 := pow_two_pow_eq_neg_one (m := 1) hw
  have hw_ne1 : w ≠ 1 := by
    intro h1
    have h1eq : (1 : F) = -1 := by simpa [h1] using hw2
    exact h2 (by linear_combination h1eq)
  refine ⟨?_, fun r hr0 hr1 heq => ?_⟩
  · dsimp only [directInputRel]
    have hndvd : ¬ 2 ^ 2 ∣ 1 := by norm_num
    simpa [g, f, MvPolynomial.eval_X, Polynomial.eval_X] using
      (sum_pow_eq_zero_of_not_dvd hw hndvd).symm
  · rw [eval_mlin_X (by omega : 1 ≤ 2) r, directFold_two_formula hw] at heq
    simp only [f, Polynomial.eval_X] at heq
    have hsub : r 0 * ((1 - w) / 2) * (r 1 - 1) = 0 := by
      have hfactor :
          (((1 + r 1) / 2) * (((1 + r 0) / 2) * 1 + ((1 - r 0) / 2) * -1) +
            ((1 - r 1) / 2) * (((1 + r 0) / 2) * w + ((1 - r 0) / 2) * -w)) - r 0 =
          r 0 * ((1 - w) / 2) * (r 1 - 1) := by
        field_simp [h2]
        ring
      rw [← hfactor, sub_eq_zero]
      exact heq
    have h1w : (1 - w) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hw_ne1.symm) h2
    exact mul_ne_zero (mul_ne_zero hr0 h1w) (sub_ne_zero.mpr hr1) hsub

/-- **Proposition 3 — Round & Communication Metrics** (`main.tex:835-836`): `m` rounds,
`m * (d + 1)` field elements sent (a degree-`≤ d` polynomial per round). -/
theorem prop_direct_metrics (d m : ℕ) :
    (iterSpec (fun _ => directRoundSpec F d) m).length = 2 * m ∧
    m * (d + 1) = ∑ _i ∈ Finset.range m, (d + 1) := by
  refine ⟨?_, by simp [Finset.sum_const, smul_eq_mul]⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterSpec, List.length_append, List.length_cons, List.length_nil, ih]
    omega

end DirectRelations

/-! ### Protocol 4 (`proto:direct`), Hypercube Characterization, and Proposition 3 Refutation -/

section DirectProtocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Generic single step of Protocol 4 parameterized by the honest prover's polynomial generator
`polyFn`. Crucially, the verifier depends ONLY on `d` and NOT on `polyFn` (`main.tex:802-804`). -/
noncomputable def directStepReduction (d : ℕ)
    (polyFn : ∀ i, DirectClaim F i → BoundedPoly F d) (i : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (directRoundSpec F d)
      (DirectClaim F i) Unit (DirectClaim F (i + 1)) Unit where
  prover claim _ :=
    let p := polyFn i claim
    pure (show ProbOracleComp OracleSpec.empty
        (BoundedPoly F d ×
          (F → ProbOracleComp OracleSpec.empty (DirectClaim F (i + 1) × Unit))) from
      pure (p, fun r => pure (⟨Fin.snoc claim.challenges r, p.poly.eval r⟩, ())))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun claim c => do
        let p ← OracleComp.query
          (spec := OracleSpec.empty ⊕ₒ msgSpec (directRoundSpec F d)) (.inr (.inl ()))
        return if p.poly.eval 1 + p.poly.eval (-1) = claim.s then
          some ⟨Fin.snoc claim.challenges c.1, p.poly.eval c.1⟩
        else none }

/-- The `m`-round verifier of Protocol 4 (`proto:direct`, `main.tex:802-804`), independent of any
prover strategy. -/
noncomputable def directVerifier (d m : ℕ) :
    Verifier OracleSpec.empty (iterSpec (fun _ => directRoundSpec F d) m)
      (DirectClaim F 0) (DirectClaim F m) :=
  (Reduction.iterate (directStepReduction d (fun _ _ => BoundedPoly.zero d)) m).verifier

/-- **Protocol 4 (`proto:direct`, `main.tex:795-810`)**: `m` iterated recursive rounds. -/
noncomputable def directReduction (w : F) {q d : ℕ} (m : ℕ) {g : MvPolynomial (Fin q) F}
    (hg : g.totalDegree ≤ d) (f : Fin q → Polynomial F) :
    Reduction OracleSpec.empty OracleSpec.empty (iterSpec (fun _ => directRoundSpec F d) m)
      (DirectClaim F 0) Unit (DirectClaim F m) Unit :=
  Reduction.iterate (directStepReduction d (directHonestPoly w m hg f)) m

/-- Helper: `directStepReduction`'s verifier is independent of `polyFn`. -/
private theorem verifier_iterate_directStepReduction_eq (d m : ℕ)
    (polyFn : ∀ i, DirectClaim F i → BoundedPoly F d) :
    (Reduction.iterate (directStepReduction d polyFn) m).verifier = directVerifier d m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Reduction.iterate (directStepReduction d polyFn) m).verifier.append
        (directStepReduction d polyFn m).verifier =
      (Reduction.iterate (directStepReduction d (fun _ _ => BoundedPoly.zero d)) m).verifier.append
        (directStepReduction d (fun _ _ => BoundedPoly.zero d) m).verifier
    rw [ih]
    rfl

/-- Single-step completeness of recursive Protocol 4 (`main.tex:845-848`). -/
theorem directRound_fold_complete {w : F} {q d m i : ℕ} (hi : i < m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) :
    (directStepReduction d (directHonestPoly w m hg f) i).Complete World.plain
      (directFoldRel w m g f i) (directFoldRel w m g f (i + 1)) 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hw
  intro claim _ hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [directStepReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun hnot => hnot ⟨?_, ?_⟩
  · let p := directHonestPoly w m hg f i claim
    have hchk : p.poly.eval 1 + p.poly.eval (-1) = claim.s := by
      simp only [p, directHonestPoly, dite_eq_left hi]
      rw [eval_directStepPoly_one_add_neg_one h2, hrel]
      let e : Fin (2 ^ (m - (i + 1) + 1)) ≃ Fin (2 ^ (m - i)) :=
        finCongr (congrArg (2 ^ ·) (by omega))
      exact Fintype.sum_equiv e _ _ fun t => rfl
    change (if p.poly.eval 1 + p.poly.eval (-1) = claim.s then
      (some ⟨Fin.snoc claim.challenges r, p.poly.eval r⟩ : Option (DirectClaim F (i + 1)))
      else none) = some ⟨Fin.snoc claim.challenges r, p.poly.eval r⟩
    exact ite_eq_left hchk
  · dsimp only [directFoldRel]
    simp only [directHonestPoly, dite_eq_left hi, eval_directStepPoly]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine congrArg (fun x => MvPolynomial.eval x g) (funext fun k => ?_)
    rw [iterDirectStepVec_snoc hi]

/-- Single-step RBR soundness of Protocol 4 for the true folded relation (`main.tex:851-870`). -/
theorem directRound_fold_rbrSound {w : F} {q d m i : ℕ} (hi : i < m)
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) :
    (directStepReduction d (directHonestPoly w m hg f) i).verifier.RbrSound
      (language (directFoldRel w m g f i)) (language (directFoldRel w m g f (i + 1)))
      ((d : ℝ≥0∞) / Fintype.card F, ()) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hw
  refine ⟨fun claim p => match p with
    | none => directFoldRel w m g f i claim ()
    | some (_, none) => directFoldRel w m g f i claim ()
    | some (poly, some (r, _)) =>
      poly.poly.eval 1 + poly.poly.eval (-1) = claim.s ∧
        directFoldRel w m g f (i + 1) ⟨Fin.snoc claim.challenges r, poly.poly.eval r⟩ (),
    fun claim hx h => hx ⟨(), h⟩, fun claim => ⟨fun hS _ => hS, fun poly => ⟨?_, ?_⟩⟩⟩
  · intro hS
    change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
      { r : F | poly.poly.eval 1 + poly.poly.eval (-1) = claim.s ∧
        directFoldRel w m g f (i + 1) ⟨Fin.snoc claim.challenges r, poly.poly.eval r⟩ () } ≤ _
    rw [ProbComp.eval_uniform]
    by_cases hchk : poly.poly.eval 1 + poly.poly.eval (-1) = claim.s
    · let hon := directHonestPoly w m hg f i claim
      have hhon_sum : hon.poly.eval 1 + hon.poly.eval (-1) =
          ∑ t : Fin (2 ^ (m - i)),
            MvPolynomial.eval
              (fun k => iterDirectStepVec (fun a : Fin (2 ^ m) => (f k).eval (w ^ a.val))
                i claim.challenges t) g := by
        simp only [hon, directHonestPoly, dite_eq_left hi]
        rw [eval_directStepPoly_one_add_neg_one h2]
        let e : Fin (2 ^ (m - (i + 1) + 1)) ≃ Fin (2 ^ (m - i)) :=
          finCongr (congrArg (2 ^ ·) (by omega))
        exact Fintype.sum_equiv e _ _ fun t => rfl
      have hne : poly.poly ≠ hon.poly := by
        intro heq
        apply hS
        change claim.s = _
        rw [← hhon_sum, ← heq, hchk]
      refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
        hne poly.natDegree_le hon.natDegree_le fun r hr => ?_
      have hrel' : poly.poly.eval r = ∑ t : Fin (2 ^ (m - (i + 1))),
          MvPolynomial.eval
            (fun k => iterDirectStepVec (fun a : Fin (2 ^ m) => (f k).eval (w ^ a.val))
              (i + 1) (Fin.snoc claim.challenges r) t) g := hr.2
      rw [hrel']
      simp only [hon, directHonestPoly, dite_eq_left hi, eval_directStepPoly]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine congrArg (fun x => MvPolynomial.eval x g) (funext fun k => ?_)
      rw [iterDirectStepVec_snoc hi]
    · simp [hchk]
  · rintro r hS ⟨claim', ⟨_, hrel'⟩, hout⟩
    change (if poly.poly.eval 1 + poly.poly.eval (-1) = claim.s then
      some ⟨Fin.snoc claim.challenges r, poly.poly.eval r⟩ else none) = some claim' at hout
    split_ifs at hout with hchk
    obtain rfl := Option.some.inj hout
    exact hS ⟨hchk, hrel'⟩

/-- **Positive Completeness of Protocol 4 to its recursively folded target `directFold`**. -/
theorem directReduction_fold_complete {w : F} {q d m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) :
    (directReduction w m hg f).Complete World.plain
      (directFoldRel w m g f 0) (directFoldRel w m g f m) 0 := by
  rw [directReduction]
  have h := Reduction.Complete.iterate (R := directStepReduction d (directHonestPoly w m hg f))
    (rel := directFoldRel w m g f) (ε := fun _ => 0) m fun i hi =>
      directRound_fold_complete hi hw hg f
  simpa only [Finset.sum_const_zero] using h

/-- **Positive Soundness of Protocol 4 to its recursively folded target `directFold`**:
soundness error is at most `m * (d / |F|)`. -/
theorem directReduction_fold_sound {w : F} {q d m : ℕ}
    (hw : IsPrimitiveRoot w (2 ^ m)) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) :
    (directVerifier d m).Sound (oP := OracleSpec.empty) World.plain
      (language (directFoldRel w m g f 0)) (language (directFoldRel w m g f m))
      (m * ((d : ℝ≥0∞) / Fintype.card F)) := by
  rw [← verifier_iterate_directStepReduction_eq d m (directHonestPoly w m hg f)]
  have hrbr := Verifier.RbrSound.iterate (R := directStepReduction d (directHonestPoly w m hg f))
    (L := fun i => language (directFoldRel w m g f i))
    (ε := fun _ => ((d : ℝ≥0∞) / Fintype.card F, ())) m fun i hi =>
      directRound_fold_rbrSound hi hw hg f
  have hsound := hrbr.sound
  simpa only [PerChallenge.sum_iterate, PerChallenge.sum, add_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] using hsound

/-- **Proposition 3 (`m = 1` positive case) — Perfect Completeness**: for `m = 1` and input
polynomials of degree `< 2`, Protocol 4 reduces `R` to `R'` with perfect completeness. -/
theorem prop_direct_complete_one {w : F} {q d : ℕ} (hw : IsPrimitiveRoot w (2 ^ 1))
    {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hf : ∀ k, (f k).degree < (2 ^ 1 : ℕ)) :
    (directReduction w 1 hg f).Complete World.plain
      (directInputRel w 1 g f) (directClaimedOutputRel 1 g f) 0 := by
  have heq_in : directFoldRel w 1 g f 0 = directInputRel w 1 g f := rfl
  have heq_out : directFoldRel w 1 g f 1 = directClaimedOutputRel 1 g f := by
    funext claim u
    cases u
    rw [propext (directFoldRel_last_iff w 1 g f claim)]
    dsimp only [directClaimedOutputRel]
    congr 1
    exact congrArg (fun x => MvPolynomial.eval x g)
      (funext fun k => directFold_one_eq_eval_mlin hw (hf k) claim.challenges)
  rw [← heq_in, ← heq_out]
  exact directReduction_fold_complete hw hg f

/-- **Proposition 3 (`m = 1` positive case) — Soundness**: for `m = 1` and input polynomials of
degree `< 2`, Protocol 4 reduces `R` to `R'` with soundness error at most `d / |F|`. -/
theorem prop_direct_sound_one {w : F} {q d : ℕ} (hw : IsPrimitiveRoot w (2 ^ 1))
    {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (hf : ∀ k, (f k).degree < (2 ^ 1 : ℕ)) :
    (directVerifier d 1).Sound (oP := OracleSpec.empty) World.plain
      (language (directInputRel w 1 g f)) (language (directClaimedOutputRel 1 g f))
      ((d : ℝ≥0∞) / Fintype.card F) := by
  have heq_in : directFoldRel w 1 g f 0 = directInputRel w 1 g f := rfl
  have heq_out : directFoldRel w 1 g f 1 = directClaimedOutputRel 1 g f := by
    funext claim u
    cases u
    rw [propext (directFoldRel_last_iff w 1 g f claim)]
    dsimp only [directClaimedOutputRel]
    congr 1
    exact congrArg (fun x => MvPolynomial.eval x g)
      (funext fun k => directFold_one_eq_eval_mlin hw (hf k) claim.challenges)
  rw [← heq_in, ← heq_out]
  simpa using directReduction_fold_sound (d := d) hw hg f

/-- The `{-1, 1}^m` hypercube sumcheck reduction using **literally the same verifier**
`directVerifier d m` as Protocol 4. -/
noncomputable def directHyperReduction {m d : ℕ} (Q : MvPolynomial (Fin m) F)
    (hQ : Q.totalDegree ≤ d) :
    Reduction OracleSpec.empty OracleSpec.empty (iterSpec (fun _ => directRoundSpec F d) m)
      (DirectClaim F 0) Unit (DirectClaim F m) Unit :=
  Reduction.iterate (directStepReduction d (hypercubeRoundPoly Q hQ)) m

/-- Perfect completeness of `directHyperReduction` on `{-1, 1}^m`. -/
theorem directHyperReduction_complete {m d : ℕ} (Q : MvPolynomial (Fin m) F)
    (hQ : Q.totalDegree ≤ d) :
    (directHyperReduction Q hQ).Complete World.plain
      (hypercubeRel Q 0) (hypercubeRel Q m) 0 := by
  rw [directHyperReduction]
  have h := Reduction.Complete.iterate (R := directStepReduction d (hypercubeRoundPoly Q hQ))
    (rel := hypercubeRel Q) (ε := fun _ => 0) m fun i hi => by
      intro claim _ hrel
      rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      simp only [directStepReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
        PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
      refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq <|
        (PMF.toOuterMeasure_pure_apply _ _).trans <|
          ite_eq_right fun hnot => hnot ⟨?_, ?_⟩
      · have hchk : (hypercubeRoundPoly Q hQ i claim).poly.eval 1 +
            (hypercubeRoundPoly Q hQ i claim).poly.eval (-1) = claim.s :=
          (eval_hypercubeRoundPoly_sum hi Q hQ claim).trans hrel.symm
        change (if (hypercubeRoundPoly Q hQ i claim).poly.eval 1 +
            (hypercubeRoundPoly Q hQ i claim).poly.eval (-1) = claim.s then
          (some ⟨Fin.snoc claim.challenges r, (hypercubeRoundPoly Q hQ i claim).poly.eval r⟩ :
            Option (DirectClaim F (i + 1)))
          else none) =
          some ⟨Fin.snoc claim.challenges r, (hypercubeRoundPoly Q hQ i claim).poly.eval r⟩
        exact ite_eq_left hchk
      · dsimp only [hypercubeRel]
        exact eval_hypercubeRoundPoly_next hi Q hQ claim r
  simpa only [Finset.sum_const_zero] using h

/-- **Hypercube soundness of `directVerifier d m`**: Protocol 4's verifier is sound with error
`m * (d / |F|)` for the `{-1, 1}^m` hypercube sumcheck language of any `Q` with
`Q.totalDegree ≤ d`. -/
theorem directVerifier_hypercube_sound {m d : ℕ} (Q : MvPolynomial (Fin m) F)
    (hQ : Q.totalDegree ≤ d) :
    (directVerifier d m).Sound (oP := OracleSpec.empty) World.plain
      (language (hypercubeRel Q 0)) (language (hypercubeRel Q m))
      (m * ((d : ℝ≥0∞) / Fintype.card F)) := by
  rw [← verifier_iterate_directStepReduction_eq d m (hypercubeRoundPoly Q hQ)]
  have hrbr := Verifier.RbrSound.iterate (R := directStepReduction d (hypercubeRoundPoly Q hQ))
    (L := fun i => language (hypercubeRel Q i))
    (ε := fun _ => ((d : ℝ≥0∞) / Fintype.card F, ())) m fun i hi => by
      refine ⟨fun claim p => match p with
        | none => hypercubeRel Q i claim ()
        | some (_, none) => hypercubeRel Q i claim ()
        | some (poly, some (r, _)) =>
          poly.poly.eval 1 + poly.poly.eval (-1) = claim.s ∧
            hypercubeRel Q (i + 1) ⟨Fin.snoc claim.challenges r, poly.poly.eval r⟩ (),
        fun claim hx h => hx ⟨(), h⟩, fun claim => ⟨fun hS _ => hS, fun poly => ⟨?_, ?_⟩⟩⟩
      · intro hS
        change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
          { r : F | poly.poly.eval 1 + poly.poly.eval (-1) = claim.s ∧
            hypercubeRel Q (i + 1) ⟨Fin.snoc claim.challenges r, poly.poly.eval r⟩ () } ≤ _
        rw [ProbComp.eval_uniform]
        by_cases hchk : poly.poly.eval 1 + poly.poly.eval (-1) = claim.s
        · let hon := hypercubeRoundPoly Q hQ i claim
          have hne : poly.poly ≠ hon.poly := by
            intro heq
            apply hS
            change claim.s = _
            rw [← eval_hypercubeRoundPoly_sum hi Q hQ claim, ← heq, hchk]
          refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
            hne poly.natDegree_le hon.natDegree_le fun r hr => ?_
          have hrel' : poly.poly.eval r = ∑ b : Fin (m - (i + 1)) → Bool,
              MvPolynomial.eval
                (fun j : Fin m =>
                  if h : j.val < i + 1 then
                    (Fin.snoc claim.challenges r : Fin (i + 1) → F) ⟨j.val, h⟩
                  else if b ⟨j.val - (i + 1), by have := j.isLt; omega⟩ then (1 : F) else -1)
                Q := hr.2
          rw [hrel']
          exact (eval_hypercubeRoundPoly_next hi Q hQ claim r).symm
        · simp [hchk]
      · rintro r hS ⟨claim', ⟨_, hrel'⟩, hout⟩
        change (if poly.poly.eval 1 + poly.poly.eval (-1) = claim.s then
          some ⟨Fin.snoc claim.challenges r, poly.poly.eval r⟩ else none) = some claim' at hout
        split_ifs at hout with hchk
        obtain rfl := Option.some.inj hout
        exact hS ⟨hchk, hrel'⟩
  have hsound := hrbr.sound
  simpa only [PerChallenge.sum_iterate, PerChallenge.sum, add_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] using hsound

/-- **Refutation of Proposition 3 — Probability-1 Soundness Failure**
(`prop:direct`, `main.tex:815-838`): for every `m ≥ 2` and every finite field `F` with a
primitive `2^m`-th root of unity `w`, on `q = 1`, `g(u) = u²` (`d = 2`), `f₁(X) = X`
(`deg(f₁) < 2^m`), there exists a false claim `claim₀ ∉ R` and a prover strategy `P` such that
Protocol 4's verifier `directVerifier 2 m` outputs a valid instance of `R'` with **exact
probability `1`**. Consequently, Proposition 3's soundness claim fails for every `ε < 1`. -/
theorem prop_direct_not_sound {w : F} {m : ℕ} (hm : 2 ≤ m) (hw : IsPrimitiveRoot w (2 ^ m)) :
    let g : MvPolynomial (Fin 1) F := MvPolynomial.X 0 ^ 2
    let f : Fin 1 → Polynomial F := fun _ => Polynomial.X
    ∃ (claim₀ : DirectClaim F 0)
      (P : ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          (iterSpec (fun _ => directRoundSpec F 2) m) (DirectClaim F m × Unit))),
      g.totalDegree ≤ 2 ∧
      (∀ k, (f k).degree < (2 ^ m : ℕ)) ∧
      claim₀ ∉ language (directInputRel w m g f) ∧
      (World.plain.eval ((directVerifier 2 m).execute claim₀ P)).toOuterMeasure
        { r | ∃ x' ∈ language (directClaimedOutputRel m g f), r.output = some x' } = 1 := by
  intro g f
  let Q : MvPolynomial (Fin m) F := MvPolynomial.X ⟨0, by omega⟩ ^ 2
  have hQ : Q.totalDegree ≤ 2 := totalDegree_X0_sq_le (by omega)
  let claim₀ : DirectClaim F 0 := ⟨Fin.elim0, (2 ^ m : F)⟩
  let P := (directHyperReduction Q hQ).prover claim₀ ()
  refine ⟨claim₀, P, totalDegree_X0_sq_le (m := 1) le_rfl, fun _ => ?_, ?_, ?_⟩
  · rw [Polynomial.degree_X]
    have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have hlt : 1 < 2 ^ m := by omega
    exact WithBot.coe_lt_coe.mpr hlt
  · rintro ⟨_, hrel⟩
    dsimp only [directInputRel, claim₀] at hrel
    rw [roots_sum_sq_eq_zero hm hw] at hrel
    have hne : (2 ^ m : F) ≠ 0 := by
      simpa using two_pow_ne_zero_of_isPrimitiveRoot (by omega) hw m
    exact hne hrel
  · have hcomp := directHyperReduction_complete Q hQ claim₀ () (by
      dsimp only [hypercubeRel, claim₀]
      exact (hypercube_sum_X0_sq (by omega) Fin.elim0).symm)
    rw [Reduction.run, directHyperReduction,
      verifier_iterate_directStepReduction_eq 2 m (hypercubeRoundPoly Q hQ)] at hcomp
    set μ := World.plain.eval ((directVerifier 2 m).execute claim₀ P)
    have huniv : μ.toOuterMeasure Set.univ = 1 := by
      simp [PMF.toOuterMeasure_apply, μ.tsum_coe]
    have hfail0 : μ.toOuterMeasure
        { r | ¬ (r.output = some r.result.1 ∧ hypercubeRel Q m r.result.1 r.result.2) } = 0 :=
      le_antisymm hcomp bot_le
    let W : Set (Execution (iterSpec (fun _ => directRoundSpec F 2) m)
        (DirectClaim F m) (DirectClaim F m × Unit)) :=
      { r | ∃ x' ∈ language (directClaimedOutputRel m g f), r.output = some x' }
    have hsub : Wᶜ ⊆
        { r | ¬ (r.output = some r.result.1 ∧ hypercubeRel Q m r.result.1 r.result.2) } := by
      intro r hr ⟨hout, hrel'⟩
      apply hr
      refine ⟨r.result.1, ⟨r.result.2, ?_⟩, hout⟩
      rw [← hypercubeRel_X0_sq_last (by omega)]
      exact hrel'
    have hcompl0 : μ.toOuterMeasure Wᶜ = 0 :=
      le_antisymm ((MeasureTheory.measure_mono hsub).trans (le_of_eq hfail0)) bot_le
    have hle1 : μ.toOuterMeasure W ≤ 1 := by
      calc μ.toOuterMeasure W ≤ μ.toOuterMeasure Set.univ :=
            MeasureTheory.measure_mono (Set.subset_univ _)
        _ = 1 := huniv
    have hge1 : 1 ≤ μ.toOuterMeasure W := by
      calc (1 : ℝ≥0∞) = μ.toOuterMeasure Set.univ := huniv.symm
        _ = μ.toOuterMeasure (W ∪ Wᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ.toOuterMeasure W + μ.toOuterMeasure Wᶜ := MeasureTheory.measure_union_le _ _
        _ = μ.toOuterMeasure W := by rw [hcompl0, add_zero]
    exact le_antisymm hle1 hge1

/-- **Refutation of Proposition 3 — Universal Completeness Failure (all prover strategies)**
(`prop:direct`, `main.tex:815-838`): for every `m ≥ 2` and every finite field `F` with a
primitive `2^m`-th root of unity `w`, on `q = 1`, `g(u) = u²` (`d = 2`), `f₁(X) = X`, there
exists a valid input `(claim₀, ()) ∈ R` such that for **EVERY** prover strategy `P`, Protocol 4's
verifier `directVerifier 2 m` outputs a valid `R'` claim with probability at most
`(2 * m) / |F|`. -/
theorem prop_direct_not_complete {w : F} {m : ℕ} (hm : 2 ≤ m) (hw : IsPrimitiveRoot w (2 ^ m)) :
    let g : MvPolynomial (Fin 1) F := MvPolynomial.X 0 ^ 2
    let f : Fin 1 → Polynomial F := fun _ => Polynomial.X
    ∃ claim₀ : DirectClaim F 0,
      g.totalDegree ≤ 2 ∧
      (∀ k, (f k).degree < (2 ^ m : ℕ)) ∧
      directInputRel w m g f claim₀ () ∧
      ∀ (α : Type) (P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty)
            (iterSpec (fun _ => directRoundSpec F 2) m) α)),
        (World.plain.eval ((directVerifier 2 m).execute claim₀ P)).toOuterMeasure
          { r | ∃ x' ∈ language (directClaimedOutputRel m g f), r.output = some x' } ≤
          ((2 * m : ℕ) : ℝ≥0∞) / Fintype.card F := by
  intro g f
  let Q : MvPolynomial (Fin m) F := MvPolynomial.X ⟨0, by omega⟩ ^ 2
  have hQ : Q.totalDegree ≤ 2 := totalDegree_X0_sq_le (by omega)
  let claim₀ : DirectClaim F 0 := ⟨Fin.elim0, 0⟩
  refine ⟨claim₀, totalDegree_X0_sq_le (m := 1) le_rfl, fun _ => ?_, ?_, fun α P => ?_⟩
  · rw [Polynomial.degree_X]
    have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have hlt : 1 < 2 ^ m := by omega
    exact WithBot.coe_lt_coe.mpr hlt
  · dsimp only [directInputRel, claim₀]
    rw [roots_sum_sq_eq_zero hm hw]
  · have hnotQ : claim₀ ∉ language (hypercubeRel Q 0) := by
      rintro ⟨_, hrel⟩
      dsimp only [hypercubeRel, claim₀, Q] at hrel
      have hsum : (∑ b : Fin (m - 0) → Bool,
          MvPolynomial.eval
            (fun j : Fin m => if h : j.val < 0 then Fin.elim0 ⟨j.val, h⟩
              else if b ⟨j.val - 0, by have := j.isLt; omega⟩ then (1 : F) else -1)
            (MvPolynomial.X (⟨0, by omega⟩ : Fin m) ^ 2 : MvPolynomial (Fin m) F)) =
          (2 ^ m : F) :=
        hypercube_sum_X0_sq (m := m) (by omega) Fin.elim0
      have hne : (2 ^ m : F) ≠ 0 := by
        simpa using two_pow_ne_zero_of_isPrimitiveRoot (by omega) hw m
      exact hne (hrel.trans hsum).symm
    have hsound := directVerifier_hypercube_sound Q hQ claim₀ hnotQ α P
    rw [hypercubeRel_X0_sq_last (by omega)] at hsound
    refine hsound.trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞), mul_div_assoc]

/-- **Unconditional `m = 2` Universal Completeness Refutation**: for EVERY finite field `F` with
a primitive 4th root of unity `w` (`|F| ≥ 5` automatically), NO reduction using Protocol 4's
verifier `directVerifier 2 2` can be perfectly complete from `R` to `R'`. -/
theorem prop_direct_not_complete_two {w : F} (hw : IsPrimitiveRoot w (2 ^ 2)) :
    let g : MvPolynomial (Fin 1) F := MvPolynomial.X 0 ^ 2
    let f : Fin 1 → Polynomial F := fun _ => Polynomial.X
    ∀ (R : Reduction OracleSpec.empty OracleSpec.empty
        (iterSpec (fun _ => directRoundSpec F 2) 2)
        (DirectClaim F 0) Unit (DirectClaim F 2) Unit),
      R.verifier = directVerifier 2 2 →
      ¬ R.Complete World.plain (directInputRel w 2 g f) (directClaimedOutputRel 2 g f) 0 := by
  intro g f R hV hcomp
  obtain ⟨claim₀, _, _, hin, hbound⟩ := prop_direct_not_complete (m := 2) le_rfl hw
  set μ := World.plain.eval ((directVerifier 2 2).execute claim₀ (R.prover claim₀ ()))
  have huniv : μ.toOuterMeasure Set.univ = 1 := by
    simp [PMF.toOuterMeasure_apply, μ.tsum_coe]
  have hfail0 : μ.toOuterMeasure
      { r | ¬ (r.output = some r.result.1 ∧
        directClaimedOutputRel 2 g f r.result.1 r.result.2) } = 0 := by
    have hc := hcomp claim₀ () hin
    rw [Reduction.run, hV] at hc
    exact le_antisymm hc bot_le
  let W : Set (Execution (iterSpec (fun _ => directRoundSpec F 2) 2)
      (DirectClaim F 2) (DirectClaim F 2 × Unit)) :=
    { r | ∃ x' ∈ language (directClaimedOutputRel 2 g f), r.output = some x' }
  have hwin1 : μ.toOuterMeasure W = 1 := by
    have hsub : Wᶜ ⊆
        { r | ¬ (r.output = some r.result.1 ∧
          directClaimedOutputRel 2 g f r.result.1 r.result.2) } := by
      intro r hr ⟨hout, hrel'⟩
      exact hr ⟨r.result.1, ⟨r.result.2, hrel'⟩, hout⟩
    have hcompl0 : μ.toOuterMeasure Wᶜ = 0 :=
      le_antisymm ((MeasureTheory.measure_mono hsub).trans (le_of_eq hfail0)) bot_le
    have hle1 : μ.toOuterMeasure W ≤ 1 := by
      calc μ.toOuterMeasure W ≤ μ.toOuterMeasure Set.univ :=
            MeasureTheory.measure_mono (Set.subset_univ _)
        _ = 1 := huniv
    have hge1 : 1 ≤ μ.toOuterMeasure W := by
      calc (1 : ℝ≥0∞) = μ.toOuterMeasure Set.univ := huniv.symm
        _ = μ.toOuterMeasure (W ∪ Wᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ.toOuterMeasure W + μ.toOuterMeasure Wᶜ := MeasureTheory.measure_union_le _ _
        _ = μ.toOuterMeasure W := by rw [hcompl0, add_zero]
    exact le_antisymm hle1 hge1
  have hle := hbound _ (R.prover claim₀ ())
  change μ.toOuterMeasure W ≤ _ at hle
  rw [hwin1] at hle
  have hcard : 5 ≤ Fintype.card F := two_pow_add_one_le_card hw
  have hlt : ((2 * 2 : ℕ) : ℝ≥0∞) / Fintype.card F < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (by omega : 2 * 2 < Fintype.card F)
  exact not_lt_of_ge hle hlt

end DirectProtocol

/-! ### Non-vacuity witness for Proposition 3 standing hypotheses (`ZMod 5`, `w = 2`, `m = 2`) -/

section DirectWitness

/-- Non-vacuity witness confirming all standing hypotheses of the Proposition 3 refutation
theorems (`prop_direct_not_sound`, `prop_direct_not_complete`, `prop_direct_not_complete_two`,
`prop_direct_honest_not_complete_linear`, `directFold_not_mlin_eval`) are jointly satisfiable
on a concrete intended-domain finite field (`F = ZMod 5`, `w = 2`, `m = 2`). -/
theorem direct_standing_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (w : F),
      IsPrimitiveRoot w (2 ^ 2) ∧ Fintype.card F = 5 := by
  have hcard5 : Fintype.card (ZMod 5) = 5 := by decide
  have hw4 : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hw1 : (2 : ZMod 5) ^ 1 ≠ 1 := by decide
  have hw2 : (2 : ZMod 5) ^ 2 ≠ 1 := by decide
  have hw3 : (2 : ZMod 5) ^ 3 ≠ 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, inferInstance, (2 : ZMod 5), ?_, hcard5⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by simpa using hw4, fun l hl => ?_⟩
  have hmod : (2 : ZMod 5) ^ (l % 4) = 1 := by
    have hdiv := Nat.div_add_mod l 4
    have hpow : (2 : ZMod 5) ^ (4 * (l / 4) + l % 4) = 1 := by rwa [hdiv]
    rw [pow_add, pow_mul, hw4, one_pow, one_mul] at hpow
    exact hpow
  have hlt : l % 4 < 4 := Nat.mod_lt l (by omega)
  have hzero : l % 4 = 0 := by
    interval_cases h : l % 4
    · rfl
    · exact absurd (by simpa [h] using hmod) hw1
    · exact absurd (by simpa [h] using hmod) hw2
    · exact absurd (by simpa [h] using hmod) hw3
  exact Nat.dvd_of_mod_eq_zero hzero

end DirectWitness

end Papers.arxiv_2505_00554

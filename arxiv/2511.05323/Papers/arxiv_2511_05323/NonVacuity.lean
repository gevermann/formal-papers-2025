module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05323.AlchemistAndBenchmarks
public import Papers.arxiv_2511_05323.ExLraElimination
public import Papers.arxiv_2511_05323.LiraElimination
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for Headline Theorems

This module provides unconditional, non-degenerate witnesses instantiating all main formalized
theorems of `arxiv-2511.05323`:

* Mixed LIRA Ramsey quantifier elimination (`ramseyExists_lira_iff_elim`) on both satisfiable and
  unsatisfiable mixed integer-real formulas with divisibility constraints;
* Existential LRA Ramsey quantifier elimination (`ramseyExists_exLra_iff_elim`) on a strictly
  existential (`m = 1`) real linear formula exercising the infinitesimal layer;
* Liveness/termination characterization (`terminatesFrom_iff_not_ramsey_and_not_cycle`) across all
  three regimes: terminating (`McCarthy91Step`), non-terminating acyclic infinite clique, and
  non-terminating finite cycle;
* Alchemist compilation and Appendix F concrete membership and non-membership witnesses;
* Extended SMT-LIB mixed-sort and shorthand equivalence (`ramseyShorthand_eval_iff_mixed`).
-/

public section

namespace Papers.arxiv_2511_05323

/-! ### 1. Mixed LIRA Ramsey Quantifier Elimination Witnesses -/

/-- Concrete mixed LIRA formula over `ℤ¹ × ℝ¹` with parameter `z ∈ ℤ¹ × ℝ¹`:
`yR > xR ∧ xZ + xR < zR ∧ 2 ∣ (xZ + yZ)`. -/
def witnessMixedLiraSatFormula : LiraFormula 1 1 1 1 :=
  .and (.atom (.lt ⟨![0], ![0], ![1], ![-1], ![0], ![0], 0⟩))
    (.and (.atom (.lt ⟨![1], ![0], ![1], ![0], ![0], ![-1], 0⟩))
      (.atom (.dvd ⟨⟨2, by omega⟩, ![1], ![1], ![0], 0⟩)))

/-- Non-degenerate satisfiable witness for `ramseyExists_lira_iff_elim`:
both the Ramsey-quantified mixed LIRA formula and its linear-size elimination hold at
`z = (![0], ![10])`, witnessed by `v n = (![3 - 2n], ![5 + n])`. -/
theorem witness_lira_mixed_sat :
    RamseyExists (fun x y => witnessMixedLiraSatFormula.eval x y (![0], ![10])) ∧
    evalElimRamseyLIRA witnessMixedLiraSatFormula (![0], ![10]) := by
  have hram : RamseyExists (fun x y => witnessMixedLiraSatFormula.eval x y (![0], ![10])) := by
    rw [ramseyExists_iff]
    let v : ℕ → (Fin 1 → ℤ) × (Fin 1 → ℝ) := fun n => (![3 - 2 * (n : ℤ)], ![5 + (n : ℝ)])
    refine ⟨v, ?_, ?_⟩
    · intro i j hij
      have h0 : 3 - 2 * (i : ℤ) = 3 - 2 * (j : ℤ) := congr_fun (congr_arg Prod.fst hij) 0
      omega
    · intro i j hij
      have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      simp only [witnessMixedLiraSatFormula, LiraFormula.eval_and, LiraFormula.eval_atom,
        LiraAtom.eval_lt, LiraAtom.eval_dvd, LiraLinForm.evalDiff_eq, LiaModForm.evalSum_eq,
        Fin.sum_univ_one, v, Matrix.cons_val_zero, Rat.cast_zero, Rat.cast_one, Rat.cast_neg,
        zero_mul, one_mul, neg_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast]
      refine ⟨by linarith, by linarith, ?_⟩
      refine ⟨3 - (i : ℤ) - (j : ℤ), ?_⟩
      change 3 - 2 * (i : ℤ) + (3 - 2 * (j : ℤ)) + 0 + 0 = 2 * (3 - (i : ℤ) - (j : ℤ))
      ring
  exact ⟨hram, (ramseyExists_lira_iff_elim witnessMixedLiraSatFormula (![0], ![10])).mp hram⟩

/-- Concrete unsatisfiable mixed LIRA formula over `ℤ¹ × ℝ¹`:
`xZ < yZ ∧ 0 < xZ ∧ yZ < 5 ∧ xR = yR`. -/
def witnessMixedLiraUnsatFormula : LiraFormula 1 1 0 0 :=
  .and (.atom (.lt ⟨![1], ![-1], ![0], ![0], Fin.elim0, Fin.elim0, 0⟩))
    (.and (.atom (.lt ⟨![-1], ![0], ![0], ![0], Fin.elim0, Fin.elim0, 0⟩))
      (.and (.atom (.lt ⟨![0], ![1], ![0], ![0], Fin.elim0, Fin.elim0, 5⟩))
        (.atom (.eq ⟨![0], ![0], ![1], ![-1], Fin.elim0, Fin.elim0, 0⟩))))

/-- Non-degenerate unsatisfiable witness for `ramseyExists_lira_iff_elim`:
no infinite clique exists because `xZ` is strictly increasing inside `{1, 2, 3, 4}`. -/
theorem witness_lira_mixed_unsat :
    ¬ RamseyExists (fun x y => witnessMixedLiraUnsatFormula.eval x y (Fin.elim0, Fin.elim0)) ∧
    ¬ evalElimRamseyLIRA witnessMixedLiraUnsatFormula (Fin.elim0, Fin.elim0) := by
  have hno : ¬ RamseyExists (fun x y =>
      witnessMixedLiraUnsatFormula.eval x y (Fin.elim0, Fin.elim0)) := by
    intro hram
    obtain ⟨v, _, hcl⟩ := ramseyExists_iff.mp hram
    have hstep : ∀ n, (v n).1 0 < (v (n + 1)).1 0 ∧ 0 < (v n).1 0 ∧ (v (n + 1)).1 0 < 5 := by
      intro n
      have h := hcl n (n + 1) (Nat.lt_succ_self n)
      simp only [witnessMixedLiraUnsatFormula, LiraFormula.eval_and, LiraFormula.eval_atom,
        LiraAtom.eval_lt, LiraAtom.eval_eq, LiraLinForm.evalDiff_eq, Fin.sum_univ_one,
        Finset.univ_eq_empty, Finset.sum_empty, Matrix.cons_val_zero] at h
      rcases h with ⟨h1, h2, h3, _⟩
      norm_num at h1 h2 h3
      have h3Z : (v (n + 1)).1 0 < 5 := by
        exact_mod_cast (show ((v (n + 1)).1 0 : ℝ) < (5 : ℝ) by linarith)
      exact ⟨h1, h2, h3Z⟩
    have h0 := hstep 0
    have h1 := hstep 1
    have h2 := hstep 2
    have h3 := hstep 3
    norm_num at h0 h1 h2 h3
    omega
  exact ⟨hno, fun helim => hno ((ramseyExists_lira_iff_elim _ _).mpr helim)⟩

/-! ### 2. Existential LRA Ramsey Quantifier Elimination Witness -/

/-- Concrete existential LRA formula (`k = 1, m = 1, p = 1`):
`∃ e : ℝ, x < e ∧ e < y ∧ e < z`. -/
def witnessExLraSatFormula : ExLraFormula 1 1 1 :=
  .and (.atom (.lt ⟨![1], ![0], ![-1], ![0], 0⟩))
    (.and (.atom (.lt ⟨![0], ![-1], ![1], ![0], 0⟩))
      (.atom (.lt ⟨![0], ![0], ![1], ![-1], 0⟩)))

/-- Non-degenerate satisfiable witness for `ramseyExists_exLra_iff_elim`:
for `z = ![10]`, both `∃^ram x, y : ∃ e, x < e ∧ e < y ∧ e < 10` and `evalElimRamseyExLRA` hold,
exercising the infinitesimal layer via `v n = ![10 - 1 / (n + 1)]`. -/
theorem witness_exLra_sat :
    RamseyExists (fun x y => witnessExLraSatFormula.evalExists x y ![10]) ∧
    evalElimRamseyExLRA witnessExLraSatFormula ![10] := by
  have hram : RamseyExists (fun x y => witnessExLraSatFormula.evalExists x y ![10]) := by
    rw [ramseyExists_iff]
    let v : ℕ → Fin 1 → ℝ := fun n => ![10 - 1 / ((n : ℝ) + 1)]
    have hv_strictMono : StrictMono (fun n => v n 0) := by
      intro i j hij
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hij' : (i : ℝ) + 1 < (j : ℝ) + 1 := by
        have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
        linarith
      have hinv : 1 / ((j : ℝ) + 1) < 1 / ((i : ℝ) + 1) := one_div_lt_one_div_of_lt hi hij'
      simp only [v, Matrix.cons_val_zero]
      linarith
    refine ⟨v, fun i j hij => hv_strictMono.injective (congr_fun hij 0), fun i j hij => ?_⟩
    rw [ExLraFormula.evalExists_iff]
    refine ⟨![(v i 0 + v j 0) / 2], ?_⟩
    have hlt : v i 0 < v j 0 := hv_strictMono hij
    have hj10 : v j 0 < 10 := by
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      simp only [v, Matrix.cons_val_zero]
      linarith
    simp only [witnessExLraSatFormula, ExLraFormula.evalMatrix_and, ExLraFormula.evalMatrix_atom,
      ExLraAtom.eval_lt, ExLraLinForm.evalDiff_eq, Fin.sum_univ_one, Matrix.cons_val_zero]
    refine ⟨by linarith, by linarith, by linarith⟩
  exact ⟨hram, (ramseyExists_exLra_iff_elim witnessExLraSatFormula ![10]).mp hram⟩

/-! ### 3. Termination / Liveness Characterization Witnesses -/

/-- Witness 1 (terminating): `McCarthy91Step` terminates from `(95, 1)` and satisfies both
non-clique and non-cycle conditions of `terminatesFrom_iff_not_ramsey_and_not_cycle`. -/
theorem witness_terminates_mccarthy91 :
    TerminatesFrom (fun s => s = (95, 1)) McCarthy91Step ∧
    ¬ (∃ z, z = (95, 1) ∧
        RamseyExists (fun x y => Relation.TransGen McCarthy91Step z x ∧
          Relation.TransGen McCarthy91Step x y)) ∧
    ¬ (∃ x y, x = (95, 1) ∧ Relation.TransGen McCarthy91Step x y ∧
        Relation.TransGen McCarthy91Step y y) := by
  have hglob := (terminating_iff_not_ramsey_and_not_cycle McCarthy91Step).mp mccarthy91_terminating
  have hnoram : ¬ (∃ z, z = (95, 1) ∧
      RamseyExists (fun x y => Relation.TransGen McCarthy91Step z x ∧
        Relation.TransGen McCarthy91Step x y)) := by
    rintro ⟨_, _, hram⟩
    exact hglob.1 (hram.mono fun _ _ h => h.2)
  have hnocyc : ¬ (∃ x y, x = (95, 1) ∧ Relation.TransGen McCarthy91Step x y ∧
      Relation.TransGen McCarthy91Step y y) := by
    rintro ⟨_, y, _, _, hyy⟩
    exact hglob.2 ⟨y, hyy⟩
  have hterm : TerminatesFrom (fun s => s = (95, 1)) McCarthy91Step :=
    (terminatesFrom_iff_not_ramsey_and_not_cycle
      (fun s => s = (95, 1)) McCarthy91Step).mpr ⟨hnoram, hnocyc⟩
  exact ⟨hterm, hnoram, hnocyc⟩

/-- Witness 2 (non-terminating acyclic infinite clique): `T x y := y = x + 1` on `ℤ` fails to
terminate from `0`, has an infinite clique, and has no cycle. -/
theorem witness_nonterminating_clique :
    ¬ TerminatesFrom (fun x : ℤ => x = 0) (fun x y : ℤ => y = x + 1) ∧
    RamseyExists (fun x y : ℤ =>
      Relation.TransGen (fun a b : ℤ => b = a + 1) 0 x ∧
      Relation.TransGen (fun a b : ℤ => b = a + 1) x y) ∧
    ¬ (∃ x y : ℤ, x = 0 ∧
      Relation.TransGen (fun a b : ℤ => b = a + 1) x y ∧
      Relation.TransGen (fun a b : ℤ => b = a + 1) y y) := by
  let T : ℤ → ℤ → Prop := fun x y => y = x + 1
  have hgt : ∀ a b : ℤ, Relation.TransGen T a b → a < b := by
    intro a b h
    induction h with
    | single hstep => dsimp only [T] at hstep; omega
    | tail _ hstep ih => dsimp only [T] at hstep; omega
  have hreach : ∀ (a : ℤ) (k : ℕ), 0 < k → Relation.TransGen T a (a + k) := by
    intro a k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        exact Relation.TransGen.single (by simp [T])
      · have h1 := ih (by omega)
        have hstep : T (a + (m : ℤ)) (a + ((m + 1 : ℕ) : ℤ)) := by
          dsimp only [T]; push_cast; ring
        exact Relation.TransGen.tail h1 hstep
  have hram : RamseyExists (fun x y : ℤ => Relation.TransGen T 0 x ∧ Relation.TransGen T x y) := by
    rw [ramseyExists_iff]
    refine ⟨fun n => ((n + 1 : ℕ) : ℤ), fun i j hij => by dsimp only at hij; omega,
      fun i j hij => ?_⟩
    refine ⟨?_, ?_⟩
    · simpa using hreach 0 (i + 1) (Nat.succ_pos i)
    · dsimp only
      have hdiff : ((j + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) + ((j - i : ℕ) : ℤ) := by omega
      rw [hdiff]
      exact hreach ((i + 1 : ℕ) : ℤ) (j - i) (by omega)
  have hnocyc : ¬ ∃ x y : ℤ, x = 0 ∧ Relation.TransGen T x y ∧ Relation.TransGen T y y := by
    rintro ⟨_, y, _, _, hcy⟩
    exact lt_irrefl y (hgt y y hcy)
  have hnoterm : ¬ TerminatesFrom (fun x : ℤ => x = 0) T := fun hterm =>
    ((terminatesFrom_iff_not_ramsey_and_not_cycle
      (fun x : ℤ => x = 0) T).mp hterm).1 ⟨0, rfl, hram⟩
  exact ⟨hnoterm, hram, hnocyc⟩

/-- Witness 3 (non-terminating finite cycle): alternating toggle on `Fin 2` fails to terminate
from `0`, has a reachable cycle, and has no infinite clique. -/
theorem witness_nonterminating_cycle :
    ¬ TerminatesFrom (fun x : Fin 2 => x = 0)
        (fun x y : Fin 2 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧
    (∃ x y : Fin 2, x = 0 ∧
      Relation.TransGen (fun a b : Fin 2 => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) x y ∧
      Relation.TransGen (fun a b : Fin 2 => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) y y) ∧
    ¬ (∃ z : Fin 2, z = 0 ∧
      RamseyExists (fun x y : Fin 2 =>
        Relation.TransGen (fun a b : Fin 2 => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) z x ∧
        Relation.TransGen (fun a b : Fin 2 => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) x y)) := by
  let T : Fin 2 → Fin 2 → Prop := fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  have h01 : Relation.TransGen T 0 1 := Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩)
  have h10 : Relation.TransGen T 1 0 := Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩)
  have h11 : Relation.TransGen T 1 1 := Relation.TransGen.trans h10 h01
  have hcyc : ∃ x y : Fin 2, x = 0 ∧ Relation.TransGen T x y ∧ Relation.TransGen T y y :=
    ⟨0, 1, rfl, h01, h11⟩
  have hnoram : ¬ ∃ z : Fin 2, z = 0 ∧
      RamseyExists (fun x y : Fin 2 => Relation.TransGen T z x ∧ Relation.TransGen T x y) := by
    rintro ⟨_, _, hram⟩
    exact not_ramseyExists_of_finite _ hram
  have hnoterm : ¬ TerminatesFrom (fun x : Fin 2 => x = 0) T := fun hterm =>
    ((terminatesFrom_iff_not_ramsey_and_not_cycle
      (fun x : Fin 2 => x = 0) T).mp hterm).2 hcyc
  exact ⟨hnoterm, hcyc, hnoram⟩

/-! ### 4. Alchemist & Appendix F Membership / Non-Membership Witnesses -/

/-- Non-degenerate membership and non-membership witnesses for `appendixFArmoiseExpr`,
`alchemistCompile_sound`, and `appendixF_armoise_iff_smtLib`. -/
theorem witness_alchemist_appendixF :
    (![20, 0, 0] ∈ appendixFArmoiseExpr.denote ∧
      (alchemistCompile appendixFArmoiseExpr).eval ![20, 0, 0] ∧ appendixFSmtLibR 20 0 0) ∧
    (![1, 3, 5] ∈ appendixFArmoiseExpr.denote ∧ appendixFSmtLibR 1 3 5) ∧
    (![2, 4, 6] ∉ appendixFArmoiseExpr.denote ∧ ¬ appendixFSmtLibR 2 4 6) := by
  have h1 : appendixFSmtLibR 20 0 0 := (appendixFSmtLibR_iff 20 0 0).mpr (by omega)
  have h2 : appendixFSmtLibR 1 3 5 := (appendixFSmtLibR_iff 1 3 5).mpr (by omega)
  have h3 : ¬ appendixFSmtLibR 2 4 6 := fun h => by
    have := (appendixFSmtLibR_iff 2 4 6).mp h
    omega
  exact ⟨⟨(appendixF_armoise_iff_smtLib 20 0 0).mpr h1,
      (appendixF_alchemist_iff_smtLib 20 0 0).mpr h1, h1⟩,
    ⟨(appendixF_armoise_iff_smtLib 1 3 5).mpr h2, h2⟩,
    ⟨fun hm => h3 ((appendixF_armoise_iff_smtLib 2 4 6).mp hm), h3⟩⟩

/-! ### 5. Extended SMT-LIB Mixed-Sort and Shorthand Witness -/

/-- Non-degenerate witness instantiating both the homogeneous shorthand (`SmtSort.int`, `n = 2`)
and its equivalent mixed-sort production via `ramseyShorthand_eval_iff_mixed`. -/
theorem witness_smtlib_shorthand_and_mixed :
    let body : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop :=
      fun x y => x 0 < y 0 ∧ x 1 < y 1
    (RamseySmtForm.shorthand .int 2 body).eval ∧
    (RamseySmtForm.mixed (List.replicate 2 .int)
      (fun x y => body ((homogeneousVecEquiv .int 2).symm x)
        ((homogeneousVecEquiv .int 2).symm y))).eval := by
  let body : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop :=
    fun x y => x 0 < y 0 ∧ x 1 < y 1
  have hsh : (RamseySmtForm.shorthand .int 2 body).eval := by
    apply (RamseySmtForm.eval_shorthand .int 2 body).mpr
    apply (ramseyExists_iff (φ := body)).mpr
    refine ⟨fun n => ![(n : ℤ), (n : ℤ)], ?_, ?_⟩
    · intro i j hij
      have h0 : (i : ℤ) = (j : ℤ) := congr_fun hij 0
      omega
    · intro i j hij
      simp only [body, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by exact_mod_cast hij, by exact_mod_cast hij⟩
  exact ⟨hsh, (ramseyShorthand_eval_iff_mixed .int 2 body).mp hsh⟩

end Papers.arxiv_2511_05323

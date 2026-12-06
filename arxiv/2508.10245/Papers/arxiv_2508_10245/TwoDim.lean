module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Manuel Kauers, Doron
   Zeilberger, "The Challenge of Computing Geode Numbers", arXiv:2508.10245,
   https://arxiv.org/abs/2508.10245. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10245.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Two-Dimensional Geode Numbers (Theorem 1 and First-Order Recurrences)

This module formalizes the section *"The Two-Dimensional Geode Numbers"* and the opening of
*"The Three-Dimensional Geode Numbers"* (`Cgeode.tex:101-138`) from
Tewodros Amdeberhan, Manuel Kauers, and Doron Zeilberger,
*"The Challenge of Computing Geode Numbers"* (`arXiv:2508.10245`):

1. **Two-dimensional Geode and hyper-Catalan numbers** (`geode2`, `hyperCatalan2`).
2. **Theorem 1** (`theorem1_closed_form`, `Cgeode.tex:106-109`):
   $$G(m_1, m_2) =
     \frac{1}{(2m_1 + 2m_2 + 3)(m_1 + m_2 + 1)} \cdot
       \frac{(2m_1 + 3m_2 + 3)!}{(m_1 + 2m_2 + 2)!\, m_1!\, m_2!}.$$
3. **Source discrepancy counterexample and characterization**
(`theorem1_literal_typo_counterexample`,
   `theorem1_literal_typo_iff`): in `Cgeode.tex:108`, the factor $(m_1 + m_2 + 1)$ in the
   denominator is misprinted as $(m_2 + m_3 + 1)$ with an unbound variable $m_3$ (whereas the
   equivalent recurrence form on `Cgeode.tex:122-132` uses the intended $(m_1 + m_2 + 1)$).
4. **First-order pure linear recurrences** (`theorem1_recurrence_m1`, `theorem1_recurrence_m2`,
   `Cgeode.tex:118-133`) and the initial condition $G(1, 1) = 16$ (`geode2_one_one`,
   `Cgeode.tex:135`).
-/

public section

namespace Papers.arxiv_2508_10245

open scoped BigOperators
open Finset

/-- Two-dimensional hyper-Catalan number $C(m_1, m_2)$ (`Cgeode.tex:63, 103`). -/
def hyperCatalan2 (m₁ m₂ : ℕ) : ℚ :=
  hyperCatalan ![m₁, m₂]

theorem hyperCatalan2_def (m₁ m₂ : ℕ) :
    hyperCatalan2 m₁ m₂ = hyperCatalan ![m₁, m₂] := by rfl

/-- Two-dimensional Geode number $G(m_1, m_2)$ (`Cgeode.tex:85-86, 103`). -/
noncomputable def geode2 (m₁ m₂ : ℕ) : ℚ :=
  geodeNumber ![m₁, m₂]

theorem geode2_def (m₁ m₂ : ℕ) :
    geode2 m₁ m₂ = geodeNumber ![m₁, m₂] := by rfl

theorem indexSum_pair (m₁ m₂ : ℕ) :
    indexSum ![m₁, m₂] = m₁ + m₂ := by
  simp [indexSum_def, Fin.sum_univ_two]

theorem hyperCatalanDenWeight_pair (m₁ m₂ : ℕ) :
    hyperCatalanDenWeight ![m₁, m₂] = m₁ + 2 * m₂ := by
  simp [hyperCatalanDenWeight_def, Fin.sum_univ_two]

theorem hyperCatalanNumWeight_pair (m₁ m₂ : ℕ) :
    hyperCatalanNumWeight ![m₁, m₂] = 2 * m₁ + 3 * m₂ := by
  simp [hyperCatalanNumWeight_def, Fin.sum_univ_two]

/-- Explicit factorial formula for the two-dimensional hyper-Catalan numbers:
$$C(m_1, m_2) = \frac{(2m_1 + 3m_2)!}{(1 + m_1 + 2m_2)!\, m_1!\, m_2!}.$$ -/
theorem hyperCatalan2_eq (m₁ m₂ : ℕ) :
    hyperCatalan2 m₁ m₂ =
      (((2 * m₁ + 3 * m₂).factorial : ℕ) : ℚ) /
        ((((1 + m₁ + 2 * m₂).factorial : ℕ) : ℚ) *
          (m₁.factorial : ℚ) * (m₂.factorial : ℚ)) := by
  rw [hyperCatalan2_def, hyperCatalan_def, hyperCatalanNumWeight_pair,
    hyperCatalanDenWeight_pair, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← add_assoc, mul_assoc]

@[simp]
theorem subOneAt_pair_zero (m₁ m₂ : ℕ) :
    subOneAt ![m₁, m₂] 0 = ![m₁ - 1, m₂] := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem subOneAt_pair_one (m₁ m₂ : ℕ) :
    subOneAt ![m₁, m₂] 1 = ![m₁, m₂ - 1] := by
  ext i
  fin_cases i <;> simp

/-- Two-dimensional step-sum recurrence:
$$(m_1 \ge 1 \Rightarrow G(m_1 - 1, m_2)) + (m_2 \ge 1 \Rightarrow G(m_1, m_2 - 1)) = C(m_1, m_2)$$
for all $m_1 + m_2 \ge 1$. -/
theorem geode2_step_sum (m₁ m₂ : ℕ) (hm : 1 ≤ m₁ + m₂) :
    (if 1 ≤ m₁ then geode2 (m₁ - 1) m₂ else 0) +
      (if 1 ≤ m₂ then geode2 m₁ (m₂ - 1) else 0) =
      hyperCatalan2 m₁ m₂ := by
  have h1 := geodeNumber_step_sum ![m₁, m₂] (by rw [indexSum_pair]; exact hm)
  rw [Fin.sum_univ_two] at h1
  simpa [geode2_def, hyperCatalan2_def] using h1

/-- The closed-form rational expression for the two-dimensional Geode numbers (`Cgeode.tex:108`):
$$\tilde{G}(m_1, m_2) :=
  \frac{1}{(2m_1 + 2m_2 + 3)(m_1 + m_2 + 1)} \cdot
    \frac{(2m_1 + 3m_2 + 3)!}{(m_1 + 2m_2 + 2)!\, m_1!\, m_2!}.$$ -/
def geode2ClosedForm (m₁ m₂ : ℕ) : ℚ :=
  1 / (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ)) *
    ((((2 * m₁ + 3 * m₂ + 3).factorial : ℕ) : ℚ) /
      ((((m₁ + 2 * m₂ + 2).factorial : ℕ) : ℚ) *
        (m₁.factorial : ℚ) * (m₂.factorial : ℚ)))

theorem geode2ClosedForm_def (m₁ m₂ : ℕ) :
    geode2ClosedForm m₁ m₂ =
      1 / (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ)) *
        ((((2 * m₁ + 3 * m₂ + 3).factorial : ℕ) : ℚ) /
          ((((m₁ + 2 * m₂ + 2).factorial : ℕ) : ℚ) *
            (m₁.factorial : ℚ) * (m₂.factorial : ℚ))) := by rfl

private theorem geode2ClosedForm_sub_m1 (m₁ m₂ : ℕ) :
    (if 1 ≤ m₁ then geode2ClosedForm (m₁ - 1) m₂ else 0) =
      ((m₁ : ℚ) * ((2 * m₁ + 3 * m₂ + 1 : ℕ) : ℚ)) /
        (((2 * m₁ + 2 * m₂ + 1 : ℕ) : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) *
      hyperCatalan2 m₁ m₂ := by
  by_cases hm₁ : 1 ≤ m₁
  · rw [ite_eq_left hm₁, geode2ClosedForm_def, hyperCatalan2_eq]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0) with ⟨a, rfl⟩
    have hnum : 2 * (a + 1 - 1) + 3 * m₂ + 3 = (2 * (a + 1) + 3 * m₂) + 1 := by omega
    have hden : a + 1 - 1 + 2 * m₂ + 2 = 1 + (a + 1) + 2 * m₂ := by omega
    have ha1 : 2 * (a + 1 - 1) + 2 * m₂ + 3 = 2 * (a + 1) + 2 * m₂ + 1 := by omega
    have ha2 : a + 1 - 1 + m₂ + 1 = a + 1 + m₂ := by omega
    rw [hnum, hden, ha1, ha2, Nat.succ_sub_one, Nat.factorial_succ (2 * (a + 1) + 3 * m₂),
      Nat.factorial_succ a]
    have hpos1 : (((2 * (a + 1) + 2 * m₂ + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hpos2 : (((a + 1 + m₂ : ℕ) : ℚ)) ≠ 0 := by positivity
    have hpos3 : (((1 + (a + 1) + 2 * m₂).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpos4 : (a.factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpos5 : (m₂.factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpos6 : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  · have hm0 : m₁ = 0 := by omega
    subst hm0
    simp

private theorem geode2ClosedForm_sub_m2 (m₁ m₂ : ℕ) :
    (if 1 ≤ m₂ then geode2ClosedForm m₁ (m₂ - 1) else 0) =
      ((m₂ : ℚ) * ((1 + m₁ + 2 * m₂ : ℕ) : ℚ)) /
        (((2 * m₁ + 2 * m₂ + 1 : ℕ) : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) *
      hyperCatalan2 m₁ m₂ := by
  by_cases hm₂ : 1 ≤ m₂
  · rw [ite_eq_left hm₂, geode2ClosedForm_def, hyperCatalan2_eq]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0) with ⟨b, rfl⟩
    have hnum : 2 * m₁ + 3 * (b + 1 - 1) + 3 = 2 * m₁ + 3 * (b + 1) := by omega
    have hden : 1 + m₁ + 2 * (b + 1) = (m₁ + 2 * (b + 1 - 1) + 2) + 1 := by omega
    have hb1 : 2 * m₁ + 2 * (b + 1 - 1) + 3 = 2 * m₁ + 2 * (b + 1) + 1 := by omega
    have hb2 : m₁ + (b + 1 - 1) + 1 = m₁ + (b + 1) := by omega
    rw [hnum, hb1, hb2, hden, Nat.succ_sub_one,
      Nat.factorial_succ (m₁ + 2 * b + 2), Nat.factorial_succ b]
    have hpos1 : (((2 * m₁ + 2 * (b + 1) + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hpos2 : (((m₁ + (b + 1) : ℕ) : ℚ)) ≠ 0 := by positivity
    have hpos3 : (((m₁ + 2 * b + 2).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpos4 : (m₁.factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpos5 : (b.factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpos6 : ((b + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hpos7 : (((m₁ + 2 * b + 2 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    push_cast
    field_simp
  · have hm0 : m₂ = 0 := by omega
    subst hm0
    simp

private theorem geode2ClosedForm_step_sum (m₁ m₂ : ℕ) (hm : 1 ≤ m₁ + m₂) :
    (if 1 ≤ m₁ then geode2ClosedForm (m₁ - 1) m₂ else 0) +
      (if 1 ≤ m₂ then geode2ClosedForm m₁ (m₂ - 1) else 0) =
      hyperCatalan2 m₁ m₂ := by
  rw [geode2ClosedForm_sub_m1, geode2ClosedForm_sub_m2, ← add_mul]
  have h1 : (((2 * m₁ + 2 * m₂ + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h2 : (((m₁ + m₂ : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast (by omega : m₁ + m₂ ≠ 0)
  have hfrac :
      ((m₁ : ℚ) * ((2 * m₁ + 3 * m₂ + 1 : ℕ) : ℚ)) /
          (((2 * m₁ + 2 * m₂ + 1 : ℕ) : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) +
        ((m₂ : ℚ) * ((1 + m₁ + 2 * m₂ : ℕ) : ℚ)) /
          (((2 * m₁ + 2 * m₂ + 1 : ℕ) : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) = 1 := by
    rw [← add_div, div_eq_iff (mul_ne_zero h1 h2)]
    push_cast
    ring
  rw [hfrac, one_mul]

/-- **Theorem 1** (Conjectured in [WR] and proved in [AZ] and [R]; `Cgeode.tex:106-109`):
For all non-negative integers $m_1, m_2$,
$$G(m_1, m_2) =
  \frac{1}{(2m_1 + 2m_2 + 3)(m_1 + m_2 + 1)} \cdot
    \frac{(2m_1 + 3m_2 + 3)!}{(m_1 + 2m_2 + 2)!\, m_1!\, m_2!}.$$ -/
theorem theorem1_closed_form (m₁ m₂ : ℕ) :
    geode2 m₁ m₂ =
      1 / (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ)) *
        ((((2 * m₁ + 3 * m₂ + 3).factorial : ℕ) : ℚ) /
          ((((m₁ + 2 * m₂ + 2).factorial : ℕ) : ℚ) *
            (m₁.factorial : ℚ) * (m₂.factorial : ℚ))) := by
  rw [← geode2ClosedForm_def, geode2_def]
  have hunique :=
    geodeNumber_unique_of_step_sum (k := 2) (by decide)
      (fun m => geode2ClosedForm (m 0) (m 1))
      (fun m hm => by
        rw [indexSum_def, Fin.sum_univ_two] at hm
        have hstep := geode2ClosedForm_step_sum (m 0) (m 1) hm
        rw [Fin.sum_univ_two]
        have h0 : subOneAt m 0 0 = m 0 - 1 ∧ subOneAt m 0 1 = m 1 := by
          constructor <;> simp [subOneAt_apply]
        have h1 : subOneAt m 1 0 = m 0 ∧ subOneAt m 1 1 = m 1 - 1 := by
          constructor <;> simp [subOneAt_apply]
        have hm_eq : ![m 0, m 1] = m := by
          ext i; fin_cases i <;> rfl
        rw [h0.1, h0.2, h1.1, h1.2]
        rw [hyperCatalan2_def, hm_eq] at hstep
        exact hstep)
  exact (hunique ![m₁, m₂]).symm

/-- Every two-dimensional Geode number $G(m_1, m_2)$ is strictly positive. -/
theorem geode2_pos (m₁ m₂ : ℕ) : 0 < geode2 m₁ m₂ := by
  rw [theorem1_closed_form]
  positivity

/-- The literal misprinted right-hand side of Theorem 1 in `Cgeode.tex:108`, where the factor
$(m_1 + m_2 + 1)$ in the denominator is written as $(m_2 + m_3 + 1)$ with an unbound variable
$m_3$. -/
def geode2LiteralTypoFormula (m₁ m₂ m₃ : ℕ) : ℚ :=
  1 / (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₂ + m₃ + 1 : ℕ) : ℚ)) *
    ((((2 * m₁ + 3 * m₂ + 3).factorial : ℕ) : ℚ) /
      ((((m₁ + 2 * m₂ + 2).factorial : ℕ) : ℚ) *
        (m₁.factorial : ℚ) * (m₂.factorial : ℚ)))

/-- Counterexample to the literal misprinted denominator $(m_2 + m_3 + 1)$ in Theorem 1
(`Cgeode.tex:108`): at $(m_1, m_2) = (1, 1)$ and $m_3 = 0$, $G(1, 1) = 16$ whereas the literal
formula with $(m_2 + m_3 + 1)$ evaluates to $24$. -/
theorem theorem1_literal_typo_counterexample :
    geode2 1 1 ≠ geode2LiteralTypoFormula 1 1 0 := by
  rw [theorem1_closed_form, geode2LiteralTypoFormula]
  norm_num [Nat.factorial]

/-- The literal display in `Cgeode.tex:108` equals $G(m_1, m_2)$ if and only if the unbound
variable $m_3$ equals $m_1$. -/
theorem theorem1_literal_typo_iff (m₁ m₂ m₃ : ℕ) :
    geode2 m₁ m₂ = geode2LiteralTypoFormula m₁ m₂ m₃ ↔ m₃ = m₁ := by
  rw [theorem1_closed_form, geode2LiteralTypoFormula]
  set F : ℚ :=
    (((2 * m₁ + 3 * m₂ + 3).factorial : ℕ) : ℚ) /
      ((((m₁ + 2 * m₂ + 2).factorial : ℕ) : ℚ) *
        (m₁.factorial : ℚ) * (m₂.factorial : ℚ))
  have hF : 0 < F := by
    dsimp [F]; positivity
  have hA : (0 : ℚ) < ((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) := by positivity
  have hB1 : (0 : ℚ) < ((m₁ + m₂ + 1 : ℕ) : ℚ) := by positivity
  have hB2 : (0 : ℚ) < ((m₂ + m₃ + 1 : ℕ) : ℚ) := by positivity
  constructor
  · intro h
    have hmul := congr_arg (fun x => x * (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) / F)) h
    have hFne : F ≠ 0 := ne_of_gt hF
    have hAne : (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ)) ≠ 0 := ne_of_gt hA
    have hB1ne : (((m₁ + m₂ + 1 : ℕ) : ℚ)) ≠ 0 := ne_of_gt hB1
    have hB2ne : (((m₂ + m₃ + 1 : ℕ) : ℚ)) ≠ 0 := ne_of_gt hB2
    have hinv :
        (((m₁ + m₂ + 1 : ℕ) : ℚ))⁻¹ = (((m₂ + m₃ + 1 : ℕ) : ℚ))⁻¹ := by
      have hL :
          1 / (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ)) * F *
            (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) / F) =
          (((m₁ + m₂ + 1 : ℕ) : ℚ))⁻¹ := by
        field_simp
      have hR :
          1 / (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₂ + m₃ + 1 : ℕ) : ℚ)) * F *
            (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) / F) =
          (((m₂ + m₃ + 1 : ℕ) : ℚ))⁻¹ := by
        field_simp
      linarith
    have heqQ : ((m₁ + m₂ + 1 : ℕ) : ℚ) = ((m₂ + m₃ + 1 : ℕ) : ℚ) := inv_inj.mp hinv
    have heqN : m₁ + m₂ + 1 = m₂ + m₃ + 1 := by exact_mod_cast heqQ
    omega
  · rintro rfl
    have hcomm : m₃ + m₂ + 1 = m₂ + m₃ + 1 := by omega
    rw [hcomm]

/-- Initial value $G(0, 0) = 1$. -/
theorem geode2_zero_zero : geode2 0 0 = 1 := by
  rw [theorem1_closed_form]
  norm_num [Nat.factorial]

/-- Initial condition $G(1, 1) = 16$ (`Cgeode.tex:135`). -/
theorem geode2_one_one : geode2 1 1 = 16 := by
  rw [theorem1_closed_form]
  norm_num [Nat.factorial]

/-- Pure first-order linear recurrence for $G(m_1, m_2)$ in $m_1$ (`Cgeode.tex:120-124`):
$$G(m_1, m_2) =
  \frac{(2m_1 + 2 + 3m_2)(2m_1 + 3m_2 + 3)(2m_1 + 1 + 2m_2)(m_1 + m_2)}{
    m_1 (2m_1 + 2m_2 + 3)(m_1 + m_2 + 1)(m_1 + 2m_2 + 2)} \cdot G(m_1 - 1, m_2).$$ -/
theorem theorem1_recurrence_m1 (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) :
    geode2 m₁ m₂ =
      ((((2 * m₁ + 2 + 3 * m₂ : ℕ) : ℚ) * ((2 * m₁ + 3 * m₂ + 3 : ℕ) : ℚ) *
          ((2 * m₁ + 1 + 2 * m₂ : ℕ) : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) /
        (((m₁ : ℕ) : ℚ) * ((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) *
          ((m₁ + m₂ + 1 : ℕ) : ℚ) * ((m₁ + 2 * m₂ + 2 : ℕ) : ℚ))) *
      geode2 (m₁ - 1) m₂ := by
  rw [theorem1_closed_form m₁ m₂, theorem1_closed_form (m₁ - 1) m₂]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0) with ⟨a, rfl⟩
  have hnum : 2 * (a + 1) + 3 * m₂ + 3 = (2 * a + 3 * m₂ + 3) + 1 + 1 := by omega
  have hden : a + 1 + 2 * m₂ + 2 = (a + 2 * m₂ + 2) + 1 := by omega
  have ha1 : 2 * (a + 1 - 1) + 2 * m₂ + 3 = 2 * (a + 1) + 1 + 2 * m₂ := by omega
  have ha2 : a + 1 - 1 + m₂ + 1 = a + 1 + m₂ := by omega
  have ha3 : 2 * (a + 1 - 1) + 3 * m₂ + 3 = 2 * a + 3 * m₂ + 3 := by omega
  have ha4 : a + 1 - 1 + 2 * m₂ + 2 = a + 2 * m₂ + 2 := by omega
  rw [ha1, ha2, ha3, ha4, hnum, hden, Nat.succ_sub_one,
    Nat.factorial_succ (2 * a + 3 * m₂ + 3 + 1), Nat.factorial_succ (2 * a + 3 * m₂ + 3),
    Nat.factorial_succ (a + 2 * m₂ + 2), Nat.factorial_succ a]
  have h1 : (((2 * (a + 1) + 2 * m₂ + 3 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h2 : (((a + 1 + m₂ + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h3 : (((2 * (a + 1) + 1 + 2 * m₂ : ℕ) : ℚ)) ≠ 0 := by positivity
  have h4 : (((a + 1 + m₂ : ℕ) : ℚ)) ≠ 0 := by positivity
  have h5 : (((a + 2 * m₂ + 2).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h7 : (m₂.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h8 : (((a + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h9 : (((a + 2 * m₂ + 2 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Pure first-order linear recurrence for $G(m_1, m_2)$ in $m_2$ (`Cgeode.tex:126-133`):
$$G(m_1, m_2) =
  \frac{(2m_1 + 1 + 3m_2)(2m_1 + 2 + 3m_2)(2m_1 + 3m_2 + 3)(2m_1 + 1 + 2m_2)(m_1 + m_2)}{
    m_2 (2m_1 + 2m_2 + 3)(m_1 + m_2 + 1)(1 + m_1 + 2m_2)(m_1 + 2m_2 + 2)}
  \cdot G(m_1, m_2 - 1).$$ -/
theorem theorem1_recurrence_m2 (m₁ m₂ : ℕ) (hm₂ : 1 ≤ m₂) :
    geode2 m₁ m₂ =
      ((((2 * m₁ + 1 + 3 * m₂ : ℕ) : ℚ) * ((2 * m₁ + 2 + 3 * m₂ : ℕ) : ℚ) *
          ((2 * m₁ + 3 * m₂ + 3 : ℕ) : ℚ) * ((2 * m₁ + 1 + 2 * m₂ : ℕ) : ℚ) *
          ((m₁ + m₂ : ℕ) : ℚ)) /
        (((m₂ : ℕ) : ℚ) * ((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) *
          ((m₁ + m₂ + 1 : ℕ) : ℚ) * ((1 + m₁ + 2 * m₂ : ℕ) : ℚ) *
          ((m₁ + 2 * m₂ + 2 : ℕ) : ℚ))) *
      geode2 m₁ (m₂ - 1) := by
  rw [theorem1_closed_form m₁ m₂, theorem1_closed_form m₁ (m₂ - 1)]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0) with ⟨b, rfl⟩
  have hnum : 2 * m₁ + 3 * (b + 1) + 3 = (2 * m₁ + 3 * b + 3) + 1 + 1 + 1 := by omega
  have hden : m₁ + 2 * (b + 1) + 2 = (m₁ + 2 * b + 2) + 1 + 1 := by omega
  have hb1 : 2 * m₁ + 2 * (b + 1 - 1) + 3 = 2 * m₁ + 1 + 2 * (b + 1) := by omega
  have hb2 : m₁ + (b + 1 - 1) + 1 = m₁ + (b + 1) := by omega
  have hb3 : 2 * m₁ + 3 * (b + 1 - 1) + 3 = 2 * m₁ + 3 * b + 3 := by omega
  have hb4 : m₁ + 2 * (b + 1 - 1) + 2 = m₁ + 2 * b + 2 := by omega
  rw [hb1, hb2, hb3, hb4, hnum, hden, Nat.succ_sub_one,
    Nat.factorial_succ (2 * m₁ + 3 * b + 3 + 1 + 1),
    Nat.factorial_succ (2 * m₁ + 3 * b + 3 + 1),
    Nat.factorial_succ (2 * m₁ + 3 * b + 3),
    Nat.factorial_succ (m₁ + 2 * b + 2 + 1),
    Nat.factorial_succ (m₁ + 2 * b + 2),
    Nat.factorial_succ b]
  have h1 : (((2 * m₁ + 2 * (b + 1) + 3 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h2 : (((m₁ + (b + 1) + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h3 : (((2 * m₁ + 1 + 2 * (b + 1) : ℕ) : ℚ)) ≠ 0 := by positivity
  have h4 : (((m₁ + (b + 1) : ℕ) : ℚ)) ≠ 0 := by positivity
  have h5 : (((m₁ + 2 * b + 2).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6 : (m₁.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h7 : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h8 : (((b + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h9 : (((m₁ + 2 * b + 2 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h10 : (((m₁ + 2 * b + 2 + 1 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h11 : (((1 + m₁ + 2 * (b + 1) : ℕ) : ℚ)) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end Papers.arxiv_2508_10245

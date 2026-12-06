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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Papers.arxiv_2508_10245.ThreeDimBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2 (Part I): Trivariate Degree Machinery and Coordinate-$m_1$ Recurrence (Degree 11)

This module establishes the trivariate total-degree machinery and the first pure second-order
linear recurrence of **Theorem 2** of Amdeberhan, Kauers, and Zeilberger,
*"The Challenge of Computing Geode Numbers"* (`arXiv:2508.10245`, `Cgeode.tex:146-148, 156`):

1. **Compositional total-degree and diagonal-leading-coefficient machinery** (`diagEvalHom`,
   `HasDegDiagLead`, `lin3`, `lin3Shift`) on `MvPolynomial (Fin 3) ℚ`.
2. **Step polynomials** `stepDPoly`, `stepNPoly`, `stepUPoly` and scalar evaluations
   `stepDVal`, `stepNVal`, `stepUVal` with strict positivity (`stepDVal_pos`, `stepUVal_pos`).
3. **Universal $\Delta = (2, 2, 1, 0)$ step and first-order inhomogeneous $m_1$-recurrence**
   (`geode3Inhom1`, `geode3_step_2210_raw`, `geode3_inhom_step_m1`, `geode3Inhom1_shift`).
4. **Pure second-order linear recurrence in $m_1$ (`theorem2_recurrence_m1`)**:
   Explicit numerator and denominator polynomials `thm2Num1M1`, `thm2Num2M1`,
   `thm2DenM1 : MvPolynomial (Fin 3) ℚ` of exact total degree `11` (`totalDegree_thm2DenM1`,
   `totalDegree_thm2Num1M1`, `totalDegree_thm2Num2M1`), with strictly positive denominator on
   $m_1 \ge 2$, $m_2, m_3 \ge 0$ (`aeval_thm2DenM1_pos`).
-/

public section

namespace Papers.arxiv_2508_10245

open scoped BigOperators
open Finset MvPolynomial

/-- Diagonal specialization homomorphism
$\text{MvPolynomial } (\text{Fin } 3)\, \mathbb{Q} \to_{\text{Alg}} \text{Polynomial } \mathbb{Q}$
sending $X_0, X_1, X_2 \mapsto X$. -/
noncomputable def diagEvalHom : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval (![Polynomial.X, Polynomial.X, Polynomial.X] : Fin 3 → Polynomial ℚ)

theorem diagEvalHom_def :
    diagEvalHom = aeval (![Polynomial.X, Polynomial.X, Polynomial.X] : Fin 3 → Polynomial ℚ) := by
  rfl

private theorem natDegree_sum_le_of_forall_le {α : Type*} (s : Finset α)
    (g : α → Polynomial ℚ) (N : ℕ) (h : ∀ d ∈ s, (g d).natDegree ≤ N) :
    (∑ d ∈ s, g d).natDegree ≤ N := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_cons_self a s)
    · exact ih fun d hd => h d (Finset.mem_cons_of_mem hd)

private theorem natDegree_prod_X_pow_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∏ i ∈ s, (Polynomial.X : Polynomial ℚ) ^ f i).natDegree ≤ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    exact add_le_add le_rfl ih

private theorem natDegree_diagEvalHom_le_totalDegree (p : MvPolynomial (Fin 3) ℚ) :
    (diagEvalHom p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le p.support _ p.totalDegree fun d hd => ?_
  rw [diagEvalHom_def, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  have hprod :
      (∏ i ∈ d.support,
        (![Polynomial.X, Polynomial.X, Polynomial.X] : Fin 3 → Polynomial ℚ) i ^ d i) =
        ∏ i ∈ d.support, (Polynomial.X : Polynomial ℚ) ^ d i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i <;> rfl
  rw [hprod]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  exact le_trans (natDegree_prod_X_pow_le d.support d) (le_totalDegree hd)

private theorem coeff_mul_of_natDegree_le (p q : Polynomial ℚ) (d₁ d₂ : ℕ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  rw [Polynomial.coeff_mul]
  have hmem : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) := by
    rw [Finset.mem_antidiagonal]
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero :
      ∑ x ∈ (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
        p.coeff x.1 * q.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ (d₁, d₂) := Finset.ne_of_mem_erase hx
    have hant : x.1 + x.2 = d₁ + d₂ :=
      Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
    by_cases h1 : d₁ < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : d₂ < x.2 := by
        have hnot : ¬(x.1 = d₁ ∧ x.2 = d₂) := by
          intro h; apply hne; ext <;> [exact h.1; exact h.2]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  rw [hzero, add_zero]

/-- Predicate asserting that `p : MvPolynomial (Fin 3) ℚ` has total degree at most `d`,
its diagonal specialization `diagEvalHom p` has degree at most `d`, and the degree-`d`
coefficient of `diagEvalHom p` equals `c`. -/
def HasDegDiagLead (p : MvPolynomial (Fin 3) ℚ) (d : ℕ) (c : ℚ) : Prop :=
  p.totalDegree ≤ d ∧ (diagEvalHom p).natDegree ≤ d ∧ (diagEvalHom p).coeff d = c

theorem HasDegDiagLead.totalDegree_eq {p : MvPolynomial (Fin 3) ℚ} {d : ℕ} {c : ℚ}
    (h : HasDegDiagLead p d c) (hc : c ≠ 0) :
    p.totalDegree = d := by
  refine le_antisymm h.1 ?_
  have hle : d ≤ (diagEvalHom p).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [h.2.2]
    exact hc
  exact le_trans hle (natDegree_diagEvalHom_le_totalDegree p)

theorem HasDegDiagLead.mul {p q : MvPolynomial (Fin 3) ℚ} {d₁ d₂ : ℕ} {c₁ c₂ : ℚ}
    (hp : HasDegDiagLead p d₁ c₁) (hq : HasDegDiagLead q d₂ c₂) :
    HasDegDiagLead (p * q) (d₁ + d₂) (c₁ * c₂) := by
  refine ⟨le_trans (totalDegree_mul p q) (add_le_add hp.1 hq.1), ?_, ?_⟩
  · rw [map_mul]
    exact le_trans Polynomial.natDegree_mul_le (add_le_add hp.2.1 hq.2.1)
  · rw [map_mul, coeff_mul_of_natDegree_le _ _ d₁ d₂ hp.2.1 hq.2.1, hp.2.2, hq.2.2]

theorem HasDegDiagLead.add {p q : MvPolynomial (Fin 3) ℚ} {d : ℕ} {c₁ c₂ : ℚ}
    (hp : HasDegDiagLead p d c₁) (hq : HasDegDiagLead q d c₂) :
    HasDegDiagLead (p + q) d (c₁ + c₂) := by
  refine ⟨le_trans (totalDegree_add p q) (max_le hp.1 hq.1), ?_, ?_⟩
  · rw [map_add]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hp.2.1 hq.2.1)
  · rw [map_add, Polynomial.coeff_add, hp.2.2, hq.2.2]

theorem HasDegDiagLead.sub {p q : MvPolynomial (Fin 3) ℚ} {d : ℕ} {c₁ c₂ : ℚ}
    (hp : HasDegDiagLead p d c₁) (hq : HasDegDiagLead q d c₂) :
    HasDegDiagLead (p - q) d (c₁ - c₂) := by
  refine ⟨le_trans (totalDegree_sub p q) (max_le hp.1 hq.1), ?_, ?_⟩
  · rw [map_sub]
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp.2.1 hq.2.1)
  · rw [map_sub, Polynomial.coeff_sub, hp.2.2, hq.2.2]

theorem HasDegDiagLead.neg {p : MvPolynomial (Fin 3) ℚ} {d : ℕ} {c : ℚ}
    (hp : HasDegDiagLead p d c) :
    HasDegDiagLead (-p) d (-c) := by
  refine ⟨by rw [totalDegree_neg]; exact hp.1, ?_, ?_⟩
  · rw [map_neg, Polynomial.natDegree_neg]
    exact hp.2.1
  · rw [map_neg, Polynomial.coeff_neg, hp.2.2]

theorem hasDegDiagLead_C (c : ℚ) : HasDegDiagLead (C c) 0 c := by
  refine ⟨by rw [totalDegree_C], ?_, ?_⟩
  · rw [diagEvalHom_def, aeval_C, Polynomial.algebraMap_eq, Polynomial.natDegree_C]
  · rw [diagEvalHom_def, aeval_C, Polynomial.algebraMap_eq, Polynomial.coeff_C_zero]

/-- Affine trivariate linear form $a X_0 + b X_1 + c X_2 + e$ in `MvPolynomial (Fin 3) ℚ`. -/
noncomputable def lin3 (a b c e : ℚ) : MvPolynomial (Fin 3) ℚ :=
  C a * X 0 + C b * X 1 + C c * X 2 + C e

theorem lin3_def (a b c e : ℚ) :
    lin3 a b c e = C a * X 0 + C b * X 1 + C c * X 2 + C e := by rfl

/-- Shifted affine trivariate linear form
$a(X_0 + \delta_1) + b(X_1 + \delta_2) + c(X_2 + \delta_3) + e$. -/
noncomputable def lin3Shift (a b c e δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  lin3 a b c (e + a * δ₁ + b * δ₂ + c * δ₃)

theorem lin3Shift_def (a b c e δ₁ δ₂ δ₃ : ℚ) :
    lin3Shift a b c e δ₁ δ₂ δ₃ = lin3 a b c (e + a * δ₁ + b * δ₂ + c * δ₃) := by rfl

theorem aeval_lin3 (a b c e x₁ x₂ x₃ : ℚ) :
    aeval ![x₁, x₂, x₃] (lin3 a b c e) = a * x₁ + b * x₂ + c * x₃ + e := by
  rw [lin3_def]
  simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_X]
  rfl

theorem aeval_lin3Shift (a b c e δ₁ δ₂ δ₃ x₁ x₂ x₃ : ℚ) :
    aeval ![x₁, x₂, x₃] (lin3Shift a b c e δ₁ δ₂ δ₃) =
      a * (x₁ + δ₁) + b * (x₂ + δ₂) + c * (x₃ + δ₃) + e := by
  rw [lin3Shift_def, aeval_lin3]
  ring

private theorem totalDegree_C_mul_X_le (a : ℚ) (i : Fin 3) :
    (C a * X i : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 1 := by
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, totalDegree_X, zero_add]

theorem hasDegDiagLead_lin3 (a b c e : ℚ) :
    HasDegDiagLead (lin3 a b c e) 1 (a + b + c) := by
  have htd : (lin3 a b c e).totalDegree ≤ 1 := by
    rw [lin3_def]
    refine le_trans (totalDegree_add _ _) (max_le ?_ (by rw [totalDegree_C]; omega))
    refine le_trans (totalDegree_add _ _) (max_le ?_ (totalDegree_C_mul_X_le c 2))
    exact le_trans (totalDegree_add _ _)
      (max_le (totalDegree_C_mul_X_le a 0) (totalDegree_C_mul_X_le b 1))
  have hdiag :
      diagEvalHom (lin3 a b c e) = Polynomial.C (a + b + c) * Polynomial.X + Polynomial.C e := by
    rw [lin3_def, diagEvalHom_def]
    simp only [map_add, map_mul, aeval_C, Polynomial.algebraMap_eq, aeval_X]
    have h0 : (![Polynomial.X, Polynomial.X, Polynomial.X] : Fin 3 → Polynomial ℚ) 0 =
        Polynomial.X := rfl
    have h1 : (![Polynomial.X, Polynomial.X, Polynomial.X] : Fin 3 → Polynomial ℚ) 1 =
        Polynomial.X := rfl
    have h2 : (![Polynomial.X, Polynomial.X, Polynomial.X] : Fin 3 → Polynomial ℚ) 2 =
        Polynomial.X := rfl
    rw [h0, h1, h2]
    ring
  refine ⟨htd, ?_, ?_⟩
  · rw [hdiag]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    · rw [Polynomial.natDegree_C]; omega
  · rw [hdiag, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, Polynomial.coeff_C_of_ne_zero (by decide), add_zero]

theorem hasDegDiagLead_lin3Shift (a b c e δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (lin3Shift a b c e δ₁ δ₂ δ₃) 1 (a + b + c) :=
  hasDegDiagLead_lin3 a b c (e + a * δ₁ + b * δ₂ + c * δ₃)

/-!
## Step Polynomials $D_{\text{step}}, N_{\text{step}}, U_{\text{step}}$ and Positivity
-/

/-- Scalar evaluation of $D_{\text{step}}(m_1, m_2, m_3) =
3 (A + C)(A + m_3)(A - 1 + m_3)(A - 2 + C)$ at $(x_1, x_2, x_3) \in \mathbb{Q}^3$, where
$n = x_1 + x_2 + x_3$, $A = 2n + 3$, $C = n + 1$. -/
def stepDVal (x₁ x₂ x₃ : ℚ) : ℚ :=
  3 * (3 * x₁ + 3 * x₂ + 3 * x₃ + 4) * (2 * x₁ + 2 * x₂ + 3 * x₃ + 3) *
    (2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2)

theorem stepDVal_def (x₁ x₂ x₃ : ℚ) :
    stepDVal x₁ x₂ x₃ =
      3 * (3 * x₁ + 3 * x₂ + 3 * x₃ + 4) * (2 * x₁ + 2 * x₂ + 3 * x₃ + 3) *
        (2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) := by rfl

/-- Scalar evaluation of $N_{\text{step}}(m_1, m_2, m_3) = -2 B (B - 1)(A - 2)$ at
$(x_1, x_2, x_3) \in \mathbb{Q}^3$, where $A = 2(x_1 + x_2 + x_3) + 3$ and
$B = 2x_1 + 3x_2 + 3x_3 + 3$. -/
def stepNVal (x₁ x₂ x₃ : ℚ) : ℚ :=
  -2 * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) * (2 * x₁ + 3 * x₂ + 3 * x₃ + 2) *
    (2 * x₁ + 2 * x₂ + 2 * x₃ + 1)

theorem stepNVal_def (x₁ x₂ x₃ : ℚ) :
    stepNVal x₁ x₂ x₃ =
      -2 * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) * (2 * x₁ + 3 * x₂ + 3 * x₃ + 2) *
        (2 * x₁ + 2 * x₂ + 2 * x₃ + 1) := by rfl

/-- Scalar evaluation of $U_{\text{step}}(m_1, m_2, m_3)$ at $(x_1, x_2, x_3) \in \mathbb{Q}^3$. -/
def stepUVal (x₁ x₂ x₃ : ℚ) : ℚ :=
  3 * (2 * x₁ + 3 * x₂ + 4 * x₃ + 3) * (4 * x₁ + 5 * x₂ + 6 * x₃ + 6) *
    (2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) -
  2 * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) * (x₁ + 2 * x₂ + 3 * x₃ + 2) *
    ((2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) +
      (2 * x₁ + 3 * x₂ + 3 * x₃ + 2) * (x₁ + x₂ + x₃ + 1))

theorem stepUVal_def (x₁ x₂ x₃ : ℚ) :
    stepUVal x₁ x₂ x₃ =
      3 * (2 * x₁ + 3 * x₂ + 4 * x₃ + 3) * (4 * x₁ + 5 * x₂ + 6 * x₃ + 6) *
        (2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) -
      2 * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) * (x₁ + 2 * x₂ + 3 * x₃ + 2) *
        ((2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) +
          (2 * x₁ + 3 * x₂ + 3 * x₃ + 2) * (x₁ + x₂ + x₃ + 1)) := by rfl

theorem stepDVal_pos {x₁ x₂ x₃ : ℚ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) :
    0 < stepDVal x₁ x₂ x₃ := by
  unfold stepDVal
  positivity

theorem stepUVal_pos {x₁ x₂ x₃ : ℚ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) :
    0 < stepUVal x₁ x₂ x₃ := by
  have hdecomp :
      stepUVal x₁ x₂ x₃ =
        ((2 * x₁ + 3 * x₂ + 4 * x₃ + 3) * (8 * x₁ + 7 * x₂ + 6 * x₃ + 10) +
          4 * x₃ * (x₁ + 2 * x₂ + 3 * x₃ + 2)) *
          (2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) +
        2 * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) * (x₁ + 2 * x₂ + 3 * x₃ + 2) *
          (4 * x₁ ^ 2 + 7 * x₁ * x₂ + 10 * x₁ * x₃ + 6 * x₁ + 3 * x₂ ^ 2 + 9 * x₂ * x₃ +
            5 * x₂ + 6 * x₃ ^ 2 + 7 * x₃ + 2) := by
    unfold stepUVal
    ring
  rw [hdecomp]
  positivity

/-- Shifted polynomial $D_{\text{step}}(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ of
degree 4 in `MvPolynomial (Fin 3) ℚ`. -/
noncomputable def stepDPoly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  C 3 * lin3Shift 3 3 3 4 δ₁ δ₂ δ₃ * lin3Shift 2 2 3 3 δ₁ δ₂ δ₃ *
    lin3Shift 2 2 3 2 δ₁ δ₂ δ₃ * lin3Shift 3 3 3 2 δ₁ δ₂ δ₃

/-- Shifted polynomial $N_{\text{step}}(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ of
degree 3 in `MvPolynomial (Fin 3) ℚ`. -/
noncomputable def stepNPoly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  C (-2) * lin3Shift 2 3 3 3 δ₁ δ₂ δ₃ * lin3Shift 2 3 3 2 δ₁ δ₂ δ₃ *
    lin3Shift 2 2 2 1 δ₁ δ₂ δ₃

/-- Shifted polynomial $U_{\text{step}}(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ of
degree 4 in `MvPolynomial (Fin 3) ℚ`. -/
noncomputable def stepUPoly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  C 3 * lin3Shift 2 3 4 3 δ₁ δ₂ δ₃ * lin3Shift 4 5 6 6 δ₁ δ₂ δ₃ *
    lin3Shift 2 2 3 2 δ₁ δ₂ δ₃ * lin3Shift 3 3 3 2 δ₁ δ₂ δ₃ -
  C 2 * lin3Shift 2 3 3 3 δ₁ δ₂ δ₃ * lin3Shift 1 2 3 2 δ₁ δ₂ δ₃ *
    (lin3Shift 2 2 3 2 δ₁ δ₂ δ₃ * lin3Shift 3 3 3 2 δ₁ δ₂ δ₃ +
      lin3Shift 2 3 3 2 δ₁ δ₂ δ₃ * lin3Shift 1 1 1 1 δ₁ δ₂ δ₃)

theorem aeval_stepDPoly (δ₁ δ₂ δ₃ x₁ x₂ x₃ : ℚ) :
    aeval ![x₁, x₂, x₃] (stepDPoly δ₁ δ₂ δ₃) = stepDVal (x₁ + δ₁) (x₂ + δ₂) (x₃ + δ₃) := by
  unfold stepDPoly stepDVal
  simp only [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_lin3Shift]

theorem aeval_stepNPoly (δ₁ δ₂ δ₃ x₁ x₂ x₃ : ℚ) :
    aeval ![x₁, x₂, x₃] (stepNPoly δ₁ δ₂ δ₃) = stepNVal (x₁ + δ₁) (x₂ + δ₂) (x₃ + δ₃) := by
  unfold stepNPoly stepNVal
  simp only [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_lin3Shift]

theorem aeval_stepUPoly (δ₁ δ₂ δ₃ x₁ x₂ x₃ : ℚ) :
    aeval ![x₁, x₂, x₃] (stepUPoly δ₁ δ₂ δ₃) = stepUVal (x₁ + δ₁) (x₂ + δ₂) (x₃ + δ₃) := by
  unfold stepUPoly stepUVal
  simp only [map_sub, map_add, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_lin3Shift]
  ring

theorem hasDegDiagLead_stepDPoly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (stepDPoly δ₁ δ₂ δ₃) 4 11907 := by
  unfold stepDPoly
  have h :=
    ((((hasDegDiagLead_C 3).mul (hasDegDiagLead_lin3Shift 3 3 3 4 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 2 2 3 3 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 2 2 3 2 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 3 3 3 2 δ₁ δ₂ δ₃)
  convert h using 1; norm_num

theorem hasDegDiagLead_stepNPoly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (stepNPoly δ₁ δ₂ δ₃) 3 (-768) := by
  unfold stepNPoly
  have h :=
    (((hasDegDiagLead_C (-2)).mul (hasDegDiagLead_lin3Shift 2 3 3 3 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 2 3 3 2 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 2 2 2 1 δ₁ δ₂ δ₃)
  convert h using 1; norm_num

theorem hasDegDiagLead_stepUPoly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (stepUPoly δ₁ δ₂ δ₃) 4 17163 := by
  unfold stepUPoly
  have h1 :=
    ((((hasDegDiagLead_C 3).mul (hasDegDiagLead_lin3Shift 2 3 4 3 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 4 5 6 6 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 2 2 3 2 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 3 3 3 2 δ₁ δ₂ δ₃)
  have h2a :=
    (hasDegDiagLead_lin3Shift 2 2 3 2 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 3 3 3 2 δ₁ δ₂ δ₃)
  have h2b :=
    (hasDegDiagLead_lin3Shift 2 3 3 2 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃)
  have h2 :=
    (((hasDegDiagLead_C 2).mul (hasDegDiagLead_lin3Shift 2 3 3 3 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 1 2 3 2 δ₁ δ₂ δ₃)).mul
      (h2a.add h2b)
  have h := h1.sub h2
  convert h using 1; norm_num

/-!
## First Recurrence (Coordinate $m_1$, Exact Degree 11)
-/

/-- First inhomogeneous hypergeometric term:
$$I_1(m_1, m_2, m_3) :=
  \frac{(2m_1 + 3m_2 + 4m_3 + 2)!}{(m_1 + 2m_2 + 3m_3 + 2)!\, m_1!\, m_2!\, m_3!}.$$ -/
def geode3Inhom1 (m₁ m₂ m₃ : ℕ) : ℚ :=
  (((2 * m₁ + 3 * m₂ + 4 * m₃ + 2).factorial : ℕ) : ℚ) /
    ((((m₁ + 2 * m₂ + 3 * m₃ + 2).factorial : ℕ) : ℚ) *
      ((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))

theorem geode3Inhom1_def (m₁ m₂ m₃ : ℕ) :
    geode3Inhom1 m₁ m₂ m₃ =
      (((2 * m₁ + 3 * m₂ + 4 * m₃ + 2).factorial : ℕ) : ℚ) /
        ((((m₁ + 2 * m₂ + 3 * m₃ + 2).factorial : ℕ) : ℚ) *
          ((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) := by
  rfl

theorem choose_B_m3_eq_geode3Inhom1 (m₁ m₂ m₃ : ℕ) :
    ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) *
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
      ((((2 * m₁ + 3 * m₂ + 4 * m₃ + 2).choose (m₁ + m₂ + m₃ + 1) : ℕ) : ℚ)) =
    ((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) * geode3Inhom1 m₁ m₂ m₃ := by
  have hch :=
    Nat.add_choose_mul_factorial_mul_factorial (m₁ + 2 * m₂ + 3 * m₃ + 1) (m₁ + m₂ + m₃ + 1)
  have hsum :
      m₁ + 2 * m₂ + 3 * m₃ + 1 + (m₁ + m₂ + m₃ + 1) = 2 * m₁ + 3 * m₂ + 4 * m₃ + 2 := by omega
  rw [hsum] at hch
  have hchQ :
      ((((2 * m₁ + 3 * m₂ + 4 * m₃ + 2).choose (m₁ + m₂ + m₃ + 1) : ℕ) : ℚ)) *
        (((m₁ + 2 * m₂ + 3 * m₃ + 1).factorial : ℕ) : ℚ) *
        (((m₁ + m₂ + m₃ + 1).factorial : ℕ) : ℚ) =
      (((2 * m₁ + 3 * m₂ + 4 * m₃ + 2).factorial : ℕ) : ℚ) := by
    exact_mod_cast hch
  rw [geode3Inhom1_def, Nat.factorial_succ (m₁ + 2 * m₂ + 3 * m₃ + 1)]
  rw [Nat.factorial_succ (m₁ + m₂ + m₃)] at hchQ
  have hf1 : (((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hf2 : (((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hf3 : (((m₁ + 2 * m₂ + 3 * m₃ + 1 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hf4 : (((m₁ + 2 * m₂ + 3 * m₃ + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hmf :
      (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) ≠ 0 := by
    positivity
  rw [← hchQ]
  push_cast
  field_simp
  ring

/-- Universal $\Delta = (2, 2, 1, 0)$ identity connecting $G(m_1, m_2, m_3)$ to
$m_1 S(2(m_1 + m_2 + m_3) + 1, 2m_1 + 3m_2 + 3m_3 + 1, m_1 + m_2 + m_3, m_3)$ and
$I_1(m_1, m_2, m_3)$ for all $m_1, m_2, m_3 \in \mathbb{N}$ (including $m_1 = 0$). -/
theorem geode3_step_2210_raw (m₁ m₂ m₃ : ℕ) :
    (((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * stepDVal m₁ m₂ m₃) * geode3 m₁ m₂ m₃ =
      (((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * stepNVal m₁ m₂ m₃) *
        (((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
          (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
          (((m₁ : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
              (m₁ + m₂ + m₃) m₃)) +
      stepUVal m₁ m₂ m₃ * geode3Inhom1 m₁ m₂ m₃ := by
  have h2210 :=
    geode3AuxSum_step_2210 (2 * (m₁ + m₂ + m₃) + 3) (2 * m₁ + 3 * m₂ + 3 * m₃ + 3)
      (m₁ + m₂ + m₃ + 1) m₃ (by omega) (by omega) (by omega) (by omega)
  have hA1 : 2 * (m₁ + m₂ + m₃) + 3 - 1 + m₃ = 2 * m₁ + 2 * m₂ + 3 * m₃ + 2 := by omega
  have hA2 : 2 * (m₁ + m₂ + m₃) + 3 - 2 + (m₁ + m₂ + m₃ + 1) =
      3 * m₁ + 3 * m₂ + 3 * m₃ + 2 := by omega
  have hA2' : 2 * (m₁ + m₂ + m₃) + 3 - 2 = 2 * (m₁ + m₂ + m₃) + 1 := by omega
  have hB1 : 2 * m₁ + 3 * m₂ + 3 * m₃ + 3 - 1 = 2 * m₁ + 3 * m₂ + 3 * m₃ + 2 := by omega
  have hB2 : 2 * m₁ + 3 * m₂ + 3 * m₃ + 3 - 2 = 2 * m₁ + 3 * m₂ + 3 * m₃ + 1 := by omega
  have hC1 : m₁ + m₂ + m₃ + 1 - 1 = m₁ + m₂ + m₃ := by omega
  have hBm1 : 2 * m₁ + 3 * m₂ + 3 * m₃ + 2 + m₃ = 2 * m₁ + 3 * m₂ + 4 * m₃ + 2 := by omega
  rw [hA1, hA2, hA2', hB1, hB2, hC1, hBm1] at h2210
  have hD :
      3 * ((2 * (m₁ + m₂ + m₃) + 3 + (m₁ + m₂ + m₃ + 1) : ℕ) : ℚ) *
          ((2 * (m₁ + m₂ + m₃) + 3 + m₃ : ℕ) : ℚ) *
          ((2 * m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) *
          ((3 * m₁ + 3 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) =
        stepDVal m₁ m₂ m₃ := by
    unfold stepDVal; push_cast; ring
  have hN :
      -2 * ((2 * m₁ + 3 * m₂ + 3 * m₃ + 3 : ℕ) : ℚ) *
          ((2 * m₁ + 3 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) *
          ((2 * (m₁ + m₂ + m₃) + 1 : ℕ) : ℚ) =
        stepNVal m₁ m₂ m₃ := by
    unfold stepNVal; push_cast; ring
  have hU :
      3 * ((2 * m₁ + 3 * m₂ + 3 * m₃ + 3 + m₃ : ℕ) : ℚ) *
          ((2 * (m₁ + m₂ + m₃) + 3 + (2 * m₁ + 3 * m₂ + 3 * m₃ + 3) + m₃ : ℕ) : ℚ) *
          ((2 * m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) *
          ((3 * m₁ + 3 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) -
        2 * ((2 * m₁ + 3 * m₂ + 3 * m₃ + 3 : ℕ) : ℚ) *
          (((2 * m₁ + 3 * m₂ + 3 * m₃ + 3 + m₃ : ℕ) : ℚ) - ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ)) *
          (((2 * m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) * ((3 * m₁ + 3 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) +
            ((2 * m₁ + 3 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) * ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ)) =
        stepUVal m₁ m₂ m₃ := by
    unfold stepUVal; push_cast; ring
  have hm1_eq :
      ((2 * (m₁ + m₂ + m₃) + 3 + (m₁ + m₂ + m₃ + 1) : ℕ) : ℚ) -
          ((2 * m₁ + 3 * m₂ + 3 * m₃ + 3 : ℕ) : ℚ) - 1 =
        ((m₁ : ℕ) : ℚ) := by
    push_cast; ring
  have hsub_eq :
      ((2 * m₁ + 3 * m₂ + 3 * m₃ + 3 + m₃ : ℕ) : ℚ) - ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) =
        ((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) := by
    push_cast; ring
  rw [hD, hN, hU, hm1_eq, hsub_eq] at h2210
  have hpos : ((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  rw [geode3_eq_closedForm, geode3ClosedForm_def]
  have hch := choose_B_m3_eq_geode3Inhom1 m₁ m₂ m₃
  linear_combination
    (((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) *
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)))) *
      h2210 +
    stepUVal m₁ m₂ m₃ * hch

/-- **First-order inhomogeneous shift recurrence in $m_1$**:
For $m_1 \ge 1$,
$$(m_1 + m_2 + m_3 + 1) D_{\text{step}}(m) G(m_1, m_2, m_3) =
  (m_1 + m_2 + m_3 + 1)(m_1 + m_2 + m_3) N_{\text{step}}(m) G(m_1 - 1, m_2, m_3) +
  U_{\text{step}}(m) I_1(m_1, m_2, m_3).$$ -/
theorem geode3_inhom_step_m1 (m₁ m₂ m₃ : ℕ) (hm₁ : 1 ≤ m₁) :
    (((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * stepDVal m₁ m₂ m₃) * geode3 m₁ m₂ m₃ =
      (((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * ((m₁ + m₂ + m₃ : ℕ) : ℚ) * stepNVal m₁ m₂ m₃) *
        geode3 (m₁ - 1) m₂ m₃ +
      stepUVal m₁ m₂ m₃ * geode3Inhom1 m₁ m₂ m₃ := by
  rw [geode3_step_2210_raw]
  congr 1
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0) with ⟨k, rfl⟩
  rw [Nat.succ_sub_one, geode3_eq_closedForm, geode3ClosedForm_def]
  have h1 : k + 1 + m₂ + m₃ = k + m₂ + m₃ + 1 := by omega
  have h2 : 2 * (k + m₂ + m₃) + 3 = 2 * (k + 1 + m₂ + m₃) + 1 := by omega
  have h3 : 2 * k + 3 * m₂ + 3 * m₃ + 3 = 2 * (k + 1) + 3 * m₂ + 3 * m₃ + 1 := by omega
  rw [h2, h3, h1, Nat.factorial_succ (k + m₂ + m₃), Nat.factorial_succ k]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Hypergeometric shift ratio for `geode3Inhom1` under $m_1 \to m_1 - 1$:
$$(m_1 + 2m_2 + 3m_3 + 2)\, m_1\, I_1(m_1, m_2, m_3) =
  (2m_1 + 3m_2 + 4m_3 + 2)(2m_1 + 3m_2 + 4m_3 + 1)\, I_1(m_1 - 1, m_2, m_3).$$ -/
theorem geode3Inhom1_shift (m₁ m₂ m₃ : ℕ) (hm₁ : 1 ≤ m₁) :
    (((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) * ((m₁ : ℕ) : ℚ)) * geode3Inhom1 m₁ m₂ m₃ =
      (((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) * ((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 : ℕ) : ℚ)) *
        geode3Inhom1 (m₁ - 1) m₂ m₃ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0) with ⟨k, rfl⟩
  rw [Nat.succ_sub_one, geode3Inhom1_def, geode3Inhom1_def]
  have h1 : 2 * (k + 1) + 3 * m₂ + 4 * m₃ + 2 = (2 * k + 3 * m₂ + 4 * m₃ + 2) + 1 + 1 := by omega
  have h2 : (k + 1) + 2 * m₂ + 3 * m₃ + 2 = (k + 2 * m₂ + 3 * m₃ + 2) + 1 := by omega
  have h3 : 2 * (k + 1) + 3 * m₂ + 4 * m₃ + 1 = (2 * k + 3 * m₂ + 4 * m₃ + 2) + 1 := by omega
  rw [h1, h2, h3, Nat.factorial_succ ((2 * k + 3 * m₂ + 4 * m₃ + 2) + 1),
    Nat.factorial_succ (2 * k + 3 * m₂ + 4 * m₃ + 2),
    Nat.factorial_succ (k + 2 * m₂ + 3 * m₃ + 2), Nat.factorial_succ k]
  have hmf :
      ((((k + 2 * m₂ + 3 * m₃ + 2).factorial : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) *
        ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) ≠ 0 := by positivity
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hd1 : ((k + 2 * m₂ + 3 * m₃ + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Shifted degree-5 polynomial $D_1(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ for the
$m_1$-recurrence. -/
noncomputable def thm2D1Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  lin3Shift 1 1 1 1 δ₁ δ₂ δ₃ * stepDPoly δ₁ δ₂ δ₃

/-- Shifted degree-5 polynomial $N_1(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ for the
$m_1$-recurrence. -/
noncomputable def thm2N1Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  lin3Shift 1 1 1 1 δ₁ δ₂ δ₃ * lin3Shift 1 1 1 0 δ₁ δ₂ δ₃ * stepNPoly δ₁ δ₂ δ₃

/-- Degree-2 numerator polynomial $P_1(X_0, X_1, X_2)$ of the $I_1$ shift ratio. -/
noncomputable def thm2P1Poly : MvPolynomial (Fin 3) ℚ :=
  lin3 2 3 4 2 * lin3 2 3 4 1

/-- Degree-2 denominator polynomial $Q_1(X_0, X_1, X_2)$ of the $I_1$ shift ratio. -/
noncomputable def thm2Q1Poly : MvPolynomial (Fin 3) ℚ :=
  lin3 1 2 3 2 * lin3 1 0 0 0

/-- Common denominator polynomial of $R_1(m_1, m_2, m_3)$ and $R_2(m_1, m_2, m_3)$ of total
degree `11` (`Cgeode.tex:146-148, 156`). -/
noncomputable def thm2DenM1 : MvPolynomial (Fin 3) ℚ :=
  thm2D1Poly 0 0 0 * stepUPoly (-1) 0 0 * thm2Q1Poly

/-- Numerator polynomial of $R_1(m_1, m_2, m_3)$ of total degree `11`
(`Cgeode.tex:146-148, 156`). -/
noncomputable def thm2Num1M1 : MvPolynomial (Fin 3) ℚ :=
  thm2N1Poly 0 0 0 * stepUPoly (-1) 0 0 * thm2Q1Poly +
    stepUPoly 0 0 0 * thm2D1Poly (-1) 0 0 * thm2P1Poly

/-- Numerator polynomial of $R_2(m_1, m_2, m_3)$ of total degree `11`
(`Cgeode.tex:146-148, 156`). -/
noncomputable def thm2Num2M1 : MvPolynomial (Fin 3) ℚ :=
  -(stepUPoly 0 0 0 * thm2N1Poly (-1) 0 0 * thm2P1Poly)

theorem hasDegDiagLead_thm2D1Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (thm2D1Poly δ₁ δ₂ δ₃) 5 35721 := by
  unfold thm2D1Poly
  have h := (hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃).mul (hasDegDiagLead_stepDPoly δ₁ δ₂ δ₃)
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2N1Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (thm2N1Poly δ₁ δ₂ δ₃) 5 (-6912) := by
  unfold thm2N1Poly
  have h :=
    ((hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 1 1 1 0 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_stepNPoly δ₁ δ₂ δ₃)
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2P1Poly : HasDegDiagLead thm2P1Poly 2 81 := by
  unfold thm2P1Poly
  have h := (hasDegDiagLead_lin3 2 3 4 2).mul (hasDegDiagLead_lin3 2 3 4 1)
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2Q1Poly : HasDegDiagLead thm2Q1Poly 2 6 := by
  unfold thm2Q1Poly
  have h := (hasDegDiagLead_lin3 1 2 3 2).mul (hasDegDiagLead_lin3 1 0 0 0)
  convert h using 1; norm_num

/-- The denominator polynomial `thm2DenM1` of $R_1, R_2$ has exact total degree `11`
(`Cgeode.tex:148`). -/
theorem totalDegree_thm2DenM1 : thm2DenM1.totalDegree = 11 := by
  have h : HasDegDiagLead thm2DenM1 11 3678477138 := by
    unfold thm2DenM1
    have h0 :=
      ((hasDegDiagLead_thm2D1Poly 0 0 0).mul (hasDegDiagLead_stepUPoly (-1) 0 0)).mul
        hasDegDiagLead_thm2Q1Poly
    convert h0 using 1; norm_num
  exact h.totalDegree_eq (by norm_num)

/-- The numerator polynomial `thm2Num1M1` of $R_1$ has exact total degree `11`
(`Cgeode.tex:148`). -/
theorem totalDegree_thm2Num1M1 : thm2Num1M1.totalDegree = 11 := by
  have h : HasDegDiagLead thm2Num1M1 11 48947657427 := by
    unfold thm2Num1M1
    have h1 :=
      ((hasDegDiagLead_thm2N1Poly 0 0 0).mul (hasDegDiagLead_stepUPoly (-1) 0 0)).mul
        hasDegDiagLead_thm2Q1Poly
    have h2 :=
      ((hasDegDiagLead_stepUPoly 0 0 0).mul (hasDegDiagLead_thm2D1Poly (-1) 0 0)).mul
        hasDegDiagLead_thm2P1Poly
    have h0 := h1.add h2
    convert h0 using 1; norm_num
  exact h.totalDegree_eq (by norm_num)

/-- The numerator polynomial `thm2Num2M1` of $R_2$ has exact total degree `11`
(`Cgeode.tex:148`). -/
theorem totalDegree_thm2Num2M1 : thm2Num2M1.totalDegree = 11 := by
  have h : HasDegDiagLead thm2Num2M1 11 9609083136 := by
    unfold thm2Num2M1
    have h0 :=
      (((hasDegDiagLead_stepUPoly 0 0 0).mul (hasDegDiagLead_thm2N1Poly (-1) 0 0)).mul
        hasDegDiagLead_thm2P1Poly).neg
    convert h0 using 1; norm_num
  exact h.totalDegree_eq (by norm_num)

/-- Strict positivity of the denominator `thm2DenM1` for all $m_1 \ge 2$ and $m_2, m_3 \ge 0$. -/
theorem aeval_thm2DenM1_pos (m₁ m₂ m₃ : ℕ) (hm₁ : 2 ≤ m₁) :
    0 < aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM1 := by
  unfold thm2DenM1 thm2D1Poly thm2Q1Poly
  simp only [map_mul, aeval_lin3Shift, aeval_lin3, aeval_stepDPoly, aeval_stepUPoly, add_zero]
  have hD : 0 < stepDVal m₁ m₂ m₃ := stepDVal_pos (by positivity) (by positivity) (by positivity)
  have hm1_1 : (0 : ℚ) ≤ (m₁ : ℚ) + -1 := by
    have : (2 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hm₁
    linarith
  have hU : 0 < stepUVal ((m₁ : ℚ) + -1) m₂ m₃ :=
    stepUVal_pos hm1_1 (by positivity) (by positivity)
  have hm1_pos : (0 : ℚ) < (m₁ : ℚ) := by
    have : (2 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hm₁
    linarith
  positivity

/-- Pure second-order recurrence for $G(m_1, m_2, m_3)$ in $m_1$ (`Cgeode.tex:146-148, 156`):
for all $m_1 \ge 2$ and $m_2, m_3 \in \mathbb{N}$,
$$G(m_1, m_2, m_3) = R_1(m_1, m_2, m_3) G(m_1 - 1, m_2, m_3) +
  R_2(m_1, m_2, m_3) G(m_1 - 2, m_2, m_3),$$
where $R_1 = \text{thm2Num1M1} / \text{thm2DenM1}$ and
$R_2 = \text{thm2Num2M1} / \text{thm2DenM1}$ have numerator and denominator degrees
equal to `11`. -/
theorem theorem2_recurrence_m1 (m₁ m₂ m₃ : ℕ) (hm₁ : 2 ≤ m₁) :
    geode3 m₁ m₂ m₃ =
      (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2Num1M1 /
        aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM1) * geode3 (m₁ - 1) m₂ m₃ +
      (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2Num2M1 /
        aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM1) * geode3 (m₁ - 2) m₂ m₃ := by
  have hden_pos := aeval_thm2DenM1_pos m₁ m₂ m₃ hm₁
  have hden_ne : aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM1 ≠ 0 := ne_of_gt hden_pos
  have hstep1 := geode3_inhom_step_m1 m₁ m₂ m₃ (by omega)
  have hstep2 := geode3_inhom_step_m1 (m₁ - 1) m₂ m₃ (by omega)
  have hsub2 : m₁ - 1 - 1 = m₁ - 2 := by omega
  rw [hsub2] at hstep2
  have hshift := geode3Inhom1_shift m₁ m₂ m₃ (by omega)
  have hm1_cast : (((m₁ - 1 : ℕ) : ℚ)) = (m₁ : ℚ) + -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m₁)]; push_cast; ring
  have hsum1 : (((m₁ - 1 + m₂ + m₃ + 1 : ℕ) : ℚ)) = (m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) := by
    have : m₁ - 1 + m₂ + m₃ + 1 = m₁ + m₂ + m₃ := by omega
    rw [this]; push_cast; ring
  have hsum2 : (((m₁ - 1 + m₂ + m₃ : ℕ) : ℚ)) = (m₁ : ℚ) + -1 + (m₂ : ℚ) + (m₃ : ℚ) := by
    have : m₁ - 1 + m₂ + m₃ = m₁ + m₂ + m₃ - 1 := by omega
    rw [this, Nat.cast_sub (by omega : 1 ≤ m₁ + m₂ + m₃)]; push_cast; ring
  rw [hm1_cast, hsum1, hsum2] at hstep2
  push_cast at hstep1 hshift
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]
  unfold thm2DenM1 thm2Num1M1 thm2Num2M1 thm2D1Poly thm2N1Poly thm2P1Poly thm2Q1Poly
  simp only [map_add, map_neg, map_mul, aeval_lin3Shift, aeval_lin3, aeval_stepDPoly,
    aeval_stepNPoly, aeval_stepUPoly, add_zero]
  linear_combination
    (stepUVal ((m₁ : ℚ) + -1) (m₂ : ℚ) (m₃ : ℚ) *
      ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 2) * (m₁ : ℚ)) * hstep1 -
    (stepUVal (m₁ : ℚ) (m₂ : ℚ) (m₃ : ℚ) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1)) * hstep2 +
    (stepUVal (m₁ : ℚ) (m₂ : ℚ) (m₃ : ℚ) *
      stepUVal ((m₁ : ℚ) + -1) (m₂ : ℚ) (m₃ : ℚ)) * hshift

end Papers.arxiv_2508_10245

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Rooney, "Winning Probabilities of
   Balanced and Nontransitive n-tuples of Dice", arXiv:2505.21950,
   https://arxiv.org/abs/2505.21950. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.NontransitiveDice.KomisarskiBound
public import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Order.Field

/-!
# Rational Bounds and Trigonometric Optimal Parameters for Balanced Nontransitive Dice

This module formalizes the trigonometric optimal parameters and rational parameter-existence bounds
from Section 3 and
Section 4.2 of Joshua E. Rooney, *Winning Probabilities
of Balanced and Nontransitive $n$-tuples of Dice* (`arXiv:2505.21950v1`).

## Main declarations

- `Papers.arxiv_2505_21950.rooneyHalfIndex`: the half-index $k = \lfloor (n - 1) / 2 \rfloor$.
- `Papers.arxiv_2505_21950.rooneyParityExp`: the parity exponent $\beta \in \{1, 2\}$, equal to
  $1$ if $n$ is even and $2$ if $n$ is odd.
- `Papers.arxiv_2505_21950.rooneyAngle`: the fundamental angle $\alpha = \pi / (n + 2)$.
- `Papers.arxiv_2505_21950.rooneyPi`: the upper-bound constant
  $\pi_n = 1 - \frac{1}{4 \cos^2(\pi / (n + 2))}$, identified with
  `ProbabilityTheory.komisarskiBound` via `rooneyPi_eq_komisarskiBound`.
- `Papers.arxiv_2505_21950.rooneyOptParam`: Komisarski's trigonometric parameter
  $p_j^* = \frac{\sin((j + 2)\alpha)}{\sin((j + 1)\alpha) \cdot 2 \cos \alpha}$.
- `Papers.arxiv_2505_21950.rooneyLowerTerms`, `Papers.arxiv_2505_21950.rooneyUpperTerms`,
  `Papers.arxiv_2505_21950.rooneyLowerMax`, `Papers.arxiv_2505_21950.rooneyUpperMin`: the finite
  sets of lower-bound and upper-bound expressions and their extrema $L(x_2, \dots, x_k)$ and
  $U(x_2, \dots, x_k)$.
- `Papers.arxiv_2505_21950.RooneyProbIneqs`,
  `Papers.arxiv_2505_21950.rooneyProbIneqs_iff`: the $k$-inequality probability system
  and its characterization $L(x) \le p \le U(x)$.
- `Papers.arxiv_2505_21950.rooneyLowerMax_rooneyOptParam_lt_half`:
  $L(p_2^*, \dots, p_k^*) < 1 / 2$ for $3 \le n$.
- `Papers.arxiv_2505_21950.rooneyUpperMin_rooneyOptParam_eq_rooneyPi`:
  $U(p_2^*, \dots, p_k^*) = \pi_n$ for $3 \le n$.
- `Papers.arxiv_2505_21950.exists_rat_rooneyProbIneqs`: rational approximation existence
  for $3 \le n$ and $p \in (1/2, \pi_n)$.

## Source correspondence

- `\label{Pi_nDef}`: `Papers.arxiv_2505_21950.rooneyPi`, `rooneyPi_eq_komisarskiBound`,
  `rooneyPi_three`, `rooneyPi_four`.
- `\label{probIneqs}`: `Papers.arxiv_2505_21950.RooneyProbIneqs`,
  `rooneyProbIneqs_iff`.
- `\label{L(*)<1/2}`: `Papers.arxiv_2505_21950.rooneyLowerMax_rooneyOptParam_lt_half`.
- `\label{U(*)=Pi_n}`: `Papers.arxiv_2505_21950.rooneyUpperMin_rooneyOptParam_eq_rooneyPi`.
- `\label{RationalExistenceLem}`: `Papers.arxiv_2505_21950.exists_rat_rooneyProbIneqs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_21950

open PaperLib

/-! ### Definitions and Basic API -/

/-- The half-index $k = \lfloor (n - 1) / 2 \rfloor$ governing the number of auxiliary
parameters in Rooney's construction. -/
def rooneyHalfIndex (n : ℕ) : ℕ := (n - 1) / 2

/-- Unfolding formula for `rooneyHalfIndex`. -/
lemma rooneyHalfIndex_def (n : ℕ) : rooneyHalfIndex n = (n - 1) / 2 := rfl

@[simp, grind =]
lemma rooneyHalfIndex_three : rooneyHalfIndex 3 = 1 := rfl

@[simp, grind =]
lemma rooneyHalfIndex_four : rooneyHalfIndex 4 = 1 := rfl

/-- Characterization of when the auxiliary parameter range $\{2, \dots, k\}$ is nonempty. -/
lemma two_le_rooneyHalfIndex_iff {n : ℕ} : 2 ≤ rooneyHalfIndex n ↔ 5 ≤ n := by
  rw [rooneyHalfIndex_def]
  omega

/-- For $n \le 4$, the auxiliary parameter index set $\{2, \dots, k\}$ is empty. -/
theorem ico_two_rooneyHalfIndex_eq_empty_of_le_four {n : ℕ} (hn : n ≤ 4) :
    Finset.Icc 2 (rooneyHalfIndex n) = ∅ := by
  rw [Finset.Icc_eq_empty_iff, rooneyHalfIndex_def]
  omega

/-- The parity exponent $\beta$, equal to $1$ when $n$ is even and $2$ when $n$ is odd. -/
def rooneyParityExp (n : ℕ) : ℕ := if Even n then 1 else 2

/-- Unfolding formula for `rooneyParityExp`. -/
lemma rooneyParityExp_def (n : ℕ) : rooneyParityExp n = if Even n then 1 else 2 := rfl

@[simp, grind =]
lemma rooneyParityExp_of_even {n : ℕ} (hn : Even n) : rooneyParityExp n = 1 := by
  simp [rooneyParityExp, hn]

@[simp, grind =]
lemma rooneyParityExp_of_odd {n : ℕ} (hn : Odd n) : rooneyParityExp n = 2 := by
  simp [rooneyParityExp, Nat.not_even_iff_odd.mpr hn]

/-- The fundamental angle $\alpha = \pi / (n + 2)$ appearing in the optimal winning-probability
bound for $n$-tuples of dice. -/
noncomputable def rooneyAngle (n : ℕ) : ℝ := Real.pi / ((n : ℝ) + 2)

/-- Unfolding formula for `rooneyAngle`. -/
lemma rooneyAngle_def (n : ℕ) : rooneyAngle n = Real.pi / ((n : ℝ) + 2) := rfl

@[simp]
lemma rooneyAngle_pos (n : ℕ) : 0 < rooneyAngle n := by
  rw [rooneyAngle_def]
  positivity

/-- The least upper bound $\pi_n = 1 - \frac{1}{4 \cos^2(\pi / (n + 2))}$ on the winning
probability of a balanced and nontransitive $n$-tuple of dice. -/
noncomputable def rooneyPi (n : ℕ) : ℝ := 1 - 1 / (4 * Real.cos (rooneyAngle n) ^ 2)

/-- Unfolding formula for `rooneyPi`. -/
lemma rooneyPi_def (n : ℕ) : rooneyPi n = 1 - 1 / (4 * Real.cos (rooneyAngle n) ^ 2) := rfl

/-- Identification of `rooneyPi` with `ProbabilityTheory.komisarskiBound`. -/
theorem rooneyPi_eq_komisarskiBound (n : ℕ) :
    rooneyPi n = ProbabilityTheory.komisarskiBound n :=
  rfl

/-- At $n = 3$, $\pi_3 = \frac{-1 + \sqrt{5}}{2}$. -/
@[simp, grind =]
theorem rooneyPi_three : rooneyPi 3 = (-1 + Real.sqrt 5) / 2 :=
  ProbabilityTheory.komisarskiBound_three

/-- At $n = 4$, $\pi_4 = 2 / 3$. -/
@[simp, grind =]
theorem rooneyPi_four : rooneyPi 4 = 2 / 3 :=
  ProbabilityTheory.komisarskiBound_four

/-- At $n = 1$, $\pi_1 = 0$. -/
@[simp, grind =]
theorem rooneyPi_one : rooneyPi 1 = 0 :=
  ProbabilityTheory.komisarskiBound_one

/-- Komisarski's optimal trigonometric parameter
$p_j^* = \frac{\sin((j + 2)\alpha)}{\sin((j + 1)\alpha) \cdot 2 \cos \alpha}$
where $\alpha = \pi / (n + 2)$. -/
noncomputable def rooneyOptParam (n j : ℕ) : ℝ :=
  Real.sin (((j : ℝ) + 2) * rooneyAngle n) /
    (Real.sin (((j : ℝ) + 1) * rooneyAngle n) * (2 * Real.cos (rooneyAngle n)))

/-- Unfolding formula for `rooneyOptParam`. -/
lemma rooneyOptParam_def (n j : ℕ) :
    rooneyOptParam n j =
      Real.sin (((j : ℝ) + 2) * rooneyAngle n) /
        (Real.sin (((j : ℝ) + 1) * rooneyAngle n) * (2 * Real.cos (rooneyAngle n))) := rfl

/-- The finite set of lower-bound expressions in $L(x_2, \dots, x_k)$:
$\frac{x_2}{1 + x_2}$, $\frac{\beta}{2}(1 - x_k)^\beta$, and $(1 - x_j) x_{j+1}$ for
$2 \le j \le k - 1$. -/
noncomputable def rooneyLowerTerms (n : ℕ) (x : ℕ → ℝ) : Finset ℝ :=
  insert (x 2 / (1 + x 2))
    (insert (((rooneyParityExp n : ℝ) / 2) * (1 - x (rooneyHalfIndex n)) ^ rooneyParityExp n)
      ((Finset.Icc 2 (rooneyHalfIndex n - 1)).image (fun j ↦ (1 - x j) * x (j + 1))))

/-- Unfolding formula for `rooneyLowerTerms`. -/
lemma rooneyLowerTerms_def (n : ℕ) (x : ℕ → ℝ) :
    rooneyLowerTerms n x =
      insert (x 2 / (1 + x 2))
        (insert (((rooneyParityExp n : ℝ) / 2) * (1 - x (rooneyHalfIndex n)) ^ rooneyParityExp n)
          ((Finset.Icc 2 (rooneyHalfIndex n - 1)).image
            (fun j ↦ (1 - x j) * x (j + 1)))) := rfl

@[simp]
lemma rooneyLowerTerms_nonempty (n : ℕ) (x : ℕ → ℝ) : (rooneyLowerTerms n x).Nonempty :=
  Finset.insert_nonempty _ _

/-- The finite set of upper-bound expressions in $U(x_2, \dots, x_k)$:
$\frac{1}{2 - x_2}$, $1 - \frac{\beta}{2} x_k^\beta$, and $1 - x_j + x_j x_{j+1}$ for
$2 \le j \le k - 1$. -/
noncomputable def rooneyUpperTerms (n : ℕ) (x : ℕ → ℝ) : Finset ℝ :=
  insert (1 / (2 - x 2))
    (insert (1 - ((rooneyParityExp n : ℝ) / 2) * x (rooneyHalfIndex n) ^ rooneyParityExp n)
      ((Finset.Icc 2 (rooneyHalfIndex n - 1)).image (fun j ↦ 1 - x j + x j * x (j + 1))))

/-- Unfolding formula for `rooneyUpperTerms`. -/
lemma rooneyUpperTerms_def (n : ℕ) (x : ℕ → ℝ) :
    rooneyUpperTerms n x =
      insert (1 / (2 - x 2))
        (insert (1 - ((rooneyParityExp n : ℝ) / 2) * x (rooneyHalfIndex n) ^ rooneyParityExp n)
          ((Finset.Icc 2 (rooneyHalfIndex n - 1)).image
            (fun j ↦ 1 - x j + x j * x (j + 1)))) := rfl

@[simp]
lemma rooneyUpperTerms_nonempty (n : ℕ) (x : ℕ → ℝ) : (rooneyUpperTerms n x).Nonempty :=
  Finset.insert_nonempty _ _

/-- The maximum $L(x_2, \dots, x_k)$ of the lower-bound expressions `rooneyLowerTerms n x`. -/
noncomputable def rooneyLowerMax (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (rooneyLowerTerms n x).max' (rooneyLowerTerms_nonempty n x)

/-- Unfolding formula for `rooneyLowerMax`. -/
lemma rooneyLowerMax_def (n : ℕ) (x : ℕ → ℝ) :
    rooneyLowerMax n x = (rooneyLowerTerms n x).max' (rooneyLowerTerms_nonempty n x) := rfl

/-- The minimum $U(x_2, \dots, x_k)$ of the upper-bound expressions `rooneyUpperTerms n x`. -/
noncomputable def rooneyUpperMin (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (rooneyUpperTerms n x).min' (rooneyUpperTerms_nonempty n x)

/-- Unfolding formula for `rooneyUpperMin`. -/
lemma rooneyUpperMin_def (n : ℕ) (x : ℕ → ℝ) :
    rooneyUpperMin n x = (rooneyUpperTerms n x).min' (rooneyUpperTerms_nonempty n x) := rfl

/-- System of $k$ two-sided probability inequalities relating a target winning probability $p$
to auxiliary parameters $x_2, \dots, x_k$, where $k = \lfloor (n - 1) / 2 \rfloor$ and
$\beta \in \{1, 2\}$ is the parity exponent of $n$. -/
def RooneyProbIneqs (n : ℕ) (p : ℝ) (x : ℕ → ℝ) : Prop :=
  (x 2 / (1 + x 2) ≤ p ∧ p ≤ 1 / (2 - x 2)) ∧
    (∀ j ∈ Finset.Icc 2 (rooneyHalfIndex n - 1),
      (1 - x j) * x (j + 1) ≤ p ∧ p ≤ 1 - x j + x j * x (j + 1)) ∧
    (((rooneyParityExp n : ℝ) / 2) * (1 - x (rooneyHalfIndex n)) ^ rooneyParityExp n ≤ p ∧
      p ≤ 1 - ((rooneyParityExp n : ℝ) / 2) * x (rooneyHalfIndex n) ^ rooneyParityExp n)

/-- Unfolding characterization of `RooneyProbIneqs`. -/
lemma rooneyProbIneqs_def (n : ℕ) (p : ℝ) (x : ℕ → ℝ) :
    RooneyProbIneqs n p x ↔
      (x 2 / (1 + x 2) ≤ p ∧ p ≤ 1 / (2 - x 2)) ∧
        (∀ j ∈ Finset.Icc 2 (rooneyHalfIndex n - 1),
          (1 - x j) * x (j + 1) ≤ p ∧ p ≤ 1 - x j + x j * x (j + 1)) ∧
        (((rooneyParityExp n : ℝ) / 2) * (1 - x (rooneyHalfIndex n)) ^ rooneyParityExp n ≤ p ∧
          p ≤ 1 - ((rooneyParityExp n : ℝ) / 2) * x (rooneyHalfIndex n) ^ rooneyParityExp n) :=
  Iff.rfl

/-- Equivalence between `RooneyProbIneqs n p x` and the extremal sandwich
$L(x_2, \dots, x_k) \le p \le U(x_2, \dots, x_k)$. -/
@[simp, grind =]
theorem rooneyProbIneqs_iff {n : ℕ} {p : ℝ} {x : ℕ → ℝ} :
    RooneyProbIneqs n p x ↔ rooneyLowerMax n x ≤ p ∧ p ≤ rooneyUpperMin n x := by
  classical
  rw [rooneyProbIneqs_def, rooneyLowerMax_def, rooneyUpperMin_def,
    Finset.max'_le_iff, Finset.le_min'_iff, rooneyLowerTerms_def, rooneyUpperTerms_def]
  simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, forall_and]
  tauto

/-! ### Trigonometric Identities and Optimal Parameter Bounds -/

private lemma sin_add_two_mul_add_sin_mul (x : ℝ) (j : ℝ) :
    Real.sin ((j + 2) * x) + Real.sin (j * x) =
      Real.sin ((j + 1) * x) * (2 * Real.cos x) := by
  have h1 : (j + 2) * x = (j + 1) * x + x := by ring
  have h2 : j * x = (j + 1) * x - x := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma sin_mul_sin_eq_half_cos_sub_cos (a b : ℝ) :
    Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
  have h1 := Real.cos_sub a b
  have h2 := Real.cos_add a b
  linarith

private lemma rooneyAngle_le_pi_div_five {n : ℕ} (hn : 3 ≤ n) :
    rooneyAngle n ≤ Real.pi / 5 := by
  rw [rooneyAngle_def]
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  have hn' : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  linarith

private lemma rooneyAngle_lt_pi_div_two {n : ℕ} (hn : 3 ≤ n) :
    rooneyAngle n < Real.pi / 2 := by
  linarith [rooneyAngle_le_pi_div_five hn, Real.pi_pos]

/-- Positivity of $\cos(\pi / (n + 2))$ for $n \ge 3$. -/
lemma cos_rooneyAngle_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.cos (rooneyAngle n) := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [rooneyAngle_pos n, Real.pi_pos], rooneyAngle_lt_pi_div_two hn⟩

private lemma cos_rooneyAngle_lt_one {n : ℕ} :
    Real.cos (rooneyAngle n) < 1 := by
  have h0 : (0 : ℝ) < rooneyAngle n := rooneyAngle_pos n
  have hle : rooneyAngle n ≤ Real.pi := by
    rw [rooneyAngle_def]
    exact div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle h0
  simpa using hlt

private lemma half_lt_cos_rooneyAngle_sq {n : ℕ} (hn : 3 ≤ n) :
    (1 / 2 : ℝ) < Real.cos (rooneyAngle n) ^ 2 := by
  have hle : rooneyAngle n ≤ Real.pi / 5 := rooneyAngle_le_pi_div_five hn
  have hcos : Real.cos (Real.pi / 5) ≤ Real.cos (rooneyAngle n) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (rooneyAngle_pos n).le (by linarith [Real.pi_pos]) hle
  have hc5_pos : 0 < Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    positivity
  have hsq : Real.cos (Real.pi / 5) ^ 2 ≤ Real.cos (rooneyAngle n) ^ 2 :=
    pow_le_pow_left₀ hc5_pos.le hcos 2
  have hc5_sq : (1 / 2 : ℝ) < Real.cos (Real.pi / 5) ^ 2 := by
    rw [Real.cos_pi_div_five]
    have hsqrt2 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact hc5_sq.trans_le hsq

private lemma sin_mul_rooneyAngle_pos {n m : ℕ} (hm0 : 1 ≤ m) (hmn : m ≤ n + 1) :
    0 < Real.sin ((m : ℝ) * rooneyAngle n) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
    exact mul_pos hm_pos (rooneyAngle_pos n)
  · rw [rooneyAngle_def, mul_div_left_comm]
    have hlt : (m : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : m < n + 2 := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]

private lemma one_sub_rooneyOptParam {n j : ℕ} (hn : 3 ≤ n) (hj : j ≤ n) :
    1 - rooneyOptParam n j =
      Real.sin ((j : ℝ) * rooneyAngle n) /
        (Real.sin (((j : ℝ) + 1) * rooneyAngle n) * (2 * Real.cos (rooneyAngle n))) := by
  have hs_pos : 0 < Real.sin (((j : ℝ) + 1) * rooneyAngle n) := by
    have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact sin_mul_rooneyAngle_pos (by omega) (by omega)
  have hc_pos : 0 < Real.cos (rooneyAngle n) := cos_rooneyAngle_pos hn
  have hden_ne :
      Real.sin (((j : ℝ) + 1) * rooneyAngle n) * (2 * Real.cos (rooneyAngle n)) ≠ 0 := by
    positivity
  rw [rooneyOptParam_def, one_sub_div hden_ne]
  congr 1
  linarith [sin_add_two_mul_add_sin_mul (rooneyAngle n) (j : ℝ)]

/-- For $n \ge 3$ and $1 \le j \le n - 1$, Komisarski's parameter $p_j^*$ lies strictly in
$(0, 1)$. -/
theorem rooneyOptParam_mem_Ioo_of_three_le {n j : ℕ} (hn : 3 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) : rooneyOptParam n j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc_pos : 0 < Real.cos (rooneyAngle n) := cos_rooneyAngle_pos hn
  have hs1_pos : 0 < Real.sin (((j : ℝ) + 1) * rooneyAngle n) := by
    have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact sin_mul_rooneyAngle_pos (by omega) (by omega)
  have hs2_pos : 0 < Real.sin (((j : ℝ) + 2) * rooneyAngle n) := by
    have hcast : ((j : ℝ) + 2) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact sin_mul_rooneyAngle_pos (by omega) (by omega)
  have hs0_pos : 0 < Real.sin ((j : ℝ) * rooneyAngle n) :=
    sin_mul_rooneyAngle_pos hj1 (by omega)
  refine ⟨?_, ?_⟩
  · rw [rooneyOptParam_def]
    positivity
  · have hsub : 0 < 1 - rooneyOptParam n j := by
      rw [one_sub_rooneyOptParam hn (by omega)]
      positivity
    linarith

/-- For $n \ge 5$ and $j \in \{2, \dots, k\}$ where $k = \lfloor (n - 1) / 2 \rfloor$,
Komisarski's parameter $p_j^*$ lies strictly in $(0, 1)$. -/
theorem rooneyOptParam_mem_Ioo {n j : ℕ} (hn : 5 ≤ n)
    (hj : j ∈ Finset.Icc 2 (rooneyHalfIndex n)) : rooneyOptParam n j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Finset.mem_Icc, rooneyHalfIndex_def] at hj
  exact rooneyOptParam_mem_Ioo_of_three_le (by omega) (by omega) (by omega)

private lemma rooneyOptParam_halfIndex_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    rooneyOptParam n (rooneyHalfIndex n) = 1 / (2 * Real.cos (rooneyAngle n) ^ 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hk : rooneyHalfIndex (m + m) = m - 1 := by
    rw [rooneyHalfIndex_def]
    omega
  rw [hk, rooneyOptParam_def]
  have htop_arg : (((m - 1 : ℕ) : ℝ) + 2) * rooneyAngle (m + m) = Real.pi / 2 := by
    rw [rooneyAngle_def]
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hm_cast, Nat.cast_add]
    have hden : (m : ℝ) + (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by ring
    rw [hden]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hbot_arg :
      (((m - 1 : ℕ) : ℝ) + 1) * rooneyAngle (m + m) = Real.pi / 2 - rooneyAngle (m + m) := by
    linarith [htop_arg]
  rw [htop_arg, hbot_arg, Real.sin_pi_div_two, Real.sin_pi_div_two_sub]
  ring

private lemma rooneyOptParam_halfIndex_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    rooneyOptParam n (rooneyHalfIndex n) = 1 / (2 * Real.cos (rooneyAngle n)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hk : rooneyHalfIndex (2 * m + 1) = m := by
    rw [rooneyHalfIndex_def]
    omega
  rw [hk, rooneyOptParam_def]
  have hsum :
      (((m : ℝ) + 2) * rooneyAngle (2 * m + 1)) + (((m : ℝ) + 1) * rooneyAngle (2 * m + 1)) =
        Real.pi := by
    rw [rooneyAngle_def]
    push_cast
    have hden : 2 * (m : ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring
  have htop :
      Real.sin (((m : ℝ) + 2) * rooneyAngle (2 * m + 1)) =
        Real.sin (((m : ℝ) + 1) * rooneyAngle (2 * m + 1)) := by
    have hsub :
        ((m : ℝ) + 2) * rooneyAngle (2 * m + 1) =
          Real.pi - ((m : ℝ) + 1) * rooneyAngle (2 * m + 1) := by linarith
    rw [hsub, Real.sin_pi_sub]
  have hs_pos : 0 < Real.sin (((m : ℝ) + 1) * rooneyAngle (2 * m + 1)) := by
    have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact sin_mul_rooneyAngle_pos (by omega) (by omega)
  rw [htop]
  have hs_ne : Real.sin (((m : ℝ) + 1) * rooneyAngle (2 * m + 1)) ≠ 0 := hs_pos.ne'
  field_simp

/-- For $n \ge 3$, the maximum $L(p_2^*, \dots, p_k^*)$ of the lower-bound expressions evaluated
at Komisarski's parameters is strictly less than $1 / 2$. -/
theorem rooneyLowerMax_rooneyOptParam_lt_half {n : ℕ} (hn : 3 ≤ n) :
    rooneyLowerMax n (rooneyOptParam n) < 1 / 2 := by
  classical
  rw [rooneyLowerMax_def, Finset.max'_lt_iff, rooneyLowerTerms_def]
  simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨?_, ?_, ?_⟩
  · have hp2 : rooneyOptParam n 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      rooneyOptParam_mem_Ioo_of_three_le (by omega) (by omega) (by omega)
    rw [div_lt_iff₀ (by linarith [hp2.1])]
    linarith [hp2.2]
  · rcases Nat.even_or_odd n with heven | hodd
    · rw [rooneyParityExp_of_even heven]
      push_cast
      have hpk : rooneyOptParam n (rooneyHalfIndex n) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hk1 : 1 ≤ rooneyHalfIndex n := by rw [rooneyHalfIndex_def]; omega
        have hkn : rooneyHalfIndex n ≤ n - 1 := by rw [rooneyHalfIndex_def]; omega
        exact rooneyOptParam_mem_Ioo_of_three_le hn hk1 hkn
      linarith [hpk.1, hpk.2]
    · rw [rooneyParityExp_of_odd hodd]
      push_cast
      rw [rooneyOptParam_halfIndex_of_odd hn hodd]
      have hc_pos : 0 < Real.cos (rooneyAngle n) := cos_rooneyAngle_pos hn
      have hc_lt_one : Real.cos (rooneyAngle n) < 1 := cos_rooneyAngle_lt_one
      have hnonneg : 0 ≤ 1 - 1 / (2 * Real.cos (rooneyAngle n)) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        have hsq := half_lt_cos_rooneyAngle_sq hn
        nlinarith
      have hsqrt2_lt : 1 - 1 / (2 * Real.cos (rooneyAngle n)) < 1 / Real.sqrt 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
        have hsqrt2_lt_two : Real.sqrt 2 < 2 := by nlinarith
        have h1 : (2 - Real.sqrt 2) * Real.cos (rooneyAngle n) < 2 - Real.sqrt 2 :=
          mul_lt_of_lt_one_right (by linarith) hc_lt_one
        have h2 : (2 - Real.sqrt 2) * Real.cos (rooneyAngle n) < 1 := by
          have : 2 - Real.sqrt 2 < 1 := by
            have : (1 : ℝ) < Real.sqrt 2 := by nlinarith
            linarith
          linarith
        rw [sub_lt_iff_lt_add]
        have hinv : 1 - 1 / Real.sqrt 2 = (2 - Real.sqrt 2) / 2 := by
          field_simp
          nlinarith
        have : (2 - Real.sqrt 2) / 2 < 1 / (2 * Real.cos (rooneyAngle n)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      have hsq : (1 - 1 / (2 * Real.cos (rooneyAngle n))) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
        pow_lt_pow_left₀ hsqrt2_lt hnonneg (by norm_num)
      have hrhs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_le : j ≤ n := by
      rw [rooneyHalfIndex_def] at hj
      omega
    rw [one_sub_rooneyOptParam hn hj_le, rooneyOptParam_def]
    set α := rooneyAngle n
    have hα_pos : 0 < α := rooneyAngle_pos n
    have hc_pos : 0 < Real.cos α := cos_rooneyAngle_pos hn
    have hs1_pos : 0 < Real.sin (((j : ℝ) + 1) * α) := by
      have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact sin_mul_rooneyAngle_pos (by omega) (by rw [rooneyHalfIndex_def] at hj; omega)
    have hs2_pos : 0 < Real.sin (((j : ℝ) + 2) * α) := by
      have hcast : ((j : ℝ) + 2) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact sin_mul_rooneyAngle_pos (by omega) (by rw [rooneyHalfIndex_def] at hj; omega)
    have hs0_pos : 0 < Real.sin ((j : ℝ) * α) :=
      sin_mul_rooneyAngle_pos (by omega) (by rw [rooneyHalfIndex_def] at hj; omega)
    have hs3_pos : 0 < Real.sin ((((j + 1 : ℕ) : ℝ) + 2) * α) := by
      have hcast : (((j + 1 : ℕ) : ℝ) + 2) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact sin_mul_rooneyAngle_pos (by omega) (by rw [rooneyHalfIndex_def] at hj; omega)
    have hcast1 : (((j + 1 : ℕ) : ℝ) + 1) * α = ((j : ℝ) + 2) * α := by push_cast; ring
    have hcast2 : (((j + 1 : ℕ) : ℝ) + 2) * α = ((j : ℝ) + 3) * α := by push_cast; ring
    rw [hcast1, hcast2]
    rw [hcast2] at hs3_pos
    have hprod_eq :
        (Real.sin ((j : ℝ) * α) / (Real.sin (((j : ℝ) + 1) * α) * (2 * Real.cos α))) *
            (Real.sin (((j : ℝ) + 3) * α) / (Real.sin (((j : ℝ) + 2) * α) * (2 * Real.cos α))) =
          (1 / 2) * (1 / (2 * Real.cos α ^ 2)) *
            ((Real.sin ((j : ℝ) * α) * Real.sin (((j : ℝ) + 3) * α)) /
              (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 2) * α))) := by
      ring
    rw [hprod_eq]
    have hcos_sq : 1 / (2 * Real.cos α ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [half_lt_cos_rooneyAngle_sq hn]
    have hsin_ratio_pos :
        0 < (Real.sin ((j : ℝ) * α) * Real.sin (((j : ℝ) + 3) * α)) /
              (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 2) * α)) := by
      positivity
    have hsin_ratio_lt_one :
        (Real.sin ((j : ℝ) * α) * Real.sin (((j : ℝ) + 3) * α)) /
            (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 2) * α)) < 1 := by
      rw [div_lt_one (by positivity)]
      rw [sin_mul_sin_eq_half_cos_sub_cos ((j : ℝ) * α) (((j : ℝ) + 3) * α),
        sin_mul_sin_eq_half_cos_sub_cos (((j : ℝ) + 1) * α) (((j : ℝ) + 2) * α)]
      have hd1 : (j : ℝ) * α - ((j : ℝ) + 3) * α = -(3 * α) := by ring
      have hs1 : (j : ℝ) * α + ((j : ℝ) + 3) * α = (2 * (j : ℝ) + 3) * α := by ring
      have hd2 : ((j : ℝ) + 1) * α - ((j : ℝ) + 2) * α = -α := by ring
      have hs2 : ((j : ℝ) + 1) * α + ((j : ℝ) + 2) * α = (2 * (j : ℝ) + 3) * α := by ring
      rw [hd1, hs1, hd2, hs2, Real.cos_neg, Real.cos_neg]
      have h3α_le_pi : 3 * α ≤ Real.pi := by
        rw [show α = rooneyAngle n from rfl, rooneyAngle_def, mul_div_left_comm]
        have hle1 : (3 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : 3 ≤ n + 2 := by omega
          exact_mod_cast this
        nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (3 * α) < Real.cos α :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hα_pos.le h3α_le_pi (by linarith)
      linarith
    nlinarith

/-- For $n \ge 3$, the minimum $U(p_2^*, \dots, p_k^*)$ of the upper-bound expressions evaluated
at Komisarski's parameters equals $\pi_n$. -/
theorem rooneyUpperMin_rooneyOptParam_eq_rooneyPi {n : ℕ} (hn : 3 ≤ n) :
    rooneyUpperMin n (rooneyOptParam n) = rooneyPi n := by
  classical
  rw [rooneyUpperMin_def]
  suffices hall : ∀ y ∈ rooneyUpperTerms n (rooneyOptParam n), y = rooneyPi n by
    apply le_antisymm
    · obtain ⟨y, hy⟩ := rooneyUpperTerms_nonempty n (rooneyOptParam n)
      exact (Finset.min'_le _ y hy).trans (hall y hy).le
    · exact (Finset.le_min'_iff _ _).mpr fun y hy ↦ (hall y hy).ge
  rw [rooneyUpperTerms_def]
  simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  set α := rooneyAngle n
  have hc_pos : 0 < Real.cos α := cos_rooneyAngle_pos hn
  have hc_ne : Real.cos α ≠ 0 := hc_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [rooneyOptParam_def, rooneyPi_def]
    push_cast
    rw [show rooneyAngle n = α from rfl] at *
    have hs1_pos : 0 < Real.sin α := by
      have : α = (1 : ℕ) * rooneyAngle n := by simp [α]
      rw [this]
      exact sin_mul_rooneyAngle_pos (by omega) (by omega)
    have hs3_pos : 0 < Real.sin ((2 + 1) * α) := by
      have : (2 + 1 : ℝ) * α = (3 : ℕ) * rooneyAngle n := by push_cast; ring
      rw [this]
      exact sin_mul_rooneyAngle_pos (by omega) (by omega)
    have hs3_eq : Real.sin ((2 + 1) * α) = Real.sin α * (4 * Real.cos α ^ 2 - 1) := by
      have harg : (2 + 1) * α = 3 * α := by ring
      rw [harg, Real.sin_three_mul]
      have hcs := Real.sin_sq_add_cos_sq α
      nlinarith
    have hs4_eq :
        Real.sin ((2 + 2) * α) =
          4 * Real.sin α * Real.cos α * (2 * Real.cos α ^ 2 - 1) := by
      have harg : (2 + 2) * α = 2 * (2 * α) := by ring
      rw [harg, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
      ring
    have h4c2 : 4 * Real.cos α ^ 2 - 1 ≠ 0 := by
      have := half_lt_cos_rooneyAngle_sq hn
      linarith
    have hs1_ne : Real.sin α ≠ 0 := hs1_pos.ne'
    rw [hs3_eq, hs4_eq]
    set c := Real.cos α
    set s := Real.sin α
    have hc_ne' : c ≠ 0 := hc_ne
    have hs1_ne' : s ≠ 0 := hs1_ne
    have h4c2' : 4 * c ^ 2 - 1 ≠ 0 := h4c2
    field_simp
    have hden_eq : 2 ^ 2 * (4 * c ^ 2 - 1) - 4 * (2 * c ^ 2 - 1) = 2 * 4 * c ^ 2 := by ring
    rw [hden_eq, div_self (by positivity)]
  · rcases Nat.even_or_odd n with heven | hodd
    · rw [rooneyParityExp_of_even heven, rooneyOptParam_halfIndex_of_even hn heven, rooneyPi_def]
      push_cast
      ring
    · rw [rooneyParityExp_of_odd hodd, rooneyOptParam_halfIndex_of_odd hn hodd, rooneyPi_def]
      push_cast
      ring
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1_le : j + 1 ≤ n := by
      rw [rooneyHalfIndex_def] at hj
      omega
    have hrewrite :
        1 - rooneyOptParam n j + rooneyOptParam n j * rooneyOptParam n (j + 1) =
          1 - rooneyOptParam n j * (1 - rooneyOptParam n (j + 1)) := by
      ring
    rw [hrewrite, one_sub_rooneyOptParam hn hj1_le, rooneyOptParam_def, rooneyPi_def]
    have hs1_pos : 0 < Real.sin (((j : ℝ) + 1) * α) := by
      have hcast : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact sin_mul_rooneyAngle_pos (by omega) (by rw [rooneyHalfIndex_def] at hj; omega)
    have hs2_pos : 0 < Real.sin (((j : ℝ) + 2) * α) := by
      have hcast : ((j : ℝ) + 2) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact sin_mul_rooneyAngle_pos (by omega) (by rw [rooneyHalfIndex_def] at hj; omega)
    have hcast1 : ((j + 1 : ℕ) : ℝ) * α = ((j : ℝ) + 1) * α := by push_cast; ring
    have hcast2 : (((j + 1 : ℕ) : ℝ) + 1) * α = ((j : ℝ) + 2) * α := by push_cast; ring
    rw [show rooneyAngle n = α from rfl] at *
    rw [hcast1, hcast2]
    set s1 := Real.sin (((j : ℝ) + 1) * α)
    set s2 := Real.sin (((j : ℝ) + 2) * α)
    have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
    have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
    field_simp
    ring

/-! ### Rational Parameter Approximation -/

/-- For every integer $n \ge 3$ and real $p \in (1/2, \pi_n)$, there exist rationals
$q : \mathbb{N} \to \mathbb{Q}$ with $q_j \in (0, 1)$ for $1 \le j \le n - 1$ (in particular,
$q_2, \dots, q_k \in (0, 1)$ for $k = \lfloor (n - 1) / 2 \rfloor$, as well as $q_1, q_2 \in (0, 1)$
when $n \in \{3, 4\}$) satisfying all $k$ two-sided probability inequalities of
`RooneyProbIneqs n p`. -/
theorem exists_rat_rooneyProbIneqs {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp_low : (1 / 2 : ℝ) < p) (hp_high : p < rooneyPi n) :
    ∃ q : ℕ → ℚ,
      (∀ j ∈ Finset.Icc 1 (n - 1), q j ∈ Set.Ioo (0 : ℚ) 1) ∧
        RooneyProbIneqs n p (fun j ↦ (q j : ℝ)) := by
  classical
  set k := rooneyHalfIndex n
  set xstar : ℕ → ℝ := rooneyOptParam n
  have hL_lt : rooneyLowerMax n xstar < p :=
    (rooneyLowerMax_rooneyOptParam_lt_half hn).trans hp_low
  have hU_gt : p < rooneyUpperMin n xstar := by
    rw [rooneyUpperMin_rooneyOptParam_eq_rooneyPi hn]
    exact hp_high
  have hxstar_mem : ∀ j ∈ Finset.Icc 1 (n - 1), xstar j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact rooneyOptParam_mem_Ioo_of_three_le hn hj.1 hj.2
  have h2_mem : 2 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1x2_ne : 1 + xstar 2 ≠ 0 := by
    have hx2 := hxstar_mem 2 h2_mem
    linarith [hx2.1]
  have h2x2_ne : 2 - xstar 2 ≠ 0 := by
    have hx2 := hxstar_mem 2 h2_mem
    linarith [hx2.2]
  have hcont_low1 : ContinuousAt (fun y : ℕ → ℝ ↦ y 2 / (1 + y 2)) xstar :=
    (continuous_apply 2).continuousAt.div
      (continuous_const.add (continuous_apply 2)).continuousAt h1x2_ne
  have hcont_high1 : ContinuousAt (fun y : ℕ → ℝ ↦ (1 : ℝ) / (2 - y 2)) xstar :=
    continuousAt_const.div
      (continuous_const.sub (continuous_apply 2)).continuousAt h2x2_ne
  have hcont_low_last :
      ContinuousAt
        (fun y : ℕ → ℝ ↦ ((rooneyParityExp n : ℝ) / 2) * (1 - y k) ^ rooneyParityExp n) xstar :=
    (continuous_const.mul ((continuous_const.sub (continuous_apply k)).pow _)).continuousAt
  have hcont_high_last :
      ContinuousAt
        (fun y : ℕ → ℝ ↦ 1 - ((rooneyParityExp n : ℝ) / 2) * y k ^ rooneyParityExp n) xstar :=
    (continuous_const.sub (continuous_const.mul ((continuous_apply k).pow _))).continuousAt
  have hcont_low_mid :
      ∀ j, ContinuousAt (fun y : ℕ → ℝ ↦ (1 - y j) * y (j + 1)) xstar := fun j ↦
    ((continuous_const.sub (continuous_apply j)).mul (continuous_apply (j + 1))).continuousAt
  have hcont_high_mid :
      ∀ j, ContinuousAt (fun y : ℕ → ℝ ↦ 1 - y j + y j * y (j + 1)) xstar := fun j ↦
    ((continuous_const.sub (continuous_apply j)).add
      ((continuous_apply j).mul (continuous_apply (j + 1)))).continuousAt
  have hL_terms := (Finset.max'_lt_iff _ _).mp hL_lt
  have hU_terms := (Finset.lt_min'_iff _ _).mp hU_gt
  have hlow1_lt : xstar 2 / (1 + xstar 2) < p := by
    apply hL_terms
    rw [rooneyLowerTerms_def]
    exact Finset.mem_insert_self _ _
  have hlow_last_lt :
      ((rooneyParityExp n : ℝ) / 2) * (1 - xstar k) ^ rooneyParityExp n < p := by
    apply hL_terms
    rw [rooneyLowerTerms_def]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hlow_mid_lt :
      ∀ j ∈ Finset.Icc 2 (k - 1), (1 - xstar j) * xstar (j + 1) < p := by
    intro j hj
    apply hL_terms
    rw [rooneyLowerTerms_def]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
  have hhigh1_gt : p < 1 / (2 - xstar 2) := by
    apply hU_terms
    rw [rooneyUpperTerms_def]
    exact Finset.mem_insert_self _ _
  have hhigh_last_gt :
      p < 1 - ((rooneyParityExp n : ℝ) / 2) * xstar k ^ rooneyParityExp n := by
    apply hU_terms
    rw [rooneyUpperTerms_def]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hhigh_mid_gt :
      ∀ j ∈ Finset.Icc 2 (k - 1), p < 1 - xstar j + xstar j * xstar (j + 1) := by
    intro j hj
    apply hU_terms
    rw [rooneyUpperTerms_def]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
  have hnhds : {y : ℕ → ℝ | RooneyProbIneqs n p y} ∈ nhds xstar := by
    have evL1 : ∀ᶠ y in nhds xstar, y 2 / (1 + y 2) < p :=
      hcont_low1.eventually (gt_mem_nhds hlow1_lt)
    have evU1 : ∀ᶠ y in nhds xstar, p < 1 / (2 - y 2) :=
      hcont_high1.eventually (lt_mem_nhds hhigh1_gt)
    have evLk :
        ∀ᶠ y in nhds xstar,
          ((rooneyParityExp n : ℝ) / 2) * (1 - y k) ^ rooneyParityExp n < p :=
      hcont_low_last.eventually (gt_mem_nhds hlow_last_lt)
    have evUk :
        ∀ᶠ y in nhds xstar,
          p < 1 - ((rooneyParityExp n : ℝ) / 2) * y k ^ rooneyParityExp n :=
      hcont_high_last.eventually (lt_mem_nhds hhigh_last_gt)
    have evMid :
        ∀ᶠ y in nhds xstar,
          ∀ j ∈ Finset.Icc 2 (k - 1),
            (1 - y j) * y (j + 1) < p ∧ p < 1 - y j + y j * y (j + 1) := by
      rw [Filter.eventually_all_finset]
      intro j hj
      exact ((hcont_low_mid j).eventually (gt_mem_nhds (hlow_mid_lt j hj))).and
        ((hcont_high_mid j).eventually (lt_mem_nhds (hhigh_mid_gt j hj)))
    filter_upwards [evL1, evU1, evLk, evUk, evMid] with y hyL1 hyU1 hyLk hyUk hyMid
    rw [rooneyProbIneqs_def]
    exact ⟨⟨hyL1.le, hyU1.le⟩, fun j hj ↦ ⟨(hyMid j hj).1.le, (hyMid j hj).2.le⟩,
      ⟨hyLk.le, hyUk.le⟩⟩
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht_nhds, ht_sub⟩ := hnhds
  have hrat :
      ∀ i, ∃ qi : ℚ,
        (qi : ℝ) ∈ t i ∧ (i ∈ Finset.Icc 1 (n - 1) → qi ∈ Set.Ioo (0 : ℚ) 1) := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 (n - 1)
    · have hmem : t i ∩ Set.Ioo (0 : ℝ) 1 ∈ nhds (xstar i) :=
        Filter.inter_mem (ht_nhds i) (isOpen_Ioo.mem_nhds (hxstar_mem i hi))
      obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmem
      obtain ⟨qi, hqi⟩ := exists_rat_btwn (hab.1.trans hab.2)
      have hqi_mem := hsub ⟨hqi.1, hqi.2⟩
      refine ⟨qi, hqi_mem.1, fun _ ↦ ?_⟩
      exact ⟨by exact_mod_cast hqi_mem.2.1, by exact_mod_cast hqi_mem.2.2⟩
    · obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht_nhds i)
      obtain ⟨qi, hqi⟩ := exists_rat_btwn (hab.1.trans hab.2)
      exact ⟨qi, hsub ⟨hqi.1, hqi.2⟩, fun h ↦ absurd h hi⟩
  choose q hq_t hq_Ioo using hrat
  refine ⟨q, fun j hj ↦ hq_Ioo j hj, ?_⟩
  have hmem_pi : (fun j ↦ (q j : ℝ)) ∈ (I : Set ℕ).pi t := fun i _ ↦ hq_t i
  exact ht_sub hmem_pi

end Papers.arxiv_2505_21950
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor A. Byzov, Igor A. Pushkarev,
   "Explicit construction of infinite families of strongly regular digraphs with parameters
   $((v+(2^{n+1}-4)t)2^{n-1}, k+(2^n-2)t, t, \lambda, t)$", arXiv:2509.25425,
   https://arxiv.org/abs/2509.25425, DOI: https://doi.org/10.17223/20710410/69/7. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25425.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Infinite Parameter Families, Explicit Witness, and Sharpness Counterexample

This module specializes the recursive strongly regular digraph construction of Byzov and Pushkarev
(`arXiv:2509.25425`) to the $(2(t + \lambda), t + \lambda, t, \lambda, t)$ parameter series,
verifies all eleven discovered parameter families, constructs an explicit infinite family of proper
directed strongly regular graphs starting from the $6$-vertex base digraph, and gives a negative
sharpness witness showing that blockiness and degree conditions (`Matrix.HasConstRowSum`) alone
do not suffice for step-two compatibility.

## Main declarations

* `Papers.arxiv_2509_25425.vSeq_two_mul_add`, `Papers.arxiv_2509_25425.kSeq_add`,
  `Papers.arxiv_2509_25425.dsrgSeq_two_mul_add_isProperDSRGWith`: closed-form parameter
  formulas and proper DSRG preservation for initial parameters
  $(2(t + \lambda), t + \lambda, t, \lambda, t)$.
* `Papers.arxiv_2509_25425.Table1Family`, `Papers.arxiv_2509_25425.table1Families`,
  `Papers.arxiv_2509_25425.table1Families_spec`,
  `Papers.arxiv_2509_25425.dsrgSeq_table1_isProperDSRGWith`,
  `Papers.arxiv_2509_25425.table1_family1_params` –
  `Papers.arxiv_2509_25425.table1_family11_params`: complete specification and closed-form
  verification of all eleven discovered infinite families.
* `Papers.arxiv_2509_25425.family1B₁`, `Papers.arxiv_2509_25425.family1B₁_def`,
  `Papers.arxiv_2509_25425.family1B₁_apply`, `Papers.arxiv_2509_25425.family1C₁`,
  `Papers.arxiv_2509_25425.family1C₁_def`, `Papers.arxiv_2509_25425.family1C₁_apply`,
  `Papers.arxiv_2509_25425.family1_isStep2Compatible`,
  `Papers.arxiv_2509_25425.family1_dsrgSeq_isProperDSRGWith`,
  `Papers.arxiv_2509_25425.exists_properDSRG_family1`,
  `Papers.arxiv_2509_25425.family1_step2_isProperDSRGWith`: explicit constructive infinite
  family of proper $\mathrm{dsrg}(2^n(2^{n+1} - 1), 2^{n+1} - 1, 2, 1, 2)$ digraphs for all
  $n \ge 1$ (with step-two member $\mathrm{dsrg}(28, 7, 2, 1, 2)$).
* `Papers.arxiv_2509_25425.sharpnessBadB₁`, `Papers.arxiv_2509_25425.sharpnessBadB₁_def`,
  `Papers.arxiv_2509_25425.sharpnessBadB₁_apply`,
  `Papers.arxiv_2509_25425.sharpnessBadB₁_rowBlock_and_sums`,
  `Papers.arxiv_2509_25425.not_isStep2Compatible_sharpnessBadB₁`,
  `Papers.arxiv_2509_25425.not_isDSRGWith_aTwoDigraph_sharpnessBadB₁`: negative witness
  satisfying row-blockiness, row/column sum invariants, and automatic `Matrix.rectAllOnes` block
  products, yet failing step-two compatibility and the step-two quadratic DSRG equation.

## Source correspondence

Formalizes the $(2(t + \lambda), t + \lambda, t, \lambda, t)$ specialization and the eleven
infinite families in Section 4 and Table 1 of
`arXiv:2509.25425`, together with an explicit witness for the first family and a sharpness
counterexample for the step-two compatibility system.

## Formalization Notes

None.
-/

@[expose] public section

open AssociationScheme
open scoped Matrix

namespace Papers.arxiv_2509_25425

/-! ### 1. General `(2(t + λ), t + λ, t, λ, t)` parameter family -/

section GeneralFamily

/-- Closed-form vertex count $v_n = 2^n (t \cdot 2^n - (t - \lambda))$ for initial parameters
$v_1 = 2(t + \lambda)$ and $t$ when $\lambda \le t$ and $1 \le n$. -/
theorem vSeq_two_mul_add {t lam n : ℕ} (hlam : lam ≤ t) (hn : 1 ≤ n) :
    vSeq (2 * (t + lam)) t n = 2 ^ n * (t * 2 ^ n - (t - lam)) := by
  rw [vSeq_def]
  have h4 : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hle : t - lam ≤ t * 2 ^ n := by
    calc t - lam ≤ t := Nat.sub_le t lam
      _ = t * 1 := (Nat.mul_one t).symm
      _ ≤ t * 2 ^ n := Nat.mul_le_mul_left t h2n_pos
  have hpow1 : (2 ^ (n + 1) : ℤ) = 2 ^ (n - 1) * 4 := by
    have hnat : 2 ^ (n + 1) = 2 ^ (n - 1) * 4 := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_add, show n - 1 + 2 = n + 1 by omega]
    exact_mod_cast hnat
  have hpow2 : (2 ^ n : ℤ) = 2 ^ (n - 1) * 2 := by
    have hnat : 2 ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    exact_mod_cast hnat
  zify [h4, hlam, hle]
  rw [hpow1, hpow2]
  ring

/-- Closed-form regularity degree $k_n = t \cdot 2^n - (t - \lambda)$ for initial parameters
$k_1 = t + \lambda$ and $t$ when $\lambda \le t$ and $1 \le n$. -/
theorem kSeq_add {t lam n : ℕ} (hlam : lam ≤ t) (hn : 1 ≤ n) :
    kSeq (t + lam) t n = t * 2 ^ n - (t - lam) := by
  rw [kSeq_def]
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hle : t - lam ≤ t * 2 ^ n := by
    calc t - lam ≤ t := Nat.sub_le t lam
      _ = t * 1 := (Nat.mul_one t).symm
      _ ≤ t * 2 ^ n := Nat.mul_le_mul_left t (by omega)
  zify [h2, hlam, hle]
  ring

/-- Proper DSRG preservation for the $(2(t + \lambda), t + \lambda, t, \lambda, t)$ family:
for all $n \ge 1$, `dsrgSeq G₁ B₁ C₁ n` is a proper DSRG with parameters
$(2^n (t \cdot 2^n - (t - \lambda)), t \cdot 2^n - (t - \lambda), t, \lambda, t)$. -/
theorem dsrgSeq_two_mul_add_isProperDSRGWith {t lam : ℕ} (hlam : lam < t)
    {G₁ : Digraph (Fin (2 * (t + lam)))}
    (hG₁ : G₁.IsProperDSRGWith (2 * (t + lam)) (t + lam) t lam t)
    {B₁ : Matrix (Fin (2 * (t + lam))) (Fin (4 * t)) ℤ}
    {C₁ : Matrix (Fin (4 * t)) (Fin (2 * (t + lam))) ℤ}
    (hcompat : IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁ (t + lam) lam)
    {n : ℕ} (hn : 1 ≤ n) :
    (dsrgSeq G₁ B₁ C₁ n).IsProperDSRGWith
      (2 ^ n * (t * 2 ^ n - (t - lam))) (t * 2 ^ n - (t - lam)) t lam t := by
  rw [← vSeq_two_mul_add hlam.le hn, ← kSeq_add hlam.le hn]
  exact dsrgSeq_isProperDSRGWith hG₁ hcompat hn

end GeneralFamily

/-! ### 2. Eleven discovered parameter families -/

section Table1Families

/-- Parameter specification for one infinite family of directed strongly regular graphs in the
$(2(t + \lambda), t + \lambda, t, \lambda, t)$ series. -/
@[ext]
structure Table1Family where
  /-- Initial vertex count $v_1$. -/
  v₁ : ℕ
  /-- Initial regularity degree $k_1$. -/
  k₁ : ℕ
  /-- Common two-cycle parameter $t$. -/
  t : ℕ
  /-- Common adjacent two-walk parameter $\lambda$. -/
  lam : ℕ
  /-- Step-two vertex count $v_2$. -/
  v₂ : ℕ
  /-- Step-two regularity degree $k_2$. -/
  k₂ : ℕ
  /-- Closed-form vertex count $v_n$ for $n \ge 1$. -/
  vClosed : ℕ → ℕ
  /-- Closed-form regularity degree $k_n$ for $n \ge 1$. -/
  kClosed : ℕ → ℕ

/-- The eleven infinite parameter families of directed strongly regular graphs constructed in the
$(2(t + \lambda), t + \lambda, t, \lambda, t)$ series. -/
def table1Families : Fin 11 → Table1Family
  | 0 => ⟨6, 3, 2, 1, 28, 7, fun n ↦ 2 ^ n * (2 ^ (n + 1) - 1), fun n ↦ 2 ^ (n + 1) - 1⟩
  | 1 => ⟨8, 4, 3, 1, 40, 10, fun n ↦ 2 ^ n * (3 * 2 ^ n - 2), fun n ↦ 3 * 2 ^ n - 2⟩
  | 2 => ⟨10, 5, 3, 2, 44, 11, fun n ↦ 2 ^ n * (3 * 2 ^ n - 1), fun n ↦ 3 * 2 ^ n - 1⟩
  | 3 => ⟨12, 6, 4, 2, 56, 14, fun n ↦ 2 ^ n * (4 * 2 ^ n - 2), fun n ↦ 4 * 2 ^ n - 2⟩
  | 4 => ⟨14, 7, 4, 3, 60, 15, fun n ↦ 2 ^ n * (4 * 2 ^ n - 1), fun n ↦ 4 * 2 ^ n - 1⟩
  | 5 => ⟨16, 8, 5, 3, 72, 18, fun n ↦ 2 ^ n * (5 * 2 ^ n - 2), fun n ↦ 5 * 2 ^ n - 2⟩
  | 6 => ⟨18, 9, 5, 4, 76, 19, fun n ↦ 2 ^ n * (5 * 2 ^ n - 1), fun n ↦ 5 * 2 ^ n - 1⟩
  | 7 => ⟨18, 9, 6, 3, 84, 21, fun n ↦ 2 ^ n * (6 * 2 ^ n - 3), fun n ↦ 6 * 2 ^ n - 3⟩
  | 8 => ⟨20, 10, 6, 4, 88, 22, fun n ↦ 2 ^ n * (6 * 2 ^ n - 2), fun n ↦ 6 * 2 ^ n - 2⟩
  | 9 => ⟨22, 11, 6, 5, 92, 23, fun n ↦ 2 ^ n * (6 * 2 ^ n - 1), fun n ↦ 6 * 2 ^ n - 1⟩
  | 10 => ⟨24, 12, 7, 5, 104, 26, fun n ↦ 2 ^ n * (7 * 2 ^ n - 2), fun n ↦ 7 * 2 ^ n - 2⟩

/-- Complete parameter consistency specification for all eleven families in `table1Families` and
all $n \ge 1$. -/
theorem table1Families_spec (idx : Fin 11) {n : ℕ} (hn : 1 ≤ n) :
    let f := table1Families idx
    vSeq f.v₁ f.t n = f.vClosed n ∧
      kSeq f.k₁ f.t n = f.kClosed n ∧
      f.vClosed 1 = f.v₁ ∧
      f.kClosed 1 = f.k₁ ∧
      f.vClosed 2 = f.v₂ ∧
      f.kClosed 2 = f.k₂ ∧
      f.v₁ = 2 * (f.t + f.lam) ∧
      f.k₁ = f.t + f.lam ∧
      f.lam < f.t := by
  fin_cases idx
  · refine ⟨?_, ?_, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
    · simpa [table1Families, pow_succ'] using vSeq_two_mul_add (t := 2) (lam := 1) (by decide) hn
    · simpa [table1Families, pow_succ'] using kSeq_add (t := 2) (lam := 1) (by decide) hn
  · exact ⟨vSeq_two_mul_add (t := 3) (lam := 1) (by decide) hn,
      kSeq_add (t := 3) (lam := 1) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 3) (lam := 2) (by decide) hn,
      kSeq_add (t := 3) (lam := 2) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 4) (lam := 2) (by decide) hn,
      kSeq_add (t := 4) (lam := 2) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 4) (lam := 3) (by decide) hn,
      kSeq_add (t := 4) (lam := 3) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 5) (lam := 3) (by decide) hn,
      kSeq_add (t := 5) (lam := 3) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 5) (lam := 4) (by decide) hn,
      kSeq_add (t := 5) (lam := 4) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 6) (lam := 3) (by decide) hn,
      kSeq_add (t := 6) (lam := 3) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 6) (lam := 4) (by decide) hn,
      kSeq_add (t := 6) (lam := 4) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 6) (lam := 5) (by decide) hn,
      kSeq_add (t := 6) (lam := 5) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨vSeq_two_mul_add (t := 7) (lam := 5) (by decide) hn,
      kSeq_add (t := 7) (lam := 5) (by decide) hn,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Proper DSRG preservation across all eleven families of `table1Families` and all $n \ge 1$. -/
theorem dsrgSeq_table1_isProperDSRGWith (idx : Fin 11)
    {G₁ : Digraph (Fin (table1Families idx).v₁)}
    (hG₁ : G₁.IsProperDSRGWith (table1Families idx).v₁ (table1Families idx).k₁
      (table1Families idx).t (table1Families idx).lam (table1Families idx).t)
    {B₁ : Matrix (Fin (table1Families idx).v₁) (Fin (4 * (table1Families idx).t)) ℤ}
    {C₁ : Matrix (Fin (4 * (table1Families idx).t)) (Fin (table1Families idx).v₁) ℤ}
    (hcompat : IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁
      (table1Families idx).k₁ (table1Families idx).lam)
    {n : ℕ} (hn : 1 ≤ n) :
    (dsrgSeq G₁ B₁ C₁ n).IsProperDSRGWith ((table1Families idx).vClosed n)
      ((table1Families idx).kClosed n) (table1Families idx).t
      (table1Families idx).lam (table1Families idx).t := by
  obtain ⟨hv, hk, _⟩ := table1Families_spec idx hn
  rw [← hv, ← hk]
  exact dsrgSeq_isProperDSRGWith hG₁ hcompat hn

/-- Closed-form parameters for Family 1:
$(6, 3, 2, 1, 2) \to (28, 7, 2, 1, 2) \to (2^n (2^{n+1} - 1), 2^{n+1} - 1, 2, 1, 2)$. -/
theorem table1_family1_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 6 2 n = 2 ^ n * (2 ^ (n + 1) - 1) ∧ kSeq 3 2 n = 2 ^ (n + 1) - 1 :=
  ⟨(table1Families_spec 0 hn).1, (table1Families_spec 0 hn).2.1⟩

/-- Closed-form parameters for Family 2:
$(8, 4, 3, 1, 3) \to (40, 10, 3, 1, 3) \to (2^n (3 \cdot 2^n - 2), 3 \cdot 2^n - 2, 3, 1, 3)$. -/
theorem table1_family2_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 8 3 n = 2 ^ n * (3 * 2 ^ n - 2) ∧ kSeq 4 3 n = 3 * 2 ^ n - 2 :=
  ⟨(table1Families_spec 1 hn).1, (table1Families_spec 1 hn).2.1⟩

/-- Closed-form parameters for Family 3:
$(10, 5, 3, 2, 3) \to (44, 11, 3, 2, 3) \to (2^n (3 \cdot 2^n - 1), 3 \cdot 2^n - 1, 3, 2, 3)$. -/
theorem table1_family3_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 10 3 n = 2 ^ n * (3 * 2 ^ n - 1) ∧ kSeq 5 3 n = 3 * 2 ^ n - 1 :=
  ⟨(table1Families_spec 2 hn).1, (table1Families_spec 2 hn).2.1⟩

/-- Closed-form parameters for Family 4:
$(12, 6, 4, 2, 4) \to (56, 14, 4, 2, 4) \to (2^n (4 \cdot 2^n - 2), 4 \cdot 2^n - 2, 4, 2, 4)$. -/
theorem table1_family4_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 12 4 n = 2 ^ n * (4 * 2 ^ n - 2) ∧ kSeq 6 4 n = 4 * 2 ^ n - 2 :=
  ⟨(table1Families_spec 3 hn).1, (table1Families_spec 3 hn).2.1⟩

/-- Closed-form parameters for Family 5:
$(14, 7, 4, 3, 4) \to (60, 15, 4, 3, 4) \to (2^n (4 \cdot 2^n - 1), 4 \cdot 2^n - 1, 4, 3, 4)$. -/
theorem table1_family5_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 14 4 n = 2 ^ n * (4 * 2 ^ n - 1) ∧ kSeq 7 4 n = 4 * 2 ^ n - 1 :=
  ⟨(table1Families_spec 4 hn).1, (table1Families_spec 4 hn).2.1⟩

/-- Closed-form parameters for Family 6:
$(16, 8, 5, 3, 5) \to (72, 18, 5, 3, 5) \to (2^n (5 \cdot 2^n - 2), 5 \cdot 2^n - 2, 5, 3, 5)$. -/
theorem table1_family6_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 16 5 n = 2 ^ n * (5 * 2 ^ n - 2) ∧ kSeq 8 5 n = 5 * 2 ^ n - 2 :=
  ⟨(table1Families_spec 5 hn).1, (table1Families_spec 5 hn).2.1⟩

/-- Closed-form parameters for Family 7:
$(18, 9, 5, 4, 5) \to (76, 19, 5, 4, 5) \to (2^n (5 \cdot 2^n - 1), 5 \cdot 2^n - 1, 5, 4, 5)$. -/
theorem table1_family7_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 18 5 n = 2 ^ n * (5 * 2 ^ n - 1) ∧ kSeq 9 5 n = 5 * 2 ^ n - 1 :=
  ⟨(table1Families_spec 6 hn).1, (table1Families_spec 6 hn).2.1⟩

/-- Closed-form parameters for Family 8:
$(18, 9, 6, 3, 6) \to (84, 21, 6, 3, 6) \to (2^n (6 \cdot 2^n - 3), 6 \cdot 2^n - 3, 6, 3, 6)$. -/
theorem table1_family8_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 18 6 n = 2 ^ n * (6 * 2 ^ n - 3) ∧ kSeq 9 6 n = 6 * 2 ^ n - 3 :=
  ⟨(table1Families_spec 7 hn).1, (table1Families_spec 7 hn).2.1⟩

/-- Closed-form parameters for Family 9:
$(20, 10, 6, 4, 6) \to (88, 22, 6, 4, 6) \to (2^n (6 \cdot 2^n - 2), 6 \cdot 2^n - 2, 6, 4, 6)$. -/
theorem table1_family9_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 20 6 n = 2 ^ n * (6 * 2 ^ n - 2) ∧ kSeq 10 6 n = 6 * 2 ^ n - 2 :=
  ⟨(table1Families_spec 8 hn).1, (table1Families_spec 8 hn).2.1⟩

/-- Closed-form parameters for Family 10:
$(22, 11, 6, 5, 6) \to (92, 23, 6, 5, 6) \to (2^n (6 \cdot 2^n - 1), 6 \cdot 2^n - 1, 6, 5, 6)$. -/
theorem table1_family10_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 22 6 n = 2 ^ n * (6 * 2 ^ n - 1) ∧ kSeq 11 6 n = 6 * 2 ^ n - 1 :=
  ⟨(table1Families_spec 9 hn).1, (table1Families_spec 9 hn).2.1⟩

/-- Closed-form parameters for Family 11:
$(24, 12, 7, 5, 7) \to (104, 26, 7, 5, 7) \to (2^n (7 \cdot 2^n - 2), 7 \cdot 2^n - 2, 7, 5, 7)$. -/
theorem table1_family11_params {n : ℕ} (hn : 1 ≤ n) :
    vSeq 24 7 n = 2 ^ n * (7 * 2 ^ n - 2) ∧ kSeq 12 7 n = 7 * 2 ^ n - 2 :=
  ⟨(table1Families_spec 10 hn).1, (table1Families_spec 10 hn).2.1⟩

end Table1Families

/-! ### 3. Explicit constructive infinite family witness -/

section Family1Witness

private instance : DecidableRel Digraph.dsrgSix.Adj := fun u v ↦ by
  rw [PaperLib.Digraph.dsrgSix_adj]
  infer_instance

private instance : DecidableRel Digraph.dsrgSix.looplessCompl.Adj := fun u v ↦ by
  rw [PaperLib.Digraph.looplessCompl_adj]
  infer_instance

private def dsrgSixComplMat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun u v ↦
    if u.val ≠ v.val ∧
        ¬ ((u.val + 3 = v.val ∨ v.val + 3 = u.val) ∨
          (u.val < 3 ∧ v.val < 3 ∧ (u.val + 1) % 3 = v.val) ∨
          (3 ≤ u.val ∧ 3 ≤ v.val ∧ (u.val + 2) % 3 = v.val % 3)) then
      1
    else 0

private theorem dsrgSix_looplessCompl_adjMatrix :
    Digraph.dsrgSix.looplessCompl.adjMatrix ℤ = dsrgSixComplMat := by
  ext u v
  rw [Digraph.adjMatrix_apply]
  simp only [PaperLib.Digraph.looplessCompl_adj, PaperLib.Digraph.dsrgSix_adj, ne_eq, Fin.ext_iff,
    dsrgSixComplMat, Matrix.of_apply]

/-- Explicit $6 \times 8$ coupling matrix $B_1$ for `Digraph.dsrgSix.looplessCompl` in the
$(6, 3, 2, 1, 2)$ family. -/
def family1B₁ : Matrix (Fin 6) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    if (i.val == 0 || i.val == 2 || i.val == 3) == (j.val < 4) then 1 else 0

/-- Definitional unfolding of `family1B₁`. -/
theorem family1B₁_def :
    family1B₁ = Matrix.of fun (i : Fin 6) (j : Fin 8) ↦
      if (i.val == 0 || i.val == 2 || i.val == 3) == (j.val < 4) then (1 : ℤ) else 0 :=
  rfl

/-- Entrywise formula for `family1B₁`. -/
@[simp, grind =]
theorem family1B₁_apply (i : Fin 6) (j : Fin 8) :
    family1B₁ i j =
      if (i.val == 0 || i.val == 2 || i.val == 3) == (j.val < 4) then 1 else 0 :=
  rfl

/-- Explicit $8 \times 6$ coupling matrix $C_1$ for `Digraph.dsrgSix.looplessCompl` in the
$(6, 3, 2, 1, 2)$ family. -/
def family1C₁ : Matrix (Fin 8) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    match i.val % 4 with
    | 0 => if j.val == 0 || j.val == 1 || j.val == 3 then 1 else 0
    | 1 => if j.val == 0 || j.val == 2 || j.val == 5 then 1 else 0
    | 2 => if j.val == 1 || j.val == 3 || j.val == 4 then 1 else 0
    | _ => if j.val == 2 || j.val == 4 || j.val == 5 then 1 else 0

/-- Definitional unfolding of `family1C₁`. -/
theorem family1C₁_def :
    family1C₁ = Matrix.of fun (i : Fin 8) (j : Fin 6) ↦
      match i.val % 4 with
      | 0 => if j.val == 0 || j.val == 1 || j.val == 3 then (1 : ℤ) else 0
      | 1 => if j.val == 0 || j.val == 2 || j.val == 5 then 1 else 0
      | 2 => if j.val == 1 || j.val == 3 || j.val == 4 then 1 else 0
      | _ => if j.val == 2 || j.val == 4 || j.val == 5 then 1 else 0 :=
  rfl

/-- Entrywise formula for `family1C₁`. -/
@[simp, grind =]
theorem family1C₁_apply (i : Fin 8) (j : Fin 6) :
    family1C₁ i j =
      match i.val % 4 with
      | 0 => if j.val == 0 || j.val == 1 || j.val == 3 then 1 else 0
      | 1 => if j.val == 0 || j.val == 2 || j.val == 5 then 1 else 0
      | 2 => if j.val == 1 || j.val == 3 || j.val == 4 then 1 else 0
      | _ => if j.val == 2 || j.val == 4 || j.val == 5 then 1 else 0 :=
  rfl

private theorem family1B₁_hasUniqueOnesRowBlock :
    HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * 2 = 2 * (2 * 2)) family1B₁) := by
  intro i
  refine ⟨if i.val == 0 || i.val == 2 || i.val == 3 then 0 else 1, fun b' r ↦ ?_⟩
  fin_cases i <;> fin_cases b' <;> fin_cases r <;> decide

private theorem family1C₁_hasColBlockSum :
    HasColBlockSum (castSize (by ring : 4 * 2 = 2 * (2 * 2)) rfl family1C₁) (2 : ℤ) := by
  refine ⟨fun i j ↦ ?_, fun j b ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases j <;> fin_cases b <;> decide

/-- Verification of step-two compatibility for `Digraph.dsrgSix.looplessCompl` with coupling
matrices `family1B₁` and `family1C₁`. -/
theorem family1_isStep2Compatible :
    IsStep2Compatible (t := 2)
      (Digraph.dsrgSix.looplessCompl.adjMatrix ℤ) family1B₁ family1C₁ 3 1 := by
  refine ⟨family1B₁_hasUniqueOnesRowBlock, family1C₁_hasColBlockSum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dsrgSix_looplessCompl_adjMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [dsrgSix_looplessCompl_adjMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- The explicit recursive sequence `dsrgSeq Digraph.dsrgSix.looplessCompl family1B₁ family1C₁ n`
yields a proper $\mathrm{dsrg}(2^n (2^{n+1} - 1), 2^{n+1} - 1, 2, 1, 2)$ for every $n \ge 1$. -/
theorem family1_dsrgSeq_isProperDSRGWith {n : ℕ} (hn : 1 ≤ n) :
    (dsrgSeq (t := 2) Digraph.dsrgSix.looplessCompl family1B₁ family1C₁ n).IsProperDSRGWith
      (2 ^ n * (2 ^ (n + 1) - 1)) (2 ^ (n + 1) - 1) 2 1 2 :=
  dsrgSeq_table1_isProperDSRGWith 0 Digraph.isProperDSRGWith_looplessCompl_dsrgSix
    family1_isStep2Compatible hn

/-- Unconditional existence of a proper
$\mathrm{dsrg}(2^n (2^{n+1} - 1), 2^{n+1} - 1, 2, 1, 2)$ for every $n \ge 1$. -/
theorem exists_properDSRG_family1 :
    ∀ {n : ℕ}, 1 ≤ n →
      ∃ G : Digraph (Fin (2 ^ n * (2 ^ (n + 1) - 1))),
        G.IsProperDSRGWith (2 ^ n * (2 ^ (n + 1) - 1)) (2 ^ (n + 1) - 1) 2 1 2 := by
  intro n hn
  have h := family1_dsrgSeq_isProperDSRGWith hn
  rw [← (table1_family1_params hn).1] at h ⊢
  exact ⟨dsrgSeq (t := 2) Digraph.dsrgSix.looplessCompl family1B₁ family1C₁ n, h⟩

/-- Concrete step-two witness: `dsrgSeq Digraph.dsrgSix.looplessCompl family1B₁ family1C₁ 2` is a
proper $\mathrm{dsrg}(28, 7, 2, 1, 2)$. -/
theorem family1_step2_isProperDSRGWith :
    (dsrgSeq (t := 2)
      Digraph.dsrgSix.looplessCompl family1B₁ family1C₁ 2).IsProperDSRGWith 28 7 2 1 2 :=
  family1_dsrgSeq_isProperDSRGWith (by decide)

end Family1Witness

/-! ### 4. Negative sharpness witness -/

section SharpnessWitness

/-- Perturbed $6 \times 8$ coupling matrix $B_1$ satisfying row-blockiness, row sums $4$, and
column sums $3$, used as a sharpness counterexample against `Digraph.dsrgSix.looplessCompl`. -/
def sharpnessBadB₁ : Matrix (Fin 6) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    if (i.val == 0 || i.val == 1 || i.val == 5) == (j.val < 4) then 1 else 0

/-- Definitional unfolding of `sharpnessBadB₁`. -/
theorem sharpnessBadB₁_def :
    sharpnessBadB₁ = Matrix.of fun (i : Fin 6) (j : Fin 8) ↦
      if (i.val == 0 || i.val == 1 || i.val == 5) == (j.val < 4) then (1 : ℤ) else 0 :=
  rfl

/-- Entrywise formula for `sharpnessBadB₁`. -/
@[simp, grind =]
theorem sharpnessBadB₁_apply (i : Fin 6) (j : Fin 8) :
    sharpnessBadB₁ i j =
      if (i.val == 0 || i.val == 1 || i.val == 5) == (j.val < 4) then 1 else 0 :=
  rfl

/-- `sharpnessBadB₁` satisfies row-blockiness, constant row sum $4 = 2 \cdot 2$, constant column
sum $3$, and the automatic rectangular all-ones products $B_1 C_1 = 2 J_6$ and
$B_1 P_1 = 2 J_{6, 8}$. -/
theorem sharpnessBadB₁_rowBlock_and_sums :
    HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * 2 = 2 * (2 * 2)) sharpnessBadB₁) ∧
      sharpnessBadB₁.HasConstRowSum ((2 * 2 : ℕ) : ℤ) ∧
      sharpnessBadB₁ᵀ.HasConstRowSum (3 : ℤ) ∧
      sharpnessBadB₁ * family1C₁ = (2 : ℤ) • Matrix.rectAllOnes (Fin 6) (Fin 6) ℤ ∧
      sharpnessBadB₁ * pMatOne 2 ℤ = (2 : ℤ) • Matrix.rectAllOnes (Fin 6) (Fin 8) ℤ := by
  have hrow :
      HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * 2 = 2 * (2 * 2)) sharpnessBadB₁) := by
    intro i
    refine ⟨if i.val == 0 || i.val == 1 || i.val == 5 then 0 else 1, fun b' r ↦ ?_⟩
    fin_cases i <;> fin_cases b' <;> fin_cases r <;> decide
  refine ⟨hrow, ?_, ?_,
    mul_eq_rectAllOnes_of_blockiness_cast hrow family1C₁_hasColBlockSum,
    mul_eq_rectAllOnes_of_blockiness_cast hrow (pMatOne_hasColBlockSum 2 ℤ)⟩
  · rw [Matrix.hasConstRowSum_iff]
    intro i
    fin_cases i <;> decide
  · rw [Matrix.hasConstRowSum_iff]
    intro j
    fin_cases j <;> decide

/-- `sharpnessBadB₁` fails `IsStep2Compatible` with `Digraph.dsrgSix.looplessCompl` and
`family1C₁` because entry `(1, 0)` of $A_1 B_1 + (t - \lambda) B_1$ equals $3 \ne 2$. -/
theorem not_isStep2Compatible_sharpnessBadB₁ :
    ¬ IsStep2Compatible (t := 2)
      (Digraph.dsrgSix.looplessCompl.adjMatrix ℤ) sharpnessBadB₁ family1C₁ 3 1 := by
  intro h
  have h10 := congr_fun (congr_fun h.2.2.1 1) 0
  rw [dsrgSix_looplessCompl_adjMatrix] at h10
  exact absurd h10 (by decide)

/-- The resulting step-two digraph `aTwoDigraph` built from `Digraph.dsrgSix.looplessCompl`,
`sharpnessBadB₁`, and `family1C₁` is not a $(28, 7, 2, 1, 2)$-DSRG. -/
theorem not_isDSRGWith_aTwoDigraph_sharpnessBadB₁ :
    ¬ (aTwoDigraph (t := 2)
      (Digraph.dsrgSix.looplessCompl.adjMatrix ℤ) sharpnessBadB₁ family1C₁).IsDSRGWith
      28 7 2 1 2 := by
  intro h
  set A₁ := Digraph.dsrgSix.looplessCompl.adjMatrix ℤ
  have hzo_A₁ : AssociationScheme.IsZeroOneMatrix A₁ := by
    intro i j
    by_cases hij : Digraph.dsrgSix.looplessCompl.Adj i j
    · exact Or.inr (Digraph.adjMatrix_apply_of_adj hij)
    · exact Or.inl (Digraph.adjMatrix_apply_of_not_adj hij)
  have hzo_B₁ : AssociationScheme.IsZeroOneMatrix sharpnessBadB₁ := by
    have hzo := isZeroOneMatrix_castSize rfl (by ring : 2 * (2 * 2) = 4 * 2)
      (hasUniqueOnesRowBlock_isZeroOneMatrix sharpnessBadB₁_rowBlock_and_sums.1)
    rw [castSize_trans, castSize_rfl] at hzo
    exact hzo
  have hzo_A₂ : AssociationScheme.IsZeroOneMatrix
      (aTwoMat (t := 2) A₁ sharpnessBadB₁ family1C₁) :=
    isZeroOneMatrix_aTwoMat (t := 2) hzo_A₁ hzo_B₁
      family1_isStep2Compatible.isZeroOneMatrix_cMat
  have hdiag_A₁ : ∀ i : Fin 6, A₁ i i = 0 := fun i ↦
    Digraph.adjMatrix_apply_of_not_adj
      ((PaperLib.Digraph.isLoopless_looplessCompl _).not_adj_self i)
  have hdiag_A₂ :
      ∀ i : Fin (2 * 6 + 8 * 2), aTwoMat (t := 2) A₁ sharpnessBadB₁ family1C₁ i i = 0 :=
    aTwoMat_diag_eq_zero (t := 2) sharpnessBadB₁ family1C₁ hdiag_A₁
  have hloop : (aTwoDigraph (t := 2) A₁ sharpnessBadB₁ family1C₁).IsLoopless :=
    isLoopless_digraphOfAdjMatrix hdiag_A₂ zero_ne_one
  have hmat := (isDSRGMatrix_adjMatrix_iff (Fintype.card_fin 28) hloop ℤ).mp h
  rw [aTwoDigraph_def (t := 2), adjMatrix_digraphOfAdjMatrix hzo_A₂ zero_ne_one,
    isDSRGMatrix_mu_eq_t_iff] at hmat
  have h112 := congr_fun (congr_fun hmat.2.1 ⟨1, by decide⟩) ⟨12, by decide⟩
  dsimp only [A₁] at h112
  rw [dsrgSix_looplessCompl_adjMatrix] at h112
  exact absurd h112 (by decide)

end SharpnessWitness

end Papers.arxiv_2509_25425

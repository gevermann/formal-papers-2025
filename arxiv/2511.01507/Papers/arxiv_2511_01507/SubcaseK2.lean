module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar Rahmatullaev, Akbarkhuja
   Tukhtabaev, "Gibbs measure for mixed spins and mixed types model", arXiv:2511.01507,
   https://arxiv.org/abs/2511.01507. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01507.TranslationInvariant

import PaperLib.Probability.StatisticalMechanics.IsingModel

/-!
# Subcase $k = 2$ on $I_1$, Critical Regime Classification, and Limiting Model Remarks

Section 3 (subcase $k = 2$, eqs. `(k21)`–`(k23)`, theorem `k2ti`, and remarks `com` and `compare`)
of M. Rahmatullaev and A. Tukhtabaev, *"Gibbs measure for mixed spins and mixed types model"*,
`arXiv:2511.01507v1`, formalized under standard Lean axioms.

## Main declarations

* Explicit $k = 2$ factorization on $I_1$: `k2FactorPoly`, `k2Eq_iff_mul_eq_zero`,
  `k2SolPlus`, `k2SolMinus`, `k2SolPlus_pos`, `k2SolMinus_pos`, `k2SolMinus_lt_k2SolPlus`,
  `k2SolMinus_ne_one_of_lt`, `k2SolPlus_eq_one_iff`, `k2ThetaCrit`, `k2ThetaCrit_lt_iff`,
  `k2ThetaCrit_eq_iff`, `lt_k2ThetaCrit_iff`.
* Exact $I_1$ characterization & counterexamples (`k2ti`): `theorem_k2ti_i1`,
  `counterexample_k2ti_coincidence_b_eq_q_add_one`, `pottsPermuteI1Vec`,
  `satisfiesTransInvEq_pottsPermuteI1Vec_iff`, `counterexample_k2ti_non_i1_potts_symmetry`.
* Limiting models (`com`) and Preston-vs-quadratic bridge (`compare`): `remark_com_ising`,
  `remark_com_potts`, `remark_compare_preston_iff_k2ti`.

## Source correspondence

`Ising-Potts.tex` (`arXiv:2511.01507` v1, lines 436–476):
Eqs. (27)–(29), Theorem 3, Remark 3, and Remark 4.
-/

public section

namespace Papers.arxiv_2511_01507

open Finset MeasureTheory ProbabilityTheory

/-! ### Explicit $k = 2$ quadratic factorization and `k2ti` classification -/

section SubcaseK2

/-- Quadratic factor $(q-1)^2 z^2 - ((b-1)^2 - 2(q-1)) z + 1$ in `(k22)`. -/
@[expose] def k2FactorPoly (q : ℕ) (b z : ℝ) : ℝ :=
  ((q : ℝ) - 1) ^ 2 * z ^ 2 - ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) * z + 1

/-- Definitional unfolding of `k2FactorPoly`. -/
theorem k2FactorPoly_def (q : ℕ) (b z : ℝ) :
    k2FactorPoly q b z =
      ((q : ℝ) - 1) ^ 2 * z ^ 2 - ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) * z + 1 := rfl

/-- Critical Potts parameter $(1 + 2\sqrt{q - 1})^{1/(1 - \alpha)}$ for the $k = 2$
translation-invariant phase transition on $I_1$. -/
@[expose] noncomputable def k2ThetaCrit (q : ℕ) (α : ℝ) : ℝ :=
  (1 + 2 * Real.sqrt ((q : ℝ) - 1)) ^ (1 / (1 - α))

/-- Definitional unfolding of `k2ThetaCrit`. -/
theorem k2ThetaCrit_def (q : ℕ) (α : ℝ) :
    k2ThetaCrit q α = (1 + 2 * Real.sqrt ((q : ℝ) - 1)) ^ (1 / (1 - α)) := rfl

/-- Positivity of `k2ThetaCrit q α`. -/
theorem k2ThetaCrit_pos (q : ℕ) (α : ℝ) : 0 < k2ThetaCrit q α :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Larger explicit branch $z_1$ in `(k23)`. -/
@[expose] noncomputable def k2SolPlus (q : ℕ) (b : ℝ) : ℝ :=
  ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1) +
      |b - 1| * Real.sqrt ((b - 1) ^ 2 - 4 * ((q : ℝ) - 1))) /
    (2 * ((q : ℝ) - 1) ^ 2)

/-- Smaller explicit branch $z_2$ in `(k23)`. -/
@[expose] noncomputable def k2SolMinus (q : ℕ) (b : ℝ) : ℝ :=
  ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1) -
      |b - 1| * Real.sqrt ((b - 1) ^ 2 - 4 * ((q : ℝ) - 1))) /
    (2 * ((q : ℝ) - 1) ^ 2)

/-- Definitional unfolding of `k2SolPlus`. -/
theorem k2SolPlus_def (q : ℕ) (b : ℝ) :
    k2SolPlus q b =
      ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1) +
          |b - 1| * Real.sqrt ((b - 1) ^ 2 - 4 * ((q : ℝ) - 1))) /
        (2 * ((q : ℝ) - 1) ^ 2) := rfl

/-- Definitional unfolding of `k2SolMinus`. -/
theorem k2SolMinus_def (q : ℕ) (b : ℝ) :
    k2SolMinus q b =
      ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1) -
          |b - 1| * Real.sqrt ((b - 1) ^ 2 - 4 * ((q : ℝ) - 1))) /
        (2 * ((q : ℝ) - 1) ^ 2) := rfl

/-- Algebraic equivalence between `(k21)` for $k = 2$ and `(k22)` on $z > 0$. -/
theorem k2Eq_iff_mul_eq_zero {q : ℕ} (hq : 2 ≤ q) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    z = ((z * (b + q - 2) + 1) / (z * (q - 1) + b)) ^ 2 ↔
      (z - 1) * k2FactorPoly q b z = 0 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < z * ((q : ℝ) - 1) + b := by nlinarith
  have hnum : 0 < z * (b + (q : ℝ) - 2) + 1 := by nlinarith
  have hiden : z * (z * ((q : ℝ) - 1) + b) ^ 2 - (z * (b + (q : ℝ) - 2) + 1) ^ 2 =
      (z - 1) * k2FactorPoly q b z := by
    rw [k2FactorPoly_def]; ring
  rw [div_pow, eq_div_iff (pow_pos hden 2).ne', ← sub_eq_zero, hiden]

/-- Threshold equivalence $b > 1 + 2\sqrt{q - 1} \iff \theta_P > \theta_{k=2}^c(q, \alpha)$
for $b = \theta_P^{1-\alpha}$ and $\alpha < 1$. -/
theorem k2ThetaCrit_lt_iff {q : ℕ} {α θ_P : ℝ} (hα : α < 1) (hθP : 0 < θ_P) :
    k2ThetaCrit q α < θ_P ↔ 1 + 2 * Real.sqrt ((q : ℝ) - 1) < θ_P ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hbase : 0 < 1 + 2 * Real.sqrt ((q : ℝ) - 1) := by positivity
  rw [k2ThetaCrit_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := Real.rpow_lt_rpow (Real.rpow_nonneg hbase.le _) h h1α
    rwa [← Real.rpow_mul hbase.le, one_div_mul_cancel h1α.ne', Real.rpow_one] at h'
  · have h' := Real.rpow_lt_rpow hbase.le h (one_div_pos.mpr h1α)
    rwa [← Real.rpow_mul hθP.le, mul_one_div_cancel h1α.ne', Real.rpow_one] at h'

/-- Threshold equality $b = 1 + 2\sqrt{q - 1} \iff \theta_P = \theta_{k=2}^c(q, \alpha)$. -/
theorem k2ThetaCrit_eq_iff {q : ℕ} {α θ_P : ℝ} (hα : α < 1) (hθP : 0 < θ_P) :
    θ_P = k2ThetaCrit q α ↔ θ_P ^ (1 - α) = 1 + 2 * Real.sqrt ((q : ℝ) - 1) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hbase : 0 < 1 + 2 * Real.sqrt ((q : ℝ) - 1) := by positivity
  rw [k2ThetaCrit_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, ← Real.rpow_mul hbase.le, one_div_mul_cancel h1α.ne', Real.rpow_one]
  · rw [← h, ← Real.rpow_mul hθP.le, mul_one_div_cancel h1α.ne', Real.rpow_one]

/-- Threshold equivalence $b < 1 + 2\sqrt{q - 1} \iff \theta_P < \theta_{k=2}^c(q, \alpha)$. -/
theorem lt_k2ThetaCrit_iff {q : ℕ} {α θ_P : ℝ} (hα : α < 1) (hθP : 0 < θ_P) :
    θ_P < k2ThetaCrit q α ↔ θ_P ^ (1 - α) < 1 + 2 * Real.sqrt ((q : ℝ) - 1) := by
  rw [← not_le, ← not_le]; refine not_congr ?_
  simp only [le_iff_lt_or_eq, k2ThetaCrit_lt_iff hα hθP, k2ThetaCrit_eq_iff hα hθP, eq_comm]

private lemma rpow_sub_one_sq_iff {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb : 0 < b) :
    (4 * ((q : ℝ) - 1) < (b - 1) ^ 2 ↔ 1 + 2 * Real.sqrt ((q : ℝ) - 1) < b) ∧
    ((b - 1) ^ 2 = 4 * ((q : ℝ) - 1) ↔ b = 1 + 2 * Real.sqrt ((q : ℝ) - 1)) ∧
    ((b - 1) ^ 2 < 4 * ((q : ℝ) - 1) ↔ b < 1 + 2 * Real.sqrt ((q : ℝ) - 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hs : 0 < Real.sqrt ((q : ℝ) - 1) := Real.sqrt_pos.mpr hq1
  have hs2pos : 0 < 2 * Real.sqrt ((q : ℝ) - 1) := mul_pos zero_lt_two hs
  have hsq : (2 * Real.sqrt ((q : ℝ) - 1)) ^ 2 = 4 * ((q : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt hq1.le]; ring
  have hneg : b - 1 ≤ -(2 * Real.sqrt ((q : ℝ) - 1)) → False := fun h ↦ by
    have hge : (1 : ℝ) ≤ Real.sqrt ((q : ℝ) - 1) := calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((q : ℝ) - 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hlt : 4 * ((q : ℝ) - 1) < (b - 1) ^ 2 ↔ 1 + 2 * Real.sqrt ((q : ℝ) - 1) < b := by
    rw [← hsq, sq_lt_sq, abs_of_pos hs2pos, lt_abs]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by linarith)⟩
    rcases h with h | h
    · linarith
    · exact absurd (by linarith : b - 1 ≤ -(2 * Real.sqrt ((q : ℝ) - 1))) hneg
  have heq : (b - 1) ^ 2 = 4 * ((q : ℝ) - 1) ↔ b = 1 + 2 * Real.sqrt ((q : ℝ) - 1) := by
    rw [← hsq, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hs2pos, abs_eq hs2pos.le]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by linarith)⟩
    rcases h with h | h
    · linarith
    · exact absurd (by linarith : b - 1 ≤ -(2 * Real.sqrt ((q : ℝ) - 1))) hneg
  refine ⟨hlt, heq, ?_⟩
  rw [← not_le, ← not_le]; exact not_congr (by
    simp only [le_iff_lt_or_eq, hlt, heq, eq_comm])

private lemma k2FactorPoly_roots_aux {q : ℕ} (hq : 2 ≤ q) {b : ℝ}
    (hΔ : 4 * ((q : ℝ) - 1) ≤ (b - 1) ^ 2) :
    0 < k2SolMinus q b ∧ k2SolMinus q b ≤ k2SolPlus q b ∧
      k2SolPlus q b * k2SolMinus q b = 1 / ((q : ℝ) - 1) ^ 2 ∧
      (∀ z : ℝ, k2FactorPoly q b z = 0 ↔ z = k2SolPlus q b ∨ z = k2SolMinus q b) ∧
      (4 * ((q : ℝ) - 1) < (b - 1) ^ 2 → k2SolMinus q b < k2SolPlus q b) ∧
      ((b - 1) ^ 2 = 4 * ((q : ℝ) - 1) → k2SolMinus q b = 1 / ((q : ℝ) - 1) ∧
        k2SolPlus q b = 1 / ((q : ℝ) - 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq1sq : 0 < 2 * ((q : ℝ) - 1) ^ 2 := by positivity
  let Δ := (b - 1) ^ 2 - 4 * ((q : ℝ) - 1)
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hΔ
  have hsΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hbne : b - 1 ≠ 0 := fun e ↦ by simp only [e, sq, mul_zero] at hΔ; linarith
  have habs_sq : |b - 1| ^ 2 = (b - 1) ^ 2 := sq_abs _
  have hprod : k2SolPlus q b * k2SolMinus q b = 1 / ((q : ℝ) - 1) ^ 2 := by
    rw [k2SolPlus_def, k2SolMinus_def]
    have hnum : (((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) + |b - 1| * Real.sqrt Δ) *
        (((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) - |b - 1| * Real.sqrt Δ) =
        4 * ((q : ℝ) - 1) ^ 2 := by
      calc _ = ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) ^ 2 - |b - 1| ^ 2 * Real.sqrt Δ ^ 2 := by ring
        _ = ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) ^ 2 - (b - 1) ^ 2 * Δ := by rw [habs_sq, hsΔ]
        _ = 4 * ((q : ℝ) - 1) ^ 2 := by dsimp [Δ]; ring
    rw [div_mul_div_comm, show (((b - 1) ^ 2 - 2 * ((q : ℝ) - 1) + |b - 1| * Real.sqrt Δ) *
        ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1) - |b - 1| * Real.sqrt Δ)) =
        (((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) + |b - 1| * Real.sqrt Δ) *
        (((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) - |b - 1| * Real.sqrt Δ) from by ring, hnum]
    field_simp; ring
  have hsum : k2SolPlus q b + k2SolMinus q b =
      ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) / ((q : ℝ) - 1) ^ 2 := by
    rw [k2SolPlus_def, k2SolMinus_def, ← add_div]
    have hq1_ne : (q : ℝ) - 1 ≠ 0 := hq1.ne'
    field_simp; ring
  have hfac : ∀ z : ℝ, k2FactorPoly q b z =
      ((q : ℝ) - 1) ^ 2 * ((z - k2SolPlus q b) * (z - k2SolMinus q b)) := fun z ↦ by
    rw [k2FactorPoly_def, show ((z - k2SolPlus q b) * (z - k2SolMinus q b)) =
        z ^ 2 - (k2SolPlus q b + k2SolMinus q b) * z + k2SolPlus q b * k2SolMinus q b from by
      ring, hsum, hprod]
    field_simp
  have hplus_pos : 0 < k2SolPlus q b := by
    rw [k2SolPlus_def]
    exact div_pos (by nlinarith [Real.sqrt_nonneg Δ, abs_nonneg (b - 1)]) hq1sq
  have hminus_pos : 0 < k2SolMinus q b := by
    have hp : 0 < k2SolPlus q b * k2SolMinus q b := by rw [hprod]; positivity
    exact (mul_pos_iff_of_pos_left hplus_pos).mp hp
  have hle : k2SolMinus q b ≤ k2SolPlus q b := by
    rw [k2SolMinus_def, k2SolPlus_def]
    exact div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg (abs_nonneg (b - 1)) (Real.sqrt_nonneg Δ)]) hq1sq.le
  refine ⟨hminus_pos, hle, hprod, fun z ↦ ?_, fun hgt ↦ ?_, fun heq ↦ ?_⟩
  · rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (pow_pos hq1 2).ne', Or.inr⟩
  · rw [k2SolMinus_def, k2SolPlus_def]
    have hpos : 0 < |b - 1| * Real.sqrt Δ :=
      mul_pos (abs_pos.mpr hbne) (Real.sqrt_pos.mpr (sub_pos.mpr hgt))
    exact div_lt_div_of_pos_right (by linarith) hq1sq
  · have hΔz : Δ = 0 := sub_eq_zero.mpr heq
    rw [k2SolMinus_def, k2SolPlus_def, show (b - 1) ^ 2 - 4 * ((q : ℝ) - 1) = Δ from rfl,
      hΔz, Real.sqrt_zero, mul_zero, add_zero, sub_zero, heq]
    constructor <;> field_simp <;> ring

/-- Positivity of `k2SolPlus` when `4 * (q - 1) ≤ (b - 1)^2` and `2 ≤ q`. -/
theorem k2SolPlus_pos {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hΔ : 4 * ((q : ℝ) - 1) ≤ (b - 1) ^ 2) :
    0 < k2SolPlus q b :=
  (k2FactorPoly_roots_aux hq hΔ).1.trans_le (k2FactorPoly_roots_aux hq hΔ).2.1

/-- Positivity of `k2SolMinus` when `4 * (q - 1) ≤ (b - 1)^2` and `2 ≤ q`. -/
theorem k2SolMinus_pos {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hΔ : 4 * ((q : ℝ) - 1) ≤ (b - 1) ^ 2) :
    0 < k2SolMinus q b := (k2FactorPoly_roots_aux hq hΔ).1

/-- Ordering `k2SolMinus q b < k2SolPlus q b` when `4 * (q - 1) < (b - 1)^2`. -/
theorem k2SolMinus_lt_k2SolPlus {q : ℕ} (hq : 2 ≤ q) {b : ℝ}
    (hΔ : 4 * ((q : ℝ) - 1) < (b - 1) ^ 2) :
    k2SolMinus q b < k2SolPlus q b :=
  (k2FactorPoly_roots_aux hq hΔ.le).2.2.2.2.1 hΔ

/-- For $q \ge 3$ and $b > 1 + 2\sqrt{q - 1}$, `k2SolMinus q b < 1` always holds (since
`k2SolPlus q b * k2SolMinus q b = 1 / (q - 1)^2 ≤ 1 / 4` and `k2SolMinus < k2SolPlus`). -/
theorem k2SolMinus_ne_one_of_lt {q : ℕ} (hq : 3 ≤ q) {b : ℝ}
    (hb : 1 + 2 * Real.sqrt ((q : ℝ) - 1) < b) : k2SolMinus q b ≠ 1 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : 2 ≤ q := by omega
  have hbpos : 0 < b := by have := Real.sqrt_nonneg ((q : ℝ) - 1); linarith
  have hΔ : 4 * ((q : ℝ) - 1) < (b - 1) ^ 2 := (rpow_sub_one_sq_iff hq2 hbpos).1.mpr hb
  have haux := k2FactorPoly_roots_aux hq2 hΔ.le
  intro hm1
  have hprod := haux.2.2.1
  rw [hm1, mul_one] at hprod
  have hlt := haux.2.2.2.2.1 hΔ
  have hq1sq : 1 < ((q : ℝ) - 1) ^ 2 := by nlinarith
  have : 1 / ((q : ℝ) - 1) ^ 2 < 1 := div_lt_one (by positivity) |>.mpr hq1sq
  linarith

/-- **Exact coincidence criterion for `k2SolPlus`**: when $q \ge 3$ and
$b > 1 + 2\sqrt{q-1}$, we have `k2SolPlus q b = 1` if and only if $b = q + 1$.
(Equivalently, $\theta_P = (q + 1)^{1/(1-\alpha)}$.) -/
theorem k2SolPlus_eq_one_iff {q : ℕ} (hq : 3 ≤ q) {b : ℝ}
    (hb : 1 + 2 * Real.sqrt ((q : ℝ) - 1) < b) :
    k2SolPlus q b = 1 ↔ b = (q : ℝ) + 1 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : 2 ≤ q := by omega
  have hbpos : 0 < b := by have := Real.sqrt_nonneg ((q : ℝ) - 1); linarith
  have hΔ : 4 * ((q : ℝ) - 1) < (b - 1) ^ 2 := (rpow_sub_one_sq_iff hq2 hbpos).1.mpr hb
  have hfac := (k2FactorPoly_roots_aux hq2 hΔ.le).2.2.2.1 1
  refine ⟨fun h1 ↦ ?_, fun hbq ↦ ?_⟩
  · have hf0 : k2FactorPoly q b 1 = 0 := hfac.mpr (Or.inl h1.symm)
    have hqeq : (b - (q + 1)) * (b + q - 1) = 0 := by rw [k2FactorPoly_def] at hf0; linarith
    rcases mul_eq_zero.mp hqeq with h | h
    · exact sub_eq_zero.mp h
    · exfalso; have hs0 : 0 ≤ Real.sqrt ((q : ℝ) - 1) := Real.sqrt_nonneg _; linarith
  · have hf0 : k2FactorPoly q b 1 = 0 := by rw [k2FactorPoly_def, hbq]; ring
    rcases hfac.mp hf0 with hplus | hminus
    · exact hplus.symm
    · exact absurd hminus.symm (k2SolMinus_ne_one_of_lt hq hb)

/-- Exact characterization of the $I_1$-solution count for $k = 2$ (`k2ti`,
corrected for the $b = q + 1$ coincidence).
For $k = 2$, $q \ge 3$, $\alpha < 1$, and $\theta_P = \exp(\beta J_{P_0}) > 0$:
* If $\theta_P < \theta_{k=2}^c(q, \alpha)$, there is `1` TIGM on $I_1$.
* If $\theta_P = \theta_{k=2}^c(q, \alpha)$, there are `2` TIGMs on $I_1$.
* If $\theta_P > \theta_{k=2}^c(q, \alpha)$ and $\theta_P^{1-\alpha} \ne q + 1$, there are `3` TIGMs
  on $I_1$.
* If $\theta_P > \theta_{k=2}^c(q, \alpha)$ and $\theta_P^{1-\alpha} = q + 1$, `k2SolPlus`
  coincides with `1`, leaving only `2` TIGMs on $I_1$. -/
theorem theorem_k2ti_i1 {q : ℕ} [NeZero q] (hq : 3 ≤ q) (J_I₀ J_P₀ α β : ℝ) (hα : α < 1) :
    let θP := Real.exp (β * J_P₀); let b := θP ^ (1 - α)
    (θP < k2ThetaCrit q α →
      (transInvI1Solutions 2 q (Real.exp (β * J_I₀)) θP α).ncard = 1 ∧
      (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 1) ∧
    (θP = k2ThetaCrit q α →
      (transInvI1Solutions 2 q (Real.exp (β * J_I₀)) θP α).ncard = 2 ∧
      (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 2) ∧
    (k2ThetaCrit q α < θP → b ≠ (q : ℝ) + 1 →
      (transInvI1Solutions 2 q (Real.exp (β * J_I₀)) θP α).ncard = 3 ∧
      (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 3) ∧
    (k2ThetaCrit q α < θP → b = (q : ℝ) + 1 →
      (transInvI1Solutions 2 q (Real.exp (β * J_I₀)) θP α).ncard = 2 ∧
      (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 2) := by
  intro θP b
  have hq2 : 2 ≤ q := by omega
  let θI := Real.exp (β * J_I₀)
  have hθI : 0 < θI := Real.exp_pos _; have hθP : 0 < θP := Real.exp_pos _
  have hb : 0 < b := Real.rpow_pos_of_pos hθP _
  have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hm : (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard =
      (transInvI1Solutions 2 q θI θP α).ncard := by
    refine (Set.ncard_congr
      (s := transInvI1Solutions 2 q θI θP α) (t := transInvI1Measures 2 q J_I₀ J_P₀ α β)
      (fun _ hz ↦ transInvMeasure J_I₀ J_P₀ α β hz.2)
      (fun _ hz ↦ ⟨_, hz.2, hz.1, rfl⟩)
      (fun _ _ h₁ h₂ heq ↦ (transInvMeasure_eq_iff J_I₀ J_P₀ α β h₁.2 h₂.2).mp heq)
      (fun _ ⟨_, hz, hi, hμ⟩ ↦ ⟨_, ⟨hi, hz⟩, hμ.symm⟩)).symm
  have hsol_iff : ∀ t : ℝ, i1Vec (q := q) t ∈ transInvI1Solutions 2 q θI θP α ↔
      0 < t ∧ (t - 1) * k2FactorPoly q b t = 0 := fun t ↦ by
    change InInvariantI1 (i1Vec t) ∧ SatisfiesTransInvEq 2 θI θP α (i1Vec t) ↔ _
    rw [satisfiesTransInvEq_i1Vec_iff hq2 hθI hθP α t]
    exact ⟨fun ⟨_, ht, heq⟩ ↦ ⟨ht, (k2Eq_iff_mul_eq_zero hq2 hb ht).mp heq⟩,
      fun ⟨ht, heq⟩ ↦ ⟨⟨t, rfl⟩, ht, (k2Eq_iff_mul_eq_zero hq2 hb ht).mpr heq⟩⟩
  have hcard : ∀ S : Set ℝ,
      (∀ t, t ∈ S ↔ 0 < t ∧ (t - 1) * k2FactorPoly q b t = 0) →
      (transInvI1Solutions 2 q θI θP α).ncard = S.ncard := fun S hS ↦ by
    refine (Set.ncard_congr (s := S) (t := transInvI1Solutions 2 q θI θP α)
      (fun t _ ↦ i1Vec t) (fun t ht ↦ (hsol_iff t).mpr ((hS t).mp ht))
      (fun _ _ _ _ heq ↦ i1Vec_injective hq2 heq)
      (fun _ hz ↦ by
        obtain ⟨t, rfl⟩ := hz.1; exact ⟨t, (hS t).mpr ((hsol_iff t).mp hz), rfl⟩)).symm
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt hne ↦ ?_, fun hgt hbq ↦ ?_⟩
  · have hb_lt : b < 1 + 2 * Real.sqrt ((q : ℝ) - 1) := (lt_k2ThetaCrit_iff hα hθP).mp hlt
    have hΔlt : (b - 1) ^ 2 < 4 * ((q : ℝ) - 1) := (rpow_sub_one_sq_iff hq2 hb).2.2.mpr hb_lt
    have hcard1 := hcard {1} fun t ↦ by
      simp only [Set.mem_singleton_iff]
      refine ⟨fun h ↦ by rw [h]; exact ⟨one_pos, by ring⟩, fun ⟨htpos, hm0⟩ ↦ ?_⟩
      rcases mul_eq_zero.mp hm0 with h1 | hf
      · exact sub_eq_zero.mp h1
      · exfalso
        have hpos : 0 < k2FactorPoly q b t := by
          rw [k2FactorPoly_def]
          by_cases hb1 : b = 1
          · rw [hb1]; nlinarith [mul_pos hq1 htpos]
          · have h4pos : 0 < 4 * ((q : ℝ) - 1) ^ 2 := by positivity
            have hrem : 0 < (b - 1) ^ 2 * (4 * ((q : ℝ) - 1) - (b - 1) ^ 2) :=
              mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hb1)) (sub_pos.mpr hΔlt)
            have hid : 4 * ((q : ℝ) - 1) ^ 2 *
                (((q : ℝ) - 1) ^ 2 * t ^ 2 - ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) * t + 1) =
                (2 * ((q : ℝ) - 1) ^ 2 * t - ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1))) ^ 2 +
                  (b - 1) ^ 2 * (4 * ((q : ℝ) - 1) - (b - 1) ^ 2) := by ring
            have hprod_pos : 0 < 4 * ((q : ℝ) - 1) ^ 2 *
                (((q : ℝ) - 1) ^ 2 * t ^ 2 - ((b - 1) ^ 2 - 2 * ((q : ℝ) - 1)) * t + 1) := by
              rw [hid]; positivity
            exact (mul_pos_iff_of_pos_left h4pos).mp hprod_pos
        linarith
    rw [hm, hcard1, Set.ncard_singleton]; exact ⟨rfl, rfl⟩
  · have hbe : b = 1 + 2 * Real.sqrt ((q : ℝ) - 1) := (k2ThetaCrit_eq_iff hα hθP).mp heq
    have hΔeq : (b - 1) ^ 2 = 4 * ((q : ℝ) - 1) := (rpow_sub_one_sq_iff hq2 hb).2.1.mpr hbe
    have haux := k2FactorPoly_roots_aux hq2 hΔeq.ge
    have hroots := haux.2.2.2.2.2 hΔeq
    have hne1 : 1 / ((q : ℝ) - 1) ≠ 1 := fun h ↦ by
      have : (q : ℝ) - 1 = 1 := (div_eq_one_iff_eq hq1.ne').mp h |>.symm; linarith
    have hcard2 := hcard {1, 1 / ((q : ℝ) - 1)} fun t ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun ⟨_, hm0⟩ ↦ ?_⟩
      · rcases h with rfl | rfl
        · exact ⟨one_pos, by ring⟩
        · exact ⟨by positivity, by
            rw [(haux.2.2.2.1 _).mpr (Or.inl hroots.2.symm), mul_zero]⟩
      · rcases mul_eq_zero.mp hm0 with h1 | hf
        · exact Or.inl (sub_eq_zero.mp h1)
        · rcases haux.2.2.2.1 t |>.mp hf with hp | hn
          · exact Or.inr (hroots.2 ▸ hp)
          · exact Or.inr (hroots.1 ▸ hn)
    rw [hm, hcard2, Set.ncard_pair hne1.symm]; exact ⟨rfl, rfl⟩
  · have hb_gt : 1 + 2 * Real.sqrt ((q : ℝ) - 1) < b := (k2ThetaCrit_lt_iff hα hθP).mp hgt
    have hΔgt : 4 * ((q : ℝ) - 1) < (b - 1) ^ 2 := (rpow_sub_one_sq_iff hq2 hb).1.mpr hb_gt
    have haux := k2FactorPoly_roots_aux hq2 hΔgt.le
    have hlt := k2SolMinus_lt_k2SolPlus hq2 hΔgt
    have hne_p : k2SolPlus q b ≠ 1 := fun h ↦ hne ((k2SolPlus_eq_one_iff hq hb_gt).mp h)
    have hne_m : k2SolMinus q b ≠ 1 := k2SolMinus_ne_one_of_lt hq hb_gt
    have hcard3 := hcard {1, k2SolPlus q b, k2SolMinus q b} fun t ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun ⟨_, hm0⟩ ↦ ?_⟩
      · rcases h with rfl | rfl | rfl
        · exact ⟨one_pos, by ring⟩
        · exact ⟨k2SolPlus_pos hq2 hΔgt.le, by rw [(haux.2.2.2.1 _).mpr (Or.inl rfl), mul_zero]⟩
        · exact ⟨k2SolMinus_pos hq2 hΔgt.le, by rw [(haux.2.2.2.1 _).mpr (Or.inr rfl), mul_zero]⟩
      · rcases mul_eq_zero.mp hm0 with h1 | hf
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr ((haux.2.2.2.1 t).mp hf)
    rw [hm, hcard3, Set.ncard_insert_of_notMem, Set.ncard_pair hlt.ne']
    · exact ⟨rfl, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not; exact ⟨hne_p.symm, hne_m.symm⟩
  · have hb_gt : 1 + 2 * Real.sqrt ((q : ℝ) - 1) < b := (k2ThetaCrit_lt_iff hα hθP).mp hgt
    have hΔgt : 4 * ((q : ℝ) - 1) < (b - 1) ^ 2 := (rpow_sub_one_sq_iff hq2 hb).1.mpr hb_gt
    have haux := k2FactorPoly_roots_aux hq2 hΔgt.le
    have hp1 : k2SolPlus q b = 1 := (k2SolPlus_eq_one_iff hq hb_gt).mpr hbq
    have hne_m : k2SolMinus q b ≠ 1 := k2SolMinus_ne_one_of_lt hq hb_gt
    have hcard2 := hcard {1, k2SolMinus q b} fun t ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun ⟨_, hm0⟩ ↦ ?_⟩
      · rcases h with rfl | rfl
        · exact ⟨one_pos, by ring⟩
        · exact ⟨k2SolMinus_pos hq2 hΔgt.le, by rw [(haux.2.2.2.1 _).mpr (Or.inr rfl), mul_zero]⟩
      · rcases mul_eq_zero.mp hm0 with h1 | hf
        · exact Or.inl (sub_eq_zero.mp h1)
        · rcases (haux.2.2.2.1 t).mp hf with hp | hn
          · exact Or.inl (hp1 ▸ hp)
          · exact Or.inr hn
    rw [hm, hcard2, Set.ncard_pair hne_m.symm]; exact ⟨rfl, rfl⟩

/-- **Counterexample to the $k = 2$ threshold claim (`k2ti`)** at $\theta_P^{1-\alpha} = q + 1$:
for $k = 2$, $q = 3$, $\alpha = 0$, $\beta = 1$, $J_I = 0$, $J_P = \log 4$, we have
$\theta_P = 4 > 1 + 2\sqrt{2} = \theta_{k=2}^c$, yet $I_1$ yields only `2` distinct TIGMs
(not `3`), because `k2SolPlus 3 4 = 1`. -/
theorem counterexample_k2ti_coincidence_b_eq_q_add_one :
    let q := 3; let α : ℝ := 0; let β : ℝ := 1
    let J_I₀ : ℝ := 0; let J_P₀ : ℝ := Real.log 4
    k2ThetaCrit q α < Real.exp (β * J_P₀) ∧
      (transInvI1Solutions 2 q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α).ncard = 2 ∧
      (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 2 := by
  intro q α β J_I₀ J_P₀
  have hθP : Real.exp (β * J_P₀) = 4 := by dsimp [β, J_P₀]; rw [one_mul, Real.exp_log (by norm_num)]
  have hb4 : Real.exp (β * J_P₀) ^ (1 - α) = (q : ℝ) + 1 := by
    rw [hθP, show (1 - α) = 1 by norm_num [α], Real.rpow_one]; norm_num [q]
  have hgt : k2ThetaCrit q α < Real.exp (β * J_P₀) := by
    rw [k2ThetaCrit_lt_iff (by norm_num [α]) (Real.exp_pos _), hθP]
    rw [show (1 - α) = 1 by norm_num [α], Real.rpow_one]
    have hq2eq : ((q : ℝ) - 1) = 2 := by norm_num [q]
    have hs2 : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hq2eq]; linarith
  have hres := (theorem_k2ti_i1 (by decide : 3 ≤ q) J_I₀ J_P₀ α β (by norm_num [α])).2.2.2 hgt hb4
  exact ⟨hgt, hres.1, hres.2⟩

/-- Potts-permutation symmetry vector on $I_1$: places `t` on spin `c` (chosen outside `refPotts q`)
and `1` elsewhere, testing non-$I_1$ TIGMs from Potts symmetry. -/
@[expose] def pottsPermuteI1Vec {q : ℕ} (c : Fin q) (t : ℝ) (p : Bool × Fin q) : ℝ :=
  if p.2 = c then t else 1

/-- Definitional unfolding of `pottsPermuteI1Vec`. -/
theorem pottsPermuteI1Vec_def {q : ℕ} (c : Fin q) (t : ℝ) (p : Bool × Fin q) :
    pottsPermuteI1Vec c t p = if p.2 = c then t else 1 := rfl

/-- Evaluating `pottsPermuteI1Vec`. -/
@[simp, grind =] theorem pottsPermuteI1Vec_apply {q : ℕ} (c : Fin q) (t : ℝ)
    (p : Bool × Fin q) : pottsPermuteI1Vec c t p = if p.2 = c then t else 1 := rfl

/-- For `c ≠ refPotts q` and `t ≠ 1`, `pottsPermuteI1Vec c t` solves `SatisfiesTransInvEq` iff
$t^{-1}$ solves the $I_1$ equation (and lies outside $I_1$ whenever $q \ge 3$). -/
theorem satisfiesTransInvEq_pottsPermuteI1Vec_iff {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {c : Fin q} (hc : c ≠ refPotts q) {θ_I θ_P : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P) (α t : ℝ) :
    SatisfiesTransInvEq k θ_I θ_P α (pottsPermuteI1Vec c t) ↔
      0 < t ∧ t = ((t * θ_P ^ (1 - α) + q - 1) / (t + θ_P ^ (1 - α) + q - 2)) ^ k := by
  let b := θ_P ^ (1 - α); have hb : 0 < b := Real.rpow_pos_of_pos hθP _
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have haa : 0 < θ_I ^ α + θ_I ^ (-α) :=
    add_pos (Real.rpow_pos_of_pos hθI _) (Real.rpow_pos_of_pos hθI _)
  have hsymm : ∀ i : Bool, θ_I ^ (α * isingSpin i) + θ_I ^ (-(α * isingSpin i)) =
      θ_I ^ α + θ_I ^ (-α) := fun i ↦ by
    cases i <;> simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg_one, neg_neg, add_comm]
  have hcr : ∀ i : Bool, ∑ v : Fin q,
      (θ_I ^ (α * isingSpin i) * pottsPermuteI1Vec c t (true, v) +
        θ_I ^ (-(α * isingSpin i)) * pottsPermuteI1Vec c t (false, v)) =
      (θ_I ^ α + θ_I ^ (-α)) * (t + (q : ℝ) - 1) := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    have hrest : ∀ v ∈ Finset.univ.erase c,
        θ_I ^ (α * isingSpin i) * pottsPermuteI1Vec c t (true, v) +
          θ_I ^ (-(α * isingSpin i)) * pottsPermuteI1Vec c t (false, v) =
        θ_I ^ α + θ_I ^ (-α) := fun v hv ↦ by
      simp only [pottsPermuteI1Vec_apply, Finset.ne_of_mem_erase hv, ite_false, mul_one]
      exact hsymm i
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos q), Nat.cast_one]
    simp only [pottsPermuteI1Vec_apply, ite_true]; linear_combination t * hsymm i
  have hden : ∑ v ∈ Finset.univ.erase (refPotts q),
        (θ_I ^ (-α) * pottsPermuteI1Vec c t (true, v) +
          θ_I ^ α * pottsPermuteI1Vec c t (false, v)) +
      θ_P ^ (1 - α) * (θ_I ^ (-α) * pottsPermuteI1Vec c t (true, refPotts q) + θ_I ^ α) =
      (θ_I ^ α + θ_I ^ (-α)) * (t + b + (q : ℝ) - 2) := by
    have hcm : c ∈ Finset.univ.erase (refPotts q) := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
    rw [← Finset.add_sum_erase _ _ hcm]
    have hrest : ∀ v ∈ (Finset.univ.erase (refPotts q)).erase c,
        θ_I ^ (-α) * pottsPermuteI1Vec c t (true, v) +
          θ_I ^ α * pottsPermuteI1Vec c t (false, v) = θ_I ^ α + θ_I ^ (-α) := fun v hv ↦ by
      simp only [pottsPermuteI1Vec_apply, Finset.ne_of_mem_erase hv, ite_false, mul_one, add_comm]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hcm,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      show q - 1 - 1 = q - 2 by omega, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ q)]
    simp only [pottsPermuteI1Vec_apply, ite_true, hc.symm, ite_false, mul_one]; ring
  have href : pottsPermuteI1Vec c t (refSpin q) = 1 := by
    rw [pottsPermuteI1Vec_def, refSpin_def]; simp [hc.symm]
  refine ⟨fun h ↦ ?_, fun ⟨ht, heq⟩ ↦ ⟨fun uv ↦ ?_, href, fun ⟨i, j⟩ ↦ ?_⟩⟩
  · have ht : 0 < t := by simpa [pottsPermuteI1Vec_apply] using h.1 (true, c)
    have hden_pos : 0 < t + b + (q : ℝ) - 2 := by nlinarith
    have heq := h.2.2 (true, c)
    rw [operatorW_def] at heq; change _ = (_ / _) ^ k at heq
    rw [hcr true, hden] at heq
    simp only [pottsPermuteI1Vec_apply, ite_true] at heq
    have hnum : (θ_I ^ α + θ_I ^ (-α)) * (t + (q : ℝ) - 1) +
        (b - 1) * (θ_I ^ (α * isingSpin true) * t + θ_I ^ (-(α * isingSpin true)) * t) =
        (θ_I ^ α + θ_I ^ (-α)) * (t * b + (q : ℝ) - 1) := by
      linear_combination t * (b - 1) * hsymm true
    rw [hnum, mul_div_mul_left _ _ haa.ne'] at heq; exact ⟨ht, heq⟩
  · simp only [pottsPermuteI1Vec_apply]; split_ifs <;> [exact ht; exact one_pos]
  · have hden_pos : 0 < t + b + (q : ℝ) - 2 := by nlinarith
    rw [operatorW_def]; change _ = (_ / _) ^ k; rw [hcr i, hden]
    by_cases hj : j = c
    · subst hj; simp only [pottsPermuteI1Vec_apply, ite_true]
      have hnum : (θ_I ^ α + θ_I ^ (-α)) * (t + (q : ℝ) - 1) +
          (b - 1) * (θ_I ^ (α * isingSpin i) * t + θ_I ^ (-(α * isingSpin i)) * t) =
          (θ_I ^ α + θ_I ^ (-α)) * (t * b + (q : ℝ) - 1) := by
        linear_combination t * (b - 1) * hsymm i
      rw [hnum, mul_div_mul_left _ _ haa.ne']; exact heq
    · simp only [pottsPermuteI1Vec_apply, hj, ite_false, mul_one]
      have hnum : (θ_I ^ α + θ_I ^ (-α)) * (t + (q : ℝ) - 1) +
          (b - 1) * (θ_I ^ (α * isingSpin i) + θ_I ^ (-(α * isingSpin i))) =
          (θ_I ^ α + θ_I ^ (-α)) * (t + b + (q : ℝ) - 2) := by
        linear_combination (b - 1) * hsymm i
      rw [hnum, div_self (mul_pos haa hden_pos).ne', one_pow]

/-- Counterexample showing non-$I_1$ TIGMs at $k = 2$ and $\theta_P > \theta_{k=2}^c$: at
`q = 3, α = 0, β = 1, J_I = 0, J_P = log 4` (`b = q + 1 = 4`), there are only `2` TIGMs in $I_1$
(`1` and `i1Vec (1 / 4)`), yet `pottsPermuteI1Vec 0 4` gives a third distinct TIGM outside $I_1$. -/
theorem counterexample_k2ti_non_i1_potts_symmetry :
    let q := 3; let α : ℝ := 0; let β : ℝ := 1; let J_I₀ : ℝ := 0; let J_P₀ : ℝ := Real.log 4
    let z₁ : Bool × Fin q → ℝ := fun _ ↦ 1
    let z₂ : Bool × Fin q → ℝ := i1Vec (1 / 4)
    let z₃ : Bool × Fin q → ℝ := pottsPermuteI1Vec 0 4
    ¬ InInvariantI1 z₃ ∧
      ∃ (hz₁ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₁)
        (hz₂ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₂)
        (hz₃ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₃),
        transInvMeasure J_I₀ J_P₀ α β hz₁ ≠ transInvMeasure J_I₀ J_P₀ α β hz₂ ∧
        transInvMeasure J_I₀ J_P₀ α β hz₁ ≠ transInvMeasure J_I₀ J_P₀ α β hz₃ ∧
        transInvMeasure J_I₀ J_P₀ α β hz₂ ≠ transInvMeasure J_I₀ J_P₀ α β hz₃ := by
  intro q α β J_I₀ J_P₀ z₁ z₂ z₃
  have hθP : Real.exp (β * J_P₀) = 4 := by dsimp [β, J_P₀]; rw [one_mul, Real.exp_log (by norm_num)]
  have hb4 : (4 : ℝ) ^ (1 - α) = 4 := by rw [show (1 - α) = 1 by norm_num [α], Real.rpow_one]
  have hnotI1 : ¬ InInvariantI1 z₃ := by
    rintro ⟨t, ht⟩
    have h0 := congrFun ht (true, 0); have h1 := congrFun ht (true, 1)
    simp only [z₃, pottsPermuteI1Vec_apply, i1Vec_apply] at h0 h1
    have h0ne : (0 : Fin q) ≠ refPotts q := by dsimp [q]; decide
    have h1ne : (1 : Fin q) ≠ refPotts q := by dsimp [q]; decide
    have h10 : (1 : Fin q) ≠ 0 := by dsimp [q]; decide
    rw [ite_eq_right_iff.mpr fun e ↦ absurd e h0ne] at h0
    rw [ite_eq_right_iff.mpr fun e ↦ absurd e h1ne] at h1
    simp only [ite_true] at h0; simp only [h10, ite_false] at h1; linarith
  have hz₁ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₁ :=
    satisfiesTransInvEq_const_one 2 (Real.exp_pos _) (Real.exp_pos _) α
  have hz₂ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₂ := by
    rw [hθP]; exact (satisfiesTransInvEq_i1Vec_iff (by decide : 2 ≤ q) (Real.exp_pos _)
      (by norm_num) α (1 / 4)).mpr ⟨by norm_num, by rw [hb4]; norm_num [q]⟩
  have hz₃ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₃ := by
    rw [hθP]; exact (satisfiesTransInvEq_pottsPermuteI1Vec_iff (by decide : 3 ≤ q)
      (by decide : (0 : Fin 3) ≠ refPotts 3) (Real.exp_pos _) (by norm_num) α 4).mpr
      ⟨by norm_num, by rw [hb4]; norm_num [q]⟩
  refine ⟨hnotI1, hz₁, hz₂, hz₃, ?_, ?_, ?_⟩
  · exact transInvMeasure_ne_of_ne _ _ _ _ hz₁ hz₂ fun h ↦ by
      have := congrFun h (true, 0)
      have h0ne : (0 : Fin q) ≠ refPotts q := by decide
      simp only [z₁, z₂, i1Vec_apply] at this
      rw [ite_eq_right_iff.mpr fun e ↦ absurd e h0ne] at this; norm_num at this
  · exact transInvMeasure_ne_of_ne _ _ _ _ hz₁ hz₃ fun h ↦ by
      have := congrFun h (true, 0)
      simp only [z₁, z₃, pottsPermuteI1Vec_apply, ite_true] at this; norm_num at this
  · exact transInvMeasure_ne_of_ne _ _ _ _ hz₂ hz₃ fun h ↦ by
      have := congrFun h (true, 0)
      have h0ne : (0 : Fin q) ≠ refPotts q := by decide
      simp only [z₂, z₃, i1Vec_apply, pottsPermuteI1Vec_apply, ite_true] at this
      rw [ite_eq_right_iff.mpr fun e ↦ absurd e h0ne] at this; norm_num at this

end SubcaseK2

/-! ### Limiting models (Remark `com`) and Preston-vs-quadratic bridge (Remark `compare`) -/

section RemarksComAndCompare

/-- Ising limit $\alpha = 1$ (`com`): at $\alpha = 1$, `J_P₀` decouples and there
is always at least one TIGM (`fun _ ↦ 1`). Moreover, in $I_1$ this is the unique TIGM, while
along `pureIsingVec` at $k = 2$ there exist $3$ distinct TIGMs whenever
$\theta_I > \sqrt{3}$ (`J_I₀ > (Real.log 3) / 2` for $\beta = 1$). -/
theorem remark_com_ising {q : ℕ} [NeZero q] (hq : 2 ≤ q) (J_I₀ J_P₀ β : ℝ) :
    (∃ z : Bool × Fin q → ℝ,
        SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) 1 z) ∧
    (∀ t : ℝ, SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) 1
        (i1Vec (q := q) t) → t = 1) ∧
    (3 < Real.exp (2 * (β * J_I₀)) →
      ∃ (z₁ z₂ z₃ : Bool × Fin q → ℝ)
        (hz₁ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) 1 z₁)
        (hz₂ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) 1 z₂)
        (hz₃ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) 1 z₃),
        transInvMeasure J_I₀ J_P₀ 1 β hz₁ ≠ transInvMeasure J_I₀ J_P₀ 1 β hz₂ ∧
        transInvMeasure J_I₀ J_P₀ 1 β hz₁ ≠ transInvMeasure J_I₀ J_P₀ 1 β hz₃ ∧
        transInvMeasure J_I₀ J_P₀ 1 β hz₂ ≠ transInvMeasure J_I₀ J_P₀ 1 β hz₃) := by
  let θI := Real.exp (β * J_I₀); let θP := Real.exp (β * J_P₀)
  have hθI : 0 < θI := Real.exp_pos _; have hθP : 0 < θP := Real.exp_pos _
  have hb : θP ^ (1 - (1 : ℝ)) = 1 := by simp
  refine ⟨⟨(fun _ : Bool × Fin q ↦ 1), satisfiesTransInvEq_const_one 2 hθI hθP 1⟩,
    fun t ht ↦ ?_, fun hI ↦ ?_⟩
  · rcases (satisfiesTransInvEq_i1Vec_iff hq hθI hθP 1 t).mp ht with ⟨_, heq⟩
    rw [hb] at heq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hden : 0 < t * ((q : ℝ) - 1) + 1 := by
      have ht0 := ((satisfiesTransInvEq_i1Vec_iff hq hθI hθP 1 t).mp ht).1; nlinarith
    have hr : (t * (1 + (q : ℝ) - 2) + 1) / (t * ((q : ℝ) - 1) + 1) = 1 := by
      rw [div_eq_one_iff_eq hden.ne']; ring
    rw [hr, one_pow] at heq; exact heq
  · have hθI2 : 3 < θI ^ 2 := by
      dsimp [θI]; rw [← Real.exp_nat_mul]; simpa [Nat.cast_ofNat] using hI
    let m := θI ^ 2 - 1
    have hm : 2 < m := by linarith
    have hD : 0 < m ^ 2 - 4 := by nlinarith
    let u₁ := (m - Real.sqrt (m ^ 2 - 4)) / 2; let u₂ := (m + Real.sqrt (m ^ 2 - 4)) / 2
    have hsq : Real.sqrt (m ^ 2 - 4) ^ 2 = m ^ 2 - 4 := Real.sq_sqrt hD.le
    have hrt_lt : Real.sqrt (m ^ 2 - 4) < m := calc
      Real.sqrt (m ^ 2 - 4) < Real.sqrt (m ^ 2) := Real.sqrt_lt_sqrt hD.le (by linarith)
      _ = m := Real.sqrt_sq (by linarith)
    have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith
    have hu₁_lt : u₁ < 1 := by
      have h1 : m - 2 < Real.sqrt (m ^ 2 - 4) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ m - 2)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      dsimp [u₁]; linarith
    have hu₂_gt : 1 < u₂ := by
      have h1 : 0 < Real.sqrt (m ^ 2 - 4) := Real.sqrt_pos.mpr hD
      dsimp [u₂]; linarith
    have hroot : ∀ u : ℝ, u ^ 2 - m * u + 1 = 0 →
        u ^ 2 = ((θI ^ (1 : ℝ) * u ^ 2 + θI ^ (-(1 : ℝ))) /
          (θI ^ (-(1 : ℝ)) * u ^ 2 + θI ^ (1 : ℝ))) ^ 2 := fun u hq0 ↦ by
      rw [Real.rpow_one, Real.rpow_neg_one]
      have hden : 0 < θI⁻¹ * u ^ 2 + θI := by positivity
      have hdiv : (θI * u ^ 2 + θI⁻¹) / (θI⁻¹ * u ^ 2 + θI) = u := by
        rw [div_eq_iff hden.ne']
        apply mul_left_cancel₀ hθI.ne'
        have hi : θI * θI⁻¹ = 1 := mul_inv_cancel₀ hθI.ne'
        calc θI * (θI * u ^ 2 + θI⁻¹) = θI ^ 2 * u ^ 2 + θI * θI⁻¹ := by ring
          _ = θI ^ 2 * u ^ 2 + 1 := by rw [hi]
          _ = u * (θI * θI⁻¹ * u ^ 2 + θI ^ 2) := by
                rw [hi]; dsimp [m] at hq0; nlinarith
          _ = θI * (u * (θI⁻¹ * u ^ 2 + θI)) := by ring
      rw [hdiv]
    have hz1 : SatisfiesTransInvEq 2 θI θP 1 (pureIsingVec (q := q) (u₁ ^ 2)) :=
      (satisfiesTransInvEq_pureIsingVec_iff 2 hθI hb).mpr
        ⟨sq_pos_of_pos hu₁_pos, hroot u₁ (by dsimp [u₁]; nlinarith [hsq])⟩
    have hz2 : SatisfiesTransInvEq 2 θI θP 1 (fun _ : Bool × Fin q ↦ 1) :=
      satisfiesTransInvEq_const_one 2 hθI hθP 1
    have hz3 : SatisfiesTransInvEq 2 θI θP 1 (pureIsingVec (q := q) (u₂ ^ 2)) :=
      (satisfiesTransInvEq_pureIsingVec_iff 2 hθI hb).mpr
        ⟨sq_pos_of_pos (zero_lt_one.trans hu₂_gt), hroot u₂ (by dsimp [u₂]; nlinarith [hsq])⟩
    refine ⟨pureIsingVec (q := q) (u₁ ^ 2), fun _ ↦ 1, pureIsingVec (q := q) (u₂ ^ 2),
      hz1, hz2, hz3, ?_, ?_, ?_⟩ <;>
      exact transInvMeasure_ne_of_ne _ _ _ _ _ _ fun h ↦ by
        have := congrFun h (true, 0); simp only [pureIsingVec_apply, ite_true] at this; nlinarith

/-- Potts limit $\alpha = 0$ (`com`): at $\alpha = 0$, $k = 2$, the model on $I_1$
has at least $3$ (resp. $2$, $1$) Gibbs measures for $\theta_P > 1 + 2\sqrt{q-1}$ (resp. $=$, $<$),
accounting for the $\theta_P = q + 1$ coincidence via `pottsPermuteI1Vec`. -/
theorem remark_com_potts {q : ℕ} [NeZero q] (hq : 3 ≤ q) (J_I₀ J_P₀ β : ℝ) :
    let θP := Real.exp (β * J_P₀); let θc := 1 + 2 * Real.sqrt ((q : ℝ) - 1)
    (θc < θP → ∃ (z₁ z₂ z₃ : Bool × Fin q → ℝ)
        (hz₁ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) θP 0 z₁)
        (hz₂ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) θP 0 z₂)
        (hz₃ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) θP 0 z₃),
        transInvMeasure J_I₀ J_P₀ 0 β hz₁ ≠ transInvMeasure J_I₀ J_P₀ 0 β hz₂ ∧
        transInvMeasure J_I₀ J_P₀ 0 β hz₁ ≠ transInvMeasure J_I₀ J_P₀ 0 β hz₃ ∧
        transInvMeasure J_I₀ J_P₀ 0 β hz₂ ≠ transInvMeasure J_I₀ J_P₀ 0 β hz₃) ∧
    (θP = θc → ∃ (z₁ z₂ : Bool × Fin q → ℝ)
        (hz₁ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) θP 0 z₁)
        (hz₂ : SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) θP 0 z₂),
        transInvMeasure J_I₀ J_P₀ 0 β hz₁ ≠ transInvMeasure J_I₀ J_P₀ 0 β hz₂) ∧
    (θP < θc → ∃ z₁ : Bool × Fin q → ℝ,
        SatisfiesTransInvEq 2 (Real.exp (β * J_I₀)) θP 0 z₁) := by
  intro θP θc
  have hq2 : 2 ≤ q := by omega
  have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq
  let θI := Real.exp (β * J_I₀)
  have hθI : 0 < θI := Real.exp_pos _; have hθP : 0 < θP := Real.exp_pos _
  have hb : θP ^ (1 - (0 : ℝ)) = θP := by simp
  refine ⟨fun hgt ↦ ?_, fun heq ↦ ?_, fun _ ↦
    ⟨(fun _ : Bool × Fin q ↦ 1), satisfiesTransInvEq_const_one 2 hθI hθP 0⟩⟩
  · have hΔ : 4 * ((q : ℝ) - 1) < (θP - 1) ^ 2 := (rpow_sub_one_sq_iff hq2 hθP).1.mpr hgt
    have haux := k2FactorPoly_roots_aux hq2 hΔ.le
    have hne_m : k2SolMinus q θP ≠ 1 := k2SolMinus_ne_one_of_lt hq hgt
    have hz₁ : SatisfiesTransInvEq 2 θI θP 0 (fun _ : Bool × Fin q ↦ 1) :=
      satisfiesTransInvEq_const_one 2 hθI hθP 0
    have hz₂ : SatisfiesTransInvEq 2 θI θP 0 (i1Vec (k2SolMinus q θP)) :=
      (satisfiesTransInvEq_i1Vec_iff hq2 hθI hθP 0 _).mpr ⟨k2SolMinus_pos hq2 hΔ.le, by
        rw [hb]; exact (k2Eq_iff_mul_eq_zero hq2 hθP (k2SolMinus_pos hq2 hΔ.le)).mpr
          (by rw [(haux.2.2.2.1 _).mpr (Or.inr rfl), mul_zero])⟩
    by_cases hbq : θP = (q : ℝ) + 1
    · have hm_inv_pos : 0 < (k2SolMinus q θP)⁻¹ := inv_pos.mpr (k2SolMinus_pos hq2 hΔ.le)
      have heq_m := ((satisfiesTransInvEq_i1Vec_iff hq2 hθI hθP 0 _).mp hz₂).2
      rw [hb] at heq_m
      have heq_inv : (k2SolMinus q θP)⁻¹ =
          (((k2SolMinus q θP)⁻¹ * θP + q - 1) / ((k2SolMinus q θP)⁻¹ + θP + q - 2)) ^ 2 := by
        have hm0 : k2SolMinus q θP ≠ 0 := (k2SolMinus_pos hq2 hΔ.le).ne'
        have hden1 : k2SolMinus q θP * ((q : ℝ) - 1) + θP ≠ 0 := by nlinarith
        have hden2 : (k2SolMinus q θP)⁻¹ + θP + q - 2 ≠ 0 := by nlinarith
        have hden2' : (k2SolMinus q θP)⁻¹ * θP + (q : ℝ) - 1 ≠ 0 := by nlinarith
        have hrat : (k2SolMinus q θP * (θP + q - 2) + 1) / (k2SolMinus q θP * (q - 1) + θP) =
            ((k2SolMinus q θP)⁻¹ + θP + q - 2) / ((k2SolMinus q θP)⁻¹ * θP + q - 1) := by
          rw [div_eq_div_iff hden1 hden2']; field_simp; ring
        rw [hrat, div_pow] at heq_m
        calc (k2SolMinus q θP)⁻¹ =
              ((((k2SolMinus q θP)⁻¹ + θP + q - 2) ^ 2 /
                ((k2SolMinus q θP)⁻¹ * θP + q - 1) ^ 2))⁻¹ := by rw [← heq_m]
          _ = (((k2SolMinus q θP)⁻¹ * θP + q - 1) / ((k2SolMinus q θP)⁻¹ + θP + q - 2)) ^ 2 := by
                rw [inv_div, div_pow]
      let c₀ : Fin q := ⟨0, by omega⟩
      have hc₀ : c₀ ≠ refPotts q := fun e ↦ by have : (0 : ℕ) = q - 1 := congrArg Fin.val e; omega
      have hz₃ : SatisfiesTransInvEq 2 θI θP 0 (pottsPermuteI1Vec c₀ (k2SolMinus q θP)⁻¹) :=
        (satisfiesTransInvEq_pottsPermuteI1Vec_iff hq hc₀ hθI hθP 0 _).mpr
          ⟨hm_inv_pos, by rw [hb]; exact heq_inv⟩
      refine ⟨fun _ ↦ 1, i1Vec (k2SolMinus q θP), pottsPermuteI1Vec c₀ (k2SolMinus q θP)⁻¹,
        hz₁, hz₂, hz₃, ?_, ?_, ?_⟩
      · exact transInvMeasure_ne_of_ne _ _ _ _ hz₁ hz₂ fun h ↦ hne_m <| by
          simpa [i1Vec_apply, hc₀] using (congrFun h (true, c₀)).symm
      · exact transInvMeasure_ne_of_ne _ _ _ _ hz₁ hz₃ fun h ↦ hne_m <| by
          have h1 := congrFun h (true, c₀); simp only [pottsPermuteI1Vec_apply, ite_true] at h1
          exact inv_eq_one.mp h1.symm
      · exact transInvMeasure_ne_of_ne _ _ _ _ hz₂ hz₃ fun h ↦ by
          let c₁ : Fin q := ⟨1, by omega⟩
          have hc₁₀ : c₁ ≠ c₀ := fun e ↦ by have : (1 : ℕ) = 0 := congrArg Fin.val e; omega
          have hc₁r : c₁ ≠ refPotts q := fun e ↦ by
            have : (1 : ℕ) = q - 1 := congrArg Fin.val e; omega
          have h1 := congrFun h (true, c₁)
          simp only [i1Vec_apply, hc₁r, ite_false, pottsPermuteI1Vec_apply, hc₁₀] at h1
          exact hne_m h1
    · have hne_p : k2SolPlus q θP ≠ 1 := fun h ↦ hbq ((k2SolPlus_eq_one_iff hq hgt).mp h)
      have hz₃ : SatisfiesTransInvEq 2 θI θP 0 (i1Vec (k2SolPlus q θP)) :=
        (satisfiesTransInvEq_i1Vec_iff hq2 hθI hθP 0 _).mpr ⟨k2SolPlus_pos hq2 hΔ.le, by
          rw [hb]; exact (k2Eq_iff_mul_eq_zero hq2 hθP (k2SolPlus_pos hq2 hΔ.le)).mpr
            (by rw [(haux.2.2.2.1 _).mpr (Or.inl rfl), mul_zero])⟩
      let c₀ : Fin q := ⟨0, by omega⟩
      have hc₀ : c₀ ≠ refPotts q := fun e ↦ by have : (0 : ℕ) = q - 1 := congrArg Fin.val e; omega
      refine ⟨fun _ ↦ 1, i1Vec (k2SolMinus q θP), i1Vec (k2SolPlus q θP), hz₁, hz₂, hz₃,
        ?_, ?_, ?_⟩ <;> refine transInvMeasure_ne_of_ne _ _ _ _ _ _ fun h ↦ ?_
      · exact hne_m (by simpa [i1Vec_apply, hc₀] using (congrFun h (true, c₀)).symm)
      · exact hne_p (by simpa [i1Vec_apply, hc₀] using (congrFun h (true, c₀)).symm)
      · exact (k2SolMinus_lt_k2SolPlus hq2 hΔ).ne (i1Vec_injective hq2 h)
  · have hΔ : (θP - 1) ^ 2 = 4 * ((q : ℝ) - 1) := (rpow_sub_one_sq_iff hq2 hθP).2.1.mpr heq
    have haux := k2FactorPoly_roots_aux hq2 hΔ.ge
    have hp_eq := (haux.2.2.2.2.2 hΔ).2
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    have hne1 : 1 / ((q : ℝ) - 1) ≠ 1 := fun h ↦ by
      have : (q : ℝ) - 1 = 1 := (div_eq_one_iff_eq hq1.ne').mp h |>.symm; linarith
    have hz₁ : SatisfiesTransInvEq 2 θI θP 0 (fun _ : Bool × Fin q ↦ 1) :=
      satisfiesTransInvEq_const_one 2 hθI hθP 0
    have hz₂ : SatisfiesTransInvEq 2 θI θP 0 (i1Vec (1 / ((q : ℝ) - 1))) :=
      (satisfiesTransInvEq_i1Vec_iff hq2 hθI hθP 0 _).mpr ⟨by positivity, by
        rw [hb]; exact (k2Eq_iff_mul_eq_zero hq2 hθP (by positivity)).mpr
          (by rw [(haux.2.2.2.1 _).mpr (Or.inl hp_eq.symm), mul_zero])⟩
    let c₀ : Fin q := ⟨0, by omega⟩
    have hc₀ : c₀ ≠ refPotts q := fun e ↦ by have : (0 : ℕ) = q - 1 := congrArg Fin.val e; omega
    refine ⟨fun _ ↦ 1, i1Vec (1 / ((q : ℝ) - 1)), hz₁, hz₂,
      transInvMeasure_ne_of_ne _ _ _ _ _ _ fun h ↦ hne1 ?_⟩
    simpa [i1Vec_apply, hc₀] using (congrFun h (true, c₀)).symm

/-- Preston-vs-quadratic threshold comparison for $k = 2$ (`compare`):
1. `thetaCrit 2 q α < k2ThetaCrit q α` for all $q \ge 3$ and $\alpha < 1$.
2. On the intermediate window $\theta_c(2, q, \alpha) < \theta_P < \theta_{k=2}^c(q, \alpha)$, both
   `theorem_nti_i1` and `theorem_k2ti_i1` agree on the unique TIGM on $I_1$ (`ncard = 1`),
   forcing Preston's threshold to place $A \notin [\eta_1, \eta_2]$ ($A < \eta_1$ or $A > \eta_2$).
3. At $\theta_P = \theta_{k=2}^c(q, \alpha)$, we have $x_1 = (b + q - 2)/(q - 1) < x_2 = b$ with
   $A = \eta_1 = f(x_1)$ (`ncard = 2`).
4. At $\theta_P^{1-\alpha} = q + 1$, we have $x_1 = (q + 1)/(q - 1) < x_2 = b + q - 2$ with
   $A = \eta_2 = f(x_2)$ (`ncard = 2`).
5. Whenever $\theta_P > \theta_{k=2}^c(q, \alpha)$ and $\theta_P^{1-\alpha} \ne q + 1$, both
   `theorem_nti_i1` and `theorem_k2ti_i1` yield `ncard = 3`, forcing $A \in (\eta_1, \eta_2)$. -/
theorem remark_compare_preston_iff_k2ti {q : ℕ} [NeZero q] (hq : 3 ≤ q) (J_I₀ J_P₀ α β : ℝ)
    (hα : α < 1) :
    let θP := Real.exp (β * J_P₀); let b := θP ^ (1 - α)
    let A := ((q : ℝ) - 1) ^ 2 / (b + q - 2) ^ 3
    let B := b * (b + q - 2) / ((q : ℝ) - 1)
    thetaCrit 2 q α < k2ThetaCrit q α ∧
    (thetaCrit 2 q α < θP → θP < k2ThetaCrit q α →
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        (∀ x, 0 < x → (PrestonCriticalEq B 2 x ↔ x = x₁ ∨ x = x₂)) ∧
        let η₁ := prestonCurve B 2 x₁
        let η₂ := prestonCurve B 2 x₂
        0 < η₁ ∧ η₁ < η₂ ∧ (A < η₁ ∨ η₂ < A) ∧
          (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 1) ∧
    (θP = k2ThetaCrit q α →
      let x₁ := (b + q - 2) / ((q : ℝ) - 1); let x₂ := b
      0 < x₁ ∧ x₁ < x₂ ∧ PrestonCriticalEq B 2 x₁ ∧ PrestonCriticalEq B 2 x₂ ∧
        A = prestonCurve B 2 x₁ ∧ (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 2) ∧
    (k2ThetaCrit q α < θP → b = (q : ℝ) + 1 →
      let x₁ := ((q : ℝ) + 1) / ((q : ℝ) - 1); let x₂ := b + q - 2
      0 < x₁ ∧ x₁ < x₂ ∧ PrestonCriticalEq B 2 x₁ ∧ PrestonCriticalEq B 2 x₂ ∧
        A = prestonCurve B 2 x₂ ∧ (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 2) ∧
    (k2ThetaCrit q α < θP → b ≠ (q : ℝ) + 1 →
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        (∀ x, 0 < x → (PrestonCriticalEq B 2 x ↔ x = x₁ ∨ x = x₂)) ∧
        let η₁ := prestonCurve B 2 x₁
        let η₂ := prestonCurve B 2 x₂
        0 < η₁ ∧ η₁ < η₂ ∧ A ∈ Set.Ioo η₁ η₂ ∧
          (transInvI1Measures 2 q J_I₀ J_P₀ α β).ncard = 3) := by
  intro θP b A B
  have hq2 : 2 ≤ q := by omega
  have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hθP : 0 < θP := Real.exp_pos _
  have hb : 0 < b := Real.rpow_pos_of_pos hθP _
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hs1 : 1 < Real.sqrt ((q : ℝ) - 1) := calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt ((q : ℝ) - 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsq1 : Real.sqrt ((q : ℝ) - 1) ^ 2 = (q : ℝ) - 1 := Real.sq_sqrt hq1.le
  have hbase_lt : (Real.sqrt (((q : ℝ) - 2) ^ 2 * ((2 : ℕ) - 1 : ℝ) ^ 2 +
        4 * ((q : ℝ) - 1) * ((2 : ℕ) + 1 : ℝ) ^ 2) -
      ((q : ℝ) - 2) * ((2 : ℕ) - 1 : ℝ)) / (2 * ((2 : ℕ) - 1 : ℝ)) <
      1 + 2 * Real.sqrt ((q : ℝ) - 1) := by
    norm_num
    have hrad : ((q : ℝ) - 2) ^ 2 + 36 * ((q : ℝ) - 1) <
        ((q : ℝ) + 4 * Real.sqrt ((q : ℝ) - 1)) ^ 2 := by
      have hdiff : ((q : ℝ) + 4 * Real.sqrt ((q : ℝ) - 1)) ^ 2 -
          (((q : ℝ) - 2) ^ 2 + 36 * ((q : ℝ) - 1)) =
          8 * Real.sqrt ((q : ℝ) - 1) * (Real.sqrt ((q : ℝ) - 1) - 1) ^ 2 := by
        linear_combination (32 - 8 * Real.sqrt ((q : ℝ) - 1)) * hsq1
      have hpos : 0 < 8 * Real.sqrt ((q : ℝ) - 1) * (Real.sqrt ((q : ℝ) - 1) - 1) ^ 2 :=
        mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hq1))
          (sq_pos_of_pos (sub_pos.mpr hs1))
      linarith
    have hrt : Real.sqrt (((q : ℝ) - 2) ^ 2 + 4 * ((q : ℝ) - 1) * 9) <
        (q : ℝ) + 4 * Real.sqrt ((q : ℝ) - 1) := by
      rw [show ((q : ℝ) - 2) ^ 2 + 4 * ((q : ℝ) - 1) * 9 =
          ((q : ℝ) - 2) ^ 2 + 36 * ((q : ℝ) - 1) by ring,
        ← Real.sqrt_sq (by positivity : 0 ≤ (q : ℝ) + 4 * Real.sqrt ((q : ℝ) - 1))]
      exact Real.sqrt_lt_sqrt (by positivity) hrad
    linarith
  have hcrit_lt : thetaCrit 2 q α < k2ThetaCrit q α := by
    rw [thetaCrit_def, k2ThetaCrit_def]
    refine Real.rpow_lt_rpow ?_ hbase_lt (one_div_pos.mpr h1α)
    norm_num
    have hrad0 : (q : ℝ) - 2 < Real.sqrt (((q : ℝ) - 2) ^ 2 + 4 * ((q : ℝ) - 1) * 9) := by
      calc (q : ℝ) - 2 = Real.sqrt (((q : ℝ) - 2) ^ 2) :=
            (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt (((q : ℝ) - 2) ^ 2 + 4 * ((q : ℝ) - 1) * 9) :=
            Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith
  have hnti := (theorem_nti_i1 (by decide : 1 ≤ 2) hq2 J_I₀ J_P₀ α β hα).2 (by decide)
  have hk2 := theorem_k2ti_i1 hq J_I₀ J_P₀ α β hα
  refine ⟨hcrit_lt, fun hgt1 hlt2 ↦ ?_, fun heq ↦ ?_, fun hgt hbq ↦ ?_, fun hgt hne ↦ ?_⟩
  · obtain ⟨x₁, x₂, hx₁, hx₁₂, hcrit, hη₁, hη₁₂, h3, h2, _⟩ := hnti hgt1
    let η₁ := prestonCurve B 2 x₁; let η₂ := prestonCurve B 2 x₂
    have hc1 := (hk2.1 hlt2).2
    refine ⟨x₁, x₂, hx₁, hx₁₂, hcrit, hη₁, hη₁₂, ?_, hc1⟩
    rcases lt_or_ge A η₁ with hA1 | hA1
    · exact Or.inl hA1
    · rcases eq_or_lt_of_le hA1 with hA1_eq | hA1'
      · exact absurd ((h2 (Or.inl hA1_eq.symm)).2) (by omega)
      · rcases lt_trichotomy A η₂ with hA2 | hA2_eq | hA2
        · exact absurd ((h3 ⟨hA1', hA2⟩).2) (by omega)
        · exact absurd ((h2 (Or.inr hA2_eq)).2) (by omega)
        · exact Or.inr hA2
  · have hbe : b = 1 + 2 * Real.sqrt ((q : ℝ) - 1) := (k2ThetaCrit_eq_iff hα hθP).mp heq
    have hΔ : (b - 1) ^ 2 = 4 * ((q : ℝ) - 1) := (rpow_sub_one_sq_iff hq2 hb).2.1.mpr hbe
    have hbq_pos : 0 < b + (q : ℝ) - 2 := by linarith
    have hx₁ : 0 < (b + q - 2) / ((q : ℝ) - 1) := div_pos hbq_pos hq1
    have hx₁₂ : (b + q - 2) / ((q : ℝ) - 1) < b := by
      rw [div_lt_iff₀ hq1]; nlinarith
    have hP1 : PrestonCriticalEq B 2 ((b + q - 2) / ((q : ℝ) - 1)) := by
      rw [prestonCriticalEq_def]; dsimp [B]; norm_num; field_simp; nlinarith [hΔ]
    have hP2 : PrestonCriticalEq B 2 b := by
      rw [prestonCriticalEq_def]; dsimp [B]; norm_num; field_simp; nlinarith [hΔ]
    have hA1 : A = prestonCurve B 2 ((b + q - 2) / ((q : ℝ) - 1)) := by
      rw [prestonCurve_def]; dsimp [A, B]
      have hnum_fac : 2 * (b + 2 * (q : ℝ) - 3) = (b - 1) * (b + 1) := by linarith [hΔ]
      have h1x : 1 + (b + q - 2) / ((q : ℝ) - 1) =
          (b + 2 * (q : ℝ) - 3) / ((q : ℝ) - 1) := by field_simp; ring
      have hBx : b * (b + q - 2) / ((q : ℝ) - 1) + (b + q - 2) / ((q : ℝ) - 1) =
          (b + 1) * (b + q - 2) / ((q : ℝ) - 1) := by ring
      have hb1_ne : b + 1 ≠ 0 := by linarith
      have hbq_ne : b + (q : ℝ) - 2 ≠ 0 := hbq_pos.ne'
      have hq1_ne : (q : ℝ) - 1 ≠ 0 := hq1.ne'
      have hrat : (1 + (b + q - 2) / ((q : ℝ) - 1)) /
          (b * (b + q - 2) / ((q : ℝ) - 1) + (b + q - 2) / ((q : ℝ) - 1)) =
          (b - 1) / (2 * (b + (q : ℝ) - 2)) := by
        rw [h1x, hBx, div_div_div_cancel_right₀ hq1_ne, div_eq_div_iff (mul_ne_zero hb1_ne hbq_ne)
          (mul_ne_zero two_ne_zero hbq_ne)]
        calc (b + 2 * (q : ℝ) - 3) * (2 * (b + (q : ℝ) - 2)) =
              (2 * (b + 2 * (q : ℝ) - 3)) * (b + (q : ℝ) - 2) := by ring
          _ = (b - 1) * (b + 1) * (b + (q : ℝ) - 2) := by rw [hnum_fac]
          _ = (b - 1) * ((b + 1) * (b + (q : ℝ) - 2)) := by ring
      rw [hrat, div_pow, div_div, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hΔ]
      have h4pos : 0 < 4 * (b + (q : ℝ) - 2) ^ 2 * ((b + (q : ℝ) - 2) / ((q : ℝ) - 1)) := by
        positivity
      field_simp
    exact ⟨hx₁, hx₁₂, hP1, hP2, hA1, (hk2.2.1 heq).2⟩
  · have hx₁ : 0 < ((q : ℝ) + 1) / ((q : ℝ) - 1) := div_pos (by linarith) hq1
    have hx₁₂ : ((q : ℝ) + 1) / ((q : ℝ) - 1) < b + q - 2 := by
      rw [div_lt_iff₀ hq1, hbq]; nlinarith
    have hP1 : PrestonCriticalEq B 2 (((q : ℝ) + 1) / ((q : ℝ) - 1)) := by
      rw [prestonCriticalEq_def]; dsimp [B]; rw [hbq]; norm_num
      have hq1_ne : (q : ℝ) - 1 ≠ 0 := hq1.ne'
      field_simp; ring
    have hP2 : PrestonCriticalEq B 2 (b + q - 2) := by
      rw [prestonCriticalEq_def]; dsimp [B]; rw [hbq]; norm_num
      have hq1_ne : (q : ℝ) - 1 ≠ 0 := hq1.ne'
      field_simp; ring
    have hA2 : A = prestonCurve B 2 (b + q - 2) := by
      rw [prestonCurve_def]; dsimp [A, B]
      have h2q1 : (0 : ℝ) < 2 * (q : ℝ) - 1 := by linarith
      rw [show b + (q : ℝ) - 2 = 2 * (q : ℝ) - 1 by rw [hbq]; ring, hbq]
      have hden_pos : 0 < ((q : ℝ) + 1) * (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) +
          (2 * (q : ℝ) - 1) := by positivity
      field_simp; ring
    exact ⟨hx₁, hx₁₂, hP1, hP2, hA2, (hk2.2.2.2 hgt hbq).2⟩
  · obtain ⟨x₁, x₂, hx₁, hx₁₂, hcrit, hη₁, hη₁₂, _, h2, h1⟩ := hnti (hcrit_lt.trans hgt)
    let η₁ := prestonCurve B 2 x₁; let η₂ := prestonCurve B 2 x₂
    have hc3 := (hk2.2.2.1 hgt hne).2
    refine ⟨x₁, x₂, hx₁, hx₁₂, hcrit, hη₁, hη₁₂, ?_, hc3⟩
    by_contra hnot
    rcases lt_or_ge A η₁ with hA1 | hA1
    · exact absurd ((h1 (Or.inl hA1)).2) (by omega)
    · rcases eq_or_lt_of_le hA1 with hA1_eq | hA1'
      · exact absurd ((h2 (Or.inl hA1_eq.symm)).2) (by omega)
      · rcases lt_trichotomy A η₂ with hA2 | hA2_eq | hA2
        · exact hnot ⟨hA1', hA2⟩
        · exact absurd ((h2 (Or.inr hA2_eq)).2) (by omega)
        · exact absurd ((h1 (Or.inr hA2)).2) (by omega)

end RemarksComAndCompare

end Papers.arxiv_2511_01507

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Akin, "One-dimensional $q$-state
   modified Potts model and its thermodynamic functions", arXiv:2504.17616 (v1),
   https://arxiv.org/abs/2504.17616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17616.Thermodynamics

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Critical Magnetic Field, Free-Energy Maximum, and Susceptibility Peaks

This module formalizes the external-field extremum and susceptibility peak properties in Section 4
of Hasan Akın, *One-dimensional $q$-state modified Potts model and its thermodynamic functions*
(`arXiv:2504.17616v1`): the critical field $h^*(\beta, J, q) = -\frac{1}{2}\ln(e^{2\beta J}(q-1))$
(line 660), the strict global maximum of `freeEnergy` in $h$, strict monotonicity and sign
switching of `magnetization` across $h^*$ (lines 666–668), and positivity, exact global peak height
$1/\beta = T$, and antiferromagnetic peak shift of `susceptibility` (lines 750–762).

## Main declarations

- `Papers.arxiv_2504_17616.criticalField`: critical magnetic field $h^*(\beta, J, q)$ (line 660).
- `Papers.arxiv_2504_17616.strictMono_magnetization_h`,
  `Papers.arxiv_2504_17616.magnetization_neg_of_lt`,
  `Papers.arxiv_2504_17616.magnetization_pos_of_gt`: monotonicity and sign of `magnetization`.
- `Papers.arxiv_2504_17616.largestEigenvalue_eq_mul_cosh`,
  `Papers.arxiv_2504_17616.freeEnergy_lt_criticalField`,
  `Papers.arxiv_2504_17616.isGreatest_freeEnergy_h`: strict global maximum of `freeEnergy` in $h$.
- `Papers.arxiv_2504_17616.susceptibility_pos`,
  `Papers.arxiv_2504_17616.isGreatest_susceptibility_h`,
  `Papers.arxiv_2504_17616.isGreatest_susceptibilityTemp_h`,
  `Papers.arxiv_2504_17616.susceptibility_peak_witness_antiferro`: positivity, global peak height
  $1/\beta = T$ increasing with $T$, and antiferromagnetic right shift ($J = -3, \beta = 0.9$).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17616

/-! ### 1. Critical Field, Free-Energy Global Maximum, and Magnetization Sign -/

section CriticalFieldAndFreeEnergy

/-- Critical external magnetic field $h^*(\beta, J, q) = -\frac{1}{2} \ln(e^{2\beta J}(q - 1))$
at which the bulk free energy attains its extreme value in $h$ (line 660). -/
def criticalField (β J : ℝ) (q : ℕ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (Real.exp (2 * β * J) * ((q : ℝ) - 1))

/-- Definitional unfolding of `criticalField`. -/
lemma criticalField_def (β J : ℝ) (q : ℕ) :
    criticalField β J q = -(1 / 2 : ℝ) * Real.log (Real.exp (2 * β * J) * ((q : ℝ) - 1)) := by
  rfl

private lemma cast_sub_one_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

private lemma pottsDenom_pos_two {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    0 < 1 + ((q : ℝ) - 1) * Real.exp x :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (cast_sub_one_pos hq).le (Real.exp_pos x).le)

private lemma cosh_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  have h1 : Real.exp (-(a + b)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hmul : 0 < (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) :=
    mul_pos (sub_pos.mpr h2) (sub_pos.mpr h1)
  have hprod1 : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod2 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith [show (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) =
    (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) by
    rw [mul_sub, mul_one, sub_mul, hprod1, hprod2]; ring]

private lemma one_lt_cosh_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 < Real.cosh x := by
  rw [← Real.cosh_zero, ← Real.cosh_abs x]
  exact cosh_strictMono_nonneg le_rfl (abs_pos.mpr hx)

/-- Expanded critical field formula $h^* = -\beta J - \frac{1}{2}\ln(q - 1)$ for `2 ≤ q`. -/
theorem criticalField_eq_sub {q : ℕ} (hq : 2 ≤ q) (β J : ℝ) :
    criticalField β J q = -β * J - (1 / 2 : ℝ) * Real.log ((q : ℝ) - 1) := by
  have hq1 := cast_sub_one_pos hq
  rw [criticalField_def, Real.log_mul (Real.exp_pos _).ne' hq1.ne', Real.log_exp]
  ring

/-- Normalization identity $(q - 1) \exp(2(h^* + J\beta)) = 1$ for `2 ≤ q`. -/
theorem exp_two_add_criticalField {q : ℕ} (hq : 2 ≤ q) (β J : ℝ) :
    ((q : ℝ) - 1) * Real.exp (2 * (criticalField β J q + J * β)) = 1 := by
  have hq1 := cast_sub_one_pos hq
  rw [criticalField_eq_sub hq,
    show 2 * (-β * J - (1 / 2 : ℝ) * Real.log ((q : ℝ) - 1) + J * β) =
      -Real.log ((q : ℝ) - 1) by ring,
    Real.exp_neg, Real.exp_log hq1, mul_inv_cancel₀ hq1.ne']

/-- At `h = criticalField β J q`, `magnetization` vanishes identically for `2 ≤ q`. -/
@[simp]
theorem magnetization_criticalField {q : ℕ} (hq : 2 ≤ q) (β J : ℝ) :
    magnetization β (criticalField β J q) J q = 0 := by
  rw [magnetization_def]
  have he : Real.exp (2 * (criticalField β J q + J * β)) * ((q : ℝ) - 1) = 1 := by
    rw [mul_comm]; exact exp_two_add_criticalField hq β J
  rw [he]
  ring

/-- For `2 ≤ q` and `β ≠ 0`, `magnetization β h J q = 0` iff `h = criticalField β J q`. -/
theorem magnetization_eq_zero_iff {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    magnetization β h J q = 0 ↔ h = criticalField β J q := by
  constructor
  · intro hm
    rw [magnetization_def] at hm
    have hd : (1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) * β ≠ 0 := by
      have hpos : 0 < 1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1) := by
        simpa [mul_comm] using pottsDenom_pos_two hq (2 * (h + J * β))
      exact mul_ne_zero hpos.ne' hβ
    have hnum : -1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1) = 0 :=
      (div_eq_zero_iff.mp hm).resolve_right hd
    have heq : Real.exp (2 * (h + J * β)) = ((q : ℝ) - 1)⁻¹ := by
      have hq1 := cast_sub_one_pos hq
      apply mul_right_cancel₀ hq1.ne'
      linarith [inv_mul_cancel₀ hq1.ne']
    have hlog := congrArg Real.log heq
    rw [Real.log_exp, Real.log_inv] at hlog
    rw [criticalField_eq_sub hq]
    linarith
  · rintro rfl
    exact magnetization_criticalField hq β J

/-- For `2 ≤ q` and `0 < β`, `magnetization β · J q` is strictly increasing in `h`
(lines 666–668). -/
theorem strictMono_magnetization_h {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) (J : ℝ) :
    StrictMono (fun h' : ℝ ↦ magnetization β h' J q) := by
  intro h₁ h₂ hlt
  dsimp only
  rw [magnetization_eq_sub (by omega) hβ.ne' h₁ J,
    magnetization_eq_sub (by omega) hβ.ne' h₂ J]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hβ)
  refine sub_lt_sub_left ?_ 1
  refine div_lt_div_of_pos_left (by norm_num) (pottsDenom_pos_two hq _) ?_
  gcongr
  exact cast_sub_one_pos hq

/-- Below `criticalField β J q`, magnetization is strictly negative (`2 ≤ q`, `0 < β`). -/
theorem magnetization_neg_of_lt {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) {h : ℝ} (J : ℝ)
    (hh : h < criticalField β J q) :
    magnetization β h J q < 0 := by
  simpa only [magnetization_criticalField hq β J] using strictMono_magnetization_h hq hβ J hh

/-- Above `criticalField β J q`, magnetization is strictly positive (`2 ≤ q`, `0 < β`). -/
theorem magnetization_pos_of_gt {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) {h : ℝ} (J : ℝ)
    (hh : criticalField β J q < h) :
    0 < magnetization β h J q := by
  simpa only [magnetization_criticalField hq β J] using strictMono_magnetization_h hq hβ J hh

/-- Closed-form difference in `largestEigenvalue` relative to `criticalField`:
for `2 ≤ q`, `largestEigenvalue q β h J = 2 * √(q - 1) * cosh (h - criticalField β J q)`. -/
theorem largestEigenvalue_eq_mul_cosh {q : ℕ} (hq : 2 ≤ q) (β h J : ℝ) :
    largestEigenvalue q β h J =
      2 * Real.sqrt ((q : ℝ) - 1) * Real.cosh (h - criticalField β J q) := by
  have hq1 := cast_sub_one_pos hq
  have hsq : Real.sqrt ((q : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hq1).ne'
  set u := h - criticalField β J q
  have hu : h + J * β = u - (1 / 2 : ℝ) * Real.log ((q : ℝ) - 1) := by
    rw [show u = h - criticalField β J q by rfl, criticalField_eq_sub hq]; ring
  have hu' : -h - J * β = -u + (1 / 2 : ℝ) * Real.log ((q : ℝ) - 1) := by linarith
  have hlog : Real.exp ((1 / 2 : ℝ) * Real.log ((q : ℝ) - 1)) = Real.sqrt ((q : ℝ) - 1) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq1]
    congr 1; ring
  rw [largestEigenvalue_eq_add, Real.cosh_eq, hu, hu', Real.exp_add, Real.exp_sub, hlog]
  rw [← mul_left_inj' hsq]
  have hmul := Real.mul_self_sqrt hq1.le
  calc
    (Real.exp (-u) * Real.sqrt ((q : ℝ) - 1) +
        ((q : ℝ) - 1) * (Real.exp u / Real.sqrt ((q : ℝ) - 1))) * Real.sqrt ((q : ℝ) - 1)
      = Real.exp (-u) * (Real.sqrt ((q : ℝ) - 1) * Real.sqrt ((q : ℝ) - 1)) +
          ((q : ℝ) - 1) * (Real.exp u / Real.sqrt ((q : ℝ) - 1) * Real.sqrt ((q : ℝ) - 1)) := by
        ring
    _ = (Real.exp u + Real.exp (-u)) * (Real.sqrt ((q : ℝ) - 1) * Real.sqrt ((q : ℝ) - 1)) := by
        rw [div_mul_cancel₀ _ hsq, hmul]; ring
    _ = 2 * Real.sqrt ((q : ℝ) - 1) * ((Real.exp u + Real.exp (-u)) / 2) *
          Real.sqrt ((q : ℝ) - 1) := by ring

/-- Global maximum value of `freeEnergy` in `h` at `criticalField β J q`:
$f(\beta, h^*, J, q) = -\frac{1}{\beta} \ln(2\sqrt{q - 1})$. -/
theorem freeEnergy_criticalField {q : ℕ} (hq : 2 ≤ q) (β J : ℝ) :
    freeEnergy β (criticalField β J q) J q = -(1 / β) * Real.log (2 * Real.sqrt ((q : ℝ) - 1)) := by
  rw [freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue, largestEigenvalue_eq_mul_cosh hq,
    sub_self, Real.cosh_zero, mul_one]

/-- Strict global maximality in `h` (line 660): for `2 ≤ q`, `0 < β`, and `h ≠ criticalField`,
`freeEnergy β h J q < freeEnergy β (criticalField β J q) J q`. -/
theorem freeEnergy_lt_criticalField {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) {h : ℝ} (J : ℝ)
    (hh : h ≠ criticalField β J q) :
    freeEnergy β h J q < freeEnergy β (criticalField β J q) J q := by
  have hq1 := cast_sub_one_pos hq
  rw [freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue,
    freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue, largestEigenvalue_eq_mul_cosh hq,
    largestEigenvalue_eq_mul_cosh hq, sub_self, Real.cosh_zero, mul_one]
  have hcosh : 1 < Real.cosh (h - criticalField β J q) :=
    one_lt_cosh_of_ne_zero (sub_ne_zero.mpr hh)
  have hsqrt : 0 < 2 * Real.sqrt ((q : ℝ) - 1) := by positivity
  have hlog : Real.log (2 * Real.sqrt ((q : ℝ) - 1)) <
      Real.log (2 * Real.sqrt ((q : ℝ) - 1) * Real.cosh (h - criticalField β J q)) :=
    Real.log_lt_log hsqrt (lt_mul_of_one_lt_right hsqrt hcosh)
  have hneg : -(1 / β) < 0 := neg_neg_of_pos (one_div_pos.mpr hβ)
  nlinarith

/-- Non-strict global bound `freeEnergy β h J q ≤ freeEnergy β (criticalField β J q) J q`. -/
theorem freeEnergy_le_criticalField {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) (h J : ℝ) :
    freeEnergy β h J q ≤ freeEnergy β (criticalField β J q) J q := by
  rcases eq_or_ne h (criticalField β J q) with rfl | hne
  · exact le_rfl
  · exact (freeEnergy_lt_criticalField hq hβ J hne).le

/-- The bulk free energy `fun h' ↦ freeEnergy β h' J q` attains its global maximum on `ℝ` at
`h = criticalField β J q` (line 660). -/
theorem isGreatest_freeEnergy_h {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) (J : ℝ) :
    IsGreatest (Set.range fun h' : ℝ ↦ freeEnergy β h' J q)
      (freeEnergy β (criticalField β J q) J q) :=
  ⟨⟨criticalField β J q, rfl⟩, by
    rintro _ ⟨h, rfl⟩
    exact freeEnergy_le_criticalField hq hβ h J⟩

end CriticalFieldAndFreeEnergy

/-! ### 2. Susceptibility Positivity, Peak Height $1/\beta = T$, and Peak Shift -/

section SusceptibilityPeaks

/-- For `2 ≤ q` and `0 < β`, `susceptibility β h J q` is strictly positive for all `h, J`. -/
theorem susceptibility_pos {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) (h J : ℝ) :
    0 < susceptibility β h J q := by
  rw [susceptibility_def]
  have hq1 := cast_sub_one_pos hq
  have hden : 0 < 1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1) := by
    simpa [mul_comm] using pottsDenom_pos_two hq (2 * (h + J * β))
  positivity

/-- Global upper bound on susceptibility: `susceptibility β h J q ≤ 1 / β` for `1 ≤ q`, `0 < β`. -/
theorem susceptibility_le_inv_beta {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) (h J : ℝ) :
    susceptibility β h J q ≤ 1 / β := by
  rw [susceptibility_def]
  set A := Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)
  have hA : 0 ≤ A := by
    have : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hq)
    positivity
  have hden : 0 < (1 + A) ^ 2 * β := by positivity
  rw [div_le_div_iff₀ hden hβ]
  nlinarith [sq_nonneg (A - 1)]

/-- At `h = criticalField β J q`, susceptibility attains its peak height `1 / β`. -/
@[simp]
theorem susceptibility_criticalField {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) (J : ℝ) :
    susceptibility β (criticalField β J q) J q = 1 / β := by
  rw [susceptibility_def]
  have he : Real.exp (2 * (criticalField β J q + J * β)) * ((q : ℝ) - 1) = 1 := by
    rw [mul_comm]; exact exp_two_add_criticalField hq β J
  rw [mul_assoc 4 _ _, he]
  field_simp [hβ.ne']
  ring

/-- `susceptibility β h J q = 1 / β` iff `h = criticalField β J q` (`2 ≤ q`, `0 < β`). -/
theorem susceptibility_eq_inv_beta_iff {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) (h J : ℝ) :
    susceptibility β h J q = 1 / β ↔ h = criticalField β J q := by
  constructor
  · intro heq
    rw [susceptibility_def] at heq
    set A := Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)
    have hA : 0 < A := mul_pos (Real.exp_pos _) (cast_sub_one_pos hq)
    have hden : 0 < (1 + A) ^ 2 * β := by positivity
    have hmul := (div_eq_div_iff hden.ne' hβ.ne').mp heq
    have hsq : (A - 1) ^ 2 = 0 := by nlinarith
    have hA1 : A = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hexp : Real.exp (2 * (h + J * β)) = ((q : ℝ) - 1)⁻¹ := by
      have hq1 := cast_sub_one_pos hq
      apply mul_right_cancel₀ hq1.ne'
      dsimp only [A] at hA1
      linarith [inv_mul_cancel₀ hq1.ne']
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_inv] at hlog
    rw [criticalField_eq_sub hq]
    linarith
  · rintro rfl
    exact susceptibility_criticalField hq hβ J

/-- The magnetic susceptibility `fun h' ↦ susceptibility β h' J q` achieves its global maximum
`1 / β` on `ℝ` at `h = criticalField β J q` (`2 ≤ q`, `0 < β`). -/
theorem isGreatest_susceptibility_h {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) (J : ℝ) :
    IsGreatest (Set.range fun h' : ℝ ↦ susceptibility β h' J q) (1 / β) :=
  ⟨⟨criticalField β J q, susceptibility_criticalField hq hβ J⟩, by
    rintro _ ⟨h, rfl⟩
    exact susceptibility_le_inv_beta (by omega) hβ h J⟩

/-- Temperature form of global susceptibility maximum (lines 750–752, 760–762): for `2 ≤ q`
and `0 < T`, the peak height of `susceptibilityTemp T · J q` is `T` (increasing with $T$). -/
theorem isGreatest_susceptibilityTemp_h {q : ℕ} (hq : 2 ≤ q) {T : ℝ} (hT : 0 < T) (J : ℝ) :
    IsGreatest (Set.range fun h' : ℝ ↦ susceptibilityTemp T h' J q) T := by
  have h1 := isGreatest_susceptibility_h hq (one_div_pos.mpr hT) J
  simpa [susceptibilityTemp_def, one_div_one_div] using h1

/-- Peak shift to the right (`0 < criticalField β J q`) in the antiferromagnetic case `J < 0`
whenever $\frac{1}{2}\ln(q - 1) < -\beta J$ (lines 752–753). -/
theorem criticalField_pos_of_neg_J {q : ℕ} (hq : 2 ≤ q) {β J : ℝ}
    (hshift : (1 / 2 : ℝ) * Real.log ((q : ℝ) - 1) < -(β * J)) :
    0 < criticalField β J q := by
  rw [criticalField_eq_sub hq]
  linarith

/-- Explicit verification of the antiferromagnetic peak comparison in Figure `Graph-SUS`
(`β = 0.9, J = -3`, `q = 22` vs `q = 44`, lines 752–757): both peaks lie at strictly positive
external field `h > 0`, the peak shifts left from `q = 22` to `q = 44`, and both share peak
height `10 / 9`. -/
theorem susceptibility_peak_witness_antiferro :
    0 < criticalField (9 / 10) (-3) 44 ∧
      criticalField (9 / 10) (-3) 44 < criticalField (9 / 10) (-3) 22 ∧
      susceptibility (9 / 10) (criticalField (9 / 10) (-3) 22) (-3) 22 = 10 / 9 ∧
      susceptibility (9 / 10) (criticalField (9 / 10) (-3) 44) (-3) 44 = 10 / 9 := by
  have hexp5 : (43 : ℝ) < Real.exp 5 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hp : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat] at hp
    norm_num at hp ⊢
    linarith
  have hlog43 : Real.log 43 < 5 := by
    have h := Real.log_lt_log (by norm_num) hexp5
    rwa [Real.log_exp] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply criticalField_pos_of_neg_J (by omega)
    norm_num at *
    linarith
  · rw [criticalField_eq_sub (by omega), criticalField_eq_sub (by omega)]
    have hlt : Real.log 21 < Real.log 43 := Real.log_lt_log (by norm_num) (by norm_num)
    norm_num at *
    linarith
  · rw [susceptibility_criticalField (by omega) (by norm_num)]
    norm_num
  · rw [susceptibility_criticalField (by omega) (by norm_num)]
    norm_num

end SusceptibilityPeaks

end Papers.arxiv_2504_17616

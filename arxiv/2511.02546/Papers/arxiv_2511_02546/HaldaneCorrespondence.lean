module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02546.WeightsAndDistributions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correspondence Between Haldane Statistics and $\alpha$-Statistics

Formalizes Section 4 of M. H. Naghizadeh Ardabili, Omid Yahyayi Monem,
M. Nattagh Najafi, and H. Mohammadzadeh, *Haldane-Inspired Generalized Statistics*
(`arXiv:2511.02546v1`, `BPT.tex:201-221`).

## Main declarations

* `haldaneTransformedEq`: transformed auxiliary equation
  $(1 + v_i)^{1 - \alpha} v_i^\alpha = (2z)^{-1} e^{\beta \epsilon_i}$ under
  $2 v_i = u_i + \alpha - 1$ (`BPT.tex:204-208`).
* `alphaAuxEq_iff_haldaneTransformedEq`, `haldaneTransformedEq_iff_haldaneRhoEq`: exact equivalence
  between `alphaAuxEq` at $(\alpha, z)$ and Haldane's `haldaneRhoEq` at $(g = \alpha, z' = 2z)$
  (`BPT.tex:206-210`).
* `alphaOccup_eq_inv_two_v_add_one`: occupation formula $n_i(\alpha) = (2 v_i + 1)^{-1}$
  (`BPT.tex:212`).
* `haldaneOccupEq_iff_alphaOccupEq`, `alphaOccup_haldane_correspondence`,
  `alphaOccup_haldane_correspondence_of_log`, `exists_haldaneOccup_of_alphaOccup`: exact
  correspondence tying `alphaOccupEq` and `haldaneOccupEq` at $g = \alpha$ and $z' = 2z$,
  establishing $n_i(\alpha, z) = n_H(\alpha, 2z) / (2 + (1 - 2\alpha) n_H(\alpha, 2z))$
  and repairing Eq. (22) (`BPT.tex:218`).
* `paperEq22Rhs`, `paper_eq22_counterexample`: explicit counterexample demonstrating the two
  discrepancies in Eq. (22) (`BPT.tex:215-218`) at genuine solutions of `alphaOccupEq` and
  `haldaneOccupEq`.
* `haldaneCorrespondence_nonvacuity_witness`: unconditional non-degenerate joint witness with
  $0 < \alpha < 1$ satisfying all equations of Section 4 simultaneously.

## Source correspondence

* Section 4 (`BPT.tex:201-221`): `haldaneTransformedEq`, `alphaAuxEq_iff_haldaneTransformedEq`,
  `haldaneTransformedEq_iff_haldaneRhoEq`, `alphaOccup_eq_inv_two_v_add_one`,
  `haldaneOccupEq_iff_alphaOccupEq`, `alphaOccup_haldane_correspondence`,
  `alphaOccup_haldane_correspondence_of_log`, `exists_haldaneOccup_of_alphaOccup`,
  `paper_eq22_counterexample`, `haldaneCorrespondence_nonvacuity_witness`.

## Formalization notes

* In `BPT.tex:215-218` (Eq. (22)), the paper writes $z^2$ instead of the
  effective fugacity $z' = 2z$ established in `BPT.tex:210`, and writes $(1 - g)$ instead of
  $(1 - 2g)$ in the denominator when substituting $\rho_i = n_H^{-1} - g$ into $(2v_i + 1)^{-1}$.
  `alphaOccup_haldane_correspondence` proves the exact identity
  $n_i(\alpha, z) = n_H(\alpha, 2z) / (2 + (1 - 2\alpha) n_H(\alpha, 2z))$, and
  `paper_eq22_counterexample` refutes the printed formula at
  $\alpha = g = 1, z = 1, \beta = 1, \epsilon = 0$.
-/

public section

namespace Papers.arxiv_2511_02546

/-- Transformed auxiliary equation
$(1 + v_i)^{1 - \alpha} v_i^\alpha = (2z)^{-1} e^{\beta \epsilon_i}$
obtained from `alphaAuxEq` via $2 v_i = u_i + \alpha - 1$ (`BPT.tex:208`). -/
@[expose] noncomputable def haldaneTransformedEq (alpha v beta eps z : ℝ) : Prop :=
  (1 + v) ^ (1 - alpha) * v ^ alpha = (2 * z)⁻¹ * Real.exp (beta * eps)

theorem haldaneTransformedEq_def (alpha v beta eps z : ℝ) :
    haldaneTransformedEq alpha v beta eps z ↔
      (1 + v) ^ (1 - alpha) * v ^ alpha = (2 * z)⁻¹ * Real.exp (beta * eps) :=
  Iff.rfl

/-- Under the change of variable $2 v_i = u_i + \alpha - 1$ (`BPT.tex:204`), `alphaAuxEq` is
equivalent to `haldaneTransformedEq` (`BPT.tex:208`). -/
theorem alphaAuxEq_iff_haldaneTransformedEq {alpha u v beta eps z : ℝ}
    (hv : 0 < v) (hv1 : 0 < 1 + v) (huv : 2 * v = u + alpha - 1) :
    alphaAuxEq alpha u beta eps z ↔ haldaneTransformedEq alpha v beta eps z := by
  rw [alphaAuxEq_def, haldaneTransformedEq]
  have hu_p1 : u + alpha + 1 = 2 * (1 + v) := by linarith
  have hu_m1 : u + alpha - 1 = 2 * v := by linarith
  rw [hu_p1, hu_m1, Real.mul_rpow (by norm_num) hv1.le, Real.mul_rpow (by norm_num) hv.le]
  have h2pow : (2 : ℝ) ^ (1 - alpha) * (2 : ℝ) ^ alpha = 2 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  have h_lhs :
      (2 : ℝ) ^ (1 - alpha) * (1 + v) ^ (1 - alpha) * ((2 : ℝ) ^ alpha * v ^ alpha) =
        2 * ((1 + v) ^ (1 - alpha) * v ^ alpha) := by
    calc
      (2 : ℝ) ^ (1 - alpha) * (1 + v) ^ (1 - alpha) * ((2 : ℝ) ^ alpha * v ^ alpha) =
          ((2 : ℝ) ^ (1 - alpha) * (2 : ℝ) ^ alpha) *
            ((1 + v) ^ (1 - alpha) * v ^ alpha) := by ring
      _ = 2 * ((1 + v) ^ (1 - alpha) * v ^ alpha) := by rw [h2pow]
  rw [h_lhs, mul_inv_rev]
  constructor
  · intro h
    linear_combination (1 / 2 : ℝ) * h
  · intro h
    linear_combination 2 * h

/-- `haldaneTransformedEq` coincides with Haldane's auxiliary equation `haldaneRhoEq` with
fractional parameter $g = \alpha$ and effective fugacity $z' = 2z$ (`BPT.tex:210`). -/
theorem haldaneTransformedEq_iff_haldaneRhoEq (alpha v beta eps z : ℝ) :
    haldaneTransformedEq alpha v beta eps z ↔
      haldaneRhoEq alpha v ((2 * z)⁻¹ * Real.exp (beta * eps)) := by
  rw [haldaneTransformedEq, haldaneRhoEq_def, mul_comm ((1 + v) ^ (1 - alpha))]

/-- Average occupation number in terms of $v_i$: $n_i(\alpha) = (2 v_i + 1)^{-1}$
(`BPT.tex:212`). -/
theorem alphaOccup_eq_inv_two_v_add_one {alpha u v : ℝ} (huv : 2 * v = u + alpha - 1) :
    (u + alpha)⁻¹ = (2 * v + 1)⁻¹ := by
  congr 1
  linarith

/-- Algebraic identity expressing $(2 v + 1)^{-1}$ in terms of $n_H = (v + \alpha)^{-1}$
(`BPT.tex:212-218`). -/
theorem inv_two_v_add_one_eq_haldane_ratio {alpha v nH : ℝ}
    (hv_alpha : v + alpha ≠ 0) (hv_2 : 2 * v + 1 ≠ 0)
    (hnH : nH = (v + alpha)⁻¹) :
    (2 * v + 1)⁻¹ = nH / (2 + (1 - 2 * alpha) * nH) := by
  rw [hnH]
  have hden : 2 + (1 - 2 * alpha) * (v + alpha)⁻¹ ≠ 0 := by
    intro h0
    have hmul := congrArg (fun x ↦ x * (v + alpha)) h0
    simp only [zero_mul] at hmul
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hv_alpha, mul_one] at hmul
    apply hv_2
    linarith
  rw [← one_div]
  apply (div_eq_div_iff hv_2 hden).mpr
  field_simp [hv_alpha]
  ring

private theorem alpha_mul_lt_one_of_bound {alpha nH : ℝ}
    (h_ub : alpha = 0 ∨ nH < alpha⁻¹) (ha0 : 0 ≤ alpha) : alpha * nH < 1 := by
  rcases h_ub with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · simp
    · calc
        alpha * nH < alpha * alpha⁻¹ := mul_lt_mul_of_pos_left hlt ha_pos
        _ = 1 := mul_inv_cancel₀ ha_pos.ne'

private theorem haldaneRhoEq_to_alphaOccupEq {alpha v beta eps gamma : ℝ} (hv : 0 < v) :
    haldaneRhoEq alpha v ((2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) ↔
      alphaOccupEq alpha (1 / (2 * v + 1)) beta eps gamma := by
  let u : ℝ := 2 * v + 1 - alpha
  have hu_pos : 0 < u + alpha := by dsimp [u]; linarith
  have hu_p1 : 0 < u + alpha + 1 := by dsimp [u]; linarith
  have hu_m1 : 0 < u + alpha - 1 := by dsimp [u]; linarith
  have huv : 2 * v = u + alpha - 1 := by dsimp [u]; ring
  have h_ua : u + alpha = 2 * v + 1 := by dsimp [u]; ring
  rw [← haldaneTransformedEq_iff_haldaneRhoEq,
    ← alphaAuxEq_iff_haldaneTransformedEq hv (by linarith) huv,
    ← alphaOccupEq_iff_alphaAuxEq hu_pos hu_p1 hu_m1, h_ua]

/-- Direct equivalence between Haldane's occupation equation `haldaneOccupEq` at $g = \alpha$
with effective fugacity $z' = 2 e^\gamma$ and the $\alpha$-statistics occupation equation
`alphaOccupEq` at $n_\alpha = n_H / (2 + (1 - 2\alpha) n_H)$ (`BPT.tex:204-218`). -/
theorem haldaneOccupEq_iff_alphaOccupEq {alpha nH beta eps gamma muH kT : ℝ}
    (hnH0 : 0 < nH) (hnH_ub : alpha * nH < 1)
    (hzeta : Real.exp ((eps - muH) / kT) = (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) :
    haldaneOccupEq alpha nH eps muH kT ↔
      alphaOccupEq alpha (nH / (2 + (1 - 2 * alpha) * nH)) beta eps gamma := by
  let v : ℝ := nH⁻¹ - alpha
  have hv : 0 < v := by
    dsimp [v]
    have hmul : alpha < nH⁻¹ := by
      have := mul_lt_mul_of_pos_right hnH_ub (inv_pos.mpr hnH0)
      simpa [mul_assoc, mul_inv_cancel₀ hnH0.ne'] using this
    linarith
  have hva : v + alpha = nH⁻¹ := by dsimp [v]; ring
  have h_nH : nH = 1 / (v + alpha) := by rw [hva, one_div, inv_inv]
  have h_ratio : 1 / (2 * v + 1) = nH / (2 + (1 - 2 * alpha) * nH) := by
    rw [one_div]
    exact inv_two_v_add_one_eq_haldane_ratio (by rw [hva]; exact (inv_pos.mpr hnH0).ne')
      (by linarith) (by rw [hva, inv_inv])
  calc
    haldaneOccupEq alpha nH eps muH kT
        ↔ haldaneOccupEq alpha (1 / (v + alpha)) eps muH kT := by rw [← h_nH]
    _ ↔ haldaneRhoEq alpha v (Real.exp ((eps - muH) / kT)) :=
      haldaneOccupEq_iff_haldaneRhoEq hv (by linarith) (by rw [hva]; exact inv_pos.mpr hnH0)
    _ ↔ haldaneRhoEq alpha v ((2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) := by rw [hzeta]
    _ ↔ alphaOccupEq alpha (1 / (2 * v + 1)) beta eps gamma :=
      haldaneRhoEq_to_alphaOccupEq hv
    _ ↔ alphaOccupEq alpha (nH / (2 + (1 - 2 * alpha) * nH)) beta eps gamma := by
      rw [h_ratio]

/-- Repaired correspondence theorem wiring `alphaOccupEq` and `haldaneOccupEq` directly for
$0 \le \alpha \le 1$: if $n_\alpha$ solves `alphaOccupEq` at $(\alpha, \beta, \epsilon, \gamma)$
and $n_H$ solves `haldaneOccupEq` at $g = \alpha$ and effective fugacity $z' = 2 e^\gamma$, then
$$n_\alpha = \frac{n_H}{2 + (1 - 2\alpha) n_H}$$
(`BPT.tex:204-218`, repairing Eq. (22) `\label{ngalpha}`). -/
theorem alphaOccup_haldane_correspondence {alpha nAlpha nH beta eps gamma muH kT : ℝ}
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hnA0 : 0 < nAlpha) (hnA1 : alpha = 0 ∨ nAlpha < 1)
    (hnH0 : 0 < nH) (hnH_ub : alpha = 0 ∨ nH < alpha⁻¹)
    (hoccA : alphaOccupEq alpha nAlpha beta eps gamma)
    (hoccH : haldaneOccupEq alpha nH eps muH kT)
    (hzeta : Real.exp ((eps - muH) / kT) = (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) :
    nAlpha = nH / (2 + (1 - 2 * alpha) * nH) := by
  have hub : alpha * nH < 1 := alpha_mul_lt_one_of_bound hnH_ub ha0
  let vH : ℝ := nH⁻¹ - alpha
  have hvH : 0 < vH := by
    dsimp [vH]
    have hmul : alpha < nH⁻¹ := by
      have := mul_lt_mul_of_pos_right hub (inv_pos.mpr hnH0)
      simpa [mul_assoc, mul_inv_cancel₀ hnH0.ne'] using this
    linarith
  have hvHa : vH + alpha = nH⁻¹ := by dsimp [vH]; ring
  have hnH_eq : nH = 1 / (vH + alpha) := by rw [hvHa, one_div, inv_inv]
  have hrhoH : haldaneRhoEq alpha vH ((2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) := by
    rw [← hzeta]
    refine (haldaneOccupEq_iff_haldaneRhoEq hvH (by linarith)
      (by rw [hvHa]; exact inv_pos.mpr hnH0)).mp ?_
    rwa [← hnH_eq]
  have hnA_lt1 : nAlpha < 1 := by
    rcases hnA1 with rfl | hlt
    · have hvH_eq := haldaneRhoEq_zero_iff.mp hrhoH
      have hexp_gt2 : 2 < Real.exp (beta * eps - gamma) := by
        have h1 : 1 < (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps) := by linarith
        rw [Real.exp_sub, div_eq_mul_inv]
        have h2 : (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps) =
            (Real.exp (beta * eps) * (Real.exp gamma)⁻¹) / 2 := by ring
        linarith
      have hnA_val := (alphaOccupEq_zero_iff hnA0.ne').mp hoccA
      rw [hnA_val]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · exact hlt
  let vA : ℝ := (nAlpha⁻¹ - 1) / 2
  have hvA : 0 < vA := by
    have hinv : 1 < nAlpha⁻¹ := (one_lt_inv₀ hnA0).mpr hnA_lt1
    dsimp [vA]; linarith
  have hnA_eq : nAlpha = 1 / (2 * vA + 1) := by
    dsimp [vA]
    rw [show 2 * ((nAlpha⁻¹ - 1) / 2) + 1 = nAlpha⁻¹ by ring, one_div, inv_inv]
  have hrhoA : haldaneRhoEq alpha vA ((2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) :=
    (haldaneRhoEq_to_alphaOccupEq hvA).mpr (by rwa [← hnA_eq])
  have hv_eq : vA = vH := by
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rw [haldaneRhoEq_zero_iff.mp hrhoA, haldaneRhoEq_zero_iff.mp hrhoH]
    · obtain ⟨v, _, huniq⟩ :=
        existsUnique_haldaneRho ha_pos ha1
          (by positivity : 0 < (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps))
      exact (huniq vA ⟨hvA, hrhoA⟩).trans (huniq vH ⟨hvH, hrhoH⟩).symm
  rw [hnA_eq, one_div, hv_eq]
  exact inv_two_v_add_one_eq_haldane_ratio (by rw [hvHa]; exact (inv_pos.mpr hnH0).ne')
    (by linarith) (by rw [hvHa, inv_inv])

/-- Logarithmic-parameterization form of `alphaOccup_haldane_correspondence` using
$(\epsilon - \mu_H) / (k T) = \beta \epsilon - \gamma - \ln 2$ (`BPT.tex:204-218`). -/
theorem alphaOccup_haldane_correspondence_of_log {alpha nAlpha nH beta eps gamma muH kT : ℝ}
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hnA0 : 0 < nAlpha) (hnA1 : alpha = 0 ∨ nAlpha < 1)
    (hnH0 : 0 < nH) (hnH_ub : alpha = 0 ∨ nH < alpha⁻¹)
    (hoccA : alphaOccupEq alpha nAlpha beta eps gamma)
    (hoccH : haldaneOccupEq alpha nH eps muH kT)
    (harg : (eps - muH) / kT = beta * eps - gamma - Real.log 2) :
    nAlpha = nH / (2 + (1 - 2 * alpha) * nH) := by
  refine alphaOccup_haldane_correspondence ha0 ha1 hnA0 hnA1 hnH0 hnH_ub hoccA hoccH ?_
  rw [harg, Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Given any $n_\alpha \in (0, 1)$ solving `alphaOccupEq`, the Haldane occupation number
$n_H = 2 n_\alpha / (1 - (1 - 2\alpha) n_\alpha)$ solves `haldaneOccupEq` at $g = \alpha$ and
effective fugacity $z' = 2 e^\gamma$ and satisfies the repaired Eq. (22) relation
(`BPT.tex:204-218`). -/
theorem exists_haldaneOccup_of_alphaOccup {alpha nAlpha beta eps gamma muH kT : ℝ}
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hnA0 : 0 < nAlpha) (hnA1 : nAlpha < 1)
    (hoccA : alphaOccupEq alpha nAlpha beta eps gamma)
    (hzeta : Real.exp ((eps - muH) / kT) = (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) :
    let nH : ℝ := 2 * nAlpha / (1 - (1 - 2 * alpha) * nAlpha)
    0 < nH ∧ (alpha = 0 ∨ nH < alpha⁻¹) ∧
      haldaneOccupEq alpha nH eps muH kT ∧
      nAlpha = nH / (2 + (1 - 2 * alpha) * nH) := by
  dsimp only
  have hden_pos : 0 < 1 - (1 - 2 * alpha) * nAlpha := by
    have h1 : 1 - 2 * alpha ≤ 1 := by linarith
    have h2 : (1 - 2 * alpha) * nAlpha ≤ nAlpha := mul_le_of_le_one_left hnA0.le h1
    linarith
  let nH : ℝ := 2 * nAlpha / (1 - (1 - 2 * alpha) * nAlpha)
  have hnH0 : 0 < nH := div_pos (by positivity) hden_pos
  have hub_mul : alpha * nH < 1 := by
    dsimp [nH]
    rw [mul_div_assoc', div_lt_one hden_pos]
    linarith
  have hnH_ub : alpha = 0 ∨ nH < alpha⁻¹ := by
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · exact Or.inl rfl
    · right
      calc
        nH = alpha⁻¹ * (alpha * nH) := by field_simp [ha_pos.ne']
        _ < alpha⁻¹ * 1 := mul_lt_mul_of_pos_left hub_mul (inv_pos.mpr ha_pos)
        _ = alpha⁻¹ := mul_one _
  have hden2_eq : 2 + (1 - 2 * alpha) * nH = 2 / (1 - (1 - 2 * alpha) * nAlpha) := by
    dsimp [nH]
    field_simp [hden_pos.ne']
    ring
  have h_ratio : nH / (2 + (1 - 2 * alpha) * nH) = nAlpha := by
    rw [hden2_eq]
    dsimp [nH]
    rw [div_div_div_cancel_right₀ hden_pos.ne']
    ring
  have hoccH : haldaneOccupEq alpha nH eps muH kT :=
    (haldaneOccupEq_iff_alphaOccupEq hnH0 hub_mul hzeta).mpr (by rwa [h_ratio])
  exact ⟨hnH0, hnH_ub, hoccH, h_ratio.symm⟩

/-- The right-hand side expression $n_H / (2 + (1 - g) n_H)$ printed in Eq. (22)
of `BPT.tex:218`. -/
@[expose] noncomputable def paperEq22Rhs (g nH : ℝ) : ℝ :=
  nH / (2 + (1 - g) * nH)

/-- Explicit counterexample showing that Eq. (22) of `BPT.tex:215-218` fails at $\alpha = g = 1$,
$z = 1$, $\beta = 1$, $\epsilon = 0$ (both with $z^2 = 1$ and with $z' = 2z = 2$) at genuine
solutions of `alphaOccupEq` and `haldaneOccupEq`, whereas the repaired correspondence formula
`alphaOccup_haldane_correspondence` holds identically. -/
theorem paper_eq22_counterexample :
    let alpha : ℝ := 1
    let beta : ℝ := 1
    let eps : ℝ := 0
    let gamma : ℝ := 0
    let z : ℝ := Real.exp gamma
    let kT : ℝ := 1
    let mu_2z : ℝ := Real.log 2
    let mu_z2 : ℝ := 0
    let u : ℝ := 1
    let v : ℝ := 1 / 2
    let nAlpha : ℝ := (u + alpha)⁻¹
    let nH_2z : ℝ := (v + alpha)⁻¹
    let nH_z2 : ℝ := (1 + alpha)⁻¹
    alphaOccupEq alpha nAlpha beta eps gamma ∧
      haldaneOccupEq alpha nH_2z eps mu_2z kT ∧
      haldaneOccupEq alpha nH_z2 eps mu_z2 kT ∧
      alphaAuxEq alpha u beta eps z ∧
      haldaneRhoEq alpha v ((2 * z)⁻¹ * Real.exp (beta * eps)) ∧
      haldaneRhoEq alpha 1 ((z ^ 2)⁻¹ * Real.exp (beta * eps)) ∧
      nAlpha = nH_2z / (2 + (1 - 2 * alpha) * nH_2z) ∧
      nAlpha ≠ paperEq22Rhs alpha nH_2z ∧
      nAlpha ≠ paperEq22Rhs alpha nH_z2 := by
  dsimp only
  have hlog2 : Real.exp ((0 - Real.log 2) / 1) = 1 / 2 := by
    rw [zero_sub, div_one, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [alphaOccupEq_one_iff]
    norm_num
  · rw [← one_div]
    refine (haldaneOccupEq_iff_haldaneRhoEq (by norm_num) (by norm_num) (by norm_num)).mpr ?_
    rw [haldaneRhoEq_one_iff, hlog2]
  · rw [← one_div]
    refine (haldaneOccupEq_iff_haldaneRhoEq (by norm_num) (by norm_num) (by norm_num)).mpr ?_
    rw [haldaneRhoEq_one_iff]
    norm_num
  · rw [alphaAuxEq_one_iff]
    norm_num
  · rw [haldaneRhoEq_def]
    norm_num
  · rw [haldaneRhoEq_def]
    norm_num
  · norm_num
  · norm_num [paperEq22Rhs]
  · norm_num [paperEq22Rhs]

/-- Unconditional non-degenerate joint witness with $0 < \alpha < 1$ ($\alpha = 1/3$, $v = 2$)
simultaneously satisfying `alphaOccupEq`, `alphaAuxEq`, `haldaneTransformedEq`,
`haldaneRhoEq`, `haldaneOccupEq`, and the repaired correspondence relation
$n_\alpha = n_H / (2 + (1 - 2\alpha) n_H)$. -/
theorem haldaneCorrespondence_nonvacuity_witness :
    ∃ (alpha u v nAlpha nH beta eps gamma muH kT : ℝ),
      0 < alpha ∧ alpha < 1 ∧
      0 < nAlpha ∧ nAlpha < 1 ∧
      0 < nH ∧ nH < alpha⁻¹ ∧
      0 < v ∧ 2 * v = u + alpha - 1 ∧
      nAlpha = (u + alpha)⁻¹ ∧ nH = (v + alpha)⁻¹ ∧
      Real.exp ((eps - muH) / kT) = (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps) ∧
      alphaOccupEq alpha nAlpha beta eps gamma ∧
      alphaAuxEq alpha u beta eps (Real.exp gamma) ∧
      haldaneTransformedEq alpha v beta eps (Real.exp gamma) ∧
      haldaneRhoEq alpha v ((2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) ∧
      haldaneOccupEq alpha nH eps muH kT ∧
      nAlpha = nH / (2 + (1 - 2 * alpha) * nH) := by
  let alpha : ℝ := 1 / 3
  let v : ℝ := 2
  let u : ℝ := 14 / 3
  let nAlpha : ℝ := 1 / 5
  let nH : ℝ := 3 / 7
  let beta : ℝ := 2
  let gamma : ℝ := 1
  let kT : ℝ := 1 / 2
  let zeta : ℝ := (3 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)
  let eps : ℝ := (1 + Real.log (2 * zeta)) / 2
  let muH : ℝ := (1 + Real.log 2) / 2
  have hzeta_pos : 0 < zeta := by dsimp [zeta]; positivity
  have hzeta_eq :
      Real.exp ((eps - muH) / kT) = (2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps) := by
    have h1 : (eps - muH) / kT = Real.log zeta := by
      dsimp [eps, muH, kT]
      rw [Real.log_mul (by norm_num) hzeta_pos.ne']
      ring
    have h2 : beta * eps = 1 + Real.log (2 * zeta) := by dsimp [beta, eps]; ring
    rw [h1, h2, Real.exp_log hzeta_pos, Real.exp_add, Real.exp_log (by positivity)]
    dsimp [gamma]
    field_simp [(Real.exp_pos 1).ne']
  have hrho : haldaneRhoEq alpha v ((2 * Real.exp gamma)⁻¹ * Real.exp (beta * eps)) := by
    rw [← hzeta_eq, haldaneRhoEq_def]
    have h1 : (eps - muH) / kT = Real.log zeta := by
      dsimp [eps, muH, kT]
      rw [Real.log_mul (by norm_num) hzeta_pos.ne']
      ring
    rw [h1, Real.exp_log hzeta_pos]
    dsimp [alpha, v, zeta]
    norm_num
    ring
  have htrans : haldaneTransformedEq alpha v beta eps (Real.exp gamma) :=
    (haldaneTransformedEq_iff_haldaneRhoEq alpha v beta eps (Real.exp gamma)).mpr hrho
  have haux : alphaAuxEq alpha u beta eps (Real.exp gamma) :=
    (alphaAuxEq_iff_haldaneTransformedEq (by dsimp [v]; norm_num) (by dsimp [v]; norm_num)
      (by dsimp [u, v, alpha]; norm_num)).mpr htrans
  have hoccA : alphaOccupEq alpha nAlpha beta eps gamma := by
    have hnA_eq : nAlpha = 1 / (u + alpha) := by dsimp [nAlpha, u, alpha]; norm_num
    rw [hnA_eq]
    exact (alphaOccupEq_iff_alphaAuxEq (by dsimp [u, alpha]; norm_num)
      (by dsimp [u, alpha]; norm_num) (by dsimp [u, alpha]; norm_num)).mpr haux
  have hoccH : haldaneOccupEq alpha nH eps muH kT := by
    have hnH_eq : nH = 1 / (v + alpha) := by dsimp [nH, v, alpha]; norm_num
    rw [hnH_eq]
    exact (haldaneOccupEq_iff_haldaneRhoEq (by dsimp [v]; norm_num) (by dsimp [v]; norm_num)
      (by dsimp [v, alpha]; norm_num)).mpr (by rwa [hzeta_eq])
  have hcorr : nAlpha = nH / (2 + (1 - 2 * alpha) * nH) := by
    dsimp [nAlpha, nH, alpha]; norm_num
  exact ⟨alpha, u, v, nAlpha, nH, beta, eps, gamma, muH, kT,
    by dsimp [alpha]; norm_num, by dsimp [alpha]; norm_num,
    by dsimp [nAlpha]; norm_num, by dsimp [nAlpha]; norm_num,
    by dsimp [nH]; norm_num, by dsimp [nH, alpha]; norm_num,
    by dsimp [v]; norm_num, by dsimp [u, v, alpha]; norm_num,
    by dsimp [nAlpha, u, alpha]; norm_num, by dsimp [nH, v, alpha]; norm_num,
    hzeta_eq, hoccA, haux, htrans, hrho, hoccH, hcorr⟩

end Papers.arxiv_2511_02546

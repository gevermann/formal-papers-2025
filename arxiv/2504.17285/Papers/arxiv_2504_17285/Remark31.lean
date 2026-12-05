module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.Remark31Bounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint Remarks (Remark 3.1) for the 3D Steady Tropical Climate Model

In Lean with standard axioms, this module formalizes Remark 3.1 (`\label{Rem3.1}`, lines 746–769 of
`main.tex`) of Dong–Zhang (`arXiv:2504.17285v1`), covering all four endpoint relaxations where a
strict inequality in `(A5)'`, `(A6)'`, `(A8)'`, `(A9)'`, `(A12)'`, `(A14)'`, `(A15)'`, `(A16)'`, or
`(A17)'` is replaced by equality together with a compensating asymptotic vanishing assumption:

1. **Remark 3.1(i)**: `β + γ = 3 / q + 3 / λ - 3` in `(A5)'`, `(A6)'`, `(A8)'`, `(A9)'` with
   `Y_{β,q,R_j} → 0` or `Z'_{γ,λ,R_j} → 0` (`liouville_remark_3_1_i`).
2. **Remark 3.1(ii)**: `α + 2β = 3 / p + 6 / q - 2` in `(A16)'`, `(A17)'` with `liminf X = 0`,
   `limsup (Y + Z') < ∞` or `limsup (X + Z') < ∞`, `liminf Y = 0` (`liouville_remark_3_1_ii`).
3. **Remark 3.1(iii)**: `α + 2γ = 3 / p + 6 / λ - 4` in `(A12)'`, `(A15)'` with `liminf X = 0`,
   `limsup (Y + Z') < ∞` or `limsup (X + Y) < ∞`, `liminf Z' = 0` (`liouville_remark_3_1_iii`).
4. **Remark 3.1(iv)**: `β + γ = 3 / q + 3 / λ - 3` in `(A14)'`, `(A15)'`, `(A17)'` with
   `liminf Y = 0`, `limsup (X + Z') < ∞` or `limsup (X + Y) < ∞`, `liminf Z' = 0`
   (`liouville_remark_3_1_iv`).

## Main declarations

* `Papers.«arxiv-2504.17285».IsRegimeAPrimeRemark31i`,
  `Papers.«arxiv-2504.17285».IsRegimeAPrimeRemark31ii`,
  `Papers.«arxiv-2504.17285».IsRegimeAPrimeRemark31iii`,
  `Papers.«arxiv-2504.17285».IsRegimeAPrimeRemark31iv`: endpoint parameter predicates.
* `Papers.«arxiv-2504.17285».liouville_remark_3_1_i` –
  `Papers.«arxiv-2504.17285».liouville_remark_3_1_iv`: Liouville-type theorems at the endpoint
  regimes of Remark 3.1.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 3, Remark 3.1
  (`\label{Rem3.1}`, lines 746–769).

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## 1. Endpoint Parameter Predicates for Remark 3.1 -/

/-- Endpoint regime of Remark 3.1(i): `(A5)'`, `(A6)'`, `(A8)'`, or `(A9)'` with equality
`β + γ = 3 / q + 3 / λ - 3`. -/
@[expose] def IsRegimeAPrimeRemark31i (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Icc (3 : ℝ) (9 / 2) ∧ β + γ = 3 / q + 3 / lam - 3 ∧
  ((q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
      α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
      α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1) ∨
   (q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧
      α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧ α + 2 * γ ≤ 3 / p + 6 / lam - 4) ∨
   (q ∈ Set.Icc (2 * conjExp p) 6 ∧ lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
      α + 2 * β ≤ 3 / p + 6 / q - 2 ∧ α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1) ∨
   (q ∈ Set.Icc (2 * conjExp p) 6 ∧ lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧
      α + 2 * β ≤ 3 / p + 6 / q - 2 ∧ α + 2 * γ ≤ 3 / p + 6 / lam - 4))

/-- Endpoint regime of Remark 3.1(ii): `(A16)'` or `(A17)'` with equality
`α + 2β = 3 / p + 6 / q - 2`. -/
@[expose] def IsRegimeAPrimeRemark31ii (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ q ∈ Set.Icc (2 * conjExp p) 6 ∧ α + 2 * β = 3 / p + 6 / q - 2 ∧
  ((lam ∈ Set.Ico (1 : ℝ) (6 / 5) ∧
      α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧
      β + (2 * lam / (6 - 3 * lam)) * γ ≤ (6 - q) / (2 * q)) ∨
   (lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
      α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1 ∧ β + γ < 3 / q + 3 / lam - 3))

/-- Endpoint regime of Remark 3.1(iii): `(A12)'` or `(A15)'` with equality
`α + 2γ = 3 / p + 6 / λ - 4`. -/
@[expose] def IsRegimeAPrimeRemark31iii (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧
  α + 2 * γ = 3 / p + 6 / lam - 4 ∧
  ((q ∈ Set.Ico (1 : ℝ) 2 ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
      (2 * q / (6 - q)) * β + γ ≤ (6 - 3 * lam) / (2 * lam)) ∨
   (q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
      β + γ < 3 / q + 3 / lam - 3))

/-- Endpoint regime of Remark 3.1(iv): `(A14)'`, `(A15)'`, or `(A17)'` with equality
`β + γ = 3 / q + 3 / λ - 3`. -/
@[expose] def IsRegimeAPrimeRemark31iv (p q lam α β γ : ℝ) : Prop :=
  p ∈ Set.Ioo (3 / 2 : ℝ) 3 ∧ β + γ = 3 / q + 3 / lam - 3 ∧
  ((q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
      α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧
      α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1) ∨
   (q ∈ Set.Ico (2 : ℝ) (2 * conjExp p) ∧ lam ∈ Set.Icc (6 * p / (5 * p - 3)) 2 ∧
      α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1 ∧ α + 2 * γ < 3 / p + 6 / lam - 4) ∨
   (q ∈ Set.Icc (2 * conjExp p) 6 ∧ lam ∈ Set.Ico (6 / 5 : ℝ) (6 * p / (5 * p - 3)) ∧
      α + 2 * β < 3 / p + 6 / q - 2 ∧ α + ((4 * p - 6) * lam / ((6 - 3 * lam) * p)) * γ ≤ 1))

/-! ## 2. Shared Sobolev Exponent Helper Lemmas -/

private lemma remark31_lam_bounds_of_ge {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam1 : 6 * p / (5 * p - 3) ≤ lam) (hlam2 : lam ≤ 2) :
    1 ≤ lam ∧ lam < 3 ∧ 2 * conjExp p ≤ 3 * lam / (3 - lam) ∧ 3 * lam / (3 - lam) ≤ 6 := by
  have hp5 : 0 < 5 * p - 3 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hden : 0 < 3 - lam := by linarith
  have h1 : 1 ≤ lam := le_trans ((le_div_iff₀ hp5).2 (by linarith)) hlam1
  refine ⟨h1, by linarith, ?_, (div_le_iff₀ hden).2 (by linarith)⟩
  rw [conjExp_def, le_div_iff₀ hden]
  have hmul : 6 * p ≤ lam * (5 * p - 3) := (div_le_iff₀ hp5).1 hlam1
  have h2 : 2 * p * (3 - lam) ≤ 3 * lam * (p - 1) := by linarith
  calc 2 * (p / (p - 1)) * (3 - lam) = (2 * p * (3 - lam)) / (p - 1) := by ring
    _ ≤ (3 * lam * (p - 1)) / (p - 1) := div_le_div_of_nonneg_right h2 hp1.le
    _ = 3 * lam := by field_simp

private lemma remark31_lam_bounds_of_mid {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam1 : 6 / 5 ≤ lam) (hlam2 : lam < 6 * p / (5 * p - 3)) :
    1 ≤ lam ∧ lam < 2 ∧ 2 ≤ 3 * lam / (3 - lam) ∧ 3 * lam / (3 - lam) < 2 * conjExp p ∧
      (4 * p - 6) * (3 * lam / (3 - lam)) / ((6 - 3 * lam / (3 - lam)) * p) =
        (4 * p - 6) * lam / ((6 - 3 * lam) * p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp5 : 0 < 5 * p - 3 := by linarith
  have hlt : lam * (5 * p - 3) < 6 * p := (lt_div_iff₀ hp5).1 hlam2
  have hlam_lt2 : lam < 2 := by
    by_contra hge; push Not at hge
    have hmul : 2 * (5 * p - 3) ≤ lam * (5 * p - 3) := mul_le_mul_of_nonneg_right hge hp5.le
    linarith
  have hden : 0 < 3 - lam := by linarith
  have hr2 : 2 ≤ 3 * lam / (3 - lam) := (le_div_iff₀ hden).2 (by linarith)
  have hr2p : 3 * lam / (3 - lam) < 2 * conjExp p := by
    rw [conjExp_def, div_lt_iff₀ hden]
    have hmul : 3 * lam * (p - 1) < 2 * p * (3 - lam) := by linarith
    calc 3 * lam = (3 * lam * (p - 1)) / (p - 1) := by field_simp
      _ < (2 * p * (3 - lam)) / (p - 1) := div_lt_div_of_pos_right hmul hp1
      _ = 2 * (p / (p - 1)) * (3 - lam) := by ring
  have hcoef : (4 * p - 6) * (3 * lam / (3 - lam)) / ((6 - 3 * lam / (3 - lam)) * p) =
      (4 * p - 6) * lam / ((6 - 3 * lam) * p) := by
    have heq_den : 6 - 3 * lam / (3 - lam) = (6 - 3 * lam) * 3 / (3 - lam) := by
      field_simp [hden.ne']; ring
    rw [heq_den]; field_simp [hden.ne', (by linarith : 6 - 3 * lam ≠ 0), hp0.ne']
  exact ⟨by linarith, hlam_lt2, hr2, hr2p, hcoef⟩

private lemma remark31_lam_bounds_of_low {p lam : ℝ} (hp : 3 / 2 < p)
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 6 / 5) :
    1 ≤ 3 * lam / (3 - lam) ∧ 3 * lam / (3 - lam) < 2 ∧
      (4 * p - 6) * (3 * lam / (3 - lam)) / ((6 - 3 * lam / (3 - lam)) * p) =
        (4 * p - 6) * lam / ((6 - 3 * lam) * p) ∧
      2 * (3 * lam / (3 - lam)) / (6 - 3 * lam / (3 - lam)) = 2 * lam / (6 - 3 * lam) := by
  have hp0 : 0 < p := by linarith
  have hlam_lt2 : lam < 2 := by linarith
  have hden : 0 < 3 - lam := by linarith
  have heq_den : 6 - 3 * lam / (3 - lam) = (6 - 3 * lam) * 3 / (3 - lam) := by
    field_simp [hden.ne']; ring
  have h6 : 6 - 3 * lam ≠ 0 := by linarith
  refine ⟨(le_div_iff₀ hden).2 (by linarith), (div_lt_iff₀ hden).2 (by linarith), ?_, ?_⟩
  · rw [heq_den]; field_simp [hden.ne', h6, hp0.ne']
  · rw [heq_den]; field_simp [hden.ne', h6]

private lemma remark31_exp_eq_r {q lam : ℝ} (hq : 0 < q) (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    3 / q + 3 / (3 * lam / (3 - lam)) - 2 = 3 / q + 3 / lam - 3 := by
  have hden : 3 - lam ≠ 0 := by linarith
  field_simp [hq.ne', hlam0.ne', hden]
  ring

private lemma remark31_p_r_eq {p lam : ℝ} (hp : 0 < p) (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    3 / p + 6 / (3 * lam / (3 - lam)) - 2 = 3 / p + 6 / lam - 4 := by
  have hden : 3 - lam ≠ 0 := by linarith
  field_simp [hp.ne', hlam0.ne', hden]
  ring

private lemma tendsto_annularZBar_zero_of_annularZPrime_zero {lam γ : ℝ} {R : ℕ → ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hR_pos : ∀ j, 0 < R j)
    {θ : Euc3 → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hZ'_lim : Filter.Tendsto (fun j ↦ annularZPrime γ lam (R j) θ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ annularZBar γ (3 * lam / (3 - lam)) (R j) θ) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using hZ'_lim.const_mul (poincareSobolevShell3Const lam))
    (fun j ↦ annularZBar_nonneg (hR_pos j).le θ)
    (fun j ↦ annularZBar_le_poincareSobolev_annularZPrime hlam1 hlam2 (hR_pos j) hθ)

private lemma lt_two_mul_conjExp_of_lt_three {p : ℝ} (hp1 : 3 / 2 < p) (hp3 : p < 3) :
    3 < 2 * conjExp p := by
  rw [conjExp_def]
  have hp_sub : 0 < p - 1 := by linarith
  have h1 : 3 / 2 < p / (p - 1) := (lt_div_iff₀ hp_sub).mpr (by linarith)
  linarith

private lemma two_le_two_mul_conjExp_of_p_le {p : ℝ} (hp1 : 1 < p) (_hp9 : p ≤ 9 / 2) :
    2 ≤ 2 * conjExp p := by
  rw [conjExp_def]
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have h1 : 1 ≤ p / (p - 1) := (one_le_div hp_sub).mpr (by linarith)
  linarith

private lemma alpha_le_three_div_p_sub_half_of_lt_three {p α : ℝ} (hp0 : 0 < p) (hp3 : p < 3)
    (hα : α ≤ 2 / p - 1 / 3) : α ≤ 3 / p - 1 / 2 := by
  have h1 : 1 / 3 < 2 / p := by rw [lt_div_iff₀ hp0]; linarith
  have h2 : 3 / p - 1 / 2 - (2 / p - 1 / 3) = 1 / p - 1 / 6 := by ring
  have h3 : 1 / 6 < 1 / p := by
    rw [div_lt_div_iff₀ (by norm_num) hp0]; linarith
  linarith

private lemma remark31_sobolev_r_setup {lam γ : ℝ} (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hγ : γ ≤ 3 / lam - 3 / 2) :
    let r := 3 * lam / (3 - lam)
    r ∈ Set.Icc (1 : ℝ) 6 ∧ γ ≤ 3 / r - 1 / 2 ∧
      0 < poincareSobolevShell3Const lam ∧ 0 < lam := by
  have hlam0 : 0 < lam := by linarith [hlam.1]
  have hden : 0 < 3 - lam := by linarith [hlam.2]
  have hr_mem : 3 * lam / (3 - lam) ∈ Set.Icc (1 : ℝ) 6 :=
    ⟨(le_div_iff₀ hden).2 (by linarith [hlam.1]), (div_le_iff₀ hden).2 (by linarith [hlam.2])⟩
  have heq : 3 / (3 * lam / (3 - lam)) - 1 / 2 = 3 / lam - 3 / 2 := by
    field_simp [hlam0.ne', hden.ne']; ring
  refine ⟨hr_mem, ?_, poincareSobolevShell3Const_pos lam, hlam0⟩
  rw [heq]; exact hγ

private lemma remark31_lt_three_setup {p lam α γ : ℝ}
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 3) (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ≤ 2 / p - 1 / 3) (hγ : γ ≤ 3 / lam - 3 / 2) :
    let r := 3 * lam / (3 - lam)
    3 / 2 < p ∧ p ≤ 9 / 2 ∧ 0 < p ∧ r ∈ Set.Icc (1 : ℝ) 6 ∧ γ ≤ 3 / r - 1 / 2 ∧
      0 < poincareSobolevShell3Const lam ∧ 0 < lam ∧ α ≤ 3 / p - 1 / 2 ∧
      (3 ≤ p → α ≤ 3 / p - 2 / 3) ∧ (p < 3 → α ≤ 2 / p - 1 / 3) ∧ 2 ≤ 2 * conjExp p := by
  have hp1 : 3 / 2 < p := hp.1
  have hp9 : p ≤ 9 / 2 := by linarith [hp.2]
  have hp0 : 0 < p := by linarith
  obtain ⟨hr_mem, hγ_r, hPS_pos, hlam0⟩ := remark31_sobolev_r_setup hlam hγ
  exact ⟨hp1, hp9, hp0, hr_mem, hγ_r, hPS_pos, hlam0,
    alpha_le_three_div_p_sub_half_of_lt_three hp0 hp.2 hα,
    fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2), fun _ ↦ hα,
    two_le_two_mul_conjExp_of_p_le (by linarith) hp9⟩

private lemma remark31_extract_seq_X_or_Y
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ} (p q lam α β γ : ℝ)
    (h_alt :
      (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u)) Filter.atTop = 0 ∧
       Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v + annularZPrime γ lam R θ))
         Filter.atTop < ⊤) ∨
      (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularZPrime γ lam R θ))
         Filter.atTop < ⊤ ∧
       Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v)) Filter.atTop = 0)) :
    ∃ (R : ℕ → ℝ) (M_X M_Y M_Z' : ℝ),
      (∀ j, 0 < R j) ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      0 ≤ M_X ∧ 0 ≤ M_Y ∧ 0 ≤ M_Z' ∧
      (∀ j, annularX α p (R j) u ≤ M_X) ∧
      (∀ j, annularY β q (R j) v ≤ M_Y) ∧
      (∀ j, annularZPrime γ lam (R j) θ ≤ M_Z') ∧
      (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
       Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0)) := by
  rcases h_alt with ⟨hX_lim, hYZ_sup⟩ | ⟨hXZ_sup, hY_lim⟩
  · obtain ⟨R, M, hR_pos, _, hR_top, hM_pos, hX_seq, hYZ_bdd⟩ :=
      exists_seq_of_liminf_zero_and_limsup_lt_top
        (fun _ hR ↦ annularX_nonneg hR.le u)
        (fun _ hR ↦ add_nonneg (annularY_nonneg hR.le v) (annularZPrime_nonneg hR.le θ))
        hX_lim hYZ_sup
    obtain ⟨M_X, hMX_nn, hX_bdd⟩ := exists_nonneg_bound_of_tendsto hX_seq
    refine ⟨R, M_X, M, M, hR_pos, hR_top, hMX_nn, hM_pos.le, hM_pos.le, hX_bdd,
      fun j ↦ by linarith [hYZ_bdd j, annularZPrime_nonneg (γ := γ) (lam := lam) (hR_pos j).le θ],
      fun j ↦ by linarith [hYZ_bdd j, annularY_nonneg (β := β) (q := q) (hR_pos j).le v],
      Or.inl hX_seq⟩
  · obtain ⟨R, M, hR_pos, _, hR_top, hM_pos, hY_seq, hXZ_bdd⟩ :=
      exists_seq_of_liminf_zero_and_limsup_lt_top
        (fun _ hR ↦ annularY_nonneg hR.le v)
        (fun _ hR ↦ add_nonneg (annularX_nonneg hR.le u) (annularZPrime_nonneg hR.le θ))
        hY_lim hXZ_sup
    obtain ⟨M_Y, hMY_nn, hY_bdd⟩ := exists_nonneg_bound_of_tendsto hY_seq
    refine ⟨R, M, M_Y, M, hR_pos, hR_top, hM_pos.le, hMY_nn, hM_pos.le,
      fun j ↦ by linarith [hXZ_bdd j, annularZPrime_nonneg (γ := γ) (lam := lam) (hR_pos j).le θ],
      hY_bdd,
      fun j ↦ by linarith [hXZ_bdd j, annularX_nonneg (α := α) (p := p) (hR_pos j).le u],
      Or.inr hY_seq⟩

private lemma remark31_extract_seq_X_or_Z
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hθ1 : ContDiff ℝ 1 θ)
    (p q α β γ : ℝ)
    (h_alt :
      (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u)) Filter.atTop = 0 ∧
       Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v + annularZPrime γ lam R θ))
         Filter.atTop < ⊤) ∨
      (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v))
         Filter.atTop < ⊤ ∧
       Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularZPrime γ lam R θ)) Filter.atTop = 0)) :
    ∃ (R : ℕ → ℝ) (M_X M_Y M_Z' : ℝ),
      (∀ j, 0 < R j) ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      0 ≤ M_X ∧ 0 ≤ M_Y ∧ 0 ≤ M_Z' ∧
      (∀ j, annularX α p (R j) u ≤ M_X) ∧
      (∀ j, annularY β q (R j) v ≤ M_Y) ∧
      (∀ j, annularZPrime γ lam (R j) θ ≤ M_Z') ∧
      (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
       Filter.Tendsto (fun j ↦ annularZBar γ (3 * lam / (3 - lam)) (R j) θ)
         Filter.atTop (nhds 0)) := by
  rcases h_alt with ⟨hX_lim, hYZ_sup⟩ | ⟨hXY_sup, hZ'_lim⟩
  · obtain ⟨R, M, hR_pos, _, hR_top, hM_pos, hX_seq, hYZ_bdd⟩ :=
      exists_seq_of_liminf_zero_and_limsup_lt_top
        (fun _ hR ↦ annularX_nonneg hR.le u)
        (fun _ hR ↦ add_nonneg (annularY_nonneg hR.le v) (annularZPrime_nonneg hR.le θ))
        hX_lim hYZ_sup
    obtain ⟨M_X, hMX_nn, hX_bdd⟩ := exists_nonneg_bound_of_tendsto hX_seq
    refine ⟨R, M_X, M, M, hR_pos, hR_top, hMX_nn, hM_pos.le, hM_pos.le, hX_bdd,
      fun j ↦ by linarith [hYZ_bdd j, annularZPrime_nonneg (γ := γ) (lam := lam) (hR_pos j).le θ],
      fun j ↦ by linarith [hYZ_bdd j, annularY_nonneg (β := β) (q := q) (hR_pos j).le v],
      Or.inl hX_seq⟩
  · obtain ⟨R, M, hR_pos, _, hR_top, hM_pos, hZ'_seq, hXY_bdd⟩ :=
      exists_seq_of_liminf_zero_and_limsup_lt_top
        (fun _ hR ↦ annularZPrime_nonneg hR.le θ)
        (fun _ hR ↦ add_nonneg (annularX_nonneg hR.le u) (annularY_nonneg hR.le v))
        hZ'_lim hXY_sup
    obtain ⟨M_Z', hMZ'_nn, hZ'_bdd⟩ := exists_nonneg_bound_of_tendsto hZ'_seq
    refine ⟨R, M, M, M_Z', hR_pos, hR_top, hM_pos.le, hM_pos.le, hMZ'_nn,
      fun j ↦ by linarith [hXY_bdd j, annularY_nonneg (β := β) (q := q) (hR_pos j).le v],
      fun j ↦ by linarith [hXY_bdd j, annularX_nonneg (α := α) (p := p) (hR_pos j).le u],
      hZ'_bdd,
      Or.inr (tendsto_annularZBar_zero_of_annularZPrime_zero hlam1 hlam2 hR_pos hθ1 hZ'_seq)⟩

private lemma remark31_extract_seq_Y_or_Z
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hθ1 : ContDiff ℝ 1 θ)
    (p q α β γ : ℝ)
    (h_alt :
      (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v)) Filter.atTop = 0 ∧
       Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularZPrime γ lam R θ))
         Filter.atTop < ⊤) ∨
      (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v))
         Filter.atTop < ⊤ ∧
       Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularZPrime γ lam R θ)) Filter.atTop = 0)) :
    ∃ (R : ℕ → ℝ) (M_X M_Y M_Z' : ℝ),
      (∀ j, 0 < R j) ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      0 ≤ M_X ∧ 0 ≤ M_Y ∧ 0 ≤ M_Z' ∧
      (∀ j, annularX α p (R j) u ≤ M_X) ∧
      (∀ j, annularY β q (R j) v ≤ M_Y) ∧
      (∀ j, annularZPrime γ lam (R j) θ ≤ M_Z') ∧
      (Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0) ∨
       Filter.Tendsto (fun j ↦ annularZBar γ (3 * lam / (3 - lam)) (R j) θ)
         Filter.atTop (nhds 0)) := by
  rcases h_alt with ⟨hY_lim, hXZ_sup⟩ | ⟨hXY_sup, hZ'_lim⟩
  · obtain ⟨R, M, hR_pos, _, hR_top, hM_pos, hY_seq, hXZ_bdd⟩ :=
      exists_seq_of_liminf_zero_and_limsup_lt_top
        (fun _ hR ↦ annularY_nonneg hR.le v)
        (fun _ hR ↦ add_nonneg (annularX_nonneg hR.le u) (annularZPrime_nonneg hR.le θ))
        hY_lim hXZ_sup
    obtain ⟨M_Y, hMY_nn, hY_bdd⟩ := exists_nonneg_bound_of_tendsto hY_seq
    refine ⟨R, M, M_Y, M, hR_pos, hR_top, hM_pos.le, hMY_nn, hM_pos.le,
      fun j ↦ by linarith [hXZ_bdd j, annularZPrime_nonneg (γ := γ) (lam := lam) (hR_pos j).le θ],
      hY_bdd,
      fun j ↦ by linarith [hXZ_bdd j, annularX_nonneg (α := α) (p := p) (hR_pos j).le u],
      Or.inl hY_seq⟩
  · obtain ⟨R, M, hR_pos, _, hR_top, hM_pos, hZ'_seq, hXY_bdd⟩ :=
      exists_seq_of_liminf_zero_and_limsup_lt_top
        (fun _ hR ↦ annularZPrime_nonneg hR.le θ)
        (fun _ hR ↦ add_nonneg (annularX_nonneg hR.le u) (annularY_nonneg hR.le v))
        hZ'_lim hXY_sup
    obtain ⟨M_Z', hMZ'_nn, hZ'_bdd⟩ := exists_nonneg_bound_of_tendsto hZ'_seq
    refine ⟨R, M, M, M_Z', hR_pos, hR_top, hM_pos.le, hM_pos.le, hMZ'_nn,
      fun j ↦ by linarith [hXY_bdd j, annularY_nonneg (β := β) (q := q) (hR_pos j).le v],
      fun j ↦ by linarith [hXY_bdd j, annularX_nonneg (α := α) (p := p) (hR_pos j).le u],
      hZ'_bdd,
      Or.inr (tendsto_annularZBar_zero_of_annularZPrime_zero hlam1 hlam2 hR_pos hθ1 hZ'_seq)⟩

/-! ## 3. Main Endpoint Theorems (`Remark 3.1(i)–(iv)`) -/

/-- **Remark 3.1(i) (`\label{Rem3.1}`):** In `(A5)'`, `(A6)'`, `(A8)'`, or `(A9)'` (`3 ≤ p ≤ 9/2`),
the strict inequality `β + γ < 3 / q + 3 / λ - 3` can be relaxed to equality
`β + γ = 3 / q + 3 / λ - 3` under the extra assumption `Y_{β,q,R_j} → 0` or `Z'_{γ,λ,R_j} → 0`. -/
theorem liouville_remark_3_1_i
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q lam α β γ : ℝ}
    (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2)) (hq : q ∈ Set.Icc (1 : ℝ) 6) (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3))
    (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j) (_hR_mono : StrictMono R)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX : Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0))
    (hY : ∃ L_y : ℝ, Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds L_y))
    (hZ' : ∃ L_z : ℝ, Filter.Tendsto (fun j ↦ annularZPrime γ lam (R j) θ) Filter.atTop (nhds L_z))
    (hA : IsRegimeAPrimeRemark31i p q lam α β γ)
    (hYZ'_zero : Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun j ↦ annularZPrime γ lam (R j) θ) Filter.atTop (nhds 0)) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  have hp1 : 3 / 2 < p := by linarith [hp.1]
  have hp9 : p ≤ 9 / 2 := hp.2
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  let r : ℝ := 3 * lam / (3 - lam)
  obtain ⟨hr_mem, hγ_r, hPS_pos, hlam0⟩ := remark31_sobolev_r_setup hlam hγ.2
  let C_PS : ℝ := poincareSobolevShell3Const lam
  obtain ⟨L_y, hY_lim⟩ := hY
  obtain ⟨L_z, hZ'_lim⟩ := hZ'
  obtain ⟨M_X, hMX_nn, hX_bdd⟩ := exists_nonneg_bound_of_tendsto hX
  obtain ⟨M_Y, hMY_nn, hY_bdd⟩ := exists_nonneg_bound_of_tendsto hY_lim
  obtain ⟨M_Z', hMZ'_nn, hZ'_bdd⟩ := exists_nonneg_bound_of_tendsto hZ'_lim
  have hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ C_PS * M_Z' := fun j ↦
    (annularZBar_le_poincareSobolev_annularZPrime hlam.1 hlam.2 (hR_pos j) hθ1).trans
      (mul_le_mul_of_nonneg_left (hZ'_bdd j) hPS_pos.le)
  have hYZ_lim : Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds 0) :=
    hYZ'_zero.elim Or.inl
      (fun hz ↦ Or.inr (tendsto_annularZBar_zero_of_annularZPrime_zero hlam.1 hlam.2 hR_pos hθ1 hz))
  have hα1 : α ≤ 3 / p - 1 / 2 := by linarith [hα.2]
  have hα2 : 3 ≤ p → α ≤ 3 / p - 2 / 3 := fun _ ↦ hα.2
  have hα3 : p < 3 → α ≤ 2 / p - 1 / 3 := fun hp3 ↦ by linarith [hp.1]
  have hq0 : 0 < q := by linarith [hq.1]
  have h2p' : 2 ≤ 2 * conjExp p := two_le_two_mul_conjExp_of_p_le (by linarith) hp9
  rcases hA with ⟨_, hbg, hbr⟩
  have hr_exp : β + γ = 3 / q + 3 / r - 2 := by
    dsimp [r]; rw [remark31_exp_eq_r hq0 hlam0 hlam.2]; exact hbg
  rcases hbr with ⟨hqm, hlm, h1, h2⟩ | ⟨hqm, hlm, h1, h2⟩ | ⟨hqm, hlm, h1, h2⟩ | ⟨hqm, hlm, h1, h2⟩
  · have hm := remark31_lam_bounds_of_mid hp1 hlm.1 hlm.2
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd (fun _ ↦ hX)
      (Or.inl ⟨hqm.2, h1⟩)
      (Or.inl ⟨hm.2.2.2.1, by rw [hm.2.2.2.2]; exact h2⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqm.1, hm.2.2.1, hr_exp, hYZ_lim⟩))))
  · have hm := remark31_lam_bounds_of_ge hp1 hlm.1 hlm.2
    have hα_r : α + 2 * γ ≤ 3 / p + 6 / r - 2 := by
      dsimp [r]; rw [remark31_p_r_eq (by linarith) hlam0 hlam.2]; exact h2
    have hr_br : (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
        (2 * conjExp p ≤ r ∧ α + 2 * γ < 3 / p + 6 / r - 2) ∨
        (2 * conjExp p ≤ r ∧ α + 2 * γ = 3 / p + 6 / r - 2 ∧
          (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
           Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds 0))) := by
      rcases lt_or_eq_of_le hα_r with hlt | heq
      · exact Or.inr (Or.inl ⟨hm.2.2.1, hlt⟩)
      · exact Or.inr (Or.inr ⟨hm.2.2.1, heq, Or.inl hX⟩)
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd (fun _ ↦ hX)
      (Or.inl ⟨hqm.2, h1⟩) hr_br
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqm.1, h2p'.trans hm.2.2.1, hr_exp, hYZ_lim⟩))))
  · have hm := remark31_lam_bounds_of_mid hp1 hlm.1 hlm.2
    have hq_br : (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
        (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2) ∨
        (2 * conjExp p ≤ q ∧ α + 2 * β = 3 / p + 6 / q - 2 ∧
          (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
           Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0))) := by
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inr (Or.inl ⟨hqm.1, hlt⟩)
      · exact Or.inr (Or.inr ⟨hqm.1, heq, Or.inl hX⟩)
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd (fun _ ↦ hX)
      hq_br (Or.inl ⟨hm.2.2.2.1, by rw [hm.2.2.2.2]; exact h2⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2p'.trans hqm.1, hm.2.2.1, hr_exp, hYZ_lim⟩))))
  · have hm := remark31_lam_bounds_of_ge hp1 hlm.1 hlm.2
    have hα_r : α + 2 * γ ≤ 3 / p + 6 / r - 2 := by
      dsimp [r]; rw [remark31_p_r_eq (by linarith) hlam0 hlam.2]; exact h2
    have hq_br : (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
        (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2) ∨
        (2 * conjExp p ≤ q ∧ α + 2 * β = 3 / p + 6 / q - 2 ∧
          (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
           Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0))) := by
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inr (Or.inl ⟨hqm.1, hlt⟩)
      · exact Or.inr (Or.inr ⟨hqm.1, heq, Or.inl hX⟩)
    have hr_br : (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
        (2 * conjExp p ≤ r ∧ α + 2 * γ < 3 / p + 6 / r - 2) ∨
        (2 * conjExp p ≤ r ∧ α + 2 * γ = 3 / p + 6 / r - 2 ∧
          (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
           Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds 0))) := by
      rcases lt_or_eq_of_le hα_r with hlt | heq
      · exact Or.inr (Or.inl ⟨hm.2.2.1, hlt⟩)
      · exact Or.inr (Or.inr ⟨hm.2.2.1, heq, Or.inl hX⟩)
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd (fun _ ↦ hX)
      hq_br hr_br
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2p'.trans hqm.1, h2p'.trans hm.2.2.1, hr_exp, hYZ_lim⟩))))

/-- **Remark 3.1(ii) (`\label{Rem3.1}`):** In `(A16)'` or `(A17)'` (`3/2 < p < 3`), the strict
inequality `α + 2β < 3 / p + 6 / q - 2` can be relaxed to equality `α + 2β = 3 / p + 6 / q - 2`
provided either `liminf X = 0 ∧ limsup (Y + Z') < +∞` or `limsup (X + Z') < +∞ ∧ liminf Y = 0`. -/
theorem liouville_remark_3_1_ii
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q lam α β γ : ℝ}
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 3) (hq : q ∈ Set.Icc (1 : ℝ) 6) (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3))
    (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    (hA : IsRegimeAPrimeRemark31ii p q lam α β γ)
    (h_alt :
      (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u)) Filter.atTop = 0 ∧
       Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v + annularZPrime γ lam R θ))
         Filter.atTop < ⊤) ∨
      (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularZPrime γ lam R θ))
         Filter.atTop < ⊤ ∧
       Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v)) Filter.atTop = 0)) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  let r : ℝ := 3 * lam / (3 - lam)
  let C_PS : ℝ := poincareSobolevShell3Const lam
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  obtain ⟨hp1, hp9, _, hr_mem, hγ_r, hPS_pos, hlam0, hα1, hα2, hα3, h2p'⟩ :=
    remark31_lt_three_setup hp hlam hα.2 hγ.2
  obtain ⟨R, M_X, M_Y, M_Z', hR_pos, hR_top, hMX_nn, hMY_nn, hMZ'_nn,
    hX_bdd, hY_bdd, hZ'_bdd, hXY_lim⟩ := remark31_extract_seq_X_or_Y p q lam α β γ h_alt
  have hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ C_PS * M_Z' := fun j ↦
    (annularZBar_le_poincareSobolev_annularZPrime hlam.1 hlam.2 (hR_pos j) hθ1).trans
      (mul_le_mul_of_nonneg_left (hZ'_bdd j) hPS_pos.le)
  have hq0 : 0 < q := by linarith [hq.1]
  rcases hA with ⟨_, hqm, hαβ, hbr⟩
  rcases hbr with ⟨hlm, h1, h2⟩ | ⟨hlm, h1, h2⟩
  · have hl := remark31_lam_bounds_of_low hp1 hlm.1 hlm.2
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd
      (fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2))
      (Or.inr (Or.inr ⟨hqm.1, hαβ, hXY_lim⟩))
      (Or.inl ⟨lt_of_lt_of_le hl.2.1 h2p', by rw [hl.2.2.1]; exact h1⟩)
      (Or.inr (Or.inr (Or.inl ⟨h2p'.trans hqm.1, hl.2.1,
        by rw [hl.2.2.2]; exact h2⟩)))
  · have hm := remark31_lam_bounds_of_mid hp1 hlm.1 hlm.2
    have hbg : β + γ < 3 / q + 3 / r - 2 := by
      dsimp [r]; rw [remark31_exp_eq_r hq0 hlam0 hlam.2]; exact h2
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd
      (fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2))
      (Or.inr (Or.inr ⟨hqm.1, hαβ, hXY_lim⟩))
      (Or.inl ⟨hm.2.2.2.1, by rw [hm.2.2.2.2]; exact h1⟩)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2p'.trans hqm.1, hm.2.2.1, hbg⟩))))

/-- **Remark 3.1(iii) (`\label{Rem3.1}`):** In `(A12)'` or `(A15)'` (`3/2 < p < 3`), the strict
inequality `α + 2γ < 3 / p + 6 / λ - 4` can be relaxed to equality `α + 2γ = 3 / p + 6 / λ - 4`
provided either `liminf X = 0 ∧ limsup (Y + Z') < +∞` or `limsup (X + Y) < +∞ ∧ liminf Z' = 0`. -/
theorem liouville_remark_3_1_iii
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q lam α β γ : ℝ}
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 3) (hq : q ∈ Set.Icc (1 : ℝ) 6) (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3))
    (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    (hA : IsRegimeAPrimeRemark31iii p q lam α β γ)
    (h_alt :
      (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u)) Filter.atTop = 0 ∧
       Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v + annularZPrime γ lam R θ))
         Filter.atTop < ⊤) ∨
      (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v))
         Filter.atTop < ⊤ ∧
       Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularZPrime γ lam R θ)) Filter.atTop = 0)) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  let r : ℝ := 3 * lam / (3 - lam)
  let C_PS : ℝ := poincareSobolevShell3Const lam
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  obtain ⟨hp1, hp9, hp0, hr_mem, hγ_r, hPS_pos, hlam0, hα1, hα2, hα3, h2p'⟩ :=
    remark31_lt_three_setup hp hlam hα.2 hγ.2
  have h3_2p' : 3 < 2 * conjExp p := lt_two_mul_conjExp_of_lt_three hp1 hp.2
  obtain ⟨R, M_X, M_Y, M_Z', hR_pos, hR_top, hMX_nn, hMY_nn, hMZ'_nn,
    hX_bdd, hY_bdd, hZ'_bdd, hXZ_lim⟩ :=
    remark31_extract_seq_X_or_Z hlam.1 hlam.2 hθ1 p q α β γ h_alt
  have hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ C_PS * M_Z' := fun j ↦
    (annularZBar_le_poincareSobolev_annularZPrime hlam.1 hlam.2 (hR_pos j) hθ1).trans
      (mul_le_mul_of_nonneg_left (hZ'_bdd j) hPS_pos.le)
  have hq0 : 0 < q := by linarith [hq.1]
  rcases hA with ⟨_, hlm, hαγ, hbr⟩
  have hm := remark31_lam_bounds_of_ge hp1 hlm.1 hlm.2
  have hαγ_r : α + 2 * γ = 3 / p + 6 / r - 2 := by
    dsimp [r]; rw [remark31_p_r_eq hp0 hlam0 hlam.2]; exact hαγ
  have hden : 3 - lam ≠ 0 := by linarith [hlam.2]
  have hlam_eq : (6 - r) / (2 * r) = (6 - 3 * lam) / (2 * lam) := by
    dsimp [r]; field_simp; ring
  rcases hbr with ⟨hqm, h1, h2⟩ | ⟨hqm, h1, h2⟩
  · refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd
      (fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2))
      (Or.inl ⟨lt_trans hqm.2 (lt_trans (by norm_num : (2 : ℝ) < 3) h3_2p'), h1⟩)
      (Or.inr (Or.inr ⟨hm.2.2.1, hαγ_r, hXZ_lim⟩))
      (Or.inr (Or.inl ⟨hqm.2, h2p'.trans hm.2.2.1, by rw [hlam_eq]; exact h2⟩))
  · have hbg : β + γ < 3 / q + 3 / r - 2 := by
      dsimp [r]; rw [remark31_exp_eq_r hq0 hlam0 hlam.2]; exact h2
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd
      (fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2))
      (Or.inl ⟨hqm.2, h1⟩)
      (Or.inr (Or.inr ⟨hm.2.2.1, hαγ_r, hXZ_lim⟩))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hqm.1, h2p'.trans hm.2.2.1, hbg⟩))))

/-- **Remark 3.1(iv) (`\label{Rem3.1}`):** In `(A14)'`, `(A15)'`, or `(A17)'` (`3/2 < p < 3`), the
strict inequality `β + γ < 3 / q + 3 / λ - 3` can be relaxed to equality
`β + γ = 3 / q + 3 / λ - 3` provided either `liminf Y = 0 ∧ limsup (X + Z') < +∞` or
`limsup (X + Y) < +∞ ∧ liminf Z' = 0`. -/
theorem liouville_remark_3_1_iv
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q lam α β γ : ℝ}
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 3) (hq : q ∈ Set.Icc (1 : ℝ) 6) (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (0 : ℝ) (2 / p - 1 / 3))
    (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / lam - 3 / 2))
    (hA : IsRegimeAPrimeRemark31iv p q lam α β γ)
    (h_alt :
      (Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularY β q R v)) Filter.atTop = 0 ∧
       Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularZPrime γ lam R θ))
         Filter.atTop < ⊤) ∨
      (Filter.limsup (fun R : ℝ ↦ ENNReal.ofReal (annularX α p R u + annularY β q R v))
         Filter.atTop < ⊤ ∧
       Filter.liminf (fun R : ℝ ↦ ENNReal.ofReal (annularZPrime γ lam R θ)) Filter.atTop = 0)) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  let r : ℝ := 3 * lam / (3 - lam)
  let C_PS : ℝ := poincareSobolevShell3Const lam
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  obtain ⟨hp1, hp9, hp0, hr_mem, hγ_r, hPS_pos, hlam0, hα1, hα2, hα3, h2p'⟩ :=
    remark31_lt_three_setup hp hlam hα.2 hγ.2
  obtain ⟨R, M_X, M_Y, M_Z', hR_pos, hR_top, hMX_nn, hMY_nn, hMZ'_nn,
    hX_bdd, hY_bdd, hZ'_bdd, hYZ_lim⟩ :=
    remark31_extract_seq_Y_or_Z hlam.1 hlam.2 hθ1 p q α β γ h_alt
  have hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ C_PS * M_Z' := fun j ↦
    (annularZBar_le_poincareSobolev_annularZPrime hlam.1 hlam.2 (hR_pos j) hθ1).trans
      (mul_le_mul_of_nonneg_left (hZ'_bdd j) hPS_pos.le)
  have hq0 : 0 < q := by linarith [hq.1]
  rcases hA with ⟨_, hbg, hbr⟩
  have hr_exp : β + γ = 3 / q + 3 / r - 2 := by
    dsimp [r]; rw [remark31_exp_eq_r hq0 hlam0 hlam.2]; exact hbg
  rcases hbr with ⟨hqm, hlm, h1, h2⟩ | ⟨hqm, hlm, h1, h2⟩ | ⟨hqm, hlm, h1, h2⟩
  · have hm := remark31_lam_bounds_of_mid hp1 hlm.1 hlm.2
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd
      (fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2))
      (Or.inl ⟨hqm.2, h1⟩)
      (Or.inl ⟨hm.2.2.2.1, by rw [hm.2.2.2.2]; exact h2⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqm.1, hm.2.2.1, hr_exp, hYZ_lim⟩))))
  · have hm := remark31_lam_bounds_of_ge hp1 hlm.1 hlm.2
    have hα_r : α + 2 * γ < 3 / p + 6 / r - 2 := by
      dsimp [r]; rw [remark31_p_r_eq hp0 hlam0 hlam.2]; exact h2
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd
      (fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2))
      (Or.inl ⟨hqm.2, h1⟩)
      (Or.inr (Or.inl ⟨hm.2.2.1, hα_r⟩))
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqm.1, h2p'.trans hm.2.2.1, hr_exp, hYZ_lim⟩))))
  · have hm := remark31_lam_bounds_of_mid hp1 hlm.1 hlm.2
    refine r31_liouville_of_seq hsol hp1 hp9 hq hr_mem hα1 hα2 hα3 hβ.2 hγ_r hR_pos hR_top
      hMX_nn hMY_nn (mul_nonneg hPS_pos.le hMZ'_nn) hX_bdd hY_bdd hZ_bdd
      (fun hp3 ↦ absurd hp3 (not_le_of_gt hp.2))
      (Or.inr (Or.inl ⟨hqm.1, h1⟩))
      (Or.inl ⟨hm.2.2.2.1, by rw [hm.2.2.2.2]; exact h2⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2p'.trans hqm.1, hm.2.2.1, hr_exp, hYZ_lim⟩))))

end Papers.arxiv_2504_17285

end
end

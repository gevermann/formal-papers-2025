module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.TypeIIMatching

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Type-II Propagation-Matrix Eigenvalues and $\ell^2$ Decay (`lem:PropMatEigII`)

Spectral decomposition of $Q(b, \varepsilon, 0)$, explicit connecting-matrix products at $k = 0$,
and $\ell^2$ decay characterizations in Borui Miao and Yi Zhu, *Zero-energy Edge States of
Tight-Binding Models for Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Section 4, Subsection 4.2, `L1154–1268`).

## Main declarations

* `mu1II`, `mu2II`, `mu3II`, `t1II`, `t2II`, `eigVec1II`, `eigVec2II`, `eigVec3II`,
  `lem_PropMatEigII`, `lem_PropMatEigII_eps_zero`, `eigVecII_basis_expansion`: spectral
  decomposition of $Q(b, \varepsilon, 0)$ (`lem:PropMatEigII`).
* `qMatAM2_mul_qMatAM1_zero`, `qMatB0_mul_qMatBM1_zero`, `summable_qMat_pow_mulVec_iff_pos`,
  `summable_qMat_inv_pow_mulVec_iff_pos`, `summable_qMat_pow_mulVec_iff_neg`,
  `summable_qMat_inv_pow_mulVec_iff_neg`: connecting matrices and $\ell^2$ decay.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Section 4, Subsection 4.2:
- `L1157–1183` (`\label{lem:PropMatEigII}`): `mu1II`–`eigVec3II`, `lem_PropMatEigII`,
  `eigVecII_basis_expansion`, and supplementary $\varepsilon = 0$ property
  `lem_PropMatEigII_eps_zero`.
- `L1216–1227`: `qMatAM2_mul_qMatAM1_zero`, `qMatB0_mul_qMatBM1_zero`, and $\ell^2$ decay
  characterizations `summable_qMat_pow_mulVec_iff_pos`–`summable_qMat_inv_pow_mulVec_iff_neg`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Matrix Metric Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Eigenvalues and eigenvectors of $Q(b, \varepsilon, 0)$ (`lem:PropMatEigII`) -/

/-- First eigenvalue $\mu_1(b, \varepsilon)$ of $Q(b, \varepsilon, 0)$. -/
def mu1II (b ε : ℝ) : ℝ :=
  -((b + ε) / (2 * b)) - (1 / 2) * Real.sqrt (((b + ε) / b) ^ 2 + 8 * b / (b + ε))

/-- Second eigenvalue $\mu_2(b, \varepsilon)$ of $Q(b, \varepsilon, 0)$. -/
def mu2II (b ε : ℝ) : ℝ :=
  -((b + ε) / (2 * b)) + (1 / 2) * Real.sqrt (((b + ε) / b) ^ 2 + 8 * b / (b + ε))

/-- Third eigenvalue $\mu_3(b, \varepsilon) = (b + \varepsilon) / b$ of $Q(b, \varepsilon, 0)$. -/
def mu3II (b ε : ℝ) : ℝ := (b + ε) / b

/-- Eigenvector coefficient $t_1(b, \varepsilon) = -(b + \varepsilon) / (\mu_2 b)$. -/
def t1II (b ε : ℝ) : ℝ := -((b + ε) / (mu2II b ε * b))

/-- Eigenvector coefficient $t_2(b, \varepsilon) = -(b + \varepsilon) / (\mu_1 b)$. -/
def t2II (b ε : ℝ) : ℝ := -((b + ε) / (mu1II b ε * b))

/-- First eigenvector $v_1(b, \varepsilon) = (t_1, t_1, 1)^T$ of $Q(b, \varepsilon, 0)$. -/
def eigVec1II (b ε : ℝ) : Fin 3 → ℂ := ![(t1II b ε : ℂ), (t1II b ε : ℂ), 1]

/-- Second eigenvector $v_2(b, \varepsilon) = (t_2, t_2, 1)^T$ of $Q(b, \varepsilon, 0)$. -/
def eigVec2II (b ε : ℝ) : Fin 3 → ℂ := ![(t2II b ε : ℂ), (t2II b ε : ℂ), 1]

/-- Third eigenvector $v_3 = (i, -i, 0)^T$ of $Q(b, \varepsilon, 0)$. -/
def eigVec3II : Fin 3 → ℂ := ![Complex.I, -Complex.I, 0]

/-- Unfolded definition of the first eigenvalue `mu1II`. -/
theorem mu1II_def (b ε : ℝ) :
    mu1II b ε = -((b + ε) / (2 * b)) -
      (1 / 2) * Real.sqrt (((b + ε) / b) ^ 2 + 8 * b / (b + ε)) := by unfold mu1II; rfl

/-- Unfolded definition of the second eigenvalue `mu2II`. -/
theorem mu2II_def (b ε : ℝ) :
    mu2II b ε = -((b + ε) / (2 * b)) +
      (1 / 2) * Real.sqrt (((b + ε) / b) ^ 2 + 8 * b / (b + ε)) := by unfold mu2II; rfl

/-- Unfolded definition of the third eigenvalue `mu3II`. -/
theorem mu3II_def (b ε : ℝ) : mu3II b ε = (b + ε) / b := by unfold mu3II; rfl
/-- Unfolded definition of the first eigenvector coefficient `t1II`. -/
theorem t1II_def (b ε : ℝ) : t1II b ε = -((b + ε) / (mu2II b ε * b)) := by unfold t1II; rfl
/-- Unfolded definition of the second eigenvector coefficient `t2II`. -/
theorem t2II_def (b ε : ℝ) : t2II b ε = -((b + ε) / (mu1II b ε * b)) := by unfold t2II; rfl

/-- Entry `0` of `eigVec1II b ε` is `(t1II b ε : ℂ)`. -/
@[simp] theorem eigVec1II_zero (b ε : ℝ) : eigVec1II b ε 0 = (t1II b ε : ℂ) := by
  unfold eigVec1II; rfl
/-- Entry `1` of `eigVec1II b ε` is `(t1II b ε : ℂ)`. -/
@[simp] theorem eigVec1II_one (b ε : ℝ) : eigVec1II b ε 1 = (t1II b ε : ℂ) := by
  unfold eigVec1II; rfl
/-- Entry `2` of `eigVec1II b ε` is `1`. -/
@[simp] theorem eigVec1II_two (b ε : ℝ) : eigVec1II b ε 2 = 1 := by unfold eigVec1II; rfl
/-- Entry `0` of `eigVec2II b ε` is `(t2II b ε : ℂ)`. -/
@[simp] theorem eigVec2II_zero (b ε : ℝ) : eigVec2II b ε 0 = (t2II b ε : ℂ) := by
  unfold eigVec2II; rfl
/-- Entry `1` of `eigVec2II b ε` is `(t2II b ε : ℂ)`. -/
@[simp] theorem eigVec2II_one (b ε : ℝ) : eigVec2II b ε 1 = (t2II b ε : ℂ) := by
  unfold eigVec2II; rfl
/-- Entry `2` of `eigVec2II b ε` is `1`. -/
@[simp] theorem eigVec2II_two (b ε : ℝ) : eigVec2II b ε 2 = 1 := by unfold eigVec2II; rfl
/-- Entry `0` of `eigVec3II` is `Complex.I`. -/
@[simp] theorem eigVec3II_zero : eigVec3II 0 = Complex.I := by unfold eigVec3II; rfl
/-- Entry `1` of `eigVec3II` is `-Complex.I`. -/
@[simp] theorem eigVec3II_one : eigVec3II 1 = -Complex.I := by unfold eigVec3II; rfl
/-- Entry `2` of `eigVec3II` is `0`. -/
@[simp] theorem eigVec3II_two : eigVec3II 2 = 0 := by unfold eigVec3II; rfl

/-- Positivity of $\mu_3(b, \varepsilon) = (b + \varepsilon) / b$ for $b > 0$ and
$b + \varepsilon > 0$. -/
theorem mu3II_pos {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) : 0 < mu3II b ε := by
  rw [mu3II_def]; positivity

private lemma qMat_zero_eig_of_vieta {b ε μ μ' t : ℝ} (hb : 0 < b) (hbe : 0 < b + ε)
    (hμ' : μ' ≠ 0) (hsum : μ + μ' = -((b + ε) / b)) (hprod : μ * μ' = -2 * b / (b + ε))
    (ht : t = -((b + ε) / (μ' * b))) :
    qMat b ε 0 *ᵥ ![(t : ℂ), (t : ℂ), 1] = (μ : ℂ) • ![(t : ℂ), (t : ℂ), 1] := by
  have hrow0 : -((b + ε) / b) * t + (b + ε) / b = μ * t := by
    have h1 : t - 1 = μ / μ' := by
      rw [ht]; have h := congrArg (· * b) hsum; field_simp [hb.ne', hμ'] at h ⊢; linarith
    have : -((b + ε) / b) * t + (b + ε) / b = -((b + ε) / b) * (t - 1) := by ring
    rw [this, h1, ht]; field_simp [hb.ne', hμ']
  have hrow2 : (b ^ 2 / (b + ε) ^ 2) * t + (b ^ 2 / (b + ε) ^ 2) * t = μ := by
    rw [ht]; have h := hprod; field_simp [hb.ne', hbe.ne', hμ'] at h ⊢; nlinarith
  have hm := qMat_mulVec_apply b ε 0 ![(t : ℂ), (t : ℂ), 1]
  have h0C := congrArg ((↑) : ℝ → ℂ) hrow0
  have h2C := congrArg ((↑) : ℝ → ℂ) hrow2
  push_cast at h0C h2C
  ext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simpa [hm.1] using h0C
  · simpa [hm.2.1] using h0C
  · simpa [hm.2.2] using h2C

/-- **Lemma `lem:PropMatEigII`:** complete spectral decomposition, eigenvalue bounds, and
eigenvector identities of $Q(b, \varepsilon, 0)$ for $b > 0$, $b + \varepsilon > 0$,
$\varepsilon \ne 0$. -/
theorem lem_PropMatEigII {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) :
    (mu1II b ε ≠ mu2II b ε ∧ mu1II b ε ≠ mu3II b ε ∧ mu2II b ε ≠ mu3II b ε) ∧
    (mu1II b ε < -2) ∧
    ((ε < 0 → 1 < mu2II b ε) ∧ (0 < ε → 0 < mu2II b ε ∧ mu2II b ε < 1)) ∧
    ((ε < 0 → 0 < mu3II b ε ∧ mu3II b ε < 1) ∧ (0 < ε → 1 < mu3II b ε)) ∧
    (mu1II b ε + mu2II b ε = -mu3II b ε ∧ mu1II b ε * mu2II b ε = -2 / mu3II b ε ∧
      0 < mu2II b ε ∧ mu2II b ε < -mu1II b ε) ∧
    (t1II b ε = (b + ε) / (mu1II b ε * b + (b + ε)) ∧
      t2II b ε = (b + ε) / (mu2II b ε * b + (b + ε))) ∧
    (t1II b ε < 0 ∧ (0 < ε → t1II b ε < -1) ∧ (0 < t2II b ε ∧ t2II b ε < 1) ∧
      t1II b ε < t2II b ε ∧
      t1II b ε - 1 = mu1II b ε / mu2II b ε ∧ t2II b ε - 1 = mu2II b ε / mu1II b ε) ∧
    (qMat b ε 0 *ᵥ eigVec1II b ε = (mu1II b ε : ℂ) • eigVec1II b ε ∧
      qMat b ε 0 *ᵥ eigVec2II b ε = (mu2II b ε : ℂ) • eigVec2II b ε ∧
      qMat b ε 0 *ᵥ eigVec3II = (mu3II b ε : ℂ) • eigVec3II) := by
  set t := (b + ε) / b; set D := t ^ 2 + 8 * b / (b + ε)
  have ht : 0 < t := by positivity
  have hD : 0 < D := by positivity
  have ht_ne : t ≠ 1 := fun h ↦ hε (by have := (div_eq_one_iff_eq hb.ne').mp h; linarith)
  have hsum : mu1II b ε + mu2II b ε = -mu3II b ε := by rw [mu1II_def, mu2II_def, mu3II_def]; ring
  have hprod : mu1II b ε * mu2II b ε = -2 / mu3II b ε := by
    rw [mu1II_def, mu2II_def, mu3II_def]
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
    have h1 : (-((b + ε) / (2 * b)) - (1 / 2) * Real.sqrt D) *
        (-((b + ε) / (2 * b)) + (1 / 2) * Real.sqrt D) =
        ((b + ε) / (2 * b)) ^ 2 - (1 / 4) * Real.sqrt D ^ 2 := by ring
    change _ = _; rw [h1, hsq]; simp only [D, t]; field_simp [hb.ne', hbe.ne']; ring
  have h2pos : 0 < mu2II b ε := by
    rw [mu2II_def]
    have hlt : t ^ 2 < D := by simp only [D]; linarith [show 0 < 8 * b / (b + ε) by positivity]
    have hsq : t < Real.sqrt D := Real.lt_sqrt_of_sq_lt hlt
    linarith [show (b + ε) / (2 * b) = t / 2 by simp only [t]; ring]
  have h1lt : mu1II b ε < -2 := by
    rw [mu1II_def]
    have hlt : (4 - t) ^ 2 < D := by
      have heq : D - (4 - t) ^ 2 = 8 * (t - 1) ^ 2 / t := by
        simp only [D, t]; field_simp [hb.ne', hbe.ne']; ring
      have : 0 < 8 * (t - 1) ^ 2 / t :=
        div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne))) ht
      linarith
    have hsq : 4 - t < Real.sqrt D := Real.lt_sqrt_of_sq_lt hlt
    linarith [show (b + ε) / (2 * b) = t / 2 by simp only [t]; ring]
  have hdiffD : D - (t + 2) ^ 2 = 4 * (1 - t) * (t + 2) / t := by
    simp only [D, t]; field_simp [hb.ne', hbe.ne']; ring
  have h2neg : ε < 0 → 1 < mu2II b ε := fun h ↦ by
    rw [mu2II_def]
    have ht1 : t < 1 := (div_lt_one hb).mpr (by linarith)
    have : 0 < 4 * (1 - t) * (t + 2) / t := div_pos (by nlinarith) ht
    have hsq : t + 2 < Real.sqrt D := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith [show (b + ε) / (2 * b) = t / 2 by simp only [t]; ring]
  have h2pos' : 0 < ε → 0 < mu2II b ε ∧ mu2II b ε < 1 := fun h ↦ ⟨h2pos, by
    rw [mu2II_def]
    have ht1 : 1 < t := (one_lt_div hb).mpr (by linarith)
    have : 4 * (1 - t) * (t + 2) / t < 0 := div_neg_of_neg_of_pos (by nlinarith) ht
    have hsq : Real.sqrt D < t + 2 := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
    linarith [show (b + ε) / (2 * b) = t / 2 by simp only [t]; ring]⟩
  have h3neg : ε < 0 → 0 < mu3II b ε ∧ mu3II b ε < 1 := fun h ↦
    ⟨mu3II_pos hb hbe, by rw [mu3II_def]; exact (div_lt_one hb).mpr (by linarith)⟩
  have h3pos' : 0 < ε → 1 < mu3II b ε := fun h ↦ by
    rw [mu3II_def]; exact (one_lt_div hb).mpr (by linarith)
  have h2ne3 : mu2II b ε ≠ mu3II b ε := by
    rcases lt_or_gt_of_ne hε with h | h
    · linarith [h2neg h, (h3neg h).2]
    · linarith [(h2pos' h).2, h3pos' h]
  have hsum_b : mu1II b ε * b + (b + ε) = -(mu2II b ε * b) := by
    have h := congrArg (· * b) hsum; rw [mu3II_def] at h; field_simp [hb.ne'] at h; linarith
  have ht1s : t1II b ε - 1 = mu1II b ε / mu2II b ε := by
    rw [t1II_def]; field_simp [hb.ne', h2pos.ne']; linarith
  have ht2s : t2II b ε - 1 = mu2II b ε / mu1II b ε := by
    rw [t2II_def]; field_simp [hb.ne', (show mu1II b ε ≠ 0 by linarith)]; linarith
  have ht1_neg : t1II b ε < 0 := by rw [t1II_def]; exact neg_lt_zero.mpr (by positivity)
  have ht1_lt : 0 < ε → t1II b ε < -1 := fun h ↦ by
    have hgt := h3pos' h; have hlt := (h2pos' h).2
    rw [t1II_def, show (b + ε) / (mu2II b ε * b) = mu3II b ε / mu2II b ε by rw [mu3II_def]; ring]
    linarith [(one_lt_div h2pos).mpr (by linarith : mu2II b ε < mu3II b ε)]
  have ht2_pos : 0 < t2II b ε := by
    rw [t2II_def]
    exact neg_pos.mpr (div_neg_of_pos_of_neg hbe (mul_neg_of_neg_of_pos (by linarith) hb))
  have ht2_lt1 : t2II b ε < 1 := by
    linarith [div_neg_of_pos_of_neg h2pos (by linarith : mu1II b ε < 0)]
  have hprod' : mu1II b ε * mu2II b ε = -2 * b / (b + ε) := by
    rw [hprod, mu3II_def]; field_simp [hb.ne', hbe.ne']
  have hv1 : qMat b ε 0 *ᵥ eigVec1II b ε = (mu1II b ε : ℂ) • eigVec1II b ε :=
    qMat_zero_eig_of_vieta hb hbe h2pos.ne' (by rwa [mu3II_def] at hsum) hprod' (t1II_def b ε)
  have hv2 : qMat b ε 0 *ᵥ eigVec2II b ε = (mu2II b ε : ℂ) • eigVec2II b ε :=
    qMat_zero_eig_of_vieta hb hbe (by linarith) (by rw [add_comm, hsum, mu3II_def])
      (by rw [mul_comm, hprod']) (t2II_def b ε)
  have hv3 : qMat b ε 0 *ᵥ eigVec3II = (mu3II b ε : ℂ) • eigVec3II := by
    have hm := qMat_mulVec_apply b ε 0 eigVec3II
    ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp [hm.1, mu3II_def]
    · simp [hm.2.1, mu3II_def]
    · simp [hm.2.2]
  exact ⟨⟨by linarith, by linarith [mu3II_pos hb hbe], h2ne3⟩, h1lt, ⟨h2neg, h2pos'⟩,
    ⟨h3neg, h3pos'⟩, ⟨hsum, hprod, h2pos, by linarith [mu3II_pos hb hbe]⟩,
    ⟨by rw [t1II_def, hsum_b, div_neg], by rw [t2II_def, show mu2II b ε * b + (b + ε) =
      -(mu1II b ε * b) by linarith, div_neg]⟩,
    ⟨ht1_neg, ht1_lt, ⟨ht2_pos, ht2_lt1⟩, by linarith, ht1s, ht2s⟩, ⟨hv1, hv2, hv3⟩⟩

/-- Supplementary $\varepsilon = 0$ spectral property of $Q(b, 0, 0)$ (degenerate gapless case
where $\mu_2$ and $\mu_3$ coalesce at eigenvalue $1$): $\mu_1(b, 0) = -2$ and
$\mu_2(b, 0) = \mu_3(b, 0) = 1$. -/
theorem lem_PropMatEigII_eps_zero {b : ℝ} (hb : 0 < b) :
    mu1II b 0 = -2 ∧ mu2II b 0 = 1 ∧ mu3II b 0 = 1 := by
  have h1 : (b + 0) / b = 1 := by rw [add_zero, div_self hb.ne']
  have h2 : (b + 0) / (2 * b) = 1 / 2 := by rw [add_zero]; field_simp [hb.ne']
  have h3 : 8 * b / (b + 0) = 8 := by rw [add_zero]; field_simp [hb.ne']
  have hsq : Real.sqrt (1 ^ 2 + 8) = 3 := by
    rw [show (1 : ℝ) ^ 2 + 8 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨by rw [mu1II_def, h1, h2, h3, hsq]; norm_num,
    by rw [mu2II_def, h1, h2, h3, hsq]; norm_num, by rw [mu3II_def, h1]⟩

/-- Explicit coordinate expansion of any $z \in \mathbb{C}^3$ in the eigenbasis
$\{v_1, v_2, v_3\}$ of $Q(b, \varepsilon, 0)$ (with real coordinates when `IsConjSymmVec3 z`). -/
theorem eigVecII_basis_expansion {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0)
    (z : Fin 3 → ℂ) :
    let d : ℂ := ((t1II b ε - t2II b ε : ℝ) : ℂ)
    let c1 : ℂ := ((z 0 + z 1) / 2 - (t2II b ε : ℂ) * z 2) / d
    let c2 : ℂ := ((t1II b ε : ℂ) * z 2 - (z 0 + z 1) / 2) / d
    let c3 : ℂ := -Complex.I / 2 * (z 0 - z 1)
    z = c1 • eigVec1II b ε + c2 • eigVec2II b ε + c3 • eigVec3II ∧
    (∀ a1 a2 a3 : ℂ,
      z = a1 • eigVec1II b ε + a2 • eigVec2II b ε + a3 • eigVec3II →
        a1 = c1 ∧ a2 = c2 ∧ a3 = c3) ∧
    (IsConjSymmVec3 z → c1.im = 0 ∧ c2.im = 0 ∧ c3.im = 0) := by
  have hlt := (lem_PropMatEigII hb hbe hε).2.2.2.2.2.2.1.2.2.2.1
  have hd : ((t1II b ε - t2II b ε : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt.ne)
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eigVec1II_zero, eigVec2II_zero,
        eigVec3II_zero]
      field_simp [hd]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eigVec1II_one, eigVec2II_one,
        eigVec3II_one]
      field_simp [hd]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eigVec1II_two, eigVec2II_two,
        eigVec3II_two, mul_one, mul_zero, add_zero]
      field_simp [hd]; push_cast; ring
  · intro a1 a2 a3 hz
    have h0 := congrArg (fun v : Fin 3 → ℂ ↦ v 0) hz
    have h1 := congrArg (fun v : Fin 3 → ℂ ↦ v 1) hz
    have h2 := congrArg (fun v : Fin 3 → ℂ ↦ v 2) hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eigVec1II_zero, eigVec1II_one,
      eigVec1II_two, eigVec2II_zero, eigVec2II_one, eigVec2II_two, eigVec3II_zero,
      eigVec3II_one, eigVec3II_two, mul_one, mul_zero, add_zero] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, h1, h2]; field_simp [hd]; push_cast; ring
    · rw [h0, h1, h2]; field_simp [hd]; push_cast; ring
    · rw [h0, h1]; ring_nf; simp [Complex.I_sq]
  · intro hz; rw [isConjSymmVec3_iff] at hz; rcases hz with ⟨h1, h2⟩
    have hre : z 0 + z 1 = ((2 * (z 0).re : ℝ) : ℂ) := by
      rw [h1, Complex.star_def, Complex.add_conj]
    have him : z 0 - z 1 = Complex.I * ((2 * (z 0).im : ℝ) : ℂ) := by
      rw [h1, Complex.star_def, Complex.sub_conj]; push_cast; ring
    have hz2 : z 2 = ((z 2).re : ℂ) := Complex.ext rfl (by simp [h2])
    have hc1 : ((z 0 + z 1) / 2 - (t2II b ε : ℂ) * z 2) / ((t1II b ε - t2II b ε : ℝ) : ℂ) =
        ((((z 0).re - t2II b ε * (z 2).re) / (t1II b ε - t2II b ε) : ℝ) : ℂ) := by
      conv_lhs => rw [hre, hz2]
      push_cast; ring
    have hc2 : ((t1II b ε : ℂ) * z 2 - (z 0 + z 1) / 2) / ((t1II b ε - t2II b ε : ℝ) : ℂ) =
        (((t1II b ε * (z 2).re - (z 0).re) / (t1II b ε - t2II b ε) : ℝ) : ℂ) := by
      conv_lhs => rw [hre, hz2]
      push_cast; ring
    have hc3 : -Complex.I / 2 * (z 0 - z 1) = ((z 0).im : ℂ) := by
      rw [him]; push_cast; ring_nf; simp [Complex.I_sq]
    rw [hc1, hc2, hc3]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_im _, Complex.ofReal_im _⟩

/-- Any real linear combination of the eigenbasis `{eigVec1II b ε, eigVec2II b ε, eigVec3II}`
satisfies `IsConjSymmVec3`. -/
theorem isConjSymmVec3_real_comb {b ε : ℝ} (h1 h2 h3 : ℝ) :
    IsConjSymmVec3 ((h1 : ℂ) • eigVec1II b ε + (h2 : ℂ) • eigVec2II b ε +
      (h3 : ℂ) • eigVec3II) := by
  simp [isConjSymmVec3_iff]

/-! ### 2. Connecting matrices at $k = 0$ and $\ell^2$ decay characterization -/

private lemma qTemplate_zero_mul {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ} {α₁ β₁ α₂ β₂ : ℂ}
    (h1 : ∀ z, (M₁ *ᵥ z) 0 = -α₁ * z 1 + α₁ * z 2 ∧ (M₁ *ᵥ z) 1 = -α₁ * z 0 + α₁ * z 2 ∧
      (M₁ *ᵥ z) 2 = β₁ * z 0 + β₁ * z 1)
    (h2 : ∀ z, (M₂ *ᵥ z) 0 = -α₂ * z 1 + α₂ * z 2 ∧ (M₂ *ᵥ z) 1 = -α₂ * z 0 + α₂ * z 2 ∧
      (M₂ *ᵥ z) 2 = β₂ * z 0 + β₂ * z 1) :
    M₂ * M₁ = Matrix.of fun
      | 0, 0 => α₂ * α₁ + α₂ * β₁
      | 0, 1 => α₂ * β₁
      | 0, 2 => -α₂ * α₁
      | 1, 0 => α₂ * β₁
      | 1, 1 => α₂ * α₁ + α₂ * β₁
      | 1, 2 => -α₂ * α₁
      | 2, 0 => -β₂ * α₁
      | 2, 1 => -β₂ * α₁
      | 2, 2 => 2 * β₂ * α₁ := by
  ext i j
  have hm : (M₂ * M₁) i j = (M₂ *ᵥ (M₁ *ᵥ Pi.single j 1)) i := by
    have := congrFun ((M₂ * M₁).mulVec_single j 1) i
    rw [← Matrix.mulVec_mulVec] at this
    simpa [Matrix.col_apply] using this.symm
  rw [hm]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      (h2 _).1, (h2 _).2.1, (h2 _).2.2, (h1 _).1, (h1 _).2.1, (h1 _).2.2,
      Pi.single_apply]; norm_num)
  ring

/-- Componentwise action of the interface transfer matrix $Q_{A,-1}(0)$. -/
theorem qMatAM1_zero_mulVec (bPlus δPlus bMinus δMinus c : ℝ) (z : Fin 3 → ℂ) :
    let α := (c : ℂ) / (bMinus : ℂ)
    let β := (bPlus : ℂ) ^ 2 / (((bPlus + δPlus : ℝ) : ℂ) * (c : ℂ))
    (qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 0 = -α * z 1 + α * z 2 ∧
    (qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 1 = -α * z 0 + α * z 2 ∧
    (qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 2 = β * z 0 + β * z 1 := by
  have hm := qMatA_mulVec_apply bPlus δPlus bMinus δMinus c (-1) 0 z
  rw [qMatA_neg_one] at hm
  simpa [bII_of_neg, bII_of_nonneg, cII_of_nonneg, dII_neg_one, sq] using hm

/-- Componentwise action of the interface transfer matrix $Q_{A,-2}(0)$. -/
theorem qMatAM2_zero_mulVec (bPlus δPlus bMinus δMinus c : ℝ) (z : Fin 3 → ℂ) :
    let α := ((bMinus + δMinus : ℝ) : ℂ) / (bMinus : ℂ)
    let β := (bPlus : ℂ) * (bMinus : ℂ) / (c : ℂ) ^ 2
    (qMatAM2 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 0 = -α * z 1 + α * z 2 ∧
    (qMatAM2 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 1 = -α * z 0 + α * z 2 ∧
    (qMatAM2 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 2 = β * z 0 + β * z 1 := by
  have hm := qMatA_mulVec_apply bPlus δPlus bMinus δMinus c (-2) 0 z
  rw [qMatA_neg_two] at hm
  simpa [bII_of_neg, bII_of_nonneg, cII_of_le_neg_two, dII_neg_two, sq] using hm

/-- Componentwise action of the interface transfer matrix $Q_{B,0}(0)$. -/
theorem qMatB0_zero_mulVec (bPlus δPlus bMinus δMinus c : ℝ) (z : Fin 3 → ℂ) :
    let α := ((bPlus + δPlus : ℝ) : ℂ) / (bPlus : ℂ)
    let β := (bPlus : ℂ) * (bMinus : ℂ) / (c : ℂ) ^ 2
    (qMatB0 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 0 = -α * z 1 + α * z 2 ∧
    (qMatB0 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 1 = -α * z 0 + α * z 2 ∧
    (qMatB0 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 2 = β * z 0 + β * z 1 := by
  have hm := qMatB_mulVec_apply bPlus δPlus bMinus δMinus c 0 0 z
  rw [qMatB_zero] at hm
  simpa [bII_of_neg, bII_of_nonneg, cII_of_nonneg, dII_neg_one, sq, mul_comm] using hm

/-- Componentwise action of the interface transfer matrix $Q_{B,-1}(0)$. -/
theorem qMatBM1_zero_mulVec (bPlus δPlus bMinus δMinus c : ℝ) (z : Fin 3 → ℂ) :
    let α := (c : ℂ) / (bPlus : ℂ)
    let β := (bMinus : ℂ) ^ 2 / (((bMinus + δMinus : ℝ) : ℂ) * (c : ℂ))
    (qMatBM1 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 0 = -α * z 1 + α * z 2 ∧
    (qMatBM1 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 1 = -α * z 0 + α * z 2 ∧
    (qMatBM1 bPlus δPlus bMinus δMinus c 0 *ᵥ z) 2 = β * z 0 + β * z 1 := by
  have hm := qMatB_mulVec_apply bPlus δPlus bMinus δMinus c (-1) 0 z
  rw [qMatB_neg_one] at hm
  simpa [bII_of_neg, bII_of_nonneg, cII_of_le_neg_two, dII_neg_two, sq] using hm

/-- Explicit connecting matrix $Q_{A,-2}(0) Q_{A,-1}(0)$ (`L1216–1221`). -/
theorem qMatAM2_mul_qMatAM1_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : bPlus ≠ 0) (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hc : c ≠ 0) :
    let tP : ℂ := (mu3II bPlus δPlus : ℂ)
    let tM : ℂ := (mu3II bMinus δMinus : ℂ)
    qMatAM2 bPlus δPlus bMinus δMinus c 0 * qMatAM1 bPlus δPlus bMinus δMinus c 0 =
      Matrix.of fun
        | 0, 0 => (c : ℂ) * tM / (bMinus : ℂ) + tM * (bPlus : ℂ) / ((c : ℂ) * tP)
        | 0, 1 => tM * (bPlus : ℂ) / ((c : ℂ) * tP)
        | 0, 2 => -(c : ℂ) * tM / (bMinus : ℂ)
        | 1, 0 => tM * (bPlus : ℂ) / ((c : ℂ) * tP)
        | 1, 1 => (c : ℂ) * tM / (bMinus : ℂ) + tM * (bPlus : ℂ) / ((c : ℂ) * tP)
        | 1, 2 => -(c : ℂ) * tM / (bMinus : ℂ)
        | 2, 0 => -(bPlus : ℂ) / (c : ℂ)
        | 2, 1 => -(bPlus : ℂ) / (c : ℂ)
        | 2, 2 => 2 * (bPlus : ℂ) / (c : ℂ) := by
  rw [qTemplate_zero_mul (qMatAM1_zero_mulVec bPlus δPlus bMinus δMinus c)
    (qMatAM2_zero_mulVec bPlus δPlus bMinus δMinus c)]
  have hbP' : (bPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbP
  have hbeP' : ((bPlus + δPlus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbeP
  have hbM' : (bMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbM
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, mu3II_def] <;> (push_cast; field_simp [hbP', hbeP', hbM', hc'])

/-- Explicit connecting matrix $Q_{B,0}(0) Q_{B,-1}(0)$ (`L1222–1227`). -/
theorem qMatB0_mul_qMatBM1_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : bPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0) :
    let tP : ℂ := (mu3II bPlus δPlus : ℂ)
    let tM : ℂ := (mu3II bMinus δMinus : ℂ)
    qMatB0 bPlus δPlus bMinus δMinus c 0 * qMatBM1 bPlus δPlus bMinus δMinus c 0 =
      Matrix.of fun
        | 0, 0 => (c : ℂ) * tP / (bPlus : ℂ) + tP * (bMinus : ℂ) / ((c : ℂ) * tM)
        | 0, 1 => tP * (bMinus : ℂ) / ((c : ℂ) * tM)
        | 0, 2 => -(c : ℂ) * tP / (bPlus : ℂ)
        | 1, 0 => tP * (bMinus : ℂ) / ((c : ℂ) * tM)
        | 1, 1 => (c : ℂ) * tP / (bPlus : ℂ) + tP * (bMinus : ℂ) / ((c : ℂ) * tM)
        | 1, 2 => -(c : ℂ) * tP / (bPlus : ℂ)
        | 2, 0 => -(bMinus : ℂ) / (c : ℂ)
        | 2, 1 => -(bMinus : ℂ) / (c : ℂ)
        | 2, 2 => 2 * (bMinus : ℂ) / (c : ℂ) := by
  rw [qTemplate_zero_mul (qMatBM1_zero_mulVec bPlus δPlus bMinus δMinus c)
    (qMatB0_zero_mulVec bPlus δPlus bMinus δMinus c)]
  have hbP' : (bPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbP
  have hbM' : (bMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbM
  have hbeM' : ((bMinus + δMinus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbeM
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, mu3II_def] <;> (push_cast; field_simp [hbP', hbM', hbeM', hc'])

private lemma pow_mulVec_eig {M : Matrix (Fin 3) (Fin 3) ℂ} {v : Fin 3 → ℂ} {μ : ℂ}
    (hv : M *ᵥ v = μ • v) (m : ℕ) : M ^ m *ᵥ v = μ ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]

private lemma inv_mulVec_eig {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsUnit M.det)
    {v : Fin 3 → ℂ} {μ : ℂ} (hμ : μ ≠ 0) (hv : M *ᵥ v = μ • v) :
    M⁻¹ *ᵥ v = μ⁻¹ • v := by
  have h1 := congrArg (M⁻¹ *ᵥ ·) hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h1
  have h2 := congrArg (μ⁻¹ • ·) h1.symm
  rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2

private lemma eigVecII_coord_bounds {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a1 a2 a3 : ℂ),
      let z := a1 • eigVec1II b ε + a2 • eigVec2II b ε + a3 • eigVec3II
      ‖a1‖ ≤ C * ‖z‖ ∧ ‖a2‖ ≤ C * ‖z‖ ∧ ‖a3‖ ≤ C * ‖z‖ := by
  have hlt := (lem_PropMatEigII hb hbe hε).2.2.2.2.2.2.1.2.2.2.1
  set d := |t1II b ε - t2II b ε|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  refine ⟨max 1 (max ((1 + |t2II b ε|) / d) ((|t1II b ε| + 1) / d)), by positivity,
    fun a1 a2 a3 ↦ ?_⟩
  set z := a1 • eigVec1II b ε + a2 • eigVec2II b ε + a3 • eigVec3II
  obtain ⟨ha1, ha2, ha3⟩ := (eigVecII_basis_expansion hb hbe hε z).2.1 a1 a2 a3 rfl
  have hz0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
  have hz1 : ‖z 1‖ ≤ ‖z‖ := norm_le_pi_norm z 1
  have hz2 : ‖z 2‖ ≤ ‖z‖ := norm_le_pi_norm z 2
  have hdn : ‖((t1II b ε - t2II b ε : ℝ) : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hhalf : ‖(z 0 + z 1) / 2‖ ≤ ‖z‖ := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_add_le (z 0) (z 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha1, norm_div, hdn]
    have hnum : ‖(z 0 + z 1) / 2 - (t2II b ε : ℂ) * z 2‖ ≤ (1 + |t2II b ε|) * ‖z‖ := by
      have h1 := norm_sub_le ((z 0 + z 1) / 2) ((t2II b ε : ℂ) * z 2)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1; nlinarith [abs_nonneg (t2II b ε)]
    calc _ ≤ ((1 + |t2II b ε|) / d) * ‖z‖ := by rw [div_mul_eq_mul_div]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · rw [ha2, norm_div, hdn]
    have hnum : ‖(t1II b ε : ℂ) * z 2 - (z 0 + z 1) / 2‖ ≤ (|t1II b ε| + 1) * ‖z‖ := by
      have h1 := norm_sub_le ((t1II b ε : ℂ) * z 2) ((z 0 + z 1) / 2)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1; nlinarith [abs_nonneg (t1II b ε)]
    calc _ ≤ ((|t1II b ε| + 1) / d) * ‖z‖ := by rw [div_mul_eq_mul_div]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · rw [ha3, norm_mul, norm_div, norm_neg, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 1 / 2 * ‖z 0 - z 1‖ ≤ 1 * ‖z‖ := by linarith [norm_sub_le (z 0) (z 1)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

private lemma coord_eq_zero_of_sq_summable {a : ℕ → Fin 3 → ℂ} {c : ℂ} (μ : ℝ) {C : ℝ}
    (hsum : Summable (fun m : ℕ ↦ ‖a m‖ ^ 2))
    (hbd : ∀ m : ℕ, ‖c * (μ : ℂ) ^ m‖ ≤ C * ‖a m‖) (hμ : 1 ≤ |μ|) : c = 0 := by
  by_contra hc
  have hpos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have hge : ∀ m : ℕ, ‖c‖ ^ 2 ≤ C ^ 2 * ‖a m‖ ^ 2 := fun m ↦ by
    have h1 : ‖c‖ ≤ C * ‖a m‖ := calc
      ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
      _ ≤ ‖c‖ * |μ| ^ m := mul_le_mul_of_nonneg_left (one_le_pow₀ hμ) (norm_nonneg _)
      _ = ‖c * (μ : ℂ) ^ m‖ := by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C * ‖a m‖ := hbd m
    nlinarith [pow_le_pow_left₀ (norm_nonneg c) h1 2, mul_pow C ‖a m‖ 2]
  have hle : ‖c‖ ^ 2 ≤ 0 :=
    ge_of_tendsto' (by simpa using hsum.tendsto_atTop_zero.const_mul (C ^ 2)) hge
  linarith

/-- Geometric $\ell^2$-summability of $(c r^m) \cdot v$ for $|r| < 1$ (used in
`TypeIIZeroStates` to establish $\ell^2$-summability of Type-II canonical zero modes). -/
theorem summable_real_pow_smul_sq {c : ℂ} {r : ℝ} (hr : |r| < 1) (v : Fin 3 → ℂ) :
    Summable (fun m : ℕ ↦ ‖(c * (r : ℂ) ^ m) • v‖ ^ 2) := by
  have hgeom : Summable (fun m : ℕ ↦ (|r| ^ 2) ^ m) :=
    summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [abs_nonneg r])
  refine (hgeom.mul_right (‖c‖ ^ 2 * ‖v‖ ^ 2)).congr fun m ↦ ?_
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow,
    ← pow_mul, mul_comm 2 m, pow_mul]; ring

private lemma summable_pow_mulVec_iff_of_eig {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε)
    (hε : ε ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℂ} {l1 l2 l3 : ℝ}
    (hv1 : M *ᵥ eigVec1II b ε = (l1 : ℂ) • eigVec1II b ε)
    (hv2 : M *ᵥ eigVec2II b ε = (l2 : ℂ) • eigVec2II b ε)
    (hv3 : M *ᵥ eigVec3II = (l3 : ℂ) • eigVec3II)
    (h1 : |l1| ≠ 1) (h2 : |l2| ≠ 1) (h3 : |l3| ≠ 1) (w : Fin 3 → ℂ) :
    Summable (fun m : ℕ ↦ ‖M ^ m *ᵥ w‖ ^ 2) ↔
      ∃ c1 c2 c3 : ℂ, w = c1 • eigVec1II b ε + c2 • eigVec2II b ε + c3 • eigVec3II ∧
        (1 ≤ |l1| → c1 = 0) ∧ (1 ≤ |l2| → c2 = 0) ∧ (1 ≤ |l3| → c3 = 0) := by
  obtain ⟨C, _, hbd⟩ := eigVecII_coord_bounds hb hbe hε
  have hpow (c1 c2 c3 : ℂ) (m : ℕ) :
      M ^ m *ᵥ (c1 • eigVec1II b ε + c2 • eigVec2II b ε + c3 • eigVec3II) =
      (c1 * (l1 : ℂ) ^ m) • eigVec1II b ε + (c2 * (l2 : ℂ) ^ m) • eigVec2II b ε +
      (c3 * (l3 : ℂ) ^ m) • eigVec3II := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, pow_mulVec_eig hv1, pow_mulVec_eig hv2,
      pow_mulVec_eig hv3, smul_smul]
  constructor
  · intro hsum
    obtain ⟨c1, c2, c3, hw⟩ :
        ∃ c1 c2 c3 : ℂ, w = c1 • eigVec1II b ε + c2 • eigVec2II b ε + c3 • eigVec3II :=
      ⟨_, _, _, (eigVecII_basis_expansion hb hbe hε w).1⟩
    refine ⟨c1, c2, c3, hw, ?_, ?_, ?_⟩
    · intro hle; exact coord_eq_zero_of_sq_summable l1 hsum
        (fun m ↦ by rw [hw, hpow]; exact (hbd _ _ _).1) hle
    · intro hle; exact coord_eq_zero_of_sq_summable l2 hsum
        (fun m ↦ by rw [hw, hpow]; exact (hbd _ _ _).2.1) hle
    · intro hle; exact coord_eq_zero_of_sq_summable l3 hsum
        (fun m ↦ by rw [hw, hpow]; exact (hbd _ _ _).2.2) hle
  · rintro ⟨c1, c2, c3, rfl, hc1, hc2, hc3⟩
    have term_sum : ∀ {c : ℂ} {r : ℝ} (hr : |r| ≠ 1) (hc : 1 ≤ |r| → c = 0) (v : Fin 3 → ℂ),
        Summable (fun m : ℕ ↦ ‖(c * (r : ℂ) ^ m) • v‖ ^ 2) := fun {c r} hr hc v ↦ by
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · exact summable_real_pow_smul_sq hlt v
      · simp [hc hgt.le]
    have hs1 := term_sum h1 hc1 (eigVec1II b ε)
    have hs2 := term_sum h2 hc2 (eigVec2II b ε)
    have hs3 := term_sum h3 hc3 eigVec3II
    refine (((hs1.add hs2).add hs3).mul_left 3).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [hpow]
    set u1 := (c1 * (l1 : ℂ) ^ m) • eigVec1II b ε
    set u2 := (c2 * (l2 : ℂ) ^ m) • eigVec2II b ε
    set u3 := (c3 * (l3 : ℂ) ^ m) • eigVec3II
    have htr : ‖u1 + u2 + u3‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ :=
      (norm_add_le (u1 + u2) u3).trans (add_le_add (norm_add_le u1 u2) le_rfl)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htr 2, sq_nonneg (‖u1‖ - ‖u2‖),
      sq_nonneg (‖u2‖ - ‖u3‖), sq_nonneg (‖u3‖ - ‖u1‖)]

/-- Eigenpairs of the inverse transfer matrix $Q(b, \varepsilon, 0)^{-1}$ on the eigenbasis
`eigVec1II`, `eigVec2II`, `eigVec3II`. -/
theorem qMat_inv_eigs {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) :
    (qMat b ε 0)⁻¹ *ᵥ eigVec1II b ε = (((mu1II b ε)⁻¹ : ℝ) : ℂ) • eigVec1II b ε ∧
    (qMat b ε 0)⁻¹ *ᵥ eigVec2II b ε = (((mu2II b ε)⁻¹ : ℝ) : ℂ) • eigVec2II b ε ∧
    (qMat b ε 0)⁻¹ *ᵥ eigVec3II = (((mu3II b ε)⁻¹ : ℝ) : ℂ) • eigVec3II := by
  have hL := lem_PropMatEigII hb hbe hε
  have hdet : IsUnit (qMat b ε 0).det := by
    simpa using isUnit_det_qMat hb.ne' hbe.ne' (k := 0) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Complex.ofReal_inv] using inv_mulVec_eig hdet
      (Complex.ofReal_ne_zero.mpr (by linarith [hL.2.1])) hL.2.2.2.2.2.2.2.1
  · simpa [Complex.ofReal_inv] using inv_mulVec_eig hdet
      (Complex.ofReal_ne_zero.mpr hL.2.2.2.2.1.2.2.1.ne') hL.2.2.2.2.2.2.2.2.1
  · simpa [Complex.ofReal_inv] using inv_mulVec_eig hdet
      (Complex.ofReal_ne_zero.mpr (mu3II_pos hb hbe).ne') hL.2.2.2.2.2.2.2.2.2

/-- $\ell^2$-decay characterization of $Q(b, \varepsilon, 0)^m w$ for $\varepsilon > 0$. -/
theorem summable_qMat_pow_mulVec_iff_pos {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : 0 < ε)
    (w : Fin 3 → ℂ) :
    Summable (fun m : ℕ ↦ ‖(qMat b ε 0) ^ m *ᵥ w‖ ^ 2) ↔ ∃ c : ℂ, w = c • eigVec2II b ε := by
  have hL := lem_PropMatEigII hb hbe hε.ne'
  have h1 : 1 < |mu1II b ε| := by rw [abs_of_neg (by linarith [hL.2.1])]; linarith [hL.2.1]
  have h2 : |mu2II b ε| < 1 := by
    rw [abs_of_pos (hL.2.2.1.2 hε).1]; exact (hL.2.2.1.2 hε).2
  have h3 : 1 < |mu3II b ε| := by
    rw [abs_of_pos (mu3II_pos hb hbe)]; exact hL.2.2.2.1.2 hε
  rw [summable_pow_mulVec_iff_of_eig hb hbe hε.ne' hL.2.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.2.1
    hL.2.2.2.2.2.2.2.2.2 h1.ne' h2.ne h3.ne']
  constructor
  · rintro ⟨c1, c2, c3, rfl, hc1, _, hc3⟩; exact ⟨c2, by simp [hc1 h1.le, hc3 h3.le]⟩
  · rintro ⟨c, rfl⟩; exact ⟨0, c, 0, by simp, fun _ ↦ rfl, fun h ↦ by linarith, fun _ ↦ rfl⟩

/-- $\ell^2$-decay characterization of $Q(b, \varepsilon, 0)^{-m} w$ for $\varepsilon > 0$. -/
theorem summable_qMat_inv_pow_mulVec_iff_pos {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε)
    (hε : 0 < ε) (w : Fin 3 → ℂ) :
    Summable (fun m : ℕ ↦ ‖((qMat b ε 0)⁻¹) ^ m *ᵥ w‖ ^ 2) ↔
      ∃ c1 c3 : ℂ, w = c1 • eigVec1II b ε + c3 • eigVec3II := by
  have hL := lem_PropMatEigII hb hbe hε.ne'
  have hi := qMat_inv_eigs hb hbe hε.ne'
  have h1 : |(mu1II b ε)⁻¹| < 1 := by
    rw [abs_inv, abs_of_neg (by linarith [hL.2.1])]
    exact inv_lt_one_of_one_lt₀ (by linarith [hL.2.1])
  have h2 : 1 < |(mu2II b ε)⁻¹| := by
    rw [abs_inv, abs_of_pos (hL.2.2.1.2 hε).1]
    exact one_lt_inv_iff₀.mpr ⟨(hL.2.2.1.2 hε).1, (hL.2.2.1.2 hε).2⟩
  have h3 : |(mu3II b ε)⁻¹| < 1 := by
    rw [abs_inv, abs_of_pos (mu3II_pos hb hbe)]; exact inv_lt_one_of_one_lt₀ (hL.2.2.2.1.2 hε)
  rw [summable_pow_mulVec_iff_of_eig hb hbe hε.ne' hi.1 hi.2.1 hi.2.2 h1.ne h2.ne' h3.ne]
  constructor
  · rintro ⟨c1, c2, c3, rfl, _, hc2, _⟩; exact ⟨c1, c3, by simp [hc2 h2.le]⟩
  · rintro ⟨c1, c3, rfl⟩
    exact ⟨c1, 0, c3, by simp, fun h ↦ by linarith, fun _ ↦ rfl, fun h ↦ by linarith⟩

/-- $\ell^2$-decay characterization of $Q(b, \varepsilon, 0)^m w$ for $\varepsilon < 0$. -/
theorem summable_qMat_pow_mulVec_iff_neg {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε < 0)
    (w : Fin 3 → ℂ) :
    Summable (fun m : ℕ ↦ ‖(qMat b ε 0) ^ m *ᵥ w‖ ^ 2) ↔ ∃ c : ℂ, w = c • eigVec3II := by
  have hL := lem_PropMatEigII hb hbe hε.ne
  have h1 : 1 < |mu1II b ε| := by rw [abs_of_neg (by linarith [hL.2.1])]; linarith [hL.2.1]
  have h2 : 1 < |mu2II b ε| := by
    rw [abs_of_pos hL.2.2.2.2.1.2.2.1]; exact hL.2.2.1.1 hε
  have h3 : |mu3II b ε| < 1 := by
    rw [abs_of_pos (mu3II_pos hb hbe)]; exact (hL.2.2.2.1.1 hε).2
  rw [summable_pow_mulVec_iff_of_eig hb hbe hε.ne hL.2.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.2.1
    hL.2.2.2.2.2.2.2.2.2 h1.ne' h2.ne' h3.ne]
  constructor
  · rintro ⟨c1, c2, c3, rfl, hc1, hc2, _⟩; exact ⟨c3, by simp [hc1 h1.le, hc2 h2.le]⟩
  · rintro ⟨c, rfl⟩; exact ⟨0, 0, c, by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ by linarith⟩

/-- $\ell^2$-decay characterization of $Q(b, \varepsilon, 0)^{-m} w$ for $\varepsilon < 0$. -/
theorem summable_qMat_inv_pow_mulVec_iff_neg {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε)
    (hε : ε < 0) (w : Fin 3 → ℂ) :
    Summable (fun m : ℕ ↦ ‖((qMat b ε 0)⁻¹) ^ m *ᵥ w‖ ^ 2) ↔
      ∃ c1 c2 : ℂ, w = c1 • eigVec1II b ε + c2 • eigVec2II b ε := by
  have hL := lem_PropMatEigII hb hbe hε.ne
  have hi := qMat_inv_eigs hb hbe hε.ne
  have h1 : |(mu1II b ε)⁻¹| < 1 := by
    rw [abs_inv, abs_of_neg (by linarith [hL.2.1])]
    exact inv_lt_one_of_one_lt₀ (by linarith [hL.2.1])
  have h2 : |(mu2II b ε)⁻¹| < 1 := by
    rw [abs_inv, abs_of_pos hL.2.2.2.2.1.2.2.1]; exact inv_lt_one_of_one_lt₀ (hL.2.2.1.1 hε)
  have h3 : 1 < |(mu3II b ε)⁻¹| := by
    rw [abs_inv, abs_of_pos (mu3II_pos hb hbe)]
    exact one_lt_inv_iff₀.mpr ⟨mu3II_pos hb hbe, (hL.2.2.2.1.1 hε).2⟩
  rw [summable_pow_mulVec_iff_of_eig hb hbe hε.ne hi.1 hi.2.1 hi.2.2 h1.ne h2.ne h3.ne']
  constructor
  · rintro ⟨c1, c2, c3, rfl, _, _, hc3⟩; exact ⟨c1, c2, by simp [hc3 h3.le]⟩
  · rintro ⟨c1, c2, rfl⟩
    exact ⟨c1, c2, 0, by simp, fun h ↦ by linarith, fun h ↦ by linarith, fun _ ↦ rfl⟩

end Papers.arxiv_2504_09565

end

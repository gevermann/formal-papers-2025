module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.DeltaTwo

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Sided $\Delta_2$-Condition and Associated Young Functions $\Phi_L, \Psi_L$

This module formalizes Section 6 (Definition 6.1 through Corollary 6.4) of Sergey G. Bobkov and
Friedrich Götze, *On Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued
Functions* (`arXiv:2512.00184v3`). Examples 6.5–6.7 (eqs. (6.8)–(6.9)) live in
`Papers.arxiv_2512_00184.TwoSidedDeltaTwoChar`.

## Main declarations

- `Papers.arxiv_2512_00184.HasTwoSidedDelta2`, `Papers.arxiv_2512_00184.hasTwoSidedDelta2_iff`,
  `Papers.arxiv_2512_00184.HasTwoSidedDelta2.hasDelta2`: Definition 6.1 (eq. (6.1)) and
  implication to the one-sided $\Delta_2$-condition.
- `Papers.arxiv_2512_00184.youngRatio`, `Papers.arxiv_2512_00184.lowerYoungRatio`,
  `Papers.arxiv_2512_00184.hasTwoSidedDelta2_iff_bddAbove_youngRatio`,
  `Papers.arxiv_2512_00184.lowerYoungRatio_eq_inv_youngRatio`: associated Young functions
  $\Phi_L$ (6.2) and $\Psi_L$ (6.4), finiteness equivalence, and inversion identity (6.5).
- `Papers.arxiv_2512_00184.youngRatio_nonneg` through
  `Papers.arxiv_2512_00184.youngRatio_le_rpow_of_one_le`: Proposition 6.2 (eq. (6.3)).
- `Papers.arxiv_2512_00184.lowerYoungRatio_nonneg` through
  `Papers.arxiv_2512_00184.rightDirDeriv_lowerYoungRatio_eq` (including the one-sided calculus
  derivatives `Papers.arxiv_2512_00184.hasDerivWithinAt_Iic_lowerYoungRatio_one` and
  `Papers.arxiv_2512_00184.hasDerivWithinAt_Ici_lowerYoungRatio_one`): Proposition 6.3 (eq. (6.6))
  and the comparison `Papers.arxiv_2512_00184.lowerYoungRatio_le_youngRatio`.
- `Papers.arxiv_2512_00184.p_eq_dirDeriv_of_hasDerivAt_youngRatio_one`,
  `Papers.arxiv_2512_00184.hasDerivAt_youngRatio_one_tfae`,
  `Papers.arxiv_2512_00184.hasDerivAt_youngRatio_one_iff`,
  `Papers.arxiv_2512_00184.youngRatio_differentiableAt_one_tfae`, and
  `Papers.arxiv_2512_00184.youngRatio_differentiableAt_one_iff`: Corollary 6.4 (eq. (6.7)),
  both in explicit-$p$ `HasDerivAt` form and in `DifferentiableAt` form.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 6 (lines 735–852):
  - Definition 6.1 (lines 748–752, eq. (6.1)): `HasTwoSidedDelta2`, `hasTwoSidedDelta2_iff`,
    `HasTwoSidedDelta2.hasDelta2`.
  - Associated Young functions & inversion (lines 763–767, 804–811; eqs. (6.2), (6.4), (6.5)):
    `youngRatio`, `youngRatio_def`, `lowerYoungRatio`, `lowerYoungRatio_def`,
    `hasTwoSidedDelta2_iff_bddAbove_youngRatio`, `lowerYoungRatio_eq_inv_youngRatio`.
  - Proposition 6.2 (lines 771–785, eq. (6.3)): `youngRatio_nonneg` through
    `youngRatio_le_rpow_of_one_le`.
  - Proposition 6.3 (lines 815–829, eq. (6.6)) and comparison $\Psi_L(r) \le \Phi_L(r)$
    (line 834): `lowerYoungRatio_nonneg` through `rightDirDeriv_lowerYoungRatio_eq` (including
    `hasDerivWithinAt_Iic_lowerYoungRatio_one` and `hasDerivWithinAt_Ici_lowerYoungRatio_one`),
    `lowerYoungRatio_le_youngRatio`.
  - Corollary 6.4 (lines 838–850, eq. (6.7)): `p_eq_dirDeriv_of_hasDerivAt_youngRatio_one`,
    `hasDerivAt_youngRatio_one_tfae`, `hasDerivAt_youngRatio_one_iff`,
    `youngRatio_differentiableAt_one_tfae`, `youngRatio_differentiableAt_one_iff`.
  - Examples 6.5–6.7 (lines 854–928, eqs. (6.8)–(6.9)) are formalized in
    `Papers.arxiv_2512_00184.TwoSidedDeltaTwoChar`.

## Formalization notes

- In `Orlicz-norms6-Revision2.tex`, Proposition 6.2(a) (line 775) and the proof of Proposition
  6.2(d) (lines 792–800) write $R$, $R(0)$, $R(r)$, $R(a)$, and $R'(1-)$ in place of $\Phi$,
  $\Phi(0)$, $\Phi(r)$, $\Phi(a)$, and $\Phi'(1-)$; the formalization uses $\Phi_L$
  (`youngRatio L`) throughout as intended.
-/

public section

namespace Papers.arxiv_2512_00184

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Definition 6.1 and Associated Young Functions $\Phi_L, \Psi_L$ -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Definition 6.1** (lines 748–752, eq. (6.1)): $L$ satisfies a two-sided $\Delta_2$-condition
if there exists $C > 0$ such that $L(2x) \le C L(x)$ for all $x \in E$. -/
@[expose] def HasTwoSidedDelta2 (L : E → ℝ) : Prop :=
  ∃ C > 0, ∀ x : E, L ((2 : ℝ) • x) ≤ C * L x

/-- Definitional characterization of `HasTwoSidedDelta2`. -/
@[simp, grind =]
theorem hasTwoSidedDelta2_iff {L : E → ℝ} :
    HasTwoSidedDelta2 L ↔ ∃ C > 0, ∀ x : E, L ((2 : ℝ) • x) ≤ C * L x :=
  Iff.rfl

/-- Every function satisfying the two-sided $\Delta_2$-condition satisfies the one-sided
$\Delta_2$-condition (5.1). -/
theorem HasTwoSidedDelta2.hasDelta2 {L : E → ℝ} (hΔ : HasTwoSidedDelta2 L) : HasDelta2 L :=
  let ⟨C, hC, h⟩ := hΔ
  ⟨C, hC, 1, zero_lt_one, fun x _ ↦ h x⟩

/-- The upper Young function $\Phi_L(r) = \sup_{x \neq 0} \frac{L(rx)}{L(x)}$ ($r \ge 0$)
associated to $L$ from (6.2) (lines 764–767), extended by $0$ for $r < 0$. -/
@[expose] noncomputable def youngRatio (L : E → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) else 0

/-- Definitional formula for `youngRatio`. -/
theorem youngRatio_def (L : E → ℝ) (r : ℝ) :
    youngRatio L r =
      if 0 ≤ r then sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) else 0 :=
  rfl

/-- The lower Young function $\Psi_L(r) = \inf_{x \neq 0} \frac{L(rx)}{L(x)}$ ($r \ge 0$)
associated to $L$ from (6.4) (lines 805–807), extended by $0$ for $r < 0$. -/
@[expose] noncomputable def lowerYoungRatio (L : E → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then sInf ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) else 0

/-- Definitional formula for `lowerYoungRatio`. -/
theorem lowerYoungRatio_def (L : E → ℝ) (r : ℝ) :
    lowerYoungRatio L r =
      if 0 ≤ r then sInf ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) else 0 :=
  rfl

end Definitions

section Auxiliary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cost_pos_of_ne_zero {L : E → ℝ} (hL : IsRadialConvexCost L) {x : E} (hx : x ≠ 0) :
    0 < L x :=
  hL.2.2.2 x hx

private lemma radial_smul_mono {L : E → ℝ} (hL : IsRadialConvexCost L) (x : E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : L (a • x) ≤ L (b • x) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hb : 0 < b := lt_of_le_of_lt ha hlt
    have hcomb : (1 - a / b) • (0 : E) + (a / b) • (b • x) = a • x := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ a hb.ne']
    have hconv := hL.1.2 (mem_univ (0 : E)) (mem_univ (b • x))
      (sub_nonneg.mpr ((div_le_one hb).mpr hab)) (div_nonneg ha hb.le) (sub_add_cancel 1 (a / b))
    rw [hcomb, hL.2.2.1, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
    exact hconv.trans (mul_le_of_le_one_left (hL.2.1 (b • x)) ((div_le_one hb).mpr hab))

private lemma tendsto_slope_nhdsGT_zero' {f : ℝ → ℝ} {f' : ℝ} (hder : HasDerivAt f f' 0) :
    Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 f') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hder
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
  refine (hslope.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope, sub_zero, div_eq_inv_mul]

end Auxiliary

section FinitenessAndInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finiteness characterization (lines 763–767): under `IsRadialConvexCost L`,
`HasTwoSidedDelta2 L` holds if and only if the ratio set defining $\Phi_L(r)$ is bounded above
for every $r > 0$. -/
theorem hasTwoSidedDelta2_iff_bddAbove_youngRatio {L : E → ℝ}
    (hL : IsRadialConvexCost L) :
    HasTwoSidedDelta2 L ↔
      ∀ r : ℝ, 0 < r → BddAbove ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) := by
  constructor
  · rintro ⟨C, _, hC⟩ r hr
    set C₁ : ℝ := max C 1
    have hC₁_ge : 1 ≤ C₁ := le_max_right C 1
    have hpow : ∀ (k : ℕ) (x : E), L (((2 : ℝ) ^ k) • x) ≤ C₁ ^ k * L x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have hstep : L ((2 : ℝ) • (((2 : ℝ) ^ k) • x)) ≤ C₁ * L (((2 : ℝ) ^ k) • x) :=
          (hC _).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hL.2.1 _))
        calc L (((2 : ℝ) ^ (k + 1)) • x)
            = L ((2 : ℝ) • (((2 : ℝ) ^ k) • x)) := by rw [pow_succ', mul_smul]
          _ ≤ C₁ * L (((2 : ℝ) ^ k) • x) := hstep
          _ ≤ C₁ * (C₁ ^ k * L x) := mul_le_mul_of_nonneg_left (ih x) (by positivity)
          _ = C₁ ^ (k + 1) * L x := by rw [pow_succ']; ring
    set k : ℕ := Nat.ceil r
    have hr_le : r ≤ (2 : ℝ) ^ k :=
      (Nat.le_ceil r).trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
    refine ⟨C₁ ^ k, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_iff₀ (cost_pos_of_ne_zero hL hx)]
    exact (radial_smul_mono hL x hr.le hr_le).trans (hpow k x)
  · intro hbdd
    obtain ⟨M, hM⟩ := hbdd 2 zero_lt_two
    refine ⟨max M 1, by positivity, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hL.2.2.1]
    · have hle : L ((2 : ℝ) • x) / L x ≤ max M 1 :=
        (hM ⟨x, hx, rfl⟩).trans (le_max_left M 1)
      exact (div_le_iff₀ (cost_pos_of_ne_zero hL hx)).mp hle

private lemma bddAbove_youngRatio_of_nonneg {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr : 0 ≤ r) :
    BddAbove ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    simp [hL.2.2.1]
  · exact (hasTwoSidedDelta2_iff_bddAbove_youngRatio hL).mp hΔ r hr_pos

private lemma bddBelow_lowerYoungRatio_of_nonneg {L : E → ℝ} (hL : IsRadialConvexCost L) (r : ℝ) :
    BddBelow ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact div_nonneg (hL.2.1 _) (hL.2.1 _)

omit [InnerProductSpace ℝ E] in
private lemma ne_zero_image_nonempty {α : Type*} [Nontrivial E] (f : E → α) :
    (f '' {x : E | x ≠ 0}).Nonempty :=
  let ⟨x, hx⟩ := exists_ne (0 : E)
  ⟨f x, x, hx, rfl⟩

/-- Inversion identity (lines 808–811, eq. (6.5)): $\Psi_L(r) = \Phi_L(1/r)^{-1}$ for all
$r > 0$. -/
theorem lowerYoungRatio_eq_inv_youngRatio [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr : 0 < r) :
    lowerYoungRatio L r = (youngRatio L r⁻¹)⁻¹ := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  simp only [lowerYoungRatio_def, youngRatio_def, hr.le, hr_inv.le, ↓reduceIte]
  set Sr := (fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}
  set Sinv := (fun x : E ↦ L (r⁻¹ • x) / L x) '' {x : E | x ≠ 0}
  have hSr_ne : Sr.Nonempty := ne_zero_image_nonempty _
  have hSinv_ne : Sinv.Nonempty := ne_zero_image_nonempty _
  have hSinv_bdd : BddAbove Sinv := bddAbove_youngRatio_of_nonneg hL hΔ hr_inv.le
  have hSr_bdd_below : BddBelow Sr := bddBelow_lowerYoungRatio_of_nonneg hL r
  have hSinv_pos : 0 < sSup Sinv := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hmem : L (r⁻¹ • x₀) / L x₀ ∈ Sinv := ⟨x₀, hx₀, rfl⟩
    have hpos : 0 < L (r⁻¹ • x₀) / L x₀ :=
      div_pos (cost_pos_of_ne_zero hL (smul_ne_zero hr_inv.ne' hx₀)) (cost_pos_of_ne_zero hL hx₀)
    exact hpos.trans_le (le_csSup hSinv_bdd hmem)
  have hInf_pos : 0 < sInf Sr := by
    obtain ⟨M, hM⟩ := hSinv_bdd
    have hM_pos : 0 < M := hSinv_pos.trans_le (csSup_le hSinv_ne hM)
    refine (inv_pos.mpr hM_pos).trans_le (le_csInf hSr_ne ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hrx_ne : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    have hmem : L (r⁻¹ • (r • x)) / L (r • x) ∈ Sinv := ⟨r • x, hrx_ne, rfl⟩
    have hle : L x / L (r • x) ≤ M := by
      simpa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hM hmem
    have hpos1 : 0 < L x / L (r • x) :=
      div_pos (cost_pos_of_ne_zero hL hx) (cost_pos_of_ne_zero hL hrx_ne)
    calc M⁻¹ ≤ (L x / L (r • x))⁻¹ := inv_anti₀ hpos1 hle
      _ = L (r • x) / L x := inv_div _ _
  apply le_antisymm
  · rw [le_inv_comm₀ hInf_pos hSinv_pos]
    refine csSup_le hSinv_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hinv_y_ne : r⁻¹ • y ≠ 0 := smul_ne_zero hr_inv.ne' hy
    have hmem : L (r • (r⁻¹ • y)) / L (r⁻¹ • y) ∈ Sr := ⟨r⁻¹ • y, hinv_y_ne, rfl⟩
    have hle : sInf Sr ≤ L y / L (r⁻¹ • y) := by
      simpa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using csInf_le hSr_bdd_below hmem
    calc (fun x ↦ L (r⁻¹ • x) / L x) y = (L y / L (r⁻¹ • y))⁻¹ := (inv_div _ _).symm
      _ ≤ (sInf Sr)⁻¹ := inv_anti₀ hInf_pos hle
  · refine le_csInf hSr_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hrx_ne : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    have hmem : L (r⁻¹ • (r • x)) / L (r • x) ∈ Sinv := ⟨r • x, hrx_ne, rfl⟩
    have hle : L x / L (r • x) ≤ sSup Sinv := by
      simpa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using le_csSup hSinv_bdd hmem
    have hpos1 : 0 < L x / L (r • x) :=
      div_pos (cost_pos_of_ne_zero hL hx) (cost_pos_of_ne_zero hL hrx_ne)
    calc (sSup Sinv)⁻¹ ≤ (L x / L (r • x))⁻¹ := inv_anti₀ hpos1 hle
      _ = L (r • x) / L x := inv_div _ _

end FinitenessAndInversion

/-! ### 2. Proposition 6.2: Properties of $\Phi_L$ -/

section Proposition62

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proposition 6.2(a): $\Phi_L(r) \ge 0$ for every $r \in \mathbb{R}$. -/
theorem youngRatio_nonneg {L : E → ℝ} (hL : IsRadialConvexCost L) (r : ℝ) :
    0 ≤ youngRatio L r := by
  rw [youngRatio_def]
  split_ifs with hr
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨x, -, rfl⟩
    exact div_nonneg (hL.2.1 _) (hL.2.1 _)
  · exact le_rfl

/-- Proposition 6.2(a): $\Phi_L(0) = 0$. -/
theorem youngRatio_zero [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    youngRatio L 0 = 0 := by
  simp only [youngRatio_def, le_rfl, ↓reduceIte]
  have himg : ((fun x : E ↦ L ((0 : ℝ) • x) / L x) '' {x : E | x ≠ 0}) = {(0 : ℝ)} := by
    ext y
    simp only [zero_smul, hL.2.2.1, zero_div, mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    exact ⟨x₀, hx₀, hy.symm⟩
  rw [himg, csSup_singleton]

/-- Proposition 6.2(b): $\Phi_L(1) = 1$. -/
theorem youngRatio_one [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    youngRatio L 1 = 1 := by
  simp only [youngRatio_def, zero_le_one, ↓reduceIte]
  have himg : ((fun x : E ↦ L ((1 : ℝ) • x) / L x) '' {x : E | x ≠ 0}) = {(1 : ℝ)} := by
    ext y
    simp only [one_smul, mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [div_self (cost_pos_of_ne_zero hL hx).ne'] at hy
      exact hy.symm
    · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
      exact ⟨x₀, hx₀, by rw [div_self (cost_pos_of_ne_zero hL hx₀).ne', hy]⟩
  rw [himg, csSup_singleton]

variable [Nontrivial E]

/-- Proposition 6.2(a): $\Phi_L(r) > 0$ for every $r > 0$. -/
theorem youngRatio_pos {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L)
    {r : ℝ} (hr : 0 < r) : 0 < youngRatio L r := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hbdd := bddAbove_youngRatio_of_nonneg hL hΔ hr.le
  simp only [youngRatio_def, hr.le, ↓reduceIte]
  have hnum : 0 < L (r • x₀) := cost_pos_of_ne_zero hL (smul_ne_zero hr.ne' hx₀)
  exact (div_pos hnum (cost_pos_of_ne_zero hL hx₀)).trans_le (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)

/-- Proposition 6.2(a): $\Phi_L$ is non-decreasing on $[0, \infty)$. -/
theorem youngRatio_mono {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L) :
    MonotoneOn (youngRatio L) (Set.Ici (0 : ℝ)) := by
  intro r hr s hs hrs
  rw [mem_Ici] at hr hs
  simp only [youngRatio_def, hr, hs, ↓reduceIte]
  have hne : ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}).Nonempty :=
    ne_zero_image_nonempty _
  have hbdd := bddAbove_youngRatio_of_nonneg hL hΔ hs
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hle : L (r • x) / L x ≤ L (s • x) / L x :=
    div_le_div_of_nonneg_right (radial_smul_mono hL x hr hrs) (cost_pos_of_ne_zero hL hx).le
  exact hle.trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- Proposition 6.2(a): $\Phi_L$ is convex on $[0, \infty)$. -/
theorem convexOn_youngRatio {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (youngRatio L) := by
  refine ⟨convex_Ici 0, fun r hr s hs a b ha hb hab ↦ ?_⟩
  rw [mem_Ici] at hr hs
  simp only [smul_eq_mul]
  have hars : 0 ≤ a * r + b * s := by positivity
  simp only [youngRatio_def, hars, hr, hs, ↓reduceIte]
  have hne : ((fun x : E ↦ L ((a * r + b * s) • x) / L x) '' {x : E | x ≠ 0}).Nonempty :=
    ne_zero_image_nonempty _
  have hbdd_r := bddAbove_youngRatio_of_nonneg hL hΔ hr
  have hbdd_s := bddAbove_youngRatio_of_nonneg hL hΔ hs
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hLx : 0 < L x := cost_pos_of_ne_zero hL hx
  have hcomb : (a * r + b * s) • x = a • (r • x) + b • (s • x) := by
    rw [add_smul, mul_smul, mul_smul]
  have hconv := hL.1.2 (mem_univ (r • x)) (mem_univ (s • x)) ha hb hab
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hdiv : L ((a * r + b * s) • x) / L x ≤
      a * (L (r • x) / L x) + b * (L (s • x) / L x) := by
    rw [div_le_iff₀ hLx]
    calc L ((a * r + b * s) • x) ≤ a * L (r • x) + b * L (s • x) := hconv
      _ = (a * (L (r • x) / L x) + b * (L (s • x) / L x)) * L x := by field_simp [hLx.ne']
  have h1 : L (r • x) / L x ≤ sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) :=
    le_csSup hbdd_r ⟨x, hx, rfl⟩
  have h2 : L (s • x) / L x ≤ sSup ((fun x : E ↦ L (s • x) / L x) '' {x : E | x ≠ 0}) :=
    le_csSup hbdd_s ⟨x, hx, rfl⟩
  calc L ((a * r + b * s) • x) / L x
      ≤ a * (L (r • x) / L x) + b * (L (s • x) / L x) := hdiv
    _ ≤ a * sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) +
          b * sSup ((fun x : E ↦ L (s • x) / L x) '' {x : E | x ≠ 0}) := by gcongr

private lemma leftDirDeriv_one_eq_leftDirDerivOn {f : ℝ → ℝ} (hf0 : ∀ r ≤ 0, f r = 0)
    (hf1 : f 1 = 1) (hbdd : BddAbove ((fun t : ℝ ↦ (f 1 - f (1 - t)) / t) ''
      {t : ℝ | 0 < t ∧ 1 - t ∈ Set.Ici (0 : ℝ)})) :
    leftDirDeriv f 1 1 = TauCeti.leftDirDerivOn f (Set.Ici (0 : ℝ)) 1 1 := by
  rw [leftDirDeriv_def, TauCeti.leftDirDeriv_def, TauCeti.leftDirDerivOn_def]
  simp only [smul_eq_mul, mul_one]
  have hsub_all : ∀ y ∈ (fun t : ℝ ↦ (f 1 - f (1 - t)) / t) '' Ioi (0 : ℝ),
      y ≤ sSup ((fun t : ℝ ↦ (f 1 - f (1 - t)) / t) ''
        {t : ℝ | 0 < t ∧ 1 - t ∈ Set.Ici (0 : ℝ)}) := by
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    by_cases ht1 : t ≤ 1
    · exact le_csSup hbdd ⟨t, ⟨ht, mem_Ici.mpr (sub_nonneg.mpr ht1)⟩, rfl⟩
    · push Not at ht1
      have h0 : f (1 - t) = 0 := hf0 (1 - t) (by linarith)
      have h1_mem : (1 : ℝ) ∈ (fun s : ℝ ↦ (f 1 - f (1 - s)) / s) ''
          {s : ℝ | 0 < s ∧ 1 - s ∈ Set.Ici (0 : ℝ)} :=
        ⟨1, ⟨zero_lt_one, by simp⟩, by simp [hf1, hf0 0 le_rfl]⟩
      have hle1 : (f 1 - f (1 - t)) / t ≤ 1 := by
        rw [hf1, h0, sub_zero, div_le_one ht]
        exact ht1.le
      exact hle1.trans (le_csSup hbdd h1_mem)
  have hne : ((fun t : ℝ ↦ (f 1 - f (1 - t)) / t) ''
      {t : ℝ | 0 < t ∧ 1 - t ∈ Set.Ici (0 : ℝ)}).Nonempty :=
    ⟨(f 1 - f (1 - 1)) / 1, ⟨1, ⟨zero_lt_one, by simp⟩, rfl⟩⟩
  apply le_antisymm
  · exact csSup_le ⟨(f 1 - f (1 - 1)) / 1, ⟨1, zero_lt_one, rfl⟩⟩ hsub_all
  · exact csSup_le_csSup ⟨_, hsub_all⟩ hne (fun _ ⟨t, ht, hy⟩ ↦ ⟨t, ht.1, hy⟩)

private lemma leftDirDeriv_youngRatio_eq_on {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    leftDirDeriv (youngRatio L) 1 1 =
      TauCeti.leftDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
  refine leftDirDeriv_one_eq_leftDirDerivOn (fun r hr ↦ ?_) (youngRatio_one hL) ?_
  · rcases hr.eq_or_lt with rfl | hlt
    · exact youngRatio_zero hL
    · simp [youngRatio_def, not_le.mpr hlt]
  · have h := TauCeti.bddAbove_backward_secants (convexOn_youngRatio hL hΔ) (x := (1 : ℝ))
      (u := (1 : ℝ)) ⟨1, zero_lt_one, by norm_num⟩
    simpa only [smul_eq_mul, mul_one] using h

omit [Nontrivial E] in
private lemma rightDirDeriv_youngRatio_eq_on (L : E → ℝ) :
    dirDeriv (youngRatio L) 1 1 =
      TauCeti.rightDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
  rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ, TauCeti.rightDirDerivOn_def,
    TauCeti.rightDirDerivOn_def]
  congr 1; ext y
  simp only [mem_image, mem_ofPred_eq, mem_univ, and_true, mem_Ici, smul_eq_mul, mul_one]
  exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨t, ⟨ht, by linarith⟩, hy⟩, fun ⟨t, ⟨ht, _⟩, hy⟩ ↦ ⟨t, ht, hy⟩⟩

/-- Proposition 6.2(b): $1 \le \Phi_L'(1-)$. -/
theorem one_le_leftDirDeriv_youngRatio {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    1 ≤ leftDirDeriv (youngRatio L) 1 1 := by
  rw [leftDirDeriv_youngRatio_eq_on hL hΔ]
  have hsec := TauCeti.secant_le_leftDirDerivOn (convexOn_youngRatio hL hΔ) (x := (1 : ℝ))
    (u := (1 : ℝ)) ⟨1, zero_lt_one, by norm_num⟩ zero_lt_one (by norm_num)
  rw [smul_eq_mul, mul_one, sub_self, youngRatio_one hL, youngRatio_zero hL,
    sub_zero, div_one] at hsec
  exact hsec

/-- Proposition 6.2(b): $\Phi_L'(1-) \le \Phi_L'(1+)$. -/
theorem leftDirDeriv_le_rightDirDeriv_youngRatio {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    leftDirDeriv (youngRatio L) 1 1 ≤ dirDeriv (youngRatio L) 1 1 := by
  rw [leftDirDeriv_youngRatio_eq_on hL hΔ, rightDirDeriv_youngRatio_eq_on L]
  exact TauCeti.leftDirDerivOn_le_rightDirDerivOn (convexOn_youngRatio hL hΔ)
    ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1, zero_lt_one, by norm_num⟩

/-- Proposition 6.2(c): $\Phi_L(rs) \le \Phi_L(r) \Phi_L(s)$ for all $r, s \ge 0$. -/
theorem youngRatio_mul_le {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    youngRatio L (r * s) ≤ youngRatio L r * youngRatio L s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [youngRatio_zero hL]
  · have hrs : 0 ≤ r * s := mul_nonneg hr hs
    simp only [youngRatio_def, hrs, hr, hs, ↓reduceIte]
    have hne : ((fun x : E ↦ L ((r * s) • x) / L x) '' {x : E | x ≠ 0}).Nonempty :=
      ne_zero_image_nonempty _
    have hbdd_r := bddAbove_youngRatio_of_nonneg hL hΔ hr
    have hbdd_s := bddAbove_youngRatio_of_nonneg hL hΔ hs
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hsx_ne : s • x ≠ 0 := smul_ne_zero hs_pos.ne' hx
    have hLsx : 0 < L (s • x) := cost_pos_of_ne_zero hL hsx_ne
    have h1 : L (r • (s • x)) / L (s • x) ≤
        sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) :=
      le_csSup hbdd_r ⟨s • x, hsx_ne, rfl⟩
    have h2 : L (s • x) / L x ≤
        sSup ((fun x : E ↦ L (s • x) / L x) '' {x : E | x ≠ 0}) :=
      le_csSup hbdd_s ⟨x, hx, rfl⟩
    have hnonneg_r : 0 ≤ sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) := by
      simpa [youngRatio_def, hr] using youngRatio_nonneg hL r
    calc L ((r * s) • x) / L x
        = (L (r • (s • x)) / L (s • x)) * (L (s • x) / L x) := by
          rw [mul_smul, div_mul_div_cancel₀ hLsx.ne']
      _ ≤ sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) *
            sSup ((fun x : E ↦ L (s • x) / L x) '' {x : E | x ≠ 0}) :=
          mul_le_mul h1 h2 (div_nonneg (hL.2.1 _) (cost_pos_of_ne_zero hL hx).le) hnonneg_r

private lemma youngRatio_pow_le {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L)
    {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    youngRatio L (a ^ m) ≤ youngRatio L a ^ m := by
  induction m with
  | zero => simp [youngRatio_one hL]
  | succ m ih =>
    rw [pow_succ', pow_succ']
    refine (youngRatio_mul_le hL hΔ ha (pow_nonneg ha m)).trans ?_
    exact mul_le_mul_of_nonneg_left ih (youngRatio_nonneg hL a)

private lemma youngRatio_le_self_of_le_one {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    youngRatio L r ≤ r := by
  have hconv := (convexOn_youngRatio hL hΔ).2 (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr zero_le_one) (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
  have hcomb : (1 - r) * (0 : ℝ) + r * 1 = r := by ring
  rw [smul_eq_mul, smul_eq_mul, hcomb, youngRatio_zero hL, youngRatio_one hL,
    smul_eq_mul, smul_eq_mul] at hconv
  linarith

/-- Proposition 6.2(d) ($0 \le r \le 1$, eq. (6.3)): $\Phi_L(r) \le r^{p_-}$ where
$p_- = \Phi_L'(1-)$. -/
theorem youngRatio_le_rpow_of_le_one {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    youngRatio L r ≤ r ^ leftDirDeriv (youngRatio L) 1 1 := by
  set p : ℝ := leftDirDeriv (youngRatio L) 1 1
  have hp_ge_one : 1 ≤ p := one_le_leftDirDeriv_youngRatio hL hΔ
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_ge_one
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp [youngRatio_zero hL, Real.zero_rpow hp_pos.ne']
  · rcases hr1.eq_or_lt with rfl | hr_lt
    · simp [youngRatio_one hL]
    · have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt
      have hconv := convexOn_youngRatio hL hΔ
      have hΦ1 : youngRatio L 1 = 1 := youngRatio_one hL
      have htend_Φ : Tendsto (fun t : ℝ ↦ (1 - youngRatio L (1 - t)) / t) (𝓝[>] 0) (𝓝 p) := by
        have h := TauCeti.tendsto_leftDirDerivOn hconv (x := (1 : ℝ)) (u := (1 : ℝ))
          (by norm_num) ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
        have hp_eq : TauCeti.leftDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1 = p :=
          (leftDirDeriv_youngRatio_eq_on hL hΔ).symm
        simpa [smul_eq_mul, mul_one, hΦ1, hp_eq] using h
      have hlim1 : Tendsto (fun t : ℝ ↦ youngRatio L (1 - t)) (𝓝[>] 0) (𝓝 1) := by
        have h0 : Tendsto (fun t : ℝ ↦ 1 - t * ((1 - youngRatio L (1 - t)) / t)) (𝓝[>] 0)
            (𝓝 (1 - 0 * p)) :=
          tendsto_const_nhds.sub
            (((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul htend_Φ)
        rw [zero_mul, sub_zero] at h0
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [mul_div_cancel₀ _ ht.ne', sub_sub_cancel]
      have htend_log1 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / (-t)) (𝓝[>] 0) (𝓝 1) := by
        have hder : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
            (hasDerivAt_id (0 : ℝ)).const_sub 1
          have hcomp := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 h1
          rw [sub_zero, inv_one, one_mul] at hcomp
          exact hcomp
        have hs := tendsto_slope_nhdsGT_zero' hder
        simp only [sub_zero, Real.log_one] at hs
        have hneg : Tendsto (fun t : ℝ ↦ -((Real.log (1 - t) - 0) / t)) (𝓝[>] 0) (𝓝 1) := by
          simpa using hs.neg
        refine hneg.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        ring
      have htend_logΦ : Tendsto (fun t : ℝ ↦ Real.log (youngRatio L (1 - t)) / (-t))
          (𝓝[>] 0) (𝓝 p) := by
        have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, youngRatio L (1 - t) < 1 := by
          filter_upwards [htend_Φ.eventually (lt_mem_nhds (half_lt_self hp_pos)),
            self_mem_nhdsWithin] with t ht (hpos : 0 < t)
          rw [lt_div_iff₀ hpos] at ht
          have hpos_prod : 0 < p / 2 * t := mul_pos (half_pos hp_pos) hpos
          linarith
        have hlog_slope : Tendsto (fun u : ℝ ↦ Real.log u / (u - 1)) (𝓝[<] 1) (𝓝 1) := by
          have hder : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
          have hslope := hasDerivAt_iff_tendsto_slope.mp hder
          have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) := nhdsWithin_mono 1 (fun _ hu ↦ ne_of_lt hu)
          refine (hslope.mono_left hle).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u _
          simp [slope, Real.log_one, div_eq_inv_mul]
        have hcomp : Tendsto (fun t : ℝ ↦ Real.log (youngRatio L (1 - t)) /
            (youngRatio L (1 - t) - 1)) (𝓝[>] 0) (𝓝 1) :=
          hlog_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim1, hlt1⟩)
        have hprod := hcomp.mul htend_Φ
        rw [one_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [hlt1] with t ht
        have hne1 : youngRatio L (1 - t) - 1 ≠ 0 := sub_ne_zero.mpr ht.ne
        have halg : Real.log (youngRatio L (1 - t)) / (youngRatio L (1 - t) - 1) *
            ((1 - youngRatio L (1 - t)) / t) =
            Real.log (youngRatio L (1 - t)) / (-t) *
              ((youngRatio L (1 - t) - 1) / (youngRatio L (1 - t) - 1)) := by ring
        rw [halg, div_self hne1, mul_one]
      have htend_exp : Tendsto (fun t : ℝ ↦ (youngRatio L (1 - t))⁻¹ *
          Real.exp ((Real.log (youngRatio L (1 - t)) / Real.log (1 - t)) * Real.log r))
          (𝓝[>] 0) (𝓝 (r ^ p)) := by
        have hquot : Tendsto (fun t : ℝ ↦ (Real.log (youngRatio L (1 - t)) / (-t)) /
            (Real.log (1 - t) / (-t))) (𝓝[>] 0) (𝓝 (p / 1)) :=
          htend_logΦ.div htend_log1 one_ne_zero
        rw [div_one] at hquot
        have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hquot.mul_const (Real.log r))
        have hmul := (hlim1.inv₀ one_ne_zero).mul hexp
        have htarget : (1 : ℝ)⁻¹ * Real.exp (p * Real.log r) = r ^ p := by
          rw [inv_one, one_mul, Real.rpow_def_of_pos hr_pos, mul_comm]
        rw [htarget] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        dsimp only [Function.comp_apply]
        have hne_neg : -t ≠ 0 := neg_ne_zero.mpr ht.ne'
        rw [div_div_div_cancel_right₀ hne_neg]
      refine ge_of_tendsto htend_exp ?_
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with t ⟨ht0, ht1⟩
      set a : ℝ := 1 - t
      have ha_pos : 0 < a := sub_pos.mpr ht1
      have ha_lt : a < 1 := by linarith
      have hloga_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt
      set m : ℕ := Nat.floor (Real.log r / Real.log a)
      have hm_le : (m : ℝ) ≤ Real.log r / Real.log a :=
        Nat.floor_le (div_nonneg_iff.mpr (Or.inr ⟨hlogr_neg.le, hloga_neg.le⟩))
      have hm_gt : Real.log r / Real.log a - 1 < (m : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.log r / Real.log a)]
      have hr_le_am : r ≤ a ^ m := by
        rw [← Real.log_le_log_iff hr_pos (pow_pos ha_pos m), Real.log_pow]
        exact (le_div_iff_of_neg hloga_neg).mp hm_le
      have hΦa_pos : 0 < youngRatio L a := youngRatio_pos hL hΔ ha_pos
      have hΦa_lt1 : youngRatio L a < 1 :=
        (youngRatio_le_self_of_le_one hL hΔ ha_pos.le ha_lt.le).trans_lt ha_lt
      have hlogΦa_neg : Real.log (youngRatio L a) < 0 := Real.log_neg hΦa_pos hΦa_lt1
      have hexp_bound : (m : ℝ) * Real.log (youngRatio L a) ≤
          -Real.log (youngRatio L a) +
            (Real.log (youngRatio L a) / Real.log a) * Real.log r := by
        have h1 : (m : ℝ) * Real.log (youngRatio L a) ≤
            (Real.log r / Real.log a - 1) * Real.log (youngRatio L a) :=
          mul_le_mul_of_nonpos_right hm_gt.le hlogΦa_neg.le
        have h2 : (Real.log r / Real.log a - 1) * Real.log (youngRatio L a) =
            -Real.log (youngRatio L a) +
              (Real.log (youngRatio L a) / Real.log a) * Real.log r := by ring
        linarith
      calc youngRatio L r
          ≤ youngRatio L (a ^ m) :=
            youngRatio_mono hL hΔ (mem_Ici.mpr hr_pos.le)
              (mem_Ici.mpr (pow_nonneg ha_pos.le m)) hr_le_am
        _ ≤ youngRatio L a ^ m := youngRatio_pow_le hL hΔ ha_pos.le m
        _ = Real.exp ((m : ℝ) * Real.log (youngRatio L a)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hΦa_pos, mul_comm]
        _ ≤ Real.exp (-Real.log (youngRatio L a) +
              (Real.log (youngRatio L a) / Real.log a) * Real.log r) :=
            Real.exp_le_exp.mpr hexp_bound
        _ = (youngRatio L a)⁻¹ *
              Real.exp ((Real.log (youngRatio L a) / Real.log a) * Real.log r) := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_log hΦa_pos]

/-- Proposition 6.2(d) ($r \ge 1$, eq. (6.3)): $\Phi_L(r) \le r^{p_+}$ where
$p_+ = \Phi_L'(1+)$. -/
theorem youngRatio_le_rpow_of_one_le {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr : 1 ≤ r) :
    youngRatio L r ≤ r ^ dirDeriv (youngRatio L) 1 1 := by
  set p : ℝ := dirDeriv (youngRatio L) 1 1
  rcases hr.eq_or_lt with rfl | hr_gt
  · simp [youngRatio_one hL]
  · have hp_ge_one : 1 ≤ p :=
      (one_le_leftDirDeriv_youngRatio hL hΔ).trans
        (leftDirDeriv_le_rightDirDeriv_youngRatio hL hΔ)
    have hp_pos : 0 < p := zero_lt_one.trans_le hp_ge_one
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt
    have hconv := convexOn_youngRatio hL hΔ
    have hΦ1 : youngRatio L 1 = 1 := youngRatio_one hL
    have htend_Φ : Tendsto (fun t : ℝ ↦ (youngRatio L (1 + t) - 1) / t) (𝓝[>] 0) (𝓝 p) := by
      have h := TauCeti.tendsto_rightDirDerivOn hconv (x := (1 : ℝ)) (u := (1 : ℝ))
        (by norm_num) ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
      have hp_eq : TauCeti.rightDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1 = p :=
        (rightDirDeriv_youngRatio_eq_on L).symm
      simpa [smul_eq_mul, mul_one, hΦ1, hp_eq] using h
    have hlim1 : Tendsto (fun t : ℝ ↦ youngRatio L (1 + t)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ t * ((youngRatio L (1 + t) - 1) / t) + 1) (𝓝[>] 0)
          (𝓝 (0 * p + 1)) :=
        (((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul htend_Φ).add
          tendsto_const_nhds
      rw [zero_mul, zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [mul_div_cancel₀ _ ht.ne', sub_add_cancel]
    have htend_log1 : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[>] 0) (𝓝 1) := by
      have hder : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have hcomp := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp 0 h1
        rw [add_zero, inv_one, mul_one] at hcomp
        exact hcomp
      simpa [Real.log_one] using tendsto_slope_nhdsGT_zero' hder
    have htend_logΦ : Tendsto (fun t : ℝ ↦ Real.log (youngRatio L (1 + t)) / t)
        (𝓝[>] 0) (𝓝 p) := by
      have hgt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < youngRatio L (1 + t) := by
        filter_upwards [htend_Φ.eventually (lt_mem_nhds (half_lt_self hp_pos)),
          self_mem_nhdsWithin] with t ht (hpos : 0 < t)
        rw [lt_div_iff₀ hpos] at ht
        have hpos_prod : 0 < p / 2 * t := mul_pos (half_pos hp_pos) hpos
        linarith
      have hlog_slope : Tendsto (fun u : ℝ ↦ Real.log u / (u - 1)) (𝓝[>] 1) (𝓝 1) := by
        have hder : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
        have hslope := hasDerivAt_iff_tendsto_slope.mp hder
        have hle : 𝓝[>] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) := nhdsWithin_mono 1 (fun _ hu ↦ ne_of_gt hu)
        refine (hslope.mono_left hle).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u _
        simp [slope, Real.log_one, div_eq_inv_mul]
      have hcomp : Tendsto (fun t : ℝ ↦ Real.log (youngRatio L (1 + t)) /
          (youngRatio L (1 + t) - 1)) (𝓝[>] 0) (𝓝 1) :=
        hlog_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim1, hgt1⟩)
      have hprod := hcomp.mul htend_Φ
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hgt1] with t ht
      rw [div_mul_div_cancel₀ (sub_ne_zero.mpr ht.ne')]
    have htend_exp : Tendsto (fun t : ℝ ↦ youngRatio L (1 + t) *
        Real.exp ((Real.log (youngRatio L (1 + t)) / Real.log (1 + t)) * Real.log r))
        (𝓝[>] 0) (𝓝 (r ^ p)) := by
      have hquot : Tendsto (fun t : ℝ ↦ (Real.log (youngRatio L (1 + t)) / t) /
          (Real.log (1 + t) / t)) (𝓝[>] 0) (𝓝 (p / 1)) :=
        htend_logΦ.div htend_log1 one_ne_zero
      rw [div_one] at hquot
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hquot.mul_const (Real.log r))
      have hmul := hlim1.mul hexp
      have htarget : (1 : ℝ) * Real.exp (p * Real.log r) = r ^ p := by
        rw [one_mul, Real.rpow_def_of_pos (zero_lt_one.trans hr_gt), mul_comm]
      rw [htarget] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      rw [div_div_div_cancel_right₀ ht.ne']
    refine ge_of_tendsto htend_exp ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set a : ℝ := 1 + t
    have ha_gt : 1 < a := by linarith
    have hloga_pos : 0 < Real.log a := Real.log_pos ha_gt
    set m : ℕ := Nat.floor (Real.log r / Real.log a) + 1
    have hm_gt : Real.log r / Real.log a < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ Real.log r / Real.log a + 1 := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (div_nonneg hlogr_pos.le hloga_pos.le)]
    have hr_le_am : r ≤ a ^ m := by
      rw [← Real.log_le_log_iff (zero_lt_one.trans hr_gt) (pow_pos (zero_lt_one.trans ha_gt) m),
        Real.log_pow]
      exact (div_lt_iff₀ hloga_pos).mp hm_gt |>.le
    have hΦa_ge_one : 1 ≤ youngRatio L a := by
      rw [← hΦ1]
      exact youngRatio_mono hL hΔ (mem_Ici.mpr zero_le_one)
        (mem_Ici.mpr (zero_le_one.trans ha_gt.le)) ha_gt.le
    have hΦa_pos : 0 < youngRatio L a := zero_lt_one.trans_le hΦa_ge_one
    have hlogΦa_nonneg : 0 ≤ Real.log (youngRatio L a) := Real.log_nonneg hΦa_ge_one
    calc youngRatio L r
        ≤ youngRatio L (a ^ m) :=
          youngRatio_mono hL hΔ (mem_Ici.mpr (zero_le_one.trans hr))
            (mem_Ici.mpr (pow_nonneg (by linarith) m)) hr_le_am
      _ ≤ youngRatio L a ^ m := youngRatio_pow_le hL hΔ (by linarith) m
      _ = Real.exp ((m : ℝ) * Real.log (youngRatio L a)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hΦa_pos, mul_comm]
      _ ≤ Real.exp ((Real.log r / Real.log a + 1) * Real.log (youngRatio L a)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_le hlogΦa_nonneg)
      _ = youngRatio L a *
            Real.exp ((Real.log (youngRatio L a) / Real.log a) * Real.log r) := by
          have hexp_add : (Real.log r / Real.log a + 1) * Real.log (youngRatio L a) =
              Real.log (youngRatio L a) +
                (Real.log (youngRatio L a) / Real.log a) * Real.log r := by ring
          rw [hexp_add, Real.exp_add, Real.exp_log hΦa_pos]

end Proposition62

/-! ### 3. Proposition 6.3: Properties of $\Psi_L$ -/

section Proposition63

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proposition 6.3(a): $\Psi_L(r) \ge 0$ for every $r \in \mathbb{R}$. -/
theorem lowerYoungRatio_nonneg {L : E → ℝ} (hL : IsRadialConvexCost L) (r : ℝ) :
    0 ≤ lowerYoungRatio L r := by
  rw [lowerYoungRatio_def]
  split_ifs with hr
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨x, -, rfl⟩
    exact div_nonneg (hL.2.1 _) (hL.2.1 _)
  · exact le_rfl

/-- Proposition 6.3(a): $\Psi_L(0) = 0$. -/
theorem lowerYoungRatio_zero [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    lowerYoungRatio L 0 = 0 := by
  simp only [lowerYoungRatio_def, le_rfl, ↓reduceIte]
  have himg : ((fun x : E ↦ L ((0 : ℝ) • x) / L x) '' {x : E | x ≠ 0}) = {(0 : ℝ)} := by
    ext y
    simp only [zero_smul, hL.2.2.1, zero_div, mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    exact ⟨x₀, hx₀, hy.symm⟩
  rw [himg, csInf_singleton]

/-- Proposition 6.3(b): $\Psi_L(1) = 1$. -/
theorem lowerYoungRatio_one [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    lowerYoungRatio L 1 = 1 := by
  simp only [lowerYoungRatio_def, zero_le_one, ↓reduceIte]
  have himg : ((fun x : E ↦ L ((1 : ℝ) • x) / L x) '' {x : E | x ≠ 0}) = {(1 : ℝ)} := by
    ext y
    simp only [one_smul, mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [div_self (cost_pos_of_ne_zero hL hx).ne'] at hy
      exact hy.symm
    · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
      exact ⟨x₀, hx₀, by rw [div_self (cost_pos_of_ne_zero hL hx₀).ne', hy]⟩
  rw [himg, csInf_singleton]

variable [Nontrivial E]

/-- Comparison $\Psi_L(r) \le \Phi_L(r)$ for all $r \ge 0$ (line 834). -/
theorem lowerYoungRatio_le_youngRatio {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr : 0 ≤ r) :
    lowerYoungRatio L r ≤ youngRatio L r := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hbdd_sup := bddAbove_youngRatio_of_nonneg hL hΔ hr
  have hbdd_inf := bddBelow_lowerYoungRatio_of_nonneg hL r
  simp only [lowerYoungRatio_def, youngRatio_def, hr, ↓reduceIte]
  exact (csInf_le hbdd_inf ⟨x₀, hx₀, rfl⟩).trans (le_csSup hbdd_sup ⟨x₀, hx₀, rfl⟩)

/-- Proposition 6.3(a): $\Psi_L(r) > 0$ for every $r > 0$. -/
theorem lowerYoungRatio_pos {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L)
    {r : ℝ} (hr : 0 < r) : 0 < lowerYoungRatio L r := by
  rw [lowerYoungRatio_eq_inv_youngRatio hL hΔ hr]
  exact inv_pos.mpr (youngRatio_pos hL hΔ (inv_pos.mpr hr))

/-- Proposition 6.3(a): $\Psi_L$ is non-decreasing on $[0, \infty)$. -/
theorem lowerYoungRatio_mono {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L) :
    MonotoneOn (lowerYoungRatio L) (Set.Ici (0 : ℝ)) := by
  intro r hr s hs hrs
  rw [mem_Ici] at hr hs
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [lowerYoungRatio_zero hL]
    exact lowerYoungRatio_nonneg hL s
  · have hs_pos : 0 < s := hr_pos.trans_le hrs
    rw [lowerYoungRatio_eq_inv_youngRatio hL hΔ hr_pos,
      lowerYoungRatio_eq_inv_youngRatio hL hΔ hs_pos]
    have hΦ_s : 0 < youngRatio L s⁻¹ := youngRatio_pos hL hΔ (inv_pos.mpr hs_pos)
    have hinv_le : s⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hrs
    have hmono := youngRatio_mono hL hΔ (mem_Ici.mpr (inv_nonneg.mpr hs_pos.le))
      (mem_Ici.mpr (inv_nonneg.mpr hr_pos.le)) hinv_le
    exact inv_anti₀ hΦ_s hmono

/-- Proposition 6.3(c): $\Psi_L(rs) \ge \Psi_L(r) \Psi_L(s)$ for all $r, s \ge 0$. -/
theorem lowerYoungRatio_mul_ge {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    lowerYoungRatio L r * lowerYoungRatio L s ≤ lowerYoungRatio L (r * s) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [lowerYoungRatio_zero hL]
  · rcases hs.eq_or_lt with rfl | hs_pos
    · simp [lowerYoungRatio_zero hL]
    · have hrs_pos : 0 < r * s := mul_pos hr_pos hs_pos
      rw [lowerYoungRatio_eq_inv_youngRatio hL hΔ hr_pos,
        lowerYoungRatio_eq_inv_youngRatio hL hΔ hs_pos,
        lowerYoungRatio_eq_inv_youngRatio hL hΔ hrs_pos, ← mul_inv]
      have hpos_prod : 0 < youngRatio L (r * s)⁻¹ :=
        youngRatio_pos hL hΔ (inv_pos.mpr hrs_pos)
      have hsub : youngRatio L (r * s)⁻¹ ≤ youngRatio L r⁻¹ * youngRatio L s⁻¹ := by
        rw [mul_inv]
        exact youngRatio_mul_le hL hΔ (inv_nonneg.mpr hr_pos.le) (inv_nonneg.mpr hs_pos.le)
      exact inv_anti₀ hpos_prod hsub

/-- Proposition 6.3(d) ($0 \le r \le 1$, eq. (6.6)): $\Psi_L(r) \ge r^{p_+}$ where
$p_+ = \Phi_L'(1+)$. -/
theorem rpow_le_lowerYoungRatio_of_le_one {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ dirDeriv (youngRatio L) 1 1 ≤ lowerYoungRatio L r := by
  set p : ℝ := dirDeriv (youngRatio L) 1 1
  have hp_pos : 0 < p := zero_lt_one.trans_le
    ((one_le_leftDirDeriv_youngRatio hL hΔ).trans
      (leftDirDeriv_le_rightDirDeriv_youngRatio hL hΔ))
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp [lowerYoungRatio_zero hL, Real.zero_rpow hp_pos.ne']
  · rw [lowerYoungRatio_eq_inv_youngRatio hL hΔ hr_pos]
    have hinv_ge : 1 ≤ r⁻¹ := one_le_inv₀ hr_pos |>.mpr hr1
    have hΦ_le : youngRatio L r⁻¹ ≤ (r⁻¹) ^ p :=
      youngRatio_le_rpow_of_one_le hL hΔ hinv_ge
    have hΦ_pos : 0 < youngRatio L r⁻¹ := youngRatio_pos hL hΔ (inv_pos.mpr hr_pos)
    calc r ^ p = ((r⁻¹) ^ p)⁻¹ := by rw [Real.inv_rpow hr_pos.le, inv_inv]
      _ ≤ (youngRatio L r⁻¹)⁻¹ := inv_anti₀ hΦ_pos hΦ_le

/-- Proposition 6.3(d) ($r \ge 1$, eq. (6.6)): $\Psi_L(r) \ge r^{p_-}$ where
$p_- = \Phi_L'(1-)$. -/
theorem rpow_le_lowerYoungRatio_of_one_le {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) {r : ℝ} (hr : 1 ≤ r) :
    r ^ leftDirDeriv (youngRatio L) 1 1 ≤ lowerYoungRatio L r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [lowerYoungRatio_eq_inv_youngRatio hL hΔ hr_pos]
  have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hΦ_le : youngRatio L r⁻¹ ≤ (r⁻¹) ^ leftDirDeriv (youngRatio L) 1 1 :=
    youngRatio_le_rpow_of_le_one hL hΔ (inv_nonneg.mpr hr_pos.le) hinv_le
  have hΦ_pos : 0 < youngRatio L r⁻¹ := youngRatio_pos hL hΔ (inv_pos.mpr hr_pos)
  calc r ^ leftDirDeriv (youngRatio L) 1 1
      = ((r⁻¹) ^ leftDirDeriv (youngRatio L) 1 1)⁻¹ := by rw [Real.inv_rpow hr_pos.le, inv_inv]
    _ ≤ (youngRatio L r⁻¹)⁻¹ := inv_anti₀ hΦ_pos hΦ_le

omit [InnerProductSpace ℝ E] [Nontrivial E] in
private lemma bernoulli_rpow {x p : ℝ} (hx : -1 < x) (hp : 1 ≤ p) :
    1 + p * x ≤ (1 + x) ^ p := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ p) := convexOn_rpow hp
  have hder : HasDerivAt (fun u : ℝ ↦ u ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
  have hline : HasLineDerivAt ℝ (fun u : ℝ ↦ u ^ p) p 1 1 := by
    simpa using (hder.hasFDerivAt.hasLineDerivAt 1)
  have hdir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
    (S := Set.Ici (0 : ℝ)) hconv (by rw [interior_Ici]; exact zero_lt_one) hline
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have ht : 0 < -x := neg_pos.mpr hx_neg
    have hsec := TauCeti.secant_le_leftDirDerivOn hconv (x := (1 : ℝ)) (u := (1 : ℝ))
      ⟨1, zero_lt_one, by norm_num⟩ ht
      (by rw [smul_eq_mul, mul_one]; exact mem_Ici.mpr (by linarith))
    rw [smul_eq_mul, mul_one, Real.one_rpow, hdir.1, div_le_iff₀ ht] at hsec
    have hsub : 1 - (-x) = 1 + x := sub_neg_eq_add 1 x
    rw [hsub] at hsec
    linarith
  · simp
  · have hsec := TauCeti.rightDirDerivOn_le_secant hconv (x := (1 : ℝ)) (u := (1 : ℝ))
      ⟨1, zero_lt_one, by norm_num⟩ hx_pos
      (by rw [smul_eq_mul, mul_one]; exact mem_Ici.mpr (by linarith))
    rw [smul_eq_mul, mul_one, Real.one_rpow, hdir.2, le_div_iff₀ hx_pos] at hsec
    linarith

/-- Proposition 6.3(b) (left calculus derivative, line 821):
$\Psi_L$ is left-differentiable at $1$ with $\Psi_L'(1-) = \Phi_L'(1+)$. -/
theorem hasDerivWithinAt_Iic_lowerYoungRatio_one {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    HasDerivWithinAt (lowerYoungRatio L) (dirDeriv (youngRatio L) 1 1) (Set.Iic (1 : ℝ)) 1 := by
  set p : ℝ := dirDeriv (youngRatio L) 1 1
  have hΨ1 : lowerYoungRatio L 1 = 1 := lowerYoungRatio_one hL
  have htend_Φ : Tendsto (fun s : ℝ ↦ (youngRatio L (1 + s) - 1) / s) (𝓝[>] 0) (𝓝 p) := by
    have h := TauCeti.tendsto_rightDirDerivOn (convexOn_youngRatio hL hΔ) (x := (1 : ℝ))
      (u := (1 : ℝ)) (by norm_num) ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
    have hp_eq : TauCeti.rightDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1 = p :=
      (rightDirDeriv_youngRatio_eq_on L).symm
    simpa [smul_eq_mul, mul_one, youngRatio_one hL, hp_eq] using h
  have hmap : Tendsto (fun t : ℝ ↦ t / (1 - t)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℝ ↦ t / (1 - t)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      exact div_pos ht0 (sub_pos.mpr ht1)
  have htend_slope : Tendsto (fun t : ℝ ↦ (youngRatio L (1 + t / (1 - t)) - 1) / (t / (1 - t)))
      (𝓝[>] 0) (𝓝 p) := htend_Φ.comp hmap
  have htend_val : Tendsto (fun t : ℝ ↦ youngRatio L (1 + t / (1 - t))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ (t / (1 - t)) *
        ((youngRatio L (1 + t / (1 - t)) - 1) / (t / (1 - t))) + 1) (𝓝[>] 0) (𝓝 (0 * p + 1)) := by
      have hlim0 : Tendsto (fun t : ℝ ↦ t / (1 - t)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_nhdsWithin_iff.mp hmap).1
      exact (hlim0.mul htend_slope).add tendsto_const_nhds
    rw [zero_mul, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hne : t / (1 - t) ≠ 0 := (div_pos ht0 (sub_pos.mpr ht1)).ne'
    rw [mul_div_cancel₀ _ hne, sub_add_cancel]
  have htend_inv1m : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_quot : Tendsto (fun t : ℝ ↦
      (lowerYoungRatio L 1 - lowerYoungRatio L (1 - t)) / t) (𝓝[>] 0) (𝓝 p) := by
    have hprod := ((htend_val.inv₀ one_ne_zero).mul htend_slope).mul htend_inv1m
    rw [inv_one, one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    rw [hΨ1, lowerYoungRatio_eq_inv_youngRatio hL hΔ h1t]
    have hinv_eq : (1 - t)⁻¹ = 1 + t / (1 - t) := by
      field_simp [h1t.ne']
      ring
    rw [hinv_eq]
    set Φ := youngRatio L (1 + t / (1 - t))
    have hΦ_pos : 0 < Φ := by
      have h1pos : 0 < 1 + t / (1 - t) := by positivity
      exact youngRatio_pos hL hΔ h1pos
    field_simp [hΦ_pos.ne', ht0.ne', h1t.ne']
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun u : ℝ ↦ 1 - u) 1 :=
        continuousAt_const.sub continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
      exact sub_pos.mpr hu
  refine (htend_quot.comp hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu.ne
  simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, sub_sub_cancel]
  field_simp [hne, (sub_pos.mpr hu).ne']
  ring

/-- Proposition 6.3(b): $\Psi_L'(1-) = \Phi_L'(1+)$. -/
theorem leftDirDeriv_lowerYoungRatio_eq {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    leftDirDeriv (lowerYoungRatio L) 1 1 = dirDeriv (youngRatio L) 1 1 := by
  set p : ℝ := dirDeriv (youngRatio L) 1 1
  have hp_ge_one : 1 ≤ p :=
    (one_le_leftDirDeriv_youngRatio hL hΔ).trans
      (leftDirDeriv_le_rightDirDeriv_youngRatio hL hΔ)
  rw [leftDirDeriv_def, TauCeti.leftDirDeriv_def]
  simp only [smul_eq_mul, mul_one]
  have hΨ1 : lowerYoungRatio L 1 = 1 := lowerYoungRatio_one hL
  have hub : ∀ y ∈ (fun t : ℝ ↦ (lowerYoungRatio L 1 - lowerYoungRatio L (1 - t)) / t) ''
      Ioi (0 : ℝ), y ≤ p := by
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    dsimp only
    rw [hΨ1]
    by_cases ht1 : 1 ≤ t
    · have h0 : lowerYoungRatio L (1 - t) = 0 := by
        rcases (sub_nonpos.mpr ht1).eq_or_lt with h_eq | h_lt
        · rw [h_eq]; exact lowerYoungRatio_zero hL
        · simp [lowerYoungRatio_def, not_le.mpr h_lt]
      rw [h0, sub_zero, div_le_iff₀ ht]
      calc (1 : ℝ) ≤ t := ht1
        _ = 1 * t := (one_mul t).symm
        _ ≤ p * t := mul_le_mul_of_nonneg_right hp_ge_one ht.le
    · push Not at ht1
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have hpow : (1 - t) ^ p ≤ lowerYoungRatio L (1 - t) :=
        rpow_le_lowerYoungRatio_of_le_one hL hΔ h1t_pos.le (by linarith)
      have hbern : 1 - p * t ≤ (1 - t) ^ p := by
        have h := bernoulli_rpow (x := -t) (by linarith) hp_ge_one
        simpa [sub_eq_add_neg, mul_neg] using h
      rw [div_le_iff₀ ht]
      linarith
  have hbdd : BddAbove ((fun t : ℝ ↦ (lowerYoungRatio L 1 - lowerYoungRatio L (1 - t)) / t) ''
      Ioi (0 : ℝ)) := ⟨p, hub⟩
  apply le_antisymm
  · refine csSup_le ?_ hub
    exact ⟨(lowerYoungRatio L 1 - lowerYoungRatio L (1 - 1)) / 1, ⟨1, zero_lt_one, rfl⟩⟩
  · have hslope : Tendsto (slope (lowerYoungRatio L) 1) (𝓝[<] 1) (𝓝 p) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_Iic_lowerYoungRatio_one hL hΔ)
      simpa only [Set.Iic_sdiff_right] using h
    have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 :=
          continuousAt_const.sub continuousAt_id
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact sub_lt_self 1 ht
    have htend_quot : Tendsto (fun t : ℝ ↦
        (lowerYoungRatio L 1 - lowerYoungRatio L (1 - t)) / t) (𝓝[>] 0) (𝓝 p) := by
      refine (hslope.comp hsub).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, sub_sub_cancel_left]
      field_simp [ht.ne']
      ring
    refine le_of_tendsto htend_quot ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Proposition 6.3(b) (right calculus derivative, line 821):
$\Psi_L$ is right-differentiable at $1$ with $\Psi_L'(1+) = \Phi_L'(1-)$. -/
theorem hasDerivWithinAt_Ici_lowerYoungRatio_one {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    HasDerivWithinAt (lowerYoungRatio L) (leftDirDeriv (youngRatio L) 1 1) (Set.Ici (1 : ℝ)) 1 := by
  set p : ℝ := leftDirDeriv (youngRatio L) 1 1
  have hΨ1 : lowerYoungRatio L 1 = 1 := lowerYoungRatio_one hL
  have htend_Φ : Tendsto (fun s : ℝ ↦ (1 - youngRatio L (1 - s)) / s) (𝓝[>] 0) (𝓝 p) := by
    have h := TauCeti.tendsto_leftDirDerivOn (convexOn_youngRatio hL hΔ) (x := (1 : ℝ))
      (u := (1 : ℝ)) (by norm_num) ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
    have hp_eq : TauCeti.leftDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1 = p :=
      (leftDirDeriv_youngRatio_eq_on hL hΔ).symm
    simpa [smul_eq_mul, mul_one, youngRatio_one hL, hp_eq] using h
  have hmap : Tendsto (fun t : ℝ ↦ t / (1 + t)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℝ ↦ t / (1 + t)) 0 :=
        continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht (by linarith)
  have htend_slope : Tendsto (fun t : ℝ ↦ (1 - youngRatio L (1 - t / (1 + t))) / (t / (1 + t)))
      (𝓝[>] 0) (𝓝 p) := htend_Φ.comp hmap
  have htend_val : Tendsto (fun t : ℝ ↦ youngRatio L (1 - t / (1 + t))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 - (t / (1 + t)) *
        ((1 - youngRatio L (1 - t / (1 + t))) / (t / (1 + t)))) (𝓝[>] 0) (𝓝 (1 - 0 * p)) := by
      have hlim0 : Tendsto (fun t : ℝ ↦ t / (1 + t)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_nhdsWithin_iff.mp hmap).1
      exact tendsto_const_nhds.sub (hlim0.mul htend_slope)
    rw [zero_mul, sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hne : t / (1 + t) ≠ 0 := (div_pos ht (by linarith)).ne'
    rw [mul_div_cancel₀ _ hne, sub_sub_cancel]
  have htend_inv1p : Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_quot : Tendsto (fun t : ℝ ↦
      (lowerYoungRatio L (1 + t) - lowerYoungRatio L 1) / t) (𝓝[>] 0) (𝓝 p) := by
    have hprod := ((htend_val.inv₀ one_ne_zero).mul htend_slope).mul htend_inv1p
    rw [inv_one, one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1t : 0 < 1 + t := by linarith
    rw [hΨ1, lowerYoungRatio_eq_inv_youngRatio hL hΔ h1t]
    have hinv_eq : (1 + t)⁻¹ = 1 - t / (1 + t) := by
      field_simp [h1t.ne']
      ring
    rw [hinv_eq]
    set Φ := youngRatio L (1 - t / (1 + t))
    have hΦ_pos : 0 < Φ := by
      have hsub_pos : 0 < 1 - t / (1 + t) := by
        rw [sub_pos, div_lt_one h1t]
        linarith
      exact youngRatio_pos hL hΔ hsub_pos
    field_simp [hΦ_pos.ne', ht.ne', h1t.ne']
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  have hsub : Tendsto (fun u : ℝ ↦ u - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun u : ℝ ↦ u - 1) 1 :=
        continuousAt_id.sub continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
      exact sub_pos.mpr hu
  refine (htend_quot.comp hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u _
  simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel, div_eq_inv_mul]

/-- Proposition 6.3(b): $\Psi_L'(1+) = \Phi_L'(1-)$. -/
theorem rightDirDeriv_lowerYoungRatio_eq {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    dirDeriv (lowerYoungRatio L) 1 1 = leftDirDeriv (youngRatio L) 1 1 := by
  set p : ℝ := leftDirDeriv (youngRatio L) 1 1
  have hp_ge_one : 1 ≤ p := one_le_leftDirDeriv_youngRatio hL hΔ
  rw [dirDeriv_def, TauCeti.rightDirDeriv_def]
  simp only [smul_eq_mul, mul_one]
  have hΨ1 : lowerYoungRatio L 1 = 1 := lowerYoungRatio_one hL
  have hlb : ∀ y ∈ (fun t : ℝ ↦ (lowerYoungRatio L (1 + t) - lowerYoungRatio L 1) / t) ''
      Ioi (0 : ℝ), p ≤ y := by
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    dsimp only
    rw [hΨ1]
    have hpow : (1 + t) ^ p ≤ lowerYoungRatio L (1 + t) :=
      rpow_le_lowerYoungRatio_of_one_le hL hΔ (by linarith)
    have hbern : 1 + p * t ≤ (1 + t) ^ p :=
      bernoulli_rpow (x := t) (by linarith) hp_ge_one
    rw [le_div_iff₀ ht]
    linarith
  have hbdd : BddBelow ((fun t : ℝ ↦ (lowerYoungRatio L (1 + t) - lowerYoungRatio L 1) / t) ''
      Ioi (0 : ℝ)) := ⟨p, hlb⟩
  apply le_antisymm
  · have hslope : Tendsto (slope (lowerYoungRatio L) 1) (𝓝[>] 1) (𝓝 p) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_Ici_lowerYoungRatio_one hL hΔ)
      simpa only [Set.Ici_sdiff_left] using h
    have hadd : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ ↦ 1 + t) 0 :=
          continuousAt_const.add continuousAt_id
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact lt_add_of_pos_right 1 ht
    have htend_quot : Tendsto (fun t : ℝ ↦
        (lowerYoungRatio L (1 + t) - lowerYoungRatio L 1) / t) (𝓝[>] 0) (𝓝 p) := by
      refine (hslope.comp hadd).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel_left,
        div_eq_inv_mul]
    refine ge_of_tendsto htend_quot ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact csInf_le hbdd ⟨t, ht, rfl⟩
  · refine le_csInf ?_ hlb
    exact ⟨(lowerYoungRatio L (1 + 1) - lowerYoungRatio L 1) / 1, ⟨1, zero_lt_one, rfl⟩⟩

end Proposition63

/-! ### 4. Corollary 6.4: Positive Homogeneity Characterization -/

section Corollary64

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- **Corollary 6.4** (TFAE form, lines 838–847, eq. (6.7)): under `IsRadialConvexCost L`
and `HasTwoSidedDelta2 L`, differentiability of $\Phi_L$ at $1$ (with derivative
$p = \Phi_L'(1)$), equality $\Phi_L(r) = \Psi_L(r) = r^p$ for all $r \ge 0$, and positive
homogeneity $L(rx) = r^p L(x)$ for all $x \in E, r \ge 0$ are equivalent. -/
theorem youngRatio_differentiableAt_one_tfae {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    List.TFAE [
      DifferentiableAt ℝ (youngRatio L) 1,
      ∀ r : ℝ, 0 ≤ r →
        youngRatio L r = r ^ deriv (youngRatio L) 1 ∧
          lowerYoungRatio L r = r ^ deriv (youngRatio L) 1,
      ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ deriv (youngRatio L) 1 * L x
    ] := by
  set p : ℝ := deriv (youngRatio L) 1
  tfae_have 1 → 2 := by
    intro hdiff r hr
    have hline : HasLineDerivAt ℝ (youngRatio L) p 1 1 := by
      simpa [p] using (hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt 1)
    have hdir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
      (S := Set.Ici (0 : ℝ)) (convexOn_youngRatio hL hΔ)
      (by rw [interior_Ici]; exact zero_lt_one) hline
    have hp_left : leftDirDeriv (youngRatio L) 1 1 = p := by
      rw [leftDirDeriv_youngRatio_eq_on hL hΔ]; exact hdir.1
    have hp_right : dirDeriv (youngRatio L) 1 1 = p := by
      rw [rightDirDeriv_youngRatio_eq_on L]; exact hdir.2
    have hle_eq : lowerYoungRatio L r ≤ youngRatio L r := lowerYoungRatio_le_youngRatio hL hΔ hr
    rcases le_total r 1 with hr1 | hr1
    · have h1 : youngRatio L r ≤ r ^ p := hp_left ▸ youngRatio_le_rpow_of_le_one hL hΔ hr hr1
      have h2 : r ^ p ≤ lowerYoungRatio L r :=
        hp_right ▸ rpow_le_lowerYoungRatio_of_le_one hL hΔ hr hr1
      exact ⟨le_antisymm h1 (h2.trans hle_eq), le_antisymm (hle_eq.trans h1) h2⟩
    · have h1 : youngRatio L r ≤ r ^ p := hp_right ▸ youngRatio_le_rpow_of_one_le hL hΔ hr1
      have h2 : r ^ p ≤ lowerYoungRatio L r :=
        hp_left ▸ rpow_le_lowerYoungRatio_of_one_le hL hΔ hr1
      exact ⟨le_antisymm h1 (h2.trans hle_eq), le_antisymm (hle_eq.trans h1) h2⟩
  tfae_have 2 → 3 := by
    intro hrat x r hr
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hL.2.2.1]
    · have hLx : 0 < L x := cost_pos_of_ne_zero hL hx
      have hbdd_sup := bddAbove_youngRatio_of_nonneg hL hΔ hr
      have hbdd_inf := bddBelow_lowerYoungRatio_of_nonneg hL r
      have h1 : L (r • x) / L x ≤ r ^ p := by
        rw [← (hrat r hr).1]
        simp only [youngRatio_def, hr, ↓reduceIte]
        exact le_csSup hbdd_sup ⟨x, hx, rfl⟩
      have h2 : r ^ p ≤ L (r • x) / L x := by
        rw [← (hrat r hr).2]
        simp only [lowerYoungRatio_def, hr, ↓reduceIte]
        exact csInf_le hbdd_inf ⟨x, hx, rfl⟩
      exact (div_eq_iff hLx.ne').mp (le_antisymm h1 h2)
  tfae_have 3 → 1 := by
    intro hhom
    have heq_on : Set.EqOn (youngRatio L) (fun r : ℝ ↦ r ^ p) (Ioi (0 : ℝ)) := by
      intro r (hr : 0 < r)
      simp only [youngRatio_def, hr.le, ↓reduceIte]
      have himg : ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) = {r ^ p} := by
        ext y
        simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
        · rw [hhom x r hr.le, mul_div_cancel_right₀ _ (cost_pos_of_ne_zero hL hx).ne'] at hy
          exact hy.symm
        · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
          exact ⟨x₀, hx₀, by
            rw [hhom x₀ r hr.le, mul_div_cancel_right₀ _ (cost_pos_of_ne_zero hL hx₀).ne', hy]⟩
      rw [himg, csSup_singleton]
    have hdiff_rpow : DifferentiableAt ℝ (fun r : ℝ ↦ r ^ p) 1 :=
      Real.differentiableAt_rpow_const_of_ne p one_ne_zero
    exact hdiff_rpow.congr_of_eventuallyEq (heq_on.eventuallyEq_of_mem (Ioi_mem_nhds zero_lt_one))
  tfae_finish

/-- **Corollary 6.4** (lines 838–847, eq. (6.7)): differentiability of $\Phi_L$ at $1$ is
equivalent to both $\Phi_L(r) = \Psi_L(r) = r^p$ ($r \ge 0$) and positive homogeneity
$L(rx) = r^p L(x)$ ($r \ge 0$) with $p = \Phi_L'(1)$. -/
theorem youngRatio_differentiableAt_one_iff {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) :
    DifferentiableAt ℝ (youngRatio L) 1 ↔
      (∀ r : ℝ, 0 ≤ r →
        youngRatio L r = r ^ deriv (youngRatio L) 1 ∧
          lowerYoungRatio L r = r ^ deriv (youngRatio L) 1) ∧
      (∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ deriv (youngRatio L) 1 * L x) :=
  ⟨fun h ↦ ⟨((youngRatio_differentiableAt_one_tfae hL hΔ).out 1 2).mp h,
      ((youngRatio_differentiableAt_one_tfae hL hΔ).out 1 3).mp h⟩,
   fun ⟨h, _⟩ ↦ ((youngRatio_differentiableAt_one_tfae hL hΔ).out 1 2).mpr h⟩

/-- Under `IsRadialConvexCost L` and `HasTwoSidedDelta2 L`, if $\Phi_L$ has derivative $p$ at
$1$, then necessarily $p = p_- = p_+$ (line 850). -/
theorem p_eq_dirDeriv_of_hasDerivAt_youngRatio_one {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) {p : ℝ} (hder : HasDerivAt (youngRatio L) p 1) :
    p = leftDirDeriv (youngRatio L) 1 1 ∧ p = dirDeriv (youngRatio L) 1 1 := by
  have hline : HasLineDerivAt ℝ (youngRatio L) p 1 1 := by
    simpa using (hder.hasFDerivAt.hasLineDerivAt 1)
  have hdir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
    (S := Set.Ici (0 : ℝ)) (convexOn_youngRatio hL hΔ)
    (by rw [interior_Ici]; exact zero_lt_one) hline
  exact ⟨by rw [leftDirDeriv_youngRatio_eq_on hL hΔ, hdir.1],
    by rw [rightDirDeriv_youngRatio_eq_on L, hdir.2]⟩

/-- **Corollary 6.4** (explicit-$p$ TFAE form, lines 838–847, eq. (6.7)): under
`IsRadialConvexCost L` and `HasTwoSidedDelta2 L`, for any $p \in \mathbb{R}$, $\Phi_L$ having
derivative $p$ at $1$, equality $\Phi_L(r) = \Psi_L(r) = r^p$ for all $r \ge 0$, and positive
homogeneity $L(rx) = r^p L(x)$ for all $x \in E, r \ge 0$ are equivalent. -/
theorem hasDerivAt_youngRatio_one_tfae {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) (p : ℝ) :
    List.TFAE [
      HasDerivAt (youngRatio L) p 1,
      ∀ r : ℝ, 0 ≤ r → youngRatio L r = r ^ p ∧ lowerYoungRatio L r = r ^ p,
      ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ p * L x
    ] := by
  tfae_have 1 → 2 := by
    intro hder r hr
    obtain ⟨hp_left, hp_right⟩ := p_eq_dirDeriv_of_hasDerivAt_youngRatio_one hL hΔ hder
    have hle_eq : lowerYoungRatio L r ≤ youngRatio L r := lowerYoungRatio_le_youngRatio hL hΔ hr
    rcases le_total r 1 with hr1 | hr1
    · have h1 : youngRatio L r ≤ r ^ p := hp_left ▸ youngRatio_le_rpow_of_le_one hL hΔ hr hr1
      have h2 : r ^ p ≤ lowerYoungRatio L r :=
        hp_right ▸ rpow_le_lowerYoungRatio_of_le_one hL hΔ hr hr1
      exact ⟨le_antisymm h1 (h2.trans hle_eq), le_antisymm (hle_eq.trans h1) h2⟩
    · have h1 : youngRatio L r ≤ r ^ p := hp_right ▸ youngRatio_le_rpow_of_one_le hL hΔ hr1
      have h2 : r ^ p ≤ lowerYoungRatio L r :=
        hp_left ▸ rpow_le_lowerYoungRatio_of_one_le hL hΔ hr1
      exact ⟨le_antisymm h1 (h2.trans hle_eq), le_antisymm (hle_eq.trans h1) h2⟩
  tfae_have 2 → 3 := by
    intro hrat x r hr
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hL.2.2.1]
    · have hLx : 0 < L x := cost_pos_of_ne_zero hL hx
      have hbdd_sup := bddAbove_youngRatio_of_nonneg hL hΔ hr
      have hbdd_inf := bddBelow_lowerYoungRatio_of_nonneg hL r
      have h1 : L (r • x) / L x ≤ r ^ p := by
        rw [← (hrat r hr).1]
        simp only [youngRatio_def, hr, ↓reduceIte]
        exact le_csSup hbdd_sup ⟨x, hx, rfl⟩
      have h2 : r ^ p ≤ L (r • x) / L x := by
        rw [← (hrat r hr).2]
        simp only [lowerYoungRatio_def, hr, ↓reduceIte]
        exact csInf_le hbdd_inf ⟨x, hx, rfl⟩
      exact (div_eq_iff hLx.ne').mp (le_antisymm h1 h2)
  tfae_have 3 → 1 := by
    intro hhom
    have heq_on : Set.EqOn (youngRatio L) (fun r : ℝ ↦ r ^ p) (Ioi (0 : ℝ)) := by
      intro r (hr : 0 < r)
      simp only [youngRatio_def, hr.le, ↓reduceIte]
      have himg : ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) = {r ^ p} := by
        ext y
        simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
        · rw [hhom x r hr.le, mul_div_cancel_right₀ _ (cost_pos_of_ne_zero hL hx).ne'] at hy
          exact hy.symm
        · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
          exact ⟨x₀, hx₀, by
            rw [hhom x₀ r hr.le, mul_div_cancel_right₀ _ (cost_pos_of_ne_zero hL hx₀).ne', hy]⟩
      rw [himg, csSup_singleton]
    have hder_rpow : HasDerivAt (fun r : ℝ ↦ r ^ p) p 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
    exact hder_rpow.congr_of_eventuallyEq (heq_on.eventuallyEq_of_mem (Ioi_mem_nhds zero_lt_one))
  tfae_finish

/-- **Corollary 6.4** (explicit-$p$ form, lines 838–847, eq. (6.7)): for any $p \in \mathbb{R}$,
$\Phi_L$ has derivative $p$ at $1$ if and only if both $\Phi_L(r) = \Psi_L(r) = r^p$ ($r \ge 0$)
and positive homogeneity $L(rx) = r^p L(x)$ ($x \in E, r \ge 0$) hold. -/
theorem hasDerivAt_youngRatio_one_iff {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasTwoSidedDelta2 L) (p : ℝ) :
    HasDerivAt (youngRatio L) p 1 ↔
      (∀ r : ℝ, 0 ≤ r → youngRatio L r = r ^ p ∧ lowerYoungRatio L r = r ^ p) ∧
      (∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ p * L x) :=
  ⟨fun h ↦ ⟨((hasDerivAt_youngRatio_one_tfae hL hΔ p).out 1 2).mp h,
      ((hasDerivAt_youngRatio_one_tfae hL hΔ p).out 1 3).mp h⟩,
   fun ⟨h, _⟩ ↦ ((hasDerivAt_youngRatio_one_tfae hL hΔ p).out 1 2).mpr h⟩

end Corollary64

end Papers.arxiv_2512_00184

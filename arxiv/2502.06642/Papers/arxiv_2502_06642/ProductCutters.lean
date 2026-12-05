module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Simeon Reich, Rafał
   Zalas, "Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond
   Two", arXiv:2502.06642, https://arxiv.org/abs/2502.06642v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06642.RelaxedCutters

/-!
# Product of Two Relaxed Cutters

This module establishes the fundamental properties of the product $U \circ T$ of a
$\lambda$-relaxed cutter $T$ and a $\mu$-relaxed cutter $U$ on a real inner product space
$H$ when $\lambda, \mu > 0$, $\lambda \mu < 4$, and $\mathrm{Fix}(T) \cap \mathrm{Fix}(U) \ne
\emptyset$:

1. Closedness and convexity of fixed-point sets of cutters and relaxed cutters.
2. The product relaxation parameter $\nu = \frac{4(\lambda + \mu - \lambda \mu)}{4 - \lambda \mu}$
   and auxiliary constants $\alpha$, $\alpha^*$, and $\beta$, together with their sign cases,
   lower bounds, and quadratic identity.
3. The inner-product lower-bound estimates `lem_LB1_strong` and `lem_LB1`, the composition
   theorem (`fixedPoints_comp_eq_inter`, `isRelaxedCutter_comp`,
   `isCutter_krasnoselskiiAvg_comp`), and the specialization to conically averaged operators
   (`IsConicallyAveraged`, `IsConicallyAveraged.exists_isFirmlyNonexpansive`, `rem_BDP22`,
   `rem_BDP22_left`).
4. The residual-to-displacement lower bound (`lem_LB2_uncond`, `lem_LB2`, and the equality-parameter
   counterexample `lem_LB2_counterexample`) as well as the sub-two specialization and sharp
   constant analysis (`rem_CRZ18_a_counterexample`, `rem_CRZ18_a_sum_sq`, `rem_CRZ18_a_sharp`).

## Main declarations

- `IsCutter.mem_fixedPoints_iff_forall_inner_le_zero`, `IsCutter.isClosed_fixedPoints`,
  `IsCutter.convex_fixedPoints`, `IsRelaxedCutter.isClosed_fixedPoints`,
  `IsRelaxedCutter.convex_fixedPoints`
- `prodRelaxParam`, `prodRelaxParam_def`, `prodRelaxParam_apply`, `prodRelaxParam_comm`,
  `cutterAlpha`, `cutterAlpha_def`, `cutterAlpha_apply`, `cutterAlphaStar`, `cutterAlphaStar_def`,
  `cutterAlphaStar_apply`, `cutterBeta`, `cutterBeta_def`, `cutterBeta_apply`
- `prodRelaxParam_pos`, `lem_ni_cases`, `lem_ni_max`,
  `inv_sub_inv_prodRelaxParam_nonneg_left`, `inv_sub_inv_prodRelaxParam_nonneg_right`,
  `lem_ni_eq2`, `cutterBeta_pos`, `cutterAlpha_ne_zero`, `cutterAlpha_ne_zero_of_two_le_max`,
  `cutterAlphaStar_pos`, `abs_cutterAlpha_le_cutterAlphaStar`
- `lem_LB1_strong`, `lem_LB1`
- `fixedPoints_comp_eq_inter`, `isRelaxedCutter_comp`, `isCutter_krasnoselskiiAvg_comp`
- `IsConicallyAveraged`, `isConicallyAveraged_def`, `isConicallyAveraged_iff`,
  `IsConicallyAveraged.isRelaxedCutter`, `IsConicallyAveraged.exists_isFirmlyNonexpansive`,
  `rem_BDP22`, `rem_BDP22_left`
- `lem_LB2_counterexample`, `lem_LB2_uncond`, `lem_LB2`
- `rem_CRZ18_a_counterexample`, `rem_CRZ18_a_sum_sq`, `rem_CRZ18_a_sharp`

## Source correspondence

Anchored to `CRZ20250206.tex` (`arXiv:2502.06642v1`):
- Section 2.2: `prodRelaxParam`, `prodRelaxParam_pos`, `lem_ni_cases`,
  `lem_ni_max`, `lem_ni_eq2`.
- Section 2.2: `lem_LB1_strong`, `lem_LB1`.
- Section 2.2: `fixedPoints_comp_eq_inter`, `isRelaxedCutter_comp`,
  `isCutter_krasnoselskiiAvg_comp`.
- Section 2.2: `IsConicallyAveraged`,
  `IsConicallyAveraged.isRelaxedCutter`, `IsConicallyAveraged.exists_isFirmlyNonexpansive`,
  `rem_BDP22`, `rem_BDP22_left`.
- Section 3: `cutterAlpha`, `cutterAlphaStar`, `cutterBeta`,
  `lem_LB2_counterexample`, `lem_LB2_uncond`, `lem_LB2`.
- Section 3 (`\label{rem:CRZ18}`(a)): `rem_CRZ18_a_counterexample`, `rem_CRZ18_a_sum_sq`,
  `rem_CRZ18_a_sharp`.

## Formalization Notes

- In `\label{lem:LB2}`, the stated nonvanishing $\alpha \ne 0$ fails when $\lambda = \mu \in (0, 2)$
  (`lem_LB2_counterexample` for $\lambda = \mu = 1$ on $\mathbb{R}^2$). Adding $\lambda \ne \mu$
  gives `lem_LB2`, while replacing $|\alpha|$ by `cutterAlphaStar` (using
  $\bar{\alpha} = \sqrt{\lambda^{-1} - \nu^{-1}} + \sqrt{\mu^{-1} - \nu^{-1}}$ when
  $\max\{\lambda, \mu\} < 2$) yields the unconditional bound `lem_LB2_uncond`.
- In `\label{rem:CRZ18}`(a), the sub-two specialization states the constant
  $(2 - \max\{\lambda, \mu\}) / \max\{\lambda, \mu\}$, which omits a factor of $2$ in the
  denominator (`rem_CRZ18_a_counterexample` on $\mathbb{R}^2$ with $\lambda = \mu = 1$); the sharp
  bound holds with $(2 - \max\{\lambda, \mu\}) / (2 \max\{\lambda, \mu\})$ (`rem_CRZ18_a_sharp`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_06642

/-! ### Closedness and Convexity of Fixed-Point Sets -/

section FixedPointGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point $z \in H$ is a fixed point of a cutter $T$ if and only if
$\langle z - T(x), x - T(x) \rangle \le 0$ for every $x \in H$. -/
theorem IsCutter.mem_fixedPoints_iff_forall_inner_le_zero {T : H → H} (hT : IsCutter T)
    {z : H} :
    z ∈ Function.fixedPoints T ↔ ∀ x : H, ⟪z - T x, x - T x⟫_ℝ ≤ 0 := by
  refine ⟨fun hz x ↦ hT.inner_le_zero x hz, fun h ↦ ?_⟩
  have hself := h z
  rw [real_inner_self_eq_norm_sq] at hself
  have hnorm0 : ‖z - T z‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hself (sq_nonneg _))
  exact Function.mem_fixedPoints_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

private lemma isCutter_fixedPoints_eq_iInter {T : H → H} (hT : IsCutter T) :
    Function.fixedPoints T = ⋂ x : H, {z : H | ⟪z - T x, x - T x⟫_ℝ ≤ 0} := by
  ext z; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact hT.mem_fixedPoints_iff_forall_inner_le_zero

/-- The fixed-point set of any cutter is closed. -/
theorem IsCutter.isClosed_fixedPoints {T : H → H} (hT : IsCutter T) :
    IsClosed (Function.fixedPoints T) := by
  rw [isCutter_fixedPoints_eq_iInter hT]
  exact isClosed_iInter fun x ↦
    isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

/-- The fixed-point set of any cutter is convex. -/
theorem IsCutter.convex_fixedPoints {T : H → H} (hT : IsCutter T) :
    Convex ℝ (Function.fixedPoints T) := by
  rw [isCutter_fixedPoints_eq_iInter hT]
  refine convex_iInter fun x z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hsub : (a • z₁ + b • z₂) - T x = a • (z₁ - T x) + b • (z₂ - T x) := by
    calc (a • z₁ + b • z₂) - T x = (a • z₁ + b • z₂) - (a + b) • T x := by rw [hab, one_smul]
      _ = a • (z₁ - T x) + b • (z₂ - T x) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hz₁) (mul_nonpos_of_nonneg_of_nonpos hb hz₂)

/-- The fixed-point set of any $\lambda$-relaxed cutter is closed. -/
theorem IsRelaxedCutter.isClosed_fixedPoints {lam : ℝ} {T : H → H} (hT : IsRelaxedCutter lam T) :
    IsClosed (Function.fixedPoints T) := by
  obtain ⟨-, U, hU, rfl⟩ := isRelaxedCutter_iff.mp hT
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp only [krasnoselskiiAvg_zero, Function.fixedPoints_id, isClosed_univ]
  · rw [fixedPoints_krasnoselskiiAvg hlam]; exact hU.isClosed_fixedPoints

/-- The fixed-point set of any $\lambda$-relaxed cutter is convex. -/
theorem IsRelaxedCutter.convex_fixedPoints {lam : ℝ} {T : H → H} (hT : IsRelaxedCutter lam T) :
    Convex ℝ (Function.fixedPoints T) := by
  obtain ⟨-, U, hU, rfl⟩ := isRelaxedCutter_iff.mp hT
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp only [krasnoselskiiAvg_zero, Function.fixedPoints_id, convex_univ]
  · rw [fixedPoints_krasnoselskiiAvg hlam]; exact hU.convex_fixedPoints

end FixedPointGeometry

/-! ### Product Relaxation Parameters and Technical Lemma `lem:ni` -/

section ProductParameters

/-- Relaxation parameter $\nu(\lambda, \mu) = \frac{4(\lambda + \mu - \lambda\mu)}{4 - \lambda\mu}$
for the product $U \circ T$ of a $\lambda$-relaxed cutter $T$ and a $\mu$-relaxed cutter $U$. -/
noncomputable def prodRelaxParam (lam mu : ℝ) : ℝ :=
  4 * (lam + mu - lam * mu) / (4 - lam * mu)

/-- Definitional equality for `prodRelaxParam`. -/
theorem prodRelaxParam_def :
    prodRelaxParam = fun lam mu ↦ 4 * (lam + mu - lam * mu) / (4 - lam * mu) := rfl

/-- Evaluation formula for `prodRelaxParam`. -/
@[simp, grind =] theorem prodRelaxParam_apply (lam mu : ℝ) :
    prodRelaxParam lam mu = 4 * (lam + mu - lam * mu) / (4 - lam * mu) := rfl

/-- Symmetry of `prodRelaxParam` in its two parameters. -/
theorem prodRelaxParam_comm (lam mu : ℝ) : prodRelaxParam lam mu = prodRelaxParam mu lam := by
  rw [prodRelaxParam_apply, prodRelaxParam_apply]; ring

/-- Difference coefficient
$\alpha(\lambda, \mu) = \sqrt{\lambda^{-1} - \nu^{-1}} - \sqrt{\mu^{-1} - \nu^{-1}}$
between the displacement weights of two relaxed cutters. -/
noncomputable def cutterAlpha (lam mu : ℝ) : ℝ :=
  Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) - Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)

/-- Definitional equality for `cutterAlpha`. -/
theorem cutterAlpha_def :
    cutterAlpha = fun lam mu ↦
      Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) -
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) := rfl

/-- Evaluation formula for `cutterAlpha`. -/
@[simp, grind =] theorem cutterAlpha_apply (lam mu : ℝ) :
    cutterAlpha lam mu =
      Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) -
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) := rfl

/-- Unconditionally positive lower-bound coefficient $\alpha^*(\lambda, \mu)$: equals
$|\alpha(\lambda, \mu)|$ when $\max\{\lambda, \mu\} \ge 2$ and
$\sqrt{\lambda^{-1} - \nu^{-1}} + \sqrt{\mu^{-1} - \nu^{-1}}$ when $\max\{\lambda, \mu\} < 2$. -/
noncomputable def cutterAlphaStar (lam mu : ℝ) : ℝ :=
  if 2 ≤ max lam mu then |cutterAlpha lam mu|
  else Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) + Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)

/-- Definitional equality for `cutterAlphaStar`. -/
theorem cutterAlphaStar_def :
    cutterAlphaStar = fun lam mu ↦
      if 2 ≤ max lam mu then |cutterAlpha lam mu|
      else Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) +
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) := rfl

/-- Evaluation formula for `cutterAlphaStar`. -/
@[simp, grind =] theorem cutterAlphaStar_apply (lam mu : ℝ) :
    cutterAlphaStar lam mu =
      if 2 ≤ max lam mu then |cutterAlpha lam mu|
      else Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) +
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) := rfl

/-- Auxiliary maximum coefficient
$\beta(\lambda, \mu) = \max\{\sqrt{\lambda^{-1} - \nu^{-1}}, \sqrt{\mu^{-1} - \nu^{-1}}\}$. -/
noncomputable def cutterBeta (lam mu : ℝ) : ℝ :=
  max (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹))
    (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹))

/-- Definitional equality for `cutterBeta`. -/
theorem cutterBeta_def :
    cutterBeta = fun lam mu ↦
      max (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹))
        (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) := rfl

/-- Evaluation formula for `cutterBeta`. -/
@[simp, grind =] theorem cutterBeta_apply (lam mu : ℝ) :
    cutterBeta lam mu =
      max (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹))
        (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) := rfl

private lemma prodRelaxParam_sub_left {lam mu : ℝ} (hprod : lam * mu < 4) :
    prodRelaxParam lam mu - lam = mu * (2 - lam) ^ 2 / (4 - lam * mu) := by
  have hd : 4 - lam * mu ≠ 0 := by linarith
  rw [prodRelaxParam_apply]; field_simp [hd]; ring

private lemma prodRelaxParam_sub_two {lam mu : ℝ} (hprod : lam * mu < 4) :
    prodRelaxParam lam mu - 2 = -2 * (2 - lam) * (2 - mu) / (4 - lam * mu) := by
  have hd : 4 - lam * mu ≠ 0 := by linarith
  rw [prodRelaxParam_apply]; field_simp [hd]; ring

/-- The product relaxation parameter satisfies $\nu \ge \max\{\lambda, \mu\}$ whenever
$\lambda, \mu > 0$ and $\lambda \mu < 4$. -/
theorem lem_ni_max {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) :
    max lam mu ≤ prodRelaxParam lam mu := by
  have hd : 0 < 4 - lam * mu := sub_pos.mpr hprod
  refine max_le ?_ ?_
  · linarith [prodRelaxParam_sub_left hprod,
      show 0 ≤ mu * (2 - lam) ^ 2 / (4 - lam * mu) by positivity]
  · rw [prodRelaxParam_comm]
    linarith [prodRelaxParam_sub_left (by linarith : mu * lam < 4),
      show 0 ≤ lam * (2 - mu) ^ 2 / (4 - mu * lam) from
        div_nonneg (mul_nonneg hlam.le (sq_nonneg _)) (by linarith)]

/-- Positivity of the product relaxation parameter $\nu(\lambda, \mu) > 0$. -/
theorem prodRelaxParam_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) :
    0 < prodRelaxParam lam mu :=
  lt_of_lt_of_le (lt_of_lt_of_le hlam (le_max_left lam mu)) (lem_ni_max hlam hmu hprod)

/-- Trichotomy comparing the product relaxation parameter $\nu(\lambda, \mu)$ against $2$ in
terms of $\max\{\lambda, \mu\}$. -/
theorem lem_ni_cases {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) :
    (max lam mu < 2 → prodRelaxParam lam mu < 2) ∧
      (max lam mu = 2 → prodRelaxParam lam mu = 2) ∧
      (2 < max lam mu → 2 < prodRelaxParam lam mu) := by
  have hd : 0 < 4 - lam * mu := sub_pos.mpr hprod
  have hid := prodRelaxParam_sub_two hprod
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have h2lam : 0 < 2 - lam := sub_pos.mpr ((le_max_left lam mu).trans_lt hlt)
    have h2mu : 0 < 2 - mu := sub_pos.mpr ((le_max_right lam mu).trans_lt hlt)
    linarith [hid ▸ div_neg_of_neg_of_pos (by nlinarith : -2 * (2 - lam) * (2 - mu) < 0) hd]
  · have hmul : (2 - lam) * (2 - mu) = 0 := by
      rcases max_choice lam mu with h | h <;> rw [h] at heq <;> simp [heq]
    have heq0 : prodRelaxParam lam mu - 2 = 0 := by
      rw [hid, show -2 * (2 - lam) * (2 - mu) = 0 by rw [mul_assoc, hmul, mul_zero], zero_div]
    linarith
  · have hpos : 0 < -2 * (2 - lam) * (2 - mu) := by
      rcases lt_max_iff.mp hgt with hlam2 | hmu2
      · have hmu2 : mu < 2 := by nlinarith
        nlinarith
      · have hlam2 : lam < 2 := by nlinarith
        nlinarith
    linarith [hid ▸ div_pos hpos hd]

/-- Nonnegativity of $\lambda^{-1} - \nu^{-1}$ when $\lambda, \mu > 0$ and $\lambda\mu < 4$. -/
theorem inv_sub_inv_prodRelaxParam_nonneg_left {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) : 0 ≤ lam⁻¹ - (prodRelaxParam lam mu)⁻¹ :=
  sub_nonneg.mpr (inv_anti₀ hlam ((le_max_left lam mu).trans (lem_ni_max hlam hmu hprod)))

/-- Nonnegativity of $\mu^{-1} - \nu^{-1}$ when $\lambda, \mu > 0$ and $\lambda\mu < 4$. -/
theorem inv_sub_inv_prodRelaxParam_nonneg_right {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) : 0 ≤ mu⁻¹ - (prodRelaxParam lam mu)⁻¹ :=
  sub_nonneg.mpr (inv_anti₀ hmu ((le_max_right lam mu).trans (lem_ni_max hlam hmu hprod)))

/-- Quadratic identity
$4 (\lambda^{-1} - \nu^{-1}) (\mu^{-1} - \nu^{-1}) = (1 - 2 / \nu)^2$. -/
theorem lem_ni_eq2 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) :
    4 * (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) * (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) =
      (1 - 2 / prodRelaxParam lam mu) ^ 2 := by
  have hnu : prodRelaxParam lam mu ≠ 0 := (prodRelaxParam_pos hlam hmu hprod).ne'
  have hd : 4 - lam * mu ≠ 0 := by linarith
  have hsum : lam + mu - lam * mu ≠ 0 := fun h0 ↦ by
    rw [prodRelaxParam_apply, h0, mul_zero, zero_div] at hnu; exact hnu rfl
  rw [prodRelaxParam_apply]; field_simp [hlam.ne', hmu.ne', hd, hsum]; ring

/-- Positivity of $\beta(\lambda, \mu)$ whenever $\lambda, \mu > 0$ and $\lambda\mu < 4$. -/
theorem cutterBeta_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) :
    0 < cutterBeta lam mu := by
  have hd : 0 < 4 - lam * mu := sub_pos.mpr hprod
  rw [cutterBeta_apply]
  by_cases hlam2 : lam = 2
  · have hmu2 : mu < 2 := by nlinarith
    have hdiff : 0 < prodRelaxParam lam mu - mu := by
      rw [prodRelaxParam_comm, prodRelaxParam_sub_left (by linarith : mu * lam < 4)]
      exact div_pos (mul_pos hlam (sq_pos_of_pos (sub_pos.mpr hmu2))) (by linarith)
    exact lt_max_of_lt_right (Real.sqrt_pos.mpr (sub_pos.mpr (inv_strictAnti₀ hmu (by linarith))))
  · have hdiff : 0 < prodRelaxParam lam mu - lam := by
      rw [prodRelaxParam_sub_left hprod]
      exact div_pos (mul_pos hmu (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hlam2)))) hd
    exact lt_max_of_lt_left (Real.sqrt_pos.mpr (sub_pos.mpr (inv_strictAnti₀ hlam (by linarith))))

/-- For $\lambda, \mu > 0$ with $\lambda \mu < 4$, $\alpha(\lambda, \mu) \ne 0$ whenever
$\lambda \ne \mu$. -/
theorem cutterAlpha_ne_zero {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hne : lam ≠ mu) : cutterAlpha lam mu ≠ 0 := by
  rw [cutterAlpha_apply, sub_ne_zero]
  intro hsq
  have h1 := inv_sub_inv_prodRelaxParam_nonneg_left hlam hmu hprod
  have h2 := inv_sub_inv_prodRelaxParam_nonneg_right hlam hmu hprod
  exact hne (inv_injective (by linarith [(Real.sqrt_inj h1 h2).mp hsq]))

/-- When $\max\{\lambda, \mu\} \ge 2$ and $\lambda\mu < 4$, necessarily $\lambda \ne \mu$ and
hence $\alpha(\lambda, \mu) \ne 0$. -/
theorem cutterAlpha_ne_zero_of_two_le_max {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hmax : 2 ≤ max lam mu) : cutterAlpha lam mu ≠ 0 := by
  refine cutterAlpha_ne_zero hlam hmu hprod fun heq ↦ ?_
  subst heq; rw [max_self] at hmax; nlinarith

/-- Unconditional positivity $\alpha^*(\lambda, \mu) > 0$ for all $\lambda, \mu > 0$ with
$\lambda \mu < 4$. -/
theorem cutterAlphaStar_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) :
    0 < cutterAlphaStar lam mu := by
  rw [cutterAlphaStar_apply]
  split_ifs with hmax
  · exact abs_pos.mpr (cutterAlpha_ne_zero_of_two_le_max hlam hmu hprod hmax)
  · have hlam2 : lam < 2 := (le_max_left lam mu).trans_lt (lt_of_not_ge hmax)
    have hdiff : 0 < prodRelaxParam lam mu - lam := by
      rw [prodRelaxParam_sub_left hprod]
      exact div_pos (mul_pos hmu (sq_pos_of_pos (sub_pos.mpr hlam2))) (sub_pos.mpr hprod)
    have hinv : 0 < lam⁻¹ - (prodRelaxParam lam mu)⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ hlam (by linarith))
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hinv) (Real.sqrt_nonneg _)

/-- Comparison bound $|\alpha(\lambda, \mu)| \le \alpha^*(\lambda, \mu)$. -/
theorem abs_cutterAlpha_le_cutterAlphaStar (lam mu : ℝ) :
    |cutterAlpha lam mu| ≤ cutterAlphaStar lam mu := by
  rw [cutterAlphaStar_apply, cutterAlpha_apply]
  split_ifs
  · exact le_rfl
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]

end ProductParameters

/-! ### Inner-Product Lower Bound (`lem:LB1`), Product Theorem (`t-comp`), and Conical Averaging -/

section Composition

private lemma condA_comp_algebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    {a b d : H} (ha : lam⁻¹ * ‖a‖ ^ 2 ≤ ⟪d, a⟫_ℝ) (hb : mu⁻¹ * ‖b‖ ^ 2 ≤ ⟪d - a, b⟫_ℝ) :
    (2 ≤ max lam mu →
      ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • a +
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • b‖ ^ 2 ≤
        ⟪d, a + b⟫_ℝ - (prodRelaxParam lam mu)⁻¹ * ‖a + b‖ ^ 2) ∧
    (max lam mu < 2 →
      ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • a -
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • b‖ ^ 2 ≤
        ⟪d, a + b⟫_ℝ - (prodRelaxParam lam mu)⁻¹ * ‖a + b‖ ^ 2) := by
  set nu := prodRelaxParam lam mu
  set c1 := Real.sqrt (lam⁻¹ - nu⁻¹)
  set c2 := Real.sqrt (mu⁻¹ - nu⁻¹)
  have hc1_nonneg : 0 ≤ c1 := Real.sqrt_nonneg _
  have hc2_nonneg : 0 ≤ c2 := Real.sqrt_nonneg _
  have hc1_sq : c1 ^ 2 = lam⁻¹ - nu⁻¹ :=
    Real.sq_sqrt (inv_sub_inv_prodRelaxParam_nonneg_left hlam hmu hprod)
  have hc2_sq : c2 ^ 2 = mu⁻¹ - nu⁻¹ :=
    Real.sq_sqrt (inv_sub_inv_prodRelaxParam_nonneg_right hlam hmu hprod)
  have hnu_pos : 0 < nu := prodRelaxParam_pos hlam hmu hprod
  have hquad :
      (lam⁻¹ - nu⁻¹) * ‖a‖ ^ 2 + (mu⁻¹ - nu⁻¹) * ‖b‖ ^ 2 + (1 - 2 / nu) * ⟪a, b⟫_ℝ ≤
        ⟪d, a + b⟫_ℝ - nu⁻¹ * ‖a + b‖ ^ 2 := by
    have hsplit : ⟪d, a + b⟫_ℝ = ⟪d, a⟫_ℝ + ⟪d - a, b⟫_ℝ + ⟪a, b⟫_ℝ := by
      rw [inner_add_right, inner_sub_left]; ring
    have hnorm : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_add_sq_real a b
    have hdiv : 2 / nu = 2 * nu⁻¹ := by ring
    rw [hsplit, hnorm, hdiv]; linarith [ha, hb]
  have hcross_sq : (2 * c1 * c2) ^ 2 = (1 - 2 / nu) ^ 2 := by
    calc (2 * c1 * c2) ^ 2 = 4 * c1 ^ 2 * c2 ^ 2 := by ring
      _ = 4 * (lam⁻¹ - nu⁻¹) * (mu⁻¹ - nu⁻¹) := by rw [hc1_sq, hc2_sq]
      _ = (1 - 2 / nu) ^ 2 := lem_ni_eq2 hlam hmu hprod
  have hcases := lem_ni_cases hlam hmu hprod
  refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · have hnu2 : 2 ≤ nu := by
      rcases lt_or_eq_of_le hge with hgt | heq
      · exact (hcases.2.2 hgt).le
      · exact (hcases.2.1 heq.symm).ge
    have hcoef_nonneg : 0 ≤ 1 - 2 / nu := sub_nonneg.mpr ((div_le_one hnu_pos).mpr hnu2)
    have hcross : 2 * c1 * c2 = 1 - 2 / nu :=
      (sq_eq_sq₀ (by positivity) hcoef_nonneg).mp hcross_sq
    have hnorm_eq :
        ‖c1 • a + c2 • b‖ ^ 2 =
          (lam⁻¹ - nu⁻¹) * ‖a‖ ^ 2 + (mu⁻¹ - nu⁻¹) * ‖b‖ ^ 2 + (1 - 2 / nu) * ⟪a, b⟫_ℝ := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hc1_nonneg,
        Real.norm_of_nonneg hc2_nonneg, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, hc1_sq, hc2_sq, ← hcross]; ring
    exact hnorm_eq ▸ hquad
  · have hnu2 : nu < 2 := hcases.1 hlt
    have hcoef_nonneg : 0 ≤ -(1 - 2 / nu) := by
      have : 1 < 2 / nu := (one_lt_div hnu_pos).mpr hnu2; linarith
    have hcross : 2 * c1 * c2 = -(1 - 2 / nu) :=
      (sq_eq_sq₀ (by positivity) hcoef_nonneg).mp (by rw [neg_sq]; exact hcross_sq)
    have hnorm_eq :
        ‖c1 • a - c2 • b‖ ^ 2 =
          (lam⁻¹ - nu⁻¹) * ‖a‖ ^ 2 + (mu⁻¹ - nu⁻¹) * ‖b‖ ^ 2 + (1 - 2 / nu) * ⟪a, b⟫_ℝ := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hc1_nonneg,
        Real.norm_of_nonneg hc2_nonneg, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, hc1_sq, hc2_sq]
      have hsub_cross : -(2 * c1 * c2) = 1 - 2 / nu := by linarith
      rw [← hsub_cross]; ring
    exact hnorm_eq ▸ hquad

private lemma inv_mul_norm_sub_sq_le_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {lam : ℝ} {T : H → H} (hT : IsRelaxedCutter lam T) (hlam : 0 < lam)
    (x : H) {z : H} (hz : z ∈ Function.fixedPoints T) :
    lam⁻¹ * ‖T x - x‖ ^ 2 ≤ ⟪z - x, T x - x⟫_ℝ := by
  have hmul := mul_le_mul_of_nonneg_left (hT.norm_sub_sq_le_mul_inner hlam x z hz)
    (inv_nonneg.mpr hlam.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul

/-- For a $\lambda$-relaxed cutter $T$ and a $\mu$-relaxed
cutter $U$ with $\lambda, \mu > 0$, $\lambda \mu < 4$, and common fixed point
$z \in \mathrm{Fix}(T) \cap \mathrm{Fix}(U)$, the inner-product defect
$\langle z - x, U(T(x)) - x \rangle - \nu^{-1} \|U(T(x)) - x\|^2$ dominates the squared norm
of the weighted difference/sum of displacements. -/
theorem lem_LB1_strong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (x : H) {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) :
    (2 ≤ max lam mu →
      ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • (T x - x) +
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • (U (T x) - T x)‖ ^ 2 ≤
        ⟪z - x, U (T x) - x⟫_ℝ - (prodRelaxParam lam mu)⁻¹ * ‖U (T x) - x‖ ^ 2) ∧
    (max lam mu < 2 →
      ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • (T x - x) -
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • (U (T x) - T x)‖ ^ 2 ≤
        ⟪z - x, U (T x) - x⟫_ℝ - (prodRelaxParam lam mu)⁻¹ * ‖U (T x) - x‖ ^ 2) := by
  have ha := inv_mul_norm_sub_sq_le_inner hT hlam x hz.1
  have hb : mu⁻¹ * ‖U (T x) - T x‖ ^ 2 ≤ ⟪(z - x) - (T x - x), U (T x) - T x⟫_ℝ := by
    rw [show (z - x) - (T x - x) = z - T x by abel]
    exact inv_mul_norm_sub_sq_le_inner hU hmu (T x) hz.2
  simpa only [show (T x - x) + (U (T x) - T x) = U (T x) - x by abel] using
    condA_comp_algebra hlam hmu hprod ha hb

/-- For a $\lambda$-relaxed cutter $T$ and a $\mu$-relaxed cutter $U$ with
$\lambda, \mu > 0$, $\lambda \mu < 4$, and common fixed point
$z \in \mathrm{Fix}(T) \cap \mathrm{Fix}(U)$, $\langle z - x, U(T(x)) - x \rangle$ bounds
from above the squared norm of the weighted combination of displacements (using $+$ when
$\max\{\lambda, \mu\} \ge 2$ and $-$ when $\max\{\lambda, \mu\} < 2$) and is nonnegative. -/
theorem lem_LB1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (x : H) {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) :
    (2 ≤ max lam mu →
      ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • (T x - x) +
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • (U (T x) - T x)‖ ^ 2 ≤
        ⟪z - x, U (T x) - x⟫_ℝ) ∧
    (max lam mu < 2 →
      ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • (T x - x) -
        Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • (U (T x) - T x)‖ ^ 2 ≤
        ⟪z - x, U (T x) - x⟫_ℝ) ∧
    0 ≤ ⟪z - x, U (T x) - x⟫_ℝ := by
  have hstrong := lem_LB1_strong hT hU hlam hmu hprod x hz
  have hnonneg : 0 ≤ (prodRelaxParam lam mu)⁻¹ * ‖U (T x) - x‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (prodRelaxParam_pos hlam hmu hprod).le) (sq_nonneg _)
  refine ⟨fun hge ↦ le_trans (hstrong.1 hge) (by linarith),
    fun hlt ↦ le_trans (hstrong.2 hlt) (by linarith), ?_⟩
  rcases le_or_gt 2 (max lam mu) with hge | hlt
  · exact (sq_nonneg _).trans ((hstrong.1 hge).trans (by linarith))
  · exact (sq_nonneg _).trans ((hstrong.2 hlt).trans (by linarith))

/-- For a $\lambda$-relaxed cutter $T$ and a $\mu$-relaxed cutter $U$ with $\lambda, \mu > 0$,
$\lambda \mu < 4$, and nonempty common fixed-point set,
$\mathrm{Fix}(U \circ T) = \mathrm{Fix}(T) \cap \mathrm{Fix}(U)$. -/
theorem fixedPoints_comp_eq_inter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty) :
    Function.fixedPoints (U ∘ T) = Function.fixedPoints T ∩ Function.fixedPoints U := by
  ext z
  simp only [Function.mem_fixedPoints_iff, Function.comp_apply, Set.mem_inter_iff]
  refine ⟨fun hUTz ↦ ?_, fun ⟨hTz, hUz⟩ ↦ by rw [hTz, hUz]⟩
  obtain ⟨w, hw⟩ := hfix
  have ha' := inv_mul_norm_sub_sq_le_inner hT hlam z hw.1
  have hb' : mu⁻¹ * ‖T z - z‖ ^ 2 ≤ ⟪(w - z) - (T z - z), -(T z - z)⟫_ℝ := by
    have h1 := inv_mul_norm_sub_sq_le_inner hU hmu (T z) hw.2
    rwa [hUTz, show z - T z = -(T z - z) by abel, norm_neg,
      show w - T z = (w - z) - (T z - z) by abel] at h1
  have hsum_inner :
      ⟪w - z, T z - z⟫_ℝ + ⟪(w - z) - (T z - z), -(T z - z)⟫_ℝ = ‖T z - z‖ ^ 2 := by
    rw [inner_neg_right, inner_sub_left (w - z) (T z - z), real_inner_self_eq_norm_sq]; ring
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hnum_pos : 0 < lam + mu - lam * mu := by
    have hd : 0 < 4 - lam * mu := sub_pos.mpr hprod
    rw [prodRelaxParam_apply] at hnu_pos
    linarith [(div_pos_iff_of_pos_right hd).mp hnu_pos]
  have hcoef_pos : 0 < lam⁻¹ + mu⁻¹ - 1 := by
    rw [show lam⁻¹ + mu⁻¹ - 1 = (lam + mu - lam * mu) / (lam * mu) by
      field_simp [hlam.ne', hmu.ne']; ring]
    exact div_pos hnum_pos (mul_pos hlam hmu)
  have hnorm0 : ‖T z - z‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hcoef_pos)
      (sq_nonneg _))
  have hTz : T z = z := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact ⟨hTz, by rwa [hTz] at hUTz⟩

/-- Under $\lambda, \mu > 0$, $\lambda \mu < 4$, and
$\mathrm{Fix}(T) \cap \mathrm{Fix}(U) \ne \emptyset$, the product $U \circ T$ of a
$\lambda$-relaxed cutter $T$ and a $\mu$-relaxed cutter $U$ is a $\nu(\lambda, \mu)$-relaxed
cutter. -/
theorem isRelaxedCutter_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty) :
    IsRelaxedCutter (prodRelaxParam lam mu) (U ∘ T) := by
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hfix_comp : (Function.fixedPoints (U ∘ T)).Nonempty := by
    rwa [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  refine (prop_condA hfix_comp hnu_pos).mpr fun x z hz ↦ ?_
  rw [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix] at hz
  have hstrong := lem_LB1_strong hT hU hlam hmu hprod x hz
  have hinv_le : (prodRelaxParam lam mu)⁻¹ * ‖(U ∘ T) x - x‖ ^ 2 ≤ ⟪z - x, (U ∘ T) x - x⟫_ℝ := by
    rcases le_or_gt 2 (max lam mu) with hge | hlt
    · simpa only [Function.comp_apply] using sub_nonneg.mp ((sq_nonneg _).trans (hstrong.1 hge))
    · simpa only [Function.comp_apply] using sub_nonneg.mp ((sq_nonneg _).trans (hstrong.2 hlt))
  have hmul := mul_le_mul_of_nonneg_left hinv_le hnu_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hnu_pos.ne', one_mul] at hmul

/-- Under $\lambda, \mu > 0$, $\lambda \mu < 4$, and
$\mathrm{Fix}(T) \cap \mathrm{Fix}(U) \ne \emptyset$, the $1/\nu$-relaxation $(U \circ T)_{1/\nu}$
is a cutter. -/
theorem isCutter_krasnoselskiiAvg_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty) :
    IsCutter (krasnoselskiiAvg (prodRelaxParam lam mu)⁻¹ (U ∘ T)) := by
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  obtain ⟨-, W, hW, hWU⟩ :=
    isRelaxedCutter_iff.mp (isRelaxedCutter_comp hT hU hlam hmu hprod hfix)
  rw [hWU, krasnoselskiiAvg_krasnoselskiiAvg, inv_mul_cancel₀ hnu_pos.ne', krasnoselskiiAvg_one]
  exact hW

/-- An operator $T : H \to H$ is *$\theta$-conically averaged* for $\theta > 0$ if
$T = (1 - \theta) \mathrm{Id} + \theta N$ for some $1$-Lipschitz operator $N : H \to H$. -/
def IsConicallyAveraged {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : ℝ) (T : H → H) : Prop :=
  0 < θ ∧ ∃ N : H → H, LipschitzWith 1 N ∧ T = krasnoselskiiAvg θ N

/-- Definitional equality for `IsConicallyAveraged`. -/
theorem isConicallyAveraged_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : ℝ) (T : H → H) :
    IsConicallyAveraged θ T =
      (0 < θ ∧ ∃ N : H → H, LipschitzWith 1 N ∧ T = krasnoselskiiAvg θ N) := rfl

/-- Characterization of `IsConicallyAveraged`. -/
@[simp, grind =] theorem isConicallyAveraged_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {θ : ℝ} {T : H → H} :
    IsConicallyAveraged θ T ↔
      0 < θ ∧ ∃ N : H → H, LipschitzWith 1 N ∧ T = krasnoselskiiAvg θ N := Iff.rfl

/-- Any $\theta$-conically averaged operator with nonempty fixed-point set is a
$(2\theta)$-relaxed cutter. -/
theorem IsConicallyAveraged.isRelaxedCutter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {θ : ℝ} {T : H → H} (hT : IsConicallyAveraged θ T)
    (hfix : (Function.fixedPoints T).Nonempty) : IsRelaxedCutter (2 * θ) T := by
  obtain ⟨hθ, N, hN_lip, hTN⟩ := isConicallyAveraged_iff.mp hT
  have hfixN : (Function.fixedPoints N).Nonempty := by
    rwa [hTN, fixedPoints_krasnoselskiiAvg hθ.ne'] at hfix
  have hN_qne : IsQuasiNonexpansive N :=
    isQuasiNonexpansive_iff.mpr ⟨hfixN, fun x z hz ↦
      MonotoneOperator.isQuasiNonexpansive_iff.mp hN_lip.isQuasiNonexpansive x z hz⟩
  have hqne : ∃ M : H → H, IsQuasiNonexpansive M ∧ T = krasnoselskiiAvg ((2 * θ) / 2) M :=
    ⟨N, hN_qne, by rw [show 2 * θ / 2 = θ by ring]; exact hTN⟩
  exact ((prop_demicontractive hfix (mul_pos zero_lt_two hθ)).out 2 1).mp hqne

private lemma isConicallyAveraged_iff_condA_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {θ : ℝ} (hθ : 0 < θ) {S : H → H} :
    IsConicallyAveraged θ S ↔
      ∀ x y : H, (2 * θ)⁻¹ * ‖(S x - x) - (S y - y)‖ ^ 2 ≤ ⟪y - x, (S x - x) - (S y - y)⟫_ℝ := by
  have hnorm_iff (x y : H) :
      ‖krasnoselskiiAvg θ⁻¹ S x - krasnoselskiiAvg θ⁻¹ S y‖ ≤ ‖x - y‖ ↔
        (2 * θ)⁻¹ * ‖(S x - x) - (S y - y)‖ ^ 2 ≤ ⟪y - x, (S x - x) - (S y - y)⟫_ℝ := by
    have hdiff :
        krasnoselskiiAvg θ⁻¹ S x - krasnoselskiiAvg θ⁻¹ S y =
          (x - y) + θ⁻¹ • ((S x - x) - (S y - y)) := by
      have hx : krasnoselskiiAvg θ⁻¹ S x = x + θ⁻¹ • (S x - x) := by
        rw [← krasnoselskiiAvg_sub_self, add_sub_cancel]
      have hy : krasnoselskiiAvg θ⁻¹ S y = y + θ⁻¹ • (S y - y) := by
        rw [← krasnoselskiiAvg_sub_self, add_sub_cancel]
      rw [hx, hy]; module
    have hsq_iff :
        ‖krasnoselskiiAvg θ⁻¹ S x - krasnoselskiiAvg θ⁻¹ S y‖ ≤ ‖x - y‖ ↔
          ‖krasnoselskiiAvg θ⁻¹ S x - krasnoselskiiAvg θ⁻¹ S y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      refine ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ ?_⟩
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
    rw [hsq_iff, hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ.le),
      real_inner_smul_right,
      show ⟪x - y, (S x - x) - (S y - y)⟫_ℝ = -⟪y - x, (S x - x) - (S y - y)⟫_ℝ by
        rw [show x - y = -(y - x) by abel, inner_neg_left]]
    set v := (S x - x) - (S y - y)
    have h2θ : 0 < 2 * θ⁻¹ := mul_pos zero_lt_two (inv_pos.mpr hθ)
    have hpow : (θ⁻¹ * ‖v‖) ^ 2 = (2 * θ⁻¹) * ((2 * θ)⁻¹ * ‖v‖ ^ 2) := by
      field_simp [hθ.ne']
    constructor <;> intro h
    · exact le_of_mul_le_mul_left (by linarith) h2θ
    · have h1 := mul_le_mul_of_nonneg_left h h2θ.le; linarith
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨-, N, hN_lip, hSN⟩ := isConicallyAveraged_iff.mp h
    have hN_eq : N = krasnoselskiiAvg θ⁻¹ S := by
      rw [hSN, krasnoselskiiAvg_krasnoselskiiAvg, inv_mul_cancel₀ hθ.ne', krasnoselskiiAvg_one]
    have hdist := hN_lip.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hN_eq] at hdist
    exact (hnorm_iff x y).mp hdist
  · refine isConicallyAveraged_iff.mpr ⟨hθ, krasnoselskiiAvg θ⁻¹ S, ?_,
      (krasnoselskiiAvg_inv_krasnoselskiiAvg hθ.ne' S).symm⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (hnorm_iff x y).mpr (h x y)

/-- If $T$ is $\theta_1$-conically averaged and $U$ is $\theta_2$-conically
averaged with $\theta_1 \theta_2 < 1$, then
$\nu(2\theta_1, 2\theta_2) = 2 \frac{\theta_1 + \theta_2 - 2\theta_1\theta_2}{1 - \theta_1\theta_2}$
and $U \circ T$ is $\frac{\theta_1 + \theta_2 - 2\theta_1\theta_2}{1 - \theta_1\theta_2}$-conically
averaged. -/
theorem rem_BDP22 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {th1 th2 : ℝ} {T U : H → H} (hT : IsConicallyAveraged th1 T) (hU : IsConicallyAveraged th2 U)
    (hprod : th1 * th2 < 1) :
    prodRelaxParam (2 * th1) (2 * th2) =
        2 * ((th1 + th2 - 2 * th1 * th2) / (1 - th1 * th2)) ∧
      IsConicallyAveraged ((th1 + th2 - 2 * th1 * th2) / (1 - th1 * th2)) (U ∘ T) := by
  have hth1 : 0 < th1 := hT.1; have hth2 : 0 < th2 := hU.1
  have hlam : 0 < 2 * th1 := by linarith
  have hmu : 0 < 2 * th2 := by linarith
  have hprod4 : (2 * th1) * (2 * th2) < 4 := by linarith
  have hparam :
      prodRelaxParam (2 * th1) (2 * th2) =
        2 * ((th1 + th2 - 2 * th1 * th2) / (1 - th1 * th2)) := by
    rw [prodRelaxParam_apply, ← mul_div_assoc, eq_div_iff (by linarith : 1 - th1 * th2 ≠ 0),
      div_mul_eq_mul_div, div_eq_iff (by linarith : 4 - 2 * th1 * (2 * th2) ≠ 0)]; ring
  have hnu_pos : 0 < prodRelaxParam (2 * th1) (2 * th2) := prodRelaxParam_pos hlam hmu hprod4
  have hth_pos : 0 < (th1 + th2 - 2 * th1 * th2) / (1 - th1 * th2) := by linarith
  refine ⟨hparam, (isConicallyAveraged_iff_condA_diff hth_pos).mpr fun x y ↦ ?_⟩
  have hT_diff := (isConicallyAveraged_iff_condA_diff hth1).mp hT x y
  have hU_diff := (isConicallyAveraged_iff_condA_diff hth2).mp hU (T x) (T y)
  set d := y - x; set a := (T x - x) - (T y - y); set b := (U (T x) - T x) - (U (T y) - T y)
  have hb : (2 * th2)⁻¹ * ‖b‖ ^ 2 ≤ ⟪d - a, b⟫_ℝ := by
    rwa [show d - a = T y - T x by dsimp [d, a]; abel]
  have halg := condA_comp_algebra hlam hmu hprod4 hT_diff hb
  have hinv_le :
      (prodRelaxParam (2 * th1) (2 * th2))⁻¹ * ‖(U (T x) - x) - (U (T y) - y)‖ ^ 2 ≤
        ⟪y - x, (U (T x) - x) - (U (T y) - y)⟫_ℝ := by
    have hab : a + b = (U (T x) - x) - (U (T y) - y) := by dsimp [a, b]; abel
    rcases le_or_gt 2 (max (2 * th1) (2 * th2)) with hge | hlt
    · have h1 := (sq_nonneg _).trans (halg.1 hge); rwa [hab, sub_nonneg] at h1
    · have h1 := (sq_nonneg _).trans (halg.2 hlt); rwa [hab, sub_nonneg] at h1
  simpa only [hparam, Function.comp_apply] using hinv_le

/-- Every $\theta$-conically averaged operator is a $(2\theta)$-relaxation of a firmly
nonexpansive operator. -/
theorem IsConicallyAveraged.exists_isFirmlyNonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {θ : ℝ} {T : H → H} (hT : IsConicallyAveraged θ T) :
    ∃ F : H → H, IsFirmlyNonexpansive F ∧ T = krasnoselskiiAvg (2 * θ) F := by
  obtain ⟨-, N, hN_lip, hTN⟩ := isConicallyAveraged_iff.mp hT
  refine ⟨krasnoselskiiAvg (1 / 2) N, isFirmlyNonexpansive_iff_isAveraged_one_half.mpr ?_, ?_⟩
  · refine isAveraged_iff.mpr ⟨⟨by norm_num, by norm_num⟩, N, hN_lip, fun x ↦ ?_⟩
    rw [krasnoselskiiAvg_apply]
  · rw [hTN, krasnoselskiiAvg_krasnoselskiiAvg, show (2 * θ) * (1 / 2) = θ by ring]

/-- Left-composition form of conical averaging preservation for $T \circ U$. -/
theorem rem_BDP22_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {th1 th2 : ℝ} {T U : H → H} (hT : IsConicallyAveraged th1 T) (hU : IsConicallyAveraged th2 U)
    (hprod : th1 * th2 < 1) :
    prodRelaxParam (2 * th1) (2 * th2) =
        2 * ((th1 + th2 - 2 * th1 * th2) / (1 - th1 * th2)) ∧
      IsConicallyAveraged ((th1 + th2 - 2 * th1 * th2) / (1 - th1 * th2)) (T ∘ U) := by
  have hswap := rem_BDP22 hU hT (by linarith : th2 * th1 < 1)
  rw [prodRelaxParam_comm (2 * th2) (2 * th1),
    show th2 + th1 - 2 * th2 * th1 = th1 + th2 - 2 * th1 * th2 by ring,
    show 1 - th2 * th1 = 1 - th1 * th2 by ring] at hswap
  exact hswap

end Composition

/-! ### Residual Lower Bound and Sub-Two Specialization -/

section LowerBoundAndSubTwo

/-- Counterexample on $\mathbb{R}^2$ demonstrating that $\alpha \ne 0$ fails when
$\lambda = \mu \in (0, 2)$: for metric projections onto two distinct orthogonal lines
$A = \mathbb{R}(1, 0)$ and $B = \mathbb{R}(0, 1)$ with $\lambda = \mu = 1$ and $x = (1, 1)$, all
standing and local hypotheses hold while $\alpha(1, 1) = 0$. -/
theorem lem_LB2_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} : Set H)
    let B : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]} : Set H)
    let T : H → H := Optimization.metricProj A
    let U : H → H := Optimization.metricProj B
    let x : H := WithLp.toLp 2 ![(1 : ℝ), 1]
    A ≠ B ∧ IsRelaxedCutter 1 T ∧ IsRelaxedCutter 1 U ∧ (1 : ℝ) * 1 < 4 ∧
      Function.fixedPoints T ∩ Function.fixedPoints U = {(0 : H)} ∧
      x ∉ Function.fixedPoints T ∩ Function.fixedPoints U ∧ cutterAlpha 1 1 = 0 := by
  intro H A B T U x
  let SA : Submodule ℝ H := Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]}
  let SB : Submodule ℝ H := Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]}
  have hAne : A.Nonempty := ⟨0, SA.zero_mem⟩
  have hBne : B.Nonempty := ⟨0, SB.zero_mem⟩
  have hAclosed : IsClosed A := SA.isClosed_of_finiteDimensional
  have hBclosed : IsClosed B := SB.isClosed_of_finiteDimensional
  have hAconv : Convex ℝ A := SA.convex
  have hBconv : Convex ℝ B := SB.convex
  have hAB_ne : A ≠ B := by
    intro hAB
    have he1 : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ B :=
      hAB ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp he1
    have h0 := congrArg (fun w : H ↦ w.ofLp 0) ht
    simp [H] at h0
  have hinter : Function.fixedPoints T ∩ Function.fixedPoints U = {(0 : H)} := by
    rw [fixedPoints_metricProj hAne hAclosed hAconv, fixedPoints_metricProj hBne hBclosed hBconv]
    ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, A, B]
    change v ∈ SA ∧ v ∈ SB ↔ v = 0
    rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      ext i; fin_cases i
      · have h0 : (t • WithLp.toLp 2 ![(0 : ℝ), 1]).ofLp 0 = v.ofLp 0 := by rw [ht]
        simp at h0; exact h0.symm
      · have h1 : (s • WithLp.toLp 2 ![(1 : ℝ), 0]).ofLp 1 = v.ofLp 1 := by rw [hs]
        simp at h1; exact h1.symm
    · rintro rfl; exact ⟨⟨0, zero_smul _ _⟩, ⟨0, zero_smul _ _⟩⟩
  have hx_not : x ∉ Function.fixedPoints T ∩ Function.fixedPoints U := by
    rw [hinter, Set.mem_singleton_iff]; intro hx0
    have h0 := congrArg (fun w : H ↦ w.ofLp 0) hx0; simp [H, x] at h0
  refine ⟨hAB_ne, (isCutter_metricProj hAne hAclosed hAconv).isRelaxedCutter_one,
    (isCutter_metricProj hBne hBclosed hBconv).isRelaxedCutter_one, by norm_num, hinter,
    hx_not, ?_⟩
  rw [cutterAlpha_apply, sub_self]

private lemma norm_sub_le_prodRelaxParam_mul_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    (x : H) {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ‖U (T x) - x‖ ≤ prodRelaxParam lam mu * ‖z - x‖ := by
  have hcomp := isRelaxedCutter_comp hT hU hlam hmu hprod hfix
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hz_comp : z ∈ Function.fixedPoints (U ∘ T) := by
    rwa [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  have hcs : ‖U (T x) - x‖ ^ 2 ≤ prodRelaxParam lam mu * (‖z - x‖ * ‖U (T x) - x‖) := by
    refine (hcomp.norm_sub_sq_le_mul_inner hnu_pos x z hz_comp).trans
      (mul_le_mul_of_nonneg_left ?_ hnu_pos.le)
    simpa only [Function.comp_apply] using real_inner_le_norm (z - x) (U (T x) - x)
  by_cases hc0 : ‖U (T x) - x‖ = 0
  · rw [hc0]; exact mul_nonneg hnu_pos.le (norm_nonneg _)
  · have hc_pos : 0 < ‖U (T x) - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)
    exact le_of_mul_le_mul_right (by nlinarith :
      ‖U (T x) - x‖ * ‖U (T x) - x‖ ≤ (prodRelaxParam lam mu * ‖z - x‖) * ‖U (T x) - x‖) hc_pos

private lemma max_sq_eq_sq_max {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (max u v) ^ 2 = max (u ^ 2) (v ^ 2) := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, max_eq_right (pow_le_pow_left₀ hu huv 2)]
  · rw [max_eq_left hvu, max_eq_left (pow_le_pow_left₀ hv hvu 2)]

private lemma bound_div_infDist_le_norm {H : Type*} [NormedAddCommGroup H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    {x c : H} (hx : x ∉ C) (hc : 0 < ‖c‖) {K : ℝ} (hK : ∀ z ∈ C, K ≤ ‖z - x‖ * ‖c‖) :
    K / Metric.infDist x C ≤ ‖c‖ := by
  have hinf_pos : 0 < Metric.infDist x C := (hC_closed.notMem_iff_infDist_pos hC_ne).mp hx
  have hinf_le : K / ‖c‖ ≤ Metric.infDist x C :=
    (Metric.le_infDist hC_ne).mpr fun z hz ↦ by
      rw [div_le_iff₀ hc, dist_eq_norm, norm_sub_rev x z]; exact hK z hz
  exact (div_le_iff₀ hinf_pos).mpr (by linarith [(div_le_iff₀ hc).mp hinf_le])

private lemma norm_comp_sub_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    {x : H} (hx : x ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    0 < ‖U (T x) - x‖ := by
  have hx_comp : x ∉ Function.fixedPoints (U ∘ T) := by
    rwa [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  have hne : U (T x) ≠ x := by
    simpa only [Function.mem_fixedPoints_iff, Function.IsFixedPt, Function.comp_apply] using hx_comp
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)

private lemma triangle_cutterAlphaStar_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam mu : ℝ) (a b : H) :
    cutterAlphaStar lam mu * max ‖a‖ ‖b‖ ≤
      (if 2 ≤ max lam mu then
        ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • a +
          Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • b‖
      else
        ‖Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) • a -
          Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) • b‖) +
        cutterBeta lam mu * ‖a + b‖ := by
  set c1 := Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹)
  set c2 := Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)
  have hc1_abs : |c1| ≤ cutterBeta lam mu := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), cutterBeta_apply]; exact le_max_left _ _
  have hc2_abs : |c2| ≤ cutterBeta lam mu := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), cutterBeta_apply]; exact le_max_right _ _
  have step (c k : ℝ) (w s : H) (hid : c • w = s + k • (a + b)) (hk : |k| ≤ cutterBeta lam mu) :
      |c| * ‖w‖ ≤ ‖s‖ + cutterBeta lam mu * ‖a + b‖ := by
    calc |c| * ‖w‖ = ‖s + k • (a + b)‖ := by rw [← hid, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖s‖ + |k| * ‖a + b‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le s (k • (a + b))
      _ ≤ ‖s‖ + cutterBeta lam mu * ‖a + b‖ := by gcongr
  rw [cutterAlphaStar_apply, cutterAlpha_apply]
  split_ifs with hmax
  · change |c1 - c2| * max ‖a‖ ‖b‖ ≤ ‖c1 • a + c2 • b‖ + cutterBeta lam mu * ‖a + b‖
    rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
    refine max_le (step _ (-c2) a _ (by module) (by simpa only [abs_neg] using hc2_abs)) ?_
    simpa only [abs_neg] using step (-(c1 - c2)) (-c1) b (c1 • a + c2 • b) (by module)
      (by simpa only [abs_neg] using hc1_abs)
  · change (c1 + c2) * max ‖a‖ ‖b‖ ≤ ‖c1 • a - c2 • b‖ + cutterBeta lam mu * ‖a + b‖
    have hα : 0 ≤ c1 + c2 := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [mul_max_of_nonneg _ _ hα, ← abs_of_nonneg hα]
    refine max_le (step _ c2 a _ (by module) hc2_abs) ?_
    simpa only [norm_neg] using step (c1 + c2) c1 b (-(c1 • a - c2 • b)) (by module) hc1_abs

/-- Unconditional residual lower bound (valid without $\lambda \ne \mu$): for
$\lambda, \mu > 0$ with $\lambda \mu < 4$, nonempty $\mathrm{Fix}(T) \cap \mathrm{Fix}(U)$, and
$x \notin \mathrm{Fix}(T) \cap \mathrm{Fix}(U)$,
$\|U(T(x)) - x\| \ge \left(\frac{\alpha^*}{1 + \beta\sqrt{\nu}}\right)^2
\frac{\max\{\|T(x) - x\|^2, \|U(T(x)) - T(x)\|^2\}}{d(x, \mathrm{Fix}(T) \cap \mathrm{Fix}(U))}$. -/
theorem lem_LB2_uncond {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    {x : H} (hx : x ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ((cutterAlphaStar lam mu / (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu))) ^ 2 *
        max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2)) /
      Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
      ‖U (T x) - x‖ := by
  set a := T x - x; set b := U (T x) - T x; set c := U (T x) - x
  set nu := prodRelaxParam lam mu; set denom := 1 + cutterBeta lam mu * Real.sqrt nu
  have hnu_pos : 0 < nu := prodRelaxParam_pos hlam hmu hprod
  have hbeta_pos : 0 < cutterBeta lam mu := cutterBeta_pos hlam hmu hprod
  have hα_pos : 0 < cutterAlphaStar lam mu := cutterAlphaStar_pos hlam hmu hprod
  have hdenom_pos : 0 < denom := by positivity
  have hc_pos : 0 < ‖c‖ := norm_comp_sub_pos hT hU hlam hmu hprod hfix hx
  refine bound_div_infDist_le_norm hfix (hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints)
    hx hc_pos fun z hz ↦ ?_
  have hlb1 := lem_LB1 hT hU hlam hmu hprod x hz
  have hs_le :
      (if 2 ≤ max lam mu then
        ‖Real.sqrt (lam⁻¹ - nu⁻¹) • a + Real.sqrt (mu⁻¹ - nu⁻¹) • b‖
      else
        ‖Real.sqrt (lam⁻¹ - nu⁻¹) • a - Real.sqrt (mu⁻¹ - nu⁻¹) • b‖) ≤
        Real.sqrt (‖z - x‖ * ‖c‖) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hinner_le : ⟪z - x, c⟫_ℝ ≤ ‖z - x‖ * ‖c‖ := real_inner_le_norm (z - x) c
    split_ifs with hmax
    · exact (hlb1.1 hmax).trans hinner_le
    · exact (hlb1.2.1 (lt_of_not_ge hmax)).trans hinner_le
  have hc_le_sqrt : ‖c‖ ≤ Real.sqrt nu * Real.sqrt (‖z - x‖ * ‖c‖) := by
    have hc_le_nu := norm_sub_le_prodRelaxParam_mul_norm hT hU hlam hmu hprod hfix x hz
    calc ‖c‖ ≤ Real.sqrt (nu * (‖z - x‖ * ‖c‖)) :=
          Real.le_sqrt_of_sq_le (by nlinarith [hc_pos])
      _ = Real.sqrt nu * Real.sqrt (‖z - x‖ * ‖c‖) := Real.sqrt_mul hnu_pos.le _
  have htri := triangle_cutterAlphaStar_bound lam mu a b
  rw [show a + b = c by dsimp [a, b, c]; abel] at htri
  have hupper : cutterAlphaStar lam mu * max ‖a‖ ‖b‖ ≤ denom * Real.sqrt (‖z - x‖ * ‖c‖) := by
    have hmul_b := mul_le_mul_of_nonneg_left hc_le_sqrt hbeta_pos.le
    dsimp only [denom]; linarith
  have hdiv_le : (cutterAlphaStar lam mu / denom) * max ‖a‖ ‖b‖ ≤ Real.sqrt (‖z - x‖ * ‖c‖) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]; linarith
  have hsq_le : ((cutterAlphaStar lam mu / denom) * max ‖a‖ ‖b‖) ^ 2 ≤ ‖z - x‖ * ‖c‖ := by
    calc ((cutterAlphaStar lam mu / denom) * max ‖a‖ ‖b‖) ^ 2
        ≤ (Real.sqrt (‖z - x‖ * ‖c‖)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (div_nonneg hα_pos.le hdenom_pos.le)
            (le_max_of_le_left (norm_nonneg _))) hdiv_le 2
      _ = ‖z - x‖ * ‖c‖ := Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rwa [mul_pow, max_sq_eq_sq_max (norm_nonneg _) (norm_nonneg _)] at hsq_le

/-- Under $\lambda, \mu > 0$, $\lambda \mu < 4$, $\lambda \ne \mu$, and
$\mathrm{Fix}(T) \cap \mathrm{Fix}(U) \ne \emptyset$, we have $|\alpha| > 0$, $\beta > 0$, and for
every $x \notin \mathrm{Fix}(T) \cap \mathrm{Fix}(U)$,
$\|U(T(x)) - x\| \ge \left(\frac{|\alpha|}{1 + \beta\sqrt{\nu}}\right)^2
\frac{\max\{\|T(x) - x\|^2, \|U(T(x)) - T(x)\|^2\}}{d(x, \mathrm{Fix}(T) \cap \mathrm{Fix}(U))}$. -/
theorem lem_LB2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) (hne : lam ≠ mu)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty) :
    0 < |cutterAlpha lam mu| ∧ 0 < cutterBeta lam mu ∧
      ∀ x ∉ Function.fixedPoints T ∩ Function.fixedPoints U,
        ((|cutterAlpha lam mu| / (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu))) ^ 2 *
            max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2)) /
          Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
          ‖U (T x) - x‖ := by
  refine ⟨abs_pos.mpr (cutterAlpha_ne_zero hlam hmu hprod hne),
    cutterBeta_pos hlam hmu hprod, fun x hx ↦ ?_⟩
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hdenom_pos : 0 < 1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu) := by
    have hbeta := cutterBeta_pos hlam hmu hprod; positivity
  have hinf_pos : 0 < Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) :=
    ((hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints).notMem_iff_infDist_pos hfix).mp hx
  have hsq_le := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hdenom_pos.le)
    (div_le_div_of_nonneg_right (abs_cutterAlpha_le_cutterAlphaStar lam mu) hdenom_pos.le) 2
  have hnum_le := mul_le_mul_of_nonneg_right hsq_le
    (le_max_of_le_left (sq_nonneg ‖T x - x‖) : 0 ≤ max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2))
  exact (div_le_div_of_nonneg_right hnum_le hinf_pos.le).trans
    (lem_LB2_uncond hT hU hlam hmu hprod hfix hx)

/-- Counterexample in $\mathbb{R}^2$ showing that the unhalved sub-two constant
$(2 - \max\{\lambda, \mu\}) / \max\{\lambda, \mu\}$ fails by a factor of $2$: for metric
projections onto the lines $\mathbb{R}(1, 0)$ and $\mathbb{R}(4, 3)$ with $\lambda = \mu = 1$ and
$x = (1, 1)$, we have $\|U(T(x)) - x\| = \sqrt{2/5} < 1/\sqrt{2}$. -/
theorem rem_CRZ18_a_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} : Set H)
    let B : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(4 : ℝ), 3]} : Set H)
    let T : H → H := Optimization.metricProj A
    let U : H → H := Optimization.metricProj B
    let x : H := WithLp.toLp 2 ![(1 : ℝ), 1]
    IsRelaxedCutter 1 T ∧ IsRelaxedCutter 1 U ∧
      Function.fixedPoints T ∩ Function.fixedPoints U = {(0 : H)} ∧
      x ∉ Function.fixedPoints T ∩ Function.fixedPoints U ∧
      ‖U (T x) - x‖ <
        ((2 - max (1 : ℝ) 1) / max (1 : ℝ) 1) *
          max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) /
          Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) := by
  intro H A B T U x
  let SA : Submodule ℝ H := Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]}
  let SB : Submodule ℝ H := Submodule.span ℝ {WithLp.toLp 2 ![(4 : ℝ), 3]}
  have hAne : A.Nonempty := ⟨0, SA.zero_mem⟩; have hBne : B.Nonempty := ⟨0, SB.zero_mem⟩
  have hAclosed : IsClosed A := SA.isClosed_of_finiteDimensional
  have hBclosed : IsClosed B := SB.isClosed_of_finiteDimensional
  have hAconv : Convex ℝ A := SA.convex; have hBconv : Convex ℝ B := SB.convex
  have hT_rc : IsRelaxedCutter 1 T := (isCutter_metricProj hAne hAclosed hAconv).isRelaxedCutter_one
  have hU_rc : IsRelaxedCutter 1 U := (isCutter_metricProj hBne hBclosed hBconv).isRelaxedCutter_one
  have hinter : Function.fixedPoints T ∩ Function.fixedPoints U = {(0 : H)} := by
    rw [fixedPoints_metricProj hAne hAclosed hAconv, fixedPoints_metricProj hBne hBclosed hBconv]
    ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, A, B]
    change v ∈ SA ∧ v ∈ SB ↔ v = 0
    rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      have h1 : (t • WithLp.toLp 2 ![(4 : ℝ), 3]).ofLp 1 =
          (s • WithLp.toLp 2 ![(1 : ℝ), 0]).ofLp 1 := by rw [ht, hs]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_zero] at h1
      rw [← ht, show t = 0 by linarith, zero_smul]
    · rintro rfl; exact ⟨⟨0, zero_smul _ _⟩, ⟨0, zero_smul _ _⟩⟩
  have hx_not : x ∉ Function.fixedPoints T ∩ Function.fixedPoints U := by
    rw [hinter, Set.mem_singleton_iff]; intro hx0
    have h0 := congrArg (fun w : H ↦ w.ofLp 0) hx0; simp [H, x] at h0
  have hTx : T x = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    refine ((Optimization.eq_metricProj_iff hAne hAclosed hAconv).mpr ⟨?_, fun y hy ↦ ?_⟩).symm
    · exact Submodule.subset_span (Set.mem_singleton _)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [H, x]
  have hUTx : U (T x) = WithLp.toLp 2 ![(16 / 25 : ℝ), 12 / 25] := by
    rw [hTx]
    refine ((Optimization.eq_metricProj_iff hBne hBclosed hBconv).mpr ⟨?_, fun y hy ↦ ?_⟩).symm
    · refine Submodule.mem_span_singleton.mpr ⟨4 / 25, ?_⟩
      ext i; fin_cases i <;> simp [H] <;> norm_num
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [H, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring_nf; exact le_rfl
  have hnorm_Tx : ‖T x - x‖ ^ 2 = 1 := by
    rw [hTx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [H, x]
  have hnorm_UTx : ‖U (T x) - T x‖ ^ 2 = 9 / 25 := by
    rw [hUTx, hTx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [H, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]; norm_num
  have hnorm_c_sq : ‖U (T x) - x‖ ^ 2 = 2 / 5 := by
    rw [hUTx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [H, x, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]; norm_num
  have hnorm_x_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]; norm_num
  have hinf : Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) = Real.sqrt 2 := by
    rw [hinter, Metric.infDist_singleton, dist_zero_right, ← hnorm_x_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hnorm_c : ‖U (T x) - x‖ = Real.sqrt (2 / 5) := by
    rw [← hnorm_c_sq, Real.sqrt_sq (norm_nonneg _)]
  have hconst : ((2 - max (1 : ℝ) 1) / max (1 : ℝ) 1) = 1 := by norm_num
  have hmax_sq : max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) = 1 := by
    rw [hnorm_Tx, hnorm_UTx]; norm_num
  refine ⟨hT_rc, hU_rc, hinter, hx_not, ?_⟩
  rw [hconst, hmax_sq, hinf, hnorm_c, one_mul]
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ hsqrt2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Sum-of-squares residual bound in the sub-two regime $\lambda, \mu \in (0, 2)$:
$\|U(T(x)) - x\| \ge \frac{2 - \max\{\lambda, \mu\}}{2\max\{\lambda, \mu\}}
\frac{\|T(x) - x\|^2 + \|U(T(x)) - T(x)\|^2}{d(x, \mathrm{Fix}(T) \cap \mathrm{Fix}(U))}$. -/
theorem rem_CRZ18_a_sum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 2) (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    {x : H} (hx : x ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ((2 - max lam mu) / (2 * max lam mu)) *
        (‖T x - x‖ ^ 2 + ‖U (T x) - T x‖ ^ 2) /
      Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
      ‖U (T x) - x‖ := by
  set M := max lam mu; set a := T x - x; set b := U (T x) - T x; set c := U (T x) - x
  have hprod : lam * mu < 4 := by nlinarith [hlam.1, hlam.2, hmu.1, hmu.2]
  have hM_pos : 0 < M := lt_of_lt_of_le hlam.1 (le_max_left lam mu)
  have hc_pos : 0 < ‖c‖ := norm_comp_sub_pos hT hU hlam.1 hmu.1 hprod hfix hx
  refine bound_div_infDist_le_norm hfix (hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints)
    hx hc_pos fun z hz ↦ ?_
  have ha_le : M⁻¹ * ‖a‖ ^ 2 ≤ ⟪z - x, a⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hlam.1 (le_max_left lam mu)) (sq_nonneg _)).trans
      (inv_mul_norm_sub_sq_le_inner hT hlam.1 x hz.1)
  have hb_le : M⁻¹ * ‖b‖ ^ 2 ≤ ⟪z - T x, b⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hmu.1 (le_max_right lam mu)) (sq_nonneg _)).trans
      (inv_mul_norm_sub_sq_le_inner hU hmu.1 (T x) hz.2)
  have hab_ge : -(1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ⟪a, b⟫_ℝ := by
    have hsq : 0 ≤ ‖a + b‖ ^ 2 := sq_nonneg _; rw [norm_add_sq_real] at hsq; linarith
  have hinner_ge : ((2 - M) / (2 * M)) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ⟪z - x, c⟫_ℝ := by
    have hsplit : ⟪z - x, c⟫_ℝ = ⟪z - x, a⟫_ℝ + ⟪z - T x, b⟫_ℝ + ⟪a, b⟫_ℝ := by
      have hc_eq : c = a + b := by dsimp [a, b, c]; abel
      have hzx : z - x = (z - T x) + a := by dsimp [a]; abel
      rw [hc_eq, inner_add_right]; conv_lhs => rhs; rw [hzx, inner_add_left]
      ring
    have hcoef : (2 - M) / (2 * M) = M⁻¹ - 1 / 2 := by field_simp [hM_pos.ne']
    rw [hsplit, hcoef]; linarith
  exact hinner_ge.trans (real_inner_le_norm (z - x) c)

/-- Sharp max-of-squares residual bound in the sub-two regime $\lambda, \mu \in (0, 2)$:
$\|U(T(x)) - x\| \ge \frac{2 - \max\{\lambda, \mu\}}{2\max\{\lambda, \mu\}}
\frac{\max\{\|T(x) - x\|^2, \|U(T(x)) - T(x)\|^2\}}{d(x, \mathrm{Fix}(T) \cap \mathrm{Fix}(U))}$. -/
theorem rem_CRZ18_a_sharp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 2) (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    {x : H} (hx : x ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ((2 - max lam mu) / (2 * max lam mu)) *
        max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) /
      Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
      ‖U (T x) - x‖ := by
  have hM_pos : 0 < max lam mu := lt_of_lt_of_le hlam.1 (le_max_left lam mu)
  have hconst_pos : 0 < (2 - max lam mu) / (2 * max lam mu) :=
    div_pos (sub_pos.mpr (max_lt hlam.2 hmu.2)) (mul_pos zero_lt_two hM_pos)
  have hinf_pos : 0 < Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) :=
    ((hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints).notMem_iff_infDist_pos hfix).mp hx
  have hmax_le_sum :
      max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) ≤ ‖T x - x‖ ^ 2 + ‖U (T x) - T x‖ ^ 2 :=
    max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmax_le_sum hconst_pos.le) hinf_pos.le).trans ?_
  exact rem_CRZ18_a_sum_sq hlam hmu hT hU hfix hx

end LowerBoundAndSubTwo

end Papers.arxiv_2502_06642

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.Basic

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Spatial Characteristic Roots and the Front Symbol

This module formalizes Section 4 of Binqiang Xie, Yueyang Feng, and Ying Zhang,
*"The stability of current vortex sheets with transverse magnetic field"*, `arXiv:2504.18303v1`,
establishing the Laplace–Fourier frequency cone, spatial characteristic roots `μ±`, the
simplification of the front symbol `Σ(τ, η)`, its continuous extension across removable
singularities, and the exact locus of `μ⁺ = μ⁻`, under standard Lean axioms. Supersonic root
classification, simplicity, instability converse, and global symbol/resolvent multiplier bounds
continue in `Papers/arxiv_2504_18303/FrontSymbolBounds.lean`.

## Main declarations

- **Frequency hemisphere and cone**:
  `Xi1`, `isClosed_Xi1`, `isCompact_Xi1`, `Xi`, `xiRadius`, `xiProj`, `xiProj_mem_Xi1`,
  `Xi_eq_pos_cone_Xi1`.
- **Spatial characteristic roots**:
  `charRadicand`, `charRoot`, `muPlus`, `muMinus`, `muPlus_sq`, `muMinus_sq`,
  `sq_eq_muPlus_sq_iff`, `sq_eq_muMinus_sq_iff`, `existsUnique_muPlus_root`,
  `existsUnique_muMinus_root`, `re_div_le_re_muPlus`, `re_div_le_re_muMinus`, `re_muPlus_pos`,
  `re_muMinus_pos`, `continuousOn_muPlus`, `continuousOn_muMinus`, `tendsto_muPlus_imag_boundary`,
  `tendsto_muMinus_imag_boundary`, `muPlus_smul`, `muMinus_smul`, `muPlus_imag_zero`,
  `muMinus_imag_zero`, `muPlus_imag_elliptic`, `muMinus_imag_elliptic`, `muPlus_imag_glancing`,
  `muMinus_imag_glancing`, `muPlus_imag_hyperbolic_neg`, `muMinus_imag_hyperbolic_neg`,
  `muPlus_imag_hyperbolic_pos`, `muMinus_imag_hyperbolic_pos`.
- **Front symbol and removable singularity**:
  `rawFrontSymbol`, `frontSymbol`, `muPlus_sq_sub_muMinus_sq`, `muPlus_sq_add_muMinus_sq`,
  `muPlus_sub_div_add_eq`, `rawFrontSymbol_eq_frontSymbol`, `continuousOn_frontSymbol`,
  `frontSymbol_neg_eta`, `frontSymbol_smul`, `frontSymbol_eta_zero`,
  `muPlus_add_muMinus_zero_eta`, `frontSymbol_zero_eta`, `tendsto_rawFrontSymbol_zero_eta`,
  `tendsto_rawFrontSymbol_imag_zero_eta`, `muPlus_eq_muMinus_iff`,
  `muPlus_eq_muMinus_iff_of_v₁Pos_ne_zero`, `sonic_counterexample_muPlus_eq_muMinus`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Subsection 4.1 (`(4.144)`, hemisphere `Ξ₁`, cone `Ξ`, Lemma 4.1, `(4.15)`–`(4.19)`):
  `Xi1`, `Xi`, `charRoot`, `muPlus`, `muMinus`, and their squaring, continuity, homogeneity, and
  boundary-extension theorems.
- Subsection 4.2 (Lemma 4.2, Lemma 4.3, `(4.28)`–`(4.30)`):
  `rawFrontSymbol`, `frontSymbol`, `muPlus_sub_div_add_eq`, `rawFrontSymbol_eq_frontSymbol`,
  `tendsto_rawFrontSymbol_zero_eta`, `tendsto_rawFrontSymbol_imag_zero_eta`,
  `muPlus_eq_muMinus_iff_of_v₁Pos_ne_zero`.

## Formalization Notes

- In `arXiv:2504.18303v1`, Lemma 4.3(ii) (line 1095) states the second case of `μ⁺ = μ⁻` on `Ξ`
  with the strict inequality `(v̇₁±)² < C̄_B²`. At the sonic threshold `(v̇₁±)² = C̄_B²` and
  `(0, η)` with `η ≠ 0`, Lemma 4.1 (`(4.17)`) gives `μ⁺(0, η) = 0 = μ⁻(0, η)`, so equality also
  holds when `(v̇₁⁺)² = C̄_B²`. We formalize the sharp condition `(v̇₁⁺)² ≤ C̄_B²` (for `v̇₁⁺ ≠ 0`)
  in `muPlus_eq_muMinus_iff_of_v₁Pos_ne_zero` and record the explicit polytropic sonic witness in
  `sonic_counterexample_muPlus_eq_muMinus`. Note also the minor display omission of `η` in the
  denominator `4 i v̇₁⁺ τ η` of `(4.28)` (line 1120), which cancels against the `η` factor in
  `(4.144)` to produce the exact reformulation `(4.30)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Complex Filter Set
open scoped Topology

/-! ### 1. Frequency Hemisphere `Xi1` and Frequency Cone `Xi` -/

/-- Unit Laplace–Fourier frequency hemisphere
$\Xi_1 = \{(\tau, \eta) \in \mathbb{C} \times \mathbb{R} : \|\tau\|^2 + \eta^2 = 1,\;
\mathrm{Re}\,\tau \ge 0\}$. -/
def Xi1 : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.1.re}

lemma Xi1_def : Xi1 = {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.1.re} := by unfold Xi1; rfl

@[simp, grind =]
lemma mem_Xi1 {p : ℂ × ℝ} : p ∈ Xi1 ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.1.re := by
  rw [Xi1_def]; rfl

/-- Closedness of the unit frequency hemisphere `Xi1`. -/
theorem isClosed_Xi1 : IsClosed Xi1 := by
  rw [Xi1_def]
  have hf : Continuous (fun p : ℂ × ℝ ↦ ‖p.1‖ ^ 2 + p.2 ^ 2) :=
    ((continuous_norm.comp continuous_fst).pow 2).add (continuous_snd.pow 2)
  have hg : Continuous (fun p : ℂ × ℝ ↦ p.1.re) := Complex.continuous_re.comp continuous_fst
  exact (isClosed_eq hf continuous_const).inter (isClosed_le continuous_const hg)

/-- Compactness of the unit frequency hemisphere `Xi1`. -/
theorem isCompact_Xi1 : IsCompact Xi1 := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_Xi1 ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun p hp ↦ ?_⟩
  rw [mem_Xi1] at hp
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  have h1 : ‖p.1‖ ^ 2 ≤ 1 := by linarith [hp.1, sq_nonneg p.2]
  have h2 : |p.2| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [hp.1, sq_nonneg ‖p.1‖]
  exact ⟨by nlinarith [norm_nonneg p.1], by nlinarith [abs_nonneg p.2]⟩

/-- The hemisphere `Xi1` is nonempty, witnessed by `(1, 0)`. -/
theorem Xi1_nonempty : Xi1.Nonempty := ⟨(1, 0), by simp⟩

/-- Punctured closed right frequency half-space
$\Xi = \{(\tau, \eta) \in \mathbb{C} \times \mathbb{R} : \mathrm{Re}\,\tau \ge 0,\;
(\tau, \eta) \neq (0, 0)\}$. -/
def Xi : Set (ℂ × ℝ) := {p | 0 ≤ p.1.re ∧ p ≠ (0, 0)}

lemma Xi_def : Xi = {p | 0 ≤ p.1.re ∧ p ≠ (0, 0)} := by unfold Xi; rfl

@[simp, grind =]
lemma mem_Xi {p : ℂ × ℝ} : p ∈ Xi ↔ 0 ≤ p.1.re ∧ p ≠ (0, 0) := by rw [Xi_def]; rfl

/-- Every point of the unit hemisphere `Xi1` belongs to the frequency cone `Xi`. -/
theorem Xi1_subset_Xi : Xi1 ⊆ Xi := by
  rintro ⟨τ, η⟩ hp
  rw [mem_Xi1] at hp
  rw [mem_Xi]
  refine ⟨hp.2, ?_⟩
  rintro ⟨rfl, rfl⟩
  norm_num at hp

/-- Euclidean frequency radius $(\|\tau\|^2 + \eta^2)^{1/2}$ on $\mathbb{C} \times \mathbb{R}$. -/
def xiRadius (τ : ℂ) (η : ℝ) : ℝ := Real.sqrt (‖τ‖ ^ 2 + η ^ 2)

lemma xiRadius_def (τ : ℂ) (η : ℝ) : xiRadius τ η = Real.sqrt (‖τ‖ ^ 2 + η ^ 2) := by
  unfold xiRadius; rfl

@[simp, grind =]
lemma xiRadius_apply (τ : ℂ) (η : ℝ) : xiRadius τ η = Real.sqrt (‖τ‖ ^ 2 + η ^ 2) :=
  xiRadius_def τ η

theorem xiRadius_nonneg (τ : ℂ) (η : ℝ) : 0 ≤ xiRadius τ η := by
  rw [xiRadius_def]; exact Real.sqrt_nonneg _

/-- Squared radial frequency norm identity `xiRadius τ η ^ 2 = ‖τ‖ ^ 2 + η ^ 2`. -/
theorem sq_xiRadius (τ : ℂ) (η : ℝ) : xiRadius τ η ^ 2 = ‖τ‖ ^ 2 + η ^ 2 := by
  rw [xiRadius_def]; exact Real.sq_sqrt (by positivity)

theorem norm_sq_add_sq_pos_of_ne_zero {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    0 < ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  by_contra hle
  have h1 : ‖p.1‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2, norm_nonneg p.1]
  have h2 : p.2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2]
  exact hp (Prod.ext (norm_eq_zero.mp h1) h2)

theorem xiRadius_pos_of_mem_Xi {τ : ℂ} {η : ℝ} (h : (τ, η) ∈ Xi) : 0 < xiRadius τ η := by
  rw [xiRadius_def]; exact Real.sqrt_pos.mpr (norm_sq_add_sq_pos_of_ne_zero (mem_Xi.mp h).2)

/-- Radial projection $(\tau, \eta) \mapsto ((\|\tau\|^2 + \eta^2)^{-1/2}\tau,
(\|\tau\|^2 + \eta^2)^{-1/2}\eta)$ onto the unit frequency hemisphere `Xi1`. -/
def xiProj (τ : ℂ) (η : ℝ) : ℂ × ℝ :=
  ((‖τ‖ ^ 2 + η ^ 2) ^ (-(1 / 2 : ℝ)) • τ, (‖τ‖ ^ 2 + η ^ 2) ^ (-(1 / 2 : ℝ)) * η)

lemma xiProj_def (τ : ℂ) (η : ℝ) :
    xiProj τ η =
      ((‖τ‖ ^ 2 + η ^ 2) ^ (-(1 / 2 : ℝ)) • τ, (‖τ‖ ^ 2 + η ^ 2) ^ (-(1 / 2 : ℝ)) * η) := by
  unfold xiProj; rfl

theorem xiProj_eq_inv_xiRadius (τ : ℂ) (η : ℝ) :
    xiProj τ η = ((xiRadius τ η)⁻¹ • τ, (xiRadius τ η)⁻¹ * η) := by
  have hr : (‖τ‖ ^ 2 + η ^ 2) ^ (-(1 / 2 : ℝ)) = (xiRadius τ η)⁻¹ := by
    rw [xiRadius_def, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  rw [xiProj_def, hr]

/-- Radial projection maps every point of `Xi` into the unit hemisphere `Xi1`. -/
theorem xiProj_mem_Xi1 {τ : ℂ} {η : ℝ} (h : (τ, η) ∈ Xi) : xiProj τ η ∈ Xi1 := by
  have hr : 0 < xiRadius τ η := xiRadius_pos_of_mem_Xi h
  rw [xiProj_eq_inv_xiRadius, mem_Xi1]
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, mul_pow, ← mul_add,
      ← sq_xiRadius, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  · dsimp only
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (mem_Xi.mp h).1

/-- Decomposition $(\tau, \eta) = r \cdot \mathrm{xiProj}(\tau, \eta)$ with $r = \mathrm{xiRadius}$
for every $(\tau, \eta) \in \Xi$. -/
theorem eq_xiRadius_smul_xiProj {τ : ℂ} {η : ℝ} (h : (τ, η) ∈ Xi) :
    (τ, η) = (xiRadius τ η • (xiProj τ η).1, xiRadius τ η * (xiProj τ η).2) := by
  have hr : xiRadius τ η ≠ 0 := (xiRadius_pos_of_mem_Xi h).ne'
  rw [xiProj_eq_inv_xiRadius]
  refine Prod.ext ?_ ?_
  · dsimp only; rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  · dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]

/-- Positive-cone characterization $\Xi = (0, \infty) \cdot \Xi_1$. -/
theorem Xi_eq_pos_cone_Xi1 :
    Xi = {p | ∃ r > (0 : ℝ), ∃ q ∈ Xi1, p = (r • q.1, r * q.2)} := by
  ext ⟨τ, η⟩
  constructor
  · intro h
    exact ⟨xiRadius τ η, xiRadius_pos_of_mem_Xi h, xiProj τ η, xiProj_mem_Xi1 h,
      eq_xiRadius_smul_xiProj h⟩
  · rintro ⟨r, hr, ⟨q₁, q₂⟩, hq, hEq⟩
    rw [mem_Xi1] at hq
    obtain ⟨hqnorm, hqre⟩ := hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [mem_Xi]
    refine ⟨?_, ?_⟩
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      exact mul_nonneg hr.le hqre
    · intro h0
      obtain ⟨h1, h2⟩ := Prod.mk.inj h0
      have hq1 : q₁ = 0 := (smul_eq_zero.mp h1).resolve_left hr.ne'
      have hq2 : q₂ = 0 := (mul_eq_zero.mp h2).resolve_left hr.ne'
      subst hq1 hq2
      norm_num at hqnorm

/-! ### 2. Spatial Characteristic Roots `muPlus` and `muMinus` -/

/-- Complex spatial dispersion radicand $((\tau + i v \eta) / C)^2 + \eta^2$. -/
def charRadicand (v C : ℝ) (τ : ℂ) (η : ℝ) : ℂ :=
  ((τ + I * (v : ℂ) * (η : ℂ)) / (C : ℂ)) ^ 2 + (η : ℂ) ^ 2

lemma charRadicand_def (v C : ℝ) (τ : ℂ) (η : ℝ) :
    charRadicand v C τ η = ((τ + I * (v : ℂ) * (η : ℂ)) / (C : ℂ)) ^ 2 + (η : ℂ) ^ 2 := by
  unfold charRadicand; rfl

theorem charRadicand_eq_div_sq (v C : ℝ) (τ : ℂ) (η : ℝ) :
    charRadicand v C τ η = (τ + I * (v : ℂ) * (η : ℂ)) ^ 2 / (C : ℂ) ^ 2 + (η : ℂ) ^ 2 := by
  rw [charRadicand_def, div_pow]

private lemma charRadicand_eq_parts (v C : ℝ) (τ : ℂ) (η : ℝ) :
    charRadicand v C τ η =
      (((τ.re ^ 2 - (τ.im + v * η) ^ 2) / C ^ 2 + η ^ 2 : ℝ) : ℂ) +
        ((2 * τ.re * (τ.im + v * η) / C ^ 2 : ℝ) : ℂ) * I := by
  have hz : τ + I * (v : ℂ) * (η : ℂ) = (τ.re : ℂ) + ((τ.im + v * η : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [mul_comm]
  have hdiv : (τ + I * (v : ℂ) * (η : ℂ)) / (C : ℂ) =
      ((τ.re / C : ℝ) : ℂ) + (((τ.im + v * η) / C : ℝ) : ℂ) * I := by
    rw [hz, add_div, mul_div_right_comm]; norm_cast
  rw [charRadicand_def, hdiv]
  calc (((τ.re / C : ℝ) : ℂ) + (((τ.im + v * η) / C : ℝ) : ℂ) * I) ^ 2 + (η : ℂ) ^ 2
      = (((τ.re / C) ^ 2 - ((τ.im + v * η) / C) ^ 2 + η ^ 2 : ℝ) : ℂ) +
          ((2 * (τ.re / C) * ((τ.im + v * η) / C) : ℝ) : ℂ) * I := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
    _ = (((τ.re ^ 2 - (τ.im + v * η) ^ 2) / C ^ 2 + η ^ 2 : ℝ) : ℂ) +
          ((2 * τ.re * (τ.im + v * η) / C ^ 2 : ℝ) : ℂ) * I := by
        push_cast; ring

private lemma charRadicand_re (v C : ℝ) (τ : ℂ) (η : ℝ) :
    (charRadicand v C τ η).re = (τ.re ^ 2 - (τ.im + v * η) ^ 2) / C ^ 2 + η ^ 2 := by
  rw [charRadicand_eq_parts]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

private lemma charRadicand_im (v C : ℝ) (τ : ℂ) (η : ℝ) :
    (charRadicand v C τ η).im = 2 * τ.re * (τ.im + v * η) / C ^ 2 := by
  rw [charRadicand_eq_parts]
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]

private def charSign (v : ℝ) (w : ℂ) (τ : ℂ) (η : ℝ) : ℝ :=
  if 0 < w.im then 1 else if w.im < 0 then -1 else if 0 ≤ τ.im + v * η then 1 else -1

private lemma sq_charSign (v : ℝ) (w : ℂ) (τ : ℂ) (η : ℝ) : charSign v w τ η ^ 2 = 1 := by
  unfold charSign; split_ifs <;> norm_num

private lemma charSign_mul_abs_im (v : ℝ) (w : ℂ) (τ : ℂ) (η : ℝ) :
    charSign v w τ η * |w.im| = w.im := by
  unfold charSign
  split_ifs with h1 h2
  · rw [abs_of_pos h1, one_mul]
  · rw [abs_of_neg h2]; ring
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

private lemma charSign_eq_of_re_nonneg {v C : ℝ} {τ : ℂ} {η : ℝ} (hτ : 0 ≤ τ.re) :
    charSign v (charRadicand v C τ η) τ η = if 0 ≤ τ.im + v * η then 1 else -1 := by
  have him := charRadicand_im v C τ η
  unfold charSign
  rcases lt_trichotomy (τ.im + v * η) 0 with hs | hs | hs
  · have hle : (charRadicand v C τ η).im ≤ 0 := by
      rw [him]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hs.le)
        (sq_nonneg C)
    simp [not_lt.mpr hle, not_le.mpr hs]
  · simp [him, hs]
  · have hge : 0 ≤ (charRadicand v C τ η).im := by
      rw [him]; exact div_nonneg (mul_nonneg (by linarith) hs.le) (sq_nonneg C)
    simp [not_lt.mpr hge, hs.le]

/-- Spatial characteristic square root of $((\tau + i v \eta) / C)^2 + \eta^2$ selecting the
unique branch with positive real part on $\{\mathrm{Re}\,\tau > 0\}$ and its continuous boundary
extension to $\{\mathrm{Re}\,\tau = 0\}$. -/
def charRoot (v C : ℝ) (τ : ℂ) (η : ℝ) : ℂ :=
  let w := charRadicand v C τ η
  let sgn : ℝ :=
    if 0 < w.im then 1 else if w.im < 0 then -1 else if 0 ≤ τ.im + v * η then 1 else -1
  (Real.sqrt ((‖w‖ + w.re) / 2) : ℂ) + I * ((sgn * Real.sqrt ((‖w‖ - w.re) / 2) : ℝ) : ℂ)

private lemma charRoot_eq_charSign (v C : ℝ) (τ : ℂ) (η : ℝ) :
    charRoot v C τ η =
      (Real.sqrt ((‖charRadicand v C τ η‖ + (charRadicand v C τ η).re) / 2) : ℂ) +
        I * ((charSign v (charRadicand v C τ η) τ η *
          Real.sqrt ((‖charRadicand v C τ η‖ - (charRadicand v C τ η).re) / 2) : ℝ) : ℂ) := by
  unfold charRoot charSign; rfl

@[simp]
lemma charRoot_re (v C : ℝ) (τ : ℂ) (η : ℝ) :
    (charRoot v C τ η).re =
      Real.sqrt ((‖charRadicand v C τ η‖ + (charRadicand v C τ η).re) / 2) := by
  simp [charRoot_eq_charSign]

/-- Exact squaring identity `(charRoot v C τ η) ^ 2 = charRadicand v C τ η` for all arguments. -/
@[simp]
theorem charRoot_sq (v C : ℝ) (τ : ℂ) (η : ℝ) :
    charRoot v C τ η ^ 2 = charRadicand v C τ η := by
  set w := charRadicand v C τ η
  have h1 : 0 ≤ (‖w‖ + w.re) / 2 := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have h2 : 0 ≤ (‖w‖ - w.re) / 2 := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).2]
  have hnorm_sq : ‖w‖ ^ 2 - w.re ^ 2 = w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set a := Real.sqrt ((‖w‖ + w.re) / 2)
  set b := charSign v w τ η * Real.sqrt ((‖w‖ - w.re) / 2)
  have hz : charRoot v C τ η = (a : ℂ) + (b : ℂ) * I := by
    rw [charRoot_eq_charSign]; dsimp only [w, a, b]; ring
  have hab_sub : a ^ 2 - b ^ 2 = w.re := by
    dsimp only [a, b]; rw [mul_pow, sq_charSign, one_mul, Real.sq_sqrt h1, Real.sq_sqrt h2]; ring
  have hab_mul : 2 * a * b = w.im := by
    dsimp only [a, b]
    have hprod : Real.sqrt ((‖w‖ + w.re) / 2) * Real.sqrt ((‖w‖ - w.re) / 2) = |w.im| / 2 := by
      rw [← Real.sqrt_mul h1,
        show (‖w‖ + w.re) / 2 * ((‖w‖ - w.re) / 2) = (w.im / 2) ^ 2 by
          rw [div_pow, ← hnorm_sq]; ring,
        Real.sqrt_sq_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    calc 2 * Real.sqrt ((‖w‖ + w.re) / 2) * (charSign v w τ η * Real.sqrt ((‖w‖ - w.re) / 2))
        = charSign v w τ η * |w.im| := by linear_combination 2 * charSign v w τ η * hprod
      _ = w.im := charSign_mul_abs_im v w τ η
  apply Complex.ext
  · rw [hz, sq]; simp [← hab_sub]; ring
  · rw [hz, sq]; simp [← hab_mul]; ring

/-- Reflection symmetry `charRoot v C τ (-η) = charRoot (-v) C τ η` in the tangential frequency. -/
theorem charRoot_neg_eta (v C : ℝ) (τ : ℂ) (η : ℝ) :
    charRoot v C τ (-η) = charRoot (-v) C τ η := by
  have hw : charRadicand v C τ (-η) = charRadicand (-v) C τ η := by
    simp only [charRadicand_def, Complex.ofReal_neg]; ring_nf
  have hs : charSign v (charRadicand v C τ (-η)) τ (-η) =
      charSign (-v) (charRadicand (-v) C τ η) τ η := by
    rw [hw]; unfold charSign; rw [show τ.im + v * (-η) = τ.im + (-v) * η by ring]
  rw [charRoot_eq_charSign, charRoot_eq_charSign, hs, hw]

/-- Global sharp lower bound `τ.re / C ≤ (charRoot v C τ η).re` on `{0 ≤ τ.re}` for `0 < C`. -/
theorem re_div_le_re_charRoot {v C : ℝ} {τ : ℂ} {η : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ.re) :
    τ.re / C ≤ (charRoot v C τ η).re := by
  set w := charRadicand v C τ η
  set α := τ.re / C
  set β := (τ.im + v * η) / C
  have hα : 0 ≤ α := div_nonneg hτ hC.le
  have hwre : w.re = α ^ 2 - β ^ 2 + η ^ 2 := by
    rw [charRadicand_re]; dsimp only [α, β]; ring
  have hwim : w.im = 2 * α * β := by
    rw [charRadicand_im]; dsimp only [α, β]; ring
  have hnorm_sq : ‖w‖ ^ 2 = (α ^ 2 + β ^ 2 - η ^ 2) ^ 2 + (2 * α * η) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwre, hwim]; ring
  have hnorm_ge : α ^ 2 + β ^ 2 - η ^ 2 ≤ ‖w‖ := by
    rcases le_or_gt (α ^ 2 + β ^ 2 - η ^ 2) 0 with hle | hgt
    · exact hle.trans (norm_nonneg w)
    · rw [← Real.sqrt_sq hgt.le, ← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (2 * α * η)])
  have hhalf : α ^ 2 ≤ (‖w‖ + w.re) / 2 := by linarith
  rw [charRoot_re, ← Real.sqrt_sq hα]
  exact Real.sqrt_le_sqrt hhalf

/-- Strict positivity `0 < (charRoot v C τ η).re` whenever `0 < C` and `0 < τ.re`. -/
theorem re_charRoot_pos {v C : ℝ} {τ : ℂ} {η : ℝ} (hC : 0 < C) (hτ : 0 < τ.re) :
    0 < (charRoot v C τ η).re :=
  lt_of_lt_of_le (div_pos hτ hC) (re_div_le_re_charRoot hC hτ.le)

/-- Positive homogeneity of degree `1` of `charRoot` for `0 ≤ r`. -/
theorem charRoot_smul {v C r : ℝ} (hr : 0 ≤ r) (τ : ℂ) (η : ℝ) :
    charRoot v C ((r : ℂ) * τ) (r * η) = (r : ℂ) * charRoot v C τ η := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [charRoot_eq_charSign, charRadicand_def]
  · set w := charRadicand v C τ η
    have hw : charRadicand v C ((r : ℂ) * τ) (r * η) = ((r : ℂ) ^ 2) * w := by
      simp only [charRadicand_def, w, Complex.ofReal_mul]; ring
    have hw_norm : ‖charRadicand v C ((r : ℂ) * τ) (r * η)‖ = r ^ 2 * ‖w‖ := by
      rw [hw, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
    have hw_re : (charRadicand v C ((r : ℂ) * τ) (r * η)).re = r ^ 2 * w.re := by
      rw [hw, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hw_im : (charRadicand v C ((r : ℂ) * τ) (r * η)).im = r ^ 2 * w.im := by
      rw [hw, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    have hs : ((r : ℂ) * τ).im + v * (r * η) = r * (τ.im + v * η) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hrpos
    have hsign : charSign v (charRadicand v C ((r : ℂ) * τ) (r * η)) ((r : ℂ) * τ) (r * η) =
        charSign v w τ η := by
      unfold charSign
      rw [hw_im, hs]
      rcases lt_trichotomy w.im 0 with him | him | him
      · have hneg : r ^ 2 * w.im < 0 := mul_neg_of_pos_of_neg hr2 him
        simp [not_lt.mpr hneg.le, hneg, not_lt.mpr him.le, him]
      · simp [him, mul_nonneg_iff_of_pos_left hrpos]
      · have hpos : 0 < r ^ 2 * w.im := mul_pos hr2 him
        simp [hpos, him]
    have hsqrt1 : Real.sqrt ((r ^ 2 * ‖w‖ + r ^ 2 * w.re) / 2) =
        r * Real.sqrt ((‖w‖ + w.re) / 2) := by
      rw [show (r ^ 2 * ‖w‖ + r ^ 2 * w.re) / 2 = r ^ 2 * ((‖w‖ + w.re) / 2) by ring,
        Real.sqrt_mul hr2.le, Real.sqrt_sq hr]
    have hsqrt2 : Real.sqrt ((r ^ 2 * ‖w‖ - r ^ 2 * w.re) / 2) =
        r * Real.sqrt ((‖w‖ - w.re) / 2) := by
      rw [show (r ^ 2 * ‖w‖ - r ^ 2 * w.re) / 2 = r ^ 2 * ((‖w‖ - w.re) / 2) by ring,
        Real.sqrt_mul hr2.le, Real.sqrt_sq hr]
    rw [charRoot_eq_charSign, charRoot_eq_charSign, hsign, hw_norm, hw_re, hsqrt1, hsqrt2]
    push_cast; ring

/-- Continuity of `charRoot v C` on the closed right half-space `{p | 0 ≤ p.1.re}`. -/
theorem continuousOn_charRoot (v C : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ charRoot v C p.1 p.2) {p | 0 ≤ p.1.re} := by
  let g : ℂ × ℝ → ℂ := fun p ↦
    let w := charRadicand v C p.1 p.2
    (Real.sqrt ((‖w‖ + w.re) / 2) : ℂ) +
      I * (((if 0 ≤ p.1.im + v * p.2 then (1 : ℝ) else -1) *
        Real.sqrt ((‖w‖ - w.re) / 2) : ℝ) : ℂ)
  have heq : EqOn g (fun p : ℂ × ℝ ↦ charRoot v C p.1 p.2) {p | 0 ≤ p.1.re} := by
    intro p hp
    dsimp only [g]
    rw [charRoot_eq_charSign, charSign_eq_of_re_nonneg hp]
  refine Continuous.continuousOn ?_ |>.congr heq.symm
  have hw_cont : Continuous (fun p : ℂ × ℝ ↦ charRadicand v C p.1 p.2) := by
    unfold charRadicand; fun_prop
  have ha_cont : Continuous (fun p : ℂ × ℝ ↦
      (Real.sqrt ((‖charRadicand v C p.1 p.2‖ + (charRadicand v C p.1 p.2).re) / 2) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (((continuous_norm.comp hw_cont).add (Complex.continuous_re.comp hw_cont)).div_const 2))
  have hb0_cont : Continuous (fun p : ℂ × ℝ ↦
      Real.sqrt ((‖charRadicand v C p.1 p.2‖ - (charRadicand v C p.1 p.2).re) / 2)) :=
    Real.continuous_sqrt.comp
      (((continuous_norm.comp hw_cont).sub (Complex.continuous_re.comp hw_cont)).div_const 2)
  have hb_cont : Continuous (fun p : ℂ × ℝ ↦
      (if 0 ≤ p.1.im + v * p.2 then (1 : ℝ) else -1) *
        Real.sqrt ((‖charRadicand v C p.1 p.2‖ - (charRadicand v C p.1 p.2).re) / 2)) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    have hs_cont : Continuous (fun p : ℂ × ℝ ↦ p.1.im + v * p.2) :=
      (Complex.continuous_im.comp continuous_fst).add (continuous_const.mul continuous_snd)
    rcases lt_trichotomy (p₀.1.im + v * p₀.2) 0 with hlt | hz | hgt
    · have hev : (fun p : ℂ × ℝ ↦ (if 0 ≤ p.1.im + v * p.2 then (1 : ℝ) else -1) *
          Real.sqrt ((‖charRadicand v C p.1 p.2‖ - (charRadicand v C p.1 p.2).re) / 2)) =ᶠ[𝓝 p₀]
          fun p ↦ -1 * Real.sqrt ((‖charRadicand v C p.1 p.2‖ -
            (charRadicand v C p.1 p.2).re) / 2) := by
        filter_upwards [hs_cont.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
        simp [not_le.mpr hp]
      exact (continuousAt_const.mul hb0_cont.continuousAt).congr hev.symm
    · have hw0_re : 0 ≤ (charRadicand v C p₀.1 p₀.2).re := by
        rw [charRadicand_re, hz]
        exact add_nonneg (div_nonneg (by simp [sq_nonneg]) (sq_nonneg C)) (sq_nonneg p₀.2)
      have hw0_im : (charRadicand v C p₀.1 p₀.2).im = 0 := by
        rw [charRadicand_im, hz]; simp
      have hw0_eq : charRadicand v C p₀.1 p₀.2 = ((charRadicand v C p₀.1 p₀.2).re : ℂ) := by
        apply Complex.ext <;> simp [hw0_im]
      have hnorm0 : ‖charRadicand v C p₀.1 p₀.2‖ = (charRadicand v C p₀.1 p₀.2).re := by
        conv_lhs => rw [hw0_eq]
        rw [Complex.norm_real, Real.norm_of_nonneg hw0_re]
      have hb0_zero : Real.sqrt ((‖charRadicand v C p₀.1 p₀.2‖ -
          (charRadicand v C p₀.1 p₀.2).re) / 2) = 0 := by simp [hnorm0]
      rw [ContinuousAt, hb0_zero, mul_zero]
      refine squeeze_zero_norm (a := fun p : ℂ × ℝ ↦
        Real.sqrt ((‖charRadicand v C p.1 p.2‖ - (charRadicand v C p.1 p.2).re) / 2))
        (fun p ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |if 0 ≤ p.1.im + v * p.2 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
        rw [h1, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      · have ht := (hb0_cont.continuousAt (x := p₀)).tendsto
        rwa [hb0_zero] at ht
    · have hev : (fun p : ℂ × ℝ ↦ (if 0 ≤ p.1.im + v * p.2 then (1 : ℝ) else -1) *
          Real.sqrt ((‖charRadicand v C p.1 p.2‖ - (charRadicand v C p.1 p.2).re) / 2)) =ᶠ[𝓝 p₀]
          fun p ↦ 1 * Real.sqrt ((‖charRadicand v C p.1 p.2‖ -
            (charRadicand v C p.1 p.2).re) / 2) := by
        filter_upwards [hs_cont.continuousAt.eventually (lt_mem_nhds hgt)] with p hp
        simp [hp.le]
      exact (continuousAt_const.mul hb0_cont.continuousAt).congr hev.symm
  exact ha_cont.add (continuous_const.mul (Complex.continuous_ofReal.comp hb_cont))

private lemma charRoot_imag_formula {v C δ η : ℝ} (hC : 0 < C) :
    charRoot v C (I * (δ : ℂ)) η =
      if |δ + v * η| < C * |η| then
        (Real.sqrt (-(δ + v * η) ^ 2 / C ^ 2 + η ^ 2) : ℂ)
      else if |δ + v * η| = C * |η| then 0
      else if 0 ≤ δ + v * η then
        I * (Real.sqrt ((δ + v * η) ^ 2 / C ^ 2 - η ^ 2) : ℂ)
      else
        -I * (Real.sqrt ((δ + v * η) ^ 2 / C ^ 2 - η ^ 2) : ℂ) := by
  have hre0 : (I * (δ : ℂ)).re = 0 := by simp
  have him0 : (I * (δ : ℂ)).im = δ := by simp
  set R : ℝ := -(δ + v * η) ^ 2 / C ^ 2 + η ^ 2
  have hw : charRadicand v C (I * (δ : ℂ)) η = (R : ℂ) := by
    apply Complex.ext
    · rw [charRadicand_re, hre0, him0, Complex.ofReal_re]; dsimp only [R]; ring
    · rw [charRadicand_im, hre0]; simp
  have hsign := charSign_eq_of_re_nonneg (v := v) (C := C) (η := η) (le_of_eq hre0.symm)
  rw [charRoot_eq_charSign, hsign, him0, hw]
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have hR_eq : R = ((C * |η|) ^ 2 - |δ + v * η| ^ 2) / C ^ 2 := by
    dsimp only [R]; rw [mul_pow, sq_abs, sq_abs]; field_simp [hC.ne']; ring
  have hCη_nn : 0 ≤ C * |η| := mul_nonneg hC.le (abs_nonneg η)
  have hR_iff_pos : 0 < R ↔ |δ + v * η| < C * |η| := by
    rw [hR_eq, div_pos_iff_of_pos_right hC2, sub_pos, sq_lt_sq, abs_abs, abs_of_nonneg hCη_nn]
  have hR_iff_zero : R = 0 ↔ |δ + v * η| = C * |η| := by
    rw [hR_eq, div_eq_zero_iff, or_iff_left hC2.ne', sub_eq_zero, eq_comm,
      sq_eq_sq_iff_abs_eq_abs, abs_abs, abs_of_nonneg hCη_nn]
  rcases lt_trichotomy R 0 with hRneg | hRzero | hRpos
  · have hnotlt : ¬ |δ + v * η| < C * |η| := fun h ↦ not_lt.mpr hRneg.le (hR_iff_pos.mpr h)
    have hnoteq : ¬ |δ + v * η| = C * |η| := fun h ↦ hRneg.ne (hR_iff_zero.mpr h)
    have hnorm : ‖(R : ℂ)‖ = -R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hRneg]
    have hsub : (-R - R) / 2 = (δ + v * η) ^ 2 / C ^ 2 - η ^ 2 := by dsimp [R]; ring
    simp only [hnotlt, hnoteq, ↓reduceIte, hnorm, Complex.ofReal_re, neg_add_cancel, zero_div,
      Real.sqrt_zero, Complex.ofReal_zero, zero_add, hsub]
    split_ifs <;> push_cast <;> ring
  · have heq : |δ + v * η| = C * |η| := hR_iff_zero.mp hRzero
    simp only [heq, lt_irrefl, ↓reduceIte, hRzero, Complex.ofReal_zero, norm_zero, Complex.zero_re,
      add_zero, sub_self, zero_div, Real.sqrt_zero, mul_zero]
  · have hlt : |δ + v * η| < C * |η| := hR_iff_pos.mp hRpos
    have hnorm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    have hhalf : (R + R) / 2 = R := by ring
    simp only [hlt, ↓reduceIte, hnorm, Complex.ofReal_re, sub_self, zero_div, Real.sqrt_zero,
      mul_zero, Complex.ofReal_zero, add_zero, hhalf]

/-- Value `charRoot v C τ 0 = τ / C` at zero tangential frequency for `0 ≤ τ.re` and `0 < C`. -/
theorem charRoot_eta_zero {v C : ℝ} {τ : ℂ} (hC : 0 < C) (hτ : 0 ≤ τ.re) :
    charRoot v C τ 0 = τ / (C : ℂ) := by
  rcases eq_or_lt_of_le hτ with hre0 | hre_pos
  · have hτ_eq : τ = I * (τ.im : ℂ) := by apply Complex.ext <;> simp [← hre0]
    rw [hτ_eq, charRoot_imag_formula hC]
    simp only [mul_zero, add_zero, abs_zero]
    rcases eq_or_ne τ.im 0 with him0 | him_ne
    · simp [him0]
    · have hpos : 0 < |τ.im| := abs_pos.mpr him_ne
      simp only [not_lt.mpr hpos.le, hpos.ne', ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      have hsq : Real.sqrt (τ.im ^ 2 / C ^ 2) = |τ.im| / C := by
        rw [← div_pow, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hC]
      rw [hsq]
      rcases le_or_gt 0 τ.im with him | him
      · simp only [him, ↓reduceIte, abs_of_nonneg him]; push_cast; ring
      · simp only [not_le.mpr him, ↓reduceIte, abs_of_neg him]; push_cast; ring
  · have hsq : charRoot v C τ 0 ^ 2 = (τ / (C : ℂ)) ^ 2 := by
      rw [charRoot_sq, charRadicand_def]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hNeg
    · exact hEq
    · have hpos1 : 0 < (charRoot v C τ 0).re := re_charRoot_pos hC hre_pos
      have hpos2 : 0 < (τ / (C : ℂ)).re := by rw [Complex.div_ofReal_re]; exact div_pos hre_pos hC
      rw [hNeg, Complex.neg_re] at hpos1
      linarith

private lemma charRoot_imag_elliptic {v C δ η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hL : -v / C - 1 < δ / (C * η)) (hR : δ / (C * η) < -v / C + 1) :
    charRoot v C (I * (δ : ℂ)) η = (Real.sqrt (-(δ + v * η) ^ 2 / C ^ 2 + η ^ 2) : ℂ) := by
  have hCη : 0 < C * η := mul_pos hC hη
  have h1 : -(C * η) < δ + v * η := by
    rw [lt_div_iff₀ hCη] at hL
    have hEq : (-v / C - 1) * (C * η) = -(C * η) - v * η := by field_simp [hC.ne']; ring
    linarith
  have h2 : δ + v * η < C * η := by
    rw [div_lt_iff₀ hCη] at hR
    have hEq : (-v / C + 1) * (C * η) = C * η - v * η := by field_simp [hC.ne']; ring
    linarith
  have hlt : |δ + v * η| < C * |η| := by rw [abs_of_pos hη, abs_lt]; exact ⟨h1, h2⟩
  rw [charRoot_imag_formula hC]; simp [hlt]

private lemma charRoot_imag_glancing {v C δ η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hG : δ / (C * η) = -(v / C + 1) ∨ δ / (C * η) = -(v / C - 1)) :
    charRoot v C (I * (δ : ℂ)) η = 0 := by
  have hCη : 0 < C * η := mul_pos hC hη
  have heq : |δ + v * η| = C * |η| := by
    rw [abs_of_pos hη]
    rcases hG with h1 | h2
    · rw [div_eq_iff hCη.ne'] at h1
      have hEq : -(v / C + 1) * (C * η) = -(C * η) - v * η := by field_simp [hC.ne']; ring
      rw [show δ + v * η = -(C * η) by linarith, abs_neg, abs_of_pos hCη]
    · rw [div_eq_iff hCη.ne'] at h2
      have hEq : -(v / C - 1) * (C * η) = C * η - v * η := by field_simp [hC.ne']; ring
      rw [show δ + v * η = C * η by linarith, abs_of_pos hCη]
  rw [charRoot_imag_formula hC]; simp [heq]

private lemma charRoot_imag_hyperbolic_neg {v C δ η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hL : δ / (C * η) < -v / C - 1) :
    charRoot v C (I * (δ : ℂ)) η =
      -I * (Real.sqrt ((δ + v * η) ^ 2 / C ^ 2 - η ^ 2) : ℂ) := by
  have hCη : 0 < C * η := mul_pos hC hη
  have hneg : δ + v * η < -(C * η) := by
    rw [div_lt_iff₀ hCη] at hL
    have hEq : (-v / C - 1) * (C * η) = -(C * η) - v * η := by field_simp [hC.ne']; ring
    linarith
  have hgt : C * |η| < |δ + v * η| := by
    rw [abs_of_pos hη, abs_of_neg (by linarith)]; linarith
  rw [charRoot_imag_formula hC]
  simp [not_lt.mpr hgt.le, hgt.ne', not_le.mpr (show δ + v * η < 0 by linarith)]

private lemma charRoot_imag_hyperbolic_pos {v C δ η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hR : -v / C + 1 < δ / (C * η)) :
    charRoot v C (I * (δ : ℂ)) η =
      I * (Real.sqrt ((δ + v * η) ^ 2 / C ^ 2 - η ^ 2) : ℂ) := by
  have hCη : 0 < C * η := mul_pos hC hη
  have hpos : C * η < δ + v * η := by
    rw [lt_div_iff₀ hCη] at hR
    have hEq : (-v / C + 1) * (C * η) = C * η - v * η := by field_simp [hC.ne']; ring
    linarith
  have hgt : C * |η| < |δ + v * η| := by
    rw [abs_of_pos hη, abs_of_pos (by linarith)]; exact hpos
  rw [charRoot_imag_formula hC]
  simp [not_lt.mpr hgt.le, hgt.ne', (show (0 : ℝ) ≤ δ + v * η by linarith)]

/-- Upper half-space spatial characteristic root $\mu^+(\tau, \eta)$ for a rectilinear
current-vortex sheet configuration. -/
def muPlus (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) : ℂ :=
  charRoot cfg.v₁Pos cfg.magnetoAcousticSpeed τ η

lemma muPlus_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muPlus cfg τ η = charRoot cfg.v₁Pos cfg.magnetoAcousticSpeed τ η := by unfold muPlus; rfl

/-- Lower half-space spatial characteristic root $\mu^-(\tau, \eta)$ for a rectilinear
current-vortex sheet configuration. -/
def muMinus (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) : ℂ :=
  charRoot cfg.v₁Neg cfg.magnetoAcousticSpeed τ η

lemma muMinus_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muMinus cfg τ η = charRoot cfg.v₁Neg cfg.magnetoAcousticSpeed τ η := by unfold muMinus; rfl

/-- Reflection symmetry `muPlus cfg τ (-η) = muMinus cfg τ η`. -/
@[simp]
theorem muPlus_neg_eta (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muPlus cfg τ (-η) = muMinus cfg τ η := by
  rw [muPlus_def, muMinus_def, cfg.v₁Neg_eq_neg, charRoot_neg_eta]

/-- Reflection symmetry `muMinus cfg τ (-η) = muPlus cfg τ η`. -/
@[simp]
theorem muMinus_neg_eta (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muMinus cfg τ (-η) = muPlus cfg τ η := by
  have h := muPlus_neg_eta cfg τ (-η)
  rw [neg_neg] at h
  exact h.symm

/-- Dispersion relation `(muPlus cfg τ η)^2 = (τ + i v₁⁺ η)^2 / C̄_B^2 + η^2`. -/
@[simp]
theorem muPlus_sq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muPlus cfg τ η ^ 2 =
      (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 +
        (η : ℂ) ^ 2 := by
  rw [muPlus_def, charRoot_sq, charRadicand_eq_div_sq]

/-- Dispersion relation `(muMinus cfg τ η)^2 = (τ + i v₁⁻ η)^2 / C̄_B^2 + η^2`. -/
@[simp]
theorem muMinus_sq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muMinus cfg τ η ^ 2 =
      (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 +
        (η : ℂ) ^ 2 := by
  rw [muMinus_def, charRoot_sq, charRadicand_eq_div_sq]

/-- Characterization of the two roots `± muPlus cfg τ η` of the upper dispersion equation. -/
theorem sq_eq_muPlus_sq_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (s : ℂ) :
    s ^ 2 = (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 +
        (η : ℂ) ^ 2 ↔
      s = muPlus cfg τ η ∨ s = -muPlus cfg τ η := by
  rw [← muPlus_sq, sq_eq_sq_iff_eq_or_eq_neg]

/-- Characterization of the two roots `± muMinus cfg τ η` of the lower dispersion equation. -/
theorem sq_eq_muMinus_sq_iff (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) (s : ℂ) :
    s ^ 2 = (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 +
        (η : ℂ) ^ 2 ↔
      s = muMinus cfg τ η ∨ s = -muMinus cfg τ η := by
  rw [← muMinus_sq, sq_eq_sq_iff_eq_or_eq_neg]

/-- Global real-part lower bound `τ.re / C̄_B ≤ (muPlus cfg τ η).re` for `0 ≤ τ.re`. -/
theorem re_div_le_re_muPlus (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ) (hτ : 0 ≤ τ.re) :
    τ.re / cfg.magnetoAcousticSpeed ≤ (muPlus cfg τ η).re := by
  rw [muPlus_def]; exact re_div_le_re_charRoot cfg.magnetoAcousticSpeed_pos hτ

/-- Global real-part lower bound `τ.re / C̄_B ≤ (muMinus cfg τ η).re` for `0 ≤ τ.re`. -/
theorem re_div_le_re_muMinus (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ) (hτ : 0 ≤ τ.re) :
    τ.re / cfg.magnetoAcousticSpeed ≤ (muMinus cfg τ η).re := by
  rw [muMinus_def]; exact re_div_le_re_charRoot cfg.magnetoAcousticSpeed_pos hτ

/-- Strict positivity `0 < (muPlus cfg τ η).re` when `0 < τ.re`. -/
theorem re_muPlus_pos (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ) (hτ : 0 < τ.re) :
    0 < (muPlus cfg τ η).re := by
  rw [muPlus_def]; exact re_charRoot_pos cfg.magnetoAcousticSpeed_pos hτ

/-- Strict positivity `0 < (muMinus cfg τ η).re` when `0 < τ.re`. -/
theorem re_muMinus_pos (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ) (hτ : 0 < τ.re) :
    0 < (muMinus cfg τ η).re := by
  rw [muMinus_def]; exact re_charRoot_pos cfg.magnetoAcousticSpeed_pos hτ

/-- Nonnegativity `0 ≤ (muPlus cfg τ η).re` for all `(τ, η)`. -/
theorem re_muPlus_nonneg (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    0 ≤ (muPlus cfg τ η).re := by
  rw [muPlus_def, charRoot_re]; exact Real.sqrt_nonneg _

/-- Nonnegativity `0 ≤ (muMinus cfg τ η).re` for all `(τ, η)`. -/
theorem re_muMinus_nonneg (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    0 ≤ (muMinus cfg τ η).re := by
  rw [muMinus_def, charRoot_re]; exact Real.sqrt_nonneg _

/-- Unique selection of `muPlus cfg τ η` among complex roots with positive real part when
`0 < τ.re`. -/
theorem existsUnique_muPlus_root (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ) (hτ : 0 < τ.re) :
    ∃! s : ℂ,
      s ^ 2 = (τ + I * (cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 +
          (η : ℂ) ^ 2 ∧
        0 < s.re := by
  refine ⟨muPlus cfg τ η, ⟨muPlus_sq cfg τ η, re_muPlus_pos cfg η hτ⟩, ?_⟩
  rintro s ⟨hsq, hre⟩
  rcases (sq_eq_muPlus_sq_iff cfg τ η s).mp hsq with rfl | rfl
  · rfl
  · exfalso; rw [Complex.neg_re] at hre; linarith [re_muPlus_pos cfg η hτ]

/-- Unique selection of `muMinus cfg τ η` among complex roots with positive real part when
`0 < τ.re`. -/
theorem existsUnique_muMinus_root (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ) (hτ : 0 < τ.re) :
    ∃! s : ℂ,
      s ^ 2 = (τ + I * (cfg.v₁Neg : ℂ) * (η : ℂ)) ^ 2 / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 +
          (η : ℂ) ^ 2 ∧
        0 < s.re := by
  refine ⟨muMinus cfg τ η, ⟨muMinus_sq cfg τ η, re_muMinus_pos cfg η hτ⟩, ?_⟩
  rintro s ⟨hsq, hre⟩
  rcases (sq_eq_muMinus_sq_iff cfg τ η s).mp hsq with rfl | rfl
  · rfl
  · exfalso; rw [Complex.neg_re] at hre; linarith [re_muMinus_pos cfg η hτ]

/-- Continuity of `muPlus cfg` on the frequency cone `Xi`. -/
theorem continuousOn_muPlus (cfg : RectilinearConfig) :
    ContinuousOn (fun p : ℂ × ℝ ↦ muPlus cfg p.1 p.2) Xi := by
  have h := (continuousOn_charRoot cfg.v₁Pos cfg.magnetoAcousticSpeed).mono
    fun _ hp ↦ (mem_Xi.mp hp).1
  exact h.congr fun p _ ↦ muPlus_def cfg p.1 p.2

/-- Continuity of `muMinus cfg` on the frequency cone `Xi`. -/
theorem continuousOn_muMinus (cfg : RectilinearConfig) :
    ContinuousOn (fun p : ℂ × ℝ ↦ muMinus cfg p.1 p.2) Xi := by
  have h := (continuousOn_charRoot cfg.v₁Neg cfg.magnetoAcousticSpeed).mono
    fun _ hp ↦ (mem_Xi.mp hp).1
  exact h.congr fun p _ ↦ muMinus_def cfg p.1 p.2

/-- Boundary limit of `muPlus cfg` from the open right half-space `{p | 0 < p.1.re}` to any
purely imaginary frequency `(i δ, η)`. -/
theorem tendsto_muPlus_imag_boundary (cfg : RectilinearConfig) (δ η : ℝ) :
    Tendsto (fun p : ℂ × ℝ ↦ muPlus cfg p.1 p.2)
      (𝓝[{p : ℂ × ℝ | 0 < p.1.re}] (I * (δ : ℂ), η)) (𝓝 (muPlus cfg (I * (δ : ℂ)) η)) := by
  have hmem : (I * (δ : ℂ), η) ∈ {p : ℂ × ℝ | 0 ≤ p.1.re} := by simp
  have hsub : {p : ℂ × ℝ | 0 < p.1.re} ⊆ {p : ℂ × ℝ | 0 ≤ p.1.re} :=
    fun p hp ↦ le_of_lt (α := ℝ) hp
  have ht := ((continuousOn_charRoot cfg.v₁Pos cfg.magnetoAcousticSpeed).continuousWithinAt
    hmem).tendsto.mono_left (nhdsWithin_mono _ hsub)
  simpa only [← muPlus_def] using ht

/-- Boundary limit of `muMinus cfg` from the open right half-space `{p | 0 < p.1.re}` to any
purely imaginary frequency `(i δ, η)`. -/
theorem tendsto_muMinus_imag_boundary (cfg : RectilinearConfig) (δ η : ℝ) :
    Tendsto (fun p : ℂ × ℝ ↦ muMinus cfg p.1 p.2)
      (𝓝[{p : ℂ × ℝ | 0 < p.1.re}] (I * (δ : ℂ), η)) (𝓝 (muMinus cfg (I * (δ : ℂ)) η)) := by
  have hmem : (I * (δ : ℂ), η) ∈ {p : ℂ × ℝ | 0 ≤ p.1.re} := by simp
  have hsub : {p : ℂ × ℝ | 0 < p.1.re} ⊆ {p : ℂ × ℝ | 0 ≤ p.1.re} :=
    fun p hp ↦ le_of_lt (α := ℝ) hp
  have ht := ((continuousOn_charRoot cfg.v₁Neg cfg.magnetoAcousticSpeed).continuousWithinAt
    hmem).tendsto.mono_left (nhdsWithin_mono _ hsub)
  simpa only [← muMinus_def] using ht

/-- Positive degree-`1` homogeneity of `muPlus cfg` for `0 ≤ r`. -/
theorem muPlus_smul (cfg : RectilinearConfig) {r : ℝ} (hr : 0 ≤ r) (τ : ℂ) (η : ℝ) :
    muPlus cfg ((r : ℂ) * τ) (r * η) = (r : ℂ) * muPlus cfg τ η := by
  rw [muPlus_def, muPlus_def, charRoot_smul hr]

/-- Positive degree-`1` homogeneity of `muMinus cfg` for `0 ≤ r`. -/
theorem muMinus_smul (cfg : RectilinearConfig) {r : ℝ} (hr : 0 ≤ r) (τ : ℂ) (η : ℝ) :
    muMinus cfg ((r : ℂ) * τ) (r * η) = (r : ℂ) * muMinus cfg τ η := by
  rw [muMinus_def, muMinus_def, charRoot_smul hr]

/-- Evaluation `muPlus cfg τ 0 = τ / C̄_B` for `0 ≤ τ.re`. -/
theorem muPlus_eta_zero (cfg : RectilinearConfig) {τ : ℂ} (hτ : 0 ≤ τ.re) :
    muPlus cfg τ 0 = τ / (cfg.magnetoAcousticSpeed : ℂ) := by
  rw [muPlus_def]; exact charRoot_eta_zero cfg.magnetoAcousticSpeed_pos hτ

/-- Evaluation `muMinus cfg τ 0 = τ / C̄_B` for `0 ≤ τ.re`. -/
theorem muMinus_eta_zero (cfg : RectilinearConfig) {τ : ℂ} (hτ : 0 ≤ τ.re) :
    muMinus cfg τ 0 = τ / (cfg.magnetoAcousticSpeed : ℂ) := by
  rw [muMinus_def]; exact charRoot_eta_zero cfg.magnetoAcousticSpeed_pos hτ

/-- Boundary evaluation `muPlus cfg (i δ) 0 = i δ / C̄_B`. -/
@[simp]
theorem muPlus_imag_zero (cfg : RectilinearConfig) (δ : ℝ) :
    muPlus cfg (I * (δ : ℂ)) 0 = I * (δ : ℂ) / (cfg.magnetoAcousticSpeed : ℂ) :=
  muPlus_eta_zero cfg (by simp)

/-- Boundary evaluation `muMinus cfg (i δ) 0 = i δ / C̄_B`. -/
@[simp]
theorem muMinus_imag_zero (cfg : RectilinearConfig) (δ : ℝ) :
    muMinus cfg (I * (δ : ℂ)) 0 = I * (δ : ℂ) / (cfg.magnetoAcousticSpeed : ℂ) :=
  muMinus_eta_zero cfg (by simp)

/-- Positive real boundary formula for `muPlus cfg (i δ) η` in the elliptic zone (`0 < η`). -/
theorem muPlus_imag_elliptic (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hL : -cfg.v₁Pos / cfg.magnetoAcousticSpeed - 1 < δ / (cfg.magnetoAcousticSpeed * η))
    (hR : δ / (cfg.magnetoAcousticSpeed * η) < -cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1) :
    muPlus cfg (I * (δ : ℂ)) η =
      (Real.sqrt (-(δ + cfg.v₁Pos * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 + η ^ 2) : ℂ) := by
  rw [muPlus_def]; exact charRoot_imag_elliptic cfg.magnetoAcousticSpeed_pos hη hL hR

/-- Positive real boundary formula for `muMinus cfg (i δ) η` in the elliptic zone (`0 < η`). -/
theorem muMinus_imag_elliptic (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hL : -cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1 < δ / (cfg.magnetoAcousticSpeed * η))
    (hR : δ / (cfg.magnetoAcousticSpeed * η) < -cfg.v₁Neg / cfg.magnetoAcousticSpeed + 1) :
    muMinus cfg (I * (δ : ℂ)) η =
      (Real.sqrt (-(δ + cfg.v₁Neg * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 + η ^ 2) : ℂ) := by
  rw [muMinus_def]; exact charRoot_imag_elliptic cfg.magnetoAcousticSpeed_pos hη hL hR

/-- Vanishing boundary formula `muPlus cfg (i δ) η = 0` at glancing frequencies (`0 < η`). -/
theorem muPlus_imag_glancing (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hG : δ / (cfg.magnetoAcousticSpeed * η) = -(cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1) ∨
      δ / (cfg.magnetoAcousticSpeed * η) = -(cfg.v₁Pos / cfg.magnetoAcousticSpeed - 1)) :
    muPlus cfg (I * (δ : ℂ)) η = 0 := by
  rw [muPlus_def]; exact charRoot_imag_glancing cfg.magnetoAcousticSpeed_pos hη hG

/-- Vanishing boundary formula `muMinus cfg (i δ) η = 0` at glancing frequencies (`0 < η`). -/
theorem muMinus_imag_glancing (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hG : δ / (cfg.magnetoAcousticSpeed * η) = -(cfg.v₁Neg / cfg.magnetoAcousticSpeed + 1) ∨
      δ / (cfg.magnetoAcousticSpeed * η) = -(cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1)) :
    muMinus cfg (I * (δ : ℂ)) η = 0 := by
  rw [muMinus_def]; exact charRoot_imag_glancing cfg.magnetoAcousticSpeed_pos hη hG

/-- Lower hyperbolic imaginary boundary formula for `muPlus cfg (i δ) η` (`0 < η`). -/
theorem muPlus_imag_hyperbolic_neg (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hL : δ / (cfg.magnetoAcousticSpeed * η) < -cfg.v₁Pos / cfg.magnetoAcousticSpeed - 1) :
    muPlus cfg (I * (δ : ℂ)) η =
      -I * (Real.sqrt ((δ + cfg.v₁Pos * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - η ^ 2) : ℂ) := by
  rw [muPlus_def]; exact charRoot_imag_hyperbolic_neg cfg.magnetoAcousticSpeed_pos hη hL

/-- Lower hyperbolic imaginary boundary formula for `muMinus cfg (i δ) η` (`0 < η`). -/
theorem muMinus_imag_hyperbolic_neg (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hL : δ / (cfg.magnetoAcousticSpeed * η) < -cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1) :
    muMinus cfg (I * (δ : ℂ)) η =
      -I * (Real.sqrt ((δ + cfg.v₁Neg * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - η ^ 2) : ℂ) := by
  rw [muMinus_def]; exact charRoot_imag_hyperbolic_neg cfg.magnetoAcousticSpeed_pos hη hL

/-- Upper hyperbolic imaginary boundary formula for `muPlus cfg (i δ) η` (`0 < η`). -/
theorem muPlus_imag_hyperbolic_pos (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hR : -cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1 < δ / (cfg.magnetoAcousticSpeed * η)) :
    muPlus cfg (I * (δ : ℂ)) η =
      I * (Real.sqrt ((δ + cfg.v₁Pos * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - η ^ 2) : ℂ) := by
  rw [muPlus_def]; exact charRoot_imag_hyperbolic_pos cfg.magnetoAcousticSpeed_pos hη hR

/-- Upper hyperbolic imaginary boundary formula for `muMinus cfg (i δ) η` (`0 < η`). -/
theorem muMinus_imag_hyperbolic_pos (cfg : RectilinearConfig) {δ η : ℝ} (hη : 0 < η)
    (hR : -cfg.v₁Neg / cfg.magnetoAcousticSpeed + 1 < δ / (cfg.magnetoAcousticSpeed * η)) :
    muMinus cfg (I * (δ : ℂ)) η =
      I * (Real.sqrt ((δ + cfg.v₁Neg * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - η ^ 2) : ℂ) := by
  rw [muMinus_def]; exact charRoot_imag_hyperbolic_pos cfg.magnetoAcousticSpeed_pos hη hR

/-! ### 3. Front Symbol `rawFrontSymbol` and `frontSymbol` -/

/-- Unsimplified pseudo-differential front symbol
$\Sigma(\tau, \eta) = \tau^2 - (\dot{v}_1^+)^2 \eta^2 - 2 i \tau \eta \dot{v}_1^+
\frac{\mu^+ - \mu^-}{\mu^+ + \mu^-}$. -/
def rawFrontSymbol (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) : ℂ :=
  τ ^ 2 - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 -
    2 * I * τ * (η : ℂ) * (cfg.v₁Pos : ℂ) *
      ((muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η))

lemma rawFrontSymbol_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    rawFrontSymbol cfg τ η =
      τ ^ 2 - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2 -
        2 * I * τ * (η : ℂ) * (cfg.v₁Pos : ℂ) *
          ((muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) := by
  unfold rawFrontSymbol; rfl

/-- Globally well-defined front symbol
$\Sigma(\tau, \eta) = \bar{C}_B^2 (\mu^+(\tau, \eta) \mu^-(\tau, \eta) - \eta^2)$. -/
def frontSymbol (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) : ℂ :=
  (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η * muMinus cfg τ η - (η : ℂ) ^ 2)

lemma frontSymbol_def (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    frontSymbol cfg τ η =
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η * muMinus cfg τ η - (η : ℂ) ^ 2) := by
  unfold frontSymbol; rfl

theorem muPlus_sq_sub_muMinus_sq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muPlus cfg τ η ^ 2 - muMinus cfg τ η ^ 2 =
      4 * I * (cfg.v₁Pos : ℂ) * τ * (η : ℂ) / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [muPlus_sq, muMinus_sq, cfg.v₁Neg_eq_neg, Complex.ofReal_neg]
  field_simp [hC]
  ring

theorem muPlus_sq_add_muMinus_sq (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    muPlus cfg τ η ^ 2 + muMinus cfg τ η ^ 2 =
      2 * (τ ^ 2 - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2) / (cfg.magnetoAcousticSpeed : ℂ) ^ 2 +
        2 * (η : ℂ) ^ 2 := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [muPlus_sq, muMinus_sq, cfg.v₁Neg_eq_neg, Complex.ofReal_neg]
  field_simp [hC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Rationalized difference-over-sum identity for `(muPlus - muMinus) / (muPlus + muMinus)` when
`τ ≠ 0`, `η ≠ 0`, and `cfg.v₁Pos ≠ 0`. -/
theorem muPlus_sub_div_add_eq (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    (hτ : τ ≠ 0) (hη : η ≠ 0) (hv : cfg.v₁Pos ≠ 0) :
    (muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η) =
      2 * (τ ^ 2 - ((cfg.v₁Pos * η : ℝ) : ℂ) ^ 2 +
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * ((η : ℂ) ^ 2 - muPlus cfg τ η * muMinus cfg τ η)) /
        (4 * I * (cfg.v₁Pos : ℂ) * τ * (η : ℂ)) := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  have hden : 4 * I * (cfg.v₁Pos : ℂ) * τ * (η : ℂ) ≠ 0 := by
    have hvC : (cfg.v₁Pos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hvC) hτ) hηC
  have hdiff_sq : muPlus cfg τ η ^ 2 - muMinus cfg τ η ^ 2 ≠ 0 := by
    rw [muPlus_sq_sub_muMinus_sq]
    exact div_ne_zero hden (pow_ne_zero 2 hC)
  have hsum : muPlus cfg τ η + muMinus cfg τ η ≠ 0 := fun h0 ↦
    hdiff_sq (by rw [show muPlus cfg τ η ^ 2 - muMinus cfg τ η ^ 2 =
      (muPlus cfg τ η + muMinus cfg τ η) * (muPlus cfg τ η - muMinus cfg τ η) by ring, h0,
      zero_mul])
  have h4 : 4 * I * (cfg.v₁Pos : ℂ) * τ * (η : ℂ) =
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η ^ 2 - muMinus cfg τ η ^ 2) := by
    rw [muPlus_sq_sub_muMinus_sq]; field_simp [hC]
  have hadd := muPlus_sq_add_muMinus_sq cfg τ η
  have hadd' : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η ^ 2 + muMinus cfg τ η ^ 2) =
      2 * (τ ^ 2 - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2) +
        2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 := by
    rw [hadd]; field_simp [hC]
  rw [div_eq_div_iff hsum hden, h4]
  push_cast
  calc (muPlus cfg τ η - muMinus cfg τ η) *
        ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η ^ 2 - muMinus cfg τ η ^ 2))
      = (muPlus cfg τ η + muMinus cfg τ η) *
          ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η ^ 2 + muMinus cfg τ η ^ 2) -
            2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η * muMinus cfg τ η)) := by ring
    _ = 2 * (τ ^ 2 - ((cfg.v₁Pos : ℂ) * (η : ℂ)) ^ 2 +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * ((η : ℂ) ^ 2 - muPlus cfg τ η * muMinus cfg τ η)) *
          (muPlus cfg τ η + muMinus cfg τ η) := by rw [hadd']; ring

/-- Agreement `rawFrontSymbol cfg τ η = frontSymbol cfg τ η` wherever
`muPlus cfg τ η + muMinus cfg τ η ≠ 0`. -/
theorem rawFrontSymbol_eq_frontSymbol (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    (hsum : muPlus cfg τ η + muMinus cfg τ η ≠ 0) :
    rawFrontSymbol cfg τ η = frontSymbol cfg τ η := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  have h2 : 2 * I * τ * (η : ℂ) * (cfg.v₁Pos : ℂ) =
      ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 / 2) *
        (muPlus cfg τ η + muMinus cfg τ η) * (muPlus cfg τ η - muMinus cfg τ η) := by
    have h4 := muPlus_sq_sub_muMinus_sq cfg τ η
    have h4' : 4 * I * (cfg.v₁Pos : ℂ) * τ * (η : ℂ) =
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η ^ 2 - muMinus cfg τ η ^ 2) := by
      rw [h4]; field_simp [hC]
    calc 2 * I * τ * (η : ℂ) * (cfg.v₁Pos : ℂ)
        = (4 * I * (cfg.v₁Pos : ℂ) * τ * (η : ℂ)) / 2 := by ring
      _ = ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 / 2) *
            (muPlus cfg τ η + muMinus cfg τ η) * (muPlus cfg τ η - muMinus cfg τ η) := by
          rw [h4']; ring
  have hadd : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η ^ 2 + muMinus cfg τ η ^ 2) =
      2 * (τ ^ 2 - (cfg.v₁Pos : ℂ) ^ 2 * (η : ℂ) ^ 2) +
        2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (η : ℂ) ^ 2 := by
    rw [muPlus_sq_add_muMinus_sq]; field_simp [hC]
  rw [rawFrontSymbol_def, frontSymbol_def, h2]
  have hcancel : ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 / 2) *
      (muPlus cfg τ η + muMinus cfg τ η) * (muPlus cfg τ η - muMinus cfg τ η) *
      ((muPlus cfg τ η - muMinus cfg τ η) / (muPlus cfg τ η + muMinus cfg τ η)) =
      ((cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η ^ 2 + muMinus cfg τ η ^ 2) -
        2 * (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * (muPlus cfg τ η * muMinus cfg τ η)) / 2 := by
    field_simp [hsum]; ring
  rw [hcancel, hadd]; ring

/-- Nonvanishing of `muPlus cfg τ η + muMinus cfg τ η` whenever `0 < τ.re`. -/
theorem muPlus_add_muMinus_ne_zero_of_re_pos (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ)
    (hτ : 0 < τ.re) :
    muPlus cfg τ η + muMinus cfg τ η ≠ 0 := by
  intro h0
  have hre : 0 < (muPlus cfg τ η + muMinus cfg τ η).re := by
    rw [Complex.add_re]
    exact add_pos (re_muPlus_pos cfg η hτ) (re_muMinus_pos cfg η hτ)
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Agreement `rawFrontSymbol cfg τ η = frontSymbol cfg τ η` on the open right half-space
`0 < τ.re`. -/
theorem rawFrontSymbol_eq_frontSymbol_of_re_pos (cfg : RectilinearConfig) {τ : ℂ} (η : ℝ)
    (hτ : 0 < τ.re) :
    rawFrontSymbol cfg τ η = frontSymbol cfg τ η :=
  rawFrontSymbol_eq_frontSymbol cfg (muPlus_add_muMinus_ne_zero_of_re_pos cfg η hτ)

/-- Continuity of `frontSymbol cfg` on the frequency cone `Xi`. -/
theorem continuousOn_frontSymbol (cfg : RectilinearConfig) :
    ContinuousOn (fun p : ℂ × ℝ ↦ frontSymbol cfg p.1 p.2) Xi := by
  have hcont : ContinuousOn
      (fun p : ℂ × ℝ ↦ (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
        (muPlus cfg p.1 p.2 * muMinus cfg p.1 p.2 - (p.2 : ℂ) ^ 2)) Xi :=
    continuousOn_const.mul (((continuousOn_muPlus cfg).mul (continuousOn_muMinus cfg)).sub
      ((Complex.continuous_ofReal.comp continuous_snd).pow 2).continuousOn)
  exact hcont.congr fun p _ ↦ frontSymbol_def cfg p.1 p.2

/-- Evenness `frontSymbol cfg τ (-η) = frontSymbol cfg τ η` in the tangential wave number. -/
@[simp]
theorem frontSymbol_neg_eta (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ) :
    frontSymbol cfg τ (-η) = frontSymbol cfg τ η := by
  rw [frontSymbol_def, frontSymbol_def, muPlus_neg_eta, muMinus_neg_eta, Complex.ofReal_neg]
  ring

/-- Positive degree-`2` homogeneity of `frontSymbol cfg` for `0 ≤ r`. -/
theorem frontSymbol_smul (cfg : RectilinearConfig) {r : ℝ} (hr : 0 ≤ r) (τ : ℂ) (η : ℝ) :
    frontSymbol cfg ((r : ℂ) * τ) (r * η) = (r : ℂ) ^ 2 * frontSymbol cfg τ η := by
  rw [frontSymbol_def, frontSymbol_def, muPlus_smul cfg hr, muMinus_smul cfg hr,
    Complex.ofReal_mul]
  ring

/-- Evaluation `frontSymbol cfg τ 0 = τ ^ 2` for `0 ≤ τ.re`. -/
@[simp]
theorem frontSymbol_eta_zero (cfg : RectilinearConfig) {τ : ℂ} (hτ : 0 ≤ τ.re) :
    frontSymbol cfg τ 0 = τ ^ 2 := by
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [frontSymbol_def, muPlus_eta_zero cfg hτ, muMinus_eta_zero cfg hτ]
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  field_simp [hC]

/-- Vanishing `muPlus cfg 0 η + muMinus cfg 0 η = 0` at `τ = 0` when `C̄_B ≤ v₁⁺` (`η ≠ 0`). -/
theorem muPlus_add_muMinus_zero_eta (cfg : RectilinearConfig) {η : ℝ}
    (hv : cfg.magnetoAcousticSpeed ≤ cfg.v₁Pos) (hη : η ≠ 0) :
    muPlus cfg 0 η + muMinus cfg 0 η = 0 := by
  have hpos_case : ∀ {y : ℝ}, 0 < y → muPlus cfg 0 y + muMinus cfg 0 y = 0 := by
    intro y hy
    have h0 : (0 : ℂ) = I * ((0 : ℝ) : ℂ) := by simp
    conv_lhs => rw [h0]
    rcases eq_or_lt_of_le hv with heq | hlt
    · have hgP : (0 : ℝ) / (cfg.magnetoAcousticSpeed * y) =
          -(cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1) ∨
          (0 : ℝ) / (cfg.magnetoAcousticSpeed * y) =
          -(cfg.v₁Pos / cfg.magnetoAcousticSpeed - 1) := by
        right; rw [← heq, div_self cfg.magnetoAcousticSpeed_pos.ne']; simp
      have hgM : (0 : ℝ) / (cfg.magnetoAcousticSpeed * y) =
          -(cfg.v₁Neg / cfg.magnetoAcousticSpeed + 1) ∨
          (0 : ℝ) / (cfg.magnetoAcousticSpeed * y) =
          -(cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1) := by
        left; rw [cfg.v₁Neg_eq_neg, ← heq, neg_div, div_self cfg.magnetoAcousticSpeed_pos.ne']
        simp
      rw [muPlus_imag_glancing cfg hy hgP, muMinus_imag_glancing cfg hy hgM, add_zero]
    · have hC := cfg.magnetoAcousticSpeed_pos
      have hdiv_gt : 1 < cfg.v₁Pos / cfg.magnetoAcousticSpeed := (one_lt_div hC).mpr hlt
      have hP : -cfg.v₁Pos / cfg.magnetoAcousticSpeed + 1 <
          (0 : ℝ) / (cfg.magnetoAcousticSpeed * y) := by
        rw [zero_div, neg_div]; linarith
      have hM : (0 : ℝ) / (cfg.magnetoAcousticSpeed * y) <
          -cfg.v₁Neg / cfg.magnetoAcousticSpeed - 1 := by
        rw [zero_div, cfg.v₁Neg_eq_neg, neg_neg]; linarith
      rw [muPlus_imag_hyperbolic_pos cfg hy hP, muMinus_imag_hyperbolic_neg cfg hy hM,
        cfg.v₁Neg_eq_neg]
      simp only [zero_add]
      rw [show (-cfg.v₁Pos * y) ^ 2 = (cfg.v₁Pos * y) ^ 2 by ring]
      ring
  rcases lt_or_gt_of_ne hη with hneg | hpos
  · have hpos' : 0 < -η := neg_pos.mpr hneg
    have h := hpos_case hpos'
    rw [muPlus_neg_eta, muMinus_neg_eta, add_comm] at h
    exact h
  · exact hpos_case hpos

/-- Explicit value of `frontSymbol cfg 0 η` when `C̄_B ≤ v₁⁺`. -/
theorem frontSymbol_zero_eta (cfg : RectilinearConfig) {η : ℝ}
    (hv : cfg.magnetoAcousticSpeed ≤ cfg.v₁Pos) :
    frontSymbol cfg 0 η =
      (((cfg.v₁Pos ^ 2 - 2 * cfg.magnetoAcousticSpeed ^ 2) * η ^ 2 : ℝ) : ℂ) := by
  rcases eq_or_ne η 0 with rfl | hη
  · rw [frontSymbol_eta_zero cfg (by simp)]; simp
  · have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
    have hneg : muMinus cfg 0 η = -muPlus cfg 0 η :=
      eq_neg_of_add_eq_zero_right (muPlus_add_muMinus_zero_eta cfg hv hη)
    rw [frontSymbol_def, hneg, mul_neg, ← sq, muPlus_sq]
    push_cast
    field_simp [hC]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Removable-singularity limit of `rawFrontSymbol cfg` at `(0, η)` (`η ≠ 0`) within the cone locus
`{p ∈ Xi | muPlus cfg p.1 p.2 + muMinus cfg p.1 p.2 ≠ 0}` when `C̄_B ≤ v₁⁺`. -/
theorem tendsto_rawFrontSymbol_zero_eta (cfg : RectilinearConfig) {η : ℝ}
    (hv : cfg.magnetoAcousticSpeed ≤ cfg.v₁Pos) (hη : η ≠ 0) :
    Tendsto (fun p : ℂ × ℝ ↦ rawFrontSymbol cfg p.1 p.2)
      (𝓝[{p : ℂ × ℝ | p ∈ Xi ∧ muPlus cfg p.1 p.2 + muMinus cfg p.1 p.2 ≠ 0}] (0, η))
      (𝓝 (((cfg.v₁Pos ^ 2 - 2 * cfg.magnetoAcousticSpeed ^ 2) * η ^ 2 : ℝ) : ℂ)) := by
  have hmem : ((0 : ℂ), η) ∈ Xi := by
    rw [mem_Xi]; refine ⟨by simp, fun h ↦ hη (Prod.mk.inj h).2⟩
  have hsub : {p : ℂ × ℝ | p ∈ Xi ∧ muPlus cfg p.1 p.2 + muMinus cfg p.1 p.2 ≠ 0} ⊆ Xi :=
    fun _ hp ↦ hp.1
  have ht : Tendsto (fun p : ℂ × ℝ ↦ frontSymbol cfg p.1 p.2)
      (𝓝[{p : ℂ × ℝ | p ∈ Xi ∧ muPlus cfg p.1 p.2 + muMinus cfg p.1 p.2 ≠ 0}] (0, η))
      (𝓝 (frontSymbol cfg 0 η)) :=
    ((continuousOn_frontSymbol cfg).continuousWithinAt hmem).tendsto.mono_left
      (nhdsWithin_mono _ hsub)
  rw [frontSymbol_zero_eta cfg hv] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (rawFrontSymbol_eq_frontSymbol cfg hp.2).symm

/-- Imaginary-boundary limit of `rawFrontSymbol cfg (i δ) η'` as `(δ, η') → (0, η)` with `δ ≠ 0`
when `C̄_B ≤ v₁⁺` and `η ≠ 0`. -/
theorem tendsto_rawFrontSymbol_imag_zero_eta (cfg : RectilinearConfig) {η : ℝ}
    (hv : cfg.magnetoAcousticSpeed ≤ cfg.v₁Pos) (hη : η ≠ 0) :
    Tendsto (fun q : ℝ × ℝ ↦ rawFrontSymbol cfg (I * (q.1 : ℂ)) q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ≠ 0}] (0, η))
      (𝓝 (((cfg.v₁Pos ^ 2 - 2 * cfg.magnetoAcousticSpeed ^ 2) * η ^ 2 : ℝ) : ℂ)) := by
  have hv_pos : 0 < cfg.v₁Pos := lt_of_lt_of_le cfg.magnetoAcousticSpeed_pos hv
  have hC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  let emb : ℝ × ℝ → ℂ × ℝ := fun q ↦ (I * (q.1 : ℂ), q.2)
  have hemb_cont : Continuous emb := by unfold emb; fun_prop
  have hev_eta : ∀ᶠ q : ℝ × ℝ in 𝓝[{q : ℝ × ℝ | q.1 ≠ 0}] (0, η), q.2 ≠ 0 := by
    have hopen : IsOpen {q : ℝ × ℝ | q.2 ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_snd (X := ℝ) (Y := ℝ))
    exact nhdsWithin_le_nhds (hopen.mem_nhds hη)
  have ht_emb0 : Tendsto emb (𝓝[{q : ℝ × ℝ | q.1 ≠ 0}] (0, η)) (𝓝 ((0 : ℂ), η)) := by
    have hc := (hemb_cont.continuousAt (x := ((0 : ℝ), η))).tendsto
    have hemb0 : emb (0, η) = ((0 : ℂ), η) := by simp [emb]
    rw [hemb0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have ht_emb : Tendsto emb (𝓝[{q : ℝ × ℝ | q.1 ≠ 0}] (0, η))
      (𝓝[{p : ℂ × ℝ | p ∈ Xi ∧ muPlus cfg p.1 p.2 + muMinus cfg p.1 p.2 ≠ 0}] ((0 : ℂ), η)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨ht_emb0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hev_eta] with q hq1 hq2
    refine ⟨?_, ?_⟩
    · rw [mem_Xi]
      exact ⟨by simp [emb], fun h ↦ hq2 (Prod.mk.inj h).2⟩
    · intro hsum
      have hsq0 : muPlus cfg (I * (q.1 : ℂ)) q.2 ^ 2 -
          muMinus cfg (I * (q.1 : ℂ)) q.2 ^ 2 = 0 := by
        rw [sq_sub_sq, hsum, zero_mul]
      rw [muPlus_sq_sub_muMinus_sq] at hsq0
      have hnum0 := (div_eq_zero_iff.mp hsq0).resolve_right (pow_ne_zero 2 hC)
      have hne : 4 * I * (cfg.v₁Pos : ℂ) * (I * (q.1 : ℂ)) * (q.2 : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hv_pos.ne'))
          (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hq1)))
          (Complex.ofReal_ne_zero.mpr hq2)
      exact hne hnum0
  change Tendsto ((fun p : ℂ × ℝ ↦ rawFrontSymbol cfg p.1 p.2) ∘ emb) _ _
  exact (tendsto_rawFrontSymbol_zero_eta cfg hv hη).comp ht_emb

/-- Sharp characterization of equality `muPlus cfg τ η = muMinus cfg τ η` on `(τ, η) ∈ Xi`. -/
theorem muPlus_eq_muMinus_iff (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ} (hXi : (τ, η) ∈ Xi) :
    muPlus cfg τ η = muMinus cfg τ η ↔
      cfg.v₁Pos = 0 ∨ η = 0 ∨ (τ = 0 ∧ cfg.v₁Pos ^ 2 ≤ cfg.magnetoAcousticSpeed ^ 2) := by
  have hC := cfg.magnetoAcousticSpeed_pos
  have hCC : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  constructor
  · intro hEq
    by_cases hv : cfg.v₁Pos = 0
    · exact Or.inl hv
    · by_cases hη : η = 0
      · exact Or.inr (Or.inl hη)
      · right; right
        have hsq : muPlus cfg τ η ^ 2 - muMinus cfg τ η ^ 2 = 0 := by rw [hEq, sub_self]
        rw [muPlus_sq_sub_muMinus_sq] at hsq
        have hnum0 : 4 * I * (cfg.v₁Pos : ℂ) * τ * (η : ℂ) = 0 :=
          (div_eq_zero_iff.mp hsq).resolve_right (pow_ne_zero 2 hCC)
        have hτ0 : τ = 0 := by
          rcases mul_eq_zero.mp hnum0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with h3 | h4
            · exfalso
              exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) I_ne_zero)
                (Complex.ofReal_ne_zero.mpr hv) h3
            · exact h4
          · exfalso; exact Complex.ofReal_ne_zero.mpr hη h2
        refine ⟨hτ0, ?_⟩
        by_contra hgt
        push Not at hgt
        have habs_gt : cfg.magnetoAcousticSpeed < |cfg.v₁Pos| := by
          rw [← Real.sqrt_sq hC.le, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
        have hmul_gt : cfg.magnetoAcousticSpeed * |η| < |cfg.v₁Pos * η| := by
          rw [abs_mul]; exact mul_lt_mul_of_pos_right habs_gt (abs_pos.mpr hη)
        have hrad_pos : 0 < (cfg.v₁Pos * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - η ^ 2 := by
          have h1 : (cfg.magnetoAcousticSpeed * |η|) ^ 2 < |cfg.v₁Pos * η| ^ 2 :=
            pow_lt_pow_left₀ hmul_gt (mul_nonneg hC.le (abs_nonneg η)) two_ne_zero
          rw [mul_pow, sq_abs, sq_abs] at h1
          rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hC)]; linarith
        have hsqrt_ne : (Real.sqrt ((cfg.v₁Pos * η) ^ 2 / cfg.magnetoAcousticSpeed ^ 2 - η ^ 2) :
            ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrad_pos).ne'
        subst hτ0
        have h0 : (0 : ℂ) = I * ((0 : ℝ) : ℂ) := by simp
        rw [h0, muPlus_def, muMinus_def, cfg.v₁Neg_eq_neg, charRoot_imag_formula hC,
          charRoot_imag_formula hC] at hEq
        simp only [zero_add, neg_mul, abs_neg, not_lt.mpr hmul_gt.le, hmul_gt.ne', ↓reduceIte,
          even_two.neg_pow] at hEq
        rcases lt_or_gt_of_ne (mul_ne_zero hv hη) with hneg | hpos
        · simp only [not_le.mpr hneg, show (0 : ℝ) ≤ -(cfg.v₁Pos * η) by linarith,
            ↓reduceIte] at hEq
          exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hsqrt_ne
            (by linear_combination -hEq)
        · simp only [hpos.le, not_le.mpr (show -(cfg.v₁Pos * η) < 0 by linarith),
            ↓reduceIte] at hEq
          exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hsqrt_ne
            (by linear_combination hEq)
  · rintro (hv | rfl | ⟨rfl, hle⟩)
    · rw [muPlus_def, muMinus_def, cfg.v₁Neg_eq_neg, hv, neg_zero]
    · rw [muPlus_eta_zero cfg (mem_Xi.mp hXi).1, muMinus_eta_zero cfg (mem_Xi.mp hXi).1]
    · have habs_le : |cfg.v₁Pos| ≤ cfg.magnetoAcousticSpeed := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hC.le]; exact Real.sqrt_le_sqrt hle
      have hmul_le : |cfg.v₁Pos * η| ≤ cfg.magnetoAcousticSpeed * |η| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs_le (abs_nonneg η)
      have h0 : (0 : ℂ) = I * ((0 : ℝ) : ℂ) := by simp
      rw [h0, muPlus_def, muMinus_def, cfg.v₁Neg_eq_neg, charRoot_imag_formula hC,
        charRoot_imag_formula hC]
      simp only [zero_add, neg_mul, abs_neg, even_two.neg_pow]
      rcases lt_or_eq_of_le hmul_le with hlt | heq
      · simp only [hlt, ↓reduceIte]
      · simp only [heq, lt_irrefl, ↓reduceIte]

/-- Sharp characterization of equality `muPlus cfg τ η = muMinus cfg τ η` on `(τ, η) ∈ Xi` when
`cfg.v₁Pos ≠ 0`. -/
theorem muPlus_eq_muMinus_iff_of_v₁Pos_ne_zero (cfg : RectilinearConfig) {τ : ℂ} {η : ℝ}
    (hXi : (τ, η) ∈ Xi) (hv : cfg.v₁Pos ≠ 0) :
    muPlus cfg τ η = muMinus cfg τ η ↔
      η = 0 ∨ (τ = 0 ∧ cfg.v₁Pos ^ 2 ≤ cfg.magnetoAcousticSpeed ^ 2) := by
  rw [muPlus_eq_muMinus_iff cfg hXi]; exact or_iff_right hv

/-- Explicit polytropic sonic counterexample witnessing `muPlus cfg 0 1 = muMinus cfg 0 1` at the
sonic threshold `v₁⁺ = C̄_B = √2` where the strict inequality `v₁⁺ ^ 2 < C̄_B ^ 2` fails. -/
theorem sonic_counterexample_muPlus_eq_muMinus :
    ∃ cfg : RectilinearConfig,
      cfg.v₁Pos ≠ 0 ∧ ((0 : ℂ), (1 : ℝ)) ∈ Xi ∧
        muPlus cfg 0 1 = muMinus cfg 0 1 ∧
        ¬ ((1 : ℝ) = 0 ∨ ((0 : ℂ) = 0 ∧ cfg.v₁Pos ^ 2 < cfg.magnetoAcousticSpeed ^ 2)) := by
  let cfg := RectilinearConfig.ofPolytropic 1 1 (Real.sqrt 2) 1 1 le_rfl zero_lt_one rfl
  have hc1 : cfg.c ^ 2 = 1 := by
    change soundSpeed (fun r ↦ r ^ (1 : ℝ)) 1 ^ 2 = 1
    rw [soundSpeed_sq_eq_logSoundSpeedSq le_rfl zero_lt_one]; simp
  have hCsq : cfg.magnetoAcousticSpeed ^ 2 = 2 := by
    rw [cfg.magnetoAcousticSpeed_sq, RectilinearConfig.magnetoAcousticSpeedSq_def,
      RectilinearConfig.alfvenSpeedSq_def, hc1]
    simp [cfg]; norm_num
  have hvsq : cfg.v₁Pos ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hXi : ((0 : ℂ), (1 : ℝ)) ∈ Xi := by
    rw [mem_Xi]; exact ⟨by simp, fun h ↦ one_ne_zero (Prod.mk.inj h).2⟩
  have hv_ne : cfg.v₁Pos ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine ⟨cfg, hv_ne, hXi, (muPlus_eq_muMinus_iff_of_v₁Pos_ne_zero cfg hXi hv_ne).mpr
    (Or.inr ⟨rfl, by linarith⟩), ?_⟩
  rintro (h1 | ⟨_, hlt⟩)
  · exact one_ne_zero h1
  · linarith

end Papers.arxiv_2504_18303

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.AbsoluteContinuity
public import Papers.arxiv_2505_01300.FubiniDifferentiation

/-!
# Concrete Two-Dimensional Witnesses and Sharpness Examples

This module constructs explicit two-dimensional witnesses on the unit square `[0, 1]² ⊆ Fin 2 → ℝ`
demonstrating joint non-vacuity and sharpness of the main differentiation, decomposition, and
absolute continuity theorems:

1. **Bilinear product `Papers.arxiv_2505_01300.exBilin`** (`(x₀, x₁) ↦ x₀ * x₁`):
   jointly monotone increasing, globally differentiable in all quadrants with joint derivative `1`,
   jointly absolutely continuous on `[0, 1]²`, with `totalVariation = 1` and
   `∫ x in Icc exZero exOne, jointDeriv exBilin x = 1 = jointIncrement exBilin exZero exOne`,
   witnessing equality in the Lebesgue differentiation theorems and Fundamental Theorem of Calculus.
2. **Unit-corner step indicator `Papers.arxiv_2505_01300.exStep`** (`1` on `[1/2, ∞)²`, `0`
   elsewhere): jointly monotone increasing and of bounded variation with `totalVariation = 1` and
   `jointDeriv exStep x = 0` almost everywhere, yet not jointly absolutely continuous on `[0, 1]²`,
   witnessing strict inequality `0 < 1` in the Lebesgue differentiation theorems for jointly
   monotone and BV functions.
3. **BV non-monotone difference `Papers.arxiv_2505_01300.exDiff`** (`exBilin - 2 • exStep`):
   of Hardy-Krause bounded variation on `[0, 1]²` with `totalVariation = 3` and
   `∫ x in Icc exZero exOne, |jointDeriv exDiff x| = 1 < 3`, yet neither jointly monotone
   increasing nor jointly absolutely continuous, illustrating the Jordan decomposition theorem and
   the BV absolute continuity characterization.
4. **Geometric bilinear series `Papers.arxiv_2505_01300.exSeries`** (`i ↦ (1/2)^i • exBilin`):
   pointwise convergent series of jointly monotone functions on `[0, 1]²` whose joint derivative
   satisfies `jointDeriv (∑' i, exSeries i) x = ∑' i, jointDeriv (exSeries i) x = 2` everywhere,
   illustrating the Fubini differentiation theorem.

## Main declarations

* `Papers.arxiv_2505_01300.exZero`, `Papers.arxiv_2505_01300.exOne`.
* `Papers.arxiv_2505_01300.exBilin`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_exBilin`,
  `Papers.arxiv_2505_01300.hasJointDerivAt_exBilin`,
  `Papers.arxiv_2505_01300.hasQuadrantJointDerivAt_exBilin`,
  `Papers.arxiv_2505_01300.isJointAbsContinuousOn_exBilin`,
  `Papers.arxiv_2505_01300.totalVariation_exBilin`,
  `Papers.arxiv_2505_01300.integral_jointDeriv_exBilin`.
* `Papers.arxiv_2505_01300.exStep`, `Papers.arxiv_2505_01300.step1D`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_exStep`,
  `Papers.arxiv_2505_01300.isJointBVOn_exStep`,
  `Papers.arxiv_2505_01300.totalVariation_exStep`,
  `Papers.arxiv_2505_01300.hasJointDerivAt_exStep_of_ne`,
  `Papers.arxiv_2505_01300.ae_jointDeriv_exStep_zero`,
  `Papers.arxiv_2505_01300.integral_jointDeriv_exStep`,
  `Papers.arxiv_2505_01300.not_isJointAbsContinuousOn_exStep`.
* `Papers.arxiv_2505_01300.exDiff`, `Papers.arxiv_2505_01300.isJointBVOn_exDiff`,
  `Papers.arxiv_2505_01300.not_isJointMonotoneOn_exDiff`,
  `Papers.arxiv_2505_01300.totalVariation_exDiff`,
  `Papers.arxiv_2505_01300.integral_abs_jointDeriv_exDiff`,
  `Papers.arxiv_2505_01300.not_isJointAbsContinuousOn_exDiff`.
* `Papers.arxiv_2505_01300.exSeries`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_exSeries`,
  `Papers.arxiv_2505_01300.summable_exSeries`, `Papers.arxiv_2505_01300.tsum_exSeries`,
  `Papers.arxiv_2505_01300.jointDeriv_tsum_exSeries_eq`.

## Source correspondence

Illustrative 2D examples and sharpness checks for `main.tex`
(Theorems 1.1, 1.4, 1.5, 1.7, Proposition 1.2, and Corollaries 1.3, 1.6, 1.9).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2505_01300

section UnitSquareSetup

/-- Origin `0` in `Fin 2 → ℝ`. -/
def exZero : Fin 2 → ℝ := 0

/-- Diagonal corner `(1, 1)` in `Fin 2 → ℝ`. -/
def exOne : Fin 2 → ℝ := fun _ ↦ 1

/-- Lower corner `exZero` is coordinatewise at most `exOne`. -/
theorem exZero_le_exOne : exZero ≤ exOne := fun _ ↦ zero_le_one

private lemma volume_Icc_exZero_exOne : volume (Icc exZero exOne) = 1 := by
  rw [Real.volume_Icc_pi]
  simp [exZero, exOne]

private lemma volume_real_Icc_exZero_exOne : volume.real (Icc exZero exOne) = 1 := by
  rw [measureReal_def, volume_Icc_exZero_exOne, ENNReal.toReal_one]

private lemma jointIncrement_fin2_mul (p q : ℝ → ℝ) (u v : Fin 2 → ℝ) :
    jointIncrement (fun x : Fin 2 → ℝ ↦ p (x 0) * q (x 1)) u v =
      (p (v 0) - p (u 0)) * (q (v 1) - q (u 1)) := by
  rw [jointIncrement_succ, jointIncrement_fin_one, jointIncrement_fin_one]
  have hsnoc0 : ∀ (y : Fin 1 → ℝ) (c : ℝ), Fin.snoc (α := fun _ ↦ ℝ) y c 0 = y 0 := fun y c ↦
    Fin.snoc_castSucc (α := fun _ ↦ ℝ) c y (0 : Fin 1)
  have hsnoc1 : ∀ (y : Fin 1 → ℝ) (c : ℝ), Fin.snoc (α := fun _ ↦ ℝ) y c 1 = c := fun y c ↦
    Fin.snoc_last (α := fun _ ↦ ℝ) c y
  have hinit0 : ∀ w : Fin 2 → ℝ, Fin.init w 0 = w 0 := fun _ ↦ rfl
  have hlast1 : ∀ w : Fin 2 → ℝ, w (Fin.last 1) = w 1 := fun _ ↦ rfl
  simp only [hsnoc0, hsnoc1, hinit0, hlast1]
  ring

end UnitSquareSetup

section BilinearWitness

/-- Two-dimensional bilinear product `(x₀, x₁) ↦ x₀ * x₁`. -/
def exBilin (x : Fin 2 → ℝ) : ℝ := x 0 * x 1

theorem exBilin_def (x : Fin 2 → ℝ) : exBilin x = x 0 * x 1 := by
  rw [exBilin]

@[simp]
theorem jointIncrement_exBilin (u v : Fin 2 → ℝ) :
    jointIncrement exBilin u v = (v 0 - u 0) * (v 1 - u 1) := by
  have hfn : exBilin = fun x : Fin 2 → ℝ ↦ id (x 0) * id (x 1) := funext exBilin_def
  rw [hfn, jointIncrement_fin2_mul]
  rfl

/-- `exBilin` is jointly monotone increasing everywhere on `Fin 2 → ℝ`. -/
theorem isJointMonotoneOn_exBilin : IsJointMonotoneOn exBilin Set.univ := by
  rw [isJointMonotoneOn_iff]
  intro u v _ _ huv
  rw [jointIncrement_exBilin]
  exact mul_nonneg (sub_nonneg.mpr (huv 0)) (sub_nonneg.mpr (huv 1))

/-- `exBilin` has joint derivative `1` at every point `x : Fin 2 → ℝ`. -/
theorem hasJointDerivAt_exBilin (x : Fin 2 → ℝ) : HasJointDerivAt exBilin 1 x := by
  rw [hasJointDerivAt_iff]
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), jointIncrement exBilin x (x + fun _ ↦ h) / h ^ 2 = 1 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [jointIncrement_exBilin]
    simp only [Pi.add_apply, add_sub_cancel_left]
    rw [← sq, div_self (pow_ne_zero 2 hh.ne')]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- `exBilin` has quadrant joint derivative `1` in every quadrant `ε` at every point `x`. -/
theorem hasQuadrantJointDerivAt_exBilin (ε : Fin 2 → Bool) (x : Fin 2 → ℝ) :
    HasQuadrantJointDerivAt exBilin ε 1 x := by
  rw [hasQuadrantJointDerivAt_iff]
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      jointIncrement exBilin (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ 2 = 1 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [jointIncrement_exBilin]
    have h0 : quadrantUpper x ε h 0 - quadrantLower x ε h 0 = h := by
      cases hε : ε 0 <;> simp [hε]
    have h1 : quadrantUpper x ε h 1 - quadrantLower x ε h 1 = h := by
      cases hε : ε 1 <;> simp [hε]
    rw [h0, h1, ← sq, div_self (pow_ne_zero 2 hh.ne')]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- `jointDeriv exBilin x = 1` at every `x : Fin 2 → ℝ`. -/
theorem jointDeriv_exBilin (x : Fin 2 → ℝ) : jointDeriv exBilin x = 1 :=
  (hasJointDerivAt_exBilin x).jointDeriv_eq

/-- `quadrantJointDeriv exBilin ε x = 1` for every quadrant `ε` and every `x : Fin 2 → ℝ`. -/
theorem quadrantJointDeriv_exBilin (ε : Fin 2 → Bool) (x : Fin 2 → ℝ) :
    quadrantJointDeriv exBilin ε x = 1 :=
  (hasQuadrantJointDerivAt_exBilin ε x).quadrantJointDeriv_eq

/-- `exBilin` is of Hardy-Krause bounded variation on `[0, 1]²`. -/
theorem isJointBVOn_exBilin : IsJointBVOn exBilin exZero exOne :=
  (isJointMonotoneOn_exBilin.mono (subset_univ _)).isJointBVOn exZero_le_exOne Subset.rfl

/-- Total variation of `exBilin` on `[0, 1]²` equals `1`. -/
theorem totalVariation_exBilin : totalVariation exBilin exZero exOne = 1 := by
  rw [(isJointMonotoneOn_exBilin.mono (subset_univ _)).totalVariation_eq exZero_le_exOne Subset.rfl,
    jointIncrement_exBilin]
  simp [exZero, exOne]

/-- Integral of `jointDeriv exBilin` over `[0, 1]²` equals `1`. -/
theorem integral_jointDeriv_exBilin : ∫ x in Icc exZero exOne, jointDeriv exBilin x = 1 := by
  simp_rw [jointDeriv_exBilin, setIntegral_const, smul_eq_mul, mul_one,
    volume_real_Icc_exZero_exOne]

/-- `exBilin` is jointly absolutely continuous on `[0, 1]²`. -/
theorem isJointAbsContinuousOn_exBilin : IsJointAbsContinuousOn exBilin exZero exOne := by
  have hm : IsJointMonotoneOn exBilin (Icc exZero exOne) :=
    isJointMonotoneOn_exBilin.mono (subset_univ _)
  rw [hm.isJointAbsContinuousOn_iff_integral_jointDeriv_eq exZero_le_exOne,
    integral_jointDeriv_exBilin, jointIncrement_exBilin]
  simp [exZero, exOne]

end BilinearWitness

section StepWitness

/-- One-dimensional step indicator `1` on `[1/2, ∞)` and `0` elsewhere. -/
noncomputable def step1D (t : ℝ) : ℝ := if (1 / 2 : ℝ) ≤ t then 1 else 0

theorem step1D_def (t : ℝ) : step1D t = if (1 / 2 : ℝ) ≤ t then 1 else 0 := by
  rw [step1D]

private lemma step1D_eq_one {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : step1D t = 1 := by
  rw [step1D_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

private lemma step1D_eq_zero {t : ℝ} (ht : ¬(1 / 2 : ℝ) ≤ t) : step1D t = 0 := by
  rw [step1D_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)

private lemma step1D_mono : Monotone step1D := by
  intro a b hab
  by_cases ha : (1 / 2 : ℝ) ≤ a
  · rw [step1D_eq_one ha, step1D_eq_one (ha.trans hab)]
  · rw [step1D_eq_zero ha]
    by_cases hb : (1 / 2 : ℝ) ≤ b
    · rw [step1D_eq_one hb]; exact zero_le_one
    · rw [step1D_eq_zero hb]

/-- Unit-corner step indicator `1` on `[1/2, ∞)²` and `0` elsewhere. -/
noncomputable def exStep (x : Fin 2 → ℝ) : ℝ :=
  if (1 / 2 : ℝ) ≤ x 0 ∧ (1 / 2 : ℝ) ≤ x 1 then 1 else 0

/-- Factorized expression of `exStep x` as `step1D (x 0) * step1D (x 1)`. -/
theorem exStep_eq_mul (x : Fin 2 → ℝ) : exStep x = step1D (x 0) * step1D (x 1) := by
  by_cases h0 : (1 / 2 : ℝ) ≤ x 0 <;> by_cases h1 : (1 / 2 : ℝ) ≤ x 1
  · rw [exStep, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h0, h1⟩)),
      step1D_eq_one h0, step1D_eq_one h1, mul_one]
  · rw [exStep, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h.2)),
      step1D_eq_one h0, step1D_eq_zero h1, mul_zero]
  · rw [exStep, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h.1)),
      step1D_eq_zero h0, step1D_eq_one h1, zero_mul]
  · rw [exStep, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h.1)),
      step1D_eq_zero h0, step1D_eq_zero h1, zero_mul]

@[simp]
theorem jointIncrement_exStep (u v : Fin 2 → ℝ) :
    jointIncrement exStep u v = (step1D (v 0) - step1D (u 0)) * (step1D (v 1) - step1D (u 1)) := by
  have hfn : exStep = fun x : Fin 2 → ℝ ↦ step1D (x 0) * step1D (x 1) := funext exStep_eq_mul
  rw [hfn, jointIncrement_fin2_mul]

/-- `exStep` is jointly monotone increasing everywhere on `Fin 2 → ℝ`. -/
theorem isJointMonotoneOn_exStep : IsJointMonotoneOn exStep Set.univ := by
  rw [isJointMonotoneOn_iff]
  intro u v _ _ huv
  rw [jointIncrement_exStep]
  exact mul_nonneg (sub_nonneg.mpr (step1D_mono (huv 0)))
    (sub_nonneg.mpr (step1D_mono (huv 1)))

/-- `exStep` is of Hardy-Krause bounded variation on `[0, 1]²`. -/
theorem isJointBVOn_exStep : IsJointBVOn exStep exZero exOne :=
  (isJointMonotoneOn_exStep.mono (subset_univ _)).isJointBVOn exZero_le_exOne Subset.rfl

/-- Total variation of `exStep` on `[0, 1]²` equals `1`. -/
theorem totalVariation_exStep : totalVariation exStep exZero exOne = 1 := by
  rw [(isJointMonotoneOn_exStep.mono (subset_univ _)).totalVariation_eq exZero_le_exOne Subset.rfl,
    jointIncrement_exStep]
  have h0 : step1D (exZero 0) = 0 := step1D_eq_zero (by norm_num [exZero])
  have h0' : step1D (exZero 1) = 0 := step1D_eq_zero (by norm_num [exZero])
  have h1 : step1D (exOne 0) = 1 := step1D_eq_one (by norm_num [exOne])
  have h1' : step1D (exOne 1) = 1 := step1D_eq_one (by norm_num [exOne])
  rw [h0, h0', h1, h1']
  norm_num

private lemma step1D_add_sub_eventually_zero {t : ℝ} (ht : t ≠ 1 / 2) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), step1D (t + h) - step1D t = 0 := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hpos : 0 < 1 / 2 - t := sub_pos.mpr hlt
    filter_upwards [Ioo_mem_nhdsGT hpos] with h ⟨_, hh⟩
    rw [step1D_eq_zero (by linarith), step1D_eq_zero (by linarith), sub_self]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [step1D_eq_one (by linarith), step1D_eq_one (by linarith), sub_self]

/-- Away from `(1/2, 1/2)`, `exStep` has joint derivative `0`. -/
theorem hasJointDerivAt_exStep_of_ne {x : Fin 2 → ℝ} (hx : x ≠ fun _ ↦ (1 / 2 : ℝ)) :
    HasJointDerivAt exStep 0 x := by
  rw [hasJointDerivAt_iff]
  have hne : x 0 ≠ 1 / 2 ∨ x 1 ≠ 1 / 2 := by
    by_contra hall
    push Not at hall
    apply hx
    ext i
    fin_cases i <;> [exact hall.1; exact hall.2]
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), jointIncrement exStep x (x + fun _ ↦ h) / h ^ 2 = 0 := by
    rcases hne with hx0 | hx1
    · filter_upwards [step1D_add_sub_eventually_zero hx0] with h hh
      rw [jointIncrement_exStep]
      simp only [Pi.add_apply, hh, zero_mul, zero_div]
    · filter_upwards [step1D_add_sub_eventually_zero hx1] with h hh
      rw [jointIncrement_exStep]
      simp only [Pi.add_apply, hh, mul_zero, zero_div]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Almost everywhere on `Fin 2 → ℝ`, `jointDeriv exStep x = 0`. -/
theorem ae_jointDeriv_exStep_zero : ∀ᵐ x ∂volume, jointDeriv exStep x = 0 := by
  have hae : ∀ᵐ x ∂volume, x ≠ fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    rw [ae_iff]
    have hset : {x : Fin 2 → ℝ | ¬x ≠ fun _ ↦ (1 / 2 : ℝ)} =
        {(fun _ : Fin 2 ↦ (1 / 2 : ℝ))} := by
      ext x; simp
    rw [hset]
    exact measure_singleton _
  filter_upwards [hae] with x hne
  exact (hasJointDerivAt_exStep_of_ne hne).jointDeriv_eq

/-- Integral of `jointDeriv exStep` over `[0, 1]²` equals `0`. -/
theorem integral_jointDeriv_exStep : ∫ x in Icc exZero exOne, jointDeriv exStep x = 0 := by
  have hae : ∀ᵐ x ∂(volume.restrict (Icc exZero exOne)), jointDeriv exStep x = 0 :=
    ae_restrict_of_ae ae_jointDeriv_exStep_zero
  rw [integral_congr_ae hae, integral_zero]

/-- `exStep` fails joint absolute continuity on `[0, 1]²` (`0 < 1` gap in the Lebesgue
differentiation bound). -/
theorem not_isJointAbsContinuousOn_exStep : ¬IsJointAbsContinuousOn exStep exZero exOne := by
  intro hac
  have hm : IsJointMonotoneOn exStep (Icc exZero exOne) :=
    isJointMonotoneOn_exStep.mono (subset_univ _)
  have heq := (hm.isJointAbsContinuousOn_iff_integral_jointDeriv_eq exZero_le_exOne).mp hac
  rw [integral_jointDeriv_exStep, jointIncrement_exStep] at heq
  have h0 : step1D (exZero 0) = 0 := step1D_eq_zero (by norm_num [exZero])
  have h0' : step1D (exZero 1) = 0 := step1D_eq_zero (by norm_num [exZero])
  have h1 : step1D (exOne 0) = 1 := step1D_eq_one (by norm_num [exOne])
  have h1' : step1D (exOne 1) = 1 := step1D_eq_one (by norm_num [exOne])
  rw [h0, h0', h1, h1'] at heq
  norm_num at heq

end StepWitness

section DifferenceWitness

/-- Non-monotone function of bounded variation `exBilin - 2 • exStep`. -/
noncomputable def exDiff (x : Fin 2 → ℝ) : ℝ := exBilin x - 2 * exStep x

/-- Representation of `exDiff` as the function difference `exBilin - (2 : ℝ) • exStep`. -/
theorem exDiff_eq_sub : exDiff = exBilin - (2 : ℝ) • exStep := by
  ext x
  simp [exDiff]

/-- `exDiff` is of Hardy-Krause bounded variation on `[0, 1]²`. -/
theorem isJointBVOn_exDiff : IsJointBVOn exDiff exZero exOne := by
  rw [exDiff_eq_sub]
  exact isJointBVOn_exBilin.sub (isJointBVOn_exStep.smul 2)

/-- `exDiff` is not jointly monotone increasing on `[0, 1]²`. -/
theorem not_isJointMonotoneOn_exDiff : ¬IsJointMonotoneOn exDiff (Icc exZero exOne) := by
  intro hm
  have hinc := hm.nonneg (left_mem_Icc.mpr exZero_le_exOne) (right_mem_Icc.mpr exZero_le_exOne)
    exZero_le_exOne
  rw [exDiff_eq_sub, jointIncrement_sub, jointIncrement_smul, jointIncrement_exBilin,
    jointIncrement_exStep] at hinc
  have h0 : step1D (exZero 0) = 0 := step1D_eq_zero (by norm_num [exZero])
  have h0' : step1D (exZero 1) = 0 := step1D_eq_zero (by norm_num [exZero])
  have h1 : step1D (exOne 0) = 1 := step1D_eq_one (by norm_num [exOne])
  have h1' : step1D (exOne 1) = 1 := step1D_eq_one (by norm_num [exOne])
  rw [h0, h0', h1, h1'] at hinc
  simp only [exZero, exOne, Pi.zero_apply, sub_zero, mul_one] at hinc
  norm_num at hinc

/-- Away from `(1/2, 1/2)`, `exDiff` has joint derivative `1`. -/
theorem hasJointDerivAt_exDiff_of_ne {x : Fin 2 → ℝ} (hx : x ≠ fun _ ↦ (1 / 2 : ℝ)) :
    HasJointDerivAt exDiff 1 x := by
  rw [exDiff_eq_sub]
  have h := (hasJointDerivAt_exBilin x).sub ((hasJointDerivAt_exStep_of_ne hx).smul 2)
  rwa [mul_zero, sub_zero] at h

/-- Almost everywhere on `Fin 2 → ℝ`, `jointDeriv exDiff x = 1`. -/
theorem ae_jointDeriv_exDiff_one : ∀ᵐ x ∂volume, jointDeriv exDiff x = 1 := by
  have hae : ∀ᵐ x ∂volume, x ≠ fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    rw [ae_iff]
    have hset : {x : Fin 2 → ℝ | ¬x ≠ fun _ ↦ (1 / 2 : ℝ)} =
        {(fun _ : Fin 2 ↦ (1 / 2 : ℝ))} := by
      ext x; simp
    rw [hset]
    exact measure_singleton _
  filter_upwards [hae] with x hne
  exact (hasJointDerivAt_exDiff_of_ne hne).jointDeriv_eq

/-- Integral of `|jointDeriv exDiff|` over `[0, 1]²` equals `1`. -/
theorem integral_abs_jointDeriv_exDiff :
    ∫ x in Icc exZero exOne, |jointDeriv exDiff x| = 1 := by
  have hae : ∀ᵐ x ∂(volume.restrict (Icc exZero exOne)), |jointDeriv exDiff x| = 1 := by
    filter_upwards [ae_restrict_of_ae ae_jointDeriv_exDiff_one] with x hx
    rw [hx, abs_one]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
    volume_real_Icc_exZero_exOne]

/-- Total variation of `exDiff` on `[0, 1]²` equals `3`. -/
theorem totalVariation_exDiff : totalVariation exDiff exZero exOne = 3 := by
  refine le_antisymm ?_ ?_
  · have hub : totalVariation exDiff exZero exOne ≤
        totalVariation exBilin exZero exOne + totalVariation ((2 : ℝ) • exStep) exZero exOne := by
      rw [exDiff_eq_sub]
      exact totalVariation_sub_le isJointBVOn_exBilin (isJointBVOn_exStep.smul 2)
    rw [totalVariation_smul, totalVariation_exBilin, totalVariation_exStep] at hub
    norm_num at hub
    exact hub
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let η : ℝ := min (ε / 2) (1 / 4)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hη_lt : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hη_half : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let x : Fin 2 → Fin 4 → ℝ := fun _ j ↦
      match j with
      | 0 => 0
      | 1 => 1 / 2 - η
      | 2 => 1 / 2
      | 3 => 1
    have hx_mono : ∀ i : Fin 2, StrictMono (x i) := by
      intro i j₁ j₂ hj
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all [x] <;> linarith
    have hx0 : ∀ i : Fin 2, x i 0 = exZero i := fun _ ↦ rfl
    have hx3 : ∀ i : Fin 2, x i (Fin.last 3) = exOne i := fun _ ↦ rfl
    have hle_grid :
        (∑ k : Fin 2 → Fin 3,
            ENNReal.ofReal
              |jointIncrement exDiff (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) ≤
          eTotalVariation exDiff exZero exOne := by
      rw [eTotalVariation_def]
      exact le_iSup₂_of_le 3 (by decide) <| le_iSup_of_le x <| le_iSup_of_le hx_mono <|
        le_iSup_of_le hx0 <| le_iSup_of_le hx3 le_rfl
    have hcell_mid :
        let kMid : Fin 2 → Fin 3 := fun _ ↦ 1
        |jointIncrement exDiff (fun i ↦ x i (kMid i).castSucc) (fun i ↦ x i (kMid i).succ)| =
          2 - η ^ 2 := by
      intro kMid
      rw [exDiff_eq_sub, jointIncrement_sub, jointIncrement_smul, jointIncrement_exBilin,
        jointIncrement_exStep]
      have hlo0 : x 0 (kMid 0).castSucc = 1 / 2 - η := rfl
      have hlo1 : x 1 (kMid 1).castSucc = 1 / 2 - η := rfl
      have hhi0 : x 0 (kMid 0).succ = 1 / 2 := rfl
      have hhi1 : x 1 (kMid 1).succ = 1 / 2 := rfl
      have hs0 : step1D (x 0 (kMid 0).castSucc) = 0 := hlo0 ▸ step1D_eq_zero (by linarith)
      have ht0 : step1D (x 0 (kMid 0).succ) = 1 := hhi0 ▸ step1D_eq_one le_rfl
      rw [hs0, ht0, sub_zero, mul_one, hlo0, hhi0]
      have hsq : (1 / 2 - (1 / 2 - η)) * (1 / 2 - (1 / 2 - η)) = η ^ 2 := by ring
      rw [hsq]
      have hneg : η ^ 2 - 2 * 1 ≤ 0 := by nlinarith
      rw [abs_of_nonpos hneg]
      ring
    have hcell_other : ∀ k : Fin 2 → Fin 3, k ≠ (fun _ ↦ 1) →
        |jointIncrement exDiff (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)| =
          jointIncrement exBilin (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ) := by
      intro k hk
      have hstep0 :
          jointIncrement exStep (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ) = 0 := by
        rw [jointIncrement_exStep]
        have hcoord : ∃ i : Fin 2, k i ≠ 1 := by
          by_contra hall
          push Not at hall
          exact hk (funext hall)
        rcases hcoord with ⟨i, hi⟩
        have hdiff0 : ∀ r : Fin 3, r ≠ 1 →
            step1D (x i r.succ) - step1D (x i r.castSucc) = 0 := by
          intro r hr
          fin_cases r
          · change step1D (1 / 2 - η) - step1D 0 = 0
            rw [step1D_eq_zero (by linarith), step1D_eq_zero (by norm_num), sub_self]
          · exact False.elim (hr rfl)
          · change step1D 1 - step1D (1 / 2) = 0
            rw [step1D_eq_one (by norm_num), step1D_eq_one le_rfl, sub_self]
        fin_cases i
        · rw [hdiff0 (k 0) hi, zero_mul]
        · rw [hdiff0 (k 1) hi, mul_zero]
      rw [exDiff_eq_sub, jointIncrement_sub, jointIncrement_smul, hstep0, mul_zero, sub_zero]
      exact abs_of_nonneg (isJointMonotoneOn_exBilin.nonneg (mem_univ _) (mem_univ _)
        (fun i ↦ (hx_mono i).monotone (k i).castSucc_lt_succ.le))
    have hbilin_sum :
        (∑ k : Fin 2 → Fin 3,
            jointIncrement exBilin (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)) =
          1 := by
      rw [← jointIncrement_eq_sum_grid exBilin x]
      simp [x, jointIncrement_exBilin]
    have hbilin_mid :
        jointIncrement exBilin (fun i ↦ x i ((1 : Fin 3)).castSucc)
          (fun i ↦ x i ((1 : Fin 3)).succ) = η ^ 2 := by
      rw [jointIncrement_exBilin]
      have hlo : ∀ i : Fin 2, x i (1 : Fin 3).castSucc = 1 / 2 - η := fun _ ↦ rfl
      have hhi : ∀ i : Fin 2, x i (1 : Fin 3).succ = 1 / 2 := fun _ ↦ rfl
      simp only [hlo, hhi]
      ring
    have hsum_val :
        (∑ k : Fin 2 → Fin 3,
            |jointIncrement exDiff (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) =
          3 - 2 * η ^ 2 := by
      let kMid : Fin 2 → Fin 3 := fun _ ↦ 1
      have hsplit_diff :=
        Finset.add_sum_erase Finset.univ
          (fun k : Fin 2 → Fin 3 ↦
            |jointIncrement exDiff (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|)
          (Finset.mem_univ kMid)
      have hsplit_bilin :=
        Finset.add_sum_erase Finset.univ
          (fun k : Fin 2 → Fin 3 ↦
            jointIncrement exBilin (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ))
          (Finset.mem_univ kMid)
      have herase :
          (∑ k ∈ Finset.univ.erase kMid,
              |jointIncrement exDiff (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) =
            ∑ k ∈ Finset.univ.erase kMid,
              jointIncrement exBilin (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact hcell_other k (Finset.mem_erase.mp hk).1
      have hmid_val :
          |jointIncrement exDiff (fun i ↦ x i (kMid i).castSucc) (fun i ↦ x i (kMid i).succ)| =
            2 - η ^ 2 := hcell_mid
      rw [← hsplit_diff, herase, hmid_val]
      have herase_bilin :
          (∑ k ∈ Finset.univ.erase kMid,
              jointIncrement exBilin (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)) =
            1 - η ^ 2 := by
        linarith [hsplit_bilin, hbilin_sum, hbilin_mid]
      linarith
    have hle_real : 3 - 2 * η ^ 2 ≤ totalVariation exDiff exZero exOne := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, hsum_val] at hle_grid
      rw [totalVariation_def]
      exact (ENNReal.ofReal_le_iff_le_toReal isJointBVOn_exDiff.eTotalVariation_ne_top).mp
        hle_grid
    have hstrict : 3 < 3 - 2 * η ^ 2 + ε := by nlinarith
    linarith

/-- `exDiff` fails joint absolute continuity on `[0, 1]²` (`1 < 3` gap in the BV bound). -/
theorem not_isJointAbsContinuousOn_exDiff : ¬IsJointAbsContinuousOn exDiff exZero exOne := by
  intro hac
  have heq :=
    isJointBVOn_exDiff.isJointAbsContinuousOn_iff_integral_abs_jointDeriv_eq.mp hac
  rw [integral_abs_jointDeriv_exDiff, totalVariation_exDiff] at heq
  norm_num at heq

end DifferenceWitness

section SeriesWitness

/-- Geometric bilinear series `(i, x) ↦ (1 / 2) ^ i * exBilin x`. -/
noncomputable def exSeries (i : ℕ) (x : Fin 2 → ℝ) : ℝ := (1 / 2 : ℝ) ^ i * exBilin x

theorem exSeries_def (i : ℕ) (x : Fin 2 → ℝ) :
    exSeries i x = (1 / 2 : ℝ) ^ i * exBilin x := by
  rw [exSeries]

/-- Every term `exSeries i` is jointly monotone increasing on `[0, 1]²`. -/
theorem isJointMonotoneOn_exSeries (i : ℕ) :
    IsJointMonotoneOn (exSeries i) (Icc exZero exOne) := by
  have hfn : exSeries i = ((1 / 2 : ℝ) ^ i) • exBilin := by
    ext x; simp [exSeries_def]
  rw [hfn]
  exact (isJointMonotoneOn_exBilin.mono (subset_univ _)).smul_nonneg (by positivity)

/-- `exSeries · x` is summable at every `x : Fin 2 → ℝ`. -/
theorem summable_exSeries (x : Fin 2 → ℝ) : Summable (fun i ↦ exSeries i x) := by
  simp_rw [exSeries_def]
  exact summable_geometric_two.mul_right (exBilin x)

/-- Exact closed form `∑' i, exSeries i x = 2 * exBilin x`. -/
theorem tsum_exSeries (x : Fin 2 → ℝ) : (∑' i, exSeries i x) = 2 * exBilin x := by
  simp_rw [exSeries_def]
  rw [tsum_mul_right, tsum_geometric_two]

/-- Each term `exSeries i` has joint derivative `(1 / 2) ^ i` everywhere. -/
theorem hasJointDerivAt_exSeries (i : ℕ) (x : Fin 2 → ℝ) :
    HasJointDerivAt (exSeries i) ((1 / 2 : ℝ) ^ i) x := by
  have hfn : exSeries i = ((1 / 2 : ℝ) ^ i) • exBilin := by
    ext y; simp [exSeries_def]
  rw [hfn]
  have h := (hasJointDerivAt_exBilin x).smul ((1 / 2 : ℝ) ^ i)
  rwa [mul_one] at h

/-- `jointDeriv (exSeries i) x = (1 / 2) ^ i` everywhere. -/
theorem jointDeriv_exSeries (i : ℕ) (x : Fin 2 → ℝ) :
    jointDeriv (exSeries i) x = (1 / 2 : ℝ) ^ i :=
  (hasJointDerivAt_exSeries i x).jointDeriv_eq

/-- Term-by-term joint differentiation holds everywhere for `exSeries`. -/
theorem jointDeriv_tsum_exSeries_eq (x : Fin 2 → ℝ) :
    jointDeriv (fun y ↦ ∑' i, exSeries i y) x = ∑' i, jointDeriv (exSeries i) x := by
  have hfn : (fun y ↦ ∑' i, exSeries i y) = (2 : ℝ) • exBilin := by
    ext y; rw [tsum_exSeries]; rfl
  rw [hfn, jointDeriv_smul, jointDeriv_exBilin, mul_one]
  simp_rw [jointDeriv_exSeries]
  exact tsum_geometric_two.symm

/-- Almost-everywhere Fubini differentiation witness on `[0, 1]²` for `exSeries`. -/
theorem ae_jointDeriv_tsum_exSeries :
    ∀ᵐ x ∂(volume.restrict (Icc exZero exOne)),
      Summable (fun i ↦ jointDeriv (exSeries i) x) ∧
        HasJointDerivAt (fun y ↦ ∑' i, exSeries i y) (∑' i, jointDeriv (exSeries i) x) x ∧
        jointDeriv (fun y ↦ ∑' i, exSeries i y) x = ∑' i, jointDeriv (exSeries i) x :=
  IsJointMonotoneOn.ae_jointDeriv_tsum isJointMonotoneOn_exSeries fun x _ ↦ summable_exSeries x

end SeriesWitness

end Papers.arxiv_2505_01300

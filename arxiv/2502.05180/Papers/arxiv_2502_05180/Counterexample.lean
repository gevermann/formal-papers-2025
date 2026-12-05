module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani,
   "On a conjecture with implications for multicriteria decision making" (cataloged on arXiv as
   "Proof of Soland's conjecture on the efficient solutions to a multicriteria optimization
   problem"), arXiv:2502.05180, https://arxiv.org/abs/2502.05180.
   Original paper copyright (c) Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2502_05180.Basic
public import Papers.arxiv_2502_05180.ConvexKKT

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sections 2 & 3: Mifrani's Counterexample and Soland's Conjecture

This module formalizes Sections 2 and 3 of Anas Mifrani,
"On a conjecture with implications for multicriteria decision making" (`arXiv:2502.05180`),
providing an explicit counterexample to Soland's conjecture and its strengthened concave version:

- **Mifrani's bicriteria problem**: feasible set `mifraniFeasible = Set.Ici 0`, objective
  `mifraniObj x = ![x ^ 2, -x ^ 3]`, constraint functions `mifraniG1 y = -y 0` and
  `mifraniH1 y = y 1 + (max (y 0) 0) ^ (3 / 2 : ℝ)`, nonlinear program `mifraniProgram v`,
  and exact criterion-space characterizations `criterionSpace_mifrani_eq` and
  `criterionSpace_mifrani_eq_rpow`.
- **Efficiency and improper efficiency**: every `x₀ ∈ mifraniFeasible` is efficient
  (`forall_mem_mifraniFeasible_isEfficientMax`), `0` lies in `efficientSet`
  (`zero_mem_efficientSet_mifrani`), yet `0` has unbounded trade-off ratios `1 / x`
  (`mifrani_tradeoff_ratio`) and is not properly efficient
  (`zero_not_isProperlyEfficientMax_mifrani`, `zero_not_mem_properlyEfficientSet_mifrani`).
- **Regularity, gradients, and LICQ at `(0, 0)`**: `C^1` regularity (`contDiff_mifraniG1`,
  `contDiff_mifraniH1`), explicit gradients `(-1, 0)` and `(0, 1)` at `0`
  (`hasGradientAt_mifraniG1_zero`, `gradient_mifraniG1_zero`, `hasGradientAt_mifraniH1_zero`,
  `gradient_mifraniH1_zero`), and LICQ (`linearIndependent_gradients_mifrani_zero`,
  `hasLICQ_mifraniProgram_zero`).
- **Refutations of Soland's conjecture (Sections 2 & 3)**: nonexistence of any strictly increasing
  concave maximizer (`no_strictMono_concaveOn_isMaxOn_mifrani`) or continuous strictly increasing
  strictly concave unique maximizer
  (`no_continuous_strictMono_strictConcaveOn_isUniqueMaxOn_mifrani`), and existential refutations
  for every dimension `p ≥ 2` on both `EuclideanSpace ℝ (Fin p)`
  (`soland_conjecture_counterexample`, `soland_conjecture_strengthened`) and `Fin p → ℝ`
  (`soland_conjecture_counterexample_pi`, `soland_conjecture_strengthened_pi`).

## Main declarations

- `Multiobjective.mifraniFeasible`, `Multiobjective.mifraniObj`, `Multiobjective.mifraniG1`,
  `Multiobjective.mifraniH1`, `Multiobjective.mifraniProgram`.
- `Multiobjective.criterionSpace_mifrani_eq`, `Multiobjective.criterionSpace_mifrani_eq_rpow`.
- `Multiobjective.forall_mem_mifraniFeasible_isEfficientMax`,
  `Multiobjective.zero_not_isProperlyEfficientMax_mifrani`.
- `Multiobjective.contDiff_mifraniG1`, `Multiobjective.contDiff_mifraniH1`,
  `Multiobjective.hasLICQ_mifraniProgram_zero`.
- `Multiobjective.no_strictMono_concaveOn_isMaxOn_mifrani`,
  `Multiobjective.no_continuous_strictMono_strictConcaveOn_isUniqueMaxOn_mifrani`.
- `Multiobjective.soland_conjecture_counterexample`,
  `Multiobjective.soland_conjecture_strengthened`,
  `Multiobjective.soland_conjecture_counterexample_pi`,
  `Multiobjective.soland_conjecture_strengthened_pi`.

## Source correspondence

Anchored to `main.tex` Sections 2 & 3:

- `main.tex`, line 169 ($X$, $f_1$, $f_2$, $g_1$, $h_1$, $Y$): `mifraniFeasible`,
  `mifraniFeasible_def`, `mem_mifraniFeasible_iff`, `mifraniObj`, `mifraniObj_def`,
  `mifraniObj_apply`, `mifraniG1`, `mifraniG1_def`, `mifraniG1_apply`, `mifraniH1`,
  `mifraniH1_def`, `mifraniH1_apply`, `mifraniH1_eq_of_nonneg`, `mifraniProgram`,
  `mifraniProgram_def`, `mifraniProgram_obj`, `mifraniProgram_eqCon`, `mifraniProgram_ineqCon`,
  `criterionSpace_mifrani_eq`, `criterionSpace_mifrani_eq_rpow`.
- `main.tex`, lines 171–172 ($X_E$, $x^\circ \notin X_{PRE}$, trade-off $1/x$):
  `forall_mem_mifraniFeasible_isEfficientMax`, `mifraniFeasible_subset_efficientSet`,
  `zero_mem_efficientSet_mifrani`, `mifrani_tradeoff_ratio`,
  `zero_not_isProperlyEfficientMax_mifrani`, `zero_not_mem_properlyEfficientSet_mifrani`.
- `main.tex`, lines 180–189 (`\label{gradient_g1}`, LICQ):
  `contDiff_mifraniG1`, `hasGradientAt_mifraniG1_zero`, `gradient_mifraniG1_zero`,
  `contDiff_mifraniH1`, `hasGradientAt_mifraniH1_zero`, `gradient_mifraniH1_zero`,
  `linearIndependent_gradients_mifrani_zero`, `hasLICQ_mifraniProgram_zero`.
- `main.tex`, lines 174–196 (`\label{kkt}`–`\label{cond3}`, Section 2 refutation):
  `no_continuous_strictMono_strictConcaveOn_isUniqueMaxOn_mifrani`,
  `soland_conjecture_counterexample`, `soland_conjecture_counterexample_pi`.
- `main.tex`, lines 201–202 (Section 3 strengthened refutation):
  `no_strictMono_concaveOn_isMaxOn_mifrani`, `soland_conjecture_strengthened`,
  `soland_conjecture_strengthened_pi`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace

namespace Multiobjective

/-! ### Mifrani's bicriteria counterexample and criterion space -/

section CounterexampleDefs

/-- Feasible decision set `X = [0, ∞)` of Mifrani's counterexample. -/
def mifraniFeasible : Set ℝ := Set.Ici (0 : ℝ)

/-- Definitional equality for `Multiobjective.mifraniFeasible`. -/
theorem mifraniFeasible_def : mifraniFeasible = Set.Ici (0 : ℝ) := rfl

/-- Membership characterization for `Multiobjective.mifraniFeasible`. -/
@[simp, grind =]
theorem mem_mifraniFeasible_iff {x : ℝ} : x ∈ mifraniFeasible ↔ 0 ≤ x := Iff.rfl

/-- Bicriteria objective map `f(x) = (x ^ 2, -x ^ 3)` of Mifrani's counterexample. -/
def mifraniObj (x : ℝ) : Fin 2 → ℝ := ![x ^ 2, -x ^ 3]

/-- Definitional equality for `Multiobjective.mifraniObj`. -/
theorem mifraniObj_def : mifraniObj = fun x : ℝ ↦ ![x ^ 2, -x ^ 3] := rfl

/-- Evaluation formula for `Multiobjective.mifraniObj`. -/
@[simp, grind =]
theorem mifraniObj_apply (x : ℝ) : mifraniObj x = ![x ^ 2, -x ^ 3] := rfl

/-- Inequality constraint function `g₁(y) = -y₀` defining the criterion space `g₁(y) ≤ 0`. -/
def mifraniG1 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := -y 0

/-- Definitional equality for `Multiobjective.mifraniG1`. -/
theorem mifraniG1_def : mifraniG1 = fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 0 := rfl

/-- Evaluation formula for `Multiobjective.mifraniG1`. -/
@[simp, grind =]
theorem mifraniG1_apply (y : EuclideanSpace ℝ (Fin 2)) : mifraniG1 y = -y 0 := rfl

/-- Equality constraint function `h₁(y) = y₁ + (max (y₀) 0) ^ (3 / 2)` extending `y₁ + y₀ ^ (3 / 2)`
to all of `ℝ²` without negative-base fractional power artifacts. -/
noncomputable def mifraniH1 (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y 1 + (max (y 0) 0) ^ (3 / 2 : ℝ)

/-- Definitional equality for `Multiobjective.mifraniH1`. -/
theorem mifraniH1_def :
    mifraniH1 = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + (max (y 0) 0) ^ (3 / 2 : ℝ) := rfl

/-- Evaluation formula for `Multiobjective.mifraniH1`. -/
@[simp, grind =]
theorem mifraniH1_apply (y : EuclideanSpace ℝ (Fin 2)) :
    mifraniH1 y = y 1 + (max (y 0) 0) ^ (3 / 2 : ℝ) := rfl

/-- On the nonnegative half-plane `0 ≤ y 0`, `mifraniH1 y` equals `y 1 + (y 0) ^ (3 / 2)`. -/
theorem mifraniH1_eq_of_nonneg {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0) :
    mifraniH1 y = y 1 + (y 0) ^ (3 / 2 : ℝ) := by
  simp [mifraniH1_apply, max_eq_left hy]

/-- Nonlinear program minimizing `-v` subject to `mifraniH1 y = 0` and `0 ≤ -mifraniG1 y`. -/
noncomputable def mifraniProgram (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1) :=
  ⟨fun y ↦ -v y, fun _ ↦ mifraniH1, fun _ y ↦ -mifraniG1 y⟩

/-- Definitional equality for `Multiobjective.mifraniProgram`. -/
theorem mifraniProgram_def (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mifraniProgram v = ⟨fun y ↦ -v y, fun _ ↦ mifraniH1, fun _ y ↦ -mifraniG1 y⟩ := rfl

/-- Objective evaluation for `Multiobjective.mifraniProgram`. -/
@[simp, grind =]
theorem mifraniProgram_obj (v : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (mifraniProgram v).obj y = -v y := rfl

/-- Equality constraint evaluation for `Multiobjective.mifraniProgram`. -/
@[simp, grind =]
theorem mifraniProgram_eqCon (v : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (mifraniProgram v).eqCon i y = mifraniH1 y := rfl

/-- Inequality constraint evaluation for `Multiobjective.mifraniProgram`. -/
@[simp, grind =]
theorem mifraniProgram_ineqCon (v : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (mifraniProgram v).ineqCon j y = -mifraniG1 y := rfl

end CounterexampleDefs

section CriterionSpaceCharacterization

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

/-- Exact characterization of the criterion space of Mifrani's example via `mifraniG1` and
`mifraniH1`. -/
theorem criterionSpace_mifrani_eq :
    criterionSpace mifraniFeasible mifraniObj =
      {y : EuclideanSpace ℝ (Fin 2) | mifraniG1 y ≤ 0 ∧ mifraniH1 y = 0} := by
  ext y
  rw [mem_criterionSpace_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := mem_mifraniFeasible_iff.mp hx
    refine ⟨?_, ?_⟩
    · simp only [mifraniG1_apply, mifraniObj_apply, Matrix.cons_val_zero]
      nlinarith [sq_nonneg x]
    · simp only [mifraniH1_apply, mifraniObj_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, max_eq_left (sq_nonneg x), rpow_three_halves_sq hx0]
      ring
  · rintro ⟨hg, hh⟩
    have hy0 : 0 ≤ y 0 := by
      simp only [mifraniG1_apply, neg_nonpos] at hg
      exact hg
    refine ⟨Real.sqrt (y 0), mem_mifraniFeasible_iff.mpr (Real.sqrt_nonneg _), ?_⟩
    have hsq : (Real.sqrt (y 0)) ^ 2 = y 0 := Real.sq_sqrt hy0
    have hh' : y 1 + (y 0) ^ (3 / 2 : ℝ) = 0 := by
      rwa [mifraniH1_eq_of_nonneg hy0] at hh
    have hcube : (Real.sqrt (y 0)) ^ 3 = (y 0) ^ (3 / 2 : ℝ) := by
      have h := rpow_three_halves_sq (Real.sqrt_nonneg (y 0))
      rw [hsq] at h
      exact h.symm
    ext i
    fin_cases i
    · simp [mifraniObj_apply, hsq]
    · simp only [mifraniObj_apply, hcube]
      change -(y 0 ^ (3 / 2 : ℝ)) = y 1
      linarith

/-- Criterion space characterization in raw `Real.rpow` form matching `y₁ + y₀ ^ (3 / 2) = 0` on
`mifraniG1 y ≤ 0` (where `0 ≤ y 0`). -/
theorem criterionSpace_mifrani_eq_rpow :
    criterionSpace mifraniFeasible mifraniObj =
      {y : EuclideanSpace ℝ (Fin 2) | mifraniG1 y ≤ 0 ∧ y 1 + (y 0) ^ (3 / 2 : ℝ) = 0} := by
  rw [criterionSpace_mifrani_eq]
  ext y
  exact and_congr_right fun hg ↦ by
    have hy0 : 0 ≤ y 0 := by simpa [mifraniG1_apply] using hg
    rw [mifraniH1_eq_of_nonneg hy0]

private lemma mifraniProgram_feasibleSet_eq (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (mifraniProgram v).feasibleSet = criterionSpace mifraniFeasible mifraniObj := by
  rw [criterionSpace_mifrani_eq]
  ext y
  rw [(mifraniProgram v).mem_feasibleSet_iff, (mifraniProgram v).isFeasible_iff]
  simp only [mifraniProgram_eqCon, mifraniProgram_ineqCon, Fin.forall_fin_one, neg_nonneg,
    Set.mem_ofPred_eq]
  exact and_comm

end CriterionSpaceCharacterization

/-! ### Efficiency and failure of proper efficiency -/

section EfficiencyProperties

/-- Every feasible decision `x₀ ∈ [0, ∞)` is Pareto efficient in Mifrani's example. -/
theorem forall_mem_mifraniFeasible_isEfficientMax :
    ∀ x₀ ∈ mifraniFeasible, IsEfficientMax mifraniFeasible mifraniObj x₀ := by
  intro x₀ hx₀
  rw [isEfficientMax_iff]
  refine ⟨hx₀, ?_⟩
  rintro ⟨x, hx, hle, hne⟩
  have hx₀0 : 0 ≤ x₀ := mem_mifraniFeasible_iff.mp hx₀
  have hx0 : 0 ≤ x := mem_mifraniFeasible_iff.mp hx
  have h0 : x₀ ^ 2 ≤ x ^ 2 := by simpa [mifraniObj_apply] using hle 0
  have h1 : -x₀ ^ 3 ≤ -x ^ 3 := by simpa [mifraniObj_apply] using hle 1
  have hle_x : x₀ ≤ x := by nlinarith
  have hge_x : x ≤ x₀ := by
    have hdiff : 0 ≤ (x₀ - x) * (x₀ ^ 2 + x₀ * x + x ^ 2) := by
      have : x₀ ^ 3 - x ^ 3 = (x₀ - x) * (x₀ ^ 2 + x₀ * x + x ^ 2) := by ring
      linarith
    by_contra hlt
    push Not at hlt
    have hpos : 0 < x₀ ^ 2 + x₀ * x + x ^ 2 := by nlinarith
    have hnonneg : 0 ≤ x₀ - x := nonneg_of_mul_nonneg_left hdiff hpos
    linarith
  have heq : x = x₀ := le_antisymm hge_x hle_x
  exact hne (by rw [heq])

/-- The entire feasible set `[0, ∞)` is contained in `efficientSet`. -/
theorem mifraniFeasible_subset_efficientSet :
    mifraniFeasible ⊆ efficientSet mifraniFeasible mifraniObj :=
  fun _ hx₀ ↦ mem_efficientSet_iff.mpr (forall_mem_mifraniFeasible_isEfficientMax _ hx₀)

/-- `0` is an efficient decision in Mifrani's example (`0 ∈ X_E`). -/
theorem zero_mem_efficientSet_mifrani :
    (0 : ℝ) ∈ efficientSet mifraniFeasible mifraniObj :=
  mifraniFeasible_subset_efficientSet (mem_mifraniFeasible_iff.mpr le_rfl)

/-- For every `x > 0`, `mifraniObj x` improves criterion `0` and worsens criterion `1` relative
to `mifraniObj 0`, with marginal trade-off ratio `1 / x`. -/
theorem mifrani_tradeoff_ratio {x : ℝ} (hx : 0 < x) :
    mifraniObj 0 0 < mifraniObj x 0 ∧ mifraniObj x 1 < mifraniObj 0 1 ∧
      (mifraniObj x 0 - mifraniObj 0 0) / (mifraniObj 0 1 - mifraniObj x 1) = 1 / x := by
  simp only [mifraniObj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by nlinarith, by nlinarith [pow_pos hx 3], ?_⟩
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp [hx_ne]
  ring

/-- `0` is not properly efficient in Mifrani's example because the trade-off ratio `1 / x` is
unbounded as `x → 0⁺`. -/
theorem zero_not_isProperlyEfficientMax_mifrani :
    ¬ IsProperlyEfficientMax mifraniFeasible mifraniObj 0 := by
  rw [isProperlyEfficientMax_iff]
  rintro ⟨_, M, hM, hbound⟩
  let x : ℝ := 1 / (M + 1)
  have hx_pos : 0 < x := by positivity
  have hx_mem : x ∈ mifraniFeasible := mem_mifraniFeasible_iff.mpr hx_pos.le
  obtain ⟨h0_lt, _, hratio_eq⟩ := mifrani_tradeoff_ratio hx_pos
  obtain ⟨j, hj_lt, hratio⟩ := hbound 0 x hx_mem h0_lt
  fin_cases j
  · exact lt_asymm h0_lt hj_lt
  · change (mifraniObj x 0 - mifraniObj 0 0) / (mifraniObj 0 1 - mifraniObj x 1) ≤ M at hratio
    rw [hratio_eq] at hratio
    have hinv : 1 / x = M + 1 := by
      dsimp [x]
      rw [one_div_one_div]
    linarith

/-- `0` does not belong to `properlyEfficientSet` in Mifrani's example (`0 ∉ X_PRE`). -/
theorem zero_not_mem_properlyEfficientSet_mifrani :
    (0 : ℝ) ∉ properlyEfficientSet mifraniFeasible mifraniObj := by
  simpa [mem_properlyEfficientSet_iff] using zero_not_isProperlyEfficientMax_mifrani

end EfficiencyProperties

/-! ### Gradients and LICQ at `y₀ = 0` -/

section GradientsAndLICQ

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (y : R2) : proj2 i y = y i := rfl

private lemma toDual_toLp_fin2 (a b : ℝ) :
    InnerProductSpace.toDual ℝ R2 (WithLp.toLp 2 ![a, b]) = a • proj2 0 + b • proj2 1 := by
  ext y
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    add_apply, smul_apply, smul_eq_mul, proj2_apply]
  ring

/-- `mifraniG1` is `C^1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_mifraniG1 : ContDiff ℝ 1 mifraniG1 := by
  have h_eq : mifraniG1 = ⇑(-proj2 0) := by
    ext y
    simp [mifraniG1_apply]
  rw [h_eq]
  exact (-proj2 0).contDiff

/-- The gradient of `mifraniG1` at `0` is `(-1, 0)`. -/
theorem hasGradientAt_mifraniG1_zero :
    HasGradientAt mifraniG1 (WithLp.toLp 2 ![-1, 0]) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_toLp_fin2 (-1) 0]
  have h_eq : mifraniG1 = ⇑(-proj2 0) := by
    ext y
    simp [mifraniG1_apply]
  have h_lin : (-1 : ℝ) • proj2 0 + (0 : ℝ) • proj2 1 = -proj2 0 := by
    ext y
    simp
  rw [h_eq, h_lin]
  exact (-proj2 0).hasFDerivAt

/-- Formula `∇ mifraniG1 0 = (-1, 0)`. -/
theorem gradient_mifraniG1_zero : ∇ mifraniG1 0 = WithLp.toLp 2 ![-1, 0] :=
  hasGradientAt_mifraniG1_zero.gradient

private noncomputable def posPartRpow (t : ℝ) : ℝ := (max t 0) ^ (3 / 2 : ℝ)

private lemma hasDerivAt_posPartRpow (t : ℝ) :
    HasDerivAt posPartRpow ((3 / 2 : ℝ) * (max t 0) ^ (1 / 2 : ℝ)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have hev : posPartRpow =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      simp [posPartRpow, hs.le, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    have hval : (3 / 2 : ℝ) * (max t 0) ^ (1 / 2 : ℝ) = 0 := by
      simp [ht.le]
    rw [hval]
    exact h0.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_left_right]
    have hval : (3 / 2 : ℝ) * (max (0 : ℝ) 0) ^ (1 / 2 : ℝ) = 0 := by
      simp
    rw [hval]
    constructor
    · have h : slope posPartRpow 0 =ᶠ[nhdsWithin 0 (Set.Iio 0)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [slope, posPartRpow, hs.le, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      exact tendsto_const_nhds.congr' h.symm
    · have h : slope posPartRpow 0 =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun s ↦ s ^ (1 / 2 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : s ≠ 0 := ne_of_gt hs
        simp only [slope_def_field, posPartRpow, sub_zero, max_eq_left hs.le,
          max_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one]
        field_simp [hs0]
      refine Filter.Tendsto.congr' h.symm ?_
      have hcont : Continuous (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) :=
        Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have htend : Filter.Tendsto (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
        hcont.continuousWithinAt.tendsto
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using htend
  · have hd := Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := (3 / 2 : ℝ))
    have hev : posPartRpow =ᶠ[nhds t] fun s : ℝ ↦ s ^ (3 / 2 : ℝ) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp [posPartRpow, hs.le]
    have hval : (3 / 2 : ℝ) * (max t 0) ^ (1 / 2 : ℝ) = (3 / 2 : ℝ) * t ^ ((3 / 2 : ℝ) - 1) := by
      simp [ht.le]
      norm_num
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_posPartRpow : ContDiff ℝ 1 posPartRpow := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartRpow t).differentiableAt, ?_⟩
  have hderiv_eq : deriv posPartRpow = fun t : ℝ ↦ (3 / 2 : ℝ) * (max t 0) ^ (1 / 2 : ℝ) :=
    funext fun t ↦ (hasDerivAt_posPartRpow t).deriv
  rw [hderiv_eq]
  fun_prop

/-- `mifraniH1` is `C^1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_mifraniH1 : ContDiff ℝ 1 mifraniH1 := by
  have h_eq : mifraniH1 = fun y : R2 ↦ proj2 1 y + posPartRpow (proj2 0 y) := by
    ext y
    simp [mifraniH1_apply, posPartRpow]
  rw [h_eq]
  exact (proj2 1).contDiff.add (contDiff_posPartRpow.comp (proj2 0).contDiff)

/-- The gradient of `mifraniH1` at `0` is `(0, 1)`. -/
theorem hasGradientAt_mifraniH1_zero :
    HasGradientAt mifraniH1 (WithLp.toLp 2 ![0, 1]) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_toLp_fin2 0 1]
  have h_eq : mifraniH1 = fun y : R2 ↦ proj2 1 y + posPartRpow (proj2 0 y) := by
    ext y
    simp [mifraniH1_apply, posPartRpow]
  have h_lin : (0 : ℝ) • proj2 0 + (1 : ℝ) • proj2 1 = proj2 1 := by
    ext y
    simp
  rw [h_eq, h_lin]
  have hpart : HasFDerivAt (fun y : R2 ↦ posPartRpow (proj2 0 y)) (0 : StrongDual ℝ R2) 0 := by
    have h0 : HasDerivAt posPartRpow 0 (proj2 0 0) := by
      simpa using hasDerivAt_posPartRpow 0
    have hcomp := h0.comp_hasFDerivAt (0 : R2) (proj2 0).hasFDerivAt
    simpa [Function.comp_def] using hcomp
  simpa using (proj2 1).hasFDerivAt.fun_add hpart

/-- Formula `∇ mifraniH1 0 = (0, 1)`. -/
theorem gradient_mifraniH1_zero : ∇ mifraniH1 0 = WithLp.toLp 2 ![0, 1] :=
  hasGradientAt_mifraniH1_zero.gradient

/-- Linear independence of the constraint gradients `∇ mifraniH1 0 = (0, 1)` and
`∇ mifraniG1 0 = (-1, 0)` at `y₀ = 0`. -/
theorem linearIndependent_gradients_mifrani_zero :
    LinearIndependent ℝ
      (Sum.elim (fun _ : Fin 1 ↦ ∇ mifraniH1 0)
        (fun _ : {_j : Fin 1 // mifraniG1 0 = 0} ↦ ∇ mifraniG1 0)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum k
  rw [Fintype.sum_sum_type] at hsum
  let j₀ : {j : Fin 1 // mifraniG1 0 = 0} := ⟨0, by simp [mifraniG1_apply]⟩
  have hsum' : c (Sum.inl 0) • (WithLp.toLp 2 ![0, 1] : R2) +
      c (Sum.inr j₀) • (WithLp.toLp 2 ![-1, 0] : R2) = 0 := by
    have h1 : (∑ i : Fin 1, c (Sum.inl i) • ∇ mifraniH1 0) =
        c (Sum.inl 0) • WithLp.toLp 2 ![0, 1] := by
      simp [gradient_mifraniH1_zero]
    have h2 : (∑ j : {j : Fin 1 // mifraniG1 0 = 0}, c (Sum.inr j) • ∇ mifraniG1 0) =
        c (Sum.inr j₀) • WithLp.toLp 2 ![-1, 0] := by
      rw [Fintype.sum_eq_single j₀ fun a ha ↦ absurd (Subtype.ext (Fin.eq_zero a.1)) ha]
      simp [gradient_mifraniG1_zero]
    simpa only [Sum.elim_inl, Sum.elim_inr, h1, h2] using hsum
  have hcoord0 := congr_arg (fun y : R2 ↦ y 0) hsum'
  have hcoord1 := congr_arg (fun y : R2 ↦ y 1) hsum'
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, mul_neg, zero_add, add_zero,
    PiLp.zero_apply, neg_eq_zero] at hcoord0 hcoord1
  rcases k with i | ⟨j, hj⟩
  · rw [Fin.eq_zero i]
    exact hcoord1
  · have hj_eq : (⟨j, hj⟩ : {j : Fin 1 // mifraniG1 0 = 0}) = j₀ := Subtype.ext (Fin.eq_zero j)
    rw [hj_eq]
    exact hcoord0

/-- LICQ holds at `0` for `mifraniProgram v` regardless of the value function `v`. -/
theorem hasLICQ_mifraniProgram_zero (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (mifraniProgram v).HasLICQ 0 := by
  rw [(mifraniProgram v).hasLICQ_iff_gradient, Fintype.linearIndependent_iff]
  intro c hsum k
  rw [Fintype.sum_sum_type] at hsum
  have hneg_grad : ∇ (fun y : R2 ↦ -mifraniG1 y) 0 = WithLp.toLp 2 ![1, 0] := by
    have h : HasGradientAt (fun y : R2 ↦ -mifraniG1 y) (-WithLp.toLp 2 ![-1, 0]) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp hasGradientAt_mifraniG1_zero).fun_neg
    rw [h.gradient]
    ext i
    fin_cases i <;> simp
  let j₀ : {j : Fin 1 // (mifraniProgram v).ineqCon j 0 = 0} :=
    ⟨0, by simp [mifraniProgram_ineqCon, mifraniG1_apply]⟩
  have hsum' : c (Sum.inl 0) • (WithLp.toLp 2 ![0, 1] : R2) +
      c (Sum.inr j₀) • (WithLp.toLp 2 ![1, 0] : R2) = 0 := by
    have h1 : (∑ i : Fin 1, c (Sum.inl i) • ∇ ((mifraniProgram v).eqCon i) 0) =
        c (Sum.inl 0) • WithLp.toLp 2 ![0, 1] := by
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have heq_fun : (mifraniProgram v).eqCon 0 = mifraniH1 := funext fun _ ↦ rfl
      rw [heq_fun, gradient_mifraniH1_zero]
    have h2 : (∑ j : {j : Fin 1 // (mifraniProgram v).ineqCon j 0 = 0},
        c (Sum.inr j) • ∇ ((mifraniProgram v).ineqCon j.1) 0) =
        c (Sum.inr j₀) • WithLp.toLp 2 ![1, 0] := by
      rw [Fintype.sum_eq_single j₀ fun a ha ↦ absurd (Subtype.ext (Fin.eq_zero a.1)) ha]
      have hineq_fun : (mifraniProgram v).ineqCon j₀.1 = fun y : R2 ↦ -mifraniG1 y :=
        funext fun _ ↦ rfl
      rw [hineq_fun, hneg_grad]
    simpa only [Sum.elim_inl, Sum.elim_inr, h1, h2] using hsum
  have hcoord0 := congr_arg (fun y : R2 ↦ y 0) hsum'
  have hcoord1 := congr_arg (fun y : R2 ↦ y 1) hsum'
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
    PiLp.zero_apply] at hcoord0 hcoord1
  rcases k with i | ⟨j, hj⟩
  · rw [Fin.eq_zero i]
    exact hcoord1
  · have hj_eq : (⟨j, hj⟩ : {j : Fin 1 // (mifraniProgram v).ineqCon j 0 = 0}) = j₀ :=
      Subtype.ext (Fin.eq_zero j)
    rw [hj_eq]
    exact hcoord0

end GradientsAndLICQ

/-! ### Refutations of Soland's conjecture (Sections 2 & 3) -/

section Refutations

private lemma toLp_mifraniObj_zero : WithLp.toLp 2 (mifraniObj 0) = 0 := by
  ext i
  fin_cases i <;> simp [mifraniObj_apply]

private lemma zero_lt_e0 : (0 : R2) < WithLp.toLp 2 ![1, 0] := by
  refine lt_iff_le_and_ne.mpr ⟨fun i ↦ ?_, fun heq ↦ ?_⟩
  · fin_cases i <;> norm_num
  · have h0 := congr_arg (fun y : R2 ↦ y 0) heq
    norm_num at h0

private lemma inner_e0_eq (z : R2) :
    ⟪z, WithLp.toLp 2 ![1, 0] - 0⟫_ℝ = z 0 := by
  rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
  simp

/-- **Section 3 strengthened refutation**: no strictly increasing concave function
`v : EuclideanSpace ℝ (Fin 2) → ℝ` attains its maximum over the criterion space of Mifrani's
example at `y₀ = f(0) = (0, 0)` (neither continuity nor strict concavity nor uniqueness is
needed). -/
theorem no_strictMono_concaveOn_isMaxOn_mifrani (v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hv_mono : StrictMono v) (hv_conc : ConcaveOn ℝ Set.univ v) :
    ¬ IsMaxOn v (criterionSpace mifraniFeasible mifraniObj) (WithLp.toLp 2 (mifraniObj 0)) := by
  intro hmax
  rw [toLp_mifraniObj_zero, criterionSpace_mifrani_eq] at hmax
  have hmax' : IsMaxOn v
      {y : R2 | (∀ _ : Fin 1, mifraniH1 y = 0) ∧ (∀ _ : Fin 1, mifraniG1 y ≤ 0)} 0 := by
    refine fun y hy ↦ hmax ?_
    exact ⟨hy.2 0, hy.1 0⟩
  have hy₀ : (∀ _ : Fin 1, mifraniH1 0 = 0) ∧ (∀ _ : Fin 1, mifraniG1 0 ≤ 0) :=
    ⟨fun _ ↦ by simp [mifraniH1_apply, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)],
      fun _ ↦ by simp [mifraniG1_apply]⟩
  obtain ⟨z, hz, μ, lam, hμ_nonneg, _, hkkt⟩ :=
    Optimization.exists_inner_subgradient_kkt_max_of_isMaxOn_contDiffAt v hv_conc
      (fun _ ↦ mifraniG1) (fun _ ↦ mifraniH1) 0 hy₀ hmax'
      (fun _ ↦ contDiff_mifraniH1.contDiffAt) (fun _ ↦ contDiff_mifraniG1.contDiffAt)
      linearIndependent_gradients_mifrani_zero
  have hz0 : 0 ≤ z 0 := by
    have hkkt0 := congr_arg (fun y : R2 ↦ y 0) hkkt
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      gradient_mifraniG1_zero, gradient_mifraniH1_zero, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_neg, mul_one, mul_zero,
      add_zero, PiLp.zero_apply] at hkkt0
    linarith [hμ_nonneg 0]
  have hsub := Optimization.le_sub_inner_of_mem_subdifferential_neg hz (WithLp.toLp 2 ![1, 0])
  rw [inner_e0_eq] at hsub
  have hmono : v 0 < v (WithLp.toLp 2 ![1, 0]) := hv_mono zero_lt_e0
  linarith

/-- **Section 2 refutation**: no continuous, strictly increasing, strictly concave function
`v : EuclideanSpace ℝ (Fin 2) → ℝ` uniquely maximizes `v` over the criterion space of Mifrani's
example at `y₀ = f(0) = (0, 0)`. -/
theorem no_continuous_strictMono_strictConcaveOn_isUniqueMaxOn_mifrani
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) (hv_cont : Continuous v) (hv_mono : StrictMono v)
    (hv_sc : StrictConcaveOn ℝ Set.univ v) :
    ¬ IsUniqueMaxOn v (criterionSpace mifraniFeasible mifraniObj)
      (WithLp.toLp 2 (mifraniObj 0)) := by
  intro huniq
  have hmin : IsLocalMinOn (mifraniProgram v).obj (mifraniProgram v).feasibleSet 0 := by
    rw [mifraniProgram_feasibleSet_eq]
    have hglob : IsMinOn (mifraniProgram v).obj (criterionSpace mifraniFeasible mifraniObj) 0 := by
      intro y hy
      simp only [mifraniProgram_obj, neg_le_neg_iff]
      have hmax := huniq.isMaxOn
      rw [toLp_mifraniObj_zero] at hmax
      exact hmax hy
    exact hglob.isLocalMinOn
  have hy₀_feas : (mifraniProgram v).IsFeasible 0 := by
    rw [(mifraniProgram v).isFeasible_iff]
    exact ⟨fun _ ↦ by simp [mifraniProgram_eqCon, mifraniH1_apply,
        Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)],
      fun _ ↦ by simp [mifraniProgram_ineqCon, mifraniG1_apply]⟩
  obtain ⟨z, lam, μ, hz, hμ_nonneg, _, hz_eq⟩ :=
    (mifraniProgram v).exists_inner_subgradient_kkt_of_isLocalMinOn_contDiffAt_hasLICQ
      hy₀_feas hmin hv_sc.concaveOn.neg hv_cont.neg.continuousAt
      (fun _ ↦ contDiff_mifraniH1.contDiffAt) (fun _ ↦ contDiff_mifraniG1.neg.contDiffAt)
      (hasLICQ_mifraniProgram_zero v)
  have hz' : z ∈ TauCeti.subdifferential (innerₗ R2) (fun y ↦ (-v y : EReal)) 0 := by
    have hobj_eq : (mifraniProgram v).obj = fun y ↦ -v y := funext fun _ ↦ rfl
    simpa [hobj_eq] using hz
  have hneg_grad : ∇ (fun y : R2 ↦ -mifraniG1 y) 0 = WithLp.toLp 2 ![1, 0] := by
    have h : HasGradientAt (fun y : R2 ↦ -mifraniG1 y) (-WithLp.toLp 2 ![-1, 0]) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp hasGradientAt_mifraniG1_zero).fun_neg
    rw [h.gradient]
    ext i
    fin_cases i <;> simp
  have hz0 : 0 ≤ z 0 := by
    have heq_fun : (mifraniProgram v).eqCon 0 = mifraniH1 := funext fun _ ↦ rfl
    have hineq_fun : (mifraniProgram v).ineqCon 0 = fun y : R2 ↦ -mifraniG1 y :=
      funext fun _ ↦ rfl
    have hkkt0 := congr_arg (fun y : R2 ↦ y 0) hz_eq
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton,
      heq_fun, hineq_fun, gradient_mifraniH1_zero, hneg_grad] at hkkt0
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      mul_zero, mul_one, zero_add] at hkkt0
    linarith [hμ_nonneg 0]
  have hlt := Optimization.lt_sub_inner_of_strictConcaveOn_mem_subdifferential_neg
    hv_sc hz' zero_lt_e0.ne'
  rw [inner_e0_eq] at hlt
  have hmono : v 0 < v (WithLp.toLp 2 ![1, 0]) := hv_mono zero_lt_e0
  linarith

private def padFin2 (p : ℕ) (z : Fin 2 → ℝ) : Fin p → ℝ :=
  fun i ↦ if h : i.1 < 2 then z ⟨i.1, h⟩ else 0

private lemma padFin2_strictMono {p : ℕ} (hp : 2 ≤ p) : StrictMono (padFin2 p) := by
  intro z₁ z₂ hlt
  obtain ⟨hle, k₀, hk₀⟩ := Pi.lt_def.mp hlt
  rw [Pi.lt_def]
  refine ⟨fun i ↦ ?_, ⟨k₀.1, lt_of_lt_of_le k₀.2 hp⟩, ?_⟩
  · by_cases hi : i.1 < 2
    · simp only [padFin2, hi, ↓reduceDIte]
      exact hle ⟨i.1, hi⟩
    · simp [padFin2, hi]
  · simp only [padFin2, k₀.2, ↓reduceDIte, Fin.eta]
    exact hk₀

private lemma padFin2_linear (p : ℕ) (a b : ℝ) (z₁ z₂ : Fin 2 → ℝ) :
    padFin2 p (a • z₁ + b • z₂) = a • padFin2 p z₁ + b • padFin2 p z₂ := by
  ext i
  by_cases hi : i.1 < 2
  · simp [padFin2, hi]
  · simp [padFin2, hi]

private noncomputable def padEuclidean (p : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (padFin2 p y.ofLp)

private lemma padEuclidean_strictMono {p : ℕ} (hp : 2 ≤ p) : StrictMono (padEuclidean p) := by
  intro y₁ y₂ hlt
  exact padFin2_strictMono hp hlt

private lemma padEuclidean_linear (p : ℕ) (a b : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin 2)) :
    padEuclidean p (a • y₁ + b • y₂) = a • padEuclidean p y₁ + b • padEuclidean p y₂ := by
  apply (WithLp.ofLp_injective 2)
  simp only [padEuclidean, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp]
  exact padFin2_linear p a b y₁.ofLp y₂.ofLp

private lemma isEfficientMax_padFin2 {p : ℕ} (hp : 2 ≤ p) :
    IsEfficientMax mifraniFeasible (fun x ↦ padFin2 p (mifraniObj x)) 0 := by
  rw [isEfficientMax_iff]
  refine ⟨mem_mifraniFeasible_iff.mpr le_rfl, ?_⟩
  rintro ⟨x, hx, hle, hne⟩
  have hle_mifrani : mifraniObj 0 ≤ mifraniObj x := fun k ↦ by
    have hk := hle ⟨k.1, lt_of_lt_of_le k.2 hp⟩
    simpa [padFin2, k.2] using hk
  have heff := forall_mem_mifraniFeasible_isEfficientMax 0 (mem_mifraniFeasible_iff.mpr le_rfl)
  have heq := heff.eq_of_le hx hle_mifrani
  exact hne (by rw [heq])

private lemma not_isProperlyEfficientMax_padFin2 {p : ℕ} (hp : 2 ≤ p) :
    ¬ IsProperlyEfficientMax mifraniFeasible (fun x ↦ padFin2 p (mifraniObj x)) 0 := by
  rw [isProperlyEfficientMax_iff]
  rintro ⟨_, M, hM, hbound⟩
  let x : ℝ := 1 / (M + 1)
  have hx_pos : 0 < x := by positivity
  have hx_mem : x ∈ mifraniFeasible := mem_mifraniFeasible_iff.mpr hx_pos.le
  obtain ⟨h0_lt, _, hratio_eq⟩ := mifrani_tradeoff_ratio hx_pos
  let i₀ : Fin p := ⟨0, by omega⟩
  have hi₀_lt : padFin2 p (mifraniObj 0) i₀ < padFin2 p (mifraniObj x) i₀ := by
    simpa [padFin2, i₀] using h0_lt
  obtain ⟨j, hj_lt, hratio⟩ := hbound i₀ x hx_mem hi₀_lt
  by_cases hj : j.1 < 2
  · have hj_fin2 : mifraniObj x ⟨j.1, hj⟩ < mifraniObj 0 ⟨j.1, hj⟩ := by
      simpa [padFin2, hj] using hj_lt
    have hj_val : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hj_val with hj0 | hj1
    · have hj0' : (⟨j.1, hj⟩ : Fin 2) = 0 := Fin.ext hj0
      rw [hj0'] at hj_fin2
      exact lt_asymm h0_lt hj_fin2
    · have hj1' : (⟨j.1, hj⟩ : Fin 2) = 1 := Fin.ext hj1
      have hratio' : (mifraniObj x 0 - mifraniObj 0 0) /
          (mifraniObj 0 1 - mifraniObj x 1) ≤ M := by
        simpa [padFin2, i₀, hj, hj1'] using hratio
      rw [hratio_eq] at hratio'
      have hinv : 1 / x = M + 1 := by
        dsimp [x]
        rw [one_div_one_div]
      linarith
  · simp [padFin2, hj] at hj_lt

/-- **Strengthened refutation of Soland's conjecture (`EuclideanSpace ℝ (Fin p)`, `p ≥ 2`)**:
there exists an efficient decision `x₀` that is not properly efficient and for which no strictly
increasing concave function `v : EuclideanSpace ℝ (Fin p) → ℝ` attains its maximum over the
criterion space at `WithLp.toLp 2 (f x₀)`. -/
theorem soland_conjecture_strengthened {p : ℕ} (hp : 2 ≤ p) :
    ∃ (X : Set ℝ) (f : ℝ → Fin p → ℝ) (x₀ : ℝ),
      IsEfficientMax X f x₀ ∧ ¬ IsProperlyEfficientMax X f x₀ ∧
        ∀ v : EuclideanSpace ℝ (Fin p) → ℝ,
          StrictMono v → ConcaveOn ℝ Set.univ v →
            ¬ IsMaxOn v (criterionSpace X f) (WithLp.toLp 2 (f x₀)) := by
  refine ⟨mifraniFeasible, fun x ↦ padFin2 p (mifraniObj x), 0,
    isEfficientMax_padFin2 hp, not_isProperlyEfficientMax_padFin2 hp, ?_⟩
  intro v hv_mono hv_conc hmax
  let v₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ v (padEuclidean p y)
  have hv₂_mono : StrictMono v₂ := fun _ _ hlt ↦ hv_mono (padEuclidean_strictMono hp hlt)
  have hv₂_conc : ConcaveOn ℝ Set.univ v₂ := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simpa only [v₂, padEuclidean_linear] using
      hv_conc.2 (Set.mem_univ (padEuclidean p y₁)) (Set.mem_univ (padEuclidean p y₂)) ha hb hab
  have hv₂_max : IsMaxOn v₂ (criterionSpace mifraniFeasible mifraniObj)
      (WithLp.toLp 2 (mifraniObj 0)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_criterionSpace_iff.mp hy
    exact hmax (mem_criterionSpace_iff.mpr ⟨x, hx, rfl⟩)
  exact no_strictMono_concaveOn_isMaxOn_mifrani v₂ hv₂_mono hv₂_conc hv₂_max

/-- **Counterexample to Soland's conjecture (`EuclideanSpace ℝ (Fin p)`, `p ≥ 2`)**:
Soland's Lemma 3 fails when `x₀` is merely assumed to be an efficient (but not properly efficient)
decision; there need not exist a continuous, strictly increasing, strictly concave function uniquely
maximized over the criterion space at `WithLp.toLp 2 (f x₀)`. -/
theorem soland_conjecture_counterexample {p : ℕ} (hp : 2 ≤ p) :
    ∃ (X : Set ℝ) (f : ℝ → Fin p → ℝ) (x₀ : ℝ),
      IsEfficientMax X f x₀ ∧ ¬ IsProperlyEfficientMax X f x₀ ∧
        ∀ v : EuclideanSpace ℝ (Fin p) → ℝ,
          Continuous v → StrictMono v → StrictConcaveOn ℝ Set.univ v →
            ¬ IsUniqueMaxOn v (criterionSpace X f) (WithLp.toLp 2 (f x₀)) := by
  obtain ⟨X, f, x₀, heff, hneff, hno⟩ := soland_conjecture_strengthened hp
  exact ⟨X, f, x₀, heff, hneff,
    fun v _ hv_mono hv_sc huniq ↦ hno v hv_mono hv_sc.concaveOn huniq.isMaxOn⟩

/-- **Strengthened refutation of Soland's conjecture (`Fin p → ℝ`, `p ≥ 2`)**:
coordinate-space counterpart of `soland_conjecture_strengthened`. -/
theorem soland_conjecture_strengthened_pi {p : ℕ} (hp : 2 ≤ p) :
    ∃ (X : Set ℝ) (f : ℝ → Fin p → ℝ) (x₀ : ℝ),
      IsEfficientMax X f x₀ ∧ ¬ IsProperlyEfficientMax X f x₀ ∧
        ∀ v : (Fin p → ℝ) → ℝ,
          StrictMono v → ConcaveOn ℝ Set.univ v →
            ¬ IsMaxOn v (criterionSpacePi X f) (f x₀) := by
  obtain ⟨X, f, x₀, heff, hneff, hno⟩ := soland_conjecture_strengthened hp
  refine ⟨X, f, x₀, heff, hneff, fun v hv_mono hv_conc hmax ↦ ?_⟩
  let vE : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ v y.ofLp
  have hvE_mono : StrictMono vE := fun _ _ hlt ↦ hv_mono hlt
  have hvE_conc : ConcaveOn ℝ Set.univ vE := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simpa only [vE, WithLp.ofLp_add, WithLp.ofLp_smul] using
      hv_conc.2 (Set.mem_univ y₁.ofLp) (Set.mem_univ y₂.ofLp) ha hb hab
  have hvE_max : IsMaxOn vE (criterionSpace X f) (WithLp.toLp 2 (f x₀)) := by
    intro y hy
    simpa [vE, WithLp.ofLp_toLp] using hmax (mem_criterionSpace_iff_ofLp.mp hy)
  exact hno vE hvE_mono hvE_conc hvE_max

/-- **Counterexample to Soland's conjecture (`Fin p → ℝ`, `p ≥ 2`)**:
coordinate-space counterpart of `soland_conjecture_counterexample`. -/
theorem soland_conjecture_counterexample_pi {p : ℕ} (hp : 2 ≤ p) :
    ∃ (X : Set ℝ) (f : ℝ → Fin p → ℝ) (x₀ : ℝ),
      IsEfficientMax X f x₀ ∧ ¬ IsProperlyEfficientMax X f x₀ ∧
        ∀ v : (Fin p → ℝ) → ℝ,
          Continuous v → StrictMono v → StrictConcaveOn ℝ Set.univ v →
            ¬ IsUniqueMaxOn v (criterionSpacePi X f) (f x₀) := by
  obtain ⟨X, f, x₀, heff, hneff, hno⟩ := soland_conjecture_strengthened_pi hp
  exact ⟨X, f, x₀, heff, hneff,
    fun v _ hv_mono hv_sc huniq ↦ hno v hv_mono hv_sc.concaveOn huniq.isMaxOn⟩

end Refutations

end Multiobjective

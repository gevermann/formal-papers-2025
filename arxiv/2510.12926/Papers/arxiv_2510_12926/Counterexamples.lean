module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v1), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12926.Defs
public import Papers.arxiv_2510_12926.DeterminantAndRegularization
public import Papers.arxiv_2510_12926.GeometryAndModels

/-!
# Counterexamples to Section 3 and Section 3.5 Statement Discrepancies

This module formalizes compiling counterexamples for the two source discrepancies documented in
`README.md#formalization-notes` (`arXiv:2510.12926v1`):

1. **Naive configuration-ball radius in Section 3 (lines 290–297)**: in a `1D` random Lorentz gas
   (`N = 1`, `M = 1`, obstacle at `0` of radius `R = 1`, margin `κ = 0`, gap radius `r = 3`),
   at `x = (12 / 5) e₀` we have `0 ∉ gapOpenBall P 0 3 x` (`h⁰(x) = 119 / 25 ≥ 3`), yet the
   open ball of naive radius `h⁻¹(3) = 2` contains `x' = (1 / 2) e₀` (`‖x - x'‖ = 19 / 10 < 2`)
   violating `h⁰(x') = -3 / 4 < 0`, whereas the sharp radius `h⁻¹(κ + r) - h⁻¹(κ) = 1`
   contains only feasible configurations.
2. **Inscribed bordered Jacobian auxiliary coefficient in Section 3.5 (line 662)**: for `D = 1`
   with zero constraint gradients `v = ![0, 0]`, `s = 0`, and `s₀ = 1`, the `(2 × 2)` bordered
   inscribed-sphere Jacobian `M` satisfies `wᵀ (M Mᵀ) w = (1 + 1) * 1² = 2 ≠ 1 = D * s₀²`.

## Main declarations

* `Papers.arxiv_2510_12926.lorentz1DCounterexampleCSP`: `1D` random Lorentz gas with `R = 1`.
* `Papers.arxiv_2510_12926.not_mem_gapOpenBall_iff_naive_radius`: refutation of the naive
  radius `h⁻¹(r)` equivalence at `κ = 0`, `r = 3`.
* `Papers.arxiv_2510_12926.lorentz1DCounterexample_sharp_radius_safe`: verification that no
  violating point lies within the sharp radius `h⁻¹(κ + r) - h⁻¹(κ) = 1`.
* `Papers.arxiv_2510_12926.inscribedBordered_coeff_counterexample`: verification that
  `wᵀ (M Mᵀ) w = 2 ≠ D * s₀²` for `D = 1, s = 0, s₀ = 1`.

## Source correspondence

* `inscribed_spheres.tex`, Section 3, lines 290–297, and
  Section 3.5, line 662.
* `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_12926

/-- Radial constraint profile `h(t) = t² - 1` for the `1D` random Lorentz gas with obstacle
radius `R = 1`. -/
def lorentz1DProfile (t : ℝ) : ℝ :=
  t ^ 2 - 1

theorem lorentz1DProfile_def (t : ℝ) :
    lorentz1DProfile t = t ^ 2 - 1 := by
  unfold lorentz1DProfile; rfl

/-- Right inverse `h⁻¹(y) = √(y + 1)` of `lorentz1DProfile` on `[-1, ∞)`. -/
noncomputable def lorentz1DProfileInv (y : ℝ) : ℝ :=
  Real.sqrt (y + 1)

theorem lorentz1DProfileInv_def (y : ℝ) :
    lorentz1DProfileInv y = Real.sqrt (y + 1) := by
  unfold lorentz1DProfileInv; rfl

/-- One-dimensional random Lorentz gas (`N = 1`, `M = 1`) with a single obstacle at the origin
of radius `R = 1`. -/
noncomputable def lorentz1DCounterexampleCSP : ContinuousCSP 1 1 :=
  randomLorentzGasCSP (fun _ : Fin 1 ↦ 0) 1

theorem lorentz1DCounterexampleCSP_def :
    lorentz1DCounterexampleCSP = randomLorentzGasCSP (fun _ : Fin 1 ↦ 0) 1 := by
  unfold lorentz1DCounterexampleCSP; rfl

/-- Feasible test configuration `x = (12 / 5) e₀` at distance `12 / 5` from the origin. -/
noncomputable def lorentz1DCounterexamplePoint : EuclideanSpace ℝ (Fin 1) :=
  (12 / 5 : ℝ) • EuclideanSpace.single 0 1

theorem lorentz1DCounterexamplePoint_def :
    lorentz1DCounterexamplePoint = (12 / 5 : ℝ) • EuclideanSpace.single 0 1 := by
  unfold lorentz1DCounterexamplePoint; rfl

/-- Violating configuration `x' = (1 / 2) e₀` inside the naive ball of radius `h⁻¹(3) = 2`
around `x = (12 / 5) e₀`. -/
noncomputable def lorentz1DCounterexampleWitness : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 1

theorem lorentz1DCounterexampleWitness_def :
    lorentz1DCounterexampleWitness = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
  unfold lorentz1DCounterexampleWitness; rfl

private lemma norm_euclideanSingle_one :
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- At `x = (12 / 5) e₀`, the constraint value is `h⁰(x) = (12 / 5)² - 1 = 119 / 25`. -/
theorem lorentz1DCounterexamplePoint_constraint :
    lorentz1DCounterexampleCSP.constraint 0 lorentz1DCounterexamplePoint = 119 / 25 := by
  rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint,
    lorentz1DCounterexamplePoint_def, zero_sub, norm_neg, norm_smul, norm_euclideanSingle_one,
    Real.norm_eq_abs]
  norm_num

/-- `x = (12 / 5) e₀` is a feasible solution at margin `κ = 0`. -/
theorem lorentz1DCounterexamplePoint_mem_solutionSet :
    lorentz1DCounterexamplePoint ∈ lorentz1DCounterexampleCSP.solutionSet 0 := by
  rw [ContinuousCSP.mem_solutionSet_iff, lorentz1DCounterexampleCSP_def,
    randomLorentzGasCSP_configSpace]
  refine ⟨Set.mem_univ _, fun μ ↦ ?_⟩
  obtain rfl : μ = 0 := Subsingleton.elim μ 0
  rw [← lorentz1DCounterexampleCSP_def, lorentz1DCounterexamplePoint_constraint]
  norm_num

/-- Because `h⁰(x) - 0 = 119 / 25 ≥ 3`, the unique constraint `0` does not belong to the open
gap ball of radius `r = 3` at margin `κ = 0`. -/
theorem zero_notMem_lorentz1DCounterexample_gapOpenBall :
    (0 : Fin 1) ∉ gapOpenBall lorentz1DCounterexampleCSP 0 3 lorentz1DCounterexamplePoint := by
  rw [mem_gapOpenBall_iff, lorentz1DCounterexamplePoint_constraint]
  norm_num

/-- The naive radius `h⁻¹(3) = √(3 + 1) = 2` admits `x' = (1 / 2) e₀` at distance
`‖x - x'‖ = 19 / 10 < 2` with `h⁰(x') = -3 / 4 < 0`. -/
theorem lorentz1DCounterexample_naive_radius_violated :
    ‖lorentz1DCounterexamplePoint - lorentz1DCounterexampleWitness‖ < lorentz1DProfileInv 3 ∧
      lorentz1DCounterexampleCSP.constraint 0 lorentz1DCounterexampleWitness < 0 := by
  have hinv3 : lorentz1DProfileInv 3 = 2 := by
    rw [lorentz1DProfileInv_def]
    have h4 : (3 : ℝ) + 1 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hdist :
      ‖lorentz1DCounterexamplePoint - lorentz1DCounterexampleWitness‖ = 19 / 10 := by
    rw [lorentz1DCounterexamplePoint_def, lorentz1DCounterexampleWitness_def, ← sub_smul,
      norm_smul, norm_euclideanSingle_one, Real.norm_eq_abs]
    norm_num
  have hviol :
      lorentz1DCounterexampleCSP.constraint 0 lorentz1DCounterexampleWitness = -3 / 4 := by
    rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint,
      lorentz1DCounterexampleWitness_def, zero_sub, norm_neg, norm_smul,
      norm_euclideanSingle_one, Real.norm_eq_abs]
    norm_num
  rw [hinv3, hdist, hviol]
  constructor <;> norm_num

/-- Direct refutation of the Section 3 (lines 290–297) equivalence with naive radius `h⁻¹(r)`:
at `κ = 0`, `r = 3`, `0 ∉ gapOpenBall P 0 3 x` whereas the open ball of radius `h⁻¹(3)` around
`x` contains a violating configuration `x'`. -/
theorem not_mem_gapOpenBall_iff_naive_radius :
    ¬((0 : Fin 1) ∈ gapOpenBall lorentz1DCounterexampleCSP 0 3 lorentz1DCounterexamplePoint ↔
      ∃ x' : EuclideanSpace ℝ (Fin 1),
        ‖lorentz1DCounterexamplePoint - x'‖ < lorentz1DProfileInv 3 ∧
          lorentz1DCounterexampleCSP.constraint 0 x' < 0) := by
  intro hiff
  exact zero_notMem_lorentz1DCounterexample_gapOpenBall
    (hiff.mpr ⟨lorentz1DCounterexampleWitness, lorentz1DCounterexample_naive_radius_violated⟩)

/-- Under the corrected sharp radius `h⁻¹(κ + r) - h⁻¹(κ) = h⁻¹(3) - h⁻¹(0) = 2 - 1 = 1`,
no configuration in the open ball of radius `1` around `x = (12 / 5) e₀` violates `h⁰(x') ≥ 0`,
in agreement with `mem_gapOpenBall_iff_exists_violating_in_ball`. -/
theorem lorentz1DCounterexample_sharp_radius_safe :
    ∀ x' : EuclideanSpace ℝ (Fin 1),
      ‖lorentz1DCounterexamplePoint - x'‖ <
        lorentz1DProfileInv (0 + 3) - lorentz1DProfileInv 0 →
      0 ≤ lorentz1DCounterexampleCSP.constraint 0 x' := by
  intro x' hx'
  by_contra hlt
  push Not at hlt
  have hmono : StrictMonoOn lorentz1DProfile (Set.Ici (0 : ℝ)) := by
    intro a ha b hb hab
    rw [lorentz1DProfile_def, lorentz1DProfile_def]
    nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
  have hcorr :=
    (mem_gapOpenBall_iff_exists_violating_in_ball
      lorentz1DCounterexampleCSP (fun _ : Fin 1 ↦ 0) lorentz1DProfile lorentz1DProfileInv 0
      (fun y ↦ by
        rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint, lorentz1DProfile_def]
        ring)
      hmono
      (fun y hy ↦ by
        rw [lorentz1DProfile_def, lorentz1DProfileInv_def]
        rw [lorentz1DProfile_def] at hy
        rw [Real.sq_sqrt (by linarith : 0 ≤ y + 1)]
        ring)
      (fun y ↦ Real.sqrt_nonneg _)
      (fun y hy ↦ by
        rw [lorentz1DProfileInv_def]
        rw [lorentz1DProfile_def] at hy
        exact Real.sqrt_eq_zero_of_nonpos (by linarith : y + 1 ≤ 0))
      (by
        rw [lorentz1DProfileInv_def]
        norm_num)
      (by
        have hc := lorentz1DCounterexamplePoint_constraint
        rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint] at hc
        rw [lorentz1DProfile_def]
        linarith)).mpr
      ⟨x', hx', by
        rw [lorentz1DCounterexampleCSP_def, randomLorentzGasCSP_constraint] at hlt
        rw [lorentz1DProfile_def]
        linarith⟩
  exact zero_notMem_lorentz1DCounterexample_gapOpenBall hcorr

/-! ### Counterexample to the `D s₀²` coefficient in Section 3.5 Eq. (17) (line 662) -/

open scoped Matrix in
/-- For `D = 1` with zero constraint gradients `v = ![0, 0]`, `s = 0`, and `s₀ = 1`, the `(2 × 2)`
bordered inscribed-sphere Jacobian `M` has `wᵀ (M Mᵀ) w = (1 + 1) * 1² = 2 ≠ 1 = D * s₀²`,
confirming the `(D + 1) s₀²` coefficient in `quadForm_inscribedBordered_mul_transpose`
(Section 3.5, line 662; `README.md#formalization-notes` item 2). -/
theorem inscribedBordered_coeff_counterexample :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let s : EuclideanSpace ℝ (Fin 1) := 0
    let w : Fin 2 → ℝ := Fin.lastCases (1 : ℝ) (fun i ↦ s i)
    (∑ a : Fin 2, ∑ b : Fin 2,
      w a * (inscribedBorderedMatrix v * (inscribedBorderedMatrix v)ᵀ) a b * w b) = 2 ∧
    (∑ a : Fin 2, ∑ b : Fin 2,
      w a * (inscribedBorderedMatrix v * (inscribedBorderedMatrix v)ᵀ) a b * w b) ≠
      (1 : ℝ) * (1 : ℝ) ^ 2 := by
  intro v s w
  have hq := quadForm_inscribedBordered_mul_transpose v s 1
  dsimp only at hq
  have hzero : ∀ μ : Fin 2, @inner ℝ _ _ s (v μ) = 0 := by
    intro μ; simp [s]
  simp only [hzero, sq, mul_zero, sub_zero, Finset.sum_const_zero, add_zero] at hq
  norm_num at hq
  refine ⟨hq, ?_⟩
  rw [hq]
  norm_num

end Papers.arxiv_2510_12926

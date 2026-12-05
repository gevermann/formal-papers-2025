module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A parameterized
   block-splitting preconditioner for indefinite least squares problem", arXiv:2507.16938 (v3),
   https://arxiv.org/abs/2507.16938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.16938/README.md.
-/

public import Papers.arxiv_2507_16938.ExampleWitness

/-!
# Algebraic Sensitivity Counterexamples and Exact Identities (`IndLS-Revised.tex`)

This module formalizes concrete sensitivity counterexamples on Example 1 (`\label{Ex1}`) and
exact algebraic identities corresponding to Eq. (15) (`\label{PointPro}`) and the proof of
Theorem 2 (`\label{Thm2}`) in Davod Khojasteh Salkuyeh, *A parameterized block-splitting
preconditioner for indefinite least squares problem* (`arXiv:2507.16938v3`,
`IndLS-Revised.tex`). In `IndLS-Revised.tex`, both Eq. (15) (`x^(k+1) = P⁻¹ (-δ̂₁^(k) + b̂₁)`)
and Theorem 2's proof (`μ ≠ 0` and `μ α² - 4 α + 4 = 0`) are already stated in their exact
mathematically valid forms; this module retains perturbation counterexamples documenting why the
sign of `b̂₁` and the linear-in-`μ` exponent (which were misprinted in an earlier preprint
version) are essential:

1. **Point-wise PBS recurrence sign sensitivity (`\label{PointPro}`, Eq. (15))**:
   - Perturbing the first line of `pbsStep_eq_threeStep` to `-P⁻¹ (δ̂₁^(k) + b̂₁)` negates the
     right-hand side block `b̂₁ = A₁ᵀ b₁` relative to `ℳ_α⁻¹ (𝒩_α x^(k) + 𝐛)`, whose true
     first update is `P⁻¹ (b̂₁ - δ̂₁^(k))` (`pbsStep_eq_threeStep`).
   - `misprintedPbsStep` defines this perturbed map and
     `misprintedPbsStep_eq_pbsStep_iff` proves that over `ℝ` (assuming
     `IsUnit (A₁ᵀ * A₁)`) it equals `pbsStep` iff `A₁ᵀ *ᵥ b₁ = 0`.
   - On Example 1 (which satisfies full column rank, SPD Hessian, and `A₂ ≠ 0`),
     `ex1_misprintedPbsStep_zero_ne_pbsStep` and
     `ex1_misprintedPbsStep_sol_ne_and_not_tendsto` prove that for every `α : ℝ`, the
     perturbed update differs from `pbsStep` at the zero initial guess, fails to fix the
     exact solution `ex1PbsSol` of `\label{Eq06}`, and cannot converge to `ex1PbsSol`
     from any initial guess `x₀`.

2. **Tangent-discriminant sensitivity (`\label{Thm2}`)**:
   - Cancelling `μ ≠ 0` from `Δ = α² μ² - 4 (α - 1) μ = 0` yields `α² μ - 4 α + 4 = 0`
     (`pbsDiscriminant_eq_zero_iff`), matching `IndLS-Revised.tex`.
   - `pbsTangent_repaired_eq_zero` proves that `α₊ = 2 / (1 + √(1 - μ))` satisfies
     `α² μ - 4 α + 4 = 0` for all `μ ≤ 1`, while `pbsTangent_printed_eq_mul_ne_zero` and
     `ex1_thm2_printed_quadratic_ne_zero` show that for every `0 < μ < 1` — and concretely
     for Example 1 (`μ = pbsMuMax ex1A₁ ex1A₂`, `α = pbsAlphaOpt ex1A₁ ex1A₂`) — the
     quadratic-in-`μ` variant `α² μ² - 4 α + 4` evaluates to `α² μ (μ - 1) < 0 ≠ 0`.

## Main declarations

- `misprintedPbsStep`, `misprintedPbsStep_def`,
  `misprintedPbsStep_eq_pbsStep_iff`.
- `ex1PbsSol`, `ex1PbsSol_def`, `ex1PbsSol_eq_inv_mulVec`,
  `ex1_transpose_mulVec_rhs`, `ex1_misprintedPbsStep_zero_ne_pbsStep`,
  `ex1_misprintedPbsStep_sol_ne_and_not_tendsto`.
- `pbsDiscriminant_eq_zero_iff`, `pbsTangent_repaired_eq_zero`,
  `pbsTangent_repaired_alphaMinus_eq_zero`,
  `pbsTangent_printed_eq_mul_ne_zero`, `ex1_thm2_printed_quadratic_ne_zero`.

## Source correspondence

- `\label{PointPro}` (`IndLS-Revised.tex`, Eq. (15)): `misprintedPbsStep`,
  `misprintedPbsStep_eq_pbsStep_iff`, `ex1_misprintedPbsStep_zero_ne_pbsStep`,
  `ex1_misprintedPbsStep_sol_ne_and_not_tendsto`, exact identity in `pbsStep_eq_threeStep`.
- `\label{Thm2}` proof (`IndLS-Revised.tex`, Section 2): `pbsDiscriminant_eq_zero_iff`,
  `pbsTangent_repaired_eq_zero`, `pbsTangent_repaired_alphaMinus_eq_zero`,
  `pbsTangent_printed_eq_mul_ne_zero`, `ex1_thm2_printed_quadratic_ne_zero`.

## Formalization notes

See `Papers/arxiv-2507.16938/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2507_16938

open Filter Matrix

/-! ### 1. Sign Sensitivity of the Point-Wise PBS Recurrence (Eq. (15)) -/

section PointProErratum

variable {p q n R : Type*}

/-- Sign-perturbed point-wise PBS iteration (historical v1 sign flip relative to Eq. (15)),
where `x^(k+1) = -P⁻¹ *ᵥ (d₁ + A₁ᵀ *ᵥ b₁)` appears instead of `P⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - d₁)`. -/
noncomputable def misprintedPbsStep [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (b₁ : p → R) (b₂ : q → R) (v : (n ⊕ q) ⊕ n → R) : (n ⊕ q) ⊕ n → R :=
  let x := fun i ↦ v (Sum.inl (Sum.inl i))
  let d₁ := fun k ↦ v (Sum.inr k)
  let x' := -((A₁ᵀ * A₁)⁻¹ *ᵥ (d₁ + A₁ᵀ *ᵥ b₁))
  let δ₂' := (-α) • (A₂ *ᵥ x') + (α - 1) • (A₂ *ᵥ x) + b₂
  vec3 x' δ₂' (A₂ᵀ *ᵥ δ₂')

/-- Definitional unfolding of `misprintedPbsStep`. -/
theorem misprintedPbsStep_def [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (b₁ : p → R) (b₂ : q → R) (v : (n ⊕ q) ⊕ n → R) :
    misprintedPbsStep A₁ A₂ α b₁ b₂ v =
      let x := fun i ↦ v (Sum.inl (Sum.inl i))
      let d₁ := fun k ↦ v (Sum.inr k)
      let x' := -((A₁ᵀ * A₁)⁻¹ *ᵥ (d₁ + A₁ᵀ *ᵥ b₁))
      let δ₂' := (-α) • (A₂ *ᵥ x') + (α - 1) • (A₂ *ᵥ x) + b₂
      vec3 x' δ₂' (A₂ᵀ *ᵥ δ₂') := rfl

/-- Over `ℝ`, when `IsUnit (A₁ᵀ * A₁)`, `misprintedPbsStep` agrees with the exact
update `pbsStep` at `vec3 x δ₂ d₁` if and only if `A₁ᵀ *ᵥ b₁ = 0`. -/
theorem misprintedPbsStep_eq_pbsStep_iff [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n]
    {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ) (α : ℝ) (hP : IsUnit (A₁ᵀ * A₁))
    (b₁ : p → ℝ) (b₂ : q → ℝ) (x : n → ℝ) (δ₂ : q → ℝ) (d₁ : n → ℝ) :
    misprintedPbsStep A₁ A₂ α b₁ b₂ (vec3 x δ₂ d₁) =
        pbsStep A₁ A₂ α b₁ b₂ (vec3 x δ₂ d₁) ↔
      A₁ᵀ *ᵥ b₁ = 0 := by
  rw [misprintedPbsStep_def, pbsStep_eq_threeStep A₁ A₂ α hP]
  dsimp only
  simp only [vec3_inl_inl, vec3_inr]
  refine ⟨fun heq ↦ ?_, fun hb0 ↦ ?_⟩
  · have hx' : -((A₁ᵀ * A₁)⁻¹ *ᵥ (d₁ + A₁ᵀ *ᵥ b₁)) = (A₁ᵀ * A₁)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - d₁) :=
      (vec3_ext_iff.mp heq).1
    have hPdet : IsUnit (A₁ᵀ * A₁).det := (A₁ᵀ * A₁).isUnit_iff_isUnit_det.mp hP
    have hmul := congrArg ((A₁ᵀ * A₁) *ᵥ ·) hx'
    rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hPdet,
      one_mulVec, one_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] at hi
    simp only [Pi.zero_apply]
    linarith
  · have hfirst : -((A₁ᵀ * A₁)⁻¹ *ᵥ (d₁ + A₁ᵀ *ᵥ b₁)) = (A₁ᵀ * A₁)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - d₁) := by
      rw [hb0, add_zero, zero_sub, mulVec_neg]
    rw [hfirst]

/-- Exact block-system solution `vec3 x* (b₂ - A₂ x*) (A₂ᵀ (b₂ - A₂ x*))` of Example 1
(`\label{Eq06}`, `\label{Ex1}`). -/
noncomputable def ex1PbsSol : (Fin 3 ⊕ Fin 4) ⊕ Fin 3 → ℝ :=
  vec3 ex1Sol (ex1b₂ - ex1A₂ *ᵥ ex1Sol) (ex1A₂ᵀ *ᵥ (ex1b₂ - ex1A₂ *ᵥ ex1Sol))

/-- Definitional unfolding of `ex1PbsSol`. -/
theorem ex1PbsSol_def :
    ex1PbsSol = vec3 ex1Sol (ex1b₂ - ex1A₂ *ᵥ ex1Sol) (ex1A₂ᵀ *ᵥ (ex1b₂ - ex1A₂ *ᵥ ex1Sol)) :=
  rfl

/-- `ex1PbsSol` solves the Example 1 premultiplied block system `\label{Eq06}` and is a fixed point
of the repaired `pbsStep` for every `α : ℝ`. -/
theorem ex1PbsSol_eq_inv_mulVec :
    pbsSystemMatrix ex1A₁ ex1A₂ *ᵥ ex1PbsSol = pbsRhs ex1A₁ ex1b₁ ex1b₂ ∧
      ex1PbsSol = (pbsSystemMatrix ex1A₁ ex1A₂)⁻¹ *ᵥ pbsRhs ex1A₁ ex1b₁ ex1b₂ ∧
      ∀ α : ℝ, pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ ex1PbsSol = ex1PbsSol := by
  have hsys : pbsSystemMatrix ex1A₁ ex1A₂ *ᵥ ex1PbsSol = pbsRhs ex1A₁ ex1b₁ ex1b₂ := by
    rw [ex1PbsSol_def, pbsSystemMatrix_mulVec_eq_iff]
    exact ⟨rfl, rfl, ex1_normalEq⟩
  have hA : IsUnit (pbsSystemMatrix ex1A₁ ex1A₂) :=
    isUnit_pbsSystemMatrix_of_posDef ex1_posDef_hessian
  have hAdet : IsUnit (pbsSystemMatrix ex1A₁ ex1A₂).det :=
    (pbsSystemMatrix ex1A₁ ex1A₂).isUnit_iff_isUnit_det.mp hA
  have hinv : ex1PbsSol = (pbsSystemMatrix ex1A₁ ex1A₂)⁻¹ *ᵥ pbsRhs ex1A₁ ex1b₁ ex1b₂ := by
    have hmul := congrArg ((pbsSystemMatrix ex1A₁ ex1A₂)⁻¹ *ᵥ ·) hsys
    rwa [mulVec_mulVec, nonsing_inv_mul _ hAdet, one_mulVec] at hmul
  refine ⟨hsys, hinv, fun α ↦ ?_⟩
  rw [hinv, pbsStep_def]
  exact splittingStep_inv_mulVec (isMatrixSplitting_pbs ex1A₁ ex1A₂ α ex1_posDef_gram.isUnit) hA
    (pbsRhs ex1A₁ ex1b₁ ex1b₂)

/-- Exact Example 1 premultiplied right-hand block `ex1A₁ᵀ *ᵥ ex1b₁ = ![9, 6, 11]`. -/
theorem ex1_transpose_mulVec_rhs : ex1A₁ᵀ *ᵥ ex1b₁ = ![9, 6, 11] := by
  ext i
  fin_cases i <;>
    (simp [mulVec, dotProduct, Fin.sum_univ_three, ex1A₁_apply, ex1b₁_def]
     norm_num)

/-- **Example 1 sign-perturbation counterexample at the zero initial guess (Eq. (15))**: for every
`α : ℝ`, applying `misprintedPbsStep` to `0` yields `P⁻¹ *ᵥ (-![9, 6, 11])` rather than
`P⁻¹ *ᵥ ![9, 6, 11]`, so `misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 ≠ pbsStep ... 0`. -/
theorem ex1_misprintedPbsStep_zero_ne_pbsStep (α : ℝ) :
    (ex1A₁ᵀ * ex1A₁) *ᵥ
        (fun i ↦ misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 (Sum.inl (Sum.inl i))) =
        -![9, 6, 11] ∧
      (ex1A₁ᵀ * ex1A₁) *ᵥ
        (fun i ↦ pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 (Sum.inl (Sum.inl i))) = ![9, 6, 11] ∧
      misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 ≠
        pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 := by
  have hP := ex1_posDef_gram.isUnit
  have hPdet : IsUnit (ex1A₁ᵀ * ex1A₁).det := (ex1A₁ᵀ * ex1A₁).isUnit_iff_isUnit_det.mp hP
  have h0 : (0 : (Fin 3 ⊕ Fin 4) ⊕ Fin 3 → ℝ) = vec3 0 0 0 := vec3_zero.symm
  have hL : (ex1A₁ᵀ * ex1A₁) *ᵥ
      (fun i ↦ misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 (Sum.inl (Sum.inl i))) =
      -![9, 6, 11] := by
    rw [misprintedPbsStep_def]
    dsimp only
    rw [show (fun k : Fin 3 ↦ (0 : (Fin 3 ⊕ Fin 4) ⊕ Fin 3 → ℝ) (Sum.inr k)) = 0 from rfl,
      zero_add]
    simp only [vec3_inl_inl, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hPdet, one_mulVec,
      ex1_transpose_mulVec_rhs]
  have hR : (ex1A₁ᵀ * ex1A₁) *ᵥ
      (fun i ↦ pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 (Sum.inl (Sum.inl i))) = ![9, 6, 11] := by
    rw [h0, pbsStep_eq_threeStep ex1A₁ ex1A₂ α hP]
    simp only [sub_zero, vec3_inl_inl, mulVec_mulVec, mul_nonsing_inv _ hPdet, one_mulVec,
      ex1_transpose_mulVec_rhs]
  have hne : misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 ≠
      pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ 0 := by
    intro heq
    have hcon := hL.symm.trans
      (congrArg (fun u ↦ (ex1A₁ᵀ * ex1A₁) *ᵥ (fun i ↦ u (Sum.inl (Sum.inl i)))) heq) |>.trans hR
    have h00 := congrFun hcon 0
    simp only [Pi.neg_apply, Matrix.cons_val_zero] at h00
    norm_num at h00
  exact ⟨hL, hR, hne⟩

/-- **Example 1 sign-perturbation fixed-point and convergence failure (Eq. (15))**: for every
`α : ℝ`, `misprintedPbsStep` fails to fix the exact solution `ex1PbsSol` and consequently its
iterates cannot converge to `ex1PbsSol` from any initial guess `x₀`. -/
theorem ex1_misprintedPbsStep_sol_ne_and_not_tendsto (α : ℝ) :
    misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ ex1PbsSol ≠ ex1PbsSol ∧
      ∀ x₀ : (Fin 3 ⊕ Fin 4) ⊕ Fin 3 → ℝ,
        ¬ Tendsto (fun k : ℕ ↦ (misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂)^[k] x₀) atTop
          (nhds ex1PbsSol) := by
  have hP := ex1_posDef_gram.isUnit
  have hfix : pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ ex1PbsSol = ex1PbsSol :=
    ex1PbsSol_eq_inv_mulVec.2.2 α
  have hne : misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ ex1PbsSol ≠ ex1PbsSol := by
    intro hmis
    have heq : misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ ex1PbsSol =
        pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ ex1PbsSol := hmis.trans hfix.symm
    rw [ex1PbsSol_def, misprintedPbsStep_eq_pbsStep_iff ex1A₂ α hP,
      ex1_transpose_mulVec_rhs] at heq
    have h00 := congrFun heq 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h00
    norm_num at h00
  refine ⟨hne, fun x₀ htend ↦ ?_⟩
  have hcont : Continuous (misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂) := by
    rw [continuous_pi_iff]
    intro i
    rcases i with (i | j) | k
    · simp only [misprintedPbsStep_def, vec3_inl_inl]
      fun_prop
    · simp only [misprintedPbsStep_def, vec3_inl_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [misprintedPbsStep_def, vec3_inr]
      fun_prop
  have htend_succ : Tendsto
      (fun k : ℕ ↦ misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂
        ((misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂)^[k] x₀))
      atTop (nhds (misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂ ex1PbsSol)) :=
    (hcont.tendsto ex1PbsSol).comp htend
  have htend_shift : Tendsto
      (fun k : ℕ ↦ (misprintedPbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂)^[k + 1] x₀)
      atTop (nhds ex1PbsSol) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  simp_rw [← Function.iterate_succ_apply'] at htend_succ
  exact hne (tendsto_nhds_unique htend_succ htend_shift)

end PointProErratum

/-! ### 2. Discriminant and Tangent-Equation Sensitivity in Theorem 2 -/

section Theorem2Erratum

/-- **Exact tangent equation (`\label{Thm2}`, `IndLS-Revised.tex`)**: for `μ ≠ 0`, vanishing of
the discriminant `Δ = α ^ 2 * μ ^ 2 - 4 * (α - 1) * μ = 0` is equivalent to
`α ^ 2 * μ - 4 * α + 4 = 0` (rather than the quadratic-in-`μ` variant `α ^ 2 * μ ^ 2 - 4 * α + 4
= 0`). -/
theorem pbsDiscriminant_eq_zero_iff (α : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    α ^ 2 * μ ^ 2 - 4 * (α - 1) * μ = 0 ↔ α ^ 2 * μ - 4 * α + 4 = 0 := by
  have hfac : α ^ 2 * μ ^ 2 - 4 * (α - 1) * μ = μ * (α ^ 2 * μ - 4 * α + 4) := by ring
  rw [hfac, mul_eq_zero]
  exact or_iff_right_of_imp fun h ↦ absurd h hμ

/-- For every `μ ≤ 1`, `α₊ = 2 / (1 + √(1 - μ))` is an exact root of the tangent
equation `α ^ 2 * μ - 4 * α + 4 = 0`. -/
theorem pbsTangent_repaired_eq_zero {μ : ℝ} (hμ : μ ≤ 1) :
    let α : ℝ := 2 / (1 + Real.sqrt (1 - μ))
    α ^ 2 * μ - 4 * α + 4 = 0 := by
  dsimp only
  set s : ℝ := Real.sqrt (1 - μ)
  have hs_sq : s ^ 2 = 1 - μ := Real.sq_sqrt (sub_nonneg.mpr hμ)
  have h1s_pos : 0 < 1 + s := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  field_simp [h1s_pos.ne']
  nlinarith [hs_sq]

/-- For every `0 < μ ≤ 1`, `α₋ = 2 / (1 - √(1 - μ))` is also an exact root of the tangent
equation `α ^ 2 * μ - 4 * α + 4 = 0`. -/
theorem pbsTangent_repaired_alphaMinus_eq_zero {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    let α : ℝ := 2 / (1 - Real.sqrt (1 - μ))
    α ^ 2 * μ - 4 * α + 4 = 0 := by
  dsimp only
  set s : ℝ := Real.sqrt (1 - μ)
  have hs_sq : s ^ 2 = 1 - μ := Real.sq_sqrt (sub_nonneg.mpr hμ1)
  have hs_lt : s < 1 := by
    have hnn : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith [hs_sq, hμ0]
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  field_simp [h1s_pos.ne']
  nlinarith [hs_sq]

/-- Whenever `0 < μ < 1` and `α` solves the exact tangent equation `α ^ 2 * μ - 4 * α + 4 = 0`,
the quadratic-in-`μ` variant `α ^ 2 * μ ^ 2 - 4 * α + 4 = 0` fails: its left-hand side equals
`α ^ 2 * μ * (μ - 1) < 0`. -/
theorem pbsTangent_printed_eq_mul_ne_zero {α μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hrep : α ^ 2 * μ - 4 * α + 4 = 0) :
    α ≠ 0 ∧ α ^ 2 * μ ^ 2 - 4 * α + 4 = α ^ 2 * μ * (μ - 1) ∧
      α ^ 2 * μ ^ 2 - 4 * α + 4 < 0 ∧ α ^ 2 * μ ^ 2 - 4 * α + 4 ≠ 0 := by
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hrep
    norm_num at hrep
  have hid : α ^ 2 * μ ^ 2 - 4 * α + 4 = α ^ 2 * μ * (μ - 1) := by linear_combination hrep
  have hneg : α ^ 2 * μ ^ 2 - 4 * α + 4 < 0 := by
    rw [hid]
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero hα0) hμ0) (sub_neg.mpr hμ1)
  exact ⟨hα0, hid, hneg, hneg.ne⟩

/-- **Example 1 tangent-discriminant sensitivity witness (Theorem 2)**: on Example 1,
`μ = pbsMuMax ex1A₁ ex1A₂` satisfies `0 < μ < 1` (`μ ≠ 0`), `α = pbsAlphaOpt ex1A₁ ex1A₂`
satisfies the exact tangent equation `α ^ 2 * μ - 4 * α + 4 = 0` and vanishing discriminant
`α ^ 2 * μ ^ 2 - 4 * (α - 1) * μ = 0`, whereas the quadratic-in-`μ` variant evaluates strictly
negative: `α ^ 2 * μ ^ 2 - 4 * α + 4 < 0 ≠ 0`. -/
theorem ex1_thm2_printed_quadratic_ne_zero :
    let μ := pbsMuMax ex1A₁ ex1A₂
    let α := pbsAlphaOpt ex1A₁ ex1A₂
    0 < μ ∧ μ < 1 ∧ μ ≠ 0 ∧
      α ^ 2 * μ - 4 * α + 4 = 0 ∧
      α ^ 2 * μ ^ 2 - 4 * (α - 1) * μ = 0 ∧
      α ^ 2 * μ ^ 2 - 4 * α + 4 = α ^ 2 * μ * (μ - 1) ∧
      α ^ 2 * μ ^ 2 - 4 * α + 4 < 0 ∧
      α ^ 2 * μ ^ 2 - 4 * α + 4 ≠ 0 := by
  dsimp only
  have hμ0 : 0 < pbsMuMax ex1A₁ ex1A₂ := (pbsMuMax_pos_iff ex1_rank_eq).mpr ex1_right_ne_zero
  have hμ1 : pbsMuMax ex1A₁ ex1A₂ < 1 := (pbsMuMax_mem_Ico ex1_rank_eq ex1_posDef_hessian).2
  have hrep : pbsAlphaOpt ex1A₁ ex1A₂ ^ 2 * pbsMuMax ex1A₁ ex1A₂ -
      4 * pbsAlphaOpt ex1A₁ ex1A₂ + 4 = 0 := by
    rw [pbsAlphaOpt_def]
    exact pbsTangent_repaired_eq_zero hμ1.le
  have hdisc : pbsAlphaOpt ex1A₁ ex1A₂ ^ 2 * pbsMuMax ex1A₁ ex1A₂ ^ 2 -
      4 * (pbsAlphaOpt ex1A₁ ex1A₂ - 1) * pbsMuMax ex1A₁ ex1A₂ = 0 :=
    (pbsDiscriminant_eq_zero_iff (pbsAlphaOpt ex1A₁ ex1A₂) hμ0.ne').mpr hrep
  obtain ⟨_, hid, hneg, hne⟩ := pbsTangent_printed_eq_mul_ne_zero hμ0 hμ1 hrep
  exact ⟨hμ0, hμ1, hμ0.ne', hrep, hdisc, hid, hneg, hne⟩

end Theorem2Erratum

end Papers.arxiv_2507_16938

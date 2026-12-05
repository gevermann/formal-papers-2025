module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kacprzak, Francois Kamper, Michael
   W. Heiss, Gianluca Janka, Ann M. Dillner, Satoshi Takahama, "Scalable Approximate Algorithms
   for Optimal Transport Linear Models", arXiv:2504.04609 (v1),
   https://arxiv.org/abs/2504.04609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04609.Basic
public import Papers.arxiv_2504_04609.MarginalProx
public import Papers.arxiv_2504_04609.SpanProjectionMM
public import TauCeti.Data.Matrix.Sinkhorn.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertW

/-!
# Scaling Algorithm for Optimal Transport Linear Models

This module formalizes Algorithm 1 (`alg:otlm`) from Kacprzak, Kamper, Heiss, Janka, Dillner,
and Takahama (`arXiv:2504.04609v1`, Section 4.1) under standard Lean axioms, together with its
positivity and marginal invariants, fixed-point characterization, balanced Sinkhorn reduction,
and counterexamples documenting typographical formulas in Tables 1 and 2.

## Main declarations

- `OTLMState`, `otlmStep`, `otlmIterate`, and `otlmPlan`: state `(u₁, w)`, single MM-Sinkhorn
  scaling update, `n`-step iteration, and induced diagonal-scaling transport plan.
- `otlmStep_pos` and `otlmIterate_pos`: strict positivity preservation along Algorithm 1.
- `otlmHalfPlan_rowSum` and `otlmStep_plan_colSum`: exact marginal satisfaction after the source
  and target Sinkhorn scaling updates.
- `otlmStep_fixedPoint_isDiagonalScaling_and_hasMarginals`: fixed-point characterization of
  Algorithm 1 in terms of `Matrix.IsDiagonalScaling` and `Matrix.HasMarginals`.
- `otlmStep_balanced_eq_sinkhornStep`: reduction of the `u₁` update to `Matrix.sinkhornStep`
  in the balanced marginal datafit case `proxL _ y = y`.
- `table2_l2_formula_counterexample`, `table2_elasticNet_formula_counterexample`,
  `table1_poisson_functional_inv_counterexample`, and `table2_l1_formula_counterexample`: explicit
  counterexamples to the printed Table 1 and Table 2 formulas in `arXiv:2504.04609v1`.
- `otlmStep_ridge_l2_invariants` and `otlmStep_ridge_l2_fin2_nonvacuous`: end-to-end
  instantiation of Algorithm 1 with `wMML2` and `l2DatafitProx` plus a `Fin 2 × Fin 2` witness.

## Source correspondence

- `otlm.tex`, Algorithm 1 (`alg:otlm`, lines 357–377): `OTLMState`, `otlmStep`, `otlmIterate`,
  `otlmPlan`, `otlmStep_pos`, `otlmHalfPlan_rowSum`, `otlmStep_plan_colSum`,
  `otlmStep_fixedPoint_isDiagonalScaling_and_hasMarginals`, `otlmStep_balanced_eq_sinkhornStep`,
  `otlmStep_ridge_l2_invariants`, `otlmStep_ridge_l2_fin2_nonvacuous`.
- `otlm.tex`, Table 1 (`tab:prox`, lines 306–314) & Table 2 (`tab:prox_nnsx`, lines 339, 343, 347):
  `table2_l2_formula_counterexample`, `table2_elasticNet_formula_counterexample`,
  `table1_poisson_functional_inv_counterexample`, `table2_l1_formula_counterexample`.
-/

public section

namespace Papers.arxiv_2504_04609

open scoped Matrix BigOperators

section Algorithm1

/-- Iterate state `(u₁, w)` of the OTLM scaling algorithm (`otlm.tex`, Algorithm 1). -/
@[ext]
structure OTLMState (ι μ : Type*) where
  /-- Source-side Sinkhorn scaling vector `u₁`. -/
  u₁ : ι → ℝ
  /-- Non-negative dictionary weights `w`. -/
  w : μ → ℝ

variable {ι μ : Type*}

/-- Single iteration of Algorithm 1 (`otlm.tex`, lines 365–370): computes normalized MM weights
`Z = mmAuxWeights X st.w`, updates dictionary weights `w' = wStep (K *ᵥ st.u₁) Z X`, updates
target scaling `u₂' = K.sinkhornUpdate (X *ᵥ w') st.u₁`, evaluates the target KL proximal step
`v₂' = proxL (Kᵀ *ᵥ u₂') y`, and updates source scaling `u₁' = Kᵀ.sinkhornUpdate v₂' u₂'`. -/
@[expose] noncomputable def otlmStep [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (st : OTLMState ι μ) : OTLMState ι μ :=
  let Z := mmAuxWeights X st.w
  let w' := wStep (K *ᵥ st.u₁) Z X
  let u₂' := K.sinkhornUpdate (X *ᵥ w') st.u₁
  let v₂' := proxL (Kᵀ *ᵥ u₂') y
  let u₁' := Kᵀ.sinkhornUpdate v₂' u₂'
  ⟨u₁', w'⟩

theorem otlmStep_def [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (st : OTLMState ι μ) :
    otlmStep K X y wStep proxL st =
      let Z := mmAuxWeights X st.w
      let w' := wStep (K *ᵥ st.u₁) Z X
      let u₂' := K.sinkhornUpdate (X *ᵥ w') st.u₁
      let v₂' := proxL (Kᵀ *ᵥ u₂') y
      let u₁' := Kᵀ.sinkhornUpdate v₂' u₂'
      ⟨u₁', w'⟩ :=
  rfl

@[simp]
theorem otlmStep_w [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (st : OTLMState ι μ) :
    (otlmStep K X y wStep proxL st).w = wStep (K *ᵥ st.u₁) (mmAuxWeights X st.w) X :=
  rfl

@[simp]
theorem otlmStep_u₁ [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (st : OTLMState ι μ) :
    (otlmStep K X y wStep proxL st).u₁ =
      let w' := wStep (K *ᵥ st.u₁) (mmAuxWeights X st.w) X
      let u₂' := K.sinkhornUpdate (X *ᵥ w') st.u₁
      Kᵀ.sinkhornUpdate (proxL (Kᵀ *ᵥ u₂') y) u₂' :=
  rfl

/-- `n`-step iterate `(otlmStep K X y wStep proxL)^[n] st` of Algorithm 1. -/
@[expose] noncomputable def otlmIterate [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (n : ℕ) (st : OTLMState ι μ) : OTLMState ι μ :=
  (otlmStep K X y wStep proxL)^[n] st

theorem otlmIterate_def [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (n : ℕ) (st : OTLMState ι μ) :
    otlmIterate K X y wStep proxL n st = (otlmStep K X y wStep proxL)^[n] st :=
  rfl

@[simp]
theorem otlmIterate_zero [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (st : OTLMState ι μ) :
    otlmIterate K X y wStep proxL 0 st = st :=
  rfl

@[simp]
theorem otlmIterate_succ [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (n : ℕ) (st : OTLMState ι μ) :
    otlmIterate K X y wStep proxL (n + 1) st =
      otlmStep K X y wStep proxL (otlmIterate K X y wStep proxL n st) :=
  Function.iterate_succ_apply' _ n st

/-- Transport plan `Q = K ⊙ u₁ u₂ᵀ` induced by an OTLM iterate state `st = (u₁, w)` with
`u₂ = K.sinkhornUpdate (X *ᵥ st.w) st.u₁` (`otlm.tex`, Algorithm 1, line 372). -/
@[expose] noncomputable def otlmPlan [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (st : OTLMState ι μ) : Matrix ι ι ℝ :=
  let u₂ := K.sinkhornUpdate (X *ᵥ st.w) st.u₁
  Matrix.of fun i j ↦ st.u₁ i * K i j * u₂ j

theorem otlmPlan_def [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (st : OTLMState ι μ) :
    otlmPlan K X st =
      let u₂ := K.sinkhornUpdate (X *ᵥ st.w) st.u₁
      Matrix.of fun i j ↦ st.u₁ i * K i j * u₂ j :=
  rfl

@[simp]
theorem otlmPlan_apply [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (st : OTLMState ι μ) (i j : ι) :
    otlmPlan K X st i j = st.u₁ i * K i j * K.sinkhornUpdate (X *ᵥ st.w) st.u₁ j :=
  rfl

private theorem mulVec_pos_of_pos [Fintype ι] [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : ∀ i j, 0 < K i j) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (i : ι) :
    0 < (K *ᵥ u) i := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (hu j)) Finset.univ_nonempty

private theorem mulVec_pos_of_nonneg_exists_ne_zero [Fintype μ] {X : Matrix ι μ ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hX_row : ∀ i, ∃ j, X i j ≠ 0)
    {w : μ → ℝ} (hw : ∀ j, 0 < w j) (i : ι) :
    0 < (X *ᵥ w) i := by
  obtain ⟨j₀, hj₀⟩ := hX_row i
  have hXij₀ : 0 < X i j₀ := lt_of_le_of_ne (hX i j₀) (Ne.symm hj₀)
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hX i j) (hw j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hXij₀ (hw j₀)⟩

/-- Strict positivity preservation across a single step of Algorithm 1 (`otlm.tex`, Algorithm 1). -/
theorem otlmStep_pos [Fintype ι] [Nonempty ι] [Fintype μ]
    {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 < K i j)
    {X : Matrix ι μ ℝ} (hX : ∀ i j, 0 ≤ X i j) (hX_row : ∀ i, ∃ j, X i j ≠ 0)
    (y : ι → ℝ)
    {wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ}
    (hwStep : ∀ (s : ι → ℝ) (Z : Matrix ι μ ℝ),
      (∀ i, 0 < s i) → (∀ i j, 0 ≤ Z i j) → (∀ i, ∑ j, Z i j = 1) → ∀ j, 0 < wStep s Z X j)
    {proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
    (hproxL : ∀ s : ι → ℝ, (∀ j, 0 < s j) → ∀ j, 0 < proxL s y j)
    {st : OTLMState ι μ} (hu₁ : ∀ i, 0 < st.u₁ i) (hw : ∀ j, 0 < st.w j) :
    (∀ i, 0 < (otlmStep K X y wStep proxL st).u₁ i) ∧
      (∀ j, 0 < (otlmStep K X y wStep proxL st).w j) := by
  have hKu₁ : ∀ i, 0 < (K *ᵥ st.u₁) i := mulVec_pos_of_pos hK hu₁
  have hXw : ∀ i, 0 < (X *ᵥ st.w) i := mulVec_pos_of_nonneg_exists_ne_zero hX hX_row hw
  have hZ0 : ∀ i j, 0 ≤ mmAuxWeights X st.w i j :=
    fun i j ↦ mmAuxWeights_nonneg hX (fun k ↦ (hw k).le) i j
  have hZ1 : ∀ i, ∑ j, mmAuxWeights X st.w i j = 1 :=
    fun i ↦ sum_mmAuxWeights_row (hXw i).ne'
  have hw' : ∀ j, 0 < (otlmStep K X y wStep proxL st).w j := hwStep _ _ hKu₁ hZ0 hZ1
  have hXw' : ∀ i, 0 < (X *ᵥ (otlmStep K X y wStep proxL st).w) i :=
    mulVec_pos_of_nonneg_exists_ne_zero hX hX_row hw'
  set u₂' := K.sinkhornUpdate (X *ᵥ (otlmStep K X y wStep proxL st).w) st.u₁
  have hu₂' : ∀ i, 0 < u₂' i := Matrix.sinkhornUpdate_pos hK hXw' hu₁
  have hKT : ∀ i j, 0 < Kᵀ i j := fun i j ↦ hK j i
  have hKTu₂' : ∀ j, 0 < (Kᵀ *ᵥ u₂') j := mulVec_pos_of_pos hKT hu₂'
  have hv₂' : ∀ j, 0 < proxL (Kᵀ *ᵥ u₂') y j := hproxL _ hKTu₂'
  refine ⟨fun i ↦ ?_, hw'⟩
  rw [otlmStep_u₁]
  exact Matrix.sinkhornUpdate_pos hKT hv₂' hu₂' i

/-- Strict positivity preservation across `n` steps of Algorithm 1. -/
theorem otlmIterate_pos [Fintype ι] [Nonempty ι] [Fintype μ]
    {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 < K i j)
    {X : Matrix ι μ ℝ} (hX : ∀ i j, 0 ≤ X i j) (hX_row : ∀ i, ∃ j, X i j ≠ 0)
    (y : ι → ℝ)
    {wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ}
    (hwStep : ∀ (s : ι → ℝ) (Z : Matrix ι μ ℝ),
      (∀ i, 0 < s i) → (∀ i j, 0 ≤ Z i j) → (∀ i, ∑ j, Z i j = 1) → ∀ j, 0 < wStep s Z X j)
    {proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
    (hproxL : ∀ s : ι → ℝ, (∀ j, 0 < s j) → ∀ j, 0 < proxL s y j)
    {st : OTLMState ι μ} (hu₁ : ∀ i, 0 < st.u₁ i) (hw : ∀ j, 0 < st.w j) (n : ℕ) :
    (∀ i, 0 < (otlmIterate K X y wStep proxL n st).u₁ i) ∧
      (∀ j, 0 < (otlmIterate K X y wStep proxL n st).w j) := by
  induction n with
  | zero => exact ⟨hu₁, hw⟩
  | succ n ih =>
    rw [otlmIterate_succ]
    exact otlmStep_pos hK hX hX_row y hwStep hproxL ih.1 ih.2

/-- After the source update `u₂' = K.sinkhornUpdate (X *ᵥ w') st.u₁`, the intermediate scaling
matrix `Matrix.of fun i j ↦ u₂' i * K i j * st.u₁ j` has row sums identically equal to `X *ᵥ w'`
whenever `(K *ᵥ st.u₁) i ≠ 0` (and for symmetric `K`, `Matrix.of fun i j ↦ st.u₁ i * K i j * u₂' j`
has column sums equal to `X *ᵥ w'`). -/
theorem otlmHalfPlan_rowSum [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (w' : μ → ℝ) (u₁ : ι → ℝ)
    {i : ι} (hKu₁ : (K *ᵥ u₁) i ≠ 0) :
    let u₂' := K.sinkhornUpdate (X *ᵥ w') u₁
    ∑ j, (Matrix.of fun r c ↦ u₂' r * K r c * u₁ c) i j = (X *ᵥ w') i := by
  dsimp only [Matrix.of_apply]
  exact Matrix.sum_sinkhornUpdate_mul_mul K (X *ᵥ w') u₁ hKu₁

/-- After the target update `u₁' = Kᵀ.sinkhornUpdate v₂' u₂'`, the updated scaling matrix
`Matrix.of fun i j ↦ u₂' i * K i j * u₁' j` has column sums identically equal to
`v₂' = proxL (Kᵀ *ᵥ u₂') y` whenever `(Kᵀ *ᵥ u₂') j ≠ 0`. -/
theorem otlmStep_plan_colSum [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (st : OTLMState ι μ) {j : ι}
    (hKTu₂' : (Kᵀ *ᵥ K.sinkhornUpdate (X *ᵥ (otlmStep K X y wStep proxL st).w) st.u₁) j ≠ 0) :
    let st' := otlmStep K X y wStep proxL st
    let u₂' := K.sinkhornUpdate (X *ᵥ st'.w) st.u₁
    ∑ i, (Matrix.of fun r c ↦ u₂' r * K r c * st'.u₁ c) i j = proxL (Kᵀ *ᵥ u₂') y j := by
  dsimp only [Matrix.of_apply]
  set u₂' := K.sinkhornUpdate (X *ᵥ (otlmStep K X y wStep proxL st).w) st.u₁
  have hsum : ∑ i, (otlmStep K X y wStep proxL st).u₁ j * Kᵀ j i * u₂' i =
      proxL (Kᵀ *ᵥ u₂') y j := by
    rw [otlmStep_u₁]
    exact Matrix.sum_sinkhornUpdate_mul_mul Kᵀ (proxL (Kᵀ *ᵥ u₂') y) u₂' hKTu₂'
  calc
    ∑ i, u₂' i * K i j * (otlmStep K X y wStep proxL st).u₁ j
      = ∑ i, (otlmStep K X y wStep proxL st).u₁ j * Kᵀ j i * u₂' i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.transpose_apply]
          ring
    _ = proxL (Kᵀ *ᵥ u₂') y j := hsum

/-- Fixed-point characterization of Algorithm 1: at any fixed point
`otlmStep K X y wStep proxL st = st` with non-vanishing denominators,
`Q' := Matrix.of fun i j ↦ u₂ i * K i j * st.u₁ j` satisfies
`Matrix.IsDiagonalScaling Q' K u₂ st.u₁` and
`Matrix.HasMarginals Q' (X *ᵥ st.w) (proxL (Kᵀ *ᵥ u₂) y)`. -/
theorem otlmStep_fixedPoint_isDiagonalScaling_and_hasMarginals [Fintype ι] [Fintype μ]
    {K : Matrix ι ι ℝ} {X : Matrix ι μ ℝ} {y : ι → ℝ}
    {wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ}
    {proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
    {st : OTLMState ι μ} (hfix : otlmStep K X y wStep proxL st = st)
    (hKu₁ : ∀ i, (K *ᵥ st.u₁) i ≠ 0)
    (hKTu₂ : ∀ j, (Kᵀ *ᵥ K.sinkhornUpdate (X *ᵥ st.w) st.u₁) j ≠ 0) :
    let u₂ := K.sinkhornUpdate (X *ᵥ st.w) st.u₁
    let Q := Matrix.of fun i j ↦ u₂ i * K i j * st.u₁ j
    Matrix.IsDiagonalScaling Q K u₂ st.u₁ ∧
      Matrix.HasMarginals Q (X *ᵥ st.w) (proxL (Kᵀ *ᵥ u₂) y) := by
  dsimp only
  set u₂ := K.sinkhornUpdate (X *ᵥ st.w) st.u₁
  have hw_eq : (otlmStep K X y wStep proxL st).w = st.w := congrArg OTLMState.w hfix
  have hu₁_eq : (otlmStep K X y wStep proxL st).u₁ = st.u₁ := congrArg OTLMState.u₁ hfix
  refine ⟨(Matrix.isDiagonalScaling_def _ _ _ _).mpr fun i j ↦ rfl, ?_⟩
  rw [Matrix.hasMarginals_def]
  refine ⟨fun i ↦ otlmHalfPlan_rowSum K X st.w st.u₁ (hKu₁ i), fun j ↦ ?_⟩
  have hcol := otlmStep_plan_colSum K X y wStep proxL st (j := j) (by rw [hw_eq]; exact hKTu₂ j)
  dsimp only [Matrix.of_apply] at hcol
  simpa only [Matrix.of_apply, hw_eq, hu₁_eq] using hcol

/-- For symmetric Gibbs kernels `K.IsSymm`, `otlmPlan K X st` at a fixed point of Algorithm 1
satisfies `Matrix.IsDiagonalScaling` and `Matrix.HasMarginals` with marginals
`proxL (Kᵀ *ᵥ u₂) y` and `X *ᵥ st.w`. -/
theorem otlmStep_fixedPoint_otlmPlan_symm [Fintype ι] [Fintype μ]
    {K : Matrix ι ι ℝ} (hKsymm : K.IsSymm) {X : Matrix ι μ ℝ} {y : ι → ℝ}
    {wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ}
    {proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
    {st : OTLMState ι μ} (hfix : otlmStep K X y wStep proxL st = st)
    (hKu₁ : ∀ i, (K *ᵥ st.u₁) i ≠ 0)
    (hKTu₂ : ∀ j, (Kᵀ *ᵥ K.sinkhornUpdate (X *ᵥ st.w) st.u₁) j ≠ 0) :
    let u₂ := K.sinkhornUpdate (X *ᵥ st.w) st.u₁
    let Q := otlmPlan K X st
    Matrix.IsDiagonalScaling Q K st.u₁ u₂ ∧
      Matrix.HasMarginals Q (proxL (Kᵀ *ᵥ u₂) y) (X *ᵥ st.w) := by
  dsimp only
  set u₂ := K.sinkhornUpdate (X *ᵥ st.w) st.u₁
  obtain ⟨_, hmarg⟩ := otlmStep_fixedPoint_isDiagonalScaling_and_hasMarginals hfix hKu₁ hKTu₂
  rw [Matrix.hasMarginals_def] at hmarg ⊢
  refine ⟨(Matrix.isDiagonalScaling_def _ _ _ _).mpr fun i j ↦ rfl, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hcol := hmarg.2 i
    dsimp only [Matrix.of_apply] at hcol
    calc
      ∑ j, otlmPlan K X st i j
        = ∑ j, u₂ j * K j i * st.u₁ i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [otlmPlan_apply, hKsymm.apply j i]
            ring
      _ = proxL (Kᵀ *ᵥ u₂) y i := hcol
  · have hrow := hmarg.1 j
    dsimp only [Matrix.of_apply] at hrow
    calc
      ∑ i, otlmPlan K X st i j
        = ∑ i, u₂ j * K j i * st.u₁ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [otlmPlan_apply, hKsymm.apply j i]
            ring
      _ = (X *ᵥ st.w) j := hrow

/-- In the balanced datafit case `L = ι_{=}(· | y)` (`proxL _ y = y`, Table 1, line 299), the
`u₁` update of Algorithm 1 coincides with `Matrix.sinkhornStep` from
`TauCeti.Data.Matrix.Sinkhorn.Basic`. -/
theorem otlmStep_balanced_eq_sinkhornStep [Fintype ι] [Fintype μ]
    (K : Matrix ι ι ℝ) (X : Matrix ι μ ℝ) (y : ι → ℝ)
    (wStep : (ι → ℝ) → Matrix ι μ ℝ → Matrix ι μ ℝ → μ → ℝ)
    (proxL : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (hbal : ∀ s : ι → ℝ, proxL s y = y)
    (st : OTLMState ι μ) :
    let w' := wStep (K *ᵥ st.u₁) (mmAuxWeights X st.w) X
    (otlmStep K X y wStep proxL st).u₁ = Kᵀ.sinkhornStep y (X *ᵥ w') st.u₁ := by
  dsimp only
  rw [otlmStep_u₁]
  dsimp only
  rw [hbal, Matrix.sinkhornStep_def, Matrix.transpose_transpose]

end Algorithm1

section ErrataCounterexamples

private theorem half_lt_lambertW_one : (1 / 2 : ℝ) < Real.lambertW 1 := by
  have h1 : (-Real.exp (-1) : ℝ) < 1 := by
    have hexp : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  have hlt : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
    have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      linarith
    have hehalf : Real.exp (1 / 2) < 2 := by
      rw [← inv_inv (Real.exp (1 / 2)), ← Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos (-(1 / 2 : ℝ))) (by norm_num)]
      linarith
    linarith
  by_contra hle
  push Not at hle
  have hle' := (Real.lambertW_le_iff h1.le (by norm_num)).mp hle
  linarith

private theorem lambertW_exp_neg_one_lt_half : Real.lambertW (Real.exp (-1)) < (1 / 2 : ℝ) := by
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1 : (-Real.exp (-1) : ℝ) ≤ Real.exp (-1) := by linarith
  have hlt : Real.exp (-1) < (1 / 2 : ℝ) * Real.exp (1 / 2) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hehalf : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  by_contra hle
  push Not at hle
  have hle' := (Real.le_lambertW_iff h1 (by norm_num)).mp hle
  linarith

/-- Counterexample to Table 2, row 3 (`otlm.tex`, line 343, squared `ℓ₂` MM weight update):
for `N = M = 1`, `X = 1`, `Z = 1`, `y = 1`, `ε = 1`, `α = 1`, the true stationary point
`w* = Real.lambertW 1` satisfies `Real.log w* + w* = 0` and `1 / 2 < w*`, whereas Table 2's
printed formula evaluates to `Real.lambertW (Real.exp (-1)) < 1 / 2` and therefore fails to
solve the stationarity condition. -/
theorem table2_l2_formula_counterexample :
    let wStar := Real.lambertW 1
    let wTable2 :=
      (1 / 1 : ℝ) * 1 * Real.lambertW ((1 / 1 : ℝ) * (1 / 1 : ℝ) * Real.exp (-1 / (1 * 1)))
    0 < wStar ∧ Real.log wStar + wStar = 0 ∧ (1 / 2 : ℝ) < wStar ∧
      wTable2 < (1 / 2 : ℝ) ∧ wTable2 ≠ wStar := by
  dsimp only
  set wStar := Real.lambertW 1
  have hwPos : 0 < wStar := Real.lambertW_pos zero_lt_one
  have hlog : Real.log wStar + wStar = 0 := by
    have h := Real.lambertW_add_log_eq_log zero_lt_one
    rw [Real.log_one] at h
    linarith
  have hlt1 : (1 / 2 : ℝ) < wStar := half_lt_lambertW_one
  have htab_eq :
      (1 / 1 : ℝ) * 1 * Real.lambertW ((1 / 1 : ℝ) * (1 / 1 : ℝ) * Real.exp (-1 / (1 * 1))) =
        Real.lambertW (Real.exp (-1)) := by
    norm_num
  have hlt2 :
      (1 / 1 : ℝ) * 1 * Real.lambertW ((1 / 1 : ℝ) * (1 / 1 : ℝ) * Real.exp (-1 / (1 * 1))) <
        (1 / 2 : ℝ) := by
    rw [htab_eq]
    exact lambertW_exp_neg_one_lt_half
  exact ⟨hwPos, hlog, hlt1, hlt2, by linarith⟩

/-- Counterexample to Table 2, row 4 (`otlm.tex`, line 347, Elastic Net MM weight update):
for `N = M = 1`, `X = 1`, `Z = 1`, `y = 1`, `ε = 1`, `α = 2`, `β = 1`, the true stationary
point `w* = Real.lambertW (Real.exp (-2))` satisfies `Real.log w* + 2 + w* = 0`, whereas Table 2's
printed formula evaluates to `2 * Real.lambertW ((1 / 2) * Real.exp (-2))`, which does not
satisfy `Real.log w + 2 + w = 0`. -/
theorem table2_elasticNet_formula_counterexample :
    let wStar := Real.lambertW (Real.exp (-2))
    let wTable2 := (2 / 1 : ℝ) *
      Real.lambertW ((1 / 2 : ℝ) * (1 / 1 : ℝ) *
        Real.exp (-(1 / 1 : ℝ) * (2 / 1 + 1 * Real.log (1 / (1 * 1)))))
    0 < wStar ∧ Real.log wStar + 2 + wStar = 0 ∧
      wTable2 = 2 * Real.lambertW ((1 / 2 : ℝ) * Real.exp (-2)) ∧
      Real.log wTable2 + 2 + wTable2 ≠ 0 := by
  dsimp only
  set wStar := Real.lambertW (Real.exp (-2))
  have hwPos : 0 < wStar := Real.lambertW_pos (Real.exp_pos (-2))
  have hlog : Real.log wStar + 2 + wStar = 0 := by
    have h := Real.lambertW_add_log_eq_log (Real.exp_pos (-2))
    rw [Real.log_exp] at h
    linarith
  have htab_eq :
      (2 / 1 : ℝ) *
        Real.lambertW ((1 / 2 : ℝ) * (1 / 1 : ℝ) *
          Real.exp (-(1 / 1 : ℝ) * (2 / 1 + 1 * Real.log (1 / (1 * 1))))) =
        2 * Real.lambertW ((1 / 2 : ℝ) * Real.exp (-2)) := by
    norm_num [Real.log_one]
  set u := Real.lambertW ((1 / 2 : ℝ) * Real.exp (-2))
  have hu_pos : 0 < u := Real.lambertW_pos (mul_pos (by norm_num) (Real.exp_pos (-2)))
  have hu_log : u + Real.log u = Real.log ((1 / 2 : ℝ) * Real.exp (-2)) :=
    Real.lambertW_add_log_eq_log (mul_pos (by norm_num) (Real.exp_pos (-2)))
  have htab_ne :
      Real.log
        ((2 / 1 : ℝ) *
          Real.lambertW ((1 / 2 : ℝ) * (1 / 1 : ℝ) *
            Real.exp (-(1 / 1 : ℝ) * (2 / 1 + 1 * Real.log (1 / (1 * 1)))))) +
        2 +
        (2 / 1 : ℝ) *
          Real.lambertW ((1 / 2 : ℝ) * (1 / 1 : ℝ) *
            Real.exp (-(1 / 1 : ℝ) * (2 / 1 + 1 * Real.log (1 / (1 * 1))))) ≠ 0 := by
    rw [htab_eq, Real.log_mul (by norm_num) hu_pos.ne']
    rw [Real.log_mul (by norm_num) (Real.exp_pos (-2)).ne', Real.log_exp,
      one_div, Real.log_inv] at hu_log
    linarith
  exact ⟨hwPos, hlog, htab_eq, htab_ne⟩

/-- Counterexample to Table 1, row 5 (`otlm.tex`, lines 306–314, Poisson KL proximal operator):
for `ε = 1`, `λ = 1`, `s = 1`, `y = 1`, the stationarity condition `Real.log q - 1 / q + 1 = 0`
holds at the reciprocal expression `q* = (1 / 1) * 1 * (Real.lambertW (Real.exp 1))⁻¹ = 1`,
whereas interpreting `W₀⁻¹(e)` as the functional inverse `e * Real.exp e` yields `≠ 1`. -/
theorem table1_poisson_functional_inv_counterexample :
    let qRecip := (1 / 1 : ℝ) * 1 * (Real.lambertW ((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1)))⁻¹
    let qFuncInv := (1 / 1 : ℝ) * 1 *
      (((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1)) *
        Real.exp ((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1)))
    qRecip = 1 ∧ Real.log qRecip - 1 / qRecip + 1 = 0 ∧ qFuncInv ≠ 1 := by
  dsimp only
  have hqRecip :
      (1 / 1 : ℝ) * 1 * (Real.lambertW ((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1)))⁻¹ = 1 := by
    have harg : (1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1) = Real.exp 1 := by norm_num
    rw [harg, Real.lambertW_exp_one]
    norm_num
  have hstat :
      Real.log ((1 / 1 : ℝ) * 1 *
        (Real.lambertW ((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1)))⁻¹) -
      1 / ((1 / 1 : ℝ) * 1 *
        (Real.lambertW ((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1)))⁻¹) + 1 = 0 := by
    rw [hqRecip]
    norm_num
  have hqFuncInv :
      (1 / 1 : ℝ) * 1 *
        (((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1)) *
          Real.exp ((1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1))) ≠ 1 := by
    have harg : (1 * 1 : ℝ) / (1 * 1) * Real.exp (1 / 1) = Real.exp 1 := by norm_num
    rw [harg]
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hee1 : (1 : ℝ) < Real.exp (Real.exp 1) :=
      Real.one_lt_exp_iff.mpr (lt_trans zero_lt_one he1)
    nlinarith
  exact ⟨hqRecip, hstat, hqFuncInv⟩

/-- Counterexample to Table 2, row 2 (`otlm.tex`, line 339, `ℓ₁` MM weight update): for `N = 1,
M = 1`, `X = 2`, `Z = 1`, `y = 1`, `ε = 1`, `α = 2`, the true minimizer `w* = Real.exp (-1)`
satisfies `2 * Real.log w* + 2 = 0`, whereas placing `-α / ε` outside the `1 / ∑_i X_{ij}`
factor yields `Real.exp (-2) ≠ w*`. -/
theorem table2_l1_formula_counterexample :
    let wStar := Real.exp (-1)
    let wTable2 := Real.exp ((2 * Real.log (1 * 1 / 2) / 2) - 2 / 1)
    0 < wStar ∧ 2 * Real.log wStar + 2 = 0 ∧ wTable2 ≠ wStar := by
  dsimp only
  refine ⟨Real.exp_pos (-1), by rw [Real.log_exp]; ring, ?_⟩
  have h1 : 2 * Real.log (1 * 1 / 2 : ℝ) / 2 - 2 / 1 = -Real.log 2 - 2 := by
    have hlog : Real.log (1 * 1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_mul, one_div, Real.log_inv]
    rw [hlog]
    ring
  rw [h1, ne_eq, Real.exp_eq_exp]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end ErrataCounterexamples

section ConcreteOTLMInstances

/-- Instantiation of Algorithm 1 (`otlmStep`) with the concrete closed-form `wMML2` and
`l2DatafitProx` updates from Tables 1–2 preserves strict positivity, decreases the inner
column-span projection surrogate objective, and yields exact target column marginals. -/
theorem otlmStep_ridge_l2_invariants {ι μ : Type*} [Fintype ι] [Nonempty ι] [Fintype μ]
    {C : Matrix ι ι ℝ} {X : Matrix ι μ ℝ} {y : ι → ℝ} {ε α lam : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hlam : 0 < lam)
    (hX : ∀ i j, 0 ≤ X i j) (hX_row : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, 0 < colSum X j)
    {st : OTLMState ι μ} (hu₁ : ∀ i, 0 < st.u₁ i) (hw : ∀ j, 0 < st.w j) :
    let K := gibbsKernel C ε
    let wStep := fun (s : ι → ℝ) (Z : Matrix ι μ ℝ) (M : Matrix ι μ ℝ) ↦ wMML2 M Z s ε α
    let proxL := fun (s t : ι → ℝ) ↦ l2DatafitProx ε lam s t
    let st' := otlmStep K X y wStep proxL st
    let u₂' := K.sinkhornUpdate (X *ᵥ st'.w) st.u₁
    (∀ i, 0 < st'.u₁ i) ∧ (∀ j, 0 < st'.w j) ∧
      spanProxObj X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) ε α (K *ᵥ st.u₁) st'.w ≤
        spanProxObj X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) ε α (K *ᵥ st.u₁) st.w ∧
      ∀ j, ∑ i, (Matrix.of fun r c ↦ u₂' r * K r c * st'.u₁ c) i j =
        l2DatafitProx ε lam (Kᵀ *ᵥ u₂') y j := by
  dsimp only
  set K := gibbsKernel C ε
  let wStep := fun (s : ι → ℝ) (Z : Matrix ι μ ℝ) (M : Matrix ι μ ℝ) ↦ wMML2 M Z s ε α
  let proxL := fun (s t : ι → ℝ) ↦ l2DatafitProx ε lam s t
  have hK : ∀ i j, 0 < K i j := gibbsKernel_pos C ε
  have hpos := otlmStep_pos hK hX hX_row y
    (wStep := wStep) (fun _ _ _ _ _ j ↦ wMML2_pos hε hα (hcol j))
    (proxL := proxL) (fun s hs j ↦ by
      dsimp only [proxL]
      rw [l2DatafitProx_apply]
      exact mul_pos (div_pos hε hlam)
        (Real.lambertW_pos (mul_pos (mul_pos (div_pos hlam hε) (hs j)) (Real.exp_pos _))))
    hu₁ hw
  have hKu₁ : ∀ i, 0 < (K *ᵥ st.u₁) i := mulVec_pos_of_pos hK hu₁
  have hXw : ∀ i, 0 < (X *ᵥ st.w) i := mulVec_pos_of_nonneg_exists_ne_zero hX hX_row hw
  have hmin := isMinOn_spanProxMajorizer_l2 hε hα hX hcol hw hXw hKu₁
  have hdesc :
      spanProxObj X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) ε α (K *ᵥ st.u₁)
          (otlmStep K X y wStep proxL st).w ≤
        spanProxObj X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) ε α (K *ᵥ st.u₁) st.w := by
    rw [otlmStep_w]
    exact spanProxObj_mm_descent X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) hε.le α hKu₁
      hX hw hXw hpos.2 hmin
  refine ⟨hpos.1, hpos.2, hdesc, fun j ↦ ?_⟩
  have hw' := hpos.2
  have hXw' : ∀ i, 0 < (X *ᵥ (otlmStep K X y wStep proxL st).w) i :=
    mulVec_pos_of_nonneg_exists_ne_zero hX hX_row hw'
  have hu₂' : ∀ i, 0 < K.sinkhornUpdate (X *ᵥ (otlmStep K X y wStep proxL st).w) st.u₁ i :=
    Matrix.sinkhornUpdate_pos hK hXw' hu₁
  have hKT : ∀ r c, 0 < Kᵀ r c := fun r c ↦ hK c r
  have hKTu₂' :
      (Kᵀ *ᵥ K.sinkhornUpdate (X *ᵥ (otlmStep K X y wStep proxL st).w) st.u₁) j ≠ 0 :=
    (mulVec_pos_of_pos hKT hu₂' j).ne'
  exact otlmStep_plan_colSum K X y wStep proxL st hKTu₂'

/-- Concrete non-vacuity witness on `Fin 2 × Fin 2` for `otlmStep_ridge_l2_invariants` with a
non-identity nonnegative dictionary `X` and Euclidean-distance-like cost `C`. -/
theorem otlmStep_ridge_l2_fin2_nonvacuous :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let y : Fin 2 → ℝ := fun _ ↦ 1
    let st0 : OTLMState (Fin 2) (Fin 2) := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
    let K := gibbsKernel C 1
    let wStep := fun (s : Fin 2 → ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ) ↦ wMML2 M Z s 1 1
    let proxL := fun (s t : Fin 2 → ℝ) ↦ l2DatafitProx 1 1 s t
    let st1 := otlmStep K X y wStep proxL st0
    (∀ i, 0 < st1.u₁ i) ∧ (∀ j, 0 < st1.w j) ∧
      spanProxObj X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) 1 1 (K *ᵥ st0.u₁) st1.w ≤
        spanProxObj X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) 1 1 (K *ᵥ st0.u₁) st0.w := by
  dsimp only
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let st0 : OTLMState (Fin 2) (Fin 2) := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  have hX : ∀ i j, 0 ≤ X i j := fun i j ↦ by
    dsimp only [X, Matrix.of_apply]
    split_ifs <;> norm_num
  have hX_row : ∀ i, ∃ j, X i j ≠ 0 := fun i ↦ ⟨i, by
    dsimp only [X, Matrix.of_apply]
    simp⟩
  have hcol : ∀ j, 0 < colSum X j := fun j ↦ by
    rw [colSum_def]
    exact Finset.sum_pos' (fun i _ ↦ hX i j) ⟨j, Finset.mem_univ j, by
      dsimp only [X, Matrix.of_apply]
      simp⟩
  have hinv := otlmStep_ridge_l2_invariants (C := C) (y := y)
    zero_lt_one zero_lt_one zero_lt_one hX hX_row hcol
    (st := st0) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩

end ConcreteOTLMInstances

end Papers.arxiv_2504_04609

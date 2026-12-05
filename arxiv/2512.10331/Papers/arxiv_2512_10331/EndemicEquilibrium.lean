module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcilio Ferreira dos Santos,
   "Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian
   SIR Model", arXiv:2512.10331, https://arxiv.org/abs/2512.10331. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10331.Invariance
public import Papers.arxiv_2512_10331.Model

import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Endemic Equilibrium and Ordered Monotone Convergence (`arXiv:2512.10331`)

Formalization of Sections 2.7, 2.10, 2.11, and 5.2 of Marcílio Ferreira dos Santos,
*Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian SIR
Model* (`arXiv:2512.10331`, `elsarticle-template-num.tex`):

1. **Endemic fixed-point operator `T`**: `endemicOp`, continuity on the nonnegative cone,
   positivity, monotonicity, strict monotonicity on the nonnegative cone, strict subhomogeneity,
   and the uniform upper bound `(Ty)_i < u / γ`.
2. **Equilibrium characterization**: `endemicSusceptible`, `endemicEqOfFixedPoint`, and
   `sirField_eq_zero_iff_endemicOp`.
3. **Existence and uniqueness of the endemic equilibrium when `R₀ > 1`**:
   `existsUnique_endemicFixedPoint`, `endemicInfected`, `endemicSusceptibleEq`, `endemicEq`,
   `sirField_endemicEq`, `endemicEq_mem_sirInvariantRegion` (under `u ≤ γ`), and
   `existsUnique_endemicEq`.
4. **Ordered convergence of discrete iterates**: `monotone_iterate_endemicOp_of_le`,
   `antitone_iterate_endemicOp_of_ge`, and `tendsto_iterate_endemicOp` via sub- and supersolution
   sandwiches constructed from the Perron eigenvector of `M`.

## Main declarations

- `Papers.arxiv_2512_10331.endemicOp`: the monotone subhomogeneous equilibrium operator
  `(Ty)_i = (β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i`.
- `Papers.arxiv_2512_10331.existsUnique_endemicFixedPoint`: existence and uniqueness of a
  strictly positive fixed point `y†` of `endemicOp` when `R₀ > 1` and `M` is irreducible.
- `Papers.arxiv_2512_10331.endemicInfected`, `Papers.arxiv_2512_10331.endemicSusceptibleEq`,
  `Papers.arxiv_2512_10331.endemicEq`, `Papers.arxiv_2512_10331.existsUnique_endemicEq`:
  the unique strictly positive endemic equilibrium `E† = (s†, y†)` of `sirField`.
- `Papers.arxiv_2512_10331.tendsto_iterate_endemicOp`,
  `Papers.arxiv_2512_10331.tendsto_iterate_endemicOp_of_subsolution`,
  `Papers.arxiv_2512_10331.tendsto_iterate_endemicOp_of_supersolution`: global convergence of
  `(endemicOp M β γ u)^[k] y₀` to `endemicInfected M β γ u` for every `y₀ > 0` via sub/supersolution
  sandwiching, and monotone/antitone convergence under explicit sub/supersolution hypotheses.

## Source correspondence

- Section 2.7 (`lines 452–507`): `endemicOp`, `endemicSusceptible`,
  `sirField_eq_zero_iff_endemicOp`, `existsUnique_endemicFixedPoint`, `existsUnique_endemicEq`.
- Sections 2.10–2.11 & Section 5.2 (`lines 668–848`, `1062–1074`):
  `monotone_iterate_endemicOp_of_le`, `antitone_iterate_endemicOp_of_ge`,
  `tendsto_iterate_endemicOp`, `tendsto_iterate_endemicOp_of_subsolution`,
  `tendsto_iterate_endemicOp_of_supersolution`.

## Formalization notes

- `endemicEq_mem_sirInvariantRegion` requires `u ≤ γ` as established in `Invariance.lean`.
- Theorem 5, Theorem 6, and Theorem 8 (Sections 2.10–2.11 & Section 5.2): for arbitrary `y₀ > 0`
  in dimension `n ≥ 2`, the iterates `(endemicOp M β γ u)^[k] y₀` converge to `endemicInfected` via
  monotone/antitone sandwiching (`tendsto_iterate_endemicOp`) without necessarily being monotone
  themselves; monotone (resp. antitone) convergence holds specifically for subsolutions
  `y₀ ≤ endemicOp M β γ u y₀` (`tendsto_iterate_endemicOp_of_subsolution`) and supersolutions
  `endemicOp M β γ u y₀ ≤ y₀` (`tendsto_iterate_endemicOp_of_supersolution`).
-/

public section

open Filter Metric Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_10331

/-! ### 1. The Endemic Fixed-Point Operator `T` -/

section EndemicOperator

variable {ι : Type*} [Fintype ι]

/-- The endemic fixed-point operator `(Ty)_i = (β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i`
from Section 2.7. -/
noncomputable def endemicOp (M : Matrix ι ι ℝ) (β γ u : ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ (β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i

/-- Definitional formula for `endemicOp`. -/
theorem endemicOp_def (M : Matrix ι ι ℝ) (β γ u : ℝ) (y : ι → ℝ) :
    endemicOp M β γ u y =
      fun i ↦ (β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i := by
  unfold endemicOp; rfl

/-- Coordinatewise evaluation of `endemicOp`. -/
@[simp, grind =]
theorem endemicOp_apply (M : Matrix ι ι ℝ) (β γ u : ℝ) (y : ι → ℝ) (i : ι) :
    endemicOp M β γ u y i = (β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i := by
  unfold endemicOp; rfl

private lemma scalarEndemic_sub {β u x₁ x₂ : ℝ} (h1 : u + β * x₁ ≠ 0) (h2 : u + β * x₂ ≠ 0) :
    (u / (u + β * x₂)) * x₂ - (u / (u + β * x₁)) * x₁ =
      u ^ 2 * (x₂ - x₁) / ((u + β * x₁) * (u + β * x₂)) := by
  field_simp [h1, h2]
  ring

/-- `endemicOp M β γ u` is continuous on the nonnegative cone `{y | ∀ i, 0 ≤ y i}` whenever `M` is
entrywise nonnegative, `0 ≤ β`, and `0 < u`. -/
theorem endemicOp_continuous {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) :
    ContinuousOn (endemicOp M β γ u) {y : ι → ℝ | ∀ i, 0 ≤ y i} := by
  classical
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hMy : Continuous (fun y : ι → ℝ ↦ (M *ᵥ y) i) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.univ.induction_on (by simpa using continuous_const) fun j s hjs ih ↦ ?_
    simp only [Finset.sum_insert hjs]
    exact (continuous_const.mul (continuous_apply j)).add ih
  have hden_cont : Continuous (fun y : ι → ℝ ↦ u + β * (M *ᵥ y) i) :=
    continuous_const.add (continuous_const.mul hMy)
  have hden_ne : ∀ y ∈ {y : ι → ℝ | ∀ i, 0 ≤ y i}, u + β * (M *ᵥ y) i ≠ 0 := by
    intro y hy
    have hMy_nn : 0 ≤ (M *ᵥ y) i := Matrix.mulVec_nonneg hM hy i
    linarith [mul_nonneg hβ hMy_nn]
  refine (continuousOn_const.mul (continuousOn_const.div hden_cont.continuousOn hden_ne)).mul
    hMy.continuousOn

/-- `endemicOp M β γ u` maps the nonnegative cone into itself. -/
theorem endemicOp_nonneg {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (i : ι) :
    0 ≤ endemicOp M β γ u y i := by
  have hMy : 0 ≤ (M *ᵥ y) i := Matrix.mulVec_nonneg hM hy i
  rw [endemicOp_apply]
  positivity

omit [Fintype ι] in
private lemma exists_pos_entry_col_of_isIrreducible [Nontrivial ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) (j : ι) :
    ∃ i, 0 < M i j := by
  simpa [Matrix.transpose_apply] using hM.transpose.exists_pos j

omit [Fintype ι] in
private lemma exists_pos_entry_row_of_isIrreducible [Finite ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) (i : ι) :
    ∃ j, 0 < M i j := by
  have _ := Fintype.ofFinite ι
  obtain ⟨r, hr, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hrow_pos : 0 < (M *ᵥ v) i := by
    rw [hMv, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hr (hv i)
  by_contra hno
  push Not at hno
  have hrow_le : (M *ᵥ v) i ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hno j) (hv j).le
  linarith

/-- If `M` is irreducible on a nontrivial index set and `y ≥ 0` is nonzero, then `endemicOp y` is
nonnegative and nonzero. -/
theorem endemicOp_pos_of_nonneg_ne_zero [Nontrivial ι] {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0) :
    (∀ i, 0 ≤ endemicOp M β γ u y i) ∧ endemicOp M β γ u y ≠ 0 := by
  refine ⟨endemicOp_nonneg hM.nonneg hβ.le hγ.le hu.le hy, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy0
  have hyj : 0 < y j := lt_of_le_of_ne (hy j) (Ne.symm hj)
  obtain ⟨i, hij⟩ := exists_pos_entry_col_of_isIrreducible hM j
  have hMy_pos : 0 < (M *ᵥ y) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hM.nonneg i k) (hy k))
      ⟨j, Finset.mem_univ j, mul_pos hij hyj⟩
  intro hzero
  have hi0 : endemicOp M β γ u y i = 0 := congrFun hzero i
  rw [endemicOp_apply] at hi0
  have hpos : 0 < (β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i := by positivity
  linarith

/-- If `M` is irreducible and `y` is coordinatewise strictly positive, then `endemicOp y` is
coordinatewise strictly positive. -/
theorem endemicOp_pos {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) (i : ι) :
    0 < endemicOp M β γ u y i := by
  obtain ⟨j, hij⟩ := exists_pos_entry_row_of_isIrreducible hM i
  have hMy_pos : 0 < (M *ᵥ y) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hM.nonneg i k) (hy k).le)
      ⟨j, Finset.mem_univ j, mul_pos hij (hy j)⟩
  rw [endemicOp_apply]
  positivity

/-- Coordinatewise monotonicity of `endemicOp` on the nonnegative cone. -/
theorem endemicOp_monotoneOn_nonneg {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hu : 0 < u) :
    MonotoneOn (endemicOp M β γ u) {y : ι → ℝ | ∀ i, 0 ≤ y i} := by
  intro y hy z hz hyz i
  have hMy_nn : 0 ≤ (M *ᵥ y) i := Matrix.mulVec_nonneg hM hy i
  have hMz_nn : 0 ≤ (M *ᵥ z) i := Matrix.mulVec_nonneg hM hz i
  have hMy_le : (M *ᵥ y) i ≤ (M *ᵥ z) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hyz j) (hM i j)
  have hd1 : 0 < u + β * (M *ᵥ y) i := by linarith [mul_nonneg hβ hMy_nn]
  have hd2 : 0 < u + β * (M *ᵥ z) i := by linarith [mul_nonneg hβ hMz_nn]
  have hdiff : 0 ≤ (u / (u + β * (M *ᵥ z) i)) * (M *ᵥ z) i -
      (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i := by
    rw [scalarEndemic_sub hd1.ne' hd2.ne']
    have hnum : 0 ≤ u ^ 2 * ((M *ᵥ z) i - (M *ᵥ y) i) :=
      mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hMy_le)
    exact div_nonneg hnum (mul_pos hd1 hd2).le
  simp only [endemicOp_apply, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiff) (div_nonneg hβ hγ)

/-- Strict monotonicity of `endemicOp` on the nonnegative cone when `M` is irreducible on a
nontrivial index set. -/
theorem endemicOp_strictMonoOn_nonneg [Nontrivial ι] {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u) :
    StrictMonoOn (endemicOp M β γ u) {y : ι → ℝ | ∀ i, 0 ≤ y i} := by
  intro y hy z hz hyz
  rw [Pi.lt_def] at hyz ⊢
  refine ⟨endemicOp_monotoneOn_nonneg hM.nonneg hβ.le hγ.le hu hy hz hyz.1, ?_⟩
  obtain ⟨j, hj⟩ := hyz.2
  obtain ⟨i, hij⟩ := exists_pos_entry_col_of_isIrreducible hM j
  refine ⟨i, ?_⟩
  have hMy_nn : 0 ≤ (M *ᵥ y) i := Matrix.mulVec_nonneg hM.nonneg hy i
  have hMz_nn : 0 ≤ (M *ᵥ z) i := Matrix.mulVec_nonneg hM.nonneg hz i
  have hMy_lt : (M *ᵥ y) i < (M *ᵥ z) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hyz.1 k) (hM.nonneg i k))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj hij⟩
  have hd1 : 0 < u + β * (M *ᵥ y) i := by linarith [mul_nonneg hβ.le hMy_nn]
  have hd2 : 0 < u + β * (M *ᵥ z) i := by linarith [mul_nonneg hβ.le hMz_nn]
  have hdiff : 0 < (u / (u + β * (M *ᵥ z) i)) * (M *ᵥ z) i -
      (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i := by
    rw [scalarEndemic_sub hd1.ne' hd2.ne']
    exact div_pos (mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hMy_lt)) (mul_pos hd1 hd2)
  simp only [endemicOp_apply, mul_assoc]
  exact mul_lt_mul_of_pos_left (sub_pos.mp hdiff) (div_pos hβ hγ)

/-- Strict subhomogeneity of `endemicOp`: for `0 < t < 1` and `(M *ᵥ y) i > 0`,
`t * (Ty)_i < (T(t • y))_i`. -/
theorem endemicOp_strict_subhomogeneous {M : Matrix ι ι ℝ}
    {β γ u t : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u) (ht0 : 0 < t) (ht1 : t < 1)
    {y : ι → ℝ} {i : ι} (hMy : 0 < (M *ᵥ y) i) :
    t * endemicOp M β γ u y i < endemicOp M β γ u (t • y) i := by
  have hMty : (M *ᵥ (t • y)) i = t * (M *ᵥ y) i := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hd_big : 0 < u + β * (M *ᵥ y) i := by linarith [mul_pos hβ hMy]
  have hd_small : 0 < u + β * (t * (M *ᵥ y) i) := by
    linarith [mul_pos hβ (mul_pos ht0 hMy)]
  have htMy_lt : t * (M *ᵥ y) i < (M *ᵥ y) i := mul_lt_of_lt_one_left hMy ht1
  have hd_lt : u + β * (t * (M *ᵥ y) i) < u + β * (M *ᵥ y) i := by
    nlinarith
  have hfrac : u / (u + β * (M *ᵥ y) i) < u / (u + β * (t * (M *ᵥ y) i)) :=
    div_lt_div_of_pos_left hu hd_small hd_lt
  simp only [endemicOp_apply, hMty]
  have hscale : 0 < (β / γ) * (t * (M *ᵥ y) i) := by positivity
  calc t * ((β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i)
      = ((β / γ) * (t * (M *ᵥ y) i)) * (u / (u + β * (M *ᵥ y) i)) := by ring
    _ < ((β / γ) * (t * (M *ᵥ y) i)) * (u / (u + β * (t * (M *ᵥ y) i))) :=
        mul_lt_mul_of_pos_left hfrac hscale
    _ = (β / γ) * (u / (u + β * (t * (M *ᵥ y) i))) * (t * (M *ᵥ y) i) := by ring

/-- Uniform upper bound `(Ty)_i < u / γ` for every `y` in the nonnegative cone. -/
theorem endemicOp_lt_div_gamma {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (i : ι) :
    endemicOp M β γ u y i < u / γ := by
  have hMy : 0 ≤ (M *ᵥ y) i := Matrix.mulVec_nonneg hM hy i
  have hden : 0 < u + β * (M *ᵥ y) i := by linarith [mul_nonneg hβ.le hMy]
  have hnum_lt : u * (β * (M *ᵥ y) i) < u * (u + β * (M *ᵥ y) i) :=
    mul_lt_mul_of_pos_left (by linarith) hu
  have hfrac_lt : (u / (u + β * (M *ᵥ y) i)) * (β * (M *ᵥ y) i) < u := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    exact hnum_lt
  rw [endemicOp_apply,
    show (β / γ) * (u / (u + β * (M *ᵥ y) i)) * (M *ᵥ y) i =
      ((u / (u + β * (M *ᵥ y) i)) * (β * (M *ᵥ y) i)) / γ by ring]
  exact div_lt_div_of_pos_right hfrac_lt hγ

end EndemicOperator

/-! ### 2. Equilibrium Characterization via `endemicOp` -/

section EquilibriumCharacterization

variable {ι : Type*} [Fintype ι]

/-- Equilibrium susceptible profile `s_i(y) = u / (u + β * (M *ᵥ y) i)` expressed as a function
of the infected profile `y`. -/
noncomputable def endemicSusceptible (M : Matrix ι ι ℝ) (β u : ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ u / (u + β * (M *ᵥ y) i)

/-- Definitional formula for `endemicSusceptible`. -/
theorem endemicSusceptible_def (M : Matrix ι ι ℝ) (β u : ℝ) (y : ι → ℝ) :
    endemicSusceptible M β u y = fun i ↦ u / (u + β * (M *ᵥ y) i) := by
  unfold endemicSusceptible; rfl

/-- Coordinatewise evaluation of `endemicSusceptible`. -/
@[simp, grind =]
theorem endemicSusceptible_apply (M : Matrix ι ι ℝ) (β u : ℝ) (y : ι → ℝ) (i : ι) :
    endemicSusceptible M β u y i = u / (u + β * (M *ᵥ y) i) := by
  unfold endemicSusceptible; rfl

/-- Candidate equilibrium `(endemicSusceptible M β u y, y)` for an infected profile `y`. -/
noncomputable def endemicEqOfFixedPoint (M : Matrix ι ι ℝ) (β u : ℝ)
    (y : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (endemicSusceptible M β u y, y)

/-- Definitional formula for `endemicEqOfFixedPoint`. -/
theorem endemicEqOfFixedPoint_def (M : Matrix ι ι ℝ) (β u : ℝ) (y : ι → ℝ) :
    endemicEqOfFixedPoint M β u y = (endemicSusceptible M β u y, y) := by
  unfold endemicEqOfFixedPoint; rfl

/-- First component of `endemicEqOfFixedPoint`. -/
@[simp, grind =]
theorem endemicEqOfFixedPoint_fst (M : Matrix ι ι ℝ) (β u : ℝ) (y : ι → ℝ) :
    (endemicEqOfFixedPoint M β u y).1 = endemicSusceptible M β u y := by
  unfold endemicEqOfFixedPoint; rfl

/-- Second component of `endemicEqOfFixedPoint`. -/
@[simp, grind =]
theorem endemicEqOfFixedPoint_snd (M : Matrix ι ι ℝ) (β u : ℝ) (y : ι → ℝ) :
    (endemicEqOfFixedPoint M β u y).2 = y := by
  unfold endemicEqOfFixedPoint; rfl

/-- Equivalence between `sirField M β γ u p = 0` (for `p.2 ≥ 0`) and `p` arising from a
nonnegative fixed point of `endemicOp M β γ u`. -/
theorem sirField_eq_zero_iff_endemicOp {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hu : 0 < u)
    {p : (ι → ℝ) × (ι → ℝ)} (hp2 : ∀ i, 0 ≤ p.2 i) :
    sirField M β γ u p = 0 ↔
      p.1 = endemicSusceptible M β u p.2 ∧ endemicOp M β γ u p.2 = p.2 := by
  have hden : ∀ i, u + β * (M *ᵥ p.2) i ≠ 0 := fun i ↦ by
    have hMy : 0 ≤ (M *ᵥ p.2) i := Matrix.mulVec_nonneg hM hp2 i
    linarith [mul_nonneg hβ hMy]
  constructor
  · intro hp0
    have hs_eq : p.1 = endemicSusceptible M β u p.2 := by
      ext i
      have h1 : (sirField M β γ u p).1 i = 0 := congrFun (congrArg Prod.fst hp0) i
      simp only [sirField_fst_apply] at h1
      rw [endemicSusceptible_apply, eq_div_iff (hden i)]
      linarith
    refine ⟨hs_eq, ?_⟩
    ext i
    have h2 : (sirField M β γ u p).2 i = 0 := congrFun (congrArg Prod.snd hp0) i
    simp only [sirField_snd_apply] at h2
    rw [endemicOp_apply, ← endemicSusceptible_apply, ← hs_eq]
    have hmul : β * p.1 i * (M *ᵥ p.2) i = γ * p.2 i := sub_eq_zero.mp h2
    calc (β / γ) * p.1 i * (M *ᵥ p.2) i
        = (β * p.1 i * (M *ᵥ p.2) i) / γ := by ring
      _ = (γ * p.2 i) / γ := by rw [hmul]
      _ = p.2 i := mul_div_cancel_left₀ (p.2 i) hγ.ne'
  · rintro ⟨hs_eq, hy_fp⟩
    ext i
    · simp only [sirField_fst_apply, Prod.fst_zero, Pi.zero_apply]
      have hmul : p.1 i * (u + β * (M *ᵥ p.2) i) = u :=
        (eq_div_iff (hden i)).mp (congrFun hs_eq i)
      linarith
    · simp only [sirField_snd_apply, Prod.snd_zero, Pi.zero_apply]
      have hyi : endemicOp M β γ u p.2 i = p.2 i := congrFun hy_fp i
      rw [endemicOp_apply, ← endemicSusceptible_apply, ← hs_eq] at hyi
      have hmul : (β / γ) * p.1 i * (M *ᵥ p.2) i * γ = p.2 i * γ := congrArg (· * γ) hyi
      have hcancel : (β / γ) * p.1 i * (M *ᵥ p.2) i * γ = β * p.1 i * (M *ᵥ p.2) i := by
        field_simp [hγ.ne']
      linarith

end EquilibriumCharacterization

/-! ### 3. Existence and Uniqueness of the Endemic Equilibrium (`R₀ > 1`) -/

section EndemicExistenceUniqueness

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma exists_perron_sub_supersolution
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ)
    {y₀ : ι → ℝ} (hy₀ : ∀ i, 0 < y₀ i) :
    ∃ y_low y_high : ι → ℝ,
      (∀ i, 0 < y_low i) ∧
      (∀ i, y_low i < endemicOp M β γ u y_low i) ∧
      (∀ i, y_low i ≤ y₀ i) ∧
      (∀ i, y₀ i ≤ y_high i) ∧
      (∀ i, endemicOp M β γ u y_high i < y_high i) := by
  obtain ⟨r, hr_pos, v, hv_pos, hMv⟩ := hM.exists_mulVec_eq_smul
  have hr_eq : Matrix.perronRoot M = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM hr_pos.le hv_pos hMv
  have hR0_r : 1 < (β / γ) * r := by rwa [reproductionNumber_def, hr_eq] at hR0
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y₀ i / v i)
  let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y₀ i / v i)
  have hvmax_pos : 0 < vmax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hv_pos i₀) (Finset.le_sup' v (Finset.mem_univ i₀))
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hv_pos i
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (hy₀ i) (hv_pos i)
  let δ : ℝ := (β / γ) * r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hR0_r
  let α : ℝ := min rmin ((δ * u) / (2 * β * r * vmax))
  have hα_pos : 0 < α := lt_min hrmin_pos (by positivity)
  let C : ℝ := max (max α rmax) ((u / γ) / vmin)
  have hC_pos : 0 < C := lt_of_lt_of_le hα_pos ((le_max_left α rmax).trans (le_max_left _ _))
  refine ⟨α • v, C • v, fun i ↦ mul_pos hα_pos (hv_pos i), ?_, ?_, ?_, ?_⟩
  · intro i
    have hvi_le : v i ≤ vmax := Finset.le_sup' v (Finset.mem_univ i)
    have hα_le : α ≤ (δ * u) / (2 * β * r * vmax) := min_le_right _ _
    have hMαv : (M *ᵥ (α • v)) i = α * r * v i := by
      rw [Matrix.mulVec_smul, hMv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have hterm_lt : β * (α * r * v i) < δ * u := by
      have h1 : β * (α * r * v i) ≤ β * (α * r * vmax) := by gcongr
      have h2 : β * (α * r * vmax) ≤ δ * u / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hα_le (by positivity : 0 ≤ β * r * vmax)
        have hcancel : (β * r * vmax) * ((δ * u) / (2 * β * r * vmax)) = δ * u / 2 := by
          field_simp [hβ.ne', hr_pos.ne', hvmax_pos.ne']
        linarith
      have hdu_pos : 0 < δ * u := mul_pos hδ_pos hu
      linarith
    have hbrv_pos : 0 < β * (α * r * v i) :=
      mul_pos hβ (mul_pos (mul_pos hα_pos hr_pos) (hv_pos i))
    have hden_pos : 0 < u + β * (α * r * v i) := by linarith
    have hden_lt : u + β * (α * r * v i) < ((β / γ) * r) * u := by
      have hδ_expand : δ * u = ((β / γ) * r) * u - u := by dsimp [δ]; ring
      linarith
    have hfactor : 1 < ((β / γ) * r) * (u / (u + β * (α * r * v i))) := by
      rw [mul_div_assoc', one_lt_div hden_pos]; exact hden_lt
    simp only [endemicOp_apply, Pi.smul_apply, smul_eq_mul, hMαv]
    calc α * v i = 1 * (α * v i) := (one_mul _).symm
      _ < (((β / γ) * r) * (u / (u + β * (α * r * v i)))) * (α * v i) :=
          mul_lt_mul_of_pos_right hfactor (mul_pos hα_pos (hv_pos i))
      _ = (β / γ) * (u / (u + β * (α * r * v i))) * (α * r * v i) := by ring
  · intro i
    have hα_le : α ≤ y₀ i / v i :=
      (min_le_left _ _).trans (Finset.inf'_le (fun j ↦ y₀ j / v j) (Finset.mem_univ i))
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (le_div_iff₀ (hv_pos i)).mp hα_le
  · intro i
    have hC_ge : y₀ i / v i ≤ C :=
      (Finset.le_sup' (fun j ↦ y₀ j / v j) (Finset.mem_univ i)).trans
        ((le_max_right α rmax).trans (le_max_left _ _))
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (div_le_iff₀ (hv_pos i)).mp hC_ge
  · intro i
    have h1 : u / γ ≤ C * vmin := (div_le_iff₀ hvmin_pos).mp (le_max_right _ _)
    have h2 : C * vmin ≤ C * v i :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ i)) hC_pos.le
    have hlt := endemicOp_lt_div_gamma hM.nonneg hβ hγ hu
      (fun j ↦ mul_nonneg hC_pos.le (hv_pos j).le) i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hlt.trans_le (h1.trans h2)

private lemma endemicFixedPoint_unique
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    {y₁ y₂ : ι → ℝ} (hy₁_pos : ∀ i, 0 < y₁ i) (hy₁_fp : endemicOp M β γ u y₁ = y₁)
    (hy₂_pos : ∀ i, 0 < y₂ i) (hy₂_fp : endemicOp M β γ u y₂ = y₂) :
    y₁ = y₂ := by
  have hle : ∀ (a b : ι → ℝ), (∀ i, 0 < a i) → endemicOp M β γ u a = a →
      (∀ i, 0 < b i) → endemicOp M β γ u b = b → ∀ i, a i ≤ b i := by
    intro a b ha_pos ha_fp hb_pos hb_fp
    let ratios : Finset ℝ := Finset.univ.image (fun i ↦ b i / a i)
    have hrat_ne : ratios.Nonempty := Finset.univ_nonempty.image _
    let t : ℝ := ratios.min' hrat_ne
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hrat_ne)
    have ht_eq : t = b i₀ / a i₀ := hi₀.symm
    have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos (hb_pos i₀) (ha_pos i₀)
    have hta_le_b : ∀ i, t * a i ≤ b i := fun i ↦ (le_div_iff₀ (ha_pos i)).mp
      (Finset.min'_le ratios (b i / a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hta_eq_b : t * a i₀ = b i₀ := by rw [ht_eq]; exact div_mul_cancel₀ _ (ha_pos i₀).ne'
    have ht_ge_one : 1 ≤ t := by
      by_contra hlt
      push Not at hlt
      obtain ⟨j₀, hij₀⟩ := exists_pos_entry_row_of_isIrreducible hM i₀
      have hMa_pos : 0 < (M *ᵥ a) i₀ := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hM.nonneg i₀ k) (ha_pos k).le)
          ⟨j₀, Finset.mem_univ j₀, mul_pos hij₀ (ha_pos j₀)⟩
      have hsub := endemicOp_strict_subhomogeneous hβ hγ hu ht_pos hlt hMa_pos
      have hmono : endemicOp M β γ u (t • a) i₀ ≤ endemicOp M β γ u b i₀ :=
        endemicOp_monotoneOn_nonneg hM.nonneg hβ.le hγ.le hu
          (fun i ↦ mul_nonneg ht_pos.le (ha_pos i).le) (fun i ↦ (hb_pos i).le) hta_le_b i₀
      have hai₀ : endemicOp M β γ u a i₀ = a i₀ := congrFun ha_fp i₀
      have hbi₀ : endemicOp M β γ u b i₀ = b i₀ := congrFun hb_fp i₀
      rw [hai₀] at hsub
      rw [hbi₀] at hmono
      linarith
    intro i
    calc a i = 1 * a i := (one_mul _).symm
      _ ≤ t * a i := mul_le_mul_of_nonneg_right ht_ge_one (ha_pos i).le
      _ ≤ b i := hta_le_b i
  ext i
  exact le_antisymm (hle y₁ y₂ hy₁_pos hy₁_fp hy₂_pos hy₂_fp i)
    (hle y₂ y₁ hy₂_pos hy₂_fp hy₁_pos hy₁_fp i)

/-- **Section 2.7 Lemma**: When `M` is irreducible and `R₀ > 1`, `endemicOp M β γ u` admits a
unique coordinatewise strictly positive fixed point `y†`. -/
theorem existsUnique_endemicFixedPoint {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ) :
    ∃! ydag : ι → ℝ, (∀ i, 0 < ydag i) ∧ endemicOp M β γ u ydag = ydag := by
  obtain ⟨y_low, y_high, hy_low_pos, hy_low_sub, hy_low_le1, hy_high_ge1, hy_high_sup⟩ :=
    exists_perron_sub_supersolution hM hβ hγ hu hR0 (fun _ ↦ zero_lt_one)
  have hy_low_le_high : ∀ i, y_low i ≤ y_high i := fun i ↦ (hy_low_le1 i).trans (hy_high_ge1 i)
  let x : ℕ → ι → ℝ := fun k ↦ (endemicOp M β γ u)^[k] y_low
  have hx_bounds : ∀ k : ℕ, (∀ i, y_low i ≤ x k i) ∧ (∀ i, x k i ≤ x (k + 1) i) ∧
      (∀ i, x k i ≤ y_high i) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ ↦ le_rfl, fun i ↦ (hy_low_sub i).le, hy_low_le_high⟩
    | succ k ih =>
      obtain ⟨hlow_k, hstep_k, hhigh_k⟩ := ih
      have hxk_nn : ∀ i, 0 ≤ x k i := fun i ↦ (hy_low_pos i).le.trans (hlow_k i)
      have hxk1_nn : ∀ i, 0 ≤ x (k + 1) i := fun i ↦ (hxk_nn i).trans (hstep_k i)
      refine ⟨fun i ↦ (hlow_k i).trans (hstep_k i), fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [x, Function.iterate_succ_apply'] using
          endemicOp_monotoneOn_nonneg hM.nonneg hβ.le hγ.le hu hxk_nn hxk1_nn hstep_k i
      · have hmono := endemicOp_monotoneOn_nonneg hM.nonneg hβ.le hγ.le hu
          hxk_nn (fun j ↦ (hy_low_pos j).le.trans (hy_low_le_high j)) hhigh_k i
        simpa [x, Function.iterate_succ_apply'] using hmono.trans (hy_high_sup i).le
  let ydag : ι → ℝ := fun i ↦ ⨆ k : ℕ, x k i
  have hbdd : ∀ i, BddAbove (range (fun k : ℕ ↦ x k i)) := fun i ↦
    ⟨y_high i, by rintro _ ⟨k, rfl⟩; exact (hx_bounds k).2.2 i⟩
  have hconv : Tendsto x atTop (𝓝 ydag) := by
    rw [tendsto_pi_nhds]
    exact fun i ↦ tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ (hx_bounds k).2.1 i) (hbdd i)
  have hydag_pos : ∀ i, 0 < ydag i := fun i ↦ by
    simpa [x] using lt_of_lt_of_le (hy_low_pos i) (le_ciSup (hbdd i) 0)
  have hconv_shift : Tendsto (fun k : ℕ ↦ x (k + 1)) atTop (𝓝 ydag) :=
    hconv.comp (tendsto_add_atTop_nat 1)
  have hconv_T : Tendsto (fun k : ℕ ↦ endemicOp M β γ u (x k)) atTop
      (𝓝 (endemicOp M β γ u ydag)) := by
    have hcont := (endemicOp_continuous (γ := γ) hM.nonneg hβ.le hu).continuousWithinAt
      (x := ydag) (fun i ↦ (hydag_pos i).le)
    refine hcont.tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hconv, Eventually.of_forall fun k i ↦ (hy_low_pos i).le.trans ((hx_bounds k).1 i)⟩
  have hydag_fp : endemicOp M β γ u ydag = ydag := by
    have heq : (fun k : ℕ ↦ x (k + 1)) = (fun k : ℕ ↦ endemicOp M β γ u (x k)) := by
      ext k; simp [x, Function.iterate_succ_apply']
    rw [heq] at hconv_shift
    exact tendsto_nhds_unique hconv_T hconv_shift
  exact ⟨ydag, ⟨hydag_pos, hydag_fp⟩, fun z ⟨hz_pos, hz_fp⟩ ↦
    endemicFixedPoint_unique hM hβ hγ hu hz_pos hz_fp hydag_pos hydag_fp⟩

/-- Canonical strictly positive endemic infected equilibrium `y†` when `R₀ > 1` (and `0`
outside the supercritical irreducible regime). -/
noncomputable def endemicInfected (M : Matrix ι ι ℝ) (β γ u : ℝ) : ι → ℝ := by
  classical
  exact if h : M.IsIrreducible ∧ 0 < β ∧ 0 < γ ∧ 0 < u ∧ 1 < reproductionNumber M β γ then
    Classical.choose (existsUnique_endemicFixedPoint h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists
  else 0

/-- Canonical endemic susceptible equilibrium `s† = endemicSusceptible M β u y†`. -/
noncomputable def endemicSusceptibleEq (M : Matrix ι ι ℝ) (β γ u : ℝ) : ι → ℝ :=
  endemicSusceptible M β u (endemicInfected M β γ u)

/-- Canonical endemic equilibrium `E† = (s†, y†)` of `sirField M β γ u`. -/
noncomputable def endemicEq (M : Matrix ι ι ℝ) (β γ u : ℝ) : (ι → ℝ) × (ι → ℝ) :=
  endemicEqOfFixedPoint M β u (endemicInfected M β γ u)

/-- Every coordinate of `endemicInfected M β γ u` is strictly positive when `R₀ > 1`. -/
theorem endemicInfected_pos {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ) (i : ι) :
    0 < endemicInfected M β γ u i := by
  classical
  have h : M.IsIrreducible ∧ 0 < β ∧ 0 < γ ∧ 0 < u ∧ 1 < reproductionNumber M β γ :=
    ⟨hM, hβ, hγ, hu, hR0⟩
  unfold endemicInfected; split_ifs
  exact (Classical.choose_spec
    (existsUnique_endemicFixedPoint h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists).1 i

/-- `endemicInfected M β γ u` is a fixed point of `endemicOp M β γ u` when `R₀ > 1`. -/
theorem endemicInfected_fixedPoint {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ) :
    endemicOp M β γ u (endemicInfected M β γ u) = endemicInfected M β γ u := by
  classical
  have h : M.IsIrreducible ∧ 0 < β ∧ 0 < γ ∧ 0 < u ∧ 1 < reproductionNumber M β γ :=
    ⟨hM, hβ, hγ, hu, hR0⟩
  unfold endemicInfected; split_ifs
  exact (Classical.choose_spec
    (existsUnique_endemicFixedPoint h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists).2

/-- Any coordinatewise strictly positive fixed point of `endemicOp M β γ u` equals
`endemicInfected M β γ u`. -/
theorem endemicInfected_eq_of_fixedPoint {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ)
    {y : ι → ℝ} (hy_pos : ∀ i, 0 < y i) (hy_fp : endemicOp M β γ u y = y) :
    y = endemicInfected M β γ u :=
  endemicFixedPoint_unique hM hβ hγ hu hy_pos hy_fp
    (endemicInfected_pos hM hβ hγ hu hR0) (endemicInfected_fixedPoint hM hβ hγ hu hR0)

/-- Every coordinate of `endemicSusceptibleEq M β γ u` is strictly positive when `R₀ > 1`. -/
theorem endemicSusceptibleEq_pos {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ) (i : ι) :
    0 < endemicSusceptibleEq M β γ u i := by
  have hMy : 0 ≤ (M *ᵥ endemicInfected M β γ u) i :=
    Matrix.mulVec_nonneg hM.nonneg (fun j ↦ (endemicInfected_pos hM hβ hγ hu hR0 j).le) i
  rw [endemicSusceptibleEq, endemicSusceptible_apply]; positivity

/-- `endemicEq M β γ u` is an equilibrium of `sirField M β γ u` when `R₀ > 1`. -/
theorem sirField_endemicEq {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ) :
    sirField M β γ u (endemicEq M β γ u) = 0 := by
  rw [sirField_eq_zero_iff_endemicOp hM.nonneg hβ.le hγ hu
    (fun i ↦ (endemicInfected_pos hM hβ hγ hu hR0 i).le)]
  exact ⟨rfl, endemicInfected_fixedPoint hM hβ hγ hu hR0⟩

/-- When `u ≤ γ` and `R₀ > 1`, the endemic equilibrium `endemicEq M β γ u` belongs to
`sirInvariantRegion ι`. -/
theorem endemicEq_mem_sirInvariantRegion {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u) (huy : u ≤ γ)
    (hR0 : 1 < reproductionNumber M β γ) :
    endemicEq M β γ u ∈ sirInvariantRegion ι := by
  rw [mem_sirInvariantRegion_iff]
  intro i
  have hs_pos : 0 < (endemicEq M β γ u).1 i := endemicSusceptibleEq_pos hM hβ hγ hu hR0 i
  have hy_pos : 0 < (endemicEq M β γ u).2 i := endemicInfected_pos hM hβ hγ hu hR0 i
  refine ⟨hs_pos.le, hy_pos.le, ?_⟩
  have h0_fst : (sirField M β γ u (endemicEq M β γ u)).1 i = 0 :=
    congrFun (congrArg Prod.fst (sirField_endemicEq hM hβ hγ hu hR0)) i
  have h0_snd : (sirField M β γ u (endemicEq M β γ u)).2 i = 0 :=
    congrFun (congrArg Prod.snd (sirField_endemicEq hM hβ hγ hu hR0)) i
  simp only [sirField_fst_apply, sirField_snd_apply] at h0_fst h0_snd
  have hs_lt_one : (endemicEq M β γ u).1 i < 1 := by
    have hgy_pos : 0 < γ * (endemicEq M β γ u).2 i := mul_pos hγ hy_pos
    have hu1 : 0 < u * (1 - (endemicEq M β γ u).1 i) := by linarith
    have hsub_pos : 0 < 1 - (endemicEq M β γ u).1 i := (mul_pos_iff_of_pos_left hu).mp hu1
    linarith
  have hsum_γ : γ * ((endemicEq M β γ u).1 i + (endemicEq M β γ u).2 i) ≤ γ * 1 := by nlinarith
  exact le_of_mul_le_mul_left hsum_γ hγ

/-- **Section 2.7 Lemma (Full Equilibrium Form)**: When `M` is irreducible and `R₀ > 1`,
`sirField M β γ u` admits a unique equilibrium `E† = (s†, y†)` with `s†_i > 0` and `y†_i > 0`
for every `i`. -/
theorem existsUnique_endemicEq {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ) :
    ∃! edag : (ι → ℝ) × (ι → ℝ),
      (∀ i, 0 < edag.1 i ∧ 0 < edag.2 i) ∧ sirField M β γ u edag = 0 := by
  refine ⟨endemicEq M β γ u,
    ⟨fun i ↦ ⟨endemicSusceptibleEq_pos hM hβ hγ hu hR0 i,
      endemicInfected_pos hM hβ hγ hu hR0 i⟩,
     sirField_endemicEq hM hβ hγ hu hR0⟩, ?_⟩
  rintro ⟨s, y⟩ ⟨hpos, hfield⟩
  rw [sirField_eq_zero_iff_endemicOp hM.nonneg hβ.le hγ hu (fun i ↦ (hpos i).2.le)] at hfield
  have hy_eq : y = endemicInfected M β γ u :=
    endemicInfected_eq_of_fixedPoint hM hβ hγ hu hR0 (fun i ↦ (hpos i).2) hfield.2
  ext i
  · exact congrFun (hfield.1.trans (by rw [hy_eq]; rfl)) i
  · exact congrFun hy_eq i

end EndemicExistenceUniqueness

/-! ### 4. Ordered Convergence of Iterates (`thm:ordercontraction`) -/

section OrderedConvergence

variable {ι : Type*} [Fintype ι]

private lemma iterate_endemicOp_nonneg {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (k : ℕ) (i : ι) :
    0 ≤ (endemicOp M β γ u)^[k] y i := by
  induction k generalizing i with
  | zero => exact hy i
  | succ k ih => rw [Function.iterate_succ_apply']; exact endemicOp_nonneg hM hβ hγ hu ih i

/-- Iterates of `endemicOp` preserve the coordinatewise partial order on the nonnegative cone. -/
theorem iterate_endemicOp_mono {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hu : 0 < u)
    {y z : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hyz : y ≤ z) (k : ℕ) :
    (endemicOp M β γ u)^[k] y ≤ (endemicOp M β γ u)^[k] z := by
  induction k with
  | zero => exact hyz
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact endemicOp_monotoneOn_nonneg hM hβ hγ hu
      (iterate_endemicOp_nonneg hM hβ hγ hu.le hy k)
      (iterate_endemicOp_nonneg hM hβ hγ hu.le hz k) ih

/-- If `y ≥ 0` is a subsolution (`y ≤ endemicOp M β γ u y`), then the sequence of iterates
`k ↦ (endemicOp M β γ u)^[k] y` is monotone increasing. -/
theorem monotone_iterate_endemicOp_of_le {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hu : 0 < u)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hsub : y ≤ endemicOp M β γ u y) :
    Monotone (fun k : ℕ ↦ (endemicOp M β γ u)^[k] y) :=
  monotone_nat_of_le_succ fun k ↦ by
    simpa only [Function.iterate_succ_apply] using
      iterate_endemicOp_mono hM hβ hγ hu hy (endemicOp_nonneg hM hβ hγ hu.le hy) hsub k

/-- If `y ≥ 0` is a supersolution (`endemicOp M β γ u y ≤ y`), then the sequence of iterates
`k ↦ (endemicOp M β γ u)^[k] y` is monotone decreasing (antitone). -/
theorem antitone_iterate_endemicOp_of_ge {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hu : 0 < u)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hsup : endemicOp M β γ u y ≤ y) :
    Antitone (fun k : ℕ ↦ (endemicOp M β γ u)^[k] y) :=
  antitone_nat_of_succ_le fun k ↦ by
    simpa only [Function.iterate_succ_apply] using
      iterate_endemicOp_mono hM hβ hγ hu (endemicOp_nonneg hM hβ hγ hu.le hy) hy hsup k

private lemma tendsto_endemicInfected_of_tendsto [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ)
    {x : ℕ → ι → ℝ} {ystar : ι → ℝ} (hconv : Tendsto x atTop (𝓝 ystar))
    (hx_nn : ∀ k i, 0 ≤ x k i) (hystar_pos : ∀ i, 0 < ystar i)
    (hstep : ∀ k, x (k + 1) = endemicOp M β γ u (x k)) :
    Tendsto x atTop (𝓝 (endemicInfected M β γ u)) := by
  have hconv_shift : Tendsto (fun k : ℕ ↦ x (k + 1)) atTop (𝓝 ystar) :=
    hconv.comp (tendsto_add_atTop_nat 1)
  have hconv_T : Tendsto (fun k : ℕ ↦ endemicOp M β γ u (x k)) atTop
      (𝓝 (endemicOp M β γ u ystar)) := by
    have hcont := (endemicOp_continuous (γ := γ) hM.nonneg hβ.le hu).continuousWithinAt
      (x := ystar) (fun i ↦ (hystar_pos i).le)
    refine hcont.tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hconv, Eventually.of_forall fun k i ↦ hx_nn k i⟩
  have hystar_fp : endemicOp M β γ u ystar = ystar := by
    rw [funext hstep] at hconv_shift
    exact tendsto_nhds_unique hconv_T hconv_shift
  rwa [← endemicInfected_eq_of_fixedPoint hM hβ hγ hu hR0 hystar_pos hystar_fp]

/-- **Theorem `thm:ordercontraction` (§2.10, §2.11, §5.2)**: When `M` is irreducible and `R₀ > 1`,
for every coordinatewise strictly positive initial condition `y₀`, the iterates
`(endemicOp M β γ u)^[k] y₀` converge to `endemicInfected M β γ u` as `k → ∞`, sandwiched between
monotone increasing iterates from a positive subsolution `y_low ≤ y₀` and antitone iterates from
a positive supersolution `y₀ ≤ y_high`. -/
theorem tendsto_iterate_endemicOp [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ)
    {y₀ : ι → ℝ} (hy₀ : ∀ i, 0 < y₀ i) :
    Tendsto (fun k : ℕ ↦ (endemicOp M β γ u)^[k] y₀) atTop
      (𝓝 (endemicInfected M β γ u)) := by
  obtain ⟨y_low, y_high, hy_low_pos, hy_low_sub, hy_low_le, hy_high_ge, hy_high_sup⟩ :=
    exists_perron_sub_supersolution hM hβ hγ hu hR0 hy₀
  have hy_low_nn : ∀ i, 0 ≤ y_low i := fun i ↦ (hy_low_pos i).le
  have hy_high_nn : ∀ i, 0 ≤ y_high i := fun i ↦ ((hy₀ i).trans_le (hy_high_ge i)).le
  let xlow : ℕ → ι → ℝ := fun k ↦ (endemicOp M β γ u)^[k] y_low
  let xhigh : ℕ → ι → ℝ := fun k ↦ (endemicOp M β γ u)^[k] y_high
  have hmono_low : Monotone xlow := monotone_iterate_endemicOp_of_le
    hM.nonneg hβ.le hγ.le hu hy_low_nn fun i ↦ (hy_low_sub i).le
  have hanti_high : Antitone xhigh := antitone_iterate_endemicOp_of_ge
    hM.nonneg hβ.le hγ.le hu hy_high_nn fun i ↦ (hy_high_sup i).le
  have hsqueeze : ∀ k : ℕ, xlow k ≤ (endemicOp M β γ u)^[k] y₀ ∧
      (endemicOp M β γ u)^[k] y₀ ≤ xhigh k := fun k ↦
    ⟨iterate_endemicOp_mono hM.nonneg hβ.le hγ.le hu hy_low_nn (fun i ↦ (hy₀ i).le) hy_low_le k,
     iterate_endemicOp_mono hM.nonneg hβ.le hγ.le hu (fun i ↦ (hy₀ i).le) hy_high_nn
       hy_high_ge k⟩
  have hlow_le_high : ∀ k : ℕ, xlow k ≤ xhigh k := fun k ↦ (hsqueeze k).1.trans (hsqueeze k).2
  have hlow_bdd : ∀ i, BddAbove (range fun k ↦ xlow k i) := fun i ↦
    ⟨y_high i, by rintro _ ⟨k, rfl⟩; exact ((hlow_le_high k).trans (hanti_high (Nat.zero_le k))) i⟩
  have hhigh_bdd : ∀ i, BddBelow (range fun k ↦ xhigh k i) := fun i ↦
    ⟨y_low i, by rintro _ ⟨k, rfl⟩; exact ((hmono_low (Nat.zero_le k)).trans (hlow_le_high k)) i⟩
  have hlim_low : Tendsto xlow atTop (𝓝 (endemicInfected M β γ u)) :=
    tendsto_endemicInfected_of_tendsto hM hβ hγ hu hR0
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (fun _ _ h ↦ hmono_low h i) (hlow_bdd i))
      (iterate_endemicOp_nonneg hM.nonneg hβ.le hγ.le hu.le hy_low_nn)
      (fun i ↦ lt_of_lt_of_le (hy_low_pos i) (le_ciSup (hlow_bdd i) 0))
      (fun k ↦ Function.iterate_succ_apply' _ _ _)
  have hlim_high : Tendsto xhigh atTop (𝓝 (endemicInfected M β γ u)) :=
    tendsto_endemicInfected_of_tendsto hM hβ hγ hu hR0
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf (fun _ _ h ↦ hanti_high h i) (hhigh_bdd i))
      (iterate_endemicOp_nonneg hM.nonneg hβ.le hγ.le hu.le hy_high_nn)
      (fun i ↦ lt_of_lt_of_le (hy_low_pos i)
        (le_ciInf fun k ↦ ((hmono_low (Nat.zero_le k)).trans (hlow_le_high k)) i))
      (fun k ↦ Function.iterate_succ_apply' _ _ _)
  rw [tendsto_pi_nhds] at hlim_low hlim_high ⊢
  exact fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim_low i) (hlim_high i)
    (fun k ↦ (hsqueeze k).1 i) (fun k ↦ (hsqueeze k).2 i)

/-- Monotone increasing convergence `(endemicOp)^[k] y₀ ↗ y†` when `0 < y₀ ≤ T(y₀)`. -/
theorem tendsto_iterate_endemicOp_of_subsolution [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ)
    {y₀ : ι → ℝ} (hy₀ : ∀ i, 0 < y₀ i) (hsub : y₀ ≤ endemicOp M β γ u y₀) :
    Monotone (fun k : ℕ ↦ (endemicOp M β γ u)^[k] y₀) ∧
      Tendsto (fun k : ℕ ↦ (endemicOp M β γ u)^[k] y₀) atTop (𝓝 (endemicInfected M β γ u)) :=
  ⟨monotone_iterate_endemicOp_of_le hM.nonneg hβ.le hγ.le hu (fun i ↦ (hy₀ i).le) hsub,
   tendsto_iterate_endemicOp hM hβ hγ hu hR0 hy₀⟩

/-- Monotone decreasing convergence `(endemicOp)^[k] y₀ ↘ y†` when `0 < y₀` and `T(y₀) ≤ y₀`. -/
theorem tendsto_iterate_endemicOp_of_supersolution [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : 1 < reproductionNumber M β γ)
    {y₀ : ι → ℝ} (hy₀ : ∀ i, 0 < y₀ i) (hsup : endemicOp M β γ u y₀ ≤ y₀) :
    Antitone (fun k : ℕ ↦ (endemicOp M β γ u)^[k] y₀) ∧
      Tendsto (fun k : ℕ ↦ (endemicOp M β γ u)^[k] y₀) atTop (𝓝 (endemicInfected M β γ u)) :=
  ⟨antitone_iterate_endemicOp_of_ge hM.nonneg hβ.le hγ.le hu (fun i ↦ (hy₀ i).le) hsup,
   tendsto_iterate_endemicOp hM hβ hγ hu hR0 hy₀⟩

end OrderedConvergence

end Papers.arxiv_2512_10331

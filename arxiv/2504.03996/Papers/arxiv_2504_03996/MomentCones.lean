module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2504_03996.Defs

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Moment Ambiguity Sets and Proper Moment/Polynomial Cones for DRO

This module defines the moment ambiguity set `\mathcal{P}`, the degree-2
moment cones `\mathcal{M}_1, \mathcal{M}_2, \mathcal{M}`, the dual submodular
copositive polynomial cones `\mathcal{K}_1, \mathcal{K}_2, \mathcal{K}`, their semidefinite
representations, and closedness of `\mathcal{M}` (`isClosed_momentConeM`, `momentConeProperM`)
for Section 3.1 of Burer, Natarajan, and Willemsen (`arXiv:2504.03996v3`).

## Main declarations

- `Papers.arxiv_2504_03996.MomentSpace`, `Papers.arxiv_2504_03996.mkMomentTriple`,
  `Papers.arxiv_2504_03996.inner_mkMomentTriple`: Ambient Hilbert space `ℝ × ℝⁿ × 𝕊ⁿ` and inner
  product formula.
- `Papers.arxiv_2504_03996.ambiguitySetP`: Moment ambiguity set `\mathcal{P}`.
- `Papers.arxiv_2504_03996.truncatedMomentConeM1`, `Papers.arxiv_2504_03996.slackConeM2`,
  `Papers.arxiv_2504_03996.momentConeM`, `Papers.arxiv_2504_03996.isClosed_momentConeM`,
  `Papers.arxiv_2504_03996.momentConeProperM`: Truncated moment cone `\mathcal{M}` and its
  closedness via Prokhorov weak compactness on `[0, 1]^n`.
- `Papers.arxiv_2504_03996.nonnegPolyConeK1`, `Papers.arxiv_2504_03996.submodularConeK2`,
  `Papers.arxiv_2504_03996.copositiveSubmodConeK`: Polynomial cones `\mathcal{K}_1, \mathcal{K}_2`
  and `\mathcal{K} = \mathcal{K}_1 \cap \mathcal{K}_2`.
- `Papers.arxiv_2504_03996.homogBorderedMatrix`, `Papers.arxiv_2504_03996.momentSDPSet`,
  `Papers.arxiv_2504_03996.momentSDPCone`, `Papers.arxiv_2504_03996.copositiveSubmodSDPSet`:
  Homogeneous bordered matrix `[[λ₀, λᵀ], [λ, W]]` and SDP sets from Proposition 3.

## Source correspondence

- `main1.tex`: Section 3.1 (`\label{sec:dro}`, Eqs. `\label{eq:prob}`
  and `\label{eq:mom}`, and Proposition 3 at lines 954–981; `\mathcal{M}_0`, `\mathcal{K}_0`).
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open MeasureTheory
open scoped Matrix

section MomentDefinitions

/-- Complete finite-dimensional Hilbert space `ℝ × ℝⁿ × 𝕊ⁿ` for moment and quadratic-form triples.
-/
abbrev MomentSpace (n : ℕ) :=
  WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin n) × Matrix.SymmFrobenius (Fin n)))

/-- Construct a `MomentSpace n` element from `(y₀, y, Y)` with `Y.IsSymm`. -/
noncomputable def mkMomentTriple {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) : MomentSpace n :=
  WithLp.toLp 2 (y₀, WithLp.toLp 2 (WithLp.toLp 2 y, Matrix.SymmFrobenius.ofIsSymm Y hY))

theorem mkMomentTriple_fst {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    (mkMomentTriple y₀ y hY).ofLp.1 = y₀ :=
  rfl

theorem mkMomentTriple_snd_fst' {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    (mkMomentTriple y₀ y hY).ofLp.2.ofLp.1 = WithLp.toLp 2 y :=
  rfl

theorem mkMomentTriple_snd_fst {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) (i : Fin n) :
    (mkMomentTriple y₀ y hY).ofLp.2.ofLp.1.ofLp i = y i :=
  rfl

theorem mkMomentTriple_snd_snd {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    Matrix.SymmFrobenius.toMatrix (mkMomentTriple y₀ y hY).ofLp.2.ofLp.2 = Y :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm Y hY

@[simp]
theorem mkMomentTriple_withLp_fst {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    WithLp.fst (mkMomentTriple y₀ y hY) = y₀ :=
  rfl

@[simp]
theorem mkMomentTriple_withLp_snd_fst' {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    (WithLp.snd (mkMomentTriple y₀ y hY)).fst = WithLp.toLp 2 y :=
  rfl

@[simp]
theorem mkMomentTriple_withLp_snd_fst {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) (i : Fin n) :
    (WithLp.snd (mkMomentTriple y₀ y hY)).fst.ofLp i = y i :=
  rfl

@[simp]
theorem mkMomentTriple_withLp_snd_snd {n : ℕ} (y₀ : ℝ) (y : Fin n → ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    Matrix.SymmFrobenius.toMatrix (WithLp.snd (mkMomentTriple y₀ y hY)).snd = Y :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm Y hY

/-- Inner product formula on `MomentSpace n` in terms of scalar, dot, and Frobenius products. -/
theorem inner_mkMomentTriple {n : ℕ} (lam₀ : ℝ) (lam : Fin n → ℝ)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : Λ.IsSymm)
    (y₀ : ℝ) (y : Fin n → ℝ) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    inner ℝ (mkMomentTriple lam₀ lam hΛ) (mkMomentTriple y₀ y hY) =
      lam₀ * y₀ + lam ⬝ᵥ y + frobInner Λ Y := by
  simp only [mkMomentTriple, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.inner_apply, Matrix.SymmFrobenius.inner_eq_sum, ← frobInner_eq_sum,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, dotProduct]
  have h1 : (∑ i : Fin n, y i * lam i) = ∑ i : Fin n, lam i * y i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1]
  ring

private lemma norm_ofLp_fst_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : WithLp 2 (E × F)) : ‖x.ofLp.1‖ ≤ ‖x‖ := by
  have hsq : ‖x.ofLp.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rwa [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

private lemma norm_ofLp_snd_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : WithLp 2 (E × F)) : ‖x.ofLp.2‖ ≤ ‖x‖ := by
  have hsq : ‖x.ofLp.2‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rwa [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Moment ambiguity set `\mathcal{P}` (`Eq. \ref{eq:prob}`) of Borel probability measures
supported on `[0, 1]^n` with mean `μ`, diagonal second moments `diag(Σ)`, and off-diagonal
second moments bounded below by `Σ`. -/
def ambiguitySetP (n : ℕ) (μ : Fin n → ℝ) (SigmaMat : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (Fin n → ℝ)) :=
  {ℙ | IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0 ∧
    (∀ i, ∫ ξ, ξ i ∂ℙ = μ i) ∧
    (∀ i, ∫ ξ, ξ i * ξ i ∂ℙ = SigmaMat i i) ∧
    (∀ i j, SigmaMat i j ≤ ∫ ξ, ξ i * ξ j ∂ℙ)}

/-- Truncated moment cone `\mathcal{M}_1` of degree 2 on `[0, 1]^n`. -/
def truncatedMomentConeM1 (n : ℕ) : Set (MomentSpace n) :=
  {z | ∃ (m : Measure (Fin n → ℝ)), IsFiniteMeasure m ∧ m (unitBox n)ᶜ = 0 ∧
    z.ofLp.1 = m.real Set.univ ∧
    (∀ i, z.ofLp.2.ofLp.1.ofLp i = ∫ ξ, ξ i ∂m) ∧
    (∀ i j, z.ofLp.2.ofLp.2.toMatrix i j = ∫ ξ, ξ i * ξ j ∂m)}

/-- Slack cone `\mathcal{M}_2 = {(0, 0, Λ) : Λ ≤ 0, diag(Λ) = 0}`. -/
def slackConeM2 (n : ℕ) : ProperCone ℝ (MomentSpace n) where
  carrier := {z | z.ofLp.1 = 0 ∧ z.ofLp.2.ofLp.1 = 0 ∧
    (∀ i j, z.ofLp.2.ofLp.2.toMatrix i j ≤ 0) ∧ (∀ i, z.ofLp.2.ofLp.2.toMatrix i i = 0)}
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · change a.ofLp.1 + b.ofLp.1 = 0; linarith [ha.1, hb.1]
    · change a.ofLp.2.ofLp.1 + b.ofLp.2.ofLp.1 = 0; rw [ha.2.1, hb.2.1, add_zero]
    · change a.ofLp.2.ofLp.2.toMatrix i j + b.ofLp.2.ofLp.2.toMatrix i j ≤ 0
      linarith [ha.2.2.1 i j, hb.2.2.1 i j]
    · change a.ofLp.2.ofLp.2.toMatrix i i + b.ofLp.2.ofLp.2.toMatrix i i = 0
      linarith [ha.2.2.2 i, hb.2.2.2 i]
  zero_mem' := ⟨rfl, rfl, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · change c.1 * a.ofLp.1 = 0; rw [ha.1, mul_zero]
    · change c.1 • a.ofLp.2.ofLp.1 = 0; rw [ha.2.1, smul_zero]
    · change c.1 * a.ofLp.2.ofLp.2.toMatrix i j ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos c.2 (ha.2.2.1 i j)
    · change c.1 * a.ofLp.2.ofLp.2.toMatrix i i = 0; rw [ha.2.2.2 i, mul_zero]
  isClosed' := by
    have heq : {z : MomentSpace n | z.ofLp.1 = 0 ∧ z.ofLp.2.ofLp.1 = 0 ∧
        (∀ i j, z.ofLp.2.ofLp.2.toMatrix i j ≤ 0) ∧ (∀ i, z.ofLp.2.ofLp.2.toMatrix i i = 0)} =
        {z | z.ofLp.1 = 0} ∩ {z | z.ofLp.2.ofLp.1 = 0} ∩
          (⋂ i, ⋂ j, {z | z.ofLp.2.ofLp.2.toMatrix i j ≤ 0}) ∩
          (⋂ i, {z | z.ofLp.2.ofLp.2.toMatrix i i = 0}) := by
      ext z; simp [and_assoc]
    rw [heq]
    refine (((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const)

/-- Cone `\mathcal{M} = \mathcal{M}_1 + \mathcal{M}_2` (`Eq. \ref{eq:mom}`) of degree-2 moment
triples with lower-bounded off-diagonal second moments on `[0, 1]^n`. -/
def momentConeM (n : ℕ) : Set (MomentSpace n) :=
  {z | ∃ (m : Measure (Fin n → ℝ)), IsFiniteMeasure m ∧ m (unitBox n)ᶜ = 0 ∧
    z.ofLp.1 = m.real Set.univ ∧
    (∀ i, z.ofLp.2.ofLp.1.ofLp i = ∫ ξ, ξ i ∂m) ∧
    (∀ i j, z.ofLp.2.ofLp.2.toMatrix i j ≤ ∫ ξ, ξ i * ξ j ∂m) ∧
    (∀ i, z.ofLp.2.ofLp.2.toMatrix i i = ∫ ξ, ξ i * ξ i ∂m)}

/-- Cone `\mathcal{K}_1` of nonnegative quadratic polynomials on `[0, 1]^n`. -/
def nonnegPolyConeK1 (n : ℕ) : ProperCone ℝ (MomentSpace n) where
  carrier := {y | ∀ ξ ∈ unitBox n,
    0 ≤ quadFun y.ofLp.2.ofLp.2.toMatrix y.ofLp.2.ofLp.1.ofLp y.ofLp.1 ξ}
  add_mem' {a b} ha hb ξ hξ := by
    have h1 := ha ξ hξ
    have h2 := hb ξ hξ
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add,
      quadFun_apply_sum, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      at h1 h2 ⊢
    linarith
  zero_mem' ξ _ := by simp [quadFun_def]
  smul_mem' c {a} ha ξ hξ := by
    have h1 := ha ξ hξ
    rw [quadFun_apply_sum] at h1 ⊢
    have h_eq : (∑ i, ∑ j, (c • a).ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j) +
        (∑ i, (c • a).ofLp.2.ofLp.1.ofLp i * ξ i) + (c • a).ofLp.1 =
        c.1 * ((∑ i, ∑ j, a.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j) +
          (∑ i, a.ofLp.2.ofLp.1.ofLp i * ξ i) + a.ofLp.1) := by
      have h2 : ∀ i j, (c • a).ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j =
          c.1 * (a.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j) := fun i j ↦ by
        change c.1 * a.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j = _; ring
      have h3 : ∀ i, (c • a).ofLp.2.ofLp.1.ofLp i * ξ i =
          c.1 * (a.ofLp.2.ofLp.1.ofLp i * ξ i) := fun i ↦ by
        change c.1 * a.ofLp.2.ofLp.1.ofLp i * ξ i = _; ring
      have h4 : (c • a).ofLp.1 = c.1 * a.ofLp.1 := rfl
      simp_rw [h2, h3, h4]
      simp only [Finset.mul_sum, mul_add]
    rw [h_eq]
    exact mul_nonneg c.2 h1
  isClosed' := by
    have heq : {y : MomentSpace n | ∀ ξ ∈ unitBox n,
        0 ≤ quadFun y.ofLp.2.ofLp.2.toMatrix y.ofLp.2.ofLp.1.ofLp y.ofLp.1 ξ} =
        ⋂ ξ ∈ unitBox n,
          {y | 0 ≤ quadFun y.ofLp.2.ofLp.2.toMatrix y.ofLp.2.ofLp.1.ofLp y.ofLp.1 ξ} := by
      ext y; simp
    rw [heq]
    refine isClosed_biInter fun ξ _ ↦ isClosed_le continuous_const ?_
    simp only [quadFun_apply_sum]
    fun_prop

/-- Cone `\mathcal{K}_2` of triples `(y₀, y, Y)` with `Y` submodular. -/
def submodularConeK2 (n : ℕ) : ProperCone ℝ (MomentSpace n) where
  carrier := {y | IsSubmodularMatrix y.ofLp.2.ofLp.2.toMatrix}
  add_mem' {a b} ha hb i j hij := by
    change a.ofLp.2.ofLp.2.toMatrix i j + b.ofLp.2.ofLp.2.toMatrix i j ≤ 0
    linarith [ha i j hij, hb i j hij]
  zero_mem' i j _ := by simp
  smul_mem' c {a} ha i j hij := by
    change c.1 * a.ofLp.2.ofLp.2.toMatrix i j ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos c.2 (ha i j hij)
  isClosed' := by
    have heq : {y : MomentSpace n | IsSubmodularMatrix y.ofLp.2.ofLp.2.toMatrix} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {y | y.ofLp.2.ofLp.2.toMatrix i j ≤ 0} := by
      ext y; simp [isSubmodularMatrix_iff]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (by fun_prop) continuous_const

/-- Cone `\mathcal{K} = \mathcal{K}_1 ⊓ \mathcal{K}_2` (`Eq. \ref{eq:mom}`) of submodular
quadratic forms nonnegative on `[0, 1]^n`. -/
noncomputable def copositiveSubmodConeK (n : ℕ) : ProperCone ℝ (MomentSpace n) :=
  nonnegPolyConeK1 n ⊓ submodularConeK2 n

/-- Homogeneous bordered block matrix `[[λ₀, λᵀ], [λ, W]]` on `Unit ⊕ n`. -/
def homogBorderedMatrix {n : Type*} (lam₀ : ℝ) (lam : n → ℝ) (W : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ lam₀)
    (Matrix.replicateRow Unit lam) (Matrix.replicateCol Unit lam) W

@[simp]
theorem homogBorderedMatrix_apply₁₁ {n : Type*} (lam₀ : ℝ) (lam : n → ℝ) (W : Matrix n n ℝ)
    (u v : Unit) :
    homogBorderedMatrix lam₀ lam W (Sum.inl u) (Sum.inl v) = lam₀ := by
  simp [homogBorderedMatrix]

@[simp]
theorem homogBorderedMatrix_apply₁₂ {n : Type*} (lam₀ : ℝ) (lam : n → ℝ) (W : Matrix n n ℝ)
    (u : Unit) (j : n) :
    homogBorderedMatrix lam₀ lam W (Sum.inl u) (Sum.inr j) = lam j := by
  simp [homogBorderedMatrix]

@[simp]
theorem homogBorderedMatrix_apply₂₁ {n : Type*} (lam₀ : ℝ) (lam : n → ℝ) (W : Matrix n n ℝ)
    (i : n) (v : Unit) :
    homogBorderedMatrix lam₀ lam W (Sum.inr i) (Sum.inl v) = lam i := by
  simp [homogBorderedMatrix]

@[simp]
theorem homogBorderedMatrix_apply₂₂ {n : Type*} (lam₀ : ℝ) (lam : n → ℝ) (W : Matrix n n ℝ)
    (i j : n) :
    homogBorderedMatrix lam₀ lam W (Sum.inr i) (Sum.inr j) = W i j := by
  simp [homogBorderedMatrix]

/-- At `λ₀ = 1`, `homogBorderedMatrix 1 x X` coincides with `borderedMatrix x X`. -/
theorem homogBorderedMatrix_one_eq_borderedMatrix {n : Type*} (x : n → ℝ) (X : Matrix n n ℝ) :
    homogBorderedMatrix 1 x X = borderedMatrix x X := by
  ext p q
  rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;> simp

/-- Semidefinite-representable moment set (`Proposition 3`, second equation):
`{(λ₀, λ, Λ) : ∃ W ∈ 𝕊ⁿ, Λ ≤ W ≤ λ eᵀ, diag(Λ) = diag(W), [[λ₀, λᵀ], [λ, W]] ⪰ 0}`. -/
def momentSDPSet (n : ℕ) : Set (MomentSpace n) :=
  {z | ∃ W : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, z.ofLp.2.ofLp.2.toMatrix i j ≤ W i j) ∧
    RLTUpperBound z.ofLp.2.ofLp.1.ofLp W ∧
    (∀ i, z.ofLp.2.ofLp.2.toMatrix i i = W i i) ∧
    (homogBorderedMatrix z.ofLp.1 z.ofLp.2.ofLp.1.ofLp W).PosSemidef}

theorem mem_momentSDPSet_iff {n : ℕ} {z : MomentSpace n} :
    z ∈ momentSDPSet n ↔
      ∃ W : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, z.ofLp.2.ofLp.2.toMatrix i j ≤ W i j) ∧
        RLTUpperBound z.ofLp.2.ofLp.1.ofLp W ∧
        (∀ i, z.ofLp.2.ofLp.2.toMatrix i i = W i i) ∧
        (homogBorderedMatrix z.ofLp.1 z.ofLp.2.ofLp.1.ofLp W).PosSemidef :=
  Iff.rfl

/-- Outer-approximation cone `\mathcal{M}_{\mathrm{SDP}}` defined by `momentSDPSet n`. -/
noncomputable def momentSDPCone (n : ℕ) : ProperCone ℝ (MomentSpace n) where
  carrier := momentSDPSet n
  add_mem' {a b} := by
    rintro ⟨Wa, hWa_lo, hWa_hi, hWa_diag, hWa_psd⟩ ⟨Wb, hWb_lo, hWb_hi, hWb_diag, hWb_psd⟩
    refine ⟨Wa + Wb, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · change a.ofLp.2.ofLp.2.toMatrix i j + b.ofLp.2.ofLp.2.toMatrix i j ≤ Wa i j + Wb i j
      linarith [hWa_lo i j, hWb_lo i j]
    · change Wa i j + Wb i j ≤ a.ofLp.2.ofLp.1.ofLp i + b.ofLp.2.ofLp.1.ofLp i
      linarith [hWa_hi i j, hWb_hi i j]
    · change a.ofLp.2.ofLp.2.toMatrix i i + b.ofLp.2.ofLp.2.toMatrix i i = Wa i i + Wb i i
      rw [hWa_diag i, hWb_diag i]
    · have hmat : homogBorderedMatrix (a + b).ofLp.1 (a + b).ofLp.2.ofLp.1.ofLp (Wa + Wb) =
          homogBorderedMatrix a.ofLp.1 a.ofLp.2.ofLp.1.ofLp Wa +
            homogBorderedMatrix b.ofLp.1 b.ofLp.2.ofLp.1.ofLp Wb := by
        ext p q
        rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;> rfl
      rw [hmat]
      exact hWa_psd.add hWb_psd
  zero_mem' := ⟨0, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ rfl, by
    have hmat : homogBorderedMatrix (0 : MomentSpace n).ofLp.1
        (0 : MomentSpace n).ofLp.2.ofLp.1.ofLp 0 = 0 := by
      ext p q; rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;> simp [homogBorderedMatrix]
    rw [hmat]
    exact Matrix.PosSemidef.zero⟩
  smul_mem' c {a} := by
    rintro ⟨Wa, hWa_lo, hWa_hi, hWa_diag, hWa_psd⟩
    refine ⟨c.1 • Wa, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · change c.1 * a.ofLp.2.ofLp.2.toMatrix i j ≤ c.1 * Wa i j
      exact mul_le_mul_of_nonneg_left (hWa_lo i j) c.2
    · change c.1 * Wa i j ≤ c.1 * a.ofLp.2.ofLp.1.ofLp i
      exact mul_le_mul_of_nonneg_left (hWa_hi i j) c.2
    · change c.1 * a.ofLp.2.ofLp.2.toMatrix i i = c.1 * Wa i i
      rw [hWa_diag i]
    · have hmat : homogBorderedMatrix (c • a).ofLp.1 (c • a).ofLp.2.ofLp.1.ofLp (c.1 • Wa) =
          c.1 • homogBorderedMatrix a.ofLp.1 a.ofLp.2.ofLp.1.ofLp Wa := by
        ext p q
        rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;> rfl
      rw [hmat]
      exact hWa_psd.smul c.2
  isClosed' := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    choose W hW_lo hW_hi hW_diag hW_psd using hu
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto u hlim).exists_norm_le
    let M : ℝ := B + 1
    have hW_bdd : ∀ k i j, W k i j ∈ Set.Icc (-M) M := by
      intro k i j
      have hu_norm : ‖u k‖ ≤ B := hB (u k) (Set.mem_range_self k)
      have h_ui : |(u k).ofLp.2.ofLp.1.ofLp i| ≤ B :=
        (PiLp.norm_apply_le (u k).ofLp.2.ofLp.1 i).trans
          ((norm_ofLp_fst_le (u k).ofLp.2).trans ((norm_ofLp_snd_le (u k)).trans hu_norm))
      have h_uij : |(u k).ofLp.2.ofLp.2.toMatrix i j| ≤ B := by
        have hsq : (u k).ofLp.2.ofLp.2.toMatrix i j ^ 2 ≤ ‖(u k).ofLp.2.ofLp.2‖ ^ 2 := by
          rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
          exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
              (Finset.mem_univ i))
        have h1 : |(u k).ofLp.2.ofLp.2.toMatrix i j| ≤ ‖(u k).ofLp.2.ofLp.2‖ := by
          rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
          exact hsq
        exact h1.trans
          ((norm_ofLp_snd_le (u k).ofLp.2).trans ((norm_ofLp_snd_le (u k)).trans hu_norm))
      exact ⟨by dsimp [M]; linarith [(abs_le.mp h_uij).1, hW_lo k i j],
        by dsimp [M]; linarith [(abs_le.mp h_ui).2, hW_hi k i j]⟩
    have hcomp : IsCompact {A : Matrix (Fin n) (Fin n) ℝ | ∀ i j, A i j ∈ Set.Icc (-M) M} := by
      have heq : {A : Matrix (Fin n) (Fin n) ℝ | ∀ i j, A i j ∈ Set.Icc (-M) M} =
          ⋂ i, ⋂ j, (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) ⁻¹' Set.Icc (-M) M := by
        ext A; simp
      rw [heq]
      refine (isCompact_Icc (a := fun _ _ ↦ -M) (b := fun _ _ ↦ M)).of_isClosed_subset ?_ ?_
      · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_Icc.preimage (continuous_apply_apply i j)
      · intro A hA
        have hA' : (A : Matrix (Fin n) (Fin n) ℝ) ∈
            ⋂ i, ⋂ j, (fun M0 : Matrix (Fin n) (Fin n) ℝ ↦ M0 i j) ⁻¹' Set.Icc (-M) M := hA
        exact ⟨fun i j ↦ (Set.mem_iInter.mp (Set.mem_iInter.mp hA' i) j).1,
          fun i j ↦ (Set.mem_iInter.mp (Set.mem_iInter.mp hA' i) j).2⟩
    let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
    have hU_le : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
    have hW_ev : ∀ᶠ k in (U : Filter ℕ),
        W k ∈ {A : Matrix (Fin n) (Fin n) ℝ | ∀ i j, A i j ∈ Set.Icc (-M) M} :=
      Filter.Eventually.of_forall hW_bdd
    obtain ⟨Wstar, _, hW_lim⟩ :=
      hcomp.ultrafilter_le_nhds (U.map W) (Filter.le_principal_iff.mpr hW_ev)
    have hlim_U : Filter.Tendsto u (U : Filter ℕ) (nhds z) := hlim.comp hU_le
    let proj1 : MomentSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
    let proj2 : MomentSpace n →L[ℝ] Matrix.SymmFrobenius (Fin n) :=
      (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
    have h0_lim : Filter.Tendsto (fun k ↦ (u k).ofLp.1) (U : Filter ℕ) (nhds z.ofLp.1) :=
      (WithLp.fstL 2 ℝ _ _).continuous.continuousAt.tendsto.comp hlim_U
    have h1_lim : ∀ i, Filter.Tendsto (fun k ↦ (u k).ofLp.2.ofLp.1.ofLp i) (U : Filter ℕ)
        (nhds (z.ofLp.2.ofLp.1.ofLp i)) := fun i ↦
      ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).comp proj1).continuous.continuousAt.tendsto.comp
        hlim_U
    have h2_lim : ∀ i j, Filter.Tendsto (fun k ↦ (u k).ofLp.2.ofLp.2.toMatrix i j)
        (U : Filter ℕ) (nhds (z.ofLp.2.ofLp.2.toMatrix i j)) := fun i j ↦
      ((continuous_apply_apply i j).comp
        (Matrix.SymmFrobenius.continuous_toMatrix.comp proj2.continuous)).continuousAt.tendsto.comp
        hlim_U
    have hW_entry : ∀ i j, Filter.Tendsto (fun k ↦ W k i j) (U : Filter ℕ) (nhds (Wstar i j)) :=
      fun i j ↦ (continuous_apply_apply i j).continuousAt.tendsto.comp hW_lim
    have hbord_entry : ∀ p q, Filter.Tendsto
        (fun k ↦ homogBorderedMatrix (u k).ofLp.1 (u k).ofLp.2.ofLp.1.ofLp (W k) p q)
        (U : Filter ℕ) (nhds (homogBorderedMatrix z.ofLp.1 z.ofLp.2.ofLp.1.ofLp Wstar p q)) := by
      intro p q
      rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;> simp only [homogBorderedMatrix,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.replicateRow_apply,
        Matrix.replicateCol_apply]
      · exact h0_lim
      · exact h1_lim j
      · exact h1_lim i
      · exact hW_entry i j
    refine ⟨Wstar, fun i j ↦ le_of_tendsto_of_tendsto' (h2_lim i j) (hW_entry i j)
        fun k ↦ hW_lo k i j,
      fun i j ↦ le_of_tendsto_of_tendsto' (hW_entry i j) (h1_lim i) fun k ↦ hW_hi k i j,
      fun i ↦ tendsto_nhds_unique (h2_lim i i)
        ((funext fun k ↦ hW_diag k i) ▸ hW_entry i i), ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext p q
      have hsym : (fun k ↦ homogBorderedMatrix (u k).ofLp.1
          (u k).ofLp.2.ofLp.1.ofLp (W k) q p) =
          fun k ↦ homogBorderedMatrix (u k).ofLp.1
            (u k).ofLp.2.ofLp.1.ofLp (W k) p q :=
        funext fun k ↦ (hW_psd k).isHermitian.apply p q
      exact tendsto_nhds_unique (hbord_entry q p) (by rw [hsym]; exact hbord_entry p q)
    · have ht : Filter.Tendsto (fun k ↦ star v ⬝ᵥ (homogBorderedMatrix (u k).ofLp.1
          (u k).ofLp.2.ofLp.1.ofLp (W k) *ᵥ v)) (U : Filter ℕ)
          (nhds (star v ⬝ᵥ (homogBorderedMatrix z.ofLp.1 z.ofLp.2.ofLp.1.ofLp Wstar *ᵥ v))) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ),
            (∀ i ∈ s, Filter.Tendsto (f i) (U : Filter ℕ) (nhds (l i))) →
            Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) (U : Filter ℕ) (nhds (∑ i ∈ s, l i)) := by
          intro ι _ s
          induction s using Finset.induction_on with
          | empty => intro _ _ _; simp
          | insert a s ha ih =>
            intro f l hfl
            simp only [Finset.sum_insert ha]
            exact (hfl a (Finset.mem_insert_self a s)).add
              (ih f l fun i hi ↦ hfl i (Finset.mem_insert_of_mem hi))
        refine hsum (Finset.univ : Finset (Unit ⊕ Fin n)) _ _ fun p _ ↦ ?_
        refine hsum (Finset.univ : Finset (Unit ⊕ Fin n)) _ _ fun q _ ↦ ?_
        exact tendsto_const_nhds.mul ((hbord_entry p q).mul_const (v q))
      exact ge_of_tendsto' ht fun k ↦ (hW_psd k).dotProduct_mulVec_nonneg v

/-- Semidefinite-representable polynomial set (`Proposition 3`, first equation):
`{(y₀, y, Y) : Y submodular, ∃ Z ∈ ℝ^{n×n}, Z ≥ 0,
[[y₀, (yᵀ - eᵀ Z)/2], [(y - Zᵀ e)/2, Y + (Z + Zᵀ)/2]] ⪰ 0}`. -/
def copositiveSubmodSDPSet (n : ℕ) : Set (MomentSpace n) :=
  {y | IsSubmodularMatrix y.ofLp.2.ofLp.2.toMatrix ∧
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ Z i j) ∧
      (Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ y.ofLp.1)
        (Matrix.replicateRow Unit fun j ↦ (y.ofLp.2.ofLp.1.ofLp j - ∑ i, Z i j) / 2)
        (Matrix.replicateCol Unit fun i ↦ (y.ofLp.2.ofLp.1.ofLp i - ∑ j, Z j i) / 2)
        (y.ofLp.2.ofLp.2.toMatrix + (1 / 2 : ℝ) • (Z + Zᵀ))).PosSemidef}

end MomentDefinitions

section MomentConeClosedness

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp01_mem_Icc (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma clamp01_eq_of_mem_Icc {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

private def coordBCF {n : ℕ} (i : Fin n) : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ξ ↦ clamp01 (ξ i), by dsimp [clamp01]; fun_prop⟩ 1 fun x y ↦ by
      simp only [ContinuousMap.coe_mk]
      exact abs_le.mpr ⟨by linarith [(clamp01_mem_Icc (x i)).1, (clamp01_mem_Icc (y i)).2],
        by linarith [(clamp01_mem_Icc (x i)).2, (clamp01_mem_Icc (y i)).1]⟩

private def prodCoordBCF {n : ℕ} (i j : Fin n) : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ξ ↦ clamp01 (ξ i) * clamp01 (ξ j), by dsimp [clamp01]; fun_prop⟩ 1 fun x y ↦ by
      simp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ clamp01 (x i) * clamp01 (x j) :=
        mul_nonneg (clamp01_mem_Icc _).1 (clamp01_mem_Icc _).1
      have hx1 : clamp01 (x i) * clamp01 (x j) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (clamp01_mem_Icc _).2 (clamp01_mem_Icc _).1).trans
          ((mul_one _).trans_le (clamp01_mem_Icc _).2)
      have hy0 : 0 ≤ clamp01 (y i) * clamp01 (y j) :=
        mul_nonneg (clamp01_mem_Icc _).1 (clamp01_mem_Icc _).1
      have hy1 : clamp01 (y i) * clamp01 (y j) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (clamp01_mem_Icc _).2 (clamp01_mem_Icc _).1).trans
          ((mul_one _).trans_le (clamp01_mem_Icc _).2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The degree-2 moment cone `\mathcal{M}` is closed in `MomentSpace n` via Prokhorov weak
compactness of bounded-mass Borel measures supported on `[0, 1]^n`. -/
theorem isClosed_momentConeM (n : ℕ) : IsClosed (momentConeM n) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  choose m hm_fin hm_null hu0 hu1 hu2_le hu2_diag using hu
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto u hlim).exists_norm_le
  let C : NNReal := ⟨max B 0, le_max_right B 0⟩
  let μ_fin : ℕ → FiniteMeasure (Fin n → ℝ) := fun k ↦ ⟨m k, hm_fin k⟩
  let K_meas : Set (FiniteMeasure (Fin n → ℝ)) :=
    {μ | μ.mass ≤ C ∧ μ (unitBox n)ᶜ = 0}
  have hμ_mem : ∀ k, μ_fin k ∈ K_meas := by
    intro k
    refine ⟨?_, (FiniteMeasure.null_iff_toMeasure_null (μ_fin k) _).mpr (hm_null k)⟩
    rw [← NNReal.coe_le_coe]
    have hmass : ((μ_fin k).mass : ℝ) = (u k).ofLp.1 := by
      rw [FiniteMeasure.mass, ← FiniteMeasure.measureReal_eq_coe_coeFn]
      exact (hu0 k).symm
    have h0_le : |(u k).ofLp.1| ≤ B :=
      (Real.norm_eq_abs (u k).ofLp.1 ▸ norm_ofLp_fst_le (u k)).trans
        (hB (u k) (Set.mem_range_self k))
    rw [hmass]
    exact ((abs_le.mp h0_le).2).trans (le_max_left B 0)
  have hcomp : IsCompact K_meas :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact C (isCompact_unitBox n)
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU_le : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hμ_ev : ∀ᶠ k in (U : Filter ℕ), μ_fin k ∈ K_meas := Filter.Eventually.of_forall hμ_mem
  obtain ⟨μstar, hμstar_mem, hμ_lim⟩ :=
    hcomp.ultrafilter_le_nhds (U.map μ_fin) (Filter.le_principal_iff.mpr hμ_ev)
  have hlim_U : Filter.Tendsto u (U : Filter ℕ) (nhds z) := hlim.comp hU_le
  let proj1 : MomentSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
  let proj2 : MomentSpace n →L[ℝ] Matrix.SymmFrobenius (Fin n) :=
    (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
  have h0_U : Filter.Tendsto (fun k ↦ (u k).ofLp.1) (U : Filter ℕ) (nhds z.ofLp.1) :=
    (WithLp.fstL 2 ℝ _ _).continuous.continuousAt.tendsto.comp hlim_U
  have h1_U : ∀ i, Filter.Tendsto (fun k ↦ (u k).ofLp.2.ofLp.1.ofLp i) (U : Filter ℕ)
      (nhds (z.ofLp.2.ofLp.1.ofLp i)) := fun i ↦
    ((PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).comp proj1).continuous.continuousAt.tendsto.comp
      hlim_U
  have h2_U : ∀ i j, Filter.Tendsto (fun k ↦ (u k).ofLp.2.ofLp.2.toMatrix i j) (U : Filter ℕ)
      (nhds (z.ofLp.2.ofLp.2.toMatrix i j)) := fun i j ↦
    ((continuous_apply_apply i j).comp
      (Matrix.SymmFrobenius.continuous_toMatrix.comp proj2.continuous)).continuousAt.tendsto.comp
      hlim_U
  have hint_tendsto := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim
  have hstar_null : (μstar : Measure (Fin n → ℝ)) (unitBox n)ᶜ = 0 :=
    (FiniteMeasure.null_iff_toMeasure_null μstar _).mp hμstar_mem.2
  have h1_eq : ∀ {ν : Measure (Fin n → ℝ)} (hν : ν (unitBox n)ᶜ = 0) (i : Fin n),
      ∫ ξ, coordBCF i ξ ∂ν = ∫ ξ, ξ i ∂ν := by
    intro ν hν i
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hν] with ξ hξ
    exact clamp01_eq_of_mem_Icc (mem_unitBox_iff.mp hξ i)
  have h2_eq : ∀ {ν : Measure (Fin n → ℝ)} (hν : ν (unitBox n)ᶜ = 0) (i j : Fin n),
      ∫ ξ, prodCoordBCF i j ξ ∂ν = ∫ ξ, ξ i * ξ j ∂ν := by
    intro ν hν i j
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hν] with ξ hξ
    simp only [prodCoordBCF, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    rw [clamp01_eq_of_mem_Icc (mem_unitBox_iff.mp hξ i),
      clamp01_eq_of_mem_Icc (mem_unitBox_iff.mp hξ j)]
  refine ⟨(μstar : Measure (Fin n → ℝ)), μstar.isFiniteMeasure, hstar_null, ?_,
    fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hmass_lim := hint_tendsto (BoundedContinuousFunction.const (Fin n → ℝ) 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul,
      mul_one] at hmass_lim
    have heq : (fun k ↦ (u k).ofLp.1) = fun k ↦ (μ_fin k : Measure (Fin n → ℝ)).real Set.univ :=
      funext fun k ↦ hu0 k
    exact tendsto_nhds_unique h0_U (heq ▸ hmass_lim)
  · have hi_lim := hint_tendsto (coordBCF i)
    dsimp only [μ_fin, FiniteMeasure.toMeasure_mk] at hi_lim
    simp_rw [h1_eq (hm_null _), h1_eq hstar_null] at hi_lim
    have heq : (fun k ↦ (u k).ofLp.2.ofLp.1.ofLp i) = fun k ↦ ∫ ξ, ξ i ∂(m k) :=
      funext fun k ↦ hu1 k i
    exact tendsto_nhds_unique (h1_U i) (heq ▸ hi_lim)
  · have hij_lim := hint_tendsto (prodCoordBCF i j)
    dsimp only [μ_fin, FiniteMeasure.toMeasure_mk] at hij_lim
    simp_rw [h2_eq (hm_null _), h2_eq hstar_null] at hij_lim
    exact le_of_tendsto_of_tendsto' (h2_U i j) hij_lim fun k ↦ hu2_le k i j
  · have hii_lim := hint_tendsto (prodCoordBCF i i)
    dsimp only [μ_fin, FiniteMeasure.toMeasure_mk] at hii_lim
    simp_rw [h2_eq (hm_null _), h2_eq hstar_null] at hii_lim
    have heq : (fun k ↦ (u k).ofLp.2.ofLp.2.toMatrix i i) = fun k ↦ ∫ ξ, ξ i * ξ i ∂(m k) :=
      funext fun k ↦ hu2_diag k i
    exact tendsto_nhds_unique (h2_U i i) (heq ▸ hii_lim)

/-- The closed convex cone `\mathcal{M}` bundled as a `ProperCone ℝ (MomentSpace n)`. -/
def momentConeProperM (n : ℕ) : ProperCone ℝ (MomentSpace n) where
  carrier := momentConeM n
  add_mem' {a b} := by
    rintro ⟨ma, hma_fin, hma_null, ha0, ha1, ha2_le, ha2_diag⟩
      ⟨mb, hmb_fin, hmb_null, hb0, hb1, hb2_le, hb2_diag⟩
    have hint1 : ∀ {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν],
        ν (unitBox n)ᶜ = 0 → ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ν := fun hν i ↦ by
      rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)]
      exact (continuous_apply i).continuousOn.integrableOn_compact (isCompact_unitBox n)
    have hint2 : ∀ {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν],
        ν (unitBox n)ᶜ = 0 → ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) ν :=
      fun hν i j ↦ by
        rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)]
        exact ((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact
          (isCompact_unitBox n)
    refine ⟨ma + mb, inferInstance, by simp [hma_null, hmb_null], ?_, fun i ↦ ?_, fun i j ↦ ?_,
      fun i ↦ ?_⟩
    · change a.ofLp.1 + b.ofLp.1 = (ma + mb).real Set.univ
      rw [Measure.real, add_apply,
        ENNReal.toReal_add (measure_ne_top ma _) (measure_ne_top mb _)]
      exact congrArg₂ (· + ·) ha0 hb0
    · change a.ofLp.2.ofLp.1.ofLp i + b.ofLp.2.ofLp.1.ofLp i = ∫ ξ, ξ i ∂(ma + mb)
      rw [integral_add_measure (hint1 hma_null i) (hint1 hmb_null i), ha1 i, hb1 i]
    · change a.ofLp.2.ofLp.2.toMatrix i j + b.ofLp.2.ofLp.2.toMatrix i j ≤ ∫ ξ, ξ i * ξ j ∂(ma + mb)
      rw [integral_add_measure (hint2 hma_null i j) (hint2 hmb_null i j)]
      linarith [ha2_le i j, hb2_le i j]
    · change a.ofLp.2.ofLp.2.toMatrix i i + b.ofLp.2.ofLp.2.toMatrix i i = ∫ ξ, ξ i * ξ i ∂(ma + mb)
      rw [integral_add_measure (hint2 hma_null i i) (hint2 hmb_null i i), ha2_diag i, hb2_diag i]
  zero_mem' := ⟨0, inferInstance, by simp, by simp [Measure.real], fun _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c {a} := by
    rintro ⟨ma, hma_fin, hma_null, ha0, ha1, ha2_le, ha2_diag⟩
    have hsmul_fin : IsFiniteMeasure (ENNReal.ofReal c.1 • ma) :=
      ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ma _)]⟩
    refine ⟨ENNReal.ofReal c.1 • ma, hsmul_fin, by simp [hma_null], ?_, fun i ↦ ?_,
      fun i j ↦ ?_, fun i ↦ ?_⟩
    · change c.1 * a.ofLp.1 = (ENNReal.ofReal c.1 • ma).real Set.univ
      rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal c.2]
      exact congrArg (c.1 * ·) ha0
    · change c.1 * a.ofLp.2.ofLp.1.ofLp i = ∫ ξ, ξ i ∂(ENNReal.ofReal c.1 • ma)
      rw [integral_smul_measure, ENNReal.toReal_ofReal c.2, smul_eq_mul, ha1 i]
    · change c.1 * a.ofLp.2.ofLp.2.toMatrix i j ≤ ∫ ξ, ξ i * ξ j ∂(ENNReal.ofReal c.1 • ma)
      rw [integral_smul_measure, ENNReal.toReal_ofReal c.2, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (ha2_le i j) c.2
    · change c.1 * a.ofLp.2.ofLp.2.toMatrix i i = ∫ ξ, ξ i * ξ i ∂(ENNReal.ofReal c.1 • ma)
      rw [integral_smul_measure, ENNReal.toReal_ofReal c.2, smul_eq_mul, ha2_diag i]
  isClosed' := isClosed_momentConeM n

end MomentConeClosedness

end Papers.arxiv_2504_03996

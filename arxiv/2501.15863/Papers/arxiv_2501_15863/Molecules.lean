/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Cabrera-Padilla, A. Jiménez-Vargas,
   A. Keten Çopur, "On p-summability in weighted Banach spaces of holomorphic functions",
   arXiv:2501.15863, https://arxiv.org/abs/2501.15863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15863.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Banach-Valued $\mathcal{H}_v$-Molecules and Projective Norm Counterexample

Elementary evaluation tensors $v(x)\delta_x \otimes y$, the space of $F$-valued
$\mathcal{H}_v$-molecules $\mathrm{lin}((v\Delta_v)(U)) \otimes F$, the atomic projective norm
$\pi(\gamma)$, the sound inequality $\|\gamma\| \le \pi(\gamma)$, and an explicit refutation of
the converse equality $\|\gamma\| = \pi(\gamma)$ on the open unit disk with weight $v(z) = 1 - |z|$.

## Main declarations

* `Papers.«arxiv-2501.15863».evalTensor` and `Papers.«arxiv-2501.15863».weightedEvalTensor`:
  elementary tensors $\delta_x \otimes y$ and $v(x)\delta_x \otimes y$ in
  $\mathcal{H}_v(U, F^*)^*$ with $\|v(x)\delta_x \otimes y\| = v(x)\|\delta_x\|\|y\|$.
* `Papers.«arxiv-2501.15863».weightedMoleculeSpace` and `Papers.«arxiv-2501.15863».IsMoleculeRep`:
  the space $\mathrm{lin}((v\Delta_v)(U)) \otimes F$ of $F$-valued $\mathcal{H}_v$-molecules and
  finite molecular representations.
* `Papers.«arxiv-2501.15863».moleculeProjectiveNorm` and
  `Papers.«arxiv-2501.15863».norm_le_moleculeProjectiveNorm`: the atomic projective norm
  $\pi(\gamma)$ and the sound inequality $\|\gamma\| \le \pi(\gamma)$.
* `Papers.«arxiv-2501.15863».diskOpen`, `Papers.«arxiv-2501.15863».diskWeight`,
  `Papers.«arxiv-2501.15863».diskLagrangeWeighted`,
  `Papers.«arxiv-2501.15863».exists_prop_projectiveNorm_ne`, and
  `Papers.«arxiv-2501.15863».refute_prop_projectiveNorm_eq`: refutation under standard Lean axioms
  of the converse equality $\|\gamma\| = \pi(\gamma)$ on the unit disk with weight
  $v(z) = 1 - |z|$.

## Source correspondence

Formalizes Section 2 (`arXiv:2501.15863v5`,
`On-p-summability__v2,_March_24_2026_.tex`):
* Proposition 2.1 (`prop-navidad`) and Definition 2.2.
* Proposition 2.3 (`teo-L`).

## Formalization notes

* Proposition 2.3 (`teo-L`, `On-p-summability__v2,_March_24_2026_.tex`): the upper bound
  $\|\gamma\| \le \pi(\gamma)$ holds unconditionally, while the converse equality
  $\|\gamma\| = \pi(\gamma)$ fails in general under the standing assumptions. The source proof
  assumes that $\Delta_v$ differentiates into the unclosed algebraic span
  $\mathrm{lin}((v\Delta_v)(U))$. Counterexample on $E = F = \mathbb{C}$, $U = \mathbb{D}$,
  $v(z) = 1 - |z|$: `diskCounterexampleMolecule` satisfies $\|\gamma\| < 1$ and $2 \le \pi(\gamma)$
  (`refute_prop_projectiveNorm_eq`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set TopologicalSpace Topology
open WeightedHolomorphicFunctions

namespace Papers.arxiv_2501_15863

section PropNavidad

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Elementary point-evaluation tensor $\delta_x \otimes y \in \mathcal{H}_v(U, F^*)^*$, acting
by $(\delta_x \otimes y)(f) = \langle f(x), y \rangle$. -/
def evalTensor {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F) :
    StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)) :=
  LinearMap.mkContinuous
    { toFun f := f x y
      map_add' _ _ := by simp
      map_smul' _ _ := by simp [smul_eq_mul] }
    (‖evalFunctional v x‖ * ‖y‖) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hfx : ‖f x‖ ≤ ‖f‖ * ‖evalFunctional v x‖ := by
        calc ‖f x‖ = ‖linearization f (canonicalMap v x)‖ := by
                rw [linearization_apply_canonicalMap]
          _ ≤ ‖linearization f‖ * ‖canonicalMap v x‖ :=
              (linearization f).le_opNorm (canonicalMap v x)
          _ = ‖f‖ * ‖evalFunctional v x‖ := by
              rw [norm_linearization]
              change ‖f‖ * ‖((canonicalMap v x : geometricPredual v) :
                StrongDual ℂ (WeightedHolomorphic v ℂ))‖ = ‖f‖ * ‖evalFunctional v x‖
              rw [canonicalMap_apply_coe]
      calc ‖f x y‖ ≤ ‖f x‖ * ‖y‖ := (f x).le_opNorm y
        _ ≤ (‖f‖ * ‖evalFunctional v x‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right hfx (_root_.norm_nonneg y)
        _ = ‖evalFunctional v x‖ * ‖y‖ * ‖f‖ := by ring

@[simp] theorem evalTensor_apply {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F)
    (f : WeightedHolomorphic v (StrongDual ℂ F)) : evalTensor v x y f = f x y := by
  simp [evalTensor]

@[simp] theorem evalTensor_zero {U : Opens E} (v : HolomorphicWeight U) (x : U) :
    evalTensor v x (0 : F) = 0 := by ext f; simp

theorem evalTensor_add {U : Opens E} (v : HolomorphicWeight U) (x : U) (y₁ y₂ : F) :
    evalTensor v x (y₁ + y₂) = evalTensor v x y₁ + evalTensor v x y₂ := by ext f; simp

theorem evalTensor_smul {U : Opens E} (v : HolomorphicWeight U) (x : U) (c : ℂ) (y : F) :
    evalTensor v x (c • y) = c • evalTensor v x y := by ext f; simp [smul_eq_mul]

/-- Norm identity $\|\delta_x \otimes y\| = \|\delta_x\|\|y\|$. -/
theorem norm_evalTensor {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F) :
    ‖evalTensor v x y‖ = ‖evalFunctional v x‖ * ‖y‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _
      (mul_nonneg (_root_.norm_nonneg (evalFunctional v x)) (_root_.norm_nonneg y)) _) ?_
  by_cases hy : y = 0
  · simp [hy]
  · obtain ⟨yStar, hyStar_norm, hyStar_val⟩ := exists_dual_vector ℂ y (norm_ne_zero_iff.2 hy)
    obtain ⟨gx, hgx_mem, hgx_val⟩ := exists_norm_attaining_evalFunctional v x
    let f : WeightedHolomorphic v (StrongDual ℂ F) := smulLeft gx yStar
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [norm_smulLeft, hyStar_norm, mul_one]; exact mem_closedBall_zero_iff.1 hgx_mem
    have hval : evalTensor v x y f = (‖evalFunctional v x‖ : ℂ) * (‖y‖ : ℂ) := by
      simp [f, evalTensor_apply, smulLeft_apply, hgx_val, hyStar_val]
    calc ‖evalFunctional v x‖ * ‖y‖
        = ‖(‖evalFunctional v x‖ : ℂ) * (‖y‖ : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (_root_.norm_nonneg _),
              Real.norm_of_nonneg (_root_.norm_nonneg _)]
      _ = ‖evalTensor v x y f‖ := congrArg norm hval.symm
      _ ≤ ‖evalTensor v x y‖ * ‖f‖ := (evalTensor v x y).le_opNorm f
      _ ≤ ‖evalTensor v x y‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (_root_.norm_nonneg _)
      _ = ‖evalTensor v x y‖ := mul_one _

/-- The weighted elementary evaluation tensor
$v(x)\delta_x \otimes y \in \mathcal{H}_v(U, F^*)^*$. -/
def weightedEvalTensor {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F) :
    StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)) :=
  (v x : ℂ) • evalTensor v x y

theorem weightedEvalTensor_def {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F) :
    weightedEvalTensor v x y = (v x : ℂ) • evalTensor v x y := by simp [weightedEvalTensor]

@[simp] theorem weightedEvalTensor_apply {U : Opens E} (v : HolomorphicWeight U)
    (x : U) (y : F) (f : WeightedHolomorphic v (StrongDual ℂ F)) :
    weightedEvalTensor v x y f = (v x : ℂ) * f x y := by simp [weightedEvalTensor_def]

@[simp] theorem weightedEvalTensor_zero {U : Opens E} (v : HolomorphicWeight U) (x : U) :
    weightedEvalTensor v x (0 : F) = 0 := by simp [weightedEvalTensor_def]

theorem weightedEvalTensor_add {U : Opens E} (v : HolomorphicWeight U) (x : U) (y₁ y₂ : F) :
    weightedEvalTensor v x (y₁ + y₂) =
      weightedEvalTensor v x y₁ + weightedEvalTensor v x y₂ := by
  simp [weightedEvalTensor_def, evalTensor_add, smul_add]

theorem weightedEvalTensor_smul {U : Opens E} (v : HolomorphicWeight U) (x : U) (c : ℂ) (y : F) :
    weightedEvalTensor v x (c • y) = c • weightedEvalTensor v x y := by
  ext f; simp [weightedEvalTensor_apply, smul_eq_mul]; ring

/-- Norm formula $\|v(x)\delta_x \otimes y\| = v(x)\|\delta_x\|\|y\|$. -/
theorem norm_weightedEvalTensor {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F) :
    ‖weightedEvalTensor v x y‖ = v x * ‖evalFunctional v x‖ * ‖y‖ := by
  rw [weightedEvalTensor_def, norm_smul, norm_evalTensor, Complex.norm_real,
    Real.norm_of_nonneg (v.pos x).le, mul_assoc]

end PropNavidad

section MoleculeSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The space $\mathrm{lin}((v\Delta_v)(U)) \otimes F$ of $F$-valued
$\mathcal{H}_v$-molecules on $U$ inside $\mathcal{H}_v(U, F^*)^*$. -/
def weightedMoleculeSpace {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Submodule ℂ (StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F))) :=
  Submodule.span ℂ {γ | ∃ (x : U) (y : F), γ = weightedEvalTensor v x y}

theorem weightedMoleculeSpace_def {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    weightedMoleculeSpace v F =
      Submodule.span ℂ {γ | ∃ (x : U) (y : F), γ = weightedEvalTensor v x y} := by
  simp [weightedMoleculeSpace]

end MoleculeSpace

section MoleculeRep

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem mem_weightedMoleculeSpace_iff {U : Opens E} (v : HolomorphicWeight U)
    (γ : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F))) :
    γ ∈ weightedMoleculeSpace v F ↔
      γ ∈ Submodule.span ℂ {η | ∃ (x : U) (y : F), η = weightedEvalTensor v x y} := by
  rw [weightedMoleculeSpace_def]

theorem weightedEvalTensor_mem {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F) :
    weightedEvalTensor v x y ∈ weightedMoleculeSpace v F :=
  (mem_weightedMoleculeSpace_iff v _).2 (Submodule.subset_span ⟨x, y, rfl⟩)

theorem evalTensor_mem {U : Opens E} (v : HolomorphicWeight U) (x : U) (y : F) :
    evalTensor v x y ∈ weightedMoleculeSpace v F := by
  have hv : (v x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (v.ne_zero x)
  have heq : evalTensor v x y = ((v x : ℂ)⁻¹) • weightedEvalTensor v x y := by
    rw [weightedEvalTensor_def, smul_smul, inv_mul_cancel₀ hv, one_smul]
  rw [heq]; exact (weightedMoleculeSpace v F).smul_mem _ (weightedEvalTensor_mem v x y)

/-- Finite molecular representation
$\gamma = \sum_{i=1}^n \lambda_i v(x_i) \delta_{x_i} \otimes y_i$
for an element $\gamma \in \mathrm{lin}((v\Delta_v)(U)) \otimes F$. -/
def IsMoleculeRep {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    (γ : weightedMoleculeSpace v F) (lam : Fin n → ℂ) (x : Fin n → U)
    (y : Fin n → F) : Prop :=
  (γ : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F))) =
    ∑ i : Fin n, lam i • weightedEvalTensor v (x i) (y i)

theorem isMoleculeRep_iff {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    (γ : weightedMoleculeSpace v F) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F) :
    IsMoleculeRep γ lam x y ↔
      (γ : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F))) =
        ∑ i : Fin n, lam i • weightedEvalTensor v (x i) (y i) :=
  Iff.rfl

theorem isMoleculeRep_single {U : Opens E} (v : HolomorphicWeight U) (x₀ : U) (y₀ : F) :
    IsMoleculeRep ⟨weightedEvalTensor v x₀ y₀, weightedEvalTensor_mem v x₀ y₀⟩
      (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ x₀) (fun _ ↦ y₀) := by simp [isMoleculeRep_iff]

theorem isMoleculeRep_zero {U : Opens E} (v : HolomorphicWeight U) :
    IsMoleculeRep (0 : weightedMoleculeSpace v F) Fin.elim0 Fin.elim0 Fin.elim0 := by
  simp [isMoleculeRep_iff]

theorem isMoleculeRep_add {U : Opens E} {v : HolomorphicWeight U} {n₁ n₂ : ℕ}
    {γ₁ γ₂ : weightedMoleculeSpace v F}
    {lam₁ : Fin n₁ → ℂ} {x₁ : Fin n₁ → U} {y₁ : Fin n₁ → F}
    {lam₂ : Fin n₂ → ℂ} {x₂ : Fin n₂ → U} {y₂ : Fin n₂ → F}
    (h₁ : IsMoleculeRep γ₁ lam₁ x₁ y₁) (h₂ : IsMoleculeRep γ₂ lam₂ x₂ y₂) :
    IsMoleculeRep (γ₁ + γ₂)
      (Fin.append lam₁ lam₂) (Fin.append x₁ x₂) (Fin.append y₁ y₂) := by
  rw [isMoleculeRep_iff, Submodule.coe_add, h₁, h₂, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

theorem isMoleculeRep_smul {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    {γ : weightedMoleculeSpace v F}
    {lam : Fin n → ℂ} {x : Fin n → U} {y : Fin n → F}
    (c : ℂ) (h : IsMoleculeRep γ lam x y) :
    IsMoleculeRep (c • γ) (fun i ↦ c * lam i) x y := by
  rw [isMoleculeRep_iff, Submodule.coe_smul, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_smul c (lam i) _

theorem isMoleculeRep_apply {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    {γ : weightedMoleculeSpace v F}
    {lam : Fin n → ℂ} {x : Fin n → U} {y : Fin n → F}
    (h : IsMoleculeRep γ lam x y) (f : WeightedHolomorphic v (StrongDual ℂ F)) :
    γ.1 f = ∑ i : Fin n, lam i * (v (x i) : ℂ) * f (x i) (y i) := by
  rw [h, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]

/-- Every element of `weightedMoleculeSpace v F` admits a finite molecular representation. -/
theorem exists_isMoleculeRep {U : Opens E} {v : HolomorphicWeight U}
    (γ : weightedMoleculeSpace v F) :
    ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F), IsMoleculeRep γ lam x y := by
  have hgen : ∀ u ∈ Submodule.span ℂ
      {η : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)) |
        ∃ (x : U) (y : F), η = weightedEvalTensor v x y},
      ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
        u = ∑ i : Fin n, lam i • weightedEvalTensor v (x i) (y i) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨x₀, y₀, rfl⟩ := hη
      exact ⟨1, fun _ ↦ 1, fun _ ↦ x₀, fun _ ↦ y₀, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
    | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      obtain ⟨n₁, lam₁, x₁, y₁, h₁⟩ := ih₁
      obtain ⟨n₂, lam₂, x₂, y₂, h₂⟩ := ih₂
      exact ⟨n₁ + n₂, Fin.append lam₁ lam₂, Fin.append x₁ x₂, Fin.append y₁ y₂,
        isMoleculeRep_add (γ₁ := ⟨u₁, (mem_weightedMoleculeSpace_iff v u₁).2 hu₁⟩)
          (γ₂ := ⟨u₂, (mem_weightedMoleculeSpace_iff v u₂).2 hu₂⟩) h₁ h₂⟩
    | smul c u hu ih =>
      obtain ⟨n, lam, x, y, h⟩ := ih
      exact ⟨n, fun i ↦ c * lam i, x, y,
        isMoleculeRep_smul (γ := ⟨u, (mem_weightedMoleculeSpace_iff v u).2 hu⟩) c h⟩
  exact hgen γ.1 ((mem_weightedMoleculeSpace_iff v γ.1).1 γ.2)

end MoleculeRep

section ProjectiveNorm

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The atomic projective expression $\pi(\gamma)$, defined as the infimum of
$\sum_{i=1}^n |\lambda_i| v(x_i) \|\delta_{x_i}\| \|y_i\|$ over all finite molecular
representations $\gamma = \sum_{i=1}^n \lambda_i v(x_i)\delta_{x_i} \otimes y_i$. -/
def moleculeProjectiveNorm {U : Opens E} {v : HolomorphicWeight U}
    (γ : weightedMoleculeSpace v F) : ℝ :=
  sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
    IsMoleculeRep γ lam x y ∧
      t = ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖}

theorem moleculeProjectiveNorm_def {U : Opens E} {v : HolomorphicWeight U}
    (γ : weightedMoleculeSpace v F) :
    moleculeProjectiveNorm γ =
      sInf {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
        IsMoleculeRep γ lam x y ∧
          t = ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖} := by
  simp [moleculeProjectiveNorm]

private lemma moleculeProjectiveNorm_mem_nonneg {U : Opens E} {v : HolomorphicWeight U}
    {γ : weightedMoleculeSpace v F} {t : ℝ}
    (ht : t ∈ {t : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (x : Fin n → U) (y : Fin n → F),
      IsMoleculeRep γ lam x y ∧
        t = ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖}) :
    0 ≤ t := by
  rcases ht with ⟨n, lam, x, y, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (v.pos (x i)).le)
      (_root_.norm_nonneg _)) (_root_.norm_nonneg _)

theorem moleculeProjectiveNorm_nonneg {U : Opens E} {v : HolomorphicWeight U}
    (γ : weightedMoleculeSpace v F) : 0 ≤ moleculeProjectiveNorm γ :=
  (moleculeProjectiveNorm_def γ).symm ▸
    Real.sInf_nonneg fun _ h ↦ moleculeProjectiveNorm_mem_nonneg h

theorem moleculeProjectiveNorm_le {U : Opens E} {v : HolomorphicWeight U} {n : ℕ}
    {γ : weightedMoleculeSpace v F} {lam : Fin n → ℂ} {x : Fin n → U} {y : Fin n → F}
    (h : IsMoleculeRep γ lam x y) :
    moleculeProjectiveNorm γ ≤
      ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖ :=
  csInf_le ⟨0, fun _ ht ↦ moleculeProjectiveNorm_mem_nonneg ht⟩ ⟨n, lam, x, y, h, rfl⟩

private lemma moleculeProjectiveNorm_smul_le {U : Opens E} {v : HolomorphicWeight U}
    (c : ℂ) (γ : weightedMoleculeSpace v F) :
    moleculeProjectiveNorm (c • γ) ≤ ‖c‖ * moleculeProjectiveNorm γ := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, norm_zero, zero_mul]
    exact (moleculeProjectiveNorm_le (isMoleculeRep_zero (F := F) v)).trans_eq (by simp)
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [mul_comm, ← div_le_iff₀ hc_pos]
    obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
    refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro _ ⟨n, lam, x, y, h, rfl⟩
    rw [div_le_iff₀ hc_pos, mul_comm]
    refine (moleculeProjectiveNorm_le (isMoleculeRep_smul c h)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul]; ring

theorem moleculeProjectiveNorm_smul {U : Opens E} {v : HolomorphicWeight U}
    (c : ℂ) (γ : weightedMoleculeSpace v F) :
    moleculeProjectiveNorm (c • γ) = ‖c‖ * moleculeProjectiveNorm γ := by
  refine le_antisymm (moleculeProjectiveNorm_smul_le c γ) ?_
  by_cases hc : c = 0
  · subst hc; simp [moleculeProjectiveNorm_nonneg]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hinv := moleculeProjectiveNorm_smul_le c⁻¹ (c • γ)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

theorem moleculeProjectiveNorm_add_le {U : Opens E} {v : HolomorphicWeight U}
    (γ₁ γ₂ : weightedMoleculeSpace v F) :
    moleculeProjectiveNorm (γ₁ + γ₂) ≤
      moleculeProjectiveNorm γ₁ + moleculeProjectiveNorm γ₂ := by
  obtain ⟨n₁₀, lam₁₀, x₁₀, y₁₀, h₁₀⟩ := exists_isMoleculeRep γ₁
  obtain ⟨n₂₀, lam₂₀, x₂₀, y₂₀, h₂₀⟩ := exists_isMoleculeRep γ₂
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, n₁₀, lam₁₀, x₁₀, y₁₀, h₁₀, rfl⟩ ?_
  rintro _ ⟨n₁, lam₁, x₁, y₁, h₁, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf ⟨_, n₂₀, lam₂₀, x₂₀, y₂₀, h₂₀, rfl⟩ ?_
  rintro _ ⟨n₂, lam₂, x₂, y₂, h₂, rfl⟩
  rw [sub_le_iff_le_add']
  refine (moleculeProjectiveNorm_le (isMoleculeRep_add h₁ h₂)).trans_eq ?_
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Unconditional bound $\|\gamma\| \le \pi(\gamma)$ for every
$F$-valued $\mathcal{H}_v$-molecule $\gamma$. -/
theorem norm_le_moleculeProjectiveNorm {U : Opens E} {v : HolomorphicWeight U}
    (γ : weightedMoleculeSpace v F) : ‖γ‖ ≤ moleculeProjectiveNorm γ := by
  obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ
  refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
  rintro _ ⟨n, lam, x, y, h, rfl⟩
  change ‖(γ : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)))‖ ≤ _
  rw [h]
  calc ‖∑ i : Fin n, lam i • weightedEvalTensor v (x i) (y i)‖
      ≤ ∑ i : Fin n, ‖lam i • weightedEvalTensor v (x i) (y i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖lam i‖ * v (x i) * ‖evalFunctional v (x i)‖ * ‖y i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, norm_weightedEvalTensor]; ring

end ProjectiveNorm

section DiskCounterexample

/-- The open unit disk $\mathbb{D} = B(0, 1) \subseteq \mathbb{C}$. -/
def diskOpen : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem diskOpen_coe : (diskOpen : Set ℂ) = Metric.ball 0 1 := by simp [diskOpen]

@[simp] theorem mem_diskOpen_iff (z : ℂ) : z ∈ diskOpen ↔ ‖z‖ < 1 := by
  change z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ < 1; simp [Metric.mem_ball, dist_zero_right]

theorem mem_diskOpen_coe_iff (z : ℂ) : z ∈ (diskOpen : Set ℂ) ↔ ‖z‖ < 1 := mem_diskOpen_iff z

/-- The radial weight $v(z) = 1 - |z|$ on the open unit disk $\mathbb{D}$. -/
def diskWeight : HolomorphicWeight diskOpen where
  toFun z := 1 - ‖z.1‖
  continuous_toFun := continuous_const.sub (continuous_norm.comp continuous_subtype_val)
  pos' z := sub_pos.2 ((mem_diskOpen_iff z.1).1 z.2)

@[simp] theorem diskWeight_apply (z : diskOpen) : diskWeight z = 1 - ‖z.1‖ := by simp [diskWeight]

theorem diskWeight_le_one (z : diskOpen) : diskWeight z ≤ 1 :=
  (diskWeight_apply z).symm ▸ sub_le_self 1 (_root_.norm_nonneg z.1)

/-- The weight $v(z) = 1 - |z|$ approaches $0$ near the boundary of $\mathbb{D}$. -/
theorem diskWeight_inf_zero : ∀ ε > 0, ∃ z : diskOpen, diskWeight z < ε := by
  intro ε hε
  let r : ℝ := max 0 (1 - ε / 2)
  have hr0 : 0 ≤ r := le_max_left 0 _
  have hz : (r : ℂ) ∈ diskOpen := by
    rw [mem_diskOpen_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact max_lt zero_lt_one (sub_lt_self 1 (half_pos hε))
  refine ⟨⟨(r : ℂ), hz⟩, ?_⟩
  rw [diskWeight_apply, Complex.norm_real, Real.norm_of_nonneg hr0]
  linarith [le_max_right 0 (1 - ε / 2)]

/-- Exact weighted norm identity $v(z)\|\delta_z\| = 1$ on the unit disk with $v(z) = 1 - |z|$. -/
theorem diskWeight_mul_norm_evalFunctional (z : diskOpen) :
    diskWeight z * ‖evalFunctional diskWeight z‖ = 1 := by
  refine le_antisymm (mul_norm_evalFunctional_le diskWeight z) ?_
  let c : ℂ := if z.1 = 0 then 0 else starRingEnd ℂ z.1 / (‖z.1‖ : ℂ)
  have hc_norm : ‖c‖ ≤ 1 := by
    by_cases hz : z.1 = 0
    · simp [c, hz]
    · have hz_pos : 0 < ‖z.1‖ := norm_pos_iff.2 hz
      simp only [c, hz, ↓reduceIte]
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
        div_self hz_pos.ne']
  have hcz : c * z.1 = (‖z.1‖ : ℂ) := by
    by_cases hz : z.1 = 0
    · simp [c, hz]
    · have hmul : starRingEnd ℂ z.1 * z.1 = ((‖z.1‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' z.1
      have hne : ((‖z.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 hz)
      simp only [c, hz, ↓reduceIte, div_mul_eq_mul_div, hmul]; push_cast; field_simp [hne]
  have hden_lb : ∀ w : diskOpen, diskWeight w ≤ ‖1 - c * w.1‖ := fun w ↦ by
    have hcw : ‖c * w.1‖ ≤ ‖w.1‖ :=
      (norm_mul_le c w.1).trans (mul_le_of_le_one_left (_root_.norm_nonneg _) hc_norm)
    have h1 : 1 - ‖w.1‖ ≤ ‖(1 : ℂ)‖ - ‖c * w.1‖ := by rw [norm_one]; linarith
    exact (diskWeight_apply w).symm ▸ h1.trans (norm_sub_norm_le _ _)
  have hden_ne : ∀ w ∈ (diskOpen : Set ℂ), 1 - c * w ≠ 0 := fun w hw ↦
    norm_pos_iff.1 (lt_of_lt_of_le (diskWeight.pos ⟨w, hw⟩) (hden_lb ⟨w, hw⟩))
  let gFun : ℂ → ℂ := fun w ↦ (1 - c * w)⁻¹
  have hg_diff : DifferentiableOn ℂ gFun diskOpen := fun w hw ↦
    ((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const c).mul differentiableAt_id)).inv (hden_ne w hw)
      |>.differentiableWithinAt
  have hg_bd : ∀ w : diskOpen, diskWeight w * ‖gFun w.1‖ ≤ 1 := fun w ↦ by
    rw [show gFun w.1 = (1 - c * w.1)⁻¹ from rfl, norm_inv, ← div_eq_mul_inv,
      div_le_one (lt_of_lt_of_le (diskWeight.pos w) (hden_lb w))]
    exact hden_lb w
  let g : WeightedHolomorphic diskWeight ℂ :=
    WeightedHolomorphic.of diskWeight gFun hg_diff 1 hg_bd
  have hg_norm : ‖g‖ ≤ 1 := (WeightedHolomorphic.norm_le_iff zero_le_one).2 fun w ↦ by
    dsimp [g]; rw [WeightedHolomorphic.of_apply]; exact hg_bd w
  have hgz : g z = ((diskWeight z : ℝ) : ℂ)⁻¹ := by simp [g, gFun, hcz, diskWeight_apply]
  have hinv_le : (diskWeight z)⁻¹ ≤ ‖evalFunctional diskWeight z‖ := by
    calc (diskWeight z)⁻¹ = ‖((diskWeight z : ℝ) : ℂ)⁻¹‖ := by
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (diskWeight.pos z).le]
      _ = ‖evalFunctional diskWeight z g‖ := by rw [evalFunctional_apply, hgz]
      _ ≤ ‖evalFunctional diskWeight z‖ * ‖g‖ := (evalFunctional diskWeight z).le_opNorm g
      _ ≤ ‖evalFunctional diskWeight z‖ := by
          simpa using mul_le_mul_of_nonneg_left hg_norm (_root_.norm_nonneg _)
  calc 1 = diskWeight z * (diskWeight z)⁻¹ := (mul_inv_cancel₀ (diskWeight.ne_zero z)).symm
    _ ≤ diskWeight z * ‖evalFunctional diskWeight z‖ :=
        mul_le_mul_of_nonneg_left hinv_le (diskWeight.pos z).le

/-- Lower bound $1 \le \|\delta_z\|$ on the unit disk with weight $v(z) = 1 - |z|$. -/
theorem one_le_norm_evalFunctional_diskWeight (z : diskOpen) :
    1 ≤ ‖evalFunctional diskWeight z‖ := by
  have h1 := diskWeight_mul_norm_evalFunctional z
  have h2 := mul_le_mul_of_nonneg_right (diskWeight_le_one z)
    (_root_.norm_nonneg (evalFunctional diskWeight z))
  linarith

private def diskLagrangeFun (T : Finset ℂ) (a : ℂ) (z : ℂ) : ℂ :=
  ∏ b ∈ T.erase a, (z - b) / (a - b)

private lemma differentiableOn_diskLagrangeFun (T : Finset ℂ) (a : ℂ) :
    DifferentiableOn ℂ (diskLagrangeFun T a) diskOpen := by
  classical
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ ∏ b ∈ T.erase a, (z - b) / (a - b)) := by
    induction (T.erase a) using Finset.induction_on with
    | empty => simp [differentiable_const]
    | @insert b s hb ih =>
      have hfun : (fun z : ℂ ↦ ∏ x ∈ insert b s, (z - x) / (a - x)) =
          fun z ↦ ((z - b) / (a - b)) * ∏ x ∈ s, (z - x) / (a - x) :=
        funext fun z ↦ Finset.prod_insert hb
      rw [hfun]; exact ((differentiable_id.sub_const b).div_const (a - b)).mul ih
  exact hdiff.differentiableOn

/-- Weighted holomorphic Lagrange interpolation polynomial
$z \mapsto \prod_{b \in T \setminus \{a\}} (z - b) / (a - b)$ in $\mathcal{H}_{v}(\mathbb{D})$. -/
def diskLagrangeWeighted (T : Finset ℂ) (a : ℂ) : WeightedHolomorphic diskWeight ℂ :=
  WeightedHolomorphic.of diskWeight (diskLagrangeFun T a) (differentiableOn_diskLagrangeFun T a)
    (∏ b ∈ T.erase a, (1 + ‖b‖) / ‖a - b‖) fun z ↦ by
      have hz : ‖z.1‖ < 1 := (mem_diskOpen_iff z.1).1 z.2
      have hprod : ‖diskLagrangeFun T a z.1‖ ≤ ∏ b ∈ T.erase a, (1 + ‖b‖) / ‖a - b‖ := by
        rw [diskLagrangeFun, norm_prod]
        refine Finset.prod_le_prod₀ (fun b _ ↦ _root_.norm_nonneg _) fun b _ ↦ ?_
        rw [norm_div]
        exact div_le_div_of_nonneg_right
          ((norm_sub_le z.1 b).trans (add_le_add hz.le le_rfl)) (_root_.norm_nonneg _)
      exact (mul_le_of_le_one_left (_root_.norm_nonneg _) (diskWeight_le_one z)).trans hprod

theorem diskLagrangeWeighted_apply (T : Finset ℂ) (a : ℂ) (z : diskOpen) :
    diskLagrangeWeighted T a z = ∏ b ∈ T.erase a, (z.1 - b) / (a - b) :=
  WeightedHolomorphic.of_apply _ _ _ _ _ z

theorem diskLagrangeWeighted_eq_one (T : Finset ℂ) {a : ℂ} {z : diskOpen} (hz : z.1 = a) :
    diskLagrangeWeighted T a z = 1 := by
  rw [diskLagrangeWeighted_apply, hz]
  exact Finset.prod_eq_one fun b hb ↦ div_self (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm)

@[simp] theorem diskLagrangeWeighted_self (T : Finset ℂ) {a : ℂ} (ha : a ∈ diskOpen) :
    diskLagrangeWeighted T a ⟨a, ha⟩ = 1 := diskLagrangeWeighted_eq_one T rfl

theorem diskLagrangeWeighted_of_mem_ne {T : Finset ℂ} {a : ℂ} {c : diskOpen}
    (hc : c.1 ∈ T) (hca : c.1 ≠ a) : diskLagrangeWeighted T a c = 0 := by
  rw [diskLagrangeWeighted_apply]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hca, hc⟩) (by simp)

/-- Non-vacuity of the standing hypotheses of Section 3 (together with $\inf_{z \in U} v(z) = 0$)
witnessed by $E = F = \mathbb{C}$, $U = \mathbb{D}$, and $v(z) = 1 - |z|$. -/
theorem standing_hypotheses_inhabited :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
      (U : Opens E) (v : HolomorphicWeight U),
      Nonempty U ∧ (∀ ε > 0, ∃ z : U, v z < ε) :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance,
   ℂ, inferInstance, inferInstance, inferInstance,
   diskOpen, diskWeight, ⟨⟨0, by simp⟩⟩, diskWeight_inf_zero⟩

/-- Base point $0 \in \mathbb{D}$ for the disk counterexample molecule. -/
def diskPt0 : diskOpen := ⟨0, by simp⟩

theorem diskPt0_val : diskPt0.1 = 0 := by simp [diskPt0]

/-- Second point $1/20 \in \mathbb{D}$ for the disk counterexample molecule. -/
def diskPt1 : diskOpen := ⟨((1 / 20 : ℝ) : ℂ), by
  rw [mem_diskOpen_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num⟩

theorem diskPt1_val : diskPt1.1 = ((1 / 20 : ℝ) : ℂ) := by simp [diskPt1]

/-- Explicit $\mathbb{C}$-valued $\mathcal{H}_{v}$-molecule on $\mathbb{D}$:
$\gamma = v(0)\delta_0 \otimes 1 - v(1/20)\delta_{1/20} \otimes 1$. -/
def diskCounterexampleMolecule : weightedMoleculeSpace diskWeight ℂ :=
  ⟨weightedEvalTensor diskWeight diskPt0 (1 : ℂ) -
      weightedEvalTensor diskWeight diskPt1 (1 : ℂ),
    (weightedMoleculeSpace diskWeight ℂ).sub_mem
      (weightedEvalTensor_mem diskWeight diskPt0 (1 : ℂ))
      (weightedEvalTensor_mem diskWeight diskPt1 (1 : ℂ))⟩

theorem diskCounterexampleMolecule_apply (f : WeightedHolomorphic diskWeight (StrongDual ℂ ℂ)) :
    diskCounterexampleMolecule.1 f =
      (diskWeight diskPt0 : ℂ) * f diskPt0 (1 : ℂ) -
        (diskWeight diskPt1 : ℂ) * f diskPt1 (1 : ℂ) := by
  change (weightedEvalTensor diskWeight diskPt0 (1 : ℂ) -
      weightedEvalTensor diskWeight diskPt1 (1 : ℂ)) f = _
  simp [weightedEvalTensor_apply]

/-- Strict operator-norm bound $\|\gamma\| < 1$ for `diskCounterexampleMolecule`. -/
theorem norm_diskCounterexampleMolecule_lt_one : ‖diskCounterexampleMolecule‖ < 1 := by
  have hle : ‖diskCounterexampleMolecule‖ ≤ (3 / 5 : ℝ) := by
    change ‖diskCounterexampleMolecule.1‖ ≤ 3 / 5
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    let evalOne : StrongDual ℂ ℂ →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
    let g : ℂ → ℂ := fun z ↦ evalOne (f.extend z)
    have hg_diff : DifferentiableOn ℂ g diskOpen :=
      evalOne.differentiable.comp_differentiableOn f.differentiableOn_extend
    have hball_sub : Metric.ball (0 : ℂ) (1 / 2) ⊆ diskOpen := fun w hw ↦ by
      rw [mem_diskOpen_coe_iff]
      linarith [show ‖w‖ < 1 / 2 by simpa [Metric.mem_ball, dist_zero_right] using hw]
    have hg_ball : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖g w‖ ≤ 2 * ‖f‖ := fun w hw ↦ by
      have hw_mem : w ∈ diskOpen := hball_sub hw
      have hw_norm : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hwt : (1 / 2 : ℝ) ≤ diskWeight ⟨w, hw_mem⟩ := by rw [diskWeight_apply]; linarith
      have h1 : (1 / 2 : ℝ) * ‖f ⟨w, hw_mem⟩‖ ≤ ‖f‖ :=
        (mul_le_mul_of_nonneg_right hwt (_root_.norm_nonneg _)).trans
          (f.weighted_norm_apply_le ⟨w, hw_mem⟩)
      calc ‖g w‖ = ‖f ⟨w, hw_mem⟩ 1‖ := by
              rw [show g w = f.extend (⟨w, hw_mem⟩ : diskOpen).1 1 from rfl, f.extend_apply]
        _ ≤ ‖f ⟨w, hw_mem⟩‖ * ‖(1 : ℂ)‖ := (f ⟨w, hw_mem⟩).le_opNorm 1
        _ ≤ 2 * ‖f‖ := by simpa using (by linarith : ‖f ⟨w, hw_mem⟩‖ ≤ 2 * ‖f‖)
    have hderiv_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 20), ‖deriv g z‖ ≤ 10 * ‖f‖ := by
      intro z hz
      have hz_norm : ‖z‖ ≤ 1 / 20 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsub : Metric.ball z (2 / 5) ⊆ Metric.ball (0 : ℂ) (1 / 2) := fun w hw ↦ by
        have hwz : ‖w - z‖ < 2 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ < 1 / 2 := by linarith
      have hmaps : Set.MapsTo g (Metric.ball z (2 / 5))
          (Metric.closedBall (g z) (4 * ‖f‖)) := fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hz_half : z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
          rw [Metric.mem_ball, dist_zero_right]; linarith
        exact (norm_sub_le _ _).trans (by linarith [hg_ball w (hsub hw), hg_ball z hz_half])
      exact (Complex.norm_deriv_le_div_of_mapsTo_ball
        (hg_diff.mono (hsub.trans hball_sub)) hmaps (by norm_num : (0 : ℝ) < 2 / 5)).trans_eq
        (by ring)
    have hmvt : ‖g 0 - g ((1 / 20 : ℝ) : ℂ)‖ ≤ (1 / 2) * ‖f‖ := by
      have hdiff_s : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 20), DifferentiableAt ℂ g z :=
        fun z hz ↦ hg_diff.differentiableAt <| diskOpen.isOpen.mem_nhds <|
          (mem_diskOpen_coe_iff z).2 <| by
            linarith [show ‖z‖ ≤ 1 / 20 by simpa [dist_zero_right] using hz]
      have h1s : ((1 / 20 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 20) := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      have hsub := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_s hderiv_bound
        (convex_closedBall (0 : ℂ) (1 / 20)) h1s (Metric.mem_closedBall_self (by norm_num))
      have hnd : ‖(0 : ℂ) - ((1 / 20 : ℝ) : ℂ)‖ = (1 / 20 : ℝ) := by
        rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hnd] at hsub; exact hsub.trans_eq (by ring)
    have h1_half : ((1 / 20 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hdw0 : diskWeight diskPt0 = 1 := by simp [diskPt0]
    have hdw1 : diskWeight diskPt1 = 19 / 20 := by
      rw [diskWeight_apply, diskPt1_val, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have heq : diskCounterexampleMolecule.1 f =
        (g 0 - g ((1 / 20 : ℝ) : ℂ)) + ((1 / 20 : ℝ) : ℂ) * g ((1 / 20 : ℝ) : ℂ) := by
      have hg0 : g 0 = f diskPt0 (1 : ℂ) := congrArg (· 1) (f.extend_apply diskPt0)
      have hg1 : g ((1 / 20 : ℝ) : ℂ) = f diskPt1 (1 : ℂ) :=
        congrArg (· 1) (f.extend_apply diskPt1)
      rw [diskCounterexampleMolecule_apply, hdw0, hdw1, ← hg0, ← hg1]; push_cast; ring
    calc ‖diskCounterexampleMolecule.1 f‖
        ≤ ‖g 0 - g ((1 / 20 : ℝ) : ℂ)‖ + ‖((1 / 20 : ℝ) : ℂ) * g ((1 / 20 : ℝ) : ℂ)‖ :=
          heq ▸ norm_add_le _ _
      _ ≤ (1 / 2) * ‖f‖ + (1 / 20) * (2 * ‖f‖) := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left (hg_ball ((1 / 20 : ℝ) : ℂ) h1_half) (by norm_num)
      _ = (3 / 5 : ℝ) * ‖f‖ := by ring
  exact hle.trans_lt (by norm_num)

private lemma disk_lagrange_rep_sum {n : ℕ} {γ : weightedMoleculeSpace diskWeight ℂ}
    {lam : Fin n → ℂ} {x : Fin n → diskOpen} {y : Fin n → ℂ}
    (h : IsMoleculeRep γ lam x y) {T : Finset ℂ} (hxT : ∀ i : Fin n, (x i).1 ∈ T)
    (a : diskOpen) :
    γ.1 (smulLeft (diskLagrangeWeighted T a.1) (ContinuousLinearMap.id ℂ ℂ)) =
      (diskWeight a : ℂ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (x i).1 = a.1), lam i * y i := by
  let f := smulLeft (diskLagrangeWeighted T a.1) (ContinuousLinearMap.id ℂ ℂ)
  rw [isMoleculeRep_apply h, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n ↦ (x i).1 = a.1)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(x i).1 = a.1),
      lam i * (diskWeight (x i) : ℂ) * f (x i) (y i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hgi := diskLagrangeWeighted_of_mem_ne (hxT i) (Finset.mem_filter.1 hi).2
      simp [f, smulLeft_apply, hgi]
  rw [hzero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hxi : x i = a := Subtype.ext (Finset.mem_filter.1 hi).2
  simp only [smulLeft_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hxi,
    diskLagrangeWeighted_self T a.2]
  ring

private lemma disk_rep_filter_ge_one {n : ℕ} {lam : Fin n → ℂ} {x : Fin n → diskOpen}
    {y : Fin n → ℂ} (S : Finset (Fin n)) (hsum : ‖∑ i ∈ S, lam i * y i‖ = 1) :
    1 ≤ ∑ i ∈ S, ‖lam i‖ * diskWeight (x i) * ‖evalFunctional diskWeight (x i)‖ * ‖y i‖ := by
  calc (1 : ℝ) = ‖∑ i ∈ S, lam i * y i‖ := hsum.symm
    _ ≤ ∑ i ∈ S, ‖lam i * y i‖ := norm_sum_le _ _
    _ = ∑ i ∈ S, ‖lam i‖ * diskWeight (x i) * ‖evalFunctional diskWeight (x i)‖ * ‖y i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, show ‖lam i‖ * ‖y i‖ =
            ‖lam i‖ * (diskWeight (x i) * ‖evalFunctional diskWeight (x i)‖) * ‖y i‖ by
              rw [diskWeight_mul_norm_evalFunctional (x i), mul_one]]
          ring

/-- Lower bound $2 \le \pi(\gamma)$ for `diskCounterexampleMolecule`. -/
theorem two_le_moleculeProjectiveNorm_diskCounterexample :
    2 ≤ moleculeProjectiveNorm diskCounterexampleMolecule := by
  obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep diskCounterexampleMolecule
  refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
  rintro _ ⟨n, lam, x, y, h, rfl⟩
  let T : Finset ℂ :=
    insert diskPt0.1 (insert diskPt1.1 (Finset.univ.image fun i : Fin n ↦ (x i).1))
  have hxT : ∀ i : Fin n, (x i).1 ∈ T := fun i ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hne : diskPt0.1 ≠ diskPt1.1 := by change (0 : ℂ) ≠ ((1 / 20 : ℝ) : ℂ); norm_num
  let f₀ := smulLeft (diskLagrangeWeighted T diskPt0.1) (ContinuousLinearMap.id ℂ ℂ)
  let f₁ := smulLeft (diskLagrangeWeighted T diskPt1.1) (ContinuousLinearMap.id ℂ ℂ)
  let S₀ := Finset.univ.filter fun i : Fin n ↦ (x i).1 = diskPt0.1
  let S₁ := Finset.univ.filter fun i : Fin n ↦ (x i).1 = diskPt1.1
  have hS_disj : Disjoint S₀ S₁ := Finset.disjoint_left.2 fun i hi₀ hi₁ ↦
    hne ((Finset.mem_filter.1 hi₀).2.symm.trans (Finset.mem_filter.1 hi₁).2)
  have h0T : diskPt0.1 ∈ T := Finset.mem_insert_self _ _
  have h1T : diskPt1.1 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hf₀_lhs : diskCounterexampleMolecule.1 f₀ = (diskWeight diskPt0 : ℂ) * 1 := by
    rw [diskCounterexampleMolecule_apply]
    simp only [f₀, smulLeft_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [diskLagrangeWeighted_eq_one T rfl, diskLagrangeWeighted_of_mem_ne h1T hne.symm]
    ring
  have hf₁_lhs : diskCounterexampleMolecule.1 f₁ = (diskWeight diskPt1 : ℂ) * (-1) := by
    rw [diskCounterexampleMolecule_apply]
    simp only [f₁, smulLeft_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [diskLagrangeWeighted_of_mem_ne h0T hne, diskLagrangeWeighted_eq_one T rfl]
    ring
  have hS0_eq : ∑ i ∈ S₀, lam i * y i = 1 := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (diskWeight.ne_zero diskPt0))
    ((disk_lagrange_rep_sum h hxT diskPt0).symm.trans hf₀_lhs)
  have hS1_eq : ∑ i ∈ S₁, lam i * y i = -1 := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (diskWeight.ne_zero diskPt1))
    ((disk_lagrange_rep_sum h hxT diskPt1).symm.trans hf₁_lhs)
  have hsum0 := disk_rep_filter_ge_one (x := x) S₀ (by rw [hS0_eq, norm_one])
  have hsum1 := disk_rep_filter_ge_one (x := x) S₁ (by rw [hS1_eq, norm_neg, norm_one])
  calc (2 : ℝ) ≤
      (∑ i ∈ S₀, ‖lam i‖ * diskWeight (x i) * ‖evalFunctional diskWeight (x i)‖ * ‖y i‖) +
        (∑ i ∈ S₁, ‖lam i‖ * diskWeight (x i) * ‖evalFunctional diskWeight (x i)‖ * ‖y i‖) :=
      by linarith
    _ = ∑ i ∈ S₀ ∪ S₁, ‖lam i‖ * diskWeight (x i) *
          ‖evalFunctional diskWeight (x i)‖ * ‖y i‖ := (Finset.sum_union hS_disj).symm
    _ ≤ ∑ i : Fin n, ‖lam i‖ * diskWeight (x i) *
          ‖evalFunctional diskWeight (x i)‖ * ‖y i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (_root_.norm_nonneg _) (diskWeight.pos (x i)).le)
            (_root_.norm_nonneg _)) (_root_.norm_nonneg _)

/-- Counterexample witness: there exists a $\mathbb{C}$-valued $\mathcal{H}_v$-molecule $\gamma$
on the unit disk with weight $v(z) = 1 - |z|$ such that $\|\gamma\| < 1$ while
$2 \le \pi(\gamma)$. -/
theorem exists_prop_projectiveNorm_ne :
    ∃ γ : weightedMoleculeSpace diskWeight ℂ, ‖γ‖ < 1 ∧ 2 ≤ moleculeProjectiveNorm γ :=
  ⟨diskCounterexampleMolecule, norm_diskCounterexampleMolecule_lt_one,
    two_le_moleculeProjectiveNorm_diskCounterexample⟩

/-- Disproof under standard Lean axioms: the claimed identity $\|\gamma\| = \pi(\gamma)$ fails in
general under all standing assumptions. -/
theorem refute_prop_projectiveNorm_eq :
    ¬ (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (U : Opens E) (v : HolomorphicWeight U) (γ : weightedMoleculeSpace v F),
      ‖γ‖ = moleculeProjectiveNorm γ) := by
  intro h
  obtain ⟨γ, hlt, hge⟩ := exists_prop_projectiveNorm_ne
  linarith [h ℂ ℂ diskOpen diskWeight γ]

end DiskCounterexample

end Papers.arxiv_2501_15863

end

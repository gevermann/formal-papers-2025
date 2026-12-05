/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2508_17106.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm

import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Canonical Differential Operators and Disjoint-Variable Sums

Canonical elliptic operators and disjoint-variable sum constructions for Qing Liu, Juan J.
Manfredi, and Xiaodan Zhou, *Superposition Property in Disjoint Variables for the Infinity Laplace
Equation* (`arXiv:2508.17106v2`, updated 2025-09-16):

1. Canonical operators: `inftyLaplaceOp` (`-\Delta_\infty - f`), `laplaceOp` (`-\Delta - f`),
   and `combinedLaplaceOp` (`a (-\Delta) + b (-\Delta_\infty) - f`), with degenerate ellipticity,
   continuity, and `TauCeti.hessianOperator` evaluation identities.
2. Disjoint-variable constructions: `prodDomain`, `disjointSum`, semicontinuity/continuity on
   product domains, canonical linear isometry `euclideanSumEquiv`, and the dimension-indexed
   disjoint-variable superposition property `SatisfiesDisjointSuperposition`.

## Main declarations

* `Papers.arxiv_2508_17106.inftyLaplaceOp`, `Papers.arxiv_2508_17106.laplaceOp`,
  `Papers.arxiv_2508_17106.combinedLaplaceOp`.
* `Papers.arxiv_2508_17106.prodDomain`, `Papers.arxiv_2508_17106.disjointSum`,
  `Papers.arxiv_2508_17106.euclideanSumEquiv`,
  `Papers.arxiv_2508_17106.SatisfiesDisjointSuperposition`.

## Source correspondence

* `2509010Revision.tex`:
  - Eq. `\eqref{inf-laplace}` (line 125): `inftyLaplaceOp`.
  - Section 3.1, Remark 2 (`\label{Lsuperdis}`, lines 386--400) and Remark 3 (lines 403--405):
    `laplaceOp`, `combinedLaplaceOp`.
  - Disjoint superposition definition (Section 2, lines 284--300): `prodDomain`, `disjointSum`,
    `euclideanSumEquiv`, `SatisfiesDisjointSuperposition`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 1: Canonical Elliptic Operators -/

section CanonicalOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator for the inhomogeneous infinity-Laplace equation `-\Delta_\infty u = f(x)`:
`inftyLaplaceOp f x p X = -⟪X p, p⟫ - f x`. -/
def inftyLaplaceOp (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) : ℝ :=
  -⟪X p, p⟫_ℝ - f x

/-- Definitional unfolding of `inftyLaplaceOp`. -/
theorem inftyLaplaceOp_def (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) :
    inftyLaplaceOp f x p X = -⟪X p, p⟫_ℝ - f x := by
  rw [inftyLaplaceOp]

@[simp, grind =]
theorem inftyLaplaceOp_apply (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) :
    inftyLaplaceOp f x p X = -⟪X p, p⟫_ℝ - f x := by
  rw [inftyLaplaceOp_def]

/-- Evaluation of `inftyLaplaceOp f` on a test function recovers `-infinityLaplacian φ x - f x`. -/
theorem inftyLaplaceOp_hessianOperator [CompleteSpace E] (f φ : E → ℝ) (x : E) :
    inftyLaplaceOp f x (∇ φ x) (TauCeti.hessianOperator φ x) =
      -TauCeti.PDE.infinityLaplacian φ x - f x := by
  rw [inftyLaplaceOp_apply, TauCeti.PDE.infinityLaplacian_def]

/-- `inftyLaplaceOp f` is globally degenerate elliptic. -/
theorem isEllipticOp_inftyLaplaceOp (f : E → ℝ) : IsEllipticOp (inftyLaplaceOp f) := by
  rw [isEllipticOp_iff]
  intro x ξ X Y _ _ hYX
  simp only [inftyLaplaceOp_apply]
  linarith [hYX ξ]

/-- `inftyLaplaceOp f` is continuous on `Ω × univ × {X | X.IsSymmetric}` whenever `f` is
continuous on `Ω`. -/
theorem continuousOn_inftyLaplaceOp {Ω : Set E} {f : E → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ inftyLaplaceOp f q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) := by
  simp only [inftyLaplaceOp]
  have h1 : Continuous (fun q : E × E × (E →L[ℝ] E) ↦ -⟪q.2.2 q.2.1, q.2.1⟫_ℝ) := by
    have hev : Continuous (fun q : E × E × (E →L[ℝ] E) ↦ q.2.2 q.2.1) :=
      (continuous_snd.comp continuous_snd).clm_apply (continuous_fst.comp continuous_snd)
    exact (hev.inner (continuous_fst.comp continuous_snd)).neg
  have h2 : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ f q.1)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) :=
    hf.comp continuous_fst.continuousOn fun q hq ↦ hq.1
  exact h1.continuousOn.sub h2

variable [FiniteDimensional ℝ E]

/-- Operator for the inhomogeneous Laplace equation `-\Delta u = f(x)`:
`laplaceOp f x _ X = -traceCLM ℝ E X - f x`. -/
def laplaceOp (f : E → ℝ) (x _ : E) (X : E →L[ℝ] E) : ℝ :=
  -TauCeti.traceCLM ℝ E X - f x

/-- Definitional unfolding of `laplaceOp`. -/
theorem laplaceOp_def (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) :
    laplaceOp f x p X = -TauCeti.traceCLM ℝ E X - f x := by
  rw [laplaceOp]

@[simp, grind =]
theorem laplaceOp_apply (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) :
    laplaceOp f x p X = -TauCeti.traceCLM ℝ E X - f x := by
  rw [laplaceOp_def]

/-- Evaluation of `laplaceOp f` on a test function recovers `-Δ φ x - f x`. -/
theorem laplaceOp_hessianOperator (f φ : E → ℝ) (x : E) :
    laplaceOp f x (∇ φ x) (TauCeti.hessianOperator φ x) = -Δ φ x - f x := by
  rw [laplaceOp_apply, TauCeti.traceCLM_apply, TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero, TauCeti.fderiv_gradient]

private lemma traceCLM_le_of_inner_le {X Y : E →L[ℝ] E} (hYX : ∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) :
    TauCeti.traceCLM ℝ E Y ≤ TauCeti.traceCLM ℝ E X := by
  set b := stdOrthonormalBasis ℝ E
  simp only [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  linarith [hYX (b i), real_inner_comm (Y (b i)) (b i), real_inner_comm (X (b i)) (b i)]

/-- `laplaceOp f` is globally degenerate elliptic. -/
theorem isEllipticOp_laplaceOp (f : E → ℝ) : IsEllipticOp (laplaceOp f) := by
  rw [isEllipticOp_iff]
  intro x _ X Y _ _ hYX
  simp only [laplaceOp_apply]
  linarith [traceCLM_le_of_inner_le hYX]

/-- `laplaceOp f` is continuous on `Ω × univ × {X | X.IsSymmetric}` whenever `f` is continuous
on `Ω`. -/
theorem continuousOn_laplaceOp {Ω : Set E} {f : E → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ laplaceOp f q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) := by
  simp only [laplaceOp]
  have h1 : Continuous (fun q : E × E × (E →L[ℝ] E) ↦ -TauCeti.traceCLM ℝ E q.2.2) :=
    ((TauCeti.traceCLM ℝ E).continuous.comp (continuous_snd.comp continuous_snd)).neg
  have h2 : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ f q.1)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) :=
    hf.comp continuous_fst.continuousOn fun q hq ↦ hq.1
  exact h1.continuousOn.sub h2

/-- Nonnegative linear combination `a (-Δ u) + b (-Δ_∞ u) = f` (Remark 3). -/
def combinedLaplaceOp (a b : ℝ) (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) : ℝ :=
  a * (-TauCeti.traceCLM ℝ E X) + b * (-⟪X p, p⟫_ℝ) - f x

/-- Definitional unfolding of `combinedLaplaceOp`. -/
theorem combinedLaplaceOp_def (a b : ℝ) (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) :
    combinedLaplaceOp a b f x p X = a * (-TauCeti.traceCLM ℝ E X) + b * (-⟪X p, p⟫_ℝ) - f x := by
  rw [combinedLaplaceOp]

@[simp, grind =]
theorem combinedLaplaceOp_apply (a b : ℝ) (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) :
    combinedLaplaceOp a b f x p X = a * (-TauCeti.traceCLM ℝ E X) + b * (-⟪X p, p⟫_ℝ) - f x := by
  rw [combinedLaplaceOp_def]

/-- Evaluation of `combinedLaplaceOp a b f` on a test function recovers
`a (-Δ φ x) + b (-infinityLaplacian φ x) - f x`. -/
theorem combinedLaplaceOp_hessianOperator (a b : ℝ) (f φ : E → ℝ) (x : E) :
    combinedLaplaceOp a b f x (∇ φ x) (TauCeti.hessianOperator φ x) =
      a * (-Δ φ x) + b * (-TauCeti.PDE.infinityLaplacian φ x) - f x := by
  rw [combinedLaplaceOp_apply, TauCeti.traceCLM_apply,
    TauCeti.laplacian_eq_trace_iteratedGradientChain_one, TauCeti.iteratedGradientChain_succ,
    TauCeti.iteratedGradientChain_zero, TauCeti.fderiv_gradient,
    TauCeti.PDE.infinityLaplacian_def]

/-- `combinedLaplaceOp a b f` is degenerate elliptic when `a ≥ 0` and `b ≥ 0`. -/
theorem isEllipticOp_combinedLaplaceOp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : E → ℝ) :
    IsEllipticOp (combinedLaplaceOp a b f) := by
  rw [isEllipticOp_iff]
  intro x ξ X Y _ _ hYX
  simp only [combinedLaplaceOp_apply]
  have htr : TauCeti.traceCLM ℝ E Y ≤ TauCeti.traceCLM ℝ E X := traceCLM_le_of_inner_le hYX
  nlinarith [hYX ξ]

/-- `combinedLaplaceOp a b f` is continuous on `Ω × univ × {X | X.IsSymmetric}` whenever `f` is
continuous on `Ω`. -/
theorem continuousOn_combinedLaplaceOp (a b : ℝ) {Ω : Set E} {f : E → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ combinedLaplaceOp a b f q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) := by
  simp only [combinedLaplaceOp]
  have h1 : Continuous (fun q : E × E × (E →L[ℝ] E) ↦
      a * (-TauCeti.traceCLM ℝ E q.2.2) + b * (-⟪q.2.2 q.2.1, q.2.1⟫_ℝ)) := by
    have htr : Continuous (fun q : E × E × (E →L[ℝ] E) ↦ -TauCeti.traceCLM ℝ E q.2.2) :=
      ((TauCeti.traceCLM ℝ E).continuous.comp (continuous_snd.comp continuous_snd)).neg
    have hinf : Continuous (fun q : E × E × (E →L[ℝ] E) ↦ -⟪q.2.2 q.2.1, q.2.1⟫_ℝ) := by
      have hev : Continuous (fun q : E × E × (E →L[ℝ] E) ↦ q.2.2 q.2.1) :=
        (continuous_snd.comp continuous_snd).clm_apply (continuous_fst.comp continuous_snd)
      exact (hev.inner (continuous_fst.comp continuous_snd)).neg
    exact (continuous_const.mul htr).add (continuous_const.mul hinf)
  have h2 : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ f q.1)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) :=
    hf.comp continuous_fst.continuousOn fun q hq ↦ hq.1
  exact h1.continuousOn.sub h2

end CanonicalOperators

/-! ### Section 2: Disjoint-Variable Sums and Superposition Property -/

section DisjointSumDefs

variable {E₁ E₂ : Type*}

/-- Product domain `U × V` inside the `L²`-product `WithLp 2 (E₁ × E₂)`. -/
def prodDomain (U : Set E₁) (V : Set E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  {z | (WithLp.ofLp z).1 ∈ U ∧ (WithLp.ofLp z).2 ∈ V}

/-- Definitional unfolding of `prodDomain`. -/
theorem prodDomain_def (U : Set E₁) (V : Set E₂) :
    prodDomain U V = {z | (WithLp.ofLp z).1 ∈ U ∧ (WithLp.ofLp z).2 ∈ V} := by
  rw [prodDomain]

@[simp, grind =]
theorem mem_prodDomain_iff {U : Set E₁} {V : Set E₂} {z : WithLp 2 (E₁ × E₂)} :
    z ∈ prodDomain U V ↔ (WithLp.ofLp z).1 ∈ U ∧ (WithLp.ofLp z).2 ∈ V := by
  rw [prodDomain_def]; rfl

/-- Disjoint-variable sum `(x, y) ↦ u x + v y` on `WithLp 2 (E₁ × E₂)`. -/
def disjointSum (u : E₁ → ℝ) (v : E₂ → ℝ) (z : WithLp 2 (E₁ × E₂)) : ℝ :=
  u (WithLp.ofLp z).1 + v (WithLp.ofLp z).2

/-- Definitional unfolding of `disjointSum`. -/
theorem disjointSum_def (u : E₁ → ℝ) (v : E₂ → ℝ) (z : WithLp 2 (E₁ × E₂)) :
    disjointSum u v z = u (WithLp.ofLp z).1 + v (WithLp.ofLp z).2 := by
  rw [disjointSum]

@[simp, grind =]
theorem disjointSum_apply (u : E₁ → ℝ) (v : E₂ → ℝ) (z : WithLp 2 (E₁ × E₂)) :
    disjointSum u v z = u (WithLp.ofLp z).1 + v (WithLp.ofLp z).2 := by
  rw [disjointSum_def]

variable [TopologicalSpace E₁] [TopologicalSpace E₂]

/-- Openness of `prodDomain U V` when `U` and `V` are open. -/
theorem isOpen_prodDomain {U : Set E₁} {V : Set E₂} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (prodDomain U V) := by
  have h : prodDomain U V = WithLp.ofLp ⁻¹' (U ×ˢ V) := rfl
  rw [h]
  exact (hU.prod hV).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)

/-- `disjointSum u v` is upper semicontinuous on `prodDomain U V` if `u` and `v` are upper
semicontinuous on `U` and `V`. -/
theorem upperSemicontinuousOn_disjointSum {U : Set E₁} {V : Set E₂} {u : E₁ → ℝ} {v : E₂ → ℝ}
    (hu : UpperSemicontinuousOn u U) (hv : UpperSemicontinuousOn v V) :
    UpperSemicontinuousOn (disjointSum u v) (prodDomain U V) := by
  have h1 : UpperSemicontinuousOn (fun z : WithLp 2 (E₁ × E₂) ↦ u (WithLp.ofLp z).1)
      (prodDomain U V) :=
    hu.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousOn
      fun _ hz ↦ hz.1
  have h2 : UpperSemicontinuousOn (fun z : WithLp 2 (E₁ × E₂) ↦ v (WithLp.ofLp z).2)
      (prodDomain U V) :=
    hv.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousOn
      fun _ hz ↦ hz.2
  have hsum : disjointSum u v =
      (fun z ↦ u (WithLp.ofLp z).1) + (fun z ↦ v (WithLp.ofLp z).2) := by
    ext z; exact disjointSum_apply u v z
  rw [hsum]
  exact h1.add h2

/-- `disjointSum u v` is lower semicontinuous on `prodDomain U V` if `u` and `v` are lower
semicontinuous on `U` and `V`. -/
theorem lowerSemicontinuousOn_disjointSum {U : Set E₁} {V : Set E₂} {u : E₁ → ℝ} {v : E₂ → ℝ}
    (hu : LowerSemicontinuousOn u U) (hv : LowerSemicontinuousOn v V) :
    LowerSemicontinuousOn (disjointSum u v) (prodDomain U V) := by
  have h1 : LowerSemicontinuousOn (fun z : WithLp 2 (E₁ × E₂) ↦ u (WithLp.ofLp z).1)
      (prodDomain U V) :=
    hu.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousOn
      fun _ hz ↦ hz.1
  have h2 : LowerSemicontinuousOn (fun z : WithLp 2 (E₁ × E₂) ↦ v (WithLp.ofLp z).2)
      (prodDomain U V) :=
    hv.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousOn
      fun _ hz ↦ hz.2
  have hsum : disjointSum u v =
      (fun z ↦ u (WithLp.ofLp z).1) + (fun z ↦ v (WithLp.ofLp z).2) := by
    ext z; exact disjointSum_apply u v z
  rw [hsum]
  exact h1.add h2

/-- `disjointSum f g` is continuous on `prodDomain U V` if `f` and `g` are continuous on `U` and
`V`. -/
theorem continuousOn_disjointSum {U : Set E₁} {V : Set E₂} {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g V) :
    ContinuousOn (disjointSum f g) (prodDomain U V) := by
  have h1 : ContinuousOn (fun z : WithLp 2 (E₁ × E₂) ↦ f (WithLp.ofLp z).1) (prodDomain U V) :=
    hf.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousOn
      fun _ hz ↦ hz.1
  have h2 : ContinuousOn (fun z : WithLp 2 (E₁ × E₂) ↦ g (WithLp.ofLp z).2) (prodDomain U V) :=
    hg.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousOn
      fun _ hz ↦ hz.2
  have hsum : disjointSum f g =
      (fun z ↦ f (WithLp.ofLp z).1) + (fun z ↦ g (WithLp.ofLp z).2) := by
    ext z; exact disjointSum_apply f g z
  rw [hsum]
  exact h1.add h2

end DisjointSumDefs

section DisjointSuperpositionDef

/-- Canonical linear isometry equivalence identifying `WithLp 2 (EuclideanSpace ℝ (Fin n) ×
EuclideanSpace ℝ (Fin m))` with `EuclideanSpace ℝ (Fin (n + m))`. -/
def euclideanSumEquiv (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + m)) where
  toFun z := WithLp.toLp 2 (Sum.elim (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2.ofLp ∘
    finSumFinEquiv.symm)
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w (finSumFinEquiv (Sum.inl i))),
     WithLp.toLp 2 (fun j ↦ w (finSumFinEquiv (Sum.inr j))))
  map_add' z w := by
    ext k
    rcases hk : finSumFinEquiv.symm k with i | j <;> simp [hk]
  map_smul' c z := by
    ext k
    rcases hk : finSumFinEquiv.symm k with i | j <;> simp [hk]
  left_inv z := by
    apply (WithLp.equiv 2 _).injective
    ext i <;> simp
  right_inv w := by
    ext k
    rcases hk : finSumFinEquiv.symm k with i | j
    · have : k = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq _).mp hk
      subst this; simp
    · have : k = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq _).mp hk
      subst this; simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _
      (fun s : Fin n ⊕ Fin m ↦
        (Sum.elim (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2.ofLp s) ^ 2)
      (fun k ↦ by simp [sq])]
    rw [Fintype.sum_sum_type]
    simp [sq]

@[simp]
theorem euclideanSumEquiv_apply {n m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (k : Fin (n + m)) :
    euclideanSumEquiv n m z k =
      Sum.elim (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2.ofLp (finSumFinEquiv.symm k) := by
  rw [euclideanSumEquiv]; rfl

@[simp]
theorem euclideanSumEquiv_symm_apply {n m : ℕ} (w : EuclideanSpace ℝ (Fin (n + m))) :
    (euclideanSumEquiv n m).symm w = WithLp.toLp 2
      (WithLp.toLp 2 (fun i ↦ w (finSumFinEquiv (Sum.inl i))),
       WithLp.toLp 2 (fun j ↦ w (finSumFinEquiv (Sum.inr j)))) := by
  rw [euclideanSumEquiv]; rfl

/-- Superposition principle in disjoint variables for a family of dimension-indexed operators
`L_d(x, ξ, X) - f(x) = 0` (Section 2): for all open domains `U ⊂ ℝⁿ`, `V ⊂ ℝᵐ`, continuous
`f ∈ C(U)`, `g ∈ C(V)`, and viscosity solutions `u ∈ C(U)` of `L_n(x, ∇u, ∇²u) = f` and
`v ∈ C(V)` of `L_m(y, ∇v, ∇²v) = g`, the disjoint sum `w(x, y) = u(x) + v(y)` (transferred to
`ℝ^{n+m}`) is a viscosity solution of `L_{n+m}(z, ∇w, ∇²w) = f(x) + g(y)` in `U × V`. -/
def SatisfiesDisjointSuperposition
    (L : ∀ d : ℕ, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  ∀ {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))},
    IsOpen U → IsOpen V →
    ∀ {f u : EuclideanSpace ℝ (Fin n) → ℝ} {g v : EuclideanSpace ℝ (Fin m) → ℝ},
    ContinuousOn f U → ContinuousOn g V →
    IsViscositySolutionOn U (fun x p X ↦ L n x p X - f x) u →
    IsViscositySolutionOn V (fun y q Y ↦ L m y q Y - g y) v →
    let W : Set (EuclideanSpace ℝ (Fin (n + m))) :=
      (euclideanSumEquiv n m).symm ⁻¹' prodDomain U V
    let rhs : EuclideanSpace ℝ (Fin (n + m)) → ℝ :=
      disjointSum f g ∘ (euclideanSumEquiv n m).symm
    let sol : EuclideanSpace ℝ (Fin (n + m)) → ℝ :=
      disjointSum u v ∘ (euclideanSumEquiv n m).symm
    IsViscositySolutionOn W (fun z r Z ↦ L (n + m) z r Z - rhs z) sol

/-- Definitional unfolding of `SatisfiesDisjointSuperposition`. -/
theorem satisfiesDisjointSuperposition_def
    (L : ∀ d : ℕ, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ) :
    SatisfiesDisjointSuperposition L =
      (∀ {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))},
        IsOpen U → IsOpen V →
        ∀ {f u : EuclideanSpace ℝ (Fin n) → ℝ} {g v : EuclideanSpace ℝ (Fin m) → ℝ},
        ContinuousOn f U → ContinuousOn g V →
        IsViscositySolutionOn U (fun x p X ↦ L n x p X - f x) u →
        IsViscositySolutionOn V (fun y q Y ↦ L m y q Y - g y) v →
        let W : Set (EuclideanSpace ℝ (Fin (n + m))) :=
          (euclideanSumEquiv n m).symm ⁻¹' prodDomain U V
        let rhs : EuclideanSpace ℝ (Fin (n + m)) → ℝ :=
          disjointSum f g ∘ (euclideanSumEquiv n m).symm
        let sol : EuclideanSpace ℝ (Fin (n + m)) → ℝ :=
          disjointSum u v ∘ (euclideanSumEquiv n m).symm
        IsViscositySolutionOn W (fun z r Z ↦ L (n + m) z r Z - rhs z) sol) := by
  rw [SatisfiesDisjointSuperposition]

end DisjointSuperpositionDef

end Papers.arxiv_2508_17106

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
   Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
   https://arxiv.org/abs/2512.24218, DOI: https://doi.org/10.23952/cot.2027.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.EuclideanDefs
public import Papers.arxiv_2512_24218.SubmanifoldDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2512_24218.FrobeniusConstruction
import Papers.arxiv_2512_24218.InvarianceLevelSets
import Papers.arxiv_2512_24218.LevelSetGraph

/-!
# Frobenius' Theorem with Exact Differentiability Equivalence (Theorem 1 and Remark)

Formalization of the main result (Theorem 1, `LI4.tex` lines 410-465) and the
subsequent regularity remark (`LI4.tex` line 467) of Yuhki Hosoya's "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`):

- For a locally Lipschitz nowhere-vanishing vector field `g : U → ℝ^n \ {0}` on an open set
  `U ⊆ ℝ^n`, `g` satisfies Jacobi's integrability condition almost everywhere on `U` if and only
  if a normal solution `u : V → ℝ` exists around every `x^* ∈ U`.
- Moreover, for a locally Lipschitz `C^k` vector field `g` (`k : ℕ∞`), `g` satisfies Jacobi's
  integrability condition almost everywhere on `U` if and only if around every `x^* ∈ U` there
  exists a `C^k` regular (hence normal) solution `u` whose every level set is an
  `(n - 1)`-dimensional `C^{k+1}` embedded Euclidean submanifold; when `g` is `C^k` with `k ≥ 1`,
  this is further equivalent to `g` satisfying Jacobi's integrability condition everywhere on `U`.
- By local uniqueness (Proposition 2), **every** normal solution to `g` on any `V ⊆ U` has
  `(n - 1)`-dimensional `C^{k+1}` level sets.

## Main declarations

- `TotalDiffEq.exists_isRegularSolutionAround_contDiffOn`
- `TotalDiffEq.frobenius_iff_satisfiesJacobi`
- `TotalDiffEq.satisfiesJacobi_iff_forall_satisfiesJacobiAt_of_contDiffOn_one`
- `TotalDiffEq.exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi`
- `TotalDiffEq.exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi_nat`
- `TotalDiffEq.exists_contDiffOn_succ_isNormalSolutionAround_of_satisfiesJacobi`
- `TotalDiffEq.satisfiesJacobi_iff_forall_exists_contDiffOn_isNormalSolutionAround`
- `TotalDiffEq.satisfiesJacobi_iff_forall_exists_contDiffOn_isNormalSolutionAround_nat`
- `TotalDiffEq.satisfiesJacobi_iff_forall_exists_contDiffOn_succ_isNormalSolutionAround`
- `TotalDiffEq.forall_satisfiesJacobiAt_iff_forall_exists_contDiffOn_succ_isNormalSolutionAround`
- `TotalDiffEq.satisfiesJacobi_iff_forall_exists_isRegularSolutionAround_contDiffOn`
- `TotalDiffEq.isEuclideanSubmanifold_levelSet_of_isNormalSolution`
- `TotalDiffEq.isEuclideanSubmanifold_levelSet_of_isNormalSolution_of_contDiffOn_succ`

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 1, Introduction (line 84) & Section 3.4, Theorem 1 (`\label{MAIN}`, lines 410-465):
  `if and only if` characterization of local solvability by
  Jacobi's integrability condition, `C^k` local solution equivalence with `C^{k+1}` level-set
  regularity, and equivalence between almost-everywhere and everywhere Jacobi integrability for
  `C^k` (`k ≥ 1`) fields.
- Section 3.4, Remark (line 467): every normal solution for a `C^k` locally Lipschitz Jacobi field
  has `C^{k+1}` level sets.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section Helpers

private lemma locallyLipschitzOn_of_contDiffOn_succ {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g U) :
    LocallyLipschitzOn U g := by
  intro x hx
  have h1 : ContDiffOn ℝ 1 g U := hg.of_le le_add_self
  obtain ⟨K, t, ht, hLip⟩ := (h1.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩

private lemma isEuclideanSubmanifold_of_local_inter_isOpen {n : ℕ} {r : ℕ∞ω} {d : ℕ}
    (hd : d ≤ n) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hloc : ∀ x ∈ X, ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ x ∈ W ∧ IsEuclideanSubmanifold r d (X ∩ W)) :
    IsEuclideanSubmanifold r d X := by
  rw [isEuclideanSubmanifold_iff, Manifold.isEmbeddedSubmanifold_iff]
  refine ⟨by simpa [finrank_euclideanSpace_fin] using hd, fun y hyX ↦ ?_⟩
  obtain ⟨W, hW_open, hyW, hXW⟩ := hloc y hyX
  rw [isEuclideanSubmanifold_iff, Manifold.isEmbeddedSubmanifold_iff] at hXW
  obtain ⟨e, hye, hslice, he_mdiff, hes_mdiff⟩ := hXW.2 y ⟨hyX, hyW⟩
  let e' := e.restrOpen W hW_open
  have hsrc : e'.source = e.source ∩ W := e.restrOpen_source W hW_open
  have hcoe : (e' : _ → _) = e := e.coe_restrOpen hW_open
  have hcoe_s : (e'.symm : _ → _) = e.symm := e.coe_restrOpen_symm hW_open
  have htgt_sub : e'.target ⊆ e.target := by
    intro w hw
    have hw' : w ∈ (e.toPartialEquiv.restr W).target := by
      simpa only [e', OpenPartialHomeomorph.restrOpen_toPartialEquiv] using hw
    exact hw'.1
  refine ⟨e', hsrc ▸ ⟨hye, hyW⟩, fun z hz ↦ ?_, ?_, ?_⟩
  · rw [hsrc] at hz
    simpa only [hcoe] using (and_iff_left hz.2).symm.trans (hslice z hz.1)
  · rw [hcoe, hsrc]
    exact he_mdiff.mono inter_subset_left
  · rw [hcoe_s]
    exact hes_mdiff.mono htgt_sub

private lemma isRegularSolutionAround_comp_swapCoordLIE {n : ℕ} (i j : Fin n)
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRegularSolutionAround U g xStar V u) :
    IsRegularSolutionAround (swapCoordLIE i j ⁻¹' U)
      (swapCoordLIE i j ∘ g ∘ swapCoordLIE i j)
      (swapCoordLIE i j xStar) (swapCoordLIE i j ⁻¹' V) (u ∘ swapCoordLIE i j) := by
  let L := swapCoordLIE i j
  rcases isRegularSolutionAround_iff.1 h with ⟨hxV, hu⟩
  rcases isRegularSolution_iff.1 hu with ⟨hnorm, hV_conn, hreg⟩
  refine isRegularSolutionAround_iff.2 ⟨by simpa [L] using hxV, ?_⟩
  refine isRegularSolution_iff.2 ⟨hnorm.comp_swapCoordLIE i j, ?_, ?_⟩
  · have himg : L ⁻¹' V = L.symm '' V := by
      ext y
      simp only [mem_preimage, mem_image]
      exact ⟨fun hy ↦ ⟨L y, hy, by simp [L]⟩, fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa [L] using hz⟩
    rw [himg]
    exact hV_conn.image L.symm L.symm.continuous.continuousOn
  · intro x hx
    obtain ⟨δ, hδ, hmono⟩ := hreg (L x) hx
    refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
    have h1 : L (x + s • (L (g (L x)))) = L x + s • g (L x) := by
      rw [map_add, map_smul, swapCoordLIE_self_apply]
    have h2 : L (x + t • (L (g (L x)))) = L x + t • g (L x) := by
      rw [map_add, map_smul, swapCoordLIE_self_apply]
    change u (L (x + s • (L (g (L x))))) < u (L (x + t • (L (g (L x)))))
    rw [h1, h2]
    exact hmono hs ht hst

end Helpers

/-! ### Theorem 1 and Regularity Remark (`LI4.tex:467`) -/

section MainTheorem

/-- Constructive regular-solution formulation of Theorem 1 (`\label{MAIN}`, `LI4.tex:410-465`):
if `g : U → ℝ^n \ {0}` is `C^k` (`k : ℕ∞`), locally Lipschitz on open `U`, and satisfies Jacobi's
integrability condition, then around every `xStar ∈ U` there exists a `C^k` regular solution `u`
on an open neighborhood `V ⊆ U` whose every level set `{x ∈ V | u x = c}` is an
`(n - 1)`-dimensional `C^{k+1}` embedded Euclidean submanifold. -/
theorem exists_isRegularSolutionAround_contDiffOn {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) (hg_jac : SatisfiesJacobi U g)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsRegularSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
        ∀ c : ℝ, IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  have : NeZero n := neZero_of_vec_ne_zero (hg0 xStar hxStar)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, g xStar k₀ ≠ 0 := by
    by_contra! hzero
    exact hg0 xStar hxStar (by ext i; exact hzero i)
  let L := swapCoordLIE k₀ (lastIdx n)
  let U' : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' U
  let g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := L ∘ g ∘ L
  let x' : EuclideanSpace ℝ (Fin n) := L xStar
  have hU'_open : IsOpen U' := (isOpen_preimage_swapCoordLIE_iff k₀ (lastIdx n) U).2 hU
  have hg'_lip : LocallyLipschitzOn U' g' := (locallyLipschitzOn_comp_swapCoordLIE_iff k₀
    (lastIdx n)).2 fun x hx ↦ by
      obtain ⟨K, t, ht, hLt⟩ := hg_lip hx
      exact ⟨‖L.toContinuousLinearMap‖₊ * K, t, ht,
        L.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hLt⟩
  have hg'_cd : ContDiffOn ℝ k g' U' :=
    L.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((contDiffOn_comp_swapCoordLIE_iff k₀ (lastIdx n)).2 hg_cd)
  have hg'_nz : ∀ x ∈ U', g' x ≠ 0 := fun x hx h0 ↦
    hg0 (L x) hx (by simpa [g', L] using congrArg L h0)
  have hg'_jac : SatisfiesJacobi U' g' :=
    (satisfiesJacobi_comp_swapCoordLIE_iff k₀ (lastIdx n)).2 hg_jac
  have hx'U' : x' ∈ U' := by simpa [U', x', L] using hxStar
  have hlast' : coordLast (g' x') ≠ 0 := by
    simpa [g', x', L, coordLast_def] using hk₀
  obtain ⟨V', u', hu'_reg, hu'_cd, hu'_man⟩ :=
    exists_isRegularSolutionAround_contDiffOn_lastCoord hU'_open hg'_lip hg'_cd hg'_nz hg'_jac
      hx'U' hlast'
  have hback := isRegularSolutionAround_comp_swapCoordLIE k₀ (lastIdx n) hu'_reg
  have hU_eq : L ⁻¹' U' = U := by ext z; simp [U', L]
  have hg_eq : L ∘ g' ∘ L = g := by
    ext z i
    simp [g', L]
  have hx_eq : L x' = xStar := by simp [x', L]
  rw [hU_eq, hg_eq, hx_eq] at hback
  refine ⟨L ⁻¹' V', u' ∘ L, hback, ?_, fun c ↦ ?_⟩
  · exact (contDiffOn_comp_swapCoordLIE_iff k₀ (lastIdx n)).2 hu'_cd
  · have hset : {x ∈ L ⁻¹' V' | (u' ∘ L) x = c} = L ⁻¹' {y ∈ V' | u' y = c} := rfl
    rw [hset]
    exact isEuclideanSubmanifold_preimage_swapCoordLIE k₀ (lastIdx n) (hu'_man c)

/-- **Theorem 1 (`\label{MAIN}`, `LI4.tex:410-465`, equivalence part):**
For a locally Lipschitz nowhere-vanishing vector field `g : U → ℝ^n \ {0}` on an open domain `U`,
`g` satisfies Jacobi's integrability condition almost everywhere on `U` if and only if a local
normal solution exists around every point `xStar ∈ U`. -/
theorem frobenius_iff_satisfiesJacobi {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0) :
    SatisfiesJacobi U g ↔ ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u := by
  refine ⟨fun hJac xStar hxStar ↦ ?_,
    satisfiesJacobi_of_forall_exists_isNormalSolutionAround hU hg_lip hg0⟩
  obtain ⟨V, u, hreg, -, -⟩ := exists_isRegularSolutionAround_contDiffOn hU hg_lip
    (contDiffOn_zero.2 hg_lip.continuousOn) hg0 hJac hxStar
  exact ⟨V, u, hreg.1, hreg.2.1⟩

/-- **Theorem 1 (`\label{MAIN}`, `LI4.tex:410-465`, `C^k` regularity part):**
If `g : U → ℝ^n \ {0}` is `C^k` (`k : ℕ∞`), locally Lipschitz on open `U`, and satisfies Jacobi's
integrability condition, then around every `xStar ∈ U` there exists a `C^k` normal solution `u` on
an open neighborhood `V ⊆ U` whose every level set `{x ∈ V | u x = c}` is an
`(n - 1)`-dimensional `C^{k+1}` embedded Euclidean submanifold. -/
theorem exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) (hg_jac : SatisfiesJacobi U g)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsNormalSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
        ∀ c : ℝ, IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  obtain ⟨V, u, hreg, hcd, hman⟩ :=
    exists_isRegularSolutionAround_contDiffOn hU hg_lip hg_cd hg0 hg_jac hxStar
  exact ⟨V, u, ⟨hreg.1, hreg.2.1⟩, hcd, hman⟩

/-- Natural-number `C^k` (`k : ℕ`) wrapper for Theorem 1. -/
theorem exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi_nat {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) (hg_jac : SatisfiesJacobi U g)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsNormalSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
        ∀ c : ℝ, IsEuclideanSubmanifold ((k + 1 : ℕ) : ℕ∞ω) (n - 1) {x ∈ V | u x = c} := by
  simpa using exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi (k := (k : ℕ∞))
    hU hg_lip (by exact_mod_cast hg_cd) hg0 hg_jac hxStar

/-- Higher-regularity (`k + 1`, automatically locally Lipschitz) wrapper for Theorem 1. -/
theorem exists_contDiffOn_succ_isNormalSolutionAround_of_satisfiesJacobi {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) (hg_jac : SatisfiesJacobi U g)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsNormalSolutionAround U g xStar V u ∧ ContDiffOn ℝ ((k : ℕ∞ω) + 1) u V ∧
        ∀ c : ℝ, IsEuclideanSubmanifold (((k + 1 : ℕ∞) : ℕ∞ω) + 1) (n - 1)
          {x ∈ V | u x = c} := by
  have hg_lip := locallyLipschitzOn_of_contDiffOn_succ hU hg_cd
  have hg_cd' : ContDiffOn ℝ ((k + 1 : ℕ∞) : ℕ∞ω) g U := by
    simpa [WithTop.coe_add, WithTop.coe_one] using hg_cd
  simpa [WithTop.coe_add, WithTop.coe_one] using
    exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi hU hg_lip hg_cd' hg0 hg_jac hxStar

/-- **Remark (`LI4.tex:467`) — every normal solution has `C^{k+1}` level sets:**
if `g : U → ℝ^n \ {0}` is `C^k` (`k : ℕ∞`) and locally Lipschitz on open `U`, then **every**
normal solution `u` to `g` on any `V ⊆ U` has `(n - 1)`-dimensional `C^{k+1}` embedded Euclidean
submanifold level sets `{x ∈ V | u x = c}`. -/
theorem isEuclideanSubmanifold_levelSet_of_isNormalSolution {n : ℕ} {k : ℕ∞}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution U g V u) (c : ℝ) :
    IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  by_cases hne : {x ∈ V | u x = c}.Nonempty
  · obtain ⟨x_ref, hx_refV, -⟩ := hne
    have : NeZero n := hu.neZero_of_mem hx_refV
    have hu_self : IsNormalSolution V g V u :=
      ⟨hu.isOpen, Subset.rfl, hu.locallyLipschitzOn, hu.2.2.2⟩
    have hV_lip : LocallyLipschitzOn V g := hg_lip.mono hu.subset
    have hV_cd : ContDiffOn ℝ k g V := hg_cd.mono hu.subset
    have hV_nz : ∀ x ∈ V, g x ≠ 0 := fun x hx ↦ hg0 x (hu.subset hx)
    have hV_jac : SatisfiesJacobi V g :=
      satisfiesJacobi_of_forall_exists_isNormalSolutionAround hu.isOpen hV_lip hV_nz
        fun y hy ↦ ⟨V, u, hy, hu_self⟩
    refine isEuclideanSubmanifold_of_local_inter_isOpen (Nat.sub_le n 1) fun x₀ hx₀ ↦ ?_
    obtain ⟨V₁, u₁, hu₁_reg, -, hu₁_man⟩ :=
      exists_isRegularSolutionAround_contDiffOn hu.isOpen hV_lip hV_cd hV_nz hV_jac hx₀.1
    obtain ⟨W, hW_open, hx₀W, hWV, hmono⟩ :=
      exists_isMonotoneTransformOn_of_isNormalSolutionAround hV_lip hV_nz
        ⟨hu₁_reg.1, hu₁_reg.2.1⟩ ⟨hx₀.1, hu_self⟩
    have hlev : {x ∈ V | u x = c} ∩ W = {x ∈ V₁ | u₁ x = u₁ x₀} ∩ W := by
      have hsub := hmono.levelSet_eq hx₀W
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, huy⟩, hyW⟩
        have hy_lhs : y ∈ {z ∈ W | u z = u x₀} := ⟨hyW, huy.trans hx₀.2.symm⟩
        rw [← hsub] at hy_lhs
        exact ⟨⟨(hWV hyW).1, hy_lhs.2⟩, hyW⟩
      · rintro ⟨⟨_, hu₁y⟩, hyW⟩
        have hy_rhs : y ∈ {z ∈ W | u₁ z = u₁ x₀} := ⟨hyW, hu₁y⟩
        rw [hsub] at hy_rhs
        exact ⟨⟨(hWV hyW).2, hy_rhs.2.trans hx₀.2⟩, hyW⟩
    refine ⟨W, hW_open, hx₀W, ?_⟩
    rw [hlev]
    exact (hu₁_man (u₁ x₀)).inter_isOpen hW_open
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hemp_eq : {x ∈ V | u x = c} = ∅ := hne
    rw [hemp_eq]
    exact isEuclideanSubmanifold_empty _ (Nat.sub_le n 1)

/-- Higher-regularity (`k + 1`, automatically locally Lipschitz) wrapper for the Remark
(`LI4.tex:467`). -/
theorem isEuclideanSubmanifold_levelSet_of_isNormalSolution_of_contDiffOn_succ {n : ℕ} {k : ℕ∞}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution U g V u) (c : ℝ) :
    IsEuclideanSubmanifold (((k + 1 : ℕ∞) : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  have hg_lip := locallyLipschitzOn_of_contDiffOn_succ hU hg_cd
  have hg_cd' : ContDiffOn ℝ ((k + 1 : ℕ∞) : ℕ∞ω) g U := by
    simpa [WithTop.coe_add, WithTop.coe_one] using hg_cd
  simpa [WithTop.coe_add, WithTop.coe_one] using
    isEuclideanSubmanifold_levelSet_of_isNormalSolution hg_lip hg_cd' hg0 hu c

/-- For a `C^1` vector field `g` on an open domain `U`, almost-everywhere Jacobi integrability
(`SatisfiesJacobi U g`) is equivalent to pointwise Jacobi integrability everywhere on `U`
(`∀ x ∈ U, SatisfiesJacobiAt g x`). -/
theorem satisfiesJacobi_iff_forall_satisfiesJacobiAt_of_contDiffOn_one {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cd : ContDiffOn ℝ 1 g U) :
    SatisfiesJacobi U g ↔ ∀ x ∈ U, SatisfiesJacobiAt g x := by
  refine ⟨fun hJac x₀ hx₀ i j k ↦ ?_, fun h ↦ satisfiesJacobi_iff.2 (Eventually.of_forall h)⟩
  by_contra hne
  have hg_cont : ContinuousOn g U := hg_cd.continuousOn
  have hf_cont : ContinuousOn (fderiv ℝ g) U := hg_cd.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcomp (m : Fin n) : ContinuousOn (fun x ↦ g x m) U :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) m).comp_continuousOn hg_cont
  have hfcomp (v : EuclideanSpace ℝ (Fin n)) (m : Fin n) :
      ContinuousOn (fun x ↦ fderiv ℝ g x v m) U :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) m).comp_continuousOn
      (hf_cont.clm_apply continuousOn_const)
  have hJ_cont : ContinuousOn (fun x ↦ jacobiExpr g x i j k) U := by
    simp_rw [jacobiExpr_def]
    exact (((hcomp i).mul ((hfcomp (eVec k) j).sub (hfcomp (eVec j) k))).add
      ((hcomp j).mul ((hfcomp (eVec i) k).sub (hfcomp (eVec k) i)))).add
      ((hcomp k).mul ((hfcomp (eVec j) i).sub (hfcomp (eVec i) j)))
  have hJ_at : ContinuousAt (fun x ↦ jacobiExpr g x i j k) x₀ :=
    hJ_cont.continuousAt (hU.mem_nhds hx₀)
  have hnhds : {x | x ∈ U ∧ jacobiExpr g x i j k ≠ 0} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀)
      (hJ_at.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hnull : MeasureTheory.volume {x | ¬ (x ∈ U → SatisfiesJacobiAt g x)} = 0 :=
    MeasureTheory.ae_iff.1 (satisfiesJacobi_iff.1 hJac)
  have hsub : ball x₀ r ⊆ {x | ¬ (x ∈ U → SatisfiesJacobiAt g x)} := by
    intro x hx hmem
    exact (hball hx).2 ((satisfiesJacobiAt_iff.1 (hmem (hball hx).1)) i j k)
  exact (Metric.measure_ball_pos MeasureTheory.volume x₀ hr).ne'
    (MeasureTheory.measure_mono_null hsub hnull)

/-- **Theorem 1 (`\label{MAIN}`, `LI4.tex:410-412`, `C^k` equivalence part):**
For a `C^k` (`k : ℕ∞`), locally Lipschitz, nowhere-vanishing vector field `g : U → ℝ^n \ {0}` on
an open domain `U`, `g` satisfies Jacobi's integrability condition almost everywhere on `U` if and
only if around every `xStar ∈ U` there exists a `C^k` normal solution `u` whose every level set is
an `(n - 1)`-dimensional `C^{k+1}` embedded Euclidean submanifold. -/
theorem satisfiesJacobi_iff_forall_exists_contDiffOn_isNormalSolutionAround {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) :
    SatisfiesJacobi U g ↔
      ∀ xStar ∈ U, ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsNormalSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
        ∀ c : ℝ, IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  refine ⟨fun hJac xStar hxStar ↦
      exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi hU hg_lip hg_cd hg0 hJac hxStar,
    fun hex ↦ satisfiesJacobi_of_forall_exists_isNormalSolutionAround hU hg_lip hg0
      fun xStar hxStar ↦ ?_⟩
  obtain ⟨V, u, hnorm, -, -⟩ := hex xStar hxStar
  exact ⟨V, u, hnorm⟩

/-- Natural-number `C^k` (`k : ℕ`) equivalence wrapper for Theorem 1. -/
theorem satisfiesJacobi_iff_forall_exists_contDiffOn_isNormalSolutionAround_nat {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) :
    SatisfiesJacobi U g ↔
      ∀ xStar ∈ U, ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsNormalSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
          ∀ c : ℝ, IsEuclideanSubmanifold ((k + 1 : ℕ) : ℕ∞ω) (n - 1) {x ∈ V | u x = c} := by
  simpa using satisfiesJacobi_iff_forall_exists_contDiffOn_isNormalSolutionAround (k := (k : ℕ∞))
    hU hg_lip (by exact_mod_cast hg_cd) hg0

/-- Higher-regularity (`k + 1`, automatically locally Lipschitz) `C^k` equivalence wrapper for
Theorem 1. -/
theorem satisfiesJacobi_iff_forall_exists_contDiffOn_succ_isNormalSolutionAround {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) :
    SatisfiesJacobi U g ↔
      ∀ xStar ∈ U, ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsNormalSolutionAround U g xStar V u ∧ ContDiffOn ℝ ((k : ℕ∞ω) + 1) u V ∧
          ∀ c : ℝ, IsEuclideanSubmanifold (((k + 1 : ℕ∞) : ℕ∞ω) + 1) (n - 1)
            {x ∈ V | u x = c} := by
  have hg_lip := locallyLipschitzOn_of_contDiffOn_succ hU hg_cd
  have hg_cd' : ContDiffOn ℝ ((k + 1 : ℕ∞) : ℕ∞ω) g U := by
    simpa [WithTop.coe_add, WithTop.coe_one] using hg_cd
  simpa [WithTop.coe_add, WithTop.coe_one] using
    satisfiesJacobi_iff_forall_exists_contDiffOn_isNormalSolutionAround hU hg_lip hg_cd' hg0

/-- **Theorem 1 (`\label{MAIN}`, `LI4.tex:84, 410-412`, `C^k` with `k ≥ 1` everywhere-Jacobi
equivalence):** For a `C^{k+1}` (`k : ℕ∞`) nowhere-vanishing vector field `g : U → ℝ^n \ {0}` on
an open domain `U`, `g` satisfies Jacobi's integrability condition everywhere on `U` if and only if
around every `xStar ∈ U` there exists a `C^{k+1}` normal solution `u` whose every level set is an
`(n - 1)`-dimensional `C^{k+2}` embedded Euclidean submanifold. -/
theorem forall_satisfiesJacobiAt_iff_forall_exists_contDiffOn_succ_isNormalSolutionAround
    {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) :
    (∀ x ∈ U, SatisfiesJacobiAt g x) ↔
      ∀ xStar ∈ U, ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsNormalSolutionAround U g xStar V u ∧ ContDiffOn ℝ ((k : ℕ∞ω) + 1) u V ∧
          ∀ c : ℝ, IsEuclideanSubmanifold (((k + 1 : ℕ∞) : ℕ∞ω) + 1) (n - 1)
            {x ∈ V | u x = c} :=
  (satisfiesJacobi_iff_forall_satisfiesJacobiAt_of_contDiffOn_one hU
    (hg_cd.of_le le_add_self)).symm.trans
    (satisfiesJacobi_iff_forall_exists_contDiffOn_succ_isNormalSolutionAround hU hg_cd hg0)

/-- Constructive regular-solution equivalence formulation of Theorem 1 (`\label{MAIN}`,
`LI4.tex:410-412`): for a `C^k` (`k : ℕ∞`), locally Lipschitz, nowhere-vanishing vector field
`g : U → ℝ^n \ {0}` on an open domain `U`, `g` satisfies Jacobi's integrability condition almost
everywhere on `U` if and only if around every `xStar ∈ U` there exists a `C^k` regular solution `u`
whose every level set is an `(n - 1)`-dimensional `C^{k+1}` embedded Euclidean submanifold. -/
theorem satisfiesJacobi_iff_forall_exists_isRegularSolutionAround_contDiffOn {n : ℕ} {k : ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) :
    SatisfiesJacobi U g ↔
      ∀ xStar ∈ U, ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsRegularSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
          ∀ c : ℝ, IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  refine ⟨fun hJac xStar hxStar ↦
      exists_isRegularSolutionAround_contDiffOn hU hg_lip hg_cd hg0 hJac hxStar,
    fun hex ↦ satisfiesJacobi_of_forall_exists_isNormalSolutionAround hU hg_lip hg0
      fun xStar hxStar ↦ ?_⟩
  obtain ⟨V, u, hreg, -, -⟩ := hex xStar hxStar
  exact ⟨V, u, hreg.1, hreg.2.1⟩

end MainTheorem

end TotalDiffEq

end Papers.arxiv_2512_24218

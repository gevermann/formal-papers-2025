module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Sobota, "A small remark on
   small-dimensional normed barrelled spaces", arXiv:2511.13355,
   https://arxiv.org/abs/2511.13355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13355.Defs
public import Papers.arxiv_2511_13355.BarrelledCorollaries
public import PaperLib.Analysis.LocallyConvex.MetrizableBarrelledDimension

/-!
# Metrizable vs. Normed Barrelled Dimensions (`arXiv:2511.13355`)

This module recalls the Sánchez Ruiz–Saxon theorem (`[SRS95, Theorem 6]`) proved in
`PaperLib.Analysis.LocallyConvex.MetrizableBarrelledDimension` and deduces the final unnumbered
corollary of `arXiv:2511.13355` (`main-rev-02.tex:383-385`): whenever `𝔟 < cov(𝓝)`, there exists
an infinite-dimensional metrizable barrelled locally convex space whose Hamel dimension is strictly
less than the Hamel dimension of every infinite-dimensional normed barrelled space.

All declarations in this module use only standard Lean axioms.
-/

namespace Papers.arxiv_2511_13355

public section

open scoped Cardinal

universe u v

/-- Recall of `[SRS95, Theorem 6]` (`main-rev-02.tex:381`): over `𝕜` (`RCLike 𝕜`), there exists a
Hausdorff, metrizable, locally convex, barrelled, infinite-dimensional topological vector space of
Hamel dimension equal to the bounding number `𝔟`. -/
theorem srs95_theorem_6 (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module 𝕜 X) (_ : Module ℝ X)
      (_ : IsScalarTower ℝ 𝕜 X) (_ : TopologicalSpace X),
      IsTopologicalAddGroup X ∧
      ContinuousSMul 𝕜 X ∧
      LocallyConvexSpace ℝ X ∧
      T2Space X ∧
      TopologicalSpace.MetrizableSpace X ∧
      BarrelledSpace 𝕜 X ∧
      ¬ FiniteDimensional 𝕜 X ∧
      Module.rank 𝕜 X = Cardinal.lift.{u, 0} boundingNumber :=
  NormedSpace.exists_locallyConvex_metrizable_barrelledSpace_rank_eq_boundingNumber 𝕜

/-- **Final unnumbered Corollary** (`main-rev-02.tex:383-385`): in any model of
`ZFC + "𝔟 < cov(𝓝)"`, there exists an infinite-dimensional metrizable barrelled locally convex
space `X` whose Hamel dimension is strictly smaller than that of every infinite-dimensional normed
barrelled space `E`. -/
theorem cor_metrizable_lt_normed_of_bounding_lt_cov
    (𝕜 : Type u) [RCLike 𝕜] (hlt : boundingNumber < covLebesgueNull) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module 𝕜 X) (_ : Module ℝ X)
      (_ : IsScalarTower ℝ 𝕜 X) (_ : TopologicalSpace X),
      IsTopologicalAddGroup X ∧
      ContinuousSMul 𝕜 X ∧
      LocallyConvexSpace ℝ X ∧
      T2Space X ∧
      TopologicalSpace.MetrizableSpace X ∧
      BarrelledSpace 𝕜 X ∧
      ¬ FiniteDimensional 𝕜 X ∧
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [BarrelledSpace 𝕜 E],
        ¬ FiniteDimensional 𝕜 E →
        Cardinal.lift.{v, u} (Module.rank 𝕜 X) < Cardinal.lift.{u, v} (Module.rank 𝕜 E) := by
  obtain ⟨X, hgrp, hmod, hmodR, htw, htop, htg, hcsmul, hlc, ht2, hmet, hbar, hinf, hrank⟩ :=
    srs95_theorem_6 𝕜
  refine ⟨X, hgrp, hmod, hmodR, htw, htop, htg, hcsmul, hlc, ht2, hmet, hbar, hinf, ?_⟩
  intro E _ _ _ hEinf
  have hcov : Cardinal.lift.{v, 0} covLebesgueNull ≤ Module.rank 𝕜 E := cor_covN hEinf
  have hlt' : Cardinal.lift.{max u v, 0} boundingNumber <
      Cardinal.lift.{max u v, 0} covLebesgueNull := Cardinal.lift_lt.mpr hlt
  have hcov' : Cardinal.lift.{u, v} (Cardinal.lift.{v, 0} covLebesgueNull) ≤
      Cardinal.lift.{u, v} (Module.rank 𝕜 E) := Cardinal.lift_le.mpr hcov
  rw [hrank, Cardinal.lift_lift]
  rw [Cardinal.lift_lift] at hcov'
  exact hlt'.trans_le hcov'

/-- Dimension comparison against the minimum normed barrelled dimension `𝔶`: assuming
`𝔟 < cov(𝓝)`, there exists an infinite-dimensional metrizable barrelled space `X` over `𝕜` with
`Module.rank 𝕜 X < NormedSpace.normBarrelledDim 𝕜`. -/
theorem cor_metrizable_lt_normBarrelledDim_of_bounding_lt_cov
    (𝕜 : Type) [RCLike 𝕜] (hlt : boundingNumber < covLebesgueNull) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module 𝕜 X) (_ : Module ℝ X)
      (_ : IsScalarTower ℝ 𝕜 X) (_ : TopologicalSpace X),
      IsTopologicalAddGroup X ∧
      ContinuousSMul 𝕜 X ∧
      LocallyConvexSpace ℝ X ∧
      T2Space X ∧
      TopologicalSpace.MetrizableSpace X ∧
      BarrelledSpace 𝕜 X ∧
      ¬ FiniteDimensional 𝕜 X ∧
      Module.rank 𝕜 X < NormedSpace.normBarrelledDim 𝕜 := by
  obtain ⟨X, hgrp, hmod, hmodR, htw, htop, htg, hcsmul, hlc, ht2, hmet, hbar, hinf, hrank⟩ :=
    srs95_theorem_6 𝕜
  refine ⟨X, hgrp, hmod, hmodR, htw, htop, htg, hcsmul, hlc, ht2, hmet, hbar, hinf, ?_⟩
  have hrank0 : Module.rank 𝕜 X = boundingNumber := by simpa using hrank
  rw [hrank0]
  exact hlt.trans_le (covLebesgueNull_le_normBarrelledDim 𝕜)

end

end Papers.arxiv_2511_13355

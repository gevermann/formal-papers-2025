module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Equi-bounded on order
   intervals families of semi-norms", arXiv:2507.18659, https://arxiv.org/abs/2507.18659v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Papers.arxiv_2507_18659.Examples
public import Papers.arxiv_2507_18659.Main

/-!
# Joint Intended-Domain Witnesses on `c₀ = C₀(ℕ, ℝ)` and `ℕ → ℝ`

This module constructs non-trivial infinite-dimensional Banach-lattice and locally convex
witnesses verifying that the hypotheses of all three main theorems of Eduard Emelyanov's
*Equi-bounded on order intervals families of semi-norms* (`arXiv:2507.18659v1`, Section 2) are
jointly satisfied on genuine infinite-dimensional spaces under standard Lean axioms:

1. **Main Theorem (`main-1`)**: `Papers.arxiv_2507_18659.equicontinuous_range_evalSeminorm`,
   exhibiting the infinite family of coordinate evaluation seminorms `f ↦ |f n|` on `C₀(ℕ, ℝ)`.
2. **Operator Norm Boundedness (`cor-1 to main-1`)**:
   `Papers.arxiv_2507_18659.isOperatorNormBounded_range_evalLinearMap`, exhibiting the infinite
   family of coordinate functionals `f ↦ f n` on `C₀(ℕ, ℝ)`.
3. **Locally Convex Equicontinuity (`cor-2 to main-1`)**:
   `Papers.arxiv_2507_18659.equicontinuous_range_shiftPiLinearMap`, exhibiting the infinite
   family of shift operators `f ↦ (n ↦ f (n + k))` from `C₀(ℕ, ℝ)` into the non-normable
   locally convex product space `ℕ → ℝ`.
4. **Consolidated Joint Witness**: `Papers.arxiv_2507_18659.c0_satisfies_main_hypotheses`.

## Source correspondence

- Section 2 (`arXiv:2507.18659v1`, lines 85--138): joint intended-domain non-vacuity witnesses on
  `C₀(ℕ, ℝ)` and `ℕ → ℝ` for `\label{main-1}`, and
  `\label{cor-2 to main-1}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_18659

open Bornology Filter Metric Set Topology
open scoped Pointwise ZeroAtInfty

section NonVacuityWitnesses

/-- Coordinate evaluation functional `f ↦ f n` on `C₀(ℕ, ℝ)`. -/
noncomputable def evalLinearMap (n : ℕ) : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := f n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `evalLinearMap`. -/
theorem evalLinearMap_def (n : ℕ) :
    (evalLinearMap n : C₀(ℕ, ℝ) → ℝ) = fun f ↦ f n := by rfl

@[simp, grind =]
theorem evalLinearMap_apply (n : ℕ) (f : C₀(ℕ, ℝ)) : evalLinearMap n f = f n := by rfl

/-- Coordinate evaluation seminorm `f ↦ |f n|` on `C₀(ℕ, ℝ)`. -/
noncomputable def evalSeminorm (n : ℕ) : Seminorm ℝ C₀(ℕ, ℝ) :=
  (normSeminorm ℝ ℝ).comp (evalLinearMap n)

/-- Definitional equation for `evalSeminorm`. -/
theorem evalSeminorm_def (n : ℕ) :
    evalSeminorm n = (normSeminorm ℝ ℝ).comp (evalLinearMap n) := by rfl

@[simp, grind =]
theorem evalSeminorm_apply (n : ℕ) (f : C₀(ℕ, ℝ)) : evalSeminorm n f = |f n| := by rfl

private lemma abs_apply_le_max_of_mem_Icc {a f b : C₀(ℕ, ℝ)} (hf : f ∈ Set.Icc a b) (n : ℕ) :
    |f n| ≤ max ‖a‖ ‖b‖ := by
  have ha : a n ≤ f n := ZeroAtInftyContinuousMap.le_def.mp hf.1 n
  have hb : f n ≤ b n := ZeroAtInftyContinuousMap.le_def.mp hf.2 n
  have hna : |a n| ≤ ‖a‖ := by
    simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm a n
  have hnb : |b n| ≤ ‖b‖ := by
    simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm b n
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (a n), le_max_left ‖a‖ ‖b‖],
    by linarith [le_abs_self (b n), le_max_right ‖a‖ ‖b‖]⟩

/-- Joint non-vacuity witness for the Main Theorem (`main-1`) on the infinite-dimensional Banach
lattice `C₀(ℕ, ℝ)`: the infinite family of coordinate evaluation seminorms belongs to
`orderIntervalEquiBounded C₀(ℕ, ℝ)` and is equicontinuous. -/
theorem equicontinuous_range_evalSeminorm :
    Set.range evalSeminorm ∈ orderIntervalEquiBounded C₀(ℕ, ℝ) ∧
      Equicontinuous (fun s : Set.range evalSeminorm ↦ (s : C₀(ℕ, ℝ) → ℝ)) := by
  have hmem : Set.range evalSeminorm ∈ orderIntervalEquiBounded C₀(ℕ, ℝ) := by
    rw [mem_orderIntervalEquiBounded_iff]
    intro a b
    refine equiBoundedOn_iff_exists_le.mpr ⟨max ‖a‖ ‖b‖, by positivity, ?_⟩
    rintro _ ⟨n, rfl⟩ f hf
    exact abs_apply_le_max_of_mem_Icc hf n
  exact ⟨hmem, equicontinuous_of_mem_orderIntervalEquiBounded
    isClosed_nonneg (IsGeneratingCone.of_lattice C₀(ℕ, ℝ)) hmem⟩

/-- Joint non-vacuity witness for the Operator Norm Boundedness Theorem (`cor-1 to main-1`) on
`C₀(ℕ, ℝ)`: the family of coordinate functionals is collectively order-to-norm bounded and hence
operator-norm bounded. -/
theorem isOperatorNormBounded_range_evalLinearMap :
    IsCollectivelyOrderToNormBounded (Set.range evalLinearMap) ∧
      IsOperatorNormBounded (Set.range evalLinearMap) := by
  have hcol : IsCollectivelyOrderToNormBounded (Set.range evalLinearMap) := by
    refine (isCollectivelyOrderToNormBounded_iff_exists_le _).mpr fun a b ↦
      ⟨max ‖a‖ ‖b‖, by positivity, ?_⟩
    rintro _ ⟨n, rfl⟩ f hf
    rw [evalLinearMap_apply, Real.norm_eq_abs]
    exact abs_apply_le_max_of_mem_Icc hf n
  exact ⟨hcol, isOperatorNormBounded_of_isCollectivelyOrderToNormBounded
    isClosed_nonneg (IsGeneratingCone.of_lattice C₀(ℕ, ℝ)) hcol⟩

/-- Coordinate shift linear operator `f ↦ (n ↦ f (n + k))` from `C₀(ℕ, ℝ)` into the locally
convex product space `ℕ → ℝ`. -/
noncomputable def shiftPiLinearMap (k : ℕ) : C₀(ℕ, ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f n := f (n + k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `shiftPiLinearMap`. -/
theorem shiftPiLinearMap_def (k : ℕ) :
    (shiftPiLinearMap k : C₀(ℕ, ℝ) → (ℕ → ℝ)) = fun f n ↦ f (n + k) := by rfl

@[simp, grind =]
theorem shiftPiLinearMap_apply (k : ℕ) (f : C₀(ℕ, ℝ)) (n : ℕ) :
    shiftPiLinearMap k f n = f (n + k) := by rfl

/-- Joint non-vacuity witness for the Locally Convex Equicontinuity Theorem (`cor-2 to main-1`) on
the infinite-dimensional Banach lattice `C₀(ℕ, ℝ)` into the non-normable locally convex TVS
`ℕ → ℝ`. -/
theorem equicontinuous_range_shiftPiLinearMap :
    IsCollectivelyOrderToTopologyBounded (Set.range shiftPiLinearMap) ∧
      Equicontinuous (uα := IsTopologicalAddGroup.rightUniformSpace (ℕ → ℝ))
        (fun T : Set.range shiftPiLinearMap ↦ (T : C₀(ℕ, ℝ) → (ℕ → ℝ))) ∧
      Equicontinuous (fun T : Set.range shiftPiLinearMap ↦ (T : C₀(ℕ, ℝ) → (ℕ → ℝ))) := by
  have hcol : IsCollectivelyOrderToTopologyBounded (Set.range shiftPiLinearMap) := by
    rw [isCollectivelyOrderToTopologyBounded_iff]
    intro a b
    rw [Bornology.isVonNBounded_pi_iff]
    intro i
    rw [NormedSpace.isVonNBounded_iff ℝ, isBounded_iff_forall_norm_le]
    refine ⟨max ‖a‖ ‖b‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.mp hy with ⟨_, ⟨k, rfl⟩, f, hf, rfl⟩
    rw [Function.eval, shiftPiLinearMap_apply, Real.norm_eq_abs]
    exact abs_apply_le_max_of_mem_Icc hf (i + k)
  exact ⟨hcol,
    equicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded
      isClosed_nonneg (IsGeneratingCone.of_lattice C₀(ℕ, ℝ)) hcol,
    equicontinuous_of_isCollectivelyOrderToTopologyBounded
      isClosed_nonneg (IsGeneratingCone.of_lattice C₀(ℕ, ℝ)) hcol⟩

/-- Consolidated joint intended-domain witness showing that the infinite-dimensional Banach
lattice `C₀(ℕ, ℝ)` (together with `ℕ → ℝ`) satisfies all standing and local hypotheses of
`main-1`, `cor-1 to main-1`, and `cor-2 to main-1` simultaneously. -/
theorem c0_satisfies_main_hypotheses :
    ¬ FiniteDimensional ℝ C₀(ℕ, ℝ) ∧
    IsClosed {f : C₀(ℕ, ℝ) | 0 ≤ f} ∧
    IsGeneratingCone C₀(ℕ, ℝ) ∧
    Set.range evalSeminorm ∈ orderIntervalEquiBounded C₀(ℕ, ℝ) ∧
    IsCollectivelyOrderToNormBounded (Set.range evalLinearMap) ∧
    IsCollectivelyOrderToTopologyBounded (Set.range shiftPiLinearMap) :=
  ⟨not_finiteDimensional_c0, isClosed_nonneg, IsGeneratingCone.of_lattice C₀(ℕ, ℝ),
    equicontinuous_range_evalSeminorm.1, isOperatorNormBounded_range_evalLinearMap.1,
    equicontinuous_range_shiftPiLinearMap.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2507_18659

end

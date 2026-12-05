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

public import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import PaperLib.Order.Extension.SelectionComplexity
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Papers.arxiv_2507_18659.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Essentiality Counterexamples and Norm-Dependence Analysis

This module establishes infinite-dimensionality of `c₀ = C₀(ℕ, ℝ)` and formalizes the three
Section 2 essentiality counterexamples of Eduard Emelyanov's *Equi-bounded on order intervals
families of semi-norms* (`arXiv:2507.18659v1`), working under standard Lean axioms:

1. **Infinite-dimensionality (`c₀ = C₀(ℕ, ℝ)`)**:
   `Papers.arxiv_2507_18659.not_finiteDimensional_c0`.
2. **Essentiality of completeness (`c₀₀ = WithLp ⊤ (ℕ →₀ ℝ)`)**:
   disproof of the literal coordinate-sum formula `s(x) = ∑ x_k`
   (`Papers.arxiv_2507_18659.coordSumLinearMap`,
   `Papers.arxiv_2507_18659.not_exists_seminorm_eq_coordSumLinearMap`), repaired seminorm
   `Papers.arxiv_2507_18659.absCoordSumSeminorm` (`|∑ x_k|`) bundled in
   `Papers.arxiv_2507_18659.completeness_counterexample_c00`, and norm-dependence comparison with
   `Papers.arxiv_2507_18659.l1Seminorm`.
3. **Essentiality of a generating cone (`X_+ = {0}`)**:
   reusing `Order.discretePartialOrder`, proved in general via
   `Papers.arxiv_2507_18659.singleton_mem_orderIntervalEquiBounded_discretePartialOrder` and
   `Papers.arxiv_2507_18659.exists_trivialCone_orderIntervalEquiBounded_not_equicontinuous`, and
   instantiated on `C₀(ℕ, ℝ)` in `Papers.arxiv_2507_18659.trivialCone_witness_c0`.
4. **Essentiality of a closed cone (`[EEG2025, Example 2.12 b)]`)**:
   `Papers.arxiv_2507_18659.strictConeOrder`,
   `Papers.arxiv_2507_18659.exists_nonClosedCone_orderIntervalEquiBounded_not_equicontinuous`,
   and `Papers.arxiv_2507_18659.nonClosedCone_witness_c0`.

## Source correspondence

- Section 2 (`arXiv:2507.18659v1`, lines 100--105):
  - Completeness (`c₀₀`): `Papers.arxiv_2507_18659.completeness_counterexample_c00`,
    `Papers.arxiv_2507_18659.absCoordSumSeminorm_le_l1Seminorm`.
  - Generating cone (`X_+ = {0}`):
    `Papers.arxiv_2507_18659.singleton_mem_orderIntervalEquiBounded_discretePartialOrder`,
    `Papers.arxiv_2507_18659.exists_trivialCone_orderIntervalEquiBounded_not_equicontinuous`,
    `Papers.arxiv_2507_18659.trivialCone_witness_c0`.
  - Closed cone (`[EEG2025, Example 2.12 b)]`):
    `Papers.arxiv_2507_18659.exists_nonClosedCone_orderIntervalEquiBounded_not_equicontinuous`,
    `Papers.arxiv_2507_18659.nonClosedCone_witness_c0`.

## Formalization Notes

- Section 2 (`arXiv:2507.18659v1`, lines 100--101): `s(x) = ∑ x_k` defines a linear functional
  (`Papers.arxiv_2507_18659.coordSumLinearMap`, mapping `-e₀` to `-1`) rather than a seminorm
  (`Papers.arxiv_2507_18659.not_exists_seminorm_eq_coordSumLinearMap`); repaired via
  `Papers.arxiv_2507_18659.absCoordSumSeminorm` under the supremum norm `‖·‖_∞` on `c₀₀`.
-/

public section

namespace Papers.arxiv_2507_18659

open Bornology Filter Metric Set Topology
open scoped Finsupp Pointwise ZeroAtInfty

/-! ### Infinite-Dimensionality of `c₀ = C₀(ℕ, ℝ)` -/

/-- The real Banach lattice `C₀(ℕ, ℝ)` is infinite-dimensional. -/
theorem not_finiteDimensional_c0 : ¬ FiniteDimensional ℝ C₀(ℕ, ℝ) := fun hfin ↦ by
  have hfin_set := ZeroAtInftyContinuousMap.finite_setOf_single_one_mem
    (Module.Finite.fg_top (R := ℝ) (M := C₀(ℕ, ℝ)))
  have huniv :
      {i : ℕ | ZeroAtInftyContinuousMap.single i (1 : ℝ) ∈ (⊤ : Submodule ℝ C₀(ℕ, ℝ))} =
        Set.univ := by ext i; simp
  exact Set.infinite_univ (huniv ▸ hfin_set)

/-! ### Essentiality of Completeness (`c₀₀ = WithLp ⊤ (ℕ →₀ ℝ)`) and Erratum Disproof -/

section CompletenessCounterexample

/-- The positive cone of `WithLp ⊤ (ℕ →₀ ℝ)` under the supremum norm is closed. -/
theorem isClosed_nonneg_withLp_top_nat : IsClosed {x : WithLp ⊤ (ℕ →₀ ℝ) | 0 ≤ x} := by
  have heq : {x : WithLp ⊤ (ℕ →₀ ℝ) | 0 ≤ x} =
      (Finsupp.toZeroAtInftyAddHom (ι := ℕ) (E := ℝ)) ⁻¹' {f : C₀(ℕ, ℝ) | 0 ≤ f} := by
    ext x
    simp only [mem_preimage, Set.mem_ofPred_eq, ZeroAtInftyContinuousMap.le_def,
      FunLike.coe_zero, Pi.zero_apply, Finsupp.toZeroAtInftyAddHom_apply]
    rfl
  have hiso : Isometry (Finsupp.toZeroAtInftyAddHom (ι := ℕ) (E := ℝ)) :=
    Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Finsupp.norm_withLp_top_eq_iSup,
        ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
      simp only [Finsupp.toZeroAtInftyAddHom_apply]
  exact heq ▸ isClosed_nonneg.preimage hiso.continuous

/-- The positive cone of `WithLp ⊤ (ℕ →₀ ℝ)` is generating. -/
theorem isGeneratingCone_withLp_top_nat : IsGeneratingCone (WithLp ⊤ (ℕ →₀ ℝ)) :=
  IsGeneratingCone.of_lattice (WithLp ⊤ (ℕ →₀ ℝ))

/-- Literal coordinate-sum linear functional `x ↦ ∑ k, x k` on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
noncomputable def coordSumLinearMap : WithLp ⊤ (ℕ →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.ofLp.sum fun _ r ↦ r
  map_add' x y := Finsupp.sum_add_index' (f := x.ofLp) (g := y.ofLp)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    change (c • x.ofLp).sum _ = _
    rw [Finsupp.sum_smul_index (fun _ ↦ rfl), Finsupp.mul_sum]

/-- Definitional equation for `coordSumLinearMap`. -/
theorem coordSumLinearMap_def :
    (coordSumLinearMap : WithLp ⊤ (ℕ →₀ ℝ) → ℝ) = fun x ↦ x.ofLp.sum fun _ r ↦ r := by rfl

@[simp, grind =]
theorem coordSumLinearMap_apply (x : WithLp ⊤ (ℕ →₀ ℝ)) :
    coordSumLinearMap x = ∑ k ∈ x.ofLp.support, x.ofLp k := by rfl

/-- Value of `coordSumLinearMap` on a single-coordinate basis vector. -/
theorem coordSumLinearMap_single (n : ℕ) (r : ℝ) :
    coordSumLinearMap (WithLp.toLp ⊤ (Finsupp.single n r)) = r :=
  Finsupp.sum_single_index (h := fun _ x ↦ x) rfl

/-- Monotonicity of `coordSumLinearMap` with respect to the coordinatewise order. -/
theorem coordSumLinearMap_mono : Monotone coordSumLinearMap := fun x y hxy ↦ by
  rw [← sub_nonneg, ← map_sub, coordSumLinearMap_apply]
  exact Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (WithLp.ofLp_le_ofLp.mpr hxy k)

/-- Counterexample evaluation showing that the literal coordinate sum `x ↦ ∑ k, x_k` takes the
negative value `-1` on `-e₀`. -/
theorem coordSumLinearMap_neg_single_zero :
    coordSumLinearMap (-WithLp.toLp ⊤ (Finsupp.single 0 (1 : ℝ))) = -1 := by
  rw [map_neg, coordSumLinearMap_single]

/-- Disproof showing that the literal coordinate sum `x ↦ ∑ k, x_k` on `c₀₀` is not a seminorm
(`-e₀` maps to `-1 < 0`). -/
theorem not_exists_seminorm_eq_coordSumLinearMap :
    ¬ ∃ s : Seminorm ℝ (WithLp ⊤ (ℕ →₀ ℝ)), ∀ x, s x = coordSumLinearMap x := by
  rintro ⟨s, hs⟩
  have hneg := hs (-WithLp.toLp ⊤ (Finsupp.single 0 (1 : ℝ)))
  rw [coordSumLinearMap_neg_single_zero] at hneg
  linarith [apply_nonneg s (-WithLp.toLp ⊤ (Finsupp.single 0 (1 : ℝ)))]

/-- The coordinate-sum functional itself is order-interval bounded on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
theorem orderIntervalBounded_coordSumLinearMap :
    IsOrderToNormBounded coordSumLinearMap := by
  refine (isOrderToNormBounded_iff_exists_le coordSumLinearMap).mpr fun a b ↦ ?_
  refine ⟨max (|coordSumLinearMap a|) (|coordSumLinearMap b|), by positivity, fun x hx ↦ ?_⟩
  have ha : coordSumLinearMap a ≤ coordSumLinearMap x := coordSumLinearMap_mono hx.1
  have hb : coordSumLinearMap x ≤ coordSumLinearMap b := coordSumLinearMap_mono hx.2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (coordSumLinearMap a),
      le_max_left (|coordSumLinearMap a|) (|coordSumLinearMap b|)],
    by linarith [le_abs_self (coordSumLinearMap b),
      le_max_right (|coordSumLinearMap a|) (|coordSumLinearMap b|)]⟩

/-- Repaired seminorm `s(x) = |∑ k, x_k|` on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
noncomputable def absCoordSumSeminorm : Seminorm ℝ (WithLp ⊤ (ℕ →₀ ℝ)) :=
  (normSeminorm ℝ ℝ).comp coordSumLinearMap

/-- Definitional equation for `absCoordSumSeminorm`. -/
theorem absCoordSumSeminorm_def :
    absCoordSumSeminorm = (normSeminorm ℝ ℝ).comp coordSumLinearMap := by rfl

@[simp, grind =]
theorem absCoordSumSeminorm_apply (x : WithLp ⊤ (ℕ →₀ ℝ)) :
    absCoordSumSeminorm x = |∑ k ∈ x.ofLp.support, x.ofLp k| := by rfl

/-- Value of `absCoordSumSeminorm` on a single-coordinate basis vector. -/
theorem absCoordSumSeminorm_single (n : ℕ) (r : ℝ) :
    absCoordSumSeminorm (WithLp.toLp ⊤ (Finsupp.single n r)) = |r| := by
  change |coordSumLinearMap (WithLp.toLp ⊤ (Finsupp.single n r))| = |r|
  rw [coordSumLinearMap_single]

/-- The repaired seminorm `{absCoordSumSeminorm}` is order-interval equi-bounded on the
incomplete normed Riesz space `WithLp ⊤ (ℕ →₀ ℝ)` (whose positive cone is closed and
generating). -/
theorem singleton_absCoordSumSeminorm_mem_orderIntervalEquiBounded :
    ({absCoordSumSeminorm} : Set (Seminorm ℝ (WithLp ⊤ (ℕ →₀ ℝ)))) ∈
      orderIntervalEquiBounded (WithLp ⊤ (ℕ →₀ ℝ)) := by
  rw [mem_orderIntervalEquiBounded_iff]
  intro a b
  obtain ⟨C, hC0, hC⟩ := (isOrderToNormBounded_iff_exists_le coordSumLinearMap).mp
    orderIntervalBounded_coordSumLinearMap a b
  refine equiBoundedOn_iff_exists_le.mpr ⟨C, hC0, ?_⟩
  rintro _ rfl x hx
  exact hC x hx

/-- Under the supremum norm on `WithLp ⊤ (ℕ →₀ ℝ)`, `{absCoordSumSeminorm}` is not
equicontinuous, demonstrating essentiality of completeness. -/
theorem not_equicontinuous_absCoordSumSeminorm :
    ¬ Equicontinuous (fun s : ({absCoordSumSeminorm} :
      Set (Seminorm ℝ (WithLp ⊤ (ℕ →₀ ℝ)))) ↦ (s : WithLp ⊤ (ℕ →₀ ℝ) → ℝ)) := by
  rw [equicontinuous_iff_equiBoundedOn_closedBall, equiBoundedOn_iff_exists_le]
  rintro ⟨C, _, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let u : WithLp ⊤ (ℕ →₀ ℝ) :=
    ∑ k ∈ Finset.range N, WithLp.toLp ⊤ (Finsupp.single k (1 : ℝ))
  have hu_coord : ∀ j : ℕ, u.ofLp j = if j < N then (1 : ℝ) else 0 := fun j ↦ by
    change (WithLp.linearEquiv ⊤ ℝ (ℕ →₀ ℝ) u) j = _
    dsimp only [u]
    rw [map_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hu_ball : u ∈ Metric.closedBall (0 : WithLp ⊤ (ℕ →₀ ℝ)) 1 := by
    rw [mem_closedBall_zero_iff, Finsupp.norm_withLp_top_eq_iSup]
    refine ciSup_le fun j ↦ ?_
    rw [hu_coord j]; split_ifs <;> norm_num
  have hle : absCoordSumSeminorm u ≤ C := hC absCoordSumSeminorm rfl u hu_ball
  have heval : coordSumLinearMap u = (N : ℝ) := by
    dsimp only [u]; rw [map_sum]
    simp only [coordSumLinearMap_single, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hge : (N : ℝ) ≤ absCoordSumSeminorm u := by
    change (N : ℝ) ≤ |coordSumLinearMap u|
    rw [heval, abs_of_nonneg (Nat.cast_nonneg N)]
  linarith

/-- `absCoordSumSeminorm` is discontinuous on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
theorem not_continuous_absCoordSumSeminorm : ¬ Continuous absCoordSumSeminorm :=
  fun hcont ↦ not_equicontinuous_absCoordSumSeminorm
    (equicontinuous_finite.mpr fun ⟨_, rfl⟩ ↦ hcont)

/-- Bundled essentiality-of-completeness counterexample on `WithLp ⊤ (ℕ →₀ ℝ)`: the positive cone
is closed and generating, the space is incomplete, and `{absCoordSumSeminorm}` is order-interval
equi-bounded yet neither equicontinuous nor continuous. -/
theorem completeness_counterexample_c00 :
    IsClosed {x : WithLp ⊤ (ℕ →₀ ℝ) | 0 ≤ x} ∧
    IsGeneratingCone (WithLp ⊤ (ℕ →₀ ℝ)) ∧
    ¬ CompleteSpace (WithLp ⊤ (ℕ →₀ ℝ)) ∧
    ({absCoordSumSeminorm} : Set (Seminorm ℝ (WithLp ⊤ (ℕ →₀ ℝ)))) ∈
      orderIntervalEquiBounded (WithLp ⊤ (ℕ →₀ ℝ)) ∧
    ¬ Equicontinuous (fun s : ({absCoordSumSeminorm} :
      Set (Seminorm ℝ (WithLp ⊤ (ℕ →₀ ℝ)))) ↦ (s : WithLp ⊤ (ℕ →₀ ℝ) → ℝ)) ∧
    ¬ Continuous absCoordSumSeminorm :=
  ⟨isClosed_nonneg_withLp_top_nat, isGeneratingCone_withLp_top_nat,
    Finsupp.not_completeSpace_withLp_top_nat,
    singleton_absCoordSumSeminorm_mem_orderIntervalEquiBounded,
    not_equicontinuous_absCoordSumSeminorm, not_continuous_absCoordSumSeminorm⟩

/-- The `ℓ¹` seminorm `x ↦ ∑ k, |x_k|` on `ℕ →₀ ℝ`, contrasting with the `‖·‖_∞` norm in the
`c₀₀` completeness counterexample. -/
noncomputable def l1Seminorm : Seminorm ℝ (ℕ →₀ ℝ) :=
  Seminorm.ofSMulLE
    (fun x ↦ ∑ k ∈ x.support, |x k|)
    (by simp)
    (fun x y ↦ by
      calc ∑ k ∈ (x + y).support, |(x + y) k|
          ≤ ∑ k ∈ x.support ∪ y.support, |(x + y) k| :=
            Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add fun _ _ _ ↦ abs_nonneg _
        _ ≤ ∑ k ∈ x.support ∪ y.support, (|x k| + |y k|) :=
            Finset.sum_le_sum fun k _ ↦ abs_add_le (x k) (y k)
        _ = (∑ k ∈ x.support ∪ y.support, |x k|) + ∑ k ∈ x.support ∪ y.support, |y k| :=
            Finset.sum_add_distrib
        _ = (∑ k ∈ x.support, |x k|) + ∑ k ∈ y.support, |y k| := by
            congr 1 <;> exact (Finset.sum_subset (by grind) fun k _ hk ↦ by
              simp [Finsupp.notMem_support_iff.mp hk]).symm)
    (fun r x ↦ by
      by_cases hr : r = 0
      · simp [hr]
      · rw [Finsupp.support_smul_eq hr, Real.norm_eq_abs, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by
          rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]))

/-- Definitional equation for `l1Seminorm`. -/
theorem l1Seminorm_def :
    (l1Seminorm : (ℕ →₀ ℝ) → ℝ) = fun x ↦ ∑ k ∈ x.support, |x k| := by rfl

@[simp, grind =]
theorem l1Seminorm_apply (x : ℕ →₀ ℝ) : l1Seminorm x = ∑ k ∈ x.support, |x k| := by rfl

/-- Relative to the `ℓ¹` norm on `c₀₀`, `absCoordSumSeminorm` is `1`-bounded (hence continuous),
explaining why `c₀₀` must be equipped with the supremum norm `‖·‖_∞` in the completeness
counterexample. -/
theorem absCoordSumSeminorm_le_l1Seminorm (x : WithLp ⊤ (ℕ →₀ ℝ)) :
    absCoordSumSeminorm x ≤ l1Seminorm x.ofLp := by
  rw [absCoordSumSeminorm_apply, l1Seminorm_apply]
  exact Finset.abs_sum_le_sum_abs _ _

end CompletenessCounterexample

/-! ### Unbounded Linear Functionals and Cone-Essentiality Counterexamples -/

section ConeCounterexamples

/-- Every infinite-dimensional real normed space admits an unbounded linear functional
`f : X →ₗ[ℝ] ℝ` taking value `1` at some vector and unbounded on the unit sphere. -/
theorem exists_unbounded_linearMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ f : X →ₗ[ℝ] ℝ, (∃ u : X, f u = 1) ∧ ∀ C : ℝ, ∃ v : X, ‖v‖ = 1 ∧ C < |f v| := by
  classical
  let B := Module.Basis.ofVectorSpace ℝ X
  have hι_inf : Infinite (Module.Basis.ofVectorSpaceIndex ℝ X) :=
    not_finite_iff_infinite.mp fun _ ↦ hinf (Module.Finite.of_basis B)
  let e : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℝ X := Infinite.natEmbedding _
  let g : Module.Basis.ofVectorSpaceIndex ℝ X → ℝ := fun i ↦
    if h : ∃ n : ℕ, e n = i then (((Classical.choose h : ℕ) : ℝ) + 1) * ‖B i‖ else 0
  have hg_en : ∀ n : ℕ, g (e n) = ((n : ℝ) + 1) * ‖B (e n)‖ := fun n ↦ by
    have hex : ∃ m : ℕ, e m = e n := ⟨n, rfl⟩
    simp only [g, hex, ↓reduceDIte, e.injective (Classical.choose_spec hex)]
  let f : X →ₗ[ℝ] ℝ := B.constr ℝ g
  have hpos : ∀ n : ℕ, 0 < ‖B (e n)‖ := fun n ↦ norm_pos_iff.mpr (B.ne_zero (e n))
  let v : ℕ → X := fun n ↦ ‖B (e n)‖⁻¹ • B (e n)
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le),
      inv_mul_cancel₀ (hpos n).ne']
  have hfv : ∀ n : ℕ, f (v n) = (n : ℝ) + 1 := fun n ↦ by
    simp only [f, v, map_smul, B.constr_basis, hg_en n, smul_eq_mul]
    field_simp [(hpos n).ne']
  refine ⟨f, ⟨v 0, by simpa using hfv 0⟩, fun C ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨v n, hv_norm n, by rw [hfv n, abs_of_nonneg (by positivity)]; linarith⟩

private lemma not_continuous_abs_of_unbounded {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X →ₗ[ℝ] ℝ} (hunb : ∀ C : ℝ, ∃ v : X, ‖v‖ = 1 ∧ C < |f v|) :
    ¬ Equicontinuous (fun p : ({(normSeminorm ℝ ℝ).comp f} : Set (Seminorm ℝ X)) ↦ (p : X → ℝ)) ∧
      ¬ Continuous ((normSeminorm ℝ ℝ).comp f) := by
  have hnot_eq : ¬ Equicontinuous
      (fun p : ({(normSeminorm ℝ ℝ).comp f} : Set (Seminorm ℝ X)) ↦ (p : X → ℝ)) := by
    rw [equicontinuous_iff_equiBoundedOn_closedBall, equiBoundedOn_iff_exists_le]
    rintro ⟨C, _, hC⟩
    obtain ⟨v, hv1, hvgt⟩ := hunb C
    have hle : ((normSeminorm ℝ ℝ).comp f) v ≤ C :=
      hC _ rfl v (mem_closedBall_zero_iff.mpr hv1.le)
    change |f v| ≤ C at hle
    linarith
  exact ⟨hnot_eq, fun hcont ↦ hnot_eq (equicontinuous_finite.mpr fun ⟨_, rfl⟩ ↦ hcont)⟩

/-- `IsOrderedAddMonoid` for `Order.discretePartialOrder X`. -/
theorem discretePartialOrder_isOrderedAddMonoid (X : Type*) [AddCommGroup X] :
    @IsOrderedAddMonoid X _ (Order.discretePartialOrder X).toPreorder :=
  @IsOrderedAddMonoid.mk X _ (Order.discretePartialOrder X).toPreorder
    (fun _ _ h _ ↦ Order.discretePartialOrder_le_iff.mpr
      (Order.discretePartialOrder_le_iff.mp h ▸ rfl))
    (fun _ _ h _ ↦ Order.discretePartialOrder_le_iff.mpr
      (Order.discretePartialOrder_le_iff.mp h ▸ rfl))

/-- `PosSMulMono ℝ` for `Order.discretePartialOrder X`. -/
theorem discretePartialOrder_posSMulMono (X : Type*) [AddCommGroup X] [Module ℝ X] :
    @PosSMulMono ℝ X _ _ (Order.discretePartialOrder X).toPreorder _ :=
  @PosSMulMono.mk ℝ X _ _ (Order.discretePartialOrder X).toPreorder _
    fun _ _ _ _ h ↦ Order.discretePartialOrder_le_iff.mpr
      (Order.discretePartialOrder_le_iff.mp h ▸ rfl)

/-- Under the trivial cone order `Order.discretePartialOrder X`, every singleton seminorm family
`{s}` on a real vector space `X` is order-interval equi-bounded. -/
theorem singleton_mem_orderIntervalEquiBounded_discretePartialOrder {X : Type*}
    [AddCommGroup X] [Module ℝ X] (s : Seminorm ℝ X) :
    ({s} : Set (Seminorm ℝ X)) ∈
      @orderIntervalEquiBounded X _ (Order.discretePartialOrder X).toPreorder _ := by
  rw [@mem_orderIntervalEquiBounded_iff X _ (Order.discretePartialOrder X).toPreorder _]
  intro a b
  refine equiBoundedOn_iff_exists_le.mpr ⟨s a, apply_nonneg s a, ?_⟩
  rintro p hp x ⟨hax, _⟩
  rw [Set.mem_singleton_iff] at hp
  change (Order.discretePartialOrder X).le a x at hax
  rw [Order.discretePartialOrder_le_iff] at hax
  rw [hp, ← hax]

/-- **Essentiality of a generating cone**: on any infinite-dimensional real normed space `X` (and
in particular any infinite-dimensional real Banach space), equipping `X` with
`Order.discretePartialOrder X` yields a closed non-generating cone `{0}` and an order-interval
equi-bounded seminorm that is neither equicontinuous nor continuous. -/
theorem exists_trivialCone_orderIntervalEquiBounded_not_equicontinuous {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ (po : PartialOrder X) (_ : @IsOrderedAddMonoid X _ po.toPreorder)
      (_ : @PosSMulMono ℝ X _ _ po.toPreorder _) (s : Seminorm ℝ X),
      {x : X | po.le 0 x} = {0} ∧
      IsClosed {x : X | po.le 0 x} ∧
      ¬ @IsGeneratingCone X _ po.toPreorder ∧
      ({s} : Set (Seminorm ℝ X)) ∈ @orderIntervalEquiBounded X _ po.toPreorder _ ∧
      ¬ Equicontinuous (fun p : ({s} : Set (Seminorm ℝ X)) ↦ (p : X → ℝ)) ∧
      ¬ Continuous s := by
  obtain ⟨f, _, hunb⟩ := exists_unbounded_linearMap hinf
  obtain ⟨v, hv1, _⟩ := hunb 0
  let s : Seminorm ℝ X := (normSeminorm ℝ ℝ).comp f
  let po := Order.discretePartialOrder X
  have hcone : {x : X | po.le 0 x} = {0} := by
    ext x; simp [po, Order.discretePartialOrder_le_iff, eq_comm]
  have hnongen : ¬ @IsGeneratingCone X _ po.toPreorder := fun hgen ↦ by
    obtain ⟨y, z, hy0, hz0, hv_eq⟩ := hgen v
    rw [← Order.discretePartialOrder_le_iff.mp hy0, ← Order.discretePartialOrder_le_iff.mp hz0,
      sub_zero] at hv_eq
    linarith [hv_eq ▸ norm_zero (E := X)]
  obtain ⟨hnot_eq, hnot_cont⟩ := not_continuous_abs_of_unbounded hunb
  exact ⟨po, discretePartialOrder_isOrderedAddMonoid X, discretePartialOrder_posSMulMono X, s,
    hcone, hcone ▸ isClosed_singleton, hnongen,
    singleton_mem_orderIntervalEquiBounded_discretePartialOrder s, hnot_eq, hnot_cont⟩

/-- Concrete instantiation of generating-cone essentiality on `C₀(ℕ, ℝ)`. -/
theorem trivialCone_witness_c0 :
    ∃ (po : PartialOrder C₀(ℕ, ℝ)) (_ : @IsOrderedAddMonoid C₀(ℕ, ℝ) _ po.toPreorder)
      (_ : @PosSMulMono ℝ C₀(ℕ, ℝ) _ _ po.toPreorder _) (s : Seminorm ℝ C₀(ℕ, ℝ)),
      {x : C₀(ℕ, ℝ) | po.le 0 x} = {0} ∧
      IsClosed {x : C₀(ℕ, ℝ) | po.le 0 x} ∧
      ¬ @IsGeneratingCone C₀(ℕ, ℝ) _ po.toPreorder ∧
      ({s} : Set (Seminorm ℝ C₀(ℕ, ℝ))) ∈
        @orderIntervalEquiBounded C₀(ℕ, ℝ) _ po.toPreorder _ ∧
      ¬ Equicontinuous (fun p : ({s} : Set (Seminorm ℝ C₀(ℕ, ℝ))) ↦ (p : C₀(ℕ, ℝ) → ℝ)) ∧
      ¬ Continuous s :=
  exists_trivialCone_orderIntervalEquiBounded_not_equicontinuous not_finiteDimensional_c0

/-- Strict-functional partial order `x ≤ y ↔ x = y ∨ f x < f y` induced by a linear functional
`f : X →ₗ[ℝ] ℝ`. -/
@[instance_reducible]
def strictConeOrder {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X →ₗ[ℝ] ℝ) :
    PartialOrder X where
  le x y := x = y ∨ f x < f y
  lt x y := f x < f y
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (hxy.trans hyz)
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact False.elim (lt_asymm hxy hyx)
  lt_iff_le_not_ge _ _ :=
    ⟨fun h ↦ ⟨Or.inr h, by rintro (rfl | h'); exacts [lt_irrefl _ h, lt_asymm h h']⟩,
      fun ⟨h, hnot⟩ ↦ h.elim (fun heq ↦ False.elim (hnot (Or.inl heq.symm))) id⟩

/-- Definitional equation for `strictConeOrder`. -/
theorem strictConeOrder_def {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X →ₗ[ℝ] ℝ) :
    strictConeOrder f =
      { le := fun x y ↦ x = y ∨ f x < f y
        lt := fun x y ↦ f x < f y
        le_refl := fun _ ↦ Or.inl rfl
        le_trans := fun _ _ _ h₁ h₂ ↦ h₁.elim (· ▸ h₂) fun h₁ ↦
          h₂.elim (· ▸ Or.inr h₁) fun h₂ ↦ Or.inr (h₁.trans h₂)
        le_antisymm := fun _ _ h₁ h₂ ↦ h₁.elim id fun h₁ ↦
          h₂.elim Eq.symm fun h₂ ↦ False.elim (lt_asymm h₁ h₂)
        lt_iff_le_not_ge := fun _ _ ↦
          ⟨fun h ↦ ⟨Or.inr h, by rintro (rfl | h'); exacts [lt_irrefl _ h, lt_asymm h h']⟩,
            fun ⟨h, hnot⟩ ↦ h.elim (fun heq ↦ False.elim (hnot (Or.inl heq.symm))) id⟩ } := by rfl

/-- Order characterization for `strictConeOrder`. -/
@[simp]
theorem strictConeOrder_le_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X →ₗ[ℝ] ℝ) (x y : X) : (strictConeOrder f).le x y ↔ x = y ∨ f x < f y := by rfl

/-- Strict order characterization for `strictConeOrder`. -/
@[simp]
theorem strictConeOrder_lt_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X →ₗ[ℝ] ℝ) (x y : X) : (strictConeOrder f).lt x y ↔ f x < f y := by rfl

/-- Positive cone membership characterization for `strictConeOrder`. -/
theorem strictConeOrder_nonneg_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X →ₗ[ℝ] ℝ) (x : X) : (strictConeOrder f).le 0 x ↔ x = 0 ∨ 0 < f x := by
  rw [strictConeOrder_le_iff, map_zero, eq_comm]

/-- `IsOrderedAddMonoid` for `strictConeOrder f`. -/
theorem strictConeOrder_isOrderedAddMonoid {X : Type*} [AddCommGroup X]
    [Module ℝ X] (f : X →ₗ[ℝ] ℝ) :
    @IsOrderedAddMonoid X _ (strictConeOrder f).toPreorder :=
  @IsOrderedAddMonoid.mk X _ (strictConeOrder f).toPreorder
    (fun a b h c ↦ (strictConeOrder_le_iff f _ _).mpr <|
      ((strictConeOrder_le_iff f a b).mp h).elim (fun h ↦ h ▸ Or.inl rfl)
        (fun h ↦ Or.inr (by simp only [map_add]; linarith)))
    (fun a b h c ↦ (strictConeOrder_le_iff f _ _).mpr <|
      ((strictConeOrder_le_iff f a b).mp h).elim (fun h ↦ h ▸ Or.inl rfl)
        (fun h ↦ Or.inr (by simp only [map_add]; linarith)))

/-- `PosSMulMono ℝ` for `strictConeOrder f`. -/
theorem strictConeOrder_posSMulMono {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X →ₗ[ℝ] ℝ) : @PosSMulMono ℝ X _ _ (strictConeOrder f).toPreorder _ :=
  @PosSMulMono.mk ℝ X _ _ (strictConeOrder f).toPreorder _ fun c hc a b hab ↦
    (strictConeOrder_le_iff f _ _).mpr <| by
      rcases eq_or_lt_of_le hc with rfl | hcpos
      · simp
      · rcases (strictConeOrder_le_iff f a b).mp hab with rfl | hlt
        · exact Or.inl rfl
        · refine Or.inr ?_
          simp only [map_smul, smul_eq_mul]
          exact mul_lt_mul_of_pos_left hlt hcpos

/-- **Essentiality of closedness of the cone**: on any infinite-dimensional real normed space `X`
(and in particular any infinite-dimensional real Banach space), a discontinuous linear functional
`f` induces a generating non-closed positive cone (`strictConeOrder f`) and an operator-norm
seminorm `s(x) = ‖T x‖` (`T x = f x • u₁`) that is order-interval equi-bounded yet neither
equicontinuous nor continuous. -/
theorem exists_nonClosedCone_orderIntervalEquiBounded_not_equicontinuous {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ (po : PartialOrder X) (_ : @IsOrderedAddMonoid X _ po.toPreorder)
      (_ : @PosSMulMono ℝ X _ _ po.toPreorder _) (T : X →ₗ[ℝ] X),
      @IsGeneratingCone X _ po.toPreorder ∧
      ¬ IsClosed {x : X | po.le 0 x} ∧
      ({(normSeminorm ℝ X).comp T} : Set (Seminorm ℝ X)) ∈
        @orderIntervalEquiBounded X _ po.toPreorder _ ∧
      ¬ Equicontinuous (fun p : ({(normSeminorm ℝ X).comp T} : Set (Seminorm ℝ X)) ↦
        (p : X → ℝ)) ∧
      ¬ Continuous ((normSeminorm ℝ X).comp T) := by
  obtain ⟨f, ⟨u₀, hu₀⟩, hunb⟩ := exists_unbounded_linearMap hinf
  obtain ⟨u₁, hu₁_norm, _⟩ := hunb 0
  let po := strictConeOrder f
  let T : X →ₗ[ℝ] X := f.smulRight u₁
  let s : Seminorm ℝ X := (normSeminorm ℝ X).comp T
  have hs_eq : ∀ x : X, s x = |f x| := fun x ↦ by
    change ‖f x • u₁‖ = |f x|
    rw [norm_smul, hu₁_norm, mul_one, Real.norm_eq_abs]
  have hs_eq_comp : s = (normSeminorm ℝ ℝ).comp f := by ext x; exact hs_eq x
  have hgen : @IsGeneratingCone X _ po.toPreorder := fun x ↦ by
    let z : X := (|f x| + 1) • u₀
    have hfz : 0 < f z := by simp only [z, map_smul, smul_eq_mul, hu₀, mul_one]; positivity
    have hfy : 0 < f (x + z) := by
      simp only [z, map_add, map_smul, smul_eq_mul, hu₀, mul_one]; linarith [neg_abs_le (f x)]
    exact ⟨x + z, z, (strictConeOrder_le_iff f 0 _).mpr (Or.inr (by simpa using hfy)),
      (strictConeOrder_le_iff f 0 _).mpr (Or.inr (by simpa using hfz)), by abel⟩
  have hnot_closed : ¬ IsClosed {x : X | po.le 0 x} := fun hclosed ↦ by
    have hmem_cl : -u₀ ∈ closure {x : X | po.le 0 x} := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨v, hv1, hvgt⟩ := hunb (4 / ε)
      let w : X := (if 0 ≤ f v then ε / 2 else -(ε / 2)) • v
      have hwnorm : ‖w‖ = ε / 2 := by
        simp only [w, norm_smul, hv1, mul_one, Real.norm_eq_abs]
        split_ifs <;> simp [abs_of_pos (half_pos hε)]
      have hfw : 2 < f w := by
        simp only [w, map_smul, smul_eq_mul]
        have hcalc : 2 < (ε / 2) * |f v| := by
          calc (2 : ℝ) = (ε / 2) * (4 / ε) := by field_simp [hε.ne']; norm_num
            _ < (ε / 2) * |f v| := mul_lt_mul_of_pos_left hvgt (half_pos hε)
        split_ifs with hfv
        · rwa [abs_of_nonneg hfv] at hcalc
        · have : -(ε / 2) * f v = (ε / 2) * |f v| := by rw [abs_of_neg (not_le.mp hfv)]; ring
          rwa [this]
      refine ⟨-u₀ + w, (strictConeOrder_le_iff f 0 _).mpr
        (Or.inr (by rw [map_zero, map_add, map_neg, hu₀]; linarith)), ?_⟩
      rw [dist_eq_norm, show -u₀ - (-u₀ + w) = -w by abel, norm_neg, hwnorm]; linarith
    have hmem : -u₀ ∈ {x : X | po.le 0 x} := hclosed.closure_eq ▸ hmem_cl
    rcases (strictConeOrder_nonneg_iff f (-u₀)).mp hmem with h0 | hpos
    · have hEq : f (-u₀) = f 0 := congrArg f h0
      rw [map_neg, map_zero, hu₀] at hEq; linarith
    · rw [map_neg, hu₀] at hpos; linarith
  have heboi :
      ({s} : Set (Seminorm ℝ X)) ∈ @orderIntervalEquiBounded X _ po.toPreorder _ := by
    rw [@mem_orderIntervalEquiBounded_iff X _ po.toPreorder _]
    intro a b
    refine equiBoundedOn_iff_exists_le.mpr ⟨max (|f a|) (|f b|), by positivity, ?_⟩
    rintro p hp x ⟨hax, hxb⟩
    rw [Set.mem_singleton_iff] at hp
    have hfax : f a ≤ f x := ((strictConeOrder_le_iff f a x).mp hax).elim (· ▸ le_rfl) le_of_lt
    have hfxb : f x ≤ f b := ((strictConeOrder_le_iff f x b).mp hxb).elim (· ▸ le_rfl) le_of_lt
    rw [hp, hs_eq x, abs_le]
    exact ⟨by linarith [neg_abs_le (f a), le_max_left (|f a|) (|f b|)],
      by linarith [le_abs_self (f b), le_max_right (|f a|) (|f b|)]⟩
  obtain ⟨hnot_eq, hnot_cont⟩ := not_continuous_abs_of_unbounded hunb
  rw [← hs_eq_comp] at hnot_eq hnot_cont
  exact ⟨po, strictConeOrder_isOrderedAddMonoid f, strictConeOrder_posSMulMono f, T, hgen,
    hnot_closed, heboi, hnot_eq, hnot_cont⟩

/-- Concrete instantiation of closed-cone essentiality on `C₀(ℕ, ℝ)`. -/
theorem nonClosedCone_witness_c0 :
    ∃ (po : PartialOrder C₀(ℕ, ℝ)) (_ : @IsOrderedAddMonoid C₀(ℕ, ℝ) _ po.toPreorder)
      (_ : @PosSMulMono ℝ C₀(ℕ, ℝ) _ _ po.toPreorder _) (T : C₀(ℕ, ℝ) →ₗ[ℝ] C₀(ℕ, ℝ)),
      @IsGeneratingCone C₀(ℕ, ℝ) _ po.toPreorder ∧
      ¬ IsClosed {x : C₀(ℕ, ℝ) | po.le 0 x} ∧
      ({(normSeminorm ℝ C₀(ℕ, ℝ)).comp T} : Set (Seminorm ℝ C₀(ℕ, ℝ))) ∈
        @orderIntervalEquiBounded C₀(ℕ, ℝ) _ po.toPreorder _ ∧
      ¬ Equicontinuous (fun p : ({(normSeminorm ℝ C₀(ℕ, ℝ)).comp T} : Set (Seminorm ℝ C₀(ℕ, ℝ))) ↦
        (p : C₀(ℕ, ℝ) → ℝ)) ∧
      ¬ Continuous ((normSeminorm ℝ C₀(ℕ, ℝ)).comp T) :=
  exists_nonClosedCone_orderIntervalEquiBounded_not_equicontinuous not_finiteDimensional_c0

end ConeCounterexamples

end Papers.arxiv_2507_18659

end

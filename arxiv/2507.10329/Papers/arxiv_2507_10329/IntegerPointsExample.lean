/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the
   probability of intersection", arXiv:2507.10329, https://arxiv.org/abs/2507.10329, DOI:
   https://doi.org/10.1017/s0963548326100492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2507_10329.MainTheorem

/-!
# Example (1.3): Counting Integer Points Satisfying Polynomial Inequalities in a Cube

This module formalizes Example `(1.3)` of Alexander Barvinok's *Computing the probability of
intersection* (`markov.tex`, `arXiv:2507.10329`), establishing the
exact product-measure representation of the number of integer points in `[0, c]^m ∩ ℤ^m`
satisfying a sparse system of polynomial inequalities `ℓ_i(x) ≤ 0`, coordinate-support bounds for
`k`-wise event intersections, relative-error approximation via Theorem `(1.2)`, and a non-trivial
dependent quadratic inequality witness on `[0, 4095]^3 ∩ ℤ^3`.

## Main declarations

All declarations live in `Papers.arxiv_2507_10329`:

- `uniformFinMeasure`, `isProbabilityMeasure_uniformFinMeasure`: uniform probability measure on
  `Fin (c + 1)`.
- `polyInCubeEvent`, `integerPointsInCubeCount`, `integerPointsInCubeSet`,
  `natCard_integerPointsInCubeSet_eq`, `integerPointsInCubeCount_eq`: exact correspondence between
  `{x ∈ [0, c]^m ∩ ℤ^m : ∀ i, ℓ_i(x) ≤ 0}` and `(c + 1)^m * P(⋂ i, (A i)ᶜ)`.
- `essentialCoordFinset_polyInCubeEvent_subset`, `inter_polyInCubeEvents_essentialCoord_card_le`:
  coordinate-support containment inside `(ℓ i).vars` and the `≤ T.card * r` coordinate bound
  for `(1.3.2)`.
- `example_integerPoints_approx`: relative-error and log-additive approximation theorem for
  `integerPointsInCubeCount c ℓ`.
- `exists_nontrivial_barvinok_main_witness`: explicit dependent `2`-event quadratic inequality
  witness on `[0, 4095]^3 ∩ ℤ^3` with active conflict edge `0 ~ 1`, `r = 2`, `Δ = 5`, and
  `P(A_i) = 1 / 16777216 < 15^(-6)`.

## Source correspondence

- `markov.tex`:
  - Example `(1.3)` (lines 93–110): `uniformFinMeasure`, `polyInCubeEvent`,
    `integerPointsInCubeCount`, `integerPointsInCubeSet`, `natCard_integerPointsInCubeSet_eq`,
    `integerPointsInCubeCount_eq`, `inter_polyInCubeEvents_essentialCoord_card_le`,
    `example_integerPoints_approx`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_10329

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Polynomial

section Example13

/-- Uniform probability measure on `Fin (c + 1)`, modeling integer points `{0, ..., c}`. -/
noncomputable def uniformFinMeasure (c : ℕ) : Measure (Fin (c + 1)) :=
  (((c + 1 : ℕ) : ℝ≥0∞)⁻¹) • Measure.count

/-- `uniformFinMeasure c` is a probability measure for every `c : ℕ`. -/
lemma isProbabilityMeasure_uniformFinMeasure (c : ℕ) :
    IsProbabilityMeasure (uniformFinMeasure c) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ]
  have hne0 : ((c + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
  have hneTop : ((c + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (c + 1)
  simpa using ENNReal.inv_mul_cancel hne0 hneTop

private instance instIsProbabilityMeasureUniformFinMeasure (c : ℕ) :
    IsProbabilityMeasure (uniformFinMeasure c) :=
  isProbabilityMeasure_uniformFinMeasure c

/-- Bad event `A_i = {x ∈ [0, c]^m ∩ ℤ^m : ℓ_i(x) > 0}` on `Fin m → Fin (c + 1)` from
Example `(1.3)`. -/
def polyInCubeEvent {m : ℕ} (c : ℕ) {n : ℕ} (ℓ : Fin n → MvPolynomial (Fin m) ℝ)
    (i : Fin n) : Set (Fin m → Fin (c + 1)) :=
  {x | 0 < MvPolynomial.eval (fun j ↦ ((x j : ℕ) : ℝ)) (ℓ i)}

/-- Integer point count `|S| = #{x ∈ [0, c]^m ∩ ℤ^m : ∀ i, ℓ_i(x) ≤ 0}` from Example `(1.3)`. -/
noncomputable def integerPointsInCubeCount {m : ℕ} (c : ℕ) {n : ℕ}
    (ℓ : Fin n → MvPolynomial (Fin m) ℝ) : ℕ :=
  Nat.card {x : Fin m → Fin (c + 1) |
    ∀ i : Fin n, MvPolynomial.eval (fun j ↦ ((x j : ℕ) : ℝ)) (ℓ i) ≤ 0}

/-- The integer-lattice solution set `S = {x ∈ [0, c]^m ∩ ℤ^m : ∀ i, ℓ_i(x) ≤ 0}` in
`Fin m → ℤ`. -/
def integerPointsInCubeSet {m : ℕ} (c : ℕ) {n : ℕ} (ℓ : Fin n → MvPolynomial (Fin m) ℝ) :
    Set (Fin m → ℤ) :=
  {x | (∀ j, x j ∈ Set.Icc (0 : ℤ) c) ∧
    ∀ i : Fin n, MvPolynomial.eval (fun j ↦ (x j : ℝ)) (ℓ i) ≤ 0}

/-- Exact cardinality correspondence between `integerPointsInCubeSet c ℓ ⊂ ℤ^m` and
`integerPointsInCubeCount c ℓ`. -/
theorem natCard_integerPointsInCubeSet_eq {m : ℕ} (c : ℕ) {n : ℕ}
    (ℓ : Fin n → MvPolynomial (Fin m) ℝ) :
    Nat.card (integerPointsInCubeSet c ℓ) = integerPointsInCubeCount c ℓ := by
  classical
  let e : integerPointsInCubeSet c ℓ ≃
      {x : Fin m → Fin (c + 1) //
        ∀ i : Fin n, MvPolynomial.eval (fun j ↦ ((x j : ℕ) : ℝ)) (ℓ i) ≤ 0} :=
    { toFun := fun x ↦ ⟨fun j ↦ ⟨(x.1 j).toNat, by
          have hx := x.2.1 j
          simp only [Set.mem_Icc] at hx
          omega⟩,
        fun i ↦ by
          have hval : (fun j : Fin m ↦ (((x.1 j).toNat : ℕ) : ℝ)) =
              fun j ↦ (x.1 j : ℝ) := by
            ext j
            have hx := x.2.1 j
            simp only [Set.mem_Icc] at hx
            exact_mod_cast Int.toNat_of_nonneg hx.1
          simpa [hval] using x.2.2 i⟩
      invFun := fun y ↦ ⟨fun j ↦ ((y.1 j : ℕ) : ℤ),
        ⟨fun j ↦ ⟨Int.natCast_nonneg _,
            Int.ofNat_le.mpr (Nat.le_of_lt_succ (y.1 j).isLt)⟩,
          fun i ↦ by
            have hval : (fun j : Fin m ↦ ((((y.1 j : ℕ) : ℤ) : ℝ))) =
                fun j ↦ ((y.1 j : ℕ) : ℝ) := by
              ext j; simp
            simpa [hval] using y.2 i⟩⟩
      left_inv := fun x ↦ by
        ext j
        have hx := x.2.1 j
        simp only [Set.mem_Icc] at hx
        exact Int.toNat_of_nonneg hx.1
      right_inv := fun y ↦ by
        ext j
        simp }
  exact Nat.card_congr e

private lemma measurableSet_finPi {m c : ℕ} (U : Set (Fin m → Fin (c + 1))) :
    MeasurableSet U := by
  classical
  have hU : U = ⋃ x ∈ Finset.univ.filter (· ∈ U), ({x} : Set (Fin m → Fin (c + 1))) := by
    ext x; simp
  rw [hU]
  refine Finset.measurableSet_biUnion _ fun x _ ↦ ?_
  have hsing : ({x} : Set (Fin m → Fin (c + 1))) = Set.univ.pi fun j ↦ {x j} := by
    ext y; simp [funext_iff]
  rw [hsing]
  exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (x j)

private lemma natCard_eq_filter_card {m c : ℕ} (U : Set (Fin m → Fin (c + 1)))
    [DecidablePred (· ∈ U)] :
    Nat.card U = (Finset.univ.filter (· ∈ U)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma measureReal_pi_uniformFinMeasure {m c : ℕ} (U : Set (Fin m → Fin (c + 1))) :
    (Measure.pi (fun _ : Fin m ↦ uniformFinMeasure c)).real U =
      (Nat.card U : ℝ) / (c + 1 : ℝ) ^ m := by
  classical
  let P := Measure.pi (fun _ : Fin m ↦ uniformFinMeasure c)
  have hU : U = ⋃ x ∈ Finset.univ.filter (· ∈ U), ({x} : Set (Fin m → Fin (c + 1))) := by
    ext y; simp
  have hdisj :
      (Finset.univ.filter (· ∈ U) : Set (Fin m → Fin (c + 1))).PairwiseDisjoint
        (fun x ↦ ({x} : Set (Fin m → Fin (c + 1)))) := fun x _ y _ hxy ↦
    Set.disjoint_singleton.mpr hxy
  have hsing : ∀ x : Fin m → Fin (c + 1), P.real {x} = ((c + 1 : ℝ) ^ m)⁻¹ := fun x ↦ by
    have hs : ({x} : Set (Fin m → Fin (c + 1))) = Set.univ.pi fun j ↦ {x j} := by
      ext y; simp [funext_iff]
    rw [measureReal_def, hs, Measure.pi_pi]
    have hfac : ∀ j : Fin m, uniformFinMeasure c {x j} = ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun j ↦ by
      rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
      inv_pow]
  conv_lhs => rw [hU]
  rw [measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_finPi {x})]
  change ∑ x ∈ Finset.univ.filter (· ∈ U), P.real {x} = (Nat.card U : ℝ) / (c + 1 : ℝ) ^ m
  simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
  rw [← natCard_eq_filter_card U, div_eq_mul_inv]

/-- Exact probability formula `|S| = (c + 1)^m * P(⋂ i, (A i)ᶜ)` from Example `(1.3)`. -/
theorem integerPointsInCubeCount_eq {m : ℕ} (c : ℕ) {n : ℕ}
    (ℓ : Fin n → MvPolynomial (Fin m) ℝ) :
    ((integerPointsInCubeCount c ℓ : ℕ) : ℝ) =
      (c + 1 : ℝ) ^ m *
        (Measure.pi (fun _ : Fin m ↦ uniformFinMeasure c)).real
          (⋂ i : Fin n, (polyInCubeEvent c ℓ i)ᶜ) := by
  have hset :
      (⋂ i : Fin n, (polyInCubeEvent c ℓ i)ᶜ) =
        {x : Fin m → Fin (c + 1) |
          ∀ i : Fin n, MvPolynomial.eval (fun j ↦ ((x j : ℕ) : ℝ)) (ℓ i) ≤ 0} := by
    ext x
    simp [polyInCubeEvent]
  rw [measureReal_pi_uniformFinMeasure, hset]
  change ((integerPointsInCubeCount c ℓ : ℕ) : ℝ) =
    (c + 1 : ℝ) ^ m * (((integerPointsInCubeCount c ℓ : ℕ) : ℝ) / (c + 1 : ℝ) ^ m)
  have hden : (c + 1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by positivity)
  field_simp

/-- Essential coordinates of `polyInCubeEvent c ℓ i` are contained in `(ℓ i).vars`. -/
theorem essentialCoordFinset_polyInCubeEvent_subset {m c n : ℕ}
    (ℓ : Fin n → MvPolynomial (Fin m) ℝ) (i : Fin n) :
    Function.essentialCoordFinset (fun x ↦ x ∈ polyInCubeEvent c ℓ i) ⊆ (ℓ i).vars := by
  intro j hj
  rw [Function.mem_essentialCoordFinset, Function.mem_essentialCoords_iff] at hj
  rcases hj with ⟨x, y, hxy, hne⟩
  by_contra hnot
  apply hne
  have hev :
      MvPolynomial.eval (fun k ↦ ((x k : ℕ) : ℝ)) (ℓ i) =
        MvPolynomial.eval (fun k ↦ ((y k : ℕ) : ℝ)) (ℓ i) := by
    refine MvPolynomial.eval₂Hom_congr' rfl (fun k hk _ ↦ ?_) rfl
    have hkj : k ≠ j := fun h ↦ hnot (h ▸ hk)
    rw [hxy k hkj]
  simp [polyInCubeEvent, hev]

/-- Any `T`-wise intersection of events `polyInCubeEvent c ℓ i` depends on at most `T.card * r`
coordinates when each `(ℓ i).vars.card ≤ r`. -/
theorem inter_polyInCubeEvents_essentialCoord_card_le {m c n r : ℕ}
    (ℓ : Fin n → MvPolynomial (Fin m) ℝ) (hr : ∀ i, (ℓ i).vars.card ≤ r)
    (T : Finset (Fin n)) :
    (T.biUnion fun i ↦ Function.essentialCoordFinset (fun x ↦ x ∈ polyInCubeEvent c ℓ i)).card ≤
      T.card * r ∧
      DependsOn
        (fun x : Fin m → Fin (c + 1) ↦ x ∈ ⋂ i ∈ T, polyInCubeEvent c ℓ i)
        ((T.biUnion fun i ↦
          Function.essentialCoordFinset (fun x ↦ x ∈ polyInCubeEvent c ℓ i)) : Set (Fin m)) := by
  classical
  refine ⟨(Finset.card_biUnion_le).trans ?_, fun x y hxy ↦ ?_⟩
  · calc
      ∑ i ∈ T, (Function.essentialCoordFinset (fun x ↦ x ∈ polyInCubeEvent c ℓ i)).card
          ≤ ∑ _i ∈ T, r := Finset.sum_le_sum fun i _ ↦
            (Finset.card_le_card (essentialCoordFinset_polyInCubeEvent_subset ℓ i)).trans (hr i)
      _ = T.card * r := by simp
  · refine eq_iff_iff.mpr ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · simp only [Set.mem_iInter] at hx ⊢
      intro i hi
      have hdep := Function.dependsOn_essentialCoords (fun z ↦ z ∈ polyInCubeEvent c ℓ i)
      rw [← Function.coe_essentialCoordFinset] at hdep
      exact (hdep fun j hj ↦ hxy j (Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_coe.mp hj⟩))).mp (hx i hi)
    · simp only [Set.mem_iInter] at hy ⊢
      intro i hi
      have hdep := Function.dependsOn_essentialCoords (fun z ↦ z ∈ polyInCubeEvent c ℓ i)
      rw [← Function.coe_essentialCoordFinset] at hdep
      exact (hdep fun j hj ↦ hxy j (Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_coe.mp hj⟩))).mpr (hy i hi)

/-- **Example (1.3) approximation theorem**: if `5 ≤ Δ`, each `ℓ i` involves at most `r` variables,
each `ℓ i` shares variables with at most `Δ` other `ℓ j`, and
`P(A_i) = |A_i| (c + 1)^{-m} < (3 * Δ)^{-3 * min r (Δ + 1)}`, then
`0 < integerPointsInCubeCount c ℓ` and `Real.log (integerPointsInCubeCount c ℓ)` is approximated
within `ε` by `m * Real.log (c + 1) + Q_{Δ, n, ε}(σ_1, ..., σ_K)`. -/
theorem example_integerPoints_approx {m c n r Δ : ℕ} (ℓ : Fin n → MvPolynomial (Fin m) ℝ)
    (hΔ : 5 ≤ Δ) (hr : ∀ i, (ℓ i).vars.card ≤ r)
    (hΔi : ∀ i,
      (Finset.univ.filter (fun j : Fin n ↦ j ≠ i ∧ ¬ Disjoint (ℓ i).vars (ℓ j).vars)).card ≤ Δ)
    (hp : ∀ i, (Nat.card (polyInCubeEvent c ℓ i) : ℝ) / (c + 1 : ℝ) ^ m <
      (3 * (Δ : ℝ)) ^ (-3 * ((min r (Δ + 1) : ℕ) : ℤ)))
    {ε : ℝ} (hε0 : 0 < ε) :
    let P := Measure.pi (fun _ : Fin m ↦ uniformFinMeasure c)
    let Qval := MvPolynomial.aeval
      (fun i : Fin (approxInterLogOrder Δ n ε) ↦
        intersectionSymmSum P (polyInCubeEvent c ℓ) (i.1 + 1))
      (approxInterLogPoly Δ n ε)
    0 < integerPointsInCubeCount c ℓ ∧
      |Real.log ((integerPointsInCubeCount c ℓ : ℕ) : ℝ) -
        ((m : ℝ) * Real.log (c + 1 : ℝ) + Qval)| ≤ ε ∧
      Real.exp (-ε) * ((c + 1 : ℝ) ^ m * Real.exp Qval) ≤
        ((integerPointsInCubeCount c ℓ : ℕ) : ℝ) ∧
      ((integerPointsInCubeCount c ℓ : ℕ) : ℝ) ≤
        Real.exp ε * ((c + 1 : ℝ) ^ m * Real.exp Qval) := by
  classical
  let P := Measure.pi (fun _ : Fin m ↦ uniformFinMeasure c)
  have hA_meas : ∀ i, MeasurableSet (polyInCubeEvent c ℓ i) :=
    fun i ↦ measurableSet_finPi (polyInCubeEvent c ℓ i)
  have hr_ev : ∀ i,
      (Function.essentialCoordFinset (fun x ↦ x ∈ polyInCubeEvent c ℓ i)).card ≤ r :=
    fun i ↦ (Finset.card_le_card (essentialCoordFinset_polyInCubeEvent_subset ℓ i)).trans (hr i)
  have hΔ_ev : ∀ i,
      ((Function.coordConflictGraph
        (fun k x ↦ x ∈ polyInCubeEvent c ℓ k)).toDigraph.outNeighborFinsetIn
        Finset.univ i).card ≤ Δ := by
    intro i
    have hsub :
        (Function.coordConflictGraph
          (fun k x ↦ x ∈ polyInCubeEvent c ℓ k)).toDigraph.outNeighborFinsetIn Finset.univ i ⊆
        Finset.univ.filter (fun j : Fin n ↦ j ≠ i ∧ ¬ Disjoint (ℓ i).vars (ℓ j).vars) := by
      intro j hj
      rw [Digraph.mem_outNeighborFinsetIn, SimpleGraph.toDigraph_adj,
        Function.coordConflictGraph_adj, Function.shareCoord_def] at hj
      rcases hj with ⟨_, hne_ji, _, hshare⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_ji, fun hdisj ↦ hshare ?_⟩
      rw [← Function.coe_essentialCoordFinset, ← Function.coe_essentialCoordFinset,
        Finset.disjoint_coe]
      exact hdisj.mono (essentialCoordFinset_polyInCubeEvent_subset ℓ i)
        (essentialCoordFinset_polyInCubeEvent_subset ℓ j)
    exact (Finset.card_le_card hsub).trans (hΔi i)
  have hp_ev : ∀ i,
      P.real (polyInCubeEvent c ℓ i) < (3 * (Δ : ℝ)) ^ (-3 * ((min r (Δ + 1) : ℕ) : ℤ)) := by
    intro i
    rw [show P.real (polyInCubeEvent c ℓ i) =
        (Nat.card (polyInCubeEvent c ℓ i) : ℝ) / (c + 1 : ℝ) ^ m from
      measureReal_pi_uniformFinMeasure (polyInCubeEvent c ℓ i)]
    exact hp i
  obtain ⟨hpos, herr⟩ := approx_log_iInter_compl_of_le (fun _ ↦ uniformFinMeasure c)
    (polyInCubeEvent c ℓ) (fun _ ↦ r) (fun _ ↦ Δ) hΔ (fun _ ↦ le_rfl) hA_meas hr_ev hΔ_ev
    hp_ev hε0
  obtain ⟨hrel1, hrel2⟩ := relative_approx_iInter_compl (fun _ ↦ uniformFinMeasure c)
    (polyInCubeEvent c ℓ) (fun _ ↦ r) (fun _ ↦ Δ) hΔ (fun _ ↦ le_rfl) hA_meas hr_ev hΔ_ev
    hp_ev hε0
  have hcount_eq := integerPointsInCubeCount_eq c ℓ
  have hpow_pos : (0 : ℝ) < (c + 1 : ℝ) ^ m := by positivity
  have hcount_pos_r : (0 : ℝ) < (integerPointsInCubeCount c ℓ : ℕ) := by
    rw [hcount_eq]
    exact mul_pos hpow_pos hpos
  have hcount_pos : 0 < integerPointsInCubeCount c ℓ := by exact_mod_cast hcount_pos_r
  have hlog_eq : Real.log ((integerPointsInCubeCount c ℓ : ℕ) : ℝ) =
      (m : ℝ) * Real.log (c + 1 : ℝ) +
        Real.log (P.real (⋂ i : Fin n, (polyInCubeEvent c ℓ i)ᶜ)) := by
    rw [hcount_eq, Real.log_mul hpow_pos.ne' hpos.ne', Real.log_pow]
  refine ⟨hcount_pos, ?_, ?_, ?_⟩
  · simpa [hlog_eq, add_sub_add_left_eq_sub] using herr
  · rw [hcount_eq]
    calc
      Real.exp (-ε) * ((c + 1 : ℝ) ^ m * Real.exp _)
          = (c + 1 : ℝ) ^ m * (Real.exp (-ε) * Real.exp _) := by ring
      _ ≤ (c + 1 : ℝ) ^ m * P.real (⋂ i : Fin n, (polyInCubeEvent c ℓ i)ᶜ) :=
          mul_le_mul_of_nonneg_left hrel1 hpow_pos.le
  · rw [hcount_eq]
    calc
      (c + 1 : ℝ) ^ m * P.real (⋂ i : Fin n, (polyInCubeEvent c ℓ i)ᶜ)
          ≤ (c + 1 : ℝ) ^ m * (Real.exp ε * Real.exp _) :=
            mul_le_mul_of_nonneg_left hrel2 hpow_pos.le
      _ = Real.exp ε * ((c + 1 : ℝ) ^ m * Real.exp _) := by ring

end Example13

section Witness

/-- **Intended-domain non-vacuity witness**: on `[0, 4095]^3 ∩ ℤ^3`, the two dependent quadratic
polynomials `x_0 * x_1 - (4095^2 - 1/2)` and `x_0 * x_2 - (4095^2 - 1/2)` have `r = 2`, `Δ = 5`,
an active conflict edge `0 ~ 1` (sharing coordinate `0`), probability `1 / 16777216 < 15^(-6)`,
positive integer solution count `4096^3 - 8191`, and polynomial approximation within `ε = 1 / 4`. -/
theorem exists_nontrivial_barvinok_main_witness :
    ∃ (ℓ : Fin 2 → MvPolynomial (Fin 3) ℝ),
      (∀ i, (ℓ i).vars.card ≤ 2) ∧
      (Function.coordConflictGraph
        (fun i x ↦ x ∈ polyInCubeEvent 4095 ℓ i)).Adj 0 1 ∧
      (∀ i, (Measure.pi (fun _ : Fin 3 ↦ uniformFinMeasure 4095)).real
        (polyInCubeEvent 4095 ℓ i) < (3 * (5 : ℝ)) ^ (-3 * ((min 2 (5 + 1) : ℕ) : ℤ))) ∧
      0 < integerPointsInCubeCount 4095 ℓ ∧
      |Real.log ((integerPointsInCubeCount 4095 ℓ : ℕ) : ℝ) -
        ((3 : ℝ) * Real.log (4096 : ℝ) +
          MvPolynomial.aeval
            (fun k : Fin (approxInterLogOrder 5 2 (1 / 4)) ↦
              intersectionSymmSum (Measure.pi (fun _ : Fin 3 ↦ uniformFinMeasure 4095))
                (polyInCubeEvent 4095 ℓ) (k.1 + 1))
            (approxInterLogPoly 5 2 (1 / 4)))| ≤ 1 / 4 := by
  classical
  let ℓ₀ : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C ((4095 : ℝ) * 4095 - 1 / 2)
  let ℓ₁ : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.C ((4095 : ℝ) * 4095 - 1 / 2)
  let ℓ : Fin 2 → MvPolynomial (Fin 3) ℝ := ![ℓ₀, ℓ₁]
  let P := Measure.pi (fun _ : Fin 3 ↦ uniformFinMeasure 4095)
  have hvars0 : (ℓ 0).vars ⊆ ({0, 1} : Finset (Fin 3)) := by
    have h1 : ℓ 0 = MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (-((4095 : ℝ) * 4095 - 1 / 2)) := by
      simp [ℓ, ℓ₀, sub_eq_add_neg]
    rw [h1]
    refine (MvPolynomial.vars_add_subset _ _).trans ?_
    simp only [MvPolynomial.vars_C, Finset.union_empty]
    refine (MvPolynomial.vars_mul _ _).trans ?_
    simp
  have hvars1 : (ℓ 1).vars ⊆ ({0, 2} : Finset (Fin 3)) := by
    have h1 : ℓ 1 = MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.C (-((4095 : ℝ) * 4095 - 1 / 2)) := by
      simp [ℓ, ℓ₁, sub_eq_add_neg]
    rw [h1]
    refine (MvPolynomial.vars_add_subset _ _).trans ?_
    simp only [MvPolynomial.vars_C, Finset.union_empty]
    refine (MvPolynomial.vars_mul _ _).trans ?_
    simp
  have hvars_card : ∀ i : Fin 2, (ℓ i).vars.card ≤ 2 := fun i ↦ by
    fin_cases i
    · exact (Finset.card_le_card hvars0).trans (by decide)
    · exact (Finset.card_le_card hvars1).trans (by decide)
  have hev0_iff : ∀ x : Fin 3 → Fin 4096,
      x ∈ polyInCubeEvent 4095 ℓ 0 ↔ (x 0).1 = 4095 ∧ (x 1).1 = 4095 := by
    intro x
    simp only [polyInCubeEvent, ℓ, ℓ₀, Matrix.cons_val_zero, map_sub, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Set.mem_ofPred_eq, sub_pos]
    constructor
    · intro h
      have hprod : 16769024 < (x 0).1 * (x 1).1 := by
        by_contra hle
        have hnat : (x 0).1 * (x 1).1 ≤ 16769024 := Nat.le_of_not_lt hle
        have hr : (((x 0).1 * (x 1).1 : ℕ) : ℝ) ≤ 16769024 := by exact_mod_cast hnat
        push_cast at hr
        linarith
      have h0le := Nat.le_of_lt_succ (x 0).isLt
      have h1le := Nat.le_of_lt_succ (x 1).isLt
      constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      rw [h0, h1]
      norm_num
  have hev1_iff : ∀ x : Fin 3 → Fin 4096,
      x ∈ polyInCubeEvent 4095 ℓ 1 ↔ (x 0).1 = 4095 ∧ (x 2).1 = 4095 := by
    intro x
    simp only [polyInCubeEvent, ℓ, ℓ₁, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub,
      map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Set.mem_ofPred_eq, sub_pos]
    constructor
    · intro h
      have hprod : 16769024 < (x 0).1 * (x 2).1 := by
        by_contra hle
        have hnat : (x 0).1 * (x 2).1 ≤ 16769024 := Nat.le_of_not_lt hle
        have hr : (((x 0).1 * (x 2).1 : ℕ) : ℝ) ≤ 16769024 := by exact_mod_cast hnat
        push_cast at hr
        linarith
      have h0le := Nat.le_of_lt_succ (x 0).isLt
      have h2le := Nat.le_of_lt_succ (x 2).isLt
      constructor <;> nlinarith
    · rintro ⟨h0, h2⟩
      rw [h0, h2]
      norm_num
  let k4095 : Fin 4096 := ⟨4095, by omega⟩
  let topPt : Fin 3 → Fin 4096 := fun _ ↦ k4095
  have htop_0 : topPt ∈ polyInCubeEvent 4095 ℓ 0 := (hev0_iff topPt).mpr ⟨rfl, rfl⟩
  have htop_1 : topPt ∈ polyInCubeEvent 4095 ℓ 1 := (hev1_iff topPt).mpr ⟨rfl, rfl⟩
  let bot0 : Fin 3 → Fin 4096 := Function.update topPt 0 0
  have hbot_0 : bot0 ∉ polyInCubeEvent 4095 ℓ 0 := by
    rw [hev0_iff]
    simp [bot0]
  have hbot_1 : bot0 ∉ polyInCubeEvent 4095 ℓ 1 := by
    rw [hev1_iff]
    simp [bot0]
  have hne_0 : (0 : Fin 2) ≠ 1 := by decide
  have hadj : (Function.coordConflictGraph (fun i x ↦ x ∈ polyInCubeEvent 4095 ℓ i)).Adj 0 1 := by
    rw [Function.coordConflictGraph_adj, Function.shareCoord_def]
    refine ⟨hne_0, ?_⟩
    rw [Set.not_disjoint_iff]
    refine ⟨(0 : Fin 3), ?_, ?_⟩
    · refine Function.mem_essentialCoords_iff.mpr ⟨topPt, bot0, fun k hk ↦ ?_, ?_⟩
      · simp [bot0, Function.update_of_ne hk]
      · simp [htop_0, hbot_0]
    · refine Function.mem_essentialCoords_iff.mpr ⟨topPt, bot0, fun k hk ↦ ?_, ?_⟩
      · simp [bot0, Function.update_of_ne hk]
      · simp [htop_1, hbot_1]
  have hP0_eq : P.real (polyInCubeEvent 4095 ℓ 0) = (16777216 : ℝ)⁻¹ := by
    let S0 : Fin 3 → Set (Fin 4096) := ![{k4095}, {k4095}, Set.univ]
    have hset : polyInCubeEvent 4095 ℓ 0 = Set.univ.pi S0 := by
      ext x
      rw [hev0_iff, Set.mem_univ_pi]
      constructor
      · intro ⟨h0, h1⟩ j
        fin_cases j <;> simp [S0, k4095, Fin.ext_iff, h0, h1]
      · intro h
        have h0 := h 0
        have h1 := h 1
        simp only [S0, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_singleton_iff,
          Fin.ext_iff, k4095] at h0 h1
        exact ⟨h0, h1⟩
    rw [measureReal_def, hset, Measure.pi_pi]
    have hS0 : uniformFinMeasure 4095 (S0 0) = ((4095 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [show S0 0 = {k4095} from rfl, uniformFinMeasure, smul_apply, smul_eq_mul,
        Measure.count_singleton, mul_one]
    have hS1 : uniformFinMeasure 4095 (S0 1) = ((4095 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [show S0 1 = {k4095} from rfl, uniformFinMeasure, smul_apply, smul_eq_mul,
        Measure.count_singleton, mul_one]
    have hS2 : uniformFinMeasure 4095 (S0 2) = 1 := by simp [S0]
    rw [Fin.prod_univ_three, hS0, hS1, hS2, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    norm_num
  have hP1_eq : P.real (polyInCubeEvent 4095 ℓ 1) = (16777216 : ℝ)⁻¹ := by
    let S1 : Fin 3 → Set (Fin 4096) := ![{k4095}, Set.univ, {k4095}]
    have hset : polyInCubeEvent 4095 ℓ 1 = Set.univ.pi S1 := by
      ext x
      rw [hev1_iff, Set.mem_univ_pi]
      constructor
      · intro ⟨h0, h2⟩ j
        fin_cases j <;> simp [S1, k4095, Fin.ext_iff, h0, h2]
      · intro h
        have h0 := h 0
        have h2 := h 2
        have h0' : (x 0).1 = 4095 := by simpa [S1, k4095, Fin.ext_iff] using h0
        have h2' : (x 2).1 = 4095 := by simpa [S1, k4095, Fin.ext_iff] using h2
        exact ⟨h0', h2'⟩
    rw [measureReal_def, hset, Measure.pi_pi]
    have hS0 : uniformFinMeasure 4095 (S1 0) = ((4095 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [show S1 0 = {k4095} from rfl, uniformFinMeasure, smul_apply, smul_eq_mul,
        Measure.count_singleton, mul_one]
    have hS1 : uniformFinMeasure 4095 (S1 1) = 1 := by simp [S1]
    have hS2 : uniformFinMeasure 4095 (S1 2) = ((4095 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [show S1 2 = {k4095} from rfl, uniformFinMeasure, smul_apply, smul_eq_mul,
        Measure.count_singleton, mul_one]
    rw [Fin.prod_univ_three, hS0, hS1, hS2, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    norm_num
  have hprob_lt : ∀ i : Fin 2,
      P.real (polyInCubeEvent 4095 ℓ i) < (3 * (5 : ℝ)) ^ (-3 * ((min 2 (5 + 1) : ℕ) : ℤ)) := by
    intro i
    fin_cases i
    · dsimp; rw [hP0_eq]; norm_num
    · dsimp; rw [hP1_eq]; norm_num
  have hP_lt_card : ∀ i : Fin 2,
      (Nat.card (polyInCubeEvent 4095 ℓ i) : ℝ) / ((4095 : ℕ) + 1 : ℝ) ^ 3 <
        (3 * (5 : ℝ)) ^ (-3 * ((min 2 (5 + 1) : ℕ) : ℤ)) := fun i ↦ by
    rw [← measureReal_pi_uniformFinMeasure (polyInCubeEvent 4095 ℓ i)]
    exact hprob_lt i
  have hΔi_le : ∀ i : Fin 2,
      (Finset.univ.filter (fun j : Fin 2 ↦ j ≠ i ∧ ¬ Disjoint (ℓ i).vars (ℓ j).vars)).card ≤ 5 :=
    fun i ↦ (Finset.card_le_univ _).trans (by norm_num)
  obtain ⟨hcnt, herr, _⟩ := example_integerPoints_approx ℓ (by omega) hvars_card hΔi_le
    hP_lt_card (by norm_num : (0 : ℝ) < 1 / 4)
  have hcast : ((3 : ℕ) : ℝ) * Real.log (((4095 : ℕ) : ℝ) + 1) = (3 : ℝ) * Real.log (4096 : ℝ) := by
    norm_num
  rw [hcast] at herr
  exact ⟨ℓ, hvars_card, hadj, hprob_lt, hcnt, herr⟩

end Witness

end Papers.arxiv_2507_10329

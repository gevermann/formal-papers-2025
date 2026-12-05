module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16592.ConstructX.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bad, Heavy, and Light Near-Bad Bounds in Section 5.2

This module formalizes the first half of the remaining Section 5.2 analysis from Sauermann and Xu
("Improved lower bound for hypercube edge slicing", `arXiv:2510.16592`) in Lean with standard
axioms, covering the close-index bounds for bad indices, heavy activated indices, and light
near-bad indices.

## Main declarations

* `nearNeighborhood`, `nearNeighborhood_def`, `mem_nearNeighborhood_iff`,
  `mem_nearNeighborhood_comm`, `self_mem_nearNeighborhood`, `nearDeg`, `nearDeg_def`,
  `one_le_nearDeg`: the closed-angle neighborhood `{h | 9 / 10 < |⟨v_i, v_h⟩|}` (which includes
  `i` itself for unit vectors `v_i`) and its cardinality `nearDeg V i`.
* `integral_card_filter_pairProdUnif_eq`: linearity of expectation for the number of indices
  `j : Fin ℓ` satisfying a measurable predicate family `P j ω` under `pairProdUnif ℓ`.
* `prob_isBad_and_isClose_le`, `expected_isBad_and_isClose_le`: probability and expected-count
  bounds for bad close indices.
* `expected_isActivated_isHeavy_isClose_le`: expected-count bound for activated heavy close
  indices.
* `exists_isBad_nearDeg_le_of_isLight_isNearBad`: existence of a bad neighbor of bounded
  near-degree `≤ 3 * δ(m)^2` for every light near-bad index.
* `expected_isLight_isNearBad_prodUnif_le`, `expected_isLight_isNearBad_le`: expected-count bounds
  for light near-bad indices under `prodUnifMeasure (Fin ℓ)` and `pairProdUnif ℓ`.
* `expected_isLight_isNearBad_isClose_le`: expected-count bound for light near-bad close indices.

## Source correspondence

* Bad and close bound (`lem:prob-bad-close` in `main.tex`): `prob_isBad_and_isClose_le`,
  `expected_isBad_and_isClose_le`.
* Heavy activated close bound (`lem:num-heavy-in-F` in `main.tex`):
  `expected_isActivated_isHeavy_isClose_le`.
* Near-bad graph degree bound (`claim:light-bad-deg-bound` in `main.tex`): `nearNeighborhood`,
  `nearDeg`, `exists_isBad_nearDeg_le_of_isLight_isNearBad`.
* Light near-bad expected count (`lem:num-light-near-bad` in `main.tex`):
  `expected_isLight_isNearBad_prodUnif_le`, `expected_isLight_isNearBad_le`.
* Light near-bad close expected count (`lem:num-near-bad-light-in-F` in `main.tex`):
  `expected_isLight_isNearBad_isClose_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### Near-Bad Neighborhoods and Linearity of Expectation -/

section NeighborhoodAndExpectation

/-- The near-parallel neighborhood `{h : Fin ℓ | 9 / 10 < |⟨v_i, v_h⟩|}` of `i`, which includes
`i` itself whenever `‖v_i‖₂ = 1`. -/
noncomputable def nearNeighborhood {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ) (i : Fin ℓ) :
    Finset (Fin ℓ) :=
  Finset.univ.filter fun h : Fin ℓ ↦ (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V h r|

/-- Definitional unfolding of `nearNeighborhood`. -/
theorem nearNeighborhood_def {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ) (i : Fin ℓ) :
    nearNeighborhood V i =
      Finset.univ.filter fun h : Fin ℓ ↦ (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V h r| := rfl

/-- Membership characterization for `nearNeighborhood`. -/
@[simp, grind =] theorem mem_nearNeighborhood_iff {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ)
    (i h : Fin ℓ) :
    h ∈ nearNeighborhood V i ↔ (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V h r| := by
  rw [nearNeighborhood_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Symmetry of membership in `nearNeighborhood`. -/
theorem mem_nearNeighborhood_comm {ℓ m : ℕ} {V : Fin ℓ → Fin m → ℝ} {i j : Fin ℓ} :
    i ∈ nearNeighborhood V j ↔ j ∈ nearNeighborhood V i := by
  simp_rw [mem_nearNeighborhood_iff,
    show ∑ r : Fin m, V j r * V i r = ∑ r : Fin m, V i r * V j r from
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]

/-- Every index `i` with unit row vector belongs to its own `nearNeighborhood`. -/
theorem self_mem_nearNeighborhood {ℓ m : ℕ} {V : Fin ℓ → Fin m → ℝ} {i : Fin ℓ}
    (hi : ∑ r : Fin m, V i r ^ 2 = 1) : i ∈ nearNeighborhood V i := by
  rw [mem_nearNeighborhood_iff]
  have hsq : ∑ r : Fin m, V i r * V i r = 1 := by
    simpa only [sq] using hi
  rw [hsq, abs_one]
  norm_num

/-- Cardinality `|N(i)|` of the near-parallel neighborhood of `i`. -/
noncomputable def nearDeg {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ) (i : Fin ℓ) : ℕ :=
  (nearNeighborhood V i).card

/-- Definitional unfolding of `nearDeg`. -/
theorem nearDeg_def {ℓ m : ℕ} (V : Fin ℓ → Fin m → ℝ) (i : Fin ℓ) :
    nearDeg V i = (nearNeighborhood V i).card := rfl

/-- For any unit row vector `v_i`, `1 ≤ nearDeg V i`. -/
theorem one_le_nearDeg {ℓ m : ℕ} {V : Fin ℓ → Fin m → ℝ} {i : Fin ℓ}
    (hi : ∑ r : Fin m, V i r ^ 2 = 1) : 1 ≤ nearDeg V i := by
  rw [nearDeg_def]
  exact Finset.card_pos.mpr ⟨i, self_mem_nearNeighborhood hi⟩

private lemma integral_card_filter_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {ℓ : ℕ} (P : Fin ℓ → Ω → Prop) [∀ ω, DecidablePred fun j ↦ P j ω]
    (hP : ∀ j : Fin ℓ, MeasurableSet {ω | P j ω}) :
    ∫ ω, ((Finset.univ.filter fun j ↦ P j ω).card : ℝ) ∂μ =
      ∑ j : Fin ℓ, μ.real {ω | P j ω} := by
  have hsum_eq : ∀ ω : Ω, ((Finset.univ.filter fun j ↦ P j ω).card : ℝ) =
      ∑ j : Fin ℓ, {ω' : Ω | P j ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : P j ω <;> simp [hj]
  simp_rw [hsum_eq]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hP j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hP j)

/-- Linearity of expectation for the cardinality of `{j : Fin ℓ | P j ω}` under `pairProdUnif ℓ`. -/
theorem integral_card_filter_pairProdUnif_eq {ℓ : ℕ}
    (P : Fin ℓ → (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → Prop)
    [∀ ω, DecidablePred fun j ↦ P j ω]
    (hP : ∀ j : Fin ℓ, MeasurableSet {ω | P j ω}) :
    ∫ ω, ((Finset.univ.filter fun j ↦ P j ω).card : ℝ) ∂pairProdUnif ℓ =
      ∑ j : Fin ℓ, (pairProdUnif ℓ).real {ω | P j ω} :=
  integral_card_filter_eq (pairProdUnif ℓ) P hP

end NeighborhoodAndExpectation

/-! ### Private Measure Helpers -/

section Helpers

private lemma log_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < m))

private lemma pairProdUnif_real_le_integral {ℓ : ℕ}
    {S : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ))} (hS : MeasurableSet S)
    {g : (Fin ℓ → ℝ) → ℝ} (hg : Integrable g (prodUnifMeasure (Fin ℓ)))
    (hslice : ∀ α : Fin ℓ → ℝ,
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S} ≤ g α) :
    (pairProdUnif ℓ).real S ≤ ∫ α : Fin ℓ → ℝ, g α ∂prodUnifMeasure (Fin ℓ) := by
  have hS_int : Integrable (S.indicator (1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ))
      (pairProdUnif ℓ) := (integrable_const (1 : ℝ)).indicator hS
  have hslice_eq : ∀ α : Fin ℓ → ℝ,
      ∫ β : Fin ℓ → ℝ, S.indicator (1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ) (α, β)
        ∂prodUnifMeasure (Fin ℓ) =
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S} := fun α ↦ by
    have hmeas : MeasurableSet {β : Fin ℓ → ℝ | (α, β) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hind : ∀ β : Fin ℓ → ℝ,
        S.indicator (1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ) (α, β) =
          {β : Fin ℓ → ℝ | (α, β) ∈ S}.indicator (1 : (Fin ℓ → ℝ) → ℝ) β := fun β ↦ by
      by_cases hmem : (α, β) ∈ S <;> simp [hmem]
    rw [integral_congr_ae (ae_of_all _ hind), integral_indicator_one hmeas]
  have hint : Integrable
      (fun α : Fin ℓ → ℝ ↦ (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S})
      (prodUnifMeasure (Fin ℓ)) :=
    hS_int.integral_prod_left.congr (ae_of_all _ hslice_eq)
  rw [← integral_indicator_one hS, pairProdUnif_def, integral_prod _ hS_int]
  have heq : ∫ α : Fin ℓ → ℝ,
      ∫ β : Fin ℓ → ℝ, S.indicator (1 : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) → ℝ) (α, β)
        ∂prodUnifMeasure (Fin ℓ) ∂prodUnifMeasure (Fin ℓ) =
      ∫ α : Fin ℓ → ℝ, (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ S}
        ∂prodUnifMeasure (Fin ℓ) :=
    integral_congr_ae (ae_of_all _ hslice_eq)
  rw [heq]
  exact integral_mono hint hg hslice

end Helpers

/-! ### Bad Close and Heavy Activated Close Bounds -/

section BadAndHeavy

/-- Joint probability bound for bad and close indices:
`(pairProdUnif ℓ).real {ω | IsBad m V lam ω.1 j ∧ IsClose m V lam ω j} ≤`
`800 * log m / (ρ₀(m) * ρ₁(m))`. -/
theorem prob_isBad_and_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ) (j : Fin ℓ) :
    (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | IsBad m V lam ω.1 j ∧ IsClose m V lam ω j} ≤
      800 * Real.log m / (rho0 m * rho1 m) := by
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho0 : 0 < rho0 m := rho0_pos hm
  have hrho1 : 0 < rho1 m := rho1_pos hm
  let T : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :=
    {ω | IsBad m V lam ω.1 j ∧ IsClose m V lam ω j}
  have hT_meas : MeasurableSet T :=
    ((measurableSet_isBad m V lam j).preimage measurable_fst).inter
      (measurableSet_isClose m V lam j)
  let bound : ℝ := 20 * Real.sqrt (Real.log m) / rho1 m
  have hbound_nonneg : 0 ≤ bound := by positivity
  have hslice : ∀ α : Fin ℓ → ℝ,
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ T} ≤
        {α' : Fin ℓ → ℝ | IsBad m V lam α' j}.indicator (fun _ ↦ bound) α := fun α ↦ by
    by_cases hbad : IsBad m V lam α j
    · have hmem : α ∈ {α' : Fin ℓ → ℝ | IsBad m V lam α' j} := hbad
      rw [Set.indicator_of_mem hmem]
      let c : Fin ℓ → ℝ :=
        fun i ↦ rho1 m * (if IsBad m V lam α i then ∑ r : Fin m, V i r * V j r else 0)
      have hsum_eq : ∑ i : Fin ℓ, c i ^ 2 = rho1 m ^ 2 *
          ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [c]; split_ifs <;> ring
      have hterm_one :
          (if IsBad m V lam α j then (∑ r : Fin m, V j r * V j r) ^ 2 else 0) = 1 := by
        split_ifs
        simp_rw [← sq, hrow j, one_pow]
      have hsingle : (1 : ℝ) ≤
          ∑ i : Fin ℓ, if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 := by
        calc (1 : ℝ)
            = if IsBad m V lam α j then (∑ r : Fin m, V j r * V j r) ^ 2 else 0 := hterm_one.symm
          _ ≤ ∑ i : Fin ℓ,
              if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 :=
            Finset.single_le_sum (f := fun i ↦
              if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
      have hcsq : rho1 m ^ 2 ≤ ∑ i : Fin ℓ, c i ^ 2 := by
        rw [hsum_eq]; exact le_mul_of_one_le_right (sq_nonneg _) hsingle
      have hsum_pos : 0 < ∑ i : Fin ℓ, c i ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hrho1) hcsq
      have hsub : {β : Fin ℓ → ℝ | (α, β) ∈ T} ⊆
          {β : Fin ℓ → ℝ |
            |∑ i : Fin ℓ, c i * β i - (lam j - ∑ r : Fin m, X0 m V α r * V j r)| ≤
              5 * Real.sqrt (Real.log m)} := fun β hβ ↦ by
        have hclose : IsClose m V lam (α, β) j := hβ.2
        rw [isClose_iff, XVec_dot_eq] at hclose
        have hX1 : ∑ r : Fin m, X1 m V lam α β r * V j r = ∑ i : Fin ℓ, c i * β i := by
          rw [X1_dot_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [c]; split_ifs <;> ring
        have heq : ∑ i : Fin ℓ, c i * β i - (lam j - ∑ r : Fin m, X0 m V α r * V j r) =
            ∑ r : Fin m, X0 m V α r * V j r + ∑ r : Fin m, X1 m V lam α β r * V j r - lam j := by
          rw [← hX1]; ring
        rw [Set.mem_ofPred_eq, heq]; exact hclose
      have hlo := prodUnifMeasure_weighted_sum_abs_sub_le_le Finset.univ c hsum_pos
        (lam j - ∑ r : Fin m, X0 m V α r * V j r) (t := 5 * Real.sqrt (Real.log m)) (by positivity)
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hlo.trans ?_)
      have hsqrt_ge : rho1 m / 2 ≤ Real.sqrt ((∑ i : Fin ℓ, c i ^ 2) / 3) := by
        rw [show rho1 m / 2 = Real.sqrt (rho1 m ^ 2 / 4) by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hrho1.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      calc 2 * (5 * Real.sqrt (Real.log m)) / Real.sqrt ((∑ i : Fin ℓ, c i ^ 2) / 3)
          ≤ 2 * (5 * Real.sqrt (Real.log m)) / (rho1 m / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
        _ = bound := by dsimp [bound]; ring
    · have hempty : {β : Fin ℓ → ℝ | (α, β) ∈ T} = ∅ := by
        ext β; simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hbad hmem.1
      rw [hempty, measureReal_empty]
      exact Set.indicator_apply_nonneg fun _ ↦ hbound_nonneg
  have hbad_prob : (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsBad m V lam α j} ≤
      40 * Real.sqrt (Real.log m) / rho0 m := by
    have h1 := prob_isBad_le hm hrow lam j
    have hsqrtS : 1 ≤ Real.sqrt (SVal V j) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_SVal (hrow j))
    have hden : rho0 m ≤ rho0 m * Real.sqrt (SVal V j) := le_mul_of_one_le_right hrho0.le hsqrtS
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) hrho0 hden)
  calc (pairProdUnif ℓ).real T
      ≤ ∫ α : Fin ℓ → ℝ,
          {α' : Fin ℓ → ℝ | IsBad m V lam α' j}.indicator (fun _ ↦ bound) α
          ∂prodUnifMeasure (Fin ℓ) :=
        pairProdUnif_real_le_integral hT_meas
          ((integrable_const bound).indicator (measurableSet_isBad m V lam j)) hslice
    _ = (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsBad m V lam α j} * bound := by
        rw [integral_indicator (measurableSet_isBad m V lam j), setIntegral_const, smul_eq_mul]
    _ ≤ (40 * Real.sqrt (Real.log m) / rho0 m) * bound :=
        mul_le_mul_of_nonneg_right hbad_prob hbound_nonneg
    _ = 800 * Real.log m / (rho0 m * rho1 m) := by
        dsimp [bound]
        rw [show (40 * Real.sqrt (Real.log m) / rho0 m) *
              (20 * Real.sqrt (Real.log m) / rho1 m) =
            800 * (Real.sqrt (Real.log m)) ^ 2 / (rho0 m * rho1 m) by ring,
          Real.sq_sqrt hlog_pos.le]

/-- Expected number of bad and close indices under `pairProdUnif ℓ`:
`𝔼[|{j | IsBad m V lam ω.1 j ∧ IsClose m V lam ω j}|] ≤ 800 * ℓ * log m / (ρ₀(m) * ρ₁(m))`. -/
theorem expected_isBad_and_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    [∀ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
      DecidablePred fun j ↦ IsBad m V lam ω.1 j ∧ IsClose m V lam ω j] :
    ∫ ω, ((Finset.univ.filter fun j ↦ IsBad m V lam ω.1 j ∧ IsClose m V lam ω j).card : ℝ)
        ∂pairProdUnif ℓ ≤
      800 * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m) := by
  have hmeas : ∀ j : Fin ℓ, MeasurableSet
      {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | IsBad m V lam ω.1 j ∧ IsClose m V lam ω j} :=
    fun j ↦ ((measurableSet_isBad m V lam j).preimage measurable_fst).inter
      (measurableSet_isClose m V lam j)
  rw [integral_card_filter_pairProdUnif_eq
    (fun j ω ↦ IsBad m V lam ω.1 j ∧ IsClose m V lam ω j) hmeas]
  calc ∑ j : Fin ℓ, (pairProdUnif ℓ).real
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | IsBad m V lam ω.1 j ∧ IsClose m V lam ω j}
      ≤ ∑ _j : Fin ℓ, 800 * Real.log m / (rho0 m * rho1 m) :=
        Finset.sum_le_sum fun j _ ↦ prob_isBad_and_isClose_le hm hrow lam j
    _ = 800 * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Expected number of activated, heavy, and close indices under `pairProdUnif ℓ`:
`𝔼[|{j | IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j}|] ≤`
`1600 * ℓ * (log m)^2 / (ρ₀(m) * δ(m))`. -/
theorem expected_isActivated_isHeavy_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : m₀ConstructX ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1)
    (lam : Fin ℓ → ℝ)
    [∀ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
      DecidablePred fun j ↦ IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j] :
    ∫ ω, ((Finset.univ.filter fun j ↦
          IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j).card : ℝ)
        ∂pairProdUnif ℓ ≤
      1600 * (ℓ : ℝ) * (Real.log m) ^ 2 / (rho0 m * deltaParam m) := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [m₀ConstructX_def]) hm
  have hrho0 : 0 < rho0 m := rho0_pos hm2
  have hdelta : 0 < deltaParam m := deltaParam_pos hm2
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm2
  have hmeas : ∀ j : Fin ℓ, MeasurableSet
      {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
        IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j} := fun j ↦
    ((measurableSet_isActivated m V lam j).preimage measurable_fst).inter
      ((MeasurableSet.const (IsHeavy m V j)).inter (measurableSet_isClose m V lam j))
  rw [integral_card_filter_pairProdUnif_eq
    (fun j ω ↦ IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j) hmeas]
  have hterm : ∀ j : Fin ℓ, (pairProdUnif ℓ).real
      {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
        IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j} ≤
      1600 * (Real.log m) ^ 2 / (rho0 m * deltaParam m) := fun j ↦ by
    by_cases hh : IsHeavy m V j
    · have hsub :
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j} ⊆
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j} :=
        fun _ hω ↦ ⟨hω.1, hω.2.2⟩
      have hact := prob_activated_and_close_le hm hrow lam j
      have hsqrt_le : deltaParam m ≤ Real.sqrt (SVal V j) := by
        rw [← Real.sqrt_sq hdelta.le]
        exact Real.sqrt_le_sqrt (isHeavy_iff m V j |>.mp hh)
      have hden : rho0 m * deltaParam m ≤ rho0 m * Real.sqrt (SVal V j) :=
        mul_le_mul_of_nonneg_left hsqrt_le hrho0.le
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (hact.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden))
    · have hempty :
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hh hmem.2.1
      rw [hempty, measureReal_empty]; positivity
  calc ∑ j : Fin ℓ, (pairProdUnif ℓ).real
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            IsActivated m V lam ω.1 j ∧ IsHeavy m V j ∧ IsClose m V lam ω j}
      ≤ ∑ _j : Fin ℓ, 1600 * (Real.log m) ^ 2 / (rho0 m * deltaParam m) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 1600 * (ℓ : ℝ) * (Real.log m) ^ 2 / (rho0 m * deltaParam m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end BadAndHeavy

/-! ### Light and Near-Bad Bounds -/

section LightAndNearBad

/-- For every light and near-bad index `j`, there exists a bad neighbor `i ∈ nearNeighborhood V j`
with `nearDeg V i ≤ 3 * δ(m)^2`. -/
theorem exists_isBad_nearDeg_le_of_isLight_isNearBad {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) {lam α : Fin ℓ → ℝ} {j : Fin ℓ}
    (hlight : IsLight m V j) (hnb : IsNearBad m V lam α j) :
    ∃ i ∈ nearNeighborhood V j, IsBad m V lam α i ∧ (nearDeg V i : ℝ) ≤ 3 * deltaParam m ^ 2 := by
  obtain ⟨i, hi_bad, hij_dot⟩ := (isNearBad_iff m V lam α j).mp hnb
  have hij_mem : i ∈ nearNeighborhood V j := by
    rw [mem_nearNeighborhood_iff]
    simpa only [show ∑ r : Fin m, V j r * V i r = ∑ r : Fin m, V i r * V j r from
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _] using hij_dot
  refine ⟨i, hij_mem, hi_bad, ?_⟩
  have hterm_ge : ∀ h ∈ nearNeighborhood V i, (9 / 25 : ℝ) ≤ (∑ r : Fin m, V j r * V h r) ^ 2 := by
    intro h hh_mem
    have hih_dot : (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V h r| :=
      (mem_nearNeighborhood_iff V i h).mp hh_mem
    let s₁ : ℝ := if 0 ≤ ∑ r : Fin m, V i r * V j r then 1 else -1
    let s₂ : ℝ := if 0 ≤ ∑ r : Fin m, V i r * V h r then 1 else -1
    have hs₁_sq : s₁ ^ 2 = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₂_sq : s₂ ^ 2 = 1 := by dsimp [s₂]; split_ifs <;> norm_num
    have hs₁_abs : s₁ * ∑ r : Fin m, V i r * V j r = |∑ r : Fin m, V i r * V j r| := by
      dsimp [s₁]; split_ifs with hnonneg
      · rw [one_mul, abs_of_nonneg hnonneg]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hnonneg)]
    have hs₂_abs : s₂ * ∑ r : Fin m, V i r * V h r = |∑ r : Fin m, V i r * V h r| := by
      dsimp [s₂]; split_ifs with hnonneg
      · rw [one_mul, abs_of_nonneg hnonneg]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hnonneg)]
    have hd₁ : ∑ r : Fin m, (s₁ * V j r - V i r) ^ 2 ≤ 1 / 5 := by
      have hexp : ∑ r : Fin m, (s₁ * V j r - V i r) ^ 2 =
          s₁ ^ 2 * ∑ r : Fin m, V j r ^ 2 - 2 * (s₁ * ∑ r : Fin m, V i r * V j r) +
            ∑ r : Fin m, V i r ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
      rw [hexp, hs₁_sq, hrow j, hrow i, hs₁_abs]; linarith
    have hd₂ : ∑ r : Fin m, (V i r - s₂ * V h r) ^ 2 ≤ 1 / 5 := by
      have hexp : ∑ r : Fin m, (V i r - s₂ * V h r) ^ 2 =
          ∑ r : Fin m, V i r ^ 2 - 2 * (s₂ * ∑ r : Fin m, V i r * V h r) +
            s₂ ^ 2 * ∑ r : Fin m, V h r ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
      rw [hexp, hs₂_sq, hrow i, hrow h, hs₂_abs]; linarith
    have hd_jh : ∑ r : Fin m, (s₁ * V j r - s₂ * V h r) ^ 2 ≤ 4 / 5 := by
      calc ∑ r : Fin m, (s₁ * V j r - s₂ * V h r) ^ 2
          ≤ ∑ r : Fin m, (2 * (s₁ * V j r - V i r) ^ 2 + 2 * (V i r - s₂ * V h r) ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ by nlinarith [sq_nonneg ((s₁ * V j r - V i r) -
              (V i r - s₂ * V h r))]
        _ = 2 * ∑ r : Fin m, (s₁ * V j r - V i r) ^ 2 +
              2 * ∑ r : Fin m, (V i r - s₂ * V h r) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (1 / 5) + 2 * (1 / 5) := by linarith
        _ = 4 / 5 := by norm_num
    have hexp_jh : ∑ r : Fin m, (s₁ * V j r - s₂ * V h r) ^ 2 =
        s₁ ^ 2 * ∑ r : Fin m, V j r ^ 2 - 2 * (s₁ * s₂ * ∑ r : Fin m, V j r * V h r) +
          s₂ ^ 2 * ∑ r : Fin m, V h r ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    rw [hexp_jh, hs₁_sq, hs₂_sq, hrow j, hrow h] at hd_jh
    have hge_lin : (3 / 5 : ℝ) ≤ s₁ * s₂ * ∑ r : Fin m, V j r * V h r := by linarith
    have hsq_eq : (s₁ * s₂ * ∑ r : Fin m, V j r * V h r) ^ 2 =
        (∑ r : Fin m, V j r * V h r) ^ 2 := by
      calc (s₁ * s₂ * ∑ r : Fin m, V j r * V h r) ^ 2
          = s₁ ^ 2 * s₂ ^ 2 * (∑ r : Fin m, V j r * V h r) ^ 2 := by ring
        _ = (∑ r : Fin m, V j r * V h r) ^ 2 := by rw [hs₁_sq, hs₂_sq]; ring
    calc (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 := by norm_num
      _ ≤ (s₁ * s₂ * ∑ r : Fin m, V j r * V h r) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hge_lin 2
      _ = (∑ r : Fin m, V j r * V h r) ^ 2 := hsq_eq
  have hdeg_mul : (9 / 25 : ℝ) * (nearDeg V i : ℝ) < deltaParam m ^ 2 := by
    calc (9 / 25 : ℝ) * (nearDeg V i : ℝ)
        = ∑ _h ∈ nearNeighborhood V i, (9 / 25 : ℝ) := by
          rw [nearDeg_def, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ nearNeighborhood V i, (∑ r : Fin m, V j r * V h r) ^ 2 :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ h : Fin ℓ, (∑ r : Fin m, V j r * V h r) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = SVal V j := (SVal_def V j).symm
      _ < deltaParam m ^ 2 := (isLight_iff m V j).mp hlight
  nlinarith [sq_nonneg (deltaParam m)]

/-- Expected number of light and near-bad indices under `prodUnifMeasure (Fin ℓ)`:
`𝔼[|{j | IsLight m V j ∧ IsNearBad m V lam α j}|] ≤ 100 * δ(m) * ℓ * √(log m) / ρ₀(m)`. -/
theorem expected_isLight_isNearBad_prodUnif_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : 2 ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    [∀ α : Fin ℓ → ℝ, DecidablePred fun j ↦ IsLight m V j ∧ IsNearBad m V lam α j] :
    ∫ α, ((Finset.univ.filter fun j ↦ IsLight m V j ∧ IsNearBad m V lam α j).card : ℝ)
        ∂prodUnifMeasure (Fin ℓ) ≤
      100 * deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m := by
  classical
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho0 : 0 < rho0 m := rho0_pos hm
  have hdelta : 0 < deltaParam m := deltaParam_pos hm
  let F₀ : Finset (Fin ℓ) :=
    Finset.univ.filter fun i : Fin ℓ ↦ (nearDeg V i : ℝ) ≤ 3 * deltaParam m ^ 2
  have hcard_le : ∀ α : Fin ℓ → ℝ,
      ((Finset.univ.filter fun j ↦ IsLight m V j ∧ IsNearBad m V lam α j).card : ℝ) ≤
        ∑ i ∈ F₀, {α' : Fin ℓ → ℝ | IsBad m V lam α' i}.indicator
          (fun _ ↦ (nearDeg V i : ℝ)) α := fun α ↦ by
    let L := Finset.univ.filter fun j : Fin ℓ ↦ IsLight m V j ∧ IsNearBad m V lam α j
    let B := F₀.filter fun i : Fin ℓ ↦ IsBad m V lam α i
    have hL_sub : L ⊆ B.biUnion (nearNeighborhood V) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨i, hij, hi_bad, hdeg_le⟩ :=
        exists_isBad_nearDeg_le_of_isLight_isNearBad hrow hj.2.1 hj.2.2
      refine Finset.mem_biUnion.mpr ⟨i, ?_, mem_nearNeighborhood_comm.mp hij⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdeg_le⟩, hi_bad⟩
    have hcard_nat : L.card ≤ ∑ i ∈ B, nearDeg V i :=
      (Finset.card_le_card hL_sub).trans (Finset.card_biUnion_le.trans_eq
        (Finset.sum_congr rfl fun i _ ↦ (nearDeg_def V i).symm))
    have hcast : (L.card : ℝ) ≤ ∑ i ∈ B, (nearDeg V i : ℝ) := by exact_mod_cast hcard_nat
    refine hcast.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hbad : IsBad m V lam α i
    · have hmem : α ∈ {α' : Fin ℓ → ℝ | IsBad m V lam α' i} := hbad
      simp only [hbad, ite_true, Set.indicator_of_mem hmem]
    · have hnmem : α ∉ {α' : Fin ℓ → ℝ | IsBad m V lam α' i} := hbad
      simp only [hbad, ite_false, Set.indicator_of_notMem hnmem]
  have hmeas_L : ∀ j : Fin ℓ, MeasurableSet
      {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} :=
    fun j ↦ (MeasurableSet.const (IsLight m V j)).inter (measurableSet_isNearBad m V lam j)
  have hint_lhs : Integrable
      (fun α : Fin ℓ → ℝ ↦
        ((Finset.univ.filter fun j ↦ IsLight m V j ∧ IsNearBad m V lam α j).card : ℝ))
      (prodUnifMeasure (Fin ℓ)) := by
    have hsum_eq : (fun α : Fin ℓ → ℝ ↦
        ((Finset.univ.filter fun j ↦ IsLight m V j ∧ IsNearBad m V lam α j).card : ℝ)) =
        fun α ↦ ∑ j : Fin ℓ,
          {α' : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α' j}.indicator
            (fun _ ↦ (1 : ℝ)) α := by
      ext α; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> norm_num
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hmeas_L j)
  have hint_rhs : Integrable
      (fun α : Fin ℓ → ℝ ↦ ∑ i ∈ F₀,
        {α' : Fin ℓ → ℝ | IsBad m V lam α' i}.indicator (fun _ ↦ (nearDeg V i : ℝ)) α)
      (prodUnifMeasure (Fin ℓ)) :=
    integrable_finsetSum F₀ fun i _ ↦
      (integrable_const (nearDeg V i : ℝ)).indicator (measurableSet_isBad m V lam i)
  have hterm : ∀ i ∈ F₀,
      (nearDeg V i : ℝ) * (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsBad m V lam α i} ≤
        (40 * Real.sqrt (Real.log m) / rho0 m) * (Real.sqrt 6 * deltaParam m) := by
    intro i hi
    have hdeg_le : (nearDeg V i : ℝ) ≤ 3 * deltaParam m ^ 2 := (Finset.mem_filter.mp hi).2
    have hdeg_ge : (1 : ℝ) ≤ (nearDeg V i : ℝ) := by
      exact_mod_cast one_le_nearDeg (hrow i)
    have hdeg_pos : 0 < (nearDeg V i : ℝ) := by linarith
    have hSi_ge : (nearDeg V i : ℝ) / 2 ≤ SVal V i := by
      calc (nearDeg V i : ℝ) / 2
          ≤ (81 / 100 : ℝ) * (nearDeg V i : ℝ) := by linarith
        _ = ∑ _j ∈ nearNeighborhood V i, (9 / 10 : ℝ) ^ 2 := by
            rw [nearDeg_def, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ j ∈ nearNeighborhood V i, (∑ r : Fin m, V i r * V j r) ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ by
              have hgt : (9 / 10 : ℝ) < |∑ r : Fin m, V i r * V j r| :=
                (mem_nearNeighborhood_iff V i j).mp hj
              rw [← sq_abs (∑ r : Fin m, V i r * V j r)]
              exact pow_le_pow_left₀ (by norm_num) hgt.le 2
        _ ≤ ∑ j : Fin ℓ, (∑ r : Fin m, V i r * V j r) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = SVal V i := (SVal_def V i).symm
    have hsqrt_Si : Real.sqrt ((nearDeg V i : ℝ) / 2) ≤ Real.sqrt (SVal V i) :=
      Real.sqrt_le_sqrt hSi_ge
    have hbad := prob_isBad_le hm hrow lam i
    have hstep : (nearDeg V i : ℝ) *
        (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsBad m V lam α i} ≤
        (nearDeg V i : ℝ) *
          (40 * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt ((nearDeg V i : ℝ) / 2))) := by
      refine mul_le_mul_of_nonneg_left (hbad.trans ?_) hdeg_pos.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrt_Si hrho0.le)
    have hsqrt_id : (nearDeg V i : ℝ) =
        Real.sqrt (2 * (nearDeg V i : ℝ)) * Real.sqrt ((nearDeg V i : ℝ) / 2) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * (nearDeg V i : ℝ) * ((nearDeg V i : ℝ) / 2) = (nearDeg V i : ℝ) ^ 2 by ring,
        Real.sqrt_sq hdeg_pos.le]
    have hhalf_pos : 0 < Real.sqrt ((nearDeg V i : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    have heq_prod : (nearDeg V i : ℝ) *
        (40 * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt ((nearDeg V i : ℝ) / 2))) =
        (40 * Real.sqrt (Real.log m) / rho0 m) * Real.sqrt (2 * (nearDeg V i : ℝ)) := by
      conv_lhs => arg 1; rw [hsqrt_id]
      have hne : Real.sqrt ((nearDeg V i : ℝ) / 2) ≠ 0 := hhalf_pos.ne'
      field_simp
    have hsqrt_deg : Real.sqrt (2 * (nearDeg V i : ℝ)) ≤ Real.sqrt 6 * deltaParam m := by
      calc Real.sqrt (2 * (nearDeg V i : ℝ))
          ≤ Real.sqrt (6 * deltaParam m ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 6 * deltaParam m := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hdelta.le]
    refine hstep.trans (heq_prod.le.trans ?_)
    exact mul_le_mul_of_nonneg_left hsqrt_deg (by positivity)
  have h40sqrt6 : 40 * Real.sqrt 6 ≤ 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100),
      show (40 : ℝ) * Real.sqrt 6 = Real.sqrt (40 ^ 2 * 6) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc ∫ α, ((Finset.univ.filter fun j ↦ IsLight m V j ∧ IsNearBad m V lam α j).card : ℝ)
          ∂prodUnifMeasure (Fin ℓ)
      ≤ ∫ α, (∑ i ∈ F₀,
          {α' : Fin ℓ → ℝ | IsBad m V lam α' i}.indicator (fun _ ↦ (nearDeg V i : ℝ)) α)
          ∂prodUnifMeasure (Fin ℓ) := integral_mono hint_lhs hint_rhs hcard_le
    _ = ∑ i ∈ F₀, (nearDeg V i : ℝ) *
          (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsBad m V lam α i} := by
        rw [integral_finsetSum _ fun i _ ↦
          (integrable_const (nearDeg V i : ℝ)).indicator (measurableSet_isBad m V lam i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_indicator (measurableSet_isBad m V lam i), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∑ _i ∈ F₀, (40 * Real.sqrt (Real.log m) / rho0 m) * (Real.sqrt 6 * deltaParam m) :=
        Finset.sum_le_sum hterm
    _ = (F₀.card : ℝ) *
          ((40 * Real.sqrt (Real.log m) / rho0 m) * (Real.sqrt 6 * deltaParam m)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ℓ : ℝ) *
          ((40 * Real.sqrt (Real.log m) / rho0 m) * (Real.sqrt 6 * deltaParam m)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ F₀).trans_eq (Fintype.card_fin ℓ)
    _ = (40 * Real.sqrt 6) * (deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m) := by ring
    _ ≤ 100 * (deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m) :=
        mul_le_mul_of_nonneg_right h40sqrt6 (by positivity)
    _ = 100 * deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m := by ring

/-- Expected number of light and near-bad indices under `pairProdUnif ℓ`:
`𝔼[|{j | IsLight m V j ∧ IsNearBad m V lam ω.1 j}|] ≤ 100 * δ(m) * ℓ * √(log m) / ρ₀(m)`. -/
theorem expected_isLight_isNearBad_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : 2 ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    [∀ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
      DecidablePred fun j ↦ IsLight m V j ∧ IsNearBad m V lam ω.1 j] :
    ∫ ω, ((Finset.univ.filter fun j ↦ IsLight m V j ∧ IsNearBad m V lam ω.1 j).card : ℝ)
        ∂pairProdUnif ℓ ≤
      100 * deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m := by
  classical
  have hmeas_omega : ∀ j : Fin ℓ, MeasurableSet
      {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | IsLight m V j ∧ IsNearBad m V lam ω.1 j} := fun j ↦
    (MeasurableSet.const (IsLight m V j)).inter
      ((measurableSet_isNearBad m V lam j).preimage measurable_fst)
  have hmeas_alpha : ∀ j : Fin ℓ, MeasurableSet
      {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} :=
    fun j ↦ (MeasurableSet.const (IsLight m V j)).inter (measurableSet_isNearBad m V lam j)
  have hm_eq : ∀ j : Fin ℓ,
      (pairProdUnif ℓ).real
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | IsLight m V j ∧ IsNearBad m V lam ω.1 j} =
        (prodUnifMeasure (Fin ℓ)).real
          {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} := fun j ↦ by
    have hpre :
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | IsLight m V j ∧ IsNearBad m V lam ω.1 j} =
          {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} ×ˢ Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [hpre, pairProdUnif_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  rw [integral_card_filter_pairProdUnif_eq
    (fun j ω ↦ IsLight m V j ∧ IsNearBad m V lam ω.1 j) hmeas_omega]
  simp_rw [hm_eq]
  rw [← integral_card_filter_eq (prodUnifMeasure (Fin ℓ))
    (fun j α ↦ IsLight m V j ∧ IsNearBad m V lam α j) hmeas_alpha]
  exact expected_isLight_isNearBad_prodUnif_le hm hrow lam

private lemma measurableSet_isLight_isNearBad_isClose (m ℓ : ℕ) (V : Fin ℓ → Fin m → ℝ)
    (lam : Fin ℓ → ℝ) (j : Fin ℓ) :
    MeasurableSet {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
      IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} := by
  have heq : {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
        IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} =
      {ω | IsLight m V j} ∩
        (Prod.fst ⁻¹' {α | IsNearBad m V lam α j} ∩ {ω | IsClose m V lam ω j}) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [heq]
  exact (MeasurableSet.const _).inter
    (((measurableSet_isNearBad m V lam j).preimage measurable_fst).inter
      (measurableSet_isClose m V lam j))

private lemma prob_isLight_isNearBad_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : 2 ≤ m) (lam : Fin ℓ → ℝ) (j : Fin ℓ) :
    (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
          IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} ≤
      (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} *
        (20 * Real.sqrt (Real.log m) / rho1 m) := by
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho1 : 0 < rho1 m := rho1_pos hm
  let T : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :=
    {ω | IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j}
  have hT_meas : MeasurableSet T := measurableSet_isLight_isNearBad_isClose m ℓ V lam j
  let bound : ℝ := 20 * Real.sqrt (Real.log m) / rho1 m
  have hbound_nonneg : 0 ≤ bound := by positivity
  have hslice : ∀ α : Fin ℓ → ℝ,
      (prodUnifMeasure (Fin ℓ)).real {β : Fin ℓ → ℝ | (α, β) ∈ T} ≤
        {α' : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α' j}.indicator
          (fun _ ↦ bound) α := fun α ↦ by
    by_cases hcond : IsLight m V j ∧ IsNearBad m V lam α j
    · have hmem : α ∈ {α' : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α' j} := hcond
      rw [Set.indicator_of_mem hmem]
      obtain ⟨i, hi_bad, hij_dot⟩ := (isNearBad_iff m V lam α j).mp hcond.2
      let c : Fin ℓ → ℝ :=
        fun k ↦ rho1 m * (if IsBad m V lam α k then ∑ r : Fin m, V k r * V j r else 0)
      have hsum_eq : ∑ k : Fin ℓ, c k ^ 2 = rho1 m ^ 2 *
          ∑ k : Fin ℓ, if IsBad m V lam α k then (∑ r : Fin m, V k r * V j r) ^ 2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [c]; split_ifs <;> ring
      have hterm_ge : (81 / 100 : ℝ) ≤
          if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0 := by
        split_ifs
        rw [← sq_abs]
        calc (81 / 100 : ℝ) = (9 / 10 : ℝ) ^ 2 := by norm_num
          _ ≤ |∑ r : Fin m, V i r * V j r| ^ 2 := pow_le_pow_left₀ (by norm_num) hij_dot.le 2
      have hsingle : (81 / 100 : ℝ) ≤
          ∑ k : Fin ℓ, if IsBad m V lam α k then (∑ r : Fin m, V k r * V j r) ^ 2 else 0 :=
        hterm_ge.trans (Finset.single_le_sum (f := fun k ↦
          if IsBad m V lam α k then (∑ r : Fin m, V k r * V j r) ^ 2 else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i))
      have hcsq : (81 / 100 : ℝ) * rho1 m ^ 2 ≤ ∑ k : Fin ℓ, c k ^ 2 := by
        rw [hsum_eq]; nlinarith [sq_nonneg (rho1 m)]
      have hsum_pos : 0 < ∑ k : Fin ℓ, c k ^ 2 := by nlinarith [sq_pos_of_pos hrho1]
      have hsub : {β : Fin ℓ → ℝ | (α, β) ∈ T} ⊆
          {β : Fin ℓ → ℝ |
            |∑ k : Fin ℓ, c k * β k - (lam j - ∑ r : Fin m, X0 m V α r * V j r)| ≤
              5 * Real.sqrt (Real.log m)} := fun β hβ ↦ by
        have hclose : IsClose m V lam (α, β) j := hβ.2.2
        rw [isClose_iff, XVec_dot_eq] at hclose
        have hX1 : ∑ r : Fin m, X1 m V lam α β r * V j r = ∑ k : Fin ℓ, c k * β k := by
          rw [X1_dot_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [c]; split_ifs <;> ring
        have heq : ∑ k : Fin ℓ, c k * β k - (lam j - ∑ r : Fin m, X0 m V α r * V j r) =
            ∑ r : Fin m, X0 m V α r * V j r + ∑ r : Fin m, X1 m V lam α β r * V j r - lam j := by
          rw [← hX1]; ring
        rw [Set.mem_ofPred_eq, heq]; exact hclose
      have hlo := prodUnifMeasure_weighted_sum_abs_sub_le_le Finset.univ c hsum_pos
        (lam j - ∑ r : Fin m, X0 m V α r * V j r) (t := 5 * Real.sqrt (Real.log m)) (by positivity)
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hlo.trans ?_)
      have hsqrt_ge : rho1 m / 2 ≤ Real.sqrt ((∑ k : Fin ℓ, c k ^ 2) / 3) := by
        rw [show rho1 m / 2 = Real.sqrt (rho1 m ^ 2 / 4) by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hrho1.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      calc 2 * (5 * Real.sqrt (Real.log m)) / Real.sqrt ((∑ k : Fin ℓ, c k ^ 2) / 3)
          ≤ 2 * (5 * Real.sqrt (Real.log m)) / (rho1 m / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
        _ = bound := by dsimp [bound]; ring
    · have hempty : {β : Fin ℓ → ℝ | (α, β) ∈ T} = ∅ := by
        ext β; simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hcond ⟨hmem.1, hmem.2.1⟩
      rw [hempty, measureReal_empty]
      exact Set.indicator_apply_nonneg fun _ ↦ hbound_nonneg
  have hmeas_cond : MeasurableSet {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} :=
    (MeasurableSet.const (IsLight m V j)).inter (measurableSet_isNearBad m V lam j)
  calc (pairProdUnif ℓ).real T
      ≤ ∫ α : Fin ℓ → ℝ,
          {α' : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α' j}.indicator
            (fun _ ↦ bound) α ∂prodUnifMeasure (Fin ℓ) :=
        pairProdUnif_real_le_integral hT_meas ((integrable_const bound).indicator hmeas_cond) hslice
    _ = (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} *
          bound := by
        rw [integral_indicator hmeas_cond, setIntegral_const, smul_eq_mul]

/-- Expected number of light, near-bad, and close indices under `pairProdUnif ℓ`:
`𝔼[|{j | IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j}|] ≤`
`2000 * δ(m) * ℓ * log m / (ρ₀(m) * ρ₁(m))`. -/
theorem expected_isLight_isNearBad_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : 2 ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    [∀ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
      DecidablePred fun j ↦ IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j] :
    ∫ ω, ((Finset.univ.filter fun j ↦
          IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j).card : ℝ)
        ∂pairProdUnif ℓ ≤
      2000 * deltaParam m * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m) := by
  classical
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho1 : 0 < rho1 m := rho1_pos hm
  have hmeas_lhs : ∀ j : Fin ℓ, MeasurableSet
      {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
        IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} :=
    measurableSet_isLight_isNearBad_isClose m ℓ V lam
  have hmeas_nb : ∀ j : Fin ℓ, MeasurableSet
      {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} :=
    fun j ↦ (MeasurableSet.const (IsLight m V j)).inter (measurableSet_isNearBad m V lam j)
  rw [integral_card_filter_pairProdUnif_eq
    (fun j ω ↦ IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j) hmeas_lhs]
  have hsum_nb : ∑ j : Fin ℓ,
      (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} ≤
      100 * deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m := by
    rw [← integral_card_filter_eq (prodUnifMeasure (Fin ℓ))
      (fun j α ↦ IsLight m V j ∧ IsNearBad m V lam α j) hmeas_nb]
    exact expected_isLight_isNearBad_prodUnif_le hm hrow lam
  calc ∑ j : Fin ℓ, (pairProdUnif ℓ).real
          {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
            IsLight m V j ∧ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j}
      ≤ ∑ j : Fin ℓ, (prodUnifMeasure (Fin ℓ)).real
            {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j} *
            (20 * Real.sqrt (Real.log m) / rho1 m) :=
        Finset.sum_le_sum fun j _ ↦ prob_isLight_isNearBad_isClose_le hm lam j
    _ = (∑ j : Fin ℓ, (prodUnifMeasure (Fin ℓ)).real
            {α : Fin ℓ → ℝ | IsLight m V j ∧ IsNearBad m V lam α j}) *
          (20 * Real.sqrt (Real.log m) / rho1 m) := (Finset.sum_mul _ _ _).symm
    _ ≤ (100 * deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m) *
          (20 * Real.sqrt (Real.log m) / rho1 m) :=
        mul_le_mul_of_nonneg_right hsum_nb (by positivity)
    _ = 2000 * deltaParam m * (ℓ : ℝ) * Real.log m / (rho0 m * rho1 m) := by
        rw [show (100 * deltaParam m * (ℓ : ℝ) * Real.sqrt (Real.log m) / rho0 m) *
              (20 * Real.sqrt (Real.log m) / rho1 m) =
            2000 * deltaParam m * (ℓ : ℝ) * (Real.sqrt (Real.log m)) ^ 2 /
              (rho0 m * rho1 m) by ring,
          Real.sq_sqrt hlog_pos.le]

end LightAndNearBad

end Papers.arxiv_2510_16592

end

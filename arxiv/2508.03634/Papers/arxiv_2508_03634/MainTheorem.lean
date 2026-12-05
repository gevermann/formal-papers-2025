module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Teng Liu, Aleksa Milojević,
   Benny Sudakov, "Cyclic Subsets of Tournaments", arXiv:2508.03634,
   https://arxiv.org/abs/2508.03634v1, DOI: https://doi.org/10.1002/rsa.70056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Digraph.TournamentSemidegree
public import Mathlib.Probability.Distributions.SetBernoulli

import Papers.arxiv_2508_03634.BidenseCase
import Papers.arxiv_2508_03634.DegreeConcentration
import Papers.arxiv_2508_03634.GoodPartition

/-!
# Cyclic Subsets of Tournaments: Main Hamiltonicity Theorems (`arXiv:2508.03634`)

This module completes the proof of the main `p`-biased and uniform (`p = 1 / 2`) random induced
subtournament Hamiltonicity theorems of Hunter, Liu, Milojević, and Sudakov, *Cyclic subsets of
tournaments* (`arXiv:2508.03634`):

1. **Minimal-`|X₀|` good-partition analysis and connector counting**:
   selecting an `ε`-good partition `(A₀, B₀, X₀)` minimizing `|X₀|`, moving high-backward-degree
   vertices into `X` when `T` has at most `t` `k`-connectors, bounding outdegrees from `C_A \ C_B`
   into `A` below `|V| / 6` via both failure branches of `IsEpsGoodPartition` on
   `(insert v A₀, B₀, X₀.erase v)` (and symmetrically on `T.reverse`), and applying König's
   bipartite matching bound together with integer rounding to force `4 * δ^0(T) - |V| + 2 ≤ 3 * s`.
2. **`p`-biased Hamiltonicity (`p ∈ (0, 1)`, `t ≥ 1`)**:
   quantitative `∀ σ > 0, ∃ N : ℕ` forms
   (`IsTournament.eventually_setBernoulli_isHamiltonian` and
   `IsTournament.eventually_setBernoulli_isHamiltonian_of_modEq_one`), explicit `o(1)`
   error-sequence forms (`IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian`,
   `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_of_modEq_one`, and the
   combined single-sequence theorem
   `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_and_modEq_one`), and the
   integer-exponent formulation
   `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_int`.
3. **Uniformly random cyclic subsets (`p = 1 / 2`)**:
   quantitative and `o(1)` `setBer(Set.univ, 1 / 2)` forms
   (`IsTournament.eventually_setBernoulli_half_isHamiltonian`,
   `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian`) and the uniform
   subset-counting fraction bound
   `IsTournament.exists_tendsto_zero_ncard_isHamiltonian_div_two_pow`.
4. **Intended-domain `[Nontrivial]` non-vacuity witness**:
   `exists_nontrivial_rotationalTournament_main_witness` on `rotationalTournament m`
   (`Fin (2 * m + 1)`) for `t = 2`, inhabiting both congruence branches
   `(|V| : ℤ) - 2 ≡ 1 [ZMOD 4]` (`m` odd) and `¬ ((|V| : ℤ) - 2 ≡ 1 [ZMOD 4])` (`m` even) with
   explicit numerical lower bounds on sampled Hamiltonicity probabilities.

## Main declarations

- `IsTournament.eventually_setBernoulli_isHamiltonian`,
  `IsTournament.eventually_setBernoulli_isHamiltonian_of_modEq_one`,
  `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian`,
  `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_of_modEq_one`,
  `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_and_modEq_one`,
  `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_int`
- `IsTournament.eventually_setBernoulli_half_isHamiltonian`,
  `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian`,
  `IsTournament.exists_tendsto_zero_ncard_isHamiltonian_div_two_pow`
- `exists_nontrivial_rotationalTournament_main_witness`

## Source correspondence

- `main.tex`:
  - `\label{thm:special_1}` (lines 118–121):
    `IsTournament.eventually_setBernoulli_half_isHamiltonian`,
    `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian`,
    `IsTournament.exists_tendsto_zero_ncard_isHamiltonian_div_two_pow`.
  - `\label{thm:main}` (lines 270–275) and `\label{sec:completing}` (lines 519–564):
    `IsTournament.eventually_setBernoulli_isHamiltonian`,
    `IsTournament.eventually_setBernoulli_isHamiltonian_of_modEq_one`,
    `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian`,
    `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_of_modEq_one`,
    `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_and_modEq_one`,
    `IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_int`,
    `exists_nontrivial_rotationalTournament_main_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03634

open Digraph Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

universe u

/-! ### 1. Semidegree Floor Bridges and Parameter Inequalities -/

section ArithmeticAndParameters

private lemma int_floor_sub_div_four_eq_ediv (n t : ℕ) :
    ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ = ((n : ℤ) - 1 - (t : ℤ)) / 4 := by
  set a : ℤ := (n : ℤ) - 1 - (t : ℤ)
  set q : ℤ := a / 4
  have hlo_int : 4 * q ≤ a := by omega
  have hhi_int : a < 4 * (q + 1) := by omega
  have hlo_r : 4 * (q : ℝ) ≤ (n : ℝ) - 1 - (t : ℝ) := by exact_mod_cast hlo_int
  have hhi_r : (n : ℝ) - 1 - (t : ℝ) < 4 * ((q : ℝ) + 1) := by exact_mod_cast hhi_int
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma nat_div_four_eq_floor_sub_two_div_four_add_one (n : ℕ) :
    (((n + 2) / 4 : ℕ) : ℤ) = ⌊((n : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋ + ((1 : ℕ) : ℤ) := by
  rw [int_floor_sub_div_four_eq_ediv]
  omega

private lemma nat_div_four_le_of_floor_sub_div_four_add {n t m : ℕ} (ht : 1 ≤ t)
    (h : ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (m : ℤ)) :
    (n + 2) / 4 ≤ m := by
  rw [int_floor_sub_div_four_eq_ediv] at h
  omega

private lemma eps_param_bounds {k t n : ℕ} (hk400 : 400 ≤ k) (ht : 1 ≤ t)
    (hn_large : 400 * k * (k + t) ≤ n) :
    0 < 1 / (100 * (k : ℝ)) ∧
    1 / (100 * (k : ℝ)) ≤ 1 / 40000 ∧
    (k : ℝ) * (1 / (100 * (k : ℝ))) = 1 / 100 ∧
    0 < (n : ℝ) ∧
    (100 : ℝ) ≤ (n : ℝ) ∧
    4 * ((k : ℝ) + (t : ℝ)) ≤ (1 / (100 * (k : ℝ))) * (n : ℝ) ∧
    (k : ℝ) * ((k : ℝ) + (t : ℝ)) ≤ (k : ℝ) * (1 / (100 * (k : ℝ))) * (n : ℝ) := by
  set ε : ℝ := 1 / (100 * (k : ℝ))
  have hk_r : (400 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk400
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_hi : ε ≤ 1 / 40000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hk_mul_ε : (k : ℝ) * ε = 1 / 100 := by dsimp only [ε]; field_simp [hk_pos.ne']
  have hn_r : 400 * (k : ℝ) * ((k : ℝ) + (t : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn_large
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn_pos : 0 < (n : ℝ) := by linarith
  have h4kt : 4 * ((k : ℝ) + (t : ℝ)) ≤ ε * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn_r hε_pos.le
    have hid : ε * (400 * (k : ℝ) * ((k : ℝ) + (t : ℝ))) = 4 * ((k : ℝ) + (t : ℝ)) := by
      calc
        ε * (400 * (k : ℝ) * ((k : ℝ) + (t : ℝ)))
          = 400 * ((k : ℝ) * ε) * ((k : ℝ) + (t : ℝ)) := by ring
        _ = 4 * ((k : ℝ) + (t : ℝ)) := by rw [hk_mul_ε]; ring
    linarith
  have hkkt : (k : ℝ) * ((k : ℝ) + (t : ℝ)) ≤ (k : ℝ) * ε * (n : ℝ) := by
    rw [hk_mul_ε]; linarith
  exact ⟨hε_pos, hε_hi, hk_mul_ε, hn_pos, hn100, h4kt, hkkt⟩

private lemma logb_one_sub_le_of_le {p σ₀ : ℝ} {s t : ℕ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ ≤ 1 / 8)
    (hs₁ : 1 ≤ s) (hst : s ≤ t + 1) :
    2 * Real.logb (1 / (1 - p)) ((s : ℝ) / σ₀) ≤
      2 * Real.logb (1 / (1 - p ^ 2)) (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) := by
  have hp2_lt_p : p ^ 2 < p := by nlinarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p2_pos : 0 < 1 - p ^ 2 := by linarith
  have hbase_gt1 : 1 < 1 / (1 - p ^ 2) :=
    (one_lt_div h1p2_pos).mpr (by linarith [sq_pos_of_pos hp₀])
  have hbase_le : 1 / (1 - p ^ 2) ≤ 1 / (1 - p) :=
    one_div_le_one_div_of_le h1p_pos (by linarith)
  have hlog_base_pos : 0 < Real.log (1 / (1 - p ^ 2)) := Real.log_pos hbase_gt1
  have hlog_base_le : Real.log (1 / (1 - p ^ 2)) ≤ Real.log (1 / (1 - p)) :=
    Real.log_le_log (by positivity) hbase_le
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs₁
  have hs_le_t1 : (s : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hst
  have hlog_arg_nn : 0 ≤ Real.log ((s : ℝ) / σ₀) :=
    (Real.log_pos ((one_lt_div hσ₀).mpr (by linarith))).le
  have harg_le : (s : ℝ) / σ₀ ≤ ((t + 1 : ℕ) : ℝ) / (σ₀ / 2) :=
    (div_le_div_of_nonneg_right hs_le_t1 hσ₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos hσ₀) (by linarith))
  have hlog_arg_le : Real.log ((s : ℝ) / σ₀) ≤ Real.log (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) :=
    Real.log_le_log (by positivity) harg_le
  rw [Real.logb, Real.logb]
  have hdiv1 := div_le_div_of_nonneg_left hlog_arg_nn hlog_base_pos hlog_base_le
  have hdiv2 := div_le_div_of_nonneg_right hlog_arg_le hlog_base_pos.le
  linarith

private lemma one_sub_sq_pow_le_half_sigma {p σ₀ : ℝ} {t k : ℕ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ ≤ 1 / 8) (ht : 1 ≤ t)
    (hk : 2 * Real.logb (1 / (1 - p ^ 2)) (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) ≤ (k : ℝ)) :
    (1 - p ^ 2) ^ k ≤ σ₀ / 2 := by
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp₀
  have h1p2_pos : 0 < 1 - p ^ 2 := by linarith [(sq_lt_one_iff₀ hp₀.le).mpr hp₁]
  have hlogb_pos : 0 < Real.log (1 / (1 - p ^ 2)) :=
    Real.log_pos ((one_lt_div h1p2_pos).mpr (by linarith))
  have ht1_ge2 : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ ht
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hdiv :
      2 * Real.log (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) / Real.log (1 / (1 - p ^ 2)) ≤ (k : ℝ) := by
    have h0 :
        2 * (Real.log (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) / Real.log (1 / (1 - p ^ 2))) ≤ (k : ℝ) := by
      simpa only [Real.logb] using hk
    linarith [show 2 * (Real.log (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) / Real.log (1 / (1 - p ^ 2))) =
      2 * Real.log (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) / Real.log (1 / (1 - p ^ 2)) by ring]
  have hmul_log := (div_le_iff₀ hlogb_pos).mp hdiv
  have hlog_ineq :
      (k : ℝ) * Real.log (1 - p ^ 2) ≤ 2 * Real.log ((σ₀ / 2) / ((t + 1 : ℕ) : ℝ)) := by
    rw [one_div, Real.log_inv] at hmul_log
    have hinv : Real.log ((σ₀ / 2) / ((t + 1 : ℕ) : ℝ)) =
        -Real.log (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) := by rw [← inv_div, Real.log_inv]
    linarith
  have hu_pos : 0 < (σ₀ / 2) / ((t + 1 : ℕ) : ℝ) := div_pos (half_pos hσ₀) ht1_pos
  have hpow_le_sq : (1 - p ^ 2) ^ k ≤ ((σ₀ / 2) / ((t + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [← Real.exp_log (pow_pos h1p2_pos k), Real.log_pow,
      ← Real.exp_log (pow_pos hu_pos 2), Real.log_pow, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr hlog_ineq
  have hu_le : (σ₀ / 2) / ((t + 1 : ℕ) : ℝ) ≤ σ₀ / 4 := by
    have h := div_le_div_of_nonneg_left (half_pos hσ₀).le (by norm_num : (0 : ℝ) < 2) ht1_ge2
    linarith [show (σ₀ / 2) / 2 = σ₀ / 4 by ring]
  calc
    (1 - p ^ 2) ^ k ≤ ((σ₀ / 2) / ((t + 1 : ℕ) : ℝ)) ^ 2 := hpow_le_sq
    _ ≤ (σ₀ / 4) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
    _ = (σ₀ / 8) * (σ₀ / 2) := by ring
    _ ≤ (1 / 64) * (σ₀ / 2) := mul_le_mul_of_nonneg_right (by linarith) (half_pos hσ₀).le
    _ ≤ σ₀ / 2 := by linarith

end ArithmeticAndParameters

/-! ### 2. Vertex-Moving, Minimality, and One-Sided Connector-Difference Bound -/

section CompletingProofHelpers

/-- Subset of `U` whose vertices have at least `d` incoming arcs in `D` from `W`. -/
private noncomputable def inDegFilter {V : Type*} (D : Digraph V) (U W : Finset V) (d : ℕ) :
    Finset V := by
  classical exact U.filter fun u ↦ d ≤ (D.inNeighborSet u ∩ (W : Set V)).ncard

private lemma mem_inDegFilter {V : Type*} {D : Digraph V} {U W : Finset V} {d : ℕ} {u : V} :
    u ∈ inDegFilter D U W d ↔ u ∈ U ∧ d ≤ (D.inNeighborSet u ∩ (W : Set V)).ncard := by
  classical simp [inDegFilter]

private lemma mem_inDegFilter_reverse {V : Type*} {D : Digraph V} {U W : Finset V} {d : ℕ}
    {u : V} :
    u ∈ inDegFilter D.reverse U W d ↔ u ∈ U ∧ d ≤ (D.outNeighborSet u ∩ (W : Set V)).ncard := by
  rw [mem_inDegFilter, inNeighborSet_reverse]

private lemma inDegFilter_subset {V : Type*} (D : Digraph V) (U W : Finset V) (d : ℕ) :
    inDegFilter D U W d ⊆ U := fun _ hu ↦ (mem_inDegFilter.mp hu).1

private noncomputable abbrev cleanedPart {V : Type*} [DecidableEq V]
    (D : Digraph V) (A₀ B₀ : Finset V) (d : ℕ) : Finset V :=
  A₀ \ inDegFilter D A₀ B₀ d

private noncomputable abbrev movedExceptional {V : Type*} [DecidableEq V]
    (D : Digraph V) (A₀ B₀ X₀ : Finset V) (d : ℕ) : Finset V :=
  X₀ ∪ (inDegFilter D A₀ B₀ d ∪ inDegFilter D.reverse B₀ A₀ d)

private lemma sdiff_cleanedPart {V : Type*} [DecidableEq V]
    (D : Digraph V) (A₀ B₀ : Finset V) (d : ℕ) :
    A₀ \ cleanedPart D A₀ B₀ d = inDegFilter D A₀ B₀ d := by
  ext x; simp only [cleanedPart, Finset.mem_sdiff]
  exact ⟨fun ⟨hx, hn⟩ ↦ by_contra fun hm ↦ hn ⟨hx, hm⟩,
    fun hm ↦ ⟨inDegFilter_subset D A₀ B₀ d hm, fun ⟨_, hn⟩ ↦ hn hm⟩⟩

private lemma ncard_inter_le_add_sdiff {V : Type*} [DecidableEq V]
    (U : Set V) (W W₀ : Finset V) :
    (U ∩ (W₀ : Set V)).ncard ≤ (U ∩ (W : Set V)).ncard + (W₀ \ W).card := by
  have hsub : U ∩ (W₀ : Set V) ⊆ (U ∩ (W : Set V)) ∪ ((W₀ \ W : Finset V) : Set V) := by
    intro x ⟨hxU, hxW₀⟩
    by_cases hxW : x ∈ W
    · exact .inl ⟨hxU, Finset.mem_coe.mpr hxW⟩
    · exact .inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hxW₀, hxW⟩))
  have hfin : ((U ∩ (W : Set V)) ∪ ((W₀ \ W : Finset V) : Set V)).Finite :=
    (W.finite_toSet.subset Set.inter_subset_right).union (W₀ \ W).finite_toSet
  calc
    (U ∩ (W₀ : Set V)).ncard
      ≤ ((U ∩ (W : Set V)) ∪ ((W₀ \ W : Finset V) : Set V)).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (U ∩ (W : Set V)).ncard + ((W₀ \ W : Finset V) : Set V).ncard := Set.ncard_union_le _ _
    _ = (U ∩ (W : Set V)).ncard + (W₀ \ W).card := by rw [Set.ncard_coe_finset]

private lemma outNeighborSet_add_inNeighborSet_inter_eq_card {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {W : Finset V} {v : V} (hv : v ∉ W) :
    (D.outNeighborSet v ∩ (W : Set V)).ncard + (D.inNeighborSet v ∩ (W : Set V)).ncard =
      W.card := by
  have hdisj : Disjoint (D.outNeighborSet v ∩ (W : Set V)) (D.inNeighborSet v ∩ (W : Set V)) :=
    Set.disjoint_left.mpr fun w hw_out hw_in ↦
      hD.isOriented.not_adj_symm (mem_outNeighborSet_iff.mp hw_out.1)
        (mem_inNeighborSet_iff.mp hw_in.1)
  have hunion :
      (D.outNeighborSet v ∩ (W : Set V)) ∪ (D.inNeighborSet v ∩ (W : Set V)) = (W : Set V) := by
    refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      fun w hwW ↦ ?_
    have hvw : v ≠ w := fun hEq ↦ hv (hEq ▸ Finset.mem_coe.mp hwW)
    exact (hD.adj_or_adj hvw).imp
      (fun hadj ↦ ⟨mem_outNeighborSet_iff.mpr hadj, hwW⟩)
      (fun hadj ↦ ⟨mem_inNeighborSet_iff.mpr hadj, hwW⟩)
  rw [← Set.ncard_union_eq hdisj (W.finite_toSet.subset Set.inter_subset_right)
    (W.finite_toSet.subset Set.inter_subset_right), hunion, Set.ncard_coe_finset]

private lemma move_card_add_card_le {V : Type*} [Fintype V]
    {D : Digraph V} {ε : ℝ} {A₀ B₀ X₀ : Finset V} {k t : ℕ}
    (hgood₀ : IsEpsGoodPartition D ε A₀ B₀ X₀)
    (hk_deg : (k : ℝ) ≤ (1 / 6 - ε) * (Fintype.card V : ℝ))
    (hconn_le : {v : V | IsConnector D A₀ B₀ k v}.ncard ≤ t) :
    (inDegFilter D A₀ B₀ (k + t)).card + (inDegFilter D.reverse B₀ A₀ (k + t)).card ≤ t := by
  classical
  obtain ⟨hAB₀, -, -, -, -, -, hdegA₀, hdegB₀, -⟩ := isEpsGoodPartition_iff.mp hgood₀
  set A_move := inDegFilter D A₀ B₀ (k + t)
  set B_move := inDegFilter D.reverse B₀ A₀ (k + t)
  have hdisj : Disjoint A_move B_move :=
    hAB₀.mono (inDegFilter_subset D A₀ B₀ (k + t)) (inDegFilter_subset D.reverse B₀ A₀ (k + t))
  have hsub : ((A_move ∪ B_move : Finset V) : Set V) ⊆ {v : V | IsConnector D A₀ B₀ k v} := by
    intro v hv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvA | hvB
    · obtain ⟨hvA₀, hin_ge⟩ := mem_inDegFilter.mp hvA
      have hout_r : (k : ℝ) ≤ ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) :=
        hk_deg.trans (hdegA₀.trans (by
          rw [← induceMinSemidegree_coe]
          exact_mod_cast induceMinSemidegree_le_ncard_outNeighborSet D (Finset.mem_coe.mpr hvA₀)))
      exact isConnector_iff.mpr ⟨Nat.cast_le.mp hout_r, (Nat.le_add_right k t).trans hin_ge⟩
    · obtain ⟨hvB₀, hout_ge⟩ := mem_inDegFilter_reverse.mp hvB
      have hin_r : (k : ℝ) ≤ ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) :=
        hk_deg.trans (hdegB₀.trans (by
          rw [← induceMinSemidegree_coe]
          exact_mod_cast induceMinSemidegree_le_ncard_inNeighborSet D (Finset.mem_coe.mpr hvB₀)))
      exact isConnector_iff.mpr ⟨(Nat.le_add_right k t).trans hout_ge, Nat.cast_le.mp hin_r⟩
  calc
    A_move.card + B_move.card = (A_move ∪ B_move).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((A_move ∪ B_move : Finset V) : Set V).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {v : V | IsConnector D A₀ B₀ k v}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ t := hconn_le

private lemma induceMinSemidegree_sdiff_ge {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ε : ℝ} {W₀ M : Finset V} {t : ℕ}
    (hM_sub : M ⊆ W₀) (hM_le : M.card ≤ t)
    (hW_ne : ((W₀ \ M : Finset V) : Set V).Nonempty)
    (hdeg₀ : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (W₀ : Set V)).minSemidegree : ℝ))
    (ht_le : (t : ℝ) ≤ ε * (Fintype.card V : ℝ)) :
    (1 / 6 - 2 * ε) * (Fintype.card V : ℝ) ≤
      ((D.induce ((W₀ \ M : Finset V) : Set V)).minSemidegree : ℝ) := by
  rw [← induceMinSemidegree_coe, real_le_induceMinSemidegree_iff hW_ne]
  have hsdiff : W₀ \ (W₀ \ M) = M := by
    ext x; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨hx, hnot⟩ ↦ by_contra fun hm ↦ hnot ⟨hx, hm⟩,
      fun hm ↦ ⟨hM_sub hm, fun ⟨_, hnot⟩ ↦ hnot hm⟩⟩
  intro u huW
  have huW₀ : u ∈ (W₀ : Set V) := Finset.mem_coe.mpr (Finset.sdiff_subset (Finset.mem_coe.mp huW))
  have hout₀ : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤
      ((D.outNeighborSet u ∩ (W₀ : Set V)).ncard : ℝ) :=
    hdeg₀.trans (by
      rw [← induceMinSemidegree_coe]
      exact_mod_cast induceMinSemidegree_le_ncard_outNeighborSet D huW₀)
  have hin₀ : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤
      ((D.inNeighborSet u ∩ (W₀ : Set V)).ncard : ℝ) :=
    hdeg₀.trans (by
      rw [← induceMinSemidegree_coe]
      exact_mod_cast induceMinSemidegree_le_ncard_inNeighborSet D huW₀)
  have hout_d : ((D.outNeighborSet u ∩ (W₀ : Set V)).ncard : ℝ) ≤
      ((D.outNeighborSet u ∩ ((W₀ \ M : Finset V) : Set V)).ncard : ℝ) + (t : ℝ) := by
    have h1 := ncard_inter_le_add_sdiff (D.outNeighborSet u) (W₀ \ M) W₀
    rw [hsdiff] at h1
    exact_mod_cast h1.trans (Nat.add_le_add_left hM_le _)
  have hin_d : ((D.inNeighborSet u ∩ (W₀ : Set V)).ncard : ℝ) ≤
      ((D.inNeighborSet u ∩ ((W₀ \ M : Finset V) : Set V)).ncard : ℝ) + (t : ℝ) := by
    have h1 := ncard_inter_le_add_sdiff (D.inNeighborSet u) (W₀ \ M) W₀
    rw [hsdiff] at h1
    exact_mod_cast h1.trans (Nat.add_le_add_left hM_le _)
  exact ⟨by linarith, by linarith⟩

private lemma isEpsGoodPartition_two_mul_and_move_sub {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) {k t : ℕ}
    (hk400 : 400 ≤ k) (ht : 1 ≤ t) (hn_large : 400 * k * (k + t) ≤ Fintype.card V)
    {A₀ B₀ X₀ : Finset V}
    (hgood₀ : IsEpsGoodPartition D (1 / (100 * (k : ℝ))) A₀ B₀ X₀)
    (hmove_le :
      (inDegFilter D A₀ B₀ (k + t)).card + (inDegFilter D.reverse B₀ A₀ (k + t)).card ≤ t) :
    IsEpsGoodPartition D (2 * (1 / (100 * (k : ℝ))))
        (A₀ \ inDegFilter D A₀ B₀ (k + t))
        (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t))
        (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t))) ∧
      inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t) ⊆
        inDegFilter D.reverse
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (A₀ \ inDegFilter D A₀ B₀ (k + t)) k ∩
          inDegFilter D
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k ∧
      ∀ v ∈ inDegFilter D.reverse
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (A₀ \ inDegFilter D A₀ B₀ (k + t)) k ∩
          inDegFilter D
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k,
        IsConnector D (A₀ \ inDegFilter D A₀ B₀ (k + t))
          (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k v := by
  obtain ⟨hε_pos, hε_hi, -, hn_pos, -, h4kt, -⟩ := eps_param_bounds hk400 ht hn_large
  let ε : ℝ := 1 / (100 * (k : ℝ))
  let A_move := inDegFilter D A₀ B₀ (k + t)
  let B_move := inDegFilter D.reverse B₀ A₀ (k + t)
  let A := cleanedPart D A₀ B₀ (k + t)
  let B := cleanedPart D.reverse B₀ A₀ (k + t)
  let X := movedExceptional D A₀ B₀ X₀ (k + t)
  obtain ⟨hAB₀, hAX₀, hBX₀, huniv₀, hA₀_lo, hB₀_lo, hdegA₀, hdegB₀, -⟩ :=
    isEpsGoodPartition_iff.mp hgood₀
  have hAm_sub : A_move ⊆ A₀ := inDegFilter_subset D A₀ B₀ (k + t)
  have hBm_sub : B_move ⊆ B₀ := inDegFilter_subset D.reverse B₀ A₀ (k + t)
  have hAm_le : A_move.card ≤ t := le_trans (Nat.le_add_right _ _) hmove_le
  have hBm_le : B_move.card ≤ t := le_trans (Nat.le_add_left _ _) hmove_le
  have hsdiffA : A₀ \ A = A_move := sdiff_cleanedPart D A₀ B₀ (k + t)
  have hsdiffB : B₀ \ B = B_move := sdiff_cleanedPart D.reverse B₀ A₀ (k + t)
  have hcardA_add : (A_move.card : ℝ) + (A.card : ℝ) = (A₀.card : ℝ) := by
    rw [← hsdiffA]; exact_mod_cast Finset.card_sdiff_add_card_eq_card Finset.sdiff_subset
  have hcardB_add : (B_move.card : ℝ) + (B.card : ℝ) = (B₀.card : ℝ) := by
    rw [← hsdiffB]; exact_mod_cast Finset.card_sdiff_add_card_eq_card Finset.sdiff_subset
  have hAm_r : (A_move.card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hAm_le
  have hBm_r : (B_move.card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hBm_le
  have hεn_hi : ε * (Fintype.card V : ℝ) ≤ (1 / 40000) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hε_hi hn_pos.le
  have hk_r_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht_r_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hA_lo : (1 - 2 * ε) * (Fintype.card V : ℝ) / 2 ≤ (A.card : ℝ) := by linarith
  have hB_lo : (1 - 2 * ε) * (Fintype.card V : ℝ) / 2 ≤ (B.card : ℝ) := by linarith
  have hAB : Disjoint A B := hAB₀.mono Finset.sdiff_subset Finset.sdiff_subset
  have hAX : Disjoint A X :=
    Finset.disjoint_union_right.mpr ⟨hAX₀.mono_left Finset.sdiff_subset,
      Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_left,
        hAB₀.mono Finset.sdiff_subset hBm_sub⟩⟩
  have hBX : Disjoint B X :=
    Finset.disjoint_union_right.mpr ⟨hBX₀.mono_left Finset.sdiff_subset,
      Finset.disjoint_union_right.mpr ⟨hAB₀.symm.mono Finset.sdiff_subset hAm_sub,
        disjoint_sdiff_self_left⟩⟩
  have huniv : (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ := by
    ext v
    simp only [Set.mem_union, Finset.mem_coe, A, B, X, Finset.mem_sdiff, Finset.mem_union,
      Set.mem_univ, iff_true]
    have hv₀ : v ∈ (A₀ : Set V) ∪ (B₀ : Set V) ∪ (X₀ : Set V) := huniv₀ ▸ Set.mem_univ v
    simp only [Set.mem_union, Finset.mem_coe] at hv₀
    rcases hv₀ with (hvA₀ | hvB₀) | hvX₀
    · exact if hm : v ∈ A_move then .inr (.inr (.inl hm)) else .inl (.inl ⟨hvA₀, hm⟩)
    · exact if hm : v ∈ B_move then .inr (.inr (.inr hm)) else .inl (.inr ⟨hvB₀, hm⟩)
    · exact .inr (.inl hvX₀)
  have hA_ne : (A : Set V).Nonempty :=
    Finset.coe_nonempty.mpr (Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < A.card)))
  have hB_ne : (B : Set V).Nonempty :=
    Finset.coe_nonempty.mpr (Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < B.card)))
  have hdegA := induceMinSemidegree_sdiff_ge hAm_sub hAm_le hA_ne hdegA₀ (by linarith)
  have hdegB := induceMinSemidegree_sdiff_ge hBm_sub hBm_le hB_ne hdegB₀ (by linarith)
  have harc : (1 - 2 * ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (D.arcCountBetween A B : ℝ) := by
    have hBA₀_le := hgood₀.arcCountBetween_symm_le hD
    have hBA_mono : (D.arcCountBetween B A : ℝ) ≤ (D.arcCountBetween B₀ A₀ : ℝ) := by
      exact_mod_cast (D.arcCountBetween_mono_left Finset.sdiff_subset A).trans
        (D.arcCountBetween_mono_right B₀ Finset.sdiff_subset)
    have hA₀_43 : (A₀.card : ℝ) ≤ (4 / 3) * (A.card : ℝ) := by linarith
    have hB₀_43 : (B₀.card : ℝ) ≤ (4 / 3) * (B.card : ℝ) := by linarith
    have hprod_2 : (A₀.card : ℝ) * (B₀.card : ℝ) ≤ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
      have hmul := mul_le_mul hA₀_43 hB₀_43 (Nat.cast_nonneg _) (by positivity)
      linarith [show (4 / 3 : ℝ) * (A.card : ℝ) * ((4 / 3) * (B.card : ℝ)) =
        (16 / 9) * ((A.card : ℝ) * (B.card : ℝ)) by ring,
        (show (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) by positivity)]
    have hBA_le : (D.arcCountBetween B A : ℝ) ≤ (2 * ε) * ((A.card : ℝ) * (B.card : ℝ)) := by
      calc
        (D.arcCountBetween B A : ℝ) ≤ ε * ((A₀.card : ℝ) * (B₀.card : ℝ)) := by linarith
        _ ≤ ε * (2 * ((A.card : ℝ) * (B.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_2 hε_pos.le
        _ = (2 * ε) * ((A.card : ℝ) * (B.card : ℝ)) := by ring
    have htot : (D.arcCountBetween A B : ℝ) + (D.arcCountBetween B A : ℝ) =
        (A.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hD.arcCountBetween_add_symm_eq_mul hAB
    linarith
  have hmove_sub : A_move ∪ B_move ⊆ inDegFilter D.reverse X A k ∩ inDegFilter D X B k := by
    intro v hv
    have hvX : v ∈ X := Finset.mem_union_right X₀ hv
    rcases Finset.mem_union.mp hv with hvAm | hvBm
    · obtain ⟨hvA₀, hin_ge⟩ := mem_inDegFilter.mp hvAm
      have hout₀ : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤
          ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) :=
        hdegA₀.trans (by
          rw [← induceMinSemidegree_coe]
          exact_mod_cast induceMinSemidegree_le_ncard_outNeighborSet D (Finset.mem_coe.mpr hvA₀))
      have hout_d : ((D.outNeighborSet v ∩ (A₀ : Set V)).ncard : ℝ) ≤
          ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) + (t : ℝ) := by
        have h1 := ncard_inter_le_add_sdiff (D.outNeighborSet v) A A₀
        rw [hsdiffA] at h1
        exact_mod_cast h1.trans (Nat.add_le_add_left hAm_le _)
      have hout_k : k ≤ (D.outNeighborSet v ∩ (A : Set V)).ncard :=
        Nat.cast_le.mp (show (k : ℝ) ≤ ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) by linarith)
      have hin_d := ncard_inter_le_add_sdiff (D.inNeighborSet v) B B₀
      rw [hsdiffB] at hin_d
      exact Finset.mem_inter.mpr
        ⟨mem_inDegFilter_reverse.mpr ⟨hvX, hout_k⟩, mem_inDegFilter.mpr ⟨hvX, by omega⟩⟩
    · obtain ⟨hvB₀, hout_ge⟩ := mem_inDegFilter_reverse.mp hvBm
      have hout_d := ncard_inter_le_add_sdiff (D.outNeighborSet v) A A₀
      rw [hsdiffA] at hout_d
      have hin₀ : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤
          ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) :=
        hdegB₀.trans (by
          rw [← induceMinSemidegree_coe]
          exact_mod_cast induceMinSemidegree_le_ncard_inNeighborSet D (Finset.mem_coe.mpr hvB₀))
      have hin_d : ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) ≤
          ((D.inNeighborSet v ∩ (B : Set V)).ncard : ℝ) + (t : ℝ) := by
        have h1 := ncard_inter_le_add_sdiff (D.inNeighborSet v) B B₀
        rw [hsdiffB] at h1
        exact_mod_cast h1.trans (Nat.add_le_add_left hBm_le _)
      have hin_k : k ≤ (D.inNeighborSet v ∩ (B : Set V)).ncard :=
        Nat.cast_le.mp (show (k : ℝ) ≤ ((D.inNeighborSet v ∩ (B : Set V)).ncard : ℝ) by linarith)
      exact Finset.mem_inter.mpr
        ⟨mem_inDegFilter_reverse.mpr ⟨hvX, by omega⟩, mem_inDegFilter.mpr ⟨hvX, hin_k⟩⟩
  refine ⟨isEpsGoodPartition_iff.mpr ⟨hAB, hAX, hBX, huniv, hA_lo, hB_lo, hdegA, hdegB, harc⟩,
    hmove_sub, fun v hv ↦ ?_⟩
  obtain ⟨hvCA, hvCB⟩ := Finset.mem_inter.mp hv
  exact isConnector_iff.mpr ⟨(mem_inDegFilter_reverse.mp hvCA).2, (mem_inDegFilter.mp hvCB).2⟩

private lemma outNeighborSet_inter_lt_div_six_of_minimal {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament)
    (hdeg : (Fintype.card V + 2) / 4 ≤ D.minSemidegree)
    {k t : ℕ} (hk400 : 400 ≤ k) (ht : 1 ≤ t) (hn_large : 400 * k * (k + t) ≤ Fintype.card V)
    {A₀ B₀ X₀ : Finset V}
    (hgood₀ : IsEpsGoodPartition D (1 / (100 * (k : ℝ))) A₀ B₀ X₀)
    (hmin₀ : ∀ {A' B' X' : Finset V},
      X'.card < X₀.card → ¬ IsEpsGoodPartition D (1 / (100 * (k : ℝ))) A' B' X')
    (hmove_le :
      (inDegFilter D A₀ B₀ (k + t)).card + (inDegFilter D.reverse B₀ A₀ (k + t)).card ≤ t)
    {v : V}
    (hv_diff : v ∈
      inDegFilter D.reverse
          (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
          (A₀ \ inDegFilter D A₀ B₀ (k + t)) k \
        inDegFilter D
          (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
          (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k) :
    ((D.outNeighborSet v ∩ ((A₀ \ inDegFilter D A₀ B₀ (k + t) : Finset V) : Set V)).ncard : ℝ) <
      (Fintype.card V : ℝ) / 6 := by
  obtain ⟨hε_pos, hε_hi, -, hn_pos, hn100, h4kt, -⟩ := eps_param_bounds hk400 ht hn_large
  obtain ⟨hgood, hmove_sub, -⟩ :=
    isEpsGoodPartition_two_mul_and_move_sub hD hk400 ht hn_large hgood₀ hmove_le
  let ε : ℝ := 1 / (100 * (k : ℝ))
  let A := cleanedPart D A₀ B₀ (k + t)
  let B := cleanedPart D.reverse B₀ A₀ (k + t)
  let X := movedExceptional D A₀ B₀ X₀ (k + t)
  obtain ⟨hAB₀, hAX₀, hBX₀, huniv₀, hA₀_lo, hB₀_lo, hdegA₀, hdegB₀, harc₀⟩ :=
    isEpsGoodPartition_iff.mp hgood₀
  by_contra hge_n6
  replace hge_n6 :
      (Fintype.card V : ℝ) / 6 ≤ ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) :=
    not_lt.mp hge_n6
  obtain ⟨hvCA, hv_notCB⟩ := Finset.mem_sdiff.mp hv_diff
  have hvX : v ∈ X := (mem_inDegFilter_reverse.mp hvCA).1
  have hinB_lt_k : (D.inNeighborSet v ∩ (B : Set V)).ncard < k :=
    lt_of_not_ge fun hle ↦ hv_notCB (mem_inDegFilter.mpr ⟨hvX, hle⟩)
  have hinB_lt_r : ((D.inNeighborSet v ∩ (B : Set V)).ncard : ℝ) < (k : ℝ) :=
    Nat.cast_lt.mpr hinB_lt_k
  have hv_not_move : v ∉ inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t) :=
    fun hm ↦ hv_notCB (Finset.mem_inter.mp (hmove_sub hm)).2
  have hvX₀ : v ∈ X₀ := (Finset.mem_union.mp hvX).resolve_right hv_not_move
  have hv_notA₀ : v ∉ A₀ := Finset.disjoint_right.mp hAX₀ hvX₀
  have hv_notB₀ : v ∉ B₀ := Finset.disjoint_right.mp hBX₀ hvX₀
  let A₀' : Finset V := insert v A₀
  let X₀' : Finset V := X₀.erase v
  have hnot_good' : ¬ IsEpsGoodPartition D ε A₀' B₀ X₀' :=
    hmin₀ (Finset.card_erase_lt_of_mem hvX₀)
  have hAB₀' : Disjoint A₀' B₀ := Finset.disjoint_insert_left.mpr ⟨hv_notB₀, hAB₀⟩
  have hAX₀' : Disjoint A₀' X₀' := Finset.disjoint_insert_left.mpr
    ⟨Finset.notMem_erase v X₀, hAX₀.mono_right (Finset.erase_subset v X₀)⟩
  have hBX₀' : Disjoint B₀ X₀' := hBX₀.mono_right (Finset.erase_subset v X₀)
  have huniv₀' : (A₀' : Set V) ∪ (B₀ : Set V) ∪ (X₀' : Set V) = Set.univ := by
    ext u
    simp only [Set.mem_union, Finset.mem_coe, A₀', X₀', Finset.mem_insert, Finset.mem_erase,
      Set.mem_univ, iff_true]
    by_cases huv : u = v
    · exact .inl (.inl (.inl huv))
    · have hu₀ : u ∈ (A₀ : Set V) ∪ (B₀ : Set V) ∪ (X₀ : Set V) := huniv₀ ▸ Set.mem_univ u
      simp only [Set.mem_union, Finset.mem_coe] at hu₀
      rcases hu₀ with (huA₀ | huB₀) | huX₀
      · exact .inl (.inl (.inr huA₀))
      · exact .inl (.inr huB₀)
      · exact .inr ⟨huv, huX₀⟩
  have hA₀'_lo : (1 - ε) * (Fintype.card V : ℝ) / 2 ≤ (A₀'.card : ℝ) :=
    hA₀_lo.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_insert v A₀)))
  have hεn_hi : ε * (Fintype.card V : ℝ) ≤ (1 / 40000) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hε_hi hn_pos.le
  by_cases hdegA₀' : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤
      ((D.induce (A₀' : Set V)).minSemidegree : ℝ)
  · -- Failure Branch 2: crossing arcs `e(insert v A₀, B₀)` fail `(1 - ε) |A₀'| |B₀|`
    have hnot_arc : (D.arcCountBetween A₀' B₀ : ℝ) <
        (1 - ε) * (A₀'.card : ℝ) * (B₀.card : ℝ) :=
      lt_of_not_ge fun harc_ge ↦ hnot_good' (isEpsGoodPartition_iff.mpr
        ⟨hAB₀', hAX₀', hBX₀', huniv₀', hA₀'_lo, hB₀_lo, hdegA₀', hdegB₀, harc_ge⟩)
    have harc_ins_r : (D.arcCountBetween A₀' B₀ : ℝ) =
        ((D.outNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) + (D.arcCountBetween A₀ B₀ : ℝ) := by
      have hnat : D.arcCountBetween A₀' B₀ =
          (D.outNeighborSet v ∩ (B₀ : Set V)).ncard + D.arcCountBetween A₀ B₀ := by
        rw [arcCountBetween_eq_sum_outNeighbor, Finset.sum_insert hv_notA₀,
          ← arcCountBetween_eq_sum_outNeighbor]
      exact_mod_cast hnat
    have hcard_ins : (A₀'.card : ℝ) = (A₀.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hv_notA₀, Nat.cast_add, Nat.cast_one]
    rw [hcard_ins] at hnot_arc
    have houtB₀_lt : ((D.outNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) <
        (1 - ε) * (B₀.card : ℝ) := by
      linarith [hnot_arc, harc₀, harc_ins_r,
        show (1 - ε) * ((A₀.card : ℝ) + 1) * (B₀.card : ℝ) =
          (1 - ε) * (A₀.card : ℝ) * (B₀.card : ℝ) + (1 - ε) * (B₀.card : ℝ) by ring]
    have hdeg_vB₀ : ((D.outNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) +
        ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) = (B₀.card : ℝ) := by
      exact_mod_cast outNeighborSet_add_inNeighborSet_inter_eq_card hD hv_notB₀
    have hB₀_ge_n4 : (Fintype.card V : ℝ) / 4 ≤ (B₀.card : ℝ) := by linarith
    have hε_n4 : ε * ((Fintype.card V : ℝ) / 4) ≤ ε * (B₀.card : ℝ) :=
      mul_le_mul_of_nonneg_left hB₀_ge_n4 hε_pos.le
    have hBm_le : (inDegFilter D.reverse B₀ A₀ (k + t)).card ≤ t :=
      le_trans (Nat.le_add_left _ _) hmove_le
    have hinB_d : ((D.inNeighborSet v ∩ (B₀ : Set V)).ncard : ℝ) ≤
        ((D.inNeighborSet v ∩ (B : Set V)).ncard : ℝ) + (t : ℝ) := by
      have h1 := ncard_inter_le_add_sdiff (D.inNeighborSet v) B B₀
      rw [sdiff_cleanedPart] at h1
      exact_mod_cast h1.trans (Nat.add_le_add_left hBm_le _)
    linarith [Nat.cast_nonneg (α := ℝ) t]
  · -- Failure Branch 1: `δ^0(D[insert v A₀]) < (1 / 6 - ε) * |V|`, forcing `|N^-(v) ∩ A| < |V| / 6`
    have hA₀'_ne : (A₀' : Set V).Nonempty :=
      ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v A₀)⟩
    have hA_sub_A₀' : (A : Set V) ⊆ (A₀' : Set V) :=
      Finset.coe_subset.mpr (Finset.sdiff_subset.trans (Finset.subset_insert v A₀))
    have hin_v_lt : ((D.inNeighborSet v ∩ (A₀' : Set V)).ncard : ℝ) <
        (1 / 6 - ε) * (Fintype.card V : ℝ) := by
      by_contra hin_ge
      apply hdegA₀'
      rw [← induceMinSemidegree_coe, real_le_induceMinSemidegree_iff hA₀'_ne]
      intro u hu'
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu') with rfl | huA₀
      · have hout_m : ((D.outNeighborSet u ∩ (A : Set V)).ncard : ℝ) ≤
            ((D.outNeighborSet u ∩ (A₀' : Set V)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right _ hA_sub_A₀')
            (Set.toFinite _)
        exact ⟨by linarith [mul_pos hε_pos hn_pos], not_lt.mp hin_ge⟩
      · have hsub : (A₀ : Set V) ⊆ (A₀' : Set V) :=
          Finset.coe_subset.mpr (Finset.subset_insert v A₀)
        have hout₀ : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤
            ((D.outNeighborSet u ∩ (A₀ : Set V)).ncard : ℝ) :=
          hdegA₀.trans (by
            rw [← induceMinSemidegree_coe]
            exact_mod_cast induceMinSemidegree_le_ncard_outNeighborSet D
              (Finset.mem_coe.mpr huA₀))
        have hin₀ : (1 / 6 - ε) * (Fintype.card V : ℝ) ≤
            ((D.inNeighborSet u ∩ (A₀ : Set V)).ncard : ℝ) :=
          hdegA₀.trans (by
            rw [← induceMinSemidegree_coe]
            exact_mod_cast induceMinSemidegree_le_ncard_inNeighborSet D
              (Finset.mem_coe.mpr huA₀))
        have hout_m : ((D.outNeighborSet u ∩ (A₀ : Set V)).ncard : ℝ) ≤
            ((D.outNeighborSet u ∩ (A₀' : Set V)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub) (Set.toFinite _)
        have hin_m : ((D.inNeighborSet u ∩ (A₀ : Set V)).ncard : ℝ) ≤
            ((D.inNeighborSet u ∩ (A₀' : Set V)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub) (Set.toFinite _)
        exact ⟨hout₀.trans hout_m, hin₀.trans hin_m⟩
    have hinA_lt : ((D.inNeighborSet v ∩ (A : Set V)).ncard : ℝ) <
        (1 / 6 - ε) * (Fintype.card V : ℝ) := by
      have hm : ((D.inNeighborSet v ∩ (A : Set V)).ncard : ℝ) ≤
          ((D.inNeighborSet v ∩ (A₀' : Set V)).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right _ hA_sub_A₀')
          (Set.toFinite _)
      exact hm.trans_lt hin_v_lt
    have huniv_ABX : (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ :=
      (isEpsGoodPartition_iff.mp hgood).2.2.2.1
    have hin_cov_r : (D.inDegree v : ℝ) ≤
        ((D.inNeighborSet v ∩ (A : Set V)).ncard : ℝ) +
          ((D.inNeighborSet v ∩ (B : Set V)).ncard : ℝ) + (X.card : ℝ) := by
      have hsub : D.inNeighborSet v ⊆
          ((D.inNeighborSet v ∩ (A : Set V)) ∪ (D.inNeighborSet v ∩ (B : Set V))) ∪
            (X : Set V) := fun w hw ↦ by
        rcases (huniv_ABX ▸ Set.mem_univ w : w ∈ (A : Set V) ∪ (B : Set V) ∪ (X : Set V)) with
          (hwA | hwB) | hwX
        exacts [.inl (.inl ⟨hw, hwA⟩), .inl (.inr ⟨hw, hwB⟩), .inr hwX]
      have hnat : D.inDegree v ≤
          (D.inNeighborSet v ∩ (A : Set V)).ncard +
            (D.inNeighborSet v ∩ (B : Set V)).ncard + X.card := by
        rw [inDegree_eq_ncard]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_union_le _ _).trans (by
            rw [Set.ncard_coe_finset]
            exact Nat.add_le_add_right (Set.ncard_union_le _ _) _))
      exact_mod_cast hnat
    have hin_deg_v : Fintype.card V ≤ 4 * D.inDegree v + 1 := by
      have := hdeg.trans (D.minSemidegree_le_inDegree v); omega
    have hin_deg_r : ((Fintype.card V : ℝ) - 1) / 4 ≤ (D.inDegree v : ℝ) := by
      have hr : (Fintype.card V : ℝ) ≤ 4 * (D.inDegree v : ℝ) + 1 := by exact_mod_cast hin_deg_v
      linarith
    have hX_le : (X.card : ℝ) ≤ (2 * ε) * (Fintype.card V : ℝ) := hgood.card_X_le
    linarith [Nat.cast_nonneg (α := ℝ) t]

private lemma one_sided_connector_diff_bound {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament)
    (hdeg : (Fintype.card V + 2) / 4 ≤ D.minSemidegree)
    {k t : ℕ} (hk400 : 400 ≤ k) (ht : 1 ≤ t) (hn_large : 400 * k * (k + t) ≤ Fintype.card V)
    {A₀ B₀ X₀ : Finset V}
    (hgood₀ : IsEpsGoodPartition D (1 / (100 * (k : ℝ))) A₀ B₀ X₀)
    (hmin₀ : ∀ {A' B' X' : Finset V},
      X'.card < X₀.card → ¬ IsEpsGoodPartition D (1 / (100 * (k : ℝ))) A' B' X')
    (hmove_le :
      (inDegFilter D A₀ B₀ (k + t)).card + (inDegFilter D.reverse B₀ A₀ (k + t)).card ≤ t)
    (hno_match :
      ¬ HasArcMatchingBetween D (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t))
        (A₀ \ inDegFilter D A₀ B₀ (k + t)) k) :
    2 * (D.minSemidegree : ℤ) -
      2 * ((inDegFilter D.reverse
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (A₀ \ inDegFilter D A₀ B₀ (k + t)) k ∩
          inDegFilter D
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k).card : ℤ) -
      ((A₀ \ inDegFilter D A₀ B₀ (k + t)).card : ℤ) + 1 ≤
      ((inDegFilter D.reverse
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (A₀ \ inDegFilter D A₀ B₀ (k + t)) k \
          inDegFilter D
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k).card : ℤ) := by
  let ε : ℝ := 1 / (100 * (k : ℝ))
  let A := cleanedPart D A₀ B₀ (k + t)
  let B := cleanedPart D.reverse B₀ A₀ (k + t)
  let X := movedExceptional D A₀ B₀ X₀ (k + t)
  let C_A := inDegFilter D.reverse X A k
  let C_B := inDegFilter D X B k
  let s : ℕ := (C_A ∩ C_B).card
  set M_A : ℤ := 2 * (D.minSemidegree : ℤ) - 2 * (s : ℤ) - (A.card : ℤ) + 1
  by_cases hM_le : M_A ≤ 0
  · exact hM_le.trans (Int.natCast_nonneg _)
  · replace hM_le : 1 ≤ M_A := by omega
    obtain ⟨-, hε_hi, hk_mul_ε, hn_pos, -, -, hkkt⟩ := eps_param_bounds hk400 ht hn_large
    obtain ⟨hgood, -, -⟩ :=
      isEpsGoodPartition_two_mul_and_move_sub hD hk400 ht hn_large hgood₀ hmove_le
    obtain ⟨hAB, hAX, hBX, huniv, hA_lo, -, -, -, -⟩ := isEpsGoodPartition_iff.mp hgood
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_pos : 1 ≤ A.card := by
      have hA_pos_r : (0 : ℝ) < (A.card : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hε_hi hn_pos.le]
      exact Finset.one_le_card.mpr (Finset.card_pos.mp (Nat.cast_pos.mp hA_pos_r))
    have hBA_le : D.arcCountBetween B A ≤ k * (k + t) := by
      refine arcCountBetween_le_of_not_hasArcMatchingBetween hAB.symm hno_match
        (fun b hb ↦ ?_) (fun a ha ↦ ?_)
      · obtain ⟨hbB₀, hb_not⟩ := Finset.mem_sdiff.mp hb
        have hlt : (D.outNeighborSet b ∩ (A₀ : Set V)).ncard < k + t :=
          lt_of_not_ge fun hge ↦ hb_not (mem_inDegFilter_reverse.mpr ⟨hbB₀, hge⟩)
        exact (Set.ncard_le_ncard
          (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr Finset.sdiff_subset))
          (Set.toFinite _)).trans hlt.le
      · obtain ⟨haA₀, ha_not⟩ := Finset.mem_sdiff.mp ha
        have hlt : (D.inNeighborSet a ∩ (B₀ : Set V)).ncard < k + t :=
          lt_of_not_ge fun hge ↦ ha_not (mem_inDegFilter.mpr ⟨haA₀, hge⟩)
        exact (Set.ncard_le_ncard
          (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr Finset.sdiff_subset))
          (Set.toFinite _)).trans hlt.le
    have hXA_le : (D.arcCountBetween X A : ℝ) ≤
        (s : ℝ) * (A.card : ℝ) + ((C_A \ C_B).card : ℝ) * ((Fintype.card V : ℝ) / 6) +
          2 * (k : ℝ) * ε * (Fintype.card V : ℝ) := by
      have hCA_sub : C_A ⊆ X := inDegFilter_subset D.reverse X A k
      have hdisj1 : Disjoint (C_A ∩ C_B) (C_A \ C_B) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦
          (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
      have hunion1 : (C_A ∩ C_B) ∪ (C_A \ C_B) = C_A := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj2 : Disjoint ((C_A ∩ C_B) ∪ (C_A \ C_B)) (X \ C_A) := by
        rw [hunion1]; exact disjoint_sdiff_self_right
      have hunion2 : ((C_A ∩ C_B) ∪ (C_A \ C_B)) ∪ (X \ C_A) = X := by
        rw [hunion1]; exact Finset.union_sdiff_of_subset hCA_sub
      have hsplit : (D.arcCountBetween X A : ℝ) =
          (∑ v ∈ C_A ∩ C_B, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ)) +
            (∑ v ∈ C_A \ C_B, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ)) +
            (∑ v ∈ X \ C_A, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ)) := by
        have hnat : D.arcCountBetween X A =
            (∑ v ∈ C_A ∩ C_B, (D.outNeighborSet v ∩ (A : Set V)).ncard) +
              (∑ v ∈ C_A \ C_B, (D.outNeighborSet v ∩ (A : Set V)).ncard) +
              (∑ v ∈ X \ C_A, (D.outNeighborSet v ∩ (A : Set V)).ncard) := by
          rw [arcCountBetween_eq_sum_outNeighbor]
          conv_lhs => rw [← hunion2]
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
        exact_mod_cast hnat
      have hsum1 :
          ∑ v ∈ C_A ∩ C_B, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) ≤
            (s : ℝ) * (A.card : ℝ) := by
        calc
          ∑ v ∈ C_A ∩ C_B, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ)
            ≤ ∑ _v ∈ C_A ∩ C_B, (A.card : ℝ) := Finset.sum_le_sum fun v _ ↦ by
                rw [← Set.ncard_coe_finset A]
                exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right A.finite_toSet
          _ = (s : ℝ) * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hsum2 :
          ∑ v ∈ C_A \ C_B, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) ≤
            ((C_A \ C_B).card : ℝ) * ((Fintype.card V : ℝ) / 6) := by
        calc
          ∑ v ∈ C_A \ C_B, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ)
            ≤ ∑ _v ∈ C_A \ C_B, (Fintype.card V : ℝ) / 6 :=
              Finset.sum_le_sum fun v hv ↦
                (outNeighborSet_inter_lt_div_six_of_minimal hD hdeg hk400 ht hn_large
                  hgood₀ hmin₀ hmove_le hv).le
          _ = ((C_A \ C_B).card : ℝ) * ((Fintype.card V : ℝ) / 6) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hsum3 :
          ∑ v ∈ X \ C_A, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) ≤
            2 * (k : ℝ) * ε * (Fintype.card V : ℝ) := by
        have h1 : ∑ v ∈ X \ C_A, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ) ≤
            ((X \ C_A).card : ℝ) * (k : ℝ) := by
          calc
            ∑ v ∈ X \ C_A, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ)
              ≤ ∑ _v ∈ X \ C_A, (k : ℝ) := Finset.sum_le_sum fun v hv ↦ by
                  obtain ⟨hvX, hv_not⟩ := Finset.mem_sdiff.mp hv
                  have hlt : (D.outNeighborSet v ∩ (A : Set V)).ncard < k :=
                    lt_of_not_ge fun hge ↦ hv_not (mem_inDegFilter_reverse.mpr ⟨hvX, hge⟩)
                  exact_mod_cast hlt.le
            _ = ((X \ C_A).card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hX_sub : ((X \ C_A).card : ℝ) ≤ (X.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
        have hX_le : (X.card : ℝ) ≤ (2 * ε) * (Fintype.card V : ℝ) := hgood.card_X_le
        calc
          ∑ v ∈ X \ C_A, ((D.outNeighborSet v ∩ (A : Set V)).ncard : ℝ)
            ≤ ((X \ C_A).card : ℝ) * (k : ℝ) := h1
          _ ≤ ((2 * ε) * (Fintype.card V : ℝ)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right (hX_sub.trans hX_le) hk_pos.le
          _ = 2 * (k : ℝ) * ε * (Fintype.card V : ℝ) := by ring
      linarith
    have hsum_in : (A.card : ℝ) * (D.minSemidegree : ℝ) ≤
        (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 + (D.arcCountBetween B A : ℝ) +
          (D.arcCountBetween X A : ℝ) := by
      have hmin_sum : A.card * D.minSemidegree ≤ ∑ v ∈ A, D.inDegree v := by
        calc
          A.card * D.minSemidegree = ∑ _v ∈ A, D.minSemidegree := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ A, D.inDegree v := Finset.sum_le_sum fun v _ ↦ D.minSemidegree_le_inDegree v
      have hid := hD.sum_inDegree_eq_choose_two_add_arcCountBetween_three hAB hAX hBX huniv
      have hch : 2 * (A.card.choose 2 : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) := by
        have h2 : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self A.card)
        have hr : ((2 * A.card.choose 2 : ℕ) : ℝ) = ((A.card * (A.card - 1) : ℕ) : ℝ) :=
          congrArg Nat.cast h2
        simpa [Nat.cast_mul, Nat.cast_sub hA_pos] using hr
      have hle_r : ((A.card * D.minSemidegree : ℕ) : ℝ) ≤
          ((A.card.choose 2 + D.arcCountBetween B A + D.arcCountBetween X A : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hmin_sum.trans_eq hid)
      push_cast at hle_r
      linarith
    have hM_cast : (M_A : ℝ) =
        2 * (D.minSemidegree : ℝ) - 2 * (s : ℝ) - (A.card : ℝ) + 1 := by
      dsimp only [M_A]; push_cast; ring
    have hM_pos : 0 < (M_A : ℝ) := by exact_mod_cast (show (0 : ℤ) < M_A by omega)
    have hBA_r : (D.arcCountBetween B A : ℝ) ≤ (k : ℝ) * ε * (Fintype.card V : ℝ) := by
      have h1 : (D.arcCountBetween B A : ℝ) ≤ (k : ℝ) * ((k : ℝ) + (t : ℝ)) := by
        exact_mod_cast hBA_le
      exact h1.trans hkkt
    have hprod_le : (A.card : ℝ) * ((M_A : ℝ) / 2) ≤
        3 * (k : ℝ) * ε * (Fintype.card V : ℝ) +
          ((C_A \ C_B).card : ℝ) * ((Fintype.card V : ℝ) / 6) := by
      rw [hM_cast]; linarith
    have hlo_prod : ((1 - 2 * ε) * (Fintype.card V : ℝ) / 2) * ((M_A : ℝ) / 2) ≤
        (A.card : ℝ) * ((M_A : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hA_lo (half_pos hM_pos).le
    have hdiv_n : (3 / 2) * (1 - 2 * ε) * (M_A : ℝ) ≤
        18 * ((k : ℝ) * ε) + ((C_A \ C_B).card : ℝ) := by
      have hmul6 :
          ((3 / 2) * (1 - 2 * ε) * (M_A : ℝ)) * (Fintype.card V : ℝ) ≤
            (18 * ((k : ℝ) * ε) + ((C_A \ C_B).card : ℝ)) * (Fintype.card V : ℝ) := by
        linarith [hlo_prod.trans hprod_le]
      exact le_of_mul_le_mul_right hmul6 hn_pos
    have hcoef_gt1 : (M_A : ℝ) ≤ (3 / 2) * (1 - 2 * ε) * (M_A : ℝ) := by
      have h1 : (1 : ℝ) ≤ (3 / 2) * (1 - 2 * ε) := by linarith
      simpa using mul_le_mul_of_nonneg_right h1 hM_pos.le
    have hlt_succ_r : (M_A : ℝ) < ((C_A \ C_B).card : ℝ) + 1 := by
      rw [hk_mul_ε] at hdiv_n; linarith
    have hlt_succ_int : M_A < ((C_A \ C_B).card : ℤ) + 1 := by exact_mod_cast hlt_succ_r
    exact Int.le_of_lt_add_one hlt_succ_int

private lemma four_mul_minSemidegree_sub_card_add_two_le_three_mul
    {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament)
    (hdeg : (Fintype.card V + 2) / 4 ≤ D.minSemidegree)
    {k t : ℕ} (hk400 : 400 ≤ k) (ht : 1 ≤ t) (hn_large : 400 * k * (k + t) ≤ Fintype.card V)
    {A₀ B₀ X₀ : Finset V}
    (hgood₀ : IsEpsGoodPartition D (1 / (100 * (k : ℝ))) A₀ B₀ X₀)
    (hmin₀ : ∀ {A' B' X' : Finset V},
      X'.card < X₀.card → ¬ IsEpsGoodPartition D (1 / (100 * (k : ℝ))) A' B' X')
    (hconn_le : {v : V | IsConnector D A₀ B₀ k v}.ncard ≤ t)
    (hno_match :
      ¬ HasArcMatchingBetween D (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t))
        (A₀ \ inDegFilter D A₀ B₀ (k + t)) k) :
    4 * (D.minSemidegree : ℤ) - (Fintype.card V : ℤ) + 2 ≤
      3 * ((inDegFilter D.reverse
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (A₀ \ inDegFilter D A₀ B₀ (k + t)) k ∩
          inDegFilter D
            (X₀ ∪ (inDegFilter D A₀ B₀ (k + t) ∪ inDegFilter D.reverse B₀ A₀ (k + t)))
            (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k).card : ℤ) := by
  obtain ⟨-, hε_hi, -, hn_pos, -, h4kt, -⟩ := eps_param_bounds hk400 ht hn_large
  set ε : ℝ := 1 / (100 * (k : ℝ))
  have hk_deg : (k : ℝ) ≤ (1 / 6 - ε) * (Fintype.card V : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) t, mul_le_mul_of_nonneg_right hε_hi hn_pos.le]
  have hmove_le := move_card_add_card_le hgood₀ hk_deg hconn_le
  obtain ⟨hgood, -, -⟩ :=
    isEpsGoodPartition_two_mul_and_move_sub hD hk400 ht hn_large hgood₀ hmove_le
  have hbound_A := one_sided_connector_diff_bound hD hdeg hk400 ht hn_large hgood₀ hmin₀
    hmove_le hno_match
  -- Apply `one_sided_connector_diff_bound` symmetrically to `D.reverse` and `(B₀, A₀, X₀)`
  have hD_rev : D.reverse.IsTournament := isTournament_reverse_iff.mpr hD
  have hdeg_rev : (Fintype.card V + 2) / 4 ≤ D.reverse.minSemidegree := by
    rwa [minSemidegree_reverse]
  have hmin₀_rev : ∀ {A' B' X' : Finset V},
      X'.card < X₀.card → ¬ IsEpsGoodPartition D.reverse ε A' B' X' :=
    fun hlt hrev ↦ hmin₀ hlt (by simpa only [reverse_reverse] using hrev.reverse)
  have hmove_le_rev :
      (inDegFilter D.reverse B₀ A₀ (k + t)).card +
        (inDegFilter D.reverse.reverse A₀ B₀ (k + t)).card ≤ t := by
    rw [reverse_reverse, add_comm]; exact hmove_le
  have hno_match_rev :
      ¬ HasArcMatchingBetween D.reverse (A₀ \ inDegFilter D.reverse.reverse A₀ B₀ (k + t))
        (B₀ \ inDegFilter D.reverse B₀ A₀ (k + t)) k := by
    rw [reverse_reverse]
    exact fun hM ↦ hno_match (by simpa only [reverse_reverse] using hM.reverse)
  have hbound_B := one_sided_connector_diff_bound hD_rev hdeg_rev hk400 ht hn_large
    hgood₀.reverse hmin₀_rev hmove_le_rev hno_match_rev
  rw [minSemidegree_reverse, reverse_reverse,
    Finset.union_comm (inDegFilter D.reverse B₀ A₀ (k + t))
      (inDegFilter D A₀ B₀ (k + t))] at hbound_B
  set A_move := inDegFilter D A₀ B₀ (k + t)
  set B_move := inDegFilter D.reverse B₀ A₀ (k + t)
  set A := A₀ \ A_move
  set B := B₀ \ B_move
  set X := X₀ ∪ (A_move ∪ B_move)
  set C_A := inDegFilter D.reverse X A k
  set C_B := inDegFilter D X B k
  rw [Finset.inter_comm C_B C_A] at hbound_B
  have hdisj_diffs : Disjoint (C_A \ C_B) (C_B \ C_A) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦
      (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
  have hdisj_inter : Disjoint ((C_A \ C_B) ∪ (C_B \ C_A)) (C_A ∩ C_B) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun v hv1 hv2 ↦
          (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp hv2).2,
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦
          (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp hv2).1⟩
  have hsub_X : ((C_A \ C_B) ∪ (C_B \ C_A)) ∪ (C_A ∩ C_B) ⊆ X :=
    Finset.union_subset
      (Finset.union_subset (Finset.sdiff_subset.trans (inDegFilter_subset D.reverse X A k))
        (Finset.sdiff_subset.trans (inDegFilter_subset D X B k)))
      (Finset.inter_subset_left.trans (inDegFilter_subset D.reverse X A k))
  have hsum_X : (C_A \ C_B).card + (C_B \ C_A).card + (C_A ∩ C_B).card ≤ X.card := by
    rw [← Finset.card_union_of_disjoint hdisj_diffs, ← Finset.card_union_of_disjoint hdisj_inter]
    exact Finset.card_le_card hsub_X
  have hpart_tot : A.card + B.card + X.card = Fintype.card V := hgood.card_add_card_add_card
  omega

end CompletingProofHelpers

/-! ### 3. Main Hamiltonicity Theorem for `p`-Biased Random Induced Subtournaments -/

section MainTheorem

private lemma eventually_setBernoulli_isHamiltonian_aux
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t s_target : ℕ} (ht : 1 ≤ t) (hs₁ : 1 ≤ s_target) (hst : s_target ≤ t + 1)
    {Q : ℕ → Prop}
    (h_arith : ∀ {n d s : ℕ}, Q n →
      ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (d : ℤ) →
      4 * (d : ℤ) - (n : ℤ) + 2 ≤ 3 * (s : ℤ) →
      s_target ≤ s)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        Q (Fintype.card V) →
        1 - (1 - (p : ℝ)) ^ s_target - σ ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  let σ₀ : ℝ := min σ (1 / 8)
  have hσ₀_pos : 0 < σ₀ := lt_min hσ (by norm_num)
  have hσ₀_le_σ : σ₀ ≤ σ := min_le_left _ _
  have hσ₀_le_8 : σ₀ ≤ 1 / 8 := min_le_right _ _
  let k : ℕ :=
    max 400 (Nat.ceil (2 * Real.logb (1 / (1 - (p : ℝ) ^ 2)) (((t + 1 : ℕ) : ℝ) / (σ₀ / 2))))
  have hk400 : 400 ≤ k := le_max_left _ _
  have hk_ceil :
      2 * Real.logb (1 / (1 - (p : ℝ) ^ 2)) (((t + 1 : ℕ) : ℝ) / (σ₀ / 2)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  set ε : ℝ := 1 / (100 * (k : ℝ))
  have hk_r : (400 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk400
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_hi : ε ≤ (1 / 200 : ℝ) ^ 2 := by
    have h1 : ε ≤ 1 / 40000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [show (1 / 200 : ℝ) ^ 2 = 1 / 40000 by norm_num]
  have hε_lt100 : ε < 1 / 100 := by linarith [show (1 / 200 : ℝ) ^ 2 < 1 / 100 by norm_num]
  have h2ε_pos : 0 < 2 * ε := by positivity
  have h2ε_lt100 : 2 * ε < 1 / 100 := by
    linarith [show 2 * (1 / 200 : ℝ) ^ 2 < 1 / 100 by norm_num]
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε_pos 3
  have hε3_le : ε ^ 3 ≤ (1 / 200 : ℝ) ^ 6 :=
    (pow_le_pow_left₀ hε_pos.le hε_hi 3).trans_eq (by norm_num)
  have hε3_lt1 : ε ^ 3 < 1 := hε3_le.trans_lt (by norm_num)
  have hε3_rpow : (ε ^ 3) ^ (1 / 3 : ℝ) = ε := by
    rw [← Real.rpow_natCast ε 3, ← Real.rpow_mul hε_pos.le]; norm_num
  obtain ⟨N₁, hN₁⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut.{u}
      hp₀ hp₁ hε3_pos hε3_lt1 ht hσ₀_pos
  obtain ⟨N₂, hN₂⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector.{u}
      hp₀ hp₁ hε_pos hε_lt100 hσ₀_pos hσ₀_le_8
  obtain ⟨N₃, hN₃⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_hasArcMatchingBetween.{u}
      hp₀ hp₁ h2ε_pos h2ε_lt100 (half_pos hσ₀_pos)
  obtain ⟨N₄, hN₄⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_ncard_isConnector.{u}
      hp₀ hp₁ h2ε_pos h2ε_lt100 hσ₀_pos hσ₀_le_8
  let N₀ : ℕ := 400 * k * (k + t)
  refine ⟨max N₀ (max (max N₁ N₂) (max N₃ N₄)), fun V _ hcard T hT hdeg hQ ↦ ?_⟩
  classical
  have hn_large : 400 * k * (k + t) ≤ Fintype.card V := (le_max_left _ _).trans hcard
  have hcard₁ : N₁ ≤ Fintype.card V :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hcard
  have hcard₂ : N₂ ≤ Fintype.card V :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hcard
  have hcard₃ : N₃ ≤ Fintype.card V :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hcard
  have hcard₄ : N₄ ≤ Fintype.card V :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hcard
  have hdeg_div4 : (Fintype.card V + 2) / 4 ≤ T.minSemidegree :=
    nat_div_four_le_of_floor_sub_div_four_add ht hdeg
  have h1p_nn : 0 ≤ (1 - (p : ℝ)) ^ s_target := pow_nonneg (by linarith) s_target
  by_cases hcut : ∃ A_b B_b : Finset V, IsBalancedBipartition A_b B_b ∧
      (1 - ε ^ 3) * (A_b.card : ℝ) * (B_b.card : ℝ) ≤ (T.arcCountBetween A_b B_b : ℝ)
  · obtain ⟨A_b, B_b, hbal, harc_b⟩ := hcut
    obtain ⟨A₁, B₁, X₁, hgood₁, -, -⟩ :=
      IsTournament.exists_isEpsGoodPartition_rpow hT hdeg_div4 hε3_pos hε3_le hbal harc_b
    rw [hε3_rpow] at hgood₁
    have hex_min : ∃ m : ℕ, ∃ A₀ B₀ X₀ : Finset V,
        X₀.card = m ∧ IsEpsGoodPartition T ε A₀ B₀ X₀ :=
      ⟨X₁.card, A₁, B₁, X₁, rfl, hgood₁⟩
    obtain ⟨A₀, B₀, X₀, hX₀_eq, hgood₀⟩ := Nat.find_spec hex_min
    have hmin₀ : ∀ {A' B' X' : Finset V},
        X'.card < X₀.card → ¬ IsEpsGoodPartition T ε A' B' X' :=
      fun {A' B' X'} hlt hg ↦ Nat.find_min hex_min (hX₀_eq ▸ hlt) ⟨A', B', X', rfl, hg⟩
    by_cases hconn₀ : t + 1 ≤ {v : V | IsConnector T A₀ B₀ k v}.ncard
    · have hk_log₁ :
          2 * Real.logb (1 / (1 - (p : ℝ))) (((t + 1 : ℕ) : ℝ) / σ₀) ≤ (k : ℝ) :=
        (logb_one_sub_le_of_le hp₀ hp₁ hσ₀_pos hσ₀_le_8 (by omega) le_rfl).trans hk_ceil
      have hprob := hN₂ V hcard₂ T hT hdeg_div4 (by omega) hk_log₁ hgood₀ hconn₀
      have hpow_le : (1 - (p : ℝ)) ^ (t + 1) ≤ (1 - (p : ℝ)) ^ s_target :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hst
      linarith
    · have hconn_le : {v : V | IsConnector T A₀ B₀ k v}.ncard ≤ t := by omega
      obtain ⟨-, hε_hi', -, hn_pos, -, h4kt, -⟩ := eps_param_bounds hk400 ht hn_large
      have hk_deg : (k : ℝ) ≤ (1 / 6 - ε) * (Fintype.card V : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) t, mul_le_mul_of_nonneg_right hε_hi' hn_pos.le]
      have hmove_le := move_card_add_card_le hgood₀ hk_deg hconn_le
      obtain ⟨hgood, -, hconn_inter⟩ :=
        isEpsGoodPartition_two_mul_and_move_sub hT hk400 ht hn_large hgood₀ hmove_le
      set A := A₀ \ inDegFilter T A₀ B₀ (k + t)
      set B := B₀ \ inDegFilter T.reverse B₀ A₀ (k + t)
      set X := X₀ ∪ (inDegFilter T A₀ B₀ (k + t) ∪ inDegFilter T.reverse B₀ A₀ (k + t))
      set C_A := inDegFilter T.reverse X A k
      set C_B := inDegFilter T X B k
      by_cases hmatch : HasArcMatchingBetween T B A k
      · have hprob := hN₃ V hcard₃ T hT hdeg_div4 hgood hmatch
        have hpow_sq := one_sub_sq_pow_le_half_sigma hp₀ hp₁ hσ₀_pos hσ₀_le_8 ht hk_ceil
        linarith
      · have h3s := four_mul_minSemidegree_sub_card_add_two_le_three_mul hT hdeg_div4 hk400 ht
          hn_large hgood₀ hmin₀ hconn_le hmatch
        have hs_le_inter : s_target ≤ (C_A ∩ C_B).card := h_arith hQ hdeg h3s
        have hinter_le_ncard : (C_A ∩ C_B).card ≤ {v : V | IsConnector T A B k v}.ncard := by
          rw [← Set.ncard_coe_finset (C_A ∩ C_B)]
          exact Set.ncard_le_ncard (fun v hv ↦ hconn_inter v (Finset.mem_coe.mp hv))
            (Set.toFinite _)
        have hk_log₂ :
            2 * Real.logb (1 / (1 - (p : ℝ))) ((s_target : ℝ) / σ₀) ≤ (k : ℝ) :=
          (logb_one_sub_le_of_le hp₀ hp₁ hσ₀_pos hσ₀_le_8 hs₁ hst).trans hk_ceil
        have hprob := hN₄ V hcard₄ T hT hdeg_div4 hs₁ hk_log₂ hgood
          (hs_le_inter.trans hinter_le_ncard)
        linarith
  · have hprob := hN₁ V hcard₁ T hT hdeg hcut
    linarith

/-- **Hamiltonicity of `p`-biased random induced subtournaments (quantitative form)**:
for every `p ∈ (0, 1)`, every integer `t ≥ 1`, and every `σ > 0`, there exists `N : ℕ` such that
for every finite vertex type `V` with `N ≤ Fintype.card V` and every tournament `T : Digraph V`
satisfying `⌊(Fintype.card V - 1 - t) / 4⌋ + t ≤ T.minSemidegree`, the `p`-biased random induced
subtournament `T.induce S` under `setBer(Set.univ, p)` is Hamiltonian with probability at least
`1 - (1 - p) ^ t - σ`. -/
theorem IsTournament.eventually_setBernoulli_isHamiltonian
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℕ} (ht : 1 ≤ t) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        1 - (1 - (p : ℝ)) ^ t - σ ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  obtain ⟨N, hN⟩ := eventually_setBernoulli_isHamiltonian_aux
    hp₀ hp₁ ht ht (Nat.le_succ t) (Q := fun _ ↦ True)
    (fun {n d s} _ hdeg h3s ↦ by
      rw [int_floor_sub_div_four_eq_ediv] at hdeg
      omega) hσ
  exact ⟨N, fun V _ hcard T hT hdeg ↦ hN V hcard T hT hdeg trivial⟩

/-- **Improved `p`-biased Hamiltonicity when `|V| - t ≡ 1 (mod 4)` (quantitative form)**:
for every `p ∈ (0, 1)`, every integer `t ≥ 1`, and every `σ > 0`, there exists `N : ℕ` such that
for every finite vertex type `V` with `N ≤ Fintype.card V` and `(Fintype.card V : ℤ) - t ≡ 1
[ZMOD 4]`, every tournament `T : Digraph V` satisfying
`⌊(Fintype.card V - 1 - t) / 4⌋ + t ≤ T.minSemidegree` has `setBer(Set.univ, p)`-probability at
least `1 - (1 - p) ^ (t + 1) - σ` that `T.induce S` is Hamiltonian. -/
theorem IsTournament.eventually_setBernoulli_isHamiltonian_of_modEq_one
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℕ} (ht : 1 ≤ t) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        (Fintype.card V : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4] →
        1 - (1 - (p : ℝ)) ^ (t + 1) - σ ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} :=
  eventually_setBernoulli_isHamiltonian_aux
    hp₀ hp₁ ht (by omega) le_rfl (Q := fun n ↦ (n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4])
    (fun {n d s} hmod hdeg h3s ↦ by
      rw [int_floor_sub_div_four_eq_ediv] at hdeg
      have hrem : ((n : ℤ) - (t : ℤ)) % 4 = 1 % 4 := hmod
      omega) hσ

private lemma iso_minSemidegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.minSemidegree = E.minSemidegree := by
  have hout : Set.range D.outDegree = Set.range E.outDegree :=
    (congrArg Set.range (funext fun u ↦ (φ.outDegree_eq u).symm)).trans
      (φ.toEquiv.surjective.range_comp E.outDegree)
  have hin : Set.range D.inDegree = Set.range E.inDegree :=
    (congrArg Set.range (funext fun u ↦ (φ.inDegree_eq u).symm)).trans
      (φ.toEquiv.surjective.range_comp E.inDegree)
  rw [minSemidegree_def, minSemidegree_def, minOutDegree_def, minOutDegree_def,
    minInDegree_def, minInDegree_def, hout, hin]

private lemma iso_setBernoulli_isHamiltonian_eq {V W : Type*} [Finite W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (p : unitInterval) :
    (setBer((Set.univ : Set V), p)).real {S : Set V | (D.induce S).IsHamiltonian} =
      (setBer((Set.univ : Set W), p)).real {S : Set W | (E.induce S).IsHamiltonian} := by
  rw [← setBernoulli_real_equiv_image_eq φ.toEquiv p]
  congr 1
  ext S
  let eS : S ≃ (φ.toEquiv '' S) :=
    { toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        obtain ⟨x, hxS, hφx⟩ := y.2
        have hx_eq : x = φ.symm y.1 := by
          rw [← hφx]; exact (φ.symm_apply_apply x).symm
        rwa [← hx_eq]⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  let ψ : (D.induce S).Iso (E.induce (φ.toEquiv '' S)) :=
    { toEquiv := eS
      map_rel_iff' := fun {x y} ↦ by rw [induce_adj, induce_adj]; exact φ.map_rel_iff }
  exact ψ.isHamiltonian_iff

/-- **Hamiltonicity of `p`-biased random induced subtournaments (`o(1)` sequence form)**:
for every `p ∈ (0, 1)` and every integer `t ≥ 1`, there exists a nonnegative sequence
`err : ℕ → ℝ` tending to `0` at `Filter.atTop` such that for every finite vertex type `V` and every
tournament `T : Digraph V` satisfying `⌊(Fintype.card V - 1 - t) / 4⌋ + t ≤ T.minSemidegree`, the
`p`-biased random induced subtournament `T.induce S` under `setBer(Set.univ, p)` is Hamiltonian
with probability at least `1 - (1 - p) ^ t - err (Fintype.card V)`. -/
theorem IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        1 - (1 - (p : ℝ)) ^ t - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  let P : ∀ {V : Type u} [Fintype V], Digraph V → Prop := fun {V} _ D ↦
    ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (D.minSemidegree : ℤ)
  let f : ∀ {V : Type u} [Fintype V], Digraph V → ℝ := fun {V} _ D ↦
    1 - (1 - (p : ℝ)) ^ t -
      (setBer((Set.univ : Set V), p)).real {S : Set V | (D.induce S).IsHamiltonian}
  have hP_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → P D → P E := fun {V W} _ _ {D E} φ hdeg ↦ by
    dsimp only [P] at hdeg ⊢
    rwa [← Fintype.card_congr φ.toEquiv, ← iso_minSemidegree_eq φ]
  have hf_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → f D = f E := fun φ ↦ by
    dsimp only [f]; rw [iso_setBernoulli_isHamiltonian_eq φ p]
  have hev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → P T → f T ≤ σ := by
    intro σ hσ
    obtain ⟨N, hN⟩ := IsTournament.eventually_setBernoulli_isHamiltonian.{u} hp₀ hp₁ ht hσ
    exact ⟨N, fun V _ hcard T hT hdeg ↦ by dsimp only [f]; linarith [hN V hcard T hT hdeg]⟩
  obtain ⟨err, herr_tend, herr_nn, hbound⟩ :=
    IsTournament.exists_tendsto_zero_le_of_eventually hP_iso hf_iso hev
  exact ⟨err, herr_tend, herr_nn, fun V _ T hT hdeg ↦ by
    have h := hbound V T hT hdeg; dsimp only [f] at h; linarith⟩

/-- **Improved `p`-biased Hamiltonicity when `|V| - t ≡ 1 (mod 4)` (`o(1)` sequence form)**:
for every `p ∈ (0, 1)` and every integer `t ≥ 1`, there exists a nonnegative sequence
`err : ℕ → ℝ` tending to `0` at `Filter.atTop` such that for every finite vertex type `V` with
`(Fintype.card V : ℤ) - t ≡ 1 [ZMOD 4]` and every tournament `T : Digraph V` satisfying
`⌊(Fintype.card V - 1 - t) / 4⌋ + t ≤ T.minSemidegree`, `T.induce S` is Hamiltonian under
`setBer(Set.univ, p)` with probability at least `1 - (1 - p) ^ (t + 1) - err (Fintype.card V)`. -/
theorem IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_of_modEq_one
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        (Fintype.card V : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4] →
        1 - (1 - (p : ℝ)) ^ (t + 1) - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  let P : ∀ {V : Type u} [Fintype V], Digraph V → Prop := fun {V} _ D ↦
    ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (D.minSemidegree : ℤ) ∧
      (Fintype.card V : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4]
  let f : ∀ {V : Type u} [Fintype V], Digraph V → ℝ := fun {V} _ D ↦
    1 - (1 - (p : ℝ)) ^ (t + 1) -
      (setBer((Set.univ : Set V), p)).real {S : Set V | (D.induce S).IsHamiltonian}
  have hP_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → P D → P E := fun {V W} _ _ {D E} φ ⟨hdeg, hmod⟩ ↦ by
    have hcard := Fintype.card_congr φ.toEquiv
    exact ⟨by rwa [← hcard, ← iso_minSemidegree_eq φ], by rwa [← hcard]⟩
  have hf_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → f D = f E := fun φ ↦ by
    dsimp only [f]; rw [iso_setBernoulli_isHamiltonian_eq φ p]
  have hev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → P T → f T ≤ σ := by
    intro σ hσ
    obtain ⟨N, hN⟩ :=
      IsTournament.eventually_setBernoulli_isHamiltonian_of_modEq_one.{u} hp₀ hp₁ ht hσ
    exact ⟨N, fun V _ hcard T hT ⟨hdeg, hmod⟩ ↦ by
      dsimp only [f]; linarith [hN V hcard T hT hdeg hmod]⟩
  obtain ⟨err, herr_tend, herr_nn, hbound⟩ :=
    IsTournament.exists_tendsto_zero_le_of_eventually hP_iso hf_iso hev
  exact ⟨err, herr_tend, herr_nn, fun V _ T hT hdeg hmod ↦ by
    have h := hbound V T hT ⟨hdeg, hmod⟩; dsimp only [f] at h; linarith⟩

/-- **Combined `p`-biased Hamiltonicity theorem (single `o(1)` error sequence)**:
for every `p ∈ (0, 1)` and every integer `t ≥ 1`, there exists a single nonnegative sequence
`err : ℕ → ℝ` tending to `0` at `Filter.atTop` that simultaneously witnesses
`1 - (1 - p) ^ t - err |V| ≤ (setBer(Set.univ, p)).real {S | (T.induce S).IsHamiltonian}` for all
finite tournaments satisfying `⌊(|V| - 1 - t) / 4⌋ + t ≤ T.minSemidegree` and the strengthened
bound `1 - (1 - p) ^ (t + 1) - err |V|` whenever `(|V| : ℤ) - t ≡ 1 [ZMOD 4]`. -/
theorem IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_and_modEq_one
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      (∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        1 - (1 - (p : ℝ)) ^ t - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian}) ∧
      (∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        (Fintype.card V : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4] →
        1 - (1 - (p : ℝ)) ^ (t + 1) - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian}) := by
  obtain ⟨err₁, htend₁, hnn₁, h₁⟩ :=
    IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian.{u} hp₀ hp₁ ht
  obtain ⟨err₂, htend₂, hnn₂, h₂⟩ :=
    IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_of_modEq_one.{u} hp₀ hp₁ ht
  refine ⟨fun n ↦ max (err₁ n) (err₂ n), by simpa only [max_self] using htend₁.max htend₂,
    fun n ↦ (hnn₁ n).trans (le_max_left _ _),
    fun V _ T hT hdeg ↦ by
      linarith [h₁ V T hT hdeg, le_max_left (err₁ (Fintype.card V)) (err₂ (Fintype.card V))],
    fun V _ T hT hdeg hmod ↦ by
      linarith [h₂ V T hT hdeg hmod,
        le_max_right (err₁ (Fintype.card V)) (err₂ (Fintype.card V))]⟩

/-- **Integer-parameter `p`-biased Hamiltonicity theorem (`t : ℤ`, `1 ≤ t`)**:
for every `p ∈ (0, 1)` and every integer `t : ℤ` with `1 ≤ t`, there exists a nonnegative sequence
`err : ℕ → ℝ` tending to `0` at `Filter.atTop` satisfying both the general bound
`1 - (1 - p) ^ t - err |V|` and the `(|V| : ℤ) - t ≡ 1 [ZMOD 4]` bound
`1 - (1 - p) ^ (t + 1) - err |V|` for all finite tournaments with
`⌊(|V| - 1 - t) / 4⌋ + t ≤ T.minSemidegree`. -/
theorem IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_int
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℤ} (ht : 1 ≤ t) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      (∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + t ≤ (T.minSemidegree : ℤ) →
        1 - (1 - (p : ℝ)) ^ t - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian}) ∧
      (∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + t ≤ (T.minSemidegree : ℤ) →
        (Fintype.card V : ℤ) - t ≡ 1 [ZMOD 4] →
        1 - (1 - (p : ℝ)) ^ (t + 1) - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian}) := by
  let t₀ : ℕ := t.toNat
  have ht_eq : (t₀ : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have ht₀_ge1 : 1 ≤ t₀ := by omega
  have ht_r : (t₀ : ℝ) = (t : ℝ) := by exact_mod_cast ht_eq
  have hzpow1 : (1 - (p : ℝ)) ^ t = (1 - (p : ℝ)) ^ t₀ := by
    rw [← ht_eq, zpow_natCast]
  have hzpow2 : (1 - (p : ℝ)) ^ (t + 1) = (1 - (p : ℝ)) ^ (t₀ + 1) := by
    have h1 : t + 1 = ((t₀ + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [h1, zpow_natCast]
  obtain ⟨err, htend, hnn, hgen, hmod⟩ :=
    IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_and_modEq_one.{u} hp₀ hp₁ ht₀_ge1
  refine ⟨err, htend, hnn, fun V _ T hT hdeg ↦ ?_, fun V _ T hT hdeg hm ↦ ?_⟩
  · rw [hzpow1]
    exact hgen V T hT (by rwa [ht_r, ht_eq])
  · rw [hzpow2]
    exact hmod V T hT (by rwa [ht_r, ht_eq]) (by rwa [ht_eq])

end MainTheorem

/-! ### 4. Uniformly Random Cyclic Subsets of Tournaments (`p = 1 / 2`) -/

section UniformHalfSpecialCase

/-- **Uniformly random cyclic subsets of tournaments (quantitative form)**:
for every `σ > 0`, there exists `N : ℕ` such that for every finite vertex type `V` with
`N ≤ Fintype.card V` and every tournament `T : Digraph V` satisfying
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, a uniformly random vertex subset `S ⊆ V` sampled
under `setBer(Set.univ, 1 / 2)` induces a Hamiltonian subtournament `T.induce S` with probability
at least `1 / 2 - σ`. -/
theorem IsTournament.eventually_setBernoulli_half_isHamiltonian
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        1 / 2 - σ ≤
          (setBer((Set.univ : Set V), ⟨1 / 2, by norm_num⟩)).real
            {S : Set V | (T.induce S).IsHamiltonian} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp₁ : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨N, hN⟩ := IsTournament.eventually_setBernoulli_isHamiltonian hp₀ hp₁ (t := 1) le_rfl hσ
  refine ⟨N, fun V _ hcard T hT hdeg ↦ ?_⟩
  have hdeg_floor :
      ⌊((Fintype.card V : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋ + ((1 : ℕ) : ℤ) ≤
        (T.minSemidegree : ℤ) := by
    rw [← nat_div_four_eq_floor_sub_two_div_four_add_one]
    exact Int.ofNat_le.mpr hdeg
  have hprob := hN V hcard T hT hdeg_floor
  have hhalf : 1 - (1 - (p : ℝ)) ^ 1 - σ = 1 / 2 - σ := by
    change 1 - (1 - (1 / 2 : ℝ)) ^ 1 - σ = 1 / 2 - σ; norm_num
  rwa [hhalf] at hprob

/-- **Uniformly random cyclic subsets of tournaments (`o(1)` `setBer` sequence form)**:
there exists a nonnegative sequence `err : ℕ → ℝ` tending to `0` at `Filter.atTop` such that for
every finite vertex type `V` and every tournament `T : Digraph V` satisfying
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, the uniform `setBer(Set.univ, 1 / 2)` probability
that `T.induce S` is Hamiltonian is at least `1 / 2 - err (Fintype.card V)`. -/
theorem IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        1 / 2 - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), ⟨1 / 2, by norm_num⟩)).real
            {S : Set V | (T.induce S).IsHamiltonian} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp₁ : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨err, htend, hnn, hbound⟩ :=
    IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian.{u} hp₀ hp₁ (t := 1) le_rfl
  refine ⟨err, htend, hnn, fun V _ T hT hdeg ↦ ?_⟩
  have hdeg_floor :
      ⌊((Fintype.card V : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋ + ((1 : ℕ) : ℤ) ≤
        (T.minSemidegree : ℤ) := by
    rw [← nat_div_four_eq_floor_sub_two_div_four_add_one]
    exact Int.ofNat_le.mpr hdeg
  have hprob := hbound V T hT hdeg_floor
  have hhalf :
      1 - (1 - (p : ℝ)) ^ 1 - err (Fintype.card V) = 1 / 2 - err (Fintype.card V) := by
    change 1 - (1 - (1 / 2 : ℝ)) ^ 1 - err (Fintype.card V) = 1 / 2 - err (Fintype.card V)
    ring
  rwa [hhalf] at hprob

/-- **Uniformly random cyclic subsets of tournaments (combinatorial subset-fraction form)**:
there exists a nonnegative sequence `err : ℕ → ℝ` tending to `0` at `Filter.atTop` such that for
every finite vertex type `V` and every tournament `T : Digraph V` satisfying
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, at least `(1 / 2 - err |V|) * 2 ^ |V|` subsets
`S : Set V` induce a Hamiltonian subtournament `T.induce S`. -/
theorem IsTournament.exists_tendsto_zero_ncard_isHamiltonian_div_two_pow :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        1 / 2 - err (Fintype.card V) ≤
          ({S : Set V | (T.induce S).IsHamiltonian}.ncard : ℝ) /
            (2 : ℝ) ^ Fintype.card V := by
  obtain ⟨err, htend, hnn, hbound⟩ :=
    IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian.{u}
  refine ⟨err, htend, hnn, fun V _ T hT hdeg ↦ ?_⟩
  rw [← setBernoulli_real_univ_half]
  exact hbound V T hT hdeg

end UniformHalfSpecialCase

/-! ### 5. Intended-Domain `[Nontrivial]` Non-Vacuity Witnesses -/

section RotationalMainWitness

private lemma floor_sub_two_le_minSemidegree_rotationalTournament {m : ℕ} (hm : 2 ≤ m) :
    ⌊((Fintype.card (Fin (2 * m + 1)) : ℝ) - 1 - ((2 : ℕ) : ℝ)) / 4⌋ + ((2 : ℕ) : ℤ) ≤
      ((rotationalTournament m).minSemidegree : ℤ) := by
  rw [Fintype.card_fin, minSemidegree_rotationalTournament, int_floor_sub_div_four_eq_ediv]
  omega

/-- **Intended-domain `[Nontrivial]` non-vacuity witness for both residue branches (`t = 2`)**:
there exist `m₁, m₂ ≥ 2` such that `rotationalTournament m₁` (with `m₁` odd, so
`(|V₁| : ℤ) - 2 ≡ 1 [ZMOD 4]`) and `rotationalTournament m₂` (with `m₂` even, so
`¬ ((|V₂| : ℤ) - 2 ≡ 1 [ZMOD 4])`) are genuine nontrivial regular tournaments both satisfying the
semidegree threshold `⌊(|V| - 1 - 2) / 4⌋ + 2 ≤ minSemidegree`, with uniform `p = 1 / 2` sampled
Hamiltonicity probabilities at least `13 / 16` (`1 - (1 / 2) ^ 3 - 1 / 16`) and `11 / 16`
(`1 - (1 / 2) ^ 2 - 1 / 16`), respectively. -/
theorem exists_nontrivial_rotationalTournament_main_witness :
    ∃ (m₁ m₂ : ℕ)
      (_ : Nontrivial (Fin (2 * m₁ + 1))) (_ : Nontrivial (Fin (2 * m₂ + 1))),
      2 ≤ m₁ ∧ 2 ≤ m₂ ∧
      (rotationalTournament m₁).IsTournament ∧
      (rotationalTournament m₂).IsTournament ∧
      ⌊((Fintype.card (Fin (2 * m₁ + 1)) : ℝ) - 1 - ((2 : ℕ) : ℝ)) / 4⌋ + ((2 : ℕ) : ℤ) ≤
        ((rotationalTournament m₁).minSemidegree : ℤ) ∧
      ⌊((Fintype.card (Fin (2 * m₂ + 1)) : ℝ) - 1 - ((2 : ℕ) : ℝ)) / 4⌋ + ((2 : ℕ) : ℤ) ≤
        ((rotationalTournament m₂).minSemidegree : ℤ) ∧
      ((Fintype.card (Fin (2 * m₁ + 1)) : ℤ) - ((2 : ℕ) : ℤ) ≡ 1 [ZMOD 4]) ∧
      ¬ ((Fintype.card (Fin (2 * m₂ + 1)) : ℤ) - ((2 : ℕ) : ℤ) ≡ 1 [ZMOD 4]) ∧
      (13 / 16 : ℝ) ≤
        (setBer((Set.univ : Set (Fin (2 * m₁ + 1))), ⟨1 / 2, by norm_num⟩)).real
          {S : Set (Fin (2 * m₁ + 1)) | ((rotationalTournament m₁).induce S).IsHamiltonian} ∧
      (11 / 16 : ℝ) ≤
        (setBer((Set.univ : Set (Fin (2 * m₂ + 1))), ⟨1 / 2, by norm_num⟩)).real
          {S : Set (Fin (2 * m₂ + 1)) | ((rotationalTournament m₂).induce S).IsHamiltonian} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp₁ : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨N₁, hN₁⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_modEq_one
      hp₀ hp₁ (t := 2) (by omega) (σ := 1 / 16) (by norm_num)
  obtain ⟨N₂, hN₂⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian
      hp₀ hp₁ (t := 2) (by omega) (σ := 1 / 16) (by norm_num)
  let r : ℕ := max 2 (max N₁ N₂)
  let m₁ : ℕ := 2 * r + 1
  let m₂ : ℕ := 2 * r
  have hr2 : 2 ≤ r := le_max_left _ _
  have hm₁_ge2 : 2 ≤ m₁ := by omega
  have hm₂_ge2 : 2 ≤ m₂ := by omega
  have hN₁_le : N₁ ≤ Fintype.card (Fin (2 * m₁ + 1)) := by
    rw [Fintype.card_fin]
    have : N₁ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hN₂_le : N₂ ≤ Fintype.card (Fin (2 * m₂ + 1)) := by
    rw [Fintype.card_fin]
    have : N₂ ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hnt₁ : Nontrivial (Fin (2 * m₁ + 1)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hnt₂ : Nontrivial (Fin (2 * m₂ + 1)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hdeg₁ := floor_sub_two_le_minSemidegree_rotationalTournament hm₁_ge2
  have hdeg₂ := floor_sub_two_le_minSemidegree_rotationalTournament hm₂_ge2
  have hmod₁ : (Fintype.card (Fin (2 * m₁ + 1)) : ℤ) - ((2 : ℕ) : ℤ) ≡ 1 [ZMOD 4] := by
    rw [Fintype.card_fin]
    change (((2 * (2 * r + 1) + 1 : ℕ) : ℤ) - 2) % 4 = 1 % 4
    omega
  have hmod₂ : ¬ ((Fintype.card (Fin (2 * m₂ + 1)) : ℤ) - ((2 : ℕ) : ℤ) ≡ 1 [ZMOD 4]) := by
    rw [Fintype.card_fin]
    change ¬ ((((2 * (2 * r) + 1 : ℕ) : ℤ) - 2) % 4 = 1 % 4)
    omega
  have hprob₁ := hN₁ (Fin (2 * m₁ + 1)) hN₁_le (rotationalTournament m₁)
    (isTournament_rotationalTournament m₁) hdeg₁ hmod₁
  have hprob₂ := hN₂ (Fin (2 * m₂ + 1)) hN₂_le (rotationalTournament m₂)
    (isTournament_rotationalTournament m₂) hdeg₂
  have hc₁ : (13 / 16 : ℝ) = 1 - (1 - (p : ℝ)) ^ (2 + 1) - 1 / 16 := by
    change (13 / 16 : ℝ) = 1 - (1 - (1 / 2 : ℝ)) ^ 3 - 1 / 16; norm_num
  have hc₂ : (11 / 16 : ℝ) = 1 - (1 - (p : ℝ)) ^ 2 - 1 / 16 := by
    change (11 / 16 : ℝ) = 1 - (1 - (1 / 2 : ℝ)) ^ 2 - 1 / 16; norm_num
  exact ⟨m₁, m₂, hnt₁, hnt₂, hm₁_ge2, hm₂_ge2,
    isTournament_rotationalTournament m₁, isTournament_rotationalTournament m₂,
    hdeg₁, hdeg₂, hmod₁, hmod₂, hc₁ ▸ hprob₁, hc₂ ▸ hprob₂⟩

end RotationalMainWitness

end Papers.arxiv_2508_03634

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
public import Papers.arxiv_2508_03634.GoodPartition

import Papers.arxiv_2508_03634.DegreeConcentration
import Papers.arxiv_2508_03634.MainTheorem

/-!
# Extremal Constructions and Tightness for Cyclic Subsets of Tournaments (`arXiv:2508.03634`)

This module formalizes the extremal tournament constructions and random-subset Hamiltonicity upper
bounds demonstrating sharpness of the minimum-semidegree assumption and of the asymptotic
probability bounds in Hunter, Liu, Milojević, and Sudakov, *Cyclic subsets of tournaments*
(`arXiv:2508.03634`, Section 1):

1. **Below-threshold disjoint-join sharpness (`n = 4 * k + 2`, `δ^0(T) = k < ⌊(n + 2) / 4⌋`)**:
   if `((D₁.dijoin D₂).induce S).IsHamiltonian`, then `Sum.inl ⁻¹' S = ∅ ∨ Sum.inr ⁻¹' S = ∅`
   (`preimage_eq_empty_or_eq_empty_of_isHamiltonian_induce_dijoin`), yielding the
   `setBer(Set.univ, p)` upper bound `2 * (1 - p) ^ (2 * k + 1)` on
   `(rotationalTournament k).dijoin (rotationalTournament k)`
   (`setBernoulli_real_isHamiltonian_dijoin_rotationalTournament_le`), `(1 / 2) ^ (2 * k)`
   at `p = 1 / 2` (`setBernoulli_half_isHamiltonian_dijoin_rotationalTournament_le`), and
   convergence to `0` as `k → ∞`
   (`tendsto_setBernoulli_isHamiltonian_dijoin_rotationalTournament`,
   `tendsto_setBernoulli_half_isHamiltonian_dijoin_rotationalTournament`).
2. **Half-regular tournaments on arbitrary finite cardinalities**:
   `halfRegularTournament m` on `Fin m`, pulled back from `rotationalTournament (m / 2)`
   along `Fin.castLE`, with `IsTournament` (`isTournament_halfRegularTournament`) and exact
   minimum outdegree, minimum indegree, and minimum semidegree `(m - 1) / 2` for `1 ≤ m`
   (`minOutDegree_halfRegularTournament`, `minInDegree_halfRegularTournament`,
   `minSemidegree_halfRegularTournament`).
3. **General cyclic 3-part extremal tournaments**:
   `cyclicThreePartTournament a b x` on `Fin a ⊕ Fin b ⊕ Fin x` with cross-arcs directed
   cyclically `Fin a → Fin b → Fin x → Fin a`, exact minimum semidegree `(a - 1) / 2 + x` when
   `1 ≤ a ≤ b` and `(a - 1) / 2 + x ≤ a` (`minSemidegree_cyclicThreePartTournament`),
   exact connector iff characterizations when `S` meets both `Fin a` and `Fin b`
   (`preimage_inr_inr_nonempty_of_isHamiltonian_cyclicThreePartTournament`,
   `isHamiltonian_cyclicThreePartTournament_iff`,
   `mem_unit_of_isHamiltonian_cyclicConnectorTournament`,
   `isHamiltonian_cyclicConnectorTournament_iff`), general
   `p`-biased upper bound `1 - (1 - p) ^ x + (1 - p) ^ a + (1 - p) ^ b`
   (`setBernoulli_real_isHamiltonian_cyclicThreePartTournament_le`), and the `t = 1`
   specialization to `cyclicConnectorTournament k` (`≤ p + 2 * (1 - p) ^ (2 * k + 1)`, and
   `≤ 1 / 2 + (1 / 2) ^ (2 * k)` at `p = 1 / 2`).
4. **Tightness across both congruence regimes of the main theorem and `main.tex:124` erratum**:
   explicit `n`-vertex constructions and `o(1)` sequence theorems on `Digraph (Fin n)` achieving
   `⌊(n - 1 - t) / 4⌋ + t = δ^0(T)` with random Hamiltonicity probability at most
   `1 - (1 - p) ^ t + o(1)` when `n - t ≢ 1 (mod 4)`
   (`tightness_cyclicThreePartTournament_not_modEq_one`,
   `exists_tendsto_zero_tightness_not_modEq_one`) and at most
   `1 - (1 - p) ^ (t + 1) + o(1)` when `n - t ≡ 1 (mod 4)`
   (`tightness_cyclicThreePartTournament_modEq_one`,
   `exists_tendsto_zero_tightness_modEq_one`), intended-domain witnesses
   (`exists_tightness_tournament_witnesses`), and the disproof and sharp repair for the
   parenthetical residue class `n = 4k + 1` versus `n = 4k + 2` at `p = 1 / 2`
   (`exists_tournament_four_mul_add_one_setBernoulli_half_le`,
   `exists_tendsto_zero_tightness_four_mul_add_one`,
   `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian_of_four_mul_add_two`,
   `exists_tournament_four_mul_add_two_setBernoulli_half_le`).

## Main declarations

- `preimage_eq_empty_or_eq_empty_of_isHamiltonian_induce_dijoin`,
  `setBernoulli_real_isHamiltonian_induce_dijoin_le`,
  `setBernoulli_real_isHamiltonian_dijoin_rotationalTournament_le`,
  `setBernoulli_half_isHamiltonian_dijoin_rotationalTournament_le`,
  `tendsto_setBernoulli_isHamiltonian_dijoin_rotationalTournament`,
  `tendsto_setBernoulli_half_isHamiltonian_dijoin_rotationalTournament`
- `halfRegularTournament`, `isTournament_halfRegularTournament`,
  `minOutDegree_halfRegularTournament`, `minInDegree_halfRegularTournament`,
  `minSemidegree_halfRegularTournament`
- `cyclicThreePartTournament`, `isTournament_cyclicThreePartTournament`,
  `minSemidegree_cyclicThreePartTournament`,
  `preimage_inr_inr_nonempty_of_isHamiltonian_cyclicThreePartTournament`,
  `isHamiltonian_cyclicThreePartTournament_iff`,
  `setBernoulli_real_isHamiltonian_cyclicThreePartTournament_le`,
  `mem_unit_of_isHamiltonian_cyclicConnectorTournament`,
  `isHamiltonian_cyclicConnectorTournament_iff`,
  `setBernoulli_real_isHamiltonian_cyclicConnectorTournament_le`,
  `setBernoulli_half_isHamiltonian_cyclicConnectorTournament_le`
- `tightness_cyclicThreePartTournament_not_modEq_one`,
  `exists_tendsto_zero_tightness_not_modEq_one`,
  `tightness_cyclicThreePartTournament_modEq_one`,
  `exists_tendsto_zero_tightness_modEq_one`,
  `exists_tightness_tournament_witnesses`,
  `exists_tournament_four_mul_add_one_setBernoulli_half_le`,
  `exists_tendsto_zero_tightness_four_mul_add_one`,
  `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian_of_four_mul_add_two`,
  `exists_tournament_four_mul_add_two_setBernoulli_half_le`

## Source correspondence

- `main.tex`:
  - Section 1, lines 122–123 (below-threshold sharpness of `\label{thm:special_1}` on `n = 4k + 2`
    vertices with `δ^0(T) = k < ⌊(n + 2) / 4⌋`):
    `preimage_eq_empty_or_eq_empty_of_isHamiltonian_induce_dijoin`,
    `setBernoulli_real_isHamiltonian_induce_dijoin_le`,
    `setBernoulli_real_isHamiltonian_dijoin_rotationalTournament_le`,
    `setBernoulli_half_isHamiltonian_dijoin_rotationalTournament_le`,
    `tendsto_setBernoulli_isHamiltonian_dijoin_rotationalTournament`,
    `tendsto_setBernoulli_half_isHamiltonian_dijoin_rotationalTournament`.
  - Section 1, lines 124–125 (`1 / 2 + o(1)` sharpness of `\label{thm:special_1}` on `n = 4k + 3`
    vertices with `δ^0(T) = k + 1 = ⌊(n + 2) / 4⌋`, exact connector iff, and the corrected
    `n = 4k + 2` exception at `3 / 4 ± o(1)`):
    `mem_unit_of_isHamiltonian_cyclicConnectorTournament`,
    `isHamiltonian_cyclicConnectorTournament_iff`,
    `setBernoulli_real_isHamiltonian_cyclicConnectorTournament_le`,
    `setBernoulli_half_isHamiltonian_cyclicConnectorTournament_le`,
    `exists_tournament_four_mul_add_one_setBernoulli_half_le`,
    `exists_tendsto_zero_tightness_four_mul_add_one`,
    `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian_of_four_mul_add_two`,
    `exists_tournament_four_mul_add_two_setBernoulli_half_le`.
  - Section 1, lines 270–274 and 282–285 (tightness of `\label{thm:main}` for `n - t ≢ 1 (mod 4)`
    at `1 - (1 - p) ^ t + o(1)` and for `n - t ≡ 1 (mod 4)` at `1 - (1 - p) ^ (t + 1) + o(1)`):
    `halfRegularTournament`, `minSemidegree_halfRegularTournament`,
    `cyclicThreePartTournament`, `minSemidegree_cyclicThreePartTournament`,
    `preimage_inr_inr_nonempty_of_isHamiltonian_cyclicThreePartTournament`,
    `isHamiltonian_cyclicThreePartTournament_iff`,
    `setBernoulli_real_isHamiltonian_cyclicThreePartTournament_le`,
    `tightness_cyclicThreePartTournament_not_modEq_one`,
    `exists_tendsto_zero_tightness_not_modEq_one`,
    `tightness_cyclicThreePartTournament_modEq_one`,
    `exists_tendsto_zero_tightness_modEq_one`,
    `exists_tightness_tournament_witnesses`.

## Formalization Notes

- `main.tex`, line 124 (`arXiv:2508.03634v1`): the parenthetical
  remark states that the constant `1 / 2` in `\label{thm:special_1}` cannot be improved "(unless
  `n = 4k + 1`, as we will see later)". By `\label{thm:main}` at `t = 1`, the improved bound
  `1 - (1 - 1 / 2) ^ 2 - o(1) = 3 / 4 - o(1)` occurs when `n - 1 ≡ 1 (mod 4)`, i.e. `n = 4k + 2`
  rather than `n = 4k + 1`. On `n = 4k + 1` (`k ≥ 2`),
  `exists_tournament_four_mul_add_one_setBernoulli_half_le` and
  `exists_tendsto_zero_tightness_four_mul_add_one` construct Hamiltonian tournaments with
  `δ^0(T) = (4 * k + 1 + 2) / 4 = k` whose uniform random induced Hamiltonicity probability is at
  most `1 / 2 + 2 * (1 / 2) ^ (2 * k) = 1 / 2 + o(1)`. On the repaired residue class `n = 4k + 2`,
  `IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian_of_four_mul_add_two` establishes
  the `3 / 4 - o(1)` lower bound and `exists_tournament_four_mul_add_two_setBernoulli_half_le`
  provides the matching `3 / 4 + 2 * (1 / 2) ^ (2 * k)` upper bound for `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2508_03634

open Digraph Filter Finset Function MeasureTheory ProbabilityTheory Relation Set
open scoped ProbabilityTheory

universe u

/-! ### 1. Below-Threshold Disjoint-Join Random-Subset Upper Bounds -/

section DijoinTightness

private lemma mem_range_inr_of_reflTransGen_induce_dijoin {V W : Type*} {D₁ : Digraph V}
    {D₂ : Digraph W} {S : Set (V ⊕ W)} {x y : S}
    (hwalk : ReflTransGen ((D₁.dijoin D₂).induce S).Adj x y)
    (hx : x.1 ∈ Set.range (Sum.inr : W → V ⊕ W)) :
    y.1 ∈ Set.range (Sum.inr : W → V ⊕ W) := by
  induction hwalk with
  | refl => exact hx
  | @tail u v _ huv ih =>
    obtain ⟨w, hw⟩ := ih
    have hadj : (D₁.dijoin D₂).Adj u.1 v.1 := induce_adj.mp huv
    rw [← hw] at hadj
    rcases hv : v.1 with a | w'
    · rw [hv] at hadj
      exact ((dijoin_adj_inr_inl D₁ D₂ w a).mp hadj).elim
    · exact ⟨w', rfl⟩

/-- In any disjoint join `D₁.dijoin D₂`, if the induced subdigraph on `S : Set (V ⊕ W)` is
Hamiltonian, then `S` is disjoint from at least one of the two summands (`Sum.inl ⁻¹' S = ∅` or
`Sum.inr ⁻¹' S = ∅`), since no directed arc crosses from the right summand back to the left. -/
theorem preimage_eq_empty_or_eq_empty_of_isHamiltonian_induce_dijoin
    {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W} {S : Set (V ⊕ W)}
    (hHam : ((D₁.dijoin D₂).induce S).IsHamiltonian) :
    (Sum.inl ⁻¹' S) = ∅ ∨ (Sum.inr ⁻¹' S) = ∅ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hnot
  have hwalk := hHam.isStronglyConnected.reflTransGen ⟨.inr b, hb⟩ ⟨.inl a, ha⟩
  obtain ⟨w, hw⟩ := mem_range_inr_of_reflTransGen_induce_dijoin hwalk ⟨b, rfl⟩
  exact Sum.inr_ne_inl hw

/-- Under `setBer((Set.univ : Set (V ⊕ W)), p)` on finite vertex types `V` and `W`, the probability
that `(D₁.dijoin D₂).induce S` is Hamiltonian is at most
`(1 - p) ^ Fintype.card V + (1 - p) ^ Fintype.card W`. -/
theorem setBernoulli_real_isHamiltonian_induce_dijoin_le
    {V W : Type*} [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W) (p : unitInterval) :
    (setBer((Set.univ : Set (V ⊕ W)), p)).real
      {S : Set (V ⊕ W) | ((D₁.dijoin D₂).induce S).IsHamiltonian} ≤
      (1 - (p : ℝ)) ^ Fintype.card V + (1 - (p : ℝ)) ^ Fintype.card W := by
  let A : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let B : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hsub : {S : Set (V ⊕ W) | ((D₁.dijoin D₂).induce S).IsHamiltonian} ⊆
      {S : Set (V ⊕ W) | Disjoint (A : Set (V ⊕ W)) S} ∪
        {S : Set (V ⊕ W) | Disjoint (B : Set (V ⊕ W)) S} := by
    intro S hS
    rcases preimage_eq_empty_or_eq_empty_of_isHamiltonian_induce_dijoin hS with hA | hB
    · refine .inl (Set.disjoint_left.mpr fun x hxA hxS ↦ ?_)
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hxA)
      exact Set.eq_empty_iff_forall_notMem.mp hA a hxS
    · refine .inr (Set.disjoint_left.mpr fun x hxB hxS ↦ ?_)
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hxB)
      exact Set.eq_empty_iff_forall_notMem.mp hB b hxS
  calc
    (setBer((Set.univ : Set (V ⊕ W)), p)).real
        {S : Set (V ⊕ W) | ((D₁.dijoin D₂).induce S).IsHamiltonian}
      ≤ (setBer((Set.univ : Set (V ⊕ W)), p)).real
          ({S | Disjoint (A : Set (V ⊕ W)) S} ∪ {S | Disjoint (B : Set (V ⊕ W)) S}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (setBer((Set.univ : Set (V ⊕ W)), p)).real {S | Disjoint (A : Set (V ⊕ W)) S} +
          (setBer((Set.univ : Set (V ⊕ W)), p)).real {S | Disjoint (B : Set (V ⊕ W)) S} :=
        measureReal_union_le _ _
    _ = (1 - (p : ℝ)) ^ Fintype.card V + (1 - (p : ℝ)) ^ Fintype.card W := by
        rw [setBernoulli_real_disjoint_finset p (Set.subset_univ _),
          setBernoulli_real_disjoint_finset p (Set.subset_univ _)]
        simp [A, B]

/-- **Below-threshold random-subset upper bound (`p`-biased)**: on the `4 * k + 2`-vertex tournament
`(rotationalTournament k).dijoin (rotationalTournament k)` of minimum semidegree
`k = ((4 * k + 2) + 2) / 4 - 1`, a `p`-biased random vertex subset induces a Hamiltonian
subtournament with probability at most `2 * (1 - p) ^ (2 * k + 1)`. -/
theorem setBernoulli_real_isHamiltonian_dijoin_rotationalTournament_le
    (k : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1))), p)).real
      {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) |
        (((rotationalTournament k).dijoin (rotationalTournament k)).induce S).IsHamiltonian} ≤
      2 * (1 - (p : ℝ)) ^ (2 * k + 1) := by
  have h := setBernoulli_real_isHamiltonian_induce_dijoin_le
    (rotationalTournament k) (rotationalTournament k) p
  rw [Fintype.card_fin] at h
  linarith

/-- **Below-threshold random-subset upper bound (uniform `p = 1 / 2`)**: on
`(rotationalTournament k).dijoin (rotationalTournament k)`, a uniformly random vertex subset induces
a Hamiltonian subtournament with probability at most `(1 / 2) ^ (2 * k)`. -/
theorem setBernoulli_half_isHamiltonian_dijoin_rotationalTournament_le (k : ℕ) :
    (setBer((Set.univ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1))),
      ⟨1 / 2, by norm_num⟩)).real
      {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) |
        (((rotationalTournament k).dijoin (rotationalTournament k)).induce S).IsHamiltonian} ≤
      (1 / 2 : ℝ) ^ (2 * k) := by
  have h := setBernoulli_real_isHamiltonian_dijoin_rotationalTournament_le k ⟨1 / 2, by norm_num⟩
  have hpow : 2 * (1 - ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ)) ^ (2 * k + 1) =
      (1 / 2 : ℝ) ^ (2 * k) := by
    change 2 * (1 - (1 / 2 : ℝ)) ^ (2 * k + 1) = (1 / 2 : ℝ) ^ (2 * k)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
    ring
  exact h.trans_eq hpow

/-- For every `p ∈ (0, 1]`, the `p`-biased random induced Hamiltonicity probability of the
below-threshold `4 * k + 2`-vertex tournament
`(rotationalTournament k).dijoin (rotationalTournament k)` tends to `0` as `k → ∞`. -/
theorem tendsto_setBernoulli_isHamiltonian_dijoin_rotationalTournament
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (setBer((Set.univ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1))), p)).real
          {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) |
            (((rotationalTournament k).dijoin (rotationalTournament k)).induce S).IsHamiltonian})
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 - (p : ℝ)) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2) (by linarith)
  have hlin : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hupper : Filter.Tendsto (fun k : ℕ ↦ 2 * (1 - (p : ℝ)) ^ (2 * k + 1))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (hpow.comp hlin).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ measureReal_nonneg)
    (fun k ↦ setBernoulli_real_isHamiltonian_dijoin_rotationalTournament_le k p)

/-- Under the uniform subset measure `p = 1 / 2`, the random induced Hamiltonicity probability of
`(rotationalTournament k).dijoin (rotationalTournament k)` tends to `0` as `k → ∞`. -/
theorem tendsto_setBernoulli_half_isHamiltonian_dijoin_rotationalTournament :
    Filter.Tendsto
      (fun k : ℕ ↦
        (setBer((Set.univ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1))),
          ⟨1 / 2, by norm_num⟩)).real
          {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) |
            (((rotationalTournament k).dijoin (rotationalTournament k)).induce S).IsHamiltonian})
      Filter.atTop (nhds 0) :=
  tendsto_setBernoulli_isHamiltonian_dijoin_rotationalTournament
    (show (0 : ℝ) < (⟨1 / 2, by norm_num⟩ : unitInterval) by change (0 : ℝ) < 1 / 2; norm_num)

end DijoinTightness

/-! ### 2. Half-Regular Tournaments on `Fin m` -/

section HalfRegularTournament

/-- The half-regular tournament on `Fin m`, obtained by pulling back `rotationalTournament (m / 2)`
along `Fin.castLE _ : Fin m → Fin (2 * (m / 2) + 1)` so that every vertex has outdegree and indegree
at least `(m - 1) / 2`. -/
def halfRegularTournament (m : ℕ) : Digraph (Fin m) where
  Adj u v :=
    (rotationalTournament (m / 2)).Adj (Fin.castLE (by omega) u) (Fin.castLE (by omega) v)

/-- Definitional unfolding of `halfRegularTournament`. -/
lemma halfRegularTournament_def (m : ℕ) :
    halfRegularTournament m =
      ⟨fun u v ↦
        (rotationalTournament (m / 2)).Adj (Fin.castLE (by omega) u) (Fin.castLE (by omega) v)⟩ :=
  by rfl

/-- Adjacency characterization for `halfRegularTournament`. -/
@[simp, grind =]
theorem halfRegularTournament_adj (m : ℕ) (u v : Fin m) :
    (halfRegularTournament m).Adj u v ↔
      (rotationalTournament (m / 2)).Adj (Fin.castLE (by omega) u) (Fin.castLE (by omega) v) := by
  rfl

/-- Decidable adjacency instance for `halfRegularTournament`. -/
instance instDecidableRelHalfRegularTournamentAdj (m : ℕ) :
    DecidableRel (halfRegularTournament m).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((rotationalTournament (m / 2)).Adj
      (Fin.castLE (by omega) u) (Fin.castLE (by omega) v)))

/-- For every `m : ℕ`, `halfRegularTournament m` is a tournament on `Fin m`. -/
theorem isTournament_halfRegularTournament (m : ℕ) : (halfRegularTournament m).IsTournament := by
  have hrot := isTournament_rotationalTournament (m / 2)
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun u hu ↦ hrot.isLoopless.not_adj_self _ hu, fun u v hne ↦ ?_⟩
  exact hrot.adj_iff_not_adj ((Fin.castLE_injective _).ne hne)

private lemma ncard_preimage_castLE_rotational {m : ℕ} (hm : 1 ≤ m)
    (S : Set (Fin (2 * (m / 2) + 1))) (hcard : S.ncard = m / 2) :
    (m - 1) / 2 ≤ ((Fin.castLE (by omega) : Fin m → Fin (2 * (m / 2) + 1)) ⁻¹' S).ncard ∧
      (m % 2 = 0 → (⟨2 * (m / 2), by omega⟩ : Fin (2 * (m / 2) + 1)) ∈ S →
        ((Fin.castLE (by omega) : Fin m → Fin (2 * (m / 2) + 1)) ⁻¹' S).ncard = (m - 1) / 2) ∧
      (m % 2 ≠ 0 →
        ((Fin.castLE (by omega) : Fin m → Fin (2 * (m / 2) + 1)) ⁻¹' S).ncard = (m - 1) / 2) := by
  let f : Fin m → Fin (2 * (m / 2) + 1) := Fin.castLE (by omega)
  have hf : Function.Injective f := Fin.castLE_injective _
  have himg_card : (f ⁻¹' S).ncard = (f '' (f ⁻¹' S)).ncard :=
    (Set.ncard_image_of_injective _ hf).symm
  change (m - 1) / 2 ≤ (f ⁻¹' S).ncard ∧
    (m % 2 = 0 → (⟨2 * (m / 2), by omega⟩ : Fin (2 * (m / 2) + 1)) ∈ S →
      (f ⁻¹' S).ncard = (m - 1) / 2) ∧
    (m % 2 ≠ 0 → (f ⁻¹' S).ncard = (m - 1) / 2)
  by_cases hpar : m % 2 = 0
  · let z : Fin (2 * (m / 2) + 1) := ⟨2 * (m / 2), by omega⟩
    have hrange : Set.range f = ({z} : Set (Fin (2 * (m / 2) + 1)))ᶜ := by
      ext w
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨u, hu⟩ hwz ↦ ?_, fun hwz ↦ ?_⟩
      · have hval : u.val = 2 * (m / 2) := by simpa [f, z] using congrArg Fin.val (hu.trans hwz)
        omega
      · have hw_ne : w.val ≠ 2 * (m / 2) := fun h ↦ hwz (Fin.ext h)
        exact ⟨⟨w.val, by omega⟩, Fin.ext rfl⟩
    have himg : f '' (f ⁻¹' S) = S \ {z} := by
      rw [Set.image_preimage_eq_inter_range, hrange, Set.sdiff_eq]
    have hsub : S ⊆ insert z (S \ {z}) := fun w hw ↦ by
      by_cases hwz : w = z
      exacts [.inl hwz, .inr ⟨hw, hwz⟩]
    have hle : m / 2 ≤ (S \ {z}).ncard + 1 := by
      calc
        m / 2 = S.ncard := hcard.symm
        _ ≤ (insert z (S \ {z})).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (S \ {z}).ncard + 1 := Set.ncard_insert_le z (S \ {z})
    refine ⟨?_, fun _ hzS ↦ ?_, fun hodd ↦ (hodd hpar).elim⟩
    · rw [himg_card, himg]; omega
    · rw [himg_card, himg, Set.ncard_sdiff_singleton_of_mem hzS, hcard]; omega
  · have hrange : Set.range f = Set.univ := by
      ext w
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨w.val, by omega⟩, Fin.ext rfl⟩⟩
    rw [himg_card, Set.image_preimage_eq_inter_range, hrange, Set.inter_univ, hcard]
    exact ⟨by omega, fun h0 ↦ (hpar h0).elim, fun _ ↦ by omega⟩

/-- For every `m ≥ 1`, `halfRegularTournament m` has minimum outdegree `(m - 1) / 2`. -/
theorem minOutDegree_halfRegularTournament {m : ℕ} (hm : 1 ≤ m) :
    (halfRegularTournament m).minOutDegree = (m - 1) / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hout_all : ∀ u : Fin m,
      (m - 1) / 2 ≤ (halfRegularTournament m).outDegree u := fun u ↦ by
    rw [outDegree_eq_ncard]
    exact (ncard_preimage_castLE_rotational hm
      ((rotationalTournament (m / 2)).outNeighborSet (Fin.castLE (by omega) u))
      (by rw [← outDegree_eq_ncard, outDegree_rotationalTournament])).1
  refine le_antisymm ?_ (le_minOutDegree_iff.mpr hout_all)
  by_cases hpar : m % 2 = 0
  · let u₁ : Fin m := ⟨2 * (m / 2) - 1, by omega⟩
    have hadj : (rotationalTournament (m / 2)).Adj
        (Fin.castLE (by omega) u₁) ⟨2 * (m / 2), by omega⟩ := by
      rw [rotationalTournament_adj]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [u₁] at this; omega, ?_⟩
      dsimp only [Fin.val_castLE, u₁]
      rw [show 2 * (m / 2) + (2 * (m / 2) + 1) - (2 * (m / 2) - 1) =
          1 + (2 * (m / 2) + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have heq : (halfRegularTournament m).outDegree u₁ = (m - 1) / 2 := by
      rw [outDegree_eq_ncard]
      exact (ncard_preimage_castLE_rotational hm
        ((rotationalTournament (m / 2)).outNeighborSet (Fin.castLE (by omega) u₁))
        (by rw [← outDegree_eq_ncard, outDegree_rotationalTournament])).2.1 hpar hadj
    exact ((halfRegularTournament m).minOutDegree_le u₁).trans_eq heq
  · let u₀ : Fin m := ⟨0, hm⟩
    have heq : (halfRegularTournament m).outDegree u₀ = (m - 1) / 2 := by
      rw [outDegree_eq_ncard]
      exact (ncard_preimage_castLE_rotational hm
        ((rotationalTournament (m / 2)).outNeighborSet (Fin.castLE (by omega) u₀))
        (by rw [← outDegree_eq_ncard, outDegree_rotationalTournament])).2.2 hpar
    exact ((halfRegularTournament m).minOutDegree_le u₀).trans_eq heq

/-- For every `m ≥ 1`, `halfRegularTournament m` has minimum indegree `(m - 1) / 2`. -/
theorem minInDegree_halfRegularTournament {m : ℕ} (hm : 1 ≤ m) :
    (halfRegularTournament m).minInDegree = (m - 1) / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hin_all : ∀ u : Fin m,
      (m - 1) / 2 ≤ (halfRegularTournament m).inDegree u := fun u ↦ by
    rw [inDegree_eq_ncard]
    exact (ncard_preimage_castLE_rotational hm
      ((rotationalTournament (m / 2)).inNeighborSet (Fin.castLE (by omega) u))
      (by rw [← inDegree_eq_ncard, inDegree_rotationalTournament])).1
  refine le_antisymm ?_ (le_minInDegree_iff.mpr hin_all)
  let u₀ : Fin m := ⟨0, hm⟩
  by_cases hpar : m % 2 = 0
  · have hadj : (rotationalTournament (m / 2)).Adj
        ⟨2 * (m / 2), by omega⟩ (Fin.castLE (by omega) u₀) := by
      rw [rotationalTournament_adj]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [u₀] at this; omega, ?_⟩
      dsimp only [Fin.val_castLE, u₀]
      rw [show 0 + (2 * (m / 2) + 1) - 2 * (m / 2) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    have heq : (halfRegularTournament m).inDegree u₀ = (m - 1) / 2 := by
      rw [inDegree_eq_ncard]
      exact (ncard_preimage_castLE_rotational hm
        ((rotationalTournament (m / 2)).inNeighborSet (Fin.castLE (by omega) u₀))
        (by rw [← inDegree_eq_ncard, inDegree_rotationalTournament])).2.1 hpar hadj
    exact ((halfRegularTournament m).minInDegree_le u₀).trans_eq heq
  · have heq : (halfRegularTournament m).inDegree u₀ = (m - 1) / 2 := by
      rw [inDegree_eq_ncard]
      exact (ncard_preimage_castLE_rotational hm
        ((rotationalTournament (m / 2)).inNeighborSet (Fin.castLE (by omega) u₀))
        (by rw [← inDegree_eq_ncard, inDegree_rotationalTournament])).2.2 hpar
    exact ((halfRegularTournament m).minInDegree_le u₀).trans_eq heq

/-- For every `m ≥ 1`, `halfRegularTournament m` achieves minimum semidegree `(m - 1) / 2`. -/
theorem minSemidegree_halfRegularTournament {m : ℕ} (hm : 1 ≤ m) :
    (halfRegularTournament m).minSemidegree = (m - 1) / 2 := by
  rw [minSemidegree_def, minOutDegree_halfRegularTournament hm,
    minInDegree_halfRegularTournament hm, min_self]

end HalfRegularTournament

/-! ### 3. General Cyclic 3-Part Extremal Tournaments -/

section CyclicThreePartTournament

/-- The cyclic 3-part extremal tournament on `Fin a ⊕ Fin b ⊕ Fin x`, placing
`halfRegularTournament a` on `Fin a`, `halfRegularTournament b` on `Fin b`, the transitive
tournament `ofLinearOrder inferInstance` on `Fin x`, and directing all cross-arcs cyclically
`Fin a → Fin b → Fin x → Fin a`. -/
def cyclicThreePartTournament (a b x : ℕ) : Digraph (Fin a ⊕ Fin b ⊕ Fin x) where
  Adj u v :=
    match u, v with
    | .inl a₁, .inl a₂ => (halfRegularTournament a).Adj a₁ a₂
    | .inr (.inl b₁), .inr (.inl b₂) => (halfRegularTournament b).Adj b₁ b₂
    | .inr (.inr x₁), .inr (.inr x₂) =>
        (ofLinearOrder (inferInstance : LinearOrder (Fin x))).Adj x₁ x₂
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inl _ => True
    | _, _ => False

/-- Definitional unfolding of `cyclicThreePartTournament`. -/
lemma cyclicThreePartTournament_def (a b x : ℕ) :
    cyclicThreePartTournament a b x =
      ⟨fun u v ↦
        match u, v with
        | .inl a₁, .inl a₂ => (halfRegularTournament a).Adj a₁ a₂
        | .inr (.inl b₁), .inr (.inl b₂) => (halfRegularTournament b).Adj b₁ b₂
        | .inr (.inr x₁), .inr (.inr x₂) =>
            (ofLinearOrder (inferInstance : LinearOrder (Fin x))).Adj x₁ x₂
        | .inl _, .inr (.inl _) => True
        | .inr (.inl _), .inr (.inr _) => True
        | .inr (.inr _), .inl _ => True
        | _, _ => False⟩ := by rfl

/-- Adjacency characterization for `cyclicThreePartTournament`. -/
@[simp, grind =]
theorem cyclicThreePartTournament_adj (a b x : ℕ) (u v : Fin a ⊕ Fin b ⊕ Fin x) :
    (cyclicThreePartTournament a b x).Adj u v ↔
      match u, v with
      | .inl a₁, .inl a₂ => (halfRegularTournament a).Adj a₁ a₂
      | .inr (.inl b₁), .inr (.inl b₂) => (halfRegularTournament b).Adj b₁ b₂
      | .inr (.inr x₁), .inr (.inr x₂) =>
          (ofLinearOrder (inferInstance : LinearOrder (Fin x))).Adj x₁ x₂
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inl _ => True
      | _, _ => False := by rfl

/-- Decidable adjacency instance for `cyclicThreePartTournament`. -/
instance instDecidableRelCyclicThreePartTournamentAdj (a b x : ℕ) :
    DecidableRel (cyclicThreePartTournament a b x).Adj :=
  fun u v ↦ by
    rcases u with a₁ | b₁ | x₁ <;> rcases v with a₂ | b₂ | x₂ <;>
      simp only [cyclicThreePartTournament_adj, ofLinearOrder_adj] <;> infer_instance

/-- For all `a, b, x : ℕ`, `cyclicThreePartTournament a b x` is a tournament on
`Fin a ⊕ Fin b ⊕ Fin x`. -/
theorem isTournament_cyclicThreePartTournament (a b x : ℕ) :
    (cyclicThreePartTournament a b x).IsTournament := by
  have hA := isTournament_halfRegularTournament a
  have hB := isTournament_halfRegularTournament b
  have hX := isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin x))
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨?_, ?_⟩
  · rintro (a₁ | b₁ | x₁)
    exacts [hA.isLoopless.not_adj_self a₁, hB.isLoopless.not_adj_self b₁,
      hX.isLoopless.not_adj_self x₁]
  · rintro (a₁ | b₁ | x₁) (a₂ | b₂ | x₂) hne
    exacts [hA.adj_iff_not_adj fun h ↦ hne (congrArg Sum.inl h), by simp, by simp, by simp,
      hB.adj_iff_not_adj fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h), by simp, by simp, by simp,
      hX.adj_iff_not_adj fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h)]

private lemma outDegree_cyclicThreePartTournament_inl (a b x : ℕ) (i : Fin a) :
    (cyclicThreePartTournament a b x).outDegree (.inl i) =
      (halfRegularTournament a).outDegree i + b := by
  rw [outDegree_eq_ncard]
  let S₁ : Set (Fin a ⊕ Fin b ⊕ Fin x) := Sum.inl '' (halfRegularTournament a).outNeighborSet i
  let S₂ : Set (Fin a ⊕ Fin b ⊕ Fin x) := Set.range (Sum.inr ∘ Sum.inl : Fin b → _)
  have heq : (cyclicThreePartTournament a b x).outNeighborSet (.inl i) = S₁ ∪ S₂ := by
    ext v; rcases v with i' | j | l <;> simp [S₁, S₂]
  have hd : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2⟩ ↦
    Sum.inr_ne_inl (h2.trans h1.symm)
  rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, ← outDegree_eq_ncard,
    Set.ncard_range_of_injective (Sum.inr_injective.comp Sum.inl_injective),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma inDegree_cyclicThreePartTournament_inl (a b x : ℕ) (i : Fin a) :
    (cyclicThreePartTournament a b x).inDegree (.inl i) =
      (halfRegularTournament a).inDegree i + x := by
  rw [inDegree_eq_ncard]
  let S₁ : Set (Fin a ⊕ Fin b ⊕ Fin x) := Sum.inl '' (halfRegularTournament a).inNeighborSet i
  let S₂ : Set (Fin a ⊕ Fin b ⊕ Fin x) := Set.range (Sum.inr ∘ Sum.inr : Fin x → _)
  have heq : (cyclicThreePartTournament a b x).inNeighborSet (.inl i) = S₁ ∪ S₂ := by
    ext v; rcases v with i' | j | l <;> simp [S₁, S₂]
  have hd : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2⟩ ↦
    Sum.inr_ne_inl (h2.trans h1.symm)
  rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, ← inDegree_eq_ncard,
    Set.ncard_range_of_injective (Sum.inr_injective.comp Sum.inr_injective),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma outDegree_cyclicThreePartTournament_inr_inl (a b x : ℕ) (j : Fin b) :
    (cyclicThreePartTournament a b x).outDegree (.inr (.inl j)) =
      (halfRegularTournament b).outDegree j + x := by
  rw [outDegree_eq_ncard]
  let S₁ : Set (Fin a ⊕ Fin b ⊕ Fin x) :=
    (Sum.inr ∘ Sum.inl) '' (halfRegularTournament b).outNeighborSet j
  let S₂ : Set (Fin a ⊕ Fin b ⊕ Fin x) := Set.range (Sum.inr ∘ Sum.inr : Fin x → _)
  have heq : (cyclicThreePartTournament a b x).outNeighborSet (.inr (.inl j)) = S₁ ∪ S₂ := by
    ext v; rcases v with i | j' | l <;> simp [S₁, S₂]
  have hd : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2⟩ ↦
    Sum.inr_ne_inl (Sum.inr.inj (h2.trans h1.symm))
  rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective), ← outDegree_eq_ncard,
    Set.ncard_range_of_injective (Sum.inr_injective.comp Sum.inr_injective),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma inDegree_cyclicThreePartTournament_inr_inl (a b x : ℕ) (j : Fin b) :
    (cyclicThreePartTournament a b x).inDegree (.inr (.inl j)) =
      a + (halfRegularTournament b).inDegree j := by
  rw [inDegree_eq_ncard]
  let S₁ : Set (Fin a ⊕ Fin b ⊕ Fin x) := Set.range (Sum.inl : Fin a → _)
  let S₂ : Set (Fin a ⊕ Fin b ⊕ Fin x) :=
    (Sum.inr ∘ Sum.inl) '' (halfRegularTournament b).inNeighborSet j
  have heq : (cyclicThreePartTournament a b x).inNeighborSet (.inr (.inl j)) = S₁ ∪ S₂ := by
    ext v; rcases v with i | j' | l <;> simp [S₁, S₂]
  have hd : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, _, h2⟩ ↦
    Sum.inr_ne_inl (h2.trans h1.symm)
  rw [heq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective), ← inDegree_eq_ncard]

/-- When `1 ≤ a`, `a ≤ b`, and `(a - 1) / 2 + x ≤ a`, the minimum semidegree of
`cyclicThreePartTournament a b x` is `(a - 1) / 2 + x`, attained by the indegree of a minimum-
indegree vertex in the `Fin a` part. -/
theorem minSemidegree_cyclicThreePartTournament {a b x : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hax : (a - 1) / 2 + x ≤ a) :
    (cyclicThreePartTournament a b x).minSemidegree = (a - 1) / 2 + x := by
  have hb : 1 ≤ b := ha.trans hab
  have hneA : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  refine le_antisymm ?_ (le_minSemidegree_iff.mpr ?_)
  · obtain ⟨i₀, hi₀⟩ := Nat.sInf_mem (Set.range_nonempty (halfRegularTournament a).inDegree)
    have hi₀_eq : (halfRegularTournament a).inDegree i₀ = (a - 1) / 2 := by
      rw [hi₀, ← minInDegree_def, minInDegree_halfRegularTournament ha]
    rw [minSemidegree_def]
    exact (min_le_right _ _).trans
      (((cyclicThreePartTournament a b x).minInDegree_le (.inl i₀)).trans_eq
        (by rw [inDegree_cyclicThreePartTournament_inl, hi₀_eq]))
  · rintro (i | j | l)
    · rw [outDegree_cyclicThreePartTournament_inl, inDegree_cyclicThreePartTournament_inl]
      have hout := (minSemidegree_halfRegularTournament ha).symm.trans_le
        ((halfRegularTournament a).minSemidegree_le_outDegree i)
      have hin := (minSemidegree_halfRegularTournament ha).symm.trans_le
        ((halfRegularTournament a).minSemidegree_le_inDegree i)
      omega
    · rw [outDegree_cyclicThreePartTournament_inr_inl, inDegree_cyclicThreePartTournament_inr_inl]
      have hout := (minSemidegree_halfRegularTournament hb).symm.trans_le
        ((halfRegularTournament b).minSemidegree_le_outDegree j)
      omega
    · refine ⟨hax.trans ?_, (hax.trans hab).trans ?_⟩
      · calc
          a = (Set.range (Sum.inl : Fin a → Fin a ⊕ Fin b ⊕ Fin x)).ncard := by
              rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
                Fintype.card_fin]
          _ ≤ ((cyclicThreePartTournament a b x).outNeighborSet (.inr (.inr l))).ncard :=
              Set.ncard_le_ncard (fun w hw ↦ by
                obtain ⟨i, rfl⟩ := Set.mem_range.mp hw
                exact mem_outNeighborSet_iff.mpr (by simp)) (Set.toFinite _)
          _ = (cyclicThreePartTournament a b x).outDegree (.inr (.inr l)) :=
              (outDegree_eq_ncard _ _).symm
      · calc
          b = (Set.range (Sum.inr ∘ Sum.inl : Fin b → Fin a ⊕ Fin b ⊕ Fin x)).ncard := by
              rw [Set.ncard_range_of_injective (Sum.inr_injective.comp Sum.inl_injective),
                Nat.card_eq_fintype_card, Fintype.card_fin]
          _ ≤ ((cyclicThreePartTournament a b x).inNeighborSet (.inr (.inr l))).ncard :=
              Set.ncard_le_ncard (fun w hw ↦ by
                obtain ⟨j, rfl⟩ := Set.mem_range.mp hw
                exact mem_inNeighborSet_iff.mpr (by simp)) (Set.toFinite _)
          _ = (cyclicThreePartTournament a b x).inDegree (.inr (.inr l)) :=
              (inDegree_eq_ncard _ _).symm

private lemma preimage_inr_inr_nonempty_of_isHamiltonian_of_not_adj
    {U V W : Type*} {D : Digraph (U ⊕ V ⊕ W)}
    (hBA : ∀ (b : V) (a : U), ¬ D.Adj (.inr (.inl b)) (.inl a))
    {S : Set (U ⊕ V ⊕ W)} (hHam : (D.induce S).IsHamiltonian)
    (hA : (Sum.inl ⁻¹' S).Nonempty) (hB : ((Sum.inr ∘ Sum.inl) ⁻¹' S).Nonempty) :
    ((Sum.inr ∘ Sum.inr) ⁻¹' S).Nonempty := by
  by_contra hX_empty
  rw [Set.not_nonempty_iff_eq_empty] at hX_empty
  have hnoX : ∀ c : W, Sum.inr (Sum.inr c) ∉ S := Set.eq_empty_iff_forall_notMem.mp hX_empty
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hwalk := hHam.isStronglyConnected.reflTransGen ⟨.inr (.inl b₀), hb₀⟩ ⟨.inl a₀, ha₀⟩
  have hstay : ∀ {x y : S}, ReflTransGen (D.induce S).Adj x y →
      (∃ b : V, x.1 = .inr (.inl b)) → ∃ b' : V, y.1 = .inr (.inl b') := by
    intro x y hxy hx
    induction hxy with
    | refl => exact hx
    | @tail u v _ huv ih =>
      obtain ⟨b₁, hb₁⟩ := ih
      have hadj : D.Adj u.1 v.1 := induce_adj.mp huv
      rw [hb₁] at hadj
      rcases hv : v.1 with a₁ | b₂ | c₁
      · rw [hv] at hadj
        exact (hBA b₁ a₁ hadj).elim
      · exact ⟨b₂, rfl⟩
      · exact (hnoX c₁ (hv ▸ v.2)).elim
  obtain ⟨b', hb'⟩ := hstay hwalk ⟨b₀, rfl⟩
  exact Sum.inl_ne_inr hb'

private lemma setBernoulli_real_isHamiltonian_le_of_not_adj
    {U V W : Type*} [Fintype U] [Fintype V] [Fintype W] {D : Digraph (U ⊕ V ⊕ W)}
    (hBA : ∀ (b : V) (a : U), ¬ D.Adj (.inr (.inl b)) (.inl a)) (p : unitInterval) :
    (setBer((Set.univ : Set (U ⊕ V ⊕ W)), p)).real
      {S : Set (U ⊕ V ⊕ W) | (D.induce S).IsHamiltonian} ≤
      1 - (1 - (p : ℝ)) ^ Fintype.card W +
        (1 - (p : ℝ)) ^ Fintype.card U + (1 - (p : ℝ)) ^ Fintype.card V := by
  let fB : V ↪ U ⊕ V ⊕ W := ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
  let A : Finset (U ⊕ V ⊕ W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let B : Finset (U ⊕ V ⊕ W) := Finset.univ.map fB
  let X : Finset (U ⊕ V ⊕ W) :=
    Finset.univ.map ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩
  have hsub : {S : Set (U ⊕ V ⊕ W) | (D.induce S).IsHamiltonian} ⊆
      ({S : Set (U ⊕ V ⊕ W) | Disjoint (X : Set (U ⊕ V ⊕ W)) S})ᶜ ∪
        ({S : Set (U ⊕ V ⊕ W) | Disjoint (A : Set (U ⊕ V ⊕ W)) S} ∪
          {S : Set (U ⊕ V ⊕ W) | Disjoint (B : Set (U ⊕ V ⊕ W)) S}) := by
    intro S hS
    by_cases hA_disj : Disjoint (A : Set (U ⊕ V ⊕ W)) S
    · exact .inr (.inl hA_disj)
    by_cases hB_disj : Disjoint (B : Set (U ⊕ V ⊕ W)) S
    · exact .inr (.inr hB_disj)
    obtain ⟨xA, hxA, hxAS⟩ := Set.not_disjoint_iff.mp hA_disj
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hxA)
    obtain ⟨xB, hxB, hxBS⟩ := Set.not_disjoint_iff.mp hB_disj
    obtain ⟨b₀, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hxB)
    have hX_ne := preimage_inr_inr_nonempty_of_isHamiltonian_of_not_adj hBA hS ⟨a₀, hxAS⟩
      ⟨b₀, hxBS⟩
    obtain ⟨c₀, hc₀S⟩ := hX_ne
    refine .inl (fun hX_disj ↦ Set.disjoint_left.mp hX_disj ?_ hc₀S)
    exact Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ c₀))
  set μ := setBer((Set.univ : Set (U ⊕ V ⊕ W)), p)
  have hX_prob : μ.real ({S : Set (U ⊕ V ⊕ W) | Disjoint (X : Set (U ⊕ V ⊕ W)) S})ᶜ =
      1 - (1 - (p : ℝ)) ^ Fintype.card W := by
    rw [probReal_compl_eq_one_sub (measurableSet_disjoint_finset X),
      setBernoulli_real_disjoint_finset p (Set.subset_univ _)]
    simp [X]
  have hA_prob : μ.real {S : Set (U ⊕ V ⊕ W) | Disjoint (A : Set (U ⊕ V ⊕ W)) S} =
      (1 - (p : ℝ)) ^ Fintype.card U := by
    rw [setBernoulli_real_disjoint_finset p (Set.subset_univ _)]; simp [A]
  have hB_prob : μ.real {S : Set (U ⊕ V ⊕ W) | Disjoint (B : Set (U ⊕ V ⊕ W)) S} =
      (1 - (p : ℝ)) ^ Fintype.card V := by
    rw [setBernoulli_real_disjoint_finset p (Set.subset_univ _)]; simp [B]
  calc
    μ.real {S : Set (U ⊕ V ⊕ W) | (D.induce S).IsHamiltonian}
      ≤ μ.real (({S | Disjoint (X : Set (U ⊕ V ⊕ W)) S})ᶜ ∪
          ({S | Disjoint (A : Set (U ⊕ V ⊕ W)) S} ∪ {S | Disjoint (B : Set (U ⊕ V ⊕ W)) S})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real ({S | Disjoint (X : Set (U ⊕ V ⊕ W)) S})ᶜ +
          μ.real ({S | Disjoint (A : Set (U ⊕ V ⊕ W)) S} ∪
            {S | Disjoint (B : Set (U ⊕ V ⊕ W)) S}) := measureReal_union_le _ _
    _ ≤ μ.real ({S | Disjoint (X : Set (U ⊕ V ⊕ W)) S})ᶜ +
          (μ.real {S | Disjoint (A : Set (U ⊕ V ⊕ W)) S} +
            μ.real {S | Disjoint (B : Set (U ⊕ V ⊕ W)) S}) := by
        gcongr; exact measureReal_union_le _ _
    _ = 1 - (1 - (p : ℝ)) ^ Fintype.card W +
          (1 - (p : ℝ)) ^ Fintype.card U + (1 - (p : ℝ)) ^ Fintype.card V := by
        rw [hX_prob, hA_prob, hB_prob, add_assoc]

private lemma isHamiltonian_induce_of_cyclic_arcs
    {U V W : Type*} [Finite U] [Finite V] [Finite W] {D : Digraph (U ⊕ V ⊕ W)}
    (hD : D.IsTournament)
    (hAB : ∀ (a : U) (b : V), D.Adj (.inl a) (.inr (.inl b)))
    (hBX : ∀ (b : V) (c : W), D.Adj (.inr (.inl b)) (.inr (.inr c)))
    (hXA : ∀ (c : W) (a : U), D.Adj (.inr (.inr c)) (.inl a))
    {S : Set (U ⊕ V ⊕ W)}
    (hA : (Sum.inl ⁻¹' S).Nonempty)
    (hB : ((Sum.inr ∘ Sum.inl) ⁻¹' S).Nonempty)
    (hX : ((Sum.inr ∘ Sum.inr) ⁻¹' S).Nonempty) :
    (D.induce S).IsHamiltonian := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨c₀, hc₀⟩ := hX
  let vA : S := ⟨.inl a₀, ha₀⟩
  let vB : S := ⟨.inr (.inl b₀), hb₀⟩
  let vX : S := ⟨.inr (.inr c₀), hc₀⟩
  have hcard : 3 ≤ Fintype.card S := by
    have h3 : ({vA, vB, vX} : Finset S).card = 3 := by simp [vA, vB, vX]
    exact h3 ▸ Finset.card_le_univ _
  have hAB₀ : ReflTransGen (D.induce S).Adj vA vB :=
    ReflTransGen.single (induce_adj.mpr (hAB a₀ b₀))
  have hBX₀ : ReflTransGen (D.induce S).Adj vB vX :=
    ReflTransGen.single (induce_adj.mpr (hBX b₀ c₀))
  have hXA₀ : ReflTransGen (D.induce S).Adj vX vA :=
    ReflTransGen.single (induce_adj.mpr (hXA c₀ a₀))
  have hsc : (D.induce S).IsStronglyConnected := by
    rw [isStronglyConnected_iff_forall_reflTransGen]
    intro u v
    have hu : ReflTransGen (D.induce S).Adj u vA := by
      rcases hu' : u.1 with a | b | c
      · exact (ReflTransGen.single (induce_adj.mpr (hu' ▸ hAB a b₀))).trans (hBX₀.trans hXA₀)
      · exact (ReflTransGen.single (induce_adj.mpr (hu' ▸ hBX b c₀))).trans hXA₀
      · exact ReflTransGen.single (induce_adj.mpr (hu' ▸ hXA c a₀))
    have hv : ReflTransGen (D.induce S).Adj vA v := by
      rcases hv' : v.1 with a | b | c
      · exact (hAB₀.trans hBX₀).trans (ReflTransGen.single (induce_adj.mpr (hv' ▸ hXA c₀ a)))
      · exact ReflTransGen.single (induce_adj.mpr (hv' ▸ hAB a₀ b))
      · exact hAB₀.trans (ReflTransGen.single (induce_adj.mpr (hv' ▸ hBX b₀ c)))
    exact hu.trans hv
  exact ((hD.induce S).isHamiltonian_iff_isStronglyConnected hcard).mpr hsc

/-- If `((cyclicThreePartTournament a b x).induce S).IsHamiltonian` and `S` meets both `Fin a` and
`Fin b`, then `S` must also intersect the connector part `Fin x`. -/
theorem preimage_inr_inr_nonempty_of_isHamiltonian_cyclicThreePartTournament
    {a b x : ℕ} {S : Set (Fin a ⊕ Fin b ⊕ Fin x)}
    (hHam : ((cyclicThreePartTournament a b x).induce S).IsHamiltonian)
    (hA : (Sum.inl ⁻¹' S).Nonempty)
    (hB : ((Sum.inr ∘ Sum.inl) ⁻¹' S).Nonempty) :
    ((Sum.inr ∘ Sum.inr) ⁻¹' S).Nonempty :=
  preimage_inr_inr_nonempty_of_isHamiltonian_of_not_adj (by simp) hHam hA hB

/-- In `cyclicThreePartTournament a b x`, whenever a vertex subset `S` intersects both `Fin a` and
`Fin b`, the induced subtournament `(cyclicThreePartTournament a b x).induce S` is Hamiltonian if
and only if `S` intersects the connector part `Fin x`. -/
theorem isHamiltonian_cyclicThreePartTournament_iff
    {a b x : ℕ} {S : Set (Fin a ⊕ Fin b ⊕ Fin x)}
    (hA : (Sum.inl ⁻¹' S).Nonempty)
    (hB : ((Sum.inr ∘ Sum.inl) ⁻¹' S).Nonempty) :
    ((cyclicThreePartTournament a b x).induce S).IsHamiltonian ↔
      ((Sum.inr ∘ Sum.inr) ⁻¹' S).Nonempty :=
  ⟨fun hHam ↦ preimage_inr_inr_nonempty_of_isHamiltonian_cyclicThreePartTournament hHam hA hB,
    isHamiltonian_induce_of_cyclic_arcs (isTournament_cyclicThreePartTournament a b x)
      (by simp) (by simp) (by simp) hA hB⟩

/-- Under `setBer(Set.univ, p)`, the probability that `cyclicThreePartTournament a b x` induces a
Hamiltonian subtournament on `S` is at most `1 - (1 - p) ^ x + (1 - p) ^ a + (1 - p) ^ b`. -/
theorem setBernoulli_real_isHamiltonian_cyclicThreePartTournament_le
    (a b x : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (Fin a ⊕ Fin b ⊕ Fin x)), p)).real
      {S : Set (Fin a ⊕ Fin b ⊕ Fin x) |
        ((cyclicThreePartTournament a b x).induce S).IsHamiltonian} ≤
      1 - (1 - (p : ℝ)) ^ x + (1 - (p : ℝ)) ^ a + (1 - (p : ℝ)) ^ b := by
  simpa only [Fintype.card_fin] using
    setBernoulli_real_isHamiltonian_le_of_not_adj
      (D := cyclicThreePartTournament a b x) (by simp) p

/-- In `cyclicConnectorTournament k` (`4 * k + 3` vertices, `minSemidegree = k + 1`), any vertex
subset `S` meeting both `Fin (2 * k + 1)` parts and inducing a Hamiltonian subtournament must
contain the unique connector vertex `.inr (.inr ())`. -/
theorem mem_unit_of_isHamiltonian_cyclicConnectorTournament
    {k : ℕ} {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hHam : ((cyclicConnectorTournament k).induce S).IsHamiltonian)
    (hA : (Sum.inl ⁻¹' S).Nonempty)
    (hB : ((Sum.inr ∘ Sum.inl) ⁻¹' S).Nonempty) :
    Sum.inr (Sum.inr ()) ∈ S := by
  obtain ⟨⟨⟩, hu⟩ :=
    preimage_inr_inr_nonempty_of_isHamiltonian_of_not_adj
      (D := cyclicConnectorTournament k) (by simp) hHam hA hB
  exact hu

/-- In `cyclicConnectorTournament k` (`4 * k + 3` vertices, `minSemidegree = k + 1`), whenever a
vertex subset `S` intersects both `Fin (2 * k + 1)` parts, the induced subtournament
`(cyclicConnectorTournament k).induce S` is Hamiltonian if and only if `S` contains the unique
connector vertex `Sum.inr (Sum.inr ())`. -/
theorem isHamiltonian_cyclicConnectorTournament_iff
    {k : ℕ} {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)}
    (hA : (Sum.inl ⁻¹' S).Nonempty)
    (hB : ((Sum.inr ∘ Sum.inl) ⁻¹' S).Nonempty) :
    ((cyclicConnectorTournament k).induce S).IsHamiltonian ↔ Sum.inr (Sum.inr ()) ∈ S :=
  ⟨fun hHam ↦ mem_unit_of_isHamiltonian_cyclicConnectorTournament hHam hA hB,
    fun hu ↦ isHamiltonian_induce_of_cyclic_arcs (isTournament_cyclicConnectorTournament k)
      (by simp) (by simp) (by simp) hA hB ⟨(), hu⟩⟩

/-- **Single-connector random-subset upper bound (`p`-biased)**: on `cyclicConnectorTournament k`,
a `p`-biased random vertex subset induces a Hamiltonian subtournament with probability at most
`p + 2 * (1 - p) ^ (2 * k + 1)`. -/
theorem setBernoulli_real_isHamiltonian_cyclicConnectorTournament_le
    (k : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)), p)).real
      {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) |
        ((cyclicConnectorTournament k).induce S).IsHamiltonian} ≤
      (p : ℝ) + 2 * (1 - (p : ℝ)) ^ (2 * k + 1) := by
  have h := setBernoulli_real_isHamiltonian_le_of_not_adj
    (D := cyclicConnectorTournament k) (by simp) p
  rw [Fintype.card_unit, Fintype.card_fin, pow_one] at h
  linarith

/-- **Single-connector random-subset upper bound (uniform `p = 1 / 2`)**: on the `4 * k + 3`-vertex
tournament `cyclicConnectorTournament k` of minimum semidegree `k + 1 = ((4 * k + 3) + 2) / 4`, a
uniformly random vertex subset induces a Hamiltonian subtournament with probability at most
`1 / 2 + (1 / 2) ^ (2 * k)`. -/
theorem setBernoulli_half_isHamiltonian_cyclicConnectorTournament_le (k : ℕ) :
    (setBer((Set.univ : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit)),
      ⟨1 / 2, by norm_num⟩)).real
      {S : Set (Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Unit) |
        ((cyclicConnectorTournament k).induce S).IsHamiltonian} ≤
      1 / 2 + (1 / 2 : ℝ) ^ (2 * k) := by
  have h := setBernoulli_real_isHamiltonian_cyclicConnectorTournament_le k ⟨1 / 2, by norm_num⟩
  have hpow : ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) +
      2 * (1 - ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ)) ^ (2 * k + 1) =
      1 / 2 + (1 / 2 : ℝ) ^ (2 * k) := by
    change (1 / 2 : ℝ) + 2 * (1 - (1 / 2 : ℝ)) ^ (2 * k + 1) = 1 / 2 + (1 / 2 : ℝ) ^ (2 * k)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
    ring
  exact h.trans_eq hpow

end CyclicThreePartTournament

/-! ### 4. Tightness of the `p`-Biased Semidegree Threshold Across Congruence Regimes -/

section MainTheoremTightness

private lemma exists_fin_tournament_of_card_eq {W : Type*} [Fintype W] (E : Digraph W)
    (hE : E.IsTournament) {n : ℕ} (hcard : Fintype.card W = n) (p : unitInterval) :
    ∃ T : Digraph (Fin n),
      T.IsTournament ∧
      T.minSemidegree = E.minSemidegree ∧
      (setBer((Set.univ : Set (Fin n)), p)).real {S : Set (Fin n) | (T.induce S).IsHamiltonian} =
        (setBer((Set.univ : Set W), p)).real {S' : Set W | (E.induce S').IsHamiltonian} := by
  let e : Fin n ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let T : Digraph (Fin n) := ⟨fun i j ↦ E.Adj (e i) (e j)⟩
  let φ : T.Iso E := { toEquiv := e, map_rel_iff' := .rfl }
  have hout : Set.range T.outDegree = Set.range E.outDegree :=
    (congrArg Set.range (funext fun i ↦ (φ.outDegree_eq i).symm)).trans
      (e.surjective.range_comp E.outDegree)
  have hin : Set.range T.inDegree = Set.range E.inDegree :=
    (congrArg Set.range (funext fun i ↦ (φ.inDegree_eq i).symm)).trans
      (e.surjective.range_comp E.inDegree)
  have hdeg : T.minSemidegree = E.minSemidegree := by
    rw [minSemidegree_def, minSemidegree_def, minOutDegree_def, minOutDegree_def,
      minInDegree_def, minInDegree_def, hout, hin]
  have hset : {S : Set (Fin n) | (T.induce S).IsHamiltonian} =
      {S : Set (Fin n) | (E.induce (e '' S)).IsHamiltonian} := by
    ext S
    let ψ : (T.induce S).Iso (E.induce (e '' S)) :=
      { toEquiv := Equiv.Set.image e S e.injective
        map_rel_iff' := by intro x y; simp [T] }
    exact ψ.isHamiltonian_iff
  refine ⟨T, φ.isTournament_iff.mpr hE, hdeg, ?_⟩
  rw [hset, setBernoulli_real_equiv_image_eq e p (fun S' ↦ (E.induce S').IsHamiltonian)]

private lemma tendsto_two_mul_pow_sub_div_two {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (c : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ 2 * (1 - (p : ℝ)) ^ ((n - c) / 2)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 - (p : ℝ)) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2) (by linarith)
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (n - c) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + c, fun n hn ↦ by omega⟩
  simpa only [Function.comp_def, mul_zero] using (hpow.comp hdiv).const_mul 2

/-- **Quantitative tightness for `n - t ≢ 1 (mod 4)`**: for every `p : unitInterval` and all
`t, n : ℕ` with `5 * t + 2 ≤ n` and `¬ ((n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4])`, the `n`-vertex tournament
`T := cyclicThreePartTournament ((n - t) / 2) ((n - t + 1) / 2) t` satisfies
`⌊(n - 1 - t) / 4⌋ + t = δ^0(T)` and has `p`-biased random induced Hamiltonicity probability at
most `1 - (1 - p) ^ t + 2 * (1 - p) ^ ((n - t) / 2)`. -/
theorem tightness_cyclicThreePartTournament_not_modEq_one
    (p : unitInterval) {t n : ℕ} (hn : 5 * t + 2 ≤ n)
    (hmod : ¬ ((n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4])) :
    let T := cyclicThreePartTournament ((n - t) / 2) ((n - t + 1) / 2) t
    T.IsTournament ∧
      Fintype.card (Fin ((n - t) / 2) ⊕ Fin ((n - t + 1) / 2) ⊕ Fin t) = n ∧
      ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) = (T.minSemidegree : ℤ) ∧
      (setBer((Set.univ :
        Set (Fin ((n - t) / 2) ⊕ Fin ((n - t + 1) / 2) ⊕ Fin t)), p)).real
        {S | (T.induce S).IsHamiltonian} ≤
        1 - (1 - (p : ℝ)) ^ t + 2 * (1 - (p : ℝ)) ^ ((n - t) / 2) := by
  set a := (n - t) / 2
  set b := (n - t + 1) / 2
  have ha : 1 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hax : (a - 1) / 2 + t ≤ a := by omega
  have hdeg : (cyclicThreePartTournament a b t).minSemidegree = (a - 1) / 2 + t :=
    minSemidegree_cyclicThreePartTournament ha hab hax
  set k : ℤ := (((a - 1) / 2 : ℕ) : ℤ)
  have hfloor : ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ = k := by
    rw [Int.ModEq] at hmod
    rw [Int.floor_eq_iff]
    have hlo : 4 * k ≤ (n : ℤ) - 1 - (t : ℤ) := by omega
    have hhi : (n : ℤ) - 1 - (t : ℤ) < 4 * (k + 1) := by omega
    have hlo_r : 4 * (k : ℝ) ≤ (n : ℝ) - 1 - (t : ℝ) := by exact_mod_cast hlo
    have hhi_r : (n : ℝ) - 1 - (t : ℝ) < 4 * ((k : ℝ) + 1) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩
  have hprob := setBernoulli_real_isHamiltonian_cyclicThreePartTournament_le a b t p
  have hpow_le : (1 - (p : ℝ)) ^ b ≤ (1 - (p : ℝ)) ^ a :=
    pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) hab
  refine ⟨isTournament_cyclicThreePartTournament a b t, ?_, ?_, by linarith⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [hfloor, hdeg, Nat.cast_add]

/-- **Asymptotic `o(1)` tightness on `Fin n` for `n - t ≢ 1 (mod 4)`**: for every `p ∈ (0, 1]` and
`t : ℕ`, there exists a nonnegative sequence `err : ℕ → ℝ` tending to `0` as `n → ∞` such that for
every `n ≥ 5 * t + 2` with `¬ ((n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4])`, there is a tournament `T` on
`Fin n` with `⌊(n - 1 - t) / 4⌋ + t = δ^0(T)` whose `p`-biased random induced subtournament is
Hamiltonian with probability at most `1 - (1 - p) ^ t + err n`. -/
theorem exists_tendsto_zero_tightness_not_modEq_one
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (t : ℕ) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ n : ℕ, 5 * t + 2 ≤ n → ¬ ((n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4]) →
        ∃ T : Digraph (Fin n),
          T.IsTournament ∧
          ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) = (T.minSemidegree : ℤ) ∧
          (setBer((Set.univ : Set (Fin n)), p)).real
            {S : Set (Fin n) | (T.induce S).IsHamiltonian} ≤
            1 - (1 - (p : ℝ)) ^ t + err n := by
  refine ⟨fun n ↦ 2 * (1 - (p : ℝ)) ^ ((n - t) / 2),
    tendsto_two_mul_pow_sub_div_two hp₀ t,
    fun _ ↦ mul_nonneg zero_le_two (pow_nonneg (sub_nonneg.mpr p.2.2) _),
    fun n hn hmod ↦ ?_⟩
  obtain ⟨hE, hcard, hdeg, hprob⟩ := tightness_cyclicThreePartTournament_not_modEq_one p hn hmod
  obtain ⟨T, hT, hT_deg, hT_prob⟩ := exists_fin_tournament_of_card_eq _ hE hcard p
  exact ⟨T, hT, hT_deg ▸ hdeg, hT_prob.le.trans hprob⟩

/-- **Quantitative tightness for `n - t ≡ 1 (mod 4)`**: for every `p : unitInterval` and all
`t, n : ℕ` with `5 * t + 6 ≤ n` and `(n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4]`, the `n`-vertex tournament
`T := cyclicThreePartTournament ((n - t - 1) / 2) ((n - t - 1) / 2) (t + 1)` satisfies
`⌊(n - 1 - t) / 4⌋ + t = δ^0(T)` and has `p`-biased random induced Hamiltonicity probability at
most `1 - (1 - p) ^ (t + 1) + 2 * (1 - p) ^ ((n - t - 1) / 2)`, showing sharpness of the improved
`1 - (1 - p) ^ (t + 1) - o(1)` threshold. -/
theorem tightness_cyclicThreePartTournament_modEq_one
    (p : unitInterval) {t n : ℕ} (hn : 5 * t + 6 ≤ n)
    (hmod : (n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4]) :
    let T := cyclicThreePartTournament ((n - t - 1) / 2) ((n - t - 1) / 2) (t + 1)
    T.IsTournament ∧
      Fintype.card (Fin ((n - t - 1) / 2) ⊕ Fin ((n - t - 1) / 2) ⊕ Fin (t + 1)) = n ∧
      ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) = (T.minSemidegree : ℤ) ∧
      (setBer((Set.univ :
        Set (Fin ((n - t - 1) / 2) ⊕ Fin ((n - t - 1) / 2) ⊕ Fin (t + 1))), p)).real
        {S | (T.induce S).IsHamiltonian} ≤
        1 - (1 - (p : ℝ)) ^ (t + 1) + 2 * (1 - (p : ℝ)) ^ ((n - t - 1) / 2) := by
  rw [Int.ModEq] at hmod
  set a := (n - t - 1) / 2
  have ha : 1 ≤ a := by omega
  have hax : (a - 1) / 2 + (t + 1) ≤ a := by omega
  have hdeg : (cyclicThreePartTournament a a (t + 1)).minSemidegree = (a - 1) / 2 + (t + 1) :=
    minSemidegree_cyclicThreePartTournament ha le_rfl hax
  set k : ℤ := (((a - 1) / 2 + 1 : ℕ) : ℤ)
  have hfloor : ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ = k := by
    rw [Int.floor_eq_iff]
    have hlo : 4 * k ≤ (n : ℤ) - 1 - (t : ℤ) := by omega
    have hhi : (n : ℤ) - 1 - (t : ℤ) < 4 * (k + 1) := by omega
    have hlo_r : 4 * (k : ℝ) ≤ (n : ℝ) - 1 - (t : ℝ) := by exact_mod_cast hlo
    have hhi_r : (n : ℝ) - 1 - (t : ℝ) < 4 * ((k : ℝ) + 1) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩
  have hprob := setBernoulli_real_isHamiltonian_cyclicThreePartTournament_le a a (t + 1) p
  refine ⟨isTournament_cyclicThreePartTournament a a (t + 1), ?_, ?_, by linarith⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [hfloor, hdeg]
    dsimp only [k]
    push_cast
    ring

/-- **Asymptotic `o(1)` tightness on `Fin n` for `n - t ≡ 1 (mod 4)`**: for every `p ∈ (0, 1]` and
`t : ℕ`, there exists a nonnegative sequence `err : ℕ → ℝ` tending to `0` as `n → ∞` such that for
every `n ≥ 5 * t + 6` with `(n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4]`, there is a tournament `T` on `Fin n`
with `⌊(n - 1 - t) / 4⌋ + t = δ^0(T)` whose `p`-biased random induced subtournament is Hamiltonian
with probability at most `1 - (1 - p) ^ (t + 1) + err n`. -/
theorem exists_tendsto_zero_tightness_modEq_one
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (t : ℕ) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ n : ℕ, 5 * t + 6 ≤ n → (n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4] →
        ∃ T : Digraph (Fin n),
          T.IsTournament ∧
          ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) = (T.minSemidegree : ℤ) ∧
          (setBer((Set.univ : Set (Fin n)), p)).real
            {S : Set (Fin n) | (T.induce S).IsHamiltonian} ≤
            1 - (1 - (p : ℝ)) ^ (t + 1) + err n := by
  refine ⟨fun n ↦ 2 * (1 - (p : ℝ)) ^ ((n - (t + 1)) / 2),
    tendsto_two_mul_pow_sub_div_two hp₀ (t + 1),
    fun _ ↦ mul_nonneg zero_le_two (pow_nonneg (sub_nonneg.mpr p.2.2) _),
    fun n hn hmod ↦ ?_⟩
  obtain ⟨hE, hcard, hdeg, hprob⟩ := tightness_cyclicThreePartTournament_modEq_one p hn hmod
  obtain ⟨T, hT, hT_deg, hT_prob⟩ := exists_fin_tournament_of_card_eq _ hE hcard p
  have hTP := hT_prob.le.trans hprob
  have hsub : n - t - 1 = n - (t + 1) := by omega
  rw [hsub] at hTP
  exact ⟨T, hT, hT_deg ▸ hdeg, hTP⟩

/-- **Intended-domain joint non-vacuity witnesses**: for every `t ≥ 1` and `p ∈ (0, 1]`, infinitely
many orders `n₁ = 4 * q + t + 2` (`n₁ - t ≢ 1 (mod 4)`) and `n₂ = 4 * q + t + 1`
(`n₂ - t ≡ 1 (mod 4)`) simultaneously inhabit the hypotheses of the two tightness regimes with
genuinely Hamiltonian `nᵢ`-vertex tournaments (`T.IsHamiltonian`) whose `p`-biased random induced
Hamiltonicity probabilities satisfy the respective `1 - (1 - p) ^ t + o(1)` and
`1 - (1 - p) ^ (t + 1) + o(1)` upper bounds (bounded strictly below `1` when `p < 1`). -/
theorem exists_tightness_tournament_witnesses
    (p : unitInterval) {t : ℕ} (ht : 1 ≤ t) :
    (∀ q : ℕ, t ≤ q →
      ∃ T : Digraph (Fin (4 * q + t + 2)),
        T.IsTournament ∧ T.IsHamiltonian ∧
        ⌊(((4 * q + t + 2 : ℕ) : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) = (T.minSemidegree : ℤ) ∧
        (setBer((Set.univ : Set (Fin (4 * q + t + 2))), p)).real
          {S | (T.induce S).IsHamiltonian} ≤
          1 - (1 - (p : ℝ)) ^ t + 2 * (1 - (p : ℝ)) ^ (2 * q + 1)) ∧
    (∀ q : ℕ, t + 2 ≤ q →
      ∃ T : Digraph (Fin (4 * q + t + 1)),
        T.IsTournament ∧ T.IsHamiltonian ∧
        ⌊(((4 * q + t + 1 : ℕ) : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) = (T.minSemidegree : ℤ) ∧
        (setBer((Set.univ : Set (Fin (4 * q + t + 1))), p)).real
          {S | (T.induce S).IsHamiltonian} ≤
          1 - (1 - (p : ℝ)) ^ (t + 1) + 2 * (1 - (p : ℝ)) ^ (2 * q)) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · set n := 4 * q + t + 2
    have hmod : ¬ ((n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4]) := by rw [Int.ModEq]; omega
    obtain ⟨hE, hcard, hdeg, hprob⟩ :=
      tightness_cyclicThreePartTournament_not_modEq_one p (n := n) (by omega) hmod
    obtain ⟨T, hT, hT_deg, hT_prob⟩ := exists_fin_tournament_of_card_eq _ hE hcard p
    have hT_eq : T.minSemidegree = q + t := by
      rw [hT_deg, minSemidegree_cyclicThreePartTournament (by omega) (by omega) (by omega)]
      omega
    have hHam : T.IsHamiltonian :=
      hT.isHamiltonian_of_div_four_le_minSemidegree
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin, hT_eq]; omega)
    have hTP := hT_prob.le.trans hprob
    have hdiv : (n - t) / 2 = 2 * q + 1 := by omega
    rw [hdiv] at hTP
    exact ⟨T, hT, hHam, hT_deg ▸ hdeg, hTP⟩
  · set n := 4 * q + t + 1
    have hmod : (n : ℤ) - (t : ℤ) ≡ 1 [ZMOD 4] := by rw [Int.ModEq]; omega
    obtain ⟨hE, hcard, hdeg, hprob⟩ :=
      tightness_cyclicThreePartTournament_modEq_one p (n := n) (by omega) hmod
    obtain ⟨T, hT, hT_deg, hT_prob⟩ := exists_fin_tournament_of_card_eq _ hE hcard p
    have hT_eq : T.minSemidegree = q + t := by
      rw [hT_deg, minSemidegree_cyclicThreePartTournament (by omega) le_rfl (by omega)]
      omega
    have hHam : T.IsHamiltonian :=
      hT.isHamiltonian_of_div_four_le_minSemidegree
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin, hT_eq]; omega)
    have hTP := hT_prob.le.trans hprob
    have hdiv : (n - t - 1) / 2 = 2 * q := by omega
    rw [hdiv] at hTP
    exact ⟨T, hT, hHam, hT_deg ▸ hdeg, hTP⟩

/-- **Tightness on `n = 4 * k + 1` at `p = 1 / 2`**: for every `k ≥ 2`, there exists a Hamiltonian
tournament `T` on `Fin (4 * k + 1)` with `T.minSemidegree = (4 * k + 1 + 2) / 4 = k` whose
uniformly random induced subtournament is Hamiltonian with probability at most
`1 / 2 + 2 * (1 / 2) ^ (2 * k)`. -/
theorem exists_tournament_four_mul_add_one_setBernoulli_half_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ T : Digraph (Fin (4 * k + 1)),
      T.IsTournament ∧ T.IsHamiltonian ∧
      (4 * k + 1 + 2) / 4 = T.minSemidegree ∧
      (setBer((Set.univ : Set (Fin (4 * k + 1))), ⟨1 / 2, by norm_num⟩)).real
        {S : Set (Fin (4 * k + 1)) | (T.induce S).IsHamiltonian} ≤
        1 / 2 + 2 * (1 / 2 : ℝ) ^ (2 * k) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  set n := 4 * k + 1
  have hmod : ¬ ((n : ℤ) - ((1 : ℕ) : ℤ) ≡ 1 [ZMOD 4]) := by rw [Int.ModEq]; omega
  obtain ⟨hE, hcard, -, hprob⟩ :=
    tightness_cyclicThreePartTournament_not_modEq_one p (t := 1) (n := n) (by omega) hmod
  obtain ⟨T, hT, hT_deg, hT_prob⟩ := exists_fin_tournament_of_card_eq _ hE hcard p
  have hT_eq : T.minSemidegree = k := by
    rw [hT_deg, minSemidegree_cyclicThreePartTournament (by omega) (by omega) (by omega)]
    omega
  have hdeg_eq : (4 * k + 1 + 2) / 4 = T.minSemidegree := by omega
  have hHam : T.IsHamiltonian :=
    hT.isHamiltonian_of_div_four_le_minSemidegree
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin, hT_eq]; omega)
  have hTP := hT_prob.le.trans hprob
  have hdiv : (n - 1) / 2 = 2 * k := by omega
  rw [hdiv] at hTP
  have hval : 1 - (1 - (p : ℝ)) ^ 1 + 2 * (1 - (p : ℝ)) ^ (2 * k) =
      1 / 2 + 2 * (1 / 2 : ℝ) ^ (2 * k) := by
    change 1 - (1 - (1 / 2 : ℝ)) ^ 1 + 2 * (1 - (1 / 2 : ℝ)) ^ (2 * k) =
      1 / 2 + 2 * (1 / 2 : ℝ) ^ (2 * k)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring
  exact ⟨T, hT, hHam, hdeg_eq, hTP.trans_eq hval⟩

/-- **Asymptotic `1 / 2 + o(1)` tightness on `n = 4 * k + 1`**: there exists a nonnegative sequence
`err : ℕ → ℝ` tending to `0` at `Filter.atTop` such that for every `k ≥ 2`, there is a Hamiltonian
tournament `T` on `Fin (4 * k + 1)` with `T.minSemidegree = (4 * k + 1 + 2) / 4` whose uniformly
random induced subtournament is Hamiltonian with probability at most `1 / 2 + err k`. In
particular, the constant `1 / 2` cannot be improved on the residue class `n ≡ 1 (mod 4)`. -/
theorem exists_tendsto_zero_tightness_four_mul_add_one :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, 0 ≤ err k) ∧
      ∀ k : ℕ, 2 ≤ k →
        ∃ T : Digraph (Fin (4 * k + 1)),
          T.IsTournament ∧ T.IsHamiltonian ∧
          (4 * k + 1 + 2) / 4 = T.minSemidegree ∧
          (setBer((Set.univ : Set (Fin (4 * k + 1))), ⟨1 / 2, by norm_num⟩)).real
            {S : Set (Fin (4 * k + 1)) | (T.induce S).IsHamiltonian} ≤ 1 / 2 + err k := by
  refine ⟨fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (2 * k), ?_, fun _ ↦ by positivity,
    fun _ hk ↦ exists_tournament_four_mul_add_one_setBernoulli_half_le hk⟩
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlin : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  simpa only [Function.comp_def, mul_zero] using (hpow.comp hlin).const_mul 2

/-- **Improved uniform random Hamiltonicity bound on `n = 4 * k + 2`**: there exists a nonnegative
sequence `err : ℕ → ℝ` tending to `0` at `Filter.atTop` such that for every finite vertex type `V`
with `Fintype.card V % 4 = 2` and every tournament `T : Digraph V` satisfying
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, a uniformly random vertex subset induces a
Hamiltonian subtournament with probability at least `3 / 4 - err (Fintype.card V)`. -/
theorem IsTournament.exists_tendsto_zero_setBernoulli_half_isHamiltonian_of_four_mul_add_two :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        Fintype.card V % 4 = 2 →
        3 / 4 - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), ⟨1 / 2, by norm_num⟩)).real
            {S : Set V | (T.induce S).IsHamiltonian} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp₁ : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨err, htend, hnn, hbound⟩ :=
    IsTournament.exists_tendsto_zero_setBernoulli_isHamiltonian_of_modEq_one.{u}
      hp₀ hp₁ (t := 1) le_rfl
  refine ⟨err, htend, hnn, fun V _ T hT hdeg hmod4 ↦ ?_⟩
  have hfloor :
      ⌊((Fintype.card V : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋ =
        (((Fintype.card V + 2) / 4 : ℕ) : ℤ) - 1 := by
    simp only [Nat.cast_one]
    set q : ℤ := (((Fintype.card V + 2) / 4 : ℕ) : ℤ) - 1
    have hlo : 4 * q ≤ (Fintype.card V : ℤ) - 1 - 1 := by omega
    have hhi : (Fintype.card V : ℤ) - 1 - 1 < 4 * (q + 1) := by omega
    have hlo_r : 4 * (q : ℝ) ≤ (Fintype.card V : ℝ) - 1 - 1 := by exact_mod_cast hlo
    have hhi_r : (Fintype.card V : ℝ) - 1 - 1 < 4 * ((q : ℝ) + 1) := by exact_mod_cast hhi
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hdeg_floor :
      ⌊((Fintype.card V : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋ + ((1 : ℕ) : ℤ) ≤
        (T.minSemidegree : ℤ) := by
    rw [hfloor]
    have hle : (((Fintype.card V + 2) / 4 : ℕ) : ℤ) ≤ (T.minSemidegree : ℤ) :=
      Int.ofNat_le.mpr hdeg
    omega
  have hmod : (Fintype.card V : ℤ) - ((1 : ℕ) : ℤ) ≡ 1 [ZMOD 4] := by
    rw [Int.ModEq]
    omega
  have hprob := hbound V T hT hdeg_floor hmod
  have h34 : 1 - (1 - (p : ℝ)) ^ (1 + 1) - err (Fintype.card V) =
      3 / 4 - err (Fintype.card V) := by
    change 1 - (1 - (1 / 2 : ℝ)) ^ 2 - err (Fintype.card V) = 3 / 4 - err (Fintype.card V)
    ring
  rwa [h34] at hprob

/-- **Matching `3 / 4 + o(1)` tightness on `n = 4 * k + 2` at `p = 1 / 2`**: for every `k ≥ 3`,
there exists a Hamiltonian tournament `T` on `Fin (4 * k + 2)` with
`T.minSemidegree = (4 * k + 2 + 2) / 4 = k + 1` whose uniformly random induced subtournament is
Hamiltonian with probability at most `3 / 4 + 2 * (1 / 2) ^ (2 * k)`. -/
theorem exists_tournament_four_mul_add_two_setBernoulli_half_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ T : Digraph (Fin (4 * k + 2)),
      T.IsTournament ∧ T.IsHamiltonian ∧
      (4 * k + 2 + 2) / 4 = T.minSemidegree ∧
      (setBer((Set.univ : Set (Fin (4 * k + 2))), ⟨1 / 2, by norm_num⟩)).real
        {S : Set (Fin (4 * k + 2)) | (T.induce S).IsHamiltonian} ≤
        3 / 4 + 2 * (1 / 2 : ℝ) ^ (2 * k) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  set n := 4 * k + 2
  have hmod : (n : ℤ) - ((1 : ℕ) : ℤ) ≡ 1 [ZMOD 4] := by rw [Int.ModEq]; omega
  obtain ⟨hE, hcard, -, hprob⟩ :=
    tightness_cyclicThreePartTournament_modEq_one p (t := 1) (n := n) (by omega) hmod
  obtain ⟨T, hT, hT_deg, hT_prob⟩ := exists_fin_tournament_of_card_eq _ hE hcard p
  have hT_eq : T.minSemidegree = k + 1 := by
    rw [hT_deg, minSemidegree_cyclicThreePartTournament (by omega) le_rfl (by omega)]
    omega
  have hdeg_eq : (4 * k + 2 + 2) / 4 = T.minSemidegree := by omega
  have hHam : T.IsHamiltonian :=
    hT.isHamiltonian_of_div_four_le_minSemidegree
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin, hT_eq]; omega)
  have hTP := hT_prob.le.trans hprob
  have hdiv : (n - 1 - 1) / 2 = 2 * k := by omega
  rw [hdiv] at hTP
  have hval : 1 - (1 - (p : ℝ)) ^ (1 + 1) + 2 * (1 - (p : ℝ)) ^ (2 * k) =
      3 / 4 + 2 * (1 / 2 : ℝ) ^ (2 * k) := by
    change 1 - (1 - (1 / 2 : ℝ)) ^ 2 + 2 * (1 - (1 / 2 : ℝ)) ^ (2 * k) =
      3 / 4 + 2 * (1 / 2 : ℝ) ^ (2 * k)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring
  exact ⟨T, hT, hHam, hdeg_eq, hTP.trans_eq hval⟩

end MainTheoremTightness

end Papers.arxiv_2508_03634

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302, https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.RobustCriteria
public import PaperLib.Combinatorics.Digraph.RobustHamilton
public import PaperLib.Combinatorics.Digraph.RobustSplitting
public import Papers.arxiv_2511_11302.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Preparation Tools for Ore-Type Antidirected Hamiltonicity

Formalizes the preparatory lemmas and propositions of Section 3 of
*Ore-type condition for antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`),
bridging the paper's Ore-type degree condition to robust out-expansion and degree discrepancy:

1. **Degree-preserving vertex subset partition (`exists_degreePreserving_subset`, Lemma 3.1)**:
   partitions a subset `S` into `T` of order `m` and `S \ T` preserving all vertex out- and
   in-degrees up to `ε * n`, deduced from
   `ProbabilityTheory.exists_sequential_powersetCard_partition`.
2. **High-minimum-degree induced subgraph (`exists_subgraph_minDegree_ge_avg`, Proposition 3.2)**:
   every nonempty finite simple graph contains a nonempty induced subgraph of minimum degree at
   least the average half-degree `e(G) / |V(G)|`.
3. **Ore-type condition implies linear minimum semidegree (`minSemidegree_ge_of_oreSum`,
   Proposition 3.7)**: every `n`-vertex oriented graph with `σ_{+-}(D) ≥ (n + 3 γ n) / 2` satisfies
   `δ^0(D) ≥ γ n`.
4. **Expander case (`containsCopy_of_oreSum_of_isRobustOutExpander` and
   `hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander`, Lemma 3.8)**:
   combines Proposition 3.7 with Taylor's theorem
   (`Digraph.exists_orientedCycle_copy_of_isRobustOutExpander`).
5. **Edge-density to vertex-degree discrepancy lemmas (`card_outDegreeIn_le_of_arcCountBetween_ge`,
   `card_inDegreeIn_le_of_arcCountBetween_ge`, `card_outDegreeIn_ge_of_arcCountBetween_le`,
   `card_inDegreeIn_ge_of_arcCountBetween_le`, Lemma 3.9)**.

## Main declarations

- `Papers.arxiv_2511_11302.exists_degreePreserving_subset`
- `Papers.arxiv_2511_11302.exists_subgraph_minDegree_ge_avg`
- `Papers.arxiv_2511_11302.minSemidegree_ge_of_oreSum`
- `Papers.arxiv_2511_11302.containsCopy_of_oreSum_of_isRobustOutExpander`
- `Papers.arxiv_2511_11302.hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander`
- `Papers.arxiv_2511_11302.card_outDegreeIn_le_of_arcCountBetween_ge`
- `Papers.arxiv_2511_11302.card_inDegreeIn_le_of_arcCountBetween_ge`
- `Papers.arxiv_2511_11302.card_outDegreeIn_ge_of_arcCountBetween_le`
- `Papers.arxiv_2511_11302.card_inDegreeIn_ge_of_arcCountBetween_le`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 3: `exists_degreePreserving_subset`.
  - Section 3: `exists_subgraph_minDegree_ge_avg`.
  - Section 3: `minSemidegree_ge_of_oreSum`.
  - Section 3: `containsCopy_of_oreSum_of_isRobustOutExpander`,
    `hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander`.
  - Section 3: `card_outDegreeIn_le_of_arcCountBetween_ge`,
    `card_inDegreeIn_le_of_arcCountBetween_ge`, `card_outDegreeIn_ge_of_arcCountBetween_le`,
    `card_inDegreeIn_ge_of_arcCountBetween_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2511_11302

/-! ### Section 1: Degree-Preserving Subset Partition (Lemma 3.1) -/

section RandomPartition

private lemma degreeIn_sdiff_eq {V : Type*} [DecidableEq V] (D : Digraph V) (v : V)
    {S T : Finset V} (hTS : T ⊆ S) :
    outDegreeIn D v (S \ T) + outDegreeIn D v T = outDegreeIn D v S := by
  have h1 := outDegreeIn_union_of_disjoint D v (sdiff_disjoint (s := T) (t := S))
  rw [sdiff_union_of_subset hTS] at h1
  exact h1.symm

private lemma inDegreeIn_sdiff_eq {V : Type*} [DecidableEq V] (D : Digraph V) (v : V)
    {S T : Finset V} (hTS : T ⊆ S) :
    inDegreeIn D v (S \ T) + inDegreeIn D v T = inDegreeIn D v S := by
  simpa using degreeIn_sdiff_eq D.reverse v hTS

private lemma abs_div_sub_mul_eq {a b c d : ℝ} (hb : 0 < b) :
    |a / b - c / d| * b = |a - (b / d) * c| := by
  rw [← abs_of_pos hb, ← abs_mul, sub_mul, abs_of_pos hb, div_mul_cancel₀ _ hb.ne',
    div_mul_eq_mul_div, mul_comm c b]
  congr 1; ring

private lemma exp_union_bound_lt_one {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : 16 / c ^ 2 < (n : ℝ)) :
    ((2 * n : ℕ) : ℝ) * 2 * Real.exp (-(c * (n : ℝ))) < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hhalf_pos : 0 < c * (n : ℝ) / 2 := half_pos hcn_pos
  have hexp1 : c * (n : ℝ) / 2 < Real.exp (c * (n : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ) / 2)]
  have hexp2 : (c * (n : ℝ) / 2) ^ 2 < Real.exp (c * (n : ℝ)) := by
    calc (c * (n : ℝ) / 2) ^ 2 < (Real.exp (c * (n : ℝ) / 2)) ^ 2 :=
          pow_lt_pow_left₀ hexp1 hhalf_pos.le (by norm_num)
      _ = Real.exp (c * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_neg : Real.exp (-(c * (n : ℝ))) < 4 / (c ^ 2 * (n : ℝ) ^ 2) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith [show (c * (n : ℝ) / 2) ^ 2 = c ^ 2 * (n : ℝ) ^ 2 / 4 by ring]
  have hcast : ((2 * n : ℕ) : ℝ) * 2 = 4 * (n : ℝ) := by push_cast; ring
  rw [hcast]
  have hstep : 4 * (n : ℝ) * Real.exp (-(c * (n : ℝ))) <
      4 * (n : ℝ) * (4 / (c ^ 2 * (n : ℝ) ^ 2)) :=
    mul_lt_mul_of_pos_left hexp_neg (by positivity)
  have hfrac : 4 * (n : ℝ) * (4 / (c ^ 2 * (n : ℝ) ^ 2)) = 16 / (c ^ 2 * (n : ℝ)) := by
    have h44 : (4 : ℝ) * 4 = 16 := by norm_num
    field_simp [hc.ne', hn_pos.ne']
    linarith
  rw [hfrac] at hstep
  have hlt1 : 16 / (c ^ 2 * (n : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hn (sq_pos_of_pos hc)
    have hsimp : c ^ 2 * (16 / c ^ 2) = 16 := by field_simp [hc.ne']
    linarith
  exact hstep.trans hlt1

/-- **Degree-preserving subset partition (Lemma 3.1)**:
for every `ε > 0`, there exists `n₀ : ℕ` such that for any `n ≥ n₀` vertices, any `S : Finset V`,
and any `m ≤ #S`, there exists `T ⊆ S` with `#T = m` preserving all out- and in-degrees in `S`
and `S \ T` up to `ε * n`. -/
theorem exists_degreePreserving_subset {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
        n₀ ≤ Fintype.card V →
        ∀ (S : Finset V) (m : ℕ), m ≤ #S →
          ∃ T : Finset V, T ⊆ S ∧ #T = m ∧
            let K : ℝ := (m : ℝ) / (#S : ℝ)
            let n : ℝ := (Fintype.card V : ℝ)
            ∀ v : V,
              |(outDegreeIn D v T : ℝ) - K * (outDegreeIn D v S : ℝ)| ≤ ε * n ∧
              |(inDegreeIn D v T : ℝ) - K * (inDegreeIn D v S : ℝ)| ≤ ε * n ∧
              |(outDegreeIn D v (S \ T) : ℝ) - (1 - K) * (outDegreeIn D v S : ℝ)| ≤ ε * n ∧
              |(inDegreeIn D v (S \ T) : ℝ) - (1 - K) * (inDegreeIn D v S : ℝ)| ≤ ε * n := by
  let ρ : ℝ := ε / 2
  let c : ℝ := 2 * (ε * ρ ^ 2 / 2) ^ 2 * (ρ * ε)
  have hρ : 0 < ρ := half_pos hε
  have hc : 0 < c := by dsimp [c, ρ]; positivity
  refine ⟨Nat.ceil (16 / c ^ 2) + 2, by omega, fun {V} _ _ D hn₀ S m hmS ↦ ?_⟩
  let n : ℝ := (Fintype.card V : ℝ)
  let K : ℝ := (m : ℝ) / (#S : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hn_big : 16 / c ^ 2 < n := by
    have h1 : 16 / c ^ 2 ≤ (Nat.ceil (16 / c ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (16 / c ^ 2) + 2 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn₀
    push_cast at h2; linarith
  by_cases hS0 : #S = 0
  · have hm0 : m = 0 := by omega
    subst hm0
    have hSe : S = ∅ := card_eq_zero.mp hS0
    subst hSe
    refine ⟨∅, empty_subset ∅, card_empty, fun v ↦ ?_⟩
    simp only [sdiff_empty, outDegreeIn_empty, inDegreeIn_empty, CharP.cast_eq_zero,
      mul_zero, sub_self, abs_zero]
    exact ⟨mul_nonneg hε.le hn_pos.le, mul_nonneg hε.le hn_pos.le,
      mul_nonneg hε.le hn_pos.le, mul_nonneg hε.le hn_pos.le⟩
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hK0 : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) hS_pos.le
  have hK1 : K ≤ 1 := (div_le_one hS_pos).mpr (Nat.cast_le.mpr hmS)
  by_cases hm_small : (m : ℝ) < ρ * n
  · obtain ⟨T, hTS, hTm⟩ := exists_subset_card_eq hmS
    refine ⟨T, hTS, hTm, fun v ↦ ?_⟩
    have hout_le : (outDegreeIn D v T : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (outDegreeIn_le_card D v T).trans_eq hTm
    have hin_le : (inDegreeIn D v T : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (inDegreeIn_le_card D v T).trans_eq hTm
    have hout_S : (outDegreeIn D v S : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (outDegreeIn_le_card D v S)
    have hin_S : (inDegreeIn D v S : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (inDegreeIn_le_card D v S)
    have hK_out : K * (outDegreeIn D v S : ℝ) ≤ (m : ℝ) := by
      calc K * (outDegreeIn D v S : ℝ) ≤ K * (#S : ℝ) :=
            mul_le_mul_of_nonneg_left hout_S hK0
        _ = (m : ℝ) := div_mul_cancel₀ _ hS_pos.ne'
    have hK_in : K * (inDegreeIn D v S : ℝ) ≤ (m : ℝ) := by
      calc K * (inDegreeIn D v S : ℝ) ≤ K * (#S : ℝ) :=
            mul_le_mul_of_nonneg_left hin_S hK0
        _ = (m : ℝ) := div_mul_cancel₀ _ hS_pos.ne'
    have hm_eps : (m : ℝ) ≤ ε * n := by dsimp [ρ] at hm_small; linarith
    have hout_diff : (outDegreeIn D v (S \ T) : ℝ) - (1 - K) * (outDegreeIn D v S : ℝ) =
        K * (outDegreeIn D v S : ℝ) - (outDegreeIn D v T : ℝ) := by
      have hd : (outDegreeIn D v (S \ T) : ℝ) + (outDegreeIn D v T : ℝ) =
          (outDegreeIn D v S : ℝ) := by exact_mod_cast degreeIn_sdiff_eq D v hTS
      linarith
    have hin_diff : (inDegreeIn D v (S \ T) : ℝ) - (1 - K) * (inDegreeIn D v S : ℝ) =
        K * (inDegreeIn D v S : ℝ) - (inDegreeIn D v T : ℝ) := by
      have hd : (inDegreeIn D v (S \ T) : ℝ) + (inDegreeIn D v T : ℝ) =
          (inDegreeIn D v S : ℝ) := by exact_mod_cast inDegreeIn_sdiff_eq D v hTS
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (outDegreeIn D v T),
        mul_nonneg hK0 (Nat.cast_nonneg (α := ℝ) (outDegreeIn D v S))]
    · rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (inDegreeIn D v T),
        mul_nonneg hK0 (Nat.cast_nonneg (α := ℝ) (inDegreeIn D v S))]
    · rw [hout_diff, abs_le]; constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (outDegreeIn D v T),
          mul_nonneg hK0 (Nat.cast_nonneg (α := ℝ) (outDegreeIn D v S))]
    · rw [hin_diff, abs_le]; constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (inDegreeIn D v T),
          mul_nonneg hK0 (Nat.cast_nonneg (α := ℝ) (inDegreeIn D v S))]
  by_cases hrem_small : ((#S - m : ℕ) : ℝ) < ρ * n
  · obtain ⟨T', hT'S, hT'm⟩ := exists_subset_card_eq (Nat.sub_le #S m)
    let T : Finset V := S \ T'
    have hTS : T ⊆ S := sdiff_subset
    have hTm : #T = m := by
      rw [card_sdiff_of_subset hT'S, hT'm]; omega
    refine ⟨T, hTS, hTm, fun v ↦ ?_⟩
    have hST_eq : S \ T = T' := Finset.sdiff_sdiff_eq_self hT'S
    have hout_le : (outDegreeIn D v T' : ℝ) ≤ ((#S - m : ℕ) : ℝ) := by
      exact_mod_cast (outDegreeIn_le_card D v T').trans_eq hT'm
    have hin_le : (inDegreeIn D v T' : ℝ) ≤ ((#S - m : ℕ) : ℝ) := by
      exact_mod_cast (inDegreeIn_le_card D v T').trans_eq hT'm
    have hout_S : (outDegreeIn D v S : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (outDegreeIn_le_card D v S)
    have hin_S : (inDegreeIn D v S : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (inDegreeIn_le_card D v S)
    have h1K_nonneg : 0 ≤ 1 - K := sub_nonneg.mpr hK1
    have h1K_eq : (1 - K) * (#S : ℝ) = ((#S - m : ℕ) : ℝ) := by
      have hsub : ((#S - m : ℕ) : ℝ) = (#S : ℝ) - (m : ℝ) := Nat.cast_sub hmS
      rw [hsub]; dsimp [K]; field_simp [hS_pos.ne']
    have h1K_out : (1 - K) * (outDegreeIn D v S : ℝ) ≤ ((#S - m : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hout_S h1K_nonneg).trans_eq h1K_eq
    have h1K_in : (1 - K) * (inDegreeIn D v S : ℝ) ≤ ((#S - m : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hin_S h1K_nonneg).trans_eq h1K_eq
    have hrem_eps : ((#S - m : ℕ) : ℝ) ≤ ε * n := by dsimp [ρ] at hrem_small; linarith
    have hout_diff : (outDegreeIn D v T : ℝ) - K * (outDegreeIn D v S : ℝ) =
        (1 - K) * (outDegreeIn D v S : ℝ) - (outDegreeIn D v T' : ℝ) := by
      have hd : (outDegreeIn D v (S \ T) : ℝ) + (outDegreeIn D v T : ℝ) =
          (outDegreeIn D v S : ℝ) := by exact_mod_cast degreeIn_sdiff_eq D v hTS
      rw [hST_eq] at hd; linarith
    have hin_diff : (inDegreeIn D v T : ℝ) - K * (inDegreeIn D v S : ℝ) =
        (1 - K) * (inDegreeIn D v S : ℝ) - (inDegreeIn D v T' : ℝ) := by
      have hd : (inDegreeIn D v (S \ T) : ℝ) + (inDegreeIn D v T : ℝ) =
          (inDegreeIn D v S : ℝ) := by exact_mod_cast inDegreeIn_sdiff_eq D v hTS
      rw [hST_eq] at hd; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hout_diff, abs_le]; constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (outDegreeIn D v T'),
          mul_nonneg h1K_nonneg (Nat.cast_nonneg (α := ℝ) (outDegreeIn D v S))]
    · rw [hin_diff, abs_le]; constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (inDegreeIn D v T'),
          mul_nonneg h1K_nonneg (Nat.cast_nonneg (α := ℝ) (inDegreeIn D v S))]
    · rw [hST_eq, abs_le]; constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (outDegreeIn D v T'),
          mul_nonneg h1K_nonneg (Nat.cast_nonneg (α := ℝ) (outDegreeIn D v S))]
    · rw [hST_eq, abs_le]; constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) (inDegreeIn D v T'),
          mul_nonneg h1K_nonneg (Nat.cast_nonneg (α := ℝ) (inDegreeIn D v S))]
  push Not at hm_small hrem_small
  have hS_ge_eps : ε * n ≤ (#S : ℝ) := by
    have hsub : ((#S - m : ℕ) : ℝ) = (#S : ℝ) - (m : ℝ) := Nat.cast_sub hmS
    dsimp [ρ] at hm_small hrem_small; linarith
  have hS_le_n : (#S : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ S)
  let sizes : Fin 2 → ℕ := ![m, #S - m]
  have hsum : ∑ i : Fin 2, sizes i = #S := by
    simp only [Fin.sum_univ_two, sizes, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  have hm_ge : ∀ i : Fin 2, ρ * (#S : ℝ) ≤ (sizes i : ℝ) := by
    intro i; fin_cases i
    · exact hm_small.trans' (mul_le_mul_of_nonneg_left hS_le_n hρ.le)
    · exact hrem_small.trans' (mul_le_mul_of_nonneg_left hS_le_n hρ.le)
  let B : V ⊕ V → Finset V := fun b ↦
    Sum.elim (fun v ↦ outNeighborsIn D v univ) (fun v ↦ inNeighborsIn D v univ) b
  have hub : (Fintype.card (V ⊕ V) : ℝ) * 2 *
      Real.exp (-2 * (ε * ρ ^ 2 / 2) ^ 2 * (ρ * (#S : ℝ))) < 1 := by
    have hcard_sum : Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
      simp [Fintype.card_sum]; ring
    rw [hcard_sum]
    have hle_exp : Real.exp (-2 * (ε * ρ ^ 2 / 2) ^ 2 * (ρ * (#S : ℝ))) ≤
        Real.exp (-(c * n)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hS_ge_eps hρ.le
      have hfac : 0 ≤ 2 * (ε * ρ ^ 2 / 2) ^ 2 := by positivity
      dsimp [c]
      nlinarith
    calc ((2 * Fintype.card V : ℕ) : ℝ) * 2 *
          Real.exp (-2 * (ε * ρ ^ 2 / 2) ^ 2 * (ρ * (#S : ℝ)))
        ≤ ((2 * Fintype.card V : ℕ) : ℝ) * 2 * Real.exp (-(c * n)) :=
          mul_le_mul_of_nonneg_left hle_exp (by positivity)
      _ < 1 := exp_union_bound_lt_one hc hn_big
  obtain ⟨W, hdisj, hunion, hcardW, hclose⟩ :=
    ProbabilityTheory.exists_sequential_powersetCard_partition (by omega : 0 < 2)
      (Nat.pos_of_ne_zero hS0) sizes hsum B hρ hε (fun _ ↦ le_rfl) hm_ge hub
  let T : Finset V := W 0
  have hTS : T ⊆ S := by
    rw [← hunion]; exact subset_biUnion_of_mem (u := W) (mem_univ (0 : Fin 2))
  have hTm : #T = m := hcardW 0
  have hST_eq : S \ T = W 1 := by
    rw [← hunion]
    ext x
    simp only [T, mem_sdiff, mem_biUnion, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, hxi⟩, hnx0⟩
      fin_cases i
      · exact (hnx0 hxi).elim
      · exact hxi
    · intro hx1
      exact ⟨⟨1, hx1⟩, fun hx0 ↦ disjoint_left.mp (hdisj 0 1 (by decide)) hx0 hx1⟩
  refine ⟨T, hTS, hTm, fun v ↦ ?_⟩
  have hdeg_out : ∀ U : Finset V, U ∩ outNeighborsIn D v univ = outNeighborsIn D v U := by
    intro U; ext w; simp
  have hdeg_in : ∀ U : Finset V, U ∩ inNeighborsIn D v univ = inNeighborsIn D v U := by
    intro U; ext w; simp
  have hS_out : outNeighborsIn D v univ ∩ S = outNeighborsIn D v S := by
    ext w; simp [and_comm]
  have hS_in : inNeighborsIn D v univ ∩ S = inNeighborsIn D v S := by
    ext w; simp [and_comm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hρ hn_pos) hm_small
  have hrem_pos : (0 : ℝ) < ((#S - m : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hρ hn_pos) hrem_small
  have hm_le_n : (m : ℝ) ≤ n := (Nat.cast_le.mpr hmS).trans hS_le_n
  have hrem_le_n : ((#S - m : ℕ) : ℝ) ≤ n :=
    (Nat.cast_le.mpr (Nat.sub_le #S m)).trans hS_le_n
  have h0_out : |((outDegreeIn D v T : ℝ) / (m : ℝ) -
      (outDegreeIn D v S : ℝ) / (#S : ℝ))| < ε := by
    simpa only [B, Sum.elim_inl, hdeg_out, hS_out, sizes, Matrix.cons_val_zero, outDegreeIn_def, T]
      using hclose 0 (Sum.inl v)
  have h0_in : |((inDegreeIn D v T : ℝ) / (m : ℝ) -
      (inDegreeIn D v S : ℝ) / (#S : ℝ))| < ε := by
    simpa only [B, Sum.elim_inr, hdeg_in, hS_in, sizes, Matrix.cons_val_zero, inDegreeIn_def, T]
      using hclose 0 (Sum.inr v)
  have h1_out : |((outDegreeIn D v (W 1) : ℝ) / ((#S - m : ℕ) : ℝ) -
      (outDegreeIn D v S : ℝ) / (#S : ℝ))| < ε := by
    have h := hclose 1 (Sum.inl v)
    have hs1 : sizes 1 = #S - m := rfl
    rw [hs1] at h
    simpa only [B, Sum.elim_inl, hdeg_out, hS_out, outDegreeIn_def] using h
  have h1_in : |((inDegreeIn D v (W 1) : ℝ) / ((#S - m : ℕ) : ℝ) -
      (inDegreeIn D v S : ℝ) / (#S : ℝ))| < ε := by
    have h := hclose 1 (Sum.inr v)
    have hs1 : sizes 1 = #S - m := rfl
    rw [hs1] at h
    simpa only [B, Sum.elim_inr, hdeg_in, hS_in, inDegreeIn_def] using h
  have h1K : (1 - K) = ((#S - m : ℕ) : ℝ) / (#S : ℝ) := by
    have hsub : ((#S - m : ℕ) : ℝ) = (#S : ℝ) - (m : ℝ) := Nat.cast_sub hmS
    rw [hsub, sub_div, div_self hS_pos.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right h0_out.le hm_pos.le
    rw [abs_div_sub_mul_eq hm_pos] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hm_le_n hε.le)
  · have hmul := mul_le_mul_of_nonneg_right h0_in.le hm_pos.le
    rw [abs_div_sub_mul_eq hm_pos] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hm_le_n hε.le)
  · rw [hST_eq, h1K]
    have hmul := mul_le_mul_of_nonneg_right h1_out.le hrem_pos.le
    rw [abs_div_sub_mul_eq hrem_pos] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hrem_le_n hε.le)
  · rw [hST_eq, h1K]
    have hmul := mul_le_mul_of_nonneg_right h1_in.le hrem_pos.le
    rw [abs_div_sub_mul_eq hrem_pos] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hrem_le_n hε.le)

end RandomPartition

/-! ### Section 2: High-Minimum-Degree Subgraph (Proposition 3.2) -/

section SubgraphMinDegree

/-- **High-minimum-degree induced subgraph (Proposition 3.2)**:
every nonempty finite simple graph `G` contains a nonempty induced subgraph `G[S]` whose minimum
degree is at least `e(G) / |V(G)|`. -/
theorem exists_subgraph_minDegree_ge_avg {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, S.Nonempty ∧
      ∀ v ∈ S, (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
        (#(S.filter (fun w ↦ G.Adj v w)) : ℝ) := by
  classical
  let avg : ℝ := (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  have hmain : ∀ k : ℕ, ∀ T : Finset V, #T = k → T.Nonempty →
      avg * (#T : ℝ) ≤ (#(T.offDiag.filter (fun p ↦ G.Adj p.1 p.2)) : ℝ) / 2 →
      ∃ S : Finset V, S.Nonempty ∧
        ∀ v ∈ S, avg ≤ (#(S.filter (fun w ↦ G.Adj v w)) : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hkT hTne hTavg
      by_cases hall : ∀ v ∈ T, avg ≤ (#(T.filter (fun w ↦ G.Adj v w)) : ℝ)
      · exact ⟨T, hTne, hall⟩
      push Not at hall
      obtain ⟨v, hvT, hvlt⟩ := hall
      let degT : Finset V := T.filter (fun w ↦ G.Adj v w)
      have hdeg_le : #degT ≤ #T - 1 := by
        have hsub : degT ⊆ T.erase v := by
          intro w hw
          simp only [degT, mem_filter] at hw
          exact mem_erase.mpr ⟨fun h ↦ G.loopless.irrefl v (h ▸ hw.2), hw.1⟩
        exact (card_le_card hsub).trans_eq (card_erase_of_mem hvT)
      have hT_ge2 : 2 ≤ #T := by
        by_contra hlt2
        have hT1 : #T = 1 := by have := hTne.card_pos; omega
        have hdeg0 : #degT = 0 := by omega
        have he0 : #(T.offDiag.filter (fun p ↦ G.Adj p.1 p.2)) = 0 := by
          rw [card_eq_zero]; ext p
          simp only [mem_filter, mem_offDiag, notMem_empty, iff_false, not_and]
          rintro ⟨hp1, hp2, hpne⟩ _
          obtain ⟨u, rfl⟩ := card_eq_one.mp hT1
          simp only [mem_singleton] at hp1 hp2
          exact hpne (hp1.trans hp2.symm)
        simp only [hT1, Nat.cast_one, mul_one, he0, Nat.cast_zero, zero_div] at hTavg hvlt
        linarith
      let T' : Finset V := T.erase v
      have hT'ne : T'.Nonempty := by
        rw [← card_pos, card_erase_of_mem hvT]; omega
      have hT'card : #T' < k := by rw [← hkT, card_erase_of_mem hvT]; omega
      let E_T : Finset (V × V) := T.offDiag.filter (fun p ↦ G.Adj p.1 p.2)
      let E_T' : Finset (V × V) := T'.offDiag.filter (fun p ↦ G.Adj p.1 p.2)
      have hsplit : #E_T = #E_T' + 2 * #degT := by
        have hsub : E_T' ⊆ E_T := by
          intro p hp
          simp only [E_T', E_T, T', mem_filter, mem_offDiag, mem_erase] at hp ⊢
          rcases hp with ⟨⟨⟨_, haT⟩, ⟨_, hbT⟩, hab⟩, hadj⟩
          exact ⟨⟨haT, hbT, hab⟩, hadj⟩
        rw [← card_sdiff_add_card_eq_card hsub, add_comm]
        congr 1
        let L : Finset (V × V) := degT.image (fun w ↦ (v, w))
        let R : Finset (V × V) := degT.image (fun w ↦ (w, v))
        have hLR_disj : Disjoint L R := disjoint_left.mpr fun p hpL hpR ↦ by
          obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp hpL
          obtain ⟨w₂, _, hEq⟩ := mem_image.mp hpR
          cases hEq
          exact G.loopless.irrefl v (mem_filter.mp hw₁).2
        have hL_card : #L = #degT := card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
        have hR_card : #R = #degT := card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
        have hsdiff_eq : E_T \ E_T' = L ∪ R := by
          ext ⟨a, b⟩
          simp only [E_T, E_T', T', L, R, degT, mem_sdiff, mem_filter, mem_offDiag, mem_erase,
            mem_union, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨haT, hbT, hab⟩, hadj⟩, hnot⟩
            by_cases hav : a = v
            · subst hav; exact Or.inl ⟨b, ⟨hbT, hadj⟩, rfl, rfl⟩
            · by_cases hbv : b = v
              · subst hbv; exact Or.inr ⟨a, ⟨haT, hadj.symm⟩, rfl, rfl⟩
              · exact (hnot ⟨⟨⟨hav, haT⟩, ⟨hbv, hbT⟩, hab⟩, hadj⟩).elim
          · rintro (⟨w, ⟨hwT, hvw⟩, rfl, rfl⟩ | ⟨w, ⟨hwT, hvw⟩, rfl, rfl⟩)
            · refine ⟨⟨⟨hvT, hwT, fun h ↦ G.loopless.irrefl v (h ▸ hvw)⟩, hvw⟩, ?_⟩
              simp
            · refine ⟨⟨⟨hwT, hvT, fun h ↦ G.loopless.irrefl v (h ▸ hvw)⟩, hvw.symm⟩, ?_⟩
              simp
        rw [hsdiff_eq, card_union_of_disjoint hLR_disj, hL_card, hR_card, two_mul]
      have hT'avg : avg * (#T' : ℝ) ≤ (#E_T' : ℝ) / 2 := by
        have hc1 : (#T' : ℝ) = (#T : ℝ) - 1 := by
          rw [card_erase_of_mem hvT]
          exact (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ #T)).trans (by simp)
        have hc2 : (#E_T : ℝ) = (#E_T' : ℝ) + 2 * (#degT : ℝ) := by exact_mod_cast hsplit
        rw [hc1]
        nlinarith [show avg * (#T : ℝ) ≤ (#E_T : ℝ) / 2 from hTavg]
      exact ih #T' hT'card T' rfl hT'ne hT'avg
  have huniv_ne : (univ : Finset V).Nonempty := univ_nonempty
  have huniv_avg : avg * (#(univ : Finset V) : ℝ) ≤
      (#((univ : Finset V).offDiag.filter (fun p ↦ G.Adj p.1 p.2)) : ℝ) / 2 := by
    have hcard : #(univ : Finset V) = Fintype.card V := card_univ
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_deg : #((univ : Finset V).offDiag.filter (fun p ↦ G.Adj p.1 p.2)) =
        2 * G.edgeFinset.card := by
      let fiber : V → Finset (V × V) := fun a ↦
        ((univ : Finset V).filter (fun b ↦ G.Adj a b)).image (fun b ↦ (a, b))
      have hfib : #((univ : Finset V).offDiag.filter (fun p ↦ G.Adj p.1 p.2)) =
          ∑ a ∈ (univ : Finset V), #(fiber a) := by
        rw [← card_biUnion (fun a _ b _ hab ↦ disjoint_left.mpr fun p hp1 hp2 ↦ by
          obtain ⟨w₁, _, rfl⟩ := mem_image.mp hp1
          obtain ⟨w₂, _, hEq⟩ := mem_image.mp hp2
          exact hab (Prod.mk.inj hEq).1.symm)]
        congr 1; ext p; rcases p with ⟨a, b⟩
        simp only [fiber, mem_filter, mem_offDiag, mem_univ, true_and, mem_biUnion, mem_image,
          Prod.mk.injEq]
        refine ⟨fun ⟨hab, hadj⟩ ↦ ⟨a, b, hadj, rfl, rfl⟩, ?_⟩
        rintro ⟨a', b', hadj, rfl, rfl⟩
        exact ⟨fun h ↦ G.loopless.irrefl a' (h ▸ hadj), hadj⟩
      rw [hfib]
      have hdeg_eq : ∑ a ∈ (univ : Finset V), #(fiber a) = ∑ v : V, G.degree v := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
        simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
      rw [hdeg_eq, G.sum_degrees_eq_twice_card_edges, mul_comm]
    rw [hcard, hsum_deg]
    dsimp [avg]
    rw [div_mul_cancel₀ _ hn_pos.ne']
    push_cast; linarith
  exact hmain (Fintype.card V) univ card_univ huniv_ne huniv_avg

end SubgraphMinDegree

/-! ### Section 3: Ore-Type Condition Implies Linear Semidegree (Proposition 3.7) -/

section OreSemidegree

/-- **Ore-type condition implies linear minimum semidegree (Proposition 3.7)**: if `D` is a
finite oriented graph on `n` vertices with
`σ_{+-}(D) ≥ (n + 3 γ n) / 2`, then `δ^0(D) ≥ γ n`. -/
theorem minSemidegree_ge_of_oreSum {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {γ : ℝ}
    (hore : ((Fintype.card V : ℝ) + 3 * γ * (Fintype.card V : ℝ)) / 2 ≤ (oreSum D : ℝ)) :
    γ * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  by_cases hγ0 : γ ≤ 0
  · have hnonpos : γ * (Fintype.card V : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hγ0 (Nat.cast_nonneg _)
    exact hnonpos.trans (Nat.cast_nonneg _)
  push Not at hγ0
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  suffices h_in : ∀ {E : Digraph V}, E.IsOriented →
      ((Fintype.card V : ℝ) + 3 * γ * (Fintype.card V : ℝ)) / 2 ≤ (oreSum E : ℝ) →
      ∀ v : V, γ * (Fintype.card V : ℝ) ≤ (E.inDegree v : ℝ) by
    rw [Digraph.real_le_minSemidegree_iff]
    intro v
    refine ⟨?_, h_in hD hore v⟩
    simpa using h_in (E := D.reverse) (fun _ _ huv hvu ↦ hD hvu huv) (by simpa using hore) v
  intro E hE horeE v
  by_contra hlt
  push Not at hlt
  classical
  let X : Finset V := inNeighborsIn E v univ
  let Y : Finset V := univ \ (X ∪ {v})
  have hv_not_X : v ∉ X := fun hv ↦ hE.isLoopless v (mem_inNeighborsIn_iff.mp hv).2
  have hX_card : #X = E.inDegree v := inDegreeIn_univ E v
  have hsub_univ : X ∪ {v} ⊆ univ := subset_univ _
  have hY_card : #Y + #X + 1 = Fintype.card V := by
    have h1 := card_sdiff_add_card_eq_card hsub_univ
    rw [card_univ, card_union_of_disjoint (disjoint_singleton_right.mpr hv_not_X),
      card_singleton] at h1
    dsimp [Y]; omega
  by_cases hY0 : #Y = 0
  · by_cases hcard1 : Fintype.card V = 1
    · have hemp : {p : V × V | p.1 ≠ p.2 ∧ ¬ E.Adj p.1 p.2} = ∅ := by
        ext ⟨a, b⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hab; exact (hab (Fintype.card_le_one_iff.mp (by omega) a b)).elim
      have hore0 : oreSum E = 0 := by rw [oreSum_def, hemp, Set.image_empty, Nat.sInf_empty]
      have hn1 : (Fintype.card V : ℝ) = 1 := by exact_mod_cast hcard1
      rw [hore0, Nat.cast_zero, hn1] at horeE
      linarith
    have hcard2 : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
    have hn_le_X1 : (Fintype.card V : ℝ) ≤ (#X : ℝ) + 1 := by
      exact_mod_cast (by omega : Fintype.card V ≤ #X + 1)
    have hX_lt : (#X : ℝ) < γ * (Fintype.card V : ℝ) := by rw [hX_card]; exact hlt
    have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
    have hγ_half : 1 / 2 < γ := by nlinarith
    obtain ⟨a, b, hab, hadj⟩ := exists_non_adj_of_isOriented hE hcard2
    have hbound : (oreSum E : ℝ) ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
      have h1 : oreSum E ≤ E.outDegree a + E.inDegree b := oreSum_le hab hadj
      have h2 : E.outDegree a ≤ Fintype.card V - 1 := by
        have := outDegreeIn_add_inDegreeIn_le_card_sdiff hE a univ
        simp only [outDegreeIn_univ, card_sdiff_of_subset (subset_univ _), card_univ,
          card_singleton] at this
        omega
      have h3 : E.inDegree b ≤ Fintype.card V - 1 := by
        have := outDegreeIn_add_inDegreeIn_le_card_sdiff hE b univ
        simp only [inDegreeIn_univ, card_sdiff_of_subset (subset_univ _), card_univ,
          card_singleton] at this
        omega
      have hle_nat : (oreSum E : ℝ) ≤ ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : oreSum E ≤ 2 * (Fintype.card V - 1))
      have hsub1 : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 :=
        (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ Fintype.card V)).trans (by simp)
      push_cast at hle_nat; rw [hsub1] at hle_nat; exact hle_nat
    nlinarith
  have hY_ne : Y.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hY0)
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY0)
  have hy_out : ∀ y ∈ Y, ((Fintype.card V : ℝ) + γ * (Fintype.card V : ℝ)) / 2 <
      (E.outDegree y : ℝ) := by
    intro y hy
    have hy_prop : y ≠ v ∧ y ∉ X := by
      simpa [Y, mem_sdiff, mem_union, mem_singleton, not_or] using hy
    have hnot_adj : ¬ E.Adj y v := fun hadj ↦
      hy_prop.2 (mem_inNeighborsIn_iff.mpr ⟨mem_univ y, hadj⟩)
    have hore_y : (oreSum E : ℝ) ≤ (E.outDegree y : ℝ) + (E.inDegree v : ℝ) := by
      exact_mod_cast oreSum_le hy_prop.1 hnot_adj
    linarith
  have hsum_gt : (#Y : ℝ) * (((Fintype.card V : ℝ) + γ * (Fintype.card V : ℝ)) / 2) <
      ∑ y ∈ Y, (E.outDegree y : ℝ) := by
    calc (#Y : ℝ) * (((Fintype.card V : ℝ) + γ * (Fintype.card V : ℝ)) / 2)
        = ∑ _y ∈ Y, (((Fintype.card V : ℝ) + γ * (Fintype.card V : ℝ)) / 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ < ∑ y ∈ Y, (E.outDegree y : ℝ) := sum_lt_sum_of_nonempty hY_ne hy_out
  have hsum_le : ∑ y ∈ Y, E.outDegree y ≤ #Y * #X + E.arcCountBetween Y Y := by
    have hpart : ∀ y ∈ Y, E.outDegree y ≤ #X + outDegreeIn E y Y := by
      intro y hy
      have hy_prop : y ≠ v ∧ y ∉ X := by
        simpa [Y, mem_sdiff, mem_union, mem_singleton, not_or] using hy
      have hsub : outNeighborsIn E y univ ⊆ X ∪ outNeighborsIn E y Y := by
        intro w hw
        have hadj : E.Adj y w := (mem_outNeighborsIn_iff.mp hw).2
        by_cases hwv : w = v
        · subst hwv; exact (hy_prop.2 (mem_inNeighborsIn_iff.mpr ⟨mem_univ y, hadj⟩)).elim
        · by_cases hwX : w ∈ X
          · exact mem_union_left _ hwX
          · exact mem_union_right _ (mem_outNeighborsIn_iff.mpr
              ⟨mem_sdiff.mpr ⟨mem_univ w, by simp [hwX, hwv]⟩, hadj⟩)
      calc E.outDegree y = #(outNeighborsIn E y univ) := by rw [← outDegreeIn_univ]; rfl
        _ ≤ #(X ∪ outNeighborsIn E y Y) := card_le_card hsub
        _ ≤ #X + #(outNeighborsIn E y Y) := card_union_le _ _
        _ = #X + outDegreeIn E y Y := rfl
    calc ∑ y ∈ Y, E.outDegree y ≤ ∑ y ∈ Y, (#X + outDegreeIn E y Y) := sum_le_sum hpart
      _ = #Y * #X + E.arcCountBetween Y Y := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, arcCountBetween_eq_sum_outDegreeIn]
  have hYY : 2 * E.arcCountBetween Y Y ≤ #Y * (#Y - 1) := two_mul_arcCountBetween_self_le hE Y
  have hsum_ub : (∑ y ∈ Y, (E.outDegree y : ℝ)) ≤
      (#Y : ℝ) * (((Fintype.card V : ℝ) + (#X : ℝ) - 2) / 2) := by
    have hmul_eq : #Y * (2 * #X + (#Y - 1)) = 2 * (#Y * #X) + #Y * (#Y - 1) := by ring
    have h1 : 2 * ∑ y ∈ Y, E.outDegree y ≤ #Y * (2 * #X + (#Y - 1)) := by omega
    have h1r : 2 * ∑ y ∈ Y, (E.outDegree y : ℝ) ≤
        (#Y : ℝ) * (2 * (#X : ℝ) + ((#Y - 1 : ℕ) : ℝ)) := by exact_mod_cast h1
    have hYsub : ((#Y - 1 : ℕ) : ℝ) = (#Y : ℝ) - 1 :=
      (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ #Y)).trans (by simp)
    have hYsum : (#Y : ℝ) + (#X : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hY_card
    rw [hYsub] at h1r
    nlinarith
  rw [hX_card] at hsum_ub
  nlinarith

end OreSemidegree

/-! ### Section 4: Expander Case (Lemma 3.8) -/

section ExpanderCase

/-- **Expander case for arbitrary oriented Hamilton cycles**:
for every `γ > 0`, there exists `τ₀ > 0` such that for all `0 < ν ≤ τ ≤ τ₀`, there exists
`n₀ ≥ 3` such that every robust `(ν, τ)`-out-expander oriented graph `D` on `n ≥ n₀` vertices with
`σ_{+-}(D) ≥ (n + 3 γ n) / 2` contains a copy of `Digraph.orientedCycle n dirs` for every
`dirs : ZMod n → Bool`. -/
theorem containsCopy_of_oreSum_of_isRobustOutExpander.{u} {γ : ℝ} (hγ : 0 < γ) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∀ {ν : ℝ}, 0 < ν → ν ≤ τ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V → D.IsRobustOutExpander ν τ →
            ((Fintype.card V : ℝ) + 3 * γ * (Fintype.card V : ℝ)) / 2 ≤ (oreSum D : ℝ) →
            ∀ dirs : ZMod (Fintype.card V) → Bool,
              (Digraph.orientedCycle (Fintype.card V) dirs).ContainsCopy D := by
  obtain ⟨τ₀, hτ₀, h1⟩ := Digraph.exists_orientedCycle_copy_of_isRobustOutExpander.{u} hγ
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, h2⟩ := h1 hτ0 hττ₀
  refine fun {ν} hν0 _ ↦ ?_
  obtain ⟨n₀, hn₀3, h3⟩ := h2 (lt_min hν0 hν₀) (min_le_right _ _)
  refine ⟨n₀, hn₀3, fun {V} _ D hD hn₀ hD_exp hore dirs ↦ ?_⟩
  exact h3 D hn₀ (hD_exp.mono le_rfl (min_le_left _ _) le_rfl) (minSemidegree_ge_of_oreSum hD hore)
    dirs

/-- **Expander case for antidirected Hamilton cycles**:
when `n ≥ n₀` is even, the same hypotheses guarantee `HasAntiDirectedHamiltonCycle D`. -/
theorem hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander.{u} {γ : ℝ} (hγ : 0 < γ) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∀ {ν : ℝ}, 0 < ν → ν ≤ τ →
        ∃ n₀ : ℕ, 3 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V → Even (Fintype.card V) →
            D.IsRobustOutExpander ν τ →
            ((Fintype.card V : ℝ) + 3 * γ * (Fintype.card V : ℝ)) / 2 ≤ (oreSum D : ℝ) →
            HasAntiDirectedHamiltonCycle D := by
  obtain ⟨τ₀, hτ₀, h1⟩ := containsCopy_of_oreSum_of_isRobustOutExpander.{u} hγ
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ {ν} hν0 hντ ↦ ?_⟩
  obtain ⟨n₀, hn₀3, h2⟩ := h1 hτ0 hττ₀ hν0 hντ
  refine ⟨n₀, hn₀3, fun {V} _ D hD hn₀ heven hD_exp hore ↦ ?_⟩
  refine ⟨alternatingCycleDirs (Fintype.card V),
    isAntiDirected_orientedCycle_alternating (by omega) heven,
    h2 D hD hn₀ hD_exp hore _⟩

end ExpanderCase

/-! ### Section 5: Discrepancy Lemmas (Lemma 3.9) -/

section Discrepancy

variable {V : Type*}

/-- **Discrepancy lemma (i), out-degrees (Lemma 3.9 (i))**:
if `e(X, Y) ≥ |X| * |Y| - c * n ^ 2` with `0 < r` and `0 < n`, then at most `(c / r) * n` vertices
`x ∈ X` have `d^+(x, Y) ≤ |Y| - r * n`. -/
theorem card_outDegreeIn_le_of_arcCountBetween_ge [Fintype V] (D : Digraph V)
    (X Y : Finset V) {c r : ℝ} (hr : 0 < r) (hn : 0 < (Fintype.card V : ℝ))
    (he : (#X : ℝ) * (#Y : ℝ) - c * (Fintype.card V : ℝ) ^ 2 ≤ (D.arcCountBetween X Y : ℝ)) :
    (#(X.filter (fun x ↦
        (outDegreeIn D x Y : ℝ) ≤ (#Y : ℝ) - r * (Fintype.card V : ℝ))) : ℝ) ≤
      (c / r) * (Fintype.card V : ℝ) := by
  classical
  let Bad := X.filter (fun x ↦ (outDegreeIn D x Y : ℝ) ≤ (#Y : ℝ) - r * (Fintype.card V : ℝ))
  let n : ℝ := (Fintype.card V : ℝ)
  have hsum : (∑ x ∈ X, ((#Y : ℝ) - (outDegreeIn D x Y : ℝ))) ≤ c * n ^ 2 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have harc : (D.arcCountBetween X Y : ℝ) = ∑ x ∈ X, (outDegreeIn D x Y : ℝ) := by
      exact_mod_cast arcCountBetween_eq_sum_outDegreeIn D X Y
    linarith
  have hbad_le : (#Bad : ℝ) * (r * n) ≤ ∑ x ∈ X, ((#Y : ℝ) - (outDegreeIn D x Y : ℝ)) := by
    calc (#Bad : ℝ) * (r * n) = ∑ _x ∈ Bad, (r * n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bad, ((#Y : ℝ) - (outDegreeIn D x Y : ℝ)) := by
          refine sum_le_sum fun x hx ↦ ?_
          have hle := (mem_filter.mp hx).2
          linarith
      _ ≤ ∑ x ∈ X, ((#Y : ℝ) - (outDegreeIn D x Y : ℝ)) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦ ?_
          have : (outDegreeIn D x Y : ℝ) ≤ (#Y : ℝ) := Nat.cast_le.mpr (outDegreeIn_le_card D x Y)
          linarith
  have hmul : (#Bad : ℝ) * (r * n) ≤ c * n ^ 2 := hbad_le.trans hsum
  have hpos : 0 < r * n := mul_pos hr hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  nlinarith

/-- **Discrepancy lemma (i), in-degrees (Lemma 3.9 (i))**:
if `e(X, Y) ≥ |X| * |Y| - c * n ^ 2` with `0 < r` and `0 < n`, then at most `(c / r) * n` vertices
`y ∈ Y` have `d^-(y, X) ≤ |X| - r * n`. -/
theorem card_inDegreeIn_le_of_arcCountBetween_ge [Fintype V] (D : Digraph V)
    (X Y : Finset V) {c r : ℝ} (hr : 0 < r) (hn : 0 < (Fintype.card V : ℝ))
    (he : (#X : ℝ) * (#Y : ℝ) - c * (Fintype.card V : ℝ) ^ 2 ≤ (D.arcCountBetween X Y : ℝ)) :
    (#(Y.filter (fun y ↦
        (inDegreeIn D y X : ℝ) ≤ (#X : ℝ) - r * (Fintype.card V : ℝ))) : ℝ) ≤
      (c / r) * (Fintype.card V : ℝ) := by
  have he' : (#Y : ℝ) * (#X : ℝ) - c * (Fintype.card V : ℝ) ^ 2 ≤
      (D.reverse.arcCountBetween Y X : ℝ) := by
    rw [D.arcCountBetween_reverse]; linarith
  simpa using card_outDegreeIn_le_of_arcCountBetween_ge D.reverse Y X hr hn he'

/-- **Discrepancy lemma (ii), out-degrees (Lemma 3.9 (ii))**:
if `e(X, Y) ≤ c * n ^ 2` with `0 < r` and `0 < n`, then at most `(c / r) * n` vertices
`x ∈ X` have `d^+(x, Y) ≥ r * n`. -/
theorem card_outDegreeIn_ge_of_arcCountBetween_le [Fintype V] (D : Digraph V)
    (X Y : Finset V) {c r : ℝ} (hr : 0 < r) (hn : 0 < (Fintype.card V : ℝ))
    (he : (D.arcCountBetween X Y : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 2) :
    (#(X.filter (fun x ↦ r * (Fintype.card V : ℝ) ≤ (outDegreeIn D x Y : ℝ))) : ℝ) ≤
      (c / r) * (Fintype.card V : ℝ) := by
  classical
  let Bad := X.filter (fun x ↦ r * (Fintype.card V : ℝ) ≤ (outDegreeIn D x Y : ℝ))
  let n : ℝ := (Fintype.card V : ℝ)
  have harc : ∑ x ∈ X, (outDegreeIn D x Y : ℝ) ≤ c * n ^ 2 := by
    have h1 : (D.arcCountBetween X Y : ℝ) = ∑ x ∈ X, (outDegreeIn D x Y : ℝ) := by
      exact_mod_cast arcCountBetween_eq_sum_outDegreeIn D X Y
    linarith
  have hbad_le : (#Bad : ℝ) * (r * n) ≤ ∑ x ∈ X, (outDegreeIn D x Y : ℝ) := by
    calc (#Bad : ℝ) * (r * n) = ∑ _x ∈ Bad, (r * n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bad, (outDegreeIn D x Y : ℝ) := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ X, (outDegreeIn D x Y : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have hmul : (#Bad : ℝ) * (r * n) ≤ c * n ^ 2 := hbad_le.trans harc
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  nlinarith

/-- **Discrepancy lemma (ii), in-degrees (Lemma 3.9 (ii))**:
if `e(X, Y) ≤ c * n ^ 2` with `0 < r` and `0 < n`, then at most `(c / r) * n` vertices
`y ∈ Y` have `d^-(y, X) ≥ r * n`. -/
theorem card_inDegreeIn_ge_of_arcCountBetween_le [Fintype V] (D : Digraph V)
    (X Y : Finset V) {c r : ℝ} (hr : 0 < r) (hn : 0 < (Fintype.card V : ℝ))
    (he : (D.arcCountBetween X Y : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 2) :
    (#(Y.filter (fun y ↦ r * (Fintype.card V : ℝ) ≤ (inDegreeIn D y X : ℝ))) : ℝ) ≤
      (c / r) * (Fintype.card V : ℝ) := by
  have he' : (D.reverse.arcCountBetween Y X : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 2 := by
    rw [D.arcCountBetween_reverse]; exact he
  simpa using card_outDegreeIn_ge_of_arcCountBetween_le D.reverse Y X hr hn he'

end Discrepancy

end Papers.arxiv_2511_11302

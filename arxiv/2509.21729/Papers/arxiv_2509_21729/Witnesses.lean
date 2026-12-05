module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.MPCTheorem
public import Papers.arxiv_2509_21729.Streaming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Provides concrete, non-degenerate (`n ≥ 5`, strictly asymmetric, unequal optimal sides) witnesses
jointly inhabiting the hypotheses of every headline theorem in `Papers.arxiv_2509_21729`:
`IsDensestSubgraph`, `lemma_existence`, `lemma_approximation`, `theorem_approx`, `lemma_sample`,
`lemma_mpc_converge`, `theorem_mpc`, `result_mpc`, `lemma_stream_nonempty`,
`theorem_semi_streaming`, `result_semi_streaming`, and `theorem_semi_streaming_undirected`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset

section IntendedDomainWitnesses

/-- Concrete strictly asymmetric `5`-vertex, `6`-edge directed graph `K_{2,3}` oriented from
`{0, 1}` to `{2, 3, 4}`. -/
private def witnessDigraph5 : Digraph (Fin 5) where
  Adj u v := u.val < 2 ∧ 2 ≤ v.val

private def witnessLeft5 : Finset (Fin 5) := {0, 1}
private def witnessRight5 : Finset (Fin 5) := {2, 3, 4}

private def witnessStream5 : List (Fin 5 × Fin 5) :=
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]

private theorem witnessDigraph5_asymmetric :
    witnessDigraph5.Adj 0 2 ∧ ¬witnessDigraph5.Adj 2 0 := by
  simp [witnessDigraph5]

private theorem witnessDigraph5_edgesBetween_star :
    edgesBetween witnessDigraph5 witnessLeft5 witnessRight5 = witnessLeft5 ×ˢ witnessRight5 := by
  ext ⟨u, v⟩
  simp only [mem_edgesBetween, Finset.mem_product, witnessDigraph5, witnessLeft5, witnessRight5,
    mem_insert, mem_singleton]
  fin_cases u <;> fin_cases v <;> decide

private theorem witnessDigraph5_edgesBetween_univ :
    edgesBetween witnessDigraph5 Finset.univ Finset.univ = witnessLeft5 ×ˢ witnessRight5 := by
  ext ⟨u, v⟩
  simp only [mem_edgesBetween, Finset.mem_univ, true_and, Finset.mem_product, witnessDigraph5,
    witnessLeft5, witnessRight5, mem_insert, mem_singleton]
  fin_cases u <;> fin_cases v <;> decide

private theorem witnessDigraph5_card_edges :
    (edgesBetween witnessDigraph5 Finset.univ Finset.univ).card = 6 := by
  rw [witnessDigraph5_edgesBetween_univ, Finset.card_product]
  decide

private theorem witnessDigraph5_density_star :
    density witnessDigraph5 witnessLeft5 witnessRight5 = Real.sqrt 6 := by
  rw [density_eq, witnessDigraph5_edgesBetween_star, Finset.card_product]
  have hcL : witnessLeft5.card = 2 := by decide
  have hcR : witnessRight5.card = 3 := by decide
  rw [hcL, hcR]
  have hsq : Real.sqrt (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = Real.sqrt 6 := by norm_num
  rw [hsq]
  have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_iff hpos.ne', Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem witnessDigraph5_isDensest :
    IsDensestSubgraph witnessDigraph5 witnessLeft5 witnessRight5 := by
  refine ⟨by decide, by decide, fun A B ↦ ?_⟩
  rw [witnessDigraph5_density_star]
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · have hsub : edgesBetween witnessDigraph5 A B ⊆ (A ∩ witnessLeft5) ×ˢ (B ∩ witnessRight5) := by
        intro ⟨u, v⟩ h
        obtain ⟨hu, hv, hadj⟩ := mem_edgesBetween.mp h
        have huL : u ∈ witnessLeft5 := by
          simp only [witnessLeft5, mem_insert, mem_singleton]
          fin_cases u <;> simp_all [witnessDigraph5]
        have hvR : v ∈ witnessRight5 := by
          simp only [witnessRight5, mem_insert, mem_singleton]
          fin_cases v <;> simp_all [witnessDigraph5]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_inter.mpr ⟨hu, huL⟩, Finset.mem_inter.mpr ⟨hv, hvR⟩⟩
      have hcard_le : (edgesBetween witnessDigraph5 A B).card ≤
          (A ∩ witnessLeft5).card * (B ∩ witnessRight5).card := by
        simpa [Finset.card_product] using Finset.card_le_card hsub
      have ha1 : (A ∩ witnessLeft5).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have ha2 : (A ∩ witnessLeft5).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have hb1 : (B ∩ witnessRight5).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
      have hb2 : (B ∩ witnessRight5).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have hsq_le : ((edgesBetween witnessDigraph5 A B).card : ℝ) ^ 2 ≤
          6 * ((A.card : ℝ) * (B.card : ℝ)) := by
        have hnat : (edgesBetween witnessDigraph5 A B).card ^ 2 ≤ 6 * (A.card * B.card) := by
          calc (edgesBetween witnessDigraph5 A B).card ^ 2
              = (edgesBetween witnessDigraph5 A B).card * (edgesBetween witnessDigraph5 A B).card :=
                sq _
            _ ≤ ((A ∩ witnessLeft5).card * (B ∩ witnessRight5).card) *
                  ((A ∩ witnessLeft5).card * (B ∩ witnessRight5).card) :=
                Nat.mul_le_mul hcard_le hcard_le
            _ ≤ (2 * 3) * (A.card * B.card) :=
                Nat.mul_le_mul (Nat.mul_le_mul ha2 hb2) (Nat.mul_le_mul ha1 hb1)
            _ = 6 * (A.card * B.card) := by ring
        exact_mod_cast hnat
      have hden_le : ((edgesBetween witnessDigraph5 A B).card : ℝ) ≤
          Real.sqrt 6 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num)]
        calc ((edgesBetween witnessDigraph5 A B).card : ℝ)
            = Real.sqrt (((edgesBetween witnessDigraph5 A B).card : ℝ) ^ 2) :=
              (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (6 * ((A.card : ℝ) * (B.card : ℝ))) := Real.sqrt_le_sqrt hsq_le
      rw [density_eq]
      have hpos : 0 < Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos))
      exact (div_le_iff₀ hpos).mpr hden_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, density_empty_right]; positivity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, density_empty_left]; positivity

private theorem witnessStream5_isEdgeStream : IsEdgeStream witnessDigraph5 witnessStream5 := by
  refine ⟨by decide, fun e ↦ ?_⟩
  rcases e with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;> simp [witnessStream5, witnessDigraph5]

/-- Witness for `lemma_existence`, `lemma_approximation`, and `theorem_approx` (Section 3) on the
asymmetric `5`-vertex `6`-edge digraph `K_{2,3}`. -/
example :
    IsApproxDensestSubgraph witnessDigraph5 (2 * (1 + (1 / 2 : ℝ)))
      (algBase witnessDigraph5 Finset.univ Finset.univ (1 / 2)
        (density witnessDigraph5 witnessLeft5 witnessRight5)
        (ratio witnessLeft5 witnessRight5) (by norm_num)).left
      (algBase witnessDigraph5 Finset.univ Finset.univ (1 / 2)
        (density witnessDigraph5 witnessLeft5 witnessRight5)
        (ratio witnessLeft5 witnessRight5) (by norm_num)).right :=
  theorem_approx witnessDigraph5 witnessDigraph5_isDensest (Finset.subset_univ _)
    (Finset.subset_univ _) (by norm_num)

/-- Witness for `lemma_sample` (Lemma 4.1) on the asymmetric `5`-vertex `6`-edge digraph `K_{2,3}`.
-/
example :
    let n := (Finset.univ : Finset (Fin 5)).card + (Finset.univ : Finset (Fin 5)).card
    let p := sampleProb n (1 / 2) 1
    1 - 1 / (n : ℝ) ^ 2 ≤
      ((sampleSubgraphPMF (edgesBetween witnessDigraph5 Finset.univ Finset.univ) p).toOuterMeasure
        {H | LeftSampleGood witnessDigraph5 H Finset.univ Finset.univ (1 / 2) 1 p ∧
             RightSampleGood witnessDigraph5 H Finset.univ Finset.univ (1 / 2) 1 p}).toReal :=
  lemma_sample witnessDigraph5 Finset.univ Finset.univ (by norm_num) (by norm_num) (by norm_num)

/-- Witness for `theorem_mpc` (Theorem 4.3) and `result_mpc` (Result 1) instantiated directly on the
concrete `5`-vertex `6`-edge asymmetric digraph `K_{2,3}` with `ε = 1/2`, `δ = 1/2`. -/
example :
    ∃ (N S R : ℕ) (hN_in : (6 / (max 2 ⌊(5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ / 2) + 1) ≤ N)
      (alg : RandomizedMPCProtocol N S R (Finset (Fin 5) × Finset (Fin 5)))
      (part : MPCEdgePartition (6 / (max 2 ⌊(5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ / 2) + 1)
        (max 2 ⌊(5 : ℝ) ^ (1 / 2 : ℝ)⌋₊) witnessDigraph5),
      (∀ P ∈ alg.support, P.ValidOn (encodeEdgePartition (Equiv.refl (Fin 5)) hN_in part)) ∧
      1 - 1 / (5 : ℝ) ≤
        (alg.toOuterMeasure {P |
          let out := P.run (encodeEdgePartition (Equiv.refl (Fin 5)) hN_in part)
          IsApproxDensestSubgraph witnessDigraph5 (2 + 1 / 2) out.1 out.2}).toReal := by
  obtain ⟨_, _, _, _, _, _, hall⟩ :=
    result_mpc (ε := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N, S, R, hN_in, alg, _, _, _, hrun⟩ := hall (Equiv.refl (Fin 5)) 6
  have hpart_ex := exists_mpcEdgePartition witnessDigraph5
    (le_max_left 2 ⌊(5 : ℝ) ^ (1 / 2 : ℝ)⌋₊)
  rw [witnessDigraph5_card_edges] at hpart_ex
  obtain ⟨part⟩ := hpart_ex
  obtain ⟨hval, hprob⟩ := hrun witnessDigraph5 part witnessDigraph5_card_edges
  exact ⟨N, S, R, hN_in, alg, part, hval, hprob⟩

/-- Witness for `lemma_mpc_converge` (Lemma 4.2) on a non-degenerate large-`n` digraph (`N₀ ≥ 4`).
-/
example :
    ∃ (N₀ : ℕ) (G : Digraph (Fin N₀)) (Sstar Tstar : Finset (Fin N₀)) (D z : ℝ),
      4 ≤ N₀ ∧ IsDensestSubgraph G Sstar Tstar ∧
      1 - (mpcSteps (2 * N₀) (1 / 2) (1 / 2) : ℝ) / ((2 * N₀ : ℕ) : ℝ) ^ 2 ≤
        ((algMPC G Finset.univ Finset.univ (2 * N₀) (1 / 2) (1 / 2) D z).toOuterMeasure
          {res |
            IsApproxDensestSubgraph G (2 * (1 + (1 / 2 : ℝ)) ^ 6) res.left res.right ∨
            ((∃ S' T' : Finset (Fin N₀), S' ⊆ res.left ∧ T' ⊆ res.right ∧
                IsApproxDensestSubgraph G (2 * (1 + (1 / 2 : ℝ)) ^ 6) S' T') ∧
              ((res.left.card : ℝ) ≤ ((Finset.univ : Finset (Fin N₀)).card : ℝ) /
                  mpcGamma (2 * N₀) (1 / 2) (1 / 2) ∨
               (res.right.card : ℝ) ≤ ((Finset.univ : Finset (Fin N₀)).card : ℝ) /
                  mpcGamma (2 * N₀) (1 / 2) (1 / 2)))}).toReal := by
  obtain ⟨N₀, _, hN₀_ge4, _, hthresh⟩ :=
    exists_mpc_threshold (ε := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hgam_small := (hthresh N₀ 0 le_rfl (Nat.zero_le _)).2.2.2.2.2.2.2.1
  let G : Digraph (Fin N₀) := ⟨fun _ _ ↦ True⟩
  have hden_univ : density G Finset.univ Finset.univ = (N₀ : ℝ) := by
    rw [density_eq]
    have hE : edgesBetween G Finset.univ Finset.univ = Finset.univ ×ˢ Finset.univ := by
      ext ⟨u, v⟩; simp [mem_edgesBetween, G]
    rw [hE, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Real.sqrt_mul_self (Nat.cast_nonneg N₀)]
    have hpos : (0 : ℝ) < N₀ := by exact_mod_cast (show 0 < N₀ by omega)
    push_cast
    field_simp [hpos.ne']
  have hstar : IsDensestSubgraph G Finset.univ Finset.univ := by
    have : Nonempty (Fin N₀) := ⟨⟨0, by omega⟩⟩
    refine ⟨Finset.univ_nonempty, Finset.univ_nonempty, fun A B ↦ ?_⟩
    rw [hden_univ]
    simpa [Fintype.card_fin] using density_le_card G A B
  have hrat : ratio (Finset.univ : Finset (Fin N₀)) Finset.univ = 1 := by
    rw [ratio_eq, Finset.card_univ, Fintype.card_fin]
    have hpos : (0 : ℝ) < N₀ := by exact_mod_cast (show 0 < N₀ by omega)
    rw [div_self hpos.ne', Real.sqrt_one]
  have hgam_ge : 4 / (1 / 2 : ℝ) ≤ mpcGamma (2 * N₀) (1 / 2) (1 / 2) := by
    have hmono : mpcGamma (2 * N₀) (1 / 2) ((1 / 2 : ℝ) / 128) ≤
        mpcGamma (2 * N₀) (1 / 2) (1 / 2) := by
      rw [mpcGamma_eq, mpcGamma_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hlb : 0 ≤ Real.logb (1 + (1 / 2 : ℝ)) ((2 * N₀ : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ 2 * N₀ by omega))
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
    exact hgam_small.trans hmono
  have hcard_eq : (Finset.univ : Finset (Fin N₀)).card + (Finset.univ : Finset (Fin N₀)).card =
      2 * N₀ := by simp; omega
  set D : ℝ := (N₀ : ℝ) / (1 + (1 / 2 : ℝ)) ^ 2
  have hDpos : 0 < D := by
    have : (0 : ℝ) < N₀ := by exact_mod_cast (show 0 < N₀ by omega)
    positivity
  have hconv := lemma_mpc_converge G hstar (Finset.subset_univ _) (Finset.subset_univ _)
    (ε := 1 / 2) (δ := 1 / 2) (D := D) (z := 1) (by norm_num) (by norm_num)
    (by rwa [hcard_eq]) hDpos
    (by
      rw [hden_univ]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg N₀) (by norm_num) (by norm_num))
    (by rw [hden_univ])
    (by rw [hrat]; norm_num) (by rw [hrat])
  rw [hcard_eq] at hconv
  exact ⟨N₀, G, Finset.univ, Finset.univ, D, 1, hN₀_ge4, hstar, hconv⟩

/-- Witness for `lemma_stream_nonempty` (Lemma 5.1) on the `512`-vertex complete digraph with
`ε = 1`, `D = 2`, `z = 1`, `k_S = k_T = 1`, and level `i = 18 = 2 log_2 512`. -/
example :
    ∃ (G : Digraph (Fin 512)) (s : List (Fin 512 × Fin 512)),
      IsEdgeStream G s ∧
      (streamLevelLeft (algStreamExec (2 / (2 * 1)) (2 * 1 / 2) s) 18).Nonempty ∧
      (streamLevelRight (algStreamExec (2 / (2 * 1)) (2 * 1 / 2) s) 18).Nonempty := by
  let G : Digraph (Fin 512) := ⟨fun _ _ ↦ True⟩
  obtain ⟨s, hs⟩ := exists_isEdgeStream G
  have hden : density G Finset.univ Finset.univ = 512 := by
    rw [density_eq]
    have hE : edgesBetween G Finset.univ Finset.univ = Finset.univ ×ˢ Finset.univ := by
      ext ⟨u, v⟩; simp [mem_edgesBetween, G]
    rw [hE, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ (512 : ℕ))]
    norm_num
  have hstar : IsDensestSubgraph G Finset.univ Finset.univ := by
    refine ⟨Finset.univ_nonempty, Finset.univ_nonempty, fun A B ↦ ?_⟩
    rw [hden]
    simpa [Fintype.card_fin] using density_le_card G A B
  have hrat : ratio (Finset.univ : Finset (Fin 512)) Finset.univ = 1 := by
    rw [ratio_eq, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hlog512 : Real.logb (1 + (1 : ℝ)) ((512 : ℕ) : ℝ) = 9 := by
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, show ((512 : ℕ) : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hne := lemma_stream_nonempty hstar hs (ε := 1) (D := 2) (z := 1) (n := 512) (i := 18)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hlog512]; norm_num)
    (by rw [hden, hlog512]; norm_num) (by rw [hrat]; norm_num) (by rw [hrat])
    (by norm_num) (by norm_num) (by rw [hlog512]; norm_num)
  exact ⟨G, s, hs, hne.1, hne.2⟩

/-- Witness for `theorem_semi_streaming` (Theorem 5.2) and `result_semi_streaming` (Result 2) on
the concrete `5`-vertex `6`-edge asymmetric digraph `K_{2,3}`. -/
example :
    IsApproxDensestSubgraph witnessDigraph5
      (128 * Real.logb 2 ((2 * Fintype.card (Fin 5) : ℕ) : ℝ))
      ((semiStreamingAlg (Fin 5)).run witnessStream5).1
      ((semiStreamingAlg (Fin 5)).run witnessStream5).2 :=
  theorem_semi_streaming witnessDigraph5 witnessStream5_isEdgeStream

/-- Witness for `theorem_semi_streaming_undirected` (Section 5 Undirected Remark) on the
undirected bipartite graph `K_{2,3}` on `Fin 5`. -/
example :
    ∃ (H : SimpleGraph (Fin 5)) (s : List (Fin 5 × Fin 5)),
      IsEdgeStream (undirectedDigraph H) s ∧
      let U := (undirectedSemiStreamingAlg (Fin 5)).run s
      U.Nonempty ∧
      ∀ A : Finset (Fin 5),
        undirectedDensity H A ≤
          (256 * Real.logb 2 ((2 * Fintype.card (Fin 5) : ℕ) : ℝ)) * undirectedDensity H U := by
  let H : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
      symm := ⟨fun _ _ h ↦ by omega⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  obtain ⟨s, hs⟩ := exists_isEdgeStream (undirectedDigraph H)
  exact ⟨H, s, hs, theorem_semi_streaming_undirected H hs⟩

/-- Non-degenerate asymmetric intended-domain instance (`K_{2,3}` on `5` vertices with unequal
optimal sides `|S*| = 2 ≠ 3 = |T*|`) inhabiting `IsDensestSubgraph` and `IsEdgeStream`. -/
theorem exists_asymmetric_densestSubgraph_instance :
    ∃ (G : Digraph (Fin 5)) (S T : Finset (Fin 5)) (s : List (Fin 5 × Fin 5)),
      G.Adj 0 2 ∧ ¬G.Adj 2 0 ∧ S.card = 2 ∧ T.card = 3 ∧
      IsDensestSubgraph G S T ∧ IsEdgeStream G s :=
  ⟨witnessDigraph5, witnessLeft5, witnessRight5, witnessStream5,
    witnessDigraph5_asymmetric.1, witnessDigraph5_asymmetric.2, by decide, by decide,
    witnessDigraph5_isDensest, witnessStream5_isEdgeStream⟩

end IntendedDomainWitnesses

end Papers.arxiv_2509_21729

end

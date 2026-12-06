module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisai Xue, "A directed
   Andrásfai-Erdős-Sós theorem and chromatic profiles of oriented cycles", arXiv:2509.07760,
   https://arxiv.org/abs/2509.07760. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07760.Defs
public import Papers.arxiv_2509_07760.TransitiveTournamentAES

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-Out-Degree Diregularity, Blow-Up Embedding, and Stability (`arxiv-2509.07760` §5)

Formalization of Section 5 and `thm:app-of-AES` of Yisai Xue, *"A directed Andrásfai–Erdős–Sós
theorem and chromatic profiles of oriented cycles"* (`arXiv:2509.07760`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`)

- Lemma 5.1 (Diregularity, `main.tex:1528-1530`): `diregularity_minOutDegree`,
  `diregularity_minOutDegree_with_cluster_lb`.
- Directed Embedding Lemma (`main.tex:1532-1534`):
  `containsCopy_digraphBlowup_transitiveTournament_of_reducedDigraph`,
  `containsCopy_digraphBlowup_transitiveTournament_of_reducedDigraph_of_two_le`.
- Theorem 1.2 (`main.tex:161-163, 1535-1552`):
  `exists_subdigraph_colorable_of_isFree_blowup`.
- Section 5 Remark (`main.tex:1554-1560`): `remarkThreePartite`,
  `remarkThreePartite_isLoopless`, `remarkThreePartite_orientedCycle_three_isFree`,
  `remarkThreePartite_minOutDegree`, `stability_remark_counterexample`.
- Non-vacuity witnesses: `stability_aes_nonvacuous`, `stability_remark_nonvacuous`.

## Formalization Notes

See `README.md#formalization-notes`: `main.tex:1517` writes *"in the undirected case"* when defining
pair density, immediately followed at `main.tex:1521-1530` by the directed reduced digraph `R` and
Lemma 5.1 (`Diregularity`); `reducedDigraph` and `diregularity_minOutDegree` use directed pair
density (`Digraph.dirPairDensity`) and directed `ε`-uniformity (`Digraph.IsDirUniform`). (The
proof of `thm:app-of-AES` also accounts for arcs incident to `V₀`, at most `2 |V₀| n ≤ 2 ε n^2`.)
-/

public section

namespace Papers.arxiv_2509_07760

open Finset Function

/-! ### Minimum-Out-Degree Diregularity Lemma (`Diregularity`) -/

section Diregularity

private lemma stepBound_iterate_mono {i j : ℕ} (hij : i ≤ j) (k : ℕ) :
    SzemerediRegularity.stepBound^[i] k ≤ SzemerediRegularity.stepBound^[j] k := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']; exact ih.trans (SzemerediRegularity.le_stepBound _)

private lemma arcCountBetween_le_mul {V : Type*} (D : Digraph V) (A B : Finset V) :
    (D.arcCountBetween A B : ℝ) ≤ (#A : ℝ) * (#B : ℝ) := by
  classical
  rw [Digraph.arcCountBetween_eq_card_filter]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product A B)

private lemma arcCountBetween_le_mul_of_dirPairDensity_lt {V : Type*} (D : Digraph V) {d : ℝ}
    (A B : Finset V) (hlt : D.dirPairDensity A B < d) :
    (D.arcCountBetween A B : ℝ) ≤ d * (#A : ℝ) * (#B : ℝ) := by
  by_cases h0 : (#A : ℝ) * (#B : ℝ) = 0
  · rcases mul_eq_zero.mp h0 with hA | hB <;>
      simp [Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp ‹_›)]
  · rw [Digraph.dirPairDensity_def,
      div_lt_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0))] at hlt
    linarith

private lemma sum_parts_arcCountBetween_eq_sum_outDegree {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (D : Digraph V) (A : Finset V) :
    ∑ W ∈ P.parts, D.arcCountBetween A W = ∑ u ∈ A, D.outDegree u := by
  let _ : DecidableRel D.Adj := Classical.decRel D.Adj
  have h1 : ∀ W : Finset V,
      D.arcCountBetween A W = ∑ u ∈ A, #(W.filter fun w ↦ D.Adj u w) := fun W ↦ by
    rw [Digraph.arcCountBetween_eq_sum_outNeighbor]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [and_comm]
  simp_rw [h1, D.outDegree_eq_card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have huniv : (Finset.univ.filter fun w : V ↦ D.Adj u w) =
      P.parts.biUnion fun W ↦ W.filter fun w ↦ D.Adj u w := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ let ⟨W, hWp, hwW⟩ := P.exists_mem (Finset.mem_univ w); ⟨W, hWp, hwW, h⟩,
      fun ⟨_, _, _, h⟩ ↦ h⟩
  rw [huniv]
  exact (Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
    (P.disjoint hB₁ hB₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)).symm

private lemma reduced_deg_real_bound {ε ε₀ d δ t m n nbr : ℝ}
    (hε0 : 0 < ε) (hε₀0 : 0 < ε₀) (hε₀4 : ε₀ ≤ ε / 4) (hsq : 2 * Real.sqrt ε₀ ≤ ε / 2)
    (hδ1 : δ < 1) (hd0 : 0 < d) (hpos : 0 < δ - d - 3 * ε) (ht_pos : 0 < t)
    (hm_eps : 4 / ε ≤ m) (htm : t * m ≤ n)
    (hlow : δ * n ≤ (nbr + 2 * Real.sqrt ε₀ * t) * (m + 1) + (d + ε₀) * n) :
    (δ - d - 3 * ε) * t ≤ nbr := by
  have hδd_pos : 0 < δ - d - ε₀ := by linarith
  have hm_nonneg : 0 ≤ m := (div_pos (by norm_num) hε0).le.trans hm_eps
  have hm1_pos : 0 < m + 1 := by linarith
  have hhit : (δ - d - ε₀) * n ≤ (nbr + (ε / 2) * t) * (m + 1) := by
    have h1 : 2 * Real.sqrt ε₀ * t ≤ (ε / 2) * t := mul_le_mul_of_nonneg_right hsq ht_pos.le
    nlinarith
  have hqm : 1 ≤ (ε / 4) * (m + 1) := by linarith [(div_le_iff₀ hε0).mp hm_eps]
  have hstep1 : (δ - d - ε₀ - ε / 4) * t * (m + 1) ≤ (δ - d - ε₀) * n := by
    have hsub := mul_le_mul_of_nonneg_right ((by linarith : δ - d - ε₀ ≤ 1).trans hqm) ht_pos.le
    have htm' : (δ - d - ε₀) * t * m ≤ (δ - d - ε₀) * n :=
      (mul_assoc (δ - d - ε₀) t m).symm ▸ mul_le_mul_of_nonneg_left htm hδd_pos.le
    linarith
  have hstep3 := le_of_mul_le_mul_right (hstep1.trans hhit) hm1_pos
  linarith [mul_le_mul_of_nonneg_right (by linarith : δ - d - 3 * ε ≤ δ - d - ε₀ - (3 / 4) * ε)
    ht_pos.le]

/-- Minimum-out-degree form of the Diregularity Lemma with an explicit
cluster-size lower bound `max 1 m₀ ≤ m`. -/
theorem diregularity_minOutDegree_with_cluster_lb
    {ε d δ : ℝ} (hε0 : 0 < ε) (h2εd : 2 * ε < d) (hdδ : d < δ) (hδ1 : δ < 1)
    (k₀ m₀ : ℕ) :
    ∃ k₁ : ℕ, 0 < k₁ ∧ ∀ {V : Type*} [Fintype V] (D : Digraph V),
      k₁ < Fintype.card V →
      δ * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      ∃ (k m : ℕ) (U : Fin k → Finset V),
        k₀ ≤ k ∧ k ≤ k₁ ∧ 0 < k ∧ max 1 m₀ ≤ m ∧
        Pairwise (Disjoint on U) ∧
        (∀ i : Fin k, #(U i) = m) ∧
        ((#(@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq V)) Finset.univ
            (@Finset.biUnion _ _ (Classical.decEq V) Finset.univ U)) : ℝ) ≤
          ε * (Fintype.card V : ℝ)) ∧
        ((#(@Finset.filter _
            (fun p : Fin k × Fin k ↦ ¬ D.IsDirUniform ε (U p.1) (U p.2))
            (Classical.decPred _) (Finset.univ ×ˢ Finset.univ)) : ℝ) ≤ ε * (k : ℝ) ^ 2) ∧
        (δ - d - 3 * ε) * (k : ℝ) ≤ ((reducedDigraph D ε d U).minOutDegree : ℝ) := by
  have hd0 : 0 < d := by linarith
  let ε₀ : ℝ := min (ε / 2) ((ε / 4) ^ 2)
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h2ε₀_le : 2 * ε₀ ≤ ε := by linarith [min_le_left (ε / 2) ((ε / 4) ^ 2)]
  have hε₀_4 : ε₀ ≤ ε / 4 := (min_le_right _ _).trans (by nlinarith)
  have hsqrt_le : Real.sqrt ε₀ ≤ ε / 4 :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  let t₀' : ℕ := max (max (max (2 * k₀) 7) (Nat.ceil (4 / ε)))
    (max (Nat.ceil (4 / (ε₀ / 4))) (Nat.ceil (200 / (ε₀ / 4) ^ 5)))
  let M : ℕ := SzemerediRegularity.stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊] t₀'
  let T_max : ℕ := SzemerediRegularity.stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊ + 1] t₀'
  let m_min : ℕ := max (max (max 1 m₀) 4) (Nat.ceil (4 / ε))
  let k₁ : ℕ := max (M * 16 ^ M) (T_max * m_min)
  have ht7 : 7 ≤ t₀' := by simp only [t₀']; omega
  have hT_pos : 0 < T_max := by
    have hle : t₀' ≤ T_max := stepBound_iterate_mono (Nat.zero_le _) t₀'; omega
  have hk₁_pos : 0 < k₁ :=
    lt_of_lt_of_le (Nat.mul_pos hT_pos (by simp only [m_min]; omega)) (le_max_right _ _)
  refine ⟨k₁, hk₁_pos, fun {V} _ D hk₁V hdeg ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hV1 : M * 16 ^ M ≤ n := (le_max_left _ _).trans hk₁V.le
  have hV2 : T_max * m_min ≤ n := (le_max_right _ _).trans hk₁V.le
  obtain ⟨P, hPeq, ht₀', ht_ub, bad, _, hbad_mem, hbad_card⟩ :=
    D.directed_szemeredi_regularity_uniform hε₀0 (by linarith) ht7
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀']; omega)))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by simp only [t₀']; omega))) hV1
  set t : ℕ := #P.parts
  set m : ℕ := n / t
  have ht_pos_n : 0 < t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos_n
  have hm_min : m_min ≤ m := (Nat.le_div_iff_mul_le ht_pos_n).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_right m_min ht_ub).trans hV2)
  have hm4 : 4 ≤ m := le_trans (by simp only [m_min]; omega) hm_min
  have hm_eps : 4 / ε ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (by simp only [m_min]; omega) hm_min))
  have hPcard : ∀ W ∈ P.parts, m ≤ #W ∧ #W ≤ m + 1 := fun W hW ↦
    ⟨by simpa [Finset.card_univ] using hPeq.average_le_card_part hW,
     by simpa [Finset.card_univ] using hPeq.card_part_le_average_add_one hW⟩
  have htm_ub : (t : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n t
  let v_out : Finset V → Finset (Finset V) := fun A ↦
    P.parts.filter fun B ↦ A = B ∨ ¬ D.IsDirUniform ε₀ A B
  let B_bad : Finset (Finset V) :=
    P.parts.filter fun A ↦ Real.sqrt ε₀ * (t : ℝ) < (#(v_out A) : ℝ)
  have hsum_bad : ∑ A ∈ P.parts, (#(v_out A) : ℝ) ≤ ε₀ * (t : ℝ) ^ 2 := by
    set BP := (P.parts ×ˢ P.parts).filter fun p ↦ p.1 = p.2 ∨ ¬ D.IsDirUniform ε₀ p.1 p.2
    have hBP_le : (#BP : ℝ) ≤ (#bad : ℝ) := Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦
      let ⟨hpP, hcond⟩ := Finset.mem_filter.mp hp
      let ⟨h1, h2⟩ := Finset.mem_product.mp hpP
      hbad_mem p.1 h1 p.2 h2 hcond)
    rw [← Nat.cast_sum, show ∑ A ∈ P.parts, #(v_out A) = #BP by
      simp only [v_out, BP, Finset.card_filter, Finset.sum_product]]
    exact hBP_le.trans hbad_card
  have hB_bad_le : (#B_bad : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ) := by
    have hmul : (#B_bad : ℝ) * (Real.sqrt ε₀ * (t : ℝ)) ≤ ε₀ * (t : ℝ) ^ 2 := calc
      (#B_bad : ℝ) * (Real.sqrt ε₀ * (t : ℝ)) = ∑ _A ∈ B_bad, (Real.sqrt ε₀ * (t : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ B_bad, (#(v_out A) : ℝ) :=
          Finset.sum_le_sum fun A hA ↦ (Finset.mem_filter.mp hA).2.le
      _ ≤ ∑ A ∈ P.parts, (#(v_out A) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ ≤ ε₀ * (t : ℝ) ^ 2 := hsum_bad
    have hrhs : ε₀ * (t : ℝ) ^ 2 = (Real.sqrt ε₀ * (t : ℝ)) * (Real.sqrt ε₀ * (t : ℝ)) := calc
      ε₀ * (t : ℝ) ^ 2 = Real.sqrt ε₀ ^ 2 * (t : ℝ) ^ 2 := by rw [Real.sq_sqrt hε₀0.le]
      _ = (Real.sqrt ε₀ * (t : ℝ)) * (Real.sqrt ε₀ * (t : ℝ)) := by ring
    exact le_of_mul_le_mul_right (hrhs ▸ hmul) (mul_pos (Real.sqrt_pos.mpr hε₀0) ht_pos)
  let P_good : Finset (Finset V) := P.parts \ B_bad
  have hPgood_card : #P_good + #B_bad = t := by
    have h := Finset.card_sdiff_add_card_inter P.parts B_bad
    rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at h
  set k : ℕ := #P_good
  have hkt_le : k ≤ t := Finset.card_le_card Finset.sdiff_subset
  have hk_ge_half : (t : ℝ) / 2 ≤ (k : ℝ) := by
    have hcast : (k : ℝ) + (#B_bad : ℝ) = (t : ℝ) := by exact_mod_cast hPgood_card
    have h1 := mul_le_mul_of_nonneg_right (by linarith : Real.sqrt ε₀ ≤ 1 / 2) ht_pos.le
    linarith
  have hk₀_le : k₀ ≤ k := by
    have h2 : (2 * k₀ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast le_trans (by simp only [t₀']; omega) ht₀'
    exact_mod_cast (by linarith : (k₀ : ℝ) ≤ (k : ℝ))
  have hk0 : 0 < k := by
    have h7 : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht7.trans ht₀'
    exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
  have hkk₁ : k ≤ k₁ := (hkt_le.trans ht_ub).trans
    ((Nat.le_mul_of_pos_right T_max (by simp only [m_min]; omega)).trans (le_max_right _ _))
  let e : Fin k ≃ P_good :=
    (finCongr (Fintype.card_coe P_good).symm).trans (Fintype.equivFin P_good).symm
  choose U hUsub hUcard using fun i : Fin k ↦
    Finset.exists_subset_card_eq (hPcard (e i).1 (Finset.sdiff_subset (e i).2)).1
  have hUdisj : Pairwise (Disjoint on U) := fun i j hij ↦
    (P.disjoint (Finset.sdiff_subset (e i).2) (Finset.sdiff_subset (e j).2)
      (Subtype.coe_ne_coe.mpr (e.injective.ne hij))).mono (hUsub i) (hUsub j)
  have hbi_card : #(@Finset.biUnion _ _ (Classical.decEq V) Finset.univ U) = k * m := by
    convert Finset.card_biUnion fun i _ j _ hij ↦ hUdisj hij using 2
    simp_rw [hUcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hV₀_bound : (#(@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq V)) Finset.univ
      (@Finset.biUnion _ _ (Classical.decEq V) Finset.univ U)) : ℝ) ≤ ε * (n : ℝ) := by
    set V₀ := @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq V)) Finset.univ
      (@Finset.biUnion _ _ (Classical.decEq V) Finset.univ U)
    have hkm_nat : k * m ≤ n := (Nat.mul_le_mul_right m hkt_le).trans (Nat.mul_div_le n t)
    have hsdiff : #V₀ = n - k * m := by
      have hcardV : #(Finset.univ : Finset V) = n := Finset.card_univ
      rw [← hbi_card, ← hcardV]; convert Finset.card_sdiff_of_subset (Finset.subset_univ _)
    have hcast_sdiff : (#V₀ : ℝ) = (n : ℝ) - (k : ℝ) * (m : ℝ) := by
      rw [hsdiff, Nat.cast_sub hkm_nat]; push_cast; rfl
    have hmod : (n : ℝ) - (t : ℝ) * (m : ℝ) ≤ (t : ℝ) := by
      have hnat : n < t * m + t := by
        have h1 := Nat.div_add_mod n t; have h2 := Nat.mod_lt n ht_pos_n
        change t * m + n % t = n at h1; omega
      linarith [(by exact_mod_cast hnat : (n : ℝ) < (t : ℝ) * (m : ℝ) + (t : ℝ))]
    have ht_le_quarter : (t : ℝ) ≤ (ε / 4) * (n : ℝ) := by
      have h1 : 4 ≤ ε * (m : ℝ) := ((div_le_iff₀ hε0).mp hm_eps).trans_eq (mul_comm _ _)
      nlinarith
    have htk : (t : ℝ) - (k : ℝ) = (#B_bad : ℝ) := by
      linarith [(by exact_mod_cast hPgood_card : (k : ℝ) + (#B_bad : ℝ) = (t : ℝ))]
    have hB_m : (#B_bad : ℝ) * (m : ℝ) ≤ (ε / 4) * (n : ℝ) :=
      ((mul_le_mul_of_nonneg_right (hB_bad_le.trans
        (mul_le_mul_of_nonneg_right hsqrt_le ht_pos.le)) (Nat.cast_nonneg m)).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_left htm_ub (by positivity))
    linarith [show (n : ℝ) - (k : ℝ) * (m : ℝ) =
      ((n : ℝ) - (t : ℝ) * (m : ℝ)) + (#B_bad : ℝ) * (m : ℝ) by rw [← htk]; ring,
      show 0 ≤ ε * (n : ℝ) by positivity]
  have hslice_pair : ∀ i j : Fin k, i ≠ j → D.IsDirUniform ε₀ (e i).1 (e j).1 →
      D.IsDirUniform ε (U i) (U j) ∧
        |D.dirPairDensity (U i) (U j) - D.dirPairDensity (e i).1 (e j).1| < ε₀ := by
    intro i j _ hUnif
    have hhalf : ∀ a : Fin k, (1 / 2 : ℝ) * (#((e a).1) : ℝ) ≤ (#(U a) : ℝ) := fun a ↦ by
      have h1 : (#((e a).1) : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (hPcard _ (Finset.sdiff_subset (e a).2)).2
      have h2 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      rw [hUcard a]; linarith
    obtain ⟨hUs, hds⟩ := hUnif.slice hε₀0 (by linarith) (hUsub i) (hUsub j) (hhalf i) (hhalf j)
    exact ⟨hUs.mono (by rw [show ε₀ / (1 / 2) = 2 * ε₀ by ring, max_self]; exact h2ε₀_le), hds⟩
  have hbad_pt : ∀ A ∈ P_good, (#(v_out A) : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ) := fun A hA ↦
    not_lt.mp fun h ↦ (Finset.mem_sdiff.mp hA).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hA).1, h⟩)
  have hbadPairs_bound : (#(@Finset.filter _ (fun p : Fin k × Fin k ↦
      ¬ D.IsDirUniform ε (U p.1) (U p.2)) (Classical.decPred _) (Finset.univ ×ˢ Finset.univ)) :
      ℝ) ≤ ε * (k : ℝ) ^ 2 := by
    set badPairs := @Finset.filter _
      (fun p : Fin k × Fin k ↦ ¬ D.IsDirUniform ε (U p.1) (U p.2))
      (Classical.decPred _) (Finset.univ ×ˢ Finset.univ)
    have hcard_eq : #badPairs = ∑ i : Fin k,
        #(Finset.univ.filter fun j : Fin k ↦ ¬ D.IsDirUniform ε (U i) (U j)) := by
      rw [show badPairs = (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦
        ¬ D.IsDirUniform ε (U p.1) (U p.2) by ext p; simp [badPairs],
        Finset.card_filter, Finset.sum_product]; simp_rw [Finset.card_filter]
    have hrow : ∀ i : Fin k,
        (#(Finset.univ.filter fun j : Fin k ↦ ¬ D.IsDirUniform ε (U i) (U j)) : ℝ) ≤
          ε * (k : ℝ) := fun i ↦ by
      have hinj : ∀ j ∈ Finset.univ.filter fun j : Fin k ↦ ¬ D.IsDirUniform ε (U i) (U j),
          (e j).1 ∈ v_out (e i).1 := fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.sdiff_subset (e j).2, by
          by_cases hij : i = j
          · exact Or.inl (hij ▸ rfl)
          · exact Or.inr fun hu ↦ (Finset.mem_filter.mp hj).2 (hslice_pair i j hij hu).1⟩
      have hcard_le := Finset.card_le_card_of_injOn (fun j ↦ (e j).1) hinj
        (fun _ _ _ _ heq ↦ e.injective (Subtype.ext heq))
      have h2 := mul_le_mul hsqrt_le (by linarith : (t : ℝ) ≤ 2 * (k : ℝ))
        ht_pos.le (by positivity)
      exact (Nat.cast_le.mpr hcard_le).trans ((hbad_pt _ (e i).2).trans
        (h2.trans (by linarith [show 0 ≤ ε * (k : ℝ) by positivity])))
    rw [hcard_eq, Nat.cast_sum]
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  let R := reducedDigraph D ε d U
  have hR_deg : (δ - d - 3 * ε) * (k : ℝ) ≤ (R.minOutDegree : ℝ) := by
    by_cases hnonpos : δ - d - 3 * ε ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hnonpos (Nat.cast_nonneg k)).trans (Nat.cast_nonneg _)
    · have hpos_coeff : 0 < δ - d - 3 * ε := lt_of_not_ge hnonpos
      have hkne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk0
      rw [Digraph.real_le_minOutDegree_iff]; intro i
      let A_i := (e i).1
      have hAi_pos : (0 : ℝ) < (#A_i : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4)
          (hm4.trans (hPcard A_i (Finset.sdiff_subset (e i).2)).1)
      have hn_ne : Nonempty V := Fintype.card_pos_iff.mp (lt_trans hk₁_pos hk₁V)
      have hlow : (#A_i : ℝ) * (δ * (n : ℝ)) ≤ ∑ W ∈ P.parts, (D.arcCountBetween A_i W : ℝ) := by
        rw [← Nat.cast_sum, sum_parts_arcCountBetween_eq_sum_outDegree, Nat.cast_sum,
          show (#A_i : ℝ) * (δ * (n : ℝ)) = ∑ _u ∈ A_i, (δ * (n : ℝ)) by
            rw [Finset.sum_const, nsmul_eq_mul]]
        exact Finset.sum_le_sum fun u _ ↦ Digraph.real_le_minOutDegree_iff.mp hdeg u
      let nbr : Finset (Fin k) := Finset.univ.filter fun j ↦ R.Adj i j
      let goodImg : Finset (Finset V) := nbr.image fun j ↦ (e j).1
      have hgoodImg_card : #goodImg = #nbr :=
        Finset.card_image_of_injective _ fun _ _ h ↦ e.injective (Subtype.ext h)
      let hit : Finset (Finset V) := goodImg ∪ (B_bad ∪ v_out A_i)
      have hup : ∑ W ∈ P.parts, (D.arcCountBetween A_i W : ℝ) ≤
          (#A_i : ℝ) * ((#hit : ℝ) * ((m : ℝ) + 1) + (d + ε₀) * (n : ℝ)) := by
        have hpt : ∀ W ∈ P.parts, (D.arcCountBetween A_i W : ℝ) ≤
            (if W ∈ hit then (#A_i : ℝ) * ((m : ℝ) + 1) else 0) +
              (d + ε₀) * (#A_i : ℝ) * (#W : ℝ) := fun W hWp ↦ by
          by_cases hWhit : W ∈ hit
          · simp only [hWhit, ↓reduceIte]
            exact (arcCountBetween_le_mul D A_i W).trans ((mul_le_mul_of_nonneg_left
              (by exact_mod_cast (hPcard W hWp).2 : (#W : ℝ) ≤ (m : ℝ) + 1)
              (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
          · simp only [hWhit, ↓reduceIte, zero_add]
            have hWg : W ∈ P_good := Finset.mem_sdiff.mpr
              ⟨hWp, fun h ↦ hWhit (Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩
            let j : Fin k := e.symm ⟨W, hWg⟩
            have hej : (e j).1 = W := congrArg Subtype.val (e.apply_symm_apply ⟨W, hWg⟩)
            have hj_not_nbr : ¬ R.Adj i j := fun hRij ↦ hWhit (Finset.mem_union_left _
              (hej ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRij⟩)))
            have hnot_vout : ¬ (A_i = W ∨ ¬ D.IsDirUniform ε₀ A_i W) := fun h ↦
              hWhit (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hWp, h⟩)))
            have hij : i ≠ j := fun heq ↦ (not_or.mp hnot_vout).1 (by dsimp [A_i]; rw [heq, hej])
            have ⟨hU_eps, hdens_diff⟩ :=
              hslice_pair i j hij (hej ▸ not_not.mp (not_or.mp hnot_vout).2)
            have hdens_U_lt : D.dirPairDensity (U i) (U j) < d := by_contra fun hge ↦
              hj_not_nbr ((reducedDigraph_adj D ε d U i j).mpr ⟨hij, hU_eps, not_lt.mp hge⟩)
            exact arcCountBetween_le_mul_of_dirPairDensity_lt D A_i W (by
              have h1 := (abs_lt.mp hdens_diff).1; rw [hej] at h1; linarith)
        have hhit_sum : (∑ W ∈ P.parts, if W ∈ hit then (#A_i : ℝ) * ((m : ℝ) + 1) else 0) ≤
            (#hit : ℝ) * ((#A_i : ℝ) * ((m : ℝ) + 1)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card fun _ h ↦ (Finset.mem_filter.mp h).2))
            (by positivity)
        have hW_sum : ∑ W ∈ P.parts, (d + ε₀) * (#A_i : ℝ) * (#W : ℝ) =
            (d + ε₀) * (#A_i : ℝ) * (n : ℝ) := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
        exact ((Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib).trans (by linarith)
      have hG := le_of_mul_le_mul_left (hlow.trans hup) hAi_pos
      have hhit_ub : (#hit : ℝ) ≤ (#nbr : ℝ) + 2 * Real.sqrt ε₀ * (t : ℝ) := by
        have hr : (#hit : ℝ) ≤ (#goodImg : ℝ) + ((#B_bad : ℝ) + (#(v_out A_i) : ℝ)) := by
          exact_mod_cast (Finset.card_union_le goodImg (B_bad ∪ v_out A_i)).trans
            (Nat.add_le_add_left (Finset.card_union_le B_bad (v_out A_i)) _)
        rw [hgoodImg_card] at hr; linarith [hbad_pt A_i (e i).2]
      have hstep4 := reduced_deg_real_bound (nbr := (#nbr : ℝ)) hε0 hε₀0 hε₀_4 (by linarith)
        hδ1 hd0 hpos_coeff ht_pos hm_eps htm_ub (by
          linarith [mul_le_mul_of_nonneg_right hhit_ub (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)])
      rw [show R.outDegree i = #nbr by rw [Digraph.outDegree_eq_card_filter]]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hkt_le : (k : ℝ) ≤ (t : ℝ))
        hpos_coeff.le).trans hstep4
  exact ⟨k, m, U, hk₀_le, hkk₁, hk0, le_trans (by simp only [m_min]; omega) hm_min,
    hUdisj, hUcard, hV₀_bound, hbadPairs_bound, hR_deg⟩

/-- Minimum-out-degree form of the Diregularity Lemma (Lemma 5.1,
`main.tex:1528-1530`). -/
theorem diregularity_minOutDegree
    {ε d δ : ℝ} (hε0 : 0 < ε) (h2εd : 2 * ε < d) (hdδ : d < δ) (hδ1 : δ < 1) (k₀ : ℕ) :
    ∃ k₁ : ℕ, 0 < k₁ ∧ ∀ {V : Type*} [Fintype V] (D : Digraph V),
      k₁ < Fintype.card V →
      δ * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      ∃ (k m : ℕ) (U : Fin k → Finset V),
        k₀ ≤ k ∧ k ≤ k₁ ∧ 0 < k ∧ 1 ≤ m ∧
        Pairwise (Disjoint on U) ∧
        (∀ i : Fin k, #(U i) = m) ∧
        ((#(@SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq V)) Finset.univ
            (@Finset.biUnion _ _ (Classical.decEq V) Finset.univ U)) : ℝ) ≤
          ε * (Fintype.card V : ℝ)) ∧
        ((#(@Finset.filter _
            (fun p : Fin k × Fin k ↦ ¬ D.IsDirUniform ε (U p.1) (U p.2))
            (Classical.decPred _) (Finset.univ ×ˢ Finset.univ)) : ℝ) ≤ ε * (k : ℝ) ^ 2) ∧
        (δ - d - 3 * ε) * (k : ℝ) ≤ ((reducedDigraph D ε d U).minOutDegree : ℝ) := by
  obtain ⟨k₁, hk₁, hmain⟩ := diregularity_minOutDegree_with_cluster_lb hε0 h2εd hdδ hδ1 k₀ 1
  refine ⟨k₁, hk₁, fun D hcard hdeg ↦ ?_⟩
  obtain ⟨k, m, U, hk₀, hkk₁, hk0, hm, hdisj, hUcard, hV₀, hbad, hR⟩ := hmain D hcard hdeg
  exact ⟨k, m, U, hk₀, hkk₁, hk0, le_trans (le_max_left 1 1) hm, hdisj, hUcard, hV₀, hbad, hR⟩

end Diregularity

/-! ### Directed Blow-Up Embedding Lemma for `T_r[t]` -/

section BlowupEmbedding

private lemma isDirUniform_reverse_iff {V : Type*} (D : Digraph V) (ε : ℝ) (A B : Finset V) :
    D.reverse.IsDirUniform ε B A ↔ D.IsDirUniform ε A B := by
  simp only [Digraph.isDirUniform_iff, Digraph.dirPairDensity_reverse]
  exact ⟨fun h _ hA' _ hB' ha hb ↦ h hB' hA' hb ha, fun h _ hB' _ hA' hb ha ↦ h hA' hB' ha hb⟩

private lemma dirPairDensity_le_one {V : Type*} (D : Digraph V) (A B : Finset V) :
    D.dirPairDensity A B ≤ 1 := by
  rw [Digraph.dirPairDensity_def]
  by_cases h0 : (#A : ℝ) * (#B : ℝ) = 0
  · rcases mul_eq_zero.mp h0 with hA | hB <;>
      simp [Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp ‹_›)]
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))).mpr
      (arcCountBetween_le_mul D A B)

private lemma greedy_blowup_seq {V : Type*} {D : Digraph V} [DecidableRel D.Adj]
    {k m r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {ε d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hε : 0 < ε) (hεd : ε ≤ d / 2) (hrε : (r : ℝ) * ε ≤ (1 / 2) * (d / 2) ^ (r * t))
    {U : Fin k → Finset V} (hUdisj : Pairwise (Disjoint on U)) (hUcard : ∀ i : Fin k, #(U i) = m)
    (hm : 2 * (t : ℝ) ≤ (d / 2) ^ (r * t) * (m : ℝ))
    (f : (transitiveTournament r).Copy (reducedDigraph D ε d U)) :
    ∀ s ≤ r * t, ∃ g : Fin s → V,
      (∀ idx : Fin s, ∃ h : idx.val / t < r, g idx ∈ U (f ⟨idx.val / t, h⟩)) ∧
      Injective g ∧
      (∀ idx₁ idx₂ : Fin s, idx₁.val / t < idx₂.val / t → D.Adj (g idx₁) (g idx₂)) ∧
      (∀ b : Fin r, (d / 2) ^ s * (m : ℝ) ≤
        (#((U (f b)).filter fun v ↦
          ∀ idx : Fin s, idx.val / t < b.val → D.Adj (g idx) v) : ℝ)) := by
  classical
  have hd2_pos : 0 < d / 2 := by positivity
  have hd2_le1 : d / 2 ≤ 1 := by linarith
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by
    have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [pow_le_one₀ (n := r * t) hd2_pos.le hd2_le1, Nat.cast_nonneg (α := ℝ) m]
  intro s hs
  induction s with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun b ↦ ?_⟩
    rw [Finset.filter_true_of_mem fun _ _ idx ↦ idx.elim0, hUcard (f b)]; simp
  | succ s ih =>
    obtain ⟨g, hg_mem, hg_inj, hg_adj, hg_cand⟩ := ih (Nat.le_of_succ_le hs)
    have ha_lt : s / t < r := Nat.div_lt_of_lt_mul (by nlinarith)
    let a : Fin r := ⟨s / t, ha_lt⟩
    let cand (b : Fin r) : Finset V :=
      (U (f b)).filter fun v ↦ ∀ idx : Fin s, idx.val / t < b.val → D.Adj (g idx) v
    have hcand_pow : ∀ b : Fin r, (d / 2) ^ (r * t) * (m : ℝ) ≤ (#(cand b) : ℝ) := fun b ↦
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hd2_pos.le hd2_le1 (Nat.le_of_succ_le hs))
        (Nat.cast_nonneg m)).trans (hg_cand b)
    let S_a : Finset (Fin s) := Finset.univ.filter fun idx : Fin s ↦ idx.val / t = a.val
    let pickedA : Finset V := S_a.image g
    have hpickedA_card : (#pickedA : ℝ) < (t : ℝ) := by
      have hS_lt : #S_a < t := by
        have hle : #S_a ≤ #(Finset.range (s % t)) := Finset.card_le_card_of_injOn
          (fun idx : Fin s ↦ idx.val % t)
          (fun idx hidx ↦ Finset.mem_range.mpr (by
            dsimp only
            have h1 : idx.val / t = s / t := (Finset.mem_filter.mp hidx).2
            have h2 := Nat.div_add_mod idx.val t; have h3 := Nat.div_add_mod s t
            have h4 := idx.isLt; rw [h1] at h2; omega))
          (fun idx₁ h₁ idx₂ h₂ heq ↦ Fin.ext (by
            have d₁ : idx₁.val / t = s / t := (Finset.mem_filter.mp h₁).2
            have d₂ : idx₂.val / t = s / t := (Finset.mem_filter.mp h₂).2
            have m₁ := Nat.div_add_mod idx₁.val t; have m₂ := Nat.div_add_mod idx₂.val t
            dsimp only at heq; rw [← m₁, ← m₂, d₁, d₂, heq]))
        rw [Finset.card_range] at hle; exact hle.trans_lt (Nat.mod_lt s ht)
      exact_mod_cast Finset.card_image_le.trans_lt hS_lt
    let badFor (b : Fin r) : Finset V := (U (f a)).filter fun u ↦
      (#((cand b).filter fun v ↦ D.Adj u v) : ℝ) < (d - ε) * (#(cand b) : ℝ)
    have hbadFor_lt : ∀ b : Fin r, a < b → (#(badFor b) : ℝ) < (m : ℝ) * ε := fun b hab ↦ by
      have hRadj := f.map_adj ((transitiveTournament_adj r a b).mpr hab)
      rw [reducedDigraph_adj] at hRadj
      have hε_le_pow : ε ≤ (d / 2) ^ (r * t) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        nlinarith [show 0 ≤ (d / 2) ^ (r * t) by positivity]
      have hS_eps : (#(U (f b)) : ℝ) * ε ≤ (#(cand b) : ℝ) := by
        rw [hUcard (f b)]
        exact (mul_le_mul_of_nonneg_left hε_le_pow (Nat.cast_nonneg m)).trans
          ((mul_comm (m : ℝ) _).le.trans (hcand_pow b))
      have hcand_pos : 0 < #(cand b) := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        exact_mod_cast (by linarith [hcand_pow b] : (0 : ℝ) < (#(cand b) : ℝ))
      have hUa_pos : 0 < #(U (f a)) := by
        rw [hUcard (f a)]; exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
      let _instRev : DecidableRel D.reverse.Adj :=
        fun u v ↦ inferInstanceAs (Decidable (D.Adj v u))
      have hdensRev : d ≤ D.reverse.dirPairDensity (U (f b)) (U (f a)) := by
        rw [Digraph.dirPairDensity_reverse]; exact hRadj.2.2
      have hcf := D.reverse.card_filter_in_lt_of_isDirUniform hε
        ((isDirUniform_reverse_iff D ε (U (f a)) (U (f b))).mpr hRadj.2.1)
        hdensRev (Finset.filter_subset _ _) hS_eps hcand_pos hUa_pos
      rw [hUcard (f a)] at hcf
      exact (show badFor b = (U (f a)).filter fun v ↦ (#((cand b).filter fun u ↦
        D.reverse.Adj u v) : ℝ) < (d - ε) * (#(cand b) : ℝ) by
        ext v; simp [badFor, Digraph.reverse_adj]) ▸ hcf
    let futureB : Finset (Fin r) := Finset.univ.filter fun b : Fin r ↦ a < b
    let badAll : Finset V := futureB.biUnion badFor
    have hbadAll_ub : (#badAll : ℝ) ≤ (r : ℝ) * ((m : ℝ) * ε) := by
      have h1 : (#badAll : ℝ) ≤ ∑ b ∈ futureB, (#(badFor b) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ b ∈ futureB, (#(badFor b) : ℝ) ≤ ∑ _b ∈ futureB, (m : ℝ) * ε :=
        Finset.sum_le_sum fun b hb ↦ (hbadFor_lt b (Finset.mem_filter.mp hb).2).le
      have h3 : (#futureB : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (Finset.card_le_univ futureB).trans_eq (Fintype.card_fin r)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    let forbidden : Finset V := pickedA ∪ badAll
    have hforb_lt : (#forbidden : ℝ) < (#(cand a) : ℝ) := by
      have h1 : (#forbidden : ℝ) ≤ (#pickedA : ℝ) + (#badAll : ℝ) := by
        exact_mod_cast Finset.card_union_le pickedA badAll
      have h2 := mul_le_mul_of_nonneg_right hrε (Nat.cast_nonneg m)
      linarith [hcand_pow a, show (r : ℝ) * ((m : ℝ) * ε) = (r : ℝ) * ε * (m : ℝ) by ring]
    obtain ⟨w, hw⟩ := show (cand a \ forbidden).Nonempty by
      rw [← Finset.card_pos]
      have hnat_lt : #forbidden < #(cand a) := by exact_mod_cast hforb_lt
      have := Finset.card_le_card_sdiff_add_card (s := cand a) (t := forbidden); omega
    obtain ⟨hw_cand, hw_not_forb⟩ := Finset.mem_sdiff.mp hw
    have hw_not_picked : w ∉ pickedA := fun h ↦ hw_not_forb (Finset.mem_union_left _ h)
    have hw_not_bad : ∀ b : Fin r, a < b → w ∉ badFor b := fun b hab hwb ↦ hw_not_forb
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, by simpa [futureB] using hab, hwb⟩))
    obtain ⟨hw_Ua, hw_adj_prev⟩ := Finset.mem_filter.mp hw_cand
    let g' : Fin (s + 1) → V := Fin.snoc g w
    refine ⟨g', ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ⟨ha_lt, by simpa [g', a] using hw_Ua⟩ fun i ↦ ?_
      obtain ⟨hi, hgi⟩ := hg_mem i; exact ⟨hi, by simpa [g'] using hgi⟩
    · have hw_ne : ∀ i : Fin s, g i ≠ w := fun i hiw ↦ by
        obtain ⟨_, hgi_mem⟩ := hg_mem i
        rcases lt_or_eq_of_le (Nat.div_le_div_right i.isLt.le : i.val / t ≤ a.val) with hlt | hd
        · exact Finset.disjoint_left.mp (hUdisj (f.injective.ne (Fin.ne_of_lt hlt)))
            hgi_mem (hiw ▸ hw_Ua)
        · exact hw_not_picked (hiw ▸ Finset.mem_image_of_mem g
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩))
      intro idx₁ idx₂ heq; revert heq
      refine Fin.lastCases (fun idx₂ h ↦ Fin.lastCases (fun _ ↦ rfl) (fun i₂ h ↦ by
        simp only [g', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h.symm (hw_ne i₂)) idx₂ h)
        (fun i₁ idx₂ h ↦ Fin.lastCases (fun h ↦ by
          simp only [g', Fin.snoc_castSucc, Fin.snoc_last] at h; exact absurd h (hw_ne i₁))
          (fun i₂ h ↦ by
            simp only [g', Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (hg_inj h))
          idx₂ h) idx₁ idx₂
    · intro idx₁ idx₂ hlt; revert hlt
      refine Fin.lastCases (fun idx₂ h ↦ Fin.lastCases (fun h ↦ absurd h (lt_irrefl _))
        (fun i₂ h ↦ by
          simp only [Fin.val_last, Fin.val_castSucc] at h
          have : i₂.val / t ≤ s / t := Nat.div_le_div_right i₂.isLt.le; omega) idx₂ h)
        (fun i₁ idx₂ h ↦ Fin.lastCases (fun h ↦ by
          simp only [Fin.val_castSucc, Fin.val_last] at h; simpa [g'] using hw_adj_prev i₁ h)
          (fun i₂ h ↦ by
            simp only [g', Fin.snoc_castSucc, Fin.val_castSucc] at h ⊢; exact hg_adj i₁ i₂ h)
          idx₂ h) idx₁ idx₂
    · intro b
      by_cases hab : a < b
      · have hfilter_eq : (U (f b)).filter (fun v ↦
            ∀ idx : Fin (s + 1), idx.val / t < b.val → D.Adj (g' idx) v) =
            (cand b).filter fun v ↦ D.Adj w v := by
          ext v; simp only [Finset.mem_filter, cand]
          refine ⟨fun ⟨hvU, hv⟩ ↦ ⟨⟨hvU, fun i hi ↦ by simpa [g'] using hv i.castSucc hi⟩,
              by simpa [g'] using hv (Fin.last s) (by simpa [a, Fin.lt_def] using hab)⟩,
            fun ⟨⟨hvU, hv⟩, hwv⟩ ↦ ⟨hvU, Fin.lastCases (fun _ ↦ by simpa [g'] using hwv)
              fun i hi ↦ by simpa [g'] using hv i hi⟩⟩
        rw [hfilter_eq]
        have hnot_bad : (d - ε) * (#(cand b) : ℝ) ≤ (#((cand b).filter fun v ↦ D.Adj w v) : ℝ) :=
          not_lt.mp fun h ↦ hw_not_bad b hab (Finset.mem_filter.mpr ⟨hw_Ua, h⟩)
        have hmul1 : (d / 2) * (#(cand b) : ℝ) ≤ (d - ε) * (#(cand b) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have hmul2 := mul_le_mul_of_nonneg_left (hg_cand b) hd2_pos.le
        rw [pow_succ']; linarith
      · have hba : b.val ≤ a.val := Nat.le_of_not_lt (Fin.lt_def.not.mp hab)
        have hfilter_eq : (U (f b)).filter (fun v ↦
            ∀ idx : Fin (s + 1), idx.val / t < b.val → D.Adj (g' idx) v) = cand b := by
          ext v; simp only [Finset.mem_filter, cand]
          refine ⟨fun ⟨hvU, hv⟩ ↦ ⟨hvU, fun i hi ↦ by simpa [g'] using hv i.castSucc hi⟩,
            fun ⟨hvU, hv⟩ ↦ ⟨hvU, Fin.lastCases (fun h ↦ by
              simp only [Fin.val_last] at h
              change s / t < b.val at h; change b.val ≤ s / t at hba; omega)
              fun i hi ↦ by simpa [g'] using hv i hi⟩⟩
        rw [hfilter_eq]
        exact (mul_le_mul_of_nonneg_right (show (d / 2) ^ (s + 1) ≤ (d / 2) ^ s from by
          rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hd2_pos.le s) hd2_le1)
          (Nat.cast_nonneg m)).trans (hg_cand b)

/-- Directed Blow-Up Embedding Lemma: if `(reducedDigraph D ε d U)` contains a copy of `T_r` with
`0 < d ≤ 1`, `ε ≤ d / 2`, `r * ε ≤ (1/2) * (d/2)^(r*t)`, and uniform cluster size
`m ≥ 2 * t / (d/2)^(r*t)`, then `D` contains a copy of `T_r[t]`. -/
theorem containsCopy_digraphBlowup_transitiveTournament_of_reducedDigraph
    {V : Type*} {D : Digraph V} {k m r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) {ε d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hε : 0 < ε) (hεd : ε ≤ d / 2)
    (hrε : (r : ℝ) * ε ≤ (1 / 2) * (d / 2) ^ (r * t))
    {U : Fin k → Finset V} (hUdisj : Pairwise (Disjoint on U))
    (hUcard : ∀ i : Fin k, #(U i) = m)
    (hm : 2 * (t : ℝ) ≤ (d / 2) ^ (r * t) * (m : ℝ))
    (hR : (transitiveTournament r).ContainsCopy (reducedDigraph D ε d U)) :
    ((transitiveTournament r).lexProd (⊥ : Digraph (Fin t))).ContainsCopy D := by
  classical
  obtain ⟨f⟩ := hR
  obtain ⟨g, _, hg_inj, hg_adj, _⟩ :=
    greedy_blowup_seq hr ht hd hd1 hε hεd hrε hUdisj hUcard hm f (r * t) le_rfl
  let φ : Fin r × Fin t → Fin (r * t) := fun p ↦ ⟨p.1.val * t + p.2.val, by
    have h1 : (p.1.val + 1) * t ≤ r * t := Nat.mul_le_mul_right t p.1.isLt
    have h2 : p.2.val < t := p.2.isLt; nlinarith⟩
  have hφ_div : ∀ p : Fin r × Fin t, (φ p).val / t = p.1.val := fun p ↦ by
    change (p.1.val * t + p.2.val) / t = p.1.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ ht,
      Nat.div_eq_of_lt p.2.isLt, zero_add]
  have hφ_inj : Injective φ := fun p₁ p₂ hp ↦ by
    have hval : (φ p₁).val = (φ p₂).val := congrArg Fin.val hp
    have hdiv := congrArg (· / t) hval; rw [hφ_div, hφ_div] at hdiv
    exact Prod.ext (Fin.ext hdiv) (Fin.ext (by
      change p₁.1.val * t + p₁.2.val = p₂.1.val * t + p₂.2.val at hval; rw [hdiv] at hval; omega))
  refine ⟨⟨⟨fun p ↦ g (φ p), fun {p₁ p₂} hp ↦ ?_⟩, hg_inj.comp hφ_inj⟩⟩
  simp only [Digraph.lexProd_adj, Digraph.bot_adj, and_false, or_false,
    transitiveTournament_adj] at hp
  exact hg_adj (φ p₁) (φ p₂) (by rw [hφ_div, hφ_div]; exact hp)

/-- Variant of the Directed Blow-Up Embedding Lemma for `2 ≤ r` where `d ≤ 1` is deduced
automatically from the density bound on an arc of `T_r`. -/
theorem containsCopy_digraphBlowup_transitiveTournament_of_reducedDigraph_of_two_le
    {V : Type*} {D : Digraph V} {k m r t : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) {ε d : ℝ} (hd : 0 < d) (hε : 0 < ε) (hεd : ε ≤ d / 2)
    (hrε : (r : ℝ) * ε ≤ (1 / 2) * (d / 2) ^ (r * t))
    {U : Fin k → Finset V} (hUdisj : Pairwise (Disjoint on U))
    (hUcard : ∀ i : Fin k, #(U i) = m)
    (hm : 2 * (t : ℝ) ≤ (d / 2) ^ (r * t) * (m : ℝ))
    (hR : (transitiveTournament r).ContainsCopy (reducedDigraph D ε d U)) :
    ((transitiveTournament r).lexProd (⊥ : Digraph (Fin t))).ContainsCopy D := by
  obtain ⟨f⟩ := hR
  have hadj01 :=
    f.map_adj ((transitiveTournament_adj r ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (by simp))
  rw [reducedDigraph_adj] at hadj01
  exact containsCopy_digraphBlowup_transitiveTournament_of_reducedDigraph
    (by omega) ht hd (hadj01.2.2.trans (dirPairDensity_le_one D _ _)) hε hεd hrε hUdisj hUcard
    hm ⟨f⟩

end BlowupEmbedding

/-! ### Stability Theorem (`thm:app-of-AES`) -/

section StabilityTheorem

private lemma minOutDegree_lt_card_of_isLoopless {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hne : 1 ≤ Fintype.card V) :
    D.minOutDegree < Fintype.card V := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hne
  have hsub : Finset.univ.filter (fun w ↦ D.Adj v w) ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr
      ⟨fun heq ↦ hloop.not_adj_self v (heq ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ _⟩
  have hcard : D.outDegree v ≤ Fintype.card V - 1 := by
    rw [Digraph.outDegree_eq_card_filter]
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])
  exact lt_of_le_of_lt ((D.minOutDegree_le v).trans hcard) (by omega)

/-- Theorem `thm:app-of-AES` (`main.tex:161-163, 1535-1552`): for `r ≥ 3`, `t ≥ 1`, `ε > 0`, and
`η > 0`, any sufficiently large loopless `T_r[t]`-free digraph `D` with
`δ⁺(D) ≥ ((3r - 7) / (3r - 4) + ε) |V|` can be made `(r - 1)`-partite by deleting at most
`η |V|^2` arcs. -/
theorem exists_subdigraph_colorable_of_isFree_blowup
    {r t : ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      ((transitiveTournament r).lexProd (⊥ : Digraph (Fin t))).IsFree D →
      ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) + ε) * (Fintype.card V : ℝ) ≤
        (D.minOutDegree : ℝ) →
      ∃ D' : Digraph V, D' ≤ D ∧ D'.toSimpleGraphInclusive.Colorable (r - 1) ∧
        ((D.arcCount - D'.arcCount : ℕ) : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2 := by
  let α₀ : ℝ := (3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)
  let δ : ℝ := α₀ + ε
  have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα₀_pos : 0 < α₀ := div_pos (by linarith) (by linarith)
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨1, fun {V} _ D hN hloop _ hdeg ↦ ?_⟩
    linarith [(Nat.cast_lt (α := ℝ)).mpr (minOutDegree_lt_card_of_isLoopless hloop hN),
      le_mul_of_one_le_left (Nat.cast_nonneg (Fintype.card V)) hδ1]
  · have hδ_lt : δ < 1 := lt_of_not_ge hδ1
    let d : ℝ := min (ε / 2) (η / 4)
    have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
    have hdδ : d < δ := by dsimp [δ]; linarith [min_le_left (ε / 2) (η / 4)]
    have hd1 : d ≤ 1 := hdδ.le.trans hδ_lt.le
    let ε_reg : ℝ := min (min (ε / 12) (η / 12))
      (min (d / 4) ((1 / 2) * (d / 2) ^ (r * t) / (r : ℝ)))
    have hε_reg_pos : 0 < ε_reg :=
      lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
    have hε_reg_eps : ε_reg ≤ ε / 12 := (min_le_left _ _).trans (min_le_left _ _)
    have hε_reg_eta : ε_reg ≤ η / 12 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_reg_d4 : ε_reg ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hrε : (r : ℝ) * ε_reg ≤ (1 / 2) * (d / 2) ^ (r * t) :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (Nat.cast_nonneg r)).trans_eq (mul_div_cancel₀ _ (by linarith))
    let k₀ : ℕ := Nat.ceil (4 / η)
    let m₀ : ℕ := Nat.ceil (2 * (t : ℝ) / (d / 2) ^ (r * t))
    obtain ⟨k₁, _, hdir⟩ :=
      diregularity_minOutDegree_with_cluster_lb hε_reg_pos (by linarith) hdδ hδ_lt k₀ m₀
    refine ⟨k₁ + 1, fun {V} _ D hN hloop hfree hdeg ↦ ?_⟩
    classical
    set n : ℕ := Fintype.card V
    obtain ⟨k, m, U, hk₀_le, _, hk0, hm_lb, hUdisj, hUcard, hV₀_bound, hbadPairs_bound, hR_deg⟩ :=
      hdir D (Nat.lt_of_succ_le hN) hdeg
    have hm_pow : 2 * (t : ℝ) ≤ (d / 2) ^ (r * t) * (m : ℝ) :=
      ((div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_max_right 1 m₀).trans hm_lb)))).trans_eq (mul_comm _ _)
    let R := reducedDigraph D ε_reg d U
    have hR_free : (transitiveTournament r).IsFree R := fun hcopy ↦
      hfree (containsCopy_digraphBlowup_transitiveTournament_of_reducedDigraph
        (by omega) ht hd_pos hd1 hε_reg_pos (by linarith) hrε hUdisj hUcard hm_pow hcopy)
    have hR_deg_gt : α₀ * (k : ℝ) < (R.minOutDegree : ℝ) :=
      (mul_lt_mul_of_pos_right (by dsimp [δ]; linarith [min_le_left (ε / 2) (η / 4)])
        (Nat.cast_pos.mpr hk0)).trans_le hR_deg
    obtain ⟨c⟩ := colorable_of_isFree_transitiveTournament hr
      (reducedDigraph_isLoopless D ε_reg d U) hR_free
      (by simpa [Fintype.card_fin] using hR_deg_gt)
    let col : V → Fin (r - 1) := fun v ↦
      if h : ∃ i : Fin k, v ∈ U i then c h.choose else ⟨0, by omega⟩
    have hcol_U : ∀ (i : Fin k) {v : V}, v ∈ U i → col v = c i := fun i v hv ↦ by
      have hch : ∀ h : ∃ j : Fin k, v ∈ U j, h.choose = i := fun h ↦
        by_contra fun hne ↦ Finset.disjoint_left.mp (hUdisj hne) h.choose_spec hv
      dsimp [col]; rw [dite_eq_left_of_eq_true (eq_true ⟨i, hv⟩), hch]
    let D' : Digraph V := { Adj := fun u v ↦ D.Adj u v ∧ col u ≠ col v }
    have hD'_col : D'.toSimpleGraphInclusive.Colorable (r - 1) :=
      ⟨SimpleGraph.Coloring.mk col fun {u v} huv ↦ by
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
        exact huv.2.elim (fun h ↦ h.2) (fun h ↦ h.2.symm)⟩
    refine ⟨D', fun _ _ h ↦ h.1, hD'_col, ?_⟩
    let V₀ : Finset V := Finset.univ \ (Finset.univ.biUnion U)
    let Deleted : Finset (V × V) :=
      Finset.univ.filter fun p ↦ D.Adj p.1 p.2 ∧ col p.1 = col p.2
    have harc_diff : D.arcCount - D'.arcCount = #Deleted := by
      let AllD := (Finset.univ : Finset (V × V)).filter fun p ↦ D.Adj p.1 p.2
      let AllD' := (Finset.univ : Finset (V × V)).filter fun p ↦ D'.Adj p.1 p.2
      have hdisj : Disjoint AllD' Deleted := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2
      have hunion : AllD' ∪ Deleted = AllD := by
        ext p
        simp only [AllD, AllD', Deleted, mem_union, mem_filter, mem_univ, true_and, D']; tauto
      rw [D.arcCount_eq_card_filter, D'.arcCount_eq_card_filter]
      change #AllD - #AllD' = #Deleted
      rw [← hunion, card_union_of_disjoint hdisj]; omega
    let badPairs : Finset (Fin k × Fin k) := (univ ×ˢ univ).filter
      fun p : Fin k × Fin k ↦ ¬ D.IsDirUniform ε_reg (U p.1) (U p.2)
    let lowDensPairs : Finset (Fin k × Fin k) := (univ ×ˢ univ).filter
      fun p : Fin k × Fin k ↦ p.1 ≠ p.2 ∧ D.IsDirUniform ε_reg (U p.1) (U p.2) ∧
        D.dirPairDensity (U p.1) (U p.2) < d
    let E₀ : Finset (V × V) := (V₀ ×ˢ univ) ∪ (univ ×ˢ V₀)
    let E₁ : Finset (V × V) := (univ : Finset (Fin k)).biUnion fun i ↦ U i ×ˢ U i
    let E₂ : Finset (V × V) := badPairs.biUnion fun p ↦ U p.1 ×ˢ U p.2
    let E₃ : Finset (V × V) := lowDensPairs.biUnion fun p ↦
      (U p.1 ×ˢ U p.2).filter fun e ↦ D.Adj e.1 e.2
    have hDel_sub : Deleted ⊆ E₀ ∪ (E₁ ∪ (E₂ ∪ E₃)) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨_, hDp, hcol_eq⟩
      by_cases hu : p.1 ∈ V₀
      · exact mem_union_left _ (mem_union_left _ (mk_mem_product hu (by simp)))
      · by_cases hv : p.2 ∈ V₀
        · exact mem_union_left _ (mem_union_right _ (mk_mem_product (by simp) hv))
        · refine mem_union_right _ ?_
          obtain ⟨i, _, hui⟩ :=
            mem_biUnion.mp (by_contra fun hn ↦ hu (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
          obtain ⟨j, _, hvj⟩ :=
            mem_biUnion.mp (by_contra fun hn ↦ hv (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
          have hnR : ¬ R.Adj i j := fun hadj ↦ c.valid (by
            rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨(reducedDigraph_isLoopless D ε_reg d U).ne_of_adj hadj, .inl hadj⟩)
            ((hcol_U i hui).symm.trans (hcol_eq.trans (hcol_U j hvj)))
          by_cases hij : i = j
          · exact mem_union_left _ (mem_biUnion.mpr ⟨i, by simp, mk_mem_product hui (hij ▸ hvj)⟩)
          · refine mem_union_right _ ?_
            by_cases hUnif : D.IsDirUniform ε_reg (U i) (U j)
            · refine mem_union_right _ (mem_biUnion.mpr ⟨(i, j),
                mem_filter.mpr ⟨mk_mem_product (by simp) (by simp), hij, hUnif,
                  by_contra fun hge ↦ hnR ((reducedDigraph_adj D ε_reg d U i j).mpr
                    ⟨hij, hUnif, not_lt.mp hge⟩)⟩,
                mem_filter.mpr ⟨mk_mem_product hui hvj, hDp⟩⟩)
            · exact mem_union_left _ (mem_biUnion.mpr ⟨(i, j),
                mem_filter.mpr ⟨mk_mem_product (by simp) (by simp), hUnif⟩,
                mk_mem_product hui hvj⟩)
    have hkm_ub : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      have hbi : #(univ.biUnion U : Finset V) = k * m := by
        rw [card_biUnion fun i _ j _ hij ↦ hUdisj hij]
        simp_rw [hUcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast hbi ▸ (card_le_univ (univ.biUnion U))
    have hE₀_le : (#E₀ : ℝ) ≤ 2 * ε_reg * (n : ℝ) ^ 2 := by
      have hV₀_r : (#V₀ : ℝ) ≤ ε_reg * (n : ℝ) :=
        (show V₀ = @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq V)) univ
          (@Finset.biUnion _ _ (Classical.decEq V) univ U) by ext x; simp [V₀]) ▸ hV₀_bound
      have h1_r : (#E₀ : ℝ) ≤ (#V₀ : ℝ) * (n : ℝ) + (n : ℝ) * (#V₀ : ℝ) := by
        exact_mod_cast
          (card_union_le _ _).trans_eq (by rw [card_product, card_product, card_univ])
      linarith [mul_le_mul_of_nonneg_right hV₀_r (Nat.cast_nonneg n),
        show 2 * (ε_reg * (n : ℝ)) * (n : ℝ) = 2 * ε_reg * (n : ℝ) ^ 2 by ring]
    have hE₁_le : (#E₁ : ℝ) ≤ (η / 4) * (n : ℝ) ^ 2 := by
      have h1_r : (#E₁ : ℝ) ≤ (k : ℝ) * (m : ℝ) ^ 2 := by
        exact_mod_cast card_biUnion_le.trans_eq (by
          simp_rw [card_product, hUcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring)
      have hk_ge_eta : 4 ≤ η * (k : ℝ) := ((div_le_iff₀ hη).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast hk₀_le))).trans_eq (mul_comm _ _)
      have hkm2 : ((k : ℝ) * (m : ℝ) ^ 2) * (k : ℝ) ≤ (n : ℝ) ^ 2 :=
        (by ring : ((k : ℝ) * (m : ℝ) ^ 2) * (k : ℝ) = ((k : ℝ) * (m : ℝ)) ^ 2).symm ▸
          pow_le_pow_left₀ (by positivity) hkm_ub 2
      have hmul : 4 * ((k : ℝ) * (m : ℝ) ^ 2) * (k : ℝ) ≤ η * (n : ℝ) ^ 2 * (k : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hk_ge_eta (sq_nonneg (n : ℝ))]
      linarith [le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr hk0)]
    have hE₂_le : (#E₂ : ℝ) ≤ ε_reg * (n : ℝ) ^ 2 := by
      have hbad_r : (#badPairs : ℝ) ≤ ε_reg * (k : ℝ) ^ 2 := (show badPairs = @Finset.filter _
          (fun p : Fin k × Fin k ↦ ¬ D.IsDirUniform ε_reg (U p.1) (U p.2))
          (Classical.decPred _) (univ ×ˢ univ) by ext p; simp [badPairs]) ▸ hbadPairs_bound
      have h1_r : (#E₂ : ℝ) ≤ (#badPairs : ℝ) * (m : ℝ) ^ 2 := by
        exact_mod_cast card_biUnion_le.trans_eq (by
          simp_rw [card_product, hUcard, sum_const, smul_eq_mul]; ring)
      have h2_r : (#E₂ : ℝ) ≤ ε_reg * ((k : ℝ) * (m : ℝ)) ^ 2 :=
        (h1_r.trans (mul_le_mul_of_nonneg_right hbad_r (sq_nonneg _))).trans_eq (by ring)
      exact h2_r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkm_ub 2)
        hε_reg_pos.le)
    have hE₃_le : (#E₃ : ℝ) ≤ d * (n : ℝ) ^ 2 := by
      have h2 : ∀ p ∈ lowDensPairs,
          (#((U p.1 ×ˢ U p.2).filter fun e ↦ D.Adj e.1 e.2) : ℝ) ≤ d * (m : ℝ) ^ 2 :=
        fun p hp ↦ by
        have harc := arcCountBetween_le_mul_of_dirPairDensity_lt D (U p.1) (U p.2)
          (mem_filter.mp hp).2.2.2
        rw [D.arcCountBetween_eq_card_filter, hUcard p.1, hUcard p.2] at harc
        refine (le_of_eq ?_).trans (harc.trans_eq (by ring)); congr 2
      have h1_r : (#E₃ : ℝ) ≤ ∑ p ∈ lowDensPairs,
          (#((U p.1 ×ˢ U p.2).filter fun e ↦ D.Adj e.1 e.2) : ℝ) := by
        exact_mod_cast card_biUnion_le
      have hlow_ub : (#lowDensPairs : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast (card_filter_le _ _).trans_eq (by
          rw [card_product, card_univ, Fintype.card_fin]; ring)
      have h3_r : (#E₃ : ℝ) ≤ d * ((k : ℝ) * (m : ℝ)) ^ 2 :=
        (((h1_r.trans (sum_le_sum h2)).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right hlow_ub (by positivity))).trans_eq (by ring)
      exact h3_r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkm_ub 2)
        hd_pos.le)
    have hDel_le : (#Deleted : ℝ) ≤ (#E₀ : ℝ) + (#E₁ : ℝ) + (#E₂ : ℝ) + (#E₃ : ℝ) := by
      have hr' : (#Deleted : ℝ) ≤ (#E₀ : ℝ) + ((#E₁ : ℝ) + ((#E₂ : ℝ) + (#E₃ : ℝ))) := by
        exact_mod_cast (card_le_card hDel_sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left ((card_union_le _ _).trans
            (Nat.add_le_add_left (card_union_le _ _) _)) _))
      linarith
    have htotal : (3 * ε_reg + d + η / 4) * (n : ℝ) ^ 2 ≤ η * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_right (ε / 2) (η / 4)]) (sq_nonneg _)
    rw [harc_diff]; linarith

end StabilityTheorem

/-! ### Section 5 Remark Construction (`remarkThreePartite`) -/

section RemarkCounterexample

/-- Three-partite digraph on `Fin a ⊕ Fin b ⊕ Fin b` with vertex classes `A`, `B`, `C`, all
arcs `A → B ∪ C`, and all bidirected arcs `B ↔ C` (`main.tex:1554-1560`). -/
def remarkThreePartite (a b : ℕ) : Digraph (Fin a ⊕ Fin b ⊕ Fin b) where
  Adj u v := match u, v with
    | .inl _, .inr _ => True
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False

/-- Definitional equation for `remarkThreePartite`. -/
theorem remarkThreePartite_def (a b : ℕ) :
    remarkThreePartite a b =
      ⟨fun u v ↦ match u, v with
        | .inl _, .inr _ => True
        | .inr (.inl _), .inr (.inr _) => True
        | .inr (.inr _), .inr (.inl _) => True
        | _, _ => False⟩ := by rfl

/-- Adjacency characterization for `remarkThreePartite`. -/
@[simp, grind =]
theorem remarkThreePartite_adj (a b : ℕ) (u v : Fin a ⊕ Fin b ⊕ Fin b) :
    (remarkThreePartite a b).Adj u v ↔
      match u, v with
      | .inl _, .inr _ => True
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := by rfl

instance instDecidableRelRemarkThreePartiteAdj (a b : ℕ) :
    DecidableRel (remarkThreePartite a b).Adj := fun u v ↦ by
  rw [remarkThreePartite_adj]
  rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> infer_instance

/-- `remarkThreePartite a b` is loopless. -/
theorem remarkThreePartite_isLoopless (a b : ℕ) : (remarkThreePartite a b).IsLoopless := by
  intro u hu; rw [remarkThreePartite_adj] at hu; rcases u with _ | _ | _ <;> exact hu

/-- `remarkThreePartite a b` is `\overrightarrow{C}_3`-free. -/
theorem remarkThreePartite_orientedCycle_three_isFree (a b : ℕ) :
    (Digraph.orientedCycle 3 (fun _ ↦ true)).IsFree (remarkThreePartite a b) := by
  rintro ⟨f⟩
  have h01 := f.map_adj ((Digraph.orientedCycle_adj 3 (fun _ ↦ true) 0 1).mpr (.inl ⟨rfl, rfl⟩))
  have h12 := f.map_adj ((Digraph.orientedCycle_adj 3 (fun _ ↦ true) 1 2).mpr (.inl ⟨rfl, rfl⟩))
  have h20 := f.map_adj ((Digraph.orientedCycle_adj 3 (fun _ ↦ true) 2 0).mpr (.inl ⟨rfl, rfl⟩))
  rw [remarkThreePartite_adj] at h01 h12 h20
  rcases h0 : f 0 with _ | _ | _ <;> rcases h1 : f 1 with _ | _ | _ <;>
    rcases h2 : f 2 with _ | _ | _ <;> simp_all

/-- Out-degree of `A`-vertices in `remarkThreePartite a b`. -/
theorem remarkThreePartite_outDegree_inl (a b : ℕ) (x : Fin a) :
    (remarkThreePartite a b).outDegree (.inl x) = 2 * b := by
  rw [Digraph.outDegree_eq_card_filter, show (univ.filter fun w : Fin a ⊕ Fin b ⊕ Fin b ↦
      (remarkThreePartite a b).Adj (.inl x) w) = univ.image Sum.inr from by
        ext w; cases w <;> simp,
    card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Out-degree of `B`-vertices in `remarkThreePartite a b`. -/
theorem remarkThreePartite_outDegree_inr_inl (a b : ℕ) (y : Fin b) :
    (remarkThreePartite a b).outDegree (.inr (.inl y)) = b := by
  rw [Digraph.outDegree_eq_card_filter, show (univ.filter fun w : Fin a ⊕ Fin b ⊕ Fin b ↦
      (remarkThreePartite a b).Adj (.inr (.inl y)) w) =
      univ.image (fun z : Fin b ↦ Sum.inr (Sum.inr z)) from by
        ext w; rcases w with _ | _ | _ <;> simp,
    card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
    card_univ, Fintype.card_fin]

/-- Out-degree of `C`-vertices in `remarkThreePartite a b`. -/
theorem remarkThreePartite_outDegree_inr_inr (a b : ℕ) (z : Fin b) :
    (remarkThreePartite a b).outDegree (.inr (.inr z)) = b := by
  rw [Digraph.outDegree_eq_card_filter, show (univ.filter fun w : Fin a ⊕ Fin b ⊕ Fin b ↦
      (remarkThreePartite a b).Adj (.inr (.inr z)) w) =
      univ.image (fun y : Fin b ↦ Sum.inr (Sum.inl y)) from by
        ext w; rcases w with _ | _ | _ <;> simp,
    card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
    card_univ, Fintype.card_fin]

/-- Exact minimum out-degree of `remarkThreePartite a b`. -/
theorem remarkThreePartite_minOutDegree (a b : ℕ) :
    (remarkThreePartite a b).minOutDegree = b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr
        (by simp [isEmpty_sum] : IsEmpty _), Nat.sInf_empty]
    · have hne : Nonempty (Fin a ⊕ Fin 0 ⊕ Fin 0) := ⟨.inl ⟨0, ha⟩⟩
      exact le_antisymm (((remarkThreePartite a 0).minOutDegree_le (.inl ⟨0, ha⟩)).trans_eq
        (remarkThreePartite_outDegree_inl a 0 _)) (Nat.zero_le _)
  · have hne : Nonempty (Fin a ⊕ Fin b ⊕ Fin b) := ⟨.inr (.inl ⟨0, hb⟩)⟩
    refine le_antisymm (((remarkThreePartite a b).minOutDegree_le (.inr (.inl ⟨0, hb⟩))).trans_eq
      (remarkThreePartite_outDegree_inr_inl a b _)) (Digraph.le_minOutDegree_iff.mpr fun u ↦ ?_)
    rcases u with _ | _ | _
    · rw [remarkThreePartite_outDegree_inl]; omega
    · rw [remarkThreePartite_outDegree_inr_inl]
    · rw [remarkThreePartite_outDegree_inr_inr]

private lemma remarkThreePartite_bipartite_del_bound {a b : ℕ}
    {D' : Digraph (Fin a ⊕ Fin b ⊕ Fin b)} (hle : D' ≤ remarkThreePartite a b)
    (hcol : D'.toSimpleGraphInclusive.Colorable 2) :
    a * b * b ≤ ((remarkThreePartite a b).arcCount - D'.arcCount) * (a + 2 * b) := by
  classical
  let D₀ := remarkThreePartite a b
  let V₀ := Fin a ⊕ Fin b ⊕ Fin b
  let Del : Finset (V₀ × V₀) := univ.filter fun p ↦ D₀.Adj p.1 p.2 ∧ ¬ D'.Adj p.1 p.2
  have harc_diff : D₀.arcCount - D'.arcCount = #Del := by
    let All₀ := (univ : Finset (V₀ × V₀)).filter fun p ↦ D₀.Adj p.1 p.2
    let All' := (univ : Finset (V₀ × V₀)).filter fun p ↦ D'.Adj p.1 p.2
    have hdisj : Disjoint All' Del := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1
    have hunion : All' ∪ Del = All₀ := by
      ext p; simp only [All₀, All', Del, mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun h' ↦ hle h') (fun h' ↦ h'.1),
        fun h0 ↦ by by_cases h' : D'.Adj p.1 p.2 <;> [exact .inl h'; exact .inr ⟨h0, h'⟩]⟩
    rw [D₀.arcCount_eq_card_filter, D'.arcCount_eq_card_filter]
    change #All₀ - #All' = #Del; rw [← hunion, card_union_of_disjoint hdisj]; omega
  let Tri : Finset (Fin a × Fin b × Fin b) := univ
  let fiber (p : V₀ × V₀) : Finset (Fin a × Fin b × Fin b) :=
    Tri.filter fun t ↦ p = (.inl t.1, .inr (.inl t.2.1)) ∨
      p = (.inl t.1, .inr (.inr t.2.2)) ∨ p = (.inr (.inl t.2.1), .inr (.inr t.2.2))
  have hTri_sub : Tri ⊆ Del.biUnion fiber := by
    rintro ⟨x, y, z⟩ hxyz
    let u : V₀ := .inl x; let v : V₀ := .inr (.inl y); let w : V₀ := .inr (.inr z)
    have hnot_all : ¬ (D'.Adj u v ∧ D'.Adj u w ∧ D'.Adj v w) := by
      rintro ⟨huv, huw, hvw⟩
      have hcard := hcol.card_le_of_pairwise_adj ![u, v, w] fun i j hij ↦ by
        dsimp only; rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        fin_cases i <;> fin_cases j <;> simp_all [u, v, w]
      simp only [Nat.card_fin] at hcard; omega
    by_cases huv : D'.Adj u v
    · by_cases huw : D'.Adj u w
      · exact mem_biUnion.mpr ⟨(v, w), mem_filter.mpr ⟨mem_univ _, by simp [D₀, v, w],
          fun h ↦ hnot_all ⟨huv, huw, h⟩⟩, mem_filter.mpr ⟨hxyz, .inr (.inr rfl)⟩⟩
      · exact mem_biUnion.mpr ⟨(u, w), mem_filter.mpr ⟨mem_univ _, by simp [D₀, u, w], huw⟩,
          mem_filter.mpr ⟨hxyz, .inr (.inl rfl)⟩⟩
    · exact mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, by simp [D₀, u, v], huv⟩,
        mem_filter.mpr ⟨hxyz, .inl rfl⟩⟩
  have hfiber_le : ∀ p : V₀ × V₀, #(fiber p) ≤ a + 2 * b := fun ⟨p₁, p₂⟩ ↦ by
    have hzero (p : V₀ × V₀) (hp : ∀ t : Fin a × Fin b × Fin b,
        ¬ (p = (.inl t.1, .inr (.inl t.2.1)) ∨ p = (.inl t.1, .inr (.inr t.2.2)) ∨
          p = (.inr (.inl t.2.1), .inr (.inr t.2.2)))) : #(fiber p) ≤ a + 2 * b := by
      rw [card_eq_zero.mpr (eq_empty_of_forall_notMem fun t ht ↦ hp t (mem_filter.mp ht).2)]
      omega
    have himg (m : ℕ) (g : Fin m → Fin a × Fin b × Fin b) (p : V₀ × V₀)
        (hg : ∀ t ∈ fiber p, ∃ x, g x = t) : #(fiber p) ≤ m :=
      (card_le_card (t := univ.image g) fun t ht ↦
        mem_image.mpr (let ⟨x, hx⟩ := hg t ht; ⟨x, mem_univ _, hx⟩)).trans
        (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
    rcases p₁ with x₀ | y₀ | z₀
    · rcases p₂ with x₁ | y₁ | z₁
      · exact hzero _ fun ⟨_, _, _⟩ h ↦ by rcases h with h | h | h <;> cases h
      · exact (himg b (fun z ↦ (x₀, y₁, z)) _ fun ⟨x, y, z⟩ ht ↦ by
          rcases (mem_filter.mp ht).2 with h | h | h <;> cases h; exact ⟨z, rfl⟩).trans (by omega)
      · exact (himg b (fun y ↦ (x₀, y, z₁)) _ fun ⟨x, y, z⟩ ht ↦ by
          rcases (mem_filter.mp ht).2 with h | h | h <;> cases h; exact ⟨y, rfl⟩).trans (by omega)
    · rcases p₂ with x₁ | y₁ | z₁
      · exact hzero _ fun ⟨_, _, _⟩ h ↦ by rcases h with h | h | h <;> cases h
      · exact hzero _ fun ⟨_, _, _⟩ h ↦ by rcases h with h | h | h <;> cases h
      · exact (himg a (fun x ↦ (x, y₀, z₁)) _ fun ⟨x, y, z⟩ ht ↦ by
          rcases (mem_filter.mp ht).2 with h | h | h <;> cases h; exact ⟨x, rfl⟩).trans (by omega)
    · exact hzero _ fun ⟨_, _, _⟩ h ↦ by rcases h with h | h | h <;> cases h
  rw [harc_diff, ← show #Tri = a * b * b by simp [Tri, Fintype.card_prod, Fintype.card_fin,
    mul_assoc]]
  exact (card_le_card hTri_sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun p _ ↦ hfiber_le p).trans_eq (by rw [sum_const, smul_eq_mul])))

/-- Section 5 Remark (`main.tex:1554-1560`): for `0 < ε < 1/10`, there exist `c > 0` and `N₀` such
that for every `n ≥ N₀`, there is a loopless `\overrightarrow{C}_3`-free digraph `D` on `Fin n`
with `δ⁺(D) ≥ (2/5 + ε) n` requiring at least `c n^2` arc deletions to become bipartite. -/
theorem stability_remark_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ D : Digraph (Fin n), D.IsLoopless ∧
          (Digraph.orientedCycle 3 (fun _ ↦ true)).IsFree D ∧
          (2 / 5 + ε) * (n : ℝ) ≤ (D.minOutDegree : ℝ) ∧
          ∀ D' : Digraph (Fin n), D' ≤ D → D'.toSimpleGraphInclusive.Colorable 2 →
            c * (n : ℝ) ^ 2 ≤ ((D.arcCount - D'.arcCount : ℕ) : ℝ) := by
  let δ_A : ℝ := 1 / 5 - 2 * ε
  have hδA_pos : 0 < δ_A := by dsimp [δ_A]; linarith
  let c : ℝ := (2 / 25) * δ_A
  refine ⟨c, max 5 (Nat.ceil (4 / δ_A)), by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4_le : 4 ≤ δ_A * (n : ℝ) := ((div_le_iff₀ hδA_pos).mp
    (((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))).trans
      (Nat.cast_le.mpr hn))).trans_eq (mul_comm _ _)
  let b : ℕ := Nat.ceil ((2 / 5 + ε) * (n : ℝ))
  have hb_lb : (2 / 5 + ε) * (n : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_ub : (b : ℝ) < (2 / 5 + ε) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2b_lt : 2 * (b : ℝ) < (n : ℝ) := by
    linarith [show 2 * ((2 / 5 + ε) * (n : ℝ) + 1) = (n : ℝ) - δ_A * (n : ℝ) + 2 by
      dsimp [δ_A]; ring]
  let a : ℕ := n - 2 * b
  have ha2b : a + 2 * b = n := Nat.sub_add_cancel (by exact_mod_cast h2b_lt.le)
  have ha_lb : (δ_A / 2) * (n : ℝ) ≤ (a : ℝ) := by
    have hcast : (a : ℝ) + 2 * (b : ℝ) = (n : ℝ) := by exact_mod_cast ha2b
    linarith [show (n : ℝ) - 2 * ((2 / 5 + ε) * (n : ℝ) + 1) = δ_A * (n : ℝ) - 2 by
      dsimp [δ_A]; ring]
  let V₀ := Fin a ⊕ Fin b ⊕ Fin b
  let e : V₀ ≃ Fin n := Fintype.equivFinOfCardEq
    (by simp only [V₀, Fintype.card_sum, Fintype.card_fin]; omega)
  let D₀ := remarkThreePartite a b
  let D : Digraph (Fin n) := D₀.mapEquiv e
  let φ : D₀.Iso D := D₀.isoMapEquiv e
  have hmin_le : b ≤ D.minOutDegree := by
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    refine Digraph.le_minOutDegree_iff.mpr fun v ↦ ?_
    have heq : D.outDegree (e (e.symm v)) = D₀.outDegree (e.symm v) := φ.outDegree_eq (e.symm v)
    rw [e.apply_symm_apply v] at heq
    exact (remarkThreePartite_minOutDegree a b).symm.trans_le ((D₀.minOutDegree_le _).trans_eq
      heq.symm)
  refine ⟨D, φ.isLoopless_iff.mp (remarkThreePartite_isLoopless a b),
    fun hcopy ↦ remarkThreePartite_orientedCycle_three_isFree a b
      (φ.containsCopy_iff_right.mpr hcopy),
    hb_lb.trans (Nat.cast_le.mpr hmin_le), fun D' hD'_le hD'_col ↦ ?_⟩
  let D₀' : Digraph V₀ := D'.mapEquiv e.symm
  let ψ : D'.Iso D₀' := D'.isoMapEquiv e.symm
  have hD₀'_le : D₀' ≤ D₀ := fun x y hxy ↦ by
    rw [Digraph.mapEquiv_adj, Equiv.symm_symm] at hxy
    have hD := hD'_le hxy
    rwa [Digraph.mapEquiv_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hD
  have hGiso : D'.toSimpleGraphInclusive ≃g D₀'.toSimpleGraphInclusive :=
    { toEquiv := e.symm
      map_rel_iff' := fun {u v} ↦ by
        simp [D₀', Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] }
  have hbound_nat := remarkThreePartite_bipartite_del_bound hD₀'_le
    ((SimpleGraph.colorable_congr hGiso).mp hD'_col)
  rw [ha2b] at hbound_nat
  change a * b * b ≤ (D₀.arcCount - D₀'.arcCount) * n at hbound_nat
  rw [← φ.arcCount_eq, ψ.arcCount_eq] at hbound_nat
  have hbound_real : (a : ℝ) * (b : ℝ) * (b : ℝ) ≤
      ((D.arcCount - D'.arcCount : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hbound_nat
  have hb_25 : (2 / 5 : ℝ) * (n : ℝ) ≤ (b : ℝ) := by linarith [show 0 ≤ ε * (n : ℝ) by positivity]
  have h_abb : c * (n : ℝ) ^ 3 ≤ (a : ℝ) * (b : ℝ) * (b : ℝ) := by
    rw [show c * (n : ℝ) ^ 3 = ((δ_A / 2) * (n : ℝ)) * ((2 / 5) * (n : ℝ)) *
      ((2 / 5) * (n : ℝ)) by dsimp [c]; ring]
    exact mul_le_mul (mul_le_mul ha_lb hb_25 (by positivity) (Nat.cast_nonneg a))
      hb_25 (by positivity) (by positivity)
  have hmul : (c * (n : ℝ) ^ 2) * (n : ℝ) ≤ ((D.arcCount - D'.arcCount : ℕ) : ℝ) * (n : ℝ) := by
    linarith [show (c * (n : ℝ) ^ 2) * (n : ℝ) = c * (n : ℝ) ^ 3 by ring]
  exact le_of_mul_le_mul_right hmul hn_pos

end RemarkCounterexample

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness for `exists_subdigraph_colorable_of_isFree_blowup`: for every
`3 ≤ r` and `1 ≤ t`, there exist `ε, η > 0` such that arbitrarily large complete `(r - 1)`-partite
digraphs satisfy all hypotheses and conclusion of `thm:app-of-AES`. -/
theorem stability_aes_nonvacuous {r t : ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t) :
    ∃ (ε η : ℝ), 0 < ε ∧ 0 < η ∧ ∀ N₀ : ℕ,
      ∃ (m : ℕ) (D : Digraph (Fin (r - 1) × Fin m)),
        N₀ ≤ Fintype.card (Fin (r - 1) × Fin m) ∧ D.IsLoopless ∧
        ((transitiveTournament r).lexProd (⊥ : Digraph (Fin t))).IsFree D ∧
        ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) + ε) *
          (Fintype.card (Fin (r - 1) × Fin m) : ℝ) ≤ (D.minOutDegree : ℝ) ∧
        (∃ D' : Digraph (Fin (r - 1) × Fin m), D' ≤ D ∧
          D'.toSimpleGraphInclusive.Colorable (r - 1) ∧
          ((D.arcCount - D'.arcCount : ℕ) : ℝ) ≤
            η * (Fintype.card (Fin (r - 1) × Fin m) : ℝ) ^ 2) := by
  have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have h3r4_pos : (0 : ℝ) < 3 * (r : ℝ) - 4 := by linarith
  let ε : ℝ := 1 / (2 * ((r : ℝ) - 1) * (3 * (r : ℝ) - 4))
  refine ⟨ε, 1, by positivity, zero_lt_one, fun N₀ ↦ ?_⟩
  let m : ℕ := max 1 N₀
  let D : Digraph (Fin (r - 1) × Fin m) :=
    (SimpleGraph.completeEquipartiteGraph (r - 1) m).toDigraph
  have hm1 : 1 ≤ m := le_max_left 1 N₀
  have hcard_ge : N₀ ≤ Fintype.card (Fin (r - 1) × Fin m) := by
    simpa [Fintype.card_prod] using
      (le_max_right 1 N₀).trans (Nat.le_mul_of_pos_left m (by omega))
  have hcol : D.toSimpleGraphInclusive.Colorable (r - 1) := by
    rw [SimpleGraph.toSimpleGraphInclusive_toDigraph]
    exact ⟨SimpleGraph.Coloring.mk Prod.fst fun {x y} hxy ↦ hxy⟩
  have hfree : ((transitiveTournament r).lexProd (⊥ : Digraph (Fin t))).IsFree D := by
    rintro ⟨f⟩
    let j₀ : Fin t := ⟨0, ht⟩
    have hc_inj : Injective (fun i : Fin r ↦ (f (i, j₀)).1) := fun i₁ i₂ heq ↦ by
      by_contra hne
      have step : ∀ {x y : Fin r}, x < y → (f (x, j₀)).1 ≠ (f (y, j₀)).1 := fun {x y} hlt ↦ by
        have hD := f.map_adj (u := (x, j₀)) (v := (y, j₀))
          (by rw [Digraph.lexProd_adj, transitiveTournament_adj]; exact .inl hlt)
        rwa [SimpleGraph.toDigraph_adj, SimpleGraph.completeEquipartiteGraph_adj] at hD
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ step h heq) (fun h ↦ step h heq.symm)
    have hcard := Fintype.card_le_of_injective _ hc_inj
    simp only [Fintype.card_fin] at hcard; omega
  have hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) + ε) *
      (Fintype.card (Fin (r - 1) × Fin m) : ℝ) ≤ (D.minOutDegree : ℝ) := by
    classical
    have hne : Nonempty (Fin (r - 1) × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, hm1⟩)⟩
    have hmin : (r - 2) * m ≤ D.minOutDegree := Digraph.le_minOutDegree_iff.mpr fun v ↦ by
      rw [Digraph.outDegree_eq_card_filter, show (univ.filter fun w : Fin (r - 1) × Fin m ↦
          D.Adj v w) = (univ.erase v.1) ×ˢ univ from by ext w; simp [D, SimpleGraph.toDigraph_adj,
          ne_comm], card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ,
        Fintype.card_fin, Fintype.card_fin]
      exact le_of_eq (by rw [show r - 1 - 1 = r - 2 by omega])
    have hcard_eq : (Fintype.card (Fin (r - 1) × Fin m) : ℝ) = ((r : ℝ) - 1) * (m : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
    have hmin_r : ((r : ℝ) - 2) * (m : ℝ) ≤ (D.minOutDegree : ℝ) := by
      have h' : (((r - 2) * m : ℕ) : ℝ) ≤ (D.minOutDegree : ℝ) := Nat.cast_le.mpr hmin
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r)] at h'; push_cast at h'; exact h'
    have hle_coeff :
        ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) + ε) * ((r : ℝ) - 1) ≤ (r : ℝ) - 2 := by
      rw [show ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) + ε) * ((r : ℝ) - 1) =
        (r : ℝ) - 2 - 1 / (2 * (3 * (r : ℝ) - 4)) by
        dsimp [ε]; field_simp [hr1_pos.ne', h3r4_pos.ne']; ring]
      linarith [show (0 : ℝ) ≤ 1 / (2 * (3 * (r : ℝ) - 4)) by positivity]
    rw [hcard_eq]
    exact ((mul_le_mul_of_nonneg_right hle_coeff (Nat.cast_nonneg m)).trans_eq' (by ring)).trans
      hmin_r
  exact ⟨m, D, hcard_ge, (SimpleGraph.completeEquipartiteGraph (r - 1) m).isLoopless_toDigraph,
    hfree, hdeg, D, le_rfl, hcol, by rw [Nat.sub_self, Nat.cast_zero]; positivity⟩

/-- Joint non-vacuity witness for `stability_remark_counterexample` at `ε = 1 / 20`, producing a
non-bipartite `\overrightarrow{C}_3`-free digraph on `n ≥ N₀` vertices meeting the `2/5 + ε`
minimum out-degree threshold. -/
theorem stability_remark_nonvacuous :
    ∃ (c : ℝ) (n : ℕ) (D : Digraph (Fin n)),
      0 < c ∧ 1 ≤ n ∧ D.IsLoopless ∧
      (Digraph.orientedCycle 3 (fun _ ↦ true)).IsFree D ∧
      (2 / 5 + 1 / 20 : ℝ) * (n : ℝ) ≤ (D.minOutDegree : ℝ) ∧
      ¬ D.toSimpleGraphInclusive.Colorable 2 ∧
      c * (n : ℝ) ^ 2 ≤ (D.arcCount : ℝ) := by
  obtain ⟨c, N₀, hc, hmain⟩ :=
    stability_remark_counterexample (ε := 1 / 20) (by norm_num) (by norm_num)
  let n : ℕ := max N₀ 1
  obtain ⟨D, hloop, hfree, hdeg, hdel⟩ := hmain n (le_max_left _ _)
  have hn1 : 1 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hncol : ¬ D.toSimpleGraphInclusive.Colorable 2 := fun hcol ↦ by
    have h0 := hdel D le_rfl hcol; rw [Nat.sub_self, Nat.cast_zero] at h0
    linarith [show 0 < c * (n : ℝ) ^ 2 by positivity]
  have harc : c * (n : ℝ) ^ 2 ≤ (D.arcCount : ℝ) := by
    simpa using hdel ⊥ bot_le ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {u v} h ↦ by
      simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at h⟩
  exact ⟨c, n, D, hc, hn1, hloop, hfree, hdeg, hncol, harc⟩

end NonVacuity

end Papers.arxiv_2509_07760

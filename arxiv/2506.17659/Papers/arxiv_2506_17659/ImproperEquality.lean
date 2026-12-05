module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, "Coloring
   outside the lines: Spectral bounds for generalized hypergraph colorings", arXiv:2506.17659,
   https://arxiv.org/abs/2506.17659, DOI: https://doi.org/10.1016/j.laa.2026.02.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17659.ImproperColoring

/-!
# Regularity Characterization for Improper Coloring Equality (Section 5, Part 2)

Formalization of Theorem 5.4 of Lies Beers and Raffaella Mulas,
*"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`, lines 1142–1185), built on
`Papers.arxiv_2506_17659.ImproperColoring`.

## Main declarations

- **Regularity equality characterization (`\label{thm:d-improperequality}`, L1142–1181)**:
  `Papers.arxiv_2506_17659.isRegular_of_beersMulas_improper_eq`.
- **Intended-domain joint non-vacuity witness on `K_4` (`d = 1`)**:
  `Papers.arxiv_2506_17659.beersMulas_improper_eq_witness_top_fin_four`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 5 (lines 1142–1185):
- Theorem 5.4 (`\label{thm:d-improperequality}`, L1142–1181):
  `isRegular_of_beersMulas_improper_eq`, `beersMulas_improper_eq_witness_top_fin_four`.

## Formalization Notes

- Theorem 5.4 `\label{thm:d-improperequality}` (L1142–1181) requires `1 ≤ d` (as well as `G ≠ ⊥`):
  the proof divides by `d` at line 1178, and at `d = 0` (`0`-improper = proper coloring) the
  non-regular path graph `P_3` attains exact equality `χ^0(P_3) = 2 = λ_3 / (λ_3 - 1)` with
  `λ_3 = 2` (counterexample `errata_thm_d_improperequality_zero` in `Errata.lean`).
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open SimpleGraph

section EqualityRegularity

private lemma avgDegree_pos_of_ne_bot' {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) : 0 < G.avgDegree := by
  obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hG
  have he : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
  rw [G.avgDegree_eq_two_mul_card_edgeFinset_div]; positivity

private lemma degree_le_of_improperColoring_one' {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k : ℕ} (hk : k = 1) {c : V → Fin k}
    (hc : G.IsImproperColoring d c) (v : V) : (G.degree v : ℝ) ≤ (d : ℝ) := by
  have hmono : G.monoNeighborSet c v = G.neighborSet v := by
    ext w; simp only [mem_monoNeighborSet_iff, mem_neighborSet, and_iff_left_iff_imp]
    intro _
    have : Subsingleton (Fin k) := hk ▸ inferInstance
    exact Subsingleton.elim (c w) (c v)
  have hcard := (isImproperColoring_iff_ncard_le.mp hc) v
  rw [hmono, ← G.coe_neighborFinset, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree] at hcard
  exact Nat.cast_le.mpr hcard

private lemma sqrtDeg_mulVec_coloring_dot' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (c : V → Fin k) {i j : Fin k}
    (hij : i ≠ j) :
    let g : V → ℝ := fun v ↦ if c v = i then 1 else if c v = j then -1 else 0
    (G.sqrtDegMatrix *ᵥ g) ⬝ᵥ (G.sqrtDegMatrix *ᵥ g) =
      (∑ v : V, if c v = i then (G.degree v : ℝ) else 0) +
        ∑ v : V, if c v = j then (G.degree v : ℝ) else 0 := by
  intro g
  simp only [dotProduct, sqrtDegMatrix_mulVec_apply]
  have hterm : ∀ v : V,
      Real.sqrt (G.degree v) * g v * (Real.sqrt (G.degree v) * g v) =
        (if c v = i then (G.degree v : ℝ) else 0) +
          if c v = j then (G.degree v : ℝ) else 0 := fun v ↦ by
    have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    by_cases h1 : c v = i <;> by_cases h2 : c v = j
    · exact absurd (h1.symm.trans h2) hij
    · simp only [g, h1, ↓reduceIte, hij, add_zero, mul_one]; exact hsq
    · simp only [g, h2, hij.symm, ↓reduceIte, zero_add, mul_neg_one, neg_mul_neg]; exact hsq
    · simp [g, h1, h2]
  simp only [hterm, Finset.sum_add_distrib]

private lemma degree_eq_avgDegree_of_coloring_eig {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} (hd : 1 ≤ d) (hk2 : 2 ≤ k)
    (c : V → Fin k) (hsame : ∀ v : V, (G.monoNeighborSet c v).ncard = d) {lamMax : ℝ}
    (heig : ∀ i j : Fin k, i ≠ j →
      G.lapMatrix ℝ *ᵥ (fun v ↦ if c v = i then 1 else if c v = j then -1 else 0) =
        lamMax • (G.degMatrix ℝ *ᵥ (fun v ↦ if c v = i then 1 else if c v = j then -1 else 0)))
    (hlam : ((k : ℝ) - 1) * lamMax = (k : ℝ) * (1 - (d : ℝ) / G.avgDegree))
    (havg_ne : G.avgDegree ≠ 0) (v : V) :
    (G.degree v : ℝ) = G.avgDegree := by
  let i : Fin k := c v
  let e_v : Fin k → ℝ := fun l ↦ ∑ w : V, if c w = l ∧ G.Adj v w then 1 else 0
  have hei : e_v i = (d : ℝ) := by
    have hset : G.monoNeighborSet c v =
        ((Finset.univ.filter fun w : V ↦ c w = i ∧ G.Adj v w : Finset V) : Set V) := by
      ext w; simp [i, and_comm]
    have hnc := hsame v
    rw [hset, Set.ncard_coe_finset, Finset.card_filter] at hnc
    simpa [e_v, Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnc
  have hsum_e : ∑ l : Fin k, e_v l = (G.degree v : ℝ) := by
    simp only [e_v]; rw [Finset.sum_comm, G.degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : G.Adj v w
    · simp only [hadj, ↓reduceIte, and_true]; rw [Finset.sum_eq_single (c w)]
      · simp
      · intro b _ hbw; simp [hbw.symm]
      · intro hw; exact absurd (Finset.mem_univ (c w)) hw
    · simp only [hadj, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hev_pair : ∀ a b : Fin k, a ≠ b →
      (G.degree v : ℝ) * (if i = a then (1 : ℝ) else if i = b then -1 else 0) -
          (e_v a - e_v b) =
        lamMax * ((G.degree v : ℝ) * (if i = a then 1 else if i = b then -1 else 0)) := by
    intro a b hab
    have hrow := congrFun (heig a b hab) v
    rw [G.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, G.degMatrix_mulVec_apply] at hrow
    have hnb : (∑ w ∈ G.neighborFinset v,
        (if c w = a then (1 : ℝ) else if c w = b then -1 else 0)) = e_v a - e_v b := by
      rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      simp only [e_v, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hadj : G.Adj v w <;> by_cases hwa : c w = a <;> by_cases hwb : c w = b <;>
        simp_all [hab.symm]
    simpa [i, hnb] using hrow
  have hex_j : ∃ j : Fin k, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val (h.trans hi0); simp at this⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
  obtain ⟨j, hji⟩ := hex_j
  have he_const : ∀ l : Fin k, l ≠ i → e_v l = e_v j := fun l hli ↦ by
    by_cases hlj : l = j
    · rw [hlj]
    · have hjl := hev_pair j l (Ne.symm hlj); simp [hji.symm, hli.symm] at hjl; linarith
  have hsum_er : ((k : ℝ) - 1) * e_v j = (G.degree v : ℝ) - (d : ℝ) := by
    have h1 : ∑ l ∈ Finset.univ.erase i, e_v l = ((k : ℝ) - 1) * e_v j := by
      have hsub : ∑ l ∈ Finset.univ.erase i, e_v l = ∑ _l ∈ Finset.univ.erase i, e_v j :=
        Finset.sum_congr rfl fun l hl ↦ he_const l (Finset.mem_erase.mp hl).1
      rw [hsub, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h2 := Finset.add_sum_erase Finset.univ e_v (Finset.mem_univ i)
    rw [hsum_e, hei, h1] at h2; linarith
  have hij_eq := hev_pair i j hji.symm
  simp only [↓reduceIte, mul_one, hei] at hij_eq
  have hmul : ((k : ℝ) - 1) * ((G.degree v : ℝ) - ((d : ℝ) - e_v j)) =
      ((k : ℝ) - 1) * (lamMax * (G.degree v : ℝ)) := congrArg (((k : ℝ) - 1) * ·) hij_eq
  have hlhs : ((k : ℝ) - 1) * ((G.degree v : ℝ) - ((d : ℝ) - e_v j)) =
      (k : ℝ) * (G.degree v : ℝ) - (k : ℝ) * (d : ℝ) := by linear_combination hsum_er
  have hrhs : ((k : ℝ) - 1) * (lamMax * (G.degree v : ℝ)) =
      (k : ℝ) * (1 - (d : ℝ) / G.avgDegree) * (G.degree v : ℝ) := by
    linear_combination (G.degree v : ℝ) * hlam
  rw [hlhs, hrhs] at hmul
  have hkd : (k : ℝ) * (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hdiff : (k : ℝ) * (d : ℝ) * ((G.degree v : ℝ) / G.avgDegree - 1) = 0 := by
    have h1 : (k : ℝ) * (1 - (d : ℝ) / G.avgDegree) * (G.degree v : ℝ) =
        (k : ℝ) * (G.degree v : ℝ) -
          (k : ℝ) * (d : ℝ) * ((G.degree v : ℝ) / G.avgDegree) := by
      ring
    linarith
  exact (div_eq_one_iff_eq havg_ne).mp (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hkd))

/-- **Beers–Mulas equality regularity characterization (`\label{thm:d-improperequality}`,
Theorem 5.4)**: if a nonempty finite simple graph `G` with `G ≠ ⊥` attains equality in the
Beers–Mulas normalized Laplacian bound for `1 ≤ d`, then `G` is regular
(`G.IsRegular`). Handles all three regimes `χ^d(G) = 1`, `χ^d(G) = 2`, and `χ^d(G) ≥ 3`. -/
theorem isRegular_of_beersMulas_improper_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) {d : ℕ} (hd : 1 ≤ d)
    (heq : let lamMax :=
        G.normLapEigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      ((G.improperChromaticNumber d).toNat : ℝ) =
        lamMax / (lamMax - 1 + (d : ℝ) / G.avgDegree)) :
    G.IsRegular := by
  dsimp only at heq
  set lamMax := G.normLapEigenvaluesInc
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let k := (G.improperChromaticNumber d).toNat
  obtain ⟨c, hc, _⟩ := G.exists_isImproperColoring_fin_improperChromaticNumber d
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    exact Fin.elim0 (hk_eq ▸ c (Classical.arbitrary V))
  have h1 : 1 < lamMax := G.one_lt_normLapEigenvaluesInc_last hG
  have havg_pos : 0 < G.avgDegree := avgDegree_pos_of_ne_bot' hG
  have hden : 0 < lamMax - 1 + (d : ℝ) / G.avgDegree := by
    have : 0 ≤ (d : ℝ) / G.avgDegree := div_nonneg (Nat.cast_nonneg d) havg_pos.le
    linarith
  have heq' : (k : ℝ) = lamMax / (lamMax - 1 + (d : ℝ) / G.avgDegree) := heq
  have heq_mul : (k : ℝ) * (lamMax - 1 + (d : ℝ) / G.avgDegree) = lamMax :=
    (eq_div_iff hden.ne').mp heq'
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · have havg_eq : G.avgDegree = d := by
      rw [← hk1, Nat.cast_one, one_mul] at heq_mul
      exact ((div_eq_one_iff_eq havg_pos.ne').mp (by linarith)).symm
    have hsum_diff : ∑ v : V, ((d : ℝ) - (G.degree v : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← havg_eq, G.card_mul_avgDegree, sub_self]
    have hterm_zero : ∀ v ∈ (Finset.univ : Finset V), (d : ℝ) - (G.degree v : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        sub_nonneg.mpr (degree_le_of_improperColoring_one' hk1.symm hc v)).mp hsum_diff
    exact ⟨d, fun v ↦ Nat.cast_injective (R := ℝ)
      (sub_eq_zero.mp (hterm_zero v (Finset.mem_univ v))).symm⟩
  · let M : ℝ := ∑ v : V, (G.degree v : ℝ)
    let S_same : ℝ := ∑ v : V, ((G.monoNeighborSet c v).ncard : ℝ)
    have hM_eq : M = (Fintype.card V : ℝ) * G.avgDegree := G.card_mul_avgDegree.symm
    have heq_M :
        ((k : ℝ) - 1) * (lamMax - 1) * M = M - (k : ℝ) * ((Fintype.card V : ℝ) * d) := by
      have hmul := congrArg (· * M) heq_mul
      have hdiv_M : (d : ℝ) / G.avgDegree * M = (Fintype.card V : ℝ) * d := by
        rw [hM_eq]; field_simp [havg_pos.ne']
      calc ((k : ℝ) - 1) * (lamMax - 1) * M
          = ((k : ℝ) * (lamMax - 1 + (d : ℝ) / G.avgDegree) * M -
              (k : ℝ) * ((d : ℝ) / G.avgDegree * M)) - (lamMax * M - M) := by ring
        _ = (lamMax * M - (k : ℝ) * ((Fintype.card V : ℝ) * d)) - (lamMax * M - M) := by
              rw [hmul, hdiv_M]
        _ = M - (k : ℝ) * ((Fintype.card V : ℝ) * d) := by ring
    obtain ⟨hpair, hgap⟩ := improperColoring_offdiag_gap_eq G hk_pos c
    dsimp only at hpair hgap
    have hS_le_vec : ∀ v : V, ((G.monoNeighborSet c v).ncard : ℝ) ≤ (d : ℝ) := fun v ↦
      Nat.cast_le.mpr ((isImproperColoring_iff_ncard_le.mp hc) v)
    have hS_le : S_same ≤ (Fintype.card V : ℝ) * (d : ℝ) :=
      calc S_same ≤ ∑ _v : V, (d : ℝ) := Finset.sum_le_sum fun v _ ↦ hS_le_vec v
        _ = (Fintype.card V : ℝ) * (d : ℝ) := by simp
    have hgap_nn : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (lamMax * ((∑ v : V, if c v = i then (G.degree v : ℝ) else 0) +
          (∑ v : V, if c v = j then (G.degree v : ℝ) else 0)) -
          (fun v ↦ if c v = i then (1 : ℝ) else if c v = j then -1 else 0) ⬝ᵥ
            (G.lapMatrix ℝ *ᵥ fun v ↦ if c v = i then 1 else if c v = j then -1 else 0)) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
        sub_nonneg.mpr (hpair i j (Finset.mem_erase.mp hj).1.symm)
    have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hS_eq : S_same = (Fintype.card V : ℝ) * (d : ℝ) := by
      have hle_zero : 0 ≤ (k : ℝ) * (S_same - (Fintype.card V : ℝ) * (d : ℝ)) := by
        rw [hgap, heq_M] at hgap_nn; linarith
      exact le_antisymm hS_le (by nlinarith)
    have hsame_v : ∀ v : V, (G.monoNeighborSet c v).ncard = d := fun v ↦ by
      have hsum0 : ∑ w : V, ((d : ℝ) - ((G.monoNeighborSet c w).ncard : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact sub_eq_zero.mpr hS_eq.symm
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        sub_nonneg.mpr (hS_le_vec w)).mp hsum0 v (Finset.mem_univ v)
      exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hv0).symm
    have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ by
      have hle := Set.ncard_le_ncard (G.monoNeighborSet_subset_neighborSet c v)
        (G.neighborSet v).toFinite
      rw [hsame_v v, ← G.coe_neighborFinset, Set.ncard_coe_finset,
        G.card_neighborFinset_eq_degree] at hle
      omega
    have hgap_zero : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (lamMax * ((∑ v : V, if c v = i then (G.degree v : ℝ) else 0) +
          (∑ v : V, if c v = j then (G.degree v : ℝ) else 0)) -
          (fun v ↦ if c v = i then (1 : ℝ) else if c v = j then -1 else 0) ⬝ᵥ
            (G.lapMatrix ℝ *ᵥ fun v ↦ if c v = i then 1 else if c v = j then -1 else 0)) = 0 := by
      rw [hgap, heq_M]
      change 2 * (M - (k : ℝ) * ((Fintype.card V : ℝ) * (d : ℝ)) -
        (M - (k : ℝ) * S_same)) = 0
      rw [hS_eq]; ring
    have heig_pair : ∀ i j : Fin k, i ≠ j →
        G.lapMatrix ℝ *ᵥ (fun v ↦ if c v = i then 1 else if c v = j then -1 else 0) =
          lamMax •
            (G.degMatrix ℝ *ᵥ (fun v ↦ if c v = i then 1 else if c v = j then -1 else 0)) :=
      fun i j hij ↦ by
        let g : V → ℝ := fun v ↦ if c v = i then 1 else if c v = j then -1 else 0
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b hb ↦
            sub_nonneg.mpr (hpair a b (Finset.mem_erase.mp hb).1.symm)).mp
          hgap_zero i (Finset.mem_univ i)
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
          sub_nonneg.mpr (hpair i b (Finset.mem_erase.mp hb).1.symm)).mp
          hi0 j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
        have hray_eq : (G.sqrtDegMatrix *ᵥ g) ⬝ᵥ (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ g)) =
            lamMax * ((G.sqrtDegMatrix *ᵥ g) ⬝ᵥ (G.sqrtDegMatrix *ᵥ g)) := by
          rw [G.dotProduct_normLapMatrix_mulVec_sqrtDeg, sqrtDeg_mulVec_coloring_dot' G c hij]
          exact (sub_eq_zero.mp hj0).symm
        exact (G.normLapMatrix_mulVec_sqrtDeg_eq_smul_iff hdeg_pos g lamMax).mp
          (G.normLapMatrix_mulVec_eq_smul_of_dotProduct hray_eq)
    have hlam_eq : ((k : ℝ) - 1) * lamMax = (k : ℝ) * (1 - (d : ℝ) / G.avgDegree) := by linarith
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ Nat.cast_injective (R := ℝ) ?_⟩
    exact (degree_eq_avgDegree_of_coloring_eig G hd hk2 c hsame_v heig_pair hlam_eq
      havg_pos.ne' v).trans (degree_eq_avgDegree_of_coloring_eig G hd hk2 c hsame_v heig_pair
        hlam_eq havg_pos.ne' v₀).symm

/-- Joint non-vacuity witness for `isRegular_of_beersMulas_improper_eq`: at `d = 1`, `K_4`
satisfies `G ≠ ⊥`, `1 ≤ 1`, equality in the Beers–Mulas bound, and regularity. -/
theorem beersMulas_improper_eq_witness_top_fin_four :
    let G := (⊤ : SimpleGraph (Fin 4))
    let lamMax :=
      G.normLapEigenvaluesInc ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    G ≠ ⊥ ∧ (1 : ℕ) ≤ 1 ∧
      ((G.improperChromaticNumber 1).toNat : ℝ) =
        lamMax / (lamMax - 1 + ((1 : ℕ) : ℝ) / G.avgDegree) ∧
      G.IsRegular := by
  intro G lamMax
  obtain ⟨hne, heq, -⟩ := beersMulas_improperChromaticNumber_sharp 1
  exact ⟨hne, le_rfl, heq, isRegular_of_beersMulas_improper_eq G hne le_rfl heq⟩

end EqualityRegularity

end Papers.arxiv_2506_17659

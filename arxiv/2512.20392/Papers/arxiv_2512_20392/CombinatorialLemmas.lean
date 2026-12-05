module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20392.Defs
public import PaperLib.Combinatorics.GraphMinor.OddMinor
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.GraphImmersion.Clique

/-!
# Combinatorial Lemmas and Pairing-to-Minor Reductions for `arxiv-2512.20392`

Deterministic combinatorial lemmas and minor reductions in Section 4 of Marcus Kühn, Lisa
Sauermann, Raphael Steiner, and Yuval Wigderson, *Disproof of the Odd Hadwiger Conjecture*
(`arXiv:2512.20392`), under standard Lean axioms (`main.tex`
Sections 4.1–4.3).

## Main declarations

* `closedCherryPairs`, `card_closedCherryPairs_le`, `card_closedByCherry_le`
  (`lem:closed by cherries`): upper bound `n ^ 2 / Real.log n` for pairs closed by a cherry.
* `card_respectfulEdgeSet_ge` (`lem:respectful yields many edges`): lower bound
  `ε ^ 4 * n ^ 2 / 6 ≤ (respectfulEdgeSet π P).card`.
* `card_nonBlueCherryEdgeSet_ge`, `edgeSet_ncard_cherryEdgeGraph_eq`,
  `maxDegree_cherryEdgeGraph_respectful_le`, `maxDegree_cherryEdgeGraph_nonBlueCherry_le`,
  `not_isOddConnectedPairing_of_exists_adj_cherryEdgeGraph`: bounds and survival contradiction for
  $\Gamma$.
* `not_hasOddCliqueMinor_of_not_hasOddConnectedPairing`,
  `eventually_ceil_three_sub_ten_eta_bounds`, `chi_ge_of_indepNum_le_two`,
  `not_hasOddCliqueMinor_and_chi_of_alpha_le_two` (`sec:deduce main thm`).
-/

public section

open Filter SimpleGraph

namespace Papers.arxiv_2512_20392

/-! ### 1. Pairs Closed by Cherries (`lem:closed by cherries`) -/

section ClosedByCherries

/-- Finset of non-diagonal unordered pairs `{u, v}` in `V` closed by a cherry of `(H', π)`. -/
noncomputable def closedCherryPairs {V W : Type*} [Fintype V]
    (H' : SimpleGraph W) (π : V → W) : Finset (Sym2 V) :=
  let _ : DecidablePred fun e : Sym2 V ↦
      ¬ e.IsDiag ∧ e ∈ Sym2.fromRel (r := fun u v ↦ closedByCherry H' π u v)
        { symm := fun _ _ h ↦ closedByCherry_symm.mp h } := Classical.decPred _
  Finset.univ.filter fun e : Sym2 V ↦
    ¬ e.IsDiag ∧ e ∈ Sym2.fromRel (r := fun u v ↦ closedByCherry H' π u v)
      { symm := fun _ _ h ↦ closedByCherry_symm.mp h }

lemma closedCherryPairs_def {V W : Type*} [Fintype V]
    (H' : SimpleGraph W) (π : V → W) :
    closedCherryPairs H' π =
      let _ : DecidablePred fun e : Sym2 V ↦
          ¬ e.IsDiag ∧ e ∈ Sym2.fromRel (r := fun u v ↦ closedByCherry H' π u v)
            { symm := fun _ _ h ↦ closedByCherry_symm.mp h } := Classical.decPred _
      Finset.univ.filter fun e : Sym2 V ↦
        ¬ e.IsDiag ∧ e ∈ Sym2.fromRel (r := fun u v ↦ closedByCherry H' π u v)
          { symm := fun _ _ h ↦ closedByCherry_symm.mp h } := by
  rfl

/-- Membership characterization for `closedCherryPairs` on arbitrary `Sym2 V` elements. -/
lemma mem_closedCherryPairs_iff {V W : Type*} [Fintype V]
    {H' : SimpleGraph W} {π : V → W} {e : Sym2 V} :
    e ∈ closedCherryPairs H' π ↔
      ¬ e.IsDiag ∧ e ∈ Sym2.fromRel (r := fun u v ↦ closedByCherry H' π u v)
        { symm := fun _ _ h ↦ closedByCherry_symm.mp h } := by
  classical
  simp [closedCherryPairs_def]

/-- Membership criterion for `closedCherryPairs` on unordered pairs `s(u, v)`. -/
@[grind =]
lemma mem_closedCherryPairs {V W : Type*} [Fintype V]
    {H' : SimpleGraph W} {π : V → W} {u v : V} :
    s(u, v) ∈ closedCherryPairs H' π ↔ u ≠ v ∧ closedByCherry H' π u v := by
  rw [mem_closedCherryPairs_iff, Sym2.mk_isDiag_iff, Sym2.fromRel_prop]

/-- Every pair in `closedCherryPairs` is non-diagonal. -/
lemma not_isDiag_of_mem_closedCherryPairs {V W : Type*} [Fintype V]
    {H' : SimpleGraph W} {π : V → W} {e : Sym2 V} (he : e ∈ closedCherryPairs H' π) :
    ¬ e.IsDiag :=
  (mem_closedCherryPairs_iff.mp he).1

/-- Deterministic cardinality upper bound for `closedCherryPairs` in terms of `H.maxDegree` and
a uniform upper bound `c` on the fibers of `π`. -/
lemma card_closedCherryPairs_le {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W]
    {H H' : SimpleGraph W} [DecidableRel H.Adj] {π : V → W} {c : ℝ}
    (hle : H' ≤ H)
    (hfib : ∀ x : W, ((Finset.univ.filter fun u : V ↦ π u = x).card : ℝ) ≤ c) :
    ((closedCherryPairs H' π).card : ℝ) ≤
      (Fintype.card W : ℝ) * (H.maxDegree : ℝ) ^ 2 * c ^ 2 := by
  classical
  let T : Finset (V × V) :=
    Finset.univ.filter fun uv : V × V ↦ ∃ z : W, H.Adj (π uv.1) z ∧ H.Adj (π uv.2) z
  have hinj : ((closedCherryPairs H' π : Set (Sym2 V))).InjOn Quot.out := fun e₁ _ e₂ _ heq ↦ by
    rw [← Sym2.mk_fst_out_snd_out e₁, ← Sym2.mk_fst_out_snd_out e₂, heq]
  have hmaps : ∀ e ∈ closedCherryPairs H' π, e.out ∈ T := fun e he ↦ by
    have he' : s(e.out.1, e.out.2) ∈ closedCherryPairs H' π := by
      simpa [Sym2.mk_fst_out_snd_out] using he
    obtain ⟨w, hw1, hw2⟩ := (closedByCherry_iff H' π _ _).mp (mem_closedCherryPairs.mp he').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π w, hle hw1, hle hw2⟩
  let fib (x : W) : Finset V := Finset.univ.filter fun u : V ↦ π u = x
  let blk (z : W) : Finset (V × V) :=
    (H.neighborFinset z ×ˢ H.neighborFinset z).biUnion fun xy ↦ fib xy.1 ×ˢ fib xy.2
  let cover : Finset (V × V) := (Finset.univ : Finset W).biUnion blk
  have hTcov : T ⊆ cover := fun ⟨u, v⟩ huv ↦ by
    obtain ⟨z, hz1, hz2⟩ := (Finset.mem_filter.mp huv).2
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨(π u, π v), Finset.mem_product.mpr
        ⟨(H.mem_neighborFinset z _).mpr hz1.symm, (H.mem_neighborFinset z _).mpr hz2.symm⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
  have hST : ((closedCherryPairs H' π).card : ℝ) ≤ (cover.card : ℝ) := by
    exact_mod_cast ((Finset.card_image_of_injOn hinj).symm.trans_le
      (Finset.card_le_card (Finset.image_subset_iff.mpr hmaps))).trans (Finset.card_le_card hTcov)
  have hz_bound : ∀ z : W, ((blk z).card : ℝ) ≤ (H.maxDegree : ℝ) ^ 2 * c ^ 2 := fun z ↦ by
    have hbir : ((blk z).card : ℝ) ≤
        ∑ xy ∈ H.neighborFinset z ×ˢ H.neighborFinset z, ((fib xy.1 ×ˢ fib xy.2).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : (blk z).card ≤ _)
    have hterm : ∀ xy ∈ H.neighborFinset z ×ˢ H.neighborFinset z,
        ((fib xy.1 ×ˢ fib xy.2).card : ℝ) ≤ c ^ 2 := fun xy _ ↦ by
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (hfib xy.1) (hfib xy.2) (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans (hfib xy.1))
    have hsum := (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_product, H.card_neighborFinset_eq_degree, nsmul_eq_mul,
        Nat.cast_mul, ← sq])
    exact hbir.trans (hsum.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast H.degree_le_maxDegree z) 2)
      (sq_nonneg c)))
  have h1r : (cover.card : ℝ) ≤ ∑ z : W, ((blk z).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : cover.card ≤ _)
  exact hST.trans (h1r.trans <| (Finset.sum_le_sum fun z _ ↦ hz_bound z).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)

/-- For sufficiently large `n`, under `(H.maxDegree : ℝ) ≤ 2 * pParam n * mParam n` and the
fiber bound `|π⁻¹(x)| ≤ 2 * n / mParam n`, at most `n ^ 2 / Real.log n` non-diagonal pairs in
`Fin n` are closed by a cherry of `(H', π)` when `H' ≤ H`. -/
theorem card_closedByCherry_le :
    ∀ᶠ n : ℕ in atTop,
      ∀ (H H' : SimpleGraph (Fin (mParam n))) [DecidableRel H.Adj]
        (π : Fin n → Fin (mParam n)),
        H' ≤ H →
        (H.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ) →
        (∀ x : Fin (mParam n),
          ((Finset.univ.filter fun u : Fin n ↦ π u = x).card : ℝ) ≤
            2 * (n : ℝ) / (mParam n : ℝ)) →
        ((closedCherryPairs H' π).card : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_mParam_bounds, eventually_log_mParam_bounds,
    hlog.eventually (eventually_ge_atTop (7 : ℝ))] with n hm hlm hl7
  intro H H' _ π hle hdeg hfib
  have hm3 : 3 ≤ mParam n := hm.2.2.2
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 0 < mParam n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (mParam n : ℝ) := by linarith [hlm.1]
  have hbase := card_closedCherryPairs_le (H := H) (H' := H') (π := π)
    (c := 2 * (n : ℝ) / (mParam n : ℝ)) hle hfib
  rw [Fintype.card_fin] at hbase
  have hprod :
      (mParam n : ℝ) * (H.maxDegree : ℝ) ^ 2 * (2 * (n : ℝ) / (mParam n : ℝ)) ^ 2 ≤
        16 * (n : ℝ) ^ 2 / (Real.log (mParam n : ℝ)) ^ 4 := by
    have hsq_half : ((mParam n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (mParam n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have h12 : (mParam n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    have hl2 : (Real.log (mParam n : ℝ)) ^ 2 ≠ 0 := (pow_pos hlogm_pos 2).ne'
    calc (mParam n : ℝ) * (H.maxDegree : ℝ) ^ 2 * (2 * (n : ℝ) / (mParam n : ℝ)) ^ 2
        ≤ (mParam n : ℝ) * (2 * pParam n * (mParam n : ℝ)) ^ 2 *
            (2 * (n : ℝ) / (mParam n : ℝ)) ^ 2 := by gcongr
      _ = 16 * (n : ℝ) ^ 2 / (Real.log (mParam n : ℝ)) ^ 4 := by
          rw [pParam_def]; field_simp [h12, hl2, hm_pos.ne']; rw [hsq_half]; ring
  have hdiv1 :
      16 * (n : ℝ) ^ 2 / (Real.log (mParam n : ℝ)) ^ 4 ≤
        256 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity) hlm.1 4
    have hlogm_pow : (Real.log (n : ℝ)) ^ 4 / 16 ≤ (Real.log (mParam n : ℝ)) ^ 4 := by
      linarith [show ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ 4 = (Real.log (n : ℝ)) ^ 4 / 16 by ring]
    rw [div_le_div_iff₀ (pow_pos hlogm_pos 4) (pow_pos hlog_pos 4)]
    calc (16 * (n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 4
        = (256 * (n : ℝ) ^ 2) * ((Real.log (n : ℝ)) ^ 4 / 16) := by ring
      _ ≤ (256 * (n : ℝ) ^ 2) * (Real.log (mParam n : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hlogm_pow (by positivity)
  have hdiv2 :
      256 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hlog_pos 4) hlog_pos]
    have hcube : (256 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 :=
      (by norm_num : (256 : ℝ) ≤ 7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hl7 3)
    calc (256 * (n : ℝ) ^ 2) * Real.log (n : ℝ)
        ≤ ((Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2) * Real.log (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 4 := by ring
  exact hbase.trans (hprod.trans (hdiv1.trans hdiv2))

end ClosedByCherries

/-! ### 2. Respectful Maps Yield Many Edges (`lem:respectful yields many edges`) -/

section RespectfulEdges

private lemma card_offDiag_filter_proj_eq_le {V W : Type*} [Fintype V] [DecidableEq W]
    {I P : Finset (V × V)} (hIP : I ⊆ P) (π : V → W) {c : ℝ}
    (proj : V × V → V) (hproj : (P : Set (V × V)).InjOn proj)
    (hfib : ∀ x : W, ((Finset.univ.filter fun u : V ↦ π u = x).card : ℝ) ≤ c) :
    (((I.offDiag.filter fun pq ↦ π (proj pq.1) = π (proj pq.2)).card : ℝ)) ≤
      (I.card : ℝ) * c := by
  classical
  let bad := I.offDiag.filter fun pq ↦ π (proj pq.1) = π (proj pq.2)
  have hinj : (bad : Set ((V × V) × (V × V))).InjOn fun pq ↦ (pq.2, proj pq.1) :=
    fun pq₁ hpq₁ pq₂ hpq₂ heq ↦ Prod.ext
      (hproj (hIP (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq₁).1).1)
        (hIP (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq₂).1).1) (congrArg Prod.snd heq))
      (congrArg Prod.fst heq)
  let tgt := I.biUnion fun q ↦ {q} ×ˢ (Finset.univ.filter fun u : V ↦ π u = π (proj q))
  have hmem : ∀ pq ∈ bad, (pq.2, proj pq.1) ∈ tgt := fun pq hpq ↦ by
    obtain ⟨hoff, hπ⟩ := Finset.mem_filter.mp hpq
    exact Finset.mem_biUnion.mpr ⟨pq.2, (Finset.mem_offDiag.mp hoff).2.1, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩⟩⟩
  have hle : (bad.card : ℝ) ≤ (tgt.card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le
      (Finset.card_le_card (Finset.image_subset_iff.mpr hmem))
  have hbir : (tgt.card : ℝ) ≤
      ∑ q ∈ I, (({q} ×ˢ (Finset.univ.filter fun u : V ↦ π u = π (proj q))).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : tgt.card ≤ _)
  refine hle.trans (hbir.trans ((Finset.sum_le_sum fun q _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])))
  rw [Finset.card_product, Finset.card_singleton, one_mul]; exact hfib (π (proj q))

/-- Deterministic cardinality lower bound for `respectfulEdgeSet π P` given an `ε`-respectful map
`π` on an `s`-pairing `P` with uniform fiber bound `c`. -/
lemma card_respectfulEdgeSet_ge_of_fiber_bound {V W : Type*} [Fintype V] [DecidableEq W]
    {P : Finset (V × V)} {s : ℕ} {π : V → W} {ε c : ℝ}
    (hP : IsPairing P s) (hresp : IsRespectful π P ε)
    (hfib : ∀ x : W, ((Finset.univ.filter fun u : V ↦ π u = x).card : ℝ) ≤ c)
    (hc : 1 + 2 * c ≤ ε * (s : ℝ)) :
    ε * (s : ℝ) * (ε * (s : ℝ) - 1 - 2 * c) / 4 ≤ ((respectfulEdgeSet π P).card : ℝ) := by
  classical
  obtain ⟨I, hIP, hIcard, hIne, hIinj⟩ := (isRespectful_iff π P ε).mp hresp
  have hIs : ε * (s : ℝ) ≤ (I.card : ℝ) := ((isPairing_iff P s).mp hP).1 ▸ hIcard
  let goodPairs := I.offDiag.filter fun pq ↦ π pq.1.1 ≠ π pq.2.1 ∧ π pq.1.2 ≠ π pq.2.2
  let bad1 := I.offDiag.filter fun pq ↦ π pq.1.1 = π pq.2.1
  let bad2 := I.offDiag.filter fun pq ↦ π pq.1.2 = π pq.2.2
  have hpart : I.offDiag ⊆ goodPairs ∪ (bad1 ∪ bad2) := fun pq hpq ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, goodPairs, bad1, bad2]; tauto
  have hbad1_card : (bad1.card : ℝ) ≤ (I.card : ℝ) * c :=
    card_offDiag_filter_proj_eq_le hIP π Prod.fst hP.fst_injOn hfib
  have hbad2_card : (bad2.card : ℝ) ≤ (I.card : ℝ) * c :=
    card_offDiag_filter_proj_eq_le hIP π Prod.snd hP.snd_injOn hfib
  have hgood_ne : ∀ pq ∈ goodPairs, s(π pq.1.1, π pq.2.1) ≠ s(π pq.1.2, π pq.2.2) :=
    fun pq hpq hsym ↦ by
      obtain ⟨hpI, hqI, hpq_ne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1
      rcases Sym2.eq_iff.mp hsym with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact hIne pq.1 hpI ha
      · exact hpq_ne (hIinj hpI hqI (by dsimp; rw [ha, hb, Sym2.eq_swap]))
  let f : goodPairs → Sym2 {e : Sym2 W // ¬ e.IsDiag} := fun pq ↦
    let h := (Finset.mem_filter.mp pq.2).2
    s(⟨s(π pq.1.1.1, π pq.1.2.1), Sym2.mk_isDiag_iff.not.mpr h.1⟩,
      ⟨s(π pq.1.1.2, π pq.1.2.2), Sym2.mk_isDiag_iff.not.mpr h.2⟩)
  have hf_mem : ∀ pq : goodPairs, f pq ∈ respectfulEdgeSet π P := fun pq ↦ by
    obtain ⟨hoff, h1, h2⟩ := Finset.mem_filter.mp pq.2
    obtain ⟨hpI, hqI, _⟩ := Finset.mem_offDiag.mp hoff
    exact mem_respectfulEdgeSet.mpr ⟨pq.1.1, hIP hpI, pq.1.2, hIP hqI, h1, h2,
      hgood_ne pq.1 pq.2, Or.inl ⟨rfl, rfl⟩⟩
  have hfib_le_four : ∀ ef ∈ respectfulEdgeSet π P,
      ((Finset.univ : Finset goodPairs).filter fun pq ↦ f pq = ef).card ≤ 4 := fun ef _ ↦ by
    let e₁ := ef.out.1; let e₂ := ef.out.2
    let x := e₁.1.out.1; let y := e₁.1.out.2; let z := e₂.1.out.1; let w := e₂.1.out.2
    let targets : Finset (Sym2 W × Sym2 W) :=
      {(s(x, z), s(y, w)), (s(x, w), s(y, z)), (s(y, z), s(x, w)), (s(y, w), s(x, z))}
    have htargets_card : targets.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    let g : goodPairs → Sym2 W × Sym2 W := fun pq ↦
      (s(π pq.1.1.1, π pq.1.1.2), s(π pq.1.2.1, π pq.1.2.2))
    let fib := (Finset.univ : Finset goodPairs).filter fun pq ↦ f pq = ef
    have hg_inj : (fib : Set goodPairs).InjOn g := fun pq₁ _ pq₂ _ hgeq ↦
      Subtype.ext (Prod.ext
        (hIinj (Finset.mem_offDiag.mp (Finset.mem_filter.mp pq₁.2).1).1
          (Finset.mem_offDiag.mp (Finset.mem_filter.mp pq₂.2).1).1 (congrArg Prod.fst hgeq))
        (hIinj (Finset.mem_offDiag.mp (Finset.mem_filter.mp pq₁.2).1).2.1
          (Finset.mem_offDiag.mp (Finset.mem_filter.mp pq₂.2).1).2.1 (congrArg Prod.snd hgeq)))
    have hg_mem : ∀ pq ∈ fib, g pq ∈ targets := fun pq hpq ↦ by
      have hfeq : f pq = ef := (Finset.mem_filter.mp hpq).2
      rw [← ef.out_eq, Sym2.eq_iff] at hfeq
      have hpair_cases :
          (s(π pq.1.1.1, π pq.1.2.1) = s(x, y) ∧ s(π pq.1.1.2, π pq.1.2.2) = s(z, w)) ∨
          (s(π pq.1.1.1, π pq.1.2.1) = s(z, w) ∧ s(π pq.1.1.2, π pq.1.2.2) = s(x, y)) := by
        rcases hfeq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨(congrArg Subtype.val ha).trans e₁.1.out_eq.symm,
            (congrArg Subtype.val hb).trans e₂.1.out_eq.symm⟩
        · exact Or.inr ⟨(congrArg Subtype.val ha).trans e₂.1.out_eq.symm,
            (congrArg Subtype.val hb).trans e₁.1.out_eq.symm⟩
      rcases hpair_cases with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rw [Sym2.eq_iff] at hL hR <;>
        (rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hR with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          simp only [g, targets, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
          rw [h1, h2, h3, h4] <;> simp)
    exact (Finset.card_image_of_injOn hg_inj).symm.trans_le
      ((Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)).trans htargets_card)
  have hgood_le_four : (goodPairs.card : ℝ) ≤ 4 * ((respectfulEdgeSet π P).card : ℝ) := by
    have hcard_gp : (Finset.univ : Finset goodPairs).card = goodPairs.card := Fintype.card_coe _
    exact_mod_cast (by
      rw [← hcard_gp, Finset.card_eq_sum_card_fiberwise (f := f) (t := respectfulEdgeSet π P)
        (fun pq _ ↦ hf_mem pq)]
      exact (Finset.sum_le_sum hfib_le_four).trans_eq (by simp [Finset.sum_const, Nat.mul_comm]) :
      goodPairs.card ≤ 4 * (respectfulEdgeSet π P).card)
  have hoff_le :
      (I.offDiag.card : ℝ) ≤ (goodPairs.card : ℝ) + (bad1.card : ℝ) + (bad2.card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hpart).trans
      ((Finset.card_union_le goodPairs _).trans
        (Nat.add_le_add_left (Finset.card_union_le bad1 bad2) _))).trans_eq
      (Nat.add_assoc _ _ _).symm
  have hoff_eq : (I.offDiag.card : ℝ) = (I.card : ℝ) * ((I.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
  have hprod_lb :
      ε * (s : ℝ) * (ε * (s : ℝ) - 1 - 2 * c) ≤ (I.card : ℝ) * ((I.card : ℝ) - 1 - 2 * c) :=
    mul_le_mul hIs (by linarith) (by linarith) (Nat.cast_nonneg _)
  linarith

/-- For fixed `0 < ε`, eventually in `n`, if `P` is an `s`-pairing in `Fin n` with
`ε * n ≤ s`, `π : Fin n → Fin (mParam n)` is `ε`-respectful of `P`, and every fiber of `π` has
size at most `2 * n / mParam n`, then `(respectfulEdgeSet π P).card ≥ ε ^ 4 * n ^ 2 / 6`. -/
theorem card_respectfulEdgeSet_ge {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (s : ℕ) (P : Finset (Fin n × Fin n)) (π : Fin n → Fin (mParam n)),
        IsPairing P s →
        ε * (n : ℝ) ≤ (s : ℝ) →
        IsRespectful π P ε →
        (∀ x : Fin (mParam n),
          ((Finset.univ.filter fun u : Fin n ↦ π u = x).card : ℝ) ≤
            2 * (n : ℝ) / (mParam n : ℝ)) →
        ε ^ 4 * (n : ℝ) ^ 2 / 6 ≤ ((respectfulEdgeSet π P).card : ℝ) := by
  have h8 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 8 / (n : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_log_pow_div_rpow 8 zero_lt_one
  have heps_pos : 0 < ε ^ 2 / 24 := by positivity
  have hN1 : ∀ᶠ n : ℕ in atTop, 6 / ε ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6 / ε ^ 2))
  filter_upwards [eventually_mParam_bounds,
    h8.eventually (eventually_lt_nhds heps_pos), hN1, eventually_ge_atTop 3]
    with n hm hlog8 hN hn3
  intro s P π hP hs hresp hfib
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow_pos : 0 < (Real.log (n : ℝ)) ^ 8 := pow_pos hlog_pos 8
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast one_le_mParam hn3
  have hn_div_m : (n : ℝ) / (mParam n : ℝ) ≤ (Real.log (n : ℝ)) ^ 8 := by
    rw [div_le_iff₀ hm_pos]
    calc (n : ℝ) = (n : ℝ) / (Real.log (n : ℝ)) ^ 8 * (Real.log (n : ℝ)) ^ 8 := by
          field_simp [hlog_pos.ne']
      _ ≤ (mParam n : ℝ) * (Real.log (n : ℝ)) ^ 8 := mul_le_mul_of_nonneg_right hm.1 hpow_pos.le
      _ = (Real.log (n : ℝ)) ^ 8 * (mParam n : ℝ) := mul_comm _ _
  have hlog_bd : 2 * (2 * (n : ℝ) / (mParam n : ℝ)) ≤ (1 / 6 : ℝ) * ε ^ 2 * (n : ℝ) := by
    have hdiv := (div_le_iff₀ hn_pos).mp hlog8.le
    linarith [show 2 * (2 * (n : ℝ) / (mParam n : ℝ)) = 4 * ((n : ℝ) / (mParam n : ℝ)) by ring]
  have h1_bd : (1 : ℝ) ≤ (1 / 6 : ℝ) * ε ^ 2 * (n : ℝ) := by
    have hdiv := (div_le_iff₀ (pow_pos hε0 2)).mp hN; linarith
  have hεs : ε ^ 2 * (n : ℝ) ≤ ε * (s : ℝ) := by nlinarith
  have hhc : 1 + 2 * (2 * (n : ℝ) / (mParam n : ℝ)) ≤ ε * (s : ℝ) := by linarith
  have hbound := card_respectfulEdgeSet_ge_of_fiber_bound hP hresp hfib hhc
  have hprod : (2 / 3 : ℝ) * ε ^ 4 * (n : ℝ) ^ 2 ≤
      ε * (s : ℝ) * (ε * (s : ℝ) - 1 - 2 * (2 * (n : ℝ) / (mParam n : ℝ))) := by
    calc (2 / 3 : ℝ) * ε ^ 4 * (n : ℝ) ^ 2
        = (ε ^ 2 * (n : ℝ)) * ((2 / 3 : ℝ) * ε ^ 2 * (n : ℝ)) := by ring
      _ ≤ (ε * (s : ℝ)) * (ε * (s : ℝ) - 1 - 2 * (2 * (n : ℝ) / (mParam n : ℝ))) :=
          mul_le_mul hεs (by linarith) (by positivity) (by positivity)
  linarith

end RespectfulEdges

/-! ### 3. Edge-Count and Maximum-Degree Bounds on $\Gamma$ -/

section CherryEdgeGraphBounds

/-- Removing edges whose endpoints are closed by a blue cherry deletes at most
`(closedCherryPairs HB' πB).card` edges from `respectfulEdgeSet πR P`. -/
lemma card_nonBlueCherryEdgeSet_ge {V W₁ W₂ : Type*} [Fintype V] [DecidableEq W₁]
    {P : Finset (V × V)} {s : ℕ} (hP : IsPairing P s)
    (πR : V → W₁) (HB' : SimpleGraph W₂) (πB : V → W₂) :
    (respectfulEdgeSet πR P).card ≤
      (nonBlueCherryEdgeSet πR P HB' πB).card + (closedCherryPairs HB' πB).card := by
  classical
  let E := respectfulEdgeSet πR P
  let E' := nonBlueCherryEdgeSet πR P HB' πB
  have hsub : E' ⊆ E := nonBlueCherryEdgeSet_subset_respectfulEdgeSet πR P HB' πB
  have hsdiff : E.card = E'.card + (E \ E').card := by
    have hle : E'.card ≤ E.card := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub]; omega
  rw [hsdiff]; refine Nat.add_le_add_left ?_ _
  have hwit : ∀ ef : ↥(E \ E'), ∃ pq : (V × V) × (V × V),
      pq.1 ∈ P ∧ pq.2 ∈ P ∧ pq.1 ≠ pq.2 ∧
      (closedByCherry HB' πB pq.1.1 pq.2.1 ∨ closedByCherry HB' πB pq.1.2 pq.2.2) ∧
      Sym2.map Subtype.val ef.1 = s(s(πR pq.1.1, πR pq.2.1), s(πR pq.1.2, πR pq.2.2)) := by
    rintro ⟨ef, hef⟩
    obtain ⟨hefE, hefE'⟩ := Finset.mem_sdiff.mp hef
    have hef' : s(ef.out.1, ef.out.2) ∈ E := by simpa [Sym2.mk_fst_out_snd_out] using hefE
    obtain ⟨p, hp, q, hq, h1, h2, hne, hside⟩ := mem_respectfulEdgeSet.mp hef'
    have hcl : closedByCherry HB' πB p.1 q.1 ∨ closedByCherry HB' πB p.2 q.2 := by
      by_contra hnc; rw [not_or] at hnc
      exact hefE' (by simpa [Sym2.mk_fst_out_snd_out] using
        mem_nonBlueCherryEdgeSet.mpr ⟨p, hp, q, hq, h1, h2, hne, hnc.1, hnc.2, hside⟩)
    have hmap : Sym2.map Subtype.val ef = s(s(πR p.1, πR q.1), s(πR p.2, πR q.2)) := by
      rw [← Sym2.mk_fst_out_snd_out ef, Sym2.map_mk]
      rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> simp [hL, hR, Sym2.eq_swap]
    exact ⟨(p, q), hp, hq, fun h ↦ h1 (congrArg (fun x : V × V ↦ πR x.1) h), hcl, hmap⟩
  let φ : ↥(E \ E') → Sym2 V := fun ef ↦
    let pq := Classical.choose (hwit ef)
    if closedByCherry HB' πB pq.1.1 pq.2.1 then s(pq.1.1, pq.2.1) else s(pq.1.2, pq.2.2)
  have hφ_mem : ∀ ef : ↥(E \ E'), φ ef ∈ closedCherryPairs HB' πB := fun ef ↦ by
    dsimp only [φ]
    obtain ⟨hp, hq, hpq, hcl, _⟩ := Classical.choose_spec (hwit ef)
    have hpair := ((isPairing_iff P s).mp hP).2.2 hp hq hpq
    split_ifs with h1
    · exact mem_closedCherryPairs.mpr ⟨hpair.1, h1⟩
    · exact mem_closedCherryPairs.mpr ⟨hpair.2.2.2, hcl.resolve_left h1⟩
  have hφ_inj : Function.Injective φ := fun ef₁ ef₂ heq ↦ by
    let pq₁ := Classical.choose (hwit ef₁); let pq₂ := Classical.choose (hwit ef₂)
    have h1 := Classical.choose_spec (hwit ef₁); have h2 := Classical.choose_spec (hwit ef₂)
    change (if closedByCherry HB' πB pq₁.1.1 pq₁.2.1
        then s(pq₁.1.1, pq₁.2.1) else s(pq₁.1.2, pq₁.2.2)) =
      (if closedByCherry HB' πB pq₂.1.1 pq₂.2.1
        then s(pq₂.1.1, pq₂.2.1) else s(pq₂.1.2, pq₂.2.2)) at heq
    have hdisj := Finset.disjoint_left.mp hP.disjoint_image_fst_snd
    have heq_pairs :
        (pq₁.1 = pq₂.1 ∧ pq₁.2 = pq₂.2) ∨ (pq₁.1 = pq₂.2 ∧ pq₁.2 = pq₂.1) := by
      split_ifs at heq with c1 c2
      · rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨hP.fst_injOn h1.1 h2.1 ha, hP.fst_injOn h1.2.1 h2.2.1 hb⟩
        · exact Or.inr ⟨hP.fst_injOn h1.1 h2.2.1 ha, hP.fst_injOn h1.2.1 h2.1 hb⟩
      · have hm : pq₁.1.1 ∈ s(pq₂.1.2, pq₂.2.2) := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hm with h | h <;> exact False.elim (hdisj
          (Finset.mem_image_of_mem Prod.fst h1.1) (h ▸ Finset.mem_image_of_mem Prod.snd (by
            first | exact h2.1 | exact h2.2.1)))
      · have hm : pq₂.1.1 ∈ s(pq₁.1.2, pq₁.2.2) := heq.symm ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hm with h | h <;> exact False.elim (hdisj
          (Finset.mem_image_of_mem Prod.fst h2.1) (h ▸ Finset.mem_image_of_mem Prod.snd (by
            first | exact h1.1 | exact h1.2.1)))
      · rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨hP.snd_injOn h1.1 h2.1 ha, hP.snd_injOn h1.2.1 h2.2.1 hb⟩
        · exact Or.inr ⟨hP.snd_injOn h1.1 h2.2.1 ha, hP.snd_injOn h1.2.1 h2.1 hb⟩
    have hmap_eq : Sym2.map Subtype.val ef₁.1 = Sym2.map Subtype.val ef₂.1 := by
      rw [h1.2.2.2.2, h2.2.2.2.2]
      rcases heq_pairs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb, Sym2.eq_swap (a := πR pq₂.2.1), Sym2.eq_swap (a := πR pq₂.2.2)]
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective hmap_eq)
  have hle_card : Fintype.card ↥(E \ E') ≤ (closedCherryPairs HB' πB).card :=
    (Fintype.card_le_of_injective (fun ef ↦ ⟨φ ef, hφ_mem ef⟩)
      (fun _ _ h ↦ hφ_inj (congrArg Subtype.val h))).trans_eq (Fintype.card_coe _)
  simpa [Fintype.card_coe] using hle_card

/-- For any finset `E` of non-diagonal pairs of vertices of `{e : Sym2 W // ¬ e.IsDiag}`,
`(cherryEdgeGraph W E).edgeSet.ncard = E.card`. -/
lemma edgeSet_ncard_cherryEdgeGraph_eq {W : Type*}
    {E : Finset (Sym2 {e : Sym2 W // ¬ e.IsDiag})} (hnd : ∀ ef ∈ E, ¬ ef.IsDiag) :
    (cherryEdgeGraph W E).edgeSet.ncard = E.card := by
  rw [cherryEdgeGraph_def, SimpleGraph.edgeSet_fromEdgeSet,
    show (E : Set (Sym2 {e : Sym2 W // ¬ e.IsDiag})) \ Sym2.diagSet = E by
      ext ef; simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet, and_iff_left_iff_imp]
      exact fun hef ↦ hnd ef hef, Set.ncard_coe_finset]

/-- Every pair in `respectfulEdgeSet π P` is non-diagonal. -/
lemma not_isDiag_of_mem_respectfulEdgeSet {V W : Type*} [DecidableEq W]
    {π : V → W} {P : Finset (V × V)} {ef : Sym2 {e : Sym2 W // ¬ e.IsDiag}}
    (hef : ef ∈ respectfulEdgeSet π P) : ¬ ef.IsDiag := by
  induction ef using Sym2.ind with | _ e₁ e₂ =>
  obtain ⟨p, _, q, _, _, _, hne, hside⟩ := mem_respectfulEdgeSet.mp hef
  rw [Sym2.mk_isDiag_iff]; intro heq
  have hval : e₁.1 = e₂.1 := congrArg Subtype.val heq
  rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact hne (hL.symm.trans (hval.trans hR))
  · exact hne (hR.symm.trans (hval.symm.trans hL))

/-- Every pair in `nonBlueCherryEdgeSet π P Hopp' πopp` is non-diagonal. -/
lemma not_isDiag_of_mem_nonBlueCherryEdgeSet {V W W₂ : Type*} [DecidableEq W]
    {π : V → W} {P : Finset (V × V)} {Hopp' : SimpleGraph W₂} {πopp : V → W₂}
    {ef : Sym2 {e : Sym2 W // ¬ e.IsDiag}}
    (hef : ef ∈ nonBlueCherryEdgeSet π P Hopp' πopp) : ¬ ef.IsDiag :=
  not_isDiag_of_mem_respectfulEdgeSet
    (nonBlueCherryEdgeSet_subset_respectfulEdgeSet π P Hopp' πopp hef)

/-- Edge-count identity for `cherryEdgeGraph W (respectfulEdgeSet π P)`. -/
lemma edgeSet_ncard_cherryEdgeGraph_respectful {V W : Type*} [DecidableEq W]
    (π : V → W) (P : Finset (V × V)) :
    (cherryEdgeGraph W (respectfulEdgeSet π P)).edgeSet.ncard = (respectfulEdgeSet π P).card :=
  edgeSet_ncard_cherryEdgeGraph_eq fun _ h ↦ not_isDiag_of_mem_respectfulEdgeSet h

/-- Edge-count identity for `cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)`. -/
lemma edgeSet_ncard_cherryEdgeGraph_nonBlueCherry {V W₁ W₂ : Type*} [DecidableEq W₁]
    (πR : V → W₁) (P : Finset (V × V)) (HB' : SimpleGraph W₂) (πB : V → W₂) :
    (cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)).edgeSet.ncard =
      (nonBlueCherryEdgeSet πR P HB' πB).card :=
  edgeSet_ncard_cherryEdgeGraph_eq fun _ h ↦ not_isDiag_of_mem_nonBlueCherryEdgeSet h

/-- Maximum-degree bound for `cherryEdgeGraph W (respectfulEdgeSet π P)` under a uniform fiber
bound `c` on `π`. -/
lemma maxDegree_cherryEdgeGraph_respectful_le_sq {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W]
    {P : Finset (V × V)} {s : ℕ} (hP : IsPairing P s) (π : V → W) {c : ℝ}
    [DecidableRel (cherryEdgeGraph W (respectfulEdgeSet π P)).Adj]
    (hfib : ∀ x : W, ((Finset.univ.filter fun u : V ↦ π u = x).card : ℝ) ≤ c) :
    ((cherryEdgeGraph W (respectfulEdgeSet π P)).maxDegree : ℝ) ≤ c ^ 2 := by
  classical
  let Γ := cherryEdgeGraph W (respectfulEdgeSet π P)
  cases isEmpty_or_nonempty {e : Sym2 W // ¬ e.IsDiag}
  · simp [sq_nonneg c]
  obtain ⟨e, he_deg⟩ := Γ.exists_maximal_degree_vertex
  rw [he_deg]
  let x := e.1.out.1; let y := e.1.out.2
  let Good (f : {e : Sym2 W // ¬ e.IsDiag}) (uv : V × V) : Prop :=
    π uv.1 = x ∧ π uv.2 = y ∧ ∃ r ∈ P, ∃ t ∈ P,
      (r.1 = uv.1 ∧ t.1 = uv.2 ∧ f.1 = s(π r.2, π t.2)) ∨
      (r.2 = uv.1 ∧ t.2 = uv.2 ∧ f.1 = s(π r.1, π t.1))
  have hex : ∀ f ∈ Γ.neighborFinset e, ∃ uv : V × V, Good f uv := fun f hf ↦ by
    rw [Γ.mem_neighborFinset, cherryEdgeGraph_adj] at hf
    obtain ⟨p, hp, q, hq, _, _, _, hside⟩ := mem_respectfulEdgeSet.mp hf.2
    rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;>
      rcases Sym2.eq_iff.mp (e.1.out_eq.trans hL) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨(p.1, q.1), hx.symm, hy.symm, p, hp, q, hq, Or.inl ⟨rfl, rfl, hR⟩⟩
    · exact ⟨(q.1, p.1), hx.symm, hy.symm, q, hq, p, hp, Or.inl ⟨rfl, rfl, hR.trans Sym2.eq_swap⟩⟩
    · exact ⟨(p.2, q.2), hx.symm, hy.symm, p, hp, q, hq, Or.inr ⟨rfl, rfl, hR⟩⟩
    · exact ⟨(q.2, p.2), hx.symm, hy.symm, q, hq, p, hp, Or.inr ⟨rfl, rfl, hR.trans Sym2.eq_swap⟩⟩
  let φ : Γ.neighborFinset e → V × V := fun f ↦ Classical.choose (hex f.1 f.2)
  have hφ_mem : ∀ f : Γ.neighborFinset e,
      φ f ∈ (Finset.univ.filter fun u : V ↦ π u = x) ×ˢ
        (Finset.univ.filter fun v : V ↦ π v = y) := fun f ↦
    let h := Classical.choose_spec (hex f.1 f.2)
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩
  have hφ_inj : Function.Injective φ := fun f₁ f₂ heq ↦ by
    obtain ⟨_, _, r₁, hr₁, t₁, ht₁, hor₁⟩ := Classical.choose_spec (hex f₁.1 f₁.2)
    obtain ⟨_, _, r₂, hr₂, t₂, ht₂, hor₂⟩ := Classical.choose_spec (hex f₂.1 f₂.2)
    have hfst : (φ f₁).1 = (φ f₂).1 := congrArg Prod.fst heq
    have hsnd : (φ f₁).2 = (φ f₂).2 := congrArg Prod.snd heq
    have hdisj := Finset.disjoint_left.mp hP.disjoint_image_fst_snd
    have hfval : f₁.1.1 = f₂.1.1 := by
      rcases hor₁ with ⟨ha1, hb1, hf1⟩ | ⟨ha1, hb1, hf1⟩ <;>
        rcases hor₂ with ⟨ha2, hb2, hf2⟩ | ⟨ha2, hb2, hf2⟩
      · rw [hf1, hf2, hP.fst_injOn hr₁ hr₂ (ha1.trans (hfst.trans ha2.symm)),
          hP.fst_injOn ht₁ ht₂ (hb1.trans (hsnd.trans hb2.symm))]
      · exact False.elim (hdisj (Finset.mem_image_of_mem Prod.fst hr₁)
          ((ha1.trans (hfst.trans ha2.symm)) ▸ Finset.mem_image_of_mem Prod.snd hr₂))
      · exact False.elim (hdisj (Finset.mem_image_of_mem Prod.fst hr₂)
          ((ha2.trans (hfst.symm.trans ha1.symm)) ▸ Finset.mem_image_of_mem Prod.snd hr₁))
      · rw [hf1, hf2, hP.snd_injOn hr₁ hr₂ (ha1.trans (hfst.trans ha2.symm)),
          hP.snd_injOn ht₁ ht₂ (hb1.trans (hsnd.trans hb2.symm))]
    exact Subtype.ext (Subtype.ext hfval)
  have hcard_r : (Γ.degree e : ℝ) ≤ (((Finset.univ.filter fun u : V ↦ π u = x) ×ˢ
      (Finset.univ.filter fun v : V ↦ π v = y)).card : ℝ) := by
    exact_mod_cast (by
      rw [← Γ.card_neighborFinset_eq_degree, ← Fintype.card_coe (Γ.neighborFinset e)]
      exact (Fintype.card_le_of_injective (fun f ↦ ⟨φ f, hφ_mem f⟩)
        (fun _ _ h ↦ hφ_inj (congrArg Subtype.val h))).trans_eq (Fintype.card_coe _))
  refine hcard_r.trans ?_
  rw [Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (hfib x) (hfib y) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hfib x))

/-- Maximum-degree bound for `cherryEdgeGraph (Fin (mParam n)) (respectfulEdgeSet π P)` under
the fiber bound `|π⁻¹(x)| ≤ 2 * n / mParam n`. -/
lemma maxDegree_cherryEdgeGraph_respectful_le {n s : ℕ}
    {P : Finset (Fin n × Fin n)} (hP : IsPairing P s) (π : Fin n → Fin (mParam n))
    [DecidableRel (cherryEdgeGraph (Fin (mParam n)) (respectfulEdgeSet π P)).Adj]
    (hfib : ∀ x : Fin (mParam n),
      ((Finset.univ.filter fun u : Fin n ↦ π u = x).card : ℝ) ≤
        2 * (n : ℝ) / (mParam n : ℝ)) :
    ((cherryEdgeGraph (Fin (mParam n)) (respectfulEdgeSet π P)).maxDegree : ℝ) ≤
      4 * (n : ℝ) ^ 2 / (mParam n : ℝ) ^ 2 :=
  (maxDegree_cherryEdgeGraph_respectful_le_sq hP π hfib).trans_eq (by ring)

/-- Maximum-degree bound for `cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)` under a
uniform fiber bound `c` on `πR`. -/
lemma maxDegree_cherryEdgeGraph_nonBlueCherry_le_sq {V W₁ W₂ : Type*} [Fintype V]
    [Fintype W₁] [DecidableEq W₁]
    {P : Finset (V × V)} {s : ℕ} (hP : IsPairing P s)
    (πR : V → W₁) (HB' : SimpleGraph W₂) (πB : V → W₂) {c : ℝ}
    [DecidableRel (cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)).Adj]
    (hfib : ∀ x : W₁, ((Finset.univ.filter fun u : V ↦ πR u = x).card : ℝ) ≤ c) :
    ((cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)).maxDegree : ℝ) ≤ c ^ 2 := by
  classical
  let Γ := cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)
  let Γfull := cherryEdgeGraph W₁ (respectfulEdgeSet πR P)
  have hle : Γ ≤ Γfull := fun e f hadj ↦ by
    rw [cherryEdgeGraph_adj] at hadj ⊢
    exact ⟨hadj.1, nonBlueCherryEdgeSet_subset_respectfulEdgeSet πR P HB' πB hadj.2⟩
  have hdeg_le : Γ.maxDegree ≤ Γfull.maxDegree :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun e ↦
      (SimpleGraph.degree_le_of_le hle).trans (Γfull.degree_le_maxDegree e)
  exact (by exact_mod_cast hdeg_le : (Γ.maxDegree : ℝ) ≤ (Γfull.maxDegree : ℝ)).trans
    (maxDegree_cherryEdgeGraph_respectful_le_sq hP πR hfib)

/-- Maximum-degree bound for `cherryEdgeGraph (Fin (mParam n)) (nonBlueCherryEdgeSet πR P HB' πB)`
under the fiber bound `|πR⁻¹(x)| ≤ 2 * n / mParam n`. -/
lemma maxDegree_cherryEdgeGraph_nonBlueCherry_le {n s : ℕ} {W₂ : Type*}
    {P : Finset (Fin n × Fin n)} (hP : IsPairing P s)
    (πR : Fin n → Fin (mParam n)) (HB' : SimpleGraph W₂) (πB : Fin n → W₂)
    [DecidableRel
      (cherryEdgeGraph (Fin (mParam n)) (nonBlueCherryEdgeSet πR P HB' πB)).Adj]
    (hfib : ∀ x : Fin (mParam n),
      ((Finset.univ.filter fun u : Fin n ↦ πR u = x).card : ℝ) ≤
        2 * (n : ℝ) / (mParam n : ℝ)) :
    ((cherryEdgeGraph (Fin (mParam n)) (nonBlueCherryEdgeSet πR P HB' πB)).maxDegree : ℝ) ≤
      4 * (n : ℝ) ^ 2 / (mParam n : ℝ) ^ 2 :=
  (maxDegree_cherryEdgeGraph_nonBlueCherry_le_sq hP πR HB' πB hfib).trans_eq (by ring)

/-- Symmetry of `cleanOverlayGraph` under swapping red and blue graphs/projections. -/
lemma cleanOverlayGraph_comm {V W₁ W₂ : Type*} (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) :
    cleanOverlayGraph HR' HB' πR πB = cleanOverlayGraph HB' HR' πB πR := by
  ext u v; simp only [cleanOverlayGraph_adj]; exact or_comm

/-- Symmetry of `counterexampleGraph` under swapping red and blue graphs/projections. -/
lemma counterexampleGraph_comm {V W₁ W₂ : Type*} (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) :
    counterexampleGraph HR' HB' πR πB = counterexampleGraph HB' HR' πB πR := by
  ext u v; simp only [counterexampleGraph_adj]; rw [cleanOverlayGraph_comm]

/-- If `cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)` has an edge `{e, f}` with both
`e` and `f` belonging to `HR'.edgeSet`, then `P` cannot be an odd connected pairing in
`counterexampleGraph HR' HB' πR πB`. -/
lemma not_isOddConnectedPairing_of_exists_adj_cherryEdgeGraph {V W₁ W₂ : Type*}
    [DecidableEq W₁] {HR' : SimpleGraph W₁} {HB' : SimpleGraph W₂}
    {πR : V → W₁} {πB : V → W₂} {P : Finset (V × V)}
    (hex : ∃ e f : {e : Sym2 W₁ // ¬ e.IsDiag},
      (cherryEdgeGraph W₁ (nonBlueCherryEdgeSet πR P HB' πB)).Adj e f ∧
        e.1 ∈ HR'.edgeSet ∧ f.1 ∈ HR'.edgeSet) :
    ¬ IsOddConnectedPairing (counterexampleGraph HR' HB' πR πB) P := by
  intro hconn
  rw [isOddConnectedPairing_iff] at hconn
  obtain ⟨e, f, hadj, he, hf⟩ := hex
  rw [cherryEdgeGraph_adj] at hadj
  obtain ⟨p, hp, q, hq, hne_pq, _, _, hcb1, hcb2, hside⟩ := mem_nonBlueCherryEdgeSet.mp hadj.2
  have hadj1 : HR'.Adj (πR p.1) (πR q.1) := by
    rcases hside with ⟨hL, _⟩ | ⟨_, hR⟩ <;> [simpa [hL] using he; simpa [hR] using hf]
  have hadj2 : HR'.Adj (πR p.2) (πR q.2) := by
    rcases hside with ⟨_, hR⟩ | ⟨hL, _⟩ <;> [simpa [hR] using hf; simpa [hL] using he]
  rcases hconn hp hq (fun h ↦ hne_pq (by subst h; rfl)) with hg1 | hg2
  · exact (counterexampleGraph_adj.mp hg1).2 (cleanOverlayGraph_adj.mpr (Or.inl ⟨hadj1, hcb1⟩))
  · exact (counterexampleGraph_adj.mp hg2).2 (cleanOverlayGraph_adj.mpr (Or.inl ⟨hadj2, hcb2⟩))

end CherryEdgeGraphBounds

/-! ### 4. Pairing-to-Minor and Main-Theorem Deductions (`sec:deduce main thm`) -/

section PairingToMinor

private lemma isPairing_image_of_disjoint {V ι : Type*} [DecidableEq V] {Q : Finset ι} {s : ℕ}
    (hQ : Q.card = s) {u v : Q → V} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j : Q, u i ≠ v j) :
    IsPairing (Q.attach.image fun i ↦ (u i, v i)) s := by
  have hf_inj : Function.Injective fun i : Q ↦ (u i, v i) := fun _ _ h ↦ hu (congrArg Prod.fst h)
  refine (isPairing_iff _ s).mpr
    ⟨by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, hQ], ?_, ?_⟩
  · intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact huv i i
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := fun h ↦ hpq (congrArg (fun k : Q ↦ (u k, v k)) h)
    exact ⟨hu.ne hij, huv i j, (huv j i).symm, hv.ne hij⟩

/-- Deterministic reduction: if a finite graph `G` on `n ≥ 2` vertices avoids odd connected
pairings of size `⌈η * n / 2⌉₊` (`η > 0`), then `G` avoids odd $K_t$-minors for every
`t ≥ (1 / 3 + η) * n`. -/
theorem not_hasOddCliqueMinor_of_not_hasOddConnectedPairing {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V) {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : (1 / 3 + η) * (Fintype.card V : ℝ) ≤ (t : ℝ))
    (hno : ¬ HasOddConnectedPairing G (Nat.ceil (η * (Fintype.card V : ℝ) / 2))) :
    ¬ G.HasOddCliqueMinor t := by
  classical
  intro hodd
  have ht_le_card : t ≤ Fintype.card V := hodd.le_card
  let n := Fintype.card V
  let s := Nat.ceil (η * (n : ℝ) / 2)
  have hs_le_half : 2 * s ≤ n := by
    have htn : (1 / 3 + η) * (n : ℝ) ≤ (n : ℝ) := ht.trans (by exact_mod_cast ht_le_card)
    have hceil3 : s ≤ Nat.ceil ((n : ℝ) / 3) := Nat.ceil_mono (by nlinarith)
    have hdiv : Nat.ceil ((n : ℝ) / 3) ≤ (n + 2) / 3 := Nat.ceil_le.mpr <| by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (by omega : n ≤ ((n + 2) / 3) * 3)
    omega
  obtain ⟨B, c, hB⟩ := hodd
  let F : Fin t → Finset V := fun i ↦ (B i).toFinset
  have hF_mem : ∀ {i : Fin t} {x : V}, x ∈ F i ↔ x ∈ B i := fun {_ _} ↦ Set.mem_toFinset
  have hF_disj : Pairwise fun i j : Fin t ↦ Disjoint (F i) (F j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun _ hxi hxj ↦
      Set.disjoint_left.mp (hB.disjoint hij) (hF_mem.mp hxi) (hF_mem.mp hxj)
  have hF_ne : ∀ i : Fin t, 1 ≤ (F i).card := fun i ↦
    let ⟨x, hx⟩ := hB.nonempty i; Finset.card_pos.mpr ⟨x, hF_mem.mpr hx⟩
  have hsum_le : ∑ i : Fin t, (F i).card ≤ n := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hF_disj hij)]; exact Finset.card_le_univ _
  let I₁ := Finset.univ.filter fun i : Fin t ↦ (F i).card = 1
  let I₂ := Finset.univ.filter fun i : Fin t ↦ (F i).card = 2
  let I₃ := Finset.univ.filter fun i : Fin t ↦ 3 ≤ (F i).card
  have ht_le_sum : t ≤ I₁.card + I₂.card + I₃.card := by
    have hcov : Finset.univ ⊆ I₁ ∪ (I₂ ∪ I₃) := fun i _ ↦ by
      have := hF_ne i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, I₁, I₂, I₃]
      omega
    have := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le I₁ _).trans (Nat.add_le_add_left (Finset.card_union_le I₂ I₃) _))
    rw [Finset.card_fin] at this; omega
  have h3I₃ : 3 * I₃.card ≤ n := by
    calc 3 * I₃.card = ∑ _i ∈ I₃, 3 := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ i ∈ I₃, (F i).card := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin t, (F i).card := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ n := hsum_le
  have hI₁₂_real : η * (n : ℝ) ≤ (I₁.card : ℝ) + (I₂.card : ℝ) := by
    have h1 : 3 * (I₃.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3I₃
    have h2 : (t : ℝ) ≤ (I₁.card : ℝ) + (I₂.card : ℝ) + (I₃.card : ℝ) := by
      exact_mod_cast ht_le_sum
    linarith
  have hs_le_one_or_two : s ≤ I₁.card ∨ s ≤ I₂.card := by
    by_contra hlt; rw [not_or, not_le, not_le] at hlt
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hs_pos : 1 ≤ s := Nat.ceil_pos.mpr (by positivity)
    have h12 : ((I₁.card + I₂.card : ℕ) : ℝ) ≤ ((2 * (s - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : I₁.card + I₂.card ≤ 2 * (s - 1))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs_pos] at h12; norm_num at h12
    have hs_lt : (s : ℝ) < η * (n : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rcases hs_le_one_or_two with hs1 | hs2
  · obtain ⟨Q, hQI₁, hQcard⟩ := Finset.exists_subset_card_eq hs1
    have hsingle : ∀ i ∈ Q, ∃ u : V, F i = {u} := fun i hi ↦
      Finset.card_eq_one.mp (Finset.mem_filter.mp (hQI₁ hi)).2
    let u : Q → V := fun i ↦ Classical.choose (hsingle i.1 i.2)
    have hu_eq : ∀ i : Q, F i.1 = {u i} := fun i ↦ Classical.choose_spec (hsingle i.1 i.2)
    have hu_mem : ∀ i : Q, u i ∈ B i.1 := fun i ↦
      hF_mem.mp (hu_eq i ▸ Finset.mem_singleton_self _)
    have hu_inj : Function.Injective u := fun i₁ i₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint fun h ↦ hne (Subtype.ext h))
        (hu_mem i₁) (heq ▸ hu_mem i₂)
    let U : Finset V := Q.attach.image u
    have hUc_card : s ≤ Uᶜ.card := by
      have hU : U.card = s := by
        rw [Finset.card_image_of_injective _ hu_inj, Finset.card_attach, hQcard]
      have hsum := Finset.card_add_card_compl U; omega
    obtain ⟨W, hWUc, hWcard⟩ := Finset.exists_subset_card_eq hUc_card
    let eQ : Q ≃ Fin s := Fintype.equivFinOfCardEq (by simp [hQcard])
    let eW : Fin s ≃ W := (Fintype.equivFinOfCardEq (by simp [hWcard])).symm
    let v : Q → V := fun i ↦ (eW (eQ i)).1
    have hv_inj : Function.Injective v := fun _ _ h ↦ eQ.injective (eW.injective (Subtype.ext h))
    have hdisj_UW : ∀ i j : Q, u i ≠ v j := fun i j heq ↦ Finset.mem_compl.mp
      (hWUc (heq ▸ (eW (eQ j)).2)) (Finset.mem_image_of_mem u (Finset.mem_attach _ i))
    refine hno ((hasOddConnectedPairing_iff G s).mpr
      ⟨_, isPairing_image_of_disjoint hQcard hu_inj hv_inj hdisj_UW,
       (isOddConnectedPairing_iff G _).mpr fun p q hp hq hpq ↦ by
         obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
         obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
         obtain ⟨x, hxB, y, hyB, hadjG, _⟩ := hB.exists_adj_mono
           (show (⊤ : SimpleGraph (Fin t)).Adj i.1 j.1 from
             fun h ↦ hpq (congrArg (fun k : Q ↦ (u k, v k)) (Subtype.ext h)))
         have hx : x = u i := Finset.mem_singleton.mp (hu_eq i ▸ hF_mem.mpr hxB)
         have hy : y = u j := Finset.mem_singleton.mp (hu_eq j ▸ hF_mem.mpr hyB)
         exact Or.inl (by simpa [hx, hy] using hadjG)⟩)
  · obtain ⟨Q, hQI₂, hQcard⟩ := Finset.exists_subset_card_eq hs2
    have hcolors : ∀ i ∈ Q, ∃ u v : V, u ∈ B i ∧ v ∈ B i ∧ u ≠ v ∧ F i = {u, v} ∧
        c u = false ∧ c v = true := by
      intro i hi
      obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (hQI₂ hi)).2
      have haB : a ∈ B i := hF_mem.mp (hFab ▸ Finset.mem_insert_self a {b})
      have hbB : b ∈ B i :=
        hF_mem.mp (hFab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      obtain ⟨w⟩ := (hB.cut_connected i).preconnected ⟨a, haB⟩ ⟨b, hbB⟩
      have hadjT : ((G.cutSubgraph c).induce (B i)).Adj ⟨a, haB⟩ w.snd :=
        w.adj_snd (Walk.not_nil_of_ne fun h ↦ hab (congrArg Subtype.val h))
      have hsnd_mem : w.snd.1 ∈ F i := hF_mem.mpr w.snd.2
      rw [hFab, Finset.mem_insert, Finset.mem_singleton] at hsnd_mem
      have hsnd_eq_b : w.snd.1 = b := hsnd_mem.resolve_left fun h ↦ hadjT.ne (Subtype.ext h.symm)
      have hb_col : c a ≠ c b := hsnd_eq_b ▸ hadjT.2
      cases hca : c a <;> cases hcb : c b
      · exact False.elim (hb_col (hca.trans hcb.symm))
      · exact ⟨a, b, haB, hbB, hab, hFab, hca, hcb⟩
      · exact ⟨b, a, hbB, haB, hab.symm, hFab.trans (Finset.pair_comm a b), hcb, hca⟩
      · exact False.elim (hb_col (hca.trans hcb.symm))
    let u : Q → V := fun i ↦ Classical.choose (hcolors i.1 i.2)
    let v : Q → V := fun i ↦ Classical.choose (Classical.choose_spec (hcolors i.1 i.2))
    have huv_spec : ∀ i : Q, u i ∈ B i.1 ∧ v i ∈ B i.1 ∧ u i ≠ v i ∧ F i.1 = {u i, v i} ∧
        c (u i) = false ∧ c (v i) = true :=
      fun i ↦ Classical.choose_spec (Classical.choose_spec (hcolors i.1 i.2))
    have hu_inj : Function.Injective u := fun i₁ i₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint fun h ↦ hne (Subtype.ext h))
        (huv_spec i₁).1 (heq ▸ (huv_spec i₂).1)
    have hv_inj : Function.Injective v := fun i₁ i₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint fun h ↦ hne (Subtype.ext h))
        (huv_spec i₁).2.1 (heq ▸ (huv_spec i₂).2.1)
    have huv_disj : ∀ i j : Q, u i ≠ v j := fun i j heq ↦ by
      by_cases hij : i = j
      · exact (huv_spec i).2.2.1 (hij ▸ heq)
      · exact Set.disjoint_left.mp (hB.disjoint fun h ↦ hij (Subtype.ext h))
          (huv_spec i).1 (heq ▸ (huv_spec j).2.1)
    refine hno ((hasOddConnectedPairing_iff G s).mpr
      ⟨_, isPairing_image_of_disjoint hQcard hu_inj hv_inj huv_disj,
       (isOddConnectedPairing_iff G _).mpr fun p q hp hq hpq ↦ by
         obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
         obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
         obtain ⟨x, hxB, y, hyB, hadjG, heqc⟩ := hB.exists_adj_mono
           (show (⊤ : SimpleGraph (Fin t)).Adj i.1 j.1 from
             fun h ↦ hpq (congrArg (fun k : Q ↦ (u k, v k)) (Subtype.ext h)))
         obtain ⟨_, _, _, hFi, hcu_i, hcv_i⟩ := huv_spec i
         obtain ⟨_, _, _, hFj, hcu_j, hcv_j⟩ := huv_spec j
         have hx_cases : x = u i ∨ x = v i := by
           have := hF_mem.mpr hxB; rwa [hFi, Finset.mem_insert, Finset.mem_singleton] at this
         have hy_cases : y = u j ∨ y = v j := by
           have := hF_mem.mpr hyB; rwa [hFj, Finset.mem_insert, Finset.mem_singleton] at this
         rcases hx_cases with hxu | hxv <;> rcases hy_cases with hyu | hyv
         · exact Or.inl (by simpa [hxu, hyu] using hadjG)
         · exact absurd ((hcu_i.symm.trans (hxu ▸ heqc)).trans (hyv ▸ hcv_j)) Bool.false_ne_true
         · exact absurd ((hcv_i.symm.trans (hxv ▸ heqc)).trans (hyu ▸ hcu_j))
             Bool.false_ne_true.symm
         · exact Or.inr (by simpa [hxv, hyv] using hadjG)⟩)

/-- Asymptotic parameter bounds for choosing `n = ⌈(3 - 10 * η) * t⌉₊` with `η = δ / 5` when
`0 < δ < 1`: `n → ∞`, and eventually `2 ≤ n` and `(1 / 3 + η) * n ≤ t`. -/
lemma eventually_ceil_three_sub_ten_eta_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let η := δ / 5
    Tendsto (fun t : ℕ ↦ Nat.ceil ((3 - 10 * η) * (t : ℝ))) atTop atTop ∧
      ∀ᶠ t : ℕ in atTop,
        let n := Nat.ceil ((3 - 10 * η) * (t : ℝ))
        2 ≤ n ∧ (1 / 3 + η) * (n : ℝ) ≤ (t : ℝ) := by
  intro η
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hc1 : 1 < 3 - 10 * η := by dsimp [η]; linarith
  have htend : Tendsto (fun t : ℕ ↦ Nat.ceil ((3 - 10 * η) * (t : ℝ))) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ by
      exact_mod_cast (by nlinarith [(by exact_mod_cast ht : (b : ℝ) ≤ t)] :
        (b : ℝ) ≤ (3 - 10 * η) * (t : ℝ)).trans (Nat.le_ceil _)⟩
  have hden_pos : 0 < (1 / 3 : ℝ) * η + 10 * η ^ 2 := by positivity
  have ht_large : ∀ᶠ t : ℕ in atTop, (1 / 3 + η) / ((1 / 3 : ℝ) * η + 10 * η ^ 2) ≤ (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((1 / 3 + η) / ((1 / 3 : ℝ) * η + 10 * η ^ 2)))
  refine ⟨htend, ?_⟩
  filter_upwards [htend.eventually (eventually_ge_atTop 2), ht_large] with t hn2 htl
  have hn_lt : (Nat.ceil ((3 - 10 * η) * (t : ℝ)) : ℝ) < (3 - 10 * η) * (t : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul := (div_le_iff₀ hden_pos).mp htl
  exact ⟨hn2, by nlinarith⟩

/-- Chromatic number lower bound for graphs with `G.indepNum ≤ 2` on at least `(3 - 2 * δ) * t`
vertices: `(3 / 2 - δ) * t ≤ G.chromaticNumber.toNat`. -/
lemma chi_ge_of_indepNum_le_two {V : Type*} [Fintype V] {G : SimpleGraph V} {δ : ℝ} {t : ℕ}
    (hα : G.indepNum ≤ 2) (hcard : (3 - 2 * δ) * (t : ℝ) ≤ (Fintype.card V : ℝ)) :
    (3 / 2 - δ) * (t : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hprodr : (Fintype.card V : ℝ) ≤ 2 * (G.chromaticNumber.toNat : ℝ) := by
    exact_mod_cast (SimpleGraph.card_le_indepNum_mul_toNat_chromaticNumber G).trans
      (Nat.mul_le_mul_right _ hα)
  linarith

/-- Deterministic core of `thm:main` from `thm:main alpha=2`: for fixed `0 < δ < 1` and
`η = δ / 5`, for all sufficiently large `t` and `n = ⌈(3 - 10 * η) * t⌉₊`, any graph `G` on
`Fin n` with `G.indepNum ≤ 2` and no odd connected pairing of size `⌈η * n / 2⌉₊` avoids odd
$K_t$-minors and satisfies `(3 / 2 - δ) * t ≤ G.chromaticNumber.toNat`. -/
theorem not_hasOddCliqueMinor_and_chi_of_alpha_le_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ t : ℕ in atTop,
      let η := δ / 5
      let n := Nat.ceil ((3 - 10 * η) * (t : ℝ))
      ∀ G : SimpleGraph (Fin n),
        G.indepNum ≤ 2 →
        ¬ HasOddConnectedPairing G (Nat.ceil (η * (n : ℝ) / 2)) →
        ¬ G.HasOddCliqueMinor t ∧ (3 / 2 - δ) * (t : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hη0 : 0 < δ / 5 := by linarith
  obtain ⟨_, hev⟩ := eventually_ceil_three_sub_ten_eta_bounds hδ0 hδ1
  filter_upwards [hev] with t ⟨hn2, htn⟩
  dsimp only
  intro G hα hno
  refine ⟨?_, ?_⟩
  · have hn2' : 2 ≤ Fintype.card (Fin (Nat.ceil ((3 - 10 * (δ / 5)) * (t : ℝ)))) := by
      rwa [Fintype.card_fin]
    have htn' : (1 / 3 + δ / 5) *
        (Fintype.card (Fin (Nat.ceil ((3 - 10 * (δ / 5)) * (t : ℝ)))) : ℝ) ≤ (t : ℝ) := by
      rwa [Fintype.card_fin]
    have hno' : ¬ HasOddConnectedPairing G (Nat.ceil ((δ / 5) *
        (Fintype.card (Fin (Nat.ceil ((3 - 10 * (δ / 5)) * (t : ℝ)))) : ℝ) / 2)) := by
      rwa [Fintype.card_fin]
    exact not_hasOddCliqueMinor_of_not_hasOddConnectedPairing hn2' hη0 htn' hno'
  · refine chi_ge_of_indepNum_le_two hα ?_
    rw [Fintype.card_fin]
    have hceil := Nat.le_ceil ((3 - 10 * (δ / 5)) * (t : ℝ))
    linarith [show (3 - 2 * δ) * (t : ℝ) = (3 - 10 * (δ / 5)) * (t : ℝ) by ring]

end PairingToMinor

end Papers.arxiv_2512_20392

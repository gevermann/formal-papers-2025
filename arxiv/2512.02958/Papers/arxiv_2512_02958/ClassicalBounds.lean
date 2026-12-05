module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran, "Generalized
   Zykov's Theorem", arXiv:2512.02958 (v3), https://arxiv.org/abs/2512.02958v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02958.MaclaurinMultipartite
public import Papers.arxiv_2512_02958.TransferMethod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Classical Turán and Zykov Theorems, Counterexamples, and Benchmarks

This module formalizes the classical Zykov and Turán clique- and edge-counting theorems together
with their localized derivations, genuine-carrier counterexamples for boundary discrepancies
documented in `Papers/arxiv_2512_02958/README.md` (`## Formalization Notes`), a $K_t$-free
sharpness witness for standalone helper hypotheses, and an intended-domain non-vacuity benchmark
on $K_{2,2,2}$, all proved under standard Lean axioms.

## Main declarations

- **Classical Zykov theorem and localized derivations**:
  `zykovthm_le`, `zykovthm_le_from_kirsch`, `zykovthm_eq_iff_of_le`, `zykovthm_eq_iff`.
- **Classical Turán theorem from Zykov at $t = 2$**:
  `zykov_rhs_two_eq_turan_rhs`, `turan_edgeFinset_le`, `turan_edgeFinset_eq_iff`.
- **Genuine-carrier counterexamples, sharpness witness, and non-vacuity benchmark**:
  `counterexample_cycleGraph_five_three`, `sharpness_cliqueFree_cycleGraph_five_three`,
  `counterexample_bradac_bot_fin_two`, `counterexample_isolated_vertex_increases_rhs`,
  `benchmark_completeEquipartiteGraph_three_two`.

## Source correspondence

- `main.tex:77-83` (`th:Turan`, Theorem 1.1): `turan_edgeFinset_le`, `turan_edgeFinset_eq_iff`.
- `main.tex:86-90` (`zykovthm`, Theorem 1.2): `zykovthm_le`, `zykovthm_eq_iff_of_le`,
  `zykovthm_eq_iff`, `counterexample_cycleGraph_five_three`.
- `main.tex:91-93` (Note 1.3): `zykov_rhs_two_eq_turan_rhs`, `turan_edgeFinset_le`.
- `main.tex:110-115` (`thm:GTuran`, Theorem 1.4): `counterexample_bradac_bot_fin_two`.
- `main.tex:128,148-149` (Kirsch–Nir implies Zykov; `ourtheorem` implies Zykov):
  `zykovthm_le_from_kirsch`, `zykovthm_le`.
- `main.tex:147-149` (Note 2.2): `sharpness_cliqueFree_cycleGraph_five_three`.
- `main.tex:275` (Isolated-vertex remark): `counterexample_isolated_vertex_increases_rhs`.
-/

public section

namespace Papers.arxiv_2512_02958

open Finset

/-! ### 1. Classical Zykov's Theorem and Localized Derivations -/

section ZykovTheorem

private lemma cliqueContainingNum_le_of_cliqueFree {V : Type*} [Finite V] {G : SimpleGraph V}
    {r t : ℕ} (hcf : G.CliqueFree (r + 1)) {T : Finset V} (hT : G.IsNClique t T) :
    cliqueContainingNum G T ≤ r := by
  by_contra! hlt
  obtain ⟨_, s, hs, _⟩ := exists_isNClique_cliqueContainingNum hT
  have hle : r + 1 ≤ s.card := by rw [hs.card_eq]; omega
  obtain ⟨u, hus, huc⟩ := Finset.exists_subset_card_eq hle
  exact hcf u ⟨hs.isClique.subset hus, huc⟩

private lemma zykovthm_eq_of_iso {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r s : ℕ} (hr : 1 ≤ r) (t : ℕ)
    (e : G ≃g SimpleGraph.completeEquipartiteGraph r s) :
    (#(G.cliqueFinset t) : ℝ) = (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : Fintype.card V = r * s := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e.toEquiv
  rw [card_cliqueFinset_eq_of_iso e t, card_cliqueFinset_completeEquipartiteGraph, hcard]
  push_cast
  rw [mul_div_cancel_left₀ (s : ℝ) hr0]

/-- Classical Zykov clique-counting upper bound: in any `(r + 1)`-clique-free finite graph `G`
with `1 ≤ r` and `2 ≤ t`, the number of `t`-cliques is at most `r.choose t * (n / r) ^ t`. -/
theorem zykovthm_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (hr : 1 ≤ r) (ht : 2 ≤ t) (hcf : G.CliqueFree (r + 1)) :
    (#(G.cliqueFinset t) : ℝ) ≤ (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t :=
  zykovthm_le_from_ourtheorem G hr hcf ht

/-- Derivation of Zykov's upper bound from Kirsch and Nir's clique-localized inequality: when `G`
is `(r + 1)`-clique-free and `2 ≤ t`, every `t`-clique `T` has `kirschWeight t r` at most
`kirschWeight t (cliqueContainingNum G T)`, so summing over `G.cliqueFinset t` yields Zykov's
bound. -/
theorem zykovthm_le_from_kirsch {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (hr : 1 ≤ r) (ht : 2 ≤ t) (hcf : G.CliqueFree (r + 1)) :
    (#(G.cliqueFinset t) : ℝ) ≤ (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t := by
  have hrpt : (r : ℝ) ^ t ≠ 0 := pow_ne_zero t (Nat.cast_ne_zero.mpr (by omega))
  have hrhs : (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t =
      (Fintype.card V : ℝ) ^ t * cliqueWeight t r := by
    rw [cliqueWeight_def, div_pow]
    field_simp [hrpt]
  rw [hrhs]
  rcases lt_or_ge r t with hrt | htr
  · have hcf_t : G.CliqueFree t := hcf.mono (by omega)
    rw [SimpleGraph.cliqueFinset_eq_empty_iff.mpr hcf_t, Finset.card_empty, Nat.cast_zero,
      cliqueWeight_eq_zero_of_lt hrt, mul_zero]
  · have hptw : ∀ T ∈ G.cliqueFinset t,
        kirschWeight t r ≤ kirschWeight t (cliqueContainingNum G T) := fun T hT ↦ by
      have hTn := SimpleGraph.mem_cliqueFinset_iff.mp hT
      exact kirschWeight_anti (by omega) (exists_isNClique_cliqueContainingNum hTn).1
        (cliqueContainingNum_le_of_cliqueFree hcf hTn)
    have hsum : (#(G.cliqueFinset t) : ℝ) * kirschWeight t r ≤ (Fintype.card V : ℝ) ^ t := by
      calc (#(G.cliqueFinset t) : ℝ) * kirschWeight t r
          = ∑ _T ∈ G.cliqueFinset t, kirschWeight t r := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ G.cliqueFinset t, kirschWeight t (cliqueContainingNum G T) :=
            Finset.sum_le_sum hptw
        _ ≤ (Fintype.card V : ℝ) ^ t := kirsch_cliqueContainingNum_le G ht
    have hmul := mul_le_mul_of_nonneg_right hsum (cliqueWeight_nonneg t r)
    rwa [mul_assoc, mul_comm (kirschWeight t r) (cliqueWeight t r),
      cliqueWeight_mul_kirschWeight hr htr, mul_one] at hmul

/-- Equality characterization in Zykov's theorem in the non-trivial regime `2 ≤ t ≤ r`: for a
nonempty finite `(r + 1)`-clique-free graph `G`, equality holds if and only if `G` is isomorphic
to a regular complete `r`-partite graph `SimpleGraph.completeEquipartiteGraph r s`. -/
theorem zykovthm_eq_iff_of_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (ht : 2 ≤ t) (htr : t ≤ r)
    (hcf : G.CliqueFree (r + 1)) :
    (#(G.cliqueFinset t) : ℝ) = (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t ↔
      ∃ s : ℕ, Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s) := by
  have hr : 1 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  constructor
  · intro heq
    let n : ℕ := Fintype.card V
    have hn_pos : 0 < n := Fintype.card_pos
    have hrhs_pos : 0 < (r.choose t : ℝ) * ((n : ℝ) / r) ^ t :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos htr))
        (pow_pos (div_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hr_pos)) t)
    have hcl_pos : 0 < #(G.cliqueFinset t) := by
      have hcast : (0 : ℝ) < (#(G.cliqueFinset t) : ℝ) := by rwa [heq]
      exact Nat.cast_pos.mp hcast
    obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp hcl_pos
    have htn : t ≤ n := by
      rw [← (SimpleGraph.mem_cliqueFinset_iff.mp hK₀).card_eq]
      exact Finset.card_le_univ K₀
    have hle1 : (#(G.cliqueFinset t) : ℝ) ≤
        (#((SimpleGraph.turanGraph n r).cliqueFinset t) : ℝ) := by
      exact_mod_cast PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_le_turanGraph
        hcf (by omega) rfl
    have hle2 : (#((SimpleGraph.turanGraph n r).cliqueFinset t) : ℝ) ≤
        (r.choose t : ℝ) * ((n : ℝ) / r) ^ t :=
      PaperLib.SimpleGraph.card_cliqueFinset_turanGraph_le_choose_mul_pow hr_pos t
    have heq_tur_nat : #(G.cliqueFinset t) = #((SimpleGraph.turanGraph n r).cliqueFinset t) := by
      exact_mod_cast (by linarith : (#(G.cliqueFinset t) : ℝ) =
        (#((SimpleGraph.turanGraph n r).cliqueFinset t) : ℝ))
    have heq_mac : (#((SimpleGraph.turanGraph n r).cliqueFinset t) : ℝ) =
        (r.choose t : ℝ) * ((n : ℝ) / r) ^ t := by
      linarith
    obtain ⟨e₁⟩ := (PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_eq_turanGraph_iff
      hcf ht (by omega) htn rfl).mp heq_tur_nat
    let p : Fin n → Fin r := fun v ↦ ⟨v.1 % r, Nat.mod_lt v.1 hr_pos⟩
    have htur_cl : #((SimpleGraph.turanGraph n r).cliqueFinset t) =
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t,
          ∏ i ∈ S, SimpleGraph.fiberCard p i := by
      rw [← SimpleGraph.card_cliqueFinset_comap_top p t]
      congr 1
      ext S
      simp only [p, SimpleGraph.mem_cliqueFinset_iff,
        PaperLib.SimpleGraph.turanGraph_eq_comap_top n r hr_pos]
    have hsum_fib : ∑ i ∈ (Finset.univ : Finset (Fin r)), (SimpleGraph.fiberCard p i : ℝ) =
        (n : ℝ) := by
      exact_mod_cast (SimpleGraph.sum_fiberCard_eq p).trans (Fintype.card_fin n)
    have hmac_eq : ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t,
          ∏ i ∈ S, (SimpleGraph.fiberCard p i : ℝ) =
        ((Finset.univ : Finset (Fin r)).card.choose t : ℝ) *
          ((∑ i ∈ (Finset.univ : Finset (Fin r)), (SimpleGraph.fiberCard p i : ℝ)) /
            (Finset.univ : Finset (Fin r)).card) ^ t := by
      have hcast_cl : (#((SimpleGraph.turanGraph n r).cliqueFinset t) : ℝ) =
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t,
            ∏ i ∈ S, (SimpleGraph.fiberCard p i : ℝ) := by
        exact_mod_cast htur_cl
      rw [← hcast_cl, Finset.card_univ, Fintype.card_fin, hsum_fib]
      exact heq_mac
    have hconst_real := (elemSymm_eq_choose_mul_pow_iff (Finset.univ : Finset (Fin r)) ht
      (by simpa [Finset.card_univ, Fintype.card_fin] using htr)
      (fun i ↦ (SimpleGraph.fiberCard p i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (by rw [hsum_fib]; exact Nat.cast_pos.mpr hn_pos)).mp hmac_eq
    let s : ℕ := SimpleGraph.fiberCard p ⟨0, hr_pos⟩
    have hconst_nat : ∀ i : Fin r, SimpleGraph.fiberCard p i = s := fun i ↦ by
      exact_mod_cast hconst_real i (Finset.mem_univ i) ⟨0, hr_pos⟩ (Finset.mem_univ _)
    have hn_eq : n = r * s := by
      have hsum := (SimpleGraph.sum_fiberCard_eq p).trans (Fintype.card_fin n)
      rw [Finset.sum_congr rfl fun i _ ↦ hconst_nat i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at hsum
      exact hsum.symm
    refine ⟨s, ⟨?_⟩⟩
    have e₂ : SimpleGraph.turanGraph n r ≃g SimpleGraph.turanGraph (r * s) r := by
      rw [hn_eq]
    exact (e₁.trans e₂).trans SimpleGraph.completeEquipartiteGraph.turanGraph.symm
  · rintro ⟨s, ⟨e⟩⟩
    exact zykovthm_eq_of_iso hr t e

/-- Complete equality characterization in Zykov's theorem across all `1 ≤ r` and `2 ≤ t`: for a
nonempty finite `(r + 1)`-clique-free graph `G`, equality holds if and only if either `r < t`
(where both sides vanish) or `G` is isomorphic to `SimpleGraph.completeEquipartiteGraph r s`. -/
theorem zykovthm_eq_iff {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr : 1 ≤ r) (ht : 2 ≤ t)
    (hcf : G.CliqueFree (r + 1)) :
    (#(G.cliqueFinset t) : ℝ) = (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t ↔
      r < t ∨ ∃ s : ℕ, Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s) := by
  constructor
  · intro heq
    rcases lt_or_ge r t with hrt | htr
    · exact Or.inl hrt
    · exact Or.inr ((zykovthm_eq_iff_of_le G ht htr hcf).mp heq)
  · rintro (hrt | ⟨s, ⟨e⟩⟩)
    · have hcf_t : G.CliqueFree t := hcf.mono (by omega)
      rw [SimpleGraph.cliqueFinset_eq_empty_iff.mpr hcf_t, Finset.card_empty, Nat.cast_zero,
        Nat.choose_eq_zero_of_lt hrt, Nat.cast_zero, zero_mul]
    · exact zykovthm_eq_of_iso hr t e

end ZykovTheorem

/-! ### 2. Classical Turán's Theorem from Zykov's Theorem at `t = 2` -/

section TuranTheorem

/-- Algebraic specialization of Zykov's upper bound at `t = 2` to Turán's edge formula for
`1 ≤ r`. -/
theorem zykov_rhs_two_eq_turan_rhs (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (r.choose 2 : ℝ) * ((n : ℝ) / r) ^ 2 = (n : ℝ) ^ 2 * ((r : ℝ) - 1) / (2 * r) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2nat : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' r.even_mul_pred_self.two_dvd]
  have h2r : (2 : ℝ) * (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast h2nat
    simpa [Nat.cast_sub hr] using hcast
  calc (r.choose 2 : ℝ) * ((n : ℝ) / r) ^ 2
      = ((2 : ℝ) * (r.choose 2 : ℝ)) * (n : ℝ) ^ 2 / (2 * (r : ℝ) ^ 2) := by
        rw [div_pow]
        field_simp [hr0]
    _ = ((r : ℝ) * ((r : ℝ) - 1)) * (n : ℝ) ^ 2 / (2 * (r : ℝ) ^ 2) := by rw [h2r]
    _ = (n : ℝ) ^ 2 * ((r : ℝ) - 1) / (2 * r) := by field_simp [hr0]

/-- Classical Turán edge upper bound deduced directly from Zykov's theorem at `t = 2`: in any
`(r + 1)`-clique-free finite graph `G` with `1 ≤ r`, `#G.edgeFinset ≤ n^2 * (r - 1) / (2 * r)`. -/
theorem turan_edgeFinset_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1) / (2 * r) := by
  classical
  rw [SimpleGraph.card_edgeFinset_eq_card_cliqueFinset_two G,
    ← zykov_rhs_two_eq_turan_rhs (Fintype.card V) hr]
  exact zykovthm_le G hr (le_refl 2) hcf

/-- Classical Turán equality characterization: for a nonempty finite `(r + 1)`-clique-free graph
`G` with `1 ≤ r`, `#G.edgeFinset = n^2 * (r - 1) / (2 * r)` holds if and only if `G` is
isomorphic to a regular complete `r`-partite graph `SimpleGraph.completeEquipartiteGraph r s`. -/
theorem turan_edgeFinset_eq_iff {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1) / (2 * r) ↔
      ∃ s : ℕ, Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s) := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hbot : G = ⊥ := SimpleGraph.cliqueFree_two.mp hcf
    rw [SimpleGraph.card_edgeFinset_eq_card_cliqueFinset_two G,
      SimpleGraph.cliqueFinset_eq_empty_iff.mpr hcf, Finset.card_empty]
    simp only [Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_div, true_iff]
    let eV : V ≃ Fin 1 × Fin (Fintype.card V) := Fintype.equivOfCardEq
      (by simp [Fintype.card_prod, Fintype.card_fin])
    refine ⟨Fintype.card V, ⟨⟨eV, ?_⟩⟩⟩
    intro u v
    rw [hbot, SimpleGraph.completeEquipartiteGraph_eq_bot_iff.mpr (Or.inl le_rfl)]
    rfl
  · rw [SimpleGraph.card_edgeFinset_eq_card_cliqueFinset_two G,
      ← zykov_rhs_two_eq_turan_rhs (Fintype.card V) hr]
    exact zykovthm_eq_iff_of_le G (le_refl 2) (by omega) hcf

end TuranTheorem

/-! ### 3. Genuine-Carrier Counterexamples and Non-Vacuity Benchmarks -/

section CounterexamplesAndBenchmarks

private lemma cliqueFree_three_cycleGraph_five : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, hu⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide)
  have hsub : s.erase u ⊆ (SimpleGraph.cycleGraph 5).neighborFinset u := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset]
    exact hs.isClique hu (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm
  have hcard_er : (s.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hs.card_eq]
  have hcard_nb : ((SimpleGraph.cycleGraph 5).neighborFinset u).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact SimpleGraph.cycleGraph_degree_three_le (n := 2)
  have heq : s.erase u = (SimpleGraph.cycleGraph 5).neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [SimpleGraph.cycleGraph_neighborFinset (n := 3)] at heq
  have hm1 : u - 1 ∈ s := Finset.erase_subset u s (by rw [heq]; simp)
  have hp1 : u + 1 ∈ s := Finset.erase_subset u s (by rw [heq]; simp)
  have hne : (u - 1 : Fin 5) ≠ u + 1 := by fin_cases u <;> decide
  have hadj := hs.isClique hm1 hp1 hne
  fin_cases u <;> revert hadj <;> decide

private lemma vertexCliqueNum_cycleGraph_five (v : Fin 5) :
    (SimpleGraph.cycleGraph 5).vertexCliqueNum v = 2 := by
  apply le_antisymm (vertexCliqueNum_le_of_cliqueFree cliqueFree_three_cycleGraph_five v)
  have hadj : (SimpleGraph.cycleGraph 5).Adj v (v + 1) := by
    rw [SimpleGraph.cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left v 1)
  have hcl : (SimpleGraph.cycleGraph 5).IsNClique 2 ({v, v + 1} : Finset (Fin 5)) := by
    refine ⟨?_, Finset.card_pair hadj.ne⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hab rfl).elim
  exact hcl.le_vertexCliqueNum (Finset.mem_insert_self v {v + 1})

private lemma phi_cycleGraph_five_three_eq_zero (x : Convexity.StdSimplex ℝ (Fin 5)) :
    phi (SimpleGraph.cycleGraph 5) 3 x = 0 := by
  have hA : funcA (SimpleGraph.cycleGraph 5) 3 x = 0 := by
    rw [funcA_def]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [vertexCliqueNum_cycleGraph_five v, cliqueWeight_eq_zero_of_lt (by decide : 2 < 3),
      mul_zero]
  have hB : funcB (SimpleGraph.cycleGraph 5) 3 x = 0 := by
    rw [funcB_def, SimpleGraph.cliqueFinset_eq_empty_iff.mpr cliqueFree_three_cycleGraph_five,
      Finset.sum_empty]
  rw [phi_def, hA, hB, sub_self]

private lemma isMinOn_phi_cycleGraph_five_three (x : Convexity.StdSimplex ℝ (Fin 5)) :
    IsMinOn (phi (SimpleGraph.cycleGraph 5) 3) Set.univ x :=
  isMinOn_iff.mpr fun y _ ↦ by
    rw [phi_cycleGraph_five_three_eq_zero x, phi_cycleGraph_five_three_eq_zero y]

private noncomputable def edgeSimplexZeroOne : Convexity.StdSimplex ℝ (Fin 5) where
  weights := Finsupp.single 0 (1 / 2 : ℝ) + Finsupp.single 1 (1 / 2 : ℝ)
  nonneg v := by
    change 0 ≤ Finsupp.single 0 (1 / 2 : ℝ) v + Finsupp.single 1 (1 / 2 : ℝ) v
    fin_cases v <;> simp
  total := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index (by norm_num), Finsupp.sum_single_index (by norm_num)]
    norm_num

private noncomputable def vertexSimplexZero : Convexity.StdSimplex ℝ (Fin 5) where
  weights := Finsupp.single 0 (1 : ℝ)
  nonneg v := by
    change 0 ≤ Finsupp.single 0 (1 : ℝ) v
    fin_cases v <;> simp
  total := by
    rw [Finsupp.sum_single_index rfl]

/-- Genuine-carrier counterexample on the connected `2`-regular pentagon
`SimpleGraph.cycleGraph 5` for the unguarded equality assertion in Theorem 1.2
(`zykovthm`, `main.tex:86-90`) in the regime `r = 2 < t = 3`: `cycleGraph 5` is connected,
`2`-regular, and `K₃`-free, and attains equality `0 = 0` in Zykov's bound at `r = 2, t = 3`, yet
is not complete multipartite, not regular complete multipartite, and not isomorphic to
`SimpleGraph.completeEquipartiteGraph 2 s` for any `s`. -/
theorem counterexample_cycleGraph_five_three :
    (SimpleGraph.cycleGraph 5).Connected ∧
      (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 ∧
      (SimpleGraph.cycleGraph 5).CliqueFree 3 ∧
      (#((SimpleGraph.cycleGraph 5).cliqueFinset 3) : ℝ) =
        ((2 : ℕ).choose 3 : ℝ) * ((Fintype.card (Fin 5) : ℝ) / 2) ^ 3 ∧
      (¬ ∃ s : ℕ,
        Nonempty (SimpleGraph.cycleGraph 5 ≃g SimpleGraph.completeEquipartiteGraph 2 s)) ∧
      ¬ (SimpleGraph.cycleGraph 5).IsCompleteMultipartite ∧
      ¬ IsRegularCompleteMultipartite (SimpleGraph.cycleGraph 5) := by
  have hnot_mp : ¬ (SimpleGraph.cycleGraph 5).IsCompleteMultipartite :=
    SimpleGraph.not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mpr
      ⟨0, 2, 3, ⟨by decide, by decide, by decide⟩⟩
  have hnot_reg : ¬ IsRegularCompleteMultipartite (SimpleGraph.cycleGraph 5) :=
    fun h ↦ hnot_mp ((isRegularCompleteMultipartite_iff _).mp h).1
  have hnot_iso : ¬ ∃ s : ℕ,
      Nonempty (SimpleGraph.cycleGraph 5 ≃g SimpleGraph.completeEquipartiteGraph 2 s) :=
    fun ⟨s, ⟨e⟩⟩ ↦ hnot_reg
      ((isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph _).mpr ⟨2, s, ⟨e⟩⟩)
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 4),
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 2),
    cliqueFree_three_cycleGraph_five, ?_, hnot_iso, hnot_mp, hnot_reg⟩
  rw [SimpleGraph.cliqueFinset_eq_empty_iff.mpr cliqueFree_three_cycleGraph_five,
    Finset.card_empty, Nat.cast_zero, Nat.choose_eq_zero_of_lt (by decide : 2 < 3),
    Nat.cast_zero, zero_mul]

/-- Sharpness witness on `SimpleGraph.cycleGraph 5` at `t = 3` illustrating Note 2.2
(`main.tex:147-149`, the `K_t`-free regime where both sides of Theorem 2.1 vanish and its
`K_t`-containing assumption `¬ G.CliqueFree t` is inactive) and showing that the hypotheses
`¬ G.CliqueFree t` and `∀ v ∈ support, t ≤ G.vertexCliqueNum v` in the standalone helper lemmas
`ourtheorem_eq_iff_of_not_cliqueFree`, `ec1_and_ec2_of_isMinOn_of_isClique`,
`minimalSupport_of_isMinOn_of_isClique`, and `isCompleteMultipartite_induce_support_of_isMinOn`
(`ExtremalGraphs.lean`) are essential in the `K_t`-free regime. Under `¬ G.CliqueFree t` and
equality in Theorem 2.1, `vertexCliqueNum_ge_t_of_ourtheorem_eq` yields `t ≤ G.vertexCliqueNum v`
everywhere, so equality condition `(3)` (`ec2`), Lemma 2.2 (`auxlemma`), and Lemma 2.3
(`mainlemma2`) all hold as stated in `main.tex`. -/
theorem sharpness_cliqueFree_cycleGraph_five_three :
    (SimpleGraph.cycleGraph 5).CliqueFree 3 ∧
      (∀ v : Fin 5, (SimpleGraph.cycleGraph 5).vertexCliqueNum v = 2) ∧
      (#((SimpleGraph.cycleGraph 5).cliqueFinset 3) : ℝ) =
        (Fintype.card (Fin 5) : ℝ) ^ (3 - 1) *
          ∑ v : Fin 5, cliqueWeight 3 ((SimpleGraph.cycleGraph 5).vertexCliqueNum v) ∧
      ¬ IsRegularCompleteMultipartite (SimpleGraph.cycleGraph 5) ∧
      (∃ z z' : Convexity.StdSimplex ℝ (Fin 5),
        IsMinOn (phi (SimpleGraph.cycleGraph 5) 3) Set.univ z ∧
          (SimpleGraph.cycleGraph 5).IsClique (z.weights.support : Set (Fin 5)) ∧
          IsMinOn (phi (SimpleGraph.cycleGraph 5) 3) Set.univ z' ∧
          z'.weights.support ⊂ z.weights.support) ∧
      (∃ z : Convexity.StdSimplex ℝ (Fin 5),
        IsMinOn (phi (SimpleGraph.cycleGraph 5) 3) Set.univ z ∧
          (∀ y : Convexity.StdSimplex ℝ (Fin 5),
            IsMinOn (phi (SimpleGraph.cycleGraph 5) 3) Set.univ y →
            z.weights.support.card ≤ y.weights.support.card) ∧
          z.weights.support.card = 1 ∧
          0 ∈ z.weights.support ∧
          (SimpleGraph.cycleGraph 5).vertexCliqueNum 0 ≠ z.weights.support.card) ∧
      (IsMinOn (phi (SimpleGraph.cycleGraph 5) 3) Set.univ
          (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 5)) ∧
        (Convexity.StdSimplex.barycenter :
          Convexity.StdSimplex ℝ (Fin 5)).weights.support = Finset.univ ∧
        ¬ ((SimpleGraph.cycleGraph 5).induce
          ((Convexity.StdSimplex.barycenter :
            Convexity.StdSimplex ℝ (Fin 5)).weights.support :
              Set (Fin 5))).IsCompleteMultipartite) := by
  have hnot_mp : ¬ (SimpleGraph.cycleGraph 5).IsCompleteMultipartite :=
    SimpleGraph.not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mpr
      ⟨0, 2, 3, ⟨by decide, by decide, by decide⟩⟩
  have hnot_reg : ¬ IsRegularCompleteMultipartite (SimpleGraph.cycleGraph 5) :=
    fun h ↦ hnot_mp ((isRegularCompleteMultipartite_iff _).mp h).1
  have hsupp_edge : edgeSimplexZeroOne.weights.support = ({0, 1} : Finset (Fin 5)) := by
    ext v
    rw [Finsupp.mem_support_iff]
    change (Finsupp.single 0 (1 / 2 : ℝ) v + Finsupp.single 1 (1 / 2 : ℝ) v) ≠ 0 ↔ _
    fin_cases v <;> simp
  have hsupp_vert : vertexSimplexZero.weights.support = ({0} : Finset (Fin 5)) := by
    ext v
    rw [Finsupp.mem_support_iff]
    change Finsupp.single 0 (1 : ℝ) v ≠ 0 ↔ _
    fin_cases v <;> simp
  have hbary_supp :
      (Convexity.StdSimplex.barycenter :
        Convexity.StdSimplex ℝ (Fin 5)).weights.support = Finset.univ := by
    ext v
    simp [Finsupp.mem_support_iff, Convexity.StdSimplex.weights_barycenter_apply]
  refine ⟨cliqueFree_three_cycleGraph_five, vertexCliqueNum_cycleGraph_five, ?_, hnot_reg,
    ?_, ?_, ?_⟩
  · rw [SimpleGraph.cliqueFinset_eq_empty_iff.mpr cliqueFree_three_cycleGraph_five,
      Finset.card_empty, Nat.cast_zero, Finset.sum_eq_zero fun v _ ↦ by
        rw [vertexCliqueNum_cycleGraph_five v, cliqueWeight_eq_zero_of_lt (by decide : 2 < 3)],
      mul_zero]
  · refine ⟨edgeSimplexZeroOne, vertexSimplexZero,
      isMinOn_phi_cycleGraph_five_three edgeSimplexZeroOne, ?_,
      isMinOn_phi_cycleGraph_five_three vertexSimplexZero, ?_⟩
    · rw [hsupp_edge]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · decide
      · decide
      · exact (hab rfl).elim
    · rw [hsupp_vert, hsupp_edge]
      decide
  · refine ⟨vertexSimplexZero, isMinOn_phi_cycleGraph_five_three vertexSimplexZero,
      fun y _ ↦ ?_, by rw [hsupp_vert, Finset.card_singleton],
      by rw [hsupp_vert]; simp, ?_⟩
    · rw [hsupp_vert, Finset.card_singleton]
      exact y.support_weights_nonempty.card_pos
    · rw [hsupp_vert, Finset.card_singleton, vertexCliqueNum_cycleGraph_five 0]
      decide
  · refine ⟨isMinOn_phi_cycleGraph_five_three _, hbary_supp, ?_⟩
    rw [hbary_supp, Finset.coe_univ]
    exact SimpleGraph.not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mpr
      ⟨⟨0, trivial⟩, ⟨2, trivial⟩, ⟨3, trivial⟩, ⟨by decide, by decide, by decide⟩⟩

/-- Genuine-carrier counterexample on `(⊥ : SimpleGraph (Fin 2))` for the edgeless `1`-partite
boundary of Theorem 1.4 (`thm:GTuran`, `main.tex:110-115`): `⊥` on `Fin 2` is `0`-regular
complete `1`-partite, yet its localized edge-weight sum is `0 ≠ 2 = 2^2 / 2`. -/
theorem counterexample_bradac_bot_fin_two :
    IsRegularCompleteMultipartite (⊥ : SimpleGraph (Fin 2)) ∧
      ∑ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeFinset,
        edgeCliqueWeight ((⊥ : SimpleGraph (Fin 2)).edgeCliqueNum e) = 0 ∧
      ∑ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeFinset,
        edgeCliqueWeight ((⊥ : SimpleGraph (Fin 2)).edgeCliqueNum e) ≠
          (Fintype.card (Fin 2) : ℝ) ^ 2 / 2 := by
  have hreg : IsRegularCompleteMultipartite (⊥ : SimpleGraph (Fin 2)) := by
    rw [isRegularCompleteMultipartite_iff]
    exact ⟨SimpleGraph.IsCompleteMultipartite.bot, 0, fun v ↦ by simp⟩
  refine ⟨hreg, by simp, ?_⟩
  simp only [SimpleGraph.edgeFinset_bot, Finset.sum_empty, Fintype.card_fin]
  norm_num

/-- Genuine-carrier counterexample at `t = 2` refuting the isolated-vertex reduction remark in
Section 2.1.2 (`main.tex:275`): adding an isolated vertex leaves `#G.cliqueFinset 2` (`= 1`) and
`∑ v, cliqueWeight 2 (G.vertexCliqueNum v)` (`= 1 / 2`) unchanged, yet strictly increases the
factor `n^(2 - 1)` on the right-hand side from `2 * (1 / 2) = 1` on `K₂` (`⊤` on `Fin 2`) to
`3 * (1 / 2) = 3 / 2 > 1` on `K₂ ⊔ K₁` (`Fin 3` with single edge `{0, 1}` and isolated vertex
`2`). -/
theorem counterexample_isolated_vertex_increases_rhs :
    let G : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1
    G.neighborSet 2 = ∅ ∧
      #G.edgeFinset = 1 ∧
      (#(G.cliqueFinset 2) : ℝ) = 1 ∧
      (Fintype.card (Fin 3) : ℝ) ^ (2 - 1) *
        ∑ v : Fin 3, cliqueWeight 2 (G.vertexCliqueNum v) = 3 / 2 ∧
      (#(G.cliqueFinset 2) : ℝ) <
        (Fintype.card (Fin 3) : ℝ) ^ (2 - 1) *
          ∑ v : Fin 3, cliqueWeight 2 (G.vertexCliqueNum v) ∧
      (#((⊤ : SimpleGraph (Fin 2)).cliqueFinset 2) : ℝ) = 1 ∧
      (Fintype.card (Fin 2) : ℝ) ^ (2 - 1) *
        ∑ v : Fin 2, cliqueWeight 2 ((⊤ : SimpleGraph (Fin 2)).vertexCliqueNum v) = 1 := by
  intro G
  have hiso : G.neighborSet 2 = ∅ := by
    ext w
    simp only [G, SimpleGraph.mem_neighborSet, SimpleGraph.edge_adj, Set.mem_empty_iff_false,
      iff_false]
    fin_cases w <;> decide
  have hedge : G.edgeFinset = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    fin_cases u <;> fin_cases v <;> simp [G]
  have hcard_e : #G.edgeFinset = 1 := by rw [hedge, Finset.card_singleton]
  have hcard_c2 : #(G.cliqueFinset 2) = 1 := by
    rw [← SimpleGraph.card_edgeFinset_eq_card_cliqueFinset_two G]
    convert hcard_e
  have hcf3 : G.CliqueFree 3 := by
    intro K hK
    have hsub : K ⊆ Finset.univ := Finset.subset_univ K
    have hcard_u : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    have hKeq : K = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hK.card_eq, hcard_u])
    have hadj : G.Adj 0 2 := hK.isClique (by rw [hKeq]; simp) (by rw [hKeq]; simp) (by decide)
    revert hadj
    simp [G, SimpleGraph.edge_adj]
  have hcl01 : G.IsNClique 2 ({0, 1} : Finset (Fin 3)) := by
    refine ⟨?_, by decide⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · simp [G, SimpleGraph.edge_adj]
    · simp [G, SimpleGraph.edge_adj]
    · exact (hab rfl).elim
  have hc0 : G.vertexCliqueNum 0 = 2 :=
    le_antisymm (vertexCliqueNum_le_of_cliqueFree hcf3 0)
      (hcl01.le_vertexCliqueNum (by simp))
  have hc1 : G.vertexCliqueNum 1 = 2 :=
    le_antisymm (vertexCliqueNum_le_of_cliqueFree hcf3 1)
      (hcl01.le_vertexCliqueNum (by simp))
  have hc2 : G.vertexCliqueNum 2 = 1 := (vertexCliqueNum_eq_one_iff G 2).mpr hiso
  have hrhs : (Fintype.card (Fin 3) : ℝ) ^ (2 - 1) *
      ∑ v : Fin 3, cliqueWeight 2 (G.vertexCliqueNum v) = 3 / 2 := by
    simp only [Fintype.card_fin, Fin.sum_univ_three, hc0, hc1, hc2, cliqueWeight_def]
    norm_num
  have htop_cl : #((⊤ : SimpleGraph (Fin 2)).cliqueFinset 2) = 1 := by
    rw [← SimpleGraph.card_edgeFinset_eq_card_cliqueFinset_two (⊤ : SimpleGraph (Fin 2))]
    decide
  have htop_reg : IsRegularCompleteMultipartite (⊤ : SimpleGraph (Fin 2)) := by
    rw [isRegularCompleteMultipartite_iff]
    exact ⟨SimpleGraph.IsCompleteMultipartite.top, 1, fun v ↦ by simp⟩
  have htop_rhs : (Fintype.card (Fin 2) : ℝ) ^ (2 - 1) *
      ∑ v : Fin 2, cliqueWeight 2 ((⊤ : SimpleGraph (Fin 2)).vertexCliqueNum v) = 1 := by
    rw [← ourtheorem_eq_of_isRegularCompleteMultipartite (⊤ : SimpleGraph (Fin 2)) (by decide)
      htop_reg]
    exact_mod_cast htop_cl
  refine ⟨hiso, hcard_e, by exact_mod_cast hcard_c2, hrhs, ?_,
    by exact_mod_cast htop_cl, htop_rhs⟩
  rw [show (#(G.cliqueFinset 2) : ℝ) = 1 from by exact_mod_cast hcard_c2, hrhs]
  norm_num

/-- Intended-domain non-vacuity benchmark on the balanced complete tripartite octahedron graph
`K_{2,2,2} = SimpleGraph.completeEquipartiteGraph 3 2`: jointly inhabits `¬ CliqueFree 3`,
`CliqueFree 4`, `IsRegularCompleteMultipartite`, positive triangle count (`8`), and positive
extremal equality across the vertex-localized Zykov bound (`8 = 8`), classical Zykov bound
(`8 = 8`), Kirsch–Nir clique-localized bound (`216 = 216`), Bradač edge-localized bound
(`18 = 18`), and classical Turán edge bound (`12 = 12`). -/
theorem benchmark_completeEquipartiteGraph_three_two :
    let G := SimpleGraph.completeEquipartiteGraph 3 2
    ¬ G.CliqueFree 3 ∧
      G.CliqueFree 4 ∧
      IsRegularCompleteMultipartite G ∧
      #(G.cliqueFinset 3) = 8 ∧
      (#(G.cliqueFinset 3) : ℝ) =
        (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ (3 - 1) *
          ∑ v : Fin 3 × Fin 2, cliqueWeight 3 (G.vertexCliqueNum v) ∧
      (#(G.cliqueFinset 3) : ℝ) =
        ((3 : ℕ).choose 3 : ℝ) * ((Fintype.card (Fin 3 × Fin 2) : ℝ) / 3) ^ 3 ∧
      ∑ T ∈ G.cliqueFinset 3, kirschWeight 3 (cliqueContainingNum G T) =
        (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 3 ∧
      ∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) =
        (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 2 / 2 ∧
      (#G.edgeFinset : ℝ) =
        (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 2 * ((3 : ℝ) - 1) / (2 * 3) := by
  intro G
  have hcl3 : #(G.cliqueFinset 3) = 8 := by
    simpa [G] using card_cliqueFinset_completeEquipartiteGraph 3 2 3
  have hcl4 : #(G.cliqueFinset 4) = 0 := by
    simpa [G] using card_cliqueFinset_completeEquipartiteGraph 3 2 4
  have hnot_cf3 : ¬ G.CliqueFree 3 := by
    rw [← SimpleGraph.cliqueFinset_eq_empty_iff]
    intro hemp
    rw [hemp] at hcl3
    simp at hcl3
  have hcf4 : G.CliqueFree 4 :=
    SimpleGraph.cliqueFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcl4)
  have hreg : IsRegularCompleteMultipartite G :=
    (isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph G).mpr
      ⟨3, 2, ⟨SimpleGraph.Iso.refl⟩⟩
  have hour : (#(G.cliqueFinset 3) : ℝ) =
      (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ (3 - 1) *
        ∑ v : Fin 3 × Fin 2, cliqueWeight 3 (G.vertexCliqueNum v) :=
    ourtheorem_eq_of_isRegularCompleteMultipartite G (by decide) hreg
  have hzyk : (#(G.cliqueFinset 3) : ℝ) =
      ((3 : ℕ).choose 3 : ℝ) * ((Fintype.card (Fin 3 × Fin 2) : ℝ) / 3) ^ 3 :=
    (zykovthm_eq_iff_of_le G (by decide) (by decide) hcf4).mpr ⟨2, ⟨SimpleGraph.Iso.refl⟩⟩
  have hkirsch : ∑ T ∈ G.cliqueFinset 3, kirschWeight 3 (cliqueContainingNum G T) =
      (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 3 := by
    have hcongr : ∀ T ∈ G.cliqueFinset 3,
        kirschWeight 3 (cliqueContainingNum G T) = kirschWeight 3 3 := fun T hT ↦ by
      rw [cliqueContainingNum_completeEquipartiteGraph 3 (by decide : 0 < 2) hT]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcl3, kirschWeight_def]
    simp [Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hbradac : ∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) =
      (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 2 / 2 := by
    have hcongr : ∀ e ∈ G.edgeFinset,
        edgeCliqueWeight (G.edgeCliqueNum e) = edgeCliqueWeight 3 := fun e he ↦ by
      rw [edgeCliqueNum_completeEquipartiteGraph 3 2 (SimpleGraph.mem_edgeFinset.mp he)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      SimpleGraph.card_edgeFinset_completeEquipartiteGraph, edgeCliqueWeight_def]
    simp [Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hturan : (#G.edgeFinset : ℝ) =
      (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 2 * ((3 : ℝ) - 1) / (2 * 3) :=
    (turan_edgeFinset_eq_iff G (by decide) hcf4).mpr ⟨2, ⟨SimpleGraph.Iso.refl⟩⟩
  exact ⟨hnot_cf3, hcf4, hreg, hcl3, hour, hzyk, hkirsch, hbradac, hturan⟩

end CounterexamplesAndBenchmarks

end Papers.arxiv_2512_02958

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walner Mendonça, Meysam Miralaei,
   Guilherme O. Mota, "Graphs with asymmetric Ramsey properties", arXiv:2511.02963v1,
   https://arxiv.org/abs/2511.02963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_02963/README.md.
-/

public import Papers.arxiv_2511_02963.ConformalDefs
public import Papers.arxiv_2511_02963.Containers
public import Papers.arxiv_2511_02963.RandomModel
public import Papers.arxiv_2511_02963.Supersaturation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ramsey Properties of Dense Subhypergraphs of $\mathcal{H}_s(n, p)$

This module formalizes Section 2.2 of Walner Mendonça, Meysam Miralaei,
and Guilherme O. Mota, *"Graphs with asymmetric Ramsey properties"*, `arXiv:2511.02963v1`
(`https://arxiv.org/abs/2511.02963v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_02963.exists_container_witness_of_not_isEdgeRamsey₂` (Claim 2.5)
- `Papers.arxiv_2511_02963.disjoint_cliqueFinset_compl_filter_spanning`
- `Papers.arxiv_2511_02963.binomialRandom_real_container_witness_le`
- `Papers.arxiv_2511_02963.isEdgeRamsey₂_primalGraph_of_nonempty`
- `Papers.arxiv_2511_02963.tendsto_denseRamsey_sharp` (Theorem 2.4, sharp `k ≥ 3` form)
- `Papers.arxiv_2511_02963.tendsto_denseRamsey` (Theorem 2.4, exact `k ≥ 4` form)
- `Papers.arxiv_2511_02963.exists_counterexample_denseRamsey_three` (`k = 3`, `p = C n^{-s}`)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.02963v1`, Section 2.2,
lines 385–528).

## Formalization Notes

Theorem 2.4 in `arXiv:2511.02963v1` omits `p n * n ^ s → ∞` when `k = 3`
(`m₂(K_2) = 1 / 2`, threshold `C n ^ (-s)`). `exists_counterexample_denseRamsey_three` establishes
the counterexample at `p n = min 1 (C * n ^ (-s))`, while `tendsto_denseRamsey_sharp` and
`tendsto_denseRamsey` prove the sharp repaired statements.
-/

public section

namespace Papers.arxiv_2511_02963

open SimpleGraph TauCeti TauCeti.UniformHypergraph MeasureTheory ProbabilityTheory Finset
open scoped Finset SimpleGraph ProbabilityTheory unitInterval

/-! ### 1. Container Witness Reduction (Claim 2.5) and Per-Container Bound -/

private lemma top_isContained_labelGraph_zero_of_disjoint {s : ℕ} {V : Type*}
    {H : UniformHypergraph s V} {L : H.toHypergraph.primalGraph.EdgeLabeling (Fin 2)}
    {A : Finset V} (hA : A ∈ H.edges)
    (hno : ∀ u ∈ A, ∀ v ∈ A, ¬ (L.labelGraph 1).Adj u v) :
    (⊤ : SimpleGraph (Fin s)) ⊑ L.labelGraph 0 := by
  have hAcl := isNClique_primalGraph_of_mem_edges hA
  let eA : Fin s ≃ A :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hAcl.card_eq)).symm
  let f : Fin s → V := fun j ↦ (eA j).1
  have hf_inj : Function.Injective f := fun i j hij ↦ eA.injective (Subtype.ext hij)
  refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hf_inj⟩⟩
  have hadj := hAcl.isClique (eA i).2 (eA j).2 (hf_inj.ne hij)
  have hnot1 : ¬ (L.labelGraph 1).Adj (f i) (f j) := hno (f i) (eA i).2 (f j) (eA j).2
  rw [EdgeLabeling.labelGraph_adj] at hnot1 ⊢; refine ⟨hadj, ?_⟩
  by_contra hne0
  have hlt : (L.get (f i) (f j) hadj).1 < 2 := (L.get (f i) (f j) hadj).2
  have hne : (L.get (f i) (f j) hadj).1 ≠ 0 := fun h0 ↦ hne0 (Fin.ext h0)
  exact hnot1 ⟨hadj, Fin.ext (by omega)⟩

private lemma exists_le_isSpannedByHyperedges_and_hit {s : ℕ} {V : Type*}
    {G : SimpleGraph V} {H : UniformHypergraph s V}
    (h : ∀ E ∈ H.edges, ∃ u ∈ E, ∃ v ∈ E, G.Adj u v) :
    ∃ G₀ ≤ G, IsSpannedByHyperedges G₀ H ∧
      ∀ E ∈ H.edges, ∃ u ∈ E, ∃ v ∈ E, G₀.Adj u v := by
  let pick : H.edges → Sym2 V := fun E ↦
    s((h E.1 E.2).choose, (h E.1 E.2).choose_spec.2.choose)
  set G₀ := SimpleGraph.fromEdgeSet (Set.range pick) with hG₀_def
  have hG₀_le : G₀ ≤ G := by
    rw [hG₀_def, SimpleGraph.fromEdgeSet_le]
    rintro _ ⟨⟨E, rfl⟩, _⟩; exact G.mem_edgeSet.mpr (h E.1 E.2).choose_spec.2.choose_spec.2
  have hrange : ∀ e : G₀.edgeSet, ∃ E : H.edges, pick E = e.1 := fun e ↦
    (by rw [hG₀_def, SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset :
      G₀.edgeSet ⊆ Set.range pick) e.2
  refine ⟨G₀, hG₀_le, isSpannedByHyperedges_iff.mpr
    ⟨⟨fun e ↦ (hrange e).choose, fun e₁ e₂ hEq ↦ Subtype.ext ((hrange e₁).choose_spec.symm.trans
      ((congrArg pick hEq).trans (hrange e₂).choose_spec))⟩, fun e {w} hw ↦ ?_⟩,
    fun E hE ↦ ?_⟩
  · let E := (hrange e).choose; rw [← (hrange e).choose_spec] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact (h E.1 E.2).choose_spec.1
    · exact (h E.1 E.2).choose_spec.2.choose_spec.1
  · refine ⟨(h E hE).choose, (h E hE).choose_spec.1, (h E hE).choose_spec.2.choose,
      (h E hE).choose_spec.2.choose_spec.1, G₀.mem_edgeSet.mp ?_⟩
    rw [hG₀_def, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨⟨E, hE⟩, rfl⟩, by
      simpa [Sym2.mk_isDiag_iff] using (h E hE).choose_spec.2.choose_spec.2.ne⟩

/-- **Claim 2.5**: if `S, C : Fin t → SimpleGraph (Fin n)` cover all `K_{k-1}`-free graphs and a
subhypergraph `H₀ ⊆ H` with `(#H₀.edges : ℝ) ≥ (1 - η) * (#H.edges : ℝ)` fails
`G[H₀] → (K_s, K_{k-1})`, then there exists `i : Fin t` such that `S i ≤ C i`,
`IsSpannedByHyperedges (S i) H`, and `#(H.edges ∩ (C i)ᶜ.cliqueFinset s) ≤ η * #H.edges`. -/
theorem exists_container_witness_of_not_isEdgeRamsey₂ {s k n t : ℕ}
    {S C : Fin t → SimpleGraph (Fin n)} [∀ i, DecidableRel (C i).Adj]
    (hcov : ∀ G : SimpleGraph (Fin n),
      ¬ ((⊤ : SimpleGraph (Fin (k - 1))) ⊑ G) → ∃ i : Fin t, S i ≤ G ∧ G ≤ C i)
    {H₀ H : UniformHypergraph s (Fin n)} (hsub : H₀.edges ⊆ H.edges)
    {η : ℝ} (hη : (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ))
    (hnot : ¬ H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (k - 1)))) :
    ∃ i : Fin t, S i ≤ C i ∧ IsSpannedByHyperedges (S i) H ∧
      (#(H.edges ∩ (C i)ᶜ.cliqueFinset s) : ℝ) ≤ η * (#H.edges : ℝ) := by
  classical
  rw [SimpleGraph.isEdgeRamsey₂_iff] at hnot; simp only [not_forall, not_or] at hnot
  obtain ⟨L, hL0, hL1⟩ := hnot
  have hblue : ∀ A ∈ H₀.edges, ∃ u ∈ A, ∃ v ∈ A, (L.labelGraph 1).Adj u v := fun A hA ↦ by
    by_contra hno; push Not at hno
    exact hL0 (top_isContained_labelGraph_zero_of_disjoint hA hno)
  obtain ⟨G₀, hG₀_le, hG₀_span, hG₀_hit⟩ := exists_le_isSpannedByHyperedges_and_hit hblue
  have hG₀_free : ¬ ((⊤ : SimpleGraph (Fin (k - 1))) ⊑ G₀) := fun ⟨f⟩ ↦
    hL1 ⟨⟨⟨f, fun hij ↦ hG₀_le (f.toHom.map_adj hij)⟩, f.injective⟩⟩
  obtain ⟨i, hSi, hCi⟩ := hcov G₀ hG₀_free
  refine ⟨i, hSi.trans hCi, (hG₀_span.mono_left hSi).mono_right hsub, ?_⟩
  have hinter_sub : H.edges ∩ (C i)ᶜ.cliqueFinset s ⊆ H.edges \ H₀.edges := fun A hA ↦ by
    rcases Finset.mem_inter.mp hA with ⟨hAH, hAcl⟩
    refine Finset.mem_sdiff.mpr ⟨hAH, fun hAH₀ ↦ ?_⟩
    obtain ⟨u, hu, v, hv, hadjG₀⟩ := hG₀_hit A hAH₀
    exact ((SimpleGraph.mem_cliqueFinset_iff.mp hAcl).isClique hu hv
      (hCi hadjG₀).ne).2 (hCi hadjG₀)
  have hcard_le : (#(H.edges ∩ (C i)ᶜ.cliqueFinset s) : ℝ) ≤ (#H.edges : ℝ) - (#H₀.edges : ℝ) :=
    (Nat.cast_le.mpr ((Finset.card_le_card hinter_sub).trans
      (Finset.card_sdiff_of_subset hsub).le)).trans_eq (Nat.cast_sub (Finset.card_le_card hsub))
  linarith

/-- If `S ≤ C`, the `s`-cliques of `Cᶜ` and the `s`-edges containing at least one edge of `S` are
disjoint. -/
theorem disjoint_cliqueFinset_compl_filter_spanning {s n : ℕ} {S C : SimpleGraph (Fin n)}
    [DecidableRel C.Adj] [DecidableRel S.Adj] (hSC : S ≤ C) :
    Disjoint (Cᶜ.cliqueFinset s)
      ((complete s (Fin n)).edges.filter fun E ↦ ∃ e ∈ S.edgeSet, ∀ v ∈ e, v ∈ E) := by
  rw [Finset.disjoint_left]; intro A hAcl hAF
  rcases Finset.mem_filter.mp hAF with ⟨_, e, heS, heA⟩
  induction e using Sym2.ind with | _ u v =>
  have hadjC : C.Adj u v := hSC (S.mem_edgeSet.mp heS)
  exact ((SimpleGraph.mem_cliqueFinset_iff.mp hAcl).isClique
    (heA u (Sym2.mem_mk_left u v)) (heA v (Sym2.mem_mk_right u v)) hadjC.ne).2 hadjC

/-- Per-container probability bound combining disjoint-family independence, multiplicative Chernoff
on `Cᶜ.cliqueFinset s`, and Markov's hyperedge-spanning bound on `S`. -/
theorem binomialRandom_real_container_witness_le {s n : ℕ} (hs : 2 ≤ s) (p : unitInterval)
    {S C : SimpleGraph (Fin n)} [DecidableRel C.Adj] (hSC : S ≤ C) {δ : ℝ}
    (hcard : δ * (n : ℝ) ^ s ≤ (#(Cᶜ.cliqueFinset s) : ℝ)) :
    (binomialRandom s (Fin n) p).real
        ({H : UniformHypergraph s (Fin n) |
          (#(H.edges ∩ Cᶜ.cliqueFinset s) : ℝ) ≤
            ((p : ℝ) * (#(Cᶜ.cliqueFinset s) : ℝ)) / 2} ∩
         {H : UniformHypergraph s (Fin n) | IsSpannedByHyperedges S H}) ≤
      Real.exp (-δ * (p : ℝ) * (n : ℝ) ^ s / 8) *
        ((p : ℝ) * ((n - 2).choose (s - 2) : ℝ)) ^ S.edgeSet.ncard := by
  let _ : DecidableRel S.Adj := Classical.decRel S.Adj
  let ℱ₁ : Finset (Finset (Fin n)) := Cᶜ.cliqueFinset s
  let ℱ₂ : Finset (Finset (Fin n)) :=
    (complete s (Fin n)).edges.filter fun E ↦ ∃ e ∈ S.edgeSet, ∀ v ∈ e, v ∈ E
  have hℱ₁_sub : ℱ₁ ⊆ (complete s (Fin n)).edges := fun A hA ↦
    mem_edges_complete.mpr (SimpleGraph.mem_cliqueFinset_iff.mp hA).card_eq
  rw [binomialRandom_real_inter_eq_mul_of_disjoint (ℱ₁ := ℱ₁) (ℱ₂ := ℱ₂) p
      (disjoint_cliqueFinset_compl_filter_spanning hSC)
      (fun _ _ hEq ↦ by simp only [Set.mem_ofPred_eq]; dsimp only [ℱ₁] at hEq; rw [hEq])
      (fun H₁ H₂ hEq ↦ @isSpannedByHyperedges_iff_of_inter_eq s (Fin n) _ _ S
        (Classical.decRel S.Adj) H₁ H₂ (by
          ext E; simpa only [Finset.mem_inter, Finset.mem_filter, ℱ₂] using
            Finset.ext_iff.mp hEq E))]
  exact mul_le_mul ((binomialRandom_real_card_inter_le_half_mul_le_exp p hℱ₁_sub).trans
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hcard (unitInterval.nonneg p)])))
    (binomialRandom_real_isSpannedByHyperedges_fin_le hs p S) measureReal_nonneg
    (Real.exp_pos _).le

/-! ### 2. Supersaturation + Containers, Source-Sum, and Exponential Bounds -/

private lemma exists_ramsey_supersat_containers {s k : ℕ} (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ (t : ℕ) (S C : Fin t → SimpleGraph (Fin n)),
        Function.Injective S ∧
        (∀ i : Fin t, ((S i).edgeSet.ncard : ℝ) ≤
          D * (n : ℝ) ^ (2 - 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity)) ∧
        (∀ i : Fin t, ∀ [DecidableRel (C i).Adj],
          δ * (n : ℝ) ^ s < (#((C i)ᶜ.cliqueFinset s) : ℝ)) ∧
        (∀ G : SimpleGraph (Fin n),
          ¬ ((⊤ : SimpleGraph (Fin (k - 1))) ⊑ G) → ∃ i : Fin t, S i ≤ G ∧ G ≤ C i) := by
  obtain ⟨δ, hδ, nRS, hRS⟩ := exists_ramsey_clique_supersaturation (s := s) hk
  obtain ⟨nC, D, hD, hcont⟩ := exists_graph_containers (⊤ : SimpleGraph (Fin (k - 1))) hδ
  refine ⟨δ, hδ, D, hD, max nRS nC, fun n hn ↦ ?_⟩
  obtain ⟨t, S, C, hinj, hS, hC, hcov⟩ := hcont n ((le_max_right nRS nC).trans hn)
  refine ⟨t, S, C, hinj, hS, fun i _ ↦ ?_, hcov⟩
  classical
  let L : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if (C i).Adj u v then (1 : Fin 2) else 0)
      fun u v _ ↦ by simp only [(C i).adj_comm]
  have hL1 : L.labelGraph 1 = C i := by
    ext u v; rw [EdgeLabeling.labelGraph_adj]
    refine ⟨fun ⟨hadj, hc⟩ ↦ ?_, fun h ↦ ⟨(top_adj u v).mpr h.ne, by
      change L.get u v _ = 1; rw [EdgeLabeling.get_mk]; simp [h]⟩⟩
    change L.get u v hadj = 1 at hc; rw [EdgeLabeling.get_mk] at hc
    by_contra hnC; simp [hnC] at hc
  have hL0 : L.labelGraph 0 = (C i)ᶜ := by
    ext u v; rw [EdgeLabeling.labelGraph_adj, compl_adj]
    refine ⟨fun ⟨hadj, hc⟩ ↦ ⟨(top_adj u v).mp hadj, fun hC ↦ ?_⟩, fun ⟨hne, hnC⟩ ↦
      ⟨(top_adj u v).mpr hne, by change L.get u v _ = 0; rw [EdgeLabeling.get_mk]; simp [hnC]⟩⟩
    change L.get u v hadj = 0 at hc; rw [EdgeLabeling.get_mk] at hc; simp [hC] at hc
  have hcl1 : (#((L.labelGraph 1).cliqueFinset (k - 1)) : ℝ) ≤ δ * (n : ℝ) ^ (k - 1) := by
    have h1 : (#((C i).cliqueFinset (k - 1)) : ℝ) ≤
        ((C i).labelledCopyCount (⊤ : SimpleGraph (Fin (k - 1))) : ℝ) := by
      exact_mod_cast card_cliqueFinset_le_labelledCopyCount_top (C i) (k - 1)
    have h2 := hC i; rw [Fintype.card_fin] at h2
    exact (by ext A; simp [SimpleGraph.mem_cliqueFinset_iff, hL1] :
      (L.labelGraph 1).cliqueFinset (k - 1) = (C i).cliqueFinset (k - 1)) ▸ h1.trans h2
  rcases hRS n ((le_max_left nRS nC).trans hn) L with h0 | h1
  · exact (by ext A; simp [SimpleGraph.mem_cliqueFinset_iff, hL0] :
      (L.labelGraph 0).cliqueFinset s = (C i)ᶜ.cliqueFinset s) ▸ h0
  · linarith

private lemma choose_le_pow_real (a b : ℕ) : (a.choose b : ℝ) ≤ (a : ℝ) ^ b := by
  exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose a b).symm.trans_le (Nat.descFactorial_le_pow a b))

private lemma pow_le_two_pow_mul_fac_choose {v n : ℕ} (h : 2 * v ≤ n) :
    (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (v.factorial : ℝ) * (n.choose v : ℝ) := by
  have hnat : n ^ v ≤ 2 ^ v * (v.factorial * n.choose v) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc n ^ v = ∏ _i ∈ Finset.range v, n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range v, (2 * (n - i)) :=
          Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega
      _ = 2 ^ v * ∏ i ∈ Finset.range v, (n - i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  exact_mod_cast (by linarith [hnat] : n ^ v ≤ 2 ^ v * v.factorial * n.choose v)

private lemma pow_le_four_pow_fac_choose {s n : ℕ} (hs : 2 ≤ s) (hn : 2 * s ≤ n) :
    (n : ℝ) ^ s ≤ (4 : ℝ) ^ (s - 2) * ((s - 2).factorial : ℝ) *
      ((n - 2).choose (s - 2) : ℝ) * (n : ℝ) ^ 2 := by
  have hsub := pow_le_two_pow_mul_fac_choose (v := s - 2) (n := n - 2) (by omega)
  have hnv : (n : ℝ) ^ (s - 2) ≤ (2 : ℝ) ^ (s - 2) * ((n - 2 : ℕ) : ℝ) ^ (s - 2) :=
    (mul_pow 2 ((n - 2 : ℕ) : ℝ) (s - 2)).symm ▸ pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : n ≤ 2 * (n - 2))) _
  have h4 : (4 : ℝ) ^ (s - 2) = (2 : ℝ) ^ (s - 2) * (2 : ℝ) ^ (s - 2) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  calc (n : ℝ) ^ s = (n : ℝ) ^ (s - 2) * (n : ℝ) ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hs]
    _ ≤ ((2 : ℝ) ^ (s - 2) * ((2 : ℝ) ^ (s - 2) * ((s - 2).factorial : ℝ) *
          ((n - 2).choose (s - 2) : ℝ))) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
          (hnv.trans (mul_le_mul_of_nonneg_left hsub (by positivity))) (sq_nonneg _)
    _ = (4 : ℝ) ^ (s - 2) * ((s - 2).factorial : ℝ) *
          ((n - 2).choose (s - 2) : ℝ) * (n : ℝ) ^ 2 := by rw [h4]; ring

private lemma rpow_exp_div_le_rpow_exp_div {A x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyA : y ≤ A) :
    (Real.exp 1 * A / x) ^ x ≤ (Real.exp 1 * A / y) ^ y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy; have hA : 0 < A := lt_of_lt_of_le hy hyA
  rw [← Real.exp_log (by positivity : 0 < Real.exp 1 * A / x),
    ← Real.exp_log (by positivity : 0 < Real.exp 1 * A / y),
    ← Real.exp_mul, ← Real.exp_mul, Real.exp_le_exp,
    mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hA hx).ne', Real.log_exp,
    mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hA hy).ne', Real.log_exp]
  have h1 : 1 ≤ 1 + Real.log (A / y) := by linarith [Real.log_nonneg ((one_le_div hy).mpr hyA)]
  have hmul1 : y - x ≤ (y - x) * (1 + Real.log (A / y)) := by nlinarith
  have hlog : Real.log (A / x) - Real.log (A / y) ≤ y / x - 1 := by
    rw [← Real.log_div (div_pos hA hx).ne' (div_pos hA hy).ne',
      show (A / x) / (A / y) = y / x by field_simp [hx.ne', hy.ne', hA.ne']]
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h2 := mul_le_mul_of_nonneg_left hlog hx.le
  rw [show x * (y / x - 1) = y - x by field_simp [hx.ne']] at h2; linarith

private lemma choose_mul_pow_le_rpow_exp_div {N ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℝ} (hq : 0 ≤ q) :
    (N.choose ℓ : ℝ) * q ^ ℓ ≤ (Real.exp 1 * (q * (N : ℝ)) / (ℓ : ℝ)) ^ ℓ := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  have hch : (N.choose ℓ : ℝ) ≤ (N : ℝ) ^ ℓ * ((1 : ℝ) / (ℓ.factorial : ℝ)) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hfac_pos]
    exact_mod_cast (show N.choose ℓ * ℓ.factorial ≤ N ^ ℓ by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N ℓ)
  have hfac : (1 : ℝ) / (ℓ.factorial : ℝ) ≤ (Real.exp 1 / (ℓ : ℝ)) ^ ℓ := by
    have h1 := Real.pow_div_factorial_le_exp (ℓ : ℝ) (Nat.cast_nonneg ℓ) ℓ
    rw [show Real.exp (ℓ : ℝ) = (Real.exp 1) ^ ℓ by rw [← mul_one (ℓ : ℝ), Real.exp_nat_mul],
      div_le_iff₀ hfac_pos] at h1
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hℓpos ℓ)]; linarith
  exact (mul_le_mul_of_nonneg_right (hch.trans (mul_le_mul_of_nonneg_left hfac
    (pow_nonneg (Nat.cast_nonneg N) ℓ))) (pow_nonneg hq ℓ)).trans_eq
    (by rw [div_pow]; ring)

private lemma log_div_ratio_le {D R δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hR_ge : (32 * Real.exp 1 / δ) ^ 2 ≤ R) (hR1 : 1 ≤ R) :
    (D / (D * R)) * Real.log (Real.exp 1 * (D * R) / D) ≤ δ / 16 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hzpos : 0 < Real.exp 1 * R := mul_pos (Real.exp_pos 1) hR_pos
  rw [show D / (D * R) = 1 / R by field_simp [hD.ne'],
    show Real.exp 1 * (D * R) / D = Real.exp 1 * R by field_simp [hD.ne']]
  have hlog_le : Real.log (Real.exp 1 * R) ≤ 2 * Real.sqrt (Real.exp 1 * R) := by
    nth_rw 1 [← Real.sq_sqrt hzpos.le]; rw [Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hzpos); push_cast; linarith
  have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsqrt_e : Real.sqrt (Real.exp 1) ≤ Real.exp 1 :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos 1).le, by nlinarith⟩
  have hdiv : (1 / R) * (2 * Real.sqrt (Real.exp 1 * R)) =
      2 * Real.sqrt (Real.exp 1) / Real.sqrt R := by
    have hsr := (Real.sqrt_pos.mpr hR_pos).ne'
    rw [Real.sqrt_mul (Real.exp_pos 1).le R]; nth_rw 1 [← Real.mul_self_sqrt hR_pos.le]
    field_simp [hsr]
  calc (1 / R) * Real.log (Real.exp 1 * R)
      ≤ 2 * Real.sqrt (Real.exp 1) / Real.sqrt R :=
        hdiv ▸ mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ 2 * Real.exp 1 / (32 * Real.exp 1 / δ) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (Real.le_sqrt_of_sq_le hR_ge)
    _ = δ / 16 := by field_simp [(Real.exp_pos 1).ne', hδ.ne']; ring

private lemma sum_sources_le_exp_bound {n t : ℕ} {S : Fin t → SimpleGraph (Fin n)}
    (hinj : Function.Injective S) (Idx : Finset (Fin t))
    {D C m q X : ℝ} (hD : 0 < D) (hC : 0 < C) (hn : 1 ≤ n)
    (hS : ∀ i ∈ Idx, ((S i).edgeSet.ncard : ℝ) ≤ m) (hm_nn : 0 ≤ m)
    (hm_le : m ≤ (D / C) * X) (hm1_pos : 0 < (D / C) * X)
    (hm1_le : (D / C) * X ≤ q * (n : ℝ) ^ 2)
    (hA_le : q * (n : ℝ) ^ 2 ≤ X) (hq : 0 ≤ q) (hm_n2 : m ≤ D * (n : ℝ) ^ 2) :
    ∑ i ∈ Idx, q ^ (S i).edgeSet.ncard ≤
      (1 + D) * (n : ℝ) ^ 2 * Real.exp ((D / C) * Real.log (Real.exp 1 * C / D) * X) := by
  classical
  let _ : ∀ i : Fin t, DecidableRel (S i).Adj := fun i ↦ Classical.decRel (S i).Adj
  have hnc : ∀ i : Fin t, (S i).edgeSet.ncard = #(S i).edgeFinset := fun i ↦ by
    rw [← (S i).coe_edgeFinset, Set.ncard_coe_finset]
  simp_rw [hnc]
  let M : ℕ := ⌊m⌋₊; let m₁ : ℝ := (D / C) * X; let A : ℝ := q * (n : ℝ) ^ 2
  have hfib : ∑ i ∈ Idx, q ^ #(S i).edgeFinset = ∑ ℓ ∈ Finset.range (M + 1),
      (#(Idx.filter fun i ↦ #(S i).edgeFinset = ℓ) : ℝ) * q ^ ℓ := by
    rw [← Finset.sum_fiberwise_of_maps_to fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hnc i ▸ hS i hi)))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ∀ ℓ : ℕ,
      (#(Idx.filter fun i ↦ #(S i).edgeFinset = ℓ) : ℝ) ≤ ((n ^ 2).choose ℓ : ℝ) := fun ℓ ↦ by
    let J := Idx.filter fun i ↦ #(S i).edgeFinset = ℓ
    have hinjE : Function.Injective (fun i : Fin t ↦ (S i).edgeFinset) := fun i j hij ↦
      hinj (SimpleGraph.edgeSet_inj.mp ((S i).coe_edgeFinset.symm.trans
        ((congrArg SetLike.coe hij).trans (S j).coe_edgeFinset)))
    have hsub : J.image (fun i ↦ (S i).edgeFinset) ⊆
        (⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard ℓ := fun E hE ↦ by
      rcases Finset.mem_image.mp hE with ⟨i, hi, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono le_top (SimpleGraph.mem_edgeFinset.mp he)),
        (Finset.mem_filter.mp hi).2⟩
    exact_mod_cast (calc #J = #(J.image fun i ↦ (S i).edgeFinset) :=
          (Finset.card_image_of_injective J hinjE).symm
      _ ≤ #((⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard ℓ) := Finset.card_le_card hsub
      _ = (#(⊤ : SimpleGraph (Fin n)).edgeFinset).choose ℓ := Finset.card_powersetCard _ _
      _ ≤ (n.choose 2).choose ℓ := Nat.choose_le_choose ℓ (by simpa [Fintype.card_fin] using
          (⊤ : SimpleGraph (Fin n)).card_edgeFinset_le_card_choose_two)
      _ ≤ (n ^ 2).choose ℓ := Nat.choose_le_choose ℓ (by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ _).trans
            ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm)))
  have hbase_ge : 1 ≤ Real.exp 1 * A / m₁ := (one_le_div hm1_pos).mpr
    (hm1_le.trans (le_mul_of_one_le_left (hm1_pos.le.trans hm1_le)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])))
  have hsum_le : ∑ ℓ ∈ Finset.range (M + 1), ((n ^ 2).choose ℓ : ℝ) * q ^ ℓ ≤
      (1 + (M : ℝ)) * (Real.exp 1 * A / m₁) ^ m₁ := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ M)]
    have h0 : ((n ^ 2).choose 0 : ℝ) * q ^ 0 ≤ (Real.exp 1 * A / m₁) ^ m₁ := by
      simpa using Real.one_le_rpow hbase_ge hm1_pos.le
    have hconst : ∑ _ℓ ∈ Finset.Ico 1 (M + 1), (Real.exp 1 * A / m₁) ^ m₁ =
        (M : ℝ) * (Real.exp 1 * A / m₁) ^ m₁ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp
    have hrest : ∑ ℓ ∈ Finset.Ico 1 (M + 1), ((n ^ 2).choose ℓ : ℝ) * q ^ ℓ ≤
        (M : ℝ) * (Real.exp 1 * A / m₁) ^ m₁ :=
      (Finset.sum_le_sum fun ℓ hℓ ↦ by
        rcases Finset.mem_Ico.mp hℓ with ⟨hℓ1, hℓM⟩
        have hℓ_le : (ℓ : ℝ) ≤ m₁ := ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hℓM)).trans
          (Nat.floor_le hm_nn)).trans hm_le
        have h1 := choose_mul_pow_le_rpow_exp_div (N := n ^ 2) hℓ1 hq
        rw [Nat.cast_pow, ← Real.rpow_natCast (Real.exp 1 * (q * (n : ℝ) ^ 2) / (ℓ : ℝ)) ℓ] at h1
        exact h1.trans (rpow_exp_div_le_rpow_exp_div (Nat.cast_pos.mpr hℓ1) hℓ_le hm1_le)).trans_eq
        hconst
    linarith
  have hpow_le : (Real.exp 1 * A / m₁) ^ m₁ ≤
      Real.exp ((D / C) * Real.log (Real.exp 1 * C / D) * X) := by
    have hXpos : 0 < X := pos_of_mul_pos_right hm1_pos (div_pos hD hC).le
    have hbase_le : Real.exp 1 * A / m₁ ≤ Real.exp 1 * C / D :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (Real.exp_pos 1).le)
        hm1_pos.le).trans_eq (by field_simp [hC.ne', hD.ne', hXpos.ne'])
    have hlog_eq : (Real.exp 1 * C / D) ^ m₁ =
        Real.exp ((D / C) * Real.log (Real.exp 1 * C / D) * X) := by
      nth_rw 1 [← Real.exp_log (by positivity : 0 < Real.exp 1 * C / D)]
      rw [← Real.exp_mul]; congr 1; dsimp only [m₁]; ring
    exact hlog_eq ▸ Real.rpow_le_rpow
      (div_nonneg (mul_nonneg (Real.exp_pos 1).le (mul_nonneg hq (sq_nonneg _))) hm1_pos.le)
      hbase_le hm1_pos.le
  have hM_le : 1 + (M : ℝ) ≤ (1 + D) * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
    linarith [Nat.floor_le hm_nn]
  calc ∑ i ∈ Idx, q ^ #(S i).edgeFinset
      ≤ ∑ ℓ ∈ Finset.range (M + 1), ((n ^ 2).choose ℓ : ℝ) * q ^ ℓ := by
        rw [hfib]; exact Finset.sum_le_sum fun ℓ _ ↦
          mul_le_mul_of_nonneg_right (hcard_le ℓ) (pow_nonneg hq ℓ)
    _ ≤ ((1 + D) * (n : ℝ) ^ 2) * Real.exp ((D / C) * Real.log (Real.exp 1 * C / D) * X) :=
        hsum_le.trans (mul_le_mul hM_le hpow_le (Real.rpow_nonneg (le_trans zero_le_one hbase_ge) _)
          (by positivity))

/-! ### 3. Theorem 2.4: Sharp `k ≥ 3` and Exact `k ≥ 4` Forms -/

/-- Deterministic `k = 3` (`k - 1 = 2`) Ramsey property: for any `s`-uniform hypergraph `H₀`, if
`H₀.edges.Nonempty`, then `H₀.toHypergraph.primalGraph.IsEdgeRamsey₂ K_s K_2`. -/
theorem isEdgeRamsey₂_primalGraph_of_nonempty {s : ℕ} {V : Type*}
    {H₀ : UniformHypergraph s V} (hne : H₀.edges.Nonempty) :
    H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin 2)) := by
  classical
  rw [SimpleGraph.isEdgeRamsey₂_iff]; intro L; obtain ⟨A, hA⟩ := hne
  by_cases hblue : ∃ u ∈ A, ∃ v ∈ A, (L.labelGraph 1).Adj u v
  · obtain ⟨u, _, v, _, hadj⟩ := hblue
    right; let f : Fin 2 → V := fun i ↦ if i = 0 then u else v
    refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hadj | exact hadj.symm
    · fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
        first | rfl | exact (hadj.ne hij).elim | exact (hadj.ne hij.symm).elim
  · push Not at hblue; exact Or.inl (top_isContained_labelGraph_zero_of_disjoint hA hblue)

private lemma tendsto_mul_choose_atTop' {s : ℕ} {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose s : ℝ)) Filter.atTop Filter.atTop := by
  let c : ℝ := (2 : ℝ) ^ s * (s.factorial : ℝ); have hc : 0 < c := by positivity
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) hp)
  filter_upwards [Filter.eventually_ge_atTop (2 * s)] with n hn
  rw [inv_mul_le_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left (pow_le_two_pow_mul_fac_choose hn)
    (unitInterval.nonneg (p n))).trans_eq (by dsimp only [c]; ring)

private lemma maximalTwoDensity_complete_sub_one {k : ℕ} (hk : 4 ≤ k) :
    (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity = (k : ℝ) / 2 := by
  have hk1 : 3 ≤ Fintype.card (Fin (k - 1)) := by simpa using (by omega : 3 ≤ k - 1)
  rw [SimpleGraph.maximalTwoDensity_top hk1, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring

private lemma thresh_mul_pow_le {s k n : ℕ} {C : ℝ} {p : unitInterval} (hn : 1 ≤ n)
    (hp : C * (n : ℝ) ^ (2 - (s : ℝ) -
      1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity) ≤ (p : ℝ)) :
    C * (n : ℝ) ^ (2 - 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity) ≤
      (p : ℝ) * (n : ℝ) ^ s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) ^ (2 - 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity) =
      (n : ℝ) ^ (2 - (s : ℝ) -
        1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity) * (n : ℝ) ^ (s : ℝ) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [hpow, Real.rpow_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (pow_nonneg hn_pos.le s)

private lemma tendsto_one_of_tendsto_compl_zero {s : ℕ} {p : ℕ → unitInterval}
    {Good : ∀ n : ℕ, Set (UniformHypergraph s (Fin n))}
    (hlim : Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real (Good n)ᶜ) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real (Good n)) Filter.atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real (Good n)) =
      fun n : ℕ ↦ 1 - (binomialRandom s (Fin n) (p n)).real (Good n)ᶜ := funext fun n ↦ by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; ring
  rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

/-- **Theorem 2.4 (`\label{thm:part1}`, sharp `k ≥ 3` form)**: for all `s ≥ 2` and `k ≥ 3`, there
exist `η > 0` and `C > 0` such that whenever `p n ≥ C * n ^ (2 - s - 1 / m₂(K_{k-1}))`
eventually and `p n * n ^ s → ∞`, every subhypergraph `H₀ ⊆ H` with
`(#H₀.edges : ℝ) ≥ (1 - η) * (#H.edges : ℝ)` satisfies `G[H₀] → (K_s, K_{k-1})` with
probability tending to `1`. -/
theorem tendsto_denseRamsey_sharp {s k : ℕ} (hs : 2 ≤ s) (hk : 3 ≤ k) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → unitInterval,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (n : ℝ) ^ (2 - (s : ℝ) -
            1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity) ≤ (p n : ℝ)) →
        Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
            {H : UniformHypergraph s (Fin n) |
              ∀ H₀ : UniformHypergraph s (Fin n),
                H₀.edges ⊆ H.edges →
                (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
                H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
                  (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (k - 1)))})
          Filter.atTop (nhds 1) := by
  by_cases hk3 : k = 3
  · subst hk3; refine ⟨1 / 2, by norm_num, 1, zero_lt_one, fun p _ hp_top ↦ ?_⟩
    let Good (n : ℕ) : Set (UniformHypergraph s (Fin n)) :=
      {H | ∀ H₀ : UniformHypergraph s (Fin n), H₀.edges ⊆ H.edges →
        (1 - (1 / 2 : ℝ)) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
        H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
          (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (3 - 1)))}
    have hcomp_empty : ∀ n : ℕ, (Good n)ᶜ ⊆ {H : UniformHypergraph s (Fin n) | H.edges = ∅} :=
      fun n H hH ↦ by
        by_contra hne; apply hH; intro H₀ _ hdens
        have hpos : (0 : ℝ) < (#H.edges : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
        have hH₀_pos : 0 < #H₀.edges := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hdens; linarith
        exact isEdgeRamsey₂_primalGraph_of_nonempty (Finset.card_pos.mp hH₀_pos)
    have hlim_empty : Filter.Tendsto (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
        {H : UniformHypergraph s (Fin n) | H.edges = ∅}) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_mul_choose_atTop' hp_top))) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
      rw [binomialRandom_real_edges_eq_empty, Fintype.card_fin]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one (p n)))
        (by linarith [Real.add_one_le_exp (-(p n : ℝ))] :
          1 - (p n : ℝ) ≤ Real.exp (-(p n : ℝ))) (n.choose s)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; dsimp only [Function.comp_apply]; ring)
    exact tendsto_one_of_tendsto_compl_zero
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_empty
        (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hcomp_empty n)))
  · have hk4 : 4 ≤ k := by omega
    obtain ⟨δ, hδ, D, hD, n₀, hcont⟩ :=
      exists_ramsey_supersat_containers (s := s) (by omega : 2 ≤ k)
    let η : ℝ := min (1 / 2) ((2 / 3 : ℝ) * δ)
    let Ks : ℝ := (4 : ℝ) ^ (s - 2) * ((s - 2).factorial : ℝ)
    have hKs_ge1 : 1 ≤ Ks := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Nat.one_le_cast.mpr (Nat.factorial_pos (s - 2)))
    let R : ℝ := max (max Ks 1) ((32 * Real.exp 1 / δ) ^ 2)
    have hR1 : 1 ≤ R := le_trans (le_max_right Ks 1) (le_max_left _ _)
    let C : ℝ := D * R
    have hC_pos : 0 < C := mul_pos hD (lt_of_lt_of_le zero_lt_one hR1)
    have hC_ge_DKs : D * Ks ≤ C :=
      mul_le_mul_of_nonneg_left (le_trans (le_max_left Ks 1) (le_max_left _ _)) hD.le
    have hlog_bound := log_div_ratio_le hD hδ (le_max_right _ _) hR1
    refine ⟨η, lt_min (by norm_num) (by positivity), C, hC_pos, fun p hp_thresh hp_top ↦ ?_⟩
    let Good (n : ℕ) : Set (UniformHypergraph s (Fin n)) :=
      {H | ∀ H₀ : UniformHypergraph s (Fin n), H₀.edges ⊆ H.edges →
        (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
        H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
          (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (k - 1)))}
    let G_edges (n : ℕ) : Set (UniformHypergraph s (Fin n)) :=
      {H | (#H.edges : ℝ) ≤ (3 / 4 : ℝ) * (p n : ℝ) * (n : ℝ) ^ s}
    have hexp_ge1 : 1 ≤ 2 - 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity := by
      rw [maximalTwoDensity_complete_sub_one hk4]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have : 1 / ((k : ℝ) / 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hbad_tendsto : Filter.Tendsto
        (fun n : ℕ ↦ (1 + D) * (n : ℝ) ^ 2 * Real.exp (-(δ * C / 16) * (n : ℝ)))
        Filter.atTop (nhds 0) := by
      let c : ℝ := δ * C / 16; have hc : 0 < c := by positivity
      have hsc := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)).const_mul
        ((1 + D) / c ^ 2)
      exact (mul_zero ((1 + D) / c ^ 2) ▸ hsc).congr fun n ↦ by
        dsimp only [Function.comp_apply, c]; field_simp [hc.ne']
    have hev_bad : ∀ᶠ n : ℕ in Filter.atTop,
        (binomialRandom s (Fin n) (p n)).real ((Good n)ᶜ ∩ G_edges n) ≤
          (1 + D) * (n : ℝ) ^ 2 * Real.exp (-(δ * C / 16) * (n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (max n₀ (max 1 (2 * s))), hp_thresh]
        with n hn hp_n
      classical
      have hn1 : 1 ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
      have hn2s : 2 * s ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
      obtain ⟨t, S, Cg, hinj, hS_card, hCg_cl, hcov⟩ := hcont n ((le_max_left _ _).trans hn)
      let Idx : Finset (Fin t) := Finset.univ.filter fun i ↦ S i ≤ Cg i
      let Bad (i : Fin t) : Set (UniformHypergraph s (Fin n)) :=
        {H | (#(H.edges ∩ (Cg i)ᶜ.cliqueFinset s) : ℝ) ≤
          ((p n : ℝ) * (#((Cg i)ᶜ.cliqueFinset s) : ℝ)) / 2} ∩
        {H | IsSpannedByHyperedges (S i) H}
      have hcov_bad : (Good n)ᶜ ∩ G_edges n ⊆ ⋃ i ∈ Idx, Bad i := fun H ⟨hHnot, hHG⟩ ↦ by
        simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hHnot
        obtain ⟨H₀, hsub, hdens, hnotR⟩ := hHnot
        obtain ⟨i, hSCi, hspan, hcl_le⟩ :=
          exists_container_witness_of_not_isEdgeRamsey₂ hcov hsub hdens hnotR
        refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSCi⟩, ?_, hspan⟩
        have hη_le : η ≤ (2 / 3 : ℝ) * δ := min_le_right _ _
        have hHG' : (#H.edges : ℝ) ≤ (3 / 4 : ℝ) * (p n : ℝ) * (n : ℝ) ^ s := hHG
        have h2 : δ * (n : ℝ) ^ s ≤ (#((Cg i)ᶜ.cliqueFinset s) : ℝ) := (hCg_cl i).le
        exact hcl_le.trans (by nlinarith [unitInterval.nonneg (p n)])
      let X : ℝ := (p n : ℝ) * (n : ℝ) ^ s; let q : ℝ := (p n : ℝ) * ((n - 2).choose (s - 2) : ℝ)
      have hsum1 : (binomialRandom s (Fin n) (p n)).real ((Good n)ᶜ ∩ G_edges n) ≤
          Real.exp (-δ * X / 8) * ∑ i ∈ Idx, q ^ (S i).edgeSet.ncard := by
        have hunion : (binomialRandom s (Fin n) (p n)).real ((Good n)ᶜ ∩ G_edges n) ≤
            ∑ i ∈ Idx, (binomialRandom s (Fin n) (p n)).real (Bad i) :=
          (measureReal_mono hcov_bad (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le Idx Bad)
        refine hunion.trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
        simpa only [X, show -δ * (p n : ℝ) * (n : ℝ) ^ s / 8 =
          -δ * ((p n : ℝ) * (n : ℝ) ^ s) / 8 by ring] using
          binomialRandom_real_container_witness_le hs (p n)
            (Finset.mem_filter.mp hi).2 (hCg_cl i).le
      let m : ℝ := D * (n : ℝ) ^ (2 - 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hCn_le_X := thresh_mul_pow_le hn1 hp_n
      have hm_le : m ≤ (D / C) * X := (show m = (D / C) * (C * (n : ℝ) ^
          (2 - 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity)) by
        dsimp only [m]; field_simp [hC_pos.ne']) ▸
        mul_le_mul_of_nonneg_left hCn_le_X (div_pos hD hC_pos).le
      have hX_ge_Cn : C * (n : ℝ) ≤ X := (mul_le_mul_of_nonneg_left (by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1_real hexp_ge1) hC_pos.le).trans hCn_le_X
      have hX_pos : 0 < X := lt_of_lt_of_le (mul_pos hC_pos hn_pos) hX_ge_Cn
      have hm1_le : (D / C) * X ≤ q * (n : ℝ) ^ 2 := by
        have hKs_le : X ≤ Ks * (q * (n : ℝ) ^ 2) := by
          have := mul_le_mul_of_nonneg_left (pow_le_four_pow_fac_choose hs hn2s)
            (unitInterval.nonneg (p n))
          dsimp only [X, q, Ks]; linarith
        have hDC : D / C ≤ 1 / Ks :=
          (div_le_div_iff₀ hC_pos (lt_of_lt_of_le zero_lt_one hKs_ge1)).mpr (by linarith)
        refine (mul_le_mul hDC hKs_le hX_pos.le (by positivity)).trans_eq ?_
        field_simp [(lt_of_lt_of_le zero_lt_one hKs_ge1).ne']
      have hA_le : q * (n : ℝ) ^ 2 ≤ X := by
        have hch : ((n - 2).choose (s - 2) : ℝ) ≤ (n : ℝ) ^ (s - 2) :=
          (choose_le_pow_real _ _).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 2)) _)
        have h1 : (p n : ℝ) * (((n - 2).choose (s - 2) : ℝ) * (n : ℝ) ^ 2) ≤
            (p n : ℝ) * ((n : ℝ) ^ (s - 2) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch (sq_nonneg _))
            (unitInterval.nonneg (p n))
        dsimp only [q, X] at h1 ⊢; rw [← pow_add, Nat.sub_add_cancel hs] at h1; linarith
      have hm_n2 : m ≤ D * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.rpow_natCast (n : ℝ) 2) ▸ Real.rpow_le_rpow_of_exponent_le hn1_real (by
          have : 0 ≤ 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity :=
            div_nonneg zero_le_one (maximalTwoDensity_complete_sub_one hk4 ▸ by positivity)
          linarith)) hD.le
      have hsum2 := sum_sources_le_exp_bound hinj Idx hD hC_pos hn1 (fun i _ ↦ hS_card i)
        (mul_nonneg hD.le (Real.rpow_nonneg hn_pos.le _)) hm_le
        (mul_pos (div_pos hD hC_pos) hX_pos) hm1_le hA_le
        (mul_nonneg (unitInterval.nonneg (p n)) (Nat.cast_nonneg _)) hm_n2
      calc (binomialRandom s (Fin n) (p n)).real ((Good n)ᶜ ∩ G_edges n)
          ≤ Real.exp (-δ * X / 8) * ((1 + D) * (n : ℝ) ^ 2 * Real.exp ((δ / 16) * X)) :=
            hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog_bound hX_pos.le))
              (by positivity))) (Real.exp_pos _).le)
        _ = (1 + D) * (n : ℝ) ^ 2 * Real.exp (-(δ / 16) * X) := by
            rw [← mul_assoc, mul_comm (Real.exp (-δ * X / 8)), mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ (1 + D) * (n : ℝ) ^ 2 * Real.exp (-(δ * C / 16) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have hlim_bad : Filter.Tendsto (fun n : ℕ ↦
        (binomialRandom s (Fin n) (p n)).real ((Good n)ᶜ ∩ G_edges n)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad_tendsto
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_bad
    have hlim_edges : Filter.Tendsto (fun n : ℕ ↦
        (binomialRandom s (Fin n) (p n)).real (G_edges n)ᶜ) Filter.atTop (nhds 0) := by
      simp_rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_binomialRandom_card_edges_le_three_quarters hs hp_top)
    refine tendsto_one_of_tendsto_compl_zero
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hlim_edges.add hlim_bad) (fun _ ↦ measureReal_nonneg) fun n ↦
        (measureReal_mono fun H hH ↦ by
          by_cases hG : H ∈ G_edges n <;> [exact Or.inr ⟨hH, hG⟩; exact Or.inl hG]).trans
          (measureReal_union_le _ _))

/-- **Theorem 2.4 (`\label{thm:part1}`, exact `k ≥ 4` form)**: for all `s ≥ 2` and `k ≥ 4`, there
exist `η > 0` and `C > 0` such that whenever `p n ≥ C * n ^ (2 - s - 1 / m₂(K_{k-1}))`
eventually, every subhypergraph `H₀ ⊆ H` with `(#H₀.edges : ℝ) ≥ (1 - η) * (#H.edges : ℝ)`
satisfies `G[H₀] → (K_s, K_{k-1})` with probability tending to `1`. -/
theorem tendsto_denseRamsey {s k : ℕ} (hs : 2 ≤ s) (hk : 4 ≤ k) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → unitInterval,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (n : ℝ) ^ (2 - (s : ℝ) -
            1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity) ≤ (p n : ℝ)) →
        Filter.Tendsto
          (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
            {H : UniformHypergraph s (Fin n) |
              ∀ H₀ : UniformHypergraph s (Fin n),
                H₀.edges ⊆ H.edges →
                (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
                H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
                  (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (k - 1)))})
          Filter.atTop (nhds 1) := by
  obtain ⟨η, hη, C, hC, hsharp⟩ := tendsto_denseRamsey_sharp hs (by omega : 3 ≤ k)
  refine ⟨η, hη, C, hC, fun p hp_thresh ↦ hsharp p hp_thresh ?_⟩
  have hexp_pos : 0 < 2 - 1 / (⊤ : SimpleGraph (Fin (k - 1))).maximalTwoDensity := by
    rw [maximalTwoDensity_complete_sub_one hk]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 1 / ((k : ℝ) / 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    linarith
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.const_mul_atTop hC
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop))
  filter_upwards [Filter.eventually_ge_atTop 1, hp_thresh] with n hn hp_n
  exact thresh_mul_pow_le hn hp_n

/-! ### 4. Compiled-Source Erratum Counterexample at `k = 3`, `p = C n^{-s}` -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1pos : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have hfrac : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ h1pos]; nlinarith
    have hid : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [h1pos.ne']; ring
    rw [hid]; exact (by linarith : 1 + x / (1 - x) ≤ 2 * x + 1).trans (Real.add_one_le_exp _)
  simpa [Real.exp_neg] using inv_anti₀ (inv_pos.mpr h1pos) hinv_le

/-- **Compiled-source erratum counterexample at `k = 3`**: for all `s ≥ 2`, `C > 0`, and `η : ℝ`,
taking `p n = min 1 (C * n ^ (-s))` satisfies `C * n ^ (2 - s - 1 / m₂(K_2)) ≤ p n` eventually
(`m₂(K_2) = 1 / 2`), yet the Ramsey property holds with probability at most `1 - exp (-2 * C)`
eventually and fails to tend to `1`. -/
theorem exists_counterexample_denseRamsey_three {s : ℕ} (hs : 2 ≤ s) {C : ℝ} (hC : 0 < C)
    (η : ℝ) :
    ∃ p : ℕ → unitInterval,
      (∀ n : ℕ, (p n : ℝ) = min 1 (C * (n : ℝ) ^ (-(s : ℝ)))) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        C * (n : ℝ) ^ (2 - (s : ℝ) -
          1 / (⊤ : SimpleGraph (Fin (3 - 1))).maximalTwoDensity) ≤ (p n : ℝ)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (binomialRandom s (Fin n) (p n)).real
          {H : UniformHypergraph s (Fin n) |
            ∀ H₀ : UniformHypergraph s (Fin n),
              H₀.edges ⊆ H.edges →
              (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
              H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
                (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (3 - 1)))} ≤
          1 - Real.exp (-2 * C)) ∧
      ¬ Filter.Tendsto
          (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
            {H : UniformHypergraph s (Fin n) |
              ∀ H₀ : UniformHypergraph s (Fin n),
                H₀.edges ⊆ H.edges →
                (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
                H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
                  (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (3 - 1)))})
          Filter.atTop (nhds 1) := by
  let p : ℕ → unitInterval := fun n ↦
    ⟨min 1 (C * (n : ℝ) ^ (-(s : ℝ))),
      le_min zero_le_one (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)),
      min_le_left _ _⟩
  have hm2_K2 : (⊤ : SimpleGraph (Fin (3 - 1))).maximalTwoDensity = 1 / 2 :=
    SimpleGraph.maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one
      (by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide)
  have hev_half : ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(s : ℝ)) ≤ 1 / 2 :=
    (by simpa using ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (s : ℝ))).comp
      tendsto_natCast_atTop_atTop).const_mul C : Filter.Tendsto
      (fun n : ℕ ↦ C * (n : ℝ) ^ (-(s : ℝ))) Filter.atTop (nhds 0)).eventually
      (Iic_mem_nhds (by norm_num))
  have hev_thresh : ∀ᶠ n : ℕ in Filter.atTop,
      C * (n : ℝ) ^ (2 - (s : ℝ) -
        1 / (⊤ : SimpleGraph (Fin (3 - 1))).maximalTwoDensity) ≤ (p n : ℝ) := by
    filter_upwards [hev_half] with n hn_half
    rw [hm2_K2, show (p n : ℝ) = C * (n : ℝ) ^ (-(s : ℝ)) from
        min_eq_right (hn_half.trans (by norm_num)),
      show 2 - (s : ℝ) - 1 / (1 / 2 : ℝ) = -(s : ℝ) by ring]
  have hev_prob : ∀ᶠ n : ℕ in Filter.atTop,
      (binomialRandom s (Fin n) (p n)).real
        {H : UniformHypergraph s (Fin n) |
          ∀ H₀ : UniformHypergraph s (Fin n),
            H₀.edges ⊆ H.edges →
            (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
            H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
              (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (3 - 1)))} ≤
        1 - Real.exp (-2 * C) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hev_half] with n hn1 hn_half
    have hmin : (p n : ℝ) = C * (n : ℝ) ^ (-(s : ℝ)) := min_eq_right (hn_half.trans (by norm_num))
    have hpow_empty : Real.exp (-2 * C) ≤
        (binomialRandom s (Fin n) (p n)).real {H | H.edges = ∅} := by
      rw [binomialRandom_real_edges_eq_empty, Fintype.card_fin]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hpn_ch : (p n : ℝ) * (n.choose s : ℝ) ≤ C := by
        rw [hmin, mul_assoc]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (choose_le_pow_real n s)
          (Real.rpow_nonneg hn_pos.le _)) hC.le).trans_eq ?_
        rw [← Real.rpow_natCast (n : ℝ) s, ← Real.rpow_add hn_pos, neg_add_cancel,
          Real.rpow_zero, mul_one]
      calc Real.exp (-2 * C)
          ≤ Real.exp (-2 * (p n : ℝ) * (n.choose s : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-2 * (p n : ℝ))) ^ (n.choose s) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - (p n : ℝ)) ^ (n.choose s) := pow_le_pow_left₀ (Real.exp_pos _).le
            (exp_neg_two_mul_le_one_sub (unitInterval.nonneg (p n)) (hmin ▸ hn_half)) _
    have hsub : {H : UniformHypergraph s (Fin n) | H.edges = ∅} ⊆
        ({H : UniformHypergraph s (Fin n) |
          ∀ H₀ : UniformHypergraph s (Fin n), H₀.edges ⊆ H.edges →
            (1 - η) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) →
            H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
              (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (3 - 1)))})ᶜ := fun H hH hGood ↦ by
      have hR := hGood H Subset.rfl (by simp [show H.edges = ∅ from hH])
      rw [SimpleGraph.isEdgeRamsey₂_iff] at hR
      let L : H.toHypergraph.primalGraph.EdgeLabeling (Fin 2) :=
        EdgeLabeling.mk (fun _ _ _ ↦ 0) fun _ _ _ ↦ rfl
      have hno : ∀ {u v : Fin n}, H.toHypergraph.primalGraph.Adj u v → False := fun hadj ↦ by
        have := (toHypergraph_primalGraph_adj.mp hadj).2; simp [show H.edges = ∅ from hH] at this
      rcases hR L with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact hno (L.labelGraph_le (f.toHom.map_adj (by simp [Fin.ext_iff] :
          (⊤ : SimpleGraph (Fin s)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩)))
      · exact hno (L.labelGraph_le (f.toHom.map_adj
          (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)))
    have hprob := hpow_empty.trans (measureReal_mono hsub)
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hprob
    linarith
  exact ⟨p, fun _ ↦ rfl, hev_thresh, hev_prob, fun htend ↦ by
    linarith [le_of_tendsto htend hev_prob, Real.exp_pos (-2 * C)]⟩

end Papers.arxiv_2511_02963

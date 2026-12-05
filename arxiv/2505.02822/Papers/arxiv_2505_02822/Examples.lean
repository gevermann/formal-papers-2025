module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Breuer, Caroline J Klivans, "The
   Arboricity Polynomial", arXiv:2505.02822, https://arxiv.org/abs/2505.02822. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2505_02822.ArboricityPoly
public import Papers.arxiv_2505_02822.Defs

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Examples, Cycle Graphs, and Failure of Deletion–Contraction

Formalization of Examples 2.5–2.7 and Sections 4.1–4.2 of Felix Breuer and Caroline J. Klivans,
*The Arboricity Polynomial*
(`arXiv:2505.02822`), under standard Lean axioms.

## Main declarations

- **Acyclic graphs**: `arboricityPoly_cycleMatroid_of_isAcyclic`.
- **Cycle graphs**: `stirling_descPochhammer_Icc_two`, `cycleMatroid_cycleGraph_indep_iff`,
  `cycleMatroid_cycleGraph_three_indep_of_ncard_le_two`, `arboricityCount_cycleGraph`,
  `arboricityPoly_cycleGraph`, `arboricityPoly_cycleGraph_eq_sum_stirling`,
  `arboricityCount_cycleGraph_three_fCoeff`.
- **Deletion, contraction, and non-recursion**: `arboricityPoly_cycleGraph_deleteEdges`,
  `arboricityCount_cycleGraph_contractEdges`, `arboricityPoly_cycleGraph_contractEdges`,
  `arboricityPoly_cycleGraph_three`, `arboricityPoly_cycleGraph_three_evals`,
  `arboricityPoly_cycleGraph_four_eval_three`, `arboricityCount_cycleGraph_four_eval_three`,
  `arboricityPoly_cycleGraph_deleteEdges_ne_pow`, `cycleGraph_arboricityPoly_ne_linearComb`,
  `arboricityPoly_cycleGraph_ne_linearComb`, `cycleGraph_eval_ne_add_or_sub`,
  `arboricityPoly_cycleGraph_eval_ne_add_or_sub`, `arboricityPoly_cycleGraph_eval_two_add_eq`.
- **Uniform matroids $U_{2,3}, U_{2,4}, U_{2,5}$**: `arboricityCount_unif_two_of_le_five`,
  `arboricityPoly_unif_two_three`, `arboricityPoly_unif_two_four`,
  `arboricityPoly_unif_two_five`, `unif_two_three_isIso_cycleGraph_three`,
  `not_isGraphic_unif_two_four`, `not_isGraphic_unif_two_five`.

## Source correspondence

Source file: `Arborarxiv.tex` (`arXiv:2505.02822`):
- Example `ex:allfree` (Section 2): `arboricityPoly_cycleMatroid_of_isAcyclic`.
- Example `ex:c3` (Section 2): `cycleMatroid_cycleGraph_three_indep_of_ncard_le_two`,
  `arboricityPoly_cycleGraph_three`, `arboricityPoly_cycleGraph_three_evals`,
  `arboricityPoly_cycleGraph_eval_ne_add_or_sub`.
- Uniform matroids `U_{2,3}, U_{2,4}, U_{2,5}` (Section 2): `arboricityPoly_unif_two_three`,
  `arboricityPoly_unif_two_four`, `arboricityPoly_unif_two_five`,
  `unif_two_three_isIso_cycleGraph_three`, `not_isGraphic_unif_two_four`,
  `not_isGraphic_unif_two_five`.
- Proposition `prop:cycles` (Section 4.1): `stirling_descPochhammer_Icc_two`,
  `arboricityCount_cycleGraph`, `arboricityPoly_cycleGraph`,
  `arboricityPoly_cycleGraph_eq_sum_stirling`, `arboricityCount_cycleGraph_three_fCoeff`.
- Section 4.2 (`sec:condel`): `arboricityPoly_cycleGraph_deleteEdges`,
  `arboricityPoly_cycleGraph_contractEdges`, `arboricityPoly_cycleGraph_four_eval_three`,
  `arboricityCount_cycleGraph_four_eval_three`, `arboricityPoly_cycleGraph_ne_linearComb`,
  `arboricityPoly_cycleGraph_eval_ne_add_or_sub`.

## Formalization Notes

All references below are to the compiled text of `Arborarxiv.tex`:
- Section 4.2 (`sec:condel`): the displayed evaluations at $k = 3$ for $C_4 - e$ and $C_4 / e$ are
  swapped: $\mathcal{A}_{M(C_4 - e)}(3) = 3^3 = 27$ (printed as $24$) and
  $\mathcal{A}_{M(C_4 / e)}(3) = 3^3 - 3 = 24$ (printed as $27$) (verified in
  `arboricityPoly_cycleGraph_four_eval_three`, `arboricityCount_cycleGraph_four_eval_three`, and
  `arboricityPoly_cycleGraph_four_errata_witness`).
- Section 4.2 (`sec:condel`): $\mathcal{A}_{M(C_n - e)}(k)$ is printed as $k^n$ instead of
  $k^{n - 1}$, and the same $k^n$ misprint appears in the displayed inequality
  $(k^n - k) \neq k^n \pm (k^{n-1} - k)$. Deleting an edge from $C_n$ ($n \ge 3$) yields a tree on
  $n - 1$ edges, giving $k^{n - 1}$ (`arboricityPoly_cycleGraph_deleteEdges`, refuted for $k^n$ in
  `arboricityPoly_cycleGraph_deleteEdges_ne_pow`), and the corrected pointwise inequality holds for
  all integers $k \ge 1$ with $k \neq 2$ (`arboricityPoly_cycleGraph_eval_ne_add_or_sub`, with
  equality for $+$ at $k = 2$ in `arboricityPoly_cycleGraph_eval_two_add_eq`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_02822

private lemma card_coe_eq_ncard {α : Type*} (s : Set α) [Fintype s] :
    Fintype.card s = s.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-! ### 1. Acyclic Graphs -/

/-- For a finite acyclic simple graph `G`, `arboricityPoly (Graph.ofSimpleGraph G).cycleMatroid`
equals `X ^ |E(G)|`. -/
theorem arboricityPoly_cycleMatroid_of_isAcyclic {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) :
    arboricityPoly (Graph.ofSimpleGraph G).cycleMatroid = Polynomial.X ^ G.edgeSet.ncard := by
  refine (eq_arboricityPoly_of_eval_natCast _ (Polynomial.X ^ G.edgeSet.ncard) fun k ↦ ?_).symm
  rw [Polynomial.eval_pow, Polynomial.eval_X,
    arboricityCount_cycleMatroid_of_isAcyclic G hG k, Nat.cast_pow]

/-! ### 2. Cycle Graphs -/

/-- Helper for single-circuit matroids on a finite nonempty ground set: if a subset of `M.E` is
independent iff it is a proper subset of `M.E`, then `arboricityCount M k = k ^ M.E.ncard - k`. -/
private lemma arboricityCount_of_indep_iff_ssubset {α : Type*} (M : Matroid α) [M.Finite]
    (hE : M.E.Nonempty) (hInd : ∀ I ⊆ M.E, M.Indep I ↔ I ≠ M.E) (k : ℕ) :
    arboricityCount M k = k ^ M.E.ncard - k := by
  classical
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  have hcardE : Fintype.card M.E = M.E.ncard := card_coe_eq_ncard M.E
  have hcov : ∀ g : M.E → Fin k, IsIndepCover M k g ↔ ¬ ∃ t : Fin k, ∀ x : M.E, g x = t := by
    intro g
    rw [isIndepCover_iff]
    constructor
    · rintro hg ⟨t, ht⟩
      have hset : {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} = M.E := Set.ext fun e ↦
        ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, ht ⟨e, he⟩⟩⟩
      exact ((hInd M.E Set.Subset.rfl).mp (by rw [← hset]; exact hg t)) rfl
    · intro hnot t
      have hsub : {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} ⊆ M.E := fun _ ⟨he, _⟩ ↦ he
      refine (hInd _ hsub).mpr fun heq ↦ hnot ⟨t, fun ⟨e, he⟩ ↦ ?_⟩
      have he' : e ∈ {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} := heq.symm ▸ he
      exact he'.2
  have hcompl := Fintype.card_subtype_compl (fun g : M.E → Fin k ↦ ∃ t : Fin k, ∀ x : M.E, g x = t)
  have hconst_eqv : {g : M.E → Fin k // ∃ t : Fin k, ∀ x : M.E, g x = t} ≃ Fin k :=
    { toFun := fun g ↦ g.1 ⟨hE.some, hE.some_mem⟩
      invFun := fun t ↦ ⟨fun _ ↦ t, t, fun _ ↦ rfl⟩
      left_inv := fun ⟨g, t, ht⟩ ↦ Subtype.ext <| funext fun x ↦ by
        dsimp only
        exact (ht ⟨hE.some, hE.some_mem⟩).trans (ht x).symm
      right_inv := fun _ ↦ rfl }
  have hsub_eqv : {g : M.E → Fin k // IsIndepCover M k g} ≃
      {g : M.E → Fin k // ¬ ∃ t : Fin k, ∀ x : M.E, g x = t} :=
    Equiv.subtypeEquiv (Equiv.refl _) hcov
  rw [arboricityCount_def, Nat.card_eq_fintype_card, Fintype.card_congr hsub_eqv, hcompl,
    Fintype.card_fun, hcardE, Fintype.card_fin, Fintype.card_congr hconst_eqv, Fintype.card_fin]

private lemma arboricityPoly_of_indep_iff_ssubset {α : Type*} (M : Matroid α) [M.Finite]
    (hE : M.E.Nonempty) (hInd : ∀ I ⊆ M.E, M.Indep I ↔ I ≠ M.E) :
    arboricityPoly M = Polynomial.X ^ M.E.ncard - Polynomial.X := by
  have hpos : 1 ≤ M.E.ncard := by
    rw [← Set.ncard_pos M.ground_finite] at hE
    exact hE
  refine (eq_arboricityPoly_of_eval_natCast M (Polynomial.X ^ M.E.ncard - Polynomial.X)
    fun k ↦ ?_).symm
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    arboricityCount_of_indep_iff_ssubset M hE hInd k]
  have hkle : k ≤ k ^ M.E.ncard := by
    cases k with
    | zero => simp
    | succ m =>
      calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
        _ ≤ (m + 1) ^ M.E.ncard := Nat.pow_le_pow_right (Nat.succ_pos m) hpos
  rw [Nat.cast_sub hkle, Nat.cast_pow]

/-- In the cycle matroid of `SimpleGraph.cycleGraph n` (`3 ≤ n`), a subset `I` of edges is
independent if and only if it is a proper subset of `(SimpleGraph.cycleGraph n).edgeSet`. -/
theorem cycleMatroid_cycleGraph_indep_iff {n : ℕ} (hn : 3 ≤ n) {I : Set (Sym2 (Fin n))}
    (hIE : I ⊆ (SimpleGraph.cycleGraph n).edgeSet) :
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid.Indep I ↔
      I ≠ (SimpleGraph.cycleGraph n).edgeSet := by
  have hI_iff : (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid.Indep I ↔
      (SimpleGraph.fromEdgeSet I).IsAcyclic := by
    rw [Graph.cycleMatroid_indep_iff, and_iff_right (by simpa using hIE)]
    have heq : ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).restrict I) =
        Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet I) := by
      refine Graph.ext (by simp) fun e u v ↦ ?_
      simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_sdiff]
      constructor
      · rintro ⟨heI, rfl, heG⟩
        exact ⟨rfl, heI, (SimpleGraph.cycleGraph n).not_isDiag_of_mem_edgeSet heG⟩
      · rintro ⟨rfl, heI, -⟩
        exact ⟨heI, rfl, hIE heI⟩
    rw [heq, Graph.isForest_ofSimpleGraph_iff]
  rw [hI_iff]
  constructor
  · intro hAcyc heq
    rw [heq, SimpleGraph.fromEdgeSet_edgeSet] at hAcyc
    exact SimpleGraph.not_isAcyclic_cycleGraph hn hAcyc
  · intro hne
    have hss : I ⊂ (SimpleGraph.cycleGraph n).edgeSet := ssubset_of_subset_of_ne hIE hne
    obtain ⟨e, heE, heI⟩ := Set.exists_of_ssubset hss
    have hle : SimpleGraph.fromEdgeSet I ≤ (SimpleGraph.cycleGraph n).deleteEdges {e} := by
      intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨(SimpleGraph.cycleGraph n).mem_edgeSet.mp (hIE huv.1), fun hmem ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hmem
      exact heI (hmem ▸ huv.1)
    exact (PaperLib.SimpleGraph.isAcyclic_cycleGraph_deleteEdges_singleton hn heE).anti hle

/-- In `M(C_3)`, every edge subset of cardinality at most `2` is independent. -/
theorem cycleMatroid_cycleGraph_three_indep_of_ncard_le_two {I : Set (Sym2 (Fin 3))}
    (hIE : I ⊆ (SimpleGraph.cycleGraph 3).edgeSet) (hcard : I.ncard ≤ 2) :
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).cycleMatroid.Indep I := by
  refine (cycleMatroid_cycleGraph_indep_iff (by decide) hIE).mpr fun heq ↦ ?_
  have h3 : (SimpleGraph.cycleGraph 3).edgeSet.ncard = 3 := by
    rw [← (SimpleGraph.cycleGraph 3).coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_cycleGraph (by decide)]
  subst heq
  omega

/-- The number of `k`-independent covers of the cycle matroid of `SimpleGraph.cycleGraph n`
(`3 ≤ n`) is `k ^ n - k`. -/
theorem arboricityCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    arboricityCount (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid k =
      k ^ n - k := by
  let G := SimpleGraph.cycleGraph n
  have hcard : (Graph.ofSimpleGraph G).cycleMatroid.E.ncard = n := by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph, ← G.coe_edgeFinset,
      Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_cycleGraph hn]
  have hne : (Graph.ofSimpleGraph G).cycleMatroid.E.Nonempty := by
    rw [← Set.ncard_pos (Graph.ofSimpleGraph G).cycleMatroid.ground_finite, hcard]
    omega
  rw [arboricityCount_of_indep_iff_ssubset _ hne (fun I hIE ↦ by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph] at hIE ⊢
    exact cycleMatroid_cycleGraph_indep_iff hn hIE), hcard]

/-- Stirling–Pochhammer identity for `1 ≤ n`:
$\sum_{m = 2}^n \genfrac{\{}{\}}{0pt}{}{n}{m} X^{\underline{m}} = X^n - X$. -/
theorem stirling_descPochhammer_Icc_two {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 2 n, (Nat.stirlingSecond n m : ℤ) • descPochhammer ℤ m =
      Polynomial.X ^ n - Polynomial.X := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := X_pow_eq_sum_stirlingSecond_descPochhammer ℤ (r + 1)
  have h0 : 0 ∈ Finset.range (r + 2) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ (Finset.range (r + 2)).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
  have herase : ((Finset.range (r + 2)).erase 0).erase 1 = Finset.Icc 2 (r + 1) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1, herase,
    Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_smul, zero_add,
    Nat.stirlingSecond_one_right, Nat.cast_one, one_smul, descPochhammer_one] at h
  exact eq_sub_of_add_eq' h.symm

/-- For `3 ≤ n`, the arboricity polynomial of the cycle matroid of `SimpleGraph.cycleGraph n` is
`X ^ n - X`. -/
theorem arboricityPoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    arboricityPoly (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid =
      Polynomial.X ^ n - Polynomial.X := by
  let G := SimpleGraph.cycleGraph n
  have hcard : (Graph.ofSimpleGraph G).cycleMatroid.E.ncard = n := by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph, ← G.coe_edgeFinset,
      Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_cycleGraph hn]
  have hne : (Graph.ofSimpleGraph G).cycleMatroid.E.Nonempty := by
    rw [← Set.ncard_pos (Graph.ofSimpleGraph G).cycleMatroid.ground_finite, hcard]
    omega
  rw [arboricityPoly_of_indep_iff_ssubset _ hne (fun I hIE ↦ by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph] at hIE ⊢
    exact cycleMatroid_cycleGraph_indep_iff hn hIE), hcard]

/-- Alternative Stirling expansion form for the cycle graph: for `3 ≤ n`, `arboricityPoly` of
`M(C_n)` equals `∑ m ∈ Finset.Icc 2 n, (Nat.stirlingSecond n m : ℤ) • descPochhammer ℤ m`. -/
theorem arboricityPoly_cycleGraph_eq_sum_stirling {n : ℕ} (hn : 3 ≤ n) :
    arboricityPoly (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid =
      ∑ m ∈ Finset.Icc 2 n, (Nat.stirlingSecond n m : ℤ) • descPochhammer ℤ m :=
  (arboricityPoly_cycleGraph hn).trans (stirling_descPochhammer_Icc_two (by omega)).symm

/-- Explicit ordered-set-partition `f`-vector and binomial expansion for `M(C_3)`:
there exists an isomorphic matroid `N : Matroid (Fin 3)` (`N.E = Set.univ`) with `6` two-block and
`6` three-block ordered set partitions into independent sets (12 in total), giving
`A_{M(C_3)}(k) = 6 * k.choose 2 + 6 * k.choose 3 = k^3 - k`. -/
theorem arboricityCount_cycleGraph_three_fCoeff :
    let M := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).cycleMatroid
    ∃ N : Matroid (Fin 3), N.E = Set.univ ∧ M.IsIso N ∧
      fCoeff (arboricitySchedule N) 0 = 0 ∧
      fCoeff (arboricitySchedule N) 1 = 0 ∧
      fCoeff (arboricitySchedule N) 2 = 6 ∧
      fCoeff (arboricitySchedule N) 3 = 6 ∧
      ∀ k : ℕ, arboricityCount M k = 6 * k.choose 2 + 6 * k.choose 3 := by
  intro M
  have hMcard : M.E.ncard = 3 := by
    rw [Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph,
      ← (SimpleGraph.cycleGraph 3).coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_cycleGraph (by decide)]
  obtain ⟨N', hN'E, hIso', _⟩ := exists_schedulingPoly_eq_map_arboricityPoly M
  let e : Fin M.E.ncard ≃ Fin 3 := finCongr hMcard
  let N : Matroid (Fin 3) := N'.mapEquiv e
  have hNE : N.E = Set.univ := by simp [N, hN'E]
  let e3 : N'.E ≃ N.E :=
    { toFun := fun x ↦ ⟨e x.1, hNE ▸ Set.mem_univ _⟩
      invFun := fun y ↦ ⟨e.symm y.1, hN'E ▸ Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hIso2 : N'.IsIso N := ⟨Matroid.Iso.ofForallIndep e3 fun I ↦ by
    have himg : (Subtype.val : N.E → Fin 3) '' (e3 '' I) = e '' (Subtype.val '' I) := by
      ext j
      simp only [Set.mem_image, e3]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxj⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, hxj⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hxj⟩ ↦ ⟨⟨e x.1, hNE ▸ Set.mem_univ _⟩, ⟨x, hx, rfl⟩, hxj⟩⟩
    dsimp only [N]
    rw [Matroid.mapEquiv_indep_iff, himg, Equiv.symm_image_image]⟩
  have hIso : M.IsIso N := hIso'.trans hIso2
  have hc : ∀ k, arboricityCount N k = k ^ 3 - k := fun k ↦ by
    rw [← IsIso.arboricityCount_eq hIso k]
    exact arboricityCount_cycleGraph (by decide) k
  have hf0 : fCoeff (arboricitySchedule N) 0 = 0 := fCoeff_zero_of_pos _ (by decide)
  have hf1 : fCoeff (arboricitySchedule N) 1 = 0 := by
    have h1 := hc 1
    rw [arboricityCount_eq_schedulingCount hNE 1, schedulingCount_eq_sum_fCoeff_mul_choose] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf0] at h1
    norm_num at h1
    omega
  have hf2 : fCoeff (arboricitySchedule N) 2 = 6 := by
    have h2 := hc 2
    rw [arboricityCount_eq_schedulingCount hNE 2, schedulingCount_eq_sum_fCoeff_mul_choose] at h2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf0, hf1] at h2
    norm_num at h2
    omega
  have hf3 : fCoeff (arboricitySchedule N) 3 = 6 := by
    have h3 := hc 3
    rw [arboricityCount_eq_schedulingCount hNE 3, schedulingCount_eq_sum_fCoeff_mul_choose] at h3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf0, hf1,
      hf2] at h3
    norm_num at h3
    omega
  refine ⟨N, hNE, hIso, hf0, hf1, hf2, hf3, fun k ↦ ?_⟩
  rw [IsIso.arboricityCount_eq hIso k, arboricityCount_eq_schedulingCount hNE k,
    schedulingCount_eq_sum_fCoeff_mul_choose]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hf0, hf1, hf2,
    hf3]
  ring

/-! ### 3. Deletion, Contraction, and Failure of Tutte Recursion -/

/-- Deleting an edge from `SimpleGraph.cycleGraph n` (`3 ≤ n`) yields a forest on `n - 1` edges, so
its arboricity polynomial is `X ^ (n - 1)`. -/
theorem arboricityPoly_cycleGraph_deleteEdges {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet) :
    arboricityPoly
        (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph n).deleteEdges {e})).cycleMatroid =
      Polynomial.X ^ (n - 1) := by
  have hAcyc := PaperLib.SimpleGraph.isAcyclic_cycleGraph_deleteEdges_singleton hn he
  have hcard : (((SimpleGraph.cycleGraph n).deleteEdges {e}).edgeSet).ncard = n - 1 := by
    rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he,
      ← (SimpleGraph.cycleGraph n).coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_cycleGraph hn]
  rw [arboricityPoly_cycleMatroid_of_isAcyclic _ hAcyc, hcard]

private lemma cycleMatroid_cycleGraph_contractEdges_indep_iff {n : ℕ} (hn : 3 ≤ n)
    {e : Sym2 (Fin n)} (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet)
    {I : Set (Sym2 (Fin n))} (hIE : I ⊆ (SimpleGraph.cycleGraph n).edgeSet \ {e}) :
    ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).contractEdges {e}).cycleMatroid.Indep I ↔
      I ≠ (SimpleGraph.cycleGraph n).edgeSet \ {e} := by
  let M := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid
  have hne_s : ({e} : Set (Sym2 (Fin n))) ≠ (SimpleGraph.cycleGraph n).edgeSet := fun h ↦ by
    have hc := congrArg Set.ncard h
    rw [Set.ncard_singleton, ← (SimpleGraph.cycleGraph n).coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_cycleGraph hn] at hc
    omega
  have he_nonloop : M.IsNonloop e := by
    rw [← Matroid.indep_singleton]
    exact (cycleMatroid_cycleGraph_indep_iff hn (Set.singleton_subset_iff.mpr he)).mpr hne_s
  rw [Graph.cycleMatroid_contractEdges, he_nonloop.contractElem_indep_iff]
  have heI : e ∉ I := fun h ↦ (hIE h).2 rfl
  rw [and_iff_right heI, cycleMatroid_cycleGraph_indep_iff hn
    (Set.insert_subset he (hIE.trans Set.sdiff_subset))]
  constructor
  · intro hne heq
    apply hne
    rw [heq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he]
  · intro hne heq
    apply hne
    have hdiff : insert e I \ {e} = (SimpleGraph.cycleGraph n).edgeSet \ {e} :=
      congrArg (· \ {e}) heq
    have hdiff' : insert e I \ {e} = I := by
      ext x
      simp [heI]
    rwa [hdiff'] at hdiff

/-- The number of `k`-independent covers of `M(C_n / e)` (`3 ≤ n`) is `k ^ (n - 1) - k`. -/
theorem arboricityCount_cycleGraph_contractEdges {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet) (k : ℕ) :
    arboricityCount
        ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).contractEdges {e}).cycleMatroid k =
      k ^ (n - 1) - k := by
  let G := Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)
  have hE : (G.contractEdges {e}).cycleMatroid.E = (SimpleGraph.cycleGraph n).edgeSet \ {e} := by
    simp [G]
  have hcard : (G.contractEdges {e}).cycleMatroid.E.ncard = n - 1 := by
    rw [hE, Set.ncard_sdiff_singleton_of_mem he, ← (SimpleGraph.cycleGraph n).coe_edgeFinset,
      Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_cycleGraph hn]
  have hne : (G.contractEdges {e}).cycleMatroid.E.Nonempty := by
    rw [← Set.ncard_pos (G.contractEdges {e}).cycleMatroid.ground_finite, hcard]
    omega
  rw [arboricityCount_of_indep_iff_ssubset _ hne (fun I hIE ↦ by
    rw [hE] at hIE ⊢
    exact cycleMatroid_cycleGraph_contractEdges_indep_iff hn he hIE), hcard]

/-- Contracting an edge `e` in `SimpleGraph.cycleGraph n` (`3 ≤ n`) yields a cycle matroid with
arboricity polynomial `X ^ (n - 1) - X`. -/
theorem arboricityPoly_cycleGraph_contractEdges {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet) :
    arboricityPoly
        ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).contractEdges {e}).cycleMatroid =
      Polynomial.X ^ (n - 1) - Polynomial.X := by
  let G := Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)
  have hE : (G.contractEdges {e}).cycleMatroid.E = (SimpleGraph.cycleGraph n).edgeSet \ {e} := by
    simp [G]
  have hcard : (G.contractEdges {e}).cycleMatroid.E.ncard = n - 1 := by
    rw [hE, Set.ncard_sdiff_singleton_of_mem he, ← (SimpleGraph.cycleGraph n).coe_edgeFinset,
      Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_cycleGraph hn]
  have hne : (G.contractEdges {e}).cycleMatroid.E.Nonempty := by
    rw [← Set.ncard_pos (G.contractEdges {e}).cycleMatroid.ground_finite, hcard]
    omega
  rw [arboricityPoly_of_indep_iff_ssubset _ hne (fun I hIE ↦ by
    rw [hE] at hIE ⊢
    exact cycleMatroid_cycleGraph_contractEdges_indep_iff hn he hIE), hcard]

/-- Exact arboricity polynomials of $M(C_3)$, $M(C_3 - e)$, and $M(C_3 / e)$. -/
theorem arboricityPoly_cycleGraph_three {e : Sym2 (Fin 3)}
    (he : e ∈ (SimpleGraph.cycleGraph 3).edgeSet) :
    arboricityPoly (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).cycleMatroid =
        Polynomial.X ^ 3 - Polynomial.X ∧
      arboricityPoly
          (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph 3).deleteEdges {e})).cycleMatroid =
        Polynomial.X ^ 2 ∧
      arboricityPoly
          ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).contractEdges {e}).cycleMatroid =
        Polynomial.X ^ 2 - Polynomial.X :=
  ⟨arboricityPoly_cycleGraph (by decide),
    arboricityPoly_cycleGraph_deleteEdges (by decide) he,
    arboricityPoly_cycleGraph_contractEdges (by decide) he⟩

/-- Exact evaluations of $M(C_3)$, $M(C_3 - e)$, and $M(C_3 / e)$ at `k = 1, 2, 3`. -/
theorem arboricityPoly_cycleGraph_three_evals {e : Sym2 (Fin 3)}
    (he : e ∈ (SimpleGraph.cycleGraph 3).edgeSet) :
    let M := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).cycleMatroid
    let Mdel := (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph 3).deleteEdges {e})).cycleMatroid
    let Mcon := ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).contractEdges {e}).cycleMatroid
    ((arboricityPoly M).eval 1 = 0 ∧ (arboricityPoly M).eval 2 = 6 ∧
        (arboricityPoly M).eval 3 = 24) ∧
      ((arboricityPoly Mdel).eval 1 = 1 ∧ (arboricityPoly Mdel).eval 2 = 4 ∧
        (arboricityPoly Mdel).eval 3 = 9) ∧
      ((arboricityPoly Mcon).eval 1 = 0 ∧ (arboricityPoly Mcon).eval 2 = 2 ∧
        (arboricityPoly Mcon).eval 3 = 6) := by
  obtain ⟨hM, hdel, hcon⟩ := arboricityPoly_cycleGraph_three he
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [hM, hdel, hcon] <;> norm_num

/-- Evaluations of $M(C_4)$, $M(C_4 - e)$, and $M(C_4 / e)$ at `k = 3`: `78`, `27`, and `24`. -/
theorem arboricityPoly_cycleGraph_four_eval_three {e : Sym2 (Fin 4)}
    (he : e ∈ (SimpleGraph.cycleGraph 4).edgeSet) :
    let M := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4)).cycleMatroid
    let Mdel := (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph 4).deleteEdges {e})).cycleMatroid
    let Mcon := ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4)).contractEdges {e}).cycleMatroid
    (arboricityPoly M).eval 3 = 78 ∧
      (arboricityPoly Mdel).eval 3 = 27 ∧
      (arboricityPoly Mcon).eval 3 = 24 := by
  have hM := arboricityPoly_cycleGraph (n := 4) (by decide)
  have hdel := arboricityPoly_cycleGraph_deleteEdges (n := 4) (by decide) he
  have hcon := arboricityPoly_cycleGraph_contractEdges (n := 4) (by decide) he
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hM, hdel, hcon] <;> norm_num

/-- Counting-level evaluations of $M(C_4)$, $M(C_4 - e)$, and $M(C_4 / e)$ at `k = 3`. -/
theorem arboricityCount_cycleGraph_four_eval_three :
    let e : Sym2 (Fin 4) := s(0, 1)
    let M := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4)).cycleMatroid
    let Mdel := (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph 4).deleteEdges {e})).cycleMatroid
    let Mcon := ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4)).contractEdges {e}).cycleMatroid
    arboricityCount M 3 = 78 ∧ arboricityCount Mdel 3 = 27 ∧ arboricityCount Mcon 3 = 24 := by
  have he : (s((0 : Fin 4), 1)) ∈ (SimpleGraph.cycleGraph 4).edgeSet :=
    (SimpleGraph.cycleGraph 4).mem_edgeSet.mpr (by decide)
  obtain ⟨h1, h2, h3⟩ := arboricityPoly_cycleGraph_four_eval_three he
  simp_rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, eval_arboricityPoly_natCast] at h1 h2 h3
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Counterexample witness for the swapped $k = 3$ evaluations on $C_4 - e$ and $C_4 / e$:
`arboricityPoly M(C_4 - e)` evaluates to `27 ≠ 24` and `arboricityPoly M(C_4 / e)` evaluates
to `24 ≠ 27`. -/
theorem arboricityPoly_cycleGraph_four_errata_witness :
    let e : Sym2 (Fin 4) := s(0, 1)
    let Mdel := (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph 4).deleteEdges {e})).cycleMatroid
    let Mcon := ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4)).contractEdges {e}).cycleMatroid
    (arboricityPoly Mdel).eval 3 = 27 ∧ (arboricityPoly Mdel).eval 3 ≠ 24 ∧
      (arboricityPoly Mcon).eval 3 = 24 ∧ (arboricityPoly Mcon).eval 3 ≠ 27 := by
  have he : (s((0 : Fin 4), 1)) ∈ (SimpleGraph.cycleGraph 4).edgeSet :=
    (SimpleGraph.cycleGraph 4).mem_edgeSet.mpr (by decide)
  obtain ⟨_, hdel, hcon⟩ := arboricityPoly_cycleGraph_four_eval_three he
  exact ⟨hdel, by omega, hcon, by omega⟩

/-- Counterexample refuting the `k ^ n` formula for `M(C_n - e)`: for every `n ≥ 3` and every
edge `e` of `C_n`, `arboricityPoly M(C_n - e)` is not `X ^ n`, and at every `k ≠ 0, 1` (in
particular every `k ≥ 2`) its value is not `k ^ n`. -/
theorem arboricityPoly_cycleGraph_deleteEdges_ne_pow {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet) :
    arboricityPoly
        (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph n).deleteEdges {e})).cycleMatroid ≠
      (Polynomial.X : Polynomial ℤ) ^ n ∧
      ∀ k : ℤ, k ≠ 0 → k ≠ 1 →
        (arboricityPoly
          (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph n).deleteEdges {e})).cycleMatroid).eval k ≠
          k ^ n := by
  rw [arboricityPoly_cycleGraph_deleteEdges hn he]
  refine ⟨fun h ↦ ?_, fun k hk0 hk1 hk ↦ ?_⟩
  · have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff n) h
    simp at hcoeff
    omega
  · have hpow : k ^ n = k * k ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hk
    rw [hpow] at hk
    have hpow_ne : k ^ (n - 1) ≠ 0 := pow_ne_zero _ hk0
    have hmul : k ^ (n - 1) * 1 = k ^ (n - 1) * k := by linarith
    exact hk1 (mul_left_cancel₀ hpow_ne hmul).symm

/-- **Non-deletion-contraction (polynomial level)**: for every `n ≥ 3` and all `a b : ℤ`,
`X ^ n - X` is never an integer linear combination `a • X ^ (n - 1) + b • (X ^ (n - 1) - X)`. -/
theorem cycleGraph_arboricityPoly_ne_linearComb {n : ℕ} (hn : 3 ≤ n) (a b : ℤ) :
    (Polynomial.X : Polynomial ℤ) ^ n - Polynomial.X ≠
      a • Polynomial.X ^ (n - 1) + b • (Polynomial.X ^ (n - 1) - Polynomial.X) := by
  intro heq
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff n) heq
  have h1n : 1 ≠ n := by omega
  have hsub : n - 1 ≠ n := by omega
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul] at hcoeff
  simp [h1n, hsub.symm] at hcoeff

/-- **Non-deletion-contraction on cycle matroids**: for `n ≥ 3`, `arboricityPoly M(C_n)` is not
any integer linear combination of `arboricityPoly M(C_n - e)` and `arboricityPoly M(C_n / e)`. -/
theorem arboricityPoly_cycleGraph_ne_linearComb {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet) (a b : ℤ) :
    arboricityPoly (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid ≠
      a • arboricityPoly
          (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph n).deleteEdges {e})).cycleMatroid +
        b • arboricityPoly
          ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).contractEdges {e}).cycleMatroid := by
  rw [arboricityPoly_cycleGraph hn, arboricityPoly_cycleGraph_deleteEdges hn he,
    arboricityPoly_cycleGraph_contractEdges hn he]
  exact cycleGraph_arboricityPoly_ne_linearComb hn a b

/-- **Pointwise non-deletion-contraction**: for `n ≥ 3` and `k : ℤ` with `k = 1 ∨ 3 ≤ k`,
`k ^ n - k` equals neither `k ^ (n - 1) + (k ^ (n - 1) - k)` nor
`k ^ (n - 1) - (k ^ (n - 1) - k)`. -/
theorem cycleGraph_eval_ne_add_or_sub {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k = 1 ∨ 3 ≤ k) :
    (k ^ n - k ≠ k ^ (n - 1) + (k ^ (n - 1) - k)) ∧
      (k ^ n - k ≠ k ^ (n - 1) - (k ^ (n - 1) - k)) := by
  have hpow : k ^ n = k * k ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rcases hk with rfl | hk3
  · simp
  · have hpos : 0 < k ^ (n - 1) := pow_pos (by omega) _
    have hge_sq : 9 ≤ k ^ (n - 1) := by
      have h2 : (2 : ℕ) ≤ n - 1 := by omega
      calc (9 : ℤ) = 3 ^ 2 := by norm_num
        _ ≤ k ^ 2 := by nlinarith
        _ ≤ k ^ (n - 1) := pow_le_pow_right₀ (by omega) h2
    have h2lt : 2 * k < k ^ n := by
      rw [hpow]
      nlinarith
    have hadd : k ^ n - k ≠ k ^ (n - 1) + (k ^ (n - 1) - k) := by
      intro h
      have h1 : k * k ^ (n - 1) = 2 * k ^ (n - 1) := by linarith
      nlinarith
    have hsub : k ^ n - k ≠ k ^ (n - 1) - (k ^ (n - 1) - k) := by
      intro h
      linarith
    exact ⟨hadd, hsub⟩

/-- Pointwise failure of deletion–contraction on `M(C_n)` (`n ≥ 3`): for every integer `k ≥ 1`
with `k ≠ 2`, `(arboricityPoly M(C_n)).eval k` equals neither the sum nor the difference of the
evaluations of `M(C_n - e)` and `M(C_n / e)`. -/
theorem arboricityPoly_cycleGraph_eval_ne_add_or_sub {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet) {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2) :
    let M := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid
    let Mdel := (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph n).deleteEdges {e})).cycleMatroid
    let Mcon := ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).contractEdges {e}).cycleMatroid
    ((arboricityPoly M).eval k ≠ (arboricityPoly Mdel).eval k + (arboricityPoly Mcon).eval k) ∧
      ((arboricityPoly M).eval k ≠
        (arboricityPoly Mdel).eval k - (arboricityPoly Mcon).eval k) := by
  dsimp only
  rw [arboricityPoly_cycleGraph hn, arboricityPoly_cycleGraph_deleteEdges hn he,
    arboricityPoly_cycleGraph_contractEdges hn he]
  simpa using cycleGraph_eval_ne_add_or_sub hn (by omega)

/-- At `k = 2`, `M(C_n)` satisfies the additive relation pointwise:
`(arboricityPoly M(C_n)).eval 2 = (arboricityPoly M(C_n - e)).eval 2 + (M(C_n / e)).eval 2`,
explaining why `k ≠ 2` is sharp in the pointwise inequality. -/
theorem arboricityPoly_cycleGraph_eval_two_add_eq {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.cycleGraph n).edgeSet) :
    let M := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).cycleMatroid
    let Mdel := (Graph.ofSimpleGraph ((SimpleGraph.cycleGraph n).deleteEdges {e})).cycleMatroid
    let Mcon := ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).contractEdges {e}).cycleMatroid
    (arboricityPoly M).eval 2 = (arboricityPoly Mdel).eval 2 + (arboricityPoly Mcon).eval 2 := by
  dsimp only
  rw [arboricityPoly_cycleGraph hn, arboricityPoly_cycleGraph_deleteEdges hn he,
    arboricityPoly_cycleGraph_contractEdges hn he]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  linarith

/-! ### 4. Uniform Matroids $U_{2,3}, U_{2,4}, U_{2,5}$ -/

private noncomputable def badMapsUnifTwoEquiv {n k : ℕ} (hn : n ≤ 5) :
    {f : Fin n → Fin k // ¬ ∀ t : Fin k, (Finset.univ.filter fun i ↦ f i = t).card ≤ 2} ≃
      Σ S : {S : Finset (Fin n) // 3 ≤ S.card},
        Σ t : Fin k, ({x : Fin n // x ∉ S.1} → {c : Fin k // c ≠ t}) := by
  classical
  have hex : ∀ f : Fin n → Fin k,
      (¬ ∀ t : Fin k, (Finset.univ.filter fun i ↦ f i = t).card ≤ 2) →
      ∃ t : Fin k, 3 ≤ (Finset.univ.filter fun i ↦ f i = t).card := fun f hf ↦ by
    push Not at hf
    obtain ⟨t, ht⟩ := hf
    exact ⟨t, ht⟩
  have huniq : ∀ (S : Finset (Fin n)) (t : Fin k)
      (h : {x : Fin n // x ∉ S} → {c : Fin k // c ≠ t}),
      3 ≤ S.card →
      ∀ t' : Fin k,
        3 ≤ (Finset.univ.filter fun i ↦
          (if hx : i ∈ S then t else (h ⟨i, hx⟩).1) = t').card → t' = t := by
    intro S t h hS t' ht'
    by_contra hne
    let f : Fin n → Fin k := fun i ↦ if hx : i ∈ S then t else (h ⟨i, hx⟩).1
    let T := Finset.univ.filter fun i ↦ f i = t'
    have hdisj : Disjoint S T := Finset.disjoint_left.2 fun i hiS hiT ↦ by
      have hf : f i = t' := (Finset.mem_filter.1 hiT).2
      have hft : f i = t := by simp [f, hiS]
      exact hne (hf.symm.trans hft)
    have hcard_union := Finset.card_union_of_disjoint hdisj
    have hle_univ : (S ∪ T).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fin] at hle_univ
    have hT3 : 3 ≤ T.card := ht'
    omega
  refine Equiv.ofBijective (fun f ↦ ?_) ⟨?_, ?_⟩
  · let t := (hex f.1 f.2).choose
    let S := Finset.univ.filter fun i ↦ f.1 i = t
    have hS : 3 ≤ S.card := (hex f.1 f.2).choose_spec
    exact ⟨⟨S, hS⟩, t, fun x ↦
      ⟨f.1 x.1, fun hft ↦ x.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hft⟩)⟩⟩
  · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
    have hf1_eq : (fun i : Fin n ↦
        if hx : i ∈ Finset.univ.filter (fun j ↦ f₁ j = (hex f₁ hf₁).choose) then
          (hex f₁ hf₁).choose
        else f₁ i) = f₁ := funext fun i ↦ by
      split_ifs with h
      · exact (Finset.mem_filter.1 h).2.symm
      · rfl
    have hf2_eq : (fun i : Fin n ↦
        if hx : i ∈ Finset.univ.filter (fun j ↦ f₂ j = (hex f₂ hf₂).choose) then
          (hex f₂ hf₂).choose
        else f₂ i) = f₂ := funext fun i ↦ by
      split_ifs with h
      · exact (Finset.mem_filter.1 h).2.symm
      · rfl
    have hrec := congrArg (fun p : Σ S : {S : Finset (Fin n) // 3 ≤ S.card},
        Σ t : Fin k, ({x : Fin n // x ∉ S.1} → {c : Fin k // c ≠ t}) ↦
      fun i : Fin n ↦ if hx : i ∈ p.1.1 then p.2.1 else (p.2.2 ⟨i, hx⟩).1) hEq
    dsimp only at hrec
    rw [hf1_eq, hf2_eq] at hrec
    exact Subtype.ext hrec
  · rintro ⟨⟨S, hS⟩, t, h⟩
    let f : Fin n → Fin k := fun i ↦ if hx : i ∈ S then t else (h ⟨i, hx⟩).1
    have hfilter_t : Finset.univ.filter (fun i ↦ f i = t) = S := Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
      · exact ⟨fun hft ↦ ((h ⟨i, hi⟩).2 hft).elim, fun h' ↦ (hi h').elim⟩
    have hf_bad : ¬ ∀ c : Fin k, (Finset.univ.filter fun i ↦ f i = c).card ≤ 2 := fun hall ↦ by
      have ht2 := hall t
      rw [hfilter_t] at ht2
      omega
    refine ⟨⟨f, hf_bad⟩, ?_⟩
    have ht_eq : (hex f hf_bad).choose = t :=
      huniq S t h hS _ (hex f hf_bad).choose_spec
    have hS_eq : (Finset.univ.filter fun i ↦ f i = (hex f hf_bad).choose) = S := by
      rw [ht_eq, hfilter_t]
    have hsigma :
        ∀ {S' S₀ : {S : Finset (Fin n) // 3 ≤ S.card}} {t' t₀ : Fin k}
          (g₁ : {x : Fin n // x ∉ S'.1} → {c : Fin k // c ≠ t'})
          (g₂ : {x : Fin n // x ∉ S₀.1} → {c : Fin k // c ≠ t₀}),
          S'.1 = S₀.1 → t' = t₀ →
          (∀ (x : Fin n) (hx₁ : x ∉ S'.1) (hx₂ : x ∉ S₀.1),
            (g₁ ⟨x, hx₁⟩).1 = (g₂ ⟨x, hx₂⟩).1) →
          (⟨S', t', g₁⟩ : Σ S : {S : Finset (Fin n) // 3 ≤ S.card},
            Σ t : Fin k, ({x : Fin n // x ∉ S.1} → {c : Fin k // c ≠ t})) = ⟨S₀, t₀, g₂⟩ := by
      rintro ⟨S', hS'⟩ ⟨S₀, hS₀⟩ t' t₀ g₁ g₂ hSeq hteq hfun
      dsimp only at hSeq
      subst hSeq hteq
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun ⟨x, hx⟩ ↦
        Subtype.ext (hfun x hx hx)))))
    refine hsigma _ _ hS_eq ht_eq fun x hx₁ hx₂ ↦ ?_
    change f x = (h ⟨x, hx₂⟩).1
    simp [f, hx₂]

/-- Exact formula for `arboricityCount (Matroid.unif 2 n) k` when `n ≤ 5`. -/
theorem arboricityCount_unif_two_of_le_five {n : ℕ} (hn : n ≤ 5) (k : ℕ) :
    arboricityCount (Matroid.unif 2 n) k =
      k ^ n - ∑ m ∈ Finset.Icc 3 n, n.choose m * (k * (k - 1) ^ (n - m)) := by
  classical
  have hgood : {g : (Matroid.unif 2 n).E → Fin k // IsIndepCover (Matroid.unif 2 n) k g} ≃
      {f : Fin n → Fin k // ∀ t : Fin k, (Finset.univ.filter fun i ↦ f i = t).card ≤ 2} :=
    { toFun := fun g ↦ ⟨fun i ↦ g.1 ⟨i, Set.mem_univ i⟩, fun t ↦ by
        have hind := (isIndepCover_iff.mp g.2) t
        rw [Matroid.unif_indep_iff] at hind
        have hcoe : ((Finset.univ.filter fun i ↦ g.1 ⟨i, Set.mem_univ i⟩ = t : Finset (Fin n)) :
            Set (Fin n)) = {e | ∃ he : e ∈ (Matroid.unif 2 n).E, g.1 ⟨e, he⟩ = t} := by
          ext i
          rw [Finset.mem_coe, Finset.mem_filter]
          simp [Matroid.unif_ground]
        have henc := Set.encard_coe_eq_coe_finsetCard
          (Finset.univ.filter fun i ↦ g.1 ⟨i, Set.mem_univ i⟩ = t)
        rw [hcoe] at henc
        rw [henc] at hind
        exact_mod_cast hind⟩
      invFun := fun f ↦ ⟨fun x ↦ f.1 x.1, fun t ↦ by
        rw [Matroid.unif_indep_iff]
        have hcoe : ((Finset.univ.filter fun i ↦ f.1 i = t : Finset (Fin n)) :
            Set (Fin n)) = {e | ∃ he : e ∈ (Matroid.unif 2 n).E, f.1 e = t} := by
          ext i
          rw [Finset.mem_coe, Finset.mem_filter]
          simp [Matroid.unif_ground]
        have henc := Set.encard_coe_eq_coe_finsetCard (Finset.univ.filter fun i ↦ f.1 i = t)
        rw [hcoe] at henc
        change {e | ∃ (_ : e ∈ (Matroid.unif 2 n).E), f.1 e = t}.encard ≤ ↑2
        rw [henc]
        exact_mod_cast f.2 t⟩
      left_inv := fun g ↦ Subtype.ext <| funext fun ⟨x, hx⟩ ↦ rfl
      right_inv := fun f ↦ Subtype.ext <| funext fun x ↦ rfl }
  have hcompl := Fintype.card_subtype_compl
    (fun f : Fin n → Fin k ↦ ∀ t : Fin k, (Finset.univ.filter fun i ↦ f i = t).card ≤ 2)
  have hbad : Fintype.card
      {f : Fin n → Fin k // ¬ ∀ t : Fin k, (Finset.univ.filter fun i ↦ f i = t).card ≤ 2} =
      ∑ m ∈ Finset.Icc 3 n, n.choose m * (k * (k - 1) ^ (n - m)) := by
    rw [Fintype.card_congr (badMapsUnifTwoEquiv hn), Fintype.card_sigma]
    have hfib : ∀ S : {S : Finset (Fin n) // 3 ≤ S.card},
        Fintype.card (Σ t : Fin k, ({x : Fin n // x ∉ S.1} → {c : Fin k // c ≠ t})) =
          k * (k - 1) ^ (n - S.1.card) := fun S ↦ by
      rw [Fintype.card_sigma]
      have hterm : ∀ t : Fin k,
          Fintype.card ({x : Fin n // x ∉ S.1} → {c : Fin k // c ≠ t}) =
            (k - 1) ^ (n - S.1.card) := fun t ↦ by
        rw [Fintype.card_fun]
        have hx : Fintype.card {x : Fin n // x ∉ S.1} = n - S.1.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        have hc : Fintype.card {c : Fin k // c ≠ t} = k - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin]
          simp
        rw [hx, hc]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hfib]
    rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) ↦ 3 ≤ S.card)
      (fun S ↦ by simp) (fun S ↦ k * (k - 1) ^ (n - S.card))]
    have hmaps : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ 3 ≤ S.card),
        S.card ∈ Finset.Icc 3 n := fun S hS ↦ by
      rw [Finset.mem_filter] at hS
      exact Finset.mem_Icc.mpr ⟨hS.2, (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hpow : (Finset.univ.filter (fun S : Finset (Fin n) ↦ 3 ≤ S.card)).filter
        (fun S ↦ S.card = m) = (Finset.univ : Finset (Fin n)).powersetCard m := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hm.1, h⟩⟩
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.1 hS).2], Finset.sum_const,
      hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hle_good : Fintype.card
      {f : Fin n → Fin k // ∀ t : Fin k, (Finset.univ.filter fun i ↦ f i = t).card ≤ 2} ≤
      k ^ n :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  rw [arboricityCount_def, Nat.card_eq_fintype_card, Fintype.card_congr hgood]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hbad] at hcompl
  omega

/-- Exact arboricity polynomial of $U_{2,3}$: `X ^ 3 - X`. -/
theorem arboricityPoly_unif_two_three :
    arboricityPoly (Matroid.unif 2 3) = Polynomial.X ^ 3 - Polynomial.X := by
  refine (eq_arboricityPoly_of_eval_natCast (Matroid.unif 2 3)
    (Polynomial.X ^ 3 - Polynomial.X) fun k ↦ ?_).symm
  rw [arboricityCount_unif_two_of_le_five (by decide)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.sub_self, pow_zero,
    mul_one, one_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  cases k with
  | zero => simp
  | succ m =>
    have hle : m + 1 ≤ (m + 1) ^ 3 := by
      have : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
      omega
    rw [Nat.cast_sub hle, Nat.cast_pow]

/-- Exact arboricity polynomial of $U_{2,4}$: `X ^ 4 - 4 * X ^ 2 + 3 * X`. -/
theorem arboricityPoly_unif_two_four :
    arboricityPoly (Matroid.unif 2 4) =
      Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 3 * Polynomial.X := by
  refine (eq_arboricityPoly_of_eval_natCast (Matroid.unif 2 4)
    (Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 3 * Polynomial.X) fun k ↦ ?_).symm
  rw [arboricityCount_unif_two_of_le_five (by decide)]
  have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  cases k with
  | zero => simp
  | succ m =>
    have hsum : (4 : ℕ).choose 3 * ((m + 1) * (m + 1 - 1) ^ (4 - 3)) +
        (4 : ℕ).choose 4 * ((m + 1) * (m + 1 - 1) ^ (4 - 4)) =
        4 * (m + 1) * m + (m + 1) := by
      norm_num [Nat.choose]
      ring
    rw [hsum]
    have hle : 4 * (m + 1) * m + (m + 1) ≤ (m + 1) ^ 4 := by
      have h2 : 4 * m + 1 ≤ (m + 1) ^ 3 := by
        have hsq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
        have hcub : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
        omega
      calc 4 * (m + 1) * m + (m + 1) = (m + 1) * (4 * m + 1) := by ring
        _ ≤ (m + 1) * (m + 1) ^ 3 := Nat.mul_le_mul_left _ h2
        _ = (m + 1) ^ 4 := by ring
    rw [Nat.cast_sub hle]
    push_cast
    ring

/-- Exact arboricity polynomial of $U_{2,5}$: `X ^ 5 - 10 * X ^ 3 + 15 * X ^ 2 - 6 * X`. -/
theorem arboricityPoly_unif_two_five :
    arboricityPoly (Matroid.unif 2 5) =
      Polynomial.X ^ 5 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 2 - 6 * Polynomial.X := by
  refine (eq_arboricityPoly_of_eval_natCast (Matroid.unif 2 5)
    (Polynomial.X ^ 5 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 2 - 6 * Polynomial.X)
    fun k ↦ ?_).symm
  rw [arboricityCount_unif_two_of_le_five (by decide)]
  have hIcc : Finset.Icc 3 5 = {3, 4, 5} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  cases k with
  | zero => simp
  | succ m =>
    have hsum : (5 : ℕ).choose 3 * ((m + 1) * (m + 1 - 1) ^ (5 - 3)) +
        ((5 : ℕ).choose 4 * ((m + 1) * (m + 1 - 1) ^ (5 - 4)) +
          (5 : ℕ).choose 5 * ((m + 1) * (m + 1 - 1) ^ (5 - 5))) =
        10 * (m + 1) * m ^ 2 + 5 * (m + 1) * m + (m + 1) := by
      norm_num [Nat.choose]
      ring
    rw [hsum]
    have hle : 10 * (m + 1) * m ^ 2 + 5 * (m + 1) * m + (m + 1) ≤ (m + 1) ^ 5 := by
      have h2 : 10 * m ^ 2 + 5 * m + 1 ≤ (m + 1) ^ 4 := by
        rcases m with _ | k
        · simp
        · have h14 : k + 1 ≤ (k + 1) ^ 4 := Nat.le_self_pow (by decide) (k + 1)
          have h23 : (k + 1) ^ 2 ≤ (k + 1) ^ 3 :=
            Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
          have hexp : ((k + 1) + 1) ^ 4 =
              (k + 1) ^ 4 + 4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 + 4 * (k + 1) + 1 := by ring
          omega
      calc 10 * (m + 1) * m ^ 2 + 5 * (m + 1) * m + (m + 1) =
            (m + 1) * (10 * m ^ 2 + 5 * m + 1) := by ring
        _ ≤ (m + 1) * (m + 1) ^ 4 := Nat.mul_le_mul_left _ h2
        _ = (m + 1) ^ 5 := by ring
    rw [Nat.cast_sub hle]
    push_cast
    ring

/-- The uniform matroid $U_{2,3}$ is isomorphic to the cycle matroid $M(C_3)$. -/
theorem unif_two_three_isIso_cycleGraph_three :
    (Matroid.unif 2 3).IsIso (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).cycleMatroid := by
  classical
  let M₁ := Matroid.unif 2 3
  let M₂ := (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).cycleMatroid
  have h1 : Fintype.card M₁.E = 3 := by rw [card_coe_eq_ncard M₁.E]; simp [M₁]
  have h2 : Fintype.card M₂.E = 3 := by
    rw [card_coe_eq_ncard M₂.E, Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph,
      ← (SimpleGraph.cycleGraph 3).coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_cycleGraph (by decide)]
  let e : M₁.E ≃ M₂.E := Fintype.equivOfCardEq (h1.trans h2.symm)
  refine ⟨Matroid.Iso.ofForallIndep e fun I ↦ ?_⟩
  have hind₁ : M₁.Indep (Subtype.val '' I) ↔ I ≠ Set.univ := by
    rw [Matroid.unif_indep_iff, Subtype.val_injective.encard_image]
    constructor
    · intro hle heq
      rw [heq, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, h1] at hle
      norm_num at hle
    · intro hne
      have hss : I ⊂ Set.univ := Set.ssubset_univ_iff.mpr hne
      have hlt : I.encard < (Set.univ : Set M₁.E).encard :=
        (Set.toFinite I).encard_lt_encard hss
      rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, h1] at hlt
      exact Order.le_of_lt_add_one hlt
  have hind₂ : M₂.Indep (Subtype.val '' (e '' I)) ↔ I ≠ Set.univ := by
    have hsub : Subtype.val '' (e '' I) ⊆ (SimpleGraph.cycleGraph 3).edgeSet := by
      rintro x ⟨y, -, rfl⟩
      simpa [M₂] using y.2
    rw [cycleMatroid_cycleGraph_indep_iff (by decide) hsub]
    refine not_congr ⟨fun heq ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun heq ↦ Set.ext fun y ↦ ?_⟩
    · have hy : (e x).1 ∈ (SimpleGraph.cycleGraph 3).edgeSet := by simpa [M₂] using (e x).2
      rw [← heq] at hy
      obtain ⟨y', ⟨z, hzI, hzy'⟩, hvy'⟩ := hy
      have hxz : x = z := e.injective ((Subtype.ext hvy'.symm).trans hzy'.symm)
      exact hxz ▸ hzI
    · constructor
      · rintro ⟨y', -, rfl⟩
        simpa [M₂] using y'.2
      · intro hyE
        have hyM : y ∈ M₂.E := by simpa [M₂] using hyE
        let y' : M₂.E := ⟨y, hyM⟩
        exact ⟨e (e.symm y'), ⟨e.symm y', heq ▸ Set.mem_univ _, rfl⟩,
          congrArg Subtype.val (e.apply_symm_apply y')⟩
  exact hind₁.trans hind₂.symm

/-- The uniform matroid $U_{2,4}$ is not graphic. -/
theorem not_isGraphic_unif_two_four : ¬ (Matroid.unif 2 4).IsGraphic :=
  fun h ↦ Matroid.not_isRegular_unif_two_four h.isRegular

/-- The uniform matroid $U_{2,5}$ is not graphic (since deleting an element leaves $U_{2,4}$). -/
theorem not_isGraphic_unif_two_five : ¬ (Matroid.unif 2 5).IsGraphic := fun h ↦
  Matroid.not_isRegular_unif_two_four <|
    ((Matroid.unifDeleteElemIso 2 4 0).isRegular_iff).mp (h.isRegular.delete {0})

end Papers.arxiv_2505_02822

end

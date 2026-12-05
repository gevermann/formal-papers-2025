module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03138.IteratedBlowupAndCorrelation

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Balanced $2$-Shadow Upper Bounds for $2$-Tightly Connected $3$-Graphs

This module formalizes Theorem 4.6 (Concluding Remarks) and its $K^3_3$ specialization from He
and Nie (`arXiv:2504.03138` / `arXiv:2504.03138v1`,
*Generalized Erdős–Rogers problems for hypergraphs*), proved under standard Lean axioms:

1. **Theorem 4.6 (`erdosRogersNumber_le_log_pow_shadowRatio_of_tightlyConnected`)**: balanced
   $2$-shadow upper bound $f_{F, G}(n) \le c (\log n)^{e(\partial_2 F) / (v(F) - 1)}$ for
   $3$-uniform hypergraphs (`main.tex` L370–L375).
2. **Strictness and the $K^3_3$ specialization (`shadowRatio_eq_betaExp_of_balanced`,
   `shadowRatio_lt_alphaExp_of_balanced`, `betaExp_and_alphaExp_complete_three`,
   `conlon_et_al_ramsey_upper`)**: `main.tex` L119–L121, L148, and L376.

## Main declarations

- `Papers.arxiv_2504_03138.erdosRogersNumber_le_log_pow_shadowRatio_of_tightlyConnected`
- `Papers.arxiv_2504_03138.shadowRatio_eq_betaExp_of_balanced`
- `Papers.arxiv_2504_03138.shadowRatio_lt_alphaExp_of_balanced`
- `Papers.arxiv_2504_03138.betaExp_and_alphaExp_complete_three`
- `Papers.arxiv_2504_03138.conlon_et_al_ramsey_upper`

## Source correspondence

- `main.tex`:
  - Equation (1) (`equation:Ramsey`, L119–L121, L148): `conlon_et_al_ramsey_upper`,
    `betaExp_and_alphaExp_complete_three`.
  - Theorem 4.6 (Concluding Remarks, L370–L376):
    `erdosRogersNumber_le_log_pow_shadowRatio_of_tightlyConnected`,
    `shadowRatio_eq_betaExp_of_balanced`, `shadowRatio_lt_alphaExp_of_balanced`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2504_03138

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.UniformHypergraph unitInterval
open scoped SimpleGraph

/-! ### 1. Theorem 4.6: balanced 2-shadow upper bound -/

section BalancedShadowUpper

private lemma preimage_fromEdgeSet_singleton' {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    SimpleGraph.fromEdgeSet ⁻¹' ({G₀} : Set (SimpleGraph V)) =
      {S : Set (Sym2 V) | ((G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ S ∧
        Disjoint ((((univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)) \
          G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) S} := by
  ext S
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.subset_def,
    mem_coe, SimpleGraph.mem_edgeFinset, Set.disjoint_left, mem_sdiff, mem_filter, mem_univ,
    true_and]
  refine ⟨?_, fun ⟨hB, hC⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨fun e he ↦ ?_, fun e he heS ↦ ?_⟩
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he; exact he.1
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he
      exact he.2 ⟨heS, by simpa using he.1⟩
  · ext u v; simp only [SimpleGraph.fromEdgeSet_adj]
    refine ⟨fun ⟨huv, hne⟩ ↦ ?_, fun hadj ↦
      ⟨hB s(u, v) ((SimpleGraph.mem_edgeSet (G := G₀)).mpr hadj), G₀.ne_of_adj hadj⟩⟩
    by_contra hnot
    exact hC ⟨by simpa using hne, fun hadj ↦ hnot ((SimpleGraph.mem_edgeSet (G := G₀)).mpr hadj)⟩
      huv

private lemma binomialRandomMeasure_real_singleton' {V : Type*} [Fintype V]
    (p : unitInterval) (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    (SimpleGraph.binomialRandomMeasure V p).real {G₀} =
      (p : ℝ) ^ #G₀.edgeFinset *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - #G₀.edgeFinset) := by
  classical
  let U₀ : Finset (Sym2 V) := univ.filter (¬ ·.IsDiag)
  have hU₀ : #U₀ = (Fintype.card V).choose 2 := by
    rw [← Fintype.card_of_subtype U₀ (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp [U₀]),
      Sym2.card_subtype_not_diag]
  have hBU₀ : G₀.edgeFinset ⊆ U₀ := fun e he ↦ by
    simpa [U₀] using G₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  have hBu : ((G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he ↦ by
    simpa using G₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  have hCu : ((U₀ \ G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ :=
    fun e he ↦ by simpa [U₀] using (mem_filter.mp (mem_sdiff.mp he).1).2
  rw [measureReal_def, SimpleGraph.binomialRandomMeasure_apply p (Set.toFinite _).measurableSet,
    preimage_fromEdgeSet_singleton' G₀, ← measureReal_def,
    setBernoulli_real_subset_inter_disjoint_finset p hBu hCu disjoint_sdiff_self_right,
    card_sdiff_of_subset hBU₀, hU₀]

private lemma induce_colorGraph_eq_iff' {n l : ℕ} (β : Sym2 (Fin n) → Fin l) (t : Fin l)
    (W : Finset (Fin n)) (G₀ : SimpleGraph ↥W) [DecidableRel G₀.Adj] :
    (colorGraph β t).induce W = G₀ ↔
      ∀ e ∈ (univ : Finset (Sym2 ↥W)).filter (¬ ·.IsDiag),
        (β (Sym2.map Subtype.val e) = t ↔ e ∈ G₀.edgeFinset) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl e he; induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa using (mem_filter.mp he).2
    simp [SimpleGraph.mem_edgeFinset, colorGraph_adj_iff,
      show u.1 ≠ v.1 from fun h ↦ huv (Subtype.ext h)]
  · ext u v; by_cases huv : u = v
    · subst huv; simp
    · simpa [SimpleGraph.mem_edgeFinset, colorGraph_adj_iff,
        show u.1 ≠ v.1 from fun h1 ↦ huv (Subtype.ext h1)] using h s(u, v) (by simpa using huv)

private lemma card_filter_colorGraph_induce_singleton' {n l : ℕ} (hl : 1 ≤ l)
    (W : Finset (Fin n)) (t : Fin l) (G₀ : SimpleGraph ↥W) [DecidableRel G₀.Adj] :
    (Nat.card {β : Sym2 (Fin n) → Fin l // (colorGraph β t).induce W = G₀} : ℝ) /
      ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
      (1 / (l : ℝ)) ^ #G₀.edgeFinset *
        (1 - 1 / (l : ℝ)) ^ ((Fintype.card ↥W).choose 2 - #G₀.edgeFinset) := by
  classical
  let U₀ : Finset (Sym2 ↥W) := univ.filter (¬ ·.IsDiag)
  let ι : Sym2 ↥W → Sym2 (Fin n) := Sym2.map Subtype.val
  have hι : Function.Injective ι := Sym2.map.injective Subtype.val_injective
  have hU₀ : #U₀ = (Fintype.card ↥W).choose 2 := by
    rw [← Fintype.card_of_subtype U₀ (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp [U₀]),
      Sym2.card_subtype_not_diag]
  have hBU₀ : G₀.edgeFinset ⊆ U₀ := fun e he ↦ by
    simpa [U₀] using G₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  let E₁ : Finset (Sym2 (Fin n)) := G₀.edgeFinset.image ι
  let A : Finset (Sym2 (Fin n)) := U₀.image ι
  have hE₁A : E₁ ⊆ A := image_subset_image hBU₀
  let allowed : Sym2 (Fin n) → Finset (Fin l) := fun x ↦
    if x ∈ E₁ then {t} else if x ∈ A then univ.erase t else univ
  have hmem : ∀ β : Sym2 (Fin n) → Fin l,
      (colorGraph β t).induce W = G₀ ↔ β ∈ Fintype.piFinset allowed := fun β ↦ by
    rw [induce_colorGraph_eq_iff', Fintype.mem_piFinset]
    refine ⟨fun h x ↦ ?_, fun h e he ↦ ?_⟩
    · by_cases hx1 : x ∈ E₁
      · rcases mem_image.mp hx1 with ⟨e, he, rfl⟩
        have hβt : β (ι e) = t := (h e (hBU₀ he)).mpr he
        simp [allowed, hx1, hβt]
      · by_cases hxA : x ∈ A
        · rcases mem_image.mp hxA with ⟨e, he, rfl⟩
          have hne : β (ι e) ≠ t := fun ht ↦ hx1 (mem_image_of_mem ι ((h e he).mp ht))
          simp [allowed, hx1, hxA, hne]
        · simp [allowed, hx1, hxA]
    · have hxA : ι e ∈ A := mem_image_of_mem ι he
      have hβ := h (ι e)
      by_cases heG : e ∈ G₀.edgeFinset
      · have hx1 : ι e ∈ E₁ := mem_image_of_mem ι heG
        simpa [allowed, hx1, heG] using hβ
      · have hx1 : ι e ∉ E₁ := fun h1 ↦ by
          rcases mem_image.mp h1 with ⟨e', he', heq⟩
          exact heG (hι heq ▸ he')
        simpa [allowed, hx1, hxA, heG] using hβ
  have hcard_filt : Nat.card {β : Sym2 (Fin n) → Fin l // (colorGraph β t).induce W = G₀} =
      (l - 1) ^ (#U₀ - #G₀.edgeFinset) * l ^ #(Aᶜ) := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Fintype.piFinset allowed) fun β ↦ (hmem β).symm,
      Fintype.card_piFinset, ← prod_mul_prod_compl A, ← prod_sdiff hE₁A]
    have h1 : ∏ x ∈ A \ E₁, #(allowed x) = (l - 1) ^ (#U₀ - #G₀.edgeFinset) := by
      have hval : ∀ x ∈ A \ E₁, #(allowed x) = l - 1 := fun x hx ↦ by
        rcases mem_sdiff.mp hx with ⟨hxA, hx1⟩
        simp [allowed, hx1, hxA, card_erase_of_mem (mem_univ t)]
      rw [prod_congr rfl hval, prod_const, card_sdiff_of_subset hE₁A,
        card_image_of_injective _ hι, card_image_of_injective _ hι]
    have h2 : ∏ x ∈ E₁, #(allowed x) = 1 :=
      prod_eq_one fun x hx ↦ by simp [allowed, hx]
    have h3 : ∏ x ∈ Aᶜ, #(allowed x) = l ^ #(Aᶜ) := by
      have hval : ∀ x ∈ Aᶜ, #(allowed x) = l := fun x hx ↦ by
        have hxA : x ∉ A := mem_compl.mp hx
        simp [allowed, show x ∉ E₁ from fun h1 ↦ hxA (hE₁A h1), hxA]
      rw [prod_congr rfl hval, prod_const]
    rw [h1, h2, h3, mul_one]
  have hsum_card : #U₀ + #(Aᶜ) = Fintype.card (Sym2 (Fin n)) := by
    rw [← card_image_of_injective U₀ hι, card_add_card_compl]
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hsub_cast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl, Nat.cast_one]
  have hsplit : #G₀.edgeFinset + (#U₀ - #G₀.edgeFinset) = #U₀ :=
    Nat.add_sub_cancel' (card_le_card hBU₀)
  rw [hcard_filt, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub_cast, hU₀,
    show (1 - 1 / (l : ℝ)) = ((l : ℝ) - 1) / (l : ℝ) by field_simp,
    div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add, ← hU₀, hsplit, ← hsum_card,
    pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hl_pos.ne')]

private lemma card_filter_colorGraph_induce_eq' {n l : ℕ} (hl : 1 ≤ l)
    (W : Finset (Fin n)) (t : Fin l) (P : SimpleGraph ↥W → Prop) :
    (Nat.card {β : Sym2 (Fin n) → Fin l // P ((colorGraph β t).induce W)} : ℝ) /
      ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
      (SimpleGraph.binomialRandomMeasure (↥W)
        ⟨1 / (l : ℝ), by positivity,
          div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)⟩).real
        {G : SimpleGraph ↥W | P G} := by
  classical
  let p : unitInterval := ⟨1 / (l : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)⟩
  let S : Finset (SimpleGraph ↥W) := univ.filter P
  have hLHS :
      (Nat.card {β : Sym2 (Fin n) → Fin l // P ((colorGraph β t).induce W)} : ℝ) /
        ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
        ∑ G₀ ∈ S, (Nat.card {β : Sym2 (Fin n) → Fin l // (colorGraph β t).induce W = G₀} : ℝ) /
          ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) := by
    rw [← sum_div]; congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (t := S) fun β hβ ↦
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hβ).2⟩]
    push_cast
    refine sum_congr rfl fun G₀ hG₀ ↦ ?_
    congr 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext β
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (mem_filter.mp hG₀).2, h⟩⟩
  have hRHS : (SimpleGraph.binomialRandomMeasure (↥W) p).real {G : SimpleGraph ↥W | P G} =
      ∑ G₀ ∈ S, (SimpleGraph.binomialRandomMeasure (↥W) p).real {G₀} := by
    have hset : ({G : SimpleGraph ↥W | P G} : Set (SimpleGraph ↥W)) =
        ⋃ G₀ ∈ S, ({G₀} : Set (SimpleGraph ↥W)) := by ext G; simp [S]
    rw [hset, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  rw [hLHS, hRHS]
  exact sum_congr rfl fun G₀ _ ↦ by
    rw [card_filter_colorGraph_induce_singleton' hl W t G₀, binomialRandomMeasure_real_singleton' p]

private def HasDisjointShadows {r n : ℕ} {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph r U_F) (G₀ : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (k_max : ℕ) : Prop :=
  ∃ φ : Fin k_max → U_F → Fin n,
    (∀ j u, φ j u ∈ W) ∧ (∀ j, Function.Injective (φ j)) ∧
    (∀ j u₁ u₂, (shadowGraph F).Adj u₁ u₂ → G₀.Adj (φ j u₁) (φ j u₂)) ∧
    Pairwise (fun j₁ j₂ ↦ Disjoint (univ.image (φ j₁)) (univ.image (φ j₂)))

private lemma hasDisjointShadows_mono {r n : ℕ} {U_F : Type*} [Fintype U_F]
    {F : UniformHypergraph r U_F} {G₀ G₁ : SimpleGraph (Fin n)} (hG : G₀ ≤ G₁)
    {W : Finset (Fin n)} {k_max : ℕ} (h : HasDisjointShadows F G₀ W k_max) :
    HasDisjointShadows F G₁ W k_max := by
  rcases h with ⟨φ, hW, hinj, hadj, hdisj⟩
  exact ⟨φ, hW, hinj, fun j u₁ u₂ hu ↦ hG (hadj j u₁ u₂ hu), hdisj⟩

private lemma hasDisjointShadows_of_forall_subset {r n w₀ : ℕ} {U_F : Type*}
    [Fintype U_F] (F : UniformHypergraph r U_F) (G₀ : SimpleGraph (Fin n))
    {W : Finset (Fin n)} (hW : w₀ ≤ #W)
    (hall : ∀ W'' ∈ W.powersetCard w₀, shadowGraph F ⊑ (G₀.induce W'')) :
    ∀ k : ℕ, k * Fintype.card U_F ≤ #W - w₀ → HasDisjointShadows F G₀ W k := by
  intro k
  induction k with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j₁ ↦ Fin.elim0 j₁⟩
  | succ k ih =>
    intro hk
    rw [Nat.add_one_mul] at hk
    obtain ⟨φ, hφW, hφinj, hφadj, hφdisj⟩ := ih (by omega)
    let used : Finset (Fin n) := univ.biUnion fun j : Fin k ↦ univ.image (φ j)
    have hused_sub : used ⊆ W := fun x hx ↦ by
      rcases mem_biUnion.mp hx with ⟨j, _, hxj⟩
      rcases mem_image.mp hxj with ⟨u, _, rfl⟩
      exact hφW j u
    have hused_card : #used ≤ k * Fintype.card U_F :=
      card_biUnion_le.trans ((sum_le_sum fun _ _ ↦ card_image_le.trans_eq card_univ).trans_eq
        (by simp))
    have hW'_card : w₀ ≤ #(W \ used) := by
      rw [card_sdiff_of_subset hused_sub]; omega
    obtain ⟨W'', hW''sub, hW''card⟩ := exists_subset_card_eq hW'_card
    obtain ⟨ψ⟩ := hall W'' (mem_powersetCard.mpr ⟨hW''sub.trans sdiff_subset, hW''card⟩)
    let φ_new : U_F → Fin n := fun u ↦ (ψ u).1
    have hnew_W : ∀ u, φ_new u ∈ W := fun u ↦ (mem_sdiff.mp (hW''sub (ψ u).2)).1
    have hnew_not_used : ∀ u, φ_new u ∉ used := fun u ↦ (mem_sdiff.mp (hW''sub (ψ u).2)).2
    have hnew_inj : Function.Injective φ_new := Subtype.val_injective.comp ψ.injective
    have hnew_adj : ∀ u₁ u₂, (shadowGraph F).Adj u₁ u₂ → G₀.Adj (φ_new u₁) (φ_new u₂) :=
      fun _ _ hadj ↦ ψ.toHom.map_rel hadj
    refine ⟨Fin.snoc φ φ_new,
      fun j u ↦ Fin.lastCases (by simpa using hnew_W u) (fun j₀ ↦ by simpa using hφW j₀ u) j,
      fun j ↦ Fin.lastCases (by simpa using hnew_inj) (fun j₀ ↦ by simpa using hφinj j₀) j,
      fun j u₁ u₂ hadj ↦ Fin.lastCases (by simpa using hnew_adj u₁ u₂ hadj)
        (fun j₀ ↦ by simpa using hφadj j₀ u₁ u₂ hadj) j, ?_⟩
    intro j₁ j₂
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁
    · refine Fin.lastCases (fun h ↦ False.elim (h rfl)) (fun i₂ _ ↦ ?_) j₂
      dsimp only; rw [disjoint_left]; intro x hx1 hx2
      simp only [Fin.snoc_last, Fin.snoc_castSucc, mem_image, mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨u, rfl⟩; rcases hx2 with ⟨u', hu'⟩
      exact hnew_not_used u (mem_biUnion.mpr ⟨i₂, mem_univ _, mem_image.mpr ⟨u', mem_univ _, hu'⟩⟩)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ hne ↦ ?_) j₂
      · dsimp only; rw [disjoint_left]; intro x hx1 hx2
        simp only [Fin.snoc_last, Fin.snoc_castSucc, mem_image, mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨u', hu'⟩; rcases hx2 with ⟨u, rfl⟩
        exact hnew_not_used u
          (mem_biUnion.mpr ⟨i₁, mem_univ _, mem_image.mpr ⟨u', mem_univ _, hu'⟩⟩)
      · simp only [Fin.snoc_castSucc]
        exact hφdisj fun h ↦ hne (congrArg Fin.castSucc h)

private def sliceGraph {n : ℕ} (x : Sym2 (Fin n) → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | x e = true}

private lemma sliceGraph_mono {n : ℕ} {x y : Sym2 (Fin n) → Bool} (hxy : x ≤ y) :
    sliceGraph x ≤ sliceGraph y :=
  fun u v ⟨hx, hne⟩ ↦ ⟨hxy s(u, v) hx, hne⟩

private lemma sliceGraph_eq_colorGraph {n l : ℕ} (β : Sym2 (Fin n) → Fin l) (t : Fin l) :
    sliceGraph (fun e ↦ decide (β e = t)) = colorGraph β t := by
  rw [sliceGraph, colorGraph_def]; simp only [decide_eq_true_eq]

private lemma subgraph_two_le_verts_ncard_shadow' {r : ℕ} {U_F : Type*} [Finite U_F]
    {F : UniformHypergraph r U_F} {H : (shadowGraph F).Subgraph} (hH : H.edgeSet.Nonempty) :
    2 ≤ H.verts.ncard := by
  obtain ⟨e, he⟩ := hH
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he
  have hsub : ({u, v} : Set U_F) ⊆ H.verts := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hxv
    · exact H.edge_vert he
    · rw [Set.mem_singleton_iff.mp hxv]; exact H.edge_vert he.symm
  simpa [Set.ncard_pair he.ne] using Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma exists_edge_coloring_many_good_colors
    {n l w : ℕ} {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph 3 U_F) (hF : (shadowGraph F).edgeSet.Nonempty)
    (hl : 1 ≤ l) (hw : 2 * Fintype.card U_F ≤ w) {c_jlr : ℝ}
    (hJLR : ∀ {V : Type} [Fintype V], Fintype.card U_F ≤ Fintype.card V → ∀ p : unitInterval,
      (SimpleGraph.binomialRandomMeasure V p).real {G : SimpleGraph V | ¬ shadowGraph F ⊑ G} ≤
        Real.exp (-c_jlr * SimpleGraph.minSubgraphExpectation (shadowGraph F) (Fintype.card V) p))
    (hsingle : ∀ H : (shadowGraph F).Subgraph, H.edgeSet.Nonempty →
      (2 : ℝ) ^ w * Real.exp (-c_jlr * (((w / 2 : ℕ) : ℝ) ^ H.verts.ncard *
        (1 / (l : ℝ)) ^ H.edgeSet.ncard)) ≤ Real.exp (-4 * (w : ℝ)))
    (hunion : (n.choose w : ℝ) * (l.choose (l / 2 + 1) : ℝ) *
      Real.exp (-4 * (w : ℝ) * ((l / 2 + 1 : ℕ) : ℝ)) < 1) :
    ∃ β : Sym2 (Fin n) → Fin l, ∀ W : Finset (Fin n), #W = w →
      ∃ T_good : Finset (Fin l), #T_good = l - l / 2 ∧
        ∀ t ∈ T_good,
          HasDisjointShadows F (colorGraph β t) W (w / (2 * Fintype.card U_F)) := by
  classical
  let v := Fintype.card U_F
  let w₀ := w / 2
  let k_max := w / (2 * v)
  let s := l / 2 + 1
  by_cases hwn : n < w
  · refine ⟨fun _ ↦ ⟨0, hl⟩, fun W hW ↦ False.elim ?_⟩
    have hle : #W ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n); omega
  · push Not at hwn
    by_cases hsl : l < s
    · exact ⟨fun _ ↦ ⟨0, hl⟩, fun _ _ ↦ by omega⟩
    · push Not at hsl
      have hv_le_w₀ : v ≤ w₀ := by omega
      let p : unitInterval := ⟨1 / (l : ℝ), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)⟩
      have htot_pos : (0 : ℝ) < (l : ℝ) ^ Fintype.card (Sym2 (Fin n)) := by positivity
      let badInd : Finset (Fin n) → (Sym2 (Fin n) → Bool) → ℝ := fun W x ↦
        if HasDisjointShadows F (sliceGraph x) W k_max then 0 else 1
      have hbad_anti : ∀ W, Antitone (badInd W) := fun W x y hxy ↦ by
        dsimp only [badInd]; split_ifs with hy hx hx
        · exact le_rfl
        · exact zero_le_one
        · exact False.elim (hy (hasDisjointShadows_mono (sliceGraph_mono hxy) hx))
        · exact le_rfl
      have hbad_range : ∀ W x, badInd W x ∈ Set.Icc (0 : ℝ) 1 := fun W x ↦ by
        dsimp only [badInd]; split_ifs <;> simp
      have hsingle_W : ∀ W : Finset (Fin n), #W = w → ∀ t : Fin l,
          (∑ β : Sym2 (Fin n) → Fin l, badInd W (fun e ↦ decide (β e = t))) /
            ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) ≤ Real.exp (-4 * (w : ℝ)) := by
        intro W hW t
        let Bset : Finset (Sym2 (Fin n) → Fin l) :=
          univ.filter fun β ↦ ¬ HasDisjointShadows F (colorGraph β t) W k_max
        have hsum_card :
            (∑ β : Sym2 (Fin n) → Fin l, badInd W (fun e ↦ decide (β e = t))) = (#Bset : ℝ) := by
          have h1 : ∀ β : Sym2 (Fin n) → Fin l,
              badInd W (fun e ↦ decide (β e = t)) = if β ∈ Bset then (1 : ℝ) else 0 := fun β ↦ by
            by_cases h : HasDisjointShadows F (colorGraph β t) W k_max <;>
              simp [badInd, Bset, sliceGraph_eq_colorGraph, h]
          simp [h1]
        have hBset_sub : Bset ⊆ (W.powersetCard w₀).biUnion fun W'' ↦
            univ.filter fun β ↦ ¬ shadowGraph F ⊑ ((colorGraph β t).induce W'') := fun β hβ ↦ by
          have hnot := (mem_filter.mp hβ).2
          have hexW'' : ∃ W'' ∈ W.powersetCard w₀,
              ¬ shadowGraph F ⊑ ((colorGraph β t).induce W'') := by
            by_contra hall; push Not at hall
            have hk_mul : k_max * v ≤ #W - w₀ := by
              rw [hW]
              have h1 : k_max * (2 * v) ≤ w := Nat.div_mul_le_self w (2 * v)
              have h2 : k_max * (2 * v) = k_max * v + k_max * v := by ring
              omega
            exact hnot (hasDisjointShadows_of_forall_subset F (colorGraph β t)
              (by omega) hall k_max hk_mul)
          rcases hexW'' with ⟨W'', hW''mem, hW''not⟩
          exact mem_biUnion.mpr ⟨W'', hW''mem, mem_filter.mpr ⟨mem_univ _, hW''not⟩⟩
        obtain ⟨H, hH, hmin⟩ := SimpleGraph.exists_subgraph_eq_minSubgraphExpectation
          (shadowGraph F) w₀ p hF
        have hsub_le : ∀ W'' ∈ W.powersetCard w₀,
            (#(univ.filter fun β : Sym2 (Fin n) → Fin l ↦
              ¬ shadowGraph F ⊑ ((colorGraph β t).induce W'')) : ℝ) /
              ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) ≤
            Real.exp (-c_jlr * ((w₀ : ℝ) ^ H.verts.ncard * (1 / (l : ℝ)) ^ H.edgeSet.ncard)) := by
          intro W'' hW''
          have hW''card : Fintype.card ↥W'' = w₀ := by
            rw [Fintype.card_coe, (mem_powersetCard.mp hW'').2]
          have hcard_eq :
              (#(univ.filter fun β : Sym2 (Fin n) → Fin l ↦
                ¬ shadowGraph F ⊑ ((colorGraph β t).induce W'')) : ℝ) /
                ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
              (SimpleGraph.binomialRandomMeasure (↥W'') p).real
                {G : SimpleGraph ↥W'' | ¬ shadowGraph F ⊑ G} := by
            rw [show #(univ.filter fun β : Sym2 (Fin n) → Fin l ↦
                ¬ shadowGraph F ⊑ ((colorGraph β t).induce W'')) =
              Nat.card {β : Sym2 (Fin n) → Fin l //
                ¬ shadowGraph F ⊑ ((colorGraph β t).induce (W'' : Set (Fin n)))} by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]]
            exact card_filter_colorGraph_induce_eq' hl W'' t (fun G ↦ ¬ shadowGraph F ⊑ G)
          have hj := hJLR (V := ↥W'') (hW''card.symm ▸ hv_le_w₀) p
          rw [hW''card, hmin] at hj
          exact hcard_eq.trans_le hj
        have hcard_bi : (#Bset : ℝ) ≤ ∑ W'' ∈ W.powersetCard w₀,
            (#(univ.filter fun β : Sym2 (Fin n) → Fin l ↦
              ¬ shadowGraph F ⊑ ((colorGraph β t).induce W'')) : ℝ) := by
          exact_mod_cast (card_le_card hBset_sub).trans card_biUnion_le
        have hpow2 : (#(W.powersetCard w₀) : ℝ) ≤ (2 : ℝ) ^ w := by
          have h1 := card_le_card (s := W.powersetCard w₀) (t := W.powerset)
            fun _ hx ↦ mem_powerset.mpr (mem_powersetCard.mp hx).1
          rw [card_powerset, hW] at h1; exact_mod_cast h1
        rw [hsum_card]
        calc
          (#Bset : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) ≤
              ∑ W'' ∈ W.powersetCard w₀, (#(univ.filter fun β : Sym2 (Fin n) → Fin l ↦
                ¬ shadowGraph F ⊑ ((colorGraph β t).induce W'')) : ℝ) /
                ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) := by
            rw [← sum_div]; exact div_le_div_of_nonneg_right hcard_bi htot_pos.le
          _ ≤ ∑ _ ∈ W.powersetCard w₀,
              Real.exp (-c_jlr * ((w₀ : ℝ) ^ H.verts.ncard * (1 / (l : ℝ)) ^ H.edgeSet.ncard)) :=
            sum_le_sum hsub_le
          _ ≤ (2 : ℝ) ^ w *
              Real.exp (-c_jlr * ((w₀ : ℝ) ^ H.verts.ncard * (1 / (l : ℝ)) ^ H.edgeSet.ncard)) := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hpow2 (Real.exp_pos _).le
          _ ≤ Real.exp (-4 * (w : ℝ)) := hsingle H hH
      let WTset : Finset (Finset (Fin n) × Finset (Fin l)) :=
        (univ.powersetCard w) ×ˢ (univ.powersetCard s)
      let badWT : Finset (Fin n) × Finset (Fin l) → Finset (Sym2 (Fin n) → Fin l) :=
        fun ⟨W, T⟩ ↦ univ.filter fun β ↦ ∀ t ∈ T, ¬ HasDisjointShadows F (colorGraph β t) W k_max
      let bad : Finset (Sym2 (Fin n) → Fin l) := WTset.biUnion badWT
      have hWT_le : ∀ pWT ∈ WTset,
          (#(badWT pWT) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) ≤
            Real.exp (-4 * (w : ℝ) * (s : ℝ)) := by
        rintro ⟨W, T⟩ hpWT
        have hWcard : #W = w := (mem_powersetCard.mp (mem_product.mp hpWT).1).2
        have hTcard : #T = s := (mem_powersetCard.mp (mem_product.mp hpWT).2).2
        have hprod_eq : (#(badWT (W, T)) : ℝ) =
            ∑ β : Sym2 (Fin n) → Fin l, ∏ t ∈ T, badInd W (fun e ↦ decide (β e = t)) := by
          have hterm : ∀ β : Sym2 (Fin n) → Fin l,
              (∏ t ∈ T, badInd W (fun e ↦ decide (β e = t))) =
                if β ∈ badWT (W, T) then (1 : ℝ) else 0 := fun β ↦ by
            by_cases hβ : β ∈ badWT (W, T)
            · simp only [hβ, ↓reduceIte]
              exact prod_eq_one fun t ht ↦ by
                simp [badInd, sliceGraph_eq_colorGraph, (mem_filter.mp hβ).2 t ht]
            · simp only [hβ, ↓reduceIte]
              have hex : ∃ t ∈ T, HasDisjointShadows F (colorGraph β t) W k_max := by
                by_contra hall; push Not at hall
                exact hβ (mem_filter.mpr ⟨mem_univ _, hall⟩)
              rcases hex with ⟨t₀, ht₀, hgood⟩
              exact prod_eq_zero ht₀ (by simp [badInd, sliceGraph_eq_colorGraph, hgood])
          simp [hterm]
        rw [hprod_eq]
        have hneg := finiteColoring_neg_corr_prod hl T (fun _ ↦ badInd W)
          (fun _ ↦ hbad_anti W) (fun _ ↦ hbad_range W)
        have hnonneg : ∀ t ∈ T,
            0 ≤ (∑ β : Sym2 (Fin n) → Fin l, badInd W (fun e ↦ decide (β e = t))) /
              ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) :=
          fun _ _ ↦ div_nonneg (sum_nonneg fun _ _ ↦ (hbad_range W _).1) htot_pos.le
        refine hneg.trans ?_
        calc
          ∏ t ∈ T, ((∑ β : Sym2 (Fin n) → Fin l, badInd W (fun e ↦ decide (β e = t))) /
              ((l : ℝ) ^ Fintype.card (Sym2 (Fin n)))) ≤
            ∏ _ ∈ T, Real.exp (-4 * (w : ℝ)) := by
              gcongr with t
              · exact hnonneg
              · exact hsingle_W W hWcard t
          _ = Real.exp (-4 * (w : ℝ) * (s : ℝ)) := by
            rw [prod_const, hTcard, ← Real.exp_nat_mul]; congr 1; ring
      have hbad_lt : (#bad : ℝ) < (l : ℝ) ^ Fintype.card (Sym2 (Fin n)) := by
        have hWT_card : #WTset = n.choose w * l.choose s := by simp [WTset, Fintype.card_fin]
        have hsum_le :
            (∑ pWT ∈ WTset, (#(badWT pWT) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n)))) ≤
            (n.choose w : ℝ) * (l.choose s : ℝ) * Real.exp (-4 * (w : ℝ) * (s : ℝ)) :=
          (sum_le_sum hWT_le).trans_eq (by rw [sum_const, nsmul_eq_mul, hWT_card, Nat.cast_mul])
        have hdiv_lt :
            (∑ pWT ∈ WTset, (#(badWT pWT) : ℝ)) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) < 1 := by
          rw [sum_div]; exact hsum_le.trans_lt hunion
        rw [div_lt_one htot_pos] at hdiv_lt
        exact (by exact_mod_cast (card_biUnion_le : #bad ≤ _) : (#bad : ℝ) ≤ _).trans_lt hdiv_lt
      have hbad_nat : #bad < #(univ : Finset (Sym2 (Fin n) → Fin l)) := by
        have huniv : (#(univ : Finset (Sym2 (Fin n) → Fin l)) : ℝ) =
            (l : ℝ) ^ Fintype.card (Sym2 (Fin n)) := by simp [Fintype.card_fin]
        exact_mod_cast (huniv ▸ hbad_lt)
      obtain ⟨β, -, hβ_not_bad⟩ := exists_mem_notMem_of_card_lt_card hbad_nat
      refine ⟨β, fun W hW ↦ ?_⟩
      let goodC : Finset (Fin l) :=
        univ.filter fun t : Fin l ↦ HasDisjointShadows F (colorGraph β t) W k_max
      have hpart : #goodC + #(goodCᶜ) = l := by
        have h1 := card_add_card_compl goodC
        rwa [Fintype.card_fin] at h1
      have hbadC_lt : #(goodCᶜ) < s := by
        by_contra hge; push Not at hge
        obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hge
        refine hβ_not_bad (mem_biUnion.mpr ⟨(W, T),
          mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hW⟩,
            mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩⟩,
          mem_filter.mpr ⟨mem_univ _, fun t ht ↦ ?_⟩⟩)
        simpa [goodC] using hTsub ht
      obtain ⟨T_good, hT_sub, hT_card⟩ := exists_subset_card_eq (by omega : l - l / 2 ≤ #goodC)
      exact ⟨T_good, hT_card, fun t ht ↦ (mem_filter.mp (hT_sub ht)).2⟩

private lemma choose_le_exp_mul_log {n w : ℕ} (hn : (0 : ℝ) < (n : ℝ)) :
    (n.choose w : ℝ) ≤ Real.exp ((w : ℝ) * Real.log n) := by
  calc
    (n.choose w : ℝ) ≤ (n : ℝ) ^ w := by exact_mod_cast Nat.choose_le_pow n w
    _ = (Real.exp (Real.log n)) ^ w := by rw [Real.exp_log hn]
    _ = Real.exp ((w : ℝ) * Real.log n) := (Real.exp_nat_mul _ w).symm

private lemma exists_balanced_coloring {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph 3 U_F) (hF : F.edges.Nonempty)
    (hbal : ∀ H : (shadowGraph F).Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
        ((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1))
    {c₁ : ℝ} (hc₁ : 16 ≤ c₁) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let l : ℕ := Nat.ceil (c₁ * Real.log n)
      let w : ℕ := Nat.ceil (c₂ * (Real.log n) ^
        (((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1)))
      4 * Fintype.card U_F ≤ w ∧
      ∃ β : Sym2 (Fin n) → Fin l, ∀ W : Finset (Fin n), #W = w →
        ∃ T_good : Finset (Fin l), #T_good = l - l / 2 ∧
          ∀ t ∈ T_good,
            HasDisjointShadows F (colorGraph β t) W (w / (2 * Fintype.card U_F)) := by
  have hshad : (shadowGraph F).edgeSet.Nonempty :=
    (shadowGraph_edgeSet_nonempty_iff (by decide : 2 ≤ 3)).mpr hF
  obtain ⟨e₀, he₀⟩ := hF
  obtain ⟨v, hv_eq⟩ : ∃ v : ℕ, v = Fintype.card U_F := ⟨_, rfl⟩
  have hv_ge3 : 3 ≤ v := by
    have h1 : #e₀ = 3 := F.edge_card e₀ he₀
    have h2 : #e₀ ≤ v := hv_eq ▸ card_le_univ e₀
    omega
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = (shadowGraph F).edgeSet.ncard := ⟨_, rfl⟩
  have hm_pos : 0 < m := hm_eq ▸ (Set.ncard_pos (Set.toFinite _)).mpr hshad
  obtain ⟨β_ratio, hβ_eq⟩ : ∃ β_ratio : ℝ, β_ratio = (m : ℝ) / ((v : ℝ) - 1) := ⟨_, rfl⟩
  have hv_sub_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge3
    linarith
  have hβ_pos : 0 < β_ratio := hβ_eq ▸ div_pos (by exact_mod_cast hm_pos) hv_sub_pos
  obtain ⟨c_jlr, hc_jlr, hJLR⟩ := jlr_subgraphContainment_upper_tail (shadowGraph F) hshad
  obtain ⟨K₁, hK₁_eq⟩ : ∃ K₁ : ℝ, K₁ = 2 * c₁ := ⟨_, rfl⟩
  have hK₁_ge1 : 1 ≤ K₁ := by linarith
  obtain ⟨A, hA_eq⟩ : ∃ A : ℝ, A = c_jlr / (9 * K₁ ^ m) := ⟨_, rfl⟩
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  obtain ⟨c₂, hc₂_ge6, hc₂_ge4v, hc₂_quad⟩ :
      ∃ c₂ : ℝ, 6 ≤ c₂ ∧ 4 * (v : ℝ) ≤ c₂ ∧ 10 / A + 1 ≤ c₂ :=
    ⟨max 6 (max (4 * (v : ℝ)) (10 / A + 1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hc₂_pos : 0 < c₂ := by linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1))
  refine ⟨c₂, hc₂_pos, max 3 N₁, fun n hn ↦ ?_⟩
  dsimp only
  rw [← hv_eq, ← hm_eq, ← hβ_eq]
  generalize hl_eq : Nat.ceil (c₁ * Real.log n) = l
  generalize hw_eq : Nat.ceil (c₂ * (Real.log n) ^ β_ratio) = w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hchoose_nw : (n.choose w : ℝ) ≤ Real.exp ((w : ℝ) * Real.log n) :=
    choose_le_exp_mul_log hn_pos
  have hL_ge1 : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le hn_pos).mpr (hN₁ n ((le_max_right _ _).trans hn))
  generalize hL_eq : Real.log n = L at hl_eq hw_eq hL_ge1 hchoose_nw
  have hL_pos : 0 < L := by linarith
  have hLβ_ge1 : 1 ≤ L ^ β_ratio := Real.one_le_rpow hL_ge1 hβ_pos.le
  have hc₁L_ge16 : 16 ≤ c₁ * L :=
    (by ring : (16 : ℝ) = 16 * 1).trans_le (mul_le_mul hc₁ hL_ge1 zero_le_one (by linarith))
  have hl_ge : c₁ * L ≤ (l : ℝ) := hl_eq ▸ Nat.le_ceil _
  have hl_ge4 : 4 ≤ l := by
    have h1 : (4 : ℝ) ≤ (l : ℝ) := by linarith
    exact_mod_cast h1
  have hl_ge1 : 1 ≤ l := by omega
  have hl_le_K₁L : (l : ℝ) ≤ K₁ * L := by
    have hlt : (l : ℝ) < c₁ * L + 1 := hl_eq ▸ Nat.ceil_lt_add_one (by linarith)
    linarith [show K₁ * L = 2 * (c₁ * L) by rw [hK₁_eq]; ring]
  have hw_ge : c₂ * L ^ β_ratio ≤ (w : ℝ) := hw_eq ▸ Nat.le_ceil _
  have hw_le : (w : ℝ) ≤ (c₂ + 1) * L ^ β_ratio := by
    have hlt : (w : ℝ) < c₂ * L ^ β_ratio + 1 := hw_eq ▸ Nat.ceil_lt_add_one (by positivity)
    linarith [show c₂ * L ^ β_ratio + L ^ β_ratio = (c₂ + 1) * L ^ β_ratio by ring]
  have hw_ge4v : 4 * v ≤ w := by
    have hc₂L : 4 * (v : ℝ) ≤ c₂ * L ^ β_ratio :=
      (by ring : 4 * (v : ℝ) = (4 * (v : ℝ)) * 1).trans_le
        (mul_le_mul hc₂_ge4v hLβ_ge1 zero_le_one hc₂_pos.le)
    have h1 : ((4 * v : ℕ) : ℝ) ≤ (w : ℝ) := by push_cast; exact hc₂L.trans hw_ge
    exact_mod_cast h1
  have hw_ge6 : 6 ≤ w := by
    have hc₂6 : (6 : ℝ) ≤ c₂ * L ^ β_ratio :=
      (by ring : (6 : ℝ) = 6 * 1).trans_le (mul_le_mul hc₂_ge6 hLβ_ge1 zero_le_one hc₂_pos.le)
    have h1 : (6 : ℝ) ≤ (w : ℝ) := hc₂6.trans hw_ge
    exact_mod_cast h1
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hw_ge4v, ?_⟩
  rw [hv_eq]
  refine exists_edge_coloring_many_good_colors F hshad hl_ge1 (by rw [← hv_eq]; omega) hJLR
    (fun H hH ↦ ?_) ?_
  · let v' := H.verts.ncard
    let e' := H.edgeSet.ncard
    have hv'2 : 2 ≤ v' := subgraph_two_le_verts_ncard_shadow' hH
    have he'_le_m : e' ≤ m := hm_eq ▸ Set.ncard_le_ncard H.edgeSet_subset (Set.toFinite _)
    have hexp_ge : β_ratio ≤ (v' : ℝ) * β_ratio - (e' : ℝ) := by
      have hle : (e' : ℝ) / ((v' : ℝ) - 1) ≤ β_ratio := by
        rw [hβ_eq, hm_eq, hv_eq]; exact hbal H hH
      have hv'R : (2 : ℝ) ≤ (v' : ℝ) := by exact_mod_cast hv'2
      linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < (v' : ℝ) - 1)).mp hle]
    have hL_pow_ge : L ^ β_ratio ≤ (L ^ β_ratio) ^ v' * (1 / L) ^ e' := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hL_ge1 hexp_ge
      rw [Real.rpow_sub hL_pos, mul_comm (v' : ℝ) β_ratio, Real.rpow_mul hL_pos.le,
        Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv] at h1
      rwa [one_div, inv_pow]
    have hw₀_ge_third : (c₂ / 3) * L ^ β_ratio ≤ ((w / 2 : ℕ) : ℝ) := by
      have hcast : (w : ℝ) ≤ 3 * ((w / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : w ≤ 3 * (w / 2))
      linarith
    have hw₀_pow_ge : (c₂ / 3) ^ 2 * (L ^ β_ratio) ^ v' ≤ ((w / 2 : ℕ) : ℝ) ^ v' := by
      have h1 := pow_le_pow_left₀ (by positivity) hw₀_ge_third v'
      rw [mul_pow] at h1
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hv'2)
        (by positivity)).trans h1
    have hl_pow_ge : (1 / K₁) ^ m * (1 / L) ^ e' ≤ (1 / (l : ℝ)) ^ e' := by
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_ge1
      have h2 := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hl_pos hl_le_K₁L) e'
      rw [← one_div_mul_one_div K₁ L, mul_pow] at h2
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hK₁_ge1 (by positivity)) he'_le_m)
        (by positivity)).trans h2
    have hneg_ge : A * c₂ ^ 2 * L ^ β_ratio ≤
        c_jlr * (((w / 2 : ℕ) : ℝ) ^ v' * (1 / (l : ℝ)) ^ e') := by
      have hmul : ((c₂ / 3) ^ 2 * (1 / K₁) ^ m) * ((L ^ β_ratio) ^ v' * (1 / L) ^ e') ≤
          ((w / 2 : ℕ) : ℝ) ^ v' * (1 / (l : ℝ)) ^ e' :=
        (by ring : ((c₂ / 3) ^ 2 * (1 / K₁) ^ m) * ((L ^ β_ratio) ^ v' * (1 / L) ^ e') =
          ((c₂ / 3) ^ 2 * (L ^ β_ratio) ^ v') * ((1 / K₁) ^ m * (1 / L) ^ e')).trans_le
          (mul_le_mul hw₀_pow_ge hl_pow_ge (by positivity) (by positivity))
      rw [show A * c₂ ^ 2 = c_jlr * ((c₂ / 3) ^ 2 * (1 / K₁) ^ m) by
        rw [hA_eq, one_div, inv_pow]; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hL_pow_ge (by positivity)).trans hmul) hc_jlr.le
    have h5w_le : 5 * (w : ℝ) ≤ A * c₂ ^ 2 * L ^ β_ratio := by
      have h1 : 10 ≤ A * c₂ := by
        have := mul_le_mul_of_nonneg_left hc₂_quad hA_pos.le
        rw [mul_add, mul_div_cancel₀ _ hA_pos.ne', mul_one] at this; linarith
      have h2 : 5 * (c₂ + 1) ≤ A * c₂ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right h1 hc₂_pos.le,
          show (A * c₂) * c₂ = A * c₂ ^ 2 by ring]
      exact (by linarith : 5 * (w : ℝ) ≤ (5 * (c₂ + 1)) * L ^ β_ratio).trans
        (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h2pow_le : (2 : ℝ) ^ w ≤ Real.exp (w : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) h2_le_exp1 w).trans_eq
        ((Real.exp_nat_mul 1 w).symm.trans (by ring_nf))
    calc
      (2 : ℝ) ^ w * Real.exp (-c_jlr * (((w / 2 : ℕ) : ℝ) ^ v' * (1 / (l : ℝ)) ^ e')) ≤
        Real.exp (w : ℝ) * Real.exp (-5 * (w : ℝ)) :=
        mul_le_mul h2pow_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (Real.exp_pos _).le
      _ = Real.exp (-4 * (w : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  · have hchoose_ls : (l.choose (l / 2 + 1) : ℝ) ≤ Real.exp (l : ℝ) := by
      have hnat : l.choose (l / 2 + 1) ≤ 2 ^ l := by
        simpa [Fintype.card_fin] using card_le_card
          (s := (univ : Finset (Fin l)).powersetCard (l / 2 + 1)) (t := univ.powerset)
          fun _ hx ↦ mem_powerset.mpr (mem_powersetCard.mp hx).1
      exact (by exact_mod_cast hnat : (l.choose (l / 2 + 1) : ℝ) ≤ (2 : ℝ) ^ l).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 l).trans_eq
          ((Real.exp_nat_mul 1 l).symm.trans (by ring_nf)))
    have hs_ge : (l : ℝ) ≤ 2 * ((l / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : l ≤ 2 * (l / 2 + 1))
    have hw_real_ge6 : (6 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge6
    have hl_ge_2L : 2 * L ≤ (l : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ c₁) hL_pos.le]
    have hexp_neg : (w : ℝ) * L + (l : ℝ) - 4 * (w : ℝ) * ((l / 2 + 1 : ℕ) : ℝ) < 0 := by
      have h2wl : 2 * (w : ℝ) * (l : ℝ) ≤ 4 * (w : ℝ) * ((l / 2 + 1 : ℕ) : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hs_ge (by linarith : (0 : ℝ) ≤ 2 * (w : ℝ))]
      linarith [mul_le_mul_of_nonneg_left hl_ge_2L (by linarith : (0 : ℝ) ≤ (w : ℝ)),
        mul_le_mul_of_nonneg_right hw_real_ge6 (by linarith : (0 : ℝ) ≤ (l : ℝ))]
    calc
      (n.choose w : ℝ) * (l.choose (l / 2 + 1) : ℝ) *
          Real.exp (-4 * (w : ℝ) * ((l / 2 + 1 : ℕ) : ℝ)) ≤
        (Real.exp ((w : ℝ) * L) * Real.exp (l : ℝ)) *
          Real.exp (-4 * (w : ℝ) * ((l / 2 + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hchoose_nw hchoose_ls (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp ((w : ℝ) * L + (l : ℝ) - 4 * (w : ℝ) * ((l / 2 + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ < 1 := Real.exp_lt_one_iff.mpr hexp_neg

private noncomputable def coloredHypergraph' {r n l : ℕ} {U_F : Type*}
    [DecidableEq U_F] (F : UniformHypergraph r U_F) (β : Sym2 (Fin n) → Fin l)
    (γ : Fin l → Fin n → U_F) : UniformHypergraph r (Fin n) where
  edges := by
    classical
    exact ((univ : Finset (Fin n)).powersetCard r).filter fun X ↦
      ∃ t : Fin l, (∀ u ∈ X, ∀ v ∈ X, u ≠ v → β s(u, v) = t) ∧ X.image (γ t) ∈ F.edges
  edge_card _ hX := by
    classical
    exact (mem_powersetCard.mp (mem_filter.mp hX).1).2

private lemma mem_edges_coloredHypergraph_iff' {r n l : ℕ} {U_F : Type*}
    [DecidableEq U_F] {F : UniformHypergraph r U_F} {β : Sym2 (Fin n) → Fin l}
    {γ : Fin l → Fin n → U_F} {X : Finset (Fin n)} :
    X ∈ (coloredHypergraph' F β γ).edges ↔
      #X = r ∧ ∃ t : Fin l, (∀ u ∈ X, ∀ v ∈ X, u ≠ v → β s(u, v) = t) ∧
        X.image (γ t) ∈ F.edges := by
  classical
  change X ∈ ((univ : Finset (Fin n)).powersetCard r).filter _ ↔ _
  simp [mem_filter, mem_powersetCard]

private lemma edges_nonempty_of_not_isHom {r : ℕ} {U_F U_G : Type*} [DecidableEq U_F]
    [Nonempty U_F] {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hnot : ¬ ∃ φ : U_G → U_F, G.IsHom F φ) : G.edges.Nonempty := by
  by_contra hG0
  rw [not_nonempty_iff_eq_empty] at hG0
  exact hnot ⟨fun _ ↦ Classical.arbitrary U_F,
    isHom_iff.mpr fun e he ↦ False.elim (notMem_empty e (hG0 ▸ he))⟩

private lemma not_embeds_coloredHypergraph' {r n l : ℕ} {U_F U_G : Type*}
    [DecidableEq U_F] {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hconn : IsTightlyConnected G 2) (hG_edges : G.edges.Nonempty)
    (hnot : ¬ ∃ φ : U_G → U_F, G.IsHom F φ)
    (β : Sym2 (Fin n) → Fin l) (γ : Fin l → Fin n → U_F) :
    ¬ G.Embeds (coloredHypergraph' F β γ) := by
  classical
  intro hEmb
  rcases embeds_iff.mp hEmb with ⟨f, hf_emb⟩
  rcases isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
  have hex_color : ∀ e ∈ G.edges, ∃ t : Fin l,
      (∀ u ∈ e.image f, ∀ v ∈ e.image f, u ≠ v → β s(u, v) = t) ∧
        (e.image f).image (γ t) ∈ F.edges := fun e he ↦
    (mem_edges_coloredHypergraph_iff'.mp (hf_hom.image_mem he)).2
  let colorOf : ∀ e : Finset U_G, e ∈ G.edges → Fin l := fun e he ↦
    Classical.choose (hex_color e he)
  have hcolor_spec : ∀ (e : Finset U_G) (he : e ∈ G.edges),
      (∀ u ∈ e.image f, ∀ v ∈ e.image f, u ≠ v → β s(u, v) = colorOf e he) ∧
        (e.image f).image (γ (colorOf e he)) ∈ F.edges := fun e he ↦
    Classical.choose_spec (hex_color e he)
  have hcolor_share : ∀ {e₁ e₂ : Finset U_G} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
      {S : Finset U_G}, #S = 2 → S ⊆ e₁ → S ⊆ e₂ → colorOf e₁ he₁ = colorOf e₂ he₂ := by
    intro e₁ e₂ he₁ he₂ S hS2 hSe₁ hSe₂
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS2
    have ha1 := mem_image_of_mem f (hSe₁ (mem_insert_self _ _))
    have hb1 := mem_image_of_mem f (hSe₁ (mem_insert_of_mem (mem_singleton_self _)))
    have ha2 := mem_image_of_mem f (hSe₂ (mem_insert_self _ _))
    have hb2 := mem_image_of_mem f (hSe₂ (mem_insert_of_mem (mem_singleton_self _)))
    exact ((hcolor_spec e₁ he₁).1 (f a) ha1 (f b) hb1 (hf_inj.ne hab)).symm.trans
      ((hcolor_spec e₂ he₂).1 (f a) ha2 (f b) hb2 (hf_inj.ne hab))
  rw [isTightlyConnected_def] at hconn
  rcases hconn with ⟨t_cnt, seq, _, hrange, hstep⟩
  have ht_pos : 0 < t_cnt := by
    by_contra h0; obtain rfl : t_cnt = 0 := by omega
    rcases hG_edges with ⟨e₀, he₀⟩
    have hmem : e₀ ∈ (G.edges : Set (Finset U_G)) := he₀
    rw [← hrange] at hmem; rcases hmem with ⟨i, _⟩; exact Fin.elim0 i
  have hseq_mem : ∀ i : Fin t_cnt, seq i ∈ G.edges := fun i ↦ by
    have : seq i ∈ Set.range seq := ⟨i, rfl⟩; rwa [hrange] at this
  let t₀ : Fin l := colorOf (seq ⟨0, ht_pos⟩) (hseq_mem ⟨0, ht_pos⟩)
  have hall_eq : ∀ k : ℕ, ∀ hk : k < t_cnt,
      colorOf (seq ⟨k, hk⟩) (hseq_mem ⟨k, hk⟩) = t₀ := fun k ↦
    Nat.strong_induction_on k fun k ih hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rfl
      · obtain ⟨j, hji, S, hS2, hSi, hSj⟩ := hstep ⟨k, hk⟩ hk_pos
        exact (hcolor_share (hseq_mem ⟨k, hk⟩) (hseq_mem j) hS2 hSi hSj).trans (ih j.1 hji j.2)
  refine hnot ⟨γ t₀ ∘ f, isHom_iff.mpr fun e he ↦ ?_⟩
  have hmem : e ∈ (G.edges : Set (Finset U_G)) := he
  rw [← hrange] at hmem; rcases hmem with ⟨i, rfl⟩
  have himg := (hcolor_spec (seq i) (hseq_mem i)).2
  rwa [hall_eq i.1 i.2, image_image] at himg

private lemma embeds_coloredHypergraph_restrict_of_match' {r n l : ℕ} {U_F : Type*}
    [DecidableEq U_F] {F : UniformHypergraph r U_F} {β : Sym2 (Fin n) → Fin l}
    {γ : Fin l → Fin n → U_F} {W : Finset (Fin n)} {t : Fin l} {φ : U_F → Fin n}
    (hφW : ∀ u, φ u ∈ W) (hφinj : Function.Injective φ)
    (hφadj : ∀ u₁ u₂, (shadowGraph F).Adj u₁ u₂ → (colorGraph β t).Adj (φ u₁) (φ u₂))
    (hγ : ∀ u, γ t (φ u) = u) :
    F.Embeds ((coloredHypergraph' F β γ).restrict W) := by
  classical
  rw [embeds_restrict_iff]
  refine ⟨φ, isEmbed_iff.mpr ⟨hφinj, isHom_iff.mpr fun e he ↦ ?_⟩, hφW⟩
  rw [mem_edges_coloredHypergraph_iff']
  refine ⟨by rw [card_image_of_injective e hφinj, F.edge_card e he], t, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases mem_image.mp hy with ⟨v, hv, rfl⟩
    exact (colorGraph_adj_iff.mp (hφadj u v
      (shadowGraph_adj_iff.mpr ⟨fun h ↦ hxy (congrArg φ h), e, he, hu, hv⟩))).1
  · rwa [image_image, show γ t ∘ φ = id from funext hγ, image_id]

private lemma card_filter_forall_block_ne' {D U ι : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype ι]
    (B : ι → Finset D) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (target : ∀ i : ι, ↥(B i) → U) :
    (Fintype.card {γ : D → U // ∀ i : ι, (fun x : ↥(B i) ↦ γ x.1) ≠ target i}) =
      (∏ i : ι, (Fintype.card U ^ #(B i) - 1)) * Fintype.card U ^ #(univ \ univ.biUnion B) := by
  classical
  let Uall : Finset D := univ.biUnion B
  let R : Finset D := univ \ Uall
  let chooseIdx : ∀ d ∈ Uall, Σ i : ι, ↥(B i) := fun d hd ↦
    ⟨Classical.choose (mem_biUnion.mp hd), ⟨d, (Classical.choose_spec (mem_biUnion.mp hd)).2⟩⟩
  let equivD : D ≃ (Σ i : ι, ↥(B i)) ⊕ ↥R :=
    { toFun := fun d ↦
        if hd : d ∈ Uall then Sum.inl (chooseIdx d hd)
        else Sum.inr ⟨d, mem_sdiff.mpr ⟨mem_univ d, hd⟩⟩
      invFun := fun
        | Sum.inl ⟨_, x⟩ => x.1
        | Sum.inr y => y.1
      left_inv := fun d ↦ by by_cases hd : d ∈ Uall <;> simp [hd, chooseIdx]
      right_inv := fun
        | Sum.inl ⟨i, x⟩ => by
          have hd : x.1 ∈ Uall := mem_biUnion.mpr ⟨i, mem_univ i, x.2⟩
          simp only [hd, ↓reduceDIte]
          have hci : (chooseIdx x.1 hd).1 = i := by
            by_contra hne
            exact disjoint_left.mp (hdisj hne) (chooseIdx x.1 hd).2.2 x.2
          rcases h : chooseIdx x.1 hd with ⟨j, y⟩
          rw [h] at hci; dsimp only at hci; subst hci
          obtain rfl : y = x := Subtype.ext (congrArg (fun p : Σ i : ι, ↥(B i) ↦ p.2.1) h).symm
          rfl
        | Sum.inr y => by simp [(mem_sdiff.mp y.2).2] }
  let equivF : {γ : D → U // ∀ i : ι, (fun x : ↥(B i) ↦ γ x.1) ≠ target i} ≃
      ((i : ι) → {g : ↥(B i) → U // g ≠ target i}) × (↥R → U) :=
    { toFun := fun γ ↦ (fun i ↦ ⟨fun x ↦ γ.1 x.1, γ.2 i⟩, fun y ↦ γ.1 y.1)
      invFun := fun ⟨f, g⟩ ↦
        ⟨fun d ↦ Sum.elim (fun p : Σ i : ι, ↥(B i) ↦ (f p.1).1 p.2) g (equivD d),
         fun i h ↦ (f i).2 (funext fun x ↦ by
          have heq := congrFun h x; dsimp only at heq
          have hd : equivD x.1 = Sum.inl ⟨i, x⟩ := equivD.eq_symm_apply.mp rfl
          rwa [hd, Sum.elim_inl] at heq)⟩
      left_inv := fun γ ↦ Subtype.ext <| funext fun d ↦ by
        dsimp only
        rcases h : equivD d with ⟨i, x⟩ | y <;>
          exact congrArg γ.1 ((congrArg equivD.symm h).symm.trans (equivD.symm_apply_apply d))
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext
        (funext fun i ↦ Subtype.ext <| funext fun x ↦ by
          have hd : equivD x.1 = Sum.inl ⟨i, x⟩ := equivD.eq_symm_apply.mp rfl
          simp [hd])
        (funext fun y ↦ by
          have hd : equivD y.1 = Sum.inr y := equivD.eq_symm_apply.mp rfl
          simp [hd]) }
  rw [Fintype.card_congr equivF, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun,
    Fintype.card_coe]
  exact congrArg (· * _) (prod_congr rfl fun i _ ↦ by
    rw [Fintype.card_subtype_compl]; simp [Fintype.card_unique])

private lemma union_bound_good_embeddings_half {n l w : ℕ} {U_F : Type*} [Fintype U_F]
    [DecidableEq U_F] (F : UniformHypergraph 3 U_F) (hpos : 0 < Fintype.card U_F)
    (β : Sym2 (Fin n) → Fin l)
    (hβ : ∀ W : Finset (Fin n), #W = w →
      ∃ T_good : Finset (Fin l), #T_good = l - l / 2 ∧
        ∀ t ∈ T_good, HasDisjointShadows F (colorGraph β t) W (w / (2 * Fintype.card U_F)))
    (hbound : (n.choose w : ℝ) *
      (1 - 1 / ((Fintype.card U_F : ℝ) ^ Fintype.card U_F)) ^
        ((l - l / 2) * (w / (2 * Fintype.card U_F))) < 1) :
    ∃ γ : Fin l → Fin n → U_F,
      ∀ W : Finset (Fin n), #W = w → F.Embeds ((coloredHypergraph' F β γ).restrict W) := by
  classical
  let v := Fintype.card U_F
  let l₀ := l - l / 2
  let k_max := w / (2 * v)
  by_cases hwn : n < w
  · refine ⟨fun _ _ ↦ Classical.choice (Fintype.card_pos_iff.mp hpos), fun W hW ↦ False.elim ?_⟩
    have hle : #W ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n); omega
  · push Not at hwn
    let Wset : Finset (Finset (Fin n)) := univ.powersetCard w
    let badW : Finset (Fin n) → Finset (Fin l × Fin n → U_F) := fun W ↦
      univ.filter fun γ ↦ ¬ F.Embeds ((coloredHypergraph' F β (Function.curry γ)).restrict W)
    let bad : Finset (Fin l × Fin n → U_F) := Wset.biUnion badW
    have hW_frac : ∀ W ∈ Wset,
        (#(badW W) : ℝ) / ((v : ℝ) ^ (l * n)) ≤ (1 - 1 / ((v : ℝ) ^ v)) ^ (l₀ * k_max) := by
      intro W hW
      obtain ⟨T_good, hT_card, hT_good⟩ := hβ W (mem_powersetCard.mp hW).2
      let eT : Fin l₀ ≃ ↥T_good :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
      have hex : ∀ i : Fin l₀, HasDisjointShadows F (colorGraph β (eT i).1) W k_max :=
        fun i ↦ hT_good (eT i).1 (eT i).2
      let φ : Fin l₀ → Fin k_max → U_F → Fin n := fun i ↦ Classical.choose (hex i)
      have hφ : ∀ i : Fin l₀, (∀ j u, φ i j u ∈ W) ∧ (∀ j, Function.Injective (φ i j)) ∧
          (∀ j u₁ u₂, (shadowGraph F).Adj u₁ u₂ →
            (colorGraph β (eT i).1).Adj (φ i j u₁) (φ i j u₂)) ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (univ.image (φ i j₁)) (univ.image (φ i j₂))) :=
        fun i ↦ Classical.choose_spec (hex i)
      let B : Fin l₀ × Fin k_max → Finset (Fin l × Fin n) := fun ⟨i, j⟩ ↦
        univ.image fun u : U_F ↦ ((eT i).1, φ i j u)
      have hB_card : ∀ p : Fin l₀ × Fin k_max, #(B p) = v := fun ⟨i, j⟩ ↦ by
        rw [card_image_of_injective _ (fun _ _ h ↦ (hφ i).2.1 j (Prod.ext_iff.mp h).2), card_univ]
      have hB_disj : Pairwise fun p₁ p₂ ↦ Disjoint (B p₁) (B p₂) := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne; rw [disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨u₁, _, rfl⟩; rcases mem_image.mp hx2 with ⟨u₂, _, heq⟩
        obtain ⟨ht_eq, hφ_eq⟩ := Prod.ext_iff.mp heq
        dsimp only at ht_eq hφ_eq
        obtain rfl : i₁ = i₂ := eT.injective (Subtype.ext ht_eq.symm)
        exact disjoint_left.mp ((hφ i₁).2.2.2 fun h ↦ hne (Prod.ext rfl h))
          (mem_image_of_mem _ (mem_univ u₁)) (hφ_eq.symm ▸ mem_image_of_mem _ (mem_univ u₂))
      let target : ∀ p : Fin l₀ × Fin k_max, ↥(B p) → U_F := fun _ x ↦
        Classical.choose (mem_image.mp x.2)
      have htarget_spec : ∀ (i : Fin l₀) (j : Fin k_max) (u : U_F),
          target (i, j) ⟨((eT i).1, φ i j u), mem_image_of_mem _ (mem_univ u)⟩ = u :=
        fun i j u ↦ (hφ i).2.1 j (Prod.ext_iff.mp (Classical.choose_spec (mem_image.mp
          (mem_image_of_mem (fun u' : U_F ↦ ((eT i).1, φ i j u')) (mem_univ u)))).2).2
      have hsub_bad : badW W ⊆ (univ : Finset (Fin l × Fin n → U_F)).filter
          fun γ ↦ ∀ p : Fin l₀ × Fin k_max, (fun x : ↥(B p) ↦ γ x.1) ≠ target p :=
        fun γ hγ ↦ mem_filter.mpr ⟨mem_univ _, fun ⟨i, j⟩ heq ↦
          (mem_filter.mp hγ).2 <| embeds_coloredHypergraph_restrict_of_match'
            ((hφ i).1 j) ((hφ i).2.1 j) ((hφ i).2.2.1 j) fun u ↦ by
              have h1 := congrFun heq ⟨((eT i).1, φ i j u), mem_image_of_mem _ (mem_univ u)⟩
              dsimp [Function.curry] at h1; exact h1.trans (htarget_spec i j u)⟩
      let R : Finset (Fin l × Fin n) := univ \ univ.biUnion B
      have hcard_le : #(badW W) ≤ (v ^ v - 1) ^ (l₀ * k_max) * v ^ #R := by
        have h1 := ((card_le_card hsub_bad).trans_eq (Fintype.card_subtype _).symm).trans_eq
          (card_filter_forall_block_ne' B hB_disj target)
        simpa [hB_card, Fintype.card_fin, R] using h1
      have hU_card : (l₀ * k_max) * v + #R = l * n := by
        have htot : #(univ : Finset (Fin l × Fin n)) = l * n := by simp [Fintype.card_fin]
        have hbi : #(univ.biUnion B) = (l₀ * k_max) * v := by
          rw [card_biUnion (fun _ _ _ _ hne ↦ hB_disj hne)]; simp [hB_card, Fintype.card_fin]
        rw [← hbi, ← htot, show #R = #(univ : Finset (Fin l × Fin n)) - #(univ.biUnion B) from
          card_sdiff_of_subset (subset_univ _)]
        exact Nat.add_sub_cancel' (card_le_univ _)
      have hcast : (#(badW W) : ℝ) ≤ ((v : ℝ) ^ v - 1) ^ (l₀ * k_max) * (v : ℝ) ^ #R := by
        have hsub1 : ((v ^ v - 1 : ℕ) : ℝ) = (v : ℝ) ^ v - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow v v hpos), Nat.cast_pow, Nat.cast_one]
        simpa [hsub1] using (by exact_mod_cast hcard_le :
          (#(badW W) : ℝ) ≤ ((v ^ v - 1 : ℕ) : ℝ) ^ (l₀ * k_max) * (v : ℝ) ^ #R)
      calc
        (#(badW W) : ℝ) / ((v : ℝ) ^ (l * n)) ≤
            (((v : ℝ) ^ v - 1) ^ (l₀ * k_max) * (v : ℝ) ^ #R) / ((v : ℝ) ^ (l * n)) :=
          div_le_div_of_nonneg_right hcast (by positivity)
        _ = (((v : ℝ) ^ v - 1) ^ (l₀ * k_max) * (v : ℝ) ^ #R) /
              (((v : ℝ) ^ v) ^ (l₀ * k_max) * (v : ℝ) ^ #R) := by
          rw [← pow_mul, ← pow_add, mul_comm v (l₀ * k_max), hU_card]
        _ = (1 - 1 / ((v : ℝ) ^ v)) ^ (l₀ * k_max) := by
          rw [mul_div_mul_right _ _ (by positivity), ← div_pow]; congr 1; field_simp
    have hbad_lt : (#bad : ℝ) < (v : ℝ) ^ (l * n) := by
      have hWset_card : #Wset = n.choose w := by simp [Wset, Fintype.card_fin]
      have hsum_le : (∑ W ∈ Wset, (#(badW W) : ℝ) / ((v : ℝ) ^ (l * n))) ≤
          (n.choose w : ℝ) * (1 - 1 / ((v : ℝ) ^ v)) ^ (l₀ * k_max) :=
        (sum_le_sum hW_frac).trans_eq (by rw [sum_const, nsmul_eq_mul, hWset_card])
      have hdiv_lt : (∑ W ∈ Wset, (#(badW W) : ℝ)) / ((v : ℝ) ^ (l * n)) < 1 := by
        rw [sum_div]; exact hsum_le.trans_lt hbound
      rw [div_lt_one (by positivity)] at hdiv_lt
      exact (by exact_mod_cast (card_biUnion_le : #bad ≤ _) : (#bad : ℝ) ≤ _).trans_lt hdiv_lt
    have hbad_nat : #bad < #(univ : Finset (Fin l × Fin n → U_F)) := by
      have huniv : (#(univ : Finset (Fin l × Fin n → U_F)) : ℝ) = (v : ℝ) ^ (l * n) := by
        simp [v, Fintype.card_fin]
      exact_mod_cast (huniv ▸ hbad_lt)
    obtain ⟨γ₀, -, hγ₀⟩ := exists_mem_notMem_of_card_lt_card hbad_nat
    exact ⟨Function.curry γ₀, fun W hW ↦ by_contra fun hnot ↦ hγ₀
      (mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨subset_univ _, hW⟩,
        mem_filter.mpr ⟨mem_univ _, hnot⟩⟩)⟩

/-- For any $3$-uniform hypergraph $F$ on a nonempty finite vertex set whose $2$-shadow satisfies
the balanced density bound $e(F') / (v(F') - 1) \le e(\partial_2 F) / (v(F) - 1)$ on all nonempty
subgraphs $F' \subseteq \partial_2 F$, there exists $c > 0$ depending only on $F$ such that for
every $2$-tightly connected $3$-graph $G$ not homomorphic to $F$ and all sufficiently large $n$,
$f_{F, G}(n) \le c (\log n)^{e(\partial_2 F) / (v(F) - 1)}$. -/
theorem erdosRogersNumber_le_log_pow_shadowRatio_of_tightlyConnected
    {U_F : Type*} [Fintype U_F] [DecidableEq U_F] [Nonempty U_F] (F : UniformHypergraph 3 U_F)
    (hbal : ∀ H : (shadowGraph F).Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
        ((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {U_G : Type*} [Fintype U_G] (G : UniformHypergraph 3 U_G),
      IsTightlyConnected G 2 → (¬ ∃ φ : U_G → U_F, G.IsHom F φ) →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          (erdosRogersNumber F G n : ℝ) ≤
            c * (Real.log n) ^ (((shadowGraph F).edgeSet.ncard : ℝ) /
              ((Fintype.card U_F : ℝ) - 1)) := by
  obtain ⟨v, hv_eq⟩ : ∃ v : ℕ, v = Fintype.card U_F := ⟨_, rfl⟩
  have hv_pos : 0 < v := hv_eq ▸ Fintype.card_pos
  by_cases hF_edges : F.edges.Nonempty
  · obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁ : ℝ, c₁ = 16 * (v : ℝ) ^ (v + 1) := ⟨_, rfl⟩
    have hc₁_ge16 : 16 ≤ c₁ := by
      linarith [one_le_pow₀ (by exact_mod_cast hv_pos : (1 : ℝ) ≤ (v : ℝ)) (n := v + 1)]
    obtain ⟨c₂, hc₂_pos, N₂, hClaim⟩ := exists_balanced_coloring F hF_edges hbal hc₁_ge16
    refine ⟨c₂ + 1, by linarith, fun {U_G} _ G hconn hnot ↦ ?_⟩
    have hG_edges := edges_nonempty_of_not_isHom hnot
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1))
    refine ⟨max 3 (max N₁ N₂), fun n hn ↦ ?_⟩
    have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_ge1 : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr (hN₁ n hnN₁)
    have hCn := hClaim n hnN₂; dsimp only at hCn
    generalize hβr_eq :
      ((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1) = β_ratio at hCn ⊢
    generalize hl_eq : Nat.ceil (c₁ * Real.log n) = l at hCn
    generalize hw_eq : Nat.ceil (c₂ * (Real.log n) ^ β_ratio) = w at hCn
    have hchoose_exp : (n.choose w : ℝ) ≤ Real.exp ((w : ℝ) * Real.log n) :=
      choose_le_exp_mul_log hn_pos
    generalize hL_eq : Real.log n = L at hL_ge1 hl_eq hw_eq hchoose_exp ⊢
    rcases hCn with ⟨hw_ge4v', β, hβ⟩
    have hβ_nn : 0 ≤ β_ratio := by
      rw [← hβr_eq]
      have h2 : (1 : ℝ) ≤ (Fintype.card U_F : ℝ) := by exact_mod_cast (hv_eq ▸ hv_pos)
      exact div_nonneg (by positivity) (by linarith)
    have hLβ_ge1 : 1 ≤ L ^ β_ratio := Real.one_le_rpow hL_ge1 hβ_nn
    have hl_ge : c₁ * L ≤ (l : ℝ) := hl_eq ▸ Nat.le_ceil _
    have hw_le : (w : ℝ) ≤ (c₂ + 1) * L ^ β_ratio := by
      have hlt : (w : ℝ) < c₂ * L ^ β_ratio + 1 := hw_eq ▸ Nat.ceil_lt_add_one (by positivity)
      linarith [show c₂ * L ^ β_ratio + L ^ β_ratio = (c₂ + 1) * L ^ β_ratio by ring]
    have hw_ge4v : 4 * v ≤ w := hv_eq ▸ hw_ge4v'
    have h2v_pos : 0 < 2 * v := Nat.mul_pos (by decide) hv_pos
    have hprob2 : (n.choose w : ℝ) *
        (1 - 1 / ((Fintype.card U_F : ℝ) ^ Fintype.card U_F)) ^
          ((l - l / 2) * (w / (2 * Fintype.card U_F))) < 1 := by
      rw [← hv_eq]
      have hk_ge : (w : ℝ) / (4 * (v : ℝ)) ≤ (w / (2 * v) : ℕ) := by
        have hlt : w < (w / (2 * v)) * (2 * v) + 2 * v := Nat.lt_div_mul_add h2v_pos
        have hk1 : 1 ≤ w / (2 * v) := Nat.div_pos (by omega) h2v_pos
        have hle1 : (w / (2 * v)) * (2 * v) + 2 * v ≤ (2 * (w / (2 * v))) * (2 * v) := by
          linarith [Nat.mul_le_mul_right (2 * v) (by omega : w / (2 * v) + 1 ≤ 2 * (w / (2 * v)))]
        have hcast : (w : ℝ) ≤ 4 * (v : ℝ) * (w / (2 * v) : ℕ) := by
          exact_mod_cast hlt.le.trans (hle1.trans_eq (by ring))
        rwa [div_le_iff₀' (by positivity)]
      have hl₀_ge : (c₁ / 2) * L ≤ ((l - l / 2 : ℕ) : ℝ) := by
        have hcast : (l : ℝ) ≤ 2 * ((l - l / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : l ≤ 2 * (l - l / 2))
        linarith
      have hbase_nn : 0 ≤ 1 - 1 / ((v : ℝ) ^ v) := by
        have h1 : (1 : ℝ) ≤ (v : ℝ) ^ v := one_le_pow₀ (by exact_mod_cast hv_pos)
        linarith [div_le_one_of_le₀ h1 (by positivity)]
      have hbase_exp : 1 - 1 / ((v : ℝ) ^ v) ≤ Real.exp (-(1 / ((v : ℝ) ^ v))) := by
        linarith [Real.add_one_le_exp (-(1 / ((v : ℝ) ^ v)))]
      have hpow_exp : (1 - 1 / ((v : ℝ) ^ v)) ^ ((l - l / 2) * (w / (2 * v))) ≤
          Real.exp (-2 * (w : ℝ) * L) := by
        calc
          (1 - 1 / ((v : ℝ) ^ v)) ^ ((l - l / 2) * (w / (2 * v))) ≤
              (Real.exp (-(1 / ((v : ℝ) ^ v)))) ^ ((l - l / 2) * (w / (2 * v))) :=
            pow_le_pow_left₀ hbase_nn hbase_exp _
          _ = Real.exp ((((l - l / 2) * (w / (2 * v)) : ℕ) : ℝ) * (-(1 / ((v : ℝ) ^ v)))) :=
            (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (-2 * (w : ℝ) * L) := by
            rw [Real.exp_le_exp]
            have hprod : ((c₁ / 2) * L) * ((w : ℝ) / (4 * (v : ℝ))) ≤
                (((l - l / 2) * (w / (2 * v)) : ℕ) : ℝ) := by
              rw [Nat.cast_mul]; exact mul_le_mul hl₀_ge hk_ge (by positivity) (by positivity)
            have h2 : 2 * (w : ℝ) * L ≤
                (((l - l / 2) * (w / (2 * v)) : ℕ) : ℝ) * (1 / ((v : ℝ) ^ v)) := by
              rw [← show ((c₁ / 2) * L) * ((w : ℝ) / (4 * (v : ℝ))) * (1 / ((v : ℝ) ^ v)) =
                2 * (w : ℝ) * L by rw [hc₁_eq, pow_succ]; field_simp; ring]
              exact mul_le_mul_of_nonneg_right hprod (by positivity)
            linarith [show ((((l - l / 2) * (w / (2 * v)) : ℕ) : ℝ) * (-(1 / ((v : ℝ) ^ v)))) =
              -((((l - l / 2) * (w / (2 * v)) : ℕ) : ℝ) * (1 / ((v : ℝ) ^ v))) by ring]
      have hwL_pos : 0 < (w : ℝ) * L :=
        mul_pos (by exact_mod_cast (by omega : 0 < w)) (by linarith)
      calc
        (n.choose w : ℝ) * (1 - 1 / ((v : ℝ) ^ v)) ^ ((l - l / 2) * (w / (2 * v))) ≤
            Real.exp ((w : ℝ) * L) * Real.exp (-2 * (w : ℝ) * L) :=
          mul_le_mul hchoose_exp hpow_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(w : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
        _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    obtain ⟨γ, hγ⟩ := union_bound_good_embeddings_half F (hv_eq ▸ hv_pos) β hβ hprob2
    have her_le : erdosRogersNumber F G n ≤ w :=
      erdosRogersNumber_le_of_exists F G
        ⟨coloredHypergraph' F β γ, not_embeds_coloredHypergraph' hconn hG_edges hnot β γ, hγ⟩
    exact (by exact_mod_cast her_le : (erdosRogersNumber F G n : ℝ) ≤ (w : ℝ)).trans hw_le
  · rw [not_nonempty_iff_eq_empty] at hF_edges
    refine ⟨(v : ℝ) + 1, by positivity, fun {U_G} _ G _ hnot ↦ ⟨3, fun n _ ↦ ?_⟩⟩
    have hG_edges := edges_nonempty_of_not_isHom hnot
    have her_le_v : erdosRogersNumber F G n ≤ v := by
      refine erdosRogersNumber_le_of_exists F G ⟨empty 3 (Fin n), ?_, fun W hW ↦ ?_⟩
      · intro hEmb
        rcases embeds_iff.mp hEmb with ⟨_, hf_emb⟩
        rcases hG_edges with ⟨e, he⟩
        have he' := (isEmbed_iff.mp hf_emb).2.image_mem he
        rw [edges_empty] at he'; exact notMem_empty _ he'
      · rw [embeds_restrict_iff]
        obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
          (by rw [← hv_eq, Fintype.card_coe, hW] : Fintype.card U_F ≤ Fintype.card ↥W)
        exact ⟨fun u ↦ (emb u).1, isEmbed_iff.mpr ⟨fun _ _ h ↦ emb.injective (Subtype.ext h),
          isHom_iff.mpr fun e he ↦ False.elim (notMem_empty e (hF_edges ▸ he))⟩,
          fun u ↦ (emb u).2⟩
    have hshad_empty : (shadowGraph F).edgeSet = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hshad ↦
        ((shadowGraph_edgeSet_nonempty_iff (by decide : 2 ≤ 3)).mp hshad).ne_empty hF_edges
    rw [hshad_empty, Set.ncard_empty, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    linarith [show (erdosRogersNumber F G n : ℝ) ≤ (v : ℝ) by exact_mod_cast her_le_v]

end BalancedShadowUpper

/-! ### 2. Strictness comparison and the $K^3_3$ specialization -/

section StrictnessAndRamsey

/-- Whenever a $3$-uniform hypergraph $F$ satisfies the balanced $2$-shadow condition, the
exponent $e(\partial_2 F) / (v(F) - 1)$ equals `betaExp F`. -/
theorem shadowRatio_eq_betaExp_of_balanced {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph 3 U_F)
    (hbal : ∀ H : (shadowGraph F).Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
        ((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1)) :
    ((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1) = betaExp F := by
  by_cases hshad : (shadowGraph F).edgeSet.Nonempty
  · refine le_antisymm ?_ ?_
    · have htop : (⊤ : (shadowGraph F).Subgraph).edgeSet.Nonempty := by simpa using hshad
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using le_betaExp_of_subgraph F htop
    · obtain ⟨H, hH, hEq⟩ := exists_subgraph_eq_betaExp F hshad
      exact hEq.trans_le (hbal H hH)
  · rw [Set.not_nonempty_iff_eq_empty.mp hshad, Set.ncard_empty, Nat.cast_zero, zero_div,
      betaExp_eq_zero_of_not_nonempty F hshad]

/-- Whenever a nonempty-edge $3$-uniform hypergraph $F$ satisfies the balanced $2$-shadow
condition, its balanced-shadow exponent $e(\partial_2 F) / (v(F) - 1)$ is strictly smaller than
`alphaExp F`. -/
theorem shadowRatio_lt_alphaExp_of_balanced {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph 3 U_F) (hF : F.edges.Nonempty)
    (hbal : ∀ H : (shadowGraph F).Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
        ((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1)) :
    ((shadowGraph F).edgeSet.ncard : ℝ) / ((Fintype.card U_F : ℝ) - 1) < alphaExp F := by
  rw [shadowRatio_eq_betaExp_of_balanced F hbal]
  exact betaExp_lt_alphaExp F ((shadowGraph_edgeSet_nonempty_iff (by decide : 2 ≤ 3)).mpr hF)

private lemma shadowGraph_complete_three_edgeSet_ncard :
    (shadowGraph (complete 3 (Fin 3))).edgeSet.ncard = 3 := by
  classical
  have htop : shadowGraph (complete 3 (Fin 3)) = ⊤ := by
    ext u v; rw [shadowGraph_adj_iff, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, univ, by rw [mem_edges_complete]; simp,
      mem_univ u, mem_univ v⟩⟩
  rw [htop, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

private lemma subgraph_complete_three_cases
    {H : (shadowGraph (complete 3 (Fin 3))).Subgraph} (hH : H.edgeSet.Nonempty) :
    (H.verts.ncard = 2 ∧ H.edgeSet.ncard ≤ 1) ∨ (H.verts.ncard = 3 ∧ H.edgeSet.ncard ≤ 3) := by
  have hv2 : 2 ≤ H.verts.ncard := subgraph_two_le_verts_ncard_shadow' hH
  have hv3 : H.verts.ncard ≤ 3 := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ H.verts) (Set.toFinite _)
  have he3 : H.edgeSet.ncard ≤ 3 := by
    simpa [shadowGraph_complete_three_edgeSet_ncard] using
      Set.ncard_le_ncard H.edgeSet_subset (Set.toFinite _)
  rcases (by omega : H.verts.ncard = 2 ∨ H.verts.ncard = 3) with hv_eq2 | hv_eq3
  · obtain ⟨a, b, _, hverts⟩ := Set.ncard_eq_two.mp hv_eq2
    have he_sub : H.edgeSet ⊆ ({s(a, b)} : Set (Sym2 (Fin 3))) := fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      have hx : x ∈ ({a, b} : Set (Fin 3)) := hverts ▸ H.edge_vert he
      have hy : y ∈ ({a, b} : Set (Fin 3)) := hverts ▸ H.edge_vert he.symm
      have hxy : x ≠ y := he.ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (hxy rfl)
    exact Or.inl ⟨hv_eq2,
      (Set.ncard_le_ncard he_sub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)⟩
  · exact Or.inr ⟨hv_eq3, he3⟩

private lemma balanced_shadowGraph_complete_three :
    ∀ H : (shadowGraph (complete 3 (Fin 3))).Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
        ((shadowGraph (complete 3 (Fin 3))).edgeSet.ncard : ℝ) /
          ((Fintype.card (Fin 3) : ℝ) - 1) := by
  intro H hH
  rw [shadowGraph_complete_three_edgeSet_ncard, Fintype.card_fin]
  rcases subgraph_complete_three_cases hH with ⟨hv2, he1⟩ | ⟨hv3, he3⟩
  · have he1_R : (H.edgeSet.ncard : ℝ) ≤ 1 := by exact_mod_cast he1
    rw [hv2]; norm_num; linarith
  · have he3_R : (H.edgeSet.ncard : ℝ) ≤ 3 := by exact_mod_cast he3
    rw [hv3]; norm_num; linarith

/-- For $K^3_3$ (`complete 3 (Fin 3)`), `betaExp (complete 3 (Fin 3)) = 3 / 2` and
`alphaExp (complete 3 (Fin 3)) = 2`. -/
theorem betaExp_and_alphaExp_complete_three :
    betaExp (complete 3 (Fin 3)) = (3 : ℝ) / 2 ∧ alphaExp (complete 3 (Fin 3)) = 2 := by
  refine ⟨?_, ?_⟩
  · have heq := shadowRatio_eq_betaExp_of_balanced (complete 3 (Fin 3))
      balanced_shadowGraph_complete_three
    rw [shadowGraph_complete_three_edgeSet_ncard, Fintype.card_fin] at heq
    norm_num at heq; exact heq.symm
  · have htop : (⊤ : (shadowGraph (complete 3 (Fin 3))).Subgraph).edgeSet.Nonempty := by
      have hpos : 0 < (shadowGraph (complete 3 (Fin 3))).edgeSet.ncard := by
        rw [shadowGraph_complete_three_edgeSet_ncard]; decide
      simpa using (Set.ncard_pos (Set.toFinite _)).mp hpos
    refine le_antisymm ?_ ?_
    · rw [alphaExp_def]
      refine csSup_le ⟨_, ⊤, htop, rfl⟩ ?_
      rintro _ ⟨H, hH, rfl⟩
      dsimp only
      rcases subgraph_complete_three_cases hH with ⟨hv2, he1⟩ | ⟨hv3, he3⟩
      · have he1_R : (H.edgeSet.ncard : ℝ) ≤ 1 := by exact_mod_cast he1
        rw [hv2]; norm_num; linarith
      · have he3_R : (H.edgeSet.ncard : ℝ) ≤ 3 := by exact_mod_cast he3
        rw [hv3]; norm_num; linarith
    · have hle := le_alphaExp_of_subgraph (complete 3 (Fin 3)) htop
      have he : (⊤ : (shadowGraph (complete 3 (Fin 3))).Subgraph).edgeSet =
          (shadowGraph (complete 3 (Fin 3))).edgeSet := rfl
      have hv : (⊤ : (shadowGraph (complete 3 (Fin 3))).Subgraph).verts = Set.univ := rfl
      rw [he, hv, shadowGraph_complete_three_edgeSet_ncard, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin] at hle
      norm_num at hle; exact hle

/-- Specialization of the balanced $2$-shadow upper bound to $F = K^3_3$ (`complete 3 (Fin 3)`):
there exists an absolute constant $c > 0$ such that for every $2$-tightly connected $3$-uniform
hypergraph $G$ that is not tripartite (not homomorphic to $K^3_3$) and all sufficiently large $n$,
$f_{K^3_3, G}(n) \le c (\log n)^{3/2}$. -/
theorem conlon_et_al_ramsey_upper :
    ∃ c : ℝ, 0 < c ∧ ∀ {U_G : Type*} [Fintype U_G] (G : UniformHypergraph 3 U_G),
      IsTightlyConnected G 2 → (¬ ∃ φ : U_G → Fin 3, G.IsHom (complete 3 (Fin 3)) φ) →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          (erdosRogersNumber (complete 3 (Fin 3)) G n : ℝ) ≤
            c * (Real.log n) ^ ((3 : ℝ) / 2) := by
  obtain ⟨c, hc, hmain⟩ := erdosRogersNumber_le_log_pow_shadowRatio_of_tightlyConnected
    (complete 3 (Fin 3)) balanced_shadowGraph_complete_three
  have hrat : ((shadowGraph (complete 3 (Fin 3))).edgeSet.ncard : ℝ) /
      ((Fintype.card (Fin 3) : ℝ) - 1) = (3 : ℝ) / 2 := by
    rw [shadowGraph_complete_three_edgeSet_ncard, Fintype.card_fin]; norm_num
  rw [hrat] at hmain
  exact ⟨c, hc, hmain⟩

end StrictnessAndRamsey

end Papers.arxiv_2504_03138

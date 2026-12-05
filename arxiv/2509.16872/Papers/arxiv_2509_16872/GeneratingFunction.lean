module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2509_16872.CycleReversalWeight
public import Papers.arxiv_2509_16872.RefinedPieri

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cylinder Embedding and Bivariate / Univariate Good-Orientation Generating Functions

Formalizes the cylinder embedding (`cylinderEmbed`, `cylinderEmbed_injective`,
`cylinderEmbed_add_nat_mul`), the bivariate and ribbon-count univariate generating-function
theorems (`thm:binomial` and $D_{k,m}(\lambda/\mu)$ at §1.3 `L401`, §6 `L1706--1708`), and the
complementary horizontal-strip-size (`|\nu/\mu| = m`) enumeration formulas via commuting
cycle-reversal involutions on unicyclic non-root components of Petrie graphs.
Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`, `thm:binomial` at
§1.3 `L395--401`, §6 `sec:GenFunc` `L1653--1715`). In `arXiv:2509.16872v2`, `thm:binomial` at
`L397` already includes the factor `q^b`, and `exists_mainGenFunc_omitted_q_pow_counterexample`
witnesses necessity of the `q ^ σ₀.invCount` factor.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset Combinatorics
open scoped Graph GoodPair

section CylinderEmbedding
/-! ### 1. Cylinder Embedding of Integer Vertices (§6 `sec:GenFunc`, `L1682`) -/

/-- Cylinder embedding `t ↦ (exp(-2π i t / k), -t / k)` of period `k` (`ℝ → Circle × ℝ`). -/
noncomputable def cylinderEmbed (k : ℕ) (t : ℝ) : Circle × ℝ :=
  (Circle.exp (-2 * Real.pi * t / (k : ℝ)), -t / (k : ℝ))

/-- Definitional formula for `cylinderEmbed`. -/
theorem cylinderEmbed_def (k : ℕ) (t : ℝ) :
    cylinderEmbed k t = (Circle.exp (-2 * Real.pi * t / (k : ℝ)), -t / (k : ℝ)) := (rfl)

/-- For `1 ≤ k`, `cylinderEmbed k` is injective on `ℝ`. -/
theorem cylinderEmbed_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (cylinderEmbed k) := by
  intro t₁ t₂ h; have h2 := congrArg Prod.snd h; simp only [cylinderEmbed_def] at h2
  linarith [(div_left_inj₀ (Nat.cast_pos.mpr hk).ne').mp h2]

/-- Adding `m * k` moves along a vertical generator: `Circle` is fixed, height drops by `m`. -/
theorem cylinderEmbed_add_nat_mul {k : ℕ} (hk : 1 ≤ k) (t : ℝ) (m : ℕ) :
    (cylinderEmbed k (t + (m : ℝ) * (k : ℝ))).1 = (cylinderEmbed k t).1 ∧
      (cylinderEmbed k (t + (m : ℝ) * (k : ℝ))).2 = (cylinderEmbed k t).2 - (m : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  simp only [cylinderEmbed_def]; refine ⟨?_, by field_simp [hk_ne]; ring⟩
  have harg : -2 * Real.pi * (t + (m : ℝ) * (k : ℝ)) / (k : ℝ) =
      (-2 * Real.pi * t / (k : ℝ)) + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hk_ne]; ring
  exact harg ▸ Circle.exp_eq_exp.mpr ⟨-(m : ℤ), rfl⟩

end CylinderEmbedding

section UnicyclicCycleDecomposition
/-! ### 2. Unicyclic Non-Root Components, Cycle Counts, and Bivariate Generating Function -/

private theorem unicyclic_existsUnique_cycle_edges {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hcyc1 : G.cyclomaticNumber = 1) :
    ∃ (u : α) (p : G.Walk u u), p.IsCycle ∧ (∀ e ∈ E(G), ¬ G.IsBridge e ↔ e ∈ p.edges) := by
  have hnotF : ¬ G.IsForest := by
    rw [← Graph.cyclomaticNumber_eq_zero_iff_isForest, hcyc1]; exact one_ne_zero
  rw [Graph.isForest_def] at hnotF; push Not at hnotF; obtain ⟨u, p, hp⟩ := hnotF
  refine ⟨u, p, hp, fun e heE ↦ ⟨fun hnb ↦ ?_, fun hep ↦ hp.not_isBridge_of_le le_rfl hep⟩⟩
  by_contra hnot; let G' := G.deleteEdges {e}
  have : Finite V(G') := by rw [Graph.vertexSet_deleteEdges]; infer_instance
  have : Finite E(G') :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset Graph.deleteEdges_le.edgeSet_mono)
  have hcyc0 : G'.cyclomaticNumber = 0 := by
    have := Graph.cyclomaticNumber_deleteEdges_add_one_of_not_isBridge heE hnb
    dsimp only [G']; omega
  exact (Graph.isForest_def.mp (Graph.cyclomaticNumber_eq_zero_iff_isForest.mp hcyc0))
    (p.transfer Graph.deleteEdges_le fun f hf ↦ by
      rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨p.edges_subset_edgeSet hf, fun heq ↦ hnot (heq ▸ hf)⟩)
    ((Graph.Walk.isCycle_transfer _ p _).mpr hp)

/-- Non-root connected components of `petrieGraphOfEndpoints ep`. -/
noncomputable def nonRootComponents {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    Finset (petrieGraphOfEndpoints ep).ConnectedComponent := by
  classical
  let _inst := Fintype.ofFinite (petrieGraphOfEndpoints ep).ConnectedComponent
  exact Finset.univ.filter fun C ↦ C ≠ (petrieGraphOfEndpoints ep).connectedComponentOf
    (Fin.last n) (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n))

/-- Edge finset of the unique cycle of a non-root connected component `C`. -/
noncomputable def nonRootCycleEdges {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1))
    (C : (petrieGraphOfEndpoints ep).ConnectedComponent) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ ∃ x y, C.1.IsLink i x y ∧ ¬ C.1.IsBridge i

private theorem isCycleEdgeSet_nonRootCycleEdges_aux {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hne : Nonempty (GoodOrientation ep))
    {C : (petrieGraphOfEndpoints ep).ConnectedComponent} (hC : C ∈ nonRootComponents ep) :
    IsCycleEdgeSet ep (nonRootCycleEdges ep C) ∧ (nonRootCycleEdges ep C).Nonempty ∧
      (∀ i : Fin n, i ∈ nonRootCycleEdges ep C →
        ∀ x y, (petrieGraphOfEndpoints ep).IsLink i x y → x ∈ V(C.1) ∧ y ∈ V(C.1)) := by
  classical
  have hCne : C ≠ (petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
      (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n)) := by
    simpa [nonRootComponents] using hC
  obtain ⟨-, hother, -⟩ := card_goodOrientation_ne_zero_spec ep Fintype.card_ne_zero
  have : Finite V(C.1) := Set.Finite.to_subtype (Set.toFinite _)
  have : Finite E(C.1) := Set.Finite.to_subtype (Set.toFinite _)
  obtain ⟨u, p, hp, huniq⟩ := unicyclic_existsUnique_cycle_edges (hother C hCne).1
  have hset_eq : nonRootCycleEdges ep C = (p.mapLe C.property.le).edges.toFinset := by
    ext i; simp only [nonRootCycleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, Graph.Walk.edges_mapLe_eq_edges]
    exact ⟨fun ⟨x, y, hxy, hnb⟩ ↦ (huniq i hxy.edge_mem).mp hnb, fun hip ↦
      let ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet (p.edges_subset_edgeSet hip)
      ⟨x, y, hxy, (huniq i hxy.edge_mem).mpr hip⟩⟩
  have hne_edge : (nonRootCycleEdges ep C).Nonempty := by
    cases hpe : p.edges with
    | nil => exact (hp.not_nil (Graph.Walk.edges_eq_nil.mp hpe)).elim
    | cons e₀ _ =>
      exact ⟨e₀, by rw [hset_eq, List.mem_toFinset, Graph.Walk.edges_mapLe_eq_edges, hpe]; simp⟩
  refine ⟨hset_eq ▸ (isCycleEdgeSet_of_petrieGraphOfEndpoints_isCycle hne
      (hp.mapLe C.property.le)).2, hne_edge, fun i hi x y hxy ↦ ?_⟩
  obtain ⟨x', y', hx'y', -⟩ := (Finset.mem_filter.mp hi).2
  rcases (hx'y'.mono C.property.le).eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx'y'.left_mem, hx'y'.right_mem⟩
  · exact ⟨hx'y'.right_mem, hx'y'.left_mem⟩

/-- For `C ∈ nonRootComponents ep`, `nonRootCycleEdges ep C` is a nonempty `IsCycleEdgeSet`. -/
theorem isCycleEdgeSet_nonRootCycleEdges {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hne : Nonempty (GoodOrientation ep)) {C : (petrieGraphOfEndpoints ep).ConnectedComponent}
    (hC : C ∈ nonRootComponents ep) :
    IsCycleEdgeSet ep (nonRootCycleEdges ep C) ∧ (nonRootCycleEdges ep C).Nonempty :=
  let h := isCycleEdgeSet_nonRootCycleEdges_aux hne hC; ⟨h.1, h.2.1⟩

/-- Distinct non-root components have disjoint cycle edge sets. -/
theorem disjoint_nonRootCycleEdges {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hne : Nonempty (GoodOrientation ep))
    {C₁ C₂ : (petrieGraphOfEndpoints ep).ConnectedComponent}
    (h₁ : C₁ ∈ nonRootComponents ep) (h₂ : C₂ ∈ nonRootComponents ep) (hCne : C₁ ≠ C₂) :
    Disjoint (nonRootCycleEdges ep C₁) (nonRootCycleEdges ep C₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  have hl := (isLink_petrieGraphOfEndpoints_iff ep i (ep i).1 (ep i).2).mpr (Or.inl ⟨rfl, rfl⟩)
  exact hCne (Graph.ConnectedComponent.eq_of_mem_of_mem
    ((isCycleEdgeSet_nonRootCycleEdges_aux hne h₁).2.2 i hi₁ _ _ hl).1
    ((isCycleEdgeSet_nonRootCycleEdges_aux hne h₂).2.2 i hi₂ _ _ hl).1)

/-- Contractible non-root components (even cycle length). -/
noncomputable def contractibleComponents {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    Finset (petrieGraphOfEndpoints ep).ConnectedComponent :=
  (nonRootComponents ep).filter fun C ↦ Even (nonRootCycleEdges ep C).card

/-- Non-contractible non-root components (odd cycle length). -/
noncomputable def nonContractibleComponents {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    Finset (petrieGraphOfEndpoints ep).ConnectedComponent :=
  (nonRootComponents ep).filter fun C ↦ Odd (nonRootCycleEdges ep C).card

/-- Number of contractible cycles `c` of `petrieGraphOfEndpoints ep`. -/
noncomputable def contractibleCycleCount {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) : ℕ :=
  (contractibleComponents ep).card

/-- Number of non-contractible cycles `nc` of `petrieGraphOfEndpoints ep`. -/
noncomputable def nonContractibleCycleCount {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) : ℕ :=
  (nonContractibleComponents ep).card

private theorem contractible_add_nonContractible_eq {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    contractibleCycleCount ep + nonContractibleCycleCount ep = (nonRootComponents ep).card := by
  classical
  rw [contractibleCycleCount, nonContractibleCycleCount, contractibleComponents,
    nonContractibleComponents, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
      fun _ _ he ho ↦ Nat.not_odd_iff_even.mpr he ho)]
  congr 1; ext C; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hC ↦ (Nat.even_or_odd _).elim (fun h ↦ Or.inl ⟨hC, h⟩) (fun h ↦ Or.inr ⟨hC, h⟩)⟩

private theorem card_nonRootComponents_eq {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    (nonRootComponents ep).card = (petrieGraphOfEndpoints ep).componentCount - 1 := by
  classical
  let _inst := Fintype.ofFinite (petrieGraphOfEndpoints ep).ConnectedComponent
  let root := (petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
    (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n))
  have hpart : (nonRootComponents ep).card + 1 =
      Fintype.card (petrieGraphOfEndpoints ep).ConnectedComponent := by
    rw [nonRootComponents, show #{C : (petrieGraphOfEndpoints ep).ConnectedComponent | C ≠ root} =
        #(Finset.univ.erase root) from congrArg Finset.card
      (Finset.ext fun C ↦ by simp [Finset.mem_filter, Finset.mem_erase])]
    exact (Finset.card_erase_add_one (Finset.mem_univ root)).trans Finset.card_univ
  rw [Graph.componentCount_def, Nat.card_eq_fintype_card]; omega

private noncomputable def foldReverse {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hne : Nonempty (GoodOrientation ep)) :
    List (petrieGraphOfEndpoints ep).ConnectedComponent → GoodOrientation ep → GoodOrientation ep
  | [], σ => σ
  | C :: Cs, σ => by
    classical
    exact if hC : C ∈ nonRootComponents ep then GoodOrientation.reverseCycle
      (isCycleEdgeSet_nonRootCycleEdges hne hC).1 (foldReverse hne Cs σ) else foldReverse hne Cs σ

private theorem foldReverse_apply {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hne : Nonempty (GoodOrientation ep))
    {L : List (petrieGraphOfEndpoints ep).ConnectedComponent}
    (hsub : ∀ C ∈ L, C ∈ nonRootComponents ep) (hnodup : L.Nodup) (σ : GoodOrientation ep)
    (i : Fin n) :
    (foldReverse hne L σ).1 i =
      if ∃ C ∈ L, i ∈ nonRootCycleEdges ep C then !(σ.1 i) else σ.1 i := by
  classical
  induction L with
  | nil => simp [foldReverse]
  | cons C Cs ih =>
    rw [List.nodup_cons] at hnodup; have hC := hsub C List.mem_cons_self
    have hsub' : ∀ D ∈ Cs, D ∈ nonRootComponents ep := fun D hD ↦ hsub D (List.mem_cons_of_mem _ hD)
    rw [foldReverse, dite_eq_left hC, GoodOrientation.reverseCycle_apply, ih hsub' hnodup.2]
    by_cases hiC : i ∈ nonRootCycleEdges ep C
    · have hnotCs : ¬ ∃ D ∈ Cs, i ∈ nonRootCycleEdges ep D := fun ⟨D, hDCs, hiD⟩ ↦
        (Finset.disjoint_left.mp (disjoint_nonRootCycleEdges hne hC (hsub' D hDCs)
          (fun heq ↦ hnodup.1 (heq ▸ hDCs))) hiC) hiD
      simp [hiC, hnotCs]
    · by_cases hiCs : ∃ D ∈ Cs, i ∈ nonRootCycleEdges ep D <;> simp [hiC, hiCs]

private theorem foldReverse_weight_of_spec {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hne : Nonempty (GoodOrientation ep))
    (hinvo : ∀ (σ : GoodOrientation ep) {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C)
      (hC_ne : C.Nonempty),
      ((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ) =
          (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Odd C.card then 1 else 0) ∧
        ((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ) =
          (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Even C.card then 1 else 0))
    {L : List (petrieGraphOfEndpoints ep).ConnectedComponent}
    (hsub : ∀ C ∈ L, C ∈ nonRootComponents ep) (hnodup : L.Nodup) (σ₀ : GoodOrientation ep)
    (hmin : ∀ (C : _) (hC : C ∈ nonRootComponents ep),
      σ₀.1 ((nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2) = false) :
    (foldReverse hne L σ₀).size =
        σ₀.size + (L.filter fun C ↦ decide (Odd (nonRootCycleEdges ep C).card)).length ∧
      (foldReverse hne L σ₀).invCount =
        σ₀.invCount + (L.filter fun C ↦ decide (Even (nonRootCycleEdges ep C).card)).length := by
  classical
  induction L with
  | nil => simp [foldReverse]
  | cons C Cs ih =>
    rw [List.nodup_cons] at hnodup; have hC := hsub C List.mem_cons_self
    have hsub' : ∀ D ∈ Cs, D ∈ nonRootComponents ep := fun D hD ↦ hsub D (List.mem_cons_of_mem _ hD)
    obtain ⟨ihs, ihi⟩ := ih hsub' hnodup.2; let hcyc := isCycleEdgeSet_nonRootCycleEdges hne hC
    have hnotCs : ¬ ∃ D ∈ Cs, (nonRootCycleEdges ep C).min' hcyc.2 ∈ nonRootCycleEdges ep D :=
      fun ⟨D, hDCs, hiD⟩ ↦ (Finset.disjoint_left.mp (disjoint_nonRootCycleEdges hne hC
        (hsub' D hDCs) (fun heq ↦ hnodup.1 (heq ▸ hDCs))) (Finset.min'_mem _ _)) hiD
    have hi₀ : (foldReverse hne Cs σ₀).1 ((nonRootCycleEdges ep C).min' hcyc.2) = false := by
      rw [foldReverse_apply hne hsub' hnodup.2, ite_eq_right hnotCs]; exact hmin C hC
    obtain ⟨hs, hi⟩ := hinvo (foldReverse hne Cs σ₀) hcyc.1 hcyc.2
    rw [hi₀, ite_eq_left rfl, one_mul] at hs hi
    rw [show foldReverse hne (C :: Cs) σ₀ = GoodOrientation.reverseCycle hcyc.1
      (foldReverse hne Cs σ₀) from by rw [foldReverse, dite_eq_left hC]]
    rcases Nat.even_or_odd (nonRootCycleEdges ep C).card with hev | hod
    · have hnot := Nat.not_odd_iff_even.mpr hev
      rw [ite_eq_right hnot] at hs; rw [ite_eq_left hev] at hi; simp [hev, hnot] at *; omega
    · have hnot := Nat.not_even_iff_odd.mpr hod
      rw [ite_eq_left hod] at hs; rw [ite_eq_right hnot] at hi; simp [hod, hnot] at *; omega

private theorem min'_mem_nonRootCycleEdges_iff {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hne : Nonempty (GoodOrientation ep))
    {S : Finset (petrieGraphOfEndpoints ep).ConnectedComponent} (hS : S ⊆ nonRootComponents ep)
    {C : (petrieGraphOfEndpoints ep).ConnectedComponent} (hC : C ∈ nonRootComponents ep) :
    (∃ D ∈ S.toList,
        (nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2 ∈
          nonRootCycleEdges ep D) ↔ C ∈ S := by
  classical
  exact ⟨fun ⟨D, hDL, hiD⟩ ↦ if hDC : D = C then hDC ▸ Finset.mem_toList.mp hDL else
      ((Finset.disjoint_left.mp (disjoint_nonRootCycleEdges hne hC (hS (Finset.mem_toList.mp hDL))
        (Ne.symm hDC)) (Finset.min'_mem _ _)) hiD).elim,
   fun hCS ↦ ⟨C, Finset.mem_toList.mpr hCS, Finset.min'_mem _ _⟩⟩

private theorem exists_minGoodOrientation {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hne : Nonempty (GoodOrientation ep)) :
    ∃ σ₀ : GoodOrientation ep,
      ∀ (C : (petrieGraphOfEndpoints ep).ConnectedComponent) (hC : C ∈ nonRootComponents ep),
      σ₀.1 ((nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2) = false := by
  classical
  let σ := hne.some
  let S := (nonRootComponents ep).filter fun C ↦
    if hC : C ∈ nonRootComponents ep then
      σ.1 ((nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2) = true
    else False
  refine ⟨foldReverse hne S.toList σ, fun C hC ↦ ?_⟩
  rw [foldReverse_apply hne (fun D hD ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hD)).1)
    (Finset.nodup_toList _)]
  have hex : (∃ D ∈ S.toList, (nonRootCycleEdges ep C).min'
      (isCycleEdgeSet_nonRootCycleEdges hne hC).2 ∈ nonRootCycleEdges ep D) ↔
      σ.1 ((nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2) = true :=
    (min'_mem_nonRootCycleEdges_iff hne (Finset.filter_subset _ _) hC).trans (by
      simp only [Finset.mem_filter, dite_eq_left hC, and_iff_right hC])
  split_ifs with h
  · rw [hex.mp h, Bool.not_true]
  · exact Bool.eq_false_iff.mpr (mt hex.mpr h)

/-- Canonical minimal good orientation `σ₀` (every non-root cycle's min-index edge is `false`). -/
noncomputable def minGoodOrientation {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1))
    (hne : Nonempty (GoodOrientation ep)) : GoodOrientation ep :=
  (exists_minGoodOrientation hne).choose

/-- Every non-root cycle's minimum-index edge is `false` under `minGoodOrientation`. -/
theorem minGoodOrientation_apply_min' {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hne : Nonempty (GoodOrientation ep)) {C : (petrieGraphOfEndpoints ep).ConnectedComponent}
    (hC : C ∈ nonRootComponents ep) :
    (minGoodOrientation ep hne).1
      ((nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2) = false :=
  (exists_minGoodOrientation hne).choose_spec C hC

private theorem minGoodOrientation_unique_aux {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hne : Nonempty (GoodOrientation ep)) :
    let σ₀ := minGoodOrientation ep hne
    (∀ (S₁ S₂ : Finset (petrieGraphOfEndpoints ep).ConnectedComponent),
      S₁ ⊆ nonRootComponents ep → S₂ ⊆ nonRootComponents ep →
      foldReverse hne S₁.toList σ₀ = foldReverse hne S₂.toList σ₀ → S₁ = S₂) ∧
    (∀ σ : GoodOrientation ep, ∃ S ∈ (nonRootComponents ep).powerset,
      foldReverse hne S.toList σ₀ = σ) := by
  classical
  intro σ₀
  have hsub_inj : ∀ (S₁ S₂ : Finset (petrieGraphOfEndpoints ep).ConnectedComponent),
      S₁ ⊆ nonRootComponents ep → S₂ ⊆ nonRootComponents ep →
      foldReverse hne S₁.toList σ₀ = foldReverse hne S₂.toList σ₀ → S₁ = S₂ :=
    fun S₁ S₂ hS1 hS2 heq ↦ Finset.ext fun C ↦ by
      by_cases hC : C ∈ nonRootComponents ep
      · let i₀ := (nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2
        have hbit := congrArg (fun τ : GoodOrientation ep ↦ τ.1 i₀) heq
        rw [foldReverse_apply hne (fun D hD ↦ hS1 (Finset.mem_toList.mp hD))
            (Finset.nodup_toList _),
          foldReverse_apply hne (fun D hD ↦ hS2 (Finset.mem_toList.mp hD))
            (Finset.nodup_toList _),
          ite_congr (propext (min'_mem_nonRootCycleEdges_iff hne hS1 hC)) (fun _ ↦ rfl)
            (fun _ ↦ rfl),
          ite_congr (propext (min'_mem_nonRootCycleEdges_iff hne hS2 hC)) (fun _ ↦ rfl)
            (fun _ ↦ rfl)] at hbit
        by_cases c1 : C ∈ S₁ <;> by_cases c2 : C ∈ S₂ <;> simp_all
      · exact ⟨fun h ↦ (hC (hS1 h)).elim, fun h ↦ (hC (hS2 h)).elim⟩
  have hcard_eq : Fintype.card (nonRootComponents ep).powerset =
      Fintype.card (GoodOrientation ep) := by
    obtain ⟨-, -, hcard_G⟩ := card_goodOrientation_ne_zero_spec ep Fintype.card_ne_zero
    rw [Fintype.card_coe, Finset.card_powerset, card_nonRootComponents_eq, hcard_G]
  refine ⟨hsub_inj, fun σ ↦ ?_⟩
  obtain ⟨S, hS⟩ := ((Fintype.bijective_iff_injective_and_card
    (fun S : (nonRootComponents ep).powerset ↦ foldReverse hne S.1.toList σ₀)).mpr
    ⟨fun S₁ S₂ heq ↦ Subtype.ext <| hsub_inj S₁.1 S₂.1
      (Finset.mem_powerset.mp S₁.2) (Finset.mem_powerset.mp S₂.2) heq, hcard_eq⟩).2 σ
  exact ⟨S.1, S.2, hS⟩

/-- Uniqueness of `minGoodOrientation`: any good orientation whose non-root cycle min-index edges
are all `false` equals `minGoodOrientation ep hne`. -/
theorem eq_minGoodOrientation_of_forall_false {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hne : Nonempty (GoodOrientation ep))
    {σ : GoodOrientation ep}
    (hmin : ∀ (C : (petrieGraphOfEndpoints ep).ConnectedComponent) (hC : C ∈ nonRootComponents ep),
      σ.1 ((nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2) = false) :
    σ = minGoodOrientation ep hne := by
  classical
  obtain ⟨S, hS_pow, hS_eq⟩ := (minGoodOrientation_unique_aux hne).2 σ
  have hS_emp : S = ∅ := Finset.eq_empty_of_forall_notMem fun C hCS ↦ by
    have hC := Finset.mem_powerset.mp hS_pow hCS
    have hbit := congrArg (fun τ : GoodOrientation ep ↦
      τ.1 ((nonRootCycleEdges ep C).min' (isCycleEdgeSet_nonRootCycleEdges hne hC).2)) hS_eq
    rw [foldReverse_apply hne (fun D hD ↦ Finset.mem_powerset.mp hS_pow (Finset.mem_toList.mp hD))
        (Finset.nodup_toList _),
      ite_eq_left ⟨C, Finset.mem_toList.mpr hCS, Finset.min'_mem _ _⟩,
      minGoodOrientation_apply_min' hne hC, Bool.not_false, hmin C hC] at hbit
    exact Bool.false_ne_true hbit.symm
  simpa [hS_emp, foldReverse] using hS_eq.symm

private noncomputable def combSet {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (u : (C : contractibleComponents ep) → Bool)
    (v : (C : nonContractibleComponents ep) → Bool) :
    Finset (petrieGraphOfEndpoints ep).ConnectedComponent := by
  classical
  exact (nonRootComponents ep).filter fun C ↦
    (if h : C ∈ contractibleComponents ep then u ⟨C, h⟩ else false) ||
    (if h : C ∈ nonContractibleComponents ep then v ⟨C, h⟩ else false)

private theorem disjoint_contractible_nonContractible {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} {C : (petrieGraphOfEndpoints ep).ConnectedComponent}
    (h1 : C ∈ contractibleComponents ep) (h2 : C ∈ nonContractibleComponents ep) : False :=
  Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private theorem combSet_injective {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    Function.Injective (fun uv : ((C : contractibleComponents ep) → Bool) ×
        ((C : nonContractibleComponents ep) → Bool) ↦ combSet uv.1 uv.2) := fun uv₁ uv₂ heq ↦ by
  classical
  ext C <;> have hm := Finset.ext_iff.mp heq C.1 <;> simp only [combSet, Finset.mem_filter] at hm
  · have hc := (Finset.mem_filter.mp C.2).1
    have hnc : ¬ C.1 ∈ nonContractibleComponents ep :=
      fun h ↦ disjoint_contractible_nonContractible C.2 h
    cases h1 : uv₁.1 C <;> cases h2 : uv₂.1 C <;> simp_all
  · have hc := (Finset.mem_filter.mp C.2).1
    have hnc : ¬ C.1 ∈ contractibleComponents ep :=
      fun h ↦ disjoint_contractible_nonContractible h C.2
    cases h1 : uv₁.2 C <;> cases h2 : uv₂.2 C <;> simp_all

/-- Commuting-involution equivalence between Boolean choices on cycles and `GoodOrientation ep`. -/
noncomputable def goodOrientationEquivProdBool {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (hne : Nonempty (GoodOrientation ep)) :
    ((C : contractibleComponents ep) → Bool) × ((C : nonContractibleComponents ep) → Bool) ≃
      GoodOrientation ep := by
  classical
  let toFun : ((C : contractibleComponents ep) → Bool) ×
      ((C : nonContractibleComponents ep) → Bool) → GoodOrientation ep :=
    fun uv ↦ foldReverse hne (combSet uv.1 uv.2).toList (minGoodOrientation ep hne)
  have hcard_eq : Fintype.card (((C : contractibleComponents ep) → Bool) ×
      ((C : nonContractibleComponents ep) → Bool)) = Fintype.card (GoodOrientation ep) := by
    obtain ⟨-, -, hcard_G⟩ := card_goodOrientation_ne_zero_spec ep Fintype.card_ne_zero
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_bool, ← pow_add, ← contractibleCycleCount,
      ← nonContractibleCycleCount, contractible_add_nonContractible_eq,
      card_nonRootComponents_eq, hcard_G]
  exact Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
    ⟨fun uv₁ uv₂ heq ↦ combSet_injective ep ((minGoodOrientation_unique_aux hne).1
      (combSet uv₁.1 uv₁.2) (combSet uv₂.1 uv₂.2) (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) heq), hcard_eq⟩)

private theorem card_filter_combSet_part {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (u : (C : contractibleComponents ep) → Bool)
    (v : (C : nonContractibleComponents ep) → Bool)
    (P : ℕ → Prop) [DecidablePred P]
    (T : Finset (petrieGraphOfEndpoints ep).ConnectedComponent)
    (hT : ∀ C, C ∈ T ↔ C ∈ nonRootComponents ep ∧ P (nonRootCycleEdges ep C).card)
    (f : (C : T) → Bool) (hf : ∀ (C) (hC : C ∈ T), (C ∈ combSet u v ↔ f ⟨C, hC⟩ = true)) :
    ((combSet u v).toList.filter fun C ↦ decide (P (nonRootCycleEdges ep C).card)).length =
      #(Finset.univ.filter fun C : T ↦ f C = true) := by
  classical
  have hlen : ((combSet u v).toList.filter fun C ↦
        decide (P (nonRootCycleEdges ep C).card)).length =
      #((combSet u v).filter fun C ↦ decide (P (nonRootCycleEdges ep C).card) = true) := by
    rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList (combSet u v)).filter _)]
    exact congrArg Finset.card (Finset.ext fun C ↦ by simp [Finset.mem_filter])
  rw [hlen]
  exact Finset.card_bij (fun C hC ↦ ⟨C, (hT C).mpr ⟨Finset.filter_subset _ _
      (Finset.mem_filter.mp hC).1, of_decide_eq_true (Finset.mem_filter.mp hC).2⟩⟩)
    (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf C _).mp (Finset.mem_filter.mp hC).1⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun C hC ↦ ⟨C.1, Finset.mem_filter.mpr
      ⟨(hf C.1 C.2).mpr (Finset.mem_filter.mp hC).2, decide_eq_true ((hT C.1).mp C.2).2⟩, rfl⟩)

private theorem goodOrientationEquivProdBool_weights_of_spec {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hne : Nonempty (GoodOrientation ep))
    (hinvo : ∀ (σ : GoodOrientation ep) {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C)
      (hC_ne : C.Nonempty),
      ((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ) =
          (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Odd C.card then 1 else 0) ∧
        ((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ) =
          (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Even C.card then 1 else 0))
    (u : (C : contractibleComponents ep) → Bool)
    (v : (C : nonContractibleComponents ep) → Bool) :
    (goodOrientationEquivProdBool ep hne (u, v)).size =
        (minGoodOrientation ep hne).size + #(Finset.univ.filter fun C ↦ v C = true) ∧
      (goodOrientationEquivProdBool ep hne (u, v)).invCount =
        (minGoodOrientation ep hne).invCount + #(Finset.univ.filter fun C ↦ u C = true) := by
  classical
  have ⟨hs, hi⟩ := foldReverse_weight_of_spec hne hinvo
    (fun C hC ↦ Finset.filter_subset _ _ (Finset.mem_toList.mp hC))
    (Finset.nodup_toList (combSet u v)) (minGoodOrientation ep hne)
    (fun C hC ↦ minGoodOrientation_apply_min' hne hC)
  have hv_card := card_filter_combSet_part u v Odd (nonContractibleComponents ep)
    (fun C ↦ by simp [nonContractibleComponents, Finset.mem_filter]) v fun C hC ↦ by
      have hnc : ¬ C ∈ contractibleComponents ep :=
        fun h ↦ disjoint_contractible_nonContractible h hC
      simp [combSet, (Finset.mem_filter.mp hC).1, hC, hnc]
  have hu_card := card_filter_combSet_part u v Even (contractibleComponents ep)
    (fun C ↦ by simp [contractibleComponents, Finset.mem_filter]) u fun C hC ↦ by
      have hnc : ¬ C ∈ nonContractibleComponents ep :=
        fun h ↦ disjoint_contractible_nonContractible hC h
      simp [combSet, (Finset.mem_filter.mp hC).1, hC, hnc]
  change (foldReverse hne (combSet u v).toList (minGoodOrientation ep hne)).size = _ at hs
  change (foldReverse hne (combSet u v).toList (minGoodOrientation ep hne)).invCount = _ at hi
  change (foldReverse hne (combSet u v).toList (minGoodOrientation ep hne)).size = _ ∧
    (foldReverse hne (combSet u v).toList (minGoodOrientation ep hne)).invCount = _
  rw [hs, hi]
  change (minGoodOrientation ep hne).size +
      ((combSet u v).toList.filter fun C ↦ decide (Odd (nonRootCycleEdges ep C).card)).length =
      (minGoodOrientation ep hne).size + #(Finset.univ.filter fun C ↦ v C = true) ∧
    (minGoodOrientation ep hne).invCount +
      ((combSet u v).toList.filter fun C ↦ decide (Even (nonRootCycleEdges ep C).card)).length =
      (minGoodOrientation ep hne).invCount + #(Finset.univ.filter fun C ↦ u C = true)
  rw [hv_card, hu_card]; exact ⟨rfl, rfl⟩

/-- Reversing `u` and `v` changes `size` by `#{i | v i = true}` and `invCount` by
`#{i | u i = true}` for monotone endpoint families. -/
theorem goodOrientationEquivProdBool_weights_of_monotone_endpoints {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hle : ∀ i, (ep i).1 ≤ (ep i).2)
    (ha : Monotone fun i ↦ (ep i).1) (hb : Monotone fun i ↦ (ep i).2)
    (hne : Nonempty (GoodOrientation ep)) (u : (C : contractibleComponents ep) → Bool)
    (v : (C : nonContractibleComponents ep) → Bool) :
    (goodOrientationEquivProdBool ep hne (u, v)).size =
        (minGoodOrientation ep hne).size + #(Finset.univ.filter fun C ↦ v C = true) ∧
      (goodOrientationEquivProdBool ep hne (u, v)).invCount =
        (minGoodOrientation ep hne).invCount + #(Finset.univ.filter fun C ↦ u C = true) :=
  goodOrientationEquivProdBool_weights_of_spec hne
    (fun σ _ hC hC_ne ↦ invoChangeWeight_of_monotone_endpoints hle ha hb σ hC hC_ne) u v

private theorem sum_prod_ite_bool {α R : Type*} [DecidableEq α] [Fintype α] [CommSemiring R]
    (c : Bool) (x : R) :
    (∑ f : α → Bool, ∏ a : α, if f a = c then x else 1) = (1 + x) ^ Fintype.card α := by
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) ↦ if b = c then x else (1 : R)),
    Finset.prod_const, Finset.card_univ]
  cases c <;> simp [add_comm]

private theorem bivariateGenFunc_aux {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hne : Nonempty (GoodOrientation ep))
    (hinvo : ∀ (σ : GoodOrientation ep) {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C)
      (hC_ne : C.Nonempty),
      ((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ) =
          (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Odd C.card then 1 else 0) ∧
        ((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ) =
          (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Even C.card then 1 else 0))
    {R : Type*} [CommSemiring R] (t q : R) :
    ∑ σ : GoodOrientation ep, t ^ σ.size * q ^ σ.invCount =
      t ^ (minGoodOrientation ep hne).size * q ^ (minGoodOrientation ep hne).invCount *
        (1 + q) ^ contractibleCycleCount ep * (1 + t) ^ nonContractibleCycleCount ep := by
  classical
  rw [← Fintype.sum_equiv (goodOrientationEquivProdBool ep hne)
    (fun uv ↦ t ^ (goodOrientationEquivProdBool ep hne uv).size *
      q ^ (goodOrientationEquivProdBool ep hne uv).invCount)
    (fun σ ↦ t ^ σ.size * q ^ σ.invCount) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hterm : ∀ u v, t ^ (goodOrientationEquivProdBool ep hne (u, v)).size *
        q ^ (goodOrientationEquivProdBool ep hne (u, v)).invCount =
      (t ^ (minGoodOrientation ep hne).size * q ^ (minGoodOrientation ep hne).invCount) *
        ((∏ C : contractibleComponents ep, if u C = true then q else 1) *
         (∏ C : nonContractibleComponents ep, if v C = true then t else 1)) := fun u v ↦ by
    obtain ⟨hs, hi⟩ := goodOrientationEquivProdBool_weights_of_spec hne hinvo u v
    rw [hs, hi, pow_add, pow_add, ← Finset.prod_filter, Finset.prod_const,
      ← Finset.prod_filter, Finset.prod_const]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_prod_ite_bool, Fintype.card_coe]
  rw [← contractibleCycleCount, ← nonContractibleCycleCount, ← mul_assoc]

/-- **Bivariate Generating Function (`thm:binomial`, §1.3 `L395--400`, §6 `L1698--1705` —
Monotone-Endpoint Form)**. -/
theorem bivariateGenFunc_of_monotone_endpoints {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hle : ∀ i, (ep i).1 ≤ (ep i).2)
    (ha : Monotone fun i ↦ (ep i).1) (hb : Monotone fun i ↦ (ep i).2)
    (hne : Nonempty (GoodOrientation ep)) {R : Type*} [CommSemiring R] (t q : R) :
    ∑ σ : GoodOrientation ep, t ^ σ.size * q ^ σ.invCount =
      t ^ (minGoodOrientation ep hne).size * q ^ (minGoodOrientation ep hne).invCount *
        (1 + q) ^ contractibleCycleCount ep * (1 + t) ^ nonContractibleCycleCount ep :=
  bivariateGenFunc_aux hne
    (fun σ _ hC hC_ne ↦ invoChangeWeight_of_monotone_endpoints hle ha hb σ hC hC_ne) t q

/-- **Bivariate Generating Function (`thm:binomial`, §1.3 `L395--400`, §6 `L1698--1705` —
Totally Petrie Matrix Form)**. -/
theorem bivariateGenFunc_petrieMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsTotallyPetrie P) (hne : Nonempty (GoodOrientation (petrieMatrixEndpoints P)))
    {R : Type*} [CommSemiring R] (t q : R) :
    ∑ σ : GoodOrientation (petrieMatrixEndpoints P), t ^ σ.size * q ^ σ.invCount =
      t ^ (minGoodOrientation (petrieMatrixEndpoints P) hne).size *
        q ^ (minGoodOrientation (petrieMatrixEndpoints P) hne).invCount *
        (1 + q) ^ contractibleCycleCount (petrieMatrixEndpoints P) *
        (1 + t) ^ nonContractibleCycleCount (petrieMatrixEndpoints P) :=
  bivariateGenFunc_aux hne
    (fun σ _ hC hC_ne ↦ invoChangeWeight_size_and_invCount hP σ hC hC_ne) t q

end UnicyclicCycleDecomposition

section SkewPetrieAndUnivariateGF
/-! ### 3. Specialization to $\mathcal{P}_k(\lambda, \mu)$, Good Pairs, and Univariate GF -/

/-- Monotonicity of the second coordinate of `skewPetrieEndpoints k lam mu n`. -/
theorem monotone_skewPetrieEndpoints_snd (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) :
    Monotone (fun i : Fin n ↦ (skewPetrieEndpoints k lam mu n i).2) := fun i j hij ↦ by
  simp only [skewPetrieEndpoints_def]
  exact monotone_clusterOfCell mu n
    (by have := (strictMono_rowCell lam).monotone (Fin.le_iff_val_le_val.mp hij); omega)

/-- **Bivariate Generating Function for Skew $k$-Petrie Graphs**. -/
theorem bivariateGenFunc_skewPetrie (k : ℕ) (lam mu : YoungDiagram) (n : ℕ)
    (hne : Nonempty (GoodOrientation (skewPetrieEndpoints k lam mu n)))
    {R : Type*} [CommSemiring R] (t q : R) :
    ∑ σ : GoodOrientation (skewPetrieEndpoints k lam mu n), t ^ σ.size * q ^ σ.invCount =
      t ^ (minGoodOrientation (skewPetrieEndpoints k lam mu n) hne).size *
        q ^ (minGoodOrientation (skewPetrieEndpoints k lam mu n) hne).invCount *
        (1 + q) ^ contractibleCycleCount (skewPetrieEndpoints k lam mu n) *
        (1 + t) ^ nonContractibleCycleCount (skewPetrieEndpoints k lam mu n) :=
  bivariateGenFunc_of_monotone_endpoints (skewPetrieEndpoints_fst_le_snd k lam mu n)
    (monotone_skewPetrieEndpoints_fst k lam mu n) (monotone_skewPetrieEndpoints_snd k lam mu n)
    hne t q

/-- **Bivariate Generating Function for $k$-Good Pairs** (`thm:binomial` / §1.3 `L395--400`,
§6 `L1698--1705`). -/
theorem bivariateGenFunc_goodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} {n : ℕ}
    (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n)
    (hne : Nonempty (GoodPair k lam mu)) {R : Type*} [CommSemiring R] (t q : R) :
    let ep := skewPetrieEndpoints k lam mu n
    have hne_go : Nonempty (GoodOrientation ep) :=
      ⟨(goodOrientationEquivGoodPair hk hle hn).symm hne.some⟩
    ∑ p : GoodPair k lam mu, t ^ p.tilings.length * q ^ p.totalHeight =
      t ^ (minGoodOrientation ep hne_go).size * q ^ (minGoodOrientation ep hne_go).invCount *
        (1 + q) ^ contractibleCycleCount ep * (1 + t) ^ nonContractibleCycleCount ep := by
  intro ep hne_go
  rw [← Fintype.sum_equiv (goodOrientationEquivGoodPair hk hle hn)
    (fun σ ↦ t ^ σ.size * q ^ σ.invCount) (fun p ↦ t ^ p.tilings.length * q ^ p.totalHeight)
    fun σ ↦ by rw [length_tilings_goodOrientationEquivGoodPair,
      totalHeight_goodOrientationEquivGoodPair]]
  exact bivariateGenFunc_skewPetrie k lam mu n hne_go t q

/-- The finite set of $k$-good pairs contributing to $D_{k,m}(\lambda/\mu)$, with ribbon count
`|\Theta| = m` (§1.3 `L401`, §6 `L1706--1708`). -/
noncomputable def goodPairRibbonCountSet (k : ℕ) (lam mu : YoungDiagram) (m : ℕ) :
    Finset (GoodPair k lam mu) :=
  Finset.univ.filter fun p ↦ p.tilings.length = m

/-- Definitional formula for `goodPairRibbonCountSet`. -/
theorem goodPairRibbonCountSet_def (k : ℕ) (lam mu : YoungDiagram) (m : ℕ) :
    goodPairRibbonCountSet k lam mu m =
      Finset.univ.filter fun p : GoodPair k lam mu ↦ p.tilings.length = m := (rfl)

/-- **Univariate Ribbon-Count Generating Function** ($\sum_{m \ge 0} D_{k,m}(\lambda/\mu) t^m =
D_k(\lambda/\mu; t, 1) = t^a 2^{\mathsf{c}} (1 + t)^{\mathsf{nc}}$, §1.3 `L401`,
§6 `L1706--1708`). -/
theorem univariateRibbonGenFunc_goodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} {n : ℕ}
    (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n)
    (hne : Nonempty (GoodPair k lam mu)) {R : Type*} [CommSemiring R] (t : R) :
    let ep := skewPetrieEndpoints k lam mu n
    have hne_go : Nonempty (GoodOrientation ep) :=
      ⟨(goodOrientationEquivGoodPair hk hle hn).symm hne.some⟩
    let σ₀ := minGoodOrientation ep hne_go
    let c := contractibleCycleCount ep
    let nc := nonContractibleCycleCount ep
    ∑ p : GoodPair k lam mu, t ^ p.tilings.length =
      t ^ σ₀.size * (2 : R) ^ c * (1 + t) ^ nc := by
  intro ep hne_go σ₀ c nc
  have hbiv : ∑ p : GoodPair k lam mu, t ^ p.tilings.length * (1 : R) ^ p.totalHeight =
      t ^ σ₀.size * (1 : R) ^ σ₀.invCount * (1 + (1 : R)) ^ c * (1 + t) ^ nc :=
    bivariateGenFunc_goodPair hk hle hn hne t (1 : R)
  simp only [one_pow, mul_one, one_add_one_eq_two] at hbiv
  exact hbiv

/-- **Enumeration of $D_{k,m}(\lambda/\mu)$** (§1.3 `L401`, §6 `L1706--1708`):
`2^c * choose nc (m - σ₀.size)` if `σ₀.size ≤ m ∧ m ≤ σ₀.size + nc`, else `0`. -/
theorem card_goodPairRibbonCountSet_eq {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} {n : ℕ}
    (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n) (hne : Nonempty (GoodPair k lam mu)) (m : ℕ) :
    let ep := skewPetrieEndpoints k lam mu n
    have hne_go : Nonempty (GoodOrientation ep) :=
      ⟨(goodOrientationEquivGoodPair hk hle hn).symm hne.some⟩
    let σ₀ := minGoodOrientation ep hne_go
    let c := contractibleCycleCount ep; let nc := nonContractibleCycleCount ep
    (goodPairRibbonCountSet k lam mu m).card =
      if σ₀.size ≤ m ∧ m ≤ σ₀.size + nc then 2 ^ c * Nat.choose nc (m - σ₀.size) else 0 := by
  intro ep hne_go σ₀ c nc
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ Polynomial.lcoeff ℤ m P)
    (univariateRibbonGenFunc_goodPair hk hle hn hne (R := Polynomial ℤ) Polynomial.X)
  have hlhs : (∑ p : GoodPair k lam mu,
      Polynomial.lcoeff ℤ m ((Polynomial.X : Polynomial ℤ) ^ p.tilings.length)) =
      ((goodPairRibbonCountSet k lam mu m).card : ℤ) := by
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [Finset.sum_boole, goodPairRibbonCountSet_def]; simp only [eq_comm]
  have hbinom : ((1 + Polynomial.X : Polynomial ℤ) ^ nc) = ∑ j ∈ Finset.range (nc + 1),
      Polynomial.C ((Nat.choose nc j : ℕ) : ℤ) * Polynomial.X ^ j := by
    rw [add_comm (1 : Polynomial ℤ), add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [one_pow, mul_one, Polynomial.C_eq_natCast, mul_comm]
  have hterm : ∀ j ∈ Finset.range (nc + 1),
      Polynomial.lcoeff ℤ m ((2 : Polynomial ℤ) ^ c * (Polynomial.X ^ σ₀.size *
        (Polynomial.C ((Nat.choose nc j : ℕ) : ℤ) * Polynomial.X ^ j))) =
      if m = σ₀.size + j then ((2 ^ c * Nat.choose nc j : ℕ) : ℤ) else 0 := fun j _ ↦ by
    rw [Polynomial.lcoeff_apply, show (2 : Polynomial ℤ) ^ c = Polynomial.C ((2 ^ c : ℕ) : ℤ) by
        simp, Polynomial.coeff_C_mul, ← mul_assoc,
      mul_comm (Polynomial.X ^ σ₀.size) (Polynomial.C _), mul_assoc, ← pow_add,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> push_cast <;> ring
  rw [map_sum, hlhs, hbinom, mul_comm (Polynomial.X ^ σ₀.size) ((2 : Polynomial ℤ) ^ c),
    mul_assoc, Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_congr rfl hterm] at hcoeff
  have hrhs : (∑ j ∈ Finset.range (nc + 1),
        if m = σ₀.size + j then ((2 ^ c * Nat.choose nc j : ℕ) : ℤ) else 0) =
      ((if σ₀.size ≤ m ∧ m ≤ σ₀.size + nc then
          2 ^ c * Nat.choose nc (m - σ₀.size) else 0 : ℕ) : ℤ) := by
    by_cases hcond : σ₀.size ≤ m ∧ m ≤ σ₀.size + nc
    · rw [ite_eq_left hcond]
      rw [Finset.sum_eq_single (m - σ₀.size)
        (fun j _ hjne ↦ ite_eq_right (fun heq ↦ hjne (by omega)))
        (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim),
        ite_eq_left (by omega)]
    · rw [ite_eq_right hcond]
      exact Finset.sum_eq_zero fun j hj ↦
        ite_eq_right fun heq ↦ hcond (by have := Finset.mem_range.mp hj; omega)
  exact Int.ofNat.inj (hcoeff.trans hrhs)

/-- **Connected-Shape Formula for $D_{k,m}(\lambda/\mu)$** (§1.3 `L401`, §6 `L1706--1708`). -/
theorem card_goodPairRibbonCountSet_connected_eq {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    {n : ℕ} (hconn : IsConnectedSkewShape lam mu) (hn : lam.colLen 0 ≤ n)
    (hne : Nonempty (GoodPair k lam mu)) (m : ℕ) :
    let ep := skewPetrieEndpoints k lam mu n
    have hne_go : Nonempty (GoodOrientation ep) :=
      ⟨(goodOrientationEquivGoodPair hk ((isConnectedSkewShape_iff _ _).mp hconn).1 hn).symm
        hne.some⟩
    let σ₀ := minGoodOrientation ep hne_go
    let c := contractibleCycleCount ep; let nc := nonContractibleCycleCount ep
    (goodPairRibbonCountSet k lam mu m).card =
      if σ₀.size ≤ m ∧ m ≤ σ₀.size + nc then 2 ^ c * Nat.choose nc (m - σ₀.size) else 0 :=
  card_goodPairRibbonCountSet_eq hk ((isConnectedSkewShape_iff _ _).mp hconn).1 hn hne m

/-- The finite set of $k$-good pairs with horizontal-strip size `|\nu / \mu| = m`. -/
noncomputable def goodPairHorizSizeSet (k : ℕ) (lam mu : YoungDiagram) (m : ℕ) :
    Finset (GoodPair k lam mu) :=
  Finset.univ.filter fun p ↦ p.nu.card - mu.card = m

/-- Definitional formula for `goodPairHorizSizeSet`. -/
theorem goodPairHorizSizeSet_def (k : ℕ) (lam mu : YoungDiagram) (m : ℕ) :
    goodPairHorizSizeSet k lam mu m =
      Finset.univ.filter fun p : GoodPair k lam mu ↦ p.nu.card - mu.card = m := (rfl)

private theorem isUnorderedLeftJustifiedChain_card_eq {k : ℕ} {base lam cur : YoungDiagram}
    {ds : List YoungDiagram} (hu : IsUnorderedLeftJustifiedChain k base lam cur ds) :
    lam.card = cur.card + k * ds.length := by
  induction ds generalizing cur with
  | nil => rw [isUnorderedLeftJustifiedChain_nil] at hu; subst hu; simp
  | cons next rest ih =>
    rw [isUnorderedLeftJustifiedChain_cons] at hu
    have h1 : next.card = cur.card + k := ((isLeftJustifiedRimHook_iff _ _ _ _).mp hu.1).2.1
    have h2 := ih hu.2; simp only [List.length_cons]; rw [mul_add, mul_one]; omega

/-- Horizontal strip size identity: `p.nu.card - mu.card = lam.card - mu.card - k * length`. -/
theorem GoodPair.nu_card_sub_mu_card {k : ℕ} {lam mu : YoungDiagram} (p : GoodPair k lam mu) :
    p.nu.card - mu.card = lam.card - mu.card - k * p.tilings.length := by
  have h1 := isUnorderedLeftJustifiedChain_card_eq p.isLeftJustifiedChain.isUnordered
  have hle : mu.card ≤ p.nu.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr p.le_nu_and_nu_le.1)
  rw [GoodPair.length_tilings]; omega

/-- **Univariate Horizontal-Strip-Size Generating Function for $k$-Good Pairs** (complementary
enumeration by horizontal-strip size `|\nu / \mu| = m`). -/
theorem univariateGenFunc_goodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} {n : ℕ}
    (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n)
    (hne : Nonempty (GoodPair k lam mu)) {R : Type*} [CommSemiring R] (t : R) :
    let ep := skewPetrieEndpoints k lam mu n
    have hne_go : Nonempty (GoodOrientation ep) :=
      ⟨(goodOrientationEquivGoodPair hk hle hn).symm hne.some⟩
    let σ₀ := minGoodOrientation ep hne_go
    let c := contractibleCycleCount ep
    let nc := nonContractibleCycleCount ep
    let n₀ := lam.card - mu.card - k * (σ₀.size + nc)
    ∑ p : GoodPair k lam mu, t ^ (p.nu.card - mu.card) =
      t ^ n₀ * (2 : R) ^ c * (1 + t ^ k) ^ nc := by
  classical
  intro ep hne_go σ₀ c nc n₀
  rw [← (Fintype.sum_equiv (goodOrientationEquivGoodPair hk hle hn)
    (fun σ ↦ t ^ (lam.card - mu.card - k * σ.size)) (fun p ↦ t ^ (p.nu.card - mu.card))
    fun σ ↦ by rw [(goodOrientationEquivGoodPair hk hle hn σ).nu_card_sub_mu_card,
      length_tilings_goodOrientationEquivGoodPair]),
    ← Fintype.sum_equiv (goodOrientationEquivProdBool ep hne_go)
      (fun uv ↦ t ^ (lam.card - mu.card - k * (goodOrientationEquivProdBool ep hne_go uv).size))
      (fun σ ↦ t ^ (lam.card - mu.card - k * σ.size)) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hw := fun u v ↦ goodOrientationEquivProdBool_weights_of_monotone_endpoints
    (skewPetrieEndpoints_fst_le_snd k lam mu n) (monotone_skewPetrieEndpoints_fst k lam mu n)
    (monotone_skewPetrieEndpoints_snd k lam mu n) hne_go u v
  have hbound : ∀ v : (C : nonContractibleComponents ep) → Bool,
      n₀ + k * #(Finset.univ.filter fun C ↦ v C = false) =
        lam.card - mu.card - k * (σ₀.size + #(Finset.univ.filter fun C ↦ v C = true)) := fun v ↦ by
    let p_max := goodOrientationEquivGoodPair hk hle hn
      (goodOrientationEquivProdBool ep hne_go (fun _ ↦ false, fun _ ↦ true))
    have hm' := isUnorderedLeftJustifiedChain_card_eq p_max.isLeftJustifiedChain.isUnordered
    rw [← GoodPair.length_tilings, length_tilings_goodOrientationEquivGoodPair,
      (hw (fun _ ↦ false) (fun _ ↦ true)).1, show
      #(Finset.univ.filter fun _ : nonContractibleComponents ep ↦ true = true) = nc from by
        simp [nc, nonContractibleCycleCount]] at hm'
    have hsum_v : #(Finset.univ.filter fun C ↦ v C = true) +
        #(Finset.univ.filter fun C ↦ v C = false) = nc := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all),
        show (Finset.univ.filter fun C ↦ v C = true) ∪ (Finset.univ.filter fun C ↦ v C = false) =
          Finset.univ from by ext C; cases v C <;> simp, Finset.card_univ, Fintype.card_coe]; rfl
    have h1' : mu.card ≤ p_max.nu.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr p_max.le_nu_and_nu_le.1)
    have hm'' : lam.card = p_max.nu.card + k * (σ₀.size + nc) := hm'
    have : k * (σ₀.size + nc) = k * (σ₀.size + #(Finset.univ.filter fun C ↦ v C = true)) +
        k * #(Finset.univ.filter fun C ↦ v C = false) := by rw [← hsum_v]; ring
    dsimp only [n₀]; omega
  simp_rw [fun u v ↦ show t ^ (lam.card - mu.card - k *
      (goodOrientationEquivProdBool ep hne_go (u, v)).size) = t ^ n₀ *
      (∏ C : nonContractibleComponents ep, if v C = false then t ^ k else 1) from by
      rw [(hw u v).1, ← hbound v, pow_add, ← Finset.prod_filter, Finset.prod_const, ← pow_mul],
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum, sum_prod_ite_bool, Fintype.card_coe, ← nonContractibleCycleCount,
    ← contractibleCycleCount]; ring

/-- **Horizontal-Strip-Size Enumeration of $k$-Good Pairs** (complementary count for
`|\nu / \mu| = m`): `2^c * choose nc ((m - n₀) / k)` if `n₀ ≤ m` and `k ∣ (m - n₀)`, else `0`. -/
theorem card_goodPairHorizSizeSet_eq {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} {n : ℕ}
    (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n) (hne : Nonempty (GoodPair k lam mu)) (m : ℕ) :
    let ep := skewPetrieEndpoints k lam mu n
    have hne_go : Nonempty (GoodOrientation ep) :=
      ⟨(goodOrientationEquivGoodPair hk hle hn).symm hne.some⟩
    let σ₀ := minGoodOrientation ep hne_go
    let c := contractibleCycleCount ep; let nc := nonContractibleCycleCount ep
    let n₀ := lam.card - mu.card - k * (σ₀.size + nc)
    (goodPairHorizSizeSet k lam mu m).card =
      if n₀ ≤ m ∧ k ∣ (m - n₀) then 2 ^ c * Nat.choose nc ((m - n₀) / k) else 0 := by
  intro ep hne_go σ₀ c nc n₀
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ Polynomial.lcoeff ℤ m P)
    (univariateGenFunc_goodPair hk hle hn hne (R := Polynomial ℤ) Polynomial.X)
  have hlhs : (∑ p : GoodPair k lam mu,
      Polynomial.lcoeff ℤ m ((Polynomial.X : Polynomial ℤ) ^ (p.nu.card - mu.card))) =
      ((goodPairHorizSizeSet k lam mu m).card : ℤ) := by
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [Finset.sum_boole, goodPairHorizSizeSet_def]; simp only [eq_comm]
  have hbinom : ((1 + Polynomial.X ^ k : Polynomial ℤ) ^ nc) = ∑ j ∈ Finset.range (nc + 1),
      Polynomial.C ((Nat.choose nc j : ℕ) : ℤ) * Polynomial.X ^ (k * j) := by
    rw [add_comm (1 : Polynomial ℤ), add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [one_pow, mul_one, ← pow_mul, mul_comm k j, Polynomial.C_eq_natCast, mul_comm]
  have hterm : ∀ j ∈ Finset.range (nc + 1),
      Polynomial.lcoeff ℤ m ((2 : Polynomial ℤ) ^ c * (Polynomial.X ^ n₀ *
        (Polynomial.C ((Nat.choose nc j : ℕ) : ℤ) * Polynomial.X ^ (k * j)))) =
      if m = n₀ + k * j then ((2 ^ c * Nat.choose nc j : ℕ) : ℤ) else 0 := fun j _ ↦ by
    rw [Polynomial.lcoeff_apply, show (2 : Polynomial ℤ) ^ c = Polynomial.C ((2 ^ c : ℕ) : ℤ) by
        simp, Polynomial.coeff_C_mul, ← mul_assoc, mul_comm (Polynomial.X ^ n₀) (Polynomial.C _),
      mul_assoc, ← pow_add, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> push_cast <;> ring
  rw [map_sum, hlhs, hbinom, mul_comm (Polynomial.X ^ n₀) ((2 : Polynomial ℤ) ^ c), mul_assoc,
    Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_congr rfl hterm] at hcoeff
  have hrhs : (∑ j ∈ Finset.range (nc + 1),
        if m = n₀ + k * j then ((2 ^ c * Nat.choose nc j : ℕ) : ℤ) else 0) =
      ((if n₀ ≤ m ∧ k ∣ (m - n₀) then 2 ^ c * Nat.choose nc ((m - n₀) / k) else 0 : ℕ) : ℤ) := by
    by_cases hcond : n₀ ≤ m ∧ k ∣ (m - n₀)
    · obtain ⟨q, hq⟩ := hcond.2
      have huniq : ∀ j : ℕ, m = n₀ + k * j ↔ j = q := fun j ↦
        ⟨fun hj ↦ Nat.eq_of_mul_eq_mul_left hk (by omega), fun hj ↦ hj ▸ (by omega)⟩
      rw [ite_eq_left hcond]
      by_cases hq_le : q < nc + 1
      · rw [Finset.sum_eq_single q (fun j _ hjne ↦ ite_eq_right (mt (huniq j).mp hjne))
          (fun hnot ↦ (hnot (Finset.mem_range.mpr hq_le)).elim), ite_eq_left (by omega),
          show (m - n₀) / k = q by rw [hq, Nat.mul_div_cancel_left q hk]]
      · rw [Finset.sum_eq_zero (fun j hj ↦ ite_eq_right fun heq ↦ hq_le <| by
            rw [← (huniq j).mp heq]; exact Finset.mem_range.mp hj),
          Nat.choose_eq_zero_of_lt (by rw [hq, Nat.mul_div_cancel_left q hk]; omega)]; simp
    · rw [ite_eq_right hcond]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ hcond ⟨by omega, ⟨j, by omega⟩⟩
  exact Int.ofNat.inj (hcoeff.trans hrhs)

/-- **Connected-Shape Horizontal-Strip-Size Enumeration of $k$-Good Pairs** (complementary
count for `|\nu / \mu| = m`; note `nc = 2` can occur for connected shapes such as
`(9,7,5,5,5,4)/(6,4,3,3,3,1)` with `k = 3`, yielding `choose 2 1 = 2`, still a power of `2`). -/
theorem card_goodPairHorizSizeSet_connected_eq {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} {n : ℕ}
    (hconn : IsConnectedSkewShape lam mu) (hn : lam.colLen 0 ≤ n)
    (hne : Nonempty (GoodPair k lam mu)) (m : ℕ) :
    let ep := skewPetrieEndpoints k lam mu n
    have hne_go : Nonempty (GoodOrientation ep) :=
      ⟨(goodOrientationEquivGoodPair hk ((isConnectedSkewShape_iff _ _).mp hconn).1 hn).symm
        hne.some⟩
    let σ₀ := minGoodOrientation ep hne_go
    let c := contractibleCycleCount ep; let nc := nonContractibleCycleCount ep
    let n₀ := lam.card - mu.card - k * (σ₀.size + nc)
    (goodPairHorizSizeSet k lam mu m).card =
      if n₀ ≤ m ∧ k ∣ (m - n₀) then 2 ^ c * Nat.choose nc ((m - n₀) / k) else 0 :=
  card_goodPairHorizSizeSet_eq hk ((isConnectedSkewShape_iff _ _).mp hconn).1 hn hne m

end SkewPetrieAndUnivariateGF

section ErrataAndWitnesses
/-! ### 4. Necessity and Non-Vacuity Witnesses (§1.3 `thm:binomial`, §6) -/

private theorem componentCount_sub_one_eq_of_card_eq {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} {k : ℕ}
    (hcard : Fintype.card (GoodOrientation ep) = 2 ^ k) :
    (petrieGraphOfEndpoints ep).componentCount - 1 = k := by
  obtain ⟨-, -, hpow⟩ := card_goodOrientation_ne_zero_spec ep (by rw [hcard]; positivity)
  rw [hcard] at hpow; exact ((Nat.pow_right_injective (by decide : 2 ≤ 2)) hpow).symm

/-- **Necessity witness for the `q ^ σ₀.invCount` (`q^b`) factor in `thm:binomial`**
(`Rev1-Petri.tex`, §1.3 `L395--400`, §6 `L1693--1705`): for `k = 2`, `lam = vertical 2`, `mu = ⊥`,
`n = 2`, the unique good orientation has `size = 1`, `invCount = 1`, `c = nc = 0`, so at
`t = 1, q = 2` the LHS is `2` while omitting `q^b` would yield `1`. -/
theorem exists_mainGenFunc_omitted_q_pow_counterexample :
    let lam := YoungDiagram.vertical 2
    let ep := skewPetrieEndpoints 2 lam ⊥ 2
    ∃ (hne : Nonempty (GoodOrientation ep)),
      (minGoodOrientation ep hne).size = 1 ∧ (minGoodOrientation ep hne).invCount = 1 ∧
      contractibleCycleCount ep = 0 ∧ nonContractibleCycleCount ep = 0 ∧
      ∀ a : ℕ, ∑ σ : GoodOrientation ep, (1 : ℤ) ^ σ.size * (2 : ℤ) ^ σ.invCount ≠
        (1 : ℤ) ^ a * (1 + (2 : ℤ)) ^ contractibleCycleCount ep *
          (1 + (1 : ℤ)) ^ nonContractibleCycleCount ep := by
  classical
  intro lam ep
  have hep : ep = ![((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3))] := by
    have hr0 : rowCell lam 0 = -1 := by simp [lam, rowCell_apply, YoungDiagram.rowLen_vertical]
    have hr1 : rowCell lam 1 = 0 := by simp [lam, rowCell_apply, YoungDiagram.rowLen_vertical]
    ext i : 1; fin_cases i
    · dsimp [ep]; rw [skewPetrieEndpoints_def, Fin.val_zero, hr0]
      ext <;> simp only [clusterOfCell_def, Fin.val_mk, Fin.val_zero, Fin.val_one,
        YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_bot, Nat.cast_zero] <;> decide
    · dsimp [ep]; rw [skewPetrieEndpoints_def, Fin.val_one, hr1]
      ext <;> simp only [clusterOfCell_def, Fin.val_mk, Fin.val_zero, Fin.val_two,
        YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_bot, Nat.cast_zero] <;> decide
  let σ₀ : GoodOrientation ep := ⟨![true, false], by
    rw [isGoodOrientation_iff, hep]
    refine ⟨fun i ↦ by fin_cases i <;> simp [orientTail_false, orientTail_true], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [orientTail_false, orientTail_true]⟩⟩
  have huniq : ∀ σ : GoodOrientation ep, σ = σ₀ := fun σ ↦ by
    have hg := (isGoodOrientation_iff ep σ.1).mp σ.2
    have h1 := hg.1 1; have hij : orientTail (ep 0) (σ.1 0) ≠ orientTail (ep 1) (σ.1 1) :=
      mt (@hg.2 0 1) (by decide)
    rw [congrFun hep 0] at hij; rw [congrFun hep 1] at h1 hij
    have hb1 : σ.1 1 = false := by cases h : σ.1 1 <;> simp_all [orientTail_true]
    have hb0 : σ.1 0 = true := by cases h : σ.1 0 <;> simp_all [orientTail_false]
    exact Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [σ₀, hb0, hb1])
  have hne : Nonempty (GoodOrientation ep) := ⟨σ₀⟩
  have hsz : σ₀.size = 1 := by
    rw [GoodOrientation.size_def]; change #{i : Fin 2 | ![true, false] i = true} = 1; decide
  have hinv : σ₀.invCount = 1 := by
    rw [GoodOrientation.invCount_def, show (Finset.univ.inversions
        (fun i : Fin 2 ↦ orientTail (ep i) (σ₀.1 i))) = {(0, 1)} from by
      ext ⟨a, b⟩; rw [Finset.mem_inversions]; fin_cases a <;> fin_cases b <;>
        simp [congrFun hep 0, congrFun hep 1, σ₀, orientTail_false, orientTail_true],
      Finset.card_singleton]
  have hsum_c : contractibleCycleCount ep + nonContractibleCycleCount ep = 0 := by
    rw [contractible_add_nonContractible_eq, card_nonRootComponents_eq,
      componentCount_sub_one_eq_of_card_eq (k := 0) (Fintype.card_eq_one_iff.mpr ⟨σ₀, huniq⟩)]
  refine ⟨hne, by rw [huniq (minGoodOrientation ep hne), hsz],
    by rw [huniq (minGoodOrientation ep hne), hinv], by omega, by omega, fun a ↦ ?_⟩
  have : Subsingleton (GoodOrientation ep) := ⟨fun x y ↦ (huniq x).trans (huniq y).symm⟩
  rw [Fintype.sum_subsingleton _ σ₀, hsz, hinv, show contractibleCycleCount ep = 0 by omega,
    show nonContractibleCycleCount ep = 0 by omega]; norm_num

private theorem not_reachable_of_step {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (P : Fin (n + 1) → Prop) (hstep : ∀ i : Fin n, P (ep i).1 ↔ P (ep i).2)
    {x y : Fin (n + 1)} (hx : P x) (hy : ¬ P y) : ¬ (petrieGraphOfEndpoints ep).Reachable x y := by
  intro hr; obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr; apply hy
  have hw : ∀ {a b : Fin (n + 1)}, (petrieGraphOfEndpoints ep).Walk a b → (P a ↔ P b) := fun w' ↦ by
    induction w' with
    | nil => rfl
    | @cons _ _ _ f hl _ ih =>
      rw [isLink_petrieGraphOfEndpoints_iff] at hl
      exact (hl.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hstep f)
        (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (hstep f).symm)).trans ih
  exact (hw w).mp hx

/-- Non-vacuity witness with both a contractible (`c = 1`) and non-contractible (`nc = 1`) cycle
for `ep = ![(0, 1), (0, 1), (2, 2)]`, plus `cylinderEmbed` injectivity. -/
theorem exists_bivariateGenFunc_both_cycle_parities :
    let ep : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (0, 1), (2, 2)]
    (∃ hne : Nonempty (GoodOrientation ep),
      contractibleCycleCount ep = 1 ∧ nonContractibleCycleCount ep = 1 ∧
      (∀ (t q : ℤ), ∑ σ : GoodOrientation ep, t ^ σ.size * q ^ σ.invCount =
        t ^ (minGoodOrientation ep hne).size * q ^ (minGoodOrientation ep hne).invCount *
          (1 + q) * (1 + t)) ∧
      (∑ σ : GoodOrientation ep, (2 : ℤ) ^ σ.size * (3 : ℤ) ^ σ.invCount = 24)) ∧
    cylinderEmbed 3 0 ≠ cylinderEmbed 3 3 := by
  classical
  let ep : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (0, 1), (2, 2)]
  let _inst := Fintype.ofFinite (petrieGraphOfEndpoints ep).ConnectedComponent
  have hle : ∀ i, (ep i).1 ≤ (ep i).2 := fun i ↦ by fin_cases i <;> decide
  have ha : Monotone fun i ↦ (ep i).1 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> revert h <;> decide
  have hb : Monotone fun i ↦ (ep i).2 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> revert h <;> decide
  let e : (Bool × Bool) ≃ GoodOrientation ep :=
    ⟨fun ⟨b0, b2⟩ ↦ ⟨![b0, !b0, b2], (isGoodOrientation_iff _ _).mpr
      ⟨fun i ↦ by cases b0 <;> cases b2 <;> fin_cases i <;>
          simp [ep, orientTail_false, orientTail_true], fun i j hij ↦ by
         cases b0 <;> cases b2 <;> fin_cases i <;> fin_cases j <;>
           simp_all [ep, orientTail_false, orientTail_true]⟩⟩,
     fun σ ↦ (σ.1 0, σ.1 2), fun ⟨_, _⟩ ↦ rfl, fun σ ↦ Subtype.ext (funext fun i ↦ by
       have hinj := ((isGoodOrientation_iff _ _).mp σ.2).2 (a₁ := 0) (a₂ := 1)
       fin_cases i <;> [rfl; (cases h0 : σ.1 0 <;> cases h1 : σ.1 1 <;> simp_all [ep]); rfl])⟩
  have hne : Nonempty (GoodOrientation ep) := ⟨e (false, false)⟩
  have hsum_val : ∑ σ : GoodOrientation ep, (2 : ℤ) ^ σ.size * (3 : ℤ) ^ σ.invCount = 24 := by
    rw [← Fintype.sum_equiv e (fun x ↦ (2 : ℤ) ^ (e x).size * (3 : ℤ) ^ (e x).invCount)
      (fun σ ↦ (2 : ℤ) ^ σ.size * (3 : ℤ) ^ σ.invCount) (fun _ ↦ rfl), Fintype.sum_prod_type]
    have h2 : ∀ b0 b2 : Bool, (e (b0, b2)).size = if b2 then 2 else 1 := fun b0 b2 ↦ by
      rw [GoodOrientation.size_def]; cases b0 <;> cases b2 <;> decide
    have hinv : ∀ b0 b2 : Bool, (e (b0, b2)).invCount = if b0 then 1 else 0 := fun b0 b2 ↦ by
      rw [GoodOrientation.invCount_def, show
          (Finset.univ.inversions fun i ↦ orientTail (ep i) ((e (b0, b2)).1 i)) =
          if b0 then {(0, 1)} else ∅ from by
        ext ⟨a, b⟩; rw [Finset.mem_inversions]; cases b0 <;> cases b2 <;> fin_cases a <;>
          fin_cases b <;> simp [e, ep, orientTail_false, orientTail_true]]
      cases b0 <;> simp
    simp_rw [h2, hinv]; simp
  let C0 := (petrieGraphOfEndpoints ep).connectedComponentOf 0
    (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ _)
  let C2 := (petrieGraphOfEndpoints ep).connectedComponentOf 2
    (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ _)
  have h02 : ¬ (petrieGraphOfEndpoints ep).Reachable 0 2 := not_reachable_of_step
    (fun x ↦ x = 0 ∨ x = 1) (fun i ↦ by fin_cases i <;> decide) (Or.inl rfl) (by decide)
  have hC0 : C0 ∈ nonRootComponents ep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
    not_reachable_of_step (fun x ↦ x = 0 ∨ x = 1) (fun i ↦ by fin_cases i <;> decide) (Or.inl rfl)
      (by decide) ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp h)⟩
  have hC2 : C2 ∈ nonRootComponents ep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
    not_reachable_of_step (fun x ↦ x = 2) (fun i ↦ by fin_cases i <;> decide) rfl
      (by decide) ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp h)⟩
  have hC02 : C0 ≠ C2 :=
    fun h ↦ h02 ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp h)
  have hlnk : ∀ j : Fin 3, j = 0 ∨ j = 1 → C0.1.IsLink j 0 1 := fun j hj ↦
    (C0.property.isClosedSubgraph.isLink_congr
        ((petrieGraphOfEndpoints ep).mem_vertexSet_connectedComponentOf_self _)).mpr
      ((isLink_petrieGraphOfEndpoints_iff ep j 0 1).mpr
        (Or.inl (hj.elim (· ▸ ⟨rfl, rfl⟩) (· ▸ ⟨rfl, rfl⟩))))
  have hcyc_C0 : nonRootCycleEdges ep C0 = {0, 1} := by
    ext i; simp only [nonRootCycleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hl, _⟩ ↦ ?_, fun hi ↦ ?_⟩
    · have hl' := hl.mono C0.property.le; rw [isLink_petrieGraphOfEndpoints_iff] at hl'
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (h02 <|
        (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp
          (C0.eq_connectedComponentOf (by
            rcases hl' with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hl.left_mem; exact hl.right_mem]))).elim
    · rcases hi with rfl | rfl
      · exact ⟨0, 1, hlnk 0 (Or.inl rfl),
          (hlnk 0 (Or.inl rfl)).not_isBridge_of_isLink_of_ne (hlnk 1 (Or.inr rfl)) (by decide)⟩
      · exact ⟨0, 1, hlnk 1 (Or.inr rfl),
          (hlnk 1 (Or.inr rfl)).not_isBridge_of_isLink_of_ne (hlnk 0 (Or.inl rfl)) (by decide)⟩
  have hcyc_C2 : nonRootCycleEdges ep C2 = {2} := by
    obtain ⟨e₀, he₀⟩ := (isCycleEdgeSet_nonRootCycleEdges hne hC2).2
    have hsub : nonRootCycleEdges ep C2 ⊆ {2} := fun i hi ↦ Finset.mem_singleton.mpr (by
      have hni := Finset.disjoint_left.mp (disjoint_nonRootCycleEdges hne hC2 hC0 hC02.symm) hi
      rw [hcyc_C0] at hni; fin_cases i <;> simp_all)
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_singleton.mp (hsub he₀) ▸ he₀, fun i hi ↦ Finset.mem_singleton.mp (hsub hi)⟩
  have hnr_eq : nonRootComponents ep = {C0, C2} :=
    (Finset.eq_of_subset_of_card_le (fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ hC0) (fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hC2))
      (by rw [card_nonRootComponents_eq, componentCount_sub_one_eq_of_card_eq (k := 2)
        ((Fintype.card_congr e.symm).trans (by decide)), Finset.card_pair hC02])).symm
  have hc_cnt : contractibleCycleCount ep = 1 := by
    rw [contractibleCycleCount, contractibleComponents, hnr_eq, show ({C0, C2} : Finset _).filter
      (fun C ↦ Even (nonRootCycleEdges ep C).card) = {C0} from by
        ext D; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨h, hev⟩ ↦ h.elim id fun h' ↦ ?_,
          by rintro rfl; exact ⟨Or.inl rfl, by rw [hcyc_C0]; decide⟩⟩
        rw [h', hcyc_C2] at hev; exact absurd hev (by decide), Finset.card_singleton]
  have hnc_cnt : nonContractibleCycleCount ep = 1 := by
    rw [nonContractibleCycleCount, nonContractibleComponents, hnr_eq,
      show (({C0, C2} : Finset _).filter
          (fun C ↦ Odd (nonRootCycleEdges ep C).card)) = {C2} from by
        ext D; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨h, hod⟩ ↦ h.elim (fun h' ↦ ?_) id,
          by rintro rfl; exact ⟨Or.inr rfl, by rw [hcyc_C2]; decide⟩⟩
        rw [h', hcyc_C0] at hod; exact absurd hod (by decide), Finset.card_singleton]
  refine ⟨⟨hne, hc_cnt, hnc_cnt, fun t q ↦ ?_, hsum_val⟩, fun h ↦ ?_⟩
  · simpa [hc_cnt, hnc_cnt] using bivariateGenFunc_of_monotone_endpoints hle ha hb hne (R := ℤ) t q
  · exact (by norm_num : (0 : ℝ) ≠ 3) (cylinderEmbed_injective (by decide : 1 ≤ 3) h)

private theorem skewCellGraph_reachable_row {lam mu : YoungDiagram} {r c₁ c₂ : ℕ}
    (hle : c₁ ≤ c₂) (hmem : ∀ c, c₁ ≤ c → c ≤ c₂ → (r, c) ∈ lam.cells \ mu.cells) :
    (skewCellGraph lam mu).Reachable ⟨(r, c₁), hmem c₁ le_rfl hle⟩
      ⟨(r, c₂), hmem c₂ hle le_rfl⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  subst hd
  induction d with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    refine (ih (by omega) (fun c h1 h2 ↦ hmem c h1 (by omega))).trans
      (SimpleGraph.Adj.reachable ?_)
    rw [adj_skewCellGraph_iff, isCellFourAdj_iff]
    exact Or.inl ⟨rfl, show Int.natAbs (((c₁ + d : ℕ) : ℤ) - ((c₁ + d + 1 : ℕ) : ℤ)) = 1 by
      omega⟩

private theorem not_mem_isCycleEdgeSet_of_unique_incident {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} {S : Finset (Fin n)} (hS : IsCycleEdgeSet ep S)
    (v : Fin (n + 1)) (e₀ : Fin n) (hne_ends : (ep e₀).1 ≠ (ep e₀).2)
    (hend : (ep e₀).1 = v ∨ (ep e₀).2 = v)
    (huniq : ∀ j ∈ S, ((ep j).1 = v ∨ (ep j).2 = v) → j = e₀) : e₀ ∉ S := by
  intro he₀
  obtain ⟨kcyc, hkcyc, es, vs, hes, -, -, hCmem, hlink⟩ := (isCycleEdgeSet_iff ep S).mp hS
  obtain ⟨r, hr⟩ := (hCmem e₀).mp he₀
  let nxt (s : Fin kcyc) : Fin kcyc := ⟨(s.1 + 1) % kcyc, Nat.mod_lt _ hkcyc⟩
  have hvs_eq : vs r = v ∨ vs (nxt r) = v := by
    have hl := (isLink_petrieGraphOfEndpoints_iff ep (es r) (vs r) (vs (nxt r))).mp (hlink r)
    rw [hr] at hl
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hend with hv | hv
    · exact Or.inl (h1.trans hv)
    · exact Or.inr (h2.trans hv)
    · exact Or.inr (h2.trans hv)
    · exact Or.inl (h1.trans hv)
  rcases Nat.eq_or_lt_of_le hkcyc with rfl | hk2
  · have hnr : nxt r = r := Fin.ext (by simp [nxt])
    have hl := (isLink_petrieGraphOfEndpoints_iff ep (es r) (vs r) (vs (nxt r))).mp (hlink r)
    rw [hr, hnr] at hl
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne_ends (h1.symm.trans h2)
    · exact hne_ends (h2.symm.trans h1)
  · have hs : ∃ s : Fin kcyc, vs s = v :=
      hvs_eq.elim (fun h ↦ ⟨r, h⟩) (fun h ↦ ⟨nxt r, h⟩)
    obtain ⟨s, hs⟩ := hs
    let sprev : Fin kcyc := ⟨(s.1 + (kcyc - 1)) % kcyc, Nat.mod_lt _ hkcyc⟩
    have hnxt_sp : nxt sprev = s := Fin.ext (by
      dsimp [nxt, sprev]
      rw [Nat.mod_add_mod, show s.1 + (kcyc - 1) + 1 = s.1 + kcyc by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt s.2])
    have hne_sp : sprev ≠ s := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp [sprev] at hv
      rcases Nat.lt_or_eq_of_le (show s.1 + (kcyc - 1) < 2 * kcyc by omega) with hlt | hge
      · rcases Nat.lt_or_ge (s.1 + (kcyc - 1)) kcyc with h1 | h1
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · omega
    have htouch : ∀ t : Fin kcyc,
        (vs t = v ∨ vs (nxt t) = v) → (ep (es t)).1 = v ∨ (ep (es t)).2 = v := fun t ht ↦ by
      have hl := (isLink_petrieGraphOfEndpoints_iff ep (es t) (vs t) (vs (nxt t))).mp (hlink t)
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with hv | hv
      · exact Or.inl (h1.symm.trans hv)
      · exact Or.inr (h2.symm.trans hv)
      · exact Or.inr (h1.symm.trans hv)
      · exact Or.inl (h2.symm.trans hv)
    have h1 := huniq (es s) ((hCmem _).mpr ⟨s, rfl⟩) (htouch s (Or.inl hs))
    have h2 := huniq (es sprev) ((hCmem _).mpr ⟨sprev, rfl⟩)
      (htouch sprev (Or.inr (hnxt_sp.symm ▸ hs)))
    exact hne_sp (hes (h2.trans h1.symm))

private theorem l1660_ep_weights {ep : Fin 6 → Fin 7 × Fin 7}
    (hep : ep = ![(0, 0), (0, 1), (1, 3), (2, 4), (2, 5), (4, 5)]) :
    ∃ e : Bool × Bool ≃ GoodOrientation ep,
      (∀ b0 b2, (e (b0, b2)).1 = ![b0, true, true, b2, !b2, b2]) ∧
      contractibleCycleCount ep = 0 ∧
      nonContractibleCycleCount ep = 2 ∧
      (∀ hne : Nonempty (GoodOrientation ep),
        (minGoodOrientation ep hne).size = 3) := by
  classical
  subst hep
  let ep : Fin 6 → Fin 7 × Fin 7 := ![(0, 0), (0, 1), (1, 3), (2, 4), (2, 5), (4, 5)]
  let _inst := Fintype.ofFinite (petrieGraphOfEndpoints ep).ConnectedComponent
  let e : Bool × Bool ≃ GoodOrientation ep :=
    ⟨fun ⟨b0, b2⟩ ↦ ⟨![b0, true, true, b2, !b2, b2], (isGoodOrientation_iff _ _).mpr
      ⟨fun i ↦ by
         cases b0 <;> cases b2 <;> fin_cases i <;> simp [ep, orientTail_false, orientTail_true],
       fun i j hij ↦ by
         have hm : (fun x : Fin 6 ↦ orientTail (ep x) (![b0, true, true, b2, !b2, b2] x)) =
             if b2 then ![0, 1, 3, 4, 2, 5] else ![0, 1, 3, 2, 5, 4] := by
           funext x; cases b0 <;> cases b2 <;> fin_cases x <;>
             simp [ep, orientTail_false, orientTail_true]
         rw [hm] at hij
         cases b2 <;> [fin_cases i <;> fin_cases j <;> revert hij <;> decide;
           fin_cases i <;> fin_cases j <;> revert hij <;> decide]⟩⟩,
     fun σ ↦ (σ.1 0, σ.1 3), fun ⟨_, _⟩ ↦ rfl, fun σ ↦ Subtype.ext (funext fun i ↦ by
       have hinj := ((isGoodOrientation_iff _ _).mp σ.2).2
       have h01 : orientTail (ep 0) (σ.1 0) ≠ orientTail (ep 1) (σ.1 1) :=
         mt (@hinj 0 1) (by decide)
       have h12 : orientTail (ep 1) (σ.1 1) ≠ orientTail (ep 2) (σ.1 2) :=
         mt (@hinj 1 2) (by decide)
       have h34 : orientTail (ep 3) (σ.1 3) ≠ orientTail (ep 4) (σ.1 4) :=
         mt (@hinj 3 4) (by decide)
       have h35 : orientTail (ep 3) (σ.1 3) ≠ orientTail (ep 5) (σ.1 5) :=
         mt (@hinj 3 5) (by decide)
       have h45 : orientTail (ep 4) (σ.1 4) ≠ orientTail (ep 5) (σ.1 5) :=
         mt (@hinj 4 5) (by decide)
       have hb1 : σ.1 1 = true := by
         cases h0 : σ.1 0 <;> cases h1 : σ.1 1 <;>
           simp_all [ep, orientTail_false, orientTail_true]
       have hb2 : σ.1 2 = true := by
         cases h2 : σ.1 2 <;> simp_all [ep, orientTail_false, orientTail_true]
       have hb45 : σ.1 4 = !(σ.1 3) ∧ σ.1 5 = σ.1 3 := by
         cases h3 : σ.1 3 <;> cases h4 : σ.1 4 <;> cases h5 : σ.1 5 <;>
           simp_all [ep, orientTail_false, orientTail_true]
       dsimp only; fin_cases i
       · rfl
       · exact hb1.symm
       · exact hb2.symm
       · rfl
       · exact hb45.1.symm
       · exact hb45.2.symm)⟩
  have hne_go : Nonempty (GoodOrientation ep) := ⟨e (false, false)⟩
  have hcard_go : Fintype.card (GoodOrientation ep) = 4 :=
    (Fintype.card_congr e.symm).trans (by decide)
  let C0 := (petrieGraphOfEndpoints ep).connectedComponentOf 0
    (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ _)
  let C2 := (petrieGraphOfEndpoints ep).connectedComponentOf 2
    (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ _)
  have h02 : ¬ (petrieGraphOfEndpoints ep).Reachable 0 2 := not_reachable_of_step
    (fun x ↦ x = 0 ∨ x = 1 ∨ x = 3) (fun i ↦ by fin_cases i <;> decide)
    (Or.inl rfl) (by decide)
  have hC0 : C0 ∈ nonRootComponents ep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
    not_reachable_of_step (fun x ↦ x = 0 ∨ x = 1 ∨ x = 3) (fun i ↦ by fin_cases i <;> decide)
      (Or.inl rfl) (by decide) ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp h)⟩
  have hC2 : C2 ∈ nonRootComponents ep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
    not_reachable_of_step (fun x ↦ x = 2 ∨ x = 4 ∨ x = 5) (fun i ↦ by fin_cases i <;> decide)
      (Or.inl rfl) (by decide) ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp h)⟩
  have hC02 : C0 ≠ C2 :=
    fun h ↦ h02 ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp h)
  have hnr_eq : nonRootComponents ep = {C0, C2} :=
    (Finset.eq_of_subset_of_card_le (fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ hC0) (fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hC2))
      (by rw [card_nonRootComponents_eq, componentCount_sub_one_eq_of_card_eq (k := 2) hcard_go,
        Finset.card_pair hC02])).symm
  have hcyc_C0 : nonRootCycleEdges ep C0 = {0} := by
    obtain ⟨hcyc0, ⟨i₀, hi₀⟩, hvert0⟩ := isCycleEdgeSet_nonRootCycleEdges_aux hne_go hC0
    have hno345 : ∀ j : Fin 6, j = 3 ∨ j = 4 ∨ j = 5 → j ∉ nonRootCycleEdges ep C0 :=
      fun j hj hmem ↦ by
        have hl := (isLink_petrieGraphOfEndpoints_iff ep j (ep j).1 (ep j).2).mpr
          (Or.inl ⟨rfl, rfl⟩)
        have hxv := (hvert0 j hmem _ _ hl).1
        have hrc : (petrieGraphOfEndpoints ep).Reachable 0 (ep j).1 :=
          (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp
            (C0.eq_connectedComponentOf hxv)
        exact not_reachable_of_step (fun x ↦ x = 0 ∨ x = 1 ∨ x = 3)
          (fun i' ↦ by fin_cases i' <;> decide) (Or.inl rfl)
          (by rcases hj with rfl | rfl | rfl <;> decide) hrc
    have hno2 : (2 : Fin 6) ∉ nonRootCycleEdges ep C0 :=
      not_mem_isCycleEdgeSet_of_unique_incident hcyc0 3 2 (by decide) (by decide) fun j _ hj ↦ by
        fin_cases j <;> simp_all [ep]
    have hno1 : (1 : Fin 6) ∉ nonRootCycleEdges ep C0 :=
      not_mem_isCycleEdgeSet_of_unique_incident hcyc0 1 1 (by decide) (by decide) fun j hjS hj ↦ by
        fin_cases j
        · simp [ep] at hj
        · rfl
        · exact (hno2 hjS).elim
        · simp [ep] at hj
        · simp [ep] at hj
        · simp [ep] at hj
    have hsub : nonRootCycleEdges ep C0 ⊆ {0} := fun i hi ↦ Finset.mem_singleton.mpr (by
      fin_cases i
      · rfl
      · exact (hno1 hi).elim
      · exact (hno2 hi).elim
      · exact (hno345 3 (Or.inl rfl) hi).elim
      · exact (hno345 4 (Or.inr (Or.inl rfl)) hi).elim
      · exact (hno345 5 (Or.inr (Or.inr rfl)) hi).elim)
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_singleton.mp (hsub hi₀) ▸ hi₀, fun i hi ↦ Finset.mem_singleton.mp (hsub hi)⟩
  have hcyc_C2 : nonRootCycleEdges ep C2 = {3, 4, 5} := by
    have hsub : nonRootCycleEdges ep C2 ⊆ {3, 4, 5} := fun i hi ↦ by
      have hni := Finset.disjoint_left.mp (disjoint_nonRootCycleEdges hne_go hC2 hC0 hC02.symm) hi
      have hv := (isCycleEdgeSet_nonRootCycleEdges_aux hne_go hC2).2.2 i hi (ep i).1 (ep i).2
        ((isLink_petrieGraphOfEndpoints_iff ep i (ep i).1 (ep i).2).mpr (Or.inl ⟨rfl, rfl⟩))
      have hrc : (petrieGraphOfEndpoints ep).Reachable 2 (ep i).1 :=
        (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp
          (C2.eq_connectedComponentOf hv.1)
      rw [hcyc_C0] at hni
      fin_cases i
      · simp_all
      · exact (not_reachable_of_step (fun x ↦ x = 2 ∨ x = 4 ∨ x = 5)
          (fun i' ↦ by fin_cases i' <;> decide) (Or.inl rfl) (by decide) hrc).elim
      · exact (not_reachable_of_step (fun x ↦ x = 2 ∨ x = 4 ∨ x = 5)
          (fun i' ↦ by fin_cases i' <;> decide) (Or.inl rfl) (by decide) hrc).elim
      · decide
      · decide
      · decide
    have hlnk3 : C2.1.IsLink (3 : Fin 6) 2 4 :=
      (C2.property.isClosedSubgraph.isLink_congr
        ((petrieGraphOfEndpoints ep).mem_vertexSet_connectedComponentOf_self _)).mpr
        ((isLink_petrieGraphOfEndpoints_iff ep 3 2 4).mpr (Or.inl ⟨rfl, rfl⟩))
    have hlnk5 : C2.1.IsLink (5 : Fin 6) 4 5 :=
      (C2.property.isClosedSubgraph.isLink_congr hlnk3.right_mem).mpr
        ((isLink_petrieGraphOfEndpoints_iff ep 5 4 5).mpr (Or.inl ⟨rfl, rfl⟩))
    have hlnk4 : C2.1.IsLink (4 : Fin 6) 5 2 :=
      (C2.property.isClosedSubgraph.isLink_congr hlnk5.right_mem).mpr
        ((isLink_petrieGraphOfEndpoints_iff ep 4 5 2).mpr (Or.inr ⟨rfl, rfl⟩))
    let w : C2.1.Walk 2 2 := Graph.Walk.cons (3 : Fin 6) hlnk3
      (Graph.Walk.cons (5 : Fin 6) hlnk5 (Graph.Walk.cons (4 : Fin 6) hlnk4 Graph.Walk.nil))
    have hw_cyc : w.IsCycle := by
      rw [Graph.Walk.isCycle_def]
      refine ⟨by simp [w], by simp [w, Graph.Walk.edges_cons], by simp [w, Graph.Walk.support_cons]⟩
    refine Finset.Subset.antisymm hsub fun i hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨2, 4, hlnk3, hw_cyc.not_isBridge_of_le le_rfl (by simp [w])⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨5, 2, hlnk4, hw_cyc.not_isBridge_of_le le_rfl (by simp [w])⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨4, 5, hlnk5, hw_cyc.not_isBridge_of_le le_rfl (by simp [w])⟩⟩
  have hc_cnt : contractibleCycleCount ep = 0 := by
    rw [contractibleCycleCount, contractibleComponents, hnr_eq,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'
    · rw [hcyc_C0]; decide
    · rw [Finset.mem_singleton.mp hC', hcyc_C2]; decide
  have hnc_cnt : nonContractibleCycleCount ep = 2 := by
    rw [nonContractibleCycleCount, nonContractibleComponents, hnr_eq,
      show ({C0, C2} : Finset _).filter (fun C ↦ Odd (nonRootCycleEdges ep C).card) =
          {C0, C2} from Finset.filter_true_of_mem fun C hC ↦ by
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · rw [hcyc_C0]; decide
        · rw [Finset.mem_singleton.mp hC', hcyc_C2]; decide, Finset.card_pair hC02]
  refine ⟨e, fun _ _ ↦ rfl, hc_cnt, hnc_cnt, fun hne ↦ ?_⟩
  have hmin_eq : minGoodOrientation ep hne = e (false, false) := by
    refine (eq_minGoodOrientation_of_forall_false hne fun C hC ↦ ?_).symm
    rw [hnr_eq] at hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · have hm : (nonRootCycleEdges ep C0).min' (isCycleEdgeSet_nonRootCycleEdges hne hC0).2 =
          0 := by simp [hcyc_C0]
      rw [hm]; rfl
    · have hC_eq : C = C2 := Finset.mem_singleton.mp hC'
      subst hC_eq
      have hm : (nonRootCycleEdges ep C2).min' (isCycleEdgeSet_nonRootCycleEdges hne hC2).2 =
          3 := by simp [hcyc_C2]
      rw [hm]; rfl
  rw [hmin_eq, GoodOrientation.size_def]
  change #{i : Fin 6 | ![false, true, true, false, true, false] i = true} = 3; decide

/-- **Non-vacuity witness for §6 (`L1710`, unbounded `nc` on connected shapes)**: alongside
`ex:counterexample` (`L1711`, which gives `nc = 3`), the connected skew shape
`λ = (9, 7, 5, 5, 5, 4)`, `μ = (6, 4, 3, 3, 3, 1)` with `k = 3` (`n = 6`) satisfies
`IsConnectedSkewShape lam mu` and `Nonempty (GoodPair 3 lam mu)`, and has `c = 0` contractible
cycles, `nc = 2` non-contractible cycles (a `1`-cycle at cluster `0` and a `3`-cycle on clusters
`{2, 4, 5}`), `4` good pairs, and `(goodPairHorizSizeSet 3 lam mu 3).card = 2`. -/
theorem exists_connected_skewShape_two_nonContractibleCycles :
    let lam := YoungDiagram.ofRowLensFin ![9, 7, 5, 5, 5, 4] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    let mu := YoungDiagram.ofRowLensFin ![6, 4, 3, 3, 3, 1] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    let ep := skewPetrieEndpoints 3 lam mu 6
    IsConnectedSkewShape lam mu ∧
      lam.colLen 0 ≤ 6 ∧
      Nonempty (GoodPair 3 lam mu) ∧
      contractibleCycleCount ep = 0 ∧
      nonContractibleCycleCount ep = 2 ∧
      Fintype.card (GoodPair 3 lam mu) = 4 ∧
      (goodPairHorizSizeSet 3 lam mu 3).card = 2 := by
  classical
  let f : Fin 6 → ℕ := ![9, 7, 5, 5, 5, 4]
  let g : Fin 6 → ℕ := ![6, 4, 3, 3, 3, 1]
  have hf : Antitone f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  have hg : Antitone g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  let lam := YoungDiagram.ofRowLensFin f hf
  let mu := YoungDiagram.ofRowLensFin g hg
  let ep := skewPetrieEndpoints 3 lam mu 6
  have hrl : ∀ i : Fin 6, lam.rowLen i.1 = f i := YoungDiagram.rowLen_ofRowLensFin f hf
  have hrm : ∀ i : Fin 6, mu.rowLen i.1 = g i := YoungDiagram.rowLen_ofRowLensFin g hg
  have hrl_ge : ∀ r, 6 ≤ r → lam.rowLen r = 0 :=
    fun _ hr ↦ YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf hr
  have hrm_ge : ∀ r, 6 ≤ r → mu.rowLen r = 0 :=
    fun _ hr ↦ YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le g hg hr
  have hlam_col : lam.colLen 0 ≤ 6 := YoungDiagram.colLen_zero_ofRowLensFin_le f hf
  have hle : mu ≤ lam := YoungDiagram.le_of_forall_rowLen_le fun r ↦ by
    by_cases hr : r < 6
    · obtain ⟨i, hi⟩ : ∃ i : Fin 6, i.1 = r := ⟨⟨r, hr⟩, rfl⟩
      rw [← hi, hrl i, hrm i]; fin_cases i <;> decide
    · have := hrl_ge r (not_lt.mp hr); have := hrm_ge r (not_lt.mp hr); omega
  have hmem_of : ∀ (r : Fin 6) (c : ℕ), g r ≤ c → c < f r →
      (r.1, c) ∈ lam.cells \ mu.cells := fun r c h1 h2 ↦ by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrl r, hrm r]; omega
  have hconn : IsConnectedSkewShape lam mu := by
    rw [isConnectedSkewShape_iff]; refine ⟨hle, ?_⟩
    let v06 : ↥(lam.cells \ mu.cells) := ⟨(0, 6), hmem_of 0 6 (by decide) (by decide)⟩
    let v16 : ↥(lam.cells \ mu.cells) := ⟨(1, 6), hmem_of 1 6 (by decide) (by decide)⟩
    let v14 : ↥(lam.cells \ mu.cells) := ⟨(1, 4), hmem_of 1 4 (by decide) (by decide)⟩
    let v24 : ↥(lam.cells \ mu.cells) := ⟨(2, 4), hmem_of 2 4 (by decide) (by decide)⟩
    let v23 : ↥(lam.cells \ mu.cells) := ⟨(2, 3), hmem_of 2 3 (by decide) (by decide)⟩
    let v33 : ↥(lam.cells \ mu.cells) := ⟨(3, 3), hmem_of 3 3 (by decide) (by decide)⟩
    let v43 : ↥(lam.cells \ mu.cells) := ⟨(4, 3), hmem_of 4 3 (by decide) (by decide)⟩
    let v53 : ↥(lam.cells \ mu.cells) := ⟨(5, 3), hmem_of 5 3 (by decide) (by decide)⟩
    have hstep_v : ∀ {r₁ r₂ c : ℕ} (h1 : (r₁, c) ∈ lam.cells \ mu.cells)
        (h2 : (r₂, c) ∈ lam.cells \ mu.cells), r₁ = r₂ + 1 →
        (skewCellGraph lam mu).Reachable ⟨(r₁, c), h1⟩ ⟨(r₂, c), h2⟩ := fun h1 h2 hr ↦
      SimpleGraph.Adj.reachable (by
        rw [adj_skewCellGraph_iff, isCellFourAdj_iff]
        exact Or.inr ⟨rfl, by dsimp only; omega⟩)
    have hr16 : (skewCellGraph lam mu).Reachable v16 v06 := hstep_v v16.2 v06.2 rfl
    have hr14 : (skewCellGraph lam mu).Reachable v14 v06 :=
      (skewCellGraph_reachable_row (r := 1) (c₁ := 4) (c₂ := 6) (by decide)
        fun c h1 h2 ↦ hmem_of 1 c (by dsimp [g]; omega) (by dsimp [f]; omega)).trans hr16
    have hr24 : (skewCellGraph lam mu).Reachable v24 v06 :=
      (hstep_v v24.2 v14.2 rfl).trans hr14
    have hr23 : (skewCellGraph lam mu).Reachable v23 v06 :=
      (skewCellGraph_reachable_row (r := 2) (c₁ := 3) (c₂ := 4) (by decide)
        fun c h1 h2 ↦ hmem_of 2 c (by dsimp [g]; omega) (by dsimp [f]; omega)).trans hr24
    have hr33 : (skewCellGraph lam mu).Reachable v33 v06 :=
      (hstep_v v33.2 v23.2 rfl).trans hr23
    have hr43 : (skewCellGraph lam mu).Reachable v43 v06 :=
      (hstep_v v43.2 v33.2 rfl).trans hr33
    have hr53 : (skewCellGraph lam mu).Reachable v53 v06 :=
      (hstep_v v53.2 v43.2 rfl).trans hr43
    have hreach : ∀ u : ↥(lam.cells \ mu.cells), (skewCellGraph lam mu).Reachable u v06 := by
      rintro ⟨⟨r, c⟩, hrc⟩
      have hrc' := Finset.mem_sdiff.mp hrc
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hrc'
      have hr6 : r < 6 := by by_contra! hge; rw [hrl_ge r hge] at hrc'; omega
      rcases r with _ | _ | _ | _ | _ | _ | r
      · have h1 : lam.rowLen 0 = 9 := hrl 0
        have h2 : mu.rowLen 0 = 6 := hrm 0
        rw [h1, h2] at hrc'
        exact (skewCellGraph_reachable_row (r := 0) (c₁ := 6) (c₂ := c) (by omega)
          fun x hx1 hx2 ↦ hmem_of 0 x (by change 6 ≤ x; omega) (by change x < 9; omega)).symm
      · have h1 : lam.rowLen 1 = 7 := hrl 1
        have h2 : mu.rowLen 1 = 4 := hrm 1
        change c < lam.rowLen 1 ∧ ¬ c < mu.rowLen 1 at hrc'; rw [h1, h2] at hrc'
        exact (skewCellGraph_reachable_row (r := 1) (c₁ := 4) (c₂ := c) (by omega)
          fun x hx1 hx2 ↦
            hmem_of 1 x (by change 4 ≤ x; omega) (by change x < 7; omega)).symm.trans hr14
      · have h1 : lam.rowLen 2 = 5 := hrl 2
        have h2 : mu.rowLen 2 = 3 := hrm 2
        change c < lam.rowLen 2 ∧ ¬ c < mu.rowLen 2 at hrc'; rw [h1, h2] at hrc'
        exact (skewCellGraph_reachable_row (r := 2) (c₁ := 3) (c₂ := c) (by omega)
          fun x hx1 hx2 ↦
            hmem_of 2 x (by change 3 ≤ x; omega) (by change x < 5; omega)).symm.trans hr23
      · have h1 : lam.rowLen 3 = 5 := hrl 3
        have h2 : mu.rowLen 3 = 3 := hrm 3
        change c < lam.rowLen 3 ∧ ¬ c < mu.rowLen 3 at hrc'; rw [h1, h2] at hrc'
        exact (skewCellGraph_reachable_row (r := 3) (c₁ := 3) (c₂ := c) (by omega)
          fun x hx1 hx2 ↦
            hmem_of 3 x (by change 3 ≤ x; omega) (by change x < 5; omega)).symm.trans hr33
      · have h1 : lam.rowLen 4 = 5 := hrl 4
        have h2 : mu.rowLen 4 = 3 := hrm 4
        change c < lam.rowLen 4 ∧ ¬ c < mu.rowLen 4 at hrc'; rw [h1, h2] at hrc'
        exact (skewCellGraph_reachable_row (r := 4) (c₁ := 3) (c₂ := c) (by omega)
          fun x hx1 hx2 ↦
            hmem_of 4 x (by change 3 ≤ x; omega) (by change x < 5; omega)).symm.trans hr43
      · have h1 : lam.rowLen 5 = 4 := hrl 5
        have h2 : mu.rowLen 5 = 1 := hrm 5
        change c < lam.rowLen 5 ∧ ¬ c < mu.rowLen 5 at hrc'; rw [h1, h2] at hrc'
        exact (skewCellGraph_reachable_row (r := 5) (c₁ := c) (c₂ := 3) (by omega)
          fun x hx1 hx2 ↦
            hmem_of 5 x (by change 1 ≤ x; omega) (by change x < 4; omega)).trans hr53
      · exfalso; omega
    have : Nonempty ↥(lam.cells \ mu.cells) := ⟨v06⟩
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
  have hep : ep = ![((0 : Fin 7), (0 : Fin 7)), ((0 : Fin 7), (1 : Fin 7)),
      ((1 : Fin 7), (3 : Fin 7)), ((2 : Fin 7), (4 : Fin 7)),
      ((2 : Fin 7), (5 : Fin 7)), ((4 : Fin 7), (5 : Fin 7))] := by
    have hbeta : ∀ j : Fin 6, -mu.intBetaNumber j.1 = (j.1 : ℤ) - (g j : ℤ) := fun j ↦ by
      rw [YoungDiagram.intBetaNumber_apply, hrm j]; ring
    have hrc : ∀ i : Fin 6, rowCell lam i.1 = (i.1 : ℤ) - (f i : ℤ) := fun i ↦ by
      rw [rowCell_apply, hrl i]
    ext i : 1
    fin_cases i <;>
    · dsimp [ep]; rw [skewPetrieEndpoints_def, hrc _]
      ext <;> simp only [clusterOfCell_def, Fin.val_mk, hbeta] <;> decide
  obtain ⟨e, -, hc_cnt, hnc_cnt, hmin_sz⟩ := l1660_ep_weights hep
  have hne_go : Nonempty (GoodOrientation ep) := ⟨e (false, false)⟩
  have hcard_go : Fintype.card (GoodOrientation ep) = 4 :=
    (Fintype.card_congr e.symm).trans (by decide)
  have hgp_equiv : GoodOrientation ep ≃ GoodPair 3 lam mu :=
    goodOrientationEquivGoodPair (by decide : 1 ≤ 3) hle hlam_col
  have hne_gp : Nonempty (GoodPair 3 lam mu) := ⟨hgp_equiv hne_go.some⟩
  have hcard_gp : Fintype.card (GoodPair 3 lam mu) = 4 :=
    (Fintype.card_congr hgp_equiv.symm).trans hcard_go
  have hlam_card : lam.card = 35 := by rw [YoungDiagram.card_ofRowLensFin]; decide
  have hmu_card : mu.card = 20 := by rw [YoungDiagram.card_ofRowLensFin]; decide
  have hd3 : (goodPairHorizSizeSet 3 lam mu 3).card = 2 := by
    have hform := card_goodPairHorizSizeSet_connected_eq (by decide : 1 ≤ 3) hconn hlam_col hne_gp 3
    dsimp only at hform
    have hsz := hmin_sz
      ⟨(goodOrientationEquivGoodPair (by decide : 1 ≤ 3) hle hlam_col).symm hne_gp.some⟩
    rw [hform, hc_cnt, hnc_cnt, hsz, hlam_card, hmu_card]; norm_num
  exact ⟨hconn, hlam_col, hne_gp, hc_cnt, hnc_cnt, hcard_gp, hd3⟩

end ErrataAndWitnesses
end Papers.arxiv_2509_16872
end

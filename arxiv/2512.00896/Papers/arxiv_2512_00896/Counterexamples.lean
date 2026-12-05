module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Spectral
   characterizations of local structures of graphs and hypergraphs", arXiv:2512.00896 (v1),
   https://arxiv.org/abs/2512.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00896.Defs
public import PaperLib.LinearAlgebra.NonnegativeTensor.CollatzWielandt
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import PaperLib.Combinatorics.StructuralDecomposition.Modular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Case-1 Source-Errata Counterexamples and Non-Vacuity (`arXiv:2512.00896v1`)

Concrete counterexamples to the four verified Case-1 source discrepancies in Jiang Zhou and
Changjiang
Bu, *Spectral characterizations of local structures of graphs and hypergraphs*
(`arXiv:2512.00896v1`), together with a joint non-vacuity witness for all standing hypotheses
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `lemma2_8_counterexample`: refutes Lemma 2.8 (`\chi_v(G) = \vartheta'(\overline{G})`) on
   $\overline{K_2}$.
2. `theorem3_2_counterexample`: refutes Theorem 3.2 without `IsClosedUnderIsolatedVertex` on
   $H = K_4^{(3)} \sqcup \mathrm{Star}_2$.
3. `eq403_counterexample`: refutes Eq. (403) ($\phi(G) \le 1 + \max_u \chi(G_u)$) on $K_2$.
4. `theorem5_1_counterexample`: refutes the literal ceiling bound of Theorem 5.1 on $W_5$.
5. `standing_hypotheses_nonvacuity`: witnesses joint satisfiability of the standing hypotheses
   of the paper and repaired theorems on $K_4$ and $K_4^{(3)}$.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2512_00896

/-! ### Counterexample 1: Lemma 2.8 on $\overline{K_2}$ -/

/-- **Counterexample to Lemma 2.8 (`arXiv:2512.00896v1`, `.tex:196-198`)**: on `Fin 2`,
the edgeless graph `⊥` satisfies `vectorChromaticNumber = 2 ≠ 1 = (⊥)ᶜ.schrijverTheta`. -/
theorem lemma2_8_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.vectorChromaticNumber ≠ Gᶜ.schrijverTheta := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊥, ?_⟩
  rw [SimpleGraph.vectorChromaticNumber_bot, compl_bot, SimpleGraph.schrijverTheta_top_fin_two]
  norm_num

/-! ### Counterexample 2: Theorem 3.2 without `IsClosedUnderIsolatedVertex` -/

private def star2K4 : TauCeti.UniformHypergraph 3 (Fin 9) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {4, 5, 6}, {4, 7, 8}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def star2K4Nbr : Fin 9 → Finset (Fin 9)
  | 0 => {1, 2, 3} | 1 => {0, 2, 3} | 2 => {0, 1, 3} | 3 => {0, 1, 2}
  | 4 => {5, 6, 7, 8} | 5 => {4, 6} | 6 => {4, 5} | 7 => {4, 8} | 8 => {4, 7}

private lemma star2K4_neighborFinset_eq (i : Fin 9) :
    star2K4.primalGraph.neighborFinset i = star2K4Nbr i := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, TauCeti.UniformHypergraph.primalGraph_adj]
  simp only [star2K4, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  revert i w; decide

private lemma star2K4_sup_neighborFinset :
    (Finset.univ.sup fun i : Fin 9 ↦ #(star2K4.primalGraph.neighborFinset i)) = 4 := by
  simp_rw [star2K4_neighborFinset_eq]; decide

private lemma star2K4_card_neighborFinset_eq_four_iff (i : Fin 9) :
    #(star2K4.primalGraph.neighborFinset i) = 4 ↔ i = 4 := by
  rw [star2K4_neighborFinset_eq]; fin_cases i <;> decide

private lemma star2K4_primalGraph_maxDegree_le (d : DecidableRel star2K4.primalGraph.Adj) :
    @SimpleGraph.maxDegree (Fin 9) star2K4.primalGraph _ d ≤ 4 := by
  refine @SimpleGraph.maxDegree_le_of_forall_degree_le (Fin 9) star2K4.primalGraph _ d 4
    fun v ↦ ?_
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have heq : ∀ (inst : Fintype ↥(star2K4.primalGraph.neighborSet v)),
      @Fintype.card _ inst = #(star2K4Nbr v) := fun inst ↦ by
    let e : ↥(star2K4.primalGraph.neighborSet v) ≃ ↥(star2K4Nbr v) :=
      { toFun := fun x ↦ ⟨x.1, by
          rw [← star2K4_neighborFinset_eq v, SimpleGraph.mem_neighborFinset]
          exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by
          have h := (Finset.ext_iff.mp (star2K4_neighborFinset_eq v) x.1).mpr x.2
          rwa [SimpleGraph.mem_neighborFinset] at h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (@Fintype.card_congr _ _ inst _ e).trans (Fintype.card_coe _)
  rw [heq _]
  fin_cases v <;> decide

private lemma star2K4_link_four_spectralRadius_le :
    (linkHypergraph star2K4 4).toHypergraph.spectralRadius 2 ≤ 1 := by
  let L := linkHypergraph star2K4 4
  let G := L.toHypergraph.primalGraph
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [Hypergraph.spectralRadius_two_eq_primalGraph L.isUniform_toHypergraph]
  have h456 : ∀ x : Fin 9, x ∈ ({4, 5, 6} : Finset (Fin 9)).erase 4 → x = 5 ∨ x = 6 := by decide
  have h478 : ∀ x : Fin 9, x ∈ ({4, 7, 8} : Finset (Fin 9)).erase 4 → x = 7 ∨ x = 8 := by decide
  have hadj_cases : ∀ u v : ↥(star2K4.primalGraph.neighborFinset 4), G.Adj u v →
      (u.1 = 5 ∧ v.1 = 6) ∨ (u.1 = 6 ∧ v.1 = 5) ∨
      (u.1 = 7 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 7) := by
    intro u v huv
    rw [Hypergraph.primalGraph_adj] at huv
    rcases huv with ⟨hne, e, he, hu, hv⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    rcases he with ⟨f, hf, rfl⟩
    rw [mem_linkHypergraph_edges_iff] at hf
    rcases hf with ⟨e₀, he₀, h4, hmap⟩
    have hu_er : u.1 ∈ e₀.erase 4 := by rw [← hmap]; exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
    have hv_er : v.1 ∈ e₀.erase 4 := by rw [← hmap]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
    have huv_ne : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
    have he₀' : e₀ = {4, 5, 6} ∨ e₀ = {4, 7, 8} := by
      simp only [star2K4, Finset.mem_insert, Finset.mem_singleton] at he₀
      rcases he₀ with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; revert h4; decide) | simp
    rcases he₀' with rfl | rfl
    · rcases h456 u.1 hu_er with h5 | h6 <;> rcases h456 v.1 hv_er with h5' | h6'
      · exact absurd (h5.trans h5'.symm) huv_ne
      · exact Or.inl ⟨h5, h6'⟩
      · exact Or.inr (Or.inl ⟨h6, h5'⟩)
      · exact absurd (h6.trans h6'.symm) huv_ne
    · rcases h478 u.1 hu_er with h7 | h8 <;> rcases h478 v.1 hv_er with h7' | h8'
      · exact absurd (h7.trans h7'.symm) huv_ne
      · exact Or.inr (Or.inr (Or.inl ⟨h7, h8'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h8, h7'⟩))
      · exact absurd (h8.trans h8'.symm) huv_ne
  have hmax : G.maxDegree ≤ 1 := by
    refine G.maxDegree_le_of_forall_degree_le 1 fun u ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ Subtype.ext ?_
    rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    rcases hadj_cases u v₁ hv₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hadj_cases u v₂ hv₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  exact G.adjSpectralRadius_le_maxDegree.trans (by exact_mod_cast hmax)

private lemma star2K4_primalGraph_adjSpectralRadius_le
    (d : DecidableRel star2K4.primalGraph.Adj) :
    @SimpleGraph.adjSpectralRadius (Fin 9) _ star2K4.primalGraph d ≤ 3 := by
  let A := star2K4.primalGraph
  let _ : DecidableRel A.Adj := d
  obtain ⟨y, _, hy1, heig⟩ := A.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hquad : A.adjSpectralRadius = y ⬝ᵥ (A.adjMatrix ℝ *ᵥ y) := by
    rw [heig, dotProduct_smul, smul_eq_mul, hy1, mul_one]
  have huniv9 : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  have hy_dot : y ⬝ᵥ y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 +
      y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2 + y 8 ^ 2 := by
    simp only [dotProduct, huniv9, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, sq]; ring
  have hnbr_eq : ∀ i : Fin 9, A.neighborFinset i = star2K4Nbr i := fun i ↦ by
    rw [← star2K4_neighborFinset_eq i]; ext w; simp only [A, SimpleGraph.mem_neighborFinset]
  have hmul : y ⬝ᵥ (A.adjMatrix ℝ *ᵥ y) =
      2 * (y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3) +
      2 * (y 4 * y 5 + y 4 * y 6 + y 5 * y 6 + y 4 * y 7 + y 4 * y 8 + y 7 * y 8) := by
    rw [dotProduct]; simp_rw [SimpleGraph.adjMatrix_mulVec_apply, hnbr_eq]; rw [huniv9]
    simp only [star2K4Nbr, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; ring
  have hsos : 0 ≤ (y 0 - y 1) ^ 2 + (y 0 - y 2) ^ 2 + (y 0 - y 3) ^ 2 +
      (y 1 - y 2) ^ 2 + (y 1 - y 3) ^ 2 + (y 2 - y 3) ^ 2 +
      y 4 ^ 2 + (y 4 - y 5 - y 6) ^ 2 + (y 4 - y 7 - y 8) ^ 2 +
      2 * (y 5 - y 6) ^ 2 + 2 * (y 7 - y 8) ^ 2 := by positivity
  change A.adjSpectralRadius ≤ 3
  rw [hquad]; nlinarith [hy1, hy_dot, hmul, hsos]

private lemma three_le_star2K4_spectralRadius :
    3 ≤ star2K4.toHypergraph.spectralRadius 3 := by
  let K := TauCeti.UniformHypergraph.complete 3 (Fin 4)
  have hembed : K.Embeds star2K4 := by
    refine TauCeti.UniformHypergraph.embeds_iff.mpr ⟨Fin.castLE (by decide : 4 ≤ 9),
      TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨Fin.castLE_injective _, ?_⟩⟩
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he; rw [TauCeti.UniformHypergraph.mem_edges_complete] at he
    have hmem : ∀ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
        s.image (Fin.castLE (by decide : 4 ≤ 9)) ∈ star2K4.edges := by decide
    exact hmem e (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he⟩)
  rw [← Hypergraph.complete_three_fin_four_cooper_dutle_witness.2.2.2]
  exact K.spectralRadius_le_of_embeds (by decide : 2 ≤ 3) hembed

private lemma not_cone_complete_embeds_star2K4 :
    ¬ (coneHypergraph (TauCeti.UniformHypergraph.complete 2 (Fin 4))).Embeds star2K4 := by
  let F := TauCeti.UniformHypergraph.complete 2 (Fin 4)
  intro hemb
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  let g : Finset (Fin 4) → Finset (Fin 9) := fun e ↦
    (insert none (e.map Function.Embedding.some)).image f
  have hginj : Set.InjOn g F.edges := fun e₁ _ e₂ _ heq ↦ by
    have h1 : none ∉ e₁.map Function.Embedding.some := by simp
    have h2 : none ∉ e₂.map Function.Embedding.some := by simp
    have her : e₁.map Function.Embedding.some = e₂.map Function.Embedding.some := by
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun s ↦ Finset.erase s none) (Finset.image_injective hinj heq)
    exact Finset.map_injective Function.Embedding.some her
  have hmap : ∀ e ∈ F.edges, g e ∈ star2K4.incEdges (f none) := fun e he ↦
    TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
      ⟨(TauCeti.UniformHypergraph.isHom_iff.mp hhom) _
          (mem_coneHypergraph_edges_iff.mpr ⟨e, he, rfl⟩),
        Finset.mem_image_of_mem f (Finset.mem_insert_self none _)⟩
  have hle := Finset.card_le_card_of_injOn g hmap hginj
  have hFcard : #F.edges = 6 := by rw [TauCeti.UniformHypergraph.card_edges_complete]; decide
  have hdeg_all : ∀ u : Fin 9, #(star2K4.incEdges u) ≤ 3 := fun u ↦ by
    rw [TauCeti.UniformHypergraph.incEdges_def]
    fin_cases u <;> decide
  have hdeg : #(star2K4.incEdges (f none)) ≤ 3 := hdeg_all (f none)
  omega

/-- **Counterexample to Theorem 3.2 without `IsClosedUnderIsolatedVertex`
(`arXiv:2512.00896v1`, `.tex:251-256`)**: `H = K_4^{(3)} ⊔ Star_2` on `Fin 9`, `F = K_4`, and
the family of link hypergraphs `{H(i)}` satisfy all three strict spectral inequalities yet omit
the cone `K_1 ∗ K_4`. -/
theorem theorem3_2_counterexample :
    ∃ (V W : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : DecidableEq W)
      (H : TauCeti.UniformHypergraph 3 V)
      (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph 2 (Fin m)))
      (F : TauCeti.UniformHypergraph 2 W),
      H.edges.Nonempty ∧
      (∀ i : V,
        ⟨#(H.primalGraph.neighborFinset i),
          (linkHypergraph H i).mapEquiv
            (Fintype.equivFinOfCardEq (Fintype.card_coe _))⟩ ∈ ℋ) ∧
      (∀ w : W, ∃ e ∈ F.edges, w ∈ e) ∧
      (2 : ℝ)⁻¹ * spexFamily 2 ℋ
        (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
          spectralRadiusRatio H ∧
      (2 : ℝ)⁻¹ * (Fintype.card V : ℝ) *
        (@SimpleGraph.adjSpectralRadius V _ H.primalGraph
          (Classical.decRel H.primalGraph.Adj)) *
        spexFamily 2 ℋ
          (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        (3 : ℝ) * (#H.edges : ℝ) ∧
      (2 : ℝ)⁻¹ *
        ((@SimpleGraph.maxDegree V H.primalGraph _
          (Classical.decRel H.primalGraph.Adj) : ℕ) : ℝ) *
        spexFamily 2 ℋ
          (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        H.toHypergraph.spectralRadius 3 ∧
      ¬ (coneHypergraph F).Embeds H := by
  let F := TauCeti.UniformHypergraph.complete 2 (Fin 4)
  let ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph 2 (Fin m)) :=
    { p | ∃ i : Fin 9,
      p.1 = #(star2K4.primalGraph.neighborFinset i) ∧ (linkHypergraph star2K4 i).IsIso p.2 }
  refine ⟨Fin 9, Fin 4, inferInstance, inferInstance, inferInstance, star2K4, ℋ, F, ?_⟩
  have hHne : star2K4.edges.Nonempty := ⟨{0, 1, 2}, by decide⟩
  have hmem : ∀ i : Fin 9,
      ⟨#(star2K4.primalGraph.neighborFinset i),
        (linkHypergraph star2K4 i).mapEquiv
          (Fintype.equivFinOfCardEq (Fintype.card_coe _))⟩ ∈ ℋ := fun i ↦
    ⟨i, rfl, TauCeti.UniformHypergraph.isIso_iff.mpr ⟨(linkHypergraph star2K4 i).isoMapEquiv _⟩⟩
  have hno_iso : ∀ w : Fin 4, ∃ e ∈ F.edges, w ∈ e := fun w ↦ by
    fin_cases w
    · exact ⟨{0, 1}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide, by decide⟩
    · exact ⟨{0, 1}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide, by decide⟩
    · exact ⟨{2, 3}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide, by decide⟩
    · exact ⟨{2, 3}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide, by decide⟩
  let S := spexFamily 2 ℋ
    (Finset.univ.sup fun i : Fin 9 ↦ #(star2K4.primalGraph.neighborFinset i)) F
  have hspex : S ≤ 1 := by
    dsimp only [S]; rw [star2K4_sup_neighborFinset, spexFamily_def]
    refine Real.sSup_le ?_ (by norm_num)
    rintro t ⟨G, ⟨i, hi_card, hiso⟩, _, rfl⟩
    rcases TauCeti.UniformHypergraph.isIso_iff.mp hiso with ⟨φ⟩
    have hi4 : i = 4 := (star2K4_card_neighborFinset_eq_four_iff i).mp hi_card.symm
    subst hi4
    have hG : TauCeti.UniformHypergraph.mapEquiv φ.toEquiv (linkHypergraph star2K4 4) = G :=
      φ.mapEquiv_eq
    rw [← hG, (linkHypergraph star2K4 4).spectralRadius_mapEquiv (by decide : 2 ≤ 2)]
    exact star2K4_link_four_spectralRadius_le
  have hspex_nn : 0 ≤ S := spexFamily_nonneg _ _ _ _
  have hρH : 3 ≤ star2K4.toHypergraph.spectralRadius 3 := three_le_star2K4_spectralRadius
  let ρ2 := @SimpleGraph.adjSpectralRadius (Fin 9) _ star2K4.primalGraph
    (Classical.decRel star2K4.primalGraph.Adj)
  have hρ2_pos : 0 < ρ2 := @primalGraph_adjSpectralRadius_pos_of_edges_nonempty 3 (Fin 9) _ star2K4
    (Classical.decRel star2K4.primalGraph.Adj) (by decide : 2 ≤ 3) hHne
  have hρ2_le : ρ2 ≤ 3 :=
    star2K4_primalGraph_adjSpectralRadius_le (Classical.decRel star2K4.primalGraph.Adj)
  have hβ_one : 1 ≤ spectralRadiusRatio star2K4 := by
    rw [spectralRadiusRatio_def]; exact (one_le_div hρ2_pos).mpr (hρ2_le.trans hρH)
  have h1 : (2 : ℝ)⁻¹ * S < spectralRadiusRatio star2K4 := by linarith
  have hE : (#star2K4.edges : ℝ) = 6 := by exact_mod_cast (by decide : #star2K4.edges = 6)
  have hV : (Fintype.card (Fin 9) : ℝ) = 9 := by norm_num
  have h2 : (2 : ℝ)⁻¹ * (Fintype.card (Fin 9) : ℝ) * ρ2 * S < (3 : ℝ) * (#star2K4.edges : ℝ) := by
    rw [hE, hV]
    have hmul : (2 : ℝ)⁻¹ * 9 * ρ2 * S ≤ (2 : ℝ)⁻¹ * 9 * ρ2 * 1 :=
      mul_le_mul_of_nonneg_left hspex (by positivity)
    linarith
  let Δ := ((@SimpleGraph.maxDegree (Fin 9) star2K4.primalGraph _
    (Classical.decRel star2K4.primalGraph.Adj) : ℕ) : ℝ)
  have hmax : Δ ≤ 4 := by
    dsimp only [Δ]
    exact_mod_cast star2K4_primalGraph_maxDegree_le (Classical.decRel star2K4.primalGraph.Adj)
  have h3 : (2 : ℝ)⁻¹ * Δ * S < star2K4.toHypergraph.spectralRadius 3 := by
    have hmul : (2 : ℝ)⁻¹ * Δ * S ≤ (2 : ℝ)⁻¹ * Δ * 1 :=
      mul_le_mul_of_nonneg_left hspex (by positivity)
    linarith
  exact ⟨hHne, hmem, hno_iso, h1, h2, h3, not_cone_complete_embeds_star2K4⟩

/-! ### Counterexample 3: Eq. (403) second inequality on $K_2$ -/

/-- **Counterexample to Eq. (403) second inequality (`arXiv:2512.00896v1`, `.tex:403`)**: on
`Fin 2`, `K_2` has `1 + max_u χ((K_2)_u) = 2 < 3 ≤ ϕ(K_2)`. -/
theorem eq403_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      1 + (Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        (localInducedGraph G u).chromaticNumber.toNat : ℝ) <
          localVectorChromaticNumber G := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊤, ?_⟩
  have hchi : ∀ u : Fin 2,
      (localInducedGraph (⊤ : SimpleGraph (Fin 2)) u).chromaticNumber.toNat = 1 := fun u ↦ by
    have hsub : Subsingleton ↥((⊤ : SimpleGraph (Fin 2)).neighborSet u) := ⟨fun a b ↦ by
      have ha : u ≠ a.1 := (⊤ : SimpleGraph (Fin 2)).ne_of_adj a.2
      have hb : u ≠ b.1 := (⊤ : SimpleGraph (Fin 2)).ne_of_adj b.2
      exact Subtype.ext (by omega)⟩
    have hne : Nonempty ↥((⊤ : SimpleGraph (Fin 2)).neighborSet u) := by
      fin_cases u <;> [exact ⟨⟨1, by decide⟩⟩; exact ⟨⟨0, by decide⟩⟩]
    have hbot : localInducedGraph (⊤ : SimpleGraph (Fin 2)) u = ⊥ := by
      ext a b
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      exact (localInducedGraph (⊤ : SimpleGraph (Fin 2)) u).ne_of_adj hadj
        (Subsingleton.elim a b)
    rw [hbot, SimpleGraph.chromaticNumber_bot]; simp
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun u : Fin 2 ↦
      ((localInducedGraph (⊤ : SimpleGraph (Fin 2)) u).chromaticNumber.toNat : ℝ)) = 1 := by
    simp [hchi]
  rw [hsup]
  linarith [three_le_localVectorChromaticNumber (⊤ : SimpleGraph (Fin 2))]

/-! ### Counterexample 4: Theorem 5.1 literal ceiling bound on $W_5$ -/

private abbrev W5Graph : SimpleGraph (Unit ⊕ Fin 5) :=
  (⊤ : SimpleGraph Unit).join (SimpleGraph.cycleGraph 5)

private lemma isNClique_W5Graph {a b : Fin 5} (hab : (SimpleGraph.cycleGraph 5).Adj a b) :
    W5Graph.IsNClique 3 {.inl (), .inr a, .inr b} :=
  SimpleGraph.is3Clique_iff.mpr ⟨.inl (), .inr a, .inr b,
    SimpleGraph.join_adj_inl_inr () a, SimpleGraph.join_adj_inl_inr () b,
    SimpleGraph.join_adj_inr.mpr hab, rfl⟩

private lemma W5Graph_not_cliqueFree_three : ¬ W5Graph.CliqueFree 3 := fun hfree ↦
  hfree {.inl (), .inr 0, .inr 1}
    (isNClique_W5Graph (by rw [SimpleGraph.cycleGraph_adj]; decide))

private noncomputable def vecC5 : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-4 / 5, 3 / 5]
  | 2 => WithLp.toLp 2 ![7 / 25, -24 / 25]
  | 3 => WithLp.toLp 2 ![7 / 25, 24 / 25]
  | 4 => WithLp.toLp 2 ![-4 / 5, -3 / 5]

private lemma vecC5_norm_eq_one (k : Fin 5) : ‖vecC5 k‖ = 1 := by
  have hsq : inner ℝ (vecC5 k) (vecC5 k) = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases k <;> simp [vecC5] <;> norm_num
  have hnorm : ‖vecC5 k‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq (vecC5 k)).symm.trans hsq
  nlinarith [norm_nonneg (vecC5 k), hnorm]

private lemma vecC5_inner_le_of_adj {j k : Fin 5} (hadj : (SimpleGraph.cycleGraph 5).Adj j k) :
    inner ℝ (vecC5 j) (vecC5 k) ≤ -4 / 5 := by
  rw [SimpleGraph.cycleGraph_adj] at hadj
  fin_cases j <;> fin_cases k
  all_goals first
    | (exfalso; revert hadj; decide)
    | (rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [vecC5])
  all_goals norm_num

private lemma cycle5_triangle_free {a b c : Fin 5}
    (hab : (SimpleGraph.cycleGraph 5).Adj a b) (hac : (SimpleGraph.cycleGraph 5).Adj a c)
    (hbc : (SimpleGraph.cycleGraph 5).Adj b c) : False := by
  revert a b c hab hac hbc
  have h : ∀ a b c : Fin 5,
      ¬ ((SimpleGraph.cycleGraph 5).Adj a b ∧ (SimpleGraph.cycleGraph 5).Adj a c ∧
        (SimpleGraph.cycleGraph 5).Adj b c) := by
    simp only [SimpleGraph.cycleGraph_adj]
    decide
  exact fun a b c hab hac hbc ↦ h a b c ⟨hab, hac, hbc⟩

private lemma cycle5_degree_eq_two (k : Fin 5) :
    (∑ a : Fin 5, if (SimpleGraph.cycleGraph 5).Adj k a then (1 : ℕ) else 0) = 2 := by
  have hiff : ∀ a : Fin 5, (SimpleGraph.cycleGraph 5).Adj k a ↔ (a = k + 1 ∨ a = k - 1) := by
    intro a; rw [SimpleGraph.cycleGraph_adj]; fin_cases k <;> fin_cases a <;> decide
  have hsum : (∑ a : Fin 5, if (SimpleGraph.cycleGraph 5).Adj k a then (1 : ℕ) else 0) =
      ∑ a : Fin 5, if (a = k + 1 ∨ a = k - 1) then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases h1 : (SimpleGraph.cycleGraph 5).Adj k a
      · simp [h1, (hiff a).mp h1]
      · have h2 : ¬ (a = k + 1 ∨ a = k - 1) := fun h ↦ h1 ((hiff a).mpr h)
        simp [h1, h2]
  rw [hsum, Fin.sum_univ_five]
  fin_cases k <;> decide

private lemma W5Graph_localVectorChromaticNumber_le :
    localVectorChromaticNumber W5Graph ≤ 13 / 4 := by
  rw [localVectorChromaticNumber_eq_one_add_sup']
  suffices hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun u : Unit ⊕ Fin 5 ↦ (localInducedGraph W5Graph u).vectorChromaticNumber) ≤ 9 / 4 by
    linarith
  rw [Finset.sup'_le_iff]
  rintro (u | k) _
  · cases u
    let x : ↥(W5Graph.neighborSet (.inl ())) → EuclideanSpace ℝ (Fin 2) := fun v ↦
      match v.1 with | .inl _ => 0 | .inr k => vecC5 k
    refine SimpleGraph.vectorChromaticNumber_le_of_isVectorColoring (x := x) (by norm_num)
      (SimpleGraph.isVectorColoring_iff.mpr ⟨?_, ?_⟩)
    · rintro ⟨u' | k, hv⟩
      · cases u'; simp at hv
      · simpa [x] using vecC5_norm_eq_one k
    · rintro ⟨u₁ | k₁, hv₁⟩ ⟨u₂ | k₂, hv₂⟩ hadj
      · cases u₁; simp at hv₁
      · cases u₁; simp at hv₁
      · cases u₂; simp at hv₂
      · rw [show (-1 : ℝ) / (9 / 4 - 1) = -4 / 5 by norm_num]
        simpa [x] using vecC5_inner_le_of_adj (by simpa using hadj)
  · let y : ↥(W5Graph.neighborSet (.inr k)) → EuclideanSpace ℝ (Fin 1) := fun v ↦
      match v.1 with | .inl _ => WithLp.toLp 2 ![1] | .inr _ => WithLp.toLp 2 ![-1]
    have hy_le : (localInducedGraph W5Graph (.inr k)).vectorChromaticNumber ≤ 2 := by
      refine SimpleGraph.vectorChromaticNumber_le_of_isVectorColoring (x := y) le_rfl
        (SimpleGraph.isVectorColoring_iff.mpr ⟨?_, ?_⟩)
      · intro v
        have hsq : inner ℝ (y v) (y v) = 1 := by
          rcases v with ⟨_ | _, _⟩ <;> (rw [PiLp.inner_apply]; simp [y])
        have hnorm : ‖y v‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq (y v)).symm.trans hsq
        nlinarith [norm_nonneg (y v), hnorm]
      · rintro ⟨u₁ | m₁, hv₁⟩ ⟨u₂ | m₂, hv₂⟩ hadj
        · cases u₁; cases u₂; simp at hadj
        · rw [PiLp.inner_apply]; simp [y]; norm_num
        · rw [PiLp.inner_apply]; simp [y]; norm_num
        · exact False.elim (cycle5_triangle_free (by simpa using hv₁) (by simpa using hv₂)
            (by simpa using hadj))
    linarith

private noncomputable def umbrellaT : ℝ := Real.sqrt (Real.sqrt 5)⁻¹

private noncomputable def umbrellaS : ℝ := Real.sqrt (1 - (Real.sqrt 5)⁻¹)

private lemma umbrellaT_pos : 0 < umbrellaT :=
  Real.sqrt_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))

private lemma umbrellaT_sq : umbrellaT ^ 2 = (Real.sqrt 5)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg 5))

private lemma umbrellaS_sq : umbrellaS ^ 2 = 1 - (Real.sqrt 5)⁻¹ := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
  exact Real.sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1))

private noncomputable def lovaszRepW5 : Unit ⊕ Fin 5 → EuclideanSpace ℝ (Fin 3)
  | .inl () => WithLp.toLp 2 ![0, 0, 1]
  | .inr k => WithLp.toLp 2
      ![umbrellaS * Real.cos (2 * Real.pi * (k : ℝ) / 5),
        umbrellaS * Real.sin (2 * Real.pi * (k : ℝ) / 5), umbrellaT]

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_five]
  ring

private lemma cos_two_pi_nat_div_five (n : ℕ) (hn : n ≤ 4) :
    Real.cos (2 * Real.pi * (n : ℝ) / 5) =
      if n = 0 then 1 else if n = 1 ∨ n = 4 then (Real.sqrt 5 - 1) / 4
      else -(1 + Real.sqrt 5) / 4 := by
  interval_cases n
  · simp
  · simp only [one_ne_zero, ↓reduceIte, true_or]
    rw [Nat.cast_one, mul_one, cos_two_pi_div_five]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self]
    push_cast
    rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self]
    push_cast
    rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, cos_four_pi_div_five]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_true]
    push_cast
    rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, cos_two_pi_div_five]

private lemma lovaszRepW5_inner_inr (j k : Fin 5) :
    inner ℝ (lovaszRepW5 (.inr j)) (lovaszRepW5 (.inr k)) =
      if j = k then 1 else if (SimpleGraph.cycleGraph 5).Adj j k then (Real.sqrt 5 - 1) / 2
      else 0 := by
  have hinner : inner ℝ (lovaszRepW5 (.inr j)) (lovaszRepW5 (.inr k)) =
      umbrellaS ^ 2 * Real.cos (2 * Real.pi * ((j.val : ℤ) - k.val : ℤ) / 5) +
        umbrellaT ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [lovaszRepW5, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    have harg : 2 * Real.pi * (j : ℝ) / 5 - 2 * Real.pi * (k : ℝ) / 5 =
        2 * Real.pi * (((j.val : ℤ) - k.val : ℤ) : ℝ) / 5 := by push_cast; ring
    have htrig :
        umbrellaS * Real.cos (2 * Real.pi * (k : ℝ) / 5) *
          (umbrellaS * Real.cos (2 * Real.pi * (j : ℝ) / 5)) +
        umbrellaS * Real.sin (2 * Real.pi * (k : ℝ) / 5) *
          (umbrellaS * Real.sin (2 * Real.pi * (j : ℝ) / 5)) =
        umbrellaS ^ 2 * Real.cos (2 * Real.pi * (((j.val : ℤ) - k.val : ℤ) : ℝ) / 5) := by
      rw [← harg, Real.cos_sub]; ring
    linarith [htrig]
  let n : ℕ := ((j.val : ℤ) - k.val).natAbs
  have hn : n ≤ 4 := by dsimp [n]; omega
  have hcos : Real.cos (2 * Real.pi * ((j.val : ℤ) - k.val : ℤ) / 5) =
      Real.cos (2 * Real.pi * (n : ℝ) / 5) := by
    rcases Int.natAbs_eq ((j.val : ℤ) - k.val) with h | h <;> rw [h]
    · rfl
    · rw [show 2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ) / 5 = -(2 * Real.pi * (n : ℝ) / 5) by
        push_cast; ring, Real.cos_neg]
  rw [hinner, hcos, cos_two_pi_nat_div_five n hn]
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hzero_eq : (n = 0) ↔ j = k := by dsimp [n]; fin_cases j <;> fin_cases k <;> decide
  have hadj_eq : (n = 1 ∨ n = 4) ↔ (SimpleGraph.cycleGraph 5).Adj j k := by
    dsimp [n]; rw [SimpleGraph.cycleGraph_adj]; fin_cases j <;> fin_cases k <;> decide
  simp only [hzero_eq, hadj_eq]
  split_ifs
  · rw [mul_one, umbrellaS_sq, umbrellaT_sq]; ring
  · rw [umbrellaS_sq, umbrellaT_sq]; field_simp; nlinarith [h5sq]
  · rw [umbrellaS_sq, umbrellaT_sq]; field_simp; nlinarith [h5sq]

private lemma lovaszRepW5_isTwoDistanceRep : IsTwoDistanceRep W5Graph lovaszRepW5 := by
  refine isTwoDistanceRep_iff.mpr ⟨?_, ?_, ?_⟩
  · rintro (⟨⟩ | k)
    · have hsq : inner ℝ (lovaszRepW5 (.inl ())) (lovaszRepW5 (.inl ())) = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [lovaszRepW5]
      have hnorm : ‖lovaszRepW5 (.inl ())‖ ^ 2 = 1 :=
        (real_inner_self_eq_norm_sq _).symm.trans hsq
      nlinarith [norm_nonneg (lovaszRepW5 (.inl ())), hnorm]
    · have hsq : inner ℝ (lovaszRepW5 (.inr k)) (lovaszRepW5 (.inr k)) = 1 := by
        simpa using lovaszRepW5_inner_inr k k
      have hnorm : ‖lovaszRepW5 (.inr k)‖ ^ 2 = 1 :=
        (real_inner_self_eq_norm_sq _).symm.trans hsq
      nlinarith [norm_nonneg (lovaszRepW5 (.inr k)), hnorm]
  · rintro (⟨⟩ | k₁) (⟨⟩ | k₂) hij <;>
      rcases SimpleGraph.edist_eq_two_iff.mp hij with ⟨hne, hnadj, _⟩
    · exact absurd rfl hne
    · exact absurd (SimpleGraph.join_adj_inl_inr () k₂) hnadj
    · exact absurd (SimpleGraph.join_adj_inr_inl k₁ ()) hnadj
    · have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg Sum.inr h)
      have hk_nadj : ¬ (SimpleGraph.cycleGraph 5).Adj k₁ k₂ := fun h ↦
        hnadj (SimpleGraph.join_adj_inr.mpr h)
      rw [lovaszRepW5_inner_inr]; simp [hk_ne, hk_nadj]
  · rintro (⟨⟩ | k₁) (⟨⟩ | k₂)
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [lovaszRepW5]
    · have h : inner ℝ (lovaszRepW5 (.inl ())) (lovaszRepW5 (.inr k₂)) = umbrellaT := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [lovaszRepW5]
      rw [h]; exact umbrellaT_pos.le
    · have h : inner ℝ (lovaszRepW5 (.inr k₁)) (lovaszRepW5 (.inl ())) = umbrellaT := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [lovaszRepW5]
      rw [h]; exact umbrellaT_pos.le
    · rw [lovaszRepW5_inner_inr]
      have h5 : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      split_ifs <;> linarith

private lemma cliqueEdgeSubgraph_three_W5Graph :
    cliqueEdgeSubgraph 3 W5Graph = W5Graph := by
  refine le_antisymm (cliqueEdgeSubgraph_le 3 W5Graph) fun u v huv ↦ ?_
  rw [cliqueEdgeSubgraph_adj_iff]
  refine ⟨W5Graph.ne_of_adj huv, ?_⟩
  rcases u with ⟨⟩ | k₁ <;> rcases v with ⟨⟩ | k₂
  · exact absurd huv W5Graph.irrefl
  · exact ⟨{.inl (), .inr k₂, .inr (k₂ + 1)},
      isNClique_W5Graph (by rw [SimpleGraph.cycleGraph_adj]; right; simp),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · exact ⟨{.inl (), .inr k₁, .inr (k₁ + 1)},
      isNClique_W5Graph (by rw [SimpleGraph.cycleGraph_adj]; right; simp),
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩
  · exact ⟨{.inl (), .inr k₁, .inr k₂}, isNClique_W5Graph (SimpleGraph.join_adj_inr.mp huv),
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

private lemma W5Graph_connected : W5Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : Unit ⊕ Fin 5, W5Graph.Reachable (.inl ()) x := by
    rintro (⟨⟩ | k)
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.join_adj_inl_inr () k).reachable
  exact (hreach u).symm.trans (hreach v)

private lemma W5Graph_adjSpectralRadius_eq (d : DecidableRel W5Graph.Adj) :
    @SimpleGraph.adjSpectralRadius (Unit ⊕ Fin 5) _ W5Graph d = 1 + Real.sqrt 6 := by
  let _ : DecidableRel W5Graph.Adj := d
  let w : Unit ⊕ Fin 5 → ℝ := fun | .inl () => Real.sqrt 6 - 1 | .inr _ => 1
  have hw_nn : ∀ i, 0 ≤ w i := by
    rintro (⟨⟩ | _)
    · have h1 : (1 : ℝ) ≤ Real.sqrt 6 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · exact zero_le_one
  have hw_ne : w ≠ 0 := fun h ↦ by have := congrFun h (.inr 0); simp [w] at this
  have heig : W5Graph.adjMatrix ℝ *ᵥ w = (1 + Real.sqrt 6) • w := by
    ext (⟨⟩ | k)
    · rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hnbr : W5Graph.neighborFinset (.inl ()) = Finset.univ.image Sum.inr := by
        ext (⟨⟩ | k) <;> simp [SimpleGraph.mem_neighborFinset]
      rw [hnbr, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      have hsum : (∑ _k : Fin 5, w (.inr _k)) = 5 := by simp [w]
      rw [hsum]; simp only [w]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    · rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hnbr : W5Graph.neighborFinset (.inr k) = {.inl (), .inr (k - 1), .inr (k + 1)} := by
        ext (⟨⟩ | m)
        · simp [SimpleGraph.mem_neighborFinset]
        · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.join_adj_inr,
            SimpleGraph.cycleGraph_adj, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
            reduceCtorEq, false_or]
          fin_cases k <;> fin_cases m <;> decide
      have h12 : (Sum.inl () : Unit ⊕ Fin 5) ∉ ({.inr (k - 1), .inr (k + 1)} : Finset _) := by
        simp
      have h23 : (Sum.inr (k - 1) : Unit ⊕ Fin 5) ≠ .inr (k + 1) := fun h ↦ by
        have heq := Sum.inr.inj h; revert heq; fin_cases k <;> decide
      rw [hnbr, Finset.sum_insert h12, Finset.sum_pair h23]; simp [w]; ring
  exact (W5Graph_connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hw_nn hw_ne heig).symm

private lemma isNClique_three_iff_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {i j l : V} : G.IsNClique 3 ({i, j, l} : Finset V) ↔ G.Adj i j ∧ G.Adj i l ∧ G.Adj j l := by
  constructor
  · intro hclq
    have hij : i ≠ j := fun h ↦ by
      subst h; have h3 := hclq.card_eq; rw [Finset.insert_idem] at h3
      have hle : #({i, l} : Finset V) ≤ 2 := (Finset.card_insert_le _ _).trans (by simp); omega
    have hil : i ≠ l := fun h ↦ by
      subst h; have h3 := hclq.card_eq
      have hsub : ({i, j, i} : Finset V) = {i, j} := by ext v; simp [or_comm]
      have hle : #({i, j} : Finset V) ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [hsub] at h3; omega
    have hjl : j ≠ l := fun h ↦ by
      subst h; have h3 := hclq.card_eq
      have hsub : ({i, j, j} : Finset V) = {i, j} := by ext v; simp
      have hle : #({i, j} : Finset V) ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [hsub] at h3; omega
    exact ⟨hclq.isClique (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hij,
      hclq.isClique (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hil,
      hclq.isClique (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hjl⟩
  · rintro ⟨h1, h2, h3⟩; exact SimpleGraph.is3Clique_iff.mpr ⟨i, j, l, h1, h2, h3, rfl⟩

private lemma W5Graph_muF_gt : 1 + Real.sqrt 6 < muF W5Graph lovaszRepW5 := by
  rw [muF_def]
  let A := weightedThreeCliqueTensor W5Graph lovaszRepW5
  let x : Unit ⊕ Fin 5 → ℝ := fun | .inl () => 4 / 3 | .inr _ => 1
  have hx_nn : x ∈ Hypermatrix.nonnegOrthant (Unit ⊕ Fin 5) := fun i ↦ by cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := fun h ↦ by have := congrFun h (.inl ()); norm_num [x] at this
  have hle_mu := Hypermatrix.collatzMinRatio_le_spectralRadius (by decide : 2 ≤ 3)
    (isNonneg_weightedThreeCliqueTensor lovaszRepW5_isTwoDistanceRep) hx_nn hx_ne
  obtain ⟨i₀, _, hi₀⟩ := Hypermatrix.exists_mem_eq_collatzMinRatio_of_pos A (x := x)
    ⟨.inl (), by norm_num [x]⟩
  rw [hi₀] at hle_mu
  suffices hstrict : ∀ i : Unit ⊕ Fin 5, 1 + Real.sqrt 6 < Hypermatrix.contract A x i / x i ^ 2 by
    exact (hstrict i₀).trans_le (by simpa using hle_mu)
  have hcontract_eq : ∀ i : Unit ⊕ Fin 5,
      Hypermatrix.contract A x i =
        ∑ j : Unit ⊕ Fin 5, ∑ l : Unit ⊕ Fin 5,
          if W5Graph.Adj i j ∧ W5Graph.Adj i l ∧ W5Graph.Adj j l then
            inner ℝ (lovaszRepW5 j) (lovaszRepW5 l) * (x j * x l) else 0 := fun i ↦ by
    let eProd : (Fin 2 → Unit ⊕ Fin 5) ≃ (Unit ⊕ Fin 5) × (Unit ⊕ Fin 5) :=
      { toFun := fun g ↦ (g 0, g 1), invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun g ↦ by ext k; fin_cases k <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    rw [Hypermatrix.contract_def]
    calc ∑ g : Fin 2 → Unit ⊕ Fin 5, A (Fin.cons i g) * ∏ a : Fin 2, x (g a)
        = ∑ g : Fin 2 → Unit ⊕ Fin 5,
            if W5Graph.Adj i (g 0) ∧ W5Graph.Adj i (g 1) ∧ W5Graph.Adj (g 0) (g 1) then
              inner ℝ (lovaszRepW5 (g 0)) (lovaszRepW5 (g 1)) * (x (g 0) * x (g 1)) else 0 := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          dsimp only [A]; rw [weightedThreeCliqueTensor_apply]
          have h0 : (Fin.cons i g : Fin 3 → Unit ⊕ Fin 5) 0 = i := rfl
          have h1 : (Fin.cons i g : Fin 3 → Unit ⊕ Fin 5) 1 = g 0 := rfl
          have h2 : (Fin.cons i g : Fin 3 → Unit ⊕ Fin 5) 2 = g 1 := rfl
          rw [h0, h1, h2, Fin.prod_univ_two, ite_mul, zero_mul]
          simp only [isNClique_three_iff_adj]
      _ = ∑ p : (Unit ⊕ Fin 5) × (Unit ⊕ Fin 5),
            if W5Graph.Adj i p.1 ∧ W5Graph.Adj i p.2 ∧ W5Graph.Adj p.1 p.2 then
              inner ℝ (lovaszRepW5 p.1) (lovaszRepW5 p.2) * (x p.1 * x p.2) else 0 :=
          Fintype.sum_equiv eProd _ _ fun _ ↦ rfl
      _ = _ := Fintype.sum_prod_type _
  rintro (⟨⟩ | k)
  · have hsum : Hypermatrix.contract A x (.inl ()) = 5 * (Real.sqrt 5 - 1) := by
      rw [hcontract_eq]
      have hterm : ∀ j l : Unit ⊕ Fin 5,
          (if W5Graph.Adj (.inl ()) j ∧ W5Graph.Adj (.inl ()) l ∧ W5Graph.Adj j l then
            inner ℝ (lovaszRepW5 j) (lovaszRepW5 l) * (x j * x l) else 0) =
          (if W5Graph.Adj (.inl ()) j ∧ W5Graph.Adj (.inl ()) l ∧ W5Graph.Adj j l then
            (1 : ℝ) else 0) * ((Real.sqrt 5 - 1) / 2) := fun j l ↦ by
        split_ifs with h
        · rcases j with ⟨⟩ | a
          · exact absurd h.1 W5Graph.irrefl
          · rcases l with ⟨⟩ | b
            · exact absurd h.2.1 W5Graph.irrefl
            · have hab : (SimpleGraph.cycleGraph 5).Adj a b := SimpleGraph.join_adj_inr.mp h.2.2
              rw [lovaszRepW5_inner_inr]; simp [x, (SimpleGraph.cycleGraph 5).ne_of_adj hab, hab]
        · ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hcnt : (∑ j : Unit ⊕ Fin 5, ∑ l : Unit ⊕ Fin 5,
          if W5Graph.Adj (.inl ()) j ∧ W5Graph.Adj (.inl ()) l ∧ W5Graph.Adj j l then
            (1 : ℝ) else 0) = 10 := by
        simp only [Fintype.sum_sum_type, SimpleGraph.join_adj_inl_inr, W5Graph.irrefl, false_and,
          and_false, ↓reduceIte, Finset.sum_const_zero, zero_add, SimpleGraph.join_adj_inr,
          true_and]
        have h10 : (∑ a : Fin 5, ∑ b : Fin 5,
            if (SimpleGraph.cycleGraph 5).Adj a b then (1 : ℕ) else 0) = 10 := by
          simp_rw [cycle5_degree_eq_two]; decide
        exact_mod_cast h10
      rw [hcnt]; ring
    have h6_upper : Real.sqrt 6 < 49 / 20 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h5_lower : (223 / 100 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hden : x (.inl ()) ^ 2 = 16 / 9 := by norm_num [x]
    rw [hsum, hden]; linarith
  · have hsum : Hypermatrix.contract A x (.inr k) = 16 / 3 * umbrellaT := by
      rw [hcontract_eq]
      have hterm : ∀ j l : Unit ⊕ Fin 5,
          (if W5Graph.Adj (.inr k) j ∧ W5Graph.Adj (.inr k) l ∧ W5Graph.Adj j l then
            inner ℝ (lovaszRepW5 j) (lovaszRepW5 l) * (x j * x l) else 0) =
          (if W5Graph.Adj (.inr k) j ∧ W5Graph.Adj (.inr k) l ∧ W5Graph.Adj j l then
            (1 : ℝ) else 0) * (4 / 3 * umbrellaT) := fun j l ↦ by
        split_ifs with h
        · rcases j with ⟨⟩ | a
          · rcases l with ⟨⟩ | m
            · exact absurd h.2.2 W5Graph.irrefl
            · have hv : inner ℝ (lovaszRepW5 (.inl ())) (lovaszRepW5 (.inr m)) = umbrellaT := by
                rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [lovaszRepW5]
              rw [hv]; norm_num [x]; ring
          · rcases l with ⟨⟩ | b
            · have hv : inner ℝ (lovaszRepW5 (.inr a)) (lovaszRepW5 (.inl ())) = umbrellaT := by
                rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [lovaszRepW5]
              rw [hv]; norm_num [x]; ring
            · exact False.elim (cycle5_triangle_free (SimpleGraph.join_adj_inr.mp h.1)
                (SimpleGraph.join_adj_inr.mp h.2.1) (SimpleGraph.join_adj_inr.mp h.2.2))
        · ring
      simp_rw [hterm, ← Finset.sum_mul]
      have htri_false : ∀ a b : Fin 5,
          ¬ ((SimpleGraph.cycleGraph 5).Adj k a ∧ (SimpleGraph.cycleGraph 5).Adj k b ∧
            (SimpleGraph.cycleGraph 5).Adj a b) := fun a b h ↦
        cycle5_triangle_free h.1 h.2.1 h.2.2
      have hcnt : (∑ j : Unit ⊕ Fin 5, ∑ l : Unit ⊕ Fin 5,
          if W5Graph.Adj (.inr k) j ∧ W5Graph.Adj (.inr k) l ∧ W5Graph.Adj j l then
            (1 : ℝ) else 0) = 4 := by
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, W5Graph.irrefl, and_false,
          ↓reduceIte, SimpleGraph.join_adj_inr_inl, SimpleGraph.join_adj_inl_inr,
          SimpleGraph.join_adj_inr, true_and, and_true, htri_false, Finset.sum_const_zero,
          zero_add, add_zero]
        have h2 : (∑ a : Fin 5,
            if (SimpleGraph.cycleGraph 5).Adj k a then (1 : ℝ) else 0) = 2 := by
          exact_mod_cast cycle5_degree_eq_two k
        linarith
      rw [hcnt]; ring
    have hden : x (.inr k) ^ 2 = 1 := by norm_num [x]
    have h6_upper : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h5_upper : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hT_sq_gt : (4 / 9 : ℝ) < umbrellaT ^ 2 := by
      rw [umbrellaT_sq]
      exact (lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    have hratio_gt : (7 / 2 : ℝ) < 16 / 3 * umbrellaT := by
      have hsq : (7 / 2 : ℝ) ^ 2 < (16 / 3 * umbrellaT) ^ 2 := by nlinarith [hT_sq_gt]
      nlinarith [umbrellaT_pos]
    rw [hsum, hden, div_one]; linarith

/-- **Counterexample to Theorem 5.1 literal ceiling bound (`arXiv:2512.00896v1`, `.tex:422`)**:
the wheel graph $W_5$ with the Lovász umbrella $2$-distance representation satisfies
$\phi(W_5) \le 13/4 < 4 \le 2 + \lceil \mu_f(W_5) / \rho_2(W_5) \rceil$. -/
theorem theorem5_1_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      ¬ G.CliqueFree 3 ∧
      ∃ (d : ℕ) (f : V → EuclideanSpace ℝ (Fin d)),
        IsTwoDistanceRep G f ∧
        let _ := Classical.decRel (cliqueEdgeSubgraph 3 G).Adj
        localVectorChromaticNumber G <
          2 + (Nat.ceil (muF G f / (cliqueEdgeSubgraph 3 G).adjSpectralRadius) : ℝ) := by
  refine ⟨Unit ⊕ Fin 5, inferInstance, inferInstance, W5Graph,
    W5Graph_not_cliqueFree_three, 3, lovaszRepW5, lovaszRepW5_isTwoDistanceRep, ?_⟩
  let d := Classical.decRel (cliqueEdgeSubgraph 3 W5Graph).Adj
  have hphi := W5Graph_localVectorChromaticNumber_le
  have hsub := cliqueEdgeSubgraph_three_W5Graph
  have hρ_eq : @SimpleGraph.adjSpectralRadius (Unit ⊕ Fin 5) _
      (cliqueEdgeSubgraph 3 W5Graph) d = 1 + Real.sqrt 6 := by
    let dW : DecidableRel W5Graph.Adj := Classical.decRel W5Graph.Adj
    have hiso : cliqueEdgeSubgraph 3 W5Graph ≃g W5Graph :=
      { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ by rw [hsub]; rfl }
    rw [@SimpleGraph.Iso.adjSpectralRadius_eq _ _ _ _ _ _ d dW hiso]
    exact W5Graph_adjSpectralRadius_eq dW
  have hρ_pos : 0 < @SimpleGraph.adjSpectralRadius (Unit ⊕ Fin 5) _
      (cliqueEdgeSubgraph 3 W5Graph) d := by rw [hρ_eq]; linarith [Real.sqrt_nonneg 6]
  have hratio_gt : 1 < muF W5Graph lovaszRepW5 /
      @SimpleGraph.adjSpectralRadius (Unit ⊕ Fin 5) _ (cliqueEdgeSubgraph 3 W5Graph) d := by
    rw [one_lt_div hρ_pos, hρ_eq]; exact W5Graph_muF_gt
  have hceil : (2 : ℝ) ≤ (Nat.ceil (muF W5Graph lovaszRepW5 /
      @SimpleGraph.adjSpectralRadius (Unit ⊕ Fin 5) _
        (cliqueEdgeSubgraph 3 W5Graph) d) : ℝ) := by
    exact_mod_cast Nat.lt_ceil.mpr (by exact_mod_cast hratio_gt)
  linarith

/-! ### Joint non-vacuity witness for standing hypotheses -/

/-- **Joint standing-hypothesis non-vacuity witness**: `⊤ : SimpleGraph (Fin 4)` ($K_4$),
`TauCeti.UniformHypergraph.complete 3 (Fin 4)` ($K_4^{(3)}$), `Set.univ`,
`TauCeti.UniformHypergraph.complete 2 (Fin 3)` ($K_3$), and the constant unit representation in
`EuclideanSpace ℝ (Fin 1)` jointly satisfy all standing hypotheses of the paper and its repaired
theorems under standard Lean axioms. -/
theorem standing_hypotheses_nonvacuity :
    ∃ (V W : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (_ : DecidableEq W) (G : SimpleGraph V) (H : TauCeti.UniformHypergraph 3 V)
      (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph 2 (Fin m)))
      (F : TauCeti.UniformHypergraph 2 W) (d : ℕ)
      (f : V → EuclideanSpace ℝ (Fin d)),
      ¬ G.CliqueFree 3 ∧
      IsTwoDistanceRep G f ∧
      0 < @SimpleGraph.adjSpectralRadius V _ (cliqueEdgeSubgraph 3 G)
        (Classical.decRel (cliqueEdgeSubgraph 3 G).Adj) ∧
      H.edges.Nonempty ∧
      0 < @SimpleGraph.adjSpectralRadius V _ H.primalGraph
        (Classical.decRel H.primalGraph.Adj) ∧
      IsClosedUnderIsolatedVertex 2 ℋ ∧
      (∀ i : V,
        ⟨#(H.primalGraph.neighborFinset i),
          (linkHypergraph H i).mapEquiv
            (Fintype.equivFinOfCardEq (Fintype.card_coe _))⟩ ∈ ℋ) ∧
      (∀ w : W, ∃ e ∈ F.edges, w ∈ e) ∧
      F.edges.Nonempty := by
  let G : SimpleGraph (Fin 4) := ⊤
  let H : TauCeti.UniformHypergraph 3 (Fin 4) := TauCeti.UniformHypergraph.complete 3 (Fin 4)
  let ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph 2 (Fin m)) := Set.univ
  let F : TauCeti.UniformHypergraph 2 (Fin 3) := TauCeti.UniformHypergraph.complete 2 (Fin 3)
  let f : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  refine ⟨Fin 4, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    G, H, ℋ, F, 1, f, ?_⟩
  have hclq : ¬ G.CliqueFree 3 := fun hfree ↦
    hfree {0, 1, 2} ⟨fun _ _ _ _ hab ↦ hab, by decide⟩
  have hf : IsTwoDistanceRep G f := by
    refine isTwoDistanceRep_iff.mpr ⟨?_, ?_, ?_⟩
    · intro i
      have hsq : inner ℝ (f i) (f i) = 1 := by rw [PiLp.inner_apply]; simp [f]
      have hnorm : ‖f i‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq (f i)).symm.trans hsq
      nlinarith [norm_nonneg (f i), hnorm]
    · intro i j hij
      rcases SimpleGraph.edist_eq_two_iff.mp hij with ⟨hne, hnadj, _⟩
      exact absurd hne hnadj
    · intro i j; rw [PiLp.inner_apply]; simp [f]
  have hsub : cliqueEdgeSubgraph 3 G = G := by
    ext u v
    refine ⟨fun huv ↦ cliqueEdgeSubgraph_le 3 G huv, fun huv ↦ ?_⟩
    rw [cliqueEdgeSubgraph_adj_iff]
    refine ⟨huv, ?_⟩
    obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v
      all_goals first
        | exact ⟨2, by decide, by decide⟩ | exact ⟨3, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
    refine ⟨{u, v, w}, ⟨fun _ _ _ _ hab ↦ hab, ?_⟩,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj huv, hwu.symm]),
      Finset.card_pair hwv.symm]
  have hρG : 0 < @SimpleGraph.adjSpectralRadius (Fin 4) _ (cliqueEdgeSubgraph 3 G)
      (Classical.decRel (cliqueEdgeSubgraph 3 G).Adj) := by
    let d1 := Classical.decRel (cliqueEdgeSubgraph 3 G).Adj
    let d2 : DecidableRel G.Adj := inferInstance
    have hiso : cliqueEdgeSubgraph 3 G ≃g G :=
      { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ by rw [hsub]; rfl }
    rw [@SimpleGraph.Iso.adjSpectralRadius_eq _ _ _ _ _ _ d1 d2 hiso,
      SimpleGraph.adjSpectralRadius_top]
    norm_num
  have hHne : H.edges.Nonempty :=
    ⟨{0, 1, 2}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide⟩
  have hρH : 0 < @SimpleGraph.adjSpectralRadius (Fin 4) _ H.primalGraph
      (Classical.decRel H.primalGraph.Adj) :=
    @primalGraph_adjSpectralRadius_pos_of_edges_nonempty 3 (Fin 4) _ H
      (Classical.decRel H.primalGraph.Adj) (by decide) hHne
  have hclosed : IsClosedUnderIsolatedVertex 2 ℋ :=
    isClosedUnderIsolatedVertex_iff.mpr ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩
  have hmem : ∀ i : Fin 4,
      ⟨#(H.primalGraph.neighborFinset i),
        (linkHypergraph H i).mapEquiv
          (Fintype.equivFinOfCardEq (Fintype.card_coe _))⟩ ∈ ℋ := fun _ ↦ trivial
  have hFnoiso : ∀ w : Fin 3, ∃ e ∈ F.edges, w ∈ e := fun w ↦ by
    fin_cases w
    · exact ⟨{0, 1}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide, by decide⟩
    · exact ⟨{0, 1}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide, by decide⟩
    · exact ⟨{0, 2}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide, by decide⟩
  have hFne : F.edges.Nonempty :=
    ⟨{0, 1}, by rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide⟩
  exact ⟨hclq, hf, hρG, hHne, hρH, hclosed, hmem, hFnoiso, hFne⟩

end Papers.arxiv_2512_00896

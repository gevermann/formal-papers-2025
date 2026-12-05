module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_10230.Defs
public import Papers.arxiv_2511_10230.BfsModel
public import Papers.arxiv_2511_10230.UniformLayering
public import Papers.arxiv_2511_10230.ParallelParts
public import Papers.arxiv_2511_10230.BfsDiscovery

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connected-Component Discovery via `RandomBoundedBFS`

Formalizes Section 4.3, Lemma 4.15 (`\label{lem:proba_parts2}`, `4-td-algorithm.tex:405-425`) of
Humeau, Kanté, Mock, Picavet, and Vigny, *"Testing $H$-freeness on sparse graphs, the case of
bounded expansion"* (`arXiv:2511.10230v1`), building on `ParallelParts.lean` and `BfsDiscovery.lean`
to simulate Algorithm 2 inside a single call to `RandomBoundedBFS` of breadth `H.maxDegree` and
depth `t ≥ |C|`.

## Main declarations

* `Papers.arxiv_2511_10230.componentDiscoveryProb`: explicit positive constant probability lower
  bound `(1 / H.maxDegree ^ H.maxDegree) ^ (∑ r < t, H.maxDegree ^ r)`.
* `Papers.arxiv_2511_10230.bfsStateProb_component_discovery_ge`: connected-component discovery
  and reconstruction inside `RandomBoundedBFS` of depth `t ≥ Fintype.card C.supp`.

## Source correspondence

* Lemma 4.15 (`\label{lem:proba_parts2}`, `4-td-algorithm.tex:405-425`) ↔
  `componentDiscoveryProb`, `bfsStateProb_component_discovery_ge`.

## Formalization Notes

* **Strict vs. weak component depth in Lemma 4.15 vs. Theorem 4.16 (`4-td-algorithm.tex:413` vs.
  `446`)**: Lemma 4.15 literally states `t > |C|`, whereas Theorem 4.16 invokes it at `t = |H|`,
  which equals `|C|` when `H` is connected. `bfsStateProb_component_discovery_ge` establishes the
  bound for all `Fintype.card C.supp ≤ t`.
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

section ComponentDiscovery

/-- Explicit positive probability lower bound depending only on `H.maxDegree` and `t` for
reconstructing an entire connected component of `H` inside `RandomBoundedBFS` of depth `t` and
breadth `H.maxDegree` starting from an inner-vertex image. -/
noncomputable def componentDiscoveryProb (d t : ℕ) : ℝ :=
  (1 / ((d : ℝ) ^ d)) ^ (∑ r ∈ Finset.range t, d ^ r)
theorem componentDiscoveryProb_def (d t : ℕ) :
    componentDiscoveryProb d t = (1 / ((d : ℝ) ^ d)) ^ (∑ r ∈ Finset.range t, d ^ r) := by
  unfold componentDiscoveryProb; rfl
theorem componentDiscoveryProb_pos {d : ℕ} (hd : 0 < d) (t : ℕ) :
    0 < componentDiscoveryProb d t := by
  rw [componentDiscoveryProb_def]
  exact pow_pos (div_pos one_pos (pow_pos (Nat.cast_pos.mpr hd) d)) _
theorem componentDiscoveryProb_nonneg (d t : ℕ) : 0 ≤ componentDiscoveryProb d t := by
  rw [componentDiscoveryProb_def]; positivity

private theorem source_allParts_goodNeighborQueries_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {s : W} (hs : IsSource H s) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    (hd_pos : 0 < H.maxDegree) (good₀ : Finset (Fin H.maxDegree → Option V))
    (hgood : ∀ f ∈ Fintype.piFinset
        (fun _ : Fin H.maxDegree ↦ validNeighborQueries (copyUnionGraph ℋ) (h s)),
      (∀ P : ParallelPart H, AdjToPart H s P →
        ∃ h' ∈ ℋ, h' s = h s ∧ ∃ w ∈ P.verts, H.Adj s w ∧
          ∃ j : Fin H.maxDegree, f j = some (h' w)) → f ∈ good₀) :
    1 / ((H.maxDegree : ℝ) ^ H.maxDegree) ≤
      (good₀.card : ℝ) / ((validNeighborQueries (copyUnionGraph ℋ) (h s)).card : ℝ) ^
        H.maxDegree := by
  classical
  have _ : Finite (ParallelPart H) := Finite.of_surjective (parallelPartOf H) fun P ↦ by
    obtain ⟨u, hu⟩ := P.verts_nonempty
    exact ⟨⟨u, (ParallelPart.mem_verts.mp hu).1⟩, (ParallelPart.mem_verts.mp hu).2⟩
  let _ : Fintype (ParallelPart H) := Fintype.ofFinite (ParallelPart H)
  let d := H.maxDegree; let S₀ := validNeighborQueries (copyUnionGraph ℋ) (h s)
  let parts := (Finset.univ : Finset (ParallelPart H)).filter (fun P ↦ AdjToPart H s P)
  rcases parts.eq_empty_or_nonempty with hparts_emp | ⟨P₀, hP₀_mem⟩
  · have h1 := Finset.card_le_card fun f hf ↦ hgood f hf fun P hadj ↦ False.elim
      (Finset.notMem_empty P (hparts_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ P, hadj⟩))
    exact (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow d d hd_pos) (by positivity)).trans
      ((card_piFinset_div_pow (copyUnionGraph ℋ) (h s) d).symm.trans_le
        (div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)))
  · obtain ⟨w₀, _, hadjsw₀⟩ := adjToPart_iff_exists_mem_verts.mp (Finset.mem_filter.mp hP₀_mem).2
    have hk_pos : 0 < H.degree s := (H.degree_pos_iff_exists_adj s).mpr ⟨w₀, hadjsw₀⟩
    let M := (ℋ.filter (fun h' ↦ h' s = h s)).card
    have hM_pos : 0 < M := Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, rfl⟩⟩
    have hdegG : (copyUnionGraph ℋ).degree (h s) = M * H.degree s :=
      U.degree_copyUnionGraph_of_isSource hdisj hord hs hh
    have hdegG_pos : 0 < (copyUnionGraph ℋ).degree (h s) := hdegG ▸ Nat.mul_pos hM_pos hk_pos
    have hS₀def : S₀ = ((copyUnionGraph ℋ).neighborFinset (h s)).image Option.some :=
      validNeighborQueries_of_degree_pos hdegG_pos
    have hS₀card : S₀.card = M * H.degree s :=
      (card_validNeighborQueries_of_degree_pos hdegG_pos).trans hdegG
    have hex_rep : ∀ P : ParallelPart H, ∃ w : W, AdjToPart H s P → w ∈ P.verts ∧ H.Adj s w :=
      fun P ↦ by
        by_cases hP : AdjToPart H s P
        · obtain ⟨w, hw, hadj⟩ := adjToPart_iff_exists_mem_verts.mp hP
          exact ⟨w, fun _ ↦ ⟨hw, hadj⟩⟩
        · exact ⟨s, fun hP' ↦ False.elim (hP hP')⟩
    choose rep hrep using hex_rep; let T : Finset W := parts.image rep
    have hT_sub : T ⊆ H.neighborFinset s := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨P, hP, rfl⟩
      exact (H.mem_neighborFinset s (rep P)).mpr (hrep P (Finset.mem_filter.mp hP).2).2
    let m := T.card
    have hm_pos : 0 < m := Finset.card_pos.mpr ⟨rep P₀, Finset.mem_image_of_mem rep hP₀_mem⟩
    have hm_le_d : m ≤ d := (H.card_neighborFinset_eq_degree s ▸
      Finset.card_le_card hT_sub).trans (H.degree_le_maxDegree s)
    obtain ⟨col, hcol⟩ := let _ : Nonempty W := ⟨s⟩; U.uniformlyColored.exists_colorMap
    let g : Option V → W := fun o ↦ match o with | some v => col v | none => s
    have hfiber : ∀ y ∈ T, (S₀.filter (fun x ↦ g x = y)).card = M := fun y hy ↦ by
      have hy_nb : y ∈ H.neighborFinset s := hT_sub hy
      have hset : S₀.filter (fun x ↦ g x = y) = (((ℋ.filter (fun h' ↦ h' s = h s)) ×ˢ
          ({y} : Finset W)).image (fun p : SimpleGraph.Copy H G × W ↦ p.1 p.2)).image
            Option.some := by
        ext o; rcases o with _ | v
        · simp [hS₀def]
        · simp only [Finset.mem_filter, hS₀def, U.neighborFinset_copyUnionGraph_of_isSource hh,
            Finset.mem_image, Option.some.injEq, exists_eq_right, g, Finset.mem_product,
            Finset.mem_singleton]
          exact ⟨fun ⟨⟨⟨h', w⟩, ⟨hh'm, _⟩, heq⟩, hce⟩ ↦ by
              dsimp only at heq; subst heq; rw [hcol h' hh'm.1 w] at hce; subst hce
              exact ⟨(h', w), ⟨hh'm, rfl⟩, rfl⟩,
            fun ⟨⟨h', w⟩, ⟨hh'm, hwy⟩, heq⟩ ↦ by
              dsimp only at heq hwy; subst heq; subst hwy
              exact ⟨⟨(h', w), ⟨hh'm, hy_nb⟩, rfl⟩, hcol h' hh'm.1 w⟩⟩
      rw [hset, Finset.card_image_of_injective _ (Option.some_injective V),
        U.card_image_prod_source_neighbors hdisj hord hs h
          (Finset.singleton_subset_iff.mpr hy_nb), Finset.card_singleton, mul_one]
    let eT : Fin m ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let eFib : ∀ i : Fin m, Fin M ≃ S₀.filter (fun x ↦ g x = (eT i).1) := fun i ↦
      Classical.choice ⟨(Fintype.equivFinOfCardEq
        ((Fintype.card_coe _).trans (hfiber (eT i).1 (eT i).2))).symm⟩
    let idxOf : Fin d → Fin m := fun j ↦ if hj : (j : ℕ) < m then ⟨j, hj⟩ else ⟨0, hm_pos⟩
    let Ψ : (Fin d → Fin M) → (Fin d → Option V) := fun μ j ↦ (eFib (idxOf j) (μ j)).1
    have hM_le_good_nat : M ^ d ≤ good₀.card := by
      rw [← show (Finset.univ : Finset (Fin d → Fin M)).card = M ^ d by simp]
      refine Finset.card_le_card_of_injOn Ψ (fun μ _ ↦ Finset.mem_coe.mpr (hgood (Ψ μ)
        (Fintype.mem_piFinset.mpr fun j ↦ (Finset.mem_filter.mp (eFib (idxOf j) (μ j)).2).1)
        fun P hadjP ↦ ?_)) fun _ _ _ _ heq ↦ funext fun j ↦
          (eFib (idxOf j)).injective (Subtype.ext (congrFun heq j))
      let i : Fin m := eT.symm ⟨rep P, Finset.mem_image_of_mem rep
        (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hadjP⟩)⟩
      let j : Fin d := Fin.castLE hm_le_d i
      have hfjS : Ψ μ j ∈ S₀ := (Finset.mem_filter.mp (eFib (idxOf j) (μ j)).2).1
      have hgj : g (Ψ μ j) = rep P := by
        simpa [Ψ, idxOf, j, i, i.isLt] using (Finset.mem_filter.mp (eFib (idxOf j) (μ j)).2).2
      rw [hS₀def, Finset.mem_image] at hfjS; rcases hfjS with ⟨v, hv_nb, hfj_eq⟩
      rw [U.neighborFinset_copyUnionGraph_of_isSource hh, Finset.mem_image] at hv_nb
      rcases hv_nb with ⟨⟨h', w⟩, hhw, rfl⟩
      rw [Finset.mem_product, Finset.mem_filter, H.mem_neighborFinset] at hhw
      rw [← hfj_eq] at hgj; dsimp only [g] at hgj; rw [hcol h' hhw.1.1 w] at hgj; subst hgj
      exact ⟨h', hhw.1.1, hhw.1.2, rep P, (hrep P hadjP).1, (hrep P hadjP).2, j, hfj_eq.symm⟩
    calc 1 / ((d : ℝ) ^ d) ≤ 1 / ((H.degree s : ℝ) ^ d) := one_div_le_one_div_of_le
          (pow_pos (Nat.cast_pos.mpr hk_pos) d)
          (by exact_mod_cast Nat.pow_le_pow_left (H.degree_le_maxDegree s) d)
      _ = ((M : ℝ) ^ d) / (((M : ℝ) * (H.degree s : ℝ)) ^ d) := by
          rw [mul_pow, div_mul_eq_div_div, div_self (pow_pos (Nat.cast_pos.mpr hM_pos) d).ne']
      _ ≤ (good₀.card : ℝ) / ((S₀.card : ℝ) ^ d) := by
          rw [hS₀card, Nat.cast_mul]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hM_le_good_nat) (by positivity)

private def IsGoodVertexQuery [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} {ℋ : Finset (SimpleGraph.Copy H G)}
    [LinearOrder W] (v : V) (f : Fin H.maxDegree → Option V) : Prop :=
  (∀ h ∈ ℋ, ∀ u : W, IsInnerVertex H u → h u = v →
    ∀ w ∈ H.neighborFinset u, ∃ j : Fin H.maxDegree, f j = some (h w)) ∧
  (∀ h ∈ ℋ, ∀ s : W, IsSource H s → h s = v →
    ∀ P : ParallelPart H, AdjToPart H s P →
      ∃ h' ∈ ℋ, h' s = v ∧ ∃ w ∈ P.verts, H.Adj s w ∧ ∃ j : Fin H.maxDegree, f j = some (h' w))

private def IsGoodLayerQuery [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W]
    (st : BfsState V) (q : st.currentVertices → Fin H.maxDegree → Option V) : Prop :=
  q ∈ validLayerQueries (copyUnionGraph ℋ) st.currentVertices H.maxDegree ∧
    ∀ v : st.currentVertices, IsGoodVertexQuery (ℋ := ℋ) v.1 (q v)

private theorem goodLayerQueries_prob_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    (hd_pos : 0 < H.maxDegree) (st : BfsState V) {m : ℕ} (hcur_le : st.currentVertices.card ≤ m) :
    let d := H.maxDegree
    ∃ Q ⊆ validLayerQueries (copyUnionGraph ℋ) st.currentVertices d,
      (1 / ((d : ℝ) ^ d)) ^ m ≤
        (Q.card : ℝ) / ((validLayerQueries (copyUnionGraph ℋ) st.currentVertices d).card : ℝ) ∧
      ∀ q ∈ Q, IsGoodLayerQuery (ℋ := ℋ) st q := by
  classical
  intro d
  let good : st.currentVertices → Finset (Fin d → Option V) := fun v ↦
    (Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries (copyUnionGraph ℋ) v.1)).filter
      (fun f ↦ IsGoodVertexQuery (ℋ := ℋ) v.1 f)
  have hp : ∀ v : st.currentVertices, 1 / ((d : ℝ) ^ d) ≤ ((good v).card : ℝ) /
      ((validNeighborQueries (copyUnionGraph ℋ) v.1).card : ℝ) ^ d := by
    intro v; rcases em (∃ h ∈ ℋ, ∃ a : W, h a = v.1) with ⟨h, hh, a, hav⟩ | hex
    · by_cases ha : IsInnerVertex H a
      · have heq : good v = (Fintype.piFinset (fun _ : Fin d ↦
            validNeighborQueries (copyUnionGraph ℋ) (h a))).filter
              (fun f ↦ ∀ w ∈ H.neighborFinset a, ∃ j : Fin d, f j = some (h w)) := by
          dsimp only [good]; rw [hav]; ext f
          simp only [Finset.mem_filter, and_congr_right_iff]; intro _
          refine ⟨fun hf w hw ↦ hf.1 h hh a ha hav w hw, fun hf ↦
            ⟨fun h' hh' u _ huv w hw ↦ ?_, fun h' hh' s hs hsv ↦ ?_⟩⟩
          · have := isUniformlyColored_iff.mp U.uniformlyColored hh' hh (huv.trans hav.symm)
            subst this; rw [U.eq_of_isInnerVertex_of_apply_eq hdisj hord ha hh' hh
              (huv.trans hav.symm)]; exact hf w hw
          · have := isUniformlyColored_iff.mp U.uniformlyColored hh' hh (hsv.trans hav.symm)
            subst this; exact False.elim (hs.not_isInnerVertex ha)
        rw [heq, ← hav]; exact (one_div_pow_le_neighborhoodDiscoveryProb hd_pos).trans
          (innerVertex_goodNeighborQueries_ge U hdisj hord ha hh)
      · have hs : IsSource H a := by
          rwa [← not_isSource_iff_isInnerVertex, Classical.not_not] at ha
        rw [← hav]; refine source_allParts_goodNeighborQueries_ge U hdisj hord hs hh hd_pos _
          fun f hf hsrc ↦ Finset.mem_filter.mpr ⟨by simpa [hav] using hf,
            fun h' hh' u hu huv ↦ by
              have := isUniformlyColored_iff.mp U.uniformlyColored hh' hh (huv.trans hav.symm)
              subst this; exact False.elim (hs.not_isInnerVertex hu),
            fun h' hh' s' _ hs'v P hadj ↦ by
              have := isUniformlyColored_iff.mp U.uniformlyColored hh' hh (hs'v.trans hav.symm)
              subst this; obtain ⟨h'', hh'', h''eq, w, hwP, hadj', j, hj⟩ := hsrc P hadj
              exact ⟨h'', hh'', h''eq.trans hav, w, hwP, hadj', j, hj⟩⟩
    · have heq : good v = Fintype.piFinset (fun _ : Fin d ↦
          validNeighborQueries (copyUnionGraph ℋ) v.1) := by
        dsimp only [good]; ext f; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _
        exact ⟨fun h hh u _ huv ↦ False.elim (hex ⟨h, hh, u, huv⟩),
          fun h hh s _ hsv ↦ False.elim (hex ⟨h, hh, s, hsv⟩)⟩
      rw [heq, card_piFinset_div_pow]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow d d hd_pos) (by positivity)
  obtain ⟨hsub_pi, hprod_le⟩ := layerQueries_piFinset_prob_ge (copyUnionGraph ℋ)
    st.currentVertices d good (fun _ ↦ Finset.filter_subset _ _)
    (fun _ ↦ 1 / ((d : ℝ) ^ d)) (fun _ ↦ by positivity) hp
  have hpow_le : (1 / ((d : ℝ) ^ d)) ^ m ≤ (1 / ((d : ℝ) ^ d)) ^ st.currentVertices.card :=
    pow_le_pow_of_le_one (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow d d hd_pos) (by positivity)) hcur_le
  exact ⟨Fintype.piFinset good, hsub_pi, hpow_le.trans (by simpa using hprod_le),
    fun q hq ↦ ⟨hsub_pi hq, fun v ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq v)).2⟩⟩

private def IsGoodTrajectory [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W] (v₀ : V) (n : ℕ) (st : ℕ → BfsState V) :
    Prop :=
  st 0 = bfsInitState v₀ ∧ ∀ i < n, ∃ q : (st i).currentVertices → Fin H.maxDegree → Option V,
    IsGoodLayerQuery (ℋ := ℋ) (st i) q ∧ st (i + 1) = bfsNextState H.maxDegree (st i) q

private theorem card_currentVertices_goodTrajectory_le [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W] {v₀ : V} {n : ℕ} {st : ℕ → BfsState V}
    (htraj : IsGoodTrajectory (ℋ := ℋ) v₀ n st) {i : ℕ} (hi : i ≤ n) :
    (st i).currentVertices.card ≤ H.maxDegree ^ i := by
  induction i with
  | zero => rw [htraj.1, card_currentVertices_bfsInitState, pow_zero]
  | succ i ih =>
    obtain ⟨q, _, hnext⟩ := htraj.2 i hi; rw [hnext, pow_succ]
    exact (card_currentVertices_bfsNextState_le H.maxDegree (st i) q).trans
      (Nat.mul_le_mul_right H.maxDegree (ih (Nat.le_of_lt hi)))

private theorem goodLayerQuery_cast [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W] {s₁ s₂ : BfsState V} (h : s₁ = s₂)
    (q : s₁.currentVertices → Fin H.maxDegree → Option V) (hq : IsGoodLayerQuery (ℋ := ℋ) s₁ q) :
    ∃ q' : s₂.currentVertices → Fin H.maxDegree → Option V,
      IsGoodLayerQuery (ℋ := ℋ) s₂ q' ∧
        bfsNextState H.maxDegree s₂ q' = bfsNextState H.maxDegree s₁ q := by
  subst h; exact ⟨q, hq, rfl⟩

private theorem goodTrajectory_bfsStateProb_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    (hd_pos : 0 < H.maxDegree) (v₀ : V) (t : ℕ) (E : BfsState V → Prop)
    (hdet : ∀ st : ℕ → BfsState V, IsGoodTrajectory (ℋ := ℋ) v₀ t st → E (st t)) :
    ∀ (rem r : ℕ) (_ : r + rem = t) (stP : ℕ → BfsState V), IsGoodTrajectory (ℋ := ℋ) v₀ r stP →
      (1 / ((H.maxDegree : ℝ) ^ H.maxDegree)) ^ (∑ k ∈ Finset.range rem, H.maxDegree ^ (r + k)) ≤
        bfsStateProb (copyUnionGraph ℋ) rem H.maxDegree (stP r) E := by
  classical
  intro rem; induction rem with
  | zero =>
    intro r hsum stP htraj; rw [Nat.add_zero] at hsum; subst hsum
    rw [Finset.range_zero, Finset.sum_empty, pow_zero, bfsStateProb_zero,
      ite_eq_left_iff.mpr fun hneg ↦ False.elim (hneg (hdet stP htraj))]
  | succ rem ih =>
    intro r hsum stP htraj; let d := H.maxDegree
    obtain ⟨Q, hQsub, hQprob, hQgood⟩ := goodLayerQueries_prob_ge U hdisj hord hd_pos (stP r)
      (card_currentVertices_goodTrajectory_le htraj le_rfl)
    have hmul := le_bfsStateProb_succ_of_subset (copyUnionGraph ℋ) rem d (stP r) E Q hQsub
      (p := (1 / ((d : ℝ) ^ d)) ^ (∑ k ∈ Finset.range rem, d ^ (r + 1 + k))) fun q hq ↦ by
        let stP' : ℕ → BfsState V := fun k ↦ if k = r + 1 then bfsNextState d (stP r) q else stP k
        have hr0 : stP' r = stP r := by simp [stP']
        have hr1 : stP' (r + 1) = bfsNextState d (stP r) q := by simp [stP']
        have htraj' : IsGoodTrajectory (ℋ := ℋ) v₀ (r + 1) stP' := by
          refine ⟨by simp [stP', htraj.1], fun i hi ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | heq
          · have hi0 : stP' i = stP i := ite_eq_right_iff.mpr fun _ ↦ by omega
            have hi1 : stP' (i + 1) = stP (i + 1) := ite_eq_right_iff.mpr fun _ ↦ by omega
            obtain ⟨qi, hqi, hnext_i⟩ := htraj.2 i hi_lt
            obtain ⟨qi', hqi', hnext_eq⟩ := goodLayerQuery_cast hi0.symm qi hqi
            exact ⟨qi', hqi', by rw [hi1, hnext_i, hnext_eq]⟩
          · subst heq; obtain ⟨q', hq', hnext_eq⟩ := goodLayerQuery_cast hr0.symm q (hQgood q hq)
            exact ⟨q', hq', by rw [hr1, hnext_eq]⟩
        exact hr1 ▸ ih (r + 1) (by omega) stP' htraj'
    have hsum_exp : d ^ r + ∑ k ∈ Finset.range rem, d ^ (r + 1 + k) =
        ∑ k ∈ Finset.range (rem + 1), d ^ (r + k) := by
      rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
      exact congrArg (· + d ^ r) (Finset.sum_congr rfl fun k _ ↦ by congr 1; omega)
    rw [← hsum_exp, pow_add]; exact (mul_le_mul_of_nonneg_right hQprob (by positivity)).trans hmul

private theorem trajectory_step_mono [DecidableEq V] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} {ℋ : Finset (SimpleGraph.Copy H G)}
    [Fintype W] [Fintype V] [LinearOrder W] {v₀ : V} {t : ℕ} {st : ℕ → BfsState V}
    (htraj : IsGoodTrajectory (ℋ := ℋ) v₀ t st) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ t) :
    (st a).visitedVertices ⊆ (st b).visitedVertices ∧ (st a).finalEdges ⊆ (st b).finalEdges := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; induction k with
  | zero => exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | succ k ih =>
    obtain ⟨q, _, hnext⟩ := htraj.2 (a + k) (by omega)
    exact ⟨(ih (by omega)).1.trans (hnext ▸ visitedVertices_subset_bfsNextState _ _ _),
      (ih (by omega)).2.trans (hnext ▸ finalEdges_subset_bfsNextState _ _ _)⟩

private theorem exists_le_mem_currentVertices_of_mem_visitedVertices [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [Fintype W] [Fintype V] [LinearOrder W]
    {v₀ : V} {t : ℕ} {st : ℕ → BfsState V} (htraj : IsGoodTrajectory (ℋ := ℋ) v₀ t st)
    {r : ℕ} (hr : r ≤ t) {v : V} (hv : v ∈ (st r).visitedVertices) :
    ∃ a ≤ r, v ∈ (st a).currentVertices := by
  induction r with
  | zero => refine ⟨0, le_rfl, ?_⟩; rw [htraj.1] at hv ⊢; simpa using hv
  | succ r ih =>
    by_cases hprev : v ∈ (st r).visitedVertices
    · obtain ⟨a, ha, hcur⟩ := ih (Nat.le_of_succ_le hr) hprev
      exact ⟨a, ha.trans (Nat.le_succ _), hcur⟩
    · obtain ⟨q, _, hnext⟩ := htraj.2 r hr; refine ⟨r + 1, le_rfl, ?_⟩
      rw [hnext] at hv ⊢; exact mem_currentVertices_bfsNextState_of_not_mem hv hprev

private theorem goodTrajectory_inner_step [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W] {v₀ : V} {t : ℕ} {st : ℕ → BfsState V}
    (htraj : IsGoodTrajectory (ℋ := ℋ) v₀ t st) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {u : W} (hu : IsInnerVertex H u) {r : ℕ} (hr : r < t) (hvis : h u ∈ (st r).visitedVertices) :
    ∀ w : W, H.Adj u w →
      h w ∈ (st (r + 1)).visitedVertices ∧ (bfsOutputGraph (st t)).Adj (h u) (h w) := by
  obtain ⟨a, ha_le, hcur⟩ := exists_le_mem_currentVertices_of_mem_visitedVertices htraj hr.le hvis
  obtain ⟨q, hgood, hnext⟩ := htraj.2 a (lt_of_le_of_lt ha_le hr)
  let v_cur : (st a).currentVertices := ⟨h u, hcur⟩; intro w hadj
  obtain ⟨idx, hidx⟩ := (hgood.2 v_cur).1 h hh u hu rfl w ((H.mem_neighborFinset u w).mpr hadj)
  exact ⟨(trajectory_step_mono htraj (Nat.succ_le_succ ha_le) hr).1 (by
      rw [hnext, bfsNextState_visitedVertices]
      exact Finset.mem_union_right _ (mem_bfsQueriedNeighbors_iff.mpr ⟨v_cur, idx, hidx⟩)),
    (bfsOutputGraph_adj _ _ _).mpr ⟨(trajectory_step_mono htraj
      (Nat.succ_le_of_lt (lt_of_le_of_lt ha_le hr)) le_rfl).2 (by
        rw [hnext, bfsNextState_finalEdges]; exact Finset.mem_union_right _
          (mem_bfsQueriedEdges_iff.mpr ⟨v_cur, idx, h w, hidx, rfl⟩)),
      fun heq ↦ H.ne_of_adj hadj (h.injective heq)⟩⟩

private theorem goodTrajectory_source_step [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W] {v₀ : V} {t : ℕ} {st : ℕ → BfsState V}
    (htraj : IsGoodTrajectory (ℋ := ℋ) v₀ t st) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {s : W} (hs : IsSource H s) {P : ParallelPart H} (hadjP : AdjToPart H s P)
    {r : ℕ} (hr : r < t) (hvis : h s ∈ (st r).visitedVertices) :
    ∃ h' ∈ ℋ, h' s = h s ∧ ∃ w ∈ P.verts, h' w ∈ (st (r + 1)).visitedVertices := by
  obtain ⟨a, ha_le, hcur⟩ := exists_le_mem_currentVertices_of_mem_visitedVertices htraj hr.le hvis
  obtain ⟨q, hgood, hnext⟩ := htraj.2 a (lt_of_le_of_lt ha_le hr)
  let v_cur : (st a).currentVertices := ⟨h s, hcur⟩
  obtain ⟨h', hh', h'eq, w, hwP, _, idx, hidx⟩ := (hgood.2 v_cur).2 h hh s hs rfl P hadjP
  exact ⟨h', hh', h'eq, w, hwP, (trajectory_step_mono htraj (Nat.succ_le_succ ha_le) hr).1 (by
    rw [hnext, bfsNextState_visitedVertices]
    exact Finset.mem_union_right _ (mem_bfsQueriedNeighbors_iff.mpr ⟨v_cur, idx, hidx⟩))⟩

private theorem goodTrajectory_part_propagation [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W] {v₀ : V} {t : ℕ} {st : ℕ → BfsState V}
    (htraj : IsGoodTrajectory (ℋ := ℋ) v₀ t st) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {P : ParallelPart H} {u : W} (hu : u ∈ P.verts) {r₀ : ℕ} (hr : r₀ + P.verts.card ≤ t)
    (hu_vis : h u ∈ (st r₀).visitedVertices) :
    ∀ x ∈ P.verts, ∀ w : W, H.Adj x w → h w ∈ (st (r₀ + P.verts.card)).visitedVertices ∧
      (bfsOutputGraph (st t)).Adj (h x) (h w) := by
  classical
  have hwalk_vis : ∀ {u x : W} (walk : H.Walk u x), (∀ z ∈ walk.support, z ∈ P.verts) →
      ∀ {r₀ : ℕ}, r₀ + walk.length ≤ t → h u ∈ (st r₀).visitedVertices →
        h x ∈ (st (r₀ + walk.length)).visitedVertices := by
    intro u x walk hsupp r₀ hlen hu_v; induction walk generalizing r₀ with
    | nil => simpa using hu_v
    | @cons a b c hadj w' ih =>
      have hb := (goodTrajectory_inner_step htraj hh (ParallelPart.isInnerVertex_of_mem_verts
        (hsupp a (Walk.start_mem_support _))) (by simp at hlen; omega) hu_v b hadj).1
      simpa [Walk.length_cons, Nat.add_assoc, Nat.add_comm 1 w'.length] using
        ih (fun z hz ↦ hsupp z (List.mem_cons_of_mem _ hz)) (by simp at hlen; omega) hb
  intro x hxP w hadj; obtain ⟨walk, hwalk_sub⟩ := P.exists_walk_subset_verts hu hxP
  let path := walk.toPath
  have hpath_sub : ∀ z ∈ path.1.support, z ∈ P.verts :=
    fun z hz ↦ hwalk_sub z (Walk.support_toPath_subset_support walk hz)
  have hlen_lt : path.1.length < P.verts.card := by
    have h1 : path.1.support.toFinset.card = path.1.length + 1 := by
      rw [List.toFinset_card_of_nodup path.nodup_support, Walk.length_support]
    have h2 := Finset.card_le_card (show path.1.support.toFinset ⊆ P.verts from
      fun z hz ↦ hpath_sub z (List.mem_toFinset.mp hz))
    omega
  obtain ⟨hw_vis, hw_adj⟩ := goodTrajectory_inner_step htraj hh
    (ParallelPart.isInnerVertex_of_mem_verts hxP) (by omega : r₀ + path.1.length < t)
    (hwalk_vis path.1 hpath_sub (by omega) hu_vis) w hadj
  exact ⟨(trajectory_step_mono htraj (by omega) hr).1 hw_vis, hw_adj⟩

private theorem sum_verts_add_sources_le_card_supp [Fintype W] {H : SimpleGraph W}
    [LinearOrder W] (C : H.ConnectedComponent) [Fintype C.supp]
    (parts : Finset (ParallelPart H)) (sources : Finset W)
    (hparts : ∀ P ∈ parts, PartInComponent C P) (hsrc_C : ∀ s ∈ sources, s ∈ C.supp)
    (hsrc : ∀ s ∈ sources, IsSource H s) :
    (∑ P ∈ parts, P.verts.card) + sources.card ≤ Fintype.card C.supp := by
  classical
  let U_verts := parts.biUnion ParallelPart.verts
  have hdisj_src : Disjoint U_verts sources := Finset.disjoint_left.mpr fun x hxU hxs ↦ by
    rcases Finset.mem_biUnion.mp hxU with ⟨P, _, hxP⟩
    exact ParallelPart.not_isSource_of_mem_verts hxP (hsrc x hxs)
  rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ ParallelPart.disjoint_verts hne,
    ← Finset.card_union_of_disjoint hdisj_src, ← show
      (Finset.univ.filter (fun x : W ↦ x ∈ C.supp)).card = Fintype.card C.supp by
        rw [← Fintype.card_subtype]]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    (Finset.mem_union.mp hx).elim (fun hxU ↦ by
      rcases Finset.mem_biUnion.mp hxU with ⟨P, hP, hxP⟩
      exact (hparts P hP).mem_supp_of_mem_verts hxP) (hsrc_C x)⟩

private def snocD [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} {U : UniformlyLayeredEmbedding ℋ} [LinearOrder W]
    [DecidableEq (ParallelPart H)] {m : ℕ} (D : PartDiscoveryHistory U m)
    (P_new : ParallelPart H) (hP_new : P_new ∉ Finset.univ.image D.part)
    {h_new : SimpleGraph.Copy H G} (hh_new : h_new ∈ ℋ) (p_idx : Fin (m + 1)) (s_new : W)
    (hs_src : IsSource H s_new) (hp_adj : AdjToPart H s_new (D.part p_idx))
    (hadj_new : AdjToPart H s_new P_new) (hh_eq : h_new s_new = D.copy p_idx s_new)
    (hs_max : ∀ ⦃s' : W⦄, IsPort H (Finset.univ.image D.part : Set (ParallelPart H)) s' →
      U.colorLevel s' ≤ U.colorLevel s_new) : PartDiscoveryHistory U (m + 1) :=
  let part' := Fin.snoc D.part P_new; let copy' := Fin.snoc D.copy h_new
  let parent' := Fin.snoc (fun q : Fin m ↦ (D.parent q).castSucc) p_idx.castSucc
  let port' := Fin.snoc D.port s_new
  have hset_prefix : ∀ (k : ℕ) (_ : k ≤ m),
      {P : ParallelPart H | ∃ i : Fin (m + 2), (i : ℕ) ≤ k ∧ part' i = P} =
        {P : ParallelPart H | ∃ i : Fin (m + 1), (i : ℕ) ≤ k ∧ D.part i = P} := fun k _ ↦ by
    ext P; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi, hPi⟩ ↦ ⟨⟨i, lt_of_le_of_lt hi (by omega)⟩, hi, ?_⟩,
      fun ⟨i', hi', hPi'⟩ ↦ ⟨i'.castSucc, hi', by simpa [part'] using hPi'⟩⟩
    have hii' : i = Fin.castSucc ⟨i, lt_of_le_of_lt hi (by omega)⟩ := Fin.ext rfl
    dsimp only [part'] at hPi; rw [hii', Fin.snoc_castSucc] at hPi; exact hPi
  { part := part',
    part_injective := fun a b hab ↦ by
      induction a using Fin.lastCases <;> induction b using Fin.lastCases
      · rfl
      · simp only [part', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hP_new (hab ▸ Finset.mem_image_of_mem D.part (Finset.mem_univ _)))
      · simp only [part', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hP_new (hab.symm ▸ Finset.mem_image_of_mem D.part (Finset.mem_univ _)))
      · simp only [part', Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (D.part_injective hab),
    copy := copy',
    copy_mem := Fin.lastCases (by simp [copy', hh_new]) (fun i ↦ by simp [copy', D.copy_mem i]),
    parent := parent',
    parent_le := Fin.lastCases (by simp [parent', Nat.le_of_lt_succ p_idx.isLt])
      (fun q ↦ by simp [parent', D.parent_le q]),
    port := port',
    port_isSource := Fin.lastCases (by simpa [port'] using hs_src)
      (fun q ↦ by simpa [port'] using D.port_isSource q),
    port_adj_parent := Fin.lastCases (by simpa [port', parent', part'] using hp_adj)
      (fun q ↦ by simpa [port', parent', part'] using D.port_adj_parent q),
    port_adj_succ := Fin.lastCases (by simpa [port', part'] using hadj_new) fun q ↦ by
      change AdjToPart H (port' q.castSucc) (part' (Fin.castSucc q.succ))
      dsimp only [port', part']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact D.port_adj_succ q,
    copy_port_eq := Fin.lastCases (by simp [copy', port', parent', hh_eq]) fun q ↦ by
      change copy' (Fin.castSucc q.succ) (port' q.castSucc) =
        copy' (parent' q.castSucc) (port' q.castSucc)
      dsimp only [copy', port', parent']; simp only [Fin.snoc_castSucc]; exact D.copy_port_eq q,
    port_level_max := Fin.lastCases (fun s hs_p ↦ by
        change IsPort H {P | ∃ i : Fin (m + 2), (i : ℕ) ≤ m ∧ part' i = P} s at hs_p
        rw [hset_prefix m le_rfl, show
          {P : ParallelPart H | ∃ i : Fin (m + 1), (i : ℕ) ≤ m ∧ D.part i = P} =
            (Finset.univ.image D.part : Set (ParallelPart H)) from by
          ext P; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
            true_and]
          exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, Nat.le_of_lt_succ i.isLt, h⟩⟩] at hs_p
        simpa [port'] using hs_max hs_p)
      (fun q s hs_p ↦ by
        change IsPort H {P | ∃ i : Fin (m + 2), (i : ℕ) ≤ (q : ℕ) ∧ part' i = P} s at hs_p
        rw [hset_prefix q (Nat.le_of_lt q.isLt)] at hs_p
        simpa [port'] using D.port_level_max q hs_p) }

private def SimInv [Fintype W] [Fintype V] [DecidableEq V] {H : SimpleGraph W}
    {G : SimpleGraph V} {ℋ : Finset (SimpleGraph.Copy H G)}
    {U : UniformlyLayeredEmbedding ℋ} [LinearOrder W] (C : H.ConnectedComponent)
    (st : ℕ → BfsState V) (t m : ℕ) (D : PartDiscoveryHistory U m) : Prop :=
  (∀ i : Fin (m + 1), PartInComponent C (D.part i)) ∧
  ∀ i : Fin (m + 1), ∃ (entry : W) (ancP : Finset (ParallelPart H)) (ancS : Finset W) (r : ℕ),
    r ≤ t ∧ entry ∈ (D.part i).verts ∧
    (∀ P ∈ ancP, ∃ j : Fin (m + 1), (j : ℕ) ≤ (i : ℕ) ∧ D.part j = P) ∧
    (∀ s ∈ ancS, s ∈ C.supp ∧ IsSource H s ∧
      ∃ q : Fin m, (D.parent q : ℕ) < (i : ℕ) ∧ D.port q = s) ∧
    r + (D.part i).verts.card ≤ (∑ P ∈ ancP, P.verts.card) + ancS.card ∧
    D.copy i entry ∈ (st r).visitedVertices

private theorem simInv_step [Fintype W] [Fintype V] [DecidableEq V] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} {ℋ : Finset (SimpleGraph.Copy H G)}
    (U : UniformlyLayeredEmbedding ℋ) [LinearOrder W] (C : H.ConnectedComponent) [Fintype C.supp]
    [Fintype (ParallelPart H)] [DecidableEq (ParallelPart H)] {v₀ : V} {t : ℕ}
    {st : ℕ → BfsState V} (htraj : IsGoodTrajectory (ℋ := ℋ) v₀ t st)
    (ht : Fintype.card C.supp ≤ t) {m : ℕ} (D : PartDiscoveryHistory U m)
    (hsim : SimInv C st t m D)
    (hlt : (Finset.univ.image D.part).card < (Finset.univ.filter (PartInComponent C)).card) :
    ∃ D' : PartDiscoveryHistory U (m + 1), SimInv C st t (m + 1) D' := by
  obtain ⟨hD_C, hinv⟩ := hsim
  let compParts : Finset (ParallelPart H) := Finset.univ.filter (PartInComponent C)
  let D_set := Finset.univ.image D.part
  have hD_sub : D_set ⊆ compParts := fun P hP ↦ by
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_C i⟩
  obtain ⟨P_out, hP_out_C, hP_out_not⟩ := Finset.exists_of_ssubset (hD_sub.ssubset_of_ne
    (fun heq ↦ by change D_set.card < compParts.card at hlt; rw [heq] at hlt; exact hlt.false))
  obtain ⟨s_new, hs_new_C, hs_port, hs_max⟩ := exists_port_max_colorLevel U
    ⟨D.part 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    (fun P hP ↦ (Finset.mem_filter.mp (hD_sub hP)).2)
    (Finset.mem_filter.mp hP_out_C).2 hP_out_not
  rw [isPort_iff] at hs_port
  let cand := Finset.univ.filter (fun j : Fin (m + 1) ↦ AdjToPart H s_new (D.part j))
  have hcand : cand.Nonempty := by
    obtain ⟨_, hP_in_D, hadj_in⟩ := hs_port.2.1
    rcases Finset.mem_image.mp hP_in_D with ⟨j, _, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj_in⟩⟩
  let p_idx := cand.min' hcand
  have hp_adj := (Finset.mem_filter.mp (Finset.min'_mem cand hcand)).2
  have hp_min : ∀ j, AdjToPart H s_new (D.part j) → p_idx ≤ j :=
    fun j hj ↦ Finset.min'_le cand j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  obtain ⟨P_new, hP_new_not, hadj_P_new⟩ := hs_port.2.2
  have hP_new_C := partInComponent_of_mem_supp_of_adjToPart hs_new_C hadj_P_new
  obtain ⟨entry_p, ancP_p, ancS_p, r_p, _, hentry_p, hancP_p, hancS_p, hr_p_bd, hr_p_vis⟩ :=
    hinv p_idx
  have hs_not_anc : s_new ∉ ancS_p := fun hs_mem ↦ by
    obtain ⟨_, _, q, hparent_lt, rfl⟩ := hancS_p s_new hs_mem
    exact not_le_of_gt hparent_lt (hp_min (D.parent q) (D.port_adj_parent q))
  have hP_new_not_anc : P_new ∉ ancP_p := fun hmem ↦ by
    obtain ⟨j, _, rfl⟩ := hancP_p P_new hmem
    exact hP_new_not (Finset.mem_image_of_mem D.part (Finset.mem_univ j))
  have hbudget := sum_verts_add_sources_le_card_supp C (insert P_new ancP_p) (insert s_new ancS_p)
    (fun P hP ↦ (Finset.mem_insert.mp hP).elim (fun h ↦ h ▸ hP_new_C) fun hPanc ↦ by
      obtain ⟨j, _, rfl⟩ := hancP_p P hPanc; exact hD_C j)
    (fun s hsm ↦ (Finset.mem_insert.mp hsm).elim (fun h ↦ h ▸ hs_new_C) fun h ↦ (hancS_p s h).1)
    (fun s hsm ↦ (Finset.mem_insert.mp hsm).elim (fun h ↦ h ▸ hs_port.1)
      fun h ↦ (hancS_p s h).2.1)
  rw [Finset.sum_insert hP_new_not_anc, Finset.card_insert_of_notMem hs_not_anc] at hbudget
  have hP_new_pos := P_new.verts_nonempty.card_pos
  have hr_prop_lt : r_p + (D.part p_idx).verts.card < t := by omega
  obtain ⟨u_adj, hu_adj_mem, hadj_su⟩ := adjToPart_iff_exists_mem_verts.mp hp_adj
  have hs_vis := (goodTrajectory_part_propagation htraj (D.copy_mem p_idx) hentry_p
    hr_prop_lt.le hr_p_vis u_adj hu_adj_mem s_new hadj_su.symm).1
  obtain ⟨h_new, hh_new, hh_new_eq, w_new, hw_new_mem, hw_new_vis⟩ :=
    goodTrajectory_source_step htraj (D.copy_mem p_idx) hs_port.1 hadj_P_new hr_prop_lt hs_vis
  let D' := snocD D P_new hP_new_not hh_new p_idx s_new hs_port.1 hp_adj hadj_P_new hh_new_eq
    hs_max
  refine ⟨D', Fin.lastCases (by simpa [D', snocD] using hP_new_C)
    fun i ↦ by simpa [D', snocD] using hD_C i, Fin.lastCases ?_ fun i ↦ ?_⟩
  · refine ⟨w_new, insert P_new ancP_p, insert s_new ancS_p, r_p + (D.part p_idx).verts.card + 1,
      Nat.succ_le_of_lt hr_prop_lt, by simpa [D', snocD] using hw_new_mem, fun P hP ↦
        (Finset.mem_insert.mp hP).elim (fun h ↦ h ▸ ⟨Fin.last (m + 1), le_rfl,
          by simp [D', snocD]⟩) fun hPanc ↦ by
            obtain ⟨j, hj, rfl⟩ := hancP_p P hPanc
            exact ⟨j.castSucc, by change (j : ℕ) ≤ m + 1; omega, by simp [D', snocD]⟩,
      fun s hs_m ↦ (Finset.mem_insert.mp hs_m).elim (fun h ↦ h ▸ ⟨hs_new_C, hs_port.1, Fin.last m,
          by simpa [D', snocD] using p_idx.isLt, by simp [D', snocD]⟩) fun hs_anc ↦ by
          obtain ⟨hsC, hssrc, q, hq_lt, hq_port⟩ := hancS_p s hs_anc
          exact ⟨hsC, hssrc, q.castSucc, by simpa [D', snocD] using hq_lt.trans p_idx.isLt,
            by simpa [D', snocD] using hq_port⟩, ?_, by simpa [D', snocD] using hw_new_vis⟩
    rw [Finset.sum_insert hP_new_not_anc, Finset.card_insert_of_notMem hs_not_anc]
    simp only [D', snocD, Fin.snoc_last]; omega
  · obtain ⟨e_i, aP_i, aS_i, r_i, hr_i, he_i, haP_i, haS_i, hbd_i, hvis_i⟩ := hinv i
    exact ⟨e_i, aP_i, aS_i, r_i, hr_i, by simpa [D', snocD] using he_i, fun P hP ↦ by
        obtain ⟨j, hj, rfl⟩ := haP_i P hP; exact ⟨j.castSucc, hj, by simp [D', snocD]⟩,
      fun s hs_m ↦ by
        obtain ⟨hsC, hssrc, q, hq_lt, hq_port⟩ := haS_i s hs_m
        exact ⟨hsC, hssrc, q.castSucc, by simpa [D', snocD] using hq_lt,
          by simpa [D', snocD] using hq_port⟩,
      by simpa [D', snocD] using hbd_i, by simpa [D', snocD] using hvis_i⟩

/-- **Connected-component discovery in `t ≥ |C|` BFS layers**: if `u₀` is an inner vertex in a
connected component `C` of `H`, `h₀ ∈ ℋ`, and `Fintype.card C.supp ≤ t`, then running
`RandomBoundedBFS` of depth `t` and breadth `Δ(H)` on `G[ℋ]` starting from `h₀ u₀` outputs a
subgraph containing a copy `g` of `H.induce C.supp` (whose vertex images agree colorwise with
copies in `ℋ`) with probability at least `componentDiscoveryProb H.maxDegree t > 0`. -/
theorem bfsStateProb_component_discovery_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {C : H.ConnectedComponent} [Fintype C.supp] {u₀ : W} (hu₀ : IsInnerVertex H u₀)
    (hu₀C : u₀ ∈ C.supp) {h₀ : SimpleGraph.Copy H G} (hh₀ : h₀ ∈ ℋ) {t : ℕ}
    (ht : Fintype.card C.supp ≤ t) :
    componentDiscoveryProb H.maxDegree t ≤
      bfsStateProb (copyUnionGraph ℋ) t H.maxDegree (bfsInitState (h₀ u₀))
        (fun st ↦ ∃ g : SimpleGraph.Copy (H.induce C.supp) (bfsOutputGraph st),
          ∀ x : C.supp, ∃ h ∈ ℋ, g x = h x.1) := by
  classical
  have _ : Finite (ParallelPart H) := Finite.of_surjective (parallelPartOf H) fun P ↦ by
    obtain ⟨u, hu⟩ := P.verts_nonempty
    exact ⟨⟨u, (ParallelPart.mem_verts.mp hu).1⟩, (ParallelPart.mem_verts.mp hu).2⟩
  let _ : Fintype (ParallelPart H) := Fintype.ofFinite (ParallelPart H)
  have hd_pos : 0 < H.maxDegree := by
    obtain ⟨a, _, hadj⟩ := (isInnerVertex_iff H).mp hu₀
    exact lt_of_lt_of_le ((H.degree_pos_iff_exists_adj u₀).mpr ⟨a, hadj.symm⟩)
      (H.degree_le_maxDegree u₀)
  let st₀ : ℕ → BfsState V := fun _ ↦ bfsInitState (h₀ u₀)
  have hprob := goodTrajectory_bfsStateProb_ge U hdisj hord hd_pos (h₀ u₀) t
    (fun st ↦ ∃ g : SimpleGraph.Copy (H.induce C.supp) (bfsOutputGraph st),
      ∀ x : C.supp, ∃ h ∈ ℋ, g x = h x.1)
    ?_ t 0 (Nat.zero_add t) st₀ ⟨rfl, fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  · rw [componentDiscoveryProb_def]; simpa [Nat.zero_add] using hprob
  · intro st htraj
    let F₀ := parallelPartOf H ⟨u₀, hu₀⟩
    have hF₀C : PartInComponent C F₀ := partInComponent_parallelPartOf_of_mem_supp hu₀C hu₀
    let K := (Finset.univ.filter (PartInComponent C)).card - 1
    have hcomp_card : (Finset.univ.filter (PartInComponent C)).card = K + 1 := (Nat.sub_add_cancel
      (Finset.card_pos.mpr ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ F₀, hF₀C⟩⟩)).symm
    have hsim_ex : ∀ m ≤ K, ∃ D : PartDiscoveryHistory U m, SimInv C st t m D := by
      intro m; induction m with
      | zero =>
        intro _
        let D₀ : PartDiscoveryHistory U 0 :=
          { part := fun _ ↦ F₀, part_injective := fun i j _ ↦ Fin.ext (by omega),
            copy := fun _ ↦ h₀, copy_mem := fun _ ↦ hh₀, parent := Fin.elim0,
            parent_le := fun q ↦ Fin.elim0 q, port := Fin.elim0,
            port_isSource := fun q ↦ Fin.elim0 q, port_adj_parent := fun q ↦ Fin.elim0 q,
            port_adj_succ := fun q ↦ Fin.elim0 q, copy_port_eq := fun q ↦ Fin.elim0 q,
            port_level_max := fun q ↦ Fin.elim0 q }
        exact ⟨D₀, fun _ ↦ hF₀C, fun _ ↦ ⟨u₀, {F₀}, ∅, 0, Nat.zero_le t,
          ParallelPart.mem_verts.mpr ⟨hu₀, rfl⟩, fun _ hP ↦ ⟨0, Nat.zero_le _,
            (Finset.mem_singleton.mp hP).symm⟩, fun _ hs ↦ False.elim (Finset.notMem_empty _ hs),
          by simp [D₀], by rw [htraj.1]; simp [D₀]⟩⟩
      | succ m ih =>
        intro hm; obtain ⟨D, hsim⟩ := ih (Nat.le_of_succ_le hm)
        exact simInv_step U C htraj ht D hsim (by
          rw [Finset.card_image_of_injective _ D.part_injective, Finset.card_univ,
            Fintype.card_fin, hcomp_card]; omega)
    obtain ⟨D_full, hD_C, hinv_full⟩ := hsim_ex K le_rfl
    obtain ⟨g, _, hg_col⟩ := D_full.reconstructComponentCopyOfSubsetEdges hdisj hord hD_C
      (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hcomp_card)
      (bfsOutputGraph (st t)) fun i u hu_mem w hadj_uw ↦ by
        obtain ⟨entry_i, ancP_i, ancS_i, r_i, _, hentry_i, hancP_i, hancS_i, hr_i_bd,
          hr_i_vis⟩ := hinv_full i
        have hbud_i := sum_verts_add_sources_le_card_supp C ancP_i ancS_i
          (fun P hP ↦ by obtain ⟨j, _, rfl⟩ := hancP_i P hP; exact hD_C j)
          (fun s hs ↦ (hancS_i s hs).1) (fun s hs ↦ (hancS_i s hs).2.1)
        exact (goodTrajectory_part_propagation htraj (D_full.copy_mem i) hentry_i
          (hr_i_bd.trans (hbud_i.trans ht)) hr_i_vis u hu_mem w hadj_uw).2
    exact ⟨g, hg_col⟩

end ComponentDiscovery

end Papers.arxiv_2511_10230

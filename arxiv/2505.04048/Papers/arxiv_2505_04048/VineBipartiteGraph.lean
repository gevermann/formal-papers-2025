module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.StarShapedVines

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Vine Bipartite Graph, Exact Bottleneck Equivalence, and `4 n²` Size Bound (Section 4.2)

This module formalizes the vine bipartite graph construction at the end of Section 4.2 of
Munch–Wang–Wenk (`arXiv:2505.04048`, `main.tex` L880–L897):

- **Corrected edge weight (`vinePairWeight`) & L888 `or`-typo disproof
  (`vineWeight_or_typo_unreachable`)**: shows that under the literal `or` in `main.tex` L888,
  branches 2–3 of L889–L890 are unreachable and evaluates to `10 ≠ 1` on `((0, 2), (10, 10))`.
- **Exact bottleneck equivalence (`vineBipartiteGraph_optimalBottleneckCost_eq`,
  `vineBipartiteGraph_phtPointwiseDist_eq`)**: the optimal bottleneck cost of
  `vineBipartiteGraph Γ₁ Γ₂ θ` equals `phtPointwiseDist K₁ K₂ θ` for all directions `θ`.
- **Edge-count & star-shaped size bound (`vineBipartiteGraph_edge_card_eq`,
  `exists_starShaped_vineBipartiteGraph_le_four_sq`)**: `vineBipartiteGraph Γ₁ Γ₂ θ` has
  `(Γ₁.length + Γ₂.length)² ≤ 4 n²` edges where `n = max |ext(K₁)| |ext(K₂)|`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Vine Bipartite Graph, Exact Bottleneck Equivalence, and `4 n²` Bound (L880–L897) -/

/-- Corrected edge weight `c(u, v)` in the vine bipartite graph (`main.tex` L886–L892, with the
L888 `or` typo repaired to `and`). -/
noncomputable def vinePairWeight (p q : ℝ × ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if p.1 ≠ p.2 ∧ q.1 ≠ q.2 then linfDist p q
  else if q.1 = q.2 ∧ p.1 ≠ p.2 then diagDist p
  else if p.1 = p.2 ∧ q.1 ≠ q.2 then diagDist q
  else 0

/-- Literal edge weight formula as written in `main.tex` L886–L892 (with `or` in L888). -/
noncomputable def vinePairWeightOrTypo (p q : ℝ × ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if p.1 ≠ p.2 ∨ q.1 ≠ q.2 then linfDist p q
  else if q.1 = q.2 then diagDist p
  else if p.1 = p.2 then diagDist q
  else 0

/-- **Disproof of literal `or` in `main.tex` L888**: under `γ_u(ω) ∉ Δ or γ_v(ω) ∉ Δ`, branches
2–3 of `main.tex` L889–L890 are unreachable (when the first condition fails, both points lie on
`Δ`, so `diagDist p = 0`), and on `(0, 2)` vs. `(10, 10)` the literal `or` formula yields `10`
instead of `diagDist (0, 2) = 1`. -/
theorem vineWeight_or_typo_unreachable :
    (∀ p q : ℝ × ℝ,
      let _ := Classical.propDecidable
      vinePairWeightOrTypo p q = if p.1 ≠ p.2 ∨ q.1 ≠ q.2 then linfDist p q else 0) ∧
    vinePairWeightOrTypo (0, 2) (10, 10) = 10 ∧
    vinePairWeight (0, 2) (10, 10) = 1 ∧
    vinePairWeightOrTypo (0, 2) (10, 10) ≠ vinePairWeight (0, 2) (10, 10) := by
  classical
  have hlinf10 : linfDist (0, 2) (10, 10) = 10 := by
    refine le_antisymm (linfDist_le_iff.mpr ⟨by norm_num, by norm_num⟩) ?_
    by_contra hlt; push Not at hlt
    have := (linfDist_lt_iff.mp hlt).1; norm_num at this
  have htypo10 : vinePairWeightOrTypo (0, 2) (10, 10) = 10 := by
    unfold vinePairWeightOrTypo
    dsimp only
    split_ifs with h1
    · exact hlinf10
    all_goals exact absurd (Or.inl (by norm_num)) h1
  have hcorr1 : vinePairWeight (0, 2) (10, 10) = 1 := by
    unfold vinePairWeight
    dsimp only
    split_ifs with h1 h2
    · exfalso; exact h1.2 rfl
    · rw [diagDist_of_le (by norm_num)]; norm_num
    all_goals exact absurd ⟨rfl, by norm_num⟩ h2
  refine ⟨fun p q => ?_, htypo10, hcorr1, by rw [htypo10, hcorr1]; norm_num⟩
  unfold vinePairWeightOrTypo
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exact (diagDist_eq_zero_iff p).mpr (by push Not at h1; exact h1.1)
  · exact (diagDist_eq_zero_iff q).mpr (by push Not at h1; exact h1.2)
  · rfl

private theorem vinePairWeight_nonneg (p q : ℝ × ℝ) : 0 ≤ vinePairWeight p q := by
  unfold vinePairWeight
  split_ifs
  · exact linfDist_nonneg p q
  · exact diagDist_nonneg p
  · exact diagDist_nonneg q
  · exact le_rfl

private theorem vinePairWeight_comm (p q : ℝ × ℝ) :
    vinePairWeight p q = vinePairWeight q p := by
  unfold vinePairWeight
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq, linfDist_comm]

private theorem vinePairWeight_le_linfDist (p q : ℝ × ℝ) :
    vinePairWeight p q ≤ linfDist p q := by
  unfold vinePairWeight
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
  · simp only [hp, hq, ne_eq, not_true_eq_false, and_self, ↓reduceIte, and_false]
    exact linfDist_nonneg p q
  · simp only [hp, hq, ne_eq, not_true_eq_false, false_and, ↓reduceIte, true_and]
    have hp_eq : p = (p.1, p.1) := Prod.ext rfl hp.symm
    rw [hp_eq, linfDist_comm]
    exact diagDist_le_linfDist_diag q p.1
  · simp only [hp, hq, ne_eq, not_true_eq_false, and_false, ↓reduceIte, true_and]
    have hq_eq : q = (q.1, q.1) := Prod.ext rfl hq.symm
    rw [hq_eq]
    exact diagDist_le_linfDist_diag p q.1
  · simp [hp, hq]

private theorem vinePairWeight_diag_right (p q : ℝ × ℝ) (hq : q.1 = q.2) :
    vinePairWeight p q = diagDist p := by
  unfold vinePairWeight
  by_cases hp : p.1 = p.2
  · simp only [hp, hq, ne_eq, not_true_eq_false, and_self, ↓reduceIte, and_false]
    exact ((diagDist_eq_zero_iff p).mpr hp).symm
  · simp [hp, hq]

private theorem vinePairWeight_diag_left (p q : ℝ × ℝ) (hp : p.1 = p.2) :
    vinePairWeight p q = diagDist q := by
  rw [vinePairWeight_comm, vinePairWeight_diag_right q p hp]

private theorem diagProj_fst_eq_snd (p : ℝ × ℝ) : (diagProj p).1 = (diagProj p).2 := by
  rw [diagProj_eq]

/-- Point associated to each node of `U ⊔ V` in the vine bipartite graph (`main.tex` L881–L882). -/
noncomputable def vineNodePoint (Γ₁ Γ₂ : List (ℝ → ℝ × ℝ)) (θ : ℝ) :
    ReductionLeft (Fin Γ₁.length) (Fin Γ₂.length) ⊕
      ReductionRight (Fin Γ₁.length) (Fin Γ₂.length) → ℝ × ℝ
  | Sum.inl (Sum.inl i) => Γ₁[i] θ
  | Sum.inl (Sum.inr j) => diagProj (Γ₂[j] θ)
  | Sum.inr (Sum.inl j) => Γ₂[j] θ
  | Sum.inr (Sum.inr i) => diagProj (Γ₁[i] θ)

/-- The complete bipartite weighted graph `G(θ) = (U ⊔ V, U × V, c)` constructed from two finite
vineyards `Γ₁` and `Γ₂` (`main.tex` L880–L893). -/
noncomputable def vineBipartiteGraph (Γ₁ Γ₂ : List (ℝ → ℝ × ℝ)) (θ : ℝ) :
    WeightedGraph (ReductionLeft (Fin Γ₁.length) (Fin Γ₂.length) ⊕
      ReductionRight (Fin Γ₁.length) (Fin Γ₂.length)) where
  graph := completeBipartiteGraph (ReductionLeft (Fin Γ₁.length) (Fin Γ₂.length))
    (ReductionRight (Fin Γ₁.length) (Fin Γ₂.length))
  weight := Sym2.lift
    ⟨fun a b => vinePairWeight (vineNodePoint Γ₁ Γ₂ θ a) (vineNodePoint Γ₁ Γ₂ θ b),
      fun a b => vinePairWeight_comm _ _⟩
  weight_nonneg := fun e _ => by
    induction e using Sym2.ind with
    | _ a b => exact vinePairWeight_nonneg _ _

/-- **Exact bottleneck equivalence for the vine bipartite graph (`main.tex` L883–L893)**: for any
two finite upper-half-plane vineyards `Γ₁, Γ₂` and direction `θ`, the optimal bottleneck cost of
`vineBipartiteGraph Γ₁ Γ₂ θ` equals the bottleneck distance between their strictly off-diagonal
evaluations at `θ`. -/
theorem vineBipartiteGraph_optimalBottleneckCost_eq
    (Γ₁ Γ₂ : List (ℝ → ℝ × ℝ)) (θ : ℝ)
    (h1 : ∀ γ ∈ Γ₁, (γ θ).1 ≤ (γ θ).2) (h2 : ∀ γ ∈ Γ₂, (γ θ).1 ≤ (γ θ).2) :
    let _ : DecidablePred (fun q : ℝ × ℝ => q.1 < q.2) := Classical.decPred _
    optimalBottleneckCost (vineBipartiteGraph Γ₁ Γ₂ θ) =
      listBottleneckDist
        ((Γ₁.map fun γ => γ θ).filter fun q => decide (q.1 < q.2))
        ((Γ₂.map fun γ => γ θ).filter fun q => decide (q.1 < q.2)) := by
  classical
  dsimp only
  let X : Fin Γ₁.length → ℝ × ℝ := fun i => Γ₁[i] θ
  let Y : Fin Γ₂.length → ℝ × ℝ := fun j => Γ₂[j] θ
  have hfilt1 : ((Γ₁.map fun γ => γ θ).filter fun q => decide (q.1 < q.2)) =
      ((Γ₁.map fun γ => γ θ).filter fun q => decide (q.1 ≠ q.2)) := by
    refine List.filter_congr fun q hq => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hq
    have hle := h1 γ hγ
    simp only [decide_eq_decide]
    exact ⟨ne_of_lt, fun hne => lt_of_le_of_ne hle hne⟩
  have hfilt2 : ((Γ₂.map fun γ => γ θ).filter fun q => decide (q.1 < q.2)) =
      ((Γ₂.map fun γ => γ θ).filter fun q => decide (q.1 ≠ q.2)) := by
    refine List.filter_congr fun q hq => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hq
    have hle := h2 γ hγ
    simp only [decide_eq_decide]
    exact ⟨ne_of_lt, fun hne => lt_of_le_of_ne hle hne⟩
  rw [hfilt1, hfilt2, listBottleneckDist_filter_offDiag, listBottleneckDist_symm,
    listBottleneckDist_filter_offDiag, listBottleneckDist_symm]
  have hlist_eq : listBottleneckDist (Γ₁.map fun γ => γ θ) (Γ₂.map fun γ => γ θ) =
      indexedBottleneckDist X Y := by
    let e₁ : Fin (Γ₁.map fun γ => γ θ).length ≃ Fin Γ₁.length :=
      finCongr (List.length_map _)
    let e₂ : Fin (Γ₂.map fun γ => γ θ).length ≃ Fin Γ₂.length :=
      finCongr (List.length_map _)
    have hX : (fun i : Fin (Γ₁.map fun γ => γ θ).length => (Γ₁.map fun γ => γ θ)[i]) = X ∘ e₁ := by
      funext i
      exact List.getElem_map (f := fun γ : ℝ → ℝ × ℝ => γ θ) (l := Γ₁) (i := i.1) (h := i.2)
    have hY : (fun j : Fin (Γ₂.map fun γ => γ θ).length => (Γ₂.map fun γ => γ θ)[j]) = Y ∘ e₂ := by
      funext j
      exact List.getElem_map (f := fun γ : ℝ → ℝ × ℝ => γ θ) (l := Γ₂) (i := j.1) (h := j.2)
    have hcongr := indexedBottleneckDist_congr e₁ e₂ X Y
    rw [← hX, ← hY] at hcongr
    refine le_antisymm ?_ ?_
    · rw [listBottleneckDist_le_iff, ← indexedBottleneckDist_le_iff]; exact le_of_eq hcongr
    · rw [← hcongr, indexedBottleneckDist_le_iff, ← listBottleneckDist_le_iff]
  rw [hlist_eq]
  -- Prove `optimalBottleneckCost (vineBipartiteGraph Γ₁ Γ₂ θ) = indexedBottleneckDist X Y`.
  let G := vineBipartiteGraph Γ₁ Γ₂ θ
  let L := ReductionLeft (Fin Γ₁.length) (Fin Γ₂.length)
  let R := ReductionRight (Fin Γ₁.length) (Fin Γ₂.length)
  have hbij_to_pm : ∀ (f : L ≃ R),
      ∃ M : G.graph.Subgraph, M.IsPerfectMatching ∧
        ∀ e ∈ M.edgeSet, ∃ u : L, e = s(Sum.inl u, Sum.inr (f u)) := by
    intro f
    let M : G.graph.Subgraph :=
      { verts := Set.univ
        Adj := fun a b =>
          match a, b with
          | Sum.inl u, Sum.inr v => f u = v
          | Sum.inr v, Sum.inl u => f u = v
          | _, _ => False
        adj_sub := by
          intro a b hab
          cases a <;> cases b <;> simp [G, vineBipartiteGraph, completeBipartiteGraph] at hab ⊢
        edge_vert := fun _ => trivial
        symm := ⟨fun a b hab => by cases a <;> cases b <;> exact hab⟩ }
    refine ⟨M, ⟨?_, fun _ => trivial⟩, ?_⟩
    · intro a _
      cases a with
      | inl u =>
        refine ⟨Sum.inr (f u), rfl, fun b hb => ?_⟩
        cases b with
        | inl _ => cases hb
        | inr v =>
          have hv : f u = v := hb
          exact congrArg Sum.inr hv.symm
      | inr v =>
        refine ⟨Sum.inl (f.symm v), f.apply_symm_apply v, fun b hb => ?_⟩
        cases b with
        | inr _ => cases hb
        | inl u =>
          have hv : f u = v := hb
          exact congrArg Sum.inl (f.injective (hv.trans (f.apply_symm_apply v).symm))
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        cases a with
        | inl u =>
          cases b with
          | inl _ => cases he
          | inr v =>
            have hv : f u = v := he
            exact ⟨u, by rw [hv]⟩
        | inr v =>
          cases b with
          | inr _ => cases he
          | inl u =>
            have hv : f u = v := he
            exact ⟨u, by rw [hv, Sym2.eq_swap]⟩
  have hex_pm : ∃ M : G.graph.Subgraph, M.IsPerfectMatching :=
    let ⟨M, hM, _⟩ := hbij_to_pm (Equiv.sumComm _ _)
    ⟨M, hM⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨η, hη⟩ := exists_optimal_partialMatching X Y
    have hnn : 0 ≤ indexedBottleneckDist X Y := indexedBottleneckDist_nonneg X Y
    rw [optimalBottleneckCost_le_iff hex_pm]
    refine ⟨hnn, (exists_perfectMatching_thresholdGraph_iff hnn).mpr ?_⟩
    let toV : L → R := fun u =>
      match u with
      | Sum.inl i =>
        match η.toFun i with
        | some j => Sum.inl j
        | none => Sum.inr i
      | Sum.inr j =>
        if h : ∃ i, η.toFun i = some j then Sum.inr h.choose else Sum.inl j
    have htoV_inj : Function.Injective toV := by
      intro u₁ u₂ hu
      cases u₁ with
      | inl i₁ =>
        cases u₂ with
        | inl i₂ =>
          dsimp [toV] at hu
          cases h1' : η.toFun i₁ <;> cases h2' : η.toFun i₂ <;> simp only [h1', h2'] at hu
          · exact congrArg Sum.inl (Sum.inr.inj hu)
          · cases hu
          · cases hu
          · exact congrArg Sum.inl (η.inj h1' ((Sum.inl.inj hu) ▸ h2'))
        | inr j₂ =>
          dsimp [toV] at hu
          cases h1' : η.toFun i₁ with
          | none =>
            by_cases ex : ∃ i, η.toFun i = some j₂
            · simp only [h1', ex, ↓reduceDIte] at hu
              have hch := ex.choose_spec
              rw [← Sum.inr.inj hu, h1'] at hch; cases hch
            · simp only [h1', ex, ↓reduceDIte] at hu; cases hu
          | some j₁ =>
            by_cases ex : ∃ i, η.toFun i = some j₂
            · simp only [h1', ex, ↓reduceDIte] at hu; cases hu
            · simp only [h1', ex, ↓reduceDIte] at hu
              exact absurd ((Sum.inl.inj hu) ▸ h1') (fun h => ex ⟨i₁, h⟩)
      | inr j₁ =>
        cases u₂ with
        | inl i₂ =>
          dsimp [toV] at hu
          cases h2' : η.toFun i₂ with
          | none =>
            by_cases ex : ∃ i, η.toFun i = some j₁
            · simp only [h2', ex, ↓reduceDIte] at hu
              have hch := ex.choose_spec
              rw [Sum.inr.inj hu, h2'] at hch; cases hch
            · simp only [h2', ex, ↓reduceDIte] at hu; cases hu
          | some j₂ =>
            by_cases ex : ∃ i, η.toFun i = some j₁
            · simp only [h2', ex, ↓reduceDIte] at hu; cases hu
            · simp only [h2', ex, ↓reduceDIte] at hu
              exact absurd ((Sum.inl.inj hu).symm ▸ h2') (fun h => ex ⟨i₂, h⟩)
        | inr j₂ =>
          dsimp [toV] at hu
          by_cases ex1 : ∃ i, η.toFun i = some j₁
          · simp only [ex1, ↓reduceDIte] at hu
            by_cases ex2 : ∃ i, η.toFun i = some j₂
            · simp only [ex2, ↓reduceDIte] at hu
              have h1' := ex1.choose_spec; have h2' := ex2.choose_spec
              rw [Sum.inr.inj hu] at h1'; rw [h1'] at h2'
              exact congrArg Sum.inr (Option.some.inj h2')
            · simp only [ex2, ↓reduceDIte] at hu; cases hu
          · simp only [ex1, ↓reduceDIte] at hu
            by_cases ex2 : ∃ i, η.toFun i = some j₂
            · simp only [ex2, ↓reduceDIte] at hu; cases hu
            · simp only [ex2, ↓reduceDIte] at hu
              exact congrArg Sum.inr (Sum.inl.inj hu)
    have hcard : Fintype.card L = Fintype.card R := by simp [L, R, add_comm]
    have hbij : Function.Bijective toV :=
      (Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, hcard⟩
    obtain ⟨M, hM, hMedges⟩ := hbij_to_pm (Equiv.ofBijective toV hbij)
    refine ⟨M, hM, bottleneckCost_le_iff.mpr ⟨hnn, fun e he => ?_⟩⟩
    obtain ⟨u, rfl⟩ := hMedges e he
    change vinePairWeight (vineNodePoint Γ₁ Γ₂ θ (Sum.inl u))
      (vineNodePoint Γ₁ Γ₂ θ (Sum.inr (toV u))) ≤ indexedBottleneckDist X Y
    cases u with
    | inl i =>
      dsimp only [toV]
      cases hηi : η.toFun i with
      | some j =>
        exact (vinePairWeight_le_linfDist _ _).trans (PartialMatching.hasCostLe_matched hη hηi)
      | none =>
        rw [vineNodePoint, vineNodePoint, vinePairWeight_diag_right _ _ (diagProj_fst_eq_snd _)]
        exact PartialMatching.hasCostLe_unmatched_left hη hηi
    | inr j =>
      dsimp only [toV]
      by_cases ex : ∃ i, η.toFun i = some j
      · simp only [ex, ↓reduceDIte, vineNodePoint]
        rw [vinePairWeight_diag_right _ _ (diagProj_fst_eq_snd _),
          (diagDist_eq_zero_iff _).mpr (diagProj_fst_eq_snd _)]
        exact hnn
      · simp only [ex, ↓reduceDIte, vineNodePoint]
        rw [vinePairWeight_diag_left _ _ (diagProj_fst_eq_snd _)]
        exact PartialMatching.hasCostLe_unmatched_right hη fun i hi => ex ⟨i, hi⟩
  · obtain ⟨M, hMopt⟩ := exists_isOptimalMatching hex_pm
    rw [optimalBottleneckCost_eq_of_isOptimalMatching hMopt, indexedBottleneckDist_le_iff]
    have huniq := Subgraph.isPerfectMatching_iff.mp (isOptimalMatching_iff.mp hMopt).1
    have hL_to_R : ∀ u : L, ∃ v : R, M.Adj (Sum.inl u) (Sum.inr v) := by
      intro u
      obtain ⟨b, hb, _⟩ := huniq (Sum.inl u)
      cases b with
      | inl _ =>
        exact absurd (M.adj_sub hb) (by simp [G, vineBipartiteGraph, completeBipartiteGraph])
      | inr v => exact ⟨v, hb⟩
    choose g hg_adj using hL_to_R
    have hg_inj : Function.Injective g := by
      intro u₁ u₂ hu
      have h1 : M.Adj (Sum.inr (g u₂)) (Sum.inl u₁) := by rw [← hu]; exact (hg_adj u₁).symm
      exact Sum.inl.inj ((huniq (Sum.inr (g u₂))).unique h1 (hg_adj u₂).symm)
    have hcard : Fintype.card L = Fintype.card R := by simp [L, R, add_comm]
    have hg_surj : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩).2
    let f : Fin Γ₁.length → Option (Fin Γ₂.length) := fun i =>
      match g (Sum.inl i) with
      | Sum.inl j => if (X i).1 ≠ (X i).2 ∧ (Y j).1 ≠ (Y j).2 then some j else none
      | Sum.inr _ => none
    have hf_inj : ∀ {i₁ i₂ j}, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
      intro i₁ i₂ j h1' h2'
      dsimp only [f] at h1' h2'
      cases hg1 : g (Sum.inl i₁) with
      | inr _ => simp [hg1] at h1'
      | inl j₁ =>
        cases hg2 : g (Sum.inl i₂) with
        | inr _ => simp [hg2] at h2'
        | inl j₂ =>
          simp only [hg1] at h1'; simp only [hg2] at h2'
          split_ifs at h1' h2'
          have hj1 : j₁ = j := Option.some.inj h1'
          have hj2 : j₂ = j := Option.some.inj h2'
          exact Sum.inl.inj (hg_inj (by rw [hg1, hg2, hj1, hj2]))
    refine ⟨⟨f, hf_inj⟩, PartialMatching.hasCostLe_of (bottleneckCost_nonneg G M) ?_ ?_ ?_⟩
    · intro i j hij
      dsimp only [f] at hij
      cases hg1 : g (Sum.inl i) with
      | inr _ => simp [hg1] at hij
      | inl j' =>
        simp only [hg1] at hij
        split_ifs at hij with hne
        have hjj : j' = j := Option.some.inj hij
        subst hjj
        have he : s(Sum.inl (Sum.inl i), Sum.inr (Sum.inl j')) ∈ M.edgeSet := by
          rw [← hg1]; exact hg_adj (Sum.inl i)
        have hw := weight_le_bottleneckCost he
        change vinePairWeight (X i) (Y j') ≤ bottleneckCost G M at hw
        unfold vinePairWeight at hw; dsimp only at hw
        split_ifs at hw
        exact hw
    · intro i hi
      by_cases hxi : (X i).1 = (X i).2
      · rw [(diagDist_eq_zero_iff (X i)).mpr hxi]; exact bottleneckCost_nonneg G M
      · dsimp only [f] at hi
        cases hg1 : g (Sum.inl i) with
        | inr i' =>
          have he : s(Sum.inl (Sum.inl i), Sum.inr (Sum.inr i')) ∈ M.edgeSet := by
            rw [← hg1]; exact hg_adj (Sum.inl i)
          have hw := weight_le_bottleneckCost he
          change vinePairWeight (X i) (diagProj (X i')) ≤ bottleneckCost G M at hw
          rwa [vinePairWeight_diag_right _ _ (diagProj_fst_eq_snd _)] at hw
        | inl j =>
          simp only [hg1] at hi
          have hyj : (Y j).1 = (Y j).2 := by
            by_contra hne_y
            simp only [hxi, hne_y, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
              reduceCtorEq] at hi
          have he : s(Sum.inl (Sum.inl i), Sum.inr (Sum.inl j)) ∈ M.edgeSet := by
            rw [← hg1]; exact hg_adj (Sum.inl i)
          have hw := weight_le_bottleneckCost he
          change vinePairWeight (X i) (Y j) ≤ bottleneckCost G M at hw
          rwa [vinePairWeight_diag_right _ _ hyj] at hw
    · intro j hj
      by_cases hyj : (Y j).1 = (Y j).2
      · rw [(diagDist_eq_zero_iff (Y j)).mpr hyj]; exact bottleneckCost_nonneg G M
      · obtain ⟨u, hu⟩ := hg_surj (Sum.inl j)
        cases u with
        | inl i =>
          have hxi : (X i).1 = (X i).2 := by
            by_contra hne_x
            exact hj i (by simp only [f, hu, hne_x, hyj, ne_eq, not_false_eq_true, and_self,
              ↓reduceIte])
          have he : s(Sum.inl (Sum.inl i), Sum.inr (Sum.inl j)) ∈ M.edgeSet := by
            rw [← hu]; exact hg_adj (Sum.inl i)
          have hw := weight_le_bottleneckCost he
          change vinePairWeight (X i) (Y j) ≤ bottleneckCost G M at hw
          rwa [vinePairWeight_diag_left _ _ hxi] at hw
        | inr j' =>
          have he : s(Sum.inl (Sum.inr j'), Sum.inr (Sum.inl j)) ∈ M.edgeSet := by
            rw [← hu]; exact hg_adj (Sum.inr j')
          have hw := weight_le_bottleneckCost he
          change vinePairWeight (diagProj (Y j')) (Y j) ≤ bottleneckCost G M at hw
          rwa [vinePairWeight_diag_left _ _ (diagProj_fst_eq_snd _)] at hw

/-- **Exact PHT bottleneck cost via the vine bipartite graph (`main.tex` L883–L893)**: for any
two finite vine decompositions `Γ₁, Γ₂` of `K₁, K₂`, the optimal bottleneck cost of
`vineBipartiteGraph Γ₁ Γ₂ θ` equals `phtPointwiseDist K₁ h₁ K₂ h₂ θ` at every direction `θ`. -/
theorem vineBipartiteGraph_phtPointwiseDist_eq
    {K₁ K₂ : Geometry.SimplicialComplex ℝ Plane}
    (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite)
    {Γ₁ Γ₂ : List (ℝ → ℝ × ℝ)}
    (hdec₁ : IsFiniteVineDecomposition K₁ h₁ Γ₁)
    (hdec₂ : IsFiniteVineDecomposition K₂ h₂ Γ₂) (θ : ℝ) :
    optimalBottleneckCost (vineBipartiteGraph Γ₁ Γ₂ θ) = phtPointwiseDist K₁ h₁ K₂ h₂ θ := by
  have hd1 := isFiniteVineDecomposition_iff.mp hdec₁
  have hd2 := isFiniteVineDecomposition_iff.mp hdec₂
  rw [vineBipartiteGraph_optimalBottleneckCost_eq Γ₁ Γ₂ θ
    (fun γ hγ => hd1.2.2.1 γ hγ θ) (fun γ hγ => hd2.2.2.1 γ hγ θ),
    phtPointwiseDist_eq_bottleneckDist, bottleneckDist_eq_listBottleneckDist]
  exact listBottleneckDist_perm (hd1.2.2.2 θ) (hd2.2.2.2 θ)

/-- **Edge count of the vine bipartite graph (`main.tex` L896–L897)**: the complete bipartite graph
`vineBipartiteGraph Γ₁ Γ₂ θ` has exactly `(Γ₁.length + Γ₂.length)²` undirected edges, which is at
most `4 n²` where `n = max |ext(K₁)| |ext(K₂)|` whenever `Γ_k.length ≤ |ext(K_k)|`. -/
theorem vineBipartiteGraph_edge_card_eq (Γ₁ Γ₂ : List (ℝ → ℝ × ℝ)) (θ : ℝ) :
    (vineBipartiteGraph Γ₁ Γ₂ θ).graph.edgeSet.ncard = (Γ₁.length + Γ₂.length) ^ 2 := by
  classical
  let L := ReductionLeft (Fin Γ₁.length) (Fin Γ₂.length)
  let R := ReductionRight (Fin Γ₁.length) (Fin Γ₂.length)
  let pairToEdge : L × R → Sym2 (L ⊕ R) := fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hinj : Function.Injective pairToEdge := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  have hrange : Set.range pairToEdge = (vineBipartiteGraph Γ₁ Γ₂ θ).graph.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_range, pairToEdge, SimpleGraph.mem_edgeSet, vineBipartiteGraph,
        completeBipartiteGraph_adj]
      cases a with
      | inl u =>
        cases b with
        | inl _ =>
          constructor
          · rintro ⟨⟨u', v'⟩, h⟩
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · simp
        | inr v =>
          exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => ⟨(u, v), rfl⟩⟩
      | inr v =>
        cases b with
        | inl u =>
          exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => ⟨(u, v), Sym2.eq_swap⟩⟩
        | inr _ =>
          constructor
          · rintro ⟨⟨u', v'⟩, h⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · simp
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod]
  simp only [L, R, Fintype.card_sum, Fintype.card_fin]
  ring

/-- **Kinetic hourglass size bound for two star-shaped complexes (`main.tex` L896–L897)**: given
two finite star-shaped planar complexes `K₁, K₂` in general position with `n = max |ext(K₁)|
|ext(K₂)|`, there exist single-excursion finite vine decompositions `Γ₁, Γ₂` whose vine bipartite
graph has at most `4 n²` edges and exact bottleneck cost `phtPointwiseDist K₁ K₂ θ` for all `θ`. -/
theorem exists_starShaped_vineBipartiteGraph_le_four_sq
    {K₁ K₂ : Geometry.SimplicialComplex ℝ Plane}
    (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite)
    (hstar₁ : IsStarShaped K₁) (hstar₂ : IsStarShaped K₂)
    (hgp₁ : InGeneralPosition K₁) (hgp₂ : InGeneralPosition K₂) :
    ∃ Γ₁ Γ₂ : List (ℝ → ℝ × ℝ),
      IsFiniteVineDecomposition K₁ h₁ Γ₁ ∧ IsFiniteVineDecomposition K₂ h₂ Γ₂ ∧
      (∀ γ ∈ Γ₁, HasSingleExcursion γ) ∧ (∀ γ ∈ Γ₂, HasSingleExcursion γ) ∧
      (∀ θ : ℝ,
        optimalBottleneckCost (vineBipartiteGraph Γ₁ Γ₂ θ) = phtPointwiseDist K₁ h₁ K₂ h₂ θ) ∧
      ∀ θ : ℝ,
        (vineBipartiteGraph Γ₁ Γ₂ θ).graph.edgeSet.ncard ≤
          4 * (max (extremalVertices K₁ h₁).card (extremalVertices K₂ h₂).card) ^ 2 := by
  obtain ⟨Γ₁, hdec₁, hexc₁, hcard₁⟩ := card_starShapedFiniteVines_le_extremal h₁ hstar₁ hgp₁
  obtain ⟨Γ₂, hdec₂, hexc₂, hcard₂⟩ := card_starShapedFiniteVines_le_extremal h₂ hstar₂ hgp₂
  refine ⟨Γ₁, Γ₂, hdec₁, hdec₂, hexc₁, hexc₂,
    fun θ => vineBipartiteGraph_phtPointwiseDist_eq h₁ h₂ hdec₁ hdec₂ θ, fun θ => ?_⟩
  rw [vineBipartiteGraph_edge_card_eq]
  set n := max (extremalVertices K₁ h₁).card (extremalVertices K₂ h₂).card
  have h1n : Γ₁.length ≤ n := hcard₁.trans (le_max_left _ _)
  have h2n : Γ₂.length ≤ n := hcard₂.trans (le_max_right _ _)
  have hsum : Γ₁.length + Γ₂.length ≤ 2 * n := by omega
  calc
    (Γ₁.length + Γ₂.length) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hsum 2
    _ = 4 * n ^ 2 := by ring

end Papers.arxiv_2505_04048

end

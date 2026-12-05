module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00301.BoundaryCharac

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Common Boundaries, Codimension, and Stanley Lattice Adjacency

This module formalizes Section 5.2 and Theorem 1.6
(`\label{theorem:mainadjacency}`, `main.tex` lines 239–242, 253, 1477–1646) of `arXiv:2504.00301`
under standard Lean axioms:

1. **Step 1**: `frontier_inter_eq_empty_of_not_isAntichain`, showing
   $\partial P_{G_1} \cap \partial P_{G_2} = \varnothing$ when $E(G_1) \Delta E(G_2)$ is not an
   antichain in $(E_N, \preceq_E)$.
2. **Step 2**: `exists_strict_frontier_inter_unitSpeed_of_isAntichain`,
   `frontier_inter_unitSpeed_nonempty_of_isAntichain`, and
   `frontier_inter_nonempty_of_isAntichain`, constructing a strict witness on the unit-speed
   slice $(\partial P_{G_1} \cap \partial P_{G_2}) \cap \{z_1 = 1\}$ by induction on $N$ via the
   $p_N \to 0$ boundary limit and triangular perturbation `solveStepRaw`.
3. **Step 3, Theorem 5.15, and
   Theorem 1.6**: `coveringDim_frontier_inter_eq`,
   `frontier_inter_nonempty_iff_isAntichain`, `boundaryAnalysis`, and
   `covBy_or_covBy_iff_coveringDim_frontier_inter`.

## Main declarations

- `Papers.arxiv_2504_00301.frontier_inter_eq_empty_of_not_isAntichain`
- `Papers.arxiv_2504_00301.exists_strict_frontier_inter_unitSpeed_of_isAntichain`,
  `Papers.arxiv_2504_00301.frontier_inter_unitSpeed_nonempty_of_isAntichain`,
  `Papers.arxiv_2504_00301.frontier_inter_nonempty_of_isAntichain`
- `Papers.arxiv_2504_00301.coveringDim_frontier_inter_eq`,
  `Papers.arxiv_2504_00301.frontier_inter_nonempty_iff_isAntichain`,
  `Papers.arxiv_2504_00301.boundaryAnalysis`,
  `Papers.arxiv_2504_00301.covBy_or_covBy_iff_coveringDim_frontier_inter`

## Source correspondence

- `main.tex`:
  - `\label{lemma:step1}` (lines 1481–1516): `frontier_inter_eq_empty_of_not_isAntichain`.
  - `\label{lemma:step2}` (lines 1485–1615):
    `exists_strict_frontier_inter_unitSpeed_of_isAntichain`,
    `frontier_inter_unitSpeed_nonempty_of_isAntichain`,
    `frontier_inter_nonempty_of_isAntichain`.
  - `\label{lemma:step3}` (lines 1489–1646): `coveringDim_frontier_inter_eq`.
  - `\label{theorem:mainadjacency}`, line 253:
    `frontier_inter_nonempty_iff_isAntichain`, `boundaryAnalysis`,
    `covBy_or_covBy_iff_coveringDim_frontier_inter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

/-! ### 1. Step 1: Empty intersection when $E(G_1) \Delta E(G_2)$ is not an antichain -/

section Step1

private lemma edgeZFormula_le_zFormula_zero_of_mem {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} (hmax : EdgeRelCond G w hN G.maximalEdges (· ≥ ·))
    (hnn : ∀ k : Fin N, 0 ≤ zFormula G w hN k) {e : DirectedEdge N} (he : e ∈ G.edges) :
    edgeZFormula G w hN e ≤ zFormula G w hN ⟨0, hN⟩ := by
  obtain ⟨e', he', hle⟩ := G.exists_mem_maximalEdges_ge he
  rw [edgeRelCond_ge_iff] at hmax
  exact (edgeZFormula_mono_of_nonneg hnn hle).trans (hmax e' he')

private lemma zFormula_zero_le_edgeZFormula_of_notMem {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} (hmin : EdgeRelCond G w hN G.minimalMissingEdges (· ≤ ·))
    (hnn : ∀ k : Fin N, 0 ≤ zFormula G w hN k) {e : DirectedEdge N} (he : e ∉ G.edges) :
    zFormula G w hN ⟨0, hN⟩ ≤ edgeZFormula G w hN e := by
  obtain ⟨e', he', hle⟩ := G.exists_mem_minimalMissingEdges_le he
  rw [edgeRelCond_le_iff] at hmin
  exact (hmin e' he').trans (edgeZFormula_mono_of_nonneg hnn hle)

/-- **Step 1:** If `G₁ ≠ G₂` and `symmDiff G₁.edges G₂.edges` is not an
antichain in `(DirectedEdge N, ≤)`, then
`frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)` is empty. -/
theorem frontier_inter_eq_empty_of_not_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N}
    (_hne : G₁ ≠ G₂)
    (hnot : ¬ IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN) = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hw₁, hw₂⟩
  obtain ⟨hmax₁, hmin₁, _⟩ := mem_frontier_paramRegion_iff_edgeRelCond.mp hw₁
  obtain ⟨hmax₂, hmin₂, _⟩ := mem_frontier_paramRegion_iff_edgeRelCond.mp hw₂
  have hz₁ : ∀ i : Fin N, zFormula G₁ w hN i = zParam w hN i :=
    zFormula_eq_zParam_of_edgeRelCond hmax₁ hmin₁
  have hz₂ : ∀ i : Fin N, zFormula G₂ w hN i = zParam w hN i :=
    zFormula_eq_zParam_of_edgeRelCond hmax₂ hmin₂
  have hz_pos₁ : ∀ i : Fin N, 0 < zFormula G₁ w hN i := zFormula_pos_of_edgeRelCond hmax₁ hmin₁
  have hz_nn₁ : ∀ i : Fin N, 0 ≤ zFormula G₁ w hN i := fun i ↦ (hz_pos₁ i).le
  have hz_nn₂ : ∀ i : Fin N, 0 ≤ zFormula G₂ w hN i := fun i ↦
    (zFormula_pos_of_edgeRelCond hmax₂ hmin₂ i).le
  have hez_eq : ∀ e : DirectedEdge N, edgeZFormula G₁ w hN e = edgeZFormula G₂ w hN e := fun e ↦ by
    rw [edgeZFormula_eq_sum, edgeZFormula_eq_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (hz₁ l).trans (hz₂ l).symm
  have hz0_eq : zFormula G₁ w hN ⟨0, hN⟩ = zFormula G₂ w hN ⟨0, hN⟩ :=
    (hz₁ ⟨0, hN⟩).trans (hz₂ ⟨0, hN⟩).symm
  have hcond := mt (sdiff_subset_maximal_minimal_iff_isAntichain G₁ G₂).mp hnot
  rw [not_and_or, Finset.not_subset, Finset.not_subset] at hcond
  rcases hcond with ⟨e, he_sdiff, he_nmax⟩ | ⟨e, he_sdiff, he_nmin⟩
  · rcases Finset.mem_sdiff.mp he_sdiff with ⟨he₁, he₂⟩
    obtain ⟨e', he'_max, hle⟩ := G₁.exists_mem_maximalEdges_ge he₁
    have hlt : e < e' := lt_of_le_of_ne hle (fun heq ↦ he_nmax (heq ▸ he'_max))
    have he'₁ : e' ∈ G₁.edges := G₁.maximalEdges_subset_edges he'_max
    have he'₂ : e' ∉ G₂.edges := fun hm ↦ he₂ (G₂.lower' hle hm)
    have h_e : edgeZFormula G₁ w hN e = zFormula G₁ w hN ⟨0, hN⟩ := by
      have hle1 := edgeZFormula_le_zFormula_zero_of_mem hmax₁ hz_nn₁ he₁
      have hge2 := zFormula_zero_le_edgeZFormula_of_notMem hmin₂ hz_nn₂ he₂
      rw [← hz0_eq, ← hez_eq e] at hge2
      exact le_antisymm hle1 hge2
    have h_e' : edgeZFormula G₁ w hN e' = zFormula G₁ w hN ⟨0, hN⟩ := by
      have hle1 := edgeZFormula_le_zFormula_zero_of_mem hmax₁ hz_nn₁ he'₁
      have hge2 := zFormula_zero_le_edgeZFormula_of_notMem hmin₂ hz_nn₂ he'₂
      rw [← hz0_eq, ← hez_eq e'] at hge2
      exact le_antisymm hle1 hge2
    have hstrict := edgeZFormula_strictMono_of_pos hz_pos₁ hlt
    linarith
  · rcases Finset.mem_sdiff.mp he_sdiff with ⟨he₂, he₁⟩
    obtain ⟨e', he'_min, hle⟩ := G₁.exists_mem_minimalMissingEdges_le he₁
    have hlt : e' < e := lt_of_le_of_ne hle (fun heq ↦ he_nmin (heq ▸ he'_min))
    have he'₁ : e' ∉ G₁.edges := (DCGraph.mem_minimalMissingEdges_iff.mp he'_min).1
    have he'₂ : e' ∈ G₂.edges := G₂.lower' hle he₂
    have h_e : edgeZFormula G₁ w hN e = zFormula G₁ w hN ⟨0, hN⟩ := by
      have hge1 := zFormula_zero_le_edgeZFormula_of_notMem hmin₁ hz_nn₁ he₁
      have hle2 := edgeZFormula_le_zFormula_zero_of_mem hmax₂ hz_nn₂ he₂
      rw [← hz0_eq, ← hez_eq e] at hle2
      exact le_antisymm hle2 hge1
    have h_e' : edgeZFormula G₁ w hN e' = zFormula G₁ w hN ⟨0, hN⟩ := by
      have hge1 := zFormula_zero_le_edgeZFormula_of_notMem hmin₁ hz_nn₁ he'₁
      have hle2 := edgeZFormula_le_zFormula_zero_of_mem hmax₂ hz_nn₂ he'₂
      rw [← hz0_eq, ← hez_eq e'] at hle2
      exact le_antisymm hle2 hge1
    have hstrict := edgeZFormula_strictMono_of_pos hz_pos₁ hlt
    linarith

end Step1

/-! ### 2. Step 2: Strict unit-speed boundary witness when $E(G_1) \Delta E(G_2)$ is an antichain
-/

section Step2

private lemma strict_witness_symm {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N} {w : ParamSpace N}
    (hne : G₁ ≠ G₂)
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)))
    (hw : w ∈ (frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)) ∩
      { w' : ParamSpace N | zParam w' hN ⟨0, hN⟩ = 1 })
    (hgt : EdgeRelCond G₁ w hN (G₁.maximalEdges ∩ G₂.edges) (· > ·))
    (hlt : EdgeRelCond G₁ w hN (G₁.minimalMissingEdges \ G₂.edges) (· < ·)) :
    w ∈ (frontier (paramRegion G₂ hN) ∩ frontier (paramRegion G₁ hN)) ∩
      { w' : ParamSpace N | zParam w' hN ⟨0, hN⟩ = 1 } ∧
      EdgeRelCond G₂ w hN (G₂.maximalEdges ∩ G₁.edges) (· > ·) ∧
      EdgeRelCond G₂ w hN (G₂.minimalMissingEdges \ G₁.edges) (· < ·) := by
  have hw_sym : w ∈ (frontier (paramRegion G₂ hN) ∩ frontier (paramRegion G₁ hN)) ∩
      { w' : ParamSpace N | zParam w' hN ⟨0, hN⟩ = 1 } :=
    ⟨⟨hw.1.2, hw.1.1⟩, hw.2⟩
  obtain ⟨heq₁, hge₁, hle₁⟩ := (mem_frontier_inter_iff_edgeRelCond hne hanti).mp hw.1
  obtain ⟨hmax₁, hmin₁, _⟩ := mem_frontier_paramRegion_iff_edgeRelCond.mp hw.1.1
  obtain ⟨hmax₂, hmin₂, _⟩ := mem_frontier_paramRegion_iff_edgeRelCond.mp hw.1.2
  have hz₁ : ∀ i : Fin N, zFormula G₁ w hN i = zParam w hN i :=
    zFormula_eq_zParam_of_edgeRelCond hmax₁ hmin₁
  have hz₂ : ∀ i : Fin N, zFormula G₂ w hN i = zParam w hN i :=
    zFormula_eq_zParam_of_edgeRelCond hmax₂ hmin₂
  have hz_pos : ∀ i : Fin N, 0 < zFormula G₁ w hN i := zFormula_pos_of_edgeRelCond hmax₁ hmin₁
  have hez_eq : ∀ e : DirectedEdge N, edgeZFormula G₂ w hN e = edgeZFormula G₁ w hN e := fun e ↦ by
    rw [edgeZFormula_eq_sum, edgeZFormula_eq_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (hz₂ l).trans (hz₁ l).symm
  have hz0_eq : zFormula G₂ w hN ⟨0, hN⟩ = zFormula G₁ w hN ⟨0, hN⟩ :=
    (hz₂ ⟨0, hN⟩).trans (hz₁ ⟨0, hN⟩).symm
  rw [edgeRelCond_eq_iff] at heq₁
  rw [edgeRelCond_gt_iff] at hgt ⊢
  rw [edgeRelCond_lt_iff] at hlt ⊢
  refine ⟨hw_sym, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases Finset.mem_inter.mp he with ⟨he₂_max, he₁_mem⟩
    rw [hez_eq e, hz0_eq]
    obtain ⟨e', he'₁_max, hle⟩ := G₁.exists_mem_maximalEdges_ge he₁_mem
    by_cases he'₂ : e' ∈ G₂.edges
    · have heq_e : e' = e := (DCGraph.mem_maximalEdges_iff.mp he₂_max).2 e' he'₂ hle
      exact hgt e (Finset.mem_inter.mpr ⟨heq_e ▸ he'₁_max, heq_e ▸ he'₂⟩)
    · have hlt_e : e < e' :=
        lt_of_le_of_ne hle (fun heq ↦ he'₂ (heq ▸ (DCGraph.mem_maximalEdges_iff.mp he₂_max).1))
      have he'_sym : e' ∈ symmDiff G₁.edges G₂.edges :=
        Finset.mem_symmDiff.mpr (Or.inl ⟨G₁.maximalEdges_subset_edges he'₁_max, he'₂⟩)
      exact (edgeZFormula_strictMono_of_pos hz_pos hlt_e).trans_eq (heq₁ e' he'_sym).symm
  · rcases Finset.mem_sdiff.mp he with ⟨he₂_min, he₁_nmem⟩
    rw [hez_eq e, hz0_eq]
    obtain ⟨e', he'₁_min, hle⟩ := G₁.exists_mem_minimalMissingEdges_le he₁_nmem
    by_cases he'₂ : e' ∈ G₂.edges
    · have hlt_e : e' < e := lt_of_le_of_ne hle
        (fun heq ↦ (DCGraph.mem_minimalMissingEdges_iff.mp he₂_min).1 (heq ▸ he'₂))
      have he'_sym : e' ∈ symmDiff G₁.edges G₂.edges :=
        Finset.mem_symmDiff.mpr (Or.inr ⟨he'₂, (DCGraph.mem_minimalMissingEdges_iff.mp he'₁_min).1⟩)
      exact (heq₁ e' he'_sym).trans_lt (edgeZFormula_strictMono_of_pos hz_pos hlt_e)
    · have heq_e : e' = e := (DCGraph.mem_minimalMissingEdges_iff.mp he₂_min).2 e' he'₂ hle
      exact hlt e (Finset.mem_sdiff.mpr ⟨heq_e ▸ he'₁_min, heq_e ▸ he'₂⟩)

private lemma eq_empty_or_complete_two (G : DCGraph 2) :
    G = DCGraph.empty 2 ∨ G = DCGraph.complete 2 := by
  let e₀ : DirectedEdge 2 := DirectedEdge.mk' 0 1 (by decide)
  have hall : ∀ e : DirectedEdge 2, e = e₀ := fun e ↦ by
    have hs := e.src.isLt; have hd := e.dst.isLt; have hlt := Fin.lt_def.mp e.src_lt_dst
    have hs₀ : e₀.src.val = 0 := by rw [DirectedEdge.src_mk']; rfl
    have hd₀ : e₀.dst.val = 1 := by rw [DirectedEdge.dst_mk']; rfl
    exact DirectedEdge.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  by_cases he : e₀ ∈ G.edges
  · right; apply DCGraph.ext; ext e; rw [hall e, DCGraph.edges_complete]; simp [he]
  · left; apply DCGraph.ext; ext e; rw [hall e, DCGraph.edges_empty]; simp [he]

private lemma zFormula_two_witness_empty :
    let d : Fin 2 → ℝ := ![1, 2]
    let p : Fin 2 → ℝ := ![1, 1]
    let w := ParamSpace.ofStepRate d p (fun i ↦ by fin_cases i <;> dsimp [d] <;> norm_num)
      (fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num)
    zFormula (DCGraph.empty 2) w Nat.zero_lt_two = fun _ ↦ 1 := by
  intro d p w
  symm
  rw [← isLinearSystemSol_iff_eq_zFormula, isLinearSystemSol_iff_step]
  intro i
  fin_cases i
  · dsimp only
    rw [show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl]
    have hre : (DCGraph.empty 2).rightEnd 0 = 0 := DCGraph.rightEnd_empty 0
    have hpre : (DCGraph.empty 2).prevRightEnd 0 = 0 := DCGraph.prevRightEnd_zero _
    have hempty : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 2) < j ∧ j ≤ 0) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro h1 h2; exact (h1.trans_le h2).false
    rw [hre, hpre, hempty, Finset.sum_empty, sub_zero, ParamSpace.ofStepRate_step,
      ParamSpace.ofStepRate_cum]
    have hc0 : cumRate p 0 = 1 := by simp [cumRate_zero, p]
    rw [hc0]
    dsimp [d]
    norm_num
  · dsimp only
    rw [show (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 from rfl]
    have hre : (DCGraph.empty 2).rightEnd 1 = 1 := DCGraph.rightEnd_empty 1
    have hpre : (DCGraph.empty 2).prevRightEnd 1 = 0 := by
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, DCGraph.prevRightEnd_succ,
        DCGraph.rightEnd_empty]
      rfl
    have hempty : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j ∧ j ≤ 1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro h1 h2; exact (h1.trans_le h2).false
    rw [hre, hpre, hempty, Finset.sum_empty, sub_zero, ParamSpace.ofStepRate_step,
      ParamSpace.ofStepRate_cum]
    have hc0 : cumRate p 0 = 1 := by simp [cumRate_zero, p]
    have hc1 : cumRate p 1 = 2 := by
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, cumRate_succ,
        show Fin.castSucc (0 : Fin 1) = (0 : Fin 2) from rfl, cumRate_zero]
      simp [p]; norm_num
    rw [hc0, hc1]
    dsimp [d]
    norm_num

private lemma exists_strict_two {G₁ G₂ : DCGraph 2} (hne : G₁ ≠ G₂) :
    ∃ w : ParamSpace 2,
      w ∈ (frontier (paramRegion G₁ Nat.zero_lt_two) ∩
          frontier (paramRegion G₂ Nat.zero_lt_two)) ∩
        { w' : ParamSpace 2 | zParam w' Nat.zero_lt_two ⟨0, Nat.zero_lt_two⟩ = 1 } ∧
      EdgeRelCond G₁ w Nat.zero_lt_two (G₁.maximalEdges ∩ G₂.edges) (· > ·) ∧
      EdgeRelCond G₁ w Nat.zero_lt_two (G₁.minimalMissingEdges \ G₂.edges) (· < ·) := by
  let d : Fin 2 → ℝ := ![1, 2]
  let p : Fin 2 → ℝ := ![1, 1]
  let w := ParamSpace.ofStepRate d p (fun i ↦ by fin_cases i <;> dsimp [d] <;> norm_num)
    (fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num)
  have hanti_all : ∀ H₁ H₂ : DCGraph 2,
      IsAntichain (· ≤ ·) (symmDiff H₁.edges H₂.edges : Set (DirectedEdge 2)) := by
    intro H₁ H₂ a _ b _ hab hle
    have hs₁ := a.src.isLt; have hd₁ := a.dst.isLt; have hl₁ := Fin.lt_def.mp a.src_lt_dst
    have hs₂ := b.src.isLt; have hd₂ := b.dst.isLt; have hl₂ := Fin.lt_def.mp b.src_lt_dst
    exact hab (DirectedEdge.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hne_ec : DCGraph.empty 2 ≠ DCGraph.complete 2 := fun h ↦ by
    have h' := congrArg DCGraph.edges h
    rw [DCGraph.edges_empty, DCGraph.edges_complete] at h'
    exact absurd (h' ▸ Finset.mem_univ (DirectedEdge.mk' 0 1 (by decide))) (Finset.notMem_empty _)
  have hw_empty_comp :
      w ∈ (frontier (paramRegion (DCGraph.empty 2) Nat.zero_lt_two) ∩
          frontier (paramRegion (DCGraph.complete 2) Nat.zero_lt_two)) ∩
        { w' : ParamSpace 2 | zParam w' Nat.zero_lt_two ⟨0, Nat.zero_lt_two⟩ = 1 } ∧
      EdgeRelCond (DCGraph.empty 2) w Nat.zero_lt_two
        ((DCGraph.empty 2).maximalEdges ∩ (DCGraph.complete 2).edges) (· > ·) ∧
      EdgeRelCond (DCGraph.empty 2) w Nat.zero_lt_two
        ((DCGraph.empty 2).minimalMissingEdges \ (DCGraph.complete 2).edges) (· < ·) := by
    have hz : zFormula (DCGraph.empty 2) w Nat.zero_lt_two = fun _ ↦ 1 :=
      zFormula_two_witness_empty
    have hmax_empty :
        (DCGraph.empty 2).maximalEdges ∩ (DCGraph.complete 2).edges = ∅ := by simp
    have hmin_empty :
        (DCGraph.empty 2).minimalMissingEdges \ (DCGraph.complete 2).edges = ∅ := by
      ext e; simp
    have hsym_eq : EdgeRelCond (DCGraph.empty 2) w Nat.zero_lt_two
        (symmDiff (DCGraph.empty 2).edges (DCGraph.complete 2).edges) (· = ·) := by
      rw [edgeRelCond_eq_iff]
      intro e _
      have hdst : e.dst.val = e.src.val + 1 := by
        have := e.src.isLt; have := e.dst.isLt; have := Fin.lt_def.mp e.src_lt_dst; omega
      rw [edgeZFormula_eq_edgeZSum, edgeZSum_of_dst_eq_succ _ hdst, hz]
    refine ⟨(mem_frontier_inter_unitSpeed_iff_edgeRelCond hne_ec
        (hanti_all _ _)).mpr ⟨hsym_eq, ?_, ?_, by rw [hz]⟩, ?_, ?_⟩
    · rw [hmax_empty]; exact edgeRelCond_empty _ _ _ _
    · rw [hmin_empty]; exact edgeRelCond_empty _ _ _ _
    · rw [hmax_empty]; exact edgeRelCond_empty _ _ _ _
    · rw [hmin_empty]; exact edgeRelCond_empty _ _ _ _
  rcases eq_empty_or_complete_two G₁ with rfl | rfl <;>
    rcases eq_empty_or_complete_two G₂ with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨w, hw_empty_comp⟩
  · have hsym := strict_witness_symm hne_ec
      (hanti_all _ _) hw_empty_comp.1 hw_empty_comp.2.1 hw_empty_comp.2.2
    exact ⟨w, hsym⟩
  · exact absurd rfl hne

private lemma isAntichain_restrictInit {N : ℕ} {G₁ G₂ : DCGraph (N + 1)}
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge (N + 1)))) :
    IsAntichain (· ≤ ·)
      (symmDiff G₁.restrictInit.edges G₂.restrictInit.edges : Set (DirectedEdge N)) := by
  rw [← Finset.coe_symmDiff] at hanti ⊢
  intro e₁ he₁ e₂ he₂ hne hle
  rw [Finset.mem_coe, Finset.mem_symmDiff] at he₁ he₂
  have hc₁ : e₁.castSucc ∈ symmDiff G₁.edges G₂.edges := by
    rw [Finset.mem_symmDiff]
    simpa only [DCGraph.mem_edges_restrictInit] using he₁
  have hc₂ : e₂.castSucc ∈ symmDiff G₁.edges G₂.edges := by
    rw [Finset.mem_symmDiff]
    simpa only [DCGraph.mem_edges_restrictInit] using he₂
  have hne' : e₁.castSucc ≠ e₂.castSucc := fun h ↦ hne (DirectedEdge.castSucc_inj.mp h)
  have hle' : e₁.castSucc ≤ e₂.castSucc := by
    rw [DirectedEdge.le_iff] at hle ⊢
    rw [DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
      DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc]
    exact ⟨Fin.castSucc_le_castSucc_iff.mpr hle.1, Fin.castSucc_le_castSucc_iff.mpr hle.2⟩
  exact hanti hc₁ hc₂ hne' hle'

private lemma restrictInit_mem_maximalEdges {N : ℕ} {G : DCGraph (N + 1)} {e : DirectedEdge N}
    (he : e.castSucc ∈ G.maximalEdges) : e ∈ G.restrictInit.maximalEdges := by
  rw [DCGraph.mem_maximalEdges_iff] at he ⊢
  refine ⟨DCGraph.mem_edges_restrictInit.mpr he.1, fun e' he' hle ↦ ?_⟩
  have hle' : e.castSucc ≤ e'.castSucc := by
    rw [DirectedEdge.le_iff] at hle ⊢
    rw [DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
      DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc]
    exact ⟨Fin.castSucc_le_castSucc_iff.mpr hle.1, Fin.castSucc_le_castSucc_iff.mpr hle.2⟩
  exact DirectedEdge.castSucc_inj.mp (he.2 e'.castSucc (DCGraph.mem_edges_restrictInit.mp he') hle')

private lemma restrictInit_mem_minimalMissingEdges {N : ℕ} {G : DCGraph (N + 1)}
    {e : DirectedEdge N} (he : e.castSucc ∈ G.minimalMissingEdges) :
    e ∈ G.restrictInit.minimalMissingEdges := by
  rw [DCGraph.mem_minimalMissingEdges_iff] at he ⊢
  refine ⟨fun h ↦ he.1 (DCGraph.mem_edges_restrictInit.mp h), fun e' he' hle ↦ ?_⟩
  have hle' : e'.castSucc ≤ e.castSucc := by
    rw [DirectedEdge.le_iff] at hle ⊢
    rw [DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
      DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc]
    exact ⟨Fin.castSucc_le_castSucc_iff.mpr hle.1, Fin.castSucc_le_castSucc_iff.mpr hle.2⟩
  exact DirectedEdge.castSucc_inj.mp
    (he.2 e'.castSucc (fun h ↦ he' (DCGraph.mem_edges_restrictInit.mpr h)) hle')

private lemma exists_castSucc_of_dst_ne_last {N : ℕ} (e : DirectedEdge (N + 1))
    (hdst : e.dst ≠ Fin.last N) : ∃ e' : DirectedEdge N, e'.castSucc = e := by
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hdst
  obtain ⟨i, hi⟩ :=
    Fin.exists_castSucc_eq.mpr (lt_trans e.src_lt_dst (hj ▸ Fin.castSucc_lt_last j)).ne
  have hij : i < j := by
    rw [← Fin.castSucc_lt_castSucc_iff, hi, hj]; exact e.src_lt_dst
  exact ⟨DirectedEdge.mk' i j hij, DirectedEdge.ext
    (by rw [DirectedEdge.src_castSucc, DirectedEdge.src_mk', hi])
    (by rw [DirectedEdge.dst_castSucc, DirectedEdge.dst_mk', hj])⟩

private def firstToLast {N : ℕ} (G : DCGraph (N + 1)) : Fin (N + 1) :=
  (Finset.univ.filter fun i : Fin (N + 1) ↦ G.rightEnd i = Fin.last N).min'
    ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.rightEnd_last⟩⟩

private lemma rightEnd_firstToLast {N : ℕ} (G : DCGraph (N + 1)) :
    G.rightEnd (firstToLast G) = Fin.last N := by
  dsimp only [firstToLast]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i : Fin (N + 1) ↦ G.rightEnd i = Fin.last N)
    ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.rightEnd_last⟩⟩)).2

private lemma firstToLast_le_of_rightEnd_eq_last {N : ℕ} (G : DCGraph (N + 1))
    {i : Fin (N + 1)} (hi : G.rightEnd i = Fin.last N) : firstToLast G ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

private lemma mem_edges_last_iff_firstToLast_le {N : ℕ} (G : DCGraph (N + 1)) (i : Fin N) :
    DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈ G.edges ↔
      firstToLast G ≤ i.castSucc := by
  rw [DCGraph.mem_edges_iff_le_rightEnd, DirectedEdge.src_mk', DirectedEdge.dst_mk',
    Fin.last_le_iff]
  exact ⟨fun h ↦ firstToLast_le_of_rightEnd_eq_last G h,
    fun h ↦ le_antisymm (Fin.le_last _) ((rightEnd_firstToLast G) ▸ G.rightEnd_mono h)⟩

private lemma firstToLast_diff_le_one {N : ℕ} {G₁ G₂ : DCGraph (N + 1)}
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge (N + 1)))) :
    (firstToLast G₂).val ≤ (firstToLast G₁).val + 1 := by
  rw [← Finset.coe_symmDiff] at hanti
  by_contra! hgt
  have hlast_val : (Fin.last N).val = N := Fin.val_last N
  have h1_lt : firstToLast G₁ < Fin.last N :=
    Fin.lt_def.mpr (by have := (firstToLast G₂).isLt; omega)
  obtain ⟨i₁, hi₁⟩ := Fin.exists_castSucc_eq.mpr h1_lt.ne
  have hv₁ : i₁.val = (firstToLast G₁).val := by
    simpa [Fin.val_castSucc] using congrArg Fin.val hi₁
  let i₁' : Fin N := ⟨i₁.val + 1, by have := (firstToLast G₂).isLt; omega⟩
  let e₁ : DirectedEdge (N + 1) :=
    DirectedEdge.mk' i₁.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁)
  let e₂ : DirectedEdge (N + 1) :=
    DirectedEdge.mk' i₁'.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁')
  have he₁_1 : e₁ ∈ G₁.edges := (mem_edges_last_iff_firstToLast_le G₁ i₁).mpr (hi₁ ▸ le_rfl)
  have he₂_1 : e₂ ∈ G₁.edges := (mem_edges_last_iff_firstToLast_le G₁ i₁').mpr
    (Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp [i₁']; omega))
  have he₁_2 : e₁ ∉ G₂.edges := by
    rw [mem_edges_last_iff_firstToLast_le, not_le, hi₁]
    exact Fin.lt_def.mpr (by omega)
  have he₂_2 : e₂ ∉ G₂.edges := by
    rw [mem_edges_last_iff_firstToLast_le, not_le]
    exact Fin.lt_def.mpr (by rw [Fin.val_castSucc]; dsimp [i₁']; omega)
  have h1_sym : e₁ ∈ ((symmDiff G₁.edges G₂.edges : Finset _) : Set (DirectedEdge (N + 1))) :=
    Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inl ⟨he₁_1, he₁_2⟩))
  have h2_sym : e₂ ∈ ((symmDiff G₁.edges G₂.edges : Finset _) : Set (DirectedEdge (N + 1))) :=
    Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inl ⟨he₂_1, he₂_2⟩))
  have hne : e₂ ≠ e₁ := fun h ↦ by
    have hs := congrArg (fun x : DirectedEdge (N + 1) ↦ x.src.val) h
    simp only [e₁, e₂, DirectedEdge.src_mk', Fin.val_castSucc, i₁'] at hs
    omega
  have hle_e : e₂ ≤ e₁ := by
    rw [DirectedEdge.le_iff, DirectedEdge.src_mk', DirectedEdge.src_mk',
      DirectedEdge.dst_mk', DirectedEdge.dst_mk', Fin.le_def, Fin.val_castSucc, Fin.val_castSucc]
    refine ⟨by dsimp [i₁']; omega, le_rfl⟩
  exact hanti h2_sym h1_sym hne hle_e

private lemma edgeZFormula_lt_zFormula_zero_of_mem_inter {N : ℕ} {G₁ G₂ : DCGraph N}
    {w' : ParamSpace N} {hN : 0 < N}
    (heq : EdgeRelCond G₁ w' hN (symmDiff G₁.edges G₂.edges) (· = ·))
    (hgt : EdgeRelCond G₁ w' hN (G₁.maximalEdges ∩ G₂.edges) (· > ·))
    (hlt : EdgeRelCond G₁ w' hN (G₁.minimalMissingEdges \ G₂.edges) (· < ·))
    {e : DirectedEdge N} (he₁ : e ∈ G₁.edges) (he₂ : e ∈ G₂.edges) :
    edgeZFormula G₁ w' hN e < zFormula G₁ w' hN ⟨0, hN⟩ := by
  have hmax₁ : EdgeRelCond G₁ w' hN G₁.maximalEdges (· ≥ ·) := by
    rw [edgeRelCond_ge_iff]; intro d hd
    by_cases hd₂ : d ∈ G₂.edges
    · exact ((edgeRelCond_gt_iff _ _ _ _).mp hgt d (Finset.mem_inter.mpr ⟨hd, hd₂⟩)).le
    · exact ((edgeRelCond_eq_iff _ _ _ _).mp heq d
        (Finset.mem_symmDiff.mpr (Or.inl ⟨G₁.maximalEdges_subset_edges hd, hd₂⟩))).symm.le
  have hmin₁ : EdgeRelCond G₁ w' hN G₁.minimalMissingEdges (· ≤ ·) := by
    rw [edgeRelCond_le_iff]; intro d hd
    by_cases hd₂ : d ∈ G₂.edges
    · exact ((edgeRelCond_eq_iff _ _ _ _).mp heq d
        (Finset.mem_symmDiff.mpr
          (Or.inr ⟨hd₂, (DCGraph.mem_minimalMissingEdges_iff.mp hd).1⟩))).le
    · exact ((edgeRelCond_lt_iff _ _ _ _).mp hlt d (Finset.mem_sdiff.mpr ⟨hd, hd₂⟩)).le
  have hz_pos := zFormula_pos_of_edgeRelCond hmax₁ hmin₁
  obtain ⟨e', he'_max, hle⟩ := G₁.exists_mem_maximalEdges_ge he₁
  rcases eq_or_lt_of_le hle with rfl | hlt_e
  · by_cases he₂' : e ∈ G₂.edges
    · exact (edgeRelCond_gt_iff _ _ _ _).mp hgt e (Finset.mem_inter.mpr ⟨he'_max, he₂'⟩)
    · exact absurd he₂ he₂'
  · exact (edgeZFormula_strictMono_of_pos hz_pos hlt_e).trans_le
      ((edgeRelCond_ge_iff _ _ _ _).mp hmax₁ e' he'_max)

private lemma exists_strict_succ {N : ℕ} (hN1 : 1 < N)
    (ih : ∀ {H₁ H₂ : DCGraph N}, H₁ ≠ H₂ →
      IsAntichain (· ≤ ·) (symmDiff H₁.edges H₂.edges : Set (DirectedEdge N)) →
      ∃ w' : ParamSpace N,
        w' ∈ (frontier (paramRegion H₁ (Nat.zero_lt_of_lt hN1)) ∩
            frontier (paramRegion H₂ (Nat.zero_lt_of_lt hN1))) ∩
          { w'' : ParamSpace N |
            zParam w'' (Nat.zero_lt_of_lt hN1) ⟨0, Nat.zero_lt_of_lt hN1⟩ = 1 } ∧
        EdgeRelCond H₁ w' (Nat.zero_lt_of_lt hN1) (H₁.maximalEdges ∩ H₂.edges) (· > ·) ∧
        EdgeRelCond H₁ w' (Nat.zero_lt_of_lt hN1) (H₁.minimalMissingEdges \ H₂.edges) (· < ·))
    {G₁ G₂ : DCGraph (N + 1)} (hne : G₁ ≠ G₂)
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge (N + 1)))) :
    ∃ w : ParamSpace (N + 1),
      w ∈ (frontier (paramRegion G₁ (Nat.succ_pos N)) ∩
          frontier (paramRegion G₂ (Nat.succ_pos N))) ∩
        { w' : ParamSpace (N + 1) | zParam w' (Nat.succ_pos N) ⟨0, Nat.succ_pos N⟩ = 1 } ∧
      EdgeRelCond G₁ w (Nat.succ_pos N) (G₁.maximalEdges ∩ G₂.edges) (· > ·) ∧
      EdgeRelCond G₁ w (Nat.succ_pos N) (G₁.minimalMissingEdges \ G₂.edges) (· < ·) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hN1
  suffices hWLOG : ∀ {H₁ H₂ : DCGraph (N + 1)}, H₁ ≠ H₂ →
      IsAntichain (· ≤ ·) (symmDiff H₁.edges H₂.edges : Set (DirectedEdge (N + 1))) →
      firstToLast H₁ ≤ firstToLast H₂ →
      ∃ w : ParamSpace (N + 1),
        w ∈ (frontier (paramRegion H₁ (Nat.succ_pos N)) ∩
            frontier (paramRegion H₂ (Nat.succ_pos N))) ∩
          { w' : ParamSpace (N + 1) | zParam w' (Nat.succ_pos N) ⟨0, Nat.succ_pos N⟩ = 1 } ∧
        EdgeRelCond H₁ w (Nat.succ_pos N) (H₁.maximalEdges ∩ H₂.edges) (· > ·) ∧
        EdgeRelCond H₁ w (Nat.succ_pos N) (H₁.minimalMissingEdges \ H₂.edges) (· < ·) by
    rcases le_total (firstToLast G₁) (firstToLast G₂) with hle | hle
    · exact hWLOG hne hanti hle
    · have hanti' :
          IsAntichain (· ≤ ·) (symmDiff G₂.edges G₁.edges : Set (DirectedEdge (N + 1))) := by
        rwa [symmDiff_comm]
      obtain ⟨w, hw, hgt, hlt⟩ := hWLOG hne.symm hanti' hle
      exact ⟨w, strict_witness_symm hne.symm hanti' hw hgt hlt⟩
  clear hne hanti G₁ G₂
  intro G₁ G₂ hne hanti h_i12
  have hw'_ex : ∃ w' : ParamSpace N,
      EdgeRelCond G₁.restrictInit w' hN
        (symmDiff G₁.restrictInit.edges G₂.restrictInit.edges) (· = ·) ∧
      EdgeRelCond G₁.restrictInit w' hN
        (G₁.restrictInit.maximalEdges ∩ G₂.restrictInit.edges) (· > ·) ∧
      EdgeRelCond G₁.restrictInit w' hN
        (G₁.restrictInit.minimalMissingEdges \ G₂.restrictInit.edges) (· < ·) ∧
      zFormula G₁.restrictInit w' hN ⟨0, hN⟩ = 1 ∧
      (∀ k : Fin N, 0 < zFormula G₁.restrictInit w' hN k) := by
    by_cases hres : G₁.restrictInit = G₂.restrictInit
    · obtain ⟨w₀, hw₀⟩ := nonempty_interior_paramRegion N hN G₁.restrictInit
      let c : ℝ := (zFormula G₁.restrictInit w₀ hN ⟨0, hN⟩)⁻¹
      have hc : 0 < c := inv_pos.mpr (zFormula_zero_pos G₁.restrictInit w₀ hN)
      let w' := w₀.scaleLoc c hc
      obtain ⟨hmax₀, hmin₀⟩ := mem_interior_paramRegion_iff_edgeRelCond.mp hw₀
      have hmax' : EdgeRelCond G₁.restrictInit w' hN G₁.restrictInit.maximalEdges (· > ·) :=
        (edgeRelCond_scaleLoc_gt G₁.restrictInit c hc w₀ hN _).mpr hmax₀
      have hmin' :
          EdgeRelCond G₁.restrictInit w' hN G₁.restrictInit.minimalMissingEdges (· < ·) :=
        (edgeRelCond_scaleLoc_lt G₁.restrictInit c hc w₀ hN _).mpr hmin₀
      have hz0 : zFormula G₁.restrictInit w' hN ⟨0, hN⟩ = 1 := by
        rw [zFormula_scaleLoc, inv_mul_cancel₀ (zFormula_zero_pos G₁.restrictInit w₀ hN).ne']
      refine ⟨w', ?_, edgeRelCond_mono_set Finset.inter_subset_left hmax',
        edgeRelCond_mono_set Finset.sdiff_subset hmin', hz0, ?_⟩
      · rw [hres, symmDiff_self]; exact edgeRelCond_empty _ _ _ _
      · exact zFormula_pos_of_edgeRelCond
          (edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmax')
          (edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmin')
    · obtain ⟨w', hw', hgt', hlt'⟩ := ih hres (isAntichain_restrictInit hanti)
      obtain ⟨heq', hge', hle', hz0'⟩ :=
        (mem_frontier_inter_unitSpeed_iff_edgeRelCond hres (isAntichain_restrictInit hanti)).mp hw'
      have hmax' : EdgeRelCond G₁.restrictInit w' hN G₁.restrictInit.maximalEdges (· ≥ ·) := by
        rw [edgeRelCond_ge_iff]; intro e he
        by_cases he₂ : e ∈ G₂.restrictInit.edges
        · exact (edgeRelCond_ge_iff _ _ _ _).mp hge' e (Finset.mem_inter.mpr ⟨he, he₂⟩)
        · exact ((edgeRelCond_eq_iff _ _ _ _).mp heq' e
            (Finset.mem_symmDiff.mpr
              (Or.inl ⟨G₁.restrictInit.maximalEdges_subset_edges he, he₂⟩))).symm.le
      have hmin' :
          EdgeRelCond G₁.restrictInit w' hN G₁.restrictInit.minimalMissingEdges (· ≤ ·) := by
        rw [edgeRelCond_le_iff]; intro e he
        by_cases he₂ : e ∈ G₂.restrictInit.edges
        · exact ((edgeRelCond_eq_iff _ _ _ _).mp heq' e
            (Finset.mem_symmDiff.mpr
              (Or.inr ⟨he₂, (DCGraph.mem_minimalMissingEdges_iff.mp he).1⟩))).le
        · exact (edgeRelCond_le_iff _ _ _ _).mp hle' e (Finset.mem_sdiff.mpr ⟨he, he₂⟩)
      exact ⟨w', heq', hgt', hlt', hz0', zFormula_pos_of_edgeRelCond hmax' hmin'⟩
  obtain ⟨w', heq', hgt', hlt', hz0', hz'_pos⟩ := hw'_ex
  let lastN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  let z' := zFormula G₁.restrictInit w' hN
  let targetBound : Fin N → ℝ := fun i ↦
    w'.loc lastN + w'.cum lastN * (z' ⟨0, hN⟩ - ∑ k : Fin N with i < k, z' k)
  have htarget_strictMono : StrictMono targetBound := fun a b hab ↦ by
    dsimp [targetBound]
    have hsub : (Finset.univ.filter fun k : Fin N ↦ b < k) ⊂
        (Finset.univ.filter fun k : Fin N ↦ a < k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk ↦ ?_, fun h ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hab.trans hk
      · have hb_mem : b ∈ Finset.univ.filter fun k : Fin N ↦ a < k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        rw [← h, Finset.mem_filter] at hb_mem
        exact (lt_irrefl b) hb_mem.2
    have hsum_lt : (∑ k : Fin N with b < k, z' k) < ∑ k : Fin N with a < k, z' k :=
      Finset.sum_lt_sum_of_subset hsub.subset
        (i := b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) (by simp)
        (hz'_pos b) (fun k _ _ ↦ (hz'_pos k).le)
    have hmul_lt : w'.cum lastN * (z' ⟨0, hN⟩ - ∑ k : Fin N with a < k, z' k) <
        w'.cum lastN * (z' ⟨0, hN⟩ - ∑ k : Fin N with b < k, z' k) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_left hsum_lt _) (w'.cum_pos lastN)
    linarith
  have htarget_gt_loc : ∀ (i : Fin N),
      (∀ hi : i < lastN,
        DirectedEdge.mk' i lastN hi ∈ G₁.restrictInit.edges ∩ G₂.restrictInit.edges) →
      w'.loc lastN < targetBound i := fun i hmem ↦ by
    dsimp [targetBound]
    rw [lt_add_iff_pos_right]
    refine mul_pos (w'.cum_pos lastN) (sub_pos.mpr ?_)
    rcases eq_or_lt_of_le (Fin.le_def.mpr (by have := i.isLt; dsimp [lastN]; omega) : i ≤ lastN)
        with rfl | hilt
    · have hempty : (Finset.univ.filter fun k : Fin N ↦ lastN < k) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.lt_def]; have := k.isLt; dsimp [lastN]; omega
      rw [hempty, Finset.sum_empty]
      exact hz'_pos ⟨0, hN⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (hmem hilt)
      have hlt_edge := edgeZFormula_lt_zFormula_zero_of_mem_inter heq' hgt' hlt' h1 h2
      have hsum_eq : (∑ k : Fin N with i < k, z' k) =
          edgeZFormula G₁.restrictInit w' hN (DirectedEdge.mk' i lastN hilt) := by
        rw [edgeZFormula_eq_sum]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, DirectedEdge.src_mk',
          DirectedEdge.dst_mk', Fin.le_def]
        have := k.isLt; dsimp [lastN]; omega
      rwa [hsum_eq]
  have hi_diff := firstToLast_diff_le_one hanti
  have ha_N_ex : ∃ a_N : ℝ, w'.loc lastN < a_N ∧
      (∀ i : Fin N,
        DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈
          symmDiff G₁.edges G₂.edges → a_N = targetBound i) ∧
      (∀ i : Fin N,
        DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈
          G₁.maximalEdges ∩ G₂.edges → a_N < targetBound i) ∧
      (∀ i : Fin N,
        DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈
          G₁.minimalMissingEdges \ G₂.edges → targetBound i < a_N) := by
    by_cases heq_i : firstToLast G₁ = firstToLast G₂
    · by_cases hlast : firstToLast G₁ = Fin.last N
      · have hsym_last : ∀ i : Fin N,
            DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∉
              symmDiff G₁.edges G₂.edges := by
          intro i hmem
          rw [Finset.mem_symmDiff, mem_edges_last_iff_firstToLast_le,
            mem_edges_last_iff_firstToLast_le, ← heq_i, hlast] at hmem
          rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Fin.castSucc_lt_last i).not_ge h
        have hmax_last : ∀ i : Fin N,
            DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∉
              G₁.maximalEdges ∩ G₂.edges := by
          intro i hmem
          have h1 := (Finset.mem_inter.mp hmem).2
          rw [mem_edges_last_iff_firstToLast_le, ← heq_i, hlast] at h1
          exact (Fin.castSucc_lt_last i).not_ge h1
        let a_N := max (w'.loc lastN) (targetBound lastN) + 1
        refine ⟨a_N, by linarith [le_max_left (w'.loc lastN) (targetBound lastN)],
          fun i h ↦ absurd h (hsym_last i), fun i h ↦ absurd h (hmax_last i), fun i h ↦ ?_⟩
        have hle_i : targetBound i ≤ targetBound lastN := htarget_strictMono.monotone
          (Fin.le_def.mpr (by have := i.isLt; dsimp [lastN]; omega))
        linarith [le_max_right (w'.loc lastN) (targetBound lastN)]
      · obtain ⟨i₁, hi₁⟩ := Fin.exists_castSucc_eq.mpr hlast
        have htb : w'.loc lastN < targetBound i₁ := htarget_gt_loc i₁ fun hilt ↦ by
          have he₁_big : DirectedEdge.mk' i₁.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁) ∈
              G₁.edges := (mem_edges_last_iff_firstToLast_le G₁ i₁).mpr (hi₁ ▸ le_rfl)
          have he₂_big : DirectedEdge.mk' i₁.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁) ∈
              G₂.edges := (mem_edges_last_iff_firstToLast_le G₂ i₁).mpr (heq_i ▸ hi₁ ▸ le_rfl)
          have hle_e : (DirectedEdge.mk' i₁ lastN hilt).castSucc ≤
              DirectedEdge.mk' i₁.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁) := by
            rw [DirectedEdge.le_iff, DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
              DirectedEdge.src_mk', DirectedEdge.dst_mk', DirectedEdge.src_mk',
              DirectedEdge.dst_mk']
            exact ⟨le_rfl, Fin.le_last _⟩
          exact Finset.mem_inter.mpr
            ⟨DCGraph.mem_edges_restrictInit.mpr (G₁.lower' hle_e he₁_big),
              DCGraph.mem_edges_restrictInit.mpr (G₂.lower' hle_e he₂_big)⟩
        have hsym_last : ∀ i : Fin N,
            DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∉
              symmDiff G₁.edges G₂.edges := by
          intro i hmem
          rw [Finset.mem_symmDiff, mem_edges_last_iff_firstToLast_le,
            mem_edges_last_iff_firstToLast_le, ← heq_i] at hmem
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
        have hmax_eq : ∀ i : Fin N,
            DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈
              G₁.maximalEdges ∩ G₂.edges → i = i₁ := by
          intro i hmem
          have hm := (Finset.mem_inter.mp hmem).1
          rw [DCGraph.mem_maximalEdges_iff] at hm
          have h1 := (mem_edges_last_iff_firstToLast_le G₁ i₁).mpr (hi₁ ▸ le_rfl)
          have h2 := (mem_edges_last_iff_firstToLast_le G₁ i).mp hm.1
          have hle_e : DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ≤
              DirectedEdge.mk' i₁.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁) := by
            rw [DirectedEdge.le_iff, DirectedEdge.src_mk', DirectedEdge.src_mk',
              DirectedEdge.dst_mk', DirectedEdge.dst_mk']
            exact ⟨hi₁ ▸ h2, le_rfl⟩
          have heq_e := hm.2 _ h1 hle_e
          exact Fin.castSucc_inj.mp (by simpa using (congrArg DirectedEdge.src heq_e).symm)
        have hmin_lt : ∀ i : Fin N,
            DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈
              G₁.minimalMissingEdges \ G₂.edges → i < i₁ := by
          intro i hmem
          have hm := (DCGraph.mem_minimalMissingEdges_iff.mp (Finset.mem_sdiff.mp hmem).1).1
          rw [mem_edges_last_iff_firstToLast_le, not_le, ← hi₁, Fin.castSucc_lt_castSucc_iff] at hm
          exact hm
        by_cases hi₁0 : i₁.val = 0
        · refine ⟨(w'.loc lastN + targetBound i₁) / 2, by linarith,
            fun i h ↦ absurd h (hsym_last i), fun i h ↦ by rw [hmax_eq i h]; linarith,
            fun i h ↦ by have hlt := hmin_lt i h; have := Fin.lt_def.mp hlt; omega⟩
        · let ip : Fin N := ⟨i₁.val - 1, by omega⟩
          have hip_lt : ip < i₁ := Fin.lt_def.mpr (by dsimp [ip]; omega)
          have hL : max (w'.loc lastN) (targetBound ip) < targetBound i₁ :=
            max_lt htb (htarget_strictMono hip_lt)
          let a_N := (max (w'.loc lastN) (targetBound ip) + targetBound i₁) / 2
          refine ⟨a_N,
            (le_max_left (w'.loc lastN) (targetBound ip)).trans_lt (by dsimp [a_N]; linarith [hL]),
            fun i h ↦ absurd h (hsym_last i),
            fun i h ↦ by rw [hmax_eq i h]; dsimp [a_N]; linarith [hL],
            fun i h ↦ ?_⟩
          have hle_ip : i ≤ ip := Fin.le_def.mpr
            (by have := Fin.lt_def.mp (hmin_lt i h); dsimp [ip]; omega)
          exact (htarget_strictMono.monotone hle_ip).trans_lt
            ((le_max_right (w'.loc lastN) (targetBound ip)).trans_lt
              (by dsimp [a_N]; linarith [hL]))
    · have hlt_i : firstToLast G₁ < firstToLast G₂ := lt_of_le_of_ne h_i12 heq_i
      have h1_lt : firstToLast G₁ < Fin.last N := hlt_i.trans_le (Fin.le_last _)
      obtain ⟨i₁, hi₁⟩ := Fin.exists_castSucc_eq.mpr h1_lt.ne
      have hi₂_val : (firstToLast G₂).val = i₁.val + 1 := by
        have hv₁ := congrArg Fin.val hi₁
        rw [Fin.val_castSucc] at hv₁
        have hv_lt := Fin.lt_def.mp hlt_i
        omega
      have htb : w'.loc lastN < targetBound i₁ := htarget_gt_loc i₁ fun hilt ↦ by
        let e_big : DirectedEdge (N + 1) :=
          DirectedEdge.mk' i₁.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁)
        have he₁_big : e_big ∈ G₁.edges :=
          (mem_edges_last_iff_firstToLast_le G₁ i₁).mpr (hi₁ ▸ le_rfl)
        have he₂_big : e_big ∉ G₂.edges := by
          rw [mem_edges_last_iff_firstToLast_le, not_le, hi₁]; exact hlt_i
        have he_big_sym : e_big ∈ (symmDiff G₁.edges G₂.edges : Set (DirectedEdge (N + 1))) := by
          rw [← Finset.coe_symmDiff]
          exact Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inl ⟨he₁_big, he₂_big⟩))
        let e_small : DirectedEdge N := DirectedEdge.mk' i₁ lastN hilt
        have he₁_sm : e_small ∈ G₁.restrictInit.edges := by
          rw [DCGraph.mem_edges_restrictInit]
          refine G₁.lower' ?_ he₁_big
          rw [DirectedEdge.le_iff, DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
            DirectedEdge.src_mk', DirectedEdge.dst_mk', DirectedEdge.src_mk', DirectedEdge.dst_mk']
          exact ⟨le_rfl, Fin.le_last _⟩
        have he₂_sm : e_small ∈ G₂.restrictInit.edges := by
          by_contra hn2
          have hc_mem : e_small.castSucc ∈
              (symmDiff G₁.edges G₂.edges : Set (DirectedEdge (N + 1))) := by
            rw [← Finset.coe_symmDiff]
            exact Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inl
              ⟨DCGraph.mem_edges_restrictInit.mp he₁_sm,
                fun h ↦ hn2 (DCGraph.mem_edges_restrictInit.mpr h)⟩))
          have hne_e : e_small.castSucc ≠ e_big := fun h ↦ by
            have hd := congrArg (fun x : DirectedEdge (N + 1) ↦ x.dst.val) h
            simp only [e_small, e_big, DirectedEdge.dst_castSucc, DirectedEdge.dst_mk',
              Fin.val_castSucc, Fin.val_last, lastN] at hd
            omega
          have hle_e : e_small.castSucc ≤ e_big := by
            rw [DirectedEdge.le_iff, DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
              DirectedEdge.src_mk', DirectedEdge.dst_mk', DirectedEdge.src_mk',
              DirectedEdge.dst_mk']
            exact ⟨le_rfl, Fin.le_last _⟩
          exact hanti hc_mem he_big_sym hne_e hle_e
        exact Finset.mem_inter.mpr ⟨he₁_sm, he₂_sm⟩
      have hsym_eq : ∀ i : Fin N,
          DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈
            symmDiff G₁.edges G₂.edges → i = i₁ := by
        intro i hmem
        rw [Finset.mem_symmDiff, mem_edges_last_iff_firstToLast_le,
          mem_edges_last_iff_firstToLast_le] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := Fin.le_def.mp h1; have hv2 := Fin.lt_def.mp (not_le.mp h2)
          have hvi := congrArg Fin.val hi₁
          rw [Fin.val_castSucc] at hvi
          rw [Fin.val_castSucc] at hv1 hv2
          exact Fin.ext (by omega)
        · exact absurd (h_i12.trans h1) h2
      have hmax_empty : ∀ i : Fin N,
          DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∉
            G₁.maximalEdges ∩ G₂.edges := by
        intro i hmem
        rcases Finset.mem_inter.mp hmem with ⟨hm, h2⟩
        rw [DCGraph.mem_maximalEdges_iff] at hm
        have h1 := (mem_edges_last_iff_firstToLast_le G₁ i₁).mpr (hi₁ ▸ le_rfl)
        have hle_e : DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ≤
            DirectedEdge.mk' i₁.castSucc (Fin.last N) (Fin.castSucc_lt_last i₁) := by
          rw [DirectedEdge.le_iff, DirectedEdge.src_mk', DirectedEdge.src_mk',
            DirectedEdge.dst_mk', DirectedEdge.dst_mk']
          exact ⟨hi₁ ▸ ((mem_edges_last_iff_firstToLast_le G₁ i).mp hm.1), le_rfl⟩
        have heq_e := hm.2 _ h1 hle_e
        have heq_i : i = i₁ :=
          Fin.castSucc_inj.mp (by simpa using (congrArg DirectedEdge.src heq_e).symm)
        rw [heq_i, mem_edges_last_iff_firstToLast_le, hi₁] at h2
        exact hlt_i.not_ge h2
      have hmin_lt : ∀ i : Fin N,
          DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) ∈
            G₁.minimalMissingEdges \ G₂.edges → i < i₁ := by
        intro i hmem
        have hm := (DCGraph.mem_minimalMissingEdges_iff.mp (Finset.mem_sdiff.mp hmem).1).1
        rw [mem_edges_last_iff_firstToLast_le, not_le, ← hi₁, Fin.castSucc_lt_castSucc_iff] at hm
        exact hm
      refine ⟨targetBound i₁, htb, fun i h ↦ by rw [hsym_eq i h],
        fun i h ↦ absurd h (hmax_empty i), fun i h ↦ htarget_strictMono (hmin_lt i h)⟩
  obtain ⟨a_N, ha_N_gt, ha_sym, ha_max, ha_min⟩ := ha_N_ex
  let a₀ : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w'.loc a_N
  let p₀ : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w'.rate 0
  have ha₀_pos : ∀ k : Fin (N + 1), 0 < a₀ k := Fin.lastCases
    (by dsimp [a₀]; rw [Fin.snoc_last]; exact (w'.loc_pos lastN).trans ha_N_gt)
    (fun j ↦ by dsimp [a₀]; rw [Fin.snoc_castSucc]; exact w'.loc_pos j)
  have ha₀_mono : StrictMono a₀ := by
    intro a b hab
    refine Fin.lastCases (motive := fun x ↦ a < x → a₀ a < a₀ x)
      (fun ha_lt ↦ ?_) (fun j ha_lt ↦ ?_) b hab
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr ha_lt.ne
      rw [← hi]; dsimp [a₀]; rw [Fin.snoc_castSucc, Fin.snoc_last]
      have hle_i : i ≤ lastN := Fin.le_def.mpr (by have := i.isLt; dsimp [lastN]; omega)
      exact (w'.loc_strictMono.monotone hle_i).trans_lt ha_N_gt
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (ha_lt.trans (Fin.castSucc_lt_last j)).ne
      rw [← hi]; dsimp [a₀]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact w'.loc_strictMono (Fin.castSucc_lt_castSucc_iff.mp (hi.symm ▸ ha_lt))
  let d₀ : Fin (N + 1) → ℝ := stepDist a₀
  have hd₀_pos : ∀ l : Fin (N + 1), 0 < d₀ l :=
    stepDist_pos_of_pos_of_strictMono ha₀_pos ha₀_mono
  have ha₀_init : initVec a₀ = w'.loc := by ext j; simp [a₀]
  have hp₀_init : initVec p₀ = w'.rate := by ext j; simp [p₀]
  have hp₀_last : p₀ (Fin.last N) = 0 := Fin.snoc_last _ _
  have hp₀_pos0 : 0 < p₀ ⟨0, Nat.succ_pos N⟩ := by
    change 0 < Fin.snoc (α := fun _ ↦ ℝ) w'.rate 0 (⟨0, hN⟩ : Fin N).castSucc
    rw [Fin.snoc_castSucc]; exact w'.rate_pos ⟨0, hN⟩
  have hp₀_nn : ∀ m : Fin (N + 1), 0 ≤ p₀ m := Fin.lastCases
    (by dsimp [p₀]; rw [Fin.snoc_last])
    (fun j ↦ by dsimp [p₀]; rw [Fin.snoc_castSucc]; exact (w'.rate_pos j).le)
  have hz₀_0 : zRaw G₁ (Nat.succ_pos N) a₀ p₀ ⟨0, Nat.succ_pos N⟩ = 1 := by
    have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
    rw [h0, zRaw_castSucc_of_last_eq_zero G₁ hN a₀ hp₀_last ⟨0, hN⟩, ha₀_init, hp₀_init,
      ← zFormula_def]
    exact hz0'
  have hlast_eval : ∀ i : Fin N,
      edgeZRaw G₁ (Nat.succ_pos N) a₀ p₀
          (DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i)) =
        z' ⟨0, hN⟩ + (a_N - targetBound i) / w'.cum lastN := fun i ↦ by
    rw [edgeZRaw_last_of_last_eq_zero G₁ hN a₀ hp₀_last i, ha₀_init, hp₀_init]
    have hstep_last : stepDist a₀ (Fin.last N) = a_N - w'.loc lastN := by
      have hlast_eq : (Fin.last N : Fin (N + 1)) = lastN.succ :=
        Fin.ext (by simp [lastN]; omega)
      rw [hlast_eq, stepDist_succ, ← hlast_eq]
      dsimp [a₀]; rw [Fin.snoc_last, Fin.snoc_castSucc]
    have hlastN : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N) = lastN := rfl
    have hsum_raw : (∑ k : Fin N with i < k, zRaw G₁.restrictInit hN w'.loc w'.rate k) =
        ∑ k : Fin N with i < k, z' k :=
      Finset.sum_congr rfl fun k _ ↦ (zFormula_def G₁.restrictInit w' hN k).symm
    rw [hstep_last, hlastN, w'.cumRate_rate, hsum_raw]
    have hq_ne : w'.cum lastN ≠ 0 := (w'.cum_pos lastN).ne'
    dsimp [targetBound]
    field_simp [hq_ne]
    ring
  have hraw_sym : ∀ e ∈ symmDiff G₁.edges G₂.edges,
      edgeZRaw G₁ (Nat.succ_pos N) a₀ p₀ e =
        zRaw G₁ (Nat.succ_pos N) a₀ p₀ ⟨0, Nat.succ_pos N⟩ := by
    intro e he
    by_cases hdst : e.dst = Fin.last N
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (hdst ▸ e.src_lt_dst).ne
      have he_eq : e = DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) :=
        DirectedEdge.ext (by rw [DirectedEdge.src_mk', hi]) (by rw [DirectedEdge.dst_mk', hdst])
      rw [he_eq] at he ⊢
      rw [hlast_eval i, ha_sym i he, sub_self, zero_div, add_zero, hz₀_0]
      exact hz0'
    · obtain ⟨e', he'_eq⟩ := exists_castSucc_of_dst_ne_last e hdst
      rw [← he'_eq] at he ⊢
      have he'_sym : e' ∈ symmDiff G₁.restrictInit.edges G₂.restrictInit.edges := by
        rw [Finset.mem_symmDiff] at he ⊢
        simpa only [DCGraph.mem_edges_restrictInit] using he
      have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
      rw [edgeZRaw_castSucc_of_last_eq_zero G₁ hN a₀ hp₀_last e', h0,
        zRaw_castSucc_of_last_eq_zero G₁ hN a₀ hp₀_last ⟨0, hN⟩, ha₀_init, hp₀_init,
        ← edgeZFormula_def, ← zFormula_def]
      exact ((edgeRelCond_eq_iff _ _ _ _).mp heq' e' he'_sym).symm
  have hraw_max : ∀ e ∈ G₁.maximalEdges ∩ G₂.edges,
      edgeZRaw G₁ (Nat.succ_pos N) a₀ p₀ e <
        zRaw G₁ (Nat.succ_pos N) a₀ p₀ ⟨0, Nat.succ_pos N⟩ := by
    intro e he
    by_cases hdst : e.dst = Fin.last N
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (hdst ▸ e.src_lt_dst).ne
      have he_eq : e = DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) :=
        DirectedEdge.ext (by rw [DirectedEdge.src_mk', hi]) (by rw [DirectedEdge.dst_mk', hdst])
      rw [he_eq] at he ⊢
      rw [hlast_eval i, hz₀_0]
      dsimp [z']; rw [hz0']
      have hlt_b := ha_max i he
      have hdiv_neg : (a_N - targetBound i) / w'.cum lastN < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hlt_b) (w'.cum_pos lastN)
      linarith
    · obtain ⟨e', he'_eq⟩ := exists_castSucc_of_dst_ne_last e hdst
      rw [← he'_eq] at he ⊢
      rcases Finset.mem_inter.mp he with ⟨hm, h2⟩
      have he'_mem : e' ∈ G₁.restrictInit.maximalEdges ∩ G₂.restrictInit.edges :=
        Finset.mem_inter.mpr ⟨restrictInit_mem_maximalEdges hm,
          DCGraph.mem_edges_restrictInit.mpr h2⟩
      have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
      rw [edgeZRaw_castSucc_of_last_eq_zero G₁ hN a₀ hp₀_last e', h0,
        zRaw_castSucc_of_last_eq_zero G₁ hN a₀ hp₀_last ⟨0, hN⟩, ha₀_init, hp₀_init,
        ← edgeZFormula_def, ← zFormula_def]
      exact (edgeRelCond_gt_iff _ _ _ _).mp hgt' e' he'_mem
  have hraw_min : ∀ e ∈ G₁.minimalMissingEdges \ G₂.edges,
      zRaw G₁ (Nat.succ_pos N) a₀ p₀ ⟨0, Nat.succ_pos N⟩ <
        edgeZRaw G₁ (Nat.succ_pos N) a₀ p₀ e := by
    intro e he
    by_cases hdst : e.dst = Fin.last N
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (hdst ▸ e.src_lt_dst).ne
      have he_eq : e = DirectedEdge.mk' i.castSucc (Fin.last N) (Fin.castSucc_lt_last i) :=
        DirectedEdge.ext (by rw [DirectedEdge.src_mk', hi]) (by rw [DirectedEdge.dst_mk', hdst])
      rw [he_eq] at he ⊢
      rw [hlast_eval i, hz₀_0]
      dsimp [z']; rw [hz0']
      have hgt_b := ha_min i he
      have hdiv_pos : 0 < (a_N - targetBound i) / w'.cum lastN :=
        div_pos (sub_pos.mpr hgt_b) (w'.cum_pos lastN)
      linarith
    · obtain ⟨e', he'_eq⟩ := exists_castSucc_of_dst_ne_last e hdst
      rw [← he'_eq] at he ⊢
      rcases Finset.mem_sdiff.mp he with ⟨hm, h2⟩
      have he'_mem : e' ∈ G₁.restrictInit.minimalMissingEdges \ G₂.restrictInit.edges :=
        Finset.mem_sdiff.mpr ⟨restrictInit_mem_minimalMissingEdges hm,
          fun h ↦ h2 (DCGraph.mem_edges_restrictInit.mp h)⟩
      have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
      rw [edgeZRaw_castSucc_of_last_eq_zero G₁ hN a₀ hp₀_last e', h0,
        zRaw_castSucc_of_last_eq_zero G₁ hN a₀ hp₀_last ⟨0, hN⟩, ha₀_init, hp₀_init,
        ← zFormula_def, ← edgeZFormula_def]
      exact (edgeRelCond_lt_iff _ _ _ _).mp hlt' e' he'_mem
  let A := symmDiff G₁.edges G₂.edges
  have hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge (N + 1))) := by
    rw [Finset.coe_symmDiff]
    exact src_injective_on_symmDiff_of_isAntichain hanti
  let p_t : ℝ → Fin (N + 1) → ℝ := fun t ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t
  let d_t : ℝ → Fin (N + 1) → ℝ := fun t ↦
    solveStepRaw G₁ (Nat.succ_pos N) A (p_t t) 1 (fun _ ↦ 1) d₀
  have hd_zero : d_t 0 = d₀ := by
    symm
    refine (eq_solveStepRaw_iff G₁ (Nat.succ_pos N) hInj hp₀_pos0 hp₀_nn 1
      (fun _ ↦ 1) d₀ d₀).mp ⟨fun _ _ _ ↦ rfl, ?_, fun e heA ↦ ?_⟩
    · rw [← zRaw_zero_eq_sum_f1CoeffRaw G₁ (Nat.succ_pos N) a₀ p₀, hz₀_0]
    · rw [← tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw G₁ (Nat.succ_pos N) a₀ hp₀_pos0 hp₀_nn e,
        (tildeEdgeZRaw_eq_zRaw_zero_iff G₁ (Nat.succ_pos N) a₀ hp₀_pos0 hp₀_nn e).mpr
          (hraw_sym e heA), hz₀_0]
  have hd_cont : ContinuousOn d_t (Ici 0) := by
    let Φ : ℝ → (Fin (N + 1) → ℝ) × ℝ × (DirectedEdge (N + 1) → ℝ) × (Fin (N + 1) → ℝ) :=
      fun t ↦ (p_t t, 1, fun _ ↦ 1, d₀)
    have hΦ_cont : Continuous Φ := by
      refine (continuous_pi (Fin.lastCases ?_ fun j ↦ ?_)).prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_const))
      · change Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t (Fin.last N))
        simp_rw [Fin.snoc_last]; exact continuous_id
      · change Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t j.castSucc)
        simp_rw [Fin.snoc_castSucc]; exact continuous_const
    refine (continuousOn_solveStepRaw_boundary G₁ (by omega : 1 < N + 1) A).comp
      hΦ_cont.continuousOn fun t ht ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_)
    · rw [ite_eq_right (by rw [Fin.val_last]; omega)]
      dsimp [Φ, p_t]; rw [Fin.snoc_last]; exact ht
    · rw [ite_eq_left (by rw [Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt)]
      dsimp [Φ, p_t]; rw [Fin.snoc_castSucc]; exact w'.rate_pos j
  have hd_tend : Tendsto d_t (𝓝[>] (0 : ℝ)) (𝓝 d₀) := by
    have ht_ge : Tendsto d_t (𝓝[≥] (0 : ℝ)) (𝓝 (d_t 0)) :=
      (hd_cont 0 le_rfl).tendsto
    rw [hd_zero] at ht_ge
    exact ht_ge.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  let a_t : ℝ → Fin (N + 1) → ℝ := fun t ↦ partialSumDist (d_t t)
  have ha_tend : Tendsto a_t (𝓝[>] (0 : ℝ)) (𝓝 a₀) := by
    have ha0_eq : partialSumDist d₀ = a₀ := partialSumDist_stepDist a₀
    rw [← ha0_eq]
    exact continuous_partialSumDist.continuousAt.tendsto.comp hd_tend
  have hp_tend : Tendsto p_t (𝓝[>] (0 : ℝ)) (𝓝 p₀) := by
    have hc_p : Continuous p_t := continuous_pi (Fin.lastCases
      (by change Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t (Fin.last N))
          simp_rw [Fin.snoc_last]; exact continuous_id)
      (fun j ↦ by change Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t j.castSucc)
                  simp_rw [Fin.snoc_castSucc]; exact continuous_const))
    exact hc_p.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let B : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
    {ap | ∀ j : Fin (N + 1), if j.val + 1 < N + 1 then 0 < ap.2 j else 0 ≤ ap.2 j}
  have hap_tend : Tendsto (fun t ↦ (a_t t, p_t t)) (𝓝[>] (0 : ℝ)) (𝓝[B] (a₀, p₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ha_tend.prodMk_nhds hp_tend) ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    refine Fin.lastCases ?_ (fun j ↦ ?_)
    · rw [ite_eq_right (by rw [Fin.val_last]; omega)]
      dsimp [p_t]; rw [Fin.snoc_last]; exact ht.le
    · rw [ite_eq_left (by rw [Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt)]
      dsimp [p_t]; rw [Fin.snoc_castSucc]; exact w'.rate_pos j
  have h0_inB : (a₀, p₀) ∈ B := Fin.lastCases
    (by rw [ite_eq_right (by rw [Fin.val_last]; omega)]; exact hp₀_last.ge)
    (fun j ↦ by rw [ite_eq_left (by rw [Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt)]
                dsimp [p₀]; rw [Fin.snoc_castSucc]; exact w'.rate_pos j)
  have hd_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ l : Fin (N + 1), 0 < d_t t l :=
    Filter.eventually_all.mpr fun l ↦
      ((tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
        ((continuous_apply l).continuousAt.tendsto.comp hd_tend) (hd₀_pos l)).mono fun _ h ↦ h
  have hmax_ev : ∀ e : DirectedEdge (N + 1), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      e ∈ G₁.maximalEdges ∩ G₂.edges →
        edgeZRaw G₁ (Nat.succ_pos N) (a_t t) (p_t t) e <
          zRaw G₁ (Nat.succ_pos N) (a_t t) (p_t t) ⟨0, Nat.succ_pos N⟩ := fun e ↦ by
    by_cases he : e ∈ G₁.maximalEdges ∩ G₂.edges
    · have hz_tend := (continuousOn_zRaw_boundary G₁ (by omega : 1 < N + 1)
          ⟨0, Nat.succ_pos N⟩ (a₀, p₀) h0_inB).tendsto.comp hap_tend
      have hez_tend := (continuousOn_edgeZRaw_boundary G₁ (by omega : 1 < N + 1) e
          (a₀, p₀) h0_inB).tendsto.comp hap_tend
      exact (hez_tend.eventually_lt hz_tend (hraw_max e he)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h he
  have hmin_ev : ∀ e : DirectedEdge (N + 1), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      e ∈ G₁.minimalMissingEdges \ G₂.edges →
        zRaw G₁ (Nat.succ_pos N) (a_t t) (p_t t) ⟨0, Nat.succ_pos N⟩ <
          edgeZRaw G₁ (Nat.succ_pos N) (a_t t) (p_t t) e := fun e ↦ by
    by_cases he : e ∈ G₁.minimalMissingEdges \ G₂.edges
    · have hz_tend := (continuousOn_zRaw_boundary G₁ (by omega : 1 < N + 1)
          ⟨0, Nat.succ_pos N⟩ (a₀, p₀) h0_inB).tendsto.comp hap_tend
      have hez_tend := (continuousOn_edgeZRaw_boundary G₁ (by omega : 1 < N + 1) e
          (a₀, p₀) h0_inB).tendsto.comp hap_tend
      exact (hz_tend.eventually_lt hez_tend (hraw_min e he)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h he
  obtain ⟨t, ht_pos, hd_pos, ht_max, ht_min⟩ :=
    (eventually_mem_nhdsWithin.and (hd_pos_ev.and
      ((Filter.eventually_all.mpr hmax_ev).and (Filter.eventually_all.mpr hmin_ev)))).exists
  change 0 < t at ht_pos
  have hp_pos : ∀ m : Fin (N + 1), 0 < p_t t m := Fin.lastCases
    (by dsimp [p_t]; rw [Fin.snoc_last]; exact ht_pos)
    (fun j ↦ by dsimp [p_t]; rw [Fin.snoc_castSucc]; exact w'.rate_pos j)
  let w := ParamSpace.ofStepRate (d_t t) (p_t t) hd_pos hp_pos
  have hsol := zRaw_and_tildeEdgeZRaw_solveStepRaw G₁ (Nat.succ_pos N) hInj
    (hp_pos ⟨0, Nat.succ_pos N⟩) (fun m ↦ (hp_pos m).le) 1 (fun _ ↦ 1) d₀
  have hz0_w : zFormula G₁ w (Nat.succ_pos N) ⟨0, Nat.succ_pos N⟩ = 1 := by
    rw [zFormula_ofStepRate]; exact hsol.1
  have heq_w : EdgeRelCond G₁ w (Nat.succ_pos N) A (· = ·) := by
    rw [edgeRelCond_eq_iff]; intro e heA
    have hte : tildeEdgeZFormula G₁ w (Nat.succ_pos N) e =
        zFormula G₁ w (Nat.succ_pos N) ⟨0, Nat.succ_pos N⟩ := by
      rw [tildeEdgeZFormula_def, ParamSpace.ofStepRate_loc, ParamSpace.ofStepRate_rate,
        hz0_w]
      exact hsol.2 e heA
    exact ((tildeEdgeZFormula_eq_zFormula_zero_iff G₁ w (Nat.succ_pos N) e).mp hte).symm
  have hmax_w : EdgeRelCond G₁ w (Nat.succ_pos N) (G₁.maximalEdges ∩ G₂.edges) (· > ·) := by
    rw [edgeRelCond_gt_iff]; intro e he
    rw [edgeZFormula_ofStepRate, zFormula_ofStepRate]
    exact ht_max e he
  have hmin_w : EdgeRelCond G₁ w (Nat.succ_pos N) (G₁.minimalMissingEdges \ G₂.edges) (· < ·) := by
    rw [edgeRelCond_lt_iff]; intro e he
    rw [zFormula_ofStepRate, edgeZFormula_ofStepRate]
    exact ht_min e he
  have hw_mem := (mem_frontier_inter_unitSpeed_iff_edgeRelCond hne hanti).mpr
    ⟨heq_w, edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmax_w,
      edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmin_w, hz0_w⟩
  exact ⟨w, hw_mem, hmax_w, hmin_w⟩

/-- **Refined Step 2:** When `0 < N`, `G₁ ≠ G₂`, and
`symmDiff G₁.edges G₂.edges` is an antichain, there exists a parameter point `w` in the common
unit-speed boundary `(frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)) ∩ {z₁ = 1}`
satisfying strict inequalities `(C_{m(G₁) ∩ E(G₂)}^>)` and `(C_{M(G₁) \ E(G₂)}^<)`. -/
theorem exists_strict_frontier_inter_unitSpeed_of_isAntichain :
    ∀ {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N},
      G₁ ≠ G₂ →
      IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) →
      ∃ w : ParamSpace N,
        w ∈ (frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)) ∩
          { w' : ParamSpace N | zParam w' hN ⟨0, hN⟩ = 1 } ∧
        EdgeRelCond G₁ w hN (G₁.maximalEdges ∩ G₂.edges) (· > ·) ∧
        EdgeRelCond G₁ w hN (G₁.minimalMissingEdges \ G₂.edges) (· < ·)
  | 0, _, _, hN, _, _ => absurd hN (Nat.lt_irrefl 0)
  | 1, G₁, G₂, _, hne, _ => by
    exfalso; apply hne; apply DCGraph.ext; ext e
    exact absurd (Fin.lt_def.mp e.src_lt_dst) (by have := e.src.isLt; have := e.dst.isLt; omega)
  | 2, _, _, _, hne, _ => exists_strict_two hne
  | N + 3, G₁, G₂, _, hne, hanti =>
    exists_strict_succ (by omega : 1 < N + 2)
      (fun hne' hanti' ↦ exists_strict_frontier_inter_unitSpeed_of_isAntichain hne' hanti')
      hne hanti

/-- **Normalized Step 2:** When `0 < N`, `G₁ ≠ G₂`, and `symmDiff G₁.edges G₂.edges` is an
antichain, `(frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)) ∩ {z₁ = 1}` is
nonempty. -/
theorem frontier_inter_unitSpeed_nonempty_of_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N}
    (hne : G₁ ≠ G₂)
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    ((frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)) ∩
      { w : ParamSpace N | zParam w hN ⟨0, hN⟩ = 1 }).Nonempty :=
  let ⟨w, hw, _⟩ := exists_strict_frontier_inter_unitSpeed_of_isAntichain hne hanti
  ⟨w, hw⟩

/-- **Step 2:** When `0 < N`, `G₁ ≠ G₂`, and `symmDiff G₁.edges G₂.edges`
is an antichain, `frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)` is nonempty. -/
theorem frontier_inter_nonempty_of_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N}
    (hne : G₁ ≠ G₂)
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    (frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)).Nonempty :=
  let ⟨w, hw, _⟩ := frontier_inter_unitSpeed_nonempty_of_isAntichain hne hanti
  ⟨w, hw⟩

end Step2

/-! ### 3. Step 3, Theorem 5.15 (`theorem:boundaryAnalysis`), and Theorem 1.6 -/

section Step3AndMain

private lemma card_freeSteps {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) :
    Fintype.card
        { l : Fin N // 0 < l.val ∧
          ∀ e ∈ symmDiff G₁.edges G₂.edges, l.val ≠ e.src.val + 1 } =
      N - 1 - (symmDiff G₁.edges G₂.edges).card := by
  let A := symmDiff G₁.edges G₂.edges
  let PosIdx := { l : Fin N // 0 < l.val }
  let FreeIdx := { l : Fin N // 0 < l.val ∧ ∀ e ∈ A, l.val ≠ e.src.val + 1 }
  have hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge N)) := by
    dsimp [A]; rw [Finset.coe_symmDiff]; exact src_injective_on_symmDiff_of_isAntichain hanti
  let actSrc : A → PosIdx := fun e ↦
    ⟨⟨e.1.src.val + 1, Nat.lt_of_le_of_lt (Fin.lt_def.mp e.1.src_lt_dst) e.1.dst.isLt⟩,
      Nat.succ_pos _⟩
  have hact_inj : Function.Injective actSrc := fun e₁ e₂ he ↦ by
    have hval : e₁.1.src.val + 1 = e₂.1.src.val + 1 := congrArg (fun x : PosIdx ↦ x.1.val) he
    exact Subtype.ext (hInj e₁.2 e₂.2 (Fin.ext (by omega)))
  let activeFin : Finset PosIdx := Finset.univ.image actSrc
  have hact_card : activeFin.card = A.card := by
    rw [Finset.card_image_of_injective _ hact_inj, Finset.card_univ, Fintype.card_coe]
  have hpos_card : Fintype.card PosIdx = N - 1 := by
    let ePos : PosIdx ≃ Fin (N - 1) :=
      { toFun := fun l ↦ ⟨l.1.val - 1, by have := l.1.isLt; have := l.2; omega⟩
        invFun := fun k ↦ ⟨⟨k.val + 1, by have := k.isLt; omega⟩, Nat.succ_pos _⟩
        left_inv := fun l ↦ Subtype.ext (Fin.ext (by have := l.2; dsimp; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp) }
    rw [Fintype.card_congr ePos, Fintype.card_fin]
  let eFree : FreeIdx ≃ { l : PosIdx // l ∉ activeFin } :=
    { toFun := fun l ↦ ⟨⟨l.1, l.2.1⟩, fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨e, _, he⟩
        have hval := congrArg (fun x : PosIdx ↦ x.1.val) he
        exact l.2.2 e.1 e.2 hval.symm⟩
      invFun := fun l ↦ ⟨l.1.1, l.1.2, fun e he hval ↦ l.2 (Finset.mem_image.mpr
        ⟨⟨e, he⟩, Finset.mem_univ _, Subtype.ext (Fin.ext hval.symm)⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eFree, Fintype.card_subtype_compl, hpos_card, Fintype.card_coe,
    hact_card]

/-- **Step 3:** Whenever `G₁ ≠ G₂` and
`frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)` is nonempty, its Lebesgue covering
dimension is `2 * N - (symmDiff G₁.edges G₂.edges).card`. -/
theorem coveringDim_frontier_inter_eq {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N} (hne : G₁ ≠ G₂)
    (hne_inter : (frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)).Nonempty) :
    coveringDim (↥(frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN))) =
      (2 * N - (symmDiff G₁.edges G₂.edges).card : ℕ) := by
  have hanti : IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) := by
    by_contra hnot
    rw [frontier_inter_eq_empty_of_not_isAntichain hne hnot] at hne_inter
    exact hne_inter.ne_empty rfl
  let A := symmDiff G₁.edges G₂.edges
  have hcard_le : A.card ≤ N - 1 := card_symmDiff_le_pred_of_isAntichain hanti
  have hInj : Set.InjOn DirectedEdge.src (A : Set (DirectedEdge N)) := by
    dsimp [A]; rw [Finset.coe_symmDiff]; exact src_injective_on_symmDiff_of_isAntichain hanti
  let FreeIdx := { l : Fin N // 0 < l.val ∧ ∀ e ∈ A, l.val ≠ e.src.val + 1 }
  let Idx := Unit ⊕ FreeIdx ⊕ Fin N
  have hcard_idx : Fintype.card Idx = 2 * N - A.card := by
    dsimp [Idx]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      card_freeSteps hN hanti]
    dsimp [A] at hcard_le ⊢
    omega
  let eIdx : Idx ≃ Fin (2 * N - A.card) := Fintype.equivFinOfCardEq hcard_idx
  let Hidx : (Idx → ℝ) ≃ₜ (Fin (2 * N - A.card) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eIdx
  let S := frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)
  let φ₀ : S → (Idx → ℝ) := fun w idx ↦ match idx with
    | Sum.inl () => zParam w.1 hN ⟨0, hN⟩
    | Sum.inr (Sum.inl l) => w.1.step l.1 / zParam w.1 hN ⟨0, hN⟩
    | Sum.inr (Sum.inr m) => w.1.rate m
  let φ : S → (Fin (2 * N - A.card) → ℝ) := fun w ↦ Hidx (φ₀ w)
  have hφ₀_cont : Continuous φ₀ := by
    refine continuous_pi ?_
    rintro (⟨⟩ | ⟨l⟩ | ⟨m⟩)
    · exact (continuous_zParam_apply hN ⟨0, hN⟩).comp continuous_subtype_val
    · exact Continuous.div
        (((continuous_apply l.1).comp ParamSpace.continuous_step).comp continuous_subtype_val)
        ((continuous_zParam_apply hN ⟨0, hN⟩).comp continuous_subtype_val)
        fun w ↦ (zParam_pos w.1 hN ⟨0, hN⟩).ne'
    · exact ((continuous_apply m).comp ParamSpace.continuous_rate).comp continuous_subtype_val
  have hφ_cont : Continuous φ := Hidx.continuous.comp hφ₀_cont
  let dFreeFn : (Idx → ℝ) → Fin N → ℝ := fun y l ↦
    if hl : 0 < l.val ∧ ∀ e ∈ A, l.val ≠ e.src.val + 1 then y (Sum.inr (Sum.inl ⟨l, hl⟩)) else 0
  let pFn : (Idx → ℝ) → Fin N → ℝ := fun y m ↦ y (Sum.inr (Sum.inr m))
  let dVecFn : (Idx → ℝ) → Fin N → ℝ := fun y ↦
    solveStepRaw G₁ hN A (pFn y) 1 (fun _ ↦ 1) (dFreeFn y)
  let ψ₀ : (Idx → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) := fun y ↦
    (y (Sum.inl ()) • partialSumDist (dVecFn y), pFn y)
  let ψ : (Fin (2 * N - A.card) → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) := fun x ↦ ψ₀ (Hidx.symm x)
  let W₀ : Set (Idx → ℝ) := { y | 0 < y (Sum.inl ()) ∧ ∀ m : Fin N, 0 < pFn y m }
  have hW₀_open : IsOpen W₀ := by
    dsimp [W₀, pFn]
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_lt continuous_const (continuous_apply (Sum.inl ()))).inter
      (isOpen_iInter_of_finite fun m ↦
        isOpen_lt continuous_const (continuous_apply (Sum.inr (Sum.inr m))))
  let W : Set (Fin (2 * N - A.card) → ℝ) := Hidx.symm ⁻¹' W₀
  have hW_open : IsOpen W := hW₀_open.preimage Hidx.symm.continuous
  have hdVec_cont : ContinuousOn dVecFn W₀ := by
    let Φ : (Idx → ℝ) → (Fin N → ℝ) × ℝ × (DirectedEdge N → ℝ) × (Fin N → ℝ) := fun y ↦
      (pFn y, 1, fun _ ↦ 1, dFreeFn y)
    have hΦ_cont : Continuous Φ := by
      refine (continuous_pi fun m ↦ continuous_apply _).prodMk
        (continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun l ↦ ?_)))
      dsimp [dFreeFn]
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    exact (continuousOn_solveStepRaw G₁ hN A).comp hΦ_cont.continuousOn
      fun y hy ↦ ⟨hy.2 ⟨0, hN⟩, fun m ↦ (hy.2 m).le⟩
  have hψ₀_cont : ContinuousOn ψ₀ W₀ :=
    (((continuous_apply (Sum.inl ())).continuousOn.smul
      (continuous_partialSumDist.continuousOn.comp hdVec_cont (mapsTo_univ _ _))).prodMk
      (continuous_pi fun m ↦ continuous_apply (Sum.inr (Sum.inr m))).continuousOn)
  have hψ_cont : ContinuousOn ψ W :=
    hψ₀_cont.comp Hidx.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have hrange_W : Set.range φ ⊆ W := by
    rintro _ ⟨w, rfl⟩
    change Hidx.symm (Hidx (φ₀ w)) ∈ W₀
    rw [Hidx.symm_apply_apply]
    exact ⟨zParam_pos w.1 hN ⟨0, hN⟩, fun m ↦ w.1.rate_pos m⟩
  have hleft_inv : ∀ w : S, ψ (φ w) = w.1.val := fun w ↦ by
    change ψ₀ (Hidx.symm (Hidx (φ₀ w))) = w.1.val
    rw [Hidx.symm_apply_apply]
    have hlam_pos : 0 < zParam w.1 hN ⟨0, hN⟩ := zParam_pos w.1 hN ⟨0, hN⟩
    let lam := zParam w.1 hN ⟨0, hN⟩
    let w₁ := w.1.scaleLoc lam⁻¹ (inv_pos.mpr hlam_pos)
    obtain ⟨heq, _, _⟩ := (mem_frontier_inter_iff_edgeRelCond hne hanti).mp w.2
    obtain ⟨hmax, hmin, _⟩ := mem_frontier_paramRegion_iff_edgeRelCond.mp w.2.1
    have hz_eq : zFormula G₁ w.1 hN ⟨0, hN⟩ = lam :=
      zFormula_eq_zParam_of_edgeRelCond hmax hmin ⟨0, hN⟩
    have hz₁_0 : zFormula G₁ w₁ hN ⟨0, hN⟩ = 1 := by
      rw [zFormula_scaleLoc, hz_eq, inv_mul_cancel₀ hlam_pos.ne']
    have heq₁ : EdgeRelCond G₁ w₁ hN A (· = ·) :=
      (edgeRelCond_scaleLoc_eq G₁ lam⁻¹ (inv_pos.mpr hlam_pos) w.1 hN A).mpr heq
    have hd_eq : dVecFn (φ₀ w) = w₁.step := by
      have hp_eq : pFn (φ₀ w) = w₁.rate := by rw [ParamSpace.scaleLoc_rate]
      symm
      dsimp [dVecFn]
      rw [hp_eq]
      refine (eq_solveStepRaw_iff G₁ hN hInj (w₁.rate_pos ⟨0, hN⟩)
        (fun m ↦ (w₁.rate_pos m).le) 1 (fun _ ↦ 1) (dFreeFn (φ₀ w)) w₁.step).mp
        ⟨fun l hl0 hno ↦ ?_, ?_, fun e heA ↦ ?_⟩
      · have hl_free : 0 < l.val ∧ ∀ e ∈ A, l.val ≠ e.src.val + 1 := ⟨Nat.pos_of_ne_zero hl0, hno⟩
        dsimp [dFreeFn, φ₀]
        rw [ite_eq_left hl_free, ParamSpace.scaleLoc_step, Pi.smul_apply, smul_eq_mul,
          inv_mul_eq_div]
      · rw [← w₁.stepDist_loc, ← zRaw_zero_eq_sum_f1CoeffRaw, ← zFormula_def]
        exact hz₁_0
      · rw [← w₁.stepDist_loc,
          ← tildeEdgeZRaw_eq_sum_fEdgeCoeffRaw G₁ hN w₁.loc (w₁.rate_pos ⟨0, hN⟩)
            (fun m ↦ (w₁.rate_pos m).le) e,
          ← tildeEdgeZFormula_def, ← hz₁_0,
          tildeEdgeZFormula_eq_zFormula_zero_iff G₁ w₁ hN e]
        exact ((edgeRelCond_eq_iff _ _ _ _).mp heq₁ e heA).symm
    apply Prod.ext
    · dsimp [ψ₀]
      rw [hd_eq, w₁.partialSumDist_step, ParamSpace.scaleLoc_loc, smul_smul,
        mul_inv_cancel₀ hlam_pos.ne', one_smul, ParamSpace.loc_def]
    · dsimp [ψ₀, pFn, φ₀]
      exact ParamSpace.rate_def w.1
  have hφ_emb : Topology.IsEmbedding φ := by
    let g : S → (Fin N → ℝ) × (Fin N → ℝ) := fun w ↦ w.1.val
    have hg_emb : Topology.IsEmbedding g :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    let φ' : S → W := Set.codRestrict φ W fun w ↦ hrange_W ⟨w, rfl⟩
    let ψ' : W → (Fin N → ℝ) × (Fin N → ℝ) := W.domRestrict ψ
    have hφ'_cont : Continuous φ' := hφ_cont.subtype_mk _
    have hψ'_cont : Continuous ψ' := continuousOn_iff_continuous_domRestrict.mp hψ_cont
    have hcomp : ψ' ∘ φ' = g := funext hleft_inv
    have hφ'_emb : Topology.IsEmbedding φ' :=
      Topology.IsEmbedding.of_comp hφ'_cont hψ'_cont (hcomp ▸ hg_emb)
    exact Topology.IsEmbedding.subtypeVal.comp hφ'_emb
  obtain ⟨w₀, hw₀_mem, hgt₀, hlt₀⟩ :=
    exists_strict_frontier_inter_unitSpeed_of_isAntichain hne hanti
  let x₀ : Fin (2 * N - A.card) → ℝ := φ ⟨w₀, hw₀_mem.1⟩
  let f_step : (Fin (2 * N - A.card) → ℝ) → Fin N → ℝ := fun x ↦ dVecFn (Hidx.symm x)
  have hf_step_cont : ContinuousOn f_step W :=
    hdVec_cont.comp Hidx.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have hf_z0_cont : ContinuousOn (fun x ↦ zRaw G₁ hN (ψ x).1 (ψ x).2 ⟨0, hN⟩) W := by
    refine (continuousOn_zRaw G₁ hN ⟨0, hN⟩).comp hψ_cont fun x hx ↦ ?_
    change Hidx.symm x ∈ W₀ at hx
    exact ⟨hx.2 ⟨0, hN⟩, fun m ↦ (hx.2 m).le⟩
  have hf_edge_cont : ∀ e : DirectedEdge N,
      ContinuousOn (fun x ↦ edgeZRaw G₁ hN (ψ x).1 (ψ x).2 e) W := fun e ↦ by
    refine (continuousOn_edgeZRaw G₁ hN e).comp hψ_cont fun x hx ↦ ?_
    change Hidx.symm x ∈ W₀ at hx
    exact ⟨hx.2 ⟨0, hN⟩, fun m ↦ (hx.2 m).le⟩
  let U_step : Set (Fin (2 * N - A.card) → ℝ) :=
    ⋂ l : Fin N, (W ∩ (fun x ↦ f_step x l) ⁻¹' Ioi 0)
  let U_max : Set (Fin (2 * N - A.card) → ℝ) :=
    ⋂ e : { e : DirectedEdge N // e ∈ G₁.maximalEdges ∩ G₂.edges },
      (W ∩ (fun x ↦ zRaw G₁ hN (ψ x).1 (ψ x).2 ⟨0, hN⟩ -
        edgeZRaw G₁ hN (ψ x).1 (ψ x).2 e.1) ⁻¹' Ioi 0)
  let U_min : Set (Fin (2 * N - A.card) → ℝ) :=
    ⋂ e : { e : DirectedEdge N // e ∈ G₁.minimalMissingEdges \ G₂.edges },
      (W ∩ (fun x ↦ edgeZRaw G₁ hN (ψ x).1 (ψ x).2 e.1 -
        zRaw G₁ hN (ψ x).1 (ψ x).2 ⟨0, hN⟩) ⁻¹' Ioi 0)
  let U : Set (Fin (2 * N - A.card) → ℝ) := W ∩ U_step ∩ U_max ∩ U_min
  have hU_step_open : IsOpen U_step :=
    isOpen_iInter_of_finite fun l ↦
      ((continuous_apply l).continuousOn.comp hf_step_cont
        (mapsTo_univ _ _)).isOpen_inter_preimage hW_open isOpen_Ioi
  have hU_max_open : IsOpen U_max :=
    isOpen_iInter_of_finite fun e ↦
      (hf_z0_cont.sub (hf_edge_cont e.1)).isOpen_inter_preimage hW_open isOpen_Ioi
  have hU_min_open : IsOpen U_min :=
    isOpen_iInter_of_finite fun e ↦
      ((hf_edge_cont e.1).sub hf_z0_cont).isOpen_inter_preimage hW_open isOpen_Ioi
  have hU_open : IsOpen U := ((hW_open.inter hU_step_open).inter hU_max_open).inter hU_min_open
  have hx₀_W : x₀ ∈ W := hrange_W ⟨⟨w₀, hw₀_mem.1⟩, rfl⟩
  have hψ_x₀ : ψ x₀ = w₀.val := hleft_inv ⟨w₀, hw₀_mem.1⟩
  have hx₀_d : f_step x₀ = w₀.step := by
    have hlam0 : (Hidx.symm x₀) (Sum.inl ()) = 1 := by
      dsimp [x₀, φ]
      rw [Hidx.symm_apply_apply]; exact hw₀_mem.2
    have ha_eq' : partialSumDist (f_step x₀) = w₀.loc := by
      change partialSumDist (dVecFn (Hidx.symm x₀)) = w₀.loc
      have := congrArg Prod.fst hψ_x₀
      dsimp [ψ, ψ₀] at this
      rwa [hlam0, one_smul, ← ParamSpace.loc_def] at this
    rw [← w₀.partialSumDist_step] at ha_eq'
    simpa only [stepDist_partialSumDist] using congrArg stepDist ha_eq'
  have hx₀_mem : x₀ ∈ U := by
    refine ⟨⟨⟨hx₀_W, ?_⟩, ?_⟩, ?_⟩
    · rw [Set.mem_iInter]; intro l; refine ⟨hx₀_W, ?_⟩
      rw [Set.mem_preimage, Set.mem_Ioi, hx₀_d]; exact w₀.step_pos l
    · rw [Set.mem_iInter]; intro e; refine ⟨hx₀_W, ?_⟩
      rw [Set.mem_preimage, Set.mem_Ioi, hψ_x₀, sub_pos, ← ParamSpace.loc_def,
        ← ParamSpace.rate_def, ← zFormula_def, ← edgeZFormula_def]
      exact (edgeRelCond_gt_iff _ _ _ _).mp hgt₀ e.1 e.2
    · rw [Set.mem_iInter]; intro e; refine ⟨hx₀_W, ?_⟩
      rw [Set.mem_preimage, Set.mem_Ioi, hψ_x₀, sub_pos, ← ParamSpace.loc_def,
        ← ParamSpace.rate_def, ← zFormula_def, ← edgeZFormula_def]
      exact (edgeRelCond_lt_iff _ _ _ _).mp hlt₀ e.1 e.2
  have hU_sub : U ⊆ Set.range φ := by
    intro x hx
    rcases hx with ⟨⟨⟨hx_W, hx_step⟩, hx_max⟩, hx_min⟩
    have hx_W₀ : Hidx.symm x ∈ W₀ := hx_W
    have hlam_pos : 0 < (Hidx.symm x) (Sum.inl ()) := hx_W₀.1
    have hp_pos : ∀ m, 0 < pFn (Hidx.symm x) m := hx_W₀.2
    have hd_pos : ∀ l, 0 < f_step x l := fun l ↦ (Set.mem_iInter.mp hx_step l).2
    let lam := (Hidx.symm x) (Sum.inl ())
    let d_x := f_step x
    let p_x := pFn (Hidx.symm x)
    have hstep_pos : ∀ l, 0 < stepDist (ψ x).1 l := fun l ↦ by
      change 0 < stepDist (lam • partialSumDist d_x) l
      rw [stepDist_smul, stepDist_partialSumDist, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hlam_pos (hd_pos l)
    have hmem_P : ψ x ∈ paramSpace N := mem_paramSpace_iff_stepDist.mpr ⟨hstep_pos, hp_pos⟩
    let w_x : ParamSpace N := ⟨ψ x, hmem_P⟩
    let w₁ : ParamSpace N := ParamSpace.ofStepRate d_x p_x hd_pos hp_pos
    have hscale_w : w_x = w₁.scaleLoc lam hlam_pos := by
      apply ParamSpace.ext
      · rw [ParamSpace.scaleLoc_loc, ParamSpace.ofStepRate_loc, ParamSpace.mk_loc]
      · rw [ParamSpace.scaleLoc_rate, ParamSpace.ofStepRate_rate, ParamSpace.mk_rate]
    have hsol := zRaw_and_tildeEdgeZRaw_solveStepRaw G₁ hN hInj (hp_pos ⟨0, hN⟩)
      (fun m ↦ (hp_pos m).le) 1 (fun _ ↦ 1) (dFreeFn (Hidx.symm x))
    have hz0_w₁ : zFormula G₁ w₁ hN ⟨0, hN⟩ = 1 := by
      rw [zFormula_ofStepRate]; exact hsol.1
    have heq_w₁ : EdgeRelCond G₁ w₁ hN A (· = ·) := by
      rw [edgeRelCond_eq_iff]; intro e heA
      have hte : tildeEdgeZFormula G₁ w₁ hN e = zFormula G₁ w₁ hN ⟨0, hN⟩ := by
        rw [tildeEdgeZFormula_def, ParamSpace.ofStepRate_loc, ParamSpace.ofStepRate_rate, hz0_w₁]
        exact hsol.2 e heA
      exact ((tildeEdgeZFormula_eq_zFormula_zero_iff G₁ w₁ hN e).mp hte).symm
    have heq_wx : EdgeRelCond G₁ w_x hN A (· = ·) := by
      rw [hscale_w]; exact (edgeRelCond_scaleLoc_eq G₁ lam hlam_pos w₁ hN A).mpr heq_w₁
    have hmax_wx : EdgeRelCond G₁ w_x hN (G₁.maximalEdges ∩ G₂.edges) (· > ·) := by
      rw [edgeRelCond_gt_iff]; intro e he
      have h := (Set.mem_iInter.mp hx_max ⟨e, he⟩).2
      rw [Set.mem_preimage, Set.mem_Ioi, sub_pos] at h
      rw [edgeZFormula_def, zFormula_def]
      dsimp [w_x]
      rw [ParamSpace.mk_loc, ParamSpace.mk_rate]
      exact h
    have hmin_wx : EdgeRelCond G₁ w_x hN (G₁.minimalMissingEdges \ G₂.edges) (· < ·) := by
      rw [edgeRelCond_lt_iff]; intro e he
      have h := (Set.mem_iInter.mp hx_min ⟨e, he⟩).2
      rw [Set.mem_preimage, Set.mem_Ioi, sub_pos] at h
      rw [edgeZFormula_def, zFormula_def]
      dsimp [w_x]
      rw [ParamSpace.mk_loc, ParamSpace.mk_rate]
      exact h
    have hmax_w₁ : EdgeRelCond G₁ w₁ hN (G₁.maximalEdges ∩ G₂.edges) (· > ·) := by
      rw [hscale_w, edgeRelCond_scaleLoc_gt] at hmax_wx; exact hmax_wx
    have hmin_w₁ : EdgeRelCond G₁ w₁ hN (G₁.minimalMissingEdges \ G₂.edges) (· < ·) := by
      rw [hscale_w, edgeRelCond_scaleLoc_lt] at hmin_wx; exact hmin_wx
    obtain ⟨hw₁_fr, hz1_w₁⟩ :=
      (mem_frontier_inter_unitSpeed_iff_edgeRelCond hne hanti).mpr
        ⟨heq_w₁, edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmax_w₁,
          edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmin_w₁, hz0_w₁⟩
    have hwx_fr : w_x ∈ S := (mem_frontier_inter_iff_edgeRelCond hne hanti).mpr
      ⟨heq_wx, edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmax_wx,
        edgeRelCond_mono_rel (fun _ _ ↦ le_of_lt) hmin_wx⟩
    have hzwx : zParam w_x hN ⟨0, hN⟩ = lam := by
      rw [hscale_w, zParam_scaleLoc, hz1_w₁, mul_one]
    have hstep_wx : w_x.step = lam • d_x := by
      rw [hscale_w, ParamSpace.scaleLoc_step, ParamSpace.ofStepRate_step]
    refine ⟨⟨w_x, hwx_fr⟩, ?_⟩
    apply Hidx.symm.injective
    rw [Hidx.symm_apply_apply]
    ext idx
    rcases idx with ⟨⟩ | ⟨l⟩ | ⟨m⟩
    · exact hzwx
    · dsimp [φ₀]
      rw [hzwx, hstep_wx, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hlam_pos.ne']
      dsimp [d_x, f_step, dVecFn]
      have hfree := ((eq_solveStepRaw_iff G₁ hN hInj (hp_pos ⟨0, hN⟩) (fun m ↦ (hp_pos m).le) 1
        (fun _ ↦ 1) (dFreeFn (Hidx.symm x)) _).mpr rfl).1 l.1 l.2.1.ne' l.2.2
      rw [hfree]
      dsimp [dFreeFn]
      rw [dite_eq_left l.2]
    · dsimp [φ₀, w_x]
      rw [ParamSpace.mk_rate]
  exact coveringDim_eq_of_isEmbedding_of_nonempty_isOpen φ hφ_emb hU_open ⟨x₀, hx₀_mem⟩ hU_sub

/-- **Common-boundary antichain characterization (Theorem 1.6 / Theorem 5.15):** For two distinct
downward closed graphs `G₁ ≠ G₂`, `frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)` is
nonempty if and only if `symmDiff G₁.edges G₂.edges` is an antichain in `(DirectedEdge N, ≤)`. -/
theorem frontier_inter_nonempty_iff_isAntichain {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N}
    (hne : G₁ ≠ G₂) :
    (frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)).Nonempty ↔
      IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) :=
  ⟨fun hne_inter ↦ by
      by_contra hnot
      rw [frontier_inter_eq_empty_of_not_isAntichain hne hnot] at hne_inter
      exact hne_inter.ne_empty rfl,
    frontier_inter_nonempty_of_isAntichain hne⟩

/-- **Theorem 1.6 and Theorem 5.15**
**:**
For distinct `G₁ ≠ G₂` in `DCGraph N` (`0 < N`), $\partial P_{G_1} \cap \partial P_{G_2}$ is
nonempty iff $E(G_1) \Delta E(G_2)$ is an antichain, in which case its Lebesgue covering dimension
equals $2N - |E(G_1) \Delta E(G_2)|$. -/
theorem boundaryAnalysis {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N} (hne : G₁ ≠ G₂) :
    ((frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)).Nonempty ↔
        IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N))) ∧
      (IsAntichain (· ≤ ·) (symmDiff G₁.edges G₂.edges : Set (DirectedEdge N)) →
        coveringDim (↥(frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN))) =
          (2 * N - (symmDiff G₁.edges G₂.edges).card : ℕ)) :=
  ⟨frontier_inter_nonempty_iff_isAntichain hne, fun hanti ↦
    coveringDim_frontier_inter_eq hne (frontier_inter_nonempty_of_isAntichain hne hanti)⟩

/-- **Stanley lattice adjacency characterization (`main.tex` line 253):** Two distinct downward
closed graphs `G₁ ≠ G₂` satisfy `CovBy G₁ G₂ ∨ CovBy G₂ G₁` in the Stanley lattice if and only if
their common boundary `frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)` is nonempty
and has Lebesgue covering dimension `2 * N - 1` (codimension `1` in `ParamSpace N`). -/
theorem covBy_or_covBy_iff_coveringDim_frontier_inter {N : ℕ} {G₁ G₂ : DCGraph N} {hN : 0 < N}
    (hne : G₁ ≠ G₂) :
    (CovBy G₁ G₂ ∨ CovBy G₂ G₁) ↔
      (frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN)).Nonempty ∧
      coveringDim (↥(frontier (paramRegion G₁ hN) ∩ frontier (paramRegion G₂ hN))) =
        (2 * N - 1 : ℕ) := by
  constructor
  · intro hcov
    obtain ⟨hanti, hcard⟩ := (covBy_or_covBy_iff_isAntichain_and_card_symmDiff_eq_one G₁ G₂).mp hcov
    have hne_inter := frontier_inter_nonempty_of_isAntichain (hN := hN) hne hanti
    refine ⟨hne_inter, ?_⟩
    rw [coveringDim_frontier_inter_eq hne hne_inter, hcard]
  · rintro ⟨hne_inter, hdim⟩
    have hanti := (frontier_inter_nonempty_iff_isAntichain hne).mp hne_inter
    have hcard_le : (symmDiff G₁.edges G₂.edges).card ≤ N - 1 :=
      card_symmDiff_le_pred_of_isAntichain hanti
    have hcard_pos : 0 < (symmDiff G₁.edges G₂.edges).card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (DCGraph.ext (Finset.symmDiff_eq_empty.mp hemp))
    rw [coveringDim_frontier_inter_eq hne hne_inter] at hdim
    have hnat : 2 * N - (symmDiff G₁.edges G₂.edges).card = 2 * N - 1 :=
      Nat.cast_injective (WithBot.coe_injective hdim)
    have hcard1 : (symmDiff G₁.edges G₂.edges).card = 1 := by omega
    exact (covBy_or_covBy_iff_card_symmDiff_eq_one G₁ G₂).mpr hcard1

end Step3AndMain

end Papers.arxiv_2504_00301

end

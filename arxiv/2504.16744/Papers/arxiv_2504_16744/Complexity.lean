module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.ComplexityReduction
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess
import TauCeti.Combinatorics.Network.Flow

/-!
# NP-Hardness and Inapproximability on DAGs of Path Length 3 (Section 4)

Formalizes the main complexity results of Section 4 of `arXiv:2504.16744` (`main.tex:771-946`):

- **Set Cover NP-hardness**: `SetCover_npHard` (derived from `Cslib.Complexity.GapSetCover_npHard`).
- **Theorem 3 (`main.tex:785-853`)**: `mmcfs_dag3_npHard` — for every fixed rational
  `α ∈ (0, 1)`, the decision variant of MMCFS is NP-hard already on simple DAGs whose longest
  directed path has length at most `3`.
- **Observation 4 (`main.tex:915-946`)**:
  - `approxPreservingReducible_setCover_excessMMCFS`: polynomial-time approximation-preserving
    reduction (with identity ratio transformer) from `minSetCover` to `minExcessMMCFS α` on
    DAG-3 instances supplied with an explicit MED.
  - `polyTimeReducible_gapSetCoverFn_gapExcessMMCFSFn`: gap-preserving polynomial-time reduction
    for any instance-dependent ratio function `r`.
  - `gapExcessMMCFS_npHard` and `P_eq_NP_of_excessMMCFS_approx_const`: unconditional NP-hardness
    of approximating `μ(I)` within any constant factor `c > 1` on DAG-3 instances.
  - `exists_setCover_approx_of_excessMMCFS_o_log`: any polynomial-time `o(log |E|)`-approximation
    algorithm for `μ(I)` on DAG-3 instances yields a polynomial-time `o(log |U|)`-approximation
    algorithm for Set Cover on polynomial-size set families (`|𝒮| ≤ (|U| + 1)^d`).
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Unweighted Set Cover is NP-hard -/

/-- Unweighted Set Cover is NP-hard (immediate corollary of `GapSetCover_npHard` at gap `2`). -/
theorem SetCover_npHard : Cslib.Complexity.NPHard encSetCover SetCover := by
  refine (GapSetCover_npHard (by norm_num : (1 : ℝ) < 2)).npHard_of_subset ?_ ?_
  · rintro ⟨S, k⟩ h
    rw [GapSetCover, mem_yes_GapSetCoverFn] at h
    exact mem_SetCover_iff_optCoverSize.2 h
  · rw [Set.disjoint_left]
    rintro ⟨S, k⟩ hSC hNo
    rw [mem_SetCover_iff_optCoverSize] at hSC
    rw [GapSetCover, mem_no_GapSetCoverFn] at hNo
    have h1 : (S.optCoverSize : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSC.2
    linarith

/-! ### Forward Feasibility: Set Cover `C` → Feasible DAG-3 MMCFS Solution of Size `|E_1| + |C|` -/

/-- Helper bound: the total demand of all `2 * n` item commodities is at most `1 - α`. -/
private theorem two_mul_ground_mul_alpha_scCapItem_le {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    (n : ℕ) : (2 * n : ℚ) * (α * scCapItem α n) ≤ 1 - α := by
  rw [scCapItem_eq]
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hden : (0 : ℚ) < 2 * ((n : ℚ) + 1) := by positivity
  have hle : (2 * (n : ℚ)) / (2 * ((n : ℚ) + 1)) ≤ 1 := by
    rw [div_le_one hden]; linarith
  calc (2 * n : ℚ) * (α * ((1 - α) / (2 * ((n : ℚ) + 1))))
      = ((2 * (n : ℚ)) / (2 * ((n : ℚ) + 1))) * (α * (1 - α)) := by ring
    _ ≤ 1 * (α * (1 - α)) := mul_le_mul_of_nonneg_right hle (mul_nonneg hα0.le h1α.le)
    _ ≤ 1 * (1 * (1 - α)) := by nlinarith
    _ = 1 - α := by ring

/-- Helper: index-range classification for an edge `e` of `scToMMCFSInstance α S`. -/
private theorem scEdge_eq_of_lt_sets {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (S : SetSystem)
    (e : ((scToMMCFSInstance α S).toDigraph (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge)
    (hlt : ((scToMMCFSInstance α S).edgeEquiv
      (scToMMCFSInstance_isWellFormed hα0 hα1 S) e).1 < S.sets.length) :
    e.1.1 = scSetV ((scToMMCFSInstance α S).edgeEquiv
        (scToMMCFSInstance_isWellFormed hα0 hα1 S) e).1 ∧
      e.2.1.1 = scSink ∧
      ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).ecap e = scCapSet α := by
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let idx := (I.edgeEquiv hwf e).1
  have hidx_lt : idx < I.edges.length := (I.edgeEquiv hwf e).isLt
  have hlt' : idx < S.sets.length := hlt
  have hget : I.edges[idx]'hidx_lt = ((scSetV idx, scSink), scCapSet α) := by
    simp only [I, scToMMCFSInstance_edges] at hidx_lt ⊢
    rw [List.getElem_append_left (by rw [List.length_append, scEdgesSet_length]; omega),
      List.getElem_append_left (by rw [scEdgesSet_length]; exact hlt')]
    exact scEdgesSet_getElem α S _
  refine ⟨e.2.2.2.1.symm.trans (congrArg (fun x ↦ x.1.1) hget),
    e.2.2.2.2.symm.trans (congrArg (fun x ↦ x.1.2) hget), ?_⟩
  change I.edges[idx].2 = scCapSet α
  exact congrArg Prod.snd hget

/-- Helper: item-edge classification for index `m ≤ idx < m + 2*n`. -/
private theorem scEdge_item_spec {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (S : SetSystem)
    (e : ((scToMMCFSInstance α S).toDigraph (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge)
    (hge : S.sets.length ≤ ((scToMMCFSInstance α S).edgeEquiv
      (scToMMCFSInstance_isWellFormed hα0 hα1 S) e).1)
    (hlt : ((scToMMCFSInstance α S).edgeEquiv
      (scToMMCFSInstance_isWellFormed hα0 hα1 S) e).1 < S.sets.length + 2 * S.ground.length) :
    ∃ i < S.ground.length,
      (e.1.1 = scItemV S.sets.length i ∨ e.1.1 = scItemV' S.sets.length i) ∧
      e.2.1.1 = scSink ∧
      ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).ecap e = scCapItem α S.ground.length := by
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let idx := (I.edgeEquiv hwf e).1
  have hidx_lt : idx < I.edges.length := (I.edgeEquiv hwf e).isLt
  have hge' : S.sets.length ≤ idx := hge
  have hlt' : idx < S.sets.length + 2 * S.ground.length := hlt
  have hmem : I.edges[idx]'hidx_lt ∈ scEdgesItem α S := by
    have hget : I.edges[idx]'hidx_lt =
        (scEdgesItem α S)[idx - S.sets.length]'(by rw [scEdgesItem_length]; omega) := by
      simp only [I, scToMMCFSInstance_edges] at hidx_lt ⊢
      rw [List.getElem_append_left
          (by rw [List.length_append, scEdgesSet_length, scEdgesItem_length]; omega),
        List.getElem_append_right (by rw [scEdgesSet_length]; exact hge')]
      simp [scEdgesSet_length]
    rw [hget]; exact List.getElem_mem _
  rw [mem_scEdgesItem_iff] at hmem
  rcases hmem with ⟨i, hi, heq | heq⟩
  · refine ⟨i, hi, Or.inl (e.2.2.2.1.symm.trans (congrArg (fun x ↦ x.1.1) heq)),
      e.2.2.2.2.symm.trans (congrArg (fun x ↦ x.1.2) heq), ?_⟩
    change I.edges[idx].2 = _
    exact congrArg Prod.snd heq
  · refine ⟨i, hi, Or.inr (e.2.2.2.1.symm.trans (congrArg (fun x ↦ x.1.1) heq)),
      e.2.2.2.2.symm.trans (congrArg (fun x ↦ x.1.2) heq), ?_⟩
    change I.edges[idx].2 = _
    exact congrArg Prod.snd heq

/-- Helper: every MED edge (`idx ≥ m + 2*n`) has capacity `1`. -/
private theorem scEdge_med_cap {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (S : SetSystem)
    (e : ((scToMMCFSInstance α S).toDigraph (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge)
    (hge : S.sets.length + 2 * S.ground.length ≤ ((scToMMCFSInstance α S).edgeEquiv
      (scToMMCFSInstance_isWellFormed hα0 hα1 S) e).1) :
    ((scToMMCFSInstance α S).toDigraph
      (scToMMCFSInstance_isWellFormed hα0 hα1 S)).ecap e = 1 := by
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let idx := (I.edgeEquiv hwf e).1
  have hidx_lt : idx < I.edges.length := (I.edgeEquiv hwf e).isLt
  have hge' : S.sets.length + 2 * S.ground.length ≤ idx := hge
  have hmem : I.edges[idx]'hidx_lt ∈ scEdgesMed S := by
    have hpre : (scEdgesSet α S ++ scEdgesItem α S).length =
        S.sets.length + 2 * S.ground.length := by
      rw [List.length_append, scEdgesSet_length, scEdgesItem_length]
    have hget : I.edges[idx]'hidx_lt =
        (scEdgesMed S)[idx - (scEdgesSet α S ++ scEdgesItem α S).length]'(by
          have htot : I.edges.length =
              (scEdgesSet α S ++ scEdgesItem α S).length + (scEdgesMed S).length := by
            rw [scToMMCFSInstance_edges_length, hpre]
          omega) := by
      simp only [I, scToMMCFSInstance_edges] at hidx_lt ⊢
      rw [List.getElem_append_right (by omega)]
    rw [hget]; exact List.getElem_mem _
  exact cap_eq_one_of_mem_scEdgesMed hmem

/-- **Forward direction of Theorem 3 (`main.tex:840-847`)**: Any set cover `C` of `S` yields a
feasible MMCFS solution `A` for `scToMMCFSInstance α S` of cardinality
`|(scEdgesMed S)| + |C|`. -/
theorem scToMMCFSInstance_feasible_of_isCover {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : SetSystem} {C : Finset (Fin S.sets.length)} (hC : S.IsCover C) :
    ∃ A : Finset ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge,
      ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).IsMMCFSFeasible hα0.le (A : Set _) ∧
      A.card = (scEdgesMed S).length + C.card := by
  classical
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let G := I.toDigraph hwf
  have hdag := (scToMMCFSInstance_isDAGOfMaxPathLen_three hα0 hα1 S).1
  have hcov : S.Coverable := ⟨C, hC⟩
  have htot : I.edges.length =
      S.sets.length + 2 * S.ground.length + (scEdgesMed S).length :=
    scToMMCFSInstance_edges_length α S
  let embSet : Fin S.sets.length ↪ G.Edge :=
    ⟨fun j ↦ (I.edgeEquiv hwf).symm ⟨j.1, by omega⟩,
     fun j₁ j₂ h ↦ Fin.ext (by
       have := congrArg Fin.val ((I.edgeEquiv hwf).symm.injective h)
       exact this)⟩
  have hemb_idx : ∀ j : Fin S.sets.length, (I.edgeEquiv hwf (embSet j)).1 = j.1 := fun j ↦ by
    change ((I.edgeEquiv hwf) ((I.edgeEquiv hwf).symm ⟨j.1, _⟩)).1 = j.1
    rw [Equiv.apply_symm_apply]
  have hmed_iff : ∀ e : G.Edge,
      e ∈ G.medFinset ↔ S.sets.length + 2 * S.ground.length ≤ (I.edgeEquiv hwf e).1 :=
    fun e ↦ scToMMCFSInstance_medFinset_iff hα0 hα1 hcov e
  have hcast_arr : ∀ {u₁ v₁ u₂ v₂ : Fin I.numVertices} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (q : ArrowWalk G.Hom u₁ v₁),
      ArrowWalk.arrows (@Quiver.Path.cast _ ⟨G.Hom⟩ _ _ _ _ hu hv q) = q.arrows := by
    rintro _ _ _ _ rfl rfl q; rfl
  let A_set : Finset G.Edge := C.map embSet
  let A : Finset G.Edge := G.medFinset ∪ A_set
  have hdisj : Disjoint G.medFinset A_set := Finset.disjoint_left.2 fun e hM hS ↦ by
    have hge := (hmed_iff e).1 hM
    rcases Finset.mem_map.1 hS with ⟨j, -, rfl⟩
    rw [hemb_idx j] at hge
    omega
  have hcard : A.card = (scEdgesMed S).length + C.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    have hmed := (scToMMCFSWithMED_valid hα0 hα1 hcov).2
    rw [MMCFSInstance.medCard_eq _ hwf] at hmed
    rw [hmed]
  -- Construct for every commodity `c : G.Edge` a routing path `P c` inside `A` obeying the
  -- disjointness property between `C` (used by items) and `Cᶜ` (used by set edges).
  have hP_ex : ∀ c : G.Edge, ∃ p : ArrowWalk G.Hom c.1 c.2.1,
      (∀ a ∈ p.arrows, a ∈ A) ∧
      (c ∈ A → p = (ArrowWalk.nil c.1).cons c.2.2) ∧
      (∀ (j : Fin S.sets.length), (I.edgeEquiv hwf c).1 = j.1 → j ∉ C →
        ∀ a ∈ p.arrows, a ∈ G.medFinset ∧
          ((a.1.1 = scSetV j.1 ∧ a.2.1.1 = scSetZ S.sets.length j.1) ∨
           (a.1.1 = scSetZ S.sets.length j.1 ∧ a.2.1.1 = scSink))) ∧
      (S.sets.length ≤ (I.edgeEquiv hwf c).1 →
        (I.edgeEquiv hwf c).1 < S.sets.length + 2 * S.ground.length →
        ∀ a ∈ p.arrows, a ∈ G.medFinset ∧
          ∀ (j : Fin S.sets.length), j ∉ C →
            a.1.1 ≠ scSetV j.1 ∧ a.1.1 ≠ scSetZ S.sets.length j.1) := by
    intro c
    by_cases hcA : c ∈ A
    · refine ⟨(ArrowWalk.nil c.1).cons c.2.2,
        fun a ha ↦ by
          simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
            List.mem_singleton] at ha
          exact ha ▸ hcA,
        fun _ ↦ rfl,
        fun j hj hjC ↦ ?_,
        fun hge hlt ↦ ?_⟩
      · exfalso
        rcases Finset.mem_union.1 hcA with hM | hS
        · have := (hmed_iff c).1 hM; omega
        · rcases Finset.mem_map.1 hS with ⟨j', hj'C, heq⟩
          have h1 : (I.edgeEquiv hwf c).1 = j'.1 := by rw [← heq]; exact hemb_idx j'
          exact hjC (Fin.ext (hj.symm.trans h1) ▸ hj'C)
      · exfalso
        rcases Finset.mem_union.1 hcA with hM | hS
        · have := (hmed_iff c).1 hM; omega
        · rcases Finset.mem_map.1 hS with ⟨j', -, heq⟩
          have h1 : (I.edgeEquiv hwf c).1 = j'.1 := by rw [← heq]; exact hemb_idx j'
          omega
    · have hc_not_med : c ∉ G.medFinset := fun hM ↦ hcA (Finset.mem_union_left _ hM)
      have hidx_lt : (I.edgeEquiv hwf c).1 < S.sets.length + 2 * S.ground.length :=
        Nat.lt_of_not_ge fun hge ↦
          hc_not_med ((scToMMCFSInstance_medFinset_iff hα0 hα1 hcov c).2 hge)
      by_cases hset : (I.edgeEquiv hwf c).1 < S.sets.length
      · -- Unselected set edge `c = (v_S j, t)` (`j ∉ C`): route along `v_S j → z_S j → t`.
        let j : Fin S.sets.length := ⟨(I.edgeEquiv hwf c).1, hset⟩
        have hspec := scEdge_eq_of_lt_sets hα0 hα1 S c hset
        have hm1 : ((scSetV j.1, scSetZ S.sets.length j.1), (1 : ℚ)) ∈ I.edges :=
          mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨j.1, j.isLt, Or.inl rfl⟩)))
        have hm2 : ((scSetZ S.sets.length j.1, scSink), (1 : ℚ)) ∈ I.edges :=
          mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨j.1, j.isLt, Or.inr rfl⟩)))
        obtain ⟨hv1, hz1, h1, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm1
        obtain ⟨hz2, ht2, h2, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm2
        let e1 : G.Edge := ⟨⟨scSetV j.1, hv1⟩, ⟨scSetZ S.sets.length j.1, hz1⟩, h1⟩
        let e2 : G.Edge := ⟨⟨scSetZ S.sets.length j.1, hz2⟩, ⟨scSink, ht2⟩, h2⟩
        have he1_med : e1 ∈ G.medFinset := by
          rw [scToMMCFSInstance_medFinset_iff hα0 hα1 hcov]
          by_contra hlt'
          push Not at hlt'
          by_cases h' : (I.edgeEquiv hwf e1).1 < S.sets.length
          · have h2' := (scEdge_eq_of_lt_sets hα0 hα1 S e1 h').2.1
            simp only [e1, scSetZ_eq, scSink_eq] at h2'; omega
          · rcases scEdge_item_spec hα0 hα1 S e1 (Nat.le_of_not_lt h') hlt' with
              ⟨_, _, _, h2', _⟩
            simp only [e1, scSetZ_eq, scSink_eq] at h2'; omega
        have he2_med : e2 ∈ G.medFinset := by
          rw [scToMMCFSInstance_medFinset_iff hα0 hα1 hcov]
          by_contra hlt'
          push Not at hlt'
          by_cases h' : (I.edgeEquiv hwf e2).1 < S.sets.length
          · have h1' := (scEdge_eq_of_lt_sets hα0 hα1 S e2 h').1
            dsimp only [I] at h'
            change scSetZ S.sets.length j.1 = scSetV _ at h1'
            simp only [scSetZ_eq, scSetV_eq] at h1'; omega
          · rcases scEdge_item_spec hα0 hα1 S e2 (Nat.le_of_not_lt h') hlt' with
              ⟨_, _, h1' | h1', _, _⟩ <;>
                (simp only [e2, scSetZ_eq, scItemV_eq, scItemV'_eq] at h1'; omega)
        have hvc : c.1 = ⟨scSetV j.1, hv1⟩ := Fin.ext hspec.1
        have htc : c.2.1 = ⟨scSink, ht2⟩ := Fin.ext hspec.2.1
        have hz_eq : (⟨scSetZ S.sets.length j.1, hz1⟩ : Fin I.numVertices) =
            ⟨scSetZ S.sets.length j.1, hz2⟩ := rfl
        let p0 : ArrowWalk G.Hom ⟨scSetV j.1, hv1⟩ ⟨scSink, ht2⟩ :=
          ((ArrowWalk.nil ⟨scSetV j.1, hv1⟩).cons h1).cons h2
        let p : ArrowWalk G.Hom c.1 c.2.1 :=
          @Quiver.Path.cast _ ⟨G.Hom⟩ _ _ _ _ hvc.symm htc.symm p0
        have hp_arr : ∀ a ∈ p.arrows, a = e1 ∨ a = e2 := by
          intro a ha
          have ha' : a ∈ p0.arrows := by rwa [hcast_arr hvc.symm htc.symm p0] at ha
          simpa [p0, e1, e2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] using ha'
        refine ⟨p, fun a ha ↦ ?_, fun h ↦ absurd h hcA, fun j' hj' _ a ha ↦ ?_,
          fun hge _ ↦ by omega⟩
        · rcases hp_arr a ha with rfl | rfl
          · exact Finset.mem_union_left _ he1_med
          · exact Finset.mem_union_left _ he2_med
        · have hj_eq : j' = j := Fin.ext hj'.symm
          subst hj_eq
          rcases hp_arr a ha with rfl | rfl
          · exact ⟨he1_med, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨he2_med, Or.inr ⟨rfl, rfl⟩⟩
      · -- Item edge `c ∈ E_U`: pick `j ∈ C` covering `i` and route `v_u/v'_u → v_S j → z_S j → t`.
        have hge_m : S.sets.length ≤ (I.edgeEquiv hwf c).1 := Nat.le_of_not_lt hset
        obtain ⟨i, hi, hu_cases, ht_eq, _⟩ := scEdge_item_spec hα0 hα1 S c hge_m hidx_lt
        obtain ⟨j, hjC, huj⟩ := hC _ (List.getElem_mem hi)
        have huj_getD : S.ground.getD i 0 ∈ S.sets.getD j.1 [] := by
          rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ j.isLt]
        have hm1 : ((c.1.1, scSetV j.1), (1 : ℚ)) ∈ I.edges := by
          rcases hu_cases with hu | hu
          · rw [hu]
            exact mem_scToMMCFSInstance_edges_iff.2
              (Or.inr (Or.inr (Or.inr ⟨i, hi, j.1, j.isLt, huj_getD, Or.inl rfl⟩)))
          · rw [hu]
            exact mem_scToMMCFSInstance_edges_iff.2
              (Or.inr (Or.inr (Or.inr ⟨i, hi, j.1, j.isLt, huj_getD, Or.inr rfl⟩)))
        have hm2 : ((scSetV j.1, scSetZ S.sets.length j.1), (1 : ℚ)) ∈ I.edges :=
          mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨j.1, j.isLt, Or.inl rfl⟩)))
        have hm3 : ((scSetZ S.sets.length j.1, scSink), (1 : ℚ)) ∈ I.edges :=
          mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨j.1, j.isLt, Or.inr rfl⟩)))
        obtain ⟨hu1, hv1, h1, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm1
        obtain ⟨hv2, hz2, h2, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm2
        obtain ⟨hz3, ht3, h3, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm3
        let e1 : G.Edge := ⟨⟨c.1.1, hu1⟩, ⟨scSetV j.1, hv1⟩, h1⟩
        let e2 : G.Edge := ⟨⟨scSetV j.1, hv2⟩, ⟨scSetZ S.sets.length j.1, hz2⟩, h2⟩
        let e3 : G.Edge := ⟨⟨scSetZ S.sets.length j.1, hz3⟩, ⟨scSink, ht3⟩, h3⟩
        have he1_med : e1 ∈ G.medFinset := by
          rw [scToMMCFSInstance_medFinset_iff hα0 hα1 hcov]
          by_contra hlt'
          push Not at hlt'
          by_cases h' : (I.edgeEquiv hwf e1).1 < S.sets.length
          · have h2' := (scEdge_eq_of_lt_sets hα0 hα1 S e1 h').2.1
            simp only [e1, scSetV_eq, scSink_eq] at h2'; omega
          · rcases scEdge_item_spec hα0 hα1 S e1 (Nat.le_of_not_lt h') hlt' with
              ⟨_, _, _, h2', _⟩
            simp only [e1, scSetV_eq, scSink_eq] at h2'; omega
        have he2_med : e2 ∈ G.medFinset := by
          rw [scToMMCFSInstance_medFinset_iff hα0 hα1 hcov]
          by_contra hlt'
          push Not at hlt'
          by_cases h' : (I.edgeEquiv hwf e2).1 < S.sets.length
          · have h2' := (scEdge_eq_of_lt_sets hα0 hα1 S e2 h').2.1
            simp only [e2, scSetZ_eq, scSink_eq] at h2'; omega
          · rcases scEdge_item_spec hα0 hα1 S e2 (Nat.le_of_not_lt h') hlt' with
              ⟨_, _, _, h2', _⟩
            simp only [e2, scSetZ_eq, scSink_eq] at h2'; omega
        have he3_med : e3 ∈ G.medFinset := by
          rw [scToMMCFSInstance_medFinset_iff hα0 hα1 hcov]
          by_contra hlt'
          push Not at hlt'
          by_cases h' : (I.edgeEquiv hwf e3).1 < S.sets.length
          · have h1' := (scEdge_eq_of_lt_sets hα0 hα1 S e3 h').1
            dsimp only [I] at h'
            change scSetZ S.sets.length j.1 = scSetV _ at h1'
            simp only [scSetZ_eq, scSetV_eq] at h1'; omega
          · rcases scEdge_item_spec hα0 hα1 S e3 (Nat.le_of_not_lt h') hlt' with
              ⟨_, _, h1' | h1', _, _⟩ <;>
                (simp only [e3, scSetZ_eq, scItemV_eq, scItemV'_eq] at h1'; omega)
        have huc : c.1 = ⟨c.1.1, hu1⟩ := Fin.ext rfl
        have htc : c.2.1 = ⟨scSink, ht3⟩ := Fin.ext ht_eq
        let p0 : ArrowWalk G.Hom ⟨c.1.1, hu1⟩ ⟨scSink, ht3⟩ :=
          (((ArrowWalk.nil ⟨c.1.1, hu1⟩).cons h1).cons h2).cons h3
        let p : ArrowWalk G.Hom c.1 c.2.1 :=
          @Quiver.Path.cast _ ⟨G.Hom⟩ _ _ _ _ huc.symm htc.symm p0
        have hp_arr : ∀ a ∈ p.arrows, a = e1 ∨ a = e2 ∨ a = e3 := by
          intro a ha
          have ha' : a ∈ p0.arrows := by rwa [hcast_arr huc.symm htc.symm p0] at ha
          simpa [p0, e1, e2, e3, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, or_assoc] using ha'
        refine ⟨p, fun a ha ↦ ?_, fun h ↦ absurd h hcA, fun j' hj' _ ↦ by omega,
          fun _ _ a ha ↦ ?_⟩
        · rcases hp_arr a ha with rfl | rfl | rfl
          · exact Finset.mem_union_left _ he1_med
          · exact Finset.mem_union_left _ he2_med
          · exact Finset.mem_union_left _ he3_med
        · rcases hp_arr a ha with rfl | rfl | rfl
          · refine ⟨he1_med, fun j' hj'C ↦ ?_⟩
            rcases hu_cases with hu | hu <;>
              (dsimp [e1]; rw [hu]; simp only [scItemV_eq, scItemV'_eq, scSetV_eq, scSetZ_eq];
                constructor <;> omega)
          · refine ⟨he2_med, fun j' hj'C ↦ ?_⟩
            have hjne : j.1 ≠ j'.1 := fun h ↦ hj'C (Fin.ext h.symm ▸ hjC)
            simp only [e2, scSetV_eq, scSetZ_eq]; constructor <;> omega
          · refine ⟨he3_med, fun j' hj'C ↦ ?_⟩
            have hjne : j.1 ≠ j'.1 := fun h ↦ hj'C (Fin.ext h.symm ▸ hjC)
            simp only [e3, scSetV_eq, scSetZ_eq]; constructor <;> omega
  let P : ∀ c : G.Edge, ArrowWalk G.Hom c.1 c.2.1 := fun c ↦ (hP_ex c).choose
  have hP_memA : ∀ c a, a ∈ (P c).arrows → a ∈ A := fun c ↦ (hP_ex c).choose_spec.1
  have hP_inA : ∀ c, c ∈ A → P c = (ArrowWalk.nil c.1).cons c.2.2 :=
    fun c ↦ (hP_ex c).choose_spec.2.1
  have hP_setOut : ∀ c (j : Fin S.sets.length), (I.edgeEquiv hwf c).1 = j.1 → j ∉ C →
      ∀ a ∈ (P c).arrows, a ∈ G.medFinset ∧
        ((a.1.1 = scSetV j.1 ∧ a.2.1.1 = scSetZ S.sets.length j.1) ∨
         (a.1.1 = scSetZ S.sets.length j.1 ∧ a.2.1.1 = scSink)) :=
    fun c ↦ (hP_ex c).choose_spec.2.2.1
  have hP_item : ∀ c, S.sets.length ≤ (I.edgeEquiv hwf c).1 →
      (I.edgeEquiv hwf c).1 < S.sets.length + 2 * S.ground.length →
      ∀ a ∈ (P c).arrows, a ∈ G.medFinset ∧
        ∀ (j : Fin S.sets.length), j ∉ C →
          a.1.1 ≠ scSetV j.1 ∧ a.1.1 ≠ scSetZ S.sets.length j.1 :=
    fun c ↦ (hP_ex c).choose_spec.2.2.2
  let f : G.Edge → G.Edge → ℚ := fun c ↦
    G.ofAssignment (walkAssignment (P c) (α * G.ecap c))
  have hf_apply : ∀ c a : G.Edge, f c a = if a ∈ (P c).arrows then α * G.ecap c else 0 := by
    intro c a; dsimp only [f]; rw [CapacitatedDigraph.ofAssignment_apply]
    by_cases ha : a ∈ (P c).arrows
    · rw [walkAssignment_eq_of_mem (G.isPath_of_isDAG hdag _).nodup_arrows _ ha]; simp [ha]
    · rw [walkAssignment_eq_zero_of_notMem _ _ ha]; simp [ha]
  refine ⟨A, ?_, hcard⟩
  rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (A : Set G.Edge)]
  refine ⟨f,
    fun c a ↦ walkAssignment_nonneg (P c) (mul_nonneg hα0.le (G.ecap_pos c).le) a.1 a.2.1 a.2.2,
    fun c ↦ G.flowConserves_walkAssignment (P c) (α * G.ecap c),
    fun a ↦ ?_,
    fun a ha c ↦ by
      have hnot : a ∉ (P c).arrows := fun hm ↦ ha (Finset.mem_coe.2 (hP_memA c a hm))
      rw [hf_apply]; simp only [hnot, ↓reduceIte]⟩
  -- Capacity verification on every edge `a : G.Edge`.
  by_cases haA : a ∈ A
  · -- Partition commodities `Finset.univ` into `A`, `E_setOut` (`j ∉ C`), and `E_item`.
    let E_setOut : Finset G.Edge := (Finset.univ.filter (· ∉ C)).map embSet
    let E_item : Finset G.Edge := Finset.univ.filter fun c ↦
      S.sets.length ≤ (I.edgeEquiv hwf c).1 ∧
        (I.edgeEquiv hwf c).1 < S.sets.length + 2 * S.ground.length
    have hsum_A : ∑ c ∈ A, f c a = α * G.ecap a := by
      have hterm : ∀ c ∈ A, f c a = if c = a then α * G.ecap a else 0 := by
        intro c hcA
        rw [hf_apply, hP_inA c hcA]
        simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
        by_cases hca : c = a
        · subst hca; simp
        · simp [hca, Ne.symm hca]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [haA, ↓reduceIte]
    have hdisj1 : Disjoint A E_setOut := Finset.disjoint_left.2 fun c hcA hcOut ↦ by
      rcases Finset.mem_map.1 hcOut with ⟨j, hj, rfl⟩
      have hjC : j ∉ C := (Finset.mem_filter.1 hj).2
      rcases Finset.mem_union.1 hcA with hM | hS
      · have hge := (hmed_iff (embSet j)).1 hM
        rw [hemb_idx j] at hge; omega
      · rcases Finset.mem_map.1 hS with ⟨j', hj'C, heq⟩
        exact hjC (embSet.injective heq ▸ hj'C)
    have hdisj2 : Disjoint (A ∪ E_setOut) E_item := Finset.disjoint_left.2 fun c h1 h2 ↦ by
      have hbounds := (Finset.mem_filter.1 h2).2
      rcases Finset.mem_union.1 h1 with hcA | hcOut
      · rcases Finset.mem_union.1 hcA with hM | hS
        · have := (hmed_iff c).1 hM; omega
        · rcases Finset.mem_map.1 hS with ⟨j, -, rfl⟩
          rw [hemb_idx j] at hbounds; omega
      · rcases Finset.mem_map.1 hcOut with ⟨j, -, rfl⟩
        rw [hemb_idx j] at hbounds; omega
    have huniv : (Finset.univ : Finset G.Edge) = (A ∪ E_setOut) ∪ E_item := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      by_cases hge : S.sets.length + 2 * S.ground.length ≤ (I.edgeEquiv hwf c).1
      · exact Or.inl (Or.inl (Finset.mem_union_left _
          ((scToMMCFSInstance_medFinset_iff hα0 hα1 hcov c).2 hge)))
      · by_cases hlt : (I.edgeEquiv hwf c).1 < S.sets.length
        · let j : Fin S.sets.length := ⟨(I.edgeEquiv hwf c).1, hlt⟩
          have hc_eq : embSet j = c :=
            (I.edgeEquiv hwf).injective (Fin.ext (hemb_idx j))
          by_cases hjC : j ∈ C
          · exact Or.inl (Or.inl (Finset.mem_union_right _ (Finset.mem_map.2 ⟨j, hjC, hc_eq⟩)))
          · exact Or.inl (Or.inr (Finset.mem_map.2
              ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjC⟩, hc_eq⟩))
        · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, by omega⟩)
    rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hsum_A]
    -- Case split: `a ∈ A_set` vs `a ∈ G.medFinset`.
    rcases Finset.mem_union.1 haA with haM | haS
    · have hcap_a : G.ecap a = 1 :=
        scEdge_med_cap hα0 hα1 S a ((scToMMCFSInstance_medFinset_iff hα0 hα1 hcov a).1 haM)
      rw [hcap_a, mul_one]
      by_cases hOutUse : ∃ j : Fin S.sets.length, j ∉ C ∧
          (a.1.1 = scSetV j.1 ∨ a.1.1 = scSetZ S.sets.length j.1)
      · -- `a` belongs to `(v_S j, z_S j)` or `(z_S j, t)` for a UNIQUE `j ∉ C`.
        rcases hOutUse with ⟨j₀, hj₀C, hj₀a⟩
        have hitem_zero : ∑ c ∈ E_item, f c a = 0 := by
          refine Finset.sum_eq_zero fun c hc ↦ ?_
          rw [hf_apply]
          have hnot : a ∉ (P c).arrows := fun hm ↦ by
            have hb := (Finset.mem_filter.1 hc).2
            have hne := (hP_item c hb.1 hb.2 a hm).2 j₀ hj₀C
            rcases hj₀a with h | h
            · exact hne.1 h
            · exact hne.2 h
          simp [hnot]
        have hsetOut_le : ∑ c ∈ E_setOut, f c a ≤ 1 - α := by
          rw [Finset.sum_map]
          have hzero_other : ∀ j ∈ Finset.univ.filter (· ∉ C),
              j ≠ j₀ → f (embSet j) a = 0 := by
            intro j hj hne
            rw [hf_apply]
            have hnot : a ∉ (P (embSet j)).arrows := fun hm ↦ by
              have hsp := (hP_setOut (embSet j) j (hemb_idx j) (Finset.mem_filter.1 hj).2
                a hm).2
              have hne' : j.1 ≠ j₀.1 := fun h ↦ hne (Fin.ext h)
              rcases hj₀a with h | h <;> rcases hsp with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                (rw [h] at h1; simp only [scSetV_eq, scSetZ_eq] at h1; omega)
            simp [hnot]
          have hj₀_mem : j₀ ∈ Finset.univ.filter (· ∉ C) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀C⟩
          rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ hzero_other j hj hne)
            (fun h ↦ absurd hj₀_mem h)]
          rw [hf_apply]
          have hcap_j0 : G.ecap (embSet j₀) = scCapSet α :=
            (scEdge_eq_of_lt_sets hα0 hα1 S (embSet j₀) ((hemb_idx j₀).symm ▸ j₀.isLt)).2.2
          rw [hcap_j0]
          have hmul : α * scCapSet α = 1 - α := by
            rw [scCapSet_eq]; field_simp [hα0.ne']
          rw [hmul]
          split_ifs <;> linarith
        linarith
      · -- No `j ∉ C` touches `a`, so `∑_{E_setOut} = 0` and `∑_{E_item} ≤ 2n * α * ε ≤ 1 - α`.
        push Not at hOutUse
        have hsetOut_zero : ∑ c ∈ E_setOut, f c a = 0 := by
          rw [Finset.sum_map]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [hf_apply]
          have hnot : a ∉ (P (embSet j)).arrows := fun hm ↦ by
            have hjC := (Finset.mem_filter.1 hj).2
            have hsp := (hP_setOut (embSet j) j (hemb_idx j) hjC a hm).2
            rcases hsp with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hOutUse j hjC).1 h1
            · exact (hOutUse j hjC).2 h1
          simp [hnot]
        have hitem_card : E_item.card ≤ 2 * S.ground.length := by
          have hinj : Set.InjOn (fun c : G.Edge ↦ (I.edgeEquiv hwf c).1 - S.sets.length)
              (E_item : Set G.Edge) := fun c₁ hc₁ c₂ hc₂ h ↦ by
            have h1 := (Finset.mem_filter.1 hc₁).2
            have h2 := (Finset.mem_filter.1 hc₂).2
            dsimp only at h
            apply (I.edgeEquiv hwf).injective
            exact Fin.ext (by omega)
          have hsub : E_item.image (fun c ↦ (I.edgeEquiv hwf c).1 - S.sets.length) ⊆
              Finset.range (2 * S.ground.length) := by
            intro x hx
            rcases Finset.mem_image.1 hx with ⟨c, hc, rfl⟩
            have h1 := (Finset.mem_filter.1 hc).2
            exact Finset.mem_range.2 (by omega)
          calc E_item.card
              = (E_item.image (fun c ↦ (I.edgeEquiv hwf c).1 - S.sets.length)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (2 * S.ground.length)).card := Finset.card_le_card hsub
            _ = 2 * S.ground.length := Finset.card_range _
        have hitem_le : ∑ c ∈ E_item, f c a ≤ 1 - α := by
          calc ∑ c ∈ E_item, f c a
              ≤ ∑ _c ∈ E_item, α * scCapItem α S.ground.length := Finset.sum_le_sum fun c hc ↦ by
                have hb := (Finset.mem_filter.1 hc).2
                obtain ⟨_, _, _, _, hcap_c⟩ := scEdge_item_spec hα0 hα1 S c hb.1 hb.2
                rw [hf_apply, hcap_c]
                split_ifs
                · exact le_rfl
                · exact mul_nonneg hα0.le (scCapItem_pos hα1 _).le
            _ = (E_item.card : ℚ) * (α * scCapItem α S.ground.length) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * S.ground.length : ℚ) * (α * scCapItem α S.ground.length) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hitem_card)
                  (mul_nonneg hα0.le (scCapItem_pos hα1 _).le)
            _ ≤ 1 - α := two_mul_ground_mul_alpha_scCapItem_le hα0 hα1 S.ground.length
        linarith
    · -- `a ∈ A_set`: neither `E_setOut` nor `E_item` ever traverses a non-MED edge `a`!
      have ha_not_med : a ∉ G.medFinset := Finset.disjoint_right.1 hdisj haS
      have hsetOut_zero : ∑ c ∈ E_setOut, f c a = 0 := by
        rw [Finset.sum_map]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hf_apply]
        have hnot : a ∉ (P (embSet j)).arrows := fun hm ↦
          ha_not_med (hP_setOut (embSet j) j (hemb_idx j) (Finset.mem_filter.1 hj).2 a hm).1
        simp [hnot]
      have hitem_zero : ∑ c ∈ E_item, f c a = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        rw [hf_apply]
        have hb := (Finset.mem_filter.1 hc).2
        have hnot : a ∉ (P c).arrows := fun hm ↦ ha_not_med (hP_item c hb.1 hb.2 a hm).1
        simp [hnot]
      rw [hsetOut_zero, hitem_zero, add_zero, add_zero]
      exact mul_le_of_le_one_left (G.ecap_pos a).le hα1.le
  · -- `a ∉ A`: zero flow on `a`.
    have h0 : ∑ c : G.Edge, f c a = 0 := Finset.sum_eq_zero fun c _ ↦ by
      have hnot : a ∉ (P c).arrows := fun hm ↦ haA (hP_memA c a hm)
      rw [hf_apply]; simp only [hnot, ↓reduceIte]
    rw [h0]; exact (G.ecap_pos a).le

/-! ### Backward Soundness: Uncovered Items Force Both Item Edges Into `A` -/

/-- Helper: in any feasible MMCFS edge flow `f` on `scToMMCFSInstance α S` supported on `A`, if a
set edge `(v_S j, t)` is absent from `A`, then the unique MED edge `e_vz = (v_S j, z_S j)` is
completely saturated by its own commodity `e_vz` and the set commodity `e_set`, so EVERY other
commodity sends `0` flow across `e_vz`. -/
private theorem scFlow_eq_zero_on_vz_of_set_notMem {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : SetSystem} {A : Set ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge}
    {f : ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge →
      ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge → ℚ}
    (hf_nn : ∀ c a, 0 ≤ f c a)
    (hf_cons : ∀ c, ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).FlowConserves c.1 c.2.1
        (α * ((scToMMCFSInstance α S).toDigraph
          (scToMMCFSInstance_isWellFormed hα0 hα1 S)).ecap c) (f c))
    (hf_cap : ∀ a, ∑ c, f c a ≤ ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).ecap a)
    (hf_supp : ∀ a, a ∉ A → ∀ c, f c a = 0)
    {j : Fin S.sets.length}
    {e_set e_vz : ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge}
    (he_set : e_set.1.1 = scSetV j.1 ∧ e_set.2.1.1 = scSink)
    (he_vz : e_vz.1.1 = scSetV j.1 ∧ e_vz.2.1.1 = scSetZ S.sets.length j.1)
    (hnotA : e_set ∉ A)
    {c : ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge}
    (hc1 : c ≠ e_vz) (hc2 : c ≠ e_set) :
    f c e_vz = 0 := by
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let G := I.toDigraph hwf
  have hsimp := scToMMCFSInstance_isSimple hα0 hα1 S
  -- Step 1: `G.ecap e_vz = 1` and `G.ecap e_set = scCapSet α`.
  have hcap_vz : G.ecap e_vz = 1 := by
    have hmem := mem_scToMMCFSInstance_edges_iff.1 (List.getElem_mem e_vz.2.2.1.isLt)
    have h2 : ((scToMMCFSInstance α S).edges[e_vz.2.2.1.1]'e_vz.2.2.1.isLt).1.2 =
        scSetZ S.sets.length j.1 := e_vz.2.2.2.2.trans he_vz.2
    change ((scToMMCFSInstance α S).edges[e_vz.2.2.1.1]'e_vz.2.2.1.isLt).2 = 1
    rcases hmem with ⟨j', hj', heq⟩ | ⟨i', _, heq | heq⟩ | ⟨j', hj', heq | heq⟩ |
        ⟨i', _, j', hj', _, heq | heq⟩
    · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
    · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
    · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
    · exact congrArg Prod.snd heq
    · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
    · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSetV_eq] at c; omega
    · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSetV_eq] at c; omega
  have hcap_set : G.ecap e_set = scCapSet α := by
    have hmem := mem_scToMMCFSInstance_edges_iff.1 (List.getElem_mem e_set.2.2.1.isLt)
    have h1 : ((scToMMCFSInstance α S).edges[e_set.2.2.1.1]'e_set.2.2.1.isLt).1.1 = scSetV j.1 :=
      e_set.2.2.2.1.trans he_set.1
    have h2 : ((scToMMCFSInstance α S).edges[e_set.2.2.1.1]'e_set.2.2.1.isLt).1.2 = scSink :=
      e_set.2.2.2.2.trans he_set.2
    change ((scToMMCFSInstance α S).edges[e_set.2.2.1.1]'e_set.2.2.1.isLt).2 = scCapSet α
    rcases hmem with ⟨j', hj', heq⟩ | ⟨i', _, heq | heq⟩ | ⟨j', hj', heq | heq⟩ |
        ⟨i', _, j', hj', _, heq | heq⟩
    · exact congrArg Prod.snd heq
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV_eq] at c; omega
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV'_eq] at c; omega
    · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSink_eq, scSetZ_eq] at c; omega
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scSetZ_eq] at c; omega
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV_eq] at c; omega
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV'_eq] at c; omega
  -- Step 2: Every edge entering `z_S j` is `e_vz`, so `f e_vz e_vz ≥ α`.
  have hin_z : ∀ (u : Fin I.numVertices) (h : G.Hom u e_vz.2.1),
      (⟨u, e_vz.2.1, h⟩ : G.Edge) = e_vz := by
    intro u h
    have hmem := mem_scToMMCFSInstance_edges_iff.1 (List.getElem_mem h.1.isLt)
    have h2 : (I.edges[h.1.1]'h.1.isLt).1.2 = scSetZ S.sets.length j.1 := h.2.2.trans he_vz.2
    have hu_eq : u = e_vz.1 := by
      apply Fin.ext
      rw [he_vz.1, ← h.2.1]
      change (I.edges[h.1.1]'h.1.isLt).1.1 = scSetV j.1
      rcases hmem with ⟨j', hj', heq⟩ | ⟨i', _, heq | heq⟩ | ⟨j', hj', heq | heq⟩ |
          ⟨i', _, j', hj', _, heq | heq⟩
      · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
      · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
      · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
      · have hj'eq : j' = j.1 := by
          have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq] at c; omega
        rw [congrArg (fun x ↦ x.1.1) heq, hj'eq]
      · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSink_eq] at c; omega
      · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSetV_eq] at c; omega
      · have c := congrArg (·.1.2) heq; rw [h2] at c; simp only [scSetZ_eq, scSetV_eq] at c; omega
    subst hu_eq
    exact congrArg (fun x ↦ (⟨e_vz.1, e_vz.2.1, x⟩ : G.Edge)) ((hsimp _ _).elim h e_vz.2.2)
  have hf_vz_ge : α ≤ f e_vz e_vz := by
    have hex := hf_cons e_vz e_vz.2.1
    have hne_end : e_vz.2.1 ≠ e_vz.1 := (G.src_ne_tgt e_vz).symm
    dsimp only [G, I] at hcap_vz
    simp only [↓reduceIte, hne_end, hcap_vz, mul_one, sub_zero] at hex
    rw [excessAt_def] at hex
    simp only [CapacitatedDigraph.toAssignment_apply] at hex
    have hout_nn : 0 ≤ ∑ w : Fin I.numVertices, ∑ a : G.Hom e_vz.2.1 w,
        f e_vz ⟨e_vz.2.1, w, a⟩ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
    have hin_eq : (∑ w : Fin I.numVertices, ∑ a : G.Hom w e_vz.2.1, f e_vz ⟨w, e_vz.2.1, a⟩) =
        f e_vz e_vz := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e_vz.1)]
      have hother : ∑ w ∈ Finset.univ.erase e_vz.1,
          ∑ a : G.Hom w e_vz.2.1, f e_vz ⟨w, e_vz.2.1, a⟩ = 0 :=
        Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun a _ ↦ by
          exact absurd (congrArg Sigma.fst (hin_z w a)) (Finset.mem_erase.1 hw).1
      rw [hother, add_zero]
      have hun : (Finset.univ : Finset (G.Hom e_vz.1 e_vz.2.1)) = {e_vz.2.2} := by
        ext a; simp [(hsimp _ _).elim a e_vz.2.2]
      rw [hun, Finset.sum_singleton]
    change (∑ w : Fin I.numVertices, ∑ a : G.Hom w e_vz.2.1, f e_vz ⟨w, e_vz.2.1, a⟩) -
      (∑ w : Fin I.numVertices, ∑ a : G.Hom e_vz.2.1 w, f e_vz ⟨e_vz.2.1, w, a⟩) = α at hex
    rw [hin_eq] at hex
    linarith
  -- Step 3: Every edge leaving `v_S j` is either `e_set` or `e_vz`, so `f e_set e_vz ≥ 1 - α`.
  have hout_v : ∀ (w : Fin I.numVertices) (h : G.Hom e_set.1 w),
      (⟨e_set.1, w, h⟩ : G.Edge) = e_set ∨ (⟨e_set.1, w, h⟩ : G.Edge) = e_vz := by
    intro w h
    have hmem := mem_scToMMCFSInstance_edges_iff.1 (List.getElem_mem h.1.isLt)
    have h1 : (I.edges[h.1.1]'h.1.isLt).1.1 = scSetV j.1 := h.2.1.trans he_set.1
    have hv_eq : e_set.1 = e_vz.1 := Fin.ext (he_set.1.trans he_vz.1.symm)
    rcases hmem with ⟨j', hj', heq⟩ | ⟨i', _, heq | heq⟩ | ⟨j', hj', heq | heq⟩ |
        ⟨i', _, j', hj', _, heq | heq⟩
    · have hw : w = e_set.2.1 := Fin.ext (h.2.2.symm.trans
        ((congrArg (fun x ↦ x.1.2) heq).trans he_set.2.symm))
      subst hw
      exact Or.inl (congrArg (fun x ↦ (⟨e_set.1, e_set.2.1, x⟩ : G.Edge))
        ((hsimp _ _).elim h e_set.2.2))
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV_eq] at c; omega
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV'_eq] at c; omega
    · have hj'eq : j' = j.1 := by
        have := congrArg (fun x ↦ x.1.1) heq; rw [h1] at this; simp only [scSetV_eq] at this; omega
      have hw : w = e_vz.2.1 := Fin.ext (h.2.2.symm.trans
        ((congrArg (fun x ↦ x.1.2) heq).trans (hj'eq ▸ he_vz.2.symm)))
      subst hw
      rcases e_vz with ⟨v1, v2, hvz⟩
      dsimp only at hv_eq
      subst hv_eq
      exact Or.inr (congrArg (fun x ↦ (⟨e_set.1, v2, x⟩ : G.Edge)) ((hsimp _ _).elim h hvz))
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scSetZ_eq] at c; omega
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV_eq] at c; omega
    · have c := congrArg (·.1.1) heq; rw [h1] at c; simp only [scSetV_eq, scItemV'_eq] at c; omega
  have hf_set_ge : 1 - α ≤ f e_set e_vz := by
    have hex := hf_cons e_set e_set.1
    have hne_end : e_set.1 ≠ e_set.2.1 := G.src_ne_tgt e_set
    have hmul : α * G.ecap e_set = 1 - α := by
      rw [hcap_set]; rw [scCapSet_eq]; field_simp [hα0.ne']
    dsimp only [G, I] at hmul
    simp only [hne_end, ↓reduceIte, hmul, zero_sub] at hex
    rw [excessAt_def] at hex
    simp only [CapacitatedDigraph.toAssignment_apply] at hex
    have hin_nn : 0 ≤ ∑ w : Fin I.numVertices, ∑ a : G.Hom w e_set.1,
        f e_set ⟨w, e_set.1, a⟩ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
    have hout_eq : (∑ w : Fin I.numVertices, ∑ a : G.Hom e_set.1 w, f e_set ⟨e_set.1, w, a⟩) =
        f e_set e_vz := by
      have hne_wz : e_vz.2.1 ≠ e_set.2.1 := fun h ↦ by
        have := congrArg Fin.val h; rw [he_vz.2, he_set.2] at this
        simp only [scSetZ_eq, scSink_eq] at this; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e_vz.2.1)]
      have hother : ∑ w ∈ Finset.univ.erase e_vz.2.1,
          ∑ a : G.Hom e_set.1 w, f e_set ⟨e_set.1, w, a⟩ = 0 :=
        Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun a _ ↦ by
          rcases hout_v w a with h1 | h2
          · rw [h1]; exact hf_supp e_set hnotA e_set
          · exact absurd (congrArg (fun x : G.Edge ↦ x.2.1) h2) (Finset.mem_erase.1 hw).1
      rw [hother, add_zero]
      have hv_eq : e_set.1 = e_vz.1 := Fin.ext (he_set.1.trans he_vz.1.symm)
      rcases e_vz with ⟨v1, v2, hvz⟩
      dsimp only at hv_eq ⊢
      subst hv_eq
      have hun : (Finset.univ : Finset (G.Hom e_set.1 v2)) = {hvz} := by
        ext a; simp [(hsimp _ _).elim a hvz]
      rw [hun, Finset.sum_singleton]
    change (∑ w : Fin I.numVertices, ∑ a : G.Hom w e_set.1, f e_set ⟨w, e_set.1, a⟩) -
      (∑ w : Fin I.numVertices, ∑ a : G.Hom e_set.1 w, f e_set ⟨e_set.1, w, a⟩) = -(1 - α) at hex
    rw [hout_eq] at hex
    linarith
  -- Step 4: Capacity `∑ c', f c' e_vz ≤ 1` forces `f c e_vz = 0`!
  have hne_vz_set : e_vz ≠ e_set := fun h ↦ by
    have := congrArg (fun x : G.Edge ↦ x.2.1.1) h; rw [he_vz.2, he_set.2] at this
    simp only [scSetZ_eq, scSink_eq] at this; omega
  have hcap_le := hf_cap e_vz
  rw [hcap_vz] at hcap_le
  have hsub_sum : f e_vz e_vz + f e_set e_vz + f c e_vz ≤ ∑ c' : G.Edge, f c' e_vz := by
    have h3 : ({e_vz, e_set, c} : Finset G.Edge).sum (fun c' ↦ f c' e_vz) ≤
        ∑ c' : G.Edge, f c' e_vz :=
      Finset.sum_le_univ_sum_of_nonneg fun c' ↦ hf_nn c' e_vz
    have hnot1 : e_vz ∉ ({e_set, c} : Finset G.Edge) := by
      simp [hne_vz_set, hc1.symm]
    have hnot2 : e_set ∉ ({c} : Finset G.Edge) := by
      simp [hc2.symm]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton] at h3
    linarith
  linarith [hf_nn c e_vz]

/-- **Core backward lemma (`main.tex:824-839`)**: In any feasible MMCFS solution `A` for
`scToMMCFSInstance α S`, if no set `j` with `e_set j ∈ A` contains `S.ground[i]`, then BOTH item
edges `(v_u i, t)` and `(v'_u i, t)` (at indices `m + 2*i` and `m + 2*i + 1`) belong to `A`. -/
theorem scToMMCFSInstance_item_edges_of_uncovered {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : SetSystem} {A : Set ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge}
    (hfeas : ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).IsMMCFSFeasible hα0.le A)
    {i : ℕ} (hi : i < S.ground.length)
    (huncov : ∀ (j : Fin S.sets.length)
      (e_set : ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge),
      ((scToMMCFSInstance α S).edgeEquiv
        (scToMMCFSInstance_isWellFormed hα0 hα1 S) e_set).1 = j.1 →
      e_set ∈ A → S.ground[i]'hi ∉ S.sets[j])
    {e_item : ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge}
    (he_item : (e_item.1.1 = scItemV S.sets.length i ∨ e_item.1.1 = scItemV' S.sets.length i) ∧
      e_item.2.1.1 = scSink) :
    e_item ∈ A := by
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let G := I.toDigraph hwf
  have hsimp := scToMMCFSInstance_isSimple hα0 hα1 S
  obtain ⟨f, hf_nn, hf_cons, hf_cap, hf_supp⟩ :=
    (G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le A).1 hfeas
  by_contra hnotA
  -- Show `f e_item a = 0` for EVERY edge `a` leaving `e_item.1`!
  have hout_zero : ∀ (w : Fin I.numVertices) (h : G.Hom e_item.1 w),
      f e_item ⟨e_item.1, w, h⟩ = 0 := by
    intro w h
    have hmem := mem_scToMMCFSInstance_edges_iff.1 (List.getElem_mem h.1.isLt)
    have h1 : (I.edges[h.1.1]'h.1.isLt).1.1 = e_item.1.1 := h.2.1
    rcases hmem with ⟨j, hj, heq⟩ | ⟨i', hi', heq | heq⟩ | ⟨j, hj, heq | heq⟩ |
        ⟨i', hi', j, hj, hmem_inc, heq⟩
    · have := congrArg (fun x ↦ x.1.1) heq; rw [h1] at this
      rcases he_item.1 with hu | hu <;>
        (rw [hu] at this; simp only [scItemV_eq, scItemV'_eq, scSetV_eq] at this; omega)
    · -- Direct item edge `(e_item.1, t) = e_item ∉ A`!
      have hw : w = e_item.2.1 := Fin.ext (h.2.2.symm.trans
        ((congrArg (fun x ↦ x.1.2) heq).trans he_item.2.symm))
      subst hw
      have heq_e : (⟨e_item.1, e_item.2.1, h⟩ : G.Edge) = e_item :=
        congrArg (fun x ↦ (⟨e_item.1, e_item.2.1, x⟩ : G.Edge)) ((hsimp _ _).elim h e_item.2.2)
      rw [heq_e]; exact hf_supp e_item hnotA e_item
    · have hw : w = e_item.2.1 := Fin.ext (h.2.2.symm.trans
        ((congrArg (fun x ↦ x.1.2) heq).trans he_item.2.symm))
      subst hw
      have heq_e : (⟨e_item.1, e_item.2.1, h⟩ : G.Edge) = e_item :=
        congrArg (fun x ↦ (⟨e_item.1, e_item.2.1, x⟩ : G.Edge)) ((hsimp _ _).elim h e_item.2.2)
      rw [heq_e]; exact hf_supp e_item hnotA e_item
    · have := congrArg (fun x ↦ x.1.1) heq; rw [h1] at this
      rcases he_item.1 with hu | hu <;>
        (rw [hu] at this; simp only [scItemV_eq, scItemV'_eq, scSetV_eq] at this; omega)
    · have := congrArg (fun x ↦ x.1.1) heq; rw [h1] at this
      rcases he_item.1 with hu | hu <;>
        (rw [hu] at this; simp only [scItemV_eq, scItemV'_eq, scSetZ_eq] at this; omega)
    · -- Incidence edge `(v_u i, v_S j)` or `(v'_u i, v_S j)`: `S.ground[i] ∈ S.sets[j]`,
      -- so `e_set j ∉ A`!
      have hi'_eq : i' = i := by
        rcases heq with heq | heq <;>
        · have := congrArg (fun x ↦ x.1.1) heq; rw [h1] at this
          rcases he_item.1 with hu | hu <;>
            (rw [hu] at this; simp only [scItemV_eq, scItemV'_eq] at this; omega)
      subst i'
      have hw_val : w.1 = scSetV j := by
        rcases heq with heq | heq <;>
          exact h.2.2.symm.trans (congrArg (fun x ↦ x.1.2) heq)
      have huj : S.ground[i]'hi ∈ S.sets[j]'hj := by
        rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hmem_inc
      have htot : I.edges.length =
          S.sets.length + 2 * S.ground.length + (scEdgesMed S).length :=
        scToMMCFSInstance_edges_length α S
      let e_set : G.Edge := (I.edgeEquiv hwf).symm ⟨j, by omega⟩
      have he_set_idx : (I.edgeEquiv hwf e_set).1 = j := by simp [e_set]
      have he_set_notA : e_set ∉ A := fun hA ↦ huncov ⟨j, hj⟩ e_set he_set_idx hA huj
      have he_set_spec := scEdge_eq_of_lt_sets hα0 hα1 S e_set (he_set_idx ▸ hj)
      have hm_vz : ((scSetV j, scSetZ S.sets.length j), (1 : ℚ)) ∈ I.edges :=
        mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inl rfl⟩)))
      obtain ⟨hv1, hz1, hvz, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm_vz
      let e_vz : G.Edge := ⟨⟨scSetV j, hv1⟩, ⟨scSetZ S.sets.length j, hz1⟩, hvz⟩
      have hne1 : e_item ≠ e_vz := fun heq' ↦ by
        have := congrArg (fun x : G.Edge ↦ x.2.1.1) heq'; rw [he_item.2] at this
        simp only [e_vz, scSink_eq, scSetZ_eq] at this; omega
      have hne2 : e_item ≠ e_set := fun heq' ↦ by
        have := congrArg (fun x : G.Edge ↦ x.1.1) heq'
        rw [he_set_spec.1, he_set_idx] at this
        rcases he_item.1 with hu | hu <;>
          (rw [hu] at this; simp only [scItemV_eq, scItemV'_eq, scSetV_eq] at this; omega)
      have hfz : f e_item e_vz = 0 :=
        scFlow_eq_zero_on_vz_of_set_notMem hα0 hα1 hf_nn hf_cons hf_cap hf_supp
          (j := ⟨j, hj⟩) ⟨he_set_spec.1.trans (by rw [he_set_idx]), he_set_spec.2.1⟩
          ⟨rfl, rfl⟩ he_set_notA hne1 hne2
      -- Conservation of `f e_item` at `w = v_S j`: all outgoing flow from `v_S j` is `0`!
      have hex_w := hf_cons e_item w
      have hw_ne1 : w ≠ e_item.1 := fun h' ↦ by
        have := congrArg Fin.val h'; rw [hw_val] at this
        rcases he_item.1 with hu | hu <;>
          (rw [hu] at this; simp only [scSetV_eq, scItemV_eq, scItemV'_eq] at this; omega)
      have hw_ne2 : w ≠ e_item.2.1 := fun h' ↦ by
        have := congrArg Fin.val h'; rw [hw_val, he_item.2] at this
        simp only [scSetV_eq, scSink_eq] at this; omega
      simp only [hw_ne1, hw_ne2, ↓reduceIte, sub_self] at hex_w
      rw [excessAt_def] at hex_w
      simp only [CapacitatedDigraph.toAssignment_apply] at hex_w
      have hout_w : ∑ y : Fin I.numVertices, ∑ a : G.Hom w y, f e_item ⟨w, y, a⟩ = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        have hmem' := mem_scToMMCFSInstance_edges_iff.1 (List.getElem_mem a.1.isLt)
        have ha1 : (I.edges[a.1.1]'a.1.isLt).1.1 = scSetV j := a.2.1.trans hw_val
        rcases hmem' with ⟨j', hj', heq'⟩ | ⟨i'', _, heq' | heq'⟩ | ⟨j', hj', heq' | heq'⟩ |
            ⟨i'', _, j', hj', _, heq' | heq'⟩
        · have hw_eq : w = e_set.1 := Fin.ext (hw_val.trans
            (he_set_idx ▸ he_set_spec.1.symm))
          have hy_eq : y = e_set.2.1 := Fin.ext (a.2.2.symm.trans
            ((congrArg (fun x ↦ x.1.2) heq').trans he_set_spec.2.1.symm))
          have ha_eq : (⟨w, y, a⟩ : G.Edge) = e_set := by
            rcases e_set with ⟨es1, es2, hes⟩
            dsimp only at hw_eq hy_eq
            subst hw_eq; subst hy_eq
            exact congrArg (fun x ↦ (⟨w, y, x⟩ : G.Edge)) ((hsimp _ _).elim a hes)
          rw [ha_eq]; exact hf_supp e_set he_set_notA e_item
        · have := congrArg (fun x ↦ x.1.1) heq'; rw [ha1] at this
          simp only [scSetV_eq, scItemV_eq] at this; omega
        · have := congrArg (fun x ↦ x.1.1) heq'; rw [ha1] at this
          simp only [scSetV_eq, scItemV'_eq] at this; omega
        · have hj'eq : j' = j := by
            have c := congrArg (·.1.1) heq'; rw [ha1] at c; simp only [scSetV_eq] at c; omega
          have hw_eq : w = e_vz.1 := Fin.ext hw_val
          have hy_eq : y = e_vz.2.1 := Fin.ext (a.2.2.symm.trans
            ((congrArg (fun x ↦ x.1.2) heq').trans (by rw [hj'eq])))
          have ha_eq : (⟨w, y, a⟩ : G.Edge) = e_vz := by
            rcases e_vz with ⟨ev1, ev2, hev⟩
            dsimp only at hw_eq hy_eq
            subst hw_eq; subst hy_eq
            exact congrArg (fun x ↦ (⟨w, y, x⟩ : G.Edge)) ((hsimp _ _).elim a hev)
          rw [ha_eq]; exact hfz
        · have := congrArg (fun x ↦ x.1.1) heq'; rw [ha1] at this
          simp only [scSetV_eq, scSetZ_eq] at this; omega
        · have := congrArg (fun x ↦ x.1.1) heq'; rw [ha1] at this
          simp only [scSetV_eq, scItemV_eq] at this; omega
        · have := congrArg (fun x ↦ x.1.1) heq'; rw [ha1] at this
          simp only [scSetV_eq, scItemV'_eq] at this; omega
      change (∑ y : Fin I.numVertices, ∑ a : G.Hom y w, f e_item ⟨y, w, a⟩) -
        (∑ y : Fin I.numVertices, ∑ a : G.Hom w y, f e_item ⟨w, y, a⟩) = 0 at hex_w
      rw [hout_w, sub_zero] at hex_w
      have hle : f e_item ⟨e_item.1, w, h⟩ ≤
          ∑ y : Fin I.numVertices, ∑ a : G.Hom y w, f e_item ⟨y, w, a⟩ :=
        le_trans
          (Finset.single_le_sum (fun a _ ↦ hf_nn e_item ⟨e_item.1, w, a⟩) (Finset.mem_univ h))
          (Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun a _ ↦ hf_nn e_item ⟨y, w, a⟩)
            (Finset.mem_univ e_item.1))
      linarith [hf_nn e_item ⟨e_item.1, w, h⟩]
  -- Contradiction with `excessAt (f e_item) e_item.1 = -(α * G.ecap e_item) < 0`!
  have hex_u := hf_cons e_item e_item.1
  have hne : e_item.1 ≠ e_item.2.1 := G.src_ne_tgt e_item
  simp only [hne, ↓reduceIte, zero_sub] at hex_u
  rw [excessAt_def] at hex_u
  simp only [CapacitatedDigraph.toAssignment_apply] at hex_u
  have hin_nn : 0 ≤ ∑ y : Fin I.numVertices, ∑ a : G.Hom y e_item.1,
      f e_item ⟨y, e_item.1, a⟩ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
  have hout_0 : ∑ y : Fin I.numVertices, ∑ a : G.Hom e_item.1 y,
      f e_item ⟨e_item.1, y, a⟩ = 0 :=
    Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ hout_zero y a
  change (∑ y : Fin I.numVertices, ∑ a : G.Hom y e_item.1, f e_item ⟨y, e_item.1, a⟩) -
    (∑ y : Fin I.numVertices, ∑ a : G.Hom e_item.1 y, f e_item ⟨e_item.1, y, a⟩) =
    -(α * G.ecap e_item) at hex_u
  rw [hout_0, sub_zero] at hex_u
  have hpos : 0 < α * G.ecap e_item := mul_pos hα0 (G.ecap_pos e_item)
  linarith

/-! ### Solution Lifting, Exact Optimum Equality, and Theorem 3 -/

/-- **Lifting soundness (`main.tex:926-927`)**: For any coverable `S` and any feasible edge-index
list `L` for `scToMMCFSWithMED α S`, `scLiftSol S L` is a valid Set Cover of `S` with length at
most `L.length - |(scEdgesMed S)|`. -/
theorem scLiftSol_spec {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {S : SetSystem} (hcov : S.Coverable)
    {L : List ℕ} (hfeas : (minExcessMMCFS α hα0 hα1.le).Feasible (scToMMCFSWithMED α S) L) :
    S.isCoverList (scLiftSol S L) = true ∧
      (scLiftSol S L).length + (scEdgesMed S).length ≤ L.length := by
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let G := I.toDigraph hwf
  rcases hfeas with ⟨_, hL_lt, hG_feas⟩
  let I0 : List ℕ := L.filter fun idx ↦ decide (idx < S.sets.length)
  let I1 : List ℕ := (List.range S.ground.length).flatMap fun i ↦
    let u := S.ground.getD i 0
    if I0.any fun j ↦ decide (u ∈ S.sets.getD j []) then []
    else
      let opt := (List.range S.sets.length).find? fun j ↦ decide (u ∈ S.sets.getD j [])
      if opt.isSome then [opt.getD 0] else []
  have hlift : scLiftSol S L = I0 ++ I1 := rfl
  -- Part 1: `S.isCoverList (I0 ++ I1) = true`.
  have hcov_list : S.isCoverList (I0 ++ I1) = true := by
    rw [SetSystem.isCoverList_eq_true_iff]
    refine ⟨fun j hj ↦ ?_, fun u hu ↦ ?_⟩
    · rw [List.mem_append] at hj
      rcases hj with h0 | h1
      · exact of_decide_eq_true (List.mem_filter.1 h0).2
      · simp only [I1, List.mem_flatMap, List.mem_range] at h1
        rcases h1 with ⟨i, _, h1⟩
        split_ifs at h1 with hany hsome
        · simp at h1
        · rw [List.mem_singleton] at h1
          rcases Option.isSome_iff_exists.1 hsome with ⟨j', hj'⟩
          rw [hj'] at h1
          dsimp [Option.getD] at h1
          subst h1
          exact List.mem_range.1 (List.mem_of_find?_eq_some hj')
        · simp at h1
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
      by_cases hany : (I0.any fun j ↦ decide (S.ground.getD i 0 ∈ S.sets.getD j [])) = true
      · rw [List.any_eq_true] at hany
        rcases hany with ⟨j, hjI0, huj⟩
        have hjlt : j < S.sets.length := of_decide_eq_true (List.mem_filter.1 hjI0).2
        rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hjlt] at huj
        exact ⟨j, List.mem_append_left _ hjI0, hjlt, huj⟩
      · obtain ⟨C, hC⟩ := hcov
        obtain ⟨j0, _, huj0⟩ := hC _ (List.getElem_mem hi)
        have hex_j : ∃ j ∈ List.range S.sets.length,
            decide (S.ground.getD i 0 ∈ S.sets.getD j []) = true :=
          ⟨j0.1, List.mem_range.2 j0.isLt, by
            rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hi,
              List.getD_eq_getElem _ _ j0.isLt]; exact huj0⟩
        have hsome : ((List.range S.sets.length).find?
            fun j ↦ decide (S.ground.getD i 0 ∈ S.sets.getD j [])).isSome = true :=
          List.find?_isSome.2 hex_j
        rcases Option.isSome_iff_exists.1 hsome with ⟨j, hj_find⟩
        have hjlt : j < S.sets.length := List.mem_range.1 (List.mem_of_find?_eq_some hj_find)
        have huj : S.ground[i]'hi ∈ S.sets[j]'hjlt := by
          have := List.find?_some hj_find
          rwa [decide_eq_true_eq, List.getD_eq_getElem _ _ hi,
            List.getD_eq_getElem _ _ hjlt] at this
        have hj_mem : j ∈ I1 := by
          simp only [I1, List.mem_flatMap, List.mem_range]
          refine ⟨i, hi, ?_⟩
          simp only [hany, Bool.false_eq_true, ↓reduceIte, hj_find, Option.isSome_some,
            Option.getD_some, List.mem_singleton]
        exact ⟨j, List.mem_append_right _ hj_mem, hjlt, huj⟩
  -- Part 2: `(I0 ++ I1).length + (scEdgesMed S).length ≤ L.length`.
  -- Partition `L` into `I0` (`< m`), `L_item` (`[m, m + 2n)`), and `L_med` (`≥ m + 2n`).
  let L_item : List ℕ := L.filter fun idx ↦
    decide (S.sets.length ≤ idx ∧ idx < S.sets.length + 2 * S.ground.length)
  let L_med : List ℕ := L.filter fun idx ↦
    decide (S.sets.length + 2 * S.ground.length ≤ idx)
  have hpart : I0.length + L_item.length + L_med.length = L.length := by
    have h1 : ∀ l : List ℕ,
        (l.filter fun idx ↦ decide (idx < S.sets.length)).length +
        (l.filter fun idx ↦ decide (S.sets.length ≤ idx ∧
          idx < S.sets.length + 2 * S.ground.length)).length +
        (l.filter fun idx ↦ decide (S.sets.length + 2 * S.ground.length ≤ idx)).length =
        l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x t ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hlt : x < S.sets.length
        · have h2 : ¬ (S.sets.length ≤ x ∧ x < S.sets.length + 2 * S.ground.length) := by omega
          have h3 : ¬ (S.sets.length + 2 * S.ground.length ≤ x) := by omega
          simp only [decide_eq_true hlt, decide_eq_false h2, decide_eq_false h3,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · by_cases hmid : x < S.sets.length + 2 * S.ground.length
          · have h2 : S.sets.length ≤ x ∧ x < S.sets.length + 2 * S.ground.length := by omega
            have h3 : ¬ (S.sets.length + 2 * S.ground.length ≤ x) := by omega
            simp only [decide_eq_false hlt, decide_eq_true h2, decide_eq_false h3,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have h2 : ¬ (S.sets.length ≤ x ∧ x < S.sets.length + 2 * S.ground.length) := by omega
            have h3 : S.sets.length + 2 * S.ground.length ≤ x := by omega
            simp only [decide_eq_false hlt, decide_eq_false h2, decide_eq_true h3,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    exact h1 L
  -- Lower bound `L_med.length ≥ (scEdgesMed S).length` via Observation 2!
  have hLmed_ge : (scEdgesMed S).length ≤ L_med.length := by
    have hA_feas : G.IsMMCFSFeasible hα0.le (I.edgeFinsetOfList hwf L : Set G.Edge) := by
      rwa [MMCFSInstance.coe_edgeFinsetOfList]
    have hmed_sub : G.medFinset ⊆ I.edgeFinsetOfList hwf L :=
      med_subset_of_isMMCFSFeasible G (scToMMCFSInstance_isSimple hα0 hα1 S)
        (scToMMCFSInstance_isDAGOfMaxPathLen_three hα0 hα1 S).1 hα0
        ((G.isMED_iff_eq_medFinset (scToMMCFSInstance_isSimple hα0 hα1 S)
          (scToMMCFSInstance_isDAGOfMaxPathLen_three hα0 hα1 S).1 _).2 rfl) hA_feas
    have himg_sub : G.medFinset.image (fun e ↦ (I.edgeEquiv hwf e).1) ⊆ L_med.toFinset := by
      intro idx hidx
      rcases Finset.mem_image.1 hidx with ⟨e, heM, rfl⟩
      have heL := (Finset.mem_filter.1 (hmed_sub heM)).2
      have hge := (scToMMCFSInstance_medFinset_iff hα0 hα1 hcov e).1 heM
      exact List.mem_toFinset.2 (List.mem_filter.2 ⟨heL, decide_eq_true hge⟩)
    have hmed_card : G.medFinset.card = (scEdgesMed S).length := by
      have h := (scToMMCFSWithMED_valid hα0 hα1 hcov).2
      rwa [MMCFSInstance.medCard_eq _ hwf] at h
    calc (scEdgesMed S).length
        = G.medFinset.card := hmed_card.symm
      _ = (G.medFinset.image (fun e ↦ (I.edgeEquiv hwf e).1)).card :=
          (Finset.card_image_of_injective _
            fun _ _ h ↦ (I.edgeEquiv hwf).injective (Fin.ext h)).symm
      _ ≤ L_med.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ L_med.length := List.toFinset_card_le L_med
  -- Lower bound `L_item.length ≥ I1.length` via `scToMMCFSInstance_item_edges_of_uncovered`!
  let Uncov : Finset (Fin S.ground.length) := Finset.univ.filter fun i ↦
    ¬ ((I0.any fun j ↦ decide (S.ground.getD i.1 0 ∈ S.sets.getD j [])) = true)
  have hI1_le : I1.length ≤ Uncov.card := by
    have hflat : I1.length = ((List.range S.ground.length).map fun i ↦
        if I0.any fun j ↦ decide (S.ground.getD i 0 ∈ S.sets.getD j []) then 0
        else
          let opt := (List.range S.sets.length).find? fun j ↦
            decide (S.ground.getD i 0 ∈ S.sets.getD j [])
          if opt.isSome then 1 else 0).sum := by
      dsimp only [I1]; rw [List.length_flatMap]
      congr 1; apply List.map_congr_left; intro i _
      split_ifs <;> simp
    rw [hflat]
    have hle_ind : ((List.range S.ground.length).map fun i ↦
        if I0.any fun j ↦ decide (S.ground.getD i 0 ∈ S.sets.getD j []) then 0
        else
          let opt := (List.range S.sets.length).find? fun j ↦
            decide (S.ground.getD i 0 ∈ S.sets.getD j [])
          if opt.isSome then 1 else 0).sum ≤
        ∑ i : Fin S.ground.length, if i ∈ Uncov then 1 else 0 := by
      rw [Fin.sum_univ_def]
      have hr : List.range S.ground.length = (List.finRange S.ground.length).map Fin.val :=
        List.ext_getElem (by simp) (by simp)
      rw [hr, List.map_map]
      have hlist_le : ∀ (l : List (Fin S.ground.length)) (f₁ f₂ : Fin S.ground.length → ℕ),
          (∀ x ∈ l, f₁ x ≤ f₂ x) → (l.map f₁).sum ≤ (l.map f₂).sum := by
        intro l f₁ f₂ h
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a (List.mem_cons_self ..))
            (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
      exact hlist_le _ _ _ fun i _ ↦ by
        dsimp only [Function.comp_apply, Uncov]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
    simpa [Finset.sum_boole] using hle_ind
  have hUncov_le : Uncov.card ≤ L_item.length := by
    have htot : I.edges.length =
        S.sets.length + 2 * S.ground.length + (scEdgesMed S).length :=
      scToMMCFSInstance_edges_length α S
    have hmem_Litem : ∀ i ∈ Uncov, S.sets.length + 2 * i.1 ∈ L_item := by
      intro i hiU
      have hnot_any : ¬ ((I0.any fun j ↦ decide (S.ground.getD i.1 0 ∈ S.sets.getD j [])) = true) :=
        (Finset.mem_filter.1 hiU).2
      have hidx_lt : S.sets.length + 2 * i.1 < I.edges.length := by omega
      let e_item : G.Edge := (I.edgeEquiv hwf).symm ⟨S.sets.length + 2 * i.1, hidx_lt⟩
      have hget : I.edges[S.sets.length + 2 * i.1]'hidx_lt =
          ((scItemV S.sets.length i.1, scSink), scCapItem α S.ground.length) := by
        simp only [I, scToMMCFSInstance_edges] at hidx_lt ⊢
        rw [List.getElem_append_left
            (by rw [List.length_append, scEdgesSet_length, scEdgesItem_length]; omega),
          List.getElem_append_right (by rw [scEdgesSet_length]; omega)]
        simp only [scEdgesSet_length, Nat.add_sub_cancel_left]
        have hflat_len : ∀ n : ℕ, ((List.range n).flatMap fun r ↦
            [((scItemV S.sets.length r, scSink), scCapItem α S.ground.length),
             ((scItemV' S.sets.length r, scSink), scCapItem α S.ground.length)]).length =
            2 * n := fun n ↦ by
          simp only [List.length_flatMap, List.length_cons, List.length_nil, Nat.zero_add,
            Nat.reduceAdd, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
          omega
        have hflat_get : ∀ (n k : ℕ) (hk : k < n) (hb : 2 * k < ((List.range n).flatMap fun r ↦
            [((scItemV S.sets.length r, scSink), scCapItem α S.ground.length),
             ((scItemV' S.sets.length r, scSink), scCapItem α S.ground.length)]).length),
            ((List.range n).flatMap fun r ↦
              [((scItemV S.sets.length r, scSink), scCapItem α S.ground.length),
               ((scItemV' S.sets.length r, scSink), scCapItem α S.ground.length)])[2 * k]'hb =
              ((scItemV S.sets.length k, scSink), scCapItem α S.ground.length) := by
          intro n
          induction n with
          | zero => intro k hk; omega
          | succ n ih =>
            intro k hk hb
            simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            by_cases hkn : k < n
            · rw [List.getElem_append_left (by rw [hflat_len n]; omega)]
              exact ih k hkn _
            · have hk_eq : k = n := by omega
              subst hk_eq
              rw [List.getElem_append_right (by rw [hflat_len k])]
              simp [hflat_len k]
        exact hflat_get S.ground.length i.1 i.isLt _
      have he_spec : (e_item.1.1 = scItemV S.sets.length i.1 ∨
          e_item.1.1 = scItemV' S.sets.length i.1) ∧ e_item.2.1.1 = scSink :=
        ⟨Or.inl (congrArg (fun x ↦ x.1.1) hget), congrArg (fun x ↦ x.1.2) hget⟩
      have huncov : ∀ (j : Fin S.sets.length) (e_set : G.Edge),
          (I.edgeEquiv hwf e_set).1 = j.1 → e_set ∈ I.edgeSetOfList hwf L →
          S.ground[i.1]'i.isLt ∉ S.sets[j] := by
        intro j e_set hj_eq he_in huj
        have hj_in_L : j.1 ∈ L := hj_eq ▸ he_in
        have hj_in_I0 : j.1 ∈ I0 := List.mem_filter.2 ⟨hj_in_L, decide_eq_true j.isLt⟩
        apply hnot_any
        rw [List.any_eq_true]
        refine ⟨j.1, hj_in_I0, ?_⟩
        rw [decide_eq_true_eq, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
        exact huj
      have hinA : e_item ∈ I.edgeSetOfList hwf L :=
        scToMMCFSInstance_item_edges_of_uncovered hα0 hα1 hG_feas i.isLt huncov he_spec
      have hinL : S.sets.length + 2 * i.1 ∈ L := by
        change ((I.edgeEquiv hwf) e_item).1 ∈ L at hinA
        have heq_idx : ((I.edgeEquiv hwf) e_item).1 = S.sets.length + 2 * i.1 := by
          change ((I.edgeEquiv hwf) ((I.edgeEquiv hwf).symm ⟨S.sets.length + 2 * i.1, hidx_lt⟩)).1 =
            S.sets.length + 2 * i.1
          rw [Equiv.apply_symm_apply]
        rwa [heq_idx] at hinA
      exact List.mem_filter.2 ⟨hinL, decide_eq_true ⟨by omega, by omega⟩⟩
    have himg_sub : Uncov.image (fun i : Fin S.ground.length ↦ S.sets.length + 2 * i.1) ⊆
        L_item.toFinset := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      exact List.mem_toFinset.2 (hmem_Litem i hi)
    have hinj : Function.Injective (fun i : Fin S.ground.length ↦ S.sets.length + 2 * i.1) :=
      fun i₁ i₂ h ↦ Fin.ext (by dsimp only at h; omega)
    calc Uncov.card
        = (Uncov.image (fun i : Fin S.ground.length ↦ S.sets.length + 2 * i.1)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ L_item.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ L_item.length := List.toFinset_card_le L_item
  rw [hlift, List.length_append]
  exact ⟨hcov_list, by omega⟩

/-- On every coverable `SetSystem`, the optimal excess `μ(I)` of `scToMMCFSInstance α S` equals
`S.optCoverSize` exactly. -/
theorem scToMMCFSInstance_optExcess_eq {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : SetSystem} (hcov : S.Coverable) :
    (scToMMCFSInstance α S).optExcess α hα0.le = S.optCoverSize := by
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  have hvalid := scToMMCFSWithMED_valid hα0 hα1 hcov
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
    obtain ⟨A, hA_feas, hA_card⟩ := scToMMCFSInstance_feasible_of_isCover hα0 hα1 hC
    have hmed_eq : ((scToMMCFSInstance α S).toDigraph hwf).medFinset.card =
        (scEdgesMed S).length := by
      rw [← MMCFSInstance.medCard_eq _ hwf]; exact hvalid.2
    have hle := (scToMMCFSInstance α S).optExcess_le hwf hα0.le hA_feas
    omega
  · obtain ⟨L, hL_feas, hL_cost⟩ :=
      (minExcessMMCFS α hα0 hα1.le).exists_opt (scToMMCFSWithMED α S) hvalid.1
    obtain ⟨hcovL, hlenL⟩ := scLiftSol_spec hα0 hα1 hcov hL_feas
    have hopt_le : (S.optCoverSize : ℝ) ≤ ((scLiftSol S L).length : ℝ) :=
      minSetCover.opt_le S (scLiftSol S L) hcov hcovL
    rw [minExcessMMCFS_cost, minExcessMMCFS_opt, scToMMCFSWithMED_fst, hvalid.2] at hL_cost
    have hlenR : ((scLiftSol S L).length : ℝ) + ((scEdgesMed S).length : ℝ) ≤ (L.length : ℝ) := by
      exact_mod_cast hlenL
    have hreal : (S.optCoverSize : ℝ) ≤ ((scToMMCFSInstance α S).optExcess α hα0.le : ℝ) := by
      linarith
    exact_mod_cast hreal

/-- Membership equivalence for the Set Cover → DAG-3 MMCFS decision reduction (`Theorem 3`). -/
theorem mem_SetCover_iff_scToMMCFSDecision {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    (p : SetSystem × ℕ) :
    p ∈ SetCover ↔ scToMMCFSDecision α p ∈ MMCFSDAG3Decision α hα0.le := by
  rcases p with ⟨S, k⟩
  by_cases hcov : S.Coverable
  · rw [scToMMCFSDecision_of_coverable α k hcov]
    have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
    have hvalid := scToMMCFSWithMED_valid hα0 hα1 hcov
    have hmed_eq : ((scToMMCFSInstance α S).toDigraph hwf).medFinset.card =
        (scEdgesMed S).length := by
      rw [← MMCFSInstance.medCard_eq _ hwf]; exact hvalid.2
    rw [mem_SetCover_iff_optCoverSize]
    constructor
    · rintro ⟨_, hk⟩
      obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
      obtain ⟨A, hA_feas, hA_card⟩ := scToMMCFSInstance_feasible_of_isCover hα0 hα1 hC
      exact ⟨hwf, scToMMCFSInstance_isSimple hα0 hα1 S,
        scToMMCFSInstance_isDAGOfMaxPathLen_three hα0 hα1 S, A, hA_feas, by omega⟩
    · rintro ⟨_, _, _, A, hA_feas, hA_card⟩
      have hmed_sub : ((scToMMCFSInstance α S).toDigraph hwf).medFinset ⊆ A :=
        med_subset_of_isMMCFSFeasible _ (scToMMCFSInstance_isSimple hα0 hα1 S)
          (scToMMCFSInstance_isDAGOfMaxPathLen_three hα0 hα1 S).1 hα0
          ((((scToMMCFSInstance α S).toDigraph hwf).isMED_iff_eq_medFinset
            (scToMMCFSInstance_isSimple hα0 hα1 S)
            (scToMMCFSInstance_isDAGOfMaxPathLen_three hα0 hα1 S).1 _).2 rfl) hA_feas
      have hmed_le : (scEdgesMed S).length ≤ A.card := hmed_eq ▸ Finset.card_le_card hmed_sub
      have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hcov
      have hle := (scToMMCFSInstance α S).optExcess_le hwf hα0.le hA_feas
      exact ⟨hcov, by omega⟩
  · rw [scToMMCFSDecision_of_not_coverable α k hcov]
    refine iff_of_false (fun h ↦ hcov (mem_SetCover_iff_optCoverSize.1 h).1) ?_
    rintro ⟨hI, _, _, A, hA_feas, hA_card⟩
    have hA_empty : A = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hA_card)
    subst hA_empty
    obtain ⟨f, hf_nn, hf_cons, _, hf_supp⟩ :=
      ((scNoInstance.1.toDigraph hI).isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le _).1 hA_feas
    let e0 : (scNoInstance.1.toDigraph hI).Edge :=
      ((scNoInstance.1.edgeEquiv hI).symm
        ⟨0, by rw [scNoInstance_edges_length]; exact Nat.zero_lt_one⟩)
    have hreach := (scNoInstance.1.toDigraph hI).reachableIn_of_flowConserves_pos
      (mul_pos hα0 ((scNoInstance.1.toDigraph hI).ecap_pos e0))
      (hf_nn e0) (hf_cons e0) (fun a ha ↦ hf_supp a ha e0)
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨_, ⟨_, hmem⟩, _⟩
    · exact (scNoInstance.1.toDigraph hI).src_ne_tgt e0 heq
    · exact Finset.notMem_empty _ hmem

/-- **Theorem 3 (`main.tex:785-853`)**: For any fixed rational retention ratio `α ∈ (0, 1)`,
the decision variant of MMCFS is NP-hard already on simple DAGs where the longest directed path
has length at most `3`. -/
theorem mmcfs_dag3_npHard {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    Cslib.Complexity.NPHard encMMCFSDecision (MMCFSDAG3Decision α hα0.le) :=
  SetCover_npHard.trans
    ⟨scToMMCFSDecision α, computableInPolyTime_scToMMCFSDecision α,
      mem_SetCover_iff_scToMMCFSDecision hα0 hα1⟩

/-! ### Observation 4 (`main.tex:915-946`): Inapproximability of `μ(I)` on DAG-3 Instances -/

/-- **Observation 4 (approximation-preserving reduction, `main.tex:915-935`)**: Unweighted Set
Cover reduces in polynomial time (with identity ratio transformer `ρ ↦ ρ`) to minimizing
`μ(I, A) = |A| - med(G)` on DAG-3 MMCFS instances supplied with an explicit MED. -/
theorem approxPreservingReducible_setCover_excessMMCFS {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    ApproxPreservingReducible minSetCover (minExcessMMCFS α hα0 hα1.le)
      encSetSystem encMMCFSWithMED (encList encNat) (encList encNat) (fun _ ρ ↦ ρ) := by
  refine ⟨scToMMCFSWithMED α, scLiftSol,
    computableInPolyTime_scToMMCFSWithMED α, computableInPolyTime_scLiftSol,
    fun S hS ↦ (scToMMCFSWithMED_valid hα0 hα1 hS).1,
    fun S L hS hL ↦ (scLiftSol_spec hα0 hα1 hS hL).1,
    fun S ρ L hS hL hbound ↦ ?_⟩
  have hvalid := scToMMCFSWithMED_valid hα0 hα1 hS
  have hlen := (scLiftSol_spec hα0 hα1 hS hL).2
  have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hS
  rw [minExcessMMCFS_cost, minExcessMMCFS_opt, scToMMCFSWithMED_fst, hvalid.2, hopt] at hbound
  dsimp only [minSetCover]
  have hlenR : ((scLiftSol S L).length : ℝ) + ((scEdgesMed S).length : ℝ) ≤ (L.length : ℝ) := by
    exact_mod_cast hlen
  linarith

/-- **Observation 4 (general gap-preserving reduction)**: For any instance-dependent ratio
function `r`, `GapSetCoverFn (r ∘ scToMMCFSWithMED α)` reduces in polynomial time to
`GapExcessMMCFSFn α r`. -/
theorem polyTimeReducible_gapSetCoverFn_gapExcessMMCFSFn {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    (r : MMCFSWithMEDInstance → ℝ) :
    PromiseProblem.PolyTimeReducible encSetCover (encPair encMMCFSWithMED encNat)
      (GapSetCoverFn (fun S ↦ r (scToMMCFSWithMED α S)))
      (GapExcessMMCFSFn α hα0 hα1.le r) := by
  refine ⟨fun p ↦ (scToMMCFSWithMED α p.1, p.2),
    ((computableInPolyTime_scToMMCFSWithMED α).comp (fst encSetSystem encNat)).prod
      (snd encSetSystem encNat),
    fun ⟨S, k⟩ hp ↦ ?_, fun ⟨S, k⟩ hp ↦ ?_⟩
  · rw [mem_yes_GapSetCoverFn] at hp
    have hvalid := (scToMMCFSWithMED_valid hα0 hα1 hp.1).1
    have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hp.1
    refine ⟨?_, hvalid⟩
    change ((scToMMCFSInstance α S).optExcess α hα0.le : ℝ) ≤ (k : ℝ)
    rw [hopt]; exact_mod_cast hp.2
  · rw [mem_no_GapSetCoverFn] at hp
    have hvalid := (scToMMCFSWithMED_valid hα0 hα1 hp.1).1
    have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hp.1
    refine ⟨⟨?_, hp.2.2⟩, hvalid⟩
    change r (scToMMCFSWithMED α S) * (k : ℝ) ≤ ((scToMMCFSInstance α S).optExcess α hα0.le : ℝ)
    rw [hopt]; exact hp.2.1

/-- **Observation 4 (constant-factor NP-hardness, unconditional)**: For any fixed `α ∈ (0, 1)`
and every constant `c > 1`, the gap problem `GapExcessMMCFS α c` on DAG-3 instances supplied with
an MED is NP-hard. -/
theorem gapExcessMMCFS_npHard {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard (encPair encMMCFSWithMED encNat) (GapExcessMMCFS α hα0 hα1.le c) :=
  (GapSetCover_npHard hc).trans
    (polyTimeReducible_gapSetCoverFn_gapExcessMMCFSFn hα0 hα1 (fun _ ↦ c))

/-- **Observation 4 (constant-factor inapproximability, unconditional)**: For any fixed
`α ∈ (0, 1)`, no polynomial-time constant-factor approximation algorithm exists for `μ(I)` on
DAG-3 instances unless `P = NP`. -/
theorem P_eq_NP_of_excessMMCFS_approx_const {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {A : MMCFSWithMEDInstance → List ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hA : ComputableInPolyTime A encMMCFSWithMED (encList encNat))
    (happrox : (minExcessMMCFS α hα0 hα1.le).IsApprox (fun _ ↦ c) A)
    {γ : Type} (enc : γ ↪ List Bool) : P enc = NP enc := by
  obtain ⟨A_SC, hA_SC, happrox_SC⟩ :=
    (approxPreservingReducible_setCover_excessMMCFS hα0 hα1).comp_isApprox hA happrox
  exact P_eq_NP_of_setCover_approx_const hc0 hA_SC happrox_SC enc

/-- **Observation 4 (`o(log |E|)` → `o(log |U|)` transfer, `main.tex:929-946`)**: Any
polynomial-time algorithm approximating `μ(I)` on DAG-3 MMCFS instances (given an MED) within an
`o(log |E|)` ratio yields a polynomial-time Set Cover algorithm achieving an `o(log |U|)` ratio
on every polynomial-size family of set systems (`|𝒮| ≤ (|U| + 1)^d`). -/
theorem exists_setCover_approx_of_excessMMCFS_o_log {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {A : MMCFSWithMEDInstance → List ℕ} {ρ : MMCFSWithMEDInstance → ℝ}
    (hA : ComputableInPolyTime A encMMCFSWithMED (encList encNat))
    (happrox : (minExcessMMCFS α hα0 hα1.le).IsApprox ρ A)
    (ho : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : MMCFSWithMEDInstance,
      (minExcessMMCFS α hα0 hα1.le).IsValid p → N ≤ p.1.edges.length →
      ρ p ≤ ε * Real.log (p.1.edges.length : ℝ)) :
    ∃ A_SC : SetSystem → List ℕ,
      ComputableInPolyTime A_SC encSetSystem (encList encNat) ∧
      (∀ S : SetSystem, S.Coverable → minSetCover.Feasible S (A_SC S)) ∧
      (∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ S : SetSystem,
        S.Coverable → N ≤ S.ground.length → S.sets.length ≤ (S.ground.length + 1) ^ d →
        minSetCover.cost S (A_SC S) ≤
          (ε * Real.log (S.ground.length : ℝ)) * minSetCover.opt S) := by
  refine ⟨fun S ↦ scLiftSol S (A (scToMMCFSWithMED α S)),
    computableInPolyTime_scLiftSol.comp
      (id'.prod (hA.comp (computableInPolyTime_scToMMCFSWithMED α))),
    fun S hS ↦ (scLiftSol_spec hα0 hα1 hS
      (happrox _ (scToMMCFSWithMED_valid hα0 hα1 hS).1).1).1,
    fun d ε hε ↦ ?_⟩
  let C : ℝ := (2 * d + 3 : ℕ)
  have hC_pos : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := ho (ε / C) (div_pos hε hC_pos)
  refine ⟨max 8 N₀, fun S hS hn hm ↦ ?_⟩
  have hn8 : 8 ≤ S.ground.length := le_trans (le_max_left 8 N₀) hn
  have hnN₀ : N₀ ≤ S.ground.length := le_trans (le_max_right 8 N₀) hn
  let p := scToMMCFSWithMED α S
  have hvalid := scToMMCFSWithMED_valid hα0 hα1 hS
  have hEdge_ge : 2 * S.ground.length ≤ p.1.edges.length := by
    dsimp only [p]
    rw [scToMMCFSWithMED_fst, scToMMCFSInstance_edges_length]
    omega
  have hEdge_N₀ : N₀ ≤ p.1.edges.length := by omega
  have hρ_le : ρ p ≤ (ε / C) * Real.log (p.1.edges.length : ℝ) := hN₀ p hvalid.1 hEdge_N₀
  -- Upper bound `|E| ≤ (S.ground.length)^(2 * d + 3)`.
  have hEdge_le_nat : p.1.edges.length ≤ S.ground.length ^ (2 * d + 3) := by
    have h1 := scToMMCFSInstance_edges_length_le α S
    have h3 : (2 * S.sets.length + 2) * S.ground.length + 3 * S.sets.length ≤
        8 * (S.ground.length + 1) ^ (d + 1) := by
      have hmul1 : S.sets.length * S.ground.length ≤ (S.ground.length + 1) ^ (d + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul hm (Nat.le_succ _)
      have hmul2 : S.sets.length ≤ (S.ground.length + 1) ^ (d + 1) :=
        hm.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d))
      have hmul3 : S.ground.length ≤ (S.ground.length + 1) ^ (d + 1) := by
        calc S.ground.length ≤ S.ground.length + 1 := Nat.le_succ _
          _ = (S.ground.length + 1) ^ 1 := (pow_one _).symm
          _ ≤ (S.ground.length + 1) ^ (d + 1) :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le d))
      calc (2 * S.sets.length + 2) * S.ground.length + 3 * S.sets.length
          = 2 * (S.sets.length * S.ground.length) + 2 * S.ground.length + 3 * S.sets.length := by
            ring
        _ ≤ 2 * (S.ground.length + 1) ^ (d + 1) + 2 * (S.ground.length + 1) ^ (d + 1) +
            3 * (S.ground.length + 1) ^ (d + 1) := by omega
        _ ≤ 8 * (S.ground.length + 1) ^ (d + 1) := by omega
    have h4 : 8 * (S.ground.length + 1) ^ (d + 1) ≤ S.ground.length ^ (2 * d + 3) := by
      have hbase : S.ground.length + 1 ≤ 2 * S.ground.length := by omega
      have hpow2 : 2 ^ (d + 1) ≤ S.ground.length ^ (d + 1) :=
        Nat.pow_le_pow_left (by omega : 2 ≤ S.ground.length) (d + 1)
      have h2d : (S.ground.length + 1) ^ (d + 1) ≤ 2 ^ (d + 1) * S.ground.length ^ (d + 1) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hbase (d + 1)
      have h8_le : 8 ≤ S.ground.length := by omega
      calc 8 * (S.ground.length + 1) ^ (d + 1)
          ≤ S.ground.length * (2 ^ (d + 1) * S.ground.length ^ (d + 1)) :=
            Nat.mul_le_mul h8_le h2d
        _ ≤ S.ground.length * (S.ground.length ^ (d + 1) * S.ground.length ^ (d + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow2)
        _ = S.ground.length ^ (2 * d + 3) := by
            rw [← pow_add, ← pow_succ']
            congr 1; omega
    exact h1.trans (h3.trans h4)
  have hlog_le : Real.log (p.1.edges.length : ℝ) ≤ C * Real.log (S.ground.length : ℝ) := by
    have hposE : (0 : ℝ) < (p.1.edges.length : ℝ) := by
      exact_mod_cast (by omega : 0 < p.1.edges.length)
    have hcast : (p.1.edges.length : ℝ) ≤ ((S.ground.length : ℝ) ^ (2 * d + 3)) := by
      exact_mod_cast hEdge_le_nat
    calc Real.log (p.1.edges.length : ℝ)
        ≤ Real.log ((S.ground.length : ℝ) ^ (2 * d + 3)) := Real.log_le_log hposE hcast
      _ = C * Real.log (S.ground.length : ℝ) := Real.log_pow _ _
  have hρ_final : ρ p ≤ ε * Real.log (S.ground.length : ℝ) := by
    calc ρ p ≤ (ε / C) * Real.log (p.1.edges.length : ℝ) := hρ_le
      _ ≤ (ε / C) * (C * Real.log (S.ground.length : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (div_pos hε hC_pos).le
      _ = ε * Real.log (S.ground.length : ℝ) := by field_simp [hC_pos.ne']
  have hA_p := happrox p hvalid.1
  have hlen := (scLiftSol_spec hα0 hα1 hS hA_p.1).2
  have hopt := scToMMCFSInstance_optExcess_eq hα0 hα1 hS
  have hcost_le : minSetCover.cost S (scLiftSol S (A p)) ≤ ρ p * minSetCover.opt S := by
    have hA_p2 := hA_p.2
    rw [minExcessMMCFS_cost, minExcessMMCFS_opt] at hA_p2
    dsimp only [p] at hA_p2
    rw [scToMMCFSWithMED_fst, hvalid.2, hopt] at hA_p2
    dsimp only [minSetCover]
    have hlenR : ((scLiftSol S (A p)).length : ℝ) + ((scEdgesMed S).length : ℝ) ≤
        ((A p).length : ℝ) := by exact_mod_cast hlen
    dsimp only [p] at hlenR
    linarith
  exact hcost_le.trans (mul_le_mul_of_nonneg_right hρ_final (Nat.cast_nonneg _))

end Papers.arxiv_2504_16744

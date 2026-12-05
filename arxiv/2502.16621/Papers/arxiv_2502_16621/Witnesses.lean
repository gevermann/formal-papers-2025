module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.QuadraticSolver
public import Papers.arxiv_2502_16621.TLPToHV
public import Papers.arxiv_2502_16621.PQToTLP

/-!
# Non-Degenerate Intended-Domain Witnesses and Non-Vacuity Certificates

This module constructs concrete, non-degenerate intended-domain YES and NO instances for every
problem and headline theorem of Fink, Pfretzschner, and Stumpf (`arXiv:2502.16621`), establishing
joint-hypothesis non-vacuity and sharpness under standard Lean axioms (with zero `native_decide`):

## Main definitions

* `witnessHVYes`, `witnessHVNo`: concrete `3 × 3` (YES) and `5 × 3` (NO) `HVSegFin` instances.
* `witnessProperMatchGraph`, `witnessProperK22`: concrete 4-vertex proper level graphs (level
  planar and non-level-planar, respectively).
* `witnessNonProperGraph`: concrete 2-vertex same-level-edge graph showing properness is essential
  in `levelPlanar_iff_consistent_orders`.
* `witnessSeqPQYes`, `witnessSeqPQNo`: concrete 3-element `SeqPQFin` YES and NO instances.

## Main results

* `witnessHVYes_isYes`, `witnessHVNo_not_isYes`, `witnessHVYes_solve_true`,
  `witnessHVNo_solve_false`: non-degenerate YES/NO certificates for `thm_hv_to_rtlp` and
  `cor_hvp_quartic`.
* `witnessProperMatchGraph_isLevelPlanar`, `witnessProperK22_not_isLevelPlanar`,
  `witnessNonProperGraph_breaks_without_proper`: YES, NO, and hypothesis-necessity certificates for
  `levelPlanar_iff_consistent_orders`.
* `witnessTLPYes_isYes`, `witnessTLPNo_not_isYes`: YES/NO certificates for `lem_level_monotone`,
  `lem_tlp_hv`, `lem_tlp2pqprob`, and `solveTLP_quadratic`.
* `witnessSeqPQYes_isYes`, `witnessSeqPQNo_not_isYes`: YES/NO certificates for
  `lem_pqprob_characterization`, `lem_pqprob2tlp`, `thm_pqrob2simpq`, and
  `solveAlternatingSimPQ_ret_iff`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Non-Degenerate `SF-HV-SEG` YES and NO Witnesses -/

/-- A non-degenerate `3 × 3` `HVSegFin` YES-instance: `h₀` meets `{v₀, v₁}`, `h₁` meets `{v₁, v₂}`,
and `h₂` meets `{v₀, v₂}`. Notice `{v₀, v₂}` is non-consecutive in `v₀ < v₁ < v₂` globally, yet
valid because `v₁` ends at `h₁` and is inactive at `h₂`. -/
def witnessHVYes : HVSegFin where
  nH := 3
  nV := 3
  adj h v :=
    match h.val, v.val with
    | 0, 0 => true
    | 0, 1 => true
    | 1, 1 => true
    | 1, 2 => true
    | 2, 0 => true
    | 2, 2 => true
    | _, _ => false

/-- `witnessHVYes` is a genuine YES-instance of `SF-HV-SEG`. -/
theorem witnessHVYes_isYes : witnessHVYes.IsYes := by
  rw [HVSegFin.isYes_iff, hvSegYes_iff_exists_linearOrder]
  refine ⟨inferInstance, fun h v₁ v₂ w hv₁ hv₂ hact hle1 hle2 ↦ ?_⟩
  rw [HVSegFin.toInstance_adj] at hv₁ hv₂ ⊢
  rw [isActive_iff] at hact
  obtain ⟨⟨_, _, _⟩, ⟨h₂, hadj2, hh2⟩⟩ := hact
  rw [HVSegFin.toInstance_adj] at hadj2
  have hlt1 : v₁.val ≤ w.val := hle1
  have hlt2 : w.val ≤ v₂.val := hle2
  have hh2' : h.val ≤ h₂.val := hh2
  match h with
  | ⟨0, _⟩ =>
    match w with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ =>
      match v₂ with
      | ⟨0, _⟩ | ⟨1, _⟩ => simp at hlt2
      | ⟨2, _⟩ => simp [witnessHVYes] at hv₂
  | ⟨1, _⟩ =>
    match w with
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨0, _⟩ =>
      match v₁ with
      | ⟨1, _⟩ | ⟨2, _⟩ => simp at hlt1
      | ⟨0, _⟩ => simp [witnessHVYes] at hv₁
  | ⟨2, _⟩ =>
    match w with
    | ⟨0, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨1, _⟩ =>
      match h₂ with
      | ⟨0, _⟩ | ⟨1, _⟩ => simp at hh2'
      | ⟨2, _⟩ => simp [witnessHVYes] at hadj2

/-- `solveHVSeg` accepts `witnessHVYes`. -/
theorem witnessHVYes_solve_true : (solveHVSeg witnessHVYes).ret = true := by
  obtain ⟨_, hC⟩ := cor_hvp_quartic
  exact (hC witnessHVYes).1.mpr witnessHVYes_isYes

/-- A non-degenerate `5 × 3` `HVSegFin` NO-instance: `h₀` and `h₄` meet all three vertical
segments (so all three are active on `h₁, h₂, h₃`), while `h₁, h₂, h₃` require `{v₀, v₁}`,
`{v₁, v₂}`, and `{v₀, v₂}` to be simultaneously consecutive. -/
def witnessHVNo : HVSegFin where
  nH := 5
  nV := 3
  adj h v :=
    match h.val, v.val with
    | 0, _ => true
    | 4, _ => true
    | 1, 0 => true
    | 1, 1 => true
    | 2, 1 => true
    | 2, 2 => true
    | 3, 0 => true
    | 3, 2 => true
    | _, _ => false

/-- `witnessHVNo` is a genuine NO-instance of `SF-HV-SEG`. -/
theorem witnessHVNo_not_isYes : ¬ witnessHVNo.IsYes := by
  rw [HVSegFin.isYes_iff, hvSegYes_iff_exists_linearOrder]
  rintro ⟨σV, hcons⟩
  let _ : LinearOrder (Fin witnessHVNo.nV) := σV
  let h0 : Fin witnessHVNo.nH := ⟨0, by decide⟩
  let h1 : Fin witnessHVNo.nH := ⟨1, by decide⟩
  let h2 : Fin witnessHVNo.nH := ⟨2, by decide⟩
  let h3 : Fin witnessHVNo.nH := ⟨3, by decide⟩
  let h4 : Fin witnessHVNo.nH := ⟨4, by decide⟩
  let v0 : Fin witnessHVNo.nV := ⟨0, by decide⟩
  let v1 : Fin witnessHVNo.nV := ⟨1, by decide⟩
  let v2 : Fin witnessHVNo.nV := ⟨2, by decide⟩
  have hact : ∀ (h : Fin witnessHVNo.nH) (v : Fin witnessHVNo.nV),
      isActive witnessHVNo.toInstance h v := fun h v ↦ by
    rw [isActive_iff]
    refine ⟨⟨h0, ?_, Nat.zero_le _⟩, ⟨h4, ?_, ?_⟩⟩
    · rw [HVSegFin.toInstance_adj]; rfl
    · rw [HVSegFin.toInstance_adj]; rfl
    · change h.val ≤ 4
      have hlt : h.val < 5 := h.isLt
      omega
  have hnot1 : ¬ witnessHVNo.toInstance.adj h1 v2 := by
    rw [HVSegFin.toInstance_adj]; decide
  have hnot2 : ¬ witnessHVNo.toInstance.adj h2 v0 := by
    rw [HVSegFin.toInstance_adj]; decide
  have hnot3 : ¬ witnessHVNo.toInstance.adj h3 v1 := by
    rw [HVSegFin.toInstance_adj]; decide
  have hadj10 : witnessHVNo.toInstance.adj h1 v0 := by rw [HVSegFin.toInstance_adj]; rfl
  have hadj11 : witnessHVNo.toInstance.adj h1 v1 := by rw [HVSegFin.toInstance_adj]; rfl
  have hadj21 : witnessHVNo.toInstance.adj h2 v1 := by rw [HVSegFin.toInstance_adj]; rfl
  have hadj22 : witnessHVNo.toInstance.adj h2 v2 := by rw [HVSegFin.toInstance_adj]; rfl
  have hadj30 : witnessHVNo.toInstance.adj h3 v0 := by rw [HVSegFin.toInstance_adj]; rfl
  have hadj32 : witnessHVNo.toInstance.adj h3 v2 := by rw [HVSegFin.toInstance_adj]; rfl
  have hv02 : v0 ≠ v2 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
  rcases le_total v0 v1 with h01 | h10 <;>
    rcases le_total v1 v2 with h12 | h21 <;>
    rcases le_total v0 v2 with h02 | h20
  · exact hnot3 (hcons h3 v0 v2 v1 hadj30 hadj32 (hact h3 v1) h01 h12)
  · exact hv02 (@le_antisymm _ σV.toPartialOrder _ _ (@le_trans _ σV.toPreorder _ _ _ h01 h12) h20)
  · exact hnot1 (hcons h1 v0 v1 v2 hadj10 hadj11 (hact h1 v2) h02 h21)
  · exact hnot2 (hcons h2 v2 v1 v0 hadj22 hadj21 (hact h2 v0) h20 h01)
  · exact hnot2 (hcons h2 v1 v2 v0 hadj21 hadj22 (hact h2 v0) h10 h02)
  · exact hnot1 (hcons h1 v1 v0 v2 hadj11 hadj10 (hact h1 v2) h12 h20)
  · exact hv02 (@le_antisymm _ σV.toPartialOrder _ _ h02 (@le_trans _ σV.toPreorder _ _ _ h21 h10))
  · exact hnot3 (hcons h3 v2 v0 v1 hadj32 hadj30 (hact h3 v1) h21 h10)

/-- `solveHVSeg` rejects `witnessHVNo`. -/
theorem witnessHVNo_solve_false : (solveHVSeg witnessHVNo).ret = false := by
  obtain ⟨_, hC⟩ := cor_hvp_quartic
  cases h : (solveHVSeg witnessHVNo).ret with
  | false => rfl
  | true => exact False.elim (witnessHVNo_not_isYes ((hC witnessHVNo).1.mp h))

/-! ### Level-Planarity YES, NO, and Properness-Necessity Witnesses -/

/-- A proper 2-level matching on 4 vertices (`0 ~ 2`, `1 ~ 3`). -/
def witnessProperMatchGraph : LevelGraph (Fin 4) where
  graph := {
    Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
    symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
    loopless := ⟨fun u h ↦ by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩
  }
  level := fun v ↦ v.val / 2
  numLevels := 2
  level_lt := fun v ↦ by omega

/-- `witnessProperMatchGraph` is proper. -/
theorem witnessProperMatchGraph_isProper : witnessProperMatchGraph.IsProper := by
  rw [LevelGraph.isProper_iff]
  intro u v h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [witnessProperMatchGraph]

/-- `witnessProperMatchGraph` is level planar (non-vacuity witness for
`levelPlanar_iff_consistent_orders`). -/
theorem witnessProperMatchGraph_isLevelPlanar : witnessProperMatchGraph.IsLevelPlanar := by
  rw [levelPlanar_iff_consistent_orders witnessProperMatchGraph witnessProperMatchGraph_isProper]
  refine ⟨fun _ ↦ inferInstance, ?_⟩
  rw [consistentLevelOrders_iff]
  intro i hi a u b v hab huv hau hbv
  have ha' : a.1.val / 2 = i.1 := a.2
  have hb' : b.1.val / 2 = i.1 + 1 := b.2
  have hu' : u.1.val / 2 = i.1 := u.2
  have hv' : v.1.val / 2 = i.1 + 1 := v.2
  have h0d : (0 : Fin 4).val / 2 = 0 := rfl
  have h1d : (1 : Fin 4).val / 2 = 0 := rfl
  have h2d : (2 : Fin 4).val / 2 = 1 := rfl
  have h3d : (3 : Fin 4).val / 2 = 1 := rfl
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  all_goals
    first
    | exact absurd (Subtype.ext (ha.trans hu.symm)) hau
    | (rw [ha] at ha'; rw [hb] at hb'; rw [hu] at hu'; rw [hv] at hv'
       simp only [h0d, h1d, h2d, h3d] at ha' hb' hu' hv'; omega)
    | (change a.1.val < u.1.val ↔ b.1.val < v.1.val; rw [ha, hb, hu, hv]; decide)

/-- A proper 2-level complete bipartite graph `K_{2,2}` (`{0, 1}` on level 0, `{2, 3}` on level 1,
all 4 cross-edges). -/
def witnessProperK22 : LevelGraph (Fin 4) where
  graph := {
    Adj := fun u v ↦ (u.val / 2 = 0 ∧ v.val / 2 = 1) ∨ (u.val / 2 = 1 ∧ v.val / 2 = 0)
    symm := ⟨fun _ _ h ↦ by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩⟩
    loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
  }
  level := fun v ↦ v.val / 2
  numLevels := 2
  level_lt := fun v ↦ by omega

/-- `witnessProperK22` is proper. -/
theorem witnessProperK22_isProper : witnessProperK22.IsProper := by
  rw [LevelGraph.isProper_iff]
  intro u v h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [witnessProperK22, h1, h2]

/-- `witnessProperK22` is NOT level planar (NO witness for `levelPlanar_iff_consistent_orders`). -/
theorem witnessProperK22_not_isLevelPlanar : ¬ witnessProperK22.IsLevelPlanar := by
  rw [levelPlanar_iff_consistent_orders witnessProperK22 witnessProperK22_isProper]
  rintro ⟨σ, hcons⟩
  rw [consistentLevelOrders_iff] at hcons
  let v0 : {v : Fin 4 // witnessProperK22.level v = 0} := ⟨0, rfl⟩
  let v1 : {v : Fin 4 // witnessProperK22.level v = 0} := ⟨1, rfl⟩
  let v2 : {v : Fin 4 // witnessProperK22.level v = 1} := ⟨2, rfl⟩
  let v3 : {v : Fin 4 // witnessProperK22.level v = 1} := ⟨3, rfl⟩
  have h01_ne : v0 ≠ v1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have h23_ne : v2 ≠ v3 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have h02 : witnessProperK22.graph.Adj v0.1 v2.1 := Or.inl ⟨by decide, by decide⟩
  have h03 : witnessProperK22.graph.Adj v0.1 v3.1 := Or.inl ⟨by decide, by decide⟩
  have h12 : witnessProperK22.graph.Adj v1.1 v2.1 := Or.inl ⟨by decide, by decide⟩
  have h13 : witnessProperK22.graph.Adj v1.1 v3.1 := Or.inl ⟨by decide, by decide⟩
  have hc1 := hcons ⟨0, Nat.zero_lt_two⟩ (by decide) v0 v1 v2 v3 h02 h13 h01_ne h23_ne
  have hc2 := hcons ⟨0, Nat.zero_lt_two⟩ (by decide) v0 v1 v3 v2 h03 h12 h01_ne h23_ne.symm
  let σ0 := σ ⟨0, Nat.zero_lt_two⟩
  let σ1 := σ ⟨1, Nat.one_lt_two⟩
  rcases @lt_or_gt_of_ne _ σ0 _ _ h01_ne with hlt | hgt
  · exact absurd (hc2.mp hlt) (@not_lt_of_gt _ σ1.toPreorder _ _ (hc1.mp hlt))
  · rcases @lt_or_gt_of_ne _ σ1 _ _ h23_ne with h23 | h32
    · exact absurd (hc1.mpr h23) (@not_lt_of_gt _ σ0.toPreorder _ _ hgt)
    · exact absurd (hc2.mpr h32) (@not_lt_of_gt _ σ0.toPreorder _ _ hgt)

/-- A non-proper 1-level graph with two vertices `0 ~ 1` on level `0`. -/
def witnessNonProperGraph : LevelGraph (Fin 2) where
  graph := {
    Adj := fun u v ↦ u ≠ v
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun _ h ↦ h rfl⟩
  }
  level := fun _ ↦ 0
  numLevels := 1
  level_lt := fun _ ↦ Nat.zero_lt_one

/-- `witnessNonProperGraph` breaks `levelPlanar_iff_consistent_orders` when properness is dropped:
it is non-proper, admits consistent per-level linear orders vacuously, yet has no geometric
`LevelPlanarDrawing`. -/
theorem witnessNonProperGraph_breaks_without_proper :
    ¬ witnessNonProperGraph.IsProper ∧
    (∃ σ, ConsistentLevelOrders witnessNonProperGraph σ) ∧
    ¬ witnessNonProperGraph.IsLevelPlanar := by
  have hadj01 : witnessNonProperGraph.graph.Adj 0 1 := by
    change (0 : Fin 2) ≠ 1
    decide
  refine ⟨?_, ⟨fun _ ↦ inferInstance, ?_⟩, ?_⟩
  · rw [LevelGraph.isProper_iff]
    intro h
    have h01 := h 0 1 hadj01
    simp [witnessNonProperGraph] at h01
  · rw [consistentLevelOrders_iff]
    intro i hi
    have hlt : i.val < 1 := i.isLt
    change i.val + 1 < 1 at hi
    omega
  · rw [LevelGraph.isLevelPlanar_iff]
    rintro ⟨D⟩
    exact D.adj_level_ne 0 1 hadj01 rfl

/-! ### Non-Degenerate `𝒯`-Level Planarity YES and NO Witnesses -/

/-- Non-degenerate YES-instance of `TLevelFin` produced by `hvToTLP witnessHVYes`. -/
def witnessTLPYes : TLevelFin := (hvToTLP witnessHVYes).ret

/-- Non-degenerate NO-instance of `TLevelFin` (`unsatTLevelFin`, 9 vertices on 3 levels). -/
def witnessTLPNo : TLevelFin := unsatTLevelFin

/-- `witnessTLPYes` is a YES-instance, accepted by `solveTLP` and preserved by `lem_level_monotone`,
`lem_tlp_hv`, and `lem_tlp2pqprob`. -/
theorem witnessTLPYes_isYes :
    witnessTLPYes.IsYes ∧
    (tlpToMatching witnessTLPYes).ret.IsYes ∧
    (tlpToHV witnessTLPYes).ret.IsYes ∧
    (tlpToSeqPQ witnessTLPYes).ret.IsYes ∧
    (solveTLP witnessTLPYes).ret = true := by
  have hy : witnessTLPYes.IsYes := (thm_hv_to_rtlp witnessHVYes).1.mpr witnessHVYes_isYes
  obtain ⟨_, hC⟩ := solveTLP_quadratic
  exact ⟨hy, (lem_level_monotone witnessTLPYes).1.mpr hy, (lem_tlp_hv witnessTLPYes).1.mpr hy,
    (lem_tlp2pqprob witnessTLPYes).1.mpr hy, (hC witnessTLPYes).1.mpr hy⟩

/-- `witnessTLPNo` is a NO-instance, rejected by `solveTLP` and preserved by `lem_level_monotone`,
`lem_tlp_hv`, and `lem_tlp2pqprob`. -/
theorem witnessTLPNo_not_isYes :
    ¬ witnessTLPNo.IsYes ∧
    ¬ (tlpToMatching witnessTLPNo).ret.IsYes ∧
    ¬ (tlpToHV witnessTLPNo).ret.IsYes ∧
    ¬ (tlpToSeqPQ witnessTLPNo).ret.IsYes ∧
    (solveTLP witnessTLPNo).ret = false := by
  have hno : ¬ witnessTLPNo.IsYes := not_isYes_unsatTLevelFin
  obtain ⟨_, hC⟩ := solveTLP_quadratic
  refine ⟨hno, fun h ↦ hno ((lem_level_monotone witnessTLPNo).1.mp h),
    fun h ↦ hno ((lem_tlp_hv witnessTLPNo).1.mp h),
    fun h ↦ hno ((lem_tlp2pqprob witnessTLPNo).1.mp h), ?_⟩
  cases h : (solveTLP witnessTLPNo).ret with
  | false => rfl
  | true => exact False.elim (hno ((hC witnessTLPNo).1.mp h))

/-! ### Non-Degenerate `SeqPQOrd` and `SimPQOrd` YES and NO Witnesses -/

/-- Helper PQ-tree forcing `{a, b}` consecutive inside `{a, b, c}` on `Fin 3`. -/
private def pairPQTree (a b c : Fin 3) : PQTree (Fin 3) :=
  .pNode [.pNode [.leaf a, .leaf b], .leaf c]

/-- `pairPQTree a b c` is well-formed when `a, b, c` are pairwise distinct. -/
private theorem pairPQTree_wf {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pairPQTree a b c).WellFormed := by
  rw [PQTree.wellFormed_iff]
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · simp [pairPQTree, hab, hac, hbc]
  · dsimp only [pairPQTree]
    rw [PQTree.isNonNullSubtree_pNode]
    refine ⟨by simp, fun t ht ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rw [PQTree.isNonNullSubtree_pNode]
      refine ⟨by simp, fun s hs ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact PQTree.isNonNullSubtree_leaf _
    · exact PQTree.isNonNullSubtree_leaf _

/-- Helper: every list represented by `.pNode [.leaf a, .leaf b]` is `[a, b]` or `[b, a]`. -/
private theorem pNode_two_leaves_cases {a b : Fin 3} (hab : a ≠ b) {l : List (Fin 3)}
    (hrep : (PQTree.pNode [.leaf a, .leaf b]).Represents l) :
    l = [a, b] ∨ l = [b, a] := by
  cases hrep with
  | pNode hperm hfor =>
    have hnd : _ := hperm.nodup_iff.mpr (by simp [hab])
    match hfor with
    | .cons hr1 (.cons hr2 .nil) =>
      rename_i t₁ l₁ t₂ l₂
      have hm1 : t₁ ∈ [PQTree.leaf a, .leaf b] := hperm.subset (by simp)
      have hm2 : t₂ ∈ [PQTree.leaf a, .leaf b] := hperm.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
      · exact absurd rfl hnd.1
      · cases hr1; cases hr2; exact Or.inl rfl
      · cases hr1; cases hr2; exact Or.inr rfl
      · exact absurd rfl hnd.1
    | .nil => have := hperm.length_eq; simp at this
    | .cons _ .nil => have := hperm.length_eq; simp at this
    | .cons _ (.cons _ (.cons _ _)) => have := hperm.length_eq; simp at this

/-- In any list represented by `pairPQTree a b c`, `c` cannot lie strictly between `a` and `b`. -/
private theorem pairPQTree_represents_cases {a b c : Fin 3} (hab : a ≠ b) {l : List (Fin 3)}
    (hrep : (pairPQTree a b c).Represents l) :
    l = [a, b, c] ∨ l = [b, a, c] ∨ l = [c, a, b] ∨ l = [c, b, a] := by
  dsimp only [pairPQTree] at hrep
  cases hrep with
  | pNode hperm hfor =>
    have hnd : _ := hperm.nodup_iff.mpr (by simp)
    match hfor with
    | .cons hr1 (.cons hr2 .nil) =>
      rename_i t₁ l₁ t₂ l₂
      have hm1 : t₁ ∈ [PQTree.pNode [.leaf a, .leaf b], .leaf c] := hperm.subset (by simp)
      have hm2 : t₂ ∈ [PQTree.pNode [.leaf a, .leaf b], .leaf c] := hperm.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
      · exact absurd rfl hnd.1
      · cases hr2
        rcases pNode_two_leaves_cases hab hr1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · cases hr1
        rcases pNode_two_leaves_cases hab hr2 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hnd.1
    | .nil => have := hperm.length_eq; simp at this
    | .cons _ .nil => have := hperm.length_eq; simp at this
    | .cons _ (.cons _ (.cons _ _)) => have := hperm.length_eq; simp at this

/-- Non-degenerate 2-tree `SeqPQFin` YES-instance on `Fin 3` (`{0, 1}` consecutive in `T₀` and
`{1, 2}` consecutive in `T₁`). -/
def witnessSeqPQYes : SeqPQFin where
  nX := 3
  numTrees := 2
  trees i :=
    match i.val with
    | 0 => pairPQTree 0 1 2
    | _ => pairPQTree 1 2 0
  trees_wf i := by
    match i with
    | ⟨0, _⟩ => exact pairPQTree_wf (by decide) (by decide) (by decide)
    | ⟨1, _⟩ => exact pairPQTree_wf (by decide) (by decide) (by decide)
  cover x := ⟨⟨0, by omega⟩, by
    rw [PQTree.mem_leaves]
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [pairPQTree]⟩
  consecutive_appearance x i j m _ _ _ _ := by
    rw [PQTree.mem_leaves]
    match j, x with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ => simp [pairPQTree]

/-- Non-degenerate 3-tree `SeqPQFin` NO-instance on `Fin 3` (`{0, 1}`, `{1, 2}`, `{0, 2}` all
simultaneously required consecutive). -/
def witnessSeqPQNo : SeqPQFin where
  nX := 3
  numTrees := 3
  trees i :=
    match i.val with
    | 0 => pairPQTree 0 1 2
    | 1 => pairPQTree 1 2 0
    | _ => pairPQTree 0 2 1
  trees_wf i := by
    match i with
    | ⟨0, _⟩ => exact pairPQTree_wf (by decide) (by decide) (by decide)
    | ⟨1, _⟩ => exact pairPQTree_wf (by decide) (by decide) (by decide)
    | ⟨2, _⟩ => exact pairPQTree_wf (by decide) (by decide) (by decide)
  cover x := ⟨⟨0, by omega⟩, by
    rw [PQTree.mem_leaves]
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [pairPQTree]⟩
  consecutive_appearance x i j m _ _ _ _ := by
    rw [PQTree.mem_leaves]
    match j, x with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp [pairPQTree]

/-- `witnessSeqPQYes` is a YES-instance, accepted by `solveSeqPQ` and `solveAlternatingSimPQ`, and
preserved by `lem_pqprob2tlp` and `thm_pqrob2simpq`. -/
theorem witnessSeqPQYes_isYes :
    witnessSeqPQYes.IsYes ∧
    (seqPQToTLP witnessSeqPQYes).ret.IsYes ∧
    (seqPQToSimPQ witnessSeqPQYes).ret.IsYes ∧
    (solveSeqPQ witnessSeqPQYes).ret = true := by
  have hy : witnessSeqPQYes.IsYes := by
    rw [SeqPQFin.isYes_iff, SeqPQInstance.isYes_iff]
    refine ⟨inferInstance, fun i ↦ ?_⟩
    rw [PQTree.satisfies_iff]
    have hleaves : (witnessSeqPQYes.toInstance.trees i).leaves = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true, PQTree.mem_leaves]
      change x ∈ (witnessSeqPQYes.trees i).leavesList
      match i, x with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ =>
        simp only [witnessSeqPQYes, pairPQTree, PQTree.leavesList_pNode, PQTree.leavesList_leaf,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]
        first
        | exact List.Mem.head _
        | exact List.Mem.tail _ (List.Mem.head _)
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    have hlist : restrictOrderToList (inferInstance : LinearOrder (Fin 3)) Finset.univ =
        [(0 : Fin 3), 1, 2] := by
      apply eq_of_pairwise_lt_of_mem_iff (inferInstance : LinearOrder (Fin 3))
        (pairwise_lt_restrictOrderToList _ _)
      · simp
      · intro x
        simp only [mem_restrictOrderToList, Finset.mem_univ, true_iff, List.mem_cons,
          List.not_mem_nil, or_false]
        match x with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; left; rfl
        | ⟨2, _⟩ => right; right; rfl
    rw [hleaves]
    match i with
    | ⟨0, _⟩ =>
      change (PQTree.pNode [.pNode [.leaf 0, .leaf 1], .leaf 2]).Represents
        (restrictOrderToList (inferInstance : LinearOrder (Fin 3)) Finset.univ)
      rw [hlist]
      exact PQTree.Represents.pNode (cs' := [.pNode [.leaf 0, .leaf 1], .leaf 2])
        (ls := [[0, 1], [2]]) (List.Perm.refl _)
        (List.Forall₂.cons
          (PQTree.Represents.pNode (cs' := [.leaf 0, .leaf 1]) (ls := [[0], [1]])
            (List.Perm.refl _)
            (List.Forall₂.cons (.leaf 0) (List.Forall₂.cons (.leaf 1) .nil)))
          (List.Forall₂.cons (.leaf 2) .nil))
    | ⟨1, _⟩ =>
      change (PQTree.pNode [.pNode [.leaf 1, .leaf 2], .leaf 0]).Represents
        (restrictOrderToList (inferInstance : LinearOrder (Fin 3)) Finset.univ)
      rw [hlist]
      exact PQTree.Represents.pNode (cs' := [.leaf 0, .pNode [.leaf 1, .leaf 2]])
        (ls := [[0], [1, 2]]) (List.Perm.swap _ _ [])
        (List.Forall₂.cons (.leaf 0)
          (List.Forall₂.cons
            (PQTree.Represents.pNode (cs' := [.leaf 1, .leaf 2]) (ls := [[1], [2]])
              (List.Perm.refl _)
              (List.Forall₂.cons (.leaf 1) (List.Forall₂.cons (.leaf 2) .nil)))
            .nil))
  obtain ⟨hred, _, hC⟩ := thm_pqrob2simpq
  exact ⟨hy, (lem_pqprob2tlp witnessSeqPQYes).1.mpr hy, (hred witnessSeqPQYes).1.mpr hy,
    (hC witnessSeqPQYes).2.2.1.mpr hy⟩

/-- `witnessSeqPQNo` is a NO-instance, rejected by `solveSeqPQ` and `solveAlternatingSimPQ`, and
preserved by `lem_pqprob2tlp` and `thm_pqrob2simpq`. -/
theorem witnessSeqPQNo_not_isYes :
    ¬ witnessSeqPQNo.IsYes ∧
    ¬ (seqPQToTLP witnessSeqPQNo).ret.IsYes ∧
    ¬ (seqPQToSimPQ witnessSeqPQNo).ret.IsYes ∧
    (solveSeqPQ witnessSeqPQNo).ret = false := by
  have hno : ¬ witnessSeqPQNo.IsYes := by
    rw [SeqPQFin.isYes_iff, SeqPQInstance.isYes_iff]
    rintro ⟨σ, hsat⟩
    have hleaves : ∀ i : Fin witnessSeqPQNo.toInstance.numTrees,
        (witnessSeqPQNo.toInstance.trees i).leaves = Finset.univ := by
      intro i; ext x
      simp only [Finset.mem_univ, iff_true, PQTree.mem_leaves]
      change x ∈ (witnessSeqPQNo.trees i).leavesList
      match i, x with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
        simp only [witnessSeqPQNo, pairPQTree, PQTree.leavesList_pNode, PQTree.leavesList_leaf,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]
        first
        | exact List.Mem.head _
        | exact List.Mem.tail _ (List.Mem.head _)
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    let i0 : Fin witnessSeqPQNo.toInstance.numTrees := ⟨0, by decide⟩
    let i1 : Fin witnessSeqPQNo.toInstance.numTrees := ⟨1, by decide⟩
    let i2 : Fin witnessSeqPQNo.toInstance.numTrees := ⟨2, by decide⟩
    have h0 := (PQTree.satisfies_iff _ _).mp (hsat i0)
    have h1 := (PQTree.satisfies_iff _ _).mp (hsat i1)
    have h2 := (PQTree.satisfies_iff _ _).mp (hsat i2)
    rw [hleaves i0] at h0
    rw [hleaves i1] at h1
    rw [hleaves i2] at h2
    have h0' : (pairPQTree 0 1 2).Represents (restrictOrderToList σ Finset.univ) := h0
    have h1' : (pairPQTree 1 2 0).Represents (restrictOrderToList σ Finset.univ) := h1
    have h2' : (pairPQTree 0 2 1).Represents (restrictOrderToList σ Finset.univ) := h2
    have hc0 := pairPQTree_represents_cases (by decide) h0'
    have hc1 := pairPQTree_represents_cases (by decide) h1'
    have hc2 := pairPQTree_represents_cases (by decide) h2'
    rcases hc0 with heq | heq | heq | heq
    · rw [heq] at hc2; simp at hc2
    · rw [heq] at hc1; simp at hc1
    · rw [heq] at hc1; simp at hc1
    · rw [heq] at hc2; simp at hc2
  obtain ⟨hred, _, hC⟩ := thm_pqrob2simpq
  refine ⟨hno, fun h ↦ hno ((lem_pqprob2tlp witnessSeqPQNo).1.mp h),
    fun h ↦ hno ((hred witnessSeqPQNo).1.mp h), ?_⟩
  cases h : (solveSeqPQ witnessSeqPQNo).ret with
  | false => rfl
  | true => exact False.elim (hno ((hC witnessSeqPQNo).2.2.1.mp h))

end Papers.arxiv_2502_16621

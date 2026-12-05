module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zzyv Zzyzek, "Punch Out Model Synthesis: A
   Stochastic Algorithm for Constraint Based Tiling Generation", arXiv:2501.14786,
   https://arxiv.org/abs/2501.14786. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Logic.Relation
public import Papers.arxiv_2501_14786.Propagation

import Mathlib.Data.Finset.Powerset

/-!
# Punch Out Model Synthesis (POMS), MMS, and Table 1 Properties

This module formalizes Section 3.1 Algorithm 1: Punch Out Model Synthesis (`alg:POMS`,
`main.tex:478-600`), Merrell's Modify in Blocks Model Synthesis
(MMS, `main.tex:248-286`), and the comparative algorithm properties of Table 1
(`table:CBTGComparison`, `main.tex:353-377`).

## Main definitions

* `Papers.arxiv_2501_14786.initBlockDomain`, `IsPinnedBlockSolution`, `integrateBlock`,
  `revertBlock`, `erodeBoundary`: block pinning, integration, reversion, and boundary erosion.
* `Papers.arxiv_2501_14786.PomsStep`, `PomsStepOfDims`: Algorithm 1 (`alg:POMS`) three-branch
  transition relation.
* `Papers.arxiv_2501_14786.blocksOfDims`, `uniformBlockScheduler`, `uniformErosionScheduler`,
  `pomsStepPMF`, `pomsIterPMF`: stochastic `PMF`-valued Markov kernel for Algorithm 1 using
  `Cslib.Probability.PMF`.
* `Papers.arxiv_2501_14786.MmsStepOfDims`: Modify in Blocks Model Synthesis (`main.tex:248-258`).
* `Papers.arxiv_2501_14786.blockWorkspaceBits`: active block-level propagation workspace bound
  (`main.tex:99, 596-599`).

## Main results

* `pomsStep_preserves_locallyConsistent`: every branch of Algorithm 1 preserves pairwise local
  consistency of resolved cells (`main.tex:531-533`).
* `poms_soundness`: every fully resolved grid output by Algorithm 1 is a valid CBTG realization.
* `poms_reaches_indeterminate`, `poms_ergodic_from_indeterminate`, `poms_ergodic`:
  contradiction resilience and full ergodicity of POMS from any unresolved grid state
  (`Table 1`, `main.tex:359, 362, 370-376`).
* `poms_pmf_ergodic`: in the stochastic `PMF` kernel, every valid realization is reached with
  strictly positive probability in finitely many steps.
* `mms_blockStepConsistent`, `mms_not_ergodic`, `poms_not_blockStepConsistent`: exact Table 1
  separations between MMS and POMS (`main.tex:235-239, 258-269, 353-377`).
* `blockWorkspaceBits_indep_of_grid`: active propagation memory scales solely with block size,
  independent of grid size (`main.tex:99, 596-599`).
-/

public section

namespace Papers.arxiv_2501_14786

/-! ### Block initialization, boundary pinning, integration, reversion, and erosion -/

/-- Initialize block `B`'s tile domain from parent grid `G` with interior-boundary pinning and
setup restrictions (`main.tex:489-491, 523-548`). Interior-boundary cells (`u ∈ B.pinnedCells`)
are pinned to their grid value (`{t}` if resolved to `t`, `Finset.univ` if indeterminate);
unpinned cells receive `setup.allowed u`. -/
def initBlockDomain {N : GridDims} {Tile : Type*} [Fintype Tile]
    (G : GridState N Tile) (B : Block N) (setup : SetupRestriction B.dims Tile) :
    DomainState B.dims Tile :=
  fun u ↦
    if u ∈ B.pinnedCells then
      match G (B.embed u) with
      | some t => {t}
      | none => Finset.univ
    else
      setup.allowed u

/-- Valid block resolution under interior-boundary pinning (`main.tex:490-498, 523-537`):
assignment `τ : Cell B.dims → Tile` respects all pinned resolved boundary cells of `G` and
satisfies every nearest-neighbor and hard-boundary constraint on every unpinned cell
`u ∈ B.freeCells`. -/
def IsPinnedBlockSolution {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile)
    (G : GridState N Tile) (B : Block N) (τ : Cell B.dims → Tile) : Prop :=
  (∀ u ∈ B.pinnedCells, ∀ t : Tile, G (B.embed u) = some t → τ u = t) ∧
  (∀ u ∈ B.freeCells, ∀ d : Dir,
    match bc with
    | .free =>
        ∀ v, B.dims.neighbor u d = some v → C.allowed d (τ u) (τ v) = true
    | .hard z =>
        match B.dims.neighbor u d with
        | some v => C.allowed d (τ u) (τ v) = true
        | none => C.allowed d (τ u) z = true
    | .wrap =>
        C.allowed d (τ u) (τ (B.dims.wrapNeighbor u d)) = true)

/-- Characterization of `IsPinnedBlockSolution`. -/
theorem isPinnedBlockSolution_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {G : GridState N Tile} {B : Block N} {τ : Cell B.dims → Tile} :
    IsPinnedBlockSolution C bc G B τ ↔
      (∀ u ∈ B.pinnedCells, ∀ t : Tile, G (B.embed u) = some t → τ u = t) ∧
      (∀ u ∈ B.freeCells, ∀ d : Dir,
        match bc with
        | .free =>
            ∀ v, B.dims.neighbor u d = some v → C.allowed d (τ u) (τ v) = true
        | .hard z =>
            match B.dims.neighbor u d with
            | some v => C.allowed d (τ u) (τ v) = true
            | none => C.allowed d (τ u) z = true
        | .wrap =>
            C.allowed d (τ u) (τ (B.dims.wrapNeighbor u d)) = true) :=
  Iff.rfl

/-- Restricting any global valid realization `σ` compatible with all resolved cells of `G` to a
block `B` yields a valid pinned block solution (for `free` or `hard` boundary conditions). -/
theorem isPinnedBlockSolution_restrict {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    {G : GridState N Tile} {σ : Cell N → Tile}
    (hVal : IsValidRealization C bc σ)
    (hAgree : ∀ c t, G c = some t → σ c = t)
    (B : Block N) :
    IsPinnedBlockSolution C bc G B (fun u ↦ σ (B.embed u)) := by
  rw [isPinnedBlockSolution_iff]
  refine ⟨fun u _ t hG ↦ hAgree (B.embed u) t hG, fun u hu d ↦ ?_⟩
  have hnotpin : ¬ B.isInteriorBoundary u := (B.mem_freeCells_iff u).mp hu
  cases bc with
  | wrap => exact absurd rfl hbc
  | free =>
      intro v hnb
      have hnbG := B.neighbor_embed_of_neighbor hnb
      exact (isValidRealization_free_iff.mp hVal) (B.embed u) d (B.embed v) hnbG
  | hard z =>
      have hV := (isValidRealization_hard_iff.mp hVal) (B.embed u) d
      cases hnb : B.dims.neighbor u d with
      | some v =>
          have hnbG := B.neighbor_embed_of_neighbor hnb
          simpa only [hnbG] using hV
      | none =>
          have hnoneG := B.grid_boundary_of_not_isInteriorBoundary hnotpin hnb
          simpa only [hnoneG] using hV

/-- Restricting a global valid realization `σ` compatible with `G` yields a valid block
realization compatible with `initBlockDomain G B trivial`, so initial block AC cannot fail. -/
theorem not_isContradictory_initBlock_of_realization {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    {G : GridState N Tile} {σ : Cell N → Tile}
    (hVal : IsValidRealization C bc σ)
    (hAgree : ∀ c t, G c = some t → σ c = t)
    (B : Block N) :
    ¬ IsContradictory
        (propagate C bc B.pinnedCells
          (initBlockDomain G B (SetupRestriction.trivial B.dims Tile))) := by
  let S₀ := initBlockDomain G B (SetupRestriction.trivial B.dims Tile)
  let σB : Cell B.dims → Tile := fun u ↦ σ (B.embed u)
  have hle : singletonState σB ≤ S₀ := by
    intro u t ht
    rw [mem_singletonState_iff] at ht
    subst ht
    unfold S₀ initBlockDomain
    by_cases hpin : u ∈ B.pinnedCells
    · rw [ite_eq_left hpin]
      cases hG : G (B.embed u) with
      | none => exact Finset.mem_univ _
      | some t₀ =>
          rw [Finset.mem_singleton]
          exact hAgree (B.embed u) t₀ hG
    · rw [ite_eq_right hpin, SetupRestriction.trivial_allowed]
      exact Finset.mem_univ (σB u)
  have hAC : IsPinnedArcConsistent C bc B.pinnedCells (singletonState σB) := by
    rw [isPinnedArcConsistent_iff]
    intro u hu t ht
    rw [mem_singletonState_iff] at ht
    subst ht
    have hsol :=
      (isPinnedBlockSolution_iff.mp (isPinnedBlockSolution_restrict hbc hVal hAgree B)).2
    have hfree : u ∈ B.freeCells :=
      (B.mem_freeCells_iff u).mpr fun h ↦ hu ((B.mem_pinnedCells_iff u).mpr h)
    intro d
    have hd := hsol u hfree d
    rw [hasSupportFrom_singletonState_iff]
    cases bc with
    | wrap => exact absurd rfl hbc
    | free => exact hd
    | hard z =>
        cases hnb : B.dims.neighbor u d with
        | none => simpa only [σB, hnb] using hd
        | some v => simpa only [σB, hnb] using hd
  have hsub := propagate_isGreatest_arcConsistent hle hAC
  intro hC
  obtain ⟨u, hu⟩ := isContradictory_iff.mp hC
  have hmem := hsub u (Finset.mem_singleton_self (σB u))
  rw [hu] at hmem
  exact Finset.notMem_empty _ hmem

/-- Integrate resolved unpinned tiles from block `B` into grid `G` (`main.tex:498, 531-533`).
Cells outside `B` and pinned interior-boundary cells of `B` remain unchanged in `G`. -/
noncomputable def integrateBlock {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) (B : Block N) (τ : Cell B.dims → Tile) : GridState N Tile :=
  fun c ↦
    if h : ∃ u : Cell B.dims, u ∈ B.freeCells ∧ B.embed u = c then
      some (τ (Classical.choose h))
    else
      G c

/-- Evaluating `integrateBlock` at an unpinned block cell `u ∈ B.freeCells` returns `some (τ u)`. -/
theorem integrateBlock_apply_free {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) (B : Block N) (τ : Cell B.dims → Tile)
    {u : Cell B.dims} (hu : u ∈ B.freeCells) :
    integrateBlock G B τ (B.embed u) = some (τ u) := by
  unfold integrateBlock
  have hex : ∃ v : Cell B.dims, v ∈ B.freeCells ∧ B.embed v = B.embed u := ⟨u, hu, rfl⟩
  rw [dite_eq_left hex]
  have heq : Classical.choose hex = u := B.embed_injective (Classical.choose_spec hex).2
  rw [heq]

/-- Evaluating `integrateBlock` at a cell not covered by `B.freeCells` leaves `G` unchanged. -/
theorem integrateBlock_apply_not_free {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) (B : Block N) (τ : Cell B.dims → Tile)
    {c : Cell N} (hc : ∀ u ∈ B.freeCells, B.embed u ≠ c) :
    integrateBlock G B τ c = G c := by
  unfold integrateBlock
  have hnex : ¬ ∃ u : Cell B.dims, u ∈ B.freeCells ∧ B.embed u = c := by
    rintro ⟨u, hu, heq⟩; exact hc u hu heq
  rw [dite_eq_right hnex]

/-- Evaluating `integrateBlock` at a pinned interior-boundary cell of `B` leaves `G` unchanged. -/
theorem integrateBlock_apply_pinned {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) (B : Block N) (τ : Cell B.dims → Tile)
    {u : Cell B.dims} (hu : u ∈ B.pinnedCells) :
    integrateBlock G B τ (B.embed u) = G (B.embed u) := by
  refine integrateBlock_apply_not_free G B τ fun v hv heq ↦ ?_
  have hvu : v = u := B.embed_injective heq
  subst hvu
  exact ((B.mem_freeCells_iff v).mp hv) ((B.mem_pinnedCells_iff v).mp hu)

/-- Revert the entire block region `B` to indeterminate (`none`) in `G` (`main.tex:494`). -/
def revertBlock {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) (B : Block N) : GridState N Tile :=
  fun c ↦ if c ∈ B.cellSet then none else G c

/-- Erode a chosen subset `E` of resolved boundary cells to indeterminate (`none`) in `G`
(`main.tex:496, 557-560`). -/
def erodeBoundary {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) (E : Finset (Cell N)) : GridState N Tile :=
  fun c ↦ if c ∈ E then none else G c

/-- Clearing any subset of cells to `none` preserves pairwise local consistency. -/
private theorem isLocallyConsistent_clear {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {G : GridState N Tile}
    (hLoc : G.IsLocallyConsistent C bc) (S : Finset (Cell N)) :
    GridState.IsLocallyConsistent C bc (fun c ↦ if c ∈ S then none else G c) := by
  rw [GridState.isLocallyConsistent_iff] at hLoc ⊢
  intro c t d hc
  by_cases hcs : c ∈ S
  · rw [ite_eq_left hcs] at hc; cases hc
  · rw [ite_eq_right hcs] at hc
    have hcd := hLoc c t d hc
    cases bc with
    | free =>
        intro c' t' hnb hc'
        by_cases hcs' : c' ∈ S
        · rw [ite_eq_left hcs'] at hc'; cases hc'
        · rw [ite_eq_right hcs'] at hc'
          exact hcd c' t' hnb hc'
    | hard z =>
        cases hnb : N.neighbor c d with
        | none => simpa only [hnb] using hcd
        | some c' =>
            simp only [hnb] at hcd
            intro t' hc'
            by_cases hcs' : c' ∈ S
            · rw [ite_eq_left hcs'] at hc'; cases hc'
            · rw [ite_eq_right hcs'] at hc'
              exact hcd t' hc'
    | wrap =>
        intro t' hc'
        by_cases hcs' : N.wrapNeighbor c d ∈ S
        · rw [ite_eq_left hcs'] at hc'; cases hc'
        · rw [ite_eq_right hcs'] at hc'
          exact hcd t' hc'

/-- **Pinning integration theorem** (`main.tex:531-533`): integrating a valid pinned block
solution `τ` into a locally consistent grid `G` preserves local consistency everywhere across the
grid (for `free` and `hard` boundary conditions). -/
theorem isLocallyConsistent_integrateBlock {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    {G : GridState N Tile} (hLoc : G.IsLocallyConsistent C bc)
    {B : Block N} {τ : Cell B.dims → Tile}
    (hSol : IsPinnedBlockSolution C bc G B τ) :
    (integrateBlock G B τ).IsLocallyConsistent C bc := by
  have hLoc' := GridState.isLocallyConsistent_iff.mp hLoc
  obtain ⟨hPinAgree, hFreeValid⟩ := isPinnedBlockSolution_iff.mp hSol
  rw [GridState.isLocallyConsistent_iff]
  intro c t d hc
  have hPair : ∀ c' t', N.neighbor c d = some c' → integrateBlock G B τ c' = some t' →
      C.allowed d t t' = true := by
    intro c' t' hnb hc'
    by_cases hfc : ∃ u : Cell B.dims, u ∈ B.freeCells ∧ B.embed u = c
    · obtain ⟨u, hu, rfl⟩ := hfc
      rw [integrateBlock_apply_free G B τ hu] at hc
      injection hc with ht
      subst ht
      obtain ⟨v, hnbB, rfl⟩ :=
        B.neighbor_of_not_isInteriorBoundary ((B.mem_freeCells_iff u).mp hu) hnb
      have ht' : t' = τ v := by
        by_cases hv : v ∈ B.freeCells
        · rw [integrateBlock_apply_free G B τ hv] at hc'
          exact (Option.some.inj hc').symm
        · have hvpin : v ∈ B.pinnedCells := by
            rw [B.mem_freeCells_iff] at hv
            push Not at hv
            exact (B.mem_pinnedCells_iff v).mpr hv
          rw [integrateBlock_apply_pinned G B τ hvpin] at hc'
          exact (hPinAgree v hvpin t' hc').symm
      subst ht'
      cases bc with
      | wrap => exact absurd rfl hbc
      | free => exact hFreeValid u hu d v hnbB
      | hard z => simpa only [hnbB] using hFreeValid u hu d
    · push Not at hfc
      rw [integrateBlock_apply_not_free G B τ hfc] at hc
      by_cases hfc' : ∃ v : Cell B.dims, v ∈ B.freeCells ∧ B.embed v = c'
      · obtain ⟨v, hv, rfl⟩ := hfc'
        rw [integrateBlock_apply_free G B τ hv] at hc'
        injection hc' with ht'
        subst ht'
        have hnbOpp : N.neighbor (B.embed v) d.opp = some c :=
          (N.neighbor_eq_some_iff c (B.embed v) d).mp hnb
        obtain ⟨u, hnbBOpp, rfl⟩ :=
          B.neighbor_of_not_isInteriorBoundary ((B.mem_freeCells_iff v).mp hv) hnbOpp
        have hupin : u ∈ B.pinnedCells := by
          have hnotfree : u ∉ B.freeCells := fun huf ↦ hfc u huf rfl
          rw [B.mem_freeCells_iff] at hnotfree
          push Not at hnotfree
          exact (B.mem_pinnedCells_iff u).mpr hnotfree
        have htu : τ u = t := hPinAgree u hupin t hc
        rw [C.symm d t (τ v), ← htu]
        cases bc with
        | wrap => exact absurd rfl hbc
        | free => exact hFreeValid v hv d.opp u hnbBOpp
        | hard z => simpa only [hnbBOpp] using hFreeValid v hv d.opp
      · push Not at hfc'
        rw [integrateBlock_apply_not_free G B τ hfc'] at hc'
        have hcd := hLoc' c t d hc
        cases bc with
        | wrap => exact absurd rfl hbc
        | free => exact hcd c' t' hnb hc'
        | hard z =>
            simp only [hnb] at hcd
            exact hcd t' hc'
  cases bc with
  | wrap => exact absurd rfl hbc
  | free => exact hPair
  | hard z =>
      cases hnb : N.neighbor c d with
      | some c' => exact fun t' hc' ↦ hPair c' t' hnb hc'
      | none =>
          by_cases hfc : ∃ u : Cell B.dims, u ∈ B.freeCells ∧ B.embed u = c
          · obtain ⟨u, hu, rfl⟩ := hfc
            rw [integrateBlock_apply_free G B τ hu] at hc
            injection hc with ht
            subst ht
            have hnbB : B.dims.neighbor u d = none := by
              cases h1 : B.dims.neighbor u d with
              | none => rfl
              | some v =>
                  have h2 := B.neighbor_embed_of_neighbor h1
                  rw [hnb] at h2; cases h2
            simpa only [hnbB] using hFreeValid u hu d
          · push Not at hfc
            rw [integrateBlock_apply_not_free G B τ hfc] at hc
            simpa only [hnb] using hLoc' c t d hc

/-! ### Algorithm 1: Punch Out Model Synthesis (`alg:POMS`, `main.tex:478-504`) -/

/-- One iteration of Algorithm 1: Punch Out Model Synthesis (`alg:POMS`, `main.tex:487-501`).
The three constructors correspond directly to the three branches of Algorithm 1:
1. Initial block arc consistency fails → revert `B` region to indeterminate (`main.tex:493-494`).
2. Block solver fails to resolve `B` → erode a subset `E` of resolved boundaries
   (`main.tex:495-496`).
3. Block solver succeeds → copy resolved tiles of `B` into `G` (`main.tex:497-498`). -/
inductive PomsStep {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) :
    GridState N Tile → GridState N Tile → Prop
  | /-- Branch 1: initial arc consistency fails on `B`; revert `B` in `G` (`main.tex:493-494`). -/
    revertOnInitACFail (G : GridState N Tile) (B : Block N)
      (hFail : IsContradictory (propagate C bc B.pinnedCells
        (initBlockDomain G B (SetupRestriction.trivial B.dims Tile)))) :
      PomsStep C bc G (revertBlock G B)
  | /-- Branch 2: initial AC succeeds, block solver fails; erode boundary subset `E`
    (`main.tex:495-496`). -/
    erodeOnSolverFail (G : GridState N Tile) (B : Block N)
      (hInitOk : ¬ IsContradictory (propagate C bc B.pinnedCells
        (initBlockDomain G B (SetupRestriction.trivial B.dims Tile))))
      (E : Finset (Cell N)) (hE : E ⊆ GridState.resolvedBoundary G) :
      PomsStep C bc G (erodeBoundary G E)
  | /-- Branch 3: initial AC succeeds and block solver returns a valid pinned block solution `τ`;
    copy resolved unpinned tiles into `G` (`main.tex:497-498`). -/
    integrateSuccess (G : GridState N Tile) (B : Block N) (τ : Cell B.dims → Tile)
      (hInitOk : ¬ IsContradictory (propagate C bc B.pinnedCells
        (initBlockDomain G B (SetupRestriction.trivial B.dims Tile))))
      (hSol : IsPinnedBlockSolution C bc G B τ) :
      PomsStep C bc G (integrateBlock G B τ)

/-- Fixed-block-size Algorithm 1 transition (`B.dims = M`). -/
inductive PomsStepOfDims {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) :
    GridState N Tile → GridState N Tile → Prop
  | revertOnInitACFail (G : GridState N Tile) (B : Block N) (hDims : B.dims = M)
      (hFail : IsContradictory (propagate C bc B.pinnedCells
        (initBlockDomain G B (SetupRestriction.trivial B.dims Tile)))) :
      PomsStepOfDims C bc M G (revertBlock G B)
  | erodeOnSolverFail (G : GridState N Tile) (B : Block N) (hDims : B.dims = M)
      (hInitOk : ¬ IsContradictory (propagate C bc B.pinnedCells
        (initBlockDomain G B (SetupRestriction.trivial B.dims Tile))))
      (E : Finset (Cell N)) (hE : E ⊆ GridState.resolvedBoundary G) :
      PomsStepOfDims C bc M G (erodeBoundary G E)
  | integrateSuccess (G : GridState N Tile) (B : Block N) (hDims : B.dims = M)
      (τ : Cell B.dims → Tile)
      (hInitOk : ¬ IsContradictory (propagate C bc B.pinnedCells
        (initBlockDomain G B (SetupRestriction.trivial B.dims Tile))))
      (hSol : IsPinnedBlockSolution C bc G B τ) :
      PomsStepOfDims C bc M G (integrateBlock G B τ)

/-- Every fixed-block-size POMS step is a POMS step. -/
theorem PomsStepOfDims.toPomsStep {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {M : GridDims}
    {G G' : GridState N Tile} (h : PomsStepOfDims C bc M G G') : PomsStep C bc G G' := by
  cases h with
  | revertOnInitACFail B _ hFail => exact PomsStep.revertOnInitACFail G B hFail
  | erodeOnSolverFail B _ hInitOk E hE => exact PomsStep.erodeOnSolverFail G B hInitOk E hE
  | integrateSuccess B _ τ hInitOk hSol => exact PomsStep.integrateSuccess G B τ hInitOk hSol

/-- **Algorithm 1 Loop Invariant**: every step of POMS preserves pairwise local consistency of
resolved cells (`main.tex:531-533`). -/
theorem pomsStep_preserves_locallyConsistent {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    {G G' : GridState N Tile} (hLoc : G.IsLocallyConsistent C bc)
    (hstep : PomsStep C bc G G') :
    G'.IsLocallyConsistent C bc := by
  cases hstep with
  | revertOnInitACFail B _ => exact isLocallyConsistent_clear hLoc B.cellSet
  | erodeOnSolverFail B _ E _ => exact isLocallyConsistent_clear hLoc E
  | integrateSuccess B τ _ hSol => exact isLocallyConsistent_integrateBlock hbc hLoc hSol

private theorem pomsRun_preserves_locallyConsistent {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    {G₀ G : GridState N Tile} (hLoc₀ : G₀.IsLocallyConsistent C bc)
    (hRun : Relation.ReflTransGen (PomsStep C bc) G₀ G) :
    G.IsLocallyConsistent C bc := by
  induction hRun with
  | refl => exact hLoc₀
  | tail _ hstep ih => exact pomsStep_preserves_locallyConsistent hbc ih hstep

/-- **Partial correctness (Soundness) of Algorithm 1 (POMS)** (`alg:POMS`, `main.tex:478-504`):
starting from the fully indeterminate grid, any terminating fully resolved grid produced by POMS
encodes a valid CBTG realization. -/
theorem poms_soundness {N : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    {G : GridState N Tile}
    (hRun : Relation.ReflTransGen (PomsStep C bc) (GridState.indeterminate N Tile) G)
    (hFull : G.IsFullyResolved) :
    ∃ σ : Cell N → Tile, IsValidRealization C bc σ ∧ G = GridState.ofRealization σ := by
  have hLoc := pomsRun_preserves_locallyConsistent hbc
    (GridState.isLocallyConsistent_indeterminate C bc) hRun
  exact GridState.exists_validRealization_of_fullyResolved hFull hLoc

/-! ### Erosion completeness, contradiction resilience, and POMS ergodicity (Table 1) -/

private theorem card_resolvedCells_clear_lt {N : GridDims} {Tile : Type*}
    {G : GridState N Tile} {S : Finset (Cell N)} {c : Cell N}
    (hcS : c ∈ S) (hcRes : c ∈ GridState.resolvedCells G) :
    (GridState.resolvedCells (fun x ↦ if x ∈ S then none else G x)).card <
      (GridState.resolvedCells G).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · rw [GridState.mem_resolvedCells_iff] at hx ⊢
    by_cases hxs : x ∈ S
    · rw [ite_eq_left hxs] at hx; simp at hx
    · rw [ite_eq_right hxs] at hx; exact hx
  · have hmem : c ∈ GridState.resolvedCells (fun x ↦ if x ∈ S then none else G x) :=
      heq.symm ▸ hcRes
    rw [GridState.mem_resolvedCells_iff, ite_eq_left hcS] at hmem
    simp at hmem

/-- **Contradiction resilience / Erosion completeness of POMS** (`main.tex:493-496, 557-568`):
from ANY not-fully-resolved grid state `G₀` (even an inconsistent or dead-end partial state),
POMS with block dimensions `M` (covering all cells) can revert/erode back to the fully
indeterminate state in finitely many steps. -/
theorem poms_reaches_indeterminate {N M : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    (hM : M.IsPositive) (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz)
    (hCx : 3 ≤ M.nx ∨ M.nx = N.nx) (hCy : 3 ≤ M.ny ∨ M.ny = N.ny) (hCz : 3 ≤ M.nz ∨ M.nz = N.nz)
    {G₀ : GridState N Tile} (hNotFull : ¬ G₀.IsFullyResolved) :
    Relation.ReflTransGen (PomsStepOfDims C bc M) G₀ (GridState.indeterminate N Tile) := by
  suffices h : ∀ k : ℕ, ∀ G : GridState N Tile,
      ¬ G.IsFullyResolved → (GridState.resolvedCells G).card ≤ k →
      Relation.ReflTransGen (PomsStepOfDims C bc M) G (GridState.indeterminate N Tile) by
    exact h _ G₀ hNotFull le_rfl
  intro k
  induction k with
  | zero =>
      intro G _ h0
      have hEq : G = GridState.indeterminate N Tile := by
        funext c
        by_contra hne
        have hmem : c ∈ GridState.resolvedCells G :=
          (GridState.mem_resolvedCells_iff G c).mpr (Option.isSome_iff_ne_none.mpr hne)
        have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
        omega
      rw [hEq]
  | succ k ih =>
      intro G hNF hle
      by_cases hEmpty : (GridState.resolvedCells G).Nonempty
      · obtain ⟨c, hcBnd⟩ := GridState.resolvedBoundary_nonempty hEmpty hNF
        have hcRes : c ∈ GridState.resolvedCells G :=
          GridState.resolvedBoundary_subset_resolvedCells G hcBnd
        obtain ⟨B, u, hDims, hEmb, _⟩ :=
          exists_block_freeCell_covering hM hMx hMy hMz hCx hCy hCz c
        have hcB : c ∈ B.cellSet := (B.mem_cellSet_iff c).mpr ⟨u, hEmb⟩
        by_cases hFail : IsContradictory (propagate C bc B.pinnedCells
            (initBlockDomain G B (SetupRestriction.trivial B.dims Tile)))
        · have hstep : PomsStepOfDims C bc M G (revertBlock G B) :=
            PomsStepOfDims.revertOnInitACFail G B hDims hFail
          have hNF' : ¬ (revertBlock G B).IsFullyResolved := by
            intro hF
            have := (GridState.isFullyResolved_iff.mp hF) c
            unfold revertBlock at this
            rw [ite_eq_left hcB] at this
            simp at this
          have hlt : (GridState.resolvedCells (revertBlock G B)).card <
              (GridState.resolvedCells G).card :=
            card_resolvedCells_clear_lt hcB hcRes
          exact Relation.ReflTransGen.head hstep (ih (revertBlock G B) hNF' (by omega))
        · have hstep : PomsStepOfDims C bc M G (erodeBoundary G (GridState.resolvedBoundary G)) :=
            PomsStepOfDims.erodeOnSolverFail G B hDims hFail _ Finset.Subset.rfl
          have hNF' : ¬ (erodeBoundary G (GridState.resolvedBoundary G)).IsFullyResolved := by
            intro hF
            have := (GridState.isFullyResolved_iff.mp hF) c
            unfold erodeBoundary at this
            rw [ite_eq_left hcBnd] at this
            simp at this
          have hlt : (GridState.resolvedCells
              (erodeBoundary G (GridState.resolvedBoundary G))).card <
              (GridState.resolvedCells G).card :=
            card_resolvedCells_clear_lt hcBnd hcRes
          exact Relation.ReflTransGen.head hstep
            (ih (erodeBoundary G (GridState.resolvedBoundary G)) hNF' (by omega))
      · have hEq : G = GridState.indeterminate N Tile := by
          funext c
          by_contra hne
          have hmem : c ∈ GridState.resolvedCells G :=
            (GridState.mem_resolvedCells_iff G c).mpr (Option.isSome_iff_ne_none.mpr hne)
          exact hEmpty ⟨c, hmem⟩
        rw [hEq]

/-- **POMS ergodicity from the indeterminate initial state** (Table 1, `main.tex:362, 373-376`):
for any valid CBTG realization `σ` and any covering block dimensions `M` (`3 ≤ M_a ∨ M_a = N_a`),
starting from `GridState.indeterminate`, POMS reaches `GridState.ofRealization σ` in finitely
many steps. -/
theorem poms_ergodic_from_indeterminate {N M : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    (hM : M.IsPositive) (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz)
    (hCx : 3 ≤ M.nx ∨ M.nx = N.nx) (hCy : 3 ≤ M.ny ∨ M.ny = N.ny) (hCz : 3 ≤ M.nz ∨ M.nz = N.nz)
    {σ : Cell N → Tile} (hVal : IsValidRealization C bc σ) :
    Relation.ReflTransGen (PomsStepOfDims C bc M)
      (GridState.indeterminate N Tile) (GridState.ofRealization σ) := by
  suffices h : ∀ k : ℕ, ∀ G : GridState N Tile,
      (∀ c t, G c = some t → σ c = t) →
      (Finset.univ \ GridState.resolvedCells G).card ≤ k →
      Relation.ReflTransGen (PomsStepOfDims C bc M) G (GridState.ofRealization σ) by
    exact h _ (GridState.indeterminate N Tile)
      (fun c _ h ↦ by rw [GridState.indeterminate_eq_none] at h; cases h)
      le_rfl
  intro k
  induction k with
  | zero =>
      intro G hAgree h0
      have hEq : G = GridState.ofRealization σ := by
        funext c
        cases hGc : G c with
        | some t =>
            rw [GridState.ofRealization_eq_some, hAgree c t hGc]
        | none =>
            exfalso
            have hmem : c ∈ Finset.univ \ GridState.resolvedCells G := by
              rw [Finset.mem_sdiff, GridState.mem_resolvedCells_iff]
              exact ⟨Finset.mem_univ c, by simp [hGc]⟩
            have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
            omega
      rw [hEq]
  | succ k ih =>
      intro G hAgree hle
      by_cases hUnres : (Finset.univ \ GridState.resolvedCells G).Nonempty
      · obtain ⟨c, hcU⟩ := hUnres
        obtain ⟨B, u, hDims, hEmb, huFree⟩ :=
          exists_block_freeCell_covering hM hMx hMy hMz hCx hCy hCz c
        let τ : Cell B.dims → Tile := fun v ↦ σ (B.embed v)
        have hInitOk := not_isContradictory_initBlock_of_realization hbc hVal hAgree B
        have hSol := isPinnedBlockSolution_restrict hbc hVal hAgree B
        have hstep : PomsStepOfDims C bc M G (integrateBlock G B τ) :=
          PomsStepOfDims.integrateSuccess G B hDims τ hInitOk hSol
        have hAgree' : ∀ x t, integrateBlock G B τ x = some t → σ x = t := by
          intro x t hx
          by_cases hfx : ∃ v : Cell B.dims, v ∈ B.freeCells ∧ B.embed v = x
          · obtain ⟨v, hv, rfl⟩ := hfx
            rw [integrateBlock_apply_free G B τ hv] at hx
            exact Option.some.inj hx
          · push Not at hfx
            rw [integrateBlock_apply_not_free G B τ hfx] at hx
            exact hAgree x t hx
        have hlt : (Finset.univ \ GridState.resolvedCells (integrateBlock G B τ)).card <
            (Finset.univ \ GridState.resolvedCells G).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_sdiff, GridState.mem_resolvedCells_iff] at hx ⊢
            refine ⟨Finset.mem_univ x, fun hres ↦ hx.2 ?_⟩
            by_cases hfx : ∃ v : Cell B.dims, v ∈ B.freeCells ∧ B.embed v = x
            · obtain ⟨v, hv, rfl⟩ := hfx
              rw [integrateBlock_apply_free G B τ hv]; rfl
            · push Not at hfx
              rw [integrateBlock_apply_not_free G B τ hfx]; exact hres
          · have hmem : c ∈ Finset.univ \ GridState.resolvedCells (integrateBlock G B τ) :=
              heq.symm ▸ hcU
            rw [Finset.mem_sdiff, GridState.mem_resolvedCells_iff] at hmem
            have hcres : (integrateBlock G B τ c).isSome = true := by
              rw [← hEmb, integrateBlock_apply_free G B τ huFree]; rfl
            exact hmem.2 hcres
        exact Relation.ReflTransGen.head hstep (ih (integrateBlock G B τ) hAgree' (by omega))
      · have hEq : G = GridState.ofRealization σ := by
          funext c
          cases hGc : G c with
          | some t => rw [GridState.ofRealization_eq_some, hAgree c t hGc]
          | none =>
              exfalso
              exact hUnres ⟨c, by
                rw [Finset.mem_sdiff, GridState.mem_resolvedCells_iff]
                exact ⟨Finset.mem_univ c, by simp [hGc]⟩⟩
        rw [hEq]

/-- **Full POMS ergodicity and contradiction resilience** (Table 1, `main.tex:359, 362, 370-376`):
from ANY not-fully-resolved grid state `G₀` (including dead-end partial assignments), POMS with
covering block dimensions `M` can reach ANY valid CBTG realization `σ`. -/
theorem poms_ergodic {N M : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    (hM : M.IsPositive) (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz)
    (hCx : 3 ≤ M.nx ∨ M.nx = N.nx) (hCy : 3 ≤ M.ny ∨ M.ny = N.ny) (hCz : 3 ≤ M.nz ∨ M.nz = N.nz)
    {G₀ : GridState N Tile} (hNotFull : ¬ G₀.IsFullyResolved)
    {σ : Cell N → Tile} (hVal : IsValidRealization C bc σ) :
    Relation.ReflTransGen (PomsStepOfDims C bc M) G₀ (GridState.ofRealization σ) :=
  (poms_reaches_indeterminate hM hMx hMy hMz hCx hCy hCz hNotFull).trans
    (poms_ergodic_from_indeterminate hbc hM hMx hMy hMz hCx hCy hCz hVal)

/-! ### Stochastic `PMF` kernel for Algorithm 1 (`Cslib.Probability.PMF`) -/

/-- All valid blocks of fixed dimensions `M` fitting inside grid `N`. -/
def blocksOfDims (N M : GridDims) (hM : M.IsPositive)
    (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz) : Finset (Block N) :=
  let coords :
      Finset (Fin (N.nx - M.nx + 1) × Fin (N.ny - M.ny + 1) × Fin (N.nz - M.nz + 1)) :=
    Finset.univ
  coords.image fun p ↦ ⟨p.1.val, p.2.1.val, p.2.2.val, M, hM,
    by have := p.1.isLt; omega, by have := p.2.1.isLt; omega, by have := p.2.2.isLt; omega⟩

/-- Membership in `blocksOfDims` characterizes blocks of dimensions `M`. -/
theorem mem_blocksOfDims_iff {N M : GridDims} (hM : M.IsPositive)
    (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz) (B : Block N) :
    B ∈ blocksOfDims N M hM hMx hMy hMz ↔ B.dims = M := by
  unfold blocksOfDims
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, _, rfl⟩; rfl
  · intro hDims
    have hbx := B.boundX; have hby := B.boundY; have hbz := B.boundZ
    rw [hDims] at hbx hby hbz
    refine ⟨(⟨B.ox, by omega⟩, ⟨B.oy, by omega⟩, ⟨B.oz, by omega⟩), Finset.mem_univ _, ?_⟩
    cases B
    simp only at hDims
    subst hDims
    rfl

/-- `blocksOfDims` is nonempty whenever `M` fits inside `N`. -/
theorem blocksOfDims_nonempty {N M : GridDims} (hM : M.IsPositive)
    (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz) :
    (blocksOfDims N M hM hMx hMy hMz).Nonempty := by
  refine ⟨⟨0, 0, 0, M, hM, by omega, by omega, by omega⟩, ?_⟩
  exact (mem_blocksOfDims_iff hM hMx hMy hMz _).mpr rfl

/-- Uniform Block Choice Scheduler (`main.tex:859-860`) choosing uniformly among all blocks of
dimensions `M` inside `N` via `Cslib.Probability.PMF.uniformOfFinset`. -/
noncomputable def uniformBlockScheduler (N M : GridDims) (hM : M.IsPositive)
    (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz) : PMF (Block N) :=
  Cslib.Probability.PMF.uniformOfFinset (blocksOfDims N M hM hMx hMy hMz)
    (blocksOfDims_nonempty hM hMx hMy hMz)

/-- Uniform Erosion Choice Scheduler choosing uniformly among all subsets of `resolvedBoundary G`
via `Cslib.Probability.PMF.uniformOfFinset` (every boundary cell independently eroded with
probability `1/2`, assigning positive mass to every subset including the full boundary). -/
noncomputable def uniformErosionScheduler {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) : PMF (Finset (Cell N)) :=
  Cslib.Probability.PMF.uniformOfFinset (GridState.resolvedBoundary G).powerset
    (show (GridState.resolvedBoundary G).powerset.Nonempty from
      ⟨∅, Finset.empty_mem_powerset _⟩)

/-- One stochastic step of Algorithm 1 (`alg:POMS`, `main.tex:478-504`) as a `PMF` Markov kernel. -/
noncomputable def pomsStepPMF {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile)
    (bcs : GridState N Tile → PMF (Block N))
    (ecs : GridState N Tile → PMF (Finset (Cell N)))
    (solver : GridState N Tile → (B : Block N) → PMF (Option (Cell B.dims → Tile)))
    (G : GridState N Tile) : PMF (GridState N Tile) :=
  (bcs G).bind fun B ↦
    let initS := propagate C bc B.pinnedCells
      (initBlockDomain G B (SetupRestriction.trivial B.dims Tile))
    if IsContradictory initS then
      PMF.pure (revertBlock G B)
    else
      (solver G B).bind fun res ↦
        match res with
        | none => (ecs G).map (erodeBoundary G)
        | some τ => PMF.pure (integrateBlock G B τ)

/-- `k`-step iterated stochastic transition distribution of Algorithm 1 (`alg:POMS`). -/
noncomputable def pomsIterPMF {N : GridDims} {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile)
    (bcs : GridState N Tile → PMF (Block N))
    (ecs : GridState N Tile → PMF (Finset (Cell N)))
    (solver : GridState N Tile → (B : Block N) → PMF (Option (Cell B.dims → Tile))) :
    ℕ → GridState N Tile → PMF (GridState N Tile)
  | 0, G₀ => PMF.pure G₀
  | k + 1, G₀ => (pomsIterPMF C bc bcs ecs solver k G₀).bind (pomsStepPMF C bc bcs ecs solver)

/-- A single `PomsStepOfDims` transition occurs with strictly positive probability in `pomsStepPMF`
whenever `bcs`, `ecs`, and `solver` assign positive support to all valid blocks, erosion subsets,
solver failure, and valid pinned block solutions. -/
theorem pomsStepPMF_mem_support_of_step {N M : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {bcs : GridState N Tile → PMF (Block N)}
    {ecs : GridState N Tile → PMF (Finset (Cell N))}
    {solver : GridState N Tile → (B : Block N) → PMF (Option (Cell B.dims → Tile))}
    (hbcs : ∀ G (B : Block N), B.dims = M → B ∈ (bcs G).support)
    (hecs : ∀ G (E : Finset (Cell N)), E ⊆ GridState.resolvedBoundary G → E ∈ (ecs G).support)
    (hsolNone : ∀ G B, none ∈ (solver G B).support)
    (hsolSome : ∀ G B τ, IsPinnedBlockSolution C bc G B τ → some τ ∈ (solver G B).support)
    {G G' : GridState N Tile} (hstep : PomsStepOfDims C bc M G G') :
    G' ∈ (pomsStepPMF C bc bcs ecs solver G).support := by
  unfold pomsStepPMF
  rw [PMF.mem_support_bind_iff]
  cases hstep with
  | revertOnInitACFail B hDims hFail =>
      refine ⟨B, hbcs G B hDims, ?_⟩
      dsimp only
      rw [ite_eq_left hFail, PMF.support_pure, Set.mem_singleton_iff]
  | erodeOnSolverFail B hDims hInitOk E hE =>
      refine ⟨B, hbcs G B hDims, ?_⟩
      dsimp only
      rw [ite_eq_right hInitOk, PMF.mem_support_bind_iff]
      refine ⟨none, hsolNone G B, ?_⟩
      rw [PMF.mem_support_map_iff]
      exact ⟨E, hecs G E hE, rfl⟩
  | integrateSuccess B hDims τ hInitOk hSol =>
      refine ⟨B, hbcs G B hDims, ?_⟩
      dsimp only
      rw [ite_eq_right hInitOk, PMF.mem_support_bind_iff]
      refine ⟨some τ, hsolSome G B τ hSol, ?_⟩
      rw [PMF.support_pure, Set.mem_singleton_iff]

/-- **Stochastic `PMF` Ergodicity of Algorithm 1 (POMS)** (Table 1, `main.tex:362, 373-376`):
under positive-support schedulers (`bcs`, `ecs`) and stochastic block solver `solver`, starting
from ANY not-fully-resolved grid state `G₀`, every valid CBTG realization `σ` is reached in some
finite number of steps `k` with strictly positive probability. -/
theorem poms_pmf_ergodic {N M : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    (hM : M.IsPositive) (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz)
    (hCx : 3 ≤ M.nx ∨ M.nx = N.nx) (hCy : 3 ≤ M.ny ∨ M.ny = N.ny) (hCz : 3 ≤ M.nz ∨ M.nz = N.nz)
    {bcs : GridState N Tile → PMF (Block N)}
    {ecs : GridState N Tile → PMF (Finset (Cell N))}
    {solver : GridState N Tile → (B : Block N) → PMF (Option (Cell B.dims → Tile))}
    (hbcs : ∀ G (B : Block N), B.dims = M → B ∈ (bcs G).support)
    (hecs : ∀ G (E : Finset (Cell N)), E ⊆ GridState.resolvedBoundary G → E ∈ (ecs G).support)
    (hsolNone : ∀ G B, none ∈ (solver G B).support)
    (hsolSome : ∀ G B τ, IsPinnedBlockSolution C bc G B τ → some τ ∈ (solver G B).support)
    {G₀ : GridState N Tile} (hNotFull : ¬ G₀.IsFullyResolved)
    {σ : Cell N → Tile} (hVal : IsValidRealization C bc σ) :
    ∃ k : ℕ, 0 < pomsIterPMF C bc bcs ecs solver k G₀ (GridState.ofRealization σ) := by
  have hReach := poms_ergodic hbc hM hMx hMy hMz hCx hCy hCz hNotFull hVal
  suffices h : ∀ G₁ : GridState N Tile,
      Relation.ReflTransGen (PomsStepOfDims C bc M) G₀ G₁ →
      ∃ k : ℕ, G₁ ∈ (pomsIterPMF C bc bcs ecs solver k G₀).support by
    obtain ⟨k, hk⟩ := h (GridState.ofRealization σ) hReach
    exact ⟨k, pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hk)⟩
  intro G₁ hPath
  induction hPath with
  | refl =>
      exact ⟨0, by simp [pomsIterPMF]⟩
  | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      simp only [pomsIterPMF, PMF.mem_support_bind_iff]
      exact ⟨_, hk, pomsStepPMF_mem_support_of_step hbcs hecs hsolNone hsolSome hstep⟩

/-- The uniform schedulers `uniformBlockScheduler` and `uniformErosionScheduler` satisfy the
positive-support hypotheses of `poms_pmf_ergodic`. -/
theorem uniformSchedulers_support_witness {N M : GridDims} {Tile : Type*}
    (hM : M.IsPositive) (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz) :
    (∀ B : Block N, B.dims = M →
      B ∈ (uniformBlockScheduler N M hM hMx hMy hMz).support) ∧
    (∀ (G : GridState N Tile) (E : Finset (Cell N)),
      E ⊆ GridState.resolvedBoundary G → E ∈ (uniformErosionScheduler G).support) := by
  refine ⟨fun B hDims ↦ ?_, fun G E hE ↦ ?_⟩
  · unfold uniformBlockScheduler
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
    exact (mem_blocksOfDims_iff hM hMx hMy hMz B).mpr hDims
  · unfold uniformErosionScheduler
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
    exact Finset.mem_powerset.mpr hE

/-! ### Modify in Blocks Model Synthesis (MMS) and Table 1 separations -/

/-- One step of Merrell's Modify in Blocks Model Synthesis (`main.tex:248-258`, Table 1):
given a block `B` of dimensions `M`, either block resolution fails and `G` is left unchanged, or
a valid pinned block solution `τ` is integrated into `G`. -/
inductive MmsStepOfDims {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) :
    GridState N Tile → GridState N Tile → Prop
  | /-- Failed block attempt leaves `G` unaltered (`main.tex:256`). -/
    discardOnFail (G : GridState N Tile) :
      MmsStepOfDims C bc M G G
  | /-- Successful pinned block resolution integrates `τ` into `G` (`main.tex:255`). -/
    integrateBlock (G : GridState N Tile) (B : Block N) (hDims : B.dims = M)
      (τ : Cell B.dims → Tile) (hSol : IsPinnedBlockSolution C bc G B τ) :
      MmsStepOfDims C bc M G (integrateBlock G B τ)

/-- **MMS is block-step consistent** (Table 1, `main.tex:258, 360, 371`): starting from any valid
fully resolved grid, every MMS step produces a fully resolved, globally arc-consistent grid. -/
theorem mms_blockStepConsistent {N M : GridDims} {Tile : Type*} [Fintype Tile]
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} (hbc : bc ≠ .wrap)
    {σ₀ : Cell N → Tile} (hVal₀ : IsValidRealization C bc σ₀)
    {G : GridState N Tile}
    (hRun : Relation.ReflTransGen (MmsStepOfDims C bc M) (GridState.ofRealization σ₀) G) :
    G.IsFullyResolved ∧ G.IsLocallyConsistent C bc ∧ IsArcConsistent C bc G.toDomainState := by
  have hInv : G.IsFullyResolved ∧ G.IsLocallyConsistent C bc := by
    induction hRun with
    | refl =>
        exact ⟨GridState.isFullyResolved_ofRealization σ₀,
          GridState.isLocallyConsistent_ofRealization hVal₀⟩
    | @tail G₁ _ _ hstep ih =>
        cases hstep with
        | discardOnFail => exact ih
        | integrateBlock B _ τ hSol =>
            refine ⟨GridState.isFullyResolved_iff.mpr fun c ↦ ?_,
              isLocallyConsistent_integrateBlock hbc ih.2 hSol⟩
            by_cases hfc : ∃ u : Cell B.dims, u ∈ B.freeCells ∧ B.embed u = c
            · obtain ⟨u, hu, rfl⟩ := hfc
              rw [integrateBlock_apply_free G₁ B τ hu]; rfl
            · push Not at hfc
              rw [integrateBlock_apply_not_free G₁ B τ hfc]
              exact (GridState.isFullyResolved_iff.mp ih.1) c
  refine ⟨hInv.1, hInv.2, ?_⟩
  obtain ⟨σ, hVal, hEq⟩ := GridState.exists_validRealization_of_fullyResolved hInv.1 hInv.2
  have hDom : G.toDomainState = singletonState σ := by
    rw [hEq, GridState.toDomainState_ofRealization]
  rw [hDom]
  exact isArcConsistent_of_isResolved (isResolved_singletonState hVal)

/-- Equality tile constraint on `Fin 2`: adjacent cells must carry the same tile (`0` or `1`). -/
def eqTileConstraint : TileConstraint (Fin 2) where
  allowed _ t₁ t₂ := decide (t₁ = t₂)
  symm _ t₁ t₂ := by
    simp only [eq_comm]

/-- Semantic characterization of `eqTileConstraint.allowed`. -/
theorem eqTileConstraint_allowed_iff (d : Dir) (t₁ t₂ : Fin 2) :
    eqTileConstraint.allowed d t₁ t₂ = true ↔ t₁ = t₂ := by
  simp [eqTileConstraint]

/-- Both constant assignments `fun _ ↦ 0` and `fun _ ↦ 1` are valid realizations of
`eqTileConstraint`. -/
theorem eqTileConstraint_const_valid (N : GridDims) (t : Fin 2) :
    IsValidRealization eqTileConstraint BoundaryCond.free (fun _ : Cell N ↦ t) := by
  rw [isValidRealization_free_iff]
  intro _ _ _ _
  simp [eqTileConstraint]

/-- **Non-degenerate infallibility witness (`main.tex:400-405`)**: on every grid `N`, the 2-tile
`eqTileConstraint` model is infallible (`IsInfallible`), so greedy one-shot WFC always resolves
without backtracking (`infallible_wfc_reaches_resolved`). -/
theorem eqTile_isInfallible (N : GridDims) :
    IsInfallible eqTileConstraint BoundaryCond.free N := by
  have hAlongNat : ∀ {k : ℕ} (P : Fin k → Prop),
      (∀ i j : Fin k, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → P i → P j) →
      ∀ a b : Fin k, P a → P b := by
    intro k P hAdj a b ha
    have hwalk : ∀ d : ℕ, ∀ x : Fin k,
        (if x.val ≤ b.val then b.val - x.val else x.val - b.val) = d → P x → P b := by
      intro d
      induction d with
      | zero =>
          intro x h0 hx
          have heq : x = b := Fin.ext (by split_ifs at h0 <;> omega)
          exact heq ▸ hx
      | succ d ih =>
          intro x hd hx
          by_cases hle : x.val ≤ b.val
          · rw [ite_eq_left hle] at hd
            let x' : Fin k := ⟨x.val + 1, by have := b.isLt; omega⟩
            have hx' : P x' := hAdj x x' (Or.inl rfl) hx
            refine ih x' ?_ hx'
            have hle' : x'.val ≤ b.val := by change x.val + 1 ≤ b.val; omega
            rw [ite_eq_left hle']
            change b.val - (x.val + 1) = d
            omega
          · rw [ite_eq_right hle] at hd
            let x' : Fin k := ⟨x.val - 1, by have := x.isLt; omega⟩
            have hx' : P x' := hAdj x x' (Or.inr (by change x.val - 1 + 1 = x.val; omega)) hx
            by_cases hxy : x'.val ≤ b.val
            · have hxy' : x.val - 1 ≤ b.val := hxy
              have heq : x' = b := Fin.ext (show x.val - 1 = b.val by omega)
              exact heq ▸ hx'
            · refine ih x' ?_ hx'
              rw [ite_eq_right hxy]
              change (x.val - 1) - b.val = d
              omega
    exact hwalk _ a rfl ha
  have hMemAll : ∀ {S : DomainState N (Fin 2)} {c₀ : Cell N} {t : Fin 2},
      IsArcConsistent eqTileConstraint BoundaryCond.free S → t ∈ S c₀ →
      ∀ c : Cell N, t ∈ S c := by
    intro S c₀ t hAC ht₀
    have hAC' := isArcConsistent_iff.mp hAC
    have hStep : ∀ {u v : Cell N} {d : Dir}, N.neighbor u d = some v → t ∈ S u → t ∈ S v := by
      intro u v d hnb hu
      have hsup := hAC' u t hu d
      rw [hasSupportFrom_free_iff, hnb] at hsup
      rcases hsup with ⟨t', ht', hall⟩
      have heq : t = t' := by simpa [eqTileConstraint] using hall
      exact heq ▸ ht'
    intro ⟨x, y, z⟩
    rcases c₀ with ⟨x₀, y₀, z₀⟩
    have h1 : t ∈ S (x, y₀, z₀) :=
      hAlongNat (fun a : Fin N.nx ↦ t ∈ S (a, y₀, z₀)) (fun i j hij ↦ by
        rcases hij with hinc | hdec
        · refine hStep (d := .posX) ?_
          rw [GridDims.neighbor_posX, dite_eq_left (hinc ▸ j.isLt)]
          congr 1; exact Prod.ext (Fin.ext hinc) (Prod.ext rfl rfl)
        · refine hStep (d := .negX) ?_
          rw [GridDims.neighbor_negX, dite_eq_left (by omega : 0 < i.val)]
          congr 1; exact Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) (Prod.ext rfl rfl))
        x₀ x ht₀
    have h2 : t ∈ S (x, y, z₀) :=
      hAlongNat (fun b : Fin N.ny ↦ t ∈ S (x, b, z₀)) (fun i j hij ↦ by
        rcases hij with hinc | hdec
        · refine hStep (d := .posY) ?_
          rw [GridDims.neighbor_posY, dite_eq_left (hinc ▸ j.isLt)]
          congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext hinc) rfl)
        · refine hStep (d := .negY) ?_
          rw [GridDims.neighbor_negY, dite_eq_left (by omega : 0 < i.val)]
          congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) rfl))
        y₀ y h1
    exact hAlongNat (fun g : Fin N.nz ↦ t ∈ S (x, y, g)) (fun i j hij ↦ by
      rcases hij with hinc | hdec
      · refine hStep (d := .posZ) ?_
        rw [GridDims.neighbor_posZ, dite_eq_left (hinc ▸ j.isLt)]
        congr 1; exact Prod.ext rfl (Prod.ext rfl (Fin.ext hinc))
      · refine hStep (d := .negZ) ?_
        rw [GridDims.neighbor_negZ, dite_eq_left (by omega : 0 < i.val)]
        congr 1; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (show i.val - 1 = j.val by omega))))
      z₀ z h2
  have hInv : ∀ S : DomainState N (Fin 2),
      Relation.ReflTransGen (WfcStep eqTileConstraint BoundaryCond.free)
        (propagate eqTileConstraint BoundaryCond.free ∅ (indeterminateState N (Fin 2))) S →
      IsArcConsistent eqTileConstraint BoundaryCond.free S ∧
      ∃ t : Fin 2, RealizationCompatible S (fun _ ↦ t) := by
    intro S hRun
    induction hRun with
    | refl =>
        exact ⟨propagate_isArcConsistent _ _ _, 0,
          propagate_sound (eqTileConstraint_const_valid N 0)
            (realizationCompatible_iff.mpr fun _ ↦ Finset.mem_univ _)⟩
    | @tail S₁ S₂ _ hstep ih =>
        rcases wfcStep_iff.mp hstep with ⟨_, c, t, htMem, _, rfl⟩
        refine ⟨propagate_isArcConsistent _ _ _, t,
          propagate_sound (eqTileConstraint_const_valid N t)
            (realizationCompatible_iff.mpr fun x ↦ ?_)⟩
        by_cases hx : x = c
        · subst hx; rw [resolveCell_self]; exact Finset.mem_singleton_self t
        · rw [resolveCell_of_ne _ _ _ hx]; exact hMemAll ih.1 htMem x
  rw [isInfallible_iff]
  intro S hRun hContra
  obtain ⟨_, t, hComp⟩ := hInv S hRun
  obtain ⟨c, hc⟩ := isContradictory_iff.mp hContra
  have hmem := (realizationCompatible_iff.mp hComp) c
  rw [hc] at hmem
  exact Finset.notMem_empty _ hmem

private theorem eqTile_mms_step_constZero
    {G : GridState ⟨4, 3, 1⟩ (Fin 2)}
    (hstep : MmsStepOfDims eqTileConstraint BoundaryCond.free ⟨3, 3, 1⟩
      (GridState.ofRealization (fun _ ↦ (0 : Fin 2))) G) :
    G = GridState.ofRealization (fun _ ↦ (0 : Fin 2)) := by
  cases hstep with
  | discardOnFail => rfl
  | integrateBlock B hDims τ hSol =>
      rcases B with ⟨ox, oy, oz, dims, pos, bx, by_, bz⟩
      dsimp only at hDims
      subst hDims
      let B : Block ⟨4, 3, 1⟩ := ⟨ox, oy, oz, ⟨3, 3, 1⟩, pos, bx, by_, bz⟩
      change IsPinnedBlockSolution eqTileConstraint BoundaryCond.free
        (GridState.ofRealization (fun _ ↦ (0 : Fin 2))) B τ at hSol
      obtain ⟨hPin, hFree⟩ := isPinnedBlockSolution_iff.mp hSol
      have hox : ox = 0 ∨ ox = 1 := by dsimp only at bx; omega
      have hoy : oy = 0 := by dsimp only at by_; omega
      have hoz : oz = 0 := by dsimp only at bz; omega
      subst hoy; subst hoz
      have hEqStep : ∀ u v : Cell ⟨3, 3, 1⟩, ∀ d : Dir,
          u ∈ B.freeCells → (⟨3, 3, 1⟩ : GridDims).neighbor u d = some v → τ u = τ v := by
        intro u v d hu hnb
        have hall := hFree u hu d v hnb
        simpa [eqTileConstraint] using hall
      have hτ0 : ∀ u : Cell ⟨3, 3, 1⟩, τ u = 0 := by
        intro ⟨x, y, z⟩
        rcases hox with rfl | rfl
        · -- `ox = 0`: face `x = 2` is pinned to `0`, and `x = 0, 1` are free.
          let u2 : Cell ⟨3, 3, 1⟩ := (⟨2, by decide⟩, y, z)
          have hu2pin : u2 ∈ B.pinnedCells := by
            rw [Block.mem_pinnedCells_iff, Block.isInteriorBoundary_iff_coords]
            exact Or.inl ⟨rfl, by dsimp only [B]; omega⟩
          have hτ2 : τ u2 = 0 := hPin u2 hu2pin 0 rfl
          have hfree_lt2 : ∀ (x' : Fin 3), x'.val < 2 → (x', y, z) ∈ B.freeCells := by
            intro x' hx'
            rw [Block.mem_freeCells_iff, Block.isInteriorBoundary_iff_coords]
            dsimp only [B]
            omega
          have hτ1 : τ (⟨1, (by decide : 1 < 3)⟩, y, z) = 0 :=
            (hEqStep _ u2 .posX (hfree_lt2 ⟨1, by decide⟩ (by decide)) (by
              rw [GridDims.neighbor_posX]; rfl)).trans hτ2
          have hτ0' : τ (⟨0, (by decide : 0 < 3)⟩, y, z) = 0 :=
            (hEqStep _ (⟨1, by decide⟩, y, z) .posX (hfree_lt2 ⟨0, by decide⟩ (by decide)) (by
              rw [GridDims.neighbor_posX]; rfl)).trans hτ1
          rcases x with ⟨xv, hxv⟩
          match xv with
          | 0 => exact hτ0'
          | 1 => exact hτ1
          | 2 => exact hτ2
        · -- `ox = 1`: face `x = 0` is pinned to `0`, and `x = 1, 2` are free.
          let u0 : Cell ⟨3, 3, 1⟩ := (⟨0, by decide⟩, y, z)
          have hu0pin : u0 ∈ B.pinnedCells := by
            rw [Block.mem_pinnedCells_iff, Block.isInteriorBoundary_iff_coords]
            exact Or.inr (Or.inl ⟨rfl, by dsimp only [B]; omega⟩)
          have hτ0' : τ u0 = 0 := hPin u0 hu0pin 0 rfl
          have hfree_pos : ∀ (x' : Fin 3), 0 < x'.val → (x', y, z) ∈ B.freeCells := by
            intro x' hx'
            rw [Block.mem_freeCells_iff, Block.isInteriorBoundary_iff_coords]
            dsimp only [B]
            omega
          have hτ1 : τ (⟨1, (by decide : 1 < 3)⟩, y, z) = 0 :=
            (hEqStep _ u0 .negX (hfree_pos ⟨1, by decide⟩ (by decide)) (by
              rw [GridDims.neighbor_negX]; rfl)).trans hτ0'
          have hτ2 : τ (⟨2, (by decide : 2 < 3)⟩, y, z) = 0 :=
            (hEqStep _ (⟨1, by decide⟩, y, z) .negX (hfree_pos ⟨2, by decide⟩ (by decide)) (by
              rw [GridDims.neighbor_negX]; rfl)).trans hτ1
          rcases x with ⟨xv, hxv⟩
          match xv with
          | 0 => exact hτ0'
          | 1 => exact hτ1
          | 2 => exact hτ2
      funext c
      change integrateBlock (GridState.ofRealization (fun _ ↦ (0 : Fin 2))) B τ c =
        GridState.ofRealization (fun _ ↦ (0 : Fin 2)) c
      by_cases hfc : ∃ u : Cell ⟨3, 3, 1⟩, u ∈ B.freeCells ∧ B.embed u = c
      · obtain ⟨u, hu, rfl⟩ := hfc
        rw [integrateBlock_apply_free _ B τ hu, hτ0 u]; rfl
      · push Not at hfc
        rw [integrateBlock_apply_not_free _ B τ hfc]

/-- **MMS is NOT ergodic, whereas POMS IS ergodic on the exact same grid and block size**
(Table 1, `main.tex:267-269, 362`): on `⟨4, 3, 1⟩` with block size `⟨3, 3, 1⟩` and
`eqTileConstraint`, both constant-`0` and constant-`1` are valid realizations, POMS reaches both
from `indeterminate`, yet MMS starting from constant-`0` can never reach constant-`1`. -/
theorem mms_not_ergodic_vs_poms_ergodic :
    let σ₀ : Cell ⟨4, 3, 1⟩ → Fin 2 := fun _ ↦ 0
    let σ₁ : Cell ⟨4, 3, 1⟩ → Fin 2 := fun _ ↦ 1
    IsValidRealization eqTileConstraint BoundaryCond.free σ₀ ∧
    IsValidRealization eqTileConstraint BoundaryCond.free σ₁ ∧
    ¬ Relation.ReflTransGen (MmsStepOfDims eqTileConstraint BoundaryCond.free ⟨3, 3, 1⟩)
        (GridState.ofRealization σ₀) (GridState.ofRealization σ₁) ∧
    Relation.ReflTransGen (PomsStepOfDims eqTileConstraint BoundaryCond.free ⟨3, 3, 1⟩)
        (GridState.indeterminate ⟨4, 3, 1⟩ (Fin 2)) (GridState.ofRealization σ₀) ∧
    Relation.ReflTransGen (PomsStepOfDims eqTileConstraint BoundaryCond.free ⟨3, 3, 1⟩)
        (GridState.indeterminate ⟨4, 3, 1⟩ (Fin 2)) (GridState.ofRealization σ₁) := by
  dsimp only
  have hfreeNeWrap : (BoundaryCond.free : BoundaryCond (Fin 2)) ≠ BoundaryCond.wrap := by
    intro h; cases h
  have hMpos : ({ nx := 3, ny := 3, nz := 1 } : GridDims).IsPositive :=
    ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
  refine ⟨eqTileConstraint_const_valid _ 0, eqTileConstraint_const_valid _ 1, ?_,
    poms_ergodic_from_indeterminate (N := ⟨4, 3, 1⟩) (M := ⟨3, 3, 1⟩) hfreeNeWrap hMpos
      (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inr rfl) (Or.inr rfl)
      (eqTileConstraint_const_valid ⟨4, 3, 1⟩ 0),
    poms_ergodic_from_indeterminate (N := ⟨4, 3, 1⟩) (M := ⟨3, 3, 1⟩) hfreeNeWrap hMpos
      (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inr rfl) (Or.inr rfl)
      (eqTileConstraint_const_valid ⟨4, 3, 1⟩ 1)⟩
  intro hReach
  have hInv : ∀ G : GridState ⟨4, 3, 1⟩ (Fin 2),
      Relation.ReflTransGen (MmsStepOfDims eqTileConstraint BoundaryCond.free ⟨3, 3, 1⟩)
        (GridState.ofRealization (fun _ ↦ (0 : Fin 2))) G →
      G = GridState.ofRealization (fun _ ↦ (0 : Fin 2)) := by
    intro G hG
    induction hG with
    | refl => rfl
    | tail _ hstep ih =>
        rw [ih] at hstep
        exact eqTile_mms_step_constZero hstep
  have heq := hInv _ hReach
  have h00 := congrFun heq (0, 0, 0)
  rw [GridState.ofRealization_eq_some, GridState.ofRealization_eq_some] at h00
  have h10 : (1 : Fin 2) = 0 := Option.some.inj h00
  exact absurd h10 (by decide)

/-- **POMS is NOT block-step consistent** (Table 1, `main.tex:235-239, 360, 371`): a single valid
POMS block step from `GridState.indeterminate` can leave the global grid's induced domain state
`G₁.toDomainState` **arc inconsistent**. -/
theorem poms_not_blockStepConsistent :
    ∃ G₁ : GridState ⟨4, 1, 1⟩ (Fin 2),
      PomsStepOfDims eqTileConstraint BoundaryCond.free ⟨3, 1, 1⟩
        (GridState.indeterminate ⟨4, 1, 1⟩ (Fin 2)) G₁ ∧
      ¬ IsArcConsistent eqTileConstraint BoundaryCond.free G₁.toDomainState := by
  have hfreeNeWrap : (BoundaryCond.free : BoundaryCond (Fin 2)) ≠ BoundaryCond.wrap := by
    intro h; cases h
  let B : Block ⟨4, 1, 1⟩ :=
    ⟨0, 0, 0, ⟨3, 1, 1⟩, ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩,
      by decide, by decide, by decide⟩
  let τ : Cell B.dims → Fin 2 := fun _ ↦ 0
  let G₀ := GridState.indeterminate ⟨4, 1, 1⟩ (Fin 2)
  have hInitOk : ¬ IsContradictory (propagate eqTileConstraint BoundaryCond.free B.pinnedCells
      (initBlockDomain G₀ B (SetupRestriction.trivial B.dims (Fin 2)))) :=
    not_isContradictory_initBlock_of_realization hfreeNeWrap
      (eqTileConstraint_const_valid ⟨4, 1, 1⟩ 0)
      (fun c _ h ↦ by dsimp only [G₀] at h; rw [GridState.indeterminate_eq_none] at h; cases h) B
  have hSol : IsPinnedBlockSolution eqTileConstraint BoundaryCond.free G₀ B τ :=
    isPinnedBlockSolution_restrict hfreeNeWrap (eqTileConstraint_const_valid ⟨4, 1, 1⟩ 0)
      (fun c _ h ↦ by dsimp only [G₀] at h; rw [GridState.indeterminate_eq_none] at h; cases h) B
  refine ⟨integrateBlock G₀ B τ,
    PomsStepOfDims.integrateSuccess G₀ B rfl τ hInitOk hSol, ?_⟩
  intro hAC
  have hAC' := isArcConsistent_iff.mp hAC
  let u1 : Cell B.dims := (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  let u2 : Cell B.dims := (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  have hu1free : u1 ∈ B.freeCells := by
    rw [Block.mem_freeCells_iff, Block.isInteriorBoundary_iff_coords]
    dsimp only [B, u1]
    omega
  have hu2pin : u2 ∈ B.pinnedCells := by
    rw [Block.mem_pinnedCells_iff, Block.isInteriorBoundary_iff_coords]
    exact Or.inl ⟨rfl, by decide⟩
  have hG1 : integrateBlock G₀ B τ (1, 0, 0) = some 0 :=
    integrateBlock_apply_free G₀ B τ hu1free
  have hG2 : integrateBlock G₀ B τ (2, 0, 0) = none :=
    integrateBlock_apply_pinned G₀ B τ hu2pin
  have h1mem : (1 : Fin 2) ∈ (integrateBlock G₀ B τ).toDomainState (2, 0, 0) := by
    rw [GridState.toDomainState_of_eq_none hG2]
    exact Finset.mem_univ _
  have hsup := hAC' (2, 0, 0) 1 h1mem .negX
  rw [hasSupportFrom_free_iff] at hsup
  have hnb : (⟨4, 1, 1⟩ : GridDims).neighbor (2, 0, 0) .negX = some (1, 0, 0) := rfl
  rw [hnb] at hsup
  rcases hsup with ⟨t', ht', hall⟩
  rw [GridState.toDomainState_of_eq_some hG1, Finset.mem_singleton] at ht'
  subst ht'
  simp [eqTileConstraint] at hall

/-! ### Active propagation memory scaling (`main.tex:99, 596-599`) -/

/-- Active block-level propagation workspace size (number of `(cell, tile)` domain flags maintained
by the block-level solver on a block of dimensions `M` and tile count `D`, `main.tex:99,
596-599`). -/
@[expose] def blockWorkspaceBits (M : GridDims) (D : ℕ) : ℕ :=
  M.volume * D

/-- The active block-level propagation workspace of POMS depends solely on the block dimensions
`M` and tile count `D`, completely independent of the parent grid size `N` (`main.tex:99,
596-599`). -/
theorem blockWorkspaceBits_indep_of_grid {N₁ N₂ M : GridDims} {Tile : Type*} [Fintype Tile]
    (B₁ : Block N₁) (B₂ : Block N₂) (h₁ : B₁.dims = M) (h₂ : B₂.dims = M) :
    Fintype.card (Cell B₁.dims) * Fintype.card Tile =
      Fintype.card (Cell B₂.dims) * Fintype.card Tile ∧
    Fintype.card (Cell B₁.dims) * Fintype.card Tile =
      blockWorkspaceBits M (Fintype.card Tile) := by
  simp only [card_cell, h₁, h₂, blockWorkspaceBits, and_self]

end Papers.arxiv_2501_14786

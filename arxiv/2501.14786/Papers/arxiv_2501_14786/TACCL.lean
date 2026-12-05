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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2501_14786.POMS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tile Arc Consistent Correlation Length (TACCL) and Global Constraints

This module formalizes Section 3.2 Algorithm 2: Tile Arc Consistent Correlation Length (`alg:taccl`,
`main.tex:621-686`) and the correlation-length vs. TACCL phenomena
of Sections 3.2 and 4.4 (`main.tex:673-678, 996-1012`).

## Main definitions

* `Papers.arxiv_2501_14786.GridDims.center`, `tacclBaseState`, `tacclPropagated`,
  `tacclAlteredCells`, `minBBoxExtent`, `tacclBlock`, `HasBoundedTACCL`, `HasUnboundedTACCL`:
  Algorithm 2 (`alg:taccl`).
* `Papers.arxiv_2501_14786.realizableDomain`, `realizableDomainGiven`,
  `semanticallyInfluenced`, `corrLengthBlock`, `HasBoundedCorrLength`, `HasUnboundedCorrLength`,
  `IsInitiallyGloballyConsistent`: exact solution-level correlation length.
* `Papers.arxiv_2501_14786.XorTile`, `xorTileConstraint`, `xorOpenBoundaryState`,
  `xorClosedBoundaryState`: 8-tile parity-conserving tile set with bounded TACCL (`≤ 3`) and
  unbounded long-range boundary correlation.

## Main results

* `tacclBlock_le_corrLengthBlock_of_globallyConsistent`,
  `unboundedCorrLength_of_unboundedTACCL_of_globallyConsistent`: under initial global consistency,
  TACCL lower-bounds semantic correlation length and unbounded TACCL implies unbounded correlation
  length (`main.tex:675`).
* `nonCommuting_unboundedTACCL_uniqueRealization`: sharpness witness showing that without initial
  global consistency, `nonCommutingTileConstraint` has unbounded TACCL (`≥ k` on `k × k`) yet a
  unique valid realization (`const 0`) with zero semantic influence on the realizable tile `0`.
* `xor_hasBoundedTACCL`, `xor_boundary_parity_zero`, `xor_unbounded_boundary_correlation`,
  `xor_arcConsistent_yet_unsatisfiable`: converse separation (`main.tex:675-678, 996-1005`) —
  bounded TACCL (`≤ 3`) does NOT imply bounded correlation length or global consistency.
-/

public section

namespace Papers.arxiv_2501_14786

/-! ### Algorithm 2: Tile Arc Consistent Correlation Length (`alg:taccl`, `main.tex:645-666`) -/

/-- Center cell `(⌊M_x/2⌋, ⌊M_y/2⌋, ⌊M_z/2⌋)` of a positive test block `M` (`main.tex:657`). -/
@[expose] def GridDims.center (M : GridDims) (hM : M.IsPositive) : Cell M :=
  (⟨M.nx / 2, Nat.div_lt_self hM.1 (by omega)⟩,
   ⟨M.ny / 2, Nat.div_lt_self hM.2.1 (by omega)⟩,
   ⟨M.nz / 2, Nat.div_lt_self hM.2.2 (by omega)⟩)

/-- Initial unconstrained arc-consistent state of a test block `M` before resolving the center
cell (`main.tex:652, 656`). -/
def tacclBaseState {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) : DomainState M Tile :=
  propagate C bc ∅ (indeterminateState M Tile)

/-- Domain state obtained in Algorithm 2 (`main.tex:657-658`) after resolving the center cell to
tile `t` and propagating constraints to arc consistency. -/
def tacclPropagated {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) (hM : M.IsPositive)
    (t : Tile) : DomainState M Tile :=
  propagate C bc ∅ (resolveCell (tacclBaseState C bc M) (M.center hM) t)

/-- The set of cells in block `M` whose tile domain is altered by resolving the center cell to `t`
and propagating (`main.tex:638, 659`). -/
def tacclAlteredCells {Tile : Type*} [Fintype Tile] [DecidableEq Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) (hM : M.IsPositive)
    (t : Tile) : Finset (Cell M) :=
  Finset.univ.filter fun c ↦ tacclPropagated C bc M hM t c ≠ tacclBaseState C bc M c

/-- Side length `max_{x,y,z} bbox` of the minimum axis-aligned bounding box encompassing a finite
set of cells `S` (`main.tex:638, 659-661`), equal to `0` if `S` is empty. -/
def minBBoxExtent {M : GridDims} (S : Finset (Cell M)) : ℕ :=
  if h : S.Nonempty then
    let dx := S.sup' h (fun c ↦ c.1.val) - S.inf' h (fun c ↦ c.1.val) + 1
    let dy := S.sup' h (fun c ↦ c.2.1.val) - S.inf' h (fun c ↦ c.2.1.val) + 1
    let dz := S.sup' h (fun c ↦ c.2.2.val) - S.inf' h (fun c ↦ c.2.2.val) + 1
    max dx (max dy dz)
  else
    0

/-- `minBBoxExtent` is monotone with respect to set inclusion. -/
theorem minBBoxExtent_mono {M : GridDims} {S₁ S₂ : Finset (Cell M)} (hsub : S₁ ⊆ S₂) :
    minBBoxExtent S₁ ≤ minBBoxExtent S₂ := by
  unfold minBBoxExtent
  by_cases h₁ : S₁.Nonempty
  · have h₂ : S₂.Nonempty := h₁.mono hsub
    rw [dite_eq_left h₁, dite_eq_left h₂]
    have hinf_le_sup : ∀ (f : Cell M → ℕ), S₁.inf' h₁ f ≤ S₁.sup' h₁ f := fun f ↦ by
      obtain ⟨c, hc⟩ := h₁
      exact (Finset.inf'_le f hc).trans (Finset.le_sup' f hc)
    have haxis : ∀ (f : Cell M → ℕ),
        S₁.sup' h₁ f - S₁.inf' h₁ f + 1 ≤ S₂.sup' h₂ f - S₂.inf' h₂ f + 1 := fun f ↦ by
      have hsup : S₁.sup' h₁ f ≤ S₂.sup' h₂ f :=
        Finset.sup'_le h₁ f fun c hc ↦ Finset.le_sup' f (hsub hc)
      have hinf : S₂.inf' h₂ f ≤ S₁.inf' h₁ f :=
        Finset.le_inf' h₁ f fun c hc ↦ Finset.inf'_le f (hsub hc)
      omega
    exact max_le_max (haxis _) (max_le_max (haxis _) (haxis _))
  · rw [dite_eq_right h₁]
    exact Nat.zero_le _

/-- If every cell `c ∈ S` lies within coordinate window `[a_x, b_x] × [a_y, b_y] × [a_z, b_z]`,
then `minBBoxExtent S ≤ max (b_x - a_x + 1) (max (b_y - a_y + 1) (b_z - a_z + 1))`. -/
theorem minBBoxExtent_le_of_bounds {M : GridDims} {S : Finset (Cell M)}
    {ax bx ay by_ az bz : ℕ}
    (hx : ∀ c ∈ S, ax ≤ c.1.val ∧ c.1.val ≤ bx)
    (hy : ∀ c ∈ S, ay ≤ c.2.1.val ∧ c.2.1.val ≤ by_)
    (hz : ∀ c ∈ S, az ≤ c.2.2.val ∧ c.2.2.val ≤ bz) :
    minBBoxExtent S ≤ max (bx - ax + 1) (max (by_ - ay + 1) (bz - az + 1)) := by
  unfold minBBoxExtent
  by_cases hS : S.Nonempty
  · rw [dite_eq_left hS]
    have hax : ax ≤ S.inf' hS (fun c ↦ c.1.val) :=
      Finset.le_inf' hS _ fun c hc ↦ (hx c hc).1
    have hbx : S.sup' hS (fun c ↦ c.1.val) ≤ bx :=
      Finset.sup'_le hS _ fun c hc ↦ (hx c hc).2
    have hay : ay ≤ S.inf' hS (fun c ↦ c.2.1.val) :=
      Finset.le_inf' hS _ fun c hc ↦ (hy c hc).1
    have hby : S.sup' hS (fun c ↦ c.2.1.val) ≤ by_ :=
      Finset.sup'_le hS _ fun c hc ↦ (hy c hc).2
    have haz : az ≤ S.inf' hS (fun c ↦ c.2.2.val) :=
      Finset.le_inf' hS _ fun c hc ↦ (hz c hc).1
    have hbz : S.sup' hS (fun c ↦ c.2.2.val) ≤ bz :=
      Finset.sup'_le hS _ fun c hc ↦ (hz c hc).2
    exact max_le_max (by omega) (max_le_max (by omega) (by omega))
  · rw [dite_eq_right hS]
    exact Nat.zero_le _

/-- Algorithm 2 output (`alg:taccl`, `main.tex:653-664`): the Tile Arc Consistent Correlation Length
(TACCL) evaluated on test block `M`. -/
def tacclBlock {Tile : Type*} [Fintype Tile] [DecidableEq Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) (hM : M.IsPositive) : ℕ :=
  max 1 (Finset.univ.sup fun t : Tile ↦ minBBoxExtent (tacclAlteredCells C bc M hM t))

/-- A tile constraint system has *bounded TACCL* iff `tacclBlock` is uniformly bounded across all
positive test block sizes (`main.tex:668-678`). -/
def HasBoundedTACCL {Tile : Type*} [Fintype Tile] [DecidableEq Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) : Prop :=
  ∃ L : ℕ, ∀ (M : GridDims) (hM : M.IsPositive), tacclBlock C bc M hM ≤ L

/-- A tile constraint system has *unbounded TACCL* iff `tacclBlock` is not uniformly bounded. -/
def HasUnboundedTACCL {Tile : Type*} [Fintype Tile] [DecidableEq Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) : Prop :=
  ¬ HasBoundedTACCL C bc

/-! ### Semantic correlation length and forward relation (`main.tex:673-678`) -/

/-- The set of tiles at cell `c` occurring in at least one valid realization of block `M`. -/
def realizableDomain {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) (c : Cell M) : Set Tile :=
  { t : Tile | ∃ σ : Cell M → Tile, IsValidRealization C bc σ ∧ σ c = t }

/-- The set of tiles at cell `c` occurring in at least one valid realization of block `M` that
assigns `t₀` to cell `c₀`. -/
def realizableDomainGiven {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims)
    (c₀ : Cell M) (t₀ : Tile) (c : Cell M) : Set Tile :=
  { t : Tile | ∃ σ : Cell M → Tile, IsValidRealization C bc σ ∧ σ c₀ = t₀ ∧ σ c = t }

/-- Cells in block `M` whose globally realizable tile set changes when the center cell is fixed
to `t₀`. -/
noncomputable def semanticallyInfluenced {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) (hM : M.IsPositive)
    (t₀ : Tile) : Finset (Cell M) := by
  classical
  exact Finset.univ.filter fun c ↦
    realizableDomainGiven C bc M (M.center hM) t₀ c ≠ realizableDomain C bc M c

/-- Exact solution-level single-cell correlation length evaluated on test block `M`. -/
noncomputable def corrLengthBlock {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) (hM : M.IsPositive) : ℕ :=
  max 1 (Finset.univ.sup fun t : Tile ↦ minBBoxExtent (semanticallyInfluenced C bc M hM t))

/-- Bounded semantic single-cell correlation length. -/
def HasBoundedCorrLength {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) : Prop :=
  ∃ L : ℕ, ∀ (M : GridDims) (hM : M.IsPositive), corrLengthBlock C bc M hM ≤ L

/-- Unbounded semantic single-cell correlation length. -/
def HasUnboundedCorrLength {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) : Prop :=
  ¬ HasBoundedCorrLength C bc

/-- Initial global consistency on block `M`: every tile surviving the initial unconstrained arc
consistency pass `tacclBaseState C bc M` extends to at least one valid global realization of `M`. -/
def IsInitiallyGloballyConsistent {Tile : Type*} [Fintype Tile]
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (M : GridDims) : Prop :=
  ∀ (c : Cell M) (t : Tile), t ∈ tacclBaseState C bc M c → t ∈ realizableDomain C bc M c

/-- **Forward TACCL-to-Correlation-Length Inequality** (`main.tex:675`): whenever a test block
`M` is solvable and its initial unconstrained AC domain is globally consistent, every AC-altered
cell is semantically influenced, so `tacclBlock C bc M hM ≤ corrLengthBlock C bc M hM`. -/
theorem tacclBlock_le_corrLengthBlock_of_globallyConsistent {Tile : Type*} [Fintype Tile]
    [DecidableEq Tile] {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {M : GridDims} (hM : M.IsPositive)
    (hSolv : CBTGSolvable C bc M)
    (hGC : IsInitiallyGloballyConsistent C bc M) :
    tacclBlock C bc M hM ≤ corrLengthBlock C bc M hM := by
  unfold tacclBlock corrLengthBlock
  refine max_le_max_left 1 (Finset.sup_mono_fun fun t₀ _ ↦ minBBoxExtent_mono ?_)
  intro c hc
  unfold tacclAlteredCells at hc
  rw [Finset.mem_filter] at hc
  classical
  unfold semanticallyInfluenced
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ c, fun heq ↦ ?_⟩
  by_cases ht₀ : t₀ ∈ tacclBaseState C bc M (M.center hM)
  · have hle : tacclPropagated C bc M hM t₀ c ⊆ tacclBaseState C bc M c :=
      ((propagate_le C bc ∅ _).trans (resolveCell_le ht₀)) c
    have hex : ∃ u ∈ tacclBaseState C bc M c, u ∉ tacclPropagated C bc M hM t₀ c := by
      by_contra hall
      push Not at hall
      exact hc.2 (Finset.Subset.antisymm hle hall)
    obtain ⟨u, huBase, huNotProp⟩ := hex
    have huReal : u ∈ realizableDomain C bc M c := hGC c u huBase
    rw [← heq] at huReal
    rcases huReal with ⟨σ, hVal, hCenter, hcu⟩
    have hCompBase : RealizationCompatible (tacclBaseState C bc M) σ :=
      propagate_sound hVal (realizationCompatible_iff.mpr fun _ ↦ Finset.mem_univ _)
    have hCompRes :
        RealizationCompatible (resolveCell (tacclBaseState C bc M) (M.center hM) t₀) σ :=
      realizationCompatible_iff.mpr fun x ↦ by
        by_cases hx : x = M.center hM
        · subst hx; rw [resolveCell_self, hCenter]; exact Finset.mem_singleton_self t₀
        · rw [resolveCell_of_ne _ _ _ hx]; exact (realizationCompatible_iff.mp hCompBase) x
    have hCompProp := propagate_sound (pinned := ∅) hVal hCompRes
    have huIn : u ∈ tacclPropagated C bc M hM t₀ c := by
      rw [← hcu]
      exact (realizationCompatible_iff.mp hCompProp) c
    exact huNotProp huIn
  · obtain ⟨σ₀, hVal₀⟩ := cbtgSolvable_iff.mp hSolv
    have hmem : σ₀ c ∈ realizableDomain C bc M c := ⟨σ₀, hVal₀, rfl⟩
    rw [← heq] at hmem
    rcases hmem with ⟨σ, hVal, hCenter, _⟩
    have hCompBase := propagate_sound (pinned := ∅) hVal
      (realizationCompatible_iff.mpr fun _ ↦ Finset.mem_univ _)
    have hIn : t₀ ∈ tacclBaseState C bc M (M.center hM) := by
      rw [← hCenter]
      exact (realizationCompatible_iff.mp hCompBase) (M.center hM)
    exact ht₀ hIn

/-- **Unbounded TACCL implies unbounded correlation length under initial global consistency**
(`main.tex:675`). -/
theorem unboundedCorrLength_of_unboundedTACCL_of_globallyConsistent {Tile : Type*} [Fintype Tile]
    [DecidableEq Tile] {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    (hSolv : ∀ (M : GridDims), M.IsPositive → CBTGSolvable C bc M)
    (hGC : ∀ (M : GridDims), M.IsPositive → IsInitiallyGloballyConsistent C bc M)
    (hUnb : HasUnboundedTACCL C bc) :
    HasUnboundedCorrLength C bc := by
  intro ⟨L, hL⟩
  exact hUnb ⟨L, fun M hM ↦
    (tacclBlock_le_corrLengthBlock_of_globallyConsistent hM (hSolv M hM) (hGC M hM)).trans
      (hL M hM)⟩

/-! ### Sharpness witness: unbounded TACCL with unique valid realization -/

private lemma nonCommuting_zero_nbr {d : Dir} {t : Fin 4}
    (h : nonCommutingTileConstraint.allowed d 0 t = true) : t = 0 :=
  (nonCommuting_allowed_zero_iff d t).mp h

private lemma nonCommuting_propagate_zero_all {M : GridDims} {S : DomainState M (Fin 4)}
    (hAC : IsArcConsistent nonCommutingTileConstraint BoundaryCond.free S)
    {c₀ : Cell M} (hc₀ : S c₀ ⊆ {0}) :
    ∀ c : Cell M, S c ⊆ {0} := by
  have hAC' := isArcConsistent_iff.mp hAC
  have hStep : ∀ {u v : Cell M} {d : Dir},
      M.neighbor u d = some v → S u ⊆ {0} → S v ⊆ {0} := by
    intro u v d hnb hu t ht
    have hnbOpp : M.neighbor v d.opp = some u := (M.neighbor_eq_some_iff u v d).mp hnb
    have hsup := hAC' v t ht d.opp
    rw [hasSupportFrom_free_iff, hnbOpp] at hsup
    rcases hsup with ⟨t', ht', hall⟩
    have ht'0 : t' = 0 := Finset.mem_singleton.mp (hu ht')
    subst ht'0
    rw [nonCommutingTileConstraint.symm] at hall
    exact Finset.mem_singleton.mpr (nonCommuting_zero_nbr hall)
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
  intro ⟨x, y, z⟩
  rcases c₀ with ⟨x₀, y₀, z₀⟩
  have h1 : S (x, y₀, z₀) ⊆ {0} :=
    hAlongNat (fun a : Fin M.nx ↦ S (a, y₀, z₀) ⊆ {0}) (fun i j hij ↦ by
      rcases hij with hinc | hdec
      · refine hStep (d := .posX) ?_
        rw [GridDims.neighbor_posX, dite_eq_left (hinc ▸ j.isLt)]
        congr 1; exact Prod.ext (Fin.ext hinc) (Prod.ext rfl rfl)
      · refine hStep (d := .negX) ?_
        rw [GridDims.neighbor_negX, dite_eq_left (by omega : 0 < i.val)]
        congr 1; exact Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) (Prod.ext rfl rfl))
      x₀ x hc₀
  have h2 : S (x, y, z₀) ⊆ {0} :=
    hAlongNat (fun b : Fin M.ny ↦ S (x, b, z₀) ⊆ {0}) (fun i j hij ↦ by
      rcases hij with hinc | hdec
      · refine hStep (d := .posY) ?_
        rw [GridDims.neighbor_posY, dite_eq_left (hinc ▸ j.isLt)]
        congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext hinc) rfl)
      · refine hStep (d := .negY) ?_
        rw [GridDims.neighbor_negY, dite_eq_left (by omega : 0 < i.val)]
        congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) rfl))
      y₀ y h1
  exact hAlongNat (fun g : Fin M.nz ↦ S (x, y, g) ⊆ {0}) (fun i j hij ↦ by
    rcases hij with hinc | hdec
    · refine hStep (d := .posZ) ?_
      rw [GridDims.neighbor_posZ, dite_eq_left (hinc ▸ j.isLt)]
      congr 1; exact Prod.ext rfl (Prod.ext rfl (Fin.ext hinc))
    · refine hStep (d := .negZ) ?_
      rw [GridDims.neighbor_negZ, dite_eq_left (by omega : 0 < i.val)]
      congr 1; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (show i.val - 1 = j.val by omega))))
    z₀ z h2

/-- On any 2D grid `⟨nx, ny, 1⟩` with `2 ≤ nx` and `2 ≤ ny`, `const 0` is the UNIQUE valid
realization of `nonCommutingTileConstraint`. -/
theorem nonCommuting_unique_realization {nx ny : ℕ} (hx : 2 ≤ nx) (hy : 2 ≤ ny)
    {σ : Cell ⟨nx, ny, 1⟩ → Fin 4}
    (hVal : IsValidRealization nonCommutingTileConstraint BoundaryCond.free σ) :
    σ = fun _ ↦ 0 := by
  have hVal' := isValidRealization_free_iff.mp hVal
  have hx0 : 0 < nx := Nat.lt_of_lt_of_le (by decide) hx
  have hx1 : 1 < nx := Nat.lt_of_lt_of_le (by decide) hx
  have hy0 : 0 < ny := Nat.lt_of_lt_of_le (by decide) hy
  have hy1 : 1 < ny := Nat.lt_of_lt_of_le (by decide) hy
  let c00 : Cell ⟨nx, ny, 1⟩ := (⟨0, hx0⟩, ⟨0, hy0⟩, ⟨0, Nat.one_pos⟩)
  let c10 : Cell ⟨nx, ny, 1⟩ := (⟨1, hx1⟩, ⟨0, hy0⟩, ⟨0, Nat.one_pos⟩)
  let c01 : Cell ⟨nx, ny, 1⟩ := (⟨0, hx0⟩, ⟨1, hy1⟩, ⟨0, Nat.one_pos⟩)
  let c11 : Cell ⟨nx, ny, 1⟩ := (⟨1, hx1⟩, ⟨1, hy1⟩, ⟨0, Nat.one_pos⟩)
  have h00 : σ c00 = 0 :=
    nonCommuting_square_eq_zero
      (hVal' c00 .posX c10 (by rw [GridDims.neighbor_posX]; exact dite_eq_left hx1))
      (hVal' c00 .posY c01 (by rw [GridDims.neighbor_posY]; exact dite_eq_left hy1))
      (hVal' c10 .posY c11 (by rw [GridDims.neighbor_posY]; exact dite_eq_left hy1))
      (hVal' c01 .posX c11 (by rw [GridDims.neighbor_posX]; exact dite_eq_left hx1))
  have hsub := nonCommuting_propagate_zero_all
    (isArcConsistent_of_isResolved (isResolved_singletonState hVal))
    (c₀ := c00) (by rw [singletonState_eq_singleton, h00])
  funext c
  exact Finset.mem_singleton.mp (hsub c (Finset.mem_singleton_self (σ c)))

/-- **Sharpness of initial global consistency**: `nonCommutingTileConstraint` has unbounded TACCL
(`k ≤ tacclBlock` on `⟨k, k, 1⟩` for every `k ≥ 2`), yet on every `⟨k, k, 1⟩` (`k ≥ 2`) it has a
unique valid realization (`const 0`) so fixing the center cell to the unique realizable tile `0`
causes zero semantic influence (`semanticallyInfluenced = ∅`). -/
theorem nonCommuting_unboundedTACCL_uniqueRealization :
    HasUnboundedTACCL nonCommutingTileConstraint BoundaryCond.free ∧
    ∀ (k : ℕ) (hk : 2 ≤ k),
      let M : GridDims := ⟨k, k, 1⟩
      let hM : M.IsPositive :=
        ⟨Nat.lt_of_lt_of_le (by decide) hk, Nat.lt_of_lt_of_le (by decide) hk, Nat.one_pos⟩
      k ≤ tacclBlock nonCommutingTileConstraint BoundaryCond.free M hM ∧
      semanticallyInfluenced nonCommutingTileConstraint BoundaryCond.free M hM 0 = ∅ := by
  have hEach : ∀ (k : ℕ) (hk : 2 ≤ k),
      let M : GridDims := ⟨k, k, 1⟩
      let hM : M.IsPositive :=
        ⟨Nat.lt_of_lt_of_le (by decide) hk, Nat.lt_of_lt_of_le (by decide) hk, Nat.one_pos⟩
      k ≤ tacclBlock nonCommutingTileConstraint BoundaryCond.free M hM ∧
      semanticallyInfluenced nonCommutingTileConstraint BoundaryCond.free M hM 0 = ∅ := by
    intro k hk
    dsimp only
    let M : GridDims := ⟨k, k, 1⟩
    let hM : M.IsPositive :=
      ⟨Nat.lt_of_lt_of_le (by decide) hk, Nat.lt_of_lt_of_le (by decide) hk, Nat.one_pos⟩
    have hBase : tacclBaseState nonCommutingTileConstraint BoundaryCond.free M =
        indeterminateState M (Fin 4) :=
      propagate_eq_self_of_isPinnedArcConsistent
        ((isPinnedArcConsistent_empty_iff _ _ _).mpr (nonCommuting_indeterminate_isArcConsistent M))
    have hPropZero : ∀ c : Cell M,
        tacclPropagated nonCommutingTileConstraint BoundaryCond.free M hM 0 c ⊆ {0} :=
      nonCommuting_propagate_zero_all (propagate_isArcConsistent _ _ _) (c₀ := M.center hM)
        (by
          have hle := propagate_le nonCommutingTileConstraint BoundaryCond.free ∅
            (resolveCell (tacclBaseState nonCommutingTileConstraint BoundaryCond.free M)
              (M.center hM) 0) (M.center hM)
          rw [resolveCell_self] at hle
          exact hle)
    have hAllAltered : tacclAlteredCells nonCommutingTileConstraint BoundaryCond.free M hM 0 =
        Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro c
      unfold tacclAlteredCells
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ c, fun heq ↦ ?_⟩
      have h1 : (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) :=
        hPropZero c (heq ▸ (by rw [hBase]; exact Finset.mem_univ (1 : Fin 4)))
      simp at h1
    have hExtent : k ≤ minBBoxExtent
        (tacclAlteredCells nonCommutingTileConstraint BoundaryCond.free M hM 0) := by
      rw [hAllAltered]
      unfold minBBoxExtent
      have hne : (Finset.univ : Finset (Cell M)).Nonempty :=
        ⟨(⟨0, hM.1⟩, ⟨0, hM.2.1⟩, ⟨0, hM.2.2⟩), Finset.mem_univ _⟩
      rw [dite_eq_left hne]
      have hmin0 : (Finset.univ : Finset (Cell M)).inf' hne (fun c ↦ c.1.val) ≤ 0 :=
        Finset.inf'_le (fun c : Cell M ↦ c.1.val)
          (Finset.mem_univ (⟨0, hM.1⟩, ⟨0, hM.2.1⟩, ⟨0, hM.2.2⟩))
      have hmaxk : k - 1 ≤ (Finset.univ : Finset (Cell M)).sup' hne (fun c ↦ c.1.val) :=
        Finset.le_sup' (fun c : Cell M ↦ c.1.val)
          (Finset.mem_univ (⟨k - 1, Nat.sub_lt hM.1 Nat.one_pos⟩, ⟨0, hM.2.1⟩, ⟨0, hM.2.2⟩))
      exact le_trans (by omega) (le_max_left _ _)
    refine ⟨le_trans hExtent (le_trans (Finset.le_sup (f := fun t : Fin 4 ↦
        minBBoxExtent (tacclAlteredCells nonCommutingTileConstraint BoundaryCond.free M hM t))
        (Finset.mem_univ 0)) (le_max_right 1 _)), ?_⟩
    classical
    unfold semanticallyInfluenced
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [Finset.mem_filter] at hc
    apply hc.2
    ext t
    simp only [realizableDomainGiven, realizableDomain, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hVal, _, hct⟩; exact ⟨σ, hVal, hct⟩
    · rintro ⟨σ, hVal, hct⟩
      have hEq0 := nonCommuting_unique_realization hk hk hVal
      exact ⟨σ, hVal, by simp [hEq0], hct⟩
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, hEach⟩
  let k := max L 1 + 1
  have hk : 2 ≤ k := by omega
  have h1 := (hEach k hk).1
  have h2 := hL ⟨k, k, 1⟩
    ⟨Nat.lt_of_lt_of_le (by decide) hk, Nat.lt_of_lt_of_le (by decide) hk, Nat.one_pos⟩
  omega

/-! ### 8-tile XOR-conservation model: bounded TACCL with unbounded correlation length -/

/-- An 8-tile parity-conserving tile (`north ⊕ south ⊕ east ⊕ west = false`), where `west` is
uniquely determined by `(north, south, east)`. -/
@[ext]
structure XorTile : Type where
  /-- Edge bit on the north (`+Y`) boundary. -/
  north : Bool
  /-- Edge bit on the south (`-Y`) boundary. -/
  south : Bool
  /-- Edge bit on the east (`+X`) boundary. -/
  east : Bool
  deriving DecidableEq, Repr

namespace XorTile

/-- The west (`-X`) edge bit determined by local parity conservation
`north ⊕ south ⊕ east ⊕ west = false`. -/
@[expose] def west (t : XorTile) : Bool :=
  xor t.north (xor t.south t.east)

/-- Local parity conservation at every `XorTile`. -/
theorem parity_conservation (t : XorTile) :
    xor t.north (xor t.south (xor t.east t.west)) = false := by
  rcases t with ⟨n, s, e⟩
  cases n <;> cases s <;> cases e <;> rfl

/-- Canonical equivalence `XorTile ≃ Bool × Bool × Bool`. -/
@[expose] def equivBool3 : XorTile ≃ Bool × Bool × Bool where
  toFun t := (t.north, t.south, t.east)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

instance : Fintype XorTile := Fintype.ofEquiv (Bool × Bool × Bool) equivBool3.symm

/-- There are exactly 8 parity-conserving tiles. -/
@[simp]
theorem card_xorTile : Fintype.card XorTile = 8 := by
  simpa using Fintype.card_congr equivBool3

end XorTile

/-- Pairwise edge-matching constraints for `XorTile` (`main.tex:675-678, 996-1005`): horizontal
neighbors match `east = west`, vertical neighbors match `north = south`, and Z-neighbors are
unconstrained. -/
def xorTileConstraint : TileConstraint XorTile where
  allowed d t₁ t₂ :=
    match d with
    | .posX => t₁.east == t₂.west
    | .negX => t₁.west == t₂.east
    | .posY => t₁.north == t₂.south
    | .negY => t₁.south == t₂.north
    | .posZ | .negZ => true
  symm d t₁ t₂ := by
    have hcomm : ∀ a b : Bool, (a == b) = (b == a) := by decide
    cases d <;> simp [hcomm]

/-- `indeterminateState` is arc consistent for `xorTileConstraint` on any grid (`free` boundary). -/
theorem xor_indeterminate_isArcConsistent (M : GridDims) :
    IsArcConsistent xorTileConstraint BoundaryCond.free (indeterminateState M XorTile) := by
  rw [isArcConsistent_iff]
  intro c t _ d
  rw [hasSupportFrom_free_iff]
  cases hnb : M.neighbor c d with
  | none => trivial
  | some c' =>
      cases d
      · exact ⟨⟨false, false, t.east⟩, Finset.mem_univ _, by simp [xorTileConstraint, XorTile.west]⟩
      · exact ⟨⟨false, false, t.west⟩, Finset.mem_univ _, by simp [xorTileConstraint]⟩
      · exact ⟨⟨false, t.north, false⟩, Finset.mem_univ _, by simp [xorTileConstraint]⟩
      · exact ⟨⟨t.south, false, false⟩, Finset.mem_univ _, by simp [xorTileConstraint]⟩
      · exact ⟨t, Finset.mem_univ _, rfl⟩
      · exact ⟨t, Finset.mem_univ _, rfl⟩

/-- Explicit 1-neighborhood arc-consistent domain state around a resolved center cell `(c₀, t₀)`
for `xorTileConstraint`. Every cell outside `{c₀}` and its four 2D nearest neighbors retains the
full tile domain `Finset.univ`. -/
private def xorOneStepState {M : GridDims} (c₀ : Cell M) (t₀ : XorTile) : DomainState M XorTile :=
  fun c ↦
    if c = c₀ then {t₀}
    else if M.neighbor c₀ .posX = some c then Finset.univ.filter fun t ↦ t.west = t₀.east
    else if M.neighbor c₀ .negX = some c then Finset.univ.filter fun t ↦ t.east = t₀.west
    else if M.neighbor c₀ .posY = some c then Finset.univ.filter fun t ↦ t.south = t₀.north
    else if M.neighbor c₀ .negY = some c then Finset.univ.filter fun t ↦ t.north = t₀.south
    else Finset.univ

private lemma xor_exists_with_west_and_dir (b tgt : Bool) :
    (∃ t : XorTile, t.west = b ∧ t.east = tgt) ∧
    (∃ t : XorTile, t.west = b ∧ t.north = tgt) ∧
    (∃ t : XorTile, t.west = b ∧ t.south = tgt) := by
  refine ⟨⟨⟨xor b tgt, false, tgt⟩, ?_, rfl⟩, ⟨⟨tgt, false, xor b tgt⟩, ?_, rfl⟩,
    ⟨⟨false, tgt, xor b tgt⟩, ?_, rfl⟩⟩ <;>
    (cases b <;> cases tgt <;> rfl)

private lemma xor_exists_with_east_and_dir (b tgt : Bool) :
    (∃ t : XorTile, t.east = b ∧ t.west = tgt) ∧
    (∃ t : XorTile, t.east = b ∧ t.north = tgt) ∧
    (∃ t : XorTile, t.east = b ∧ t.south = tgt) := by
  refine ⟨⟨⟨xor b tgt, false, b⟩, rfl, ?_⟩, ⟨⟨tgt, false, b⟩, rfl, rfl⟩,
    ⟨⟨false, tgt, b⟩, rfl, rfl⟩⟩
  cases b <;> cases tgt <;> rfl

private lemma xor_exists_with_south_and_dir (b tgt : Bool) :
    (∃ t : XorTile, t.south = b ∧ t.north = tgt) ∧
    (∃ t : XorTile, t.south = b ∧ t.east = tgt) ∧
    (∃ t : XorTile, t.south = b ∧ t.west = tgt) := by
  refine ⟨⟨⟨tgt, b, false⟩, rfl, rfl⟩, ⟨⟨false, b, tgt⟩, rfl, rfl⟩,
    ⟨⟨false, b, xor b tgt⟩, rfl, ?_⟩⟩
  cases b <;> cases tgt <;> rfl

private lemma xor_exists_with_north_and_dir (b tgt : Bool) :
    (∃ t : XorTile, t.north = b ∧ t.south = tgt) ∧
    (∃ t : XorTile, t.north = b ∧ t.east = tgt) ∧
    (∃ t : XorTile, t.north = b ∧ t.west = tgt) := by
  refine ⟨⟨⟨b, tgt, false⟩, rfl, rfl⟩, ⟨⟨b, false, tgt⟩, rfl, rfl⟩,
    ⟨⟨b, false, xor b tgt⟩, rfl, ?_⟩⟩
  cases b <;> cases tgt <;> rfl

private lemma xorOneStepState_isArcConsistent {M : GridDims} (c₀ : Cell M) (t₀ : XorTile) :
    IsArcConsistent xorTileConstraint BoundaryCond.free (xorOneStepState c₀ t₀) := by
  rw [isArcConsistent_iff]
  intro c t ht d
  rw [hasSupportFrom_free_iff]
  cases hnb : M.neighbor c d with
  | none => trivial
  | some c' =>
      by_cases hc'0 : c' = c₀
      · subst hc'0
        have hnb0 : M.neighbor c' d.opp = some c := (M.neighbor_eq_some_iff c c' d).mp hnb
        refine ⟨t₀, by simp [xorOneStepState], ?_⟩
        have hne : c ≠ c' := fun heq ↦ M.neighbor_ne_self hnb heq.symm
        cases d
        · -- `d = posX`, so `c` is `negX` neighbor of `c'`
          have h1 : M.neighbor c' .negX = some c := hnb0
          have h2 : M.neighbor c' .posX ≠ some c := fun h ↦ by
            cases M.neighbor_dir_inj h h1
          simp only [xorOneStepState, hne, ↓reduceIte, h2, h1, Finset.mem_filter,
            Finset.mem_univ, true_and] at ht
          simp [xorTileConstraint, ht]
        · have h1 : M.neighbor c' .posX = some c := hnb0
          simp only [xorOneStepState, hne, ↓reduceIte, h1, Finset.mem_filter,
            Finset.mem_univ, true_and] at ht
          simp [xorTileConstraint, ht]
        · have h1 : M.neighbor c' .negY = some c := hnb0
          have h2 : M.neighbor c' .posX ≠ some c := fun h ↦ by
            cases M.neighbor_dir_inj h h1
          have h3 : M.neighbor c' .negX ≠ some c := fun h ↦ by
            cases M.neighbor_dir_inj h h1
          have h4 : M.neighbor c' .posY ≠ some c := fun h ↦ by
            cases M.neighbor_dir_inj h h1
          simp only [xorOneStepState, hne, ↓reduceIte, h2, h3, h4, h1, Finset.mem_filter,
            Finset.mem_univ, true_and] at ht
          simp [xorTileConstraint, ht]
        · have h1 : M.neighbor c' .posY = some c := hnb0
          have h2 : M.neighbor c' .posX ≠ some c := fun h ↦ by
            cases M.neighbor_dir_inj h h1
          have h3 : M.neighbor c' .negX ≠ some c := fun h ↦ by
            cases M.neighbor_dir_inj h h1
          simp only [xorOneStepState, hne, ↓reduceIte, h2, h3, h1, Finset.mem_filter,
            Finset.mem_univ, true_and] at ht
          simp [xorTileConstraint, ht]
        · rfl
        · rfl
      · -- `c' ≠ c₀`: inspect which branch of `xorOneStepState c₀ t₀ c'` applies.
        unfold xorOneStepState
        dsimp only
        rw [ite_eq_right hc'0]
        by_cases hpX : M.neighbor c₀ .posX = some c'
        · rw [ite_eq_left hpX]
          have hd_ne : d ≠ .posX ∨ c = c₀ := by
            by_cases hd : d = .posX
            · subst hd
              exact Or.inr (M.neighbor_inj hnb hpX)
            · exact Or.inl hd
          cases d
          · rcases hd_ne with h | rfl
            · exact absurd rfl h
            · simp only [xorOneStepState, ↓reduceIte, Finset.mem_singleton] at ht
              subst ht
              obtain ⟨t', ht'w, _⟩ := (xor_exists_with_west_and_dir t.east false).1
              exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'w⟩,
                by simp [xorTileConstraint, ht'w]⟩
          · obtain ⟨t', ht'w, ht'e⟩ := (xor_exists_with_west_and_dir t₀.east t.west).1
            exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'w⟩,
              by simp [xorTileConstraint, ht'e]⟩
          · obtain ⟨t', ht'w, ht's⟩ := (xor_exists_with_west_and_dir t₀.east t.north).2.2
            exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'w⟩,
              by simp [xorTileConstraint, ht's]⟩
          · obtain ⟨t', ht'w, ht'n⟩ := (xor_exists_with_west_and_dir t₀.east t.south).2.1
            exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'w⟩,
              by simp [xorTileConstraint, ht'n]⟩
          · obtain ⟨t', ht'w, _⟩ := (xor_exists_with_west_and_dir t₀.east false).1
            exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'w⟩, rfl⟩
          · obtain ⟨t', ht'w, _⟩ := (xor_exists_with_west_and_dir t₀.east false).1
            exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'w⟩, rfl⟩
        · rw [ite_eq_right hpX]
          by_cases hnX : M.neighbor c₀ .negX = some c'
          · rw [ite_eq_left hnX]
            cases d
            · obtain ⟨t', ht'e, ht'w⟩ := (xor_exists_with_east_and_dir t₀.west t.east).1
              exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'e⟩,
                by simp [xorTileConstraint, ht'w]⟩
            · have hc0 : c = c₀ := M.neighbor_inj hnb hnX
              subst hc0
              simp only [xorOneStepState, ↓reduceIte, Finset.mem_singleton] at ht
              subst ht
              obtain ⟨t', ht'e, _⟩ := (xor_exists_with_east_and_dir t.west false).1
              exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'e⟩,
                by simp [xorTileConstraint, ht'e]⟩
            · obtain ⟨t', ht'e, ht's⟩ := (xor_exists_with_east_and_dir t₀.west t.north).2.2
              exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'e⟩,
                by simp [xorTileConstraint, ht's]⟩
            · obtain ⟨t', ht'e, ht'n⟩ := (xor_exists_with_east_and_dir t₀.west t.south).2.1
              exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'e⟩,
                by simp [xorTileConstraint, ht'n]⟩
            · obtain ⟨t', ht'e, _⟩ := (xor_exists_with_east_and_dir t₀.west false).1
              exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'e⟩, rfl⟩
            · obtain ⟨t', ht'e, _⟩ := (xor_exists_with_east_and_dir t₀.west false).1
              exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'e⟩, rfl⟩
          · rw [ite_eq_right hnX]
            by_cases hpY : M.neighbor c₀ .posY = some c'
            · rw [ite_eq_left hpY]
              cases d
              · obtain ⟨t', ht's, ht'w⟩ := (xor_exists_with_south_and_dir t₀.north t.east).2.2
                exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht's⟩,
                  by simp [xorTileConstraint, ht'w]⟩
              · obtain ⟨t', ht's, ht'e⟩ := (xor_exists_with_south_and_dir t₀.north t.west).2.1
                exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht's⟩,
                  by simp [xorTileConstraint, ht'e]⟩
              · have hc0 : c = c₀ := M.neighbor_inj hnb hpY
                subst hc0
                simp only [xorOneStepState, ↓reduceIte, Finset.mem_singleton] at ht
                subst ht
                obtain ⟨t', ht's, _⟩ := (xor_exists_with_south_and_dir t.north false).1
                exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht's⟩,
                  by simp [xorTileConstraint, ht's]⟩
              · obtain ⟨t', ht's, ht'n⟩ := (xor_exists_with_south_and_dir t₀.north t.south).1
                exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht's⟩,
                  by simp [xorTileConstraint, ht'n]⟩
              · obtain ⟨t', ht's, _⟩ := (xor_exists_with_south_and_dir t₀.north false).1
                exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht's⟩, rfl⟩
              · obtain ⟨t', ht's, _⟩ := (xor_exists_with_south_and_dir t₀.north false).1
                exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht's⟩, rfl⟩
            · rw [ite_eq_right hpY]
              by_cases hnY : M.neighbor c₀ .negY = some c'
              · rw [ite_eq_left hnY]
                cases d
                · obtain ⟨t', ht'n, ht'w⟩ := (xor_exists_with_north_and_dir t₀.south t.east).2.2
                  exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'n⟩,
                    by simp [xorTileConstraint, ht'w]⟩
                · obtain ⟨t', ht'n, ht'e⟩ := (xor_exists_with_north_and_dir t₀.south t.west).2.1
                  exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'n⟩,
                    by simp [xorTileConstraint, ht'e]⟩
                · obtain ⟨t', ht'n, ht's⟩ := (xor_exists_with_north_and_dir t₀.south t.north).1
                  exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'n⟩,
                    by simp [xorTileConstraint, ht's]⟩
                · have hc0 : c = c₀ := M.neighbor_inj hnb hnY
                  subst hc0
                  simp only [xorOneStepState, ↓reduceIte, Finset.mem_singleton] at ht
                  subst ht
                  obtain ⟨t', ht'n, _⟩ := (xor_exists_with_north_and_dir t.south false).1
                  exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'n⟩,
                    by simp [xorTileConstraint, ht'n]⟩
                · obtain ⟨t', ht'n, _⟩ := (xor_exists_with_north_and_dir t₀.south false).1
                  exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'n⟩, rfl⟩
                · obtain ⟨t', ht'n, _⟩ := (xor_exists_with_north_and_dir t₀.south false).1
                  exact ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'n⟩, rfl⟩
              · rw [ite_eq_right hnY]
                cases d
                · exact ⟨⟨false, false, t.east⟩, Finset.mem_univ _,
                    by simp [xorTileConstraint, XorTile.west]⟩
                · exact ⟨⟨false, false, t.west⟩, Finset.mem_univ _, by simp [xorTileConstraint]⟩
                · exact ⟨⟨false, t.north, false⟩, Finset.mem_univ _, by simp [xorTileConstraint]⟩
                · exact ⟨⟨t.south, false, false⟩, Finset.mem_univ _, by simp [xorTileConstraint]⟩
                · exact ⟨t, Finset.mem_univ _, rfl⟩
                · exact ⟨t, Finset.mem_univ _, rfl⟩

/-- **Bounded TACCL for `xorTileConstraint`**: across EVERY positive grid size `M`, the TACCL
of the 8-tile XOR-conservation system is at most `3`. -/
theorem xor_tacclBlock_le_three (M : GridDims) (hM : M.IsPositive) :
    tacclBlock xorTileConstraint BoundaryCond.free M hM ≤ 3 := by
  have hBase : tacclBaseState xorTileConstraint BoundaryCond.free M =
      indeterminateState M XorTile :=
    propagate_eq_self_of_isPinnedArcConsistent
      ((isPinnedArcConsistent_empty_iff _ _ _).mpr (xor_indeterminate_isArcConsistent M))
  unfold tacclBlock
  refine max_le (by omega) (Finset.sup_le fun t₀ _ ↦ ?_)
  let c₀ := M.center hM
  have hle₁ : xorOneStepState c₀ t₀ ≤
      resolveCell (tacclBaseState xorTileConstraint .free M) c₀ t₀ := by
    intro c t ht
    rw [hBase]
    by_cases hc : c = c₀
    · subst hc
      rw [resolveCell_self]
      simpa [xorOneStepState] using ht
    · rw [resolveCell_of_ne _ _ _ hc, indeterminateState_eq_univ]
      exact Finset.mem_univ t
  have hge : xorOneStepState c₀ t₀ ≤ tacclPropagated xorTileConstraint .free M hM t₀ :=
    propagate_isGreatest_arcConsistent hle₁
      ((isPinnedArcConsistent_empty_iff _ _ _).mpr (xorOneStepState_isArcConsistent c₀ t₀))
  have hbound : ∀ c ∈ tacclAlteredCells xorTileConstraint .free M hM t₀,
      (c₀.1.val - 1 ≤ c.1.val ∧ c.1.val ≤ c₀.1.val + 1) ∧
      (c₀.2.1.val - 1 ≤ c.2.1.val ∧ c.2.1.val ≤ c₀.2.1.val + 1) ∧
      (c₀.2.2.val ≤ c.2.2.val ∧ c.2.2.val ≤ c₀.2.2.val) := by
    intro c hc
    unfold tacclAlteredCells at hc
    rw [Finset.mem_filter] at hc
    have hne : tacclPropagated xorTileConstraint .free M hM t₀ c ≠ Finset.univ := by
      have h2 := hc.2
      rw [hBase, indeterminateState_eq_univ] at h2
      exact h2
    have hne1 : xorOneStepState c₀ t₀ c ≠ Finset.univ := fun heq ↦ hne <|
      Finset.eq_univ_iff_forall.mpr fun t ↦ hge c (heq ▸ Finset.mem_univ t)
    unfold xorOneStepState at hne1
    by_cases h0 : c = c₀
    · subst h0; omega
    · rw [ite_eq_right h0] at hne1
      by_cases h1 : M.neighbor c₀ .posX = some c
      · rcases c₀ with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨z, _⟩⟩; rcases c with ⟨⟨x', _⟩, ⟨y', _⟩, ⟨z', _⟩⟩
        rw [GridDims.neighbor_posX] at h1; split_ifs at h1
        simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h1; dsimp only; omega
      · rw [ite_eq_right h1] at hne1
        by_cases h2 : M.neighbor c₀ .negX = some c
        · rcases c₀ with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨z, _⟩⟩; rcases c with ⟨⟨x', _⟩, ⟨y', _⟩, ⟨z', _⟩⟩
          rw [GridDims.neighbor_negX] at h2; split_ifs at h2
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h2; dsimp only; omega
        · rw [ite_eq_right h2] at hne1
          by_cases h3 : M.neighbor c₀ .posY = some c
          · rcases c₀ with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨z, _⟩⟩; rcases c with ⟨⟨x', _⟩, ⟨y', _⟩, ⟨z', _⟩⟩
            rw [GridDims.neighbor_posY] at h3; split_ifs at h3
            simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h3; dsimp only; omega
          · rw [ite_eq_right h3] at hne1
            by_cases h4 : M.neighbor c₀ .negY = some c
            · rcases c₀ with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨z, _⟩⟩; rcases c with ⟨⟨x', _⟩, ⟨y', _⟩, ⟨z', _⟩⟩
              rw [GridDims.neighbor_negY] at h4; split_ifs at h4
              simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h4; dsimp only; omega
            · rw [ite_eq_right h4] at hne1
              exact absurd rfl hne1
  have hle3 := minBBoxExtent_le_of_bounds
    (fun c hc ↦ (hbound c hc).1) (fun c hc ↦ (hbound c hc).2.1) (fun c hc ↦ (hbound c hc).2.2)
  refine hle3.trans ?_
  omega

/-- `xorTileConstraint` has bounded TACCL (`L = 3`). -/
theorem xor_hasBoundedTACCL : HasBoundedTACCL xorTileConstraint BoundaryCond.free :=
  ⟨3, xor_tacclBlock_le_three⟩

/-- Map a Boolean edge bit into `ZMod 2`. -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private lemma xorTile_zmod2_sum_zero (t : XorTile) :
    boolToZMod2 t.north + boolToZMod2 t.south + boolToZMod2 t.east + boolToZMod2 t.west = 0 := by
  rcases t with ⟨n, s, e⟩
  cases n <;> cases s <;> cases e <;> decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma sum_fin_telescope_zmod2 :
    ∀ {n : ℕ} (hn : 0 < n) (a b : Fin n → ZMod 2),
      (∀ i : Fin n, ∀ h : i.val + 1 < n, a i = b ⟨i.val + 1, h⟩) →
      (∑ i : Fin n, (a i + b i)) = b ⟨0, hn⟩ + a ⟨n - 1, by omega⟩ := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
      intro _ a b hmatch
      cases m with
      | zero =>
          simp
          ring
      | succ k =>
          rw [Fin.sum_univ_castSucc]
          have ih' := ih (Nat.zero_lt_succ k)
            (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
            (fun i hi ↦ hmatch i.castSucc (by exact Nat.lt_succ_of_lt hi))
          simp only [Nat.add_sub_cancel] at ih' ⊢
          rw [ih']
          have hlast :
              a (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc = b (Fin.last (k + 1)) := by
            exact hmatch (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc (Nat.lt_succ_self (k + 1))
          have hzero : b ((⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc) =
              b ⟨0, Nat.zero_lt_succ (k + 1)⟩ := rfl
          have hlastFin :
              (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
          rw [hzero, hlast, hlastFin]
          have hcancel : b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ +
              (a ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ + b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
              a ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
            calc
              b ⟨k + 1, _⟩ + (a ⟨k + 1, _⟩ + b ⟨k + 1, _⟩) =
                  (b ⟨k + 1, _⟩ + b ⟨k + 1, _⟩) + a ⟨k + 1, _⟩ := by ring
              _ = 0 + a ⟨k + 1, _⟩ := by rw [zmod2_add_self]
              _ = a ⟨k + 1, _⟩ := zero_add _
          calc
            b ⟨0, _⟩ + b ⟨k + 1, _⟩ + (a ⟨k + 1, _⟩ + b ⟨k + 1, _⟩) =
                b ⟨0, _⟩ + (b ⟨k + 1, _⟩ + (a ⟨k + 1, _⟩ + b ⟨k + 1, _⟩)) := by ring
            _ = b ⟨0, _⟩ + a ⟨k + 1, _⟩ := by rw [hcancel]

/-- **Global Boundary Parity Conservation Theorem** (`main.tex:675-678, 996-1005`): in EVERY valid
2D realization `σ` of `xorTileConstraint` on any positive grid `⟨nx, ny, 1⟩`, the XOR (`ZMod 2`
sum) of all outer boundary edge bits equals `0`. -/
theorem xor_boundary_parity_zero {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny)
    {σ : Cell ⟨nx, ny, 1⟩ → XorTile}
    (hVal : IsValidRealization xorTileConstraint BoundaryCond.free σ) :
    (∑ x : Fin nx,
        boolToZMod2 (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, ⟨0, Nat.one_pos⟩)).north) +
    (∑ x : Fin nx, boolToZMod2 (σ (x, ⟨0, hy⟩, ⟨0, Nat.one_pos⟩)).south) +
    (∑ y : Fin ny,
        boolToZMod2 (σ (⟨nx - 1, Nat.sub_lt hx Nat.one_pos⟩, y, ⟨0, Nat.one_pos⟩)).east) +
    (∑ y : Fin ny, boolToZMod2 (σ (⟨0, hx⟩, y, ⟨0, Nat.one_pos⟩)).west) = 0 := by
  have hVal' := isValidRealization_free_iff.mp hVal
  let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
  have hTotal : (∑ x : Fin nx, ∑ y : Fin ny,
      (boolToZMod2 (σ (x, y, z0)).north + boolToZMod2 (σ (x, y, z0)).south +
       boolToZMod2 (σ (x, y, z0)).east + boolToZMod2 (σ (x, y, z0)).west)) = 0 := by
    simp [xorTile_zmod2_sum_zero]
  have hVert : ∀ x : Fin nx,
      (∑ y : Fin ny, (boolToZMod2 (σ (x, y, z0)).north + boolToZMod2 (σ (x, y, z0)).south)) =
      boolToZMod2 (σ (x, ⟨0, hy⟩, z0)).south +
        boolToZMod2 (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0)).north := fun x ↦ by
    refine sum_fin_telescope_zmod2 hy _ _ fun y hylt ↦ ?_
    have hnb : (⟨nx, ny, 1⟩ : GridDims).neighbor (x, y, z0) .posY =
        some (x, ⟨y.val + 1, hylt⟩, z0) := by
      rw [GridDims.neighbor_posY, dite_eq_left hylt]
    have hall := hVal' (x, y, z0) .posY (x, ⟨y.val + 1, hylt⟩, z0) hnb
    have heq : (σ (x, y, z0)).north = (σ (x, ⟨y.val + 1, hylt⟩, z0)).south := by
      simpa [xorTileConstraint] using hall
    rw [heq]
  have hHoriz : ∀ y : Fin ny,
      (∑ x : Fin nx, (boolToZMod2 (σ (x, y, z0)).east + boolToZMod2 (σ (x, y, z0)).west)) =
      boolToZMod2 (σ (⟨0, hx⟩, y, z0)).west +
        boolToZMod2 (σ (⟨nx - 1, Nat.sub_lt hx Nat.one_pos⟩, y, z0)).east := fun y ↦ by
    refine sum_fin_telescope_zmod2 hx _ _ fun x hxlt ↦ ?_
    have hnb : (⟨nx, ny, 1⟩ : GridDims).neighbor (x, y, z0) .posX =
        some (⟨x.val + 1, hxlt⟩, y, z0) := by
      rw [GridDims.neighbor_posX, dite_eq_left hxlt]
    have hall := hVal' (x, y, z0) .posX (⟨x.val + 1, hxlt⟩, y, z0) hnb
    have heq : (σ (x, y, z0)).east = (σ (⟨x.val + 1, hxlt⟩, y, z0)).west := by
      simpa [xorTileConstraint] using hall
    rw [heq]
  have hSplit :
      (∑ x : Fin nx, ∑ y : Fin ny,
        (boolToZMod2 (σ (x, y, z0)).north + boolToZMod2 (σ (x, y, z0)).south +
         boolToZMod2 (σ (x, y, z0)).east + boolToZMod2 (σ (x, y, z0)).west)) =
      (∑ x : Fin nx, (boolToZMod2 (σ (x, ⟨0, hy⟩, z0)).south +
        boolToZMod2 (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0)).north)) +
      (∑ y : Fin ny, (boolToZMod2 (σ (⟨0, hx⟩, y, z0)).west +
        boolToZMod2 (σ (⟨nx - 1, Nat.sub_lt hx Nat.one_pos⟩, y, z0)).east)) := by
    have hrearr :
        (∑ x : Fin nx, ∑ y : Fin ny,
          (boolToZMod2 (σ (x, y, z0)).north + boolToZMod2 (σ (x, y, z0)).south +
           boolToZMod2 (σ (x, y, z0)).east + boolToZMod2 (σ (x, y, z0)).west)) =
        (∑ x : Fin nx, ∑ y : Fin ny,
          (boolToZMod2 (σ (x, y, z0)).north + boolToZMod2 (σ (x, y, z0)).south)) +
        (∑ x : Fin nx, ∑ y : Fin ny,
          (boolToZMod2 (σ (x, y, z0)).east + boolToZMod2 (σ (x, y, z0)).west)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hrearr, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y ↦ boolToZMod2 (σ (x, y, z0)).east + boolToZMod2 (σ (x, y, z0)).west)]
    simp only [hVert, hHoriz]
  rw [hSplit, Finset.sum_add_distrib, Finset.sum_add_distrib] at hTotal
  have hComm :
      (∑ x : Fin nx,
          boolToZMod2 (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0)).north) +
      (∑ x : Fin nx, boolToZMod2 (σ (x, ⟨0, hy⟩, z0)).south) +
      (∑ y : Fin ny,
          boolToZMod2 (σ (⟨nx - 1, Nat.sub_lt hx Nat.one_pos⟩, y, z0)).east) +
      (∑ y : Fin ny, boolToZMod2 (σ (⟨0, hx⟩, y, z0)).west) =
      ((∑ x : Fin nx, boolToZMod2 (σ (x, ⟨0, hy⟩, z0)).south) +
        (∑ x : Fin nx,
          boolToZMod2 (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0)).north)) +
      ((∑ y : Fin ny, boolToZMod2 (σ (⟨0, hx⟩, y, z0)).west) +
        (∑ y : Fin ny,
          boolToZMod2 (σ (⟨nx - 1, Nat.sub_lt hx Nat.one_pos⟩, y, z0)).east)) := by
    ring
  exact hComm.trans hTotal

/-- Boundary-restricted domain state on `⟨nx, ny, 1⟩` with all outer edges forced to `false`
except `north = true` at top-left `(0, ny - 1)` and `south` left unconstrained at bottom-right
`(nx - 1, 0)`. -/
def xorOpenBoundaryState (nx ny : ℕ) : DomainState ⟨nx, ny, 1⟩ XorTile :=
  fun c ↦ Finset.univ.filter fun t : XorTile ↦
    (c.1.val = 0 → t.west = false) ∧
    (c.1.val + 1 = nx → t.east = false) ∧
    (c.2.1.val + 1 = ny → t.north = decide (c.1.val = 0)) ∧
    (c.2.1.val = 0 → c.1.val + 1 ≠ nx → t.south = false)

/-- Boundary-restricted domain state obtained from `xorOpenBoundaryState` by additionally forcing
`south = false` at bottom-right `(nx - 1, 0)`, creating odd total boundary parity (`1`). -/
def xorClosedBoundaryState (nx ny : ℕ) : DomainState ⟨nx, ny, 1⟩ XorTile :=
  fun c ↦ Finset.univ.filter fun t : XorTile ↦
    (c.1.val = 0 → t.west = false) ∧
    (c.1.val + 1 = nx → t.east = false) ∧
    (c.2.1.val + 1 = ny → t.north = decide (c.1.val = 0)) ∧
    (c.2.1.val = 0 → t.south = false)

/-- Every cell of `xorClosedBoundaryState nx ny` (`2 ≤ nx, 2 ≤ ny`) has at most 2 outer boundary
faces, leaving at least 2 free edges, so `xorClosedBoundaryState` is **100% Arc Consistent** and
non-contradictory. -/
theorem xorClosedBoundaryState_isArcConsistent {nx ny : ℕ} (hx : 2 ≤ nx) (hy : 2 ≤ ny) :
    IsArcConsistent xorTileConstraint BoundaryCond.free (xorClosedBoundaryState nx ny) ∧
    ¬ IsContradictory (xorClosedBoundaryState nx ny) := by
  have hAC :
      IsArcConsistent xorTileConstraint BoundaryCond.free (xorClosedBoundaryState nx ny) := by
    rw [isArcConsistent_iff]
    intro c t _ d
    rw [hasSupportFrom_free_iff]
    cases hnb : (⟨nx, ny, 1⟩ : GridDims).neighbor c d with
    | none => trivial
    | some c' =>
        rcases c with ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩
        rcases c' with ⟨⟨x', hxl'⟩, ⟨y', hyl'⟩, ⟨z', hzl'⟩⟩
        dsimp only at hxl hyl hzl hxl' hyl' hzl'
        cases d <;> simp only [GridDims.neighbor_posX, GridDims.neighbor_negX,
          GridDims.neighbor_posY, GridDims.neighbor_negY, GridDims.neighbor_posZ,
          GridDims.neighbor_negZ] at hnb <;> split_ifs at hnb <;>
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hnb
        · -- `d = posX`: `x' = x + 1 > 0`, so `west` of `c'` is unconstrained.
          let n' : Bool := if y' + 1 = ny then decide (x' = 0) else t.east
          let s' : Bool := if y' + 1 = ny then xor (decide (x' = 0)) t.east else false
          let t' : XorTile := ⟨n', s', false⟩
          have ht'w : t'.west = t.east := by
            dsimp only [XorTile.west, t', n', s']
            by_cases htop : y' + 1 = ny
            · rw [ite_eq_left htop, ite_eq_left htop]
              cases decide (x' = 0) <;> cases t.east <;> rfl
            · rw [ite_eq_right htop, ite_eq_right htop]
              cases t.east <;> rfl
          refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
            by simp [xorTileConstraint, ht'w]⟩
          · intro h0; dsimp only at h0; omega
          · intro _; rfl
          · intro htop; dsimp only [t', n'] at htop ⊢; rw [ite_eq_left htop]
          · intro hbot
            dsimp only [t', s'] at hbot ⊢
            rw [ite_eq_right (by omega : y' + 1 ≠ ny)]
        · -- `d = negX`: `x' + 1 < nx`, so `east` of `c'` is unconstrained.
          let n' : Bool := if y' + 1 = ny then decide (x' = 0) else t.west
          let s' : Bool := if y' + 1 = ny then xor (decide (x' = 0)) t.west else false
          let t' : XorTile := ⟨n', s', t.west⟩
          have ht'w : t'.west = false := by
            rcases t with ⟨tn, ts, te⟩
            dsimp only [XorTile.west, t', n', s']
            by_cases htop : y' + 1 = ny
            · rw [ite_eq_left htop, ite_eq_left htop]
              cases decide (x' = 0) <;> cases tn <;> cases ts <;> cases te <;> rfl
            · rw [ite_eq_right htop, ite_eq_right htop]
              cases tn <;> cases ts <;> cases te <;> rfl
          refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
            by simp [xorTileConstraint, t']⟩
          · intro _; exact ht'w
          · intro hright; dsimp only at hright; omega
          · intro htop; dsimp only [t', n'] at htop ⊢; rw [ite_eq_left htop]
          · intro hbot
            dsimp only [t', s'] at hbot ⊢
            rw [ite_eq_right (by omega : y' + 1 ≠ ny)]
        · -- `d = posY`: `y' = y + 1 > 0`, so `south` of `c'` is unconstrained.
          let e' : Bool := if x' = 0 then xor (decide (x' = 0)) t.north else false
          let t' : XorTile := ⟨decide (x' = 0), t.north, e'⟩
          refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
            by simp [xorTileConstraint, t']⟩
          · intro h0
            dsimp only [XorTile.west, t', e'] at h0 ⊢
            rw [ite_eq_left h0]
            cases decide (x' = 0) <;> cases t.north <;> rfl
          · intro hright
            dsimp only [t', e'] at hright ⊢
            rw [ite_eq_right (by omega : x' ≠ 0)]
          · intro _; rfl
          · intro hbot; dsimp only at hbot; omega
        · -- `d = negY`: `y' + 1 < ny`, so `north` of `c'` is unconstrained.
          let e' : Bool := if x' = 0 then t.south else false
          let t' : XorTile := ⟨t.south, false, e'⟩
          refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
            by simp [xorTileConstraint, t']⟩
          · intro h0
            dsimp only [XorTile.west, t', e'] at h0 ⊢
            rw [ite_eq_left h0]
            cases t.south <;> rfl
          · intro hright
            dsimp only [t', e'] at hright ⊢
            rw [ite_eq_right (by omega : x' ≠ 0)]
          · intro htop; dsimp only at htop; omega
          · intro _; rfl
        · omega
        · omega
  refine ⟨hAC, not_isContradictory_iff.mpr fun ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩ ↦ ?_⟩
  dsimp only at hxl hyl hzl
  let n' : Bool := if y + 1 = ny then decide (x = 0) else false
  let e' : Bool := if x = 0 then n' else false
  let t' : XorTile := ⟨n', false, e'⟩
  refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩⟩
  · intro h0
    dsimp only [XorTile.west, t', e'] at h0 ⊢
    rw [ite_eq_left h0]
    cases n' <;> rfl
  · intro hright
    dsimp only [t', e'] at hright ⊢
    rw [ite_eq_right (by omega : x ≠ 0)]
  · intro htop; dsimp only [t', n'] at htop ⊢; rw [ite_eq_left htop]
  · intro _; rfl

/-- **Global contradiction invisible to arc consistency** (`main.tex:675-678, 996-1005`):
for EVERY `2 ≤ nx, 2 ≤ ny`, `xorClosedBoundaryState nx ny` is 100% arc consistent and
non-contradictory, yet admits **zero** compatible valid CBTG realizations. -/
theorem xor_arcConsistent_yet_unsatisfiable {nx ny : ℕ} (hx : 2 ≤ nx) (hy : 2 ≤ ny) :
    IsArcConsistent xorTileConstraint BoundaryCond.free (xorClosedBoundaryState nx ny) ∧
    ¬ IsContradictory (xorClosedBoundaryState nx ny) ∧
    ¬ ∃ σ : Cell ⟨nx, ny, 1⟩ → XorTile,
      IsValidRealization xorTileConstraint BoundaryCond.free σ ∧
      RealizationCompatible (xorClosedBoundaryState nx ny) σ := by
  obtain ⟨hAC, hNC⟩ := xorClosedBoundaryState_isArcConsistent hx hy
  refine ⟨hAC, hNC, ?_⟩
  rintro ⟨σ, hVal, hComp⟩
  have hComp' := realizationCompatible_iff.mp hComp
  have hx0 : 0 < nx := Nat.lt_of_lt_of_le (by decide) hx
  have hy0 : 0 < ny := Nat.lt_of_lt_of_le (by decide) hy
  let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
  have hPar := xor_boundary_parity_zero hx0 hy0 hVal
  have hNorth : (∑ x : Fin nx,
      boolToZMod2 (σ (x, ⟨ny - 1, Nat.sub_lt hy0 Nat.one_pos⟩, z0)).north) = 1 := by
    rw [Finset.sum_eq_single (⟨0, hx0⟩ : Fin nx)]
    · have hmem := Finset.mem_filter.mp
        (hComp' (⟨0, hx0⟩, ⟨ny - 1, Nat.sub_lt hy0 Nat.one_pos⟩, z0))
      have hn : (σ (⟨0, hx0⟩, ⟨ny - 1, Nat.sub_lt hy0 Nat.one_pos⟩, z0)).north = true := by
        simpa using hmem.2.2.2.1 (by dsimp only; omega)
      rw [hn]; rfl
    · intro x _ hxne
      have hmem := Finset.mem_filter.mp
        (hComp' (x, ⟨ny - 1, Nat.sub_lt hy0 Nat.one_pos⟩, z0))
      have hxne0 : x.val ≠ 0 := fun h0 ↦ hxne (Fin.ext h0)
      have hn : (σ (x, ⟨ny - 1, Nat.sub_lt hy0 Nat.one_pos⟩, z0)).north = false := by
        simpa [hxne0] using hmem.2.2.2.1 (by dsimp only; omega)
      rw [hn]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSouth : (∑ x : Fin nx,
      boolToZMod2 (σ (x, ⟨0, hy0⟩, z0)).south) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hmem := Finset.mem_filter.mp (hComp' (x, ⟨0, hy0⟩, z0))
    have hs : (σ (x, ⟨0, hy0⟩, z0)).south = false := hmem.2.2.2.2 rfl
    rw [hs]; rfl
  have hEast : (∑ y : Fin ny,
      boolToZMod2 (σ (⟨nx - 1, Nat.sub_lt hx0 Nat.one_pos⟩, y, z0)).east) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hmem := Finset.mem_filter.mp
      (hComp' (⟨nx - 1, Nat.sub_lt hx0 Nat.one_pos⟩, y, z0))
    have he : (σ (⟨nx - 1, Nat.sub_lt hx0 Nat.one_pos⟩, y, z0)).east = false :=
      hmem.2.2.1 (by dsimp only; omega)
    rw [he]; rfl
  have hWest : (∑ y : Fin ny,
      boolToZMod2 (σ (⟨0, hx0⟩, y, z0)).west) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hmem := Finset.mem_filter.mp (hComp' (⟨0, hx0⟩, y, z0))
    have hw : (σ (⟨0, hx0⟩, y, z0)).west = false := hmem.2.1 rfl
    rw [hw]; rfl
  rw [hNorth, hSouth, hEast, hWest] at hPar
  simp at hPar

/-- **Bounded TACCL does not imply bounded correlation length** (`main.tex:675-678, 996-1005`):
for EVERY `2 ≤ nx, 2 ≤ ny`, `xorTileConstraint` has `TACCL ≤ 3`, yet under `xorOpenBoundaryState`:
1. `xorOpenBoundaryState` is 100% arc consistent and retains BOTH `south = false` and `south = true`
   at the bottom-right corner `(nx - 1, 0)`;
2. a compatible valid realization exists (explicit L-path from top-left to bottom-right);
3. EVERY compatible valid realization forces `south = true` at `(nx - 1, 0)` (correlation across
   arbitrarily large distance `(nx - 1) + (ny - 1)`). -/
theorem xor_unbounded_boundary_correlation {nx ny : ℕ} (hx : 2 ≤ nx) (hy : 2 ≤ ny) :
    let br : Cell ⟨nx, ny, 1⟩ :=
      (⟨nx - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hx) Nat.one_pos⟩,
       ⟨0, Nat.lt_of_lt_of_le (by decide) hy⟩, ⟨0, Nat.one_pos⟩)
    HasBoundedTACCL xorTileConstraint BoundaryCond.free ∧
    IsArcConsistent xorTileConstraint BoundaryCond.free (xorOpenBoundaryState nx ny) ∧
    (∃ t₀ ∈ xorOpenBoundaryState nx ny br, t₀.south = false) ∧
    (∃ t₁ ∈ xorOpenBoundaryState nx ny br, t₁.south = true) ∧
    (∃ σ : Cell ⟨nx, ny, 1⟩ → XorTile,
      IsValidRealization xorTileConstraint BoundaryCond.free σ ∧
      RealizationCompatible (xorOpenBoundaryState nx ny) σ) ∧
    (∀ σ : Cell ⟨nx, ny, 1⟩ → XorTile,
      IsValidRealization xorTileConstraint BoundaryCond.free σ →
      RealizationCompatible (xorOpenBoundaryState nx ny) σ →
      (σ br).south = true) := by
  dsimp only
  let br : Cell ⟨nx, ny, 1⟩ :=
    (⟨nx - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hx) Nat.one_pos⟩,
     ⟨0, Nat.lt_of_lt_of_le (by decide) hy⟩, ⟨0, Nat.one_pos⟩)
  have hClosedSub : xorClosedBoundaryState nx ny ≤ xorOpenBoundaryState nx ny := by
    intro c t ht
    rw [xorClosedBoundaryState, Finset.mem_filter] at ht
    rw [xorOpenBoundaryState, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ht.2.1, ht.2.2.1, ht.2.2.2.1, fun h0 _ ↦ ht.2.2.2.2 h0⟩
  have hACClosed := (xorClosedBoundaryState_isArcConsistent hx hy).1
  have hACOpen : IsArcConsistent xorTileConstraint BoundaryCond.free
      (xorOpenBoundaryState nx ny) := by
    rw [isArcConsistent_iff]
    intro c t ht d
    by_cases hbr : c = br
    · subst hbr
      rw [hasSupportFrom_free_iff]
      cases hnb : (⟨nx, ny, 1⟩ : GridDims).neighbor br d with
      | none => trivial
      | some c' =>
          rcases c' with ⟨⟨x', hxl'⟩, ⟨y', hyl'⟩, ⟨z', hzl'⟩⟩
          dsimp only at hxl' hyl' hzl'
          cases d <;> simp only [GridDims.neighbor_posX, GridDims.neighbor_negX,
            GridDims.neighbor_posY, GridDims.neighbor_negY, GridDims.neighbor_posZ,
            GridDims.neighbor_negZ, br] at hnb <;> split_ifs at hnb <;>
            simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hnb
          · omega
          · let t' : XorTile := ⟨t.west, false, t.west⟩
            refine ⟨t', hClosedSub _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩),
              by simp [xorTileConstraint, t']⟩
            · intro _; rcases t with ⟨tn, ts, te⟩
              dsimp only [XorTile.west, t']; cases tn <;> cases ts <;> cases te <;> rfl
            · intro hr; dsimp only at hr; omega
            · intro htop; dsimp only at htop; omega
            · intro _; rfl
          · let t' : XorTile := ⟨decide (x' = 0), t.north, false⟩
            refine ⟨t', hClosedSub _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩),
              by simp [xorTileConstraint, t']⟩
            · intro h0; dsimp only at h0; omega
            · intro _; rfl
            · intro _; rfl
            · intro hbot; dsimp only at hbot; omega
          · omega
          · omega
          · omega
    · have htClosed : t ∈ xorClosedBoundaryState nx ny c := by
        rw [xorOpenBoundaryState, Finset.mem_filter] at ht
        rw [xorClosedBoundaryState, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ht.2.1, ht.2.2.1, ht.2.2.2.1, fun hy0 ↦ ?_⟩
        apply ht.2.2.2.2 hy0
        intro hxlast
        apply hbr
        rcases c with ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩, ⟨cz, hcz⟩⟩
        dsimp only at hcx hcy hcz hy0 hxlast
        exact Prod.ext (Fin.ext (show cx = nx - 1 by omega))
          (Prod.ext (Fin.ext hy0) (Fin.ext (show cz = 0 by omega)))
      exact ((isArcConsistent_iff.mp hACClosed) c t htClosed d).mono hClosedSub
  -- Explicit L-path realization from `(0, ny - 1)` down column `0` to `(0, 0)` and right along
  -- row `0` to `(nx - 1, 0)`, exiting south at `br`.
  let σL : Cell ⟨nx, ny, 1⟩ → XorTile := fun ⟨⟨x, _⟩, ⟨y, _⟩, _⟩ ↦
    if x = 0 then
      if y = 0 then ⟨true, false, true⟩
      else ⟨true, true, false⟩
    else if y = 0 then
      if x + 1 = nx then ⟨false, true, false⟩
      else ⟨false, false, true⟩
    else ⟨false, false, false⟩
  have hσL_valid : IsValidRealization xorTileConstraint BoundaryCond.free σL := by
    rw [isValidRealization_free_iff]
    intro ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩ d ⟨⟨x', hxl'⟩, ⟨y', hyl'⟩, ⟨z', hzl'⟩⟩ hnb
    dsimp only at hxl hyl hzl hxl' hyl' hzl'
    cases d <;> simp only [GridDims.neighbor_posX, GridDims.neighbor_negX,
      GridDims.neighbor_posY, GridDims.neighbor_negY, GridDims.neighbor_posZ,
      GridDims.neighbor_negZ] at hnb <;> split_ifs at hnb <;>
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hnb
    · simp only [xorTileConstraint, σL, XorTile.west]
      split_ifs <;> first | rfl | omega
    · simp only [xorTileConstraint, σL, XorTile.west]
      split_ifs <;> first | rfl | omega
    · simp only [xorTileConstraint, σL]
      split_ifs <;> first | rfl | omega
    · simp only [xorTileConstraint, σL]
      split_ifs <;> first | rfl | omega
    · omega
    · omega
  have hσL_comp : RealizationCompatible (xorOpenBoundaryState nx ny) σL := by
    rw [realizationCompatible_iff]
    intro ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩
    dsimp only at hxl hyl hzl
    rw [xorOpenBoundaryState, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro h0; dsimp only [σL, XorTile.west] at h0 ⊢; split_ifs <;> rfl
    · intro hlast; dsimp only [σL] at hlast ⊢; split_ifs <;> first | rfl | omega
    · intro htop; dsimp only [σL] at htop ⊢; split_ifs <;> simp_all
    · intro hy0 hne; dsimp only [σL] at hy0 hne ⊢; split_ifs <;> rfl
  refine ⟨xor_hasBoundedTACCL, hACOpen,
    ⟨⟨false, false, false⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h ↦ by dsimp only [br] at h; omega, fun _ ↦ rfl,
      fun h ↦ by dsimp only [br] at h; omega, fun _ h ↦ by dsimp only [br] at h; omega⟩, rfl⟩,
    ⟨⟨true, true, false⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h ↦ by dsimp only [br] at h; omega, fun _ ↦ rfl,
      fun h ↦ by dsimp only [br] at h; omega, fun _ h ↦ by dsimp only [br] at h; omega⟩, rfl⟩,
    ⟨σL, hσL_valid, hσL_comp⟩, ?_⟩
  intro σ hVal hComp
  by_contra hnot
  have hsFalse : (σ br).south = false := Bool.eq_false_iff.mpr hnot
  have hCompClosed : RealizationCompatible (xorClosedBoundaryState nx ny) σ := by
    rw [realizationCompatible_iff]
    intro c
    have hc := Finset.mem_filter.mp ((realizationCompatible_iff.mp hComp) c)
    rw [xorClosedBoundaryState, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun hy0 ↦ ?_⟩
    by_cases hxlast : c.1.val + 1 = nx
    · have hceq : c = br := by
        rcases c with ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩, ⟨cz, hcz⟩⟩
        dsimp only at hcx hcy hcz hy0 hxlast
        exact Prod.ext (Fin.ext (show cx = nx - 1 by omega))
          (Prod.ext (Fin.ext hy0) (Fin.ext (show cz = 0 by omega)))
      rw [hceq]; exact hsFalse
    · exact hc.2.2.2.2 hy0 hxlast
  exact (xor_arcConsistent_yet_unsatisfiable hx hy).2.2 ⟨σ, hVal, hCompClosed⟩

/-- **Joint non-vacuity witness for `unboundedCorrLength_of_unboundedTACCL_of_globallyConsistent`**:
the 2-tile `eqTileConstraint` model is solvable and initially globally consistent on every positive
grid `M`, has unbounded TACCL (`k ≤ tacclBlock` on `⟨k, k, 1⟩`), and consequently has unbounded
semantic correlation length. -/
theorem eqTile_globallyConsistent_unboundedTACCL :
    (∀ M : GridDims, M.IsPositive → CBTGSolvable eqTileConstraint BoundaryCond.free M) ∧
    (∀ M : GridDims, M.IsPositive →
      IsInitiallyGloballyConsistent eqTileConstraint BoundaryCond.free M) ∧
    HasUnboundedTACCL eqTileConstraint BoundaryCond.free ∧
    HasUnboundedCorrLength eqTileConstraint BoundaryCond.free := by
  have hSolv : ∀ M : GridDims, M.IsPositive → CBTGSolvable eqTileConstraint BoundaryCond.free M :=
    fun M _ ↦ cbtgSolvable_iff.mpr ⟨fun _ ↦ 0, eqTileConstraint_const_valid M 0⟩
  have hGC : ∀ M : GridDims, M.IsPositive →
      IsInitiallyGloballyConsistent eqTileConstraint BoundaryCond.free M :=
    fun M _ c t _ ↦ ⟨fun _ ↦ t, eqTileConstraint_const_valid M t, rfl⟩
  have hUnbTACCL : HasUnboundedTACCL eqTileConstraint BoundaryCond.free := by
    intro ⟨L, hL⟩
    let k := max L 1 + 1
    have hk : 2 ≤ k := by omega
    let M : GridDims := ⟨k, k, 1⟩
    have hM : M.IsPositive :=
      ⟨Nat.lt_of_lt_of_le (by decide) hk, Nat.lt_of_lt_of_le (by decide) hk, Nat.one_pos⟩
    have hBase : tacclBaseState eqTileConstraint BoundaryCond.free M =
        indeterminateState M (Fin 2) := by
      funext c
      apply Finset.eq_univ_iff_forall.mpr
      intro t
      have hComp := propagate_sound (pinned := ∅) (eqTileConstraint_const_valid M t)
        (realizationCompatible_iff.mpr fun _ ↦ Finset.mem_univ _)
      exact (realizationCompatible_iff.mp hComp) c
    have hSubAll : ∀ c : Cell M,
        tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 c ⊆ {0} := by
      have hAC' := isArcConsistent_iff.mp (propagate_isArcConsistent
        eqTileConstraint BoundaryCond.free
        (resolveCell (tacclBaseState eqTileConstraint BoundaryCond.free M) (M.center hM) 0))
      have hStep : ∀ {u v : Cell M} {d : Dir}, M.neighbor u d = some v →
          tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 u ⊆ {0} →
          tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 v ⊆ {0} := by
        intro u v d hnb hu t ht
        have hnbOpp : M.neighbor v d.opp = some u := (M.neighbor_eq_some_iff u v d).mp hnb
        have hsup := hAC' v t ht d.opp
        rw [hasSupportFrom_free_iff, hnbOpp] at hsup
        rcases hsup with ⟨t', ht', hall⟩
        have ht'0 : t' = 0 := Finset.mem_singleton.mp (hu ht')
        have heq : t = t' := (eqTileConstraint_allowed_iff d.opp t t').mp hall
        exact Finset.mem_singleton.mpr (heq.trans ht'0)
      have hc0 : tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 (M.center hM) ⊆ {0} := by
        have hle := propagate_le eqTileConstraint BoundaryCond.free ∅
          (resolveCell (tacclBaseState eqTileConstraint BoundaryCond.free M) (M.center hM) 0)
          (M.center hM)
        rw [resolveCell_self] at hle
        exact hle
      have hAlongNat : ∀ {n : ℕ} (P : Fin n → Prop),
          (∀ i j : Fin n, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → P i → P j) →
          ∀ a b : Fin n, P a → P b := by
        intro n P hAdj a b ha
        have hwalk : ∀ d : ℕ, ∀ x : Fin n,
            (if x.val ≤ b.val then b.val - x.val else x.val - b.val) = d → P x → P b := by
          intro d; induction d with
          | zero =>
              intro x h0 hx
              exact (Fin.ext (by split_ifs at h0 <;> omega) : x = b) ▸ hx
          | succ d ih =>
              intro x hd hx
              by_cases hle : x.val ≤ b.val
              · rw [ite_eq_left hle] at hd
                let x' : Fin n := ⟨x.val + 1, by have := b.isLt; omega⟩
                have hx' : P x' := hAdj x x' (Or.inl rfl) hx
                refine ih x' ?_ hx'
                have hle' : x'.val ≤ b.val := by change x.val + 1 ≤ b.val; omega
                rw [ite_eq_left hle']; change b.val - (x.val + 1) = d; omega
              · rw [ite_eq_right hle] at hd
                let x' : Fin n := ⟨x.val - 1, by have := x.isLt; omega⟩
                have hx' : P x' := hAdj x x' (Or.inr (by change x.val - 1 + 1 = x.val; omega)) hx
                by_cases hxy : x'.val ≤ b.val
                · have hxy' : x.val - 1 ≤ b.val := hxy
                  exact (Fin.ext (show x.val - 1 = b.val by omega) : x' = b) ▸ hx'
                · refine ih x' ?_ hx'
                  rw [ite_eq_right hxy]; change (x.val - 1) - b.val = d; omega
        exact hwalk _ a rfl ha
      intro ⟨x, y, z⟩
      rcases hctr : M.center hM with ⟨x₀, y₀, z₀⟩
      rw [hctr] at hc0
      have h1 : tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 (x, y₀, z₀) ⊆ {0} :=
        hAlongNat (fun a : Fin M.nx ↦
            tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 (a, y₀, z₀) ⊆ {0})
          (fun i j hij ↦ by
            rcases hij with hinc | hdec
            · refine hStep (d := .posX) ?_
              rw [GridDims.neighbor_posX, dite_eq_left (hinc ▸ j.isLt)]
              congr 1; exact Prod.ext (Fin.ext hinc) (Prod.ext rfl rfl)
            · refine hStep (d := .negX) ?_
              rw [GridDims.neighbor_negX, dite_eq_left (by omega : 0 < i.val)]
              congr 1
              exact Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) (Prod.ext rfl rfl))
          x₀ x hc0
      have h2 : tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 (x, y, z₀) ⊆ {0} :=
        hAlongNat (fun b : Fin M.ny ↦
            tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 (x, b, z₀) ⊆ {0})
          (fun i j hij ↦ by
            rcases hij with hinc | hdec
            · refine hStep (d := .posY) ?_
              rw [GridDims.neighbor_posY, dite_eq_left (hinc ▸ j.isLt)]
              congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext hinc) rfl)
            · refine hStep (d := .negY) ?_
              rw [GridDims.neighbor_negY, dite_eq_left (by omega : 0 < i.val)]
              congr 1
              exact Prod.ext rfl (Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) rfl))
          y₀ y h1
      exact hAlongNat (fun g : Fin M.nz ↦
          tacclPropagated eqTileConstraint BoundaryCond.free M hM 0 (x, y, g) ⊆ {0})
        (fun i j hij ↦ by
          rcases hij with hinc | hdec
          · refine hStep (d := .posZ) ?_
            rw [GridDims.neighbor_posZ, dite_eq_left (hinc ▸ j.isLt)]
            congr 1; exact Prod.ext rfl (Prod.ext rfl (Fin.ext hinc))
          · refine hStep (d := .negZ) ?_
            rw [GridDims.neighbor_negZ, dite_eq_left (by omega : 0 < i.val)]
            congr 1
            exact Prod.ext rfl (Prod.ext rfl (Fin.ext (show i.val - 1 = j.val by omega))))
        z₀ z h2
    have hAll : tacclAlteredCells eqTileConstraint BoundaryCond.free M hM 0 = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro c
      unfold tacclAlteredCells
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ c, fun heq ↦ ?_⟩
      have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
        hSubAll c (heq ▸ (by rw [hBase]; exact Finset.mem_univ (1 : Fin 2)))
      simp at h1
    have hExtent : k ≤ minBBoxExtent
        (tacclAlteredCells eqTileConstraint BoundaryCond.free M hM 0) := by
      rw [hAll]
      unfold minBBoxExtent
      have hne : (Finset.univ : Finset (Cell M)).Nonempty :=
        ⟨(⟨0, hM.1⟩, ⟨0, hM.2.1⟩, ⟨0, hM.2.2⟩), Finset.mem_univ _⟩
      rw [dite_eq_left hne]
      have hmin0 : (Finset.univ : Finset (Cell M)).inf' hne (fun c ↦ c.1.val) ≤ 0 :=
        Finset.inf'_le (fun c : Cell M ↦ c.1.val)
          (Finset.mem_univ (⟨0, hM.1⟩, ⟨0, hM.2.1⟩, ⟨0, hM.2.2⟩))
      have hmaxk : k - 1 ≤ (Finset.univ : Finset (Cell M)).sup' hne (fun c ↦ c.1.val) :=
        Finset.le_sup' (fun c : Cell M ↦ c.1.val)
          (Finset.mem_univ (⟨k - 1, Nat.sub_lt hM.1 Nat.one_pos⟩, ⟨0, hM.2.1⟩, ⟨0, hM.2.2⟩))
      exact le_trans (by omega) (le_max_left _ _)
    have hge : k ≤ tacclBlock eqTileConstraint BoundaryCond.free M hM :=
      le_trans hExtent (le_trans (Finset.le_sup (f := fun t : Fin 2 ↦
        minBBoxExtent (tacclAlteredCells eqTileConstraint BoundaryCond.free M hM t))
        (Finset.mem_univ 0)) (le_max_right 1 _))
    have hle := hL M hM
    omega
  exact ⟨hSolv, hGC, hUnbTACCL,
    unboundedCorrLength_of_unboundedTACCL_of_globallyConsistent hSolv hGC hUnbTACCL⟩

end Papers.arxiv_2501_14786

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Akitaya, Matias Korman, Frederick
   Stock, "Input-Sensitive Reconfiguration of Sliding Cubes", arXiv:2507.04170,
   https://arxiv.org/abs/2507.04170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04170.Defs
import Mathlib.Data.Finset.Image

/-!
# Exact Soundness Boundary of Algorithm 2 `Fix` Case (iii)

This module formalizes the positive soundness boundary of Case (iii) of Algorithm 2 (`Fix`,
`main.tex:531-536, 598-622`): whenever `2 ≤ m.1 ∨ 2 ≤ m.2.1`,
the column shift and final swaps of lines 532–536 preserve connectivity, execute in exactly
`l1Dist m p + 2` valid moves, and leave the relocated module `(p.1, p.2.1, z₀)` quasi-compact.
Together with `Refutations.lean` (which disproves Case (iii) when `m.1 = 1 ∧ m.2.1 = 1`), this
establishes the exact coordinate boundary of Case (iii).

## Main definitions

* `FixCaseIiiSpec`: exact preconditions of Algorithm 2 Case (iii) (`main.tex:531-536`).

## Main results

* `fix_case_iii_sound_of_ge_two`: full soundness and exact `l1Dist m p + 2` move count for
  `2 ≤ m.1 ∨ 2 ≤ m.2.1`.
* `fix_case_iii_sound_witness`: concrete 14-module non-vacuity witness with `m = (2, 1, 2)`.
-/

public section

namespace Papers.arxiv_2507_04170

/-! ### Private Graph-Separation and Trace Helpers -/

private abbrev AdjIn (D : Config) (x y : Cell) : Prop :=
  x ∈ D ∧ y ∈ D ∧ Adjacent x y

private theorem adjIn_symm {D : Config} {a b : Cell}
    (h : Relation.ReflTransGen (AdjIn D) a b) : Relation.ReflTransGen (AdjIn D) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private theorem adjIn_mono {D₁ D₂ : Config} (hsub : D₁ ⊆ D₂) {a b : Cell}
    (h : Relation.ReflTransGen (AdjIn D₁) a b) : Relation.ReflTransGen (AdjIn D₂) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

private theorem not_isConnected_of_cut {D : Config} (P : Cell → Prop) {v w : Cell}
    (hv : v ∈ D) (hw : w ∈ D) (hPv : P v) (hPw : ¬ P w)
    (hcut : ∀ a ∈ D, ∀ b ∈ D, Adjacent a b → P a → P b) : ¬ IsConnected D := by
  intro hconn
  have hreach := ((isConnected_iff D).mp hconn).2 v hv w hw
  have hpres : ∀ a b, Relation.ReflTransGen (AdjIn D) a b → P a → P b := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hstep ih => exact fun hPa ↦ hcut _ hstep.1 _ hstep.2.1 hstep.2.2 (ih hPa)
  exact hPw (hpres v w hreach hPv)

private theorem adj_dx {x y z : ℤ} : Adjacent (x, y, z) (x + 1, y, z) := by
  simpa using adjacent_step .posX (x, y, z)

private theorem adj_dy {x y z : ℤ} : Adjacent (x, y, z) (x, y + 1, z) := by
  simpa using adjacent_step .posY (x, y, z)

private theorem adj_dz {x y z : ℤ} : Adjacent (x, y, z) (x, y, z + 1) := by
  simpa using adjacent_step .posZ (x, y, z)

private theorem adj_of_l1 {a b : Cell}
    (h : (a.1 - b.1).natAbs + (a.2.1 - b.2.1).natAbs + (a.2.2 - b.2.2).natAbs = 1) :
    Adjacent a b :=
  (adjacent_iff_l1Dist a b).mpr (by rw [l1Dist_eq_sum]; exact h)

private theorem dominates_of_coords {a b : Cell}
    (h : 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2 ∧
      0 ≤ b.1 ∧ b.1 ≤ a.1 ∧ 0 ≤ b.2.1 ∧ b.2.1 ≤ a.2.1 ∧ 0 ≤ b.2.2 ∧ b.2.2 ≤ a.2.2) :
    Dominates a b :=
  (dominates_iff_of_nonneg h.1 h.2.1 h.2.2.1).mpr h.2.2.2

private theorem adjacent_coord_cases {a b : Cell} (h : Adjacent a b) :
    (b = (a.1 + 1, a.2.1, a.2.2)) ∨ (b = (a.1 - 1, a.2.1, a.2.2)) ∨
    (b = (a.1, a.2.1 + 1, a.2.2)) ∨ (b = (a.1, a.2.1 - 1, a.2.2)) ∨
    (b = (a.1, a.2.1, a.2.2 + 1)) ∨ (b = (a.1, a.2.1, a.2.2 - 1)) := by
  obtain ⟨d, rfl⟩ := (adjacent_iff_exists_dir a b).mp h
  cases d <;> simp

/-! ### Section 2: Soundness of Algorithm 2 `Fix` Case (iii) for `2 ≤ m.1 ∨ 2 ≤ m.2.1` -/

/-- Exact preconditions of Case (iii) of Algorithm 2 (`Fix`, `main.tex:531-536, 598-622`), when
`m` is a nonarticulate fixable straggler in an extremal cluster `S` at height `z₀`, every
non-quasi-compact module in `S` already has a lower neighbor (postcondition of `Lower`), `m`
cannot move monotonically in `-m`, `p` is a closest dominated empty cell in the two columns
`(m.1 - 1, m.2.1, ·)` and `(m.1, m.2.1 - 1, ·)`, and `q = (m.1 - 1, m.2.1 - 1, p.2.2)`. -/
def FixCaseIiiSpec (C : Config) (z₀ : ℤ) (S : Config) (m p q : Cell) : Prop :=
  IsConnected C ∧ IsPositiveOrthant C ∧
  IsExtremalCluster C z₀ S ∧ IsFixable C z₀ S m ∧
  ¬ IsQuasiCompactCell C m ∧ IsNonarticulate C m ∧
  (∀ w ∈ S, ¬ IsQuasiCompactCell C w → (w.1, w.2.1, w.2.2 - 1) ∈ C) ∧
  0 < m.1 ∧ 0 < m.2.1 ∧
  (m.1 - 1, m.2.1, z₀) ∈ C ∧ (m.1, m.2.1 - 1, z₀) ∈ C ∧
  (0 < z₀ → (m.1, m.2.1, z₀ - 1) ∈ C) ∧
  ((p.1 = m.1 - 1 ∧ p.2.1 = m.2.1) ∨ (p.1 = m.1 ∧ p.2.1 = m.2.1 - 1)) ∧
  0 ≤ p.2.2 ∧ p.2.2 < z₀ ∧ p ∉ C ∧
  (∀ z : ℤ, p.2.2 < z → z ≤ z₀ → (m.1 - 1, m.2.1, z) ∈ C ∧ (m.1, m.2.1 - 1, z) ∈ C) ∧
  q = (m.1 - 1, m.2.1 - 1, p.2.2)

/-- Unfolding characterization of `FixCaseIiiSpec`. -/
theorem fixCaseIiiSpec_iff (C : Config) (z₀ : ℤ) (S : Config) (m p q : Cell) :
    FixCaseIiiSpec C z₀ S m p q ↔
      IsConnected C ∧ IsPositiveOrthant C ∧
      IsExtremalCluster C z₀ S ∧ IsFixable C z₀ S m ∧
      ¬ IsQuasiCompactCell C m ∧ IsNonarticulate C m ∧
      (∀ w ∈ S, ¬ IsQuasiCompactCell C w → (w.1, w.2.1, w.2.2 - 1) ∈ C) ∧
      0 < m.1 ∧ 0 < m.2.1 ∧
      (m.1 - 1, m.2.1, z₀) ∈ C ∧ (m.1, m.2.1 - 1, z₀) ∈ C ∧
      (0 < z₀ → (m.1, m.2.1, z₀ - 1) ∈ C) ∧
      ((p.1 = m.1 - 1 ∧ p.2.1 = m.2.1) ∨ (p.1 = m.1 ∧ p.2.1 = m.2.1 - 1)) ∧
      0 ≤ p.2.2 ∧ p.2.2 < z₀ ∧ p ∉ C ∧
      (∀ z : ℤ, p.2.2 < z → z ≤ z₀ → (m.1 - 1, m.2.1, z) ∈ C ∧ (m.1, m.2.1 - 1, z) ∈ C) ∧
      q = (m.1 - 1, m.2.1 - 1, p.2.2) :=
  Iff.rfl

/-- Coordinate swap `(x, y, z) ↦ (y, x, z)` used to reduce `2 ≤ m.2.1` to `2 ≤ m.1`. -/
private def swapXY (c : Cell) : Cell := (c.2.1, c.1, c.2.2)

private theorem swapXY_involutive : Function.Involutive swapXY := by
  intro ⟨x, y, z⟩; rfl

private theorem swapXY_injective : Function.Injective swapXY := swapXY_involutive.injective

private theorem adjacent_swapXY {a b : Cell} : Adjacent (swapXY a) (swapXY b) ↔ Adjacent a b := by
  simp only [adjacent_iff_l1Dist, l1Dist_eq_sum, swapXY]
  omega

private theorem l1Dist_swapXY (a b : Cell) : l1Dist (swapXY a) (swapXY b) = l1Dist a b := by
  simp only [l1Dist_eq_sum, swapXY]
  omega

private theorem mem_image_swapXY {C : Config} {c : Cell} :
    c ∈ C.image swapXY ↔ swapXY c ∈ C := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    rwa [swapXY_involutive a]
  · intro h
    exact Finset.mem_image.mpr ⟨swapXY c, h, swapXY_involutive c⟩

private theorem image_swapXY_erase (C : Config) (a : Cell) :
    (C.erase a).image swapXY = (C.image swapXY).erase (swapXY a) := by
  ext c
  simp only [mem_image_swapXY, Finset.mem_erase]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (by rw [heq, swapXY_involutive]), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (by rw [← heq, swapXY_involutive]), h2⟩⟩

private theorem image_swapXY_insert (C : Config) (a : Cell) :
    (insert a C).image swapXY = insert (swapXY a) (C.image swapXY) :=
  Finset.image_insert swapXY a C

private theorem isConnected_image_swapXY {C : Config} (hC : IsConnected C) :
    IsConnected (C.image swapXY) := by
  rw [isConnected_iff] at hC ⊢
  refine ⟨hC.1.image swapXY, fun u hu v hv ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  have hreach := hC.2 a ha b hb
  clear hu hv ha hb
  induction hreach with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨Finset.mem_image_of_mem _ hstep.1,
      Finset.mem_image_of_mem _ hstep.2.1, adjacent_swapXY.mpr hstep.2.2⟩

private theorem isSlide_image_swapXY {C : Config} {a b : Cell} (h : IsSlide C a b) :
    IsSlide (C.image swapXY) (swapXY a) (swapXY b) := by
  obtain ⟨ha, hb, hconn, u, v, hperp, rfl, hva, huva⟩ := (isSlide_iff_dir C a b).mp h
  let sDir : Dir → Dir
    | .posX => .posY | .negX => .negY | .posY => .posX
    | .negY => .negX | .posZ => .posZ | .negZ => .negZ
  have hsStep : ∀ (d : Dir) (c : Cell), swapXY (d.step c) = (sDir d).step (swapXY c) := by
    intro d ⟨x, y, z⟩; cases d <;> simp [sDir, swapXY]
  have hsPerp : (sDir u).Perp (sDir v) := by
    cases u <;> cases v <;> simp [sDir, Dir.perp_iff] at hperp ⊢
  rw [isSlide_iff_dir]
  refine ⟨Finset.mem_image_of_mem _ ha,
    fun hm ↦ hb (by have h' := mem_image_swapXY.mp hm; rwa [swapXY_involutive] at h'),
    by rw [← image_swapXY_erase]; exact isConnected_image_swapXY hconn,
    sDir u, sDir v, hsPerp, hsStep u a,
    by rw [← hsStep]; exact Finset.mem_image_of_mem _ hva,
    by rw [← hsStep, ← hsStep]; exact Finset.mem_image_of_mem _ huva⟩

private theorem isConvexTransition_image_swapXY {C : Config} {a b : Cell}
    (h : IsConvexTransition C a b) :
    IsConvexTransition (C.image swapXY) (swapXY a) (swapXY b) := by
  obtain ⟨ha, hb, hconn, u, v, hperp, huC, hvC, rfl⟩ := (isConvexTransition_iff_dir C a b).mp h
  let sDir : Dir → Dir
    | .posX => .posY | .negX => .negY | .posY => .posX
    | .negY => .negX | .posZ => .posZ | .negZ => .negZ
  have hsStep : ∀ (d : Dir) (c : Cell), swapXY (d.step c) = (sDir d).step (swapXY c) := by
    intro d ⟨x, y, z⟩; cases d <;> simp [sDir, swapXY]
  have hsPerp : (sDir u).Perp (sDir v) := by
    cases u <;> cases v <;> simp [sDir, Dir.perp_iff] at hperp ⊢
  rw [isConvexTransition_iff_dir]
  refine ⟨Finset.mem_image_of_mem _ ha,
    fun hm ↦ hb (by have h' := mem_image_swapXY.mp hm; rwa [swapXY_involutive] at h'),
    by rw [← image_swapXY_erase]; exact isConnected_image_swapXY hconn,
    sDir u, sDir v, hsPerp,
    by rw [← hsStep]; exact Finset.mem_image_of_mem _ huC,
    fun hm ↦ hvC (by
      rw [← hsStep] at hm
      have h' := mem_image_swapXY.mp hm
      rwa [swapXY_involutive] at h'),
    by rw [hsStep, hsStep]⟩

private theorem validMove_image_swapXY {C₁ C₂ : Config} (h : ValidMove C₁ C₂) :
    ValidMove (C₁.image swapXY) (C₂.image swapXY) := by
  obtain ⟨a, b, hmv | hmv, rfl⟩ := (validMove_iff C₁ C₂).mp h
  · exact (validMove_iff _ _).mpr ⟨swapXY a, swapXY b, Or.inl (isSlide_image_swapXY hmv), by
      rw [image_swapXY_insert, image_swapXY_erase]⟩
  · exact (validMove_iff _ _).mpr ⟨swapXY a, swapXY b, Or.inr (isConvexTransition_image_swapXY hmv),
      by rw [image_swapXY_insert, image_swapXY_erase]⟩

private theorem isValidTrace_map_swapXY {L : List Config} (h : IsValidTrace L) :
    IsValidTrace (L.map (Finset.image swapXY)) := by
  induction L with
  | nil => exact absurd rfl h.nonempty
  | cons a rest ih =>
    cases rest with
    | nil => exact isValidTrace_singleton _
    | cons b bs =>
      obtain ⟨hmv, hrest⟩ := isValidTrace_cons_cons.mp h
      exact isValidTrace_cons_cons.mpr ⟨validMove_image_swapXY hmv, ih hrest⟩

private theorem isQuasiCompactCell_swapXY {C : Config} {m : Cell} :
    IsQuasiCompactCell (C.image swapXY) (swapXY m) ↔ IsQuasiCompactCell C m := by
  simp only [isQuasiCompactCell_iff, dominates_iff, isBelow_iff, mem_image_swapXY]
  constructor
  · intro h c hdom hnb
    have h' := h (swapXY c) (by dsimp only [swapXY]; omega) (by dsimp only [swapXY]; omega)
    rwa [swapXY_involutive] at h'
  · intro h c hdom hnb
    exact h (swapXY c) (by dsimp only [swapXY] at hdom ⊢; omega)
      (by dsimp only [swapXY] at hnb ⊢; omega)

private theorem fixCaseIiiSpec_swapXY {C : Config} {z₀ : ℤ} {S : Config} {m p q : Cell}
    (h : FixCaseIiiSpec C z₀ S m p q) :
    FixCaseIiiSpec (C.image swapXY) z₀ (S.image swapXY) (swapXY m) (swapXY p) (swapXY q) := by
  rcases h with ⟨hC, hpos, hext, hfix, hmqc, hmna, hlow, hmx, hmy, hmx1, hmy1, hmz1,
    hpcol, hpz0, hpzlt, hpnot, hcol_above, hqeq⟩
  obtain ⟨hSclus, ⟨m₀, hm₀S, hm₀qc⟩, habove⟩ := (isExtremalCluster_iff C z₀ S).mp hext
  obtain ⟨hSsub, hSconn, hSmax⟩ := (isCluster_iff C z₀ S).mp hSclus
  obtain ⟨_, hmS, hsq⟩ := (isFixable_iff C z₀ S m).mp hfix
  have hSsub' : S.image swapXY ⊆ slice (C.image swapXY) z₀ := by
    intro c hc
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨haC, haz⟩ := (mem_slice_iff C z₀ a).mp (hSsub haS)
    exact (mem_slice_iff _ z₀ _).mpr ⟨Finset.mem_image_of_mem _ haC, haz⟩
  have hClus' : IsCluster (C.image swapXY) z₀ (S.image swapXY) := by
    rw [isCluster_iff]
    refine ⟨hSsub', isConnected_image_swapXY hSconn, fun u hu v hv hadj ↦ ?_⟩
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hvC', hvz⟩ := (mem_slice_iff _ z₀ v).mp hv
    have hvS : swapXY v ∈ slice C z₀ := (mem_slice_iff C z₀ _).mpr ⟨mem_image_swapXY.mp hvC', hvz⟩
    have hadj' : Adjacent a (swapXY v) := by
      rw [← adjacent_swapXY, swapXY_involutive]; exact hadj
    exact mem_image_swapXY.mpr (hSmax a haS (swapXY v) hvS hadj')
  have hExt' : IsExtremalCluster (C.image swapXY) z₀ (S.image swapXY) := by
    rw [isExtremalCluster_iff]
    refine ⟨hClus', ⟨swapXY m₀, Finset.mem_image_of_mem _ hm₀S,
      fun h ↦ hm₀qc (isQuasiCompactCell_swapXY.mp h)⟩, fun w hw hup ↦ ?_⟩
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hw
    have haup : (a.1, a.2.1, z₀ + 1) ∈ C := by
      have := mem_image_swapXY.mp hup
      simpa [swapXY] using this
    exact isQuasiCompactCell_swapXY.mpr (habove a haS haup)
  have hFix' : IsFixable (C.image swapXY) z₀ (S.image swapXY) (swapXY m) := by
    rw [isFixable_iff]
    refine ⟨hClus', Finset.mem_image_of_mem _ hmS, fun w hw hhs hne ↦ ?_⟩
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hw
    have hhs' : HorizSquare m a := by
      rw [horizSquare_iff] at hhs ⊢; dsimp only [swapXY] at hhs; omega
    exact isQuasiCompactCell_swapXY.mpr (hsq a haS hhs' (fun heq ↦ hne (congrArg swapXY heq)))
  refine ⟨isConnected_image_swapXY hC, ?_, hExt', hFix',
    fun h ↦ hmqc (isQuasiCompactCell_swapXY.mp h), ?_, fun w hw hnq ↦ ?_,
    hmy, hmx, ?_, ?_, fun hz ↦ ?_, ?_, hpz0, hpzlt, ?_, fun z hz1 hz2 ↦ ?_, ?_⟩
  · rw [isPositiveOrthant_iff]
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨h1, h2, h3⟩ := (isPositiveOrthant_iff C).mp hpos a ha
    exact ⟨h2, h1, h3⟩
  · rw [isNonarticulate_iff]
    obtain ⟨hmC, hconn_er⟩ := (isNonarticulate_iff C m).mp hmna
    exact ⟨Finset.mem_image_of_mem _ hmC,
      by rw [← image_swapXY_erase]; exact isConnected_image_swapXY hconn_er⟩
  · obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hw
    have := hlow a haS (fun h ↦ hnq (isQuasiCompactCell_swapXY.mpr h))
    exact mem_image_swapXY.mpr (by simpa [swapXY] using this)
  · exact mem_image_swapXY.mpr (by simpa [swapXY] using hmy1)
  · exact mem_image_swapXY.mpr (by simpa [swapXY] using hmx1)
  · exact mem_image_swapXY.mpr (by simpa [swapXY] using hmz1 hz)
  · rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · intro hm; exact hpnot (by have h' := mem_image_swapXY.mp hm; rwa [swapXY_involutive] at h')
  · obtain ⟨h1, h2⟩ := hcol_above z hz1 hz2
    exact ⟨mem_image_swapXY.mpr (by simpa [swapXY] using h2),
      mem_image_swapXY.mpr (by simpa [swapXY] using h1)⟩
  · rw [hqeq]; rfl

/-- Core proof of `fix_case_iii_sound_of_ge_two` when `2 ≤ m.1`. -/
private theorem fix_case_iii_sound_of_two_le_x {C : Config} {z₀ : ℤ} {S : Config}
    {m p q : Cell} (hspec : FixCaseIiiSpec C z₀ S m p q) (hmx2 : 2 ≤ m.1) :
    ∃ trace : List Config,
      IsValidTrace trace ∧
      trace.head? = some C ∧
      trace.getLast? = some (insert p (C.erase m)) ∧
      traceMoves trace = l1Dist m p + 2 ∧
      IsConnected (insert p (C.erase m)) ∧
      IsQuasiCompactCell (insert p (C.erase m)) (p.1, p.2.1, z₀) := by
  rcases hspec with ⟨hC, hpos, hext, hfix, hmqc, hmna, hlow, hmx, hmy, hmx1, hmy1, hmz1,
    hpcol, hpz0, hpzlt, hpnot, hcol_above, hqeq⟩
  obtain ⟨hSclus, _, habove⟩ := (isExtremalCluster_iff C z₀ S).mp hext
  obtain ⟨hSsub, _, hSmax⟩ := (isCluster_iff C z₀ S).mp hSclus
  obtain ⟨_, hmS, hsq⟩ := (isFixable_iff C z₀ S m).mp hfix
  obtain ⟨hmC, hmz0⟩ := (mem_slice_iff C z₀ m).mp (hSsub hmS)
  have hz0_pos : 0 < z₀ := by omega
  have hmz_lo : (m.1, m.2.1, z₀ - 1) ∈ C := hmz1 hz0_pos
  -- Quasi-compactness of `(m.1 - 1, m.2.1, z₀)` and `(m.1, m.2.1 - 1, z₀)`.
  have hmx1_S : (m.1 - 1, m.2.1, z₀) ∈ S :=
    hSmax m hmS _ ((mem_slice_iff C z₀ _).mpr ⟨hmx1, rfl⟩)
      (by simpa [hmz0] using adjacent_step .negX m)
  have hmy1_S : (m.1, m.2.1 - 1, z₀) ∈ S :=
    hSmax m hmS _ ((mem_slice_iff C z₀ _).mpr ⟨hmy1, rfl⟩)
      (by simpa [hmz0] using adjacent_step .negY m)
  have hmx1_qc : IsQuasiCompactCell C (m.1 - 1, m.2.1, z₀) :=
    hsq _ hmx1_S (by rw [horizSquare_iff]; dsimp only; omega) (by simp [Prod.ext_iff])
  have hmy1_qc : IsQuasiCompactCell C (m.1, m.2.1 - 1, z₀) :=
    hsq _ hmy1_S (by rw [horizSquare_iff]; dsimp only; omega) (by simp [Prod.ext_iff])
  -- Every cell in the sub-box `0 ≤ x ≤ m.1 - 1, 0 ≤ y ≤ m.2.1, 0 ≤ z ≤ z₀` outside column
  -- `(m.1 - 1, m.2.1, ·)` is in `C`, and symmetrically for `hmy1_qc`.
  have hbox_x : ∀ x y z : ℤ, 0 ≤ x → x ≤ m.1 - 1 → 0 ≤ y → y ≤ m.2.1 →
      0 ≤ z → z ≤ z₀ → ¬ (x = m.1 - 1 ∧ y = m.2.1 ∧ z < z₀) → (x, y, z) ∈ C := by
    intro x y z hx1 hx2 hy1 hy2 hz1 hz2 hnb
    exact (isQuasiCompactCell_iff C _).mp hmx1_qc (x, y, z)
      (dominates_of_coords (by dsimp only; omega))
      (by rw [isBelow_iff]; dsimp only; exact hnb)
  have hbox_y : ∀ x y z : ℤ, 0 ≤ x → x ≤ m.1 → 0 ≤ y → y ≤ m.2.1 - 1 →
      0 ≤ z → z ≤ z₀ → ¬ (x = m.1 ∧ y = m.2.1 - 1 ∧ z < z₀) → (x, y, z) ∈ C := by
    intro x y z hx1 hx2 hy1 hy2 hz1 hz2 hnb
    exact (isQuasiCompactCell_iff C _).mp hmy1_qc (x, y, z)
      (dominates_of_coords (by dsimp only; omega))
      (by rw [isBelow_iff]; dsimp only; exact hnb)
  -- The anchor column `A_z = (m.1 - 2, m.2.1 - 1, z)` for `0 ≤ z ≤ z₀` is full in `C`.
  have hA_mem : ∀ z : ℤ, 0 ≤ z → z ≤ z₀ → (m.1 - 2, m.2.1 - 1, z) ∈ C :=
    fun z hz1 hz2 ↦ hbox_x (m.1 - 2) (m.2.1 - 1) z (by omega) (by omega) (by omega) (by omega)
      hz1 hz2 (by omega)
  have hqcol_mem : ∀ z : ℤ, 0 ≤ z → z ≤ z₀ → (m.1 - 1, m.2.1 - 1, z) ∈ C :=
    fun z hz1 hz2 ↦ hbox_x (m.1 - 1) (m.2.1 - 1) z (by omega) le_rfl (by omega) (by omega)
      hz1 hz2 (by omega)
  have hqtop_S : (m.1 - 1, m.2.1 - 1, z₀) ∈ S :=
    hSmax _ hmx1_S _ ((mem_slice_iff C z₀ _).mpr ⟨hqcol_mem z₀ (by omega) le_rfl, rfl⟩)
      (by simpa using adjacent_step .negY (m.1 - 1, m.2.1, z₀))
  -- Vertical walk helper inside any `D` containing a column segment.
  have walk_col : ∀ (D : Config) (x y z₁ z₂ : ℤ),
      (∀ z : ℤ, min z₁ z₂ ≤ z → z ≤ max z₁ z₂ → (x, y, z) ∈ D) →
      Relation.ReflTransGen (AdjIn D) (x, y, z₁) (x, y, z₂) := by
    intro D x y z₁ z₂ hseg
    have up : ∀ (k : ℕ) (a : ℤ), (∀ z : ℤ, a ≤ z → z ≤ a + k → (x, y, z) ∈ D) →
        Relation.ReflTransGen (AdjIn D) (x, y, a) (x, y, a + k) := by
      intro k
      induction k with
      | zero => intro a _; simpa using Relation.ReflTransGen.refl
      | succ k ihk =>
        intro a ha
        have h1 := ihk a (fun z h1 h2 ↦ ha z h1 (by omega))
        have hstep : AdjIn D (x, y, a + k) (x, y, a + (k + 1 : ℕ)) :=
          ⟨ha _ (by omega) (by omega), ha _ (by omega) (by omega),
            by simpa [Int.natCast_succ, add_assoc] using adj_dz (x := x) (y := y) (z := a + k)⟩
        exact h1.tail hstep
    by_cases hle : z₁ ≤ z₂
    · have h := up (z₂ - z₁).toNat z₁ (fun z h1 h2 ↦ hseg z (by omega) (by omega))
      have heq : z₁ + ((z₂ - z₁).toNat : ℤ) = z₂ := by omega
      rwa [heq] at h
    · have h := up (z₁ - z₂).toNat z₂ (fun z h1 h2 ↦ hseg z (by omega) (by omega))
      have heq : z₂ + ((z₁ - z₂).toNat : ℤ) = z₁ := by omega
      rw [heq] at h
      exact adjIn_symm h
  -- Anchor cell `a₀ := (m.1 - 2, m.2.1 - 1, z₀)`.
  set a₀ : Cell := (m.1 - 2, m.2.1 - 1, z₀)
  -- Helper: any subset `E ⊆ {(m.1-1, m.2.1-1, z) | z_p ≤ z ≤ z₀}` removed from `C` (when `E = {q}`)
  -- or from `insert p C` preserves connectivity.
  have hcol_erase_conn : ∀ (D : Config) (E : Finset Cell),
      (D = C ∨ D = insert p C) →
      (∀ c ∈ E, c.1 = m.1 - 1 ∧ c.2.1 = m.2.1 - 1 ∧ p.2.2 ≤ c.2.2 ∧ c.2.2 ≤ z₀) →
      IsConnected (D \ E) := by
    intro D E hD hE
    have hD_conn : IsConnected D := by
      rcases hD with rfl | rfl
      · exact hC
      · refine hC.insert_of_adj (a := q) (hqeq ▸ hqcol_mem p.2.2 hpz0 (by omega)) ?_
        rw [hqeq]
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : p = (m.1 - 1, m.2.1 - 1 + 1, p.2.2) := by ext <;> dsimp only <;> omega
          rw [heq]; exact adj_dy
        · have heq : p = (m.1 - 1 + 1, m.2.1 - 1, p.2.2) := by ext <;> dsimp only <;> omega
          rw [heq]; exact adj_dx
    have hC_sub_D : C ⊆ D := by
      rcases hD with hDC | hDC
      · rw [hDC]
      · rw [hDC]; exact Finset.subset_insert p C
    have hnotE_of_ne : ∀ c : Cell, (c.1 ≠ m.1 - 1 ∨ c.2.1 ≠ m.2.1 - 1) → c ∉ E := by
      intro c hne hcE; obtain ⟨h1, h2, _⟩ := hE c hcE; omega
    have hA_in : ∀ z : ℤ, 0 ≤ z → z ≤ z₀ → (m.1 - 2, m.2.1 - 1, z) ∈ D \ E := fun z h1 h2 ↦
      Finset.mem_sdiff.mpr
        ⟨hC_sub_D (hA_mem z h1 h2), hnotE_of_ne _ (Or.inl (by dsimp only; omega))⟩
    have ha₀_in : a₀ ∈ D \ E := hA_in z₀ (by omega) le_rfl
    have hA_to_a₀ : ∀ z : ℤ, 0 ≤ z → z ≤ z₀ →
        Relation.ReflTransGen (AdjIn (D \ E)) (m.1 - 2, m.2.1 - 1, z) a₀ :=
      fun z h1 h2 ↦ walk_col (D \ E) (m.1 - 2) (m.2.1 - 1) z z₀ (fun z' hz1 hz2 ↦
        hA_in z' (by omega) (by omega))
    -- Every cell of `D \ E` adjacent to any `e ∈ E` reaches `a₀` inside `D \ E`.
    have hnbr_to_a₀ : ∀ e ∈ E, ∀ u ∈ D \ E, Adjacent e u →
        Relation.ReflTransGen (AdjIn (D \ E)) u a₀ := by
      intro e he u hu hadj
      obtain ⟨hex, hey, hez1, hez2⟩ := hE e he
      have huD : u ∈ D := (Finset.mem_sdiff.mp hu).1
      have hupos : 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 := by
        rcases hD with hDC | hDC
        · rw [hDC] at huD; exact (isPositiveOrthant_iff C).mp hpos u huD
        · rw [hDC] at huD
          rcases Finset.mem_insert.mp huD with rfl | huC
          · rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · exact (isPositiveOrthant_iff C).mp hpos u huC
      -- Top-layer bridge from `(m.1-1, m.2.1, z₀)` to `a₀`.
      have hmx1_in : (m.1 - 1, m.2.1, z₀) ∈ D \ E :=
        Finset.mem_sdiff.mpr ⟨hC_sub_D hmx1, hnotE_of_ne _ (Or.inr (by dsimp only; omega))⟩
      have hbr1 : (m.1 - 2, m.2.1, z₀) ∈ D \ E :=
        Finset.mem_sdiff.mpr ⟨hC_sub_D (hbox_x (m.1 - 2) m.2.1 z₀ (by omega) (by omega) (by omega)
          le_rfl (by omega) le_rfl (by omega)), hnotE_of_ne _ (Or.inl (by dsimp only; omega))⟩
      have hmx1_to_a₀ : Relation.ReflTransGen (AdjIn (D \ E)) (m.1 - 1, m.2.1, z₀) a₀ :=
        (Relation.ReflTransGen.single ⟨hmx1_in, hbr1, adj_of_l1 (by dsimp only; omega)⟩).tail
          ⟨hbr1, ha₀_in, adj_of_l1 (by dsimp only [a₀]; omega)⟩
      rcases adjacent_coord_cases hadj with h | h | h | h | h | h
      · -- `u = (m.1, m.2.1 - 1, e.2.2)`: walk up column `(m.1, m.2.1 - 1, ·)` to `z₀`, via `m`.
        have hu_eq : u = (m.1, m.2.1 - 1, e.2.2) := by rw [h]; ext <;> dsimp only <;> omega
        have hseg : ∀ z : ℤ, e.2.2 ≤ z → z ≤ z₀ → (m.1, m.2.1 - 1, z) ∈ D \ E := by
          intro z hz1 hz2
          by_cases hzeq : z = e.2.2
          · exact hzeq ▸ hu_eq ▸ hu
          · exact Finset.mem_sdiff.mpr
              ⟨hC_sub_D (hcol_above z (by omega) hz2).2,
                hnotE_of_ne _ (Or.inl (by dsimp only; omega))⟩
        have hup := walk_col (D \ E) m.1 (m.2.1 - 1) e.2.2 z₀
          (fun z hz1 hz2 ↦ hseg z (by omega) (by omega))
        have hm_in : m ∈ D \ E :=
          Finset.mem_sdiff.mpr ⟨hC_sub_D hmC, hnotE_of_ne _ (Or.inl (by omega))⟩
        have hmy1_in : (m.1, m.2.1 - 1, z₀) ∈ D \ E := hseg z₀ hez2 le_rfl
        have hto_m :
            Relation.ReflTransGen (AdjIn (D \ E)) (m.1, m.2.1 - 1, z₀) (m.1 - 1, m.2.1, z₀) :=
          (Relation.ReflTransGen.single ⟨hmy1_in, hm_in, adj_of_l1 (by dsimp only; omega)⟩).tail
            ⟨hm_in, hmx1_in, adj_of_l1 (by dsimp only; omega)⟩
        exact hu_eq ▸ (hup.trans (hto_m.trans hmx1_to_a₀))
      · -- `u = (m.1 - 2, m.2.1 - 1, e.2.2)`: already on anchor column `A`.
        have hu_eq : u = (m.1 - 2, m.2.1 - 1, e.2.2) := by rw [h]; ext <;> dsimp only <;> omega
        exact hu_eq ▸ hA_to_a₀ e.2.2 (by omega) hez2
      · -- `u = (m.1 - 1, m.2.1, e.2.2)`: walk up column `(m.1 - 1, m.2.1, ·)` to `z₀`.
        have hu_eq : u = (m.1 - 1, m.2.1, e.2.2) := by rw [h]; ext <;> dsimp only <;> omega
        have hseg : ∀ z : ℤ, e.2.2 ≤ z → z ≤ z₀ → (m.1 - 1, m.2.1, z) ∈ D \ E := by
          intro z hz1 hz2
          by_cases hzeq : z = e.2.2
          · exact hzeq ▸ hu_eq ▸ hu
          · exact Finset.mem_sdiff.mpr
              ⟨hC_sub_D (hcol_above z (by omega) hz2).1,
                hnotE_of_ne _ (Or.inr (by dsimp only; omega))⟩
        have hup := walk_col (D \ E) (m.1 - 1) m.2.1 e.2.2 z₀
          (fun z hz1 hz2 ↦ hseg z (by omega) (by omega))
        exact hu_eq ▸ (hup.trans hmx1_to_a₀)
      · -- `u = (m.1 - 1, m.2.1 - 2, e.2.2)`: bridge via `(m.1 - 2, m.2.1 - 2, e.2.2)`.
        have hu_eq : u = (m.1 - 1, m.2.1 - 2, e.2.2) := by rw [h]; ext <;> dsimp only <;> omega
        have hmy2 : 0 ≤ m.2.1 - 2 := by rw [hu_eq] at hupos; dsimp only at hupos; omega
        set b := (m.1 - 2, m.2.1 - 2, e.2.2)
        have hb_in : b ∈ D \ E := Finset.mem_sdiff.mpr
          ⟨hC_sub_D (hbox_x (m.1 - 2) (m.2.1 - 2) e.2.2 (by omega) (by omega) hmy2 (by omega)
            (by omega) hez2 (by omega)), hnotE_of_ne _ (Or.inl (by dsimp only [b]; omega))⟩
        have h1 : AdjIn (D \ E) u b :=
          ⟨hu, hb_in, adj_of_l1 (by rw [hu_eq]; dsimp only [b]; omega)⟩
        have h2 : AdjIn (D \ E) b (m.1 - 2, m.2.1 - 1, e.2.2) :=
          ⟨hb_in, hA_in e.2.2 (by omega) hez2, adj_of_l1 (by dsimp only [b]; omega)⟩
        exact ((Relation.ReflTransGen.single h1).tail h2).trans (hA_to_a₀ e.2.2 (by omega) hez2)
      · -- `u = (m.1 - 1, m.2.1 - 1, e.2.2 + 1)`
        have hu_eq : u = (m.1 - 1, m.2.1 - 1, e.2.2 + 1) := by
          rw [h]; ext <;> dsimp only <;> omega
        by_cases hlt : e.2.2 < z₀
        · have h1 : AdjIn (D \ E) u (m.1 - 2, m.2.1 - 1, e.2.2 + 1) :=
            ⟨hu, hA_in (e.2.2 + 1) (by omega) (by omega),
              adj_of_l1 (by rw [hu_eq]; dsimp only; omega)⟩
          exact (Relation.ReflTransGen.single h1).trans (hA_to_a₀ (e.2.2 + 1) (by omega) (by omega))
        · have hez_eq : e.2.2 = z₀ := by omega
          have hu_eq' : u = (m.1 - 1, m.2.1 - 1, z₀ + 1) := by rw [hu_eq, hez_eq]
          have huC : (m.1 - 1, m.2.1 - 1, z₀ + 1) ∈ C := by
            rcases hD with hDC | hDC
            · rw [hDC] at huD; exact hu_eq' ▸ huD
            · rw [hDC] at huD
              rcases Finset.mem_insert.mp (hu_eq' ▸ huD) with heq | hmem
              · exfalso; have := congrArg (fun c : Cell ↦ c.2.2) heq; dsimp only at this; omega
              · exact hmem
          have hu_qc := habove _ hqtop_S huC
          set b := (m.1 - 2, m.2.1 - 1, z₀ + 1)
          have hbC : b ∈ C := (isQuasiCompactCell_iff C _).mp hu_qc b
            (dominates_of_coords (by dsimp only [b]; omega))
            (by rw [isBelow_iff]; dsimp only [b]; omega)
          have hb_in : b ∈ D \ E := Finset.mem_sdiff.mpr
            ⟨hC_sub_D hbC, hnotE_of_ne _ (Or.inl (by dsimp only [b]; omega))⟩
          have h1 : AdjIn (D \ E) u b :=
            ⟨hu, hb_in, adj_of_l1 (by rw [hu_eq']; dsimp only [b]; omega)⟩
          have h2 : AdjIn (D \ E) b a₀ :=
            ⟨hb_in, ha₀_in, adj_of_l1 (by dsimp only [b, a₀]; omega)⟩
          exact (Relation.ReflTransGen.single h1).tail h2
      · -- `u = (m.1 - 1, m.2.1 - 1, e.2.2 - 1)`
        have hu_eq : u = (m.1 - 1, m.2.1 - 1, e.2.2 - 1) := by
          rw [h]; ext <;> dsimp only <;> omega
        have hez_pos : 0 ≤ e.2.2 - 1 := by rw [hu_eq] at hupos; dsimp only at hupos; omega
        have h1 : AdjIn (D \ E) u (m.1 - 2, m.2.1 - 1, e.2.2 - 1) :=
          ⟨hu, hA_in (e.2.2 - 1) hez_pos (by omega),
            adj_of_l1 (by rw [hu_eq]; dsimp only; omega)⟩
        exact (Relation.ReflTransGen.single h1).trans (hA_to_a₀ (e.2.2 - 1) hez_pos (by omega))
    -- Now every `x ∈ D \ E` reaches `a₀` by splitting a walk in `D` at its first entry into `E`.
    rw [isConnected_iff]
    have to_a₀ : ∀ x ∈ D \ E, Relation.ReflTransGen (AdjIn (D \ E)) x a₀ := by
      intro x hx
      have hreach := ((isConnected_iff D).mp hD_conn).2 x (Finset.mem_sdiff.mp hx).1 a₀
        (Finset.mem_sdiff.mp ha₀_in).1
      suffices hsplit : ∀ y : Cell, Relation.ReflTransGen (AdjIn D) x y →
          (y ∈ D \ E → Relation.ReflTransGen (AdjIn (D \ E)) x y ∨
            Relation.ReflTransGen (AdjIn (D \ E)) x a₀) ∧
          (y ∈ E → Relation.ReflTransGen (AdjIn (D \ E)) x a₀) by
        rcases (hsplit a₀ hreach).1 ha₀_in with h | h <;> exact h
      intro y hxy
      induction hxy with
      | refl => exact ⟨fun _ ↦ Or.inl .refl, fun h ↦ absurd h (Finset.mem_sdiff.mp hx).2⟩
      | @tail r s _ hstep ih =>
        constructor
        · intro hs_in
          by_cases hrE : r ∈ E
          · exact Or.inr (ih.2 hrE)
          · rcases ih.1 (Finset.mem_sdiff.mpr ⟨hstep.1, hrE⟩) with h1 | h2
            · exact Or.inl (h1.tail ⟨Finset.mem_sdiff.mpr ⟨hstep.1, hrE⟩, hs_in, hstep.2.2⟩)
            · exact Or.inr h2
        · intro hsE
          by_cases hrE : r ∈ E
          · exact ih.2 hrE
          · have hr_in : r ∈ D \ E := Finset.mem_sdiff.mpr ⟨hstep.1, hrE⟩
            rcases ih.1 hr_in with h1 | h2
            · exact h1.trans (hnbr_to_a₀ s hsE r hr_in hstep.2.2.symm)
            · exact h2
    exact ⟨⟨a₀, ha₀_in⟩, fun u hu v hv ↦ (to_a₀ u hu).trans (adjIn_symm (to_a₀ v hv))⟩
  -- Step 1 (line 532): slide `q → p`.
  have hq_mem : q ∈ C := hqeq ▸ hqcol_mem p.2.2 hpz0 (by omega)
  have hC_er_q_conn : IsConnected (C.erase q) := by
    have heq : C.erase q = C \ {q} := by ext c; simp [and_comm]
    rw [heq]
    exact hcol_erase_conn C {q} (Or.inl rfl) (fun c hc ↦ by
      rw [Finset.mem_singleton.mp hc, hqeq]; exact ⟨rfl, rfl, le_rfl, by dsimp only; omega⟩)
  have hslide_qp : IsSlide C q p := by
    rw [isSlide_iff_dir]
    rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨hq_mem, hpnot, hC_er_q_conn, .posY, .posZ, by simp [Dir.perp_iff],
        by rw [hqeq]; ext <;> simp <;> omega,
        by rw [hqeq]; simpa using hqcol_mem (p.2.2 + 1) (by omega) (by omega),
        by rw [hqeq]; simpa [add_comm] using (hcol_above (p.2.2 + 1) (by omega) (by omega)).1⟩
    · refine ⟨hq_mem, hpnot, hC_er_q_conn, .posX, .posZ, by simp [Dir.perp_iff],
        by rw [hqeq]; ext <;> simp <;> omega,
        by rw [hqeq]; simpa using hqcol_mem (p.2.2 + 1) (by omega) (by omega),
        by rw [hqeq]; simpa [add_comm] using (hcol_above (p.2.2 + 1) (by omega) (by omega)).2⟩
  -- Step 2 (lines 533–535): shift column `(m.1 - 1, m.2.1 - 1, p.2.2 + i)` down for `i = 1..K`.
  let K : ℕ := (z₀ - p.2.2).toNat
  let Dcol (k : ℕ) : Config := insert p (C.erase (m.1 - 1, m.2.1 - 1, p.2.2 + k))
  have hDcol0 : Dcol 0 = insert p (C.erase q) := by
    simp only [Dcol, Nat.cast_zero, add_zero, hqeq]
  have hcol_step : ∀ k : ℕ, k < K → ValidMove (Dcol k) (Dcol (k + 1)) := by
    intro k hk
    set v : Cell := (m.1 - 1, m.2.1 - 1, p.2.2 + k)
    set u : Cell := (m.1 - 1, m.2.1 - 1, p.2.2 + (k + 1 : ℕ))
    have hvp : v ≠ p := by
      intro h; rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have := congrArg Prod.fst h <;> have := congrArg (fun c : Cell ↦ c.2.1) h <;>
        dsimp only [v] at * <;> omega
    have hup : u ≠ p := by
      intro h; rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        have := congrArg Prod.fst h <;> have := congrArg (fun c : Cell ↦ c.2.1) h <;>
        dsimp only [u] at * <;> omega
    have huv : u ≠ v := by simp [u, v, Prod.ext_iff]
    have hvC : v ∈ C := hqcol_mem (p.2.2 + k) (by omega) (by omega)
    have huC : u ∈ C := hqcol_mem (p.2.2 + (k + 1 : ℕ)) (by omega) (by omega)
    have hD_er_eq : (Dcol k).erase u = (insert p C) \ {u, v} := by
      ext c
      simp only [Dcol, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hcu, rfl | ⟨hcv, hcC⟩⟩
        · exact ⟨Or.inl rfl, fun h ↦ h.elim hcu hvp.symm⟩
        · exact ⟨Or.inr hcC, fun h ↦ h.elim hcu hcv⟩
      · rintro ⟨rfl | hcC, hnot⟩
        · exact ⟨hup.symm, Or.inl rfl⟩
        · refine ⟨fun h ↦ hnot (Or.inl h), Or.inr ⟨fun h ↦ hnot (Or.inr h), hcC⟩⟩
    have hconn_er : IsConnected ((Dcol k).erase u) := by
      rw [hD_er_eq]
      exact hcol_erase_conn (insert p C) {u, v} (Or.inr rfl) (fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact ⟨rfl, rfl, by dsimp only [u]; omega, by dsimp only [u]; omega⟩
        · rw [Finset.mem_singleton.mp hc']
          exact ⟨rfl, rfl, by dsimp only [v]; omega, by dsimp only [v]; omega⟩)
    have hnext_eq : insert v ((Dcol k).erase u) = Dcol (k + 1) := by
      ext c
      simp only [Dcol, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hcu, rfl | ⟨_, hcC⟩⟩)
        · exact Or.inr ⟨huv.symm, hvC⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hcu, hcC⟩
      · rintro (rfl | ⟨hcu, hcC⟩)
        · exact Or.inr ⟨hup.symm, Or.inl rfl⟩
        · by_cases hcv : c = v
          · exact Or.inl hcv
          · exact Or.inr ⟨hcu, Or.inr ⟨hcv, hcC⟩⟩
    have hslide_uv : IsSlide (Dcol k) u v := by
      rw [isSlide_iff_dir]
      have hpa_in : (p.1, p.2.1, p.2.2 + (k + 1 : ℕ)) ∈ Dcol k := by
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [Prod.ext_iff], ?_⟩)
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : (p.1, p.2.1, p.2.2 + (k + 1 : ℕ)) = (m.1 - 1, m.2.1, p.2.2 + (k + 1 : ℕ)) := by
            ext <;> dsimp only <;> omega
          exact heq ▸ (hcol_above (p.2.2 + (k + 1 : ℕ)) (by omega) (by omega)).1
        · have heq : (p.1, p.2.1, p.2.2 + (k + 1 : ℕ)) = (m.1, m.2.1 - 1, p.2.2 + (k + 1 : ℕ)) := by
            ext <;> dsimp only <;> omega
          exact heq ▸ (hcol_above (p.2.2 + (k + 1 : ℕ)) (by omega) (by omega)).2
      have hpb_in : (p.1, p.2.1, p.2.2 + k) ∈ Dcol k := by
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.cast_zero, add_zero]; exact Finset.mem_insert_self p _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
          · rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Prod.ext_iff] <;> omega
          · rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have heq : (p.1, p.2.1, p.2.2 + k) = (m.1 - 1, m.2.1, p.2.2 + k) := by
                ext <;> dsimp only <;> omega
              exact heq ▸ (hcol_above (p.2.2 + k) (by omega) (by omega)).1
            · have heq : (p.1, p.2.1, p.2.2 + k) = (m.1, m.2.1 - 1, p.2.2 + k) := by
                ext <;> dsimp only <;> omega
              exact heq ▸ (hcol_above (p.2.2 + k) (by omega) (by omega)).2
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, huC⟩),
        fun hvD ↦ (Finset.mem_insert.mp hvD).elim hvp (Finset.notMem_erase v C),
        hconn_er, ?_⟩
      rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨.negZ, .posY, by simp [Dir.perp_iff],
          by simp [u, v, Prod.ext_iff]; omega,
          by convert hpa_in using 1; ext <;> simp [u] <;> omega,
          by convert hpb_in using 1; ext <;> simp [u] <;> omega⟩
      · refine ⟨.negZ, .posX, by simp [Dir.perp_iff],
          by simp [u, v, Prod.ext_iff]; omega,
          by convert hpa_in using 1; ext <;> simp [u] <;> omega,
          by convert hpb_in using 1; ext <;> simp [u] <;> omega⟩
    exact hnext_eq ▸ ValidMove.of_slide hslide_uv
  -- Build the `K`-step column-shift trace from `Dcol 0` to `Dcol K`.
  have hcol_trace : ∀ n : ℕ, n ≤ K → ∃ t : List Config,
      IsValidTrace t ∧ t.head? = some (Dcol 0) ∧ t.getLast? = some (Dcol n) ∧
      traceMoves t = n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨[Dcol 0], isValidTrace_singleton _, rfl, rfl, by simp⟩
    | succ n ihn =>
      intro hn
      obtain ⟨t, ht_val, ht_head, ht_last, ht_mv⟩ := ihn (by omega)
      have hpair : IsValidTrace [Dcol n, Dcol (n + 1)] :=
        isValidTrace_cons_cons.mpr ⟨hcol_step n (by omega), isValidTrace_singleton _⟩
      refine ⟨t ++ [Dcol (n + 1)], ht_val.append_tail hpair ht_last rfl,
        by cases t with | nil => exact absurd rfl ht_val.nonempty | cons _ _ => simpa using ht_head,
        by simp, by
          have := traceMoves_append_tail ht_val.nonempty (by simp : [Dcol n, Dcol (n + 1)] ≠ [])
          simpa [ht_mv] using this⟩
  obtain ⟨tcol, htcol_val, htcol_head, htcol_last, htcol_mv⟩ := hcol_trace K le_rfl
  set qtop : Cell := (m.1 - 1, m.2.1 - 1, z₀)
  set w : Cell := (p.1, p.2.1, z₀)
  have hDcolK : Dcol K = insert p (C.erase qtop) := by
    simp only [Dcol, K, qtop]
    have heq : p.2.2 + ((z₀ - p.2.2).toNat : ℤ) = z₀ := by omega
    rw [heq]
  have hwC : w ∈ C := by
    rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : w = (m.1 - 1, m.2.1, z₀) := by ext <;> dsimp only [w] <;> omega
      exact this ▸ hmx1
    · have : w = (m.1, m.2.1 - 1, z₀) := by ext <;> dsimp only [w] <;> omega
      exact this ▸ hmy1
  have hw_S : w ∈ S := by
    rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : w = (m.1 - 1, m.2.1, z₀) := by ext <;> dsimp only [w] <;> omega
      exact this ▸ hmx1_S
    · have : w = (m.1, m.2.1 - 1, z₀) := by ext <;> dsimp only [w] <;> omega
      exact this ▸ hmy1_S
  have hwp : w ≠ p := by
    intro h; have := congrArg (fun c : Cell ↦ c.2.2) h; dsimp only [w] at this; omega
  have hw_qtop : w ≠ qtop := by
    intro h; rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg (fun c : Cell ↦ c.2.1) h <;>
      dsimp only [w, qtop] at * <;> omega
  have hwm : w ≠ m := by
    intro h; rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg (fun c : Cell ↦ c.2.1) h <;>
      dsimp only [w] at * <;> omega
  have hqtop_p : qtop ≠ p := by
    intro h; have := congrArg (fun c : Cell ↦ c.2.2) h; dsimp only [qtop] at this; omega
  have hqtop_m : qtop ≠ m := by
    intro h; have := congrArg Prod.fst h; dsimp only [qtop] at this; omega
  have hmp : m ≠ p := by intro h; have := congrArg (fun c : Cell ↦ c.2.2) h; omega
  -- Shared neighbor-reachability lemma for erasing `w` from `insert p (C.erase x)` where
  -- `x = qtop` (line 536 move 1) or `x = m` (line 536 move 2).
  have herase_w_conn : ∀ x : Cell, (x = qtop ∨ x = m) →
      IsConnected ((insert p (C.erase x)).erase w) := by
    intro x hx
    set D₁ := insert p (C.erase x)
    have hD₁_conn : IsConnected D₁ := by
      rcases hx with hxq | hxm
      · simp only [D₁, hxq]
        rw [← hDcolK]
        have hconn0 : IsConnected (Dcol 0) :=
          hDcol0 ▸ (ValidMove.of_slide hslide_qp).isConnected_target
        have hkeep : ∀ L : List Config, IsValidTrace L → ∀ A ∈ L, IsConnected A →
            ∀ B ∈ L, IsConnected B := by
          intro L
          induction L with
          | nil => intro hL; exact absurd rfl hL.nonempty
          | cons X Xs ihL =>
            intro hL A hA hAc B hB
            cases Xs with
            | nil =>
              rw [List.mem_singleton.mp hA] at hAc
              rwa [List.mem_singleton.mp hB]
            | cons Y Ys =>
              obtain ⟨hmv, hrest⟩ := isValidTrace_cons_cons.mp hL
              rcases List.mem_cons.mp hB with rfl | hB'
              · exact hmv.symm.isConnected_target
              · exact ihL hrest Y List.mem_cons_self hmv.isConnected_target B hB'
        exact hkeep tcol htcol_val (Dcol 0) (List.mem_of_head? htcol_head) hconn0
          (Dcol K) (List.mem_of_getLast? htcol_last)
      · simp only [D₁, hxm]
        refine ((isNonarticulate_iff C m).mp hmna).2.insert_of_adj (a := q)
          (Finset.mem_erase.mpr ⟨by
            rw [hqeq]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega, hq_mem⟩)
          (adj_of_l1 (by rw [hqeq]; rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> omega))
    set D₂ := D₁.erase w
    have hnot_wx : ∀ c : Cell, c ≠ w → c ≠ x → c ∈ C → c ∈ D₂ := fun c hcw hcx hcC ↦
      Finset.mem_erase.mpr ⟨hcw, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcx, hcC⟩)⟩
    have ha₀_in : a₀ ∈ D₂ := hnot_wx a₀
      (by rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [a₀, w, Prod.ext_iff] <;> omega)
      (by rcases hx with rfl | rfl <;> simp [a₀, qtop, Prod.ext_iff])
      (hA_mem z₀ (by omega) le_rfl)
    have hA_in : ∀ z : ℤ, 0 ≤ z → z ≤ z₀ → (m.1 - 2, m.2.1 - 1, z) ∈ D₂ := fun z h1 h2 ↦
      hnot_wx _
        (by rcases hpcol with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [w, Prod.ext_iff] <;> omega)
        (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
        (hA_mem z h1 h2)
    have hA_to_a₀ : ∀ z : ℤ, 0 ≤ z → z ≤ z₀ →
        Relation.ReflTransGen (AdjIn D₂) (m.1 - 2, m.2.1 - 1, z) a₀ :=
      fun z h1 h2 ↦ walk_col D₂ (m.1 - 2) (m.2.1 - 1) z z₀ (fun z' hz1 hz2 ↦
        hA_in z' (by omega) (by omega))
    -- `(m.1 - 1, m.2.1 - 1, z₀ - 1)` is in `D₂` and adjacent to `(m.1 - 2, m.2.1 - 1, z₀ - 1) ∈ A`.
    have hq_lo_in : (m.1 - 1, m.2.1 - 1, z₀ - 1) ∈ D₂ := hnot_wx _
      (by simp [w, Prod.ext_iff])
      (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
      (hqcol_mem (z₀ - 1) (by omega) (by omega))
    have hq_lo_to_a₀ : Relation.ReflTransGen (AdjIn D₂) (m.1 - 1, m.2.1 - 1, z₀ - 1) a₀ :=
      (Relation.ReflTransGen.single ⟨hq_lo_in, hA_in (z₀ - 1) (by omega) (by omega),
        adj_of_l1 (by dsimp only; omega)⟩).trans (hA_to_a₀ (z₀ - 1) (by omega) (by omega))
    -- `(p.1, p.2.1, z₀ - 1)` is in `D₂` and adjacent to `(m.1 - 1, m.2.1 - 1, z₀ - 1)`.
    have hw_lo_in : (p.1, p.2.1, z₀ - 1) ∈ D₂ := by
      refine Finset.mem_erase.mpr ⟨by simp [w, Prod.ext_iff], ?_⟩
      by_cases hzp : p.2.2 = z₀ - 1
      · have heq : (p.1, p.2.1, z₀ - 1) = p := by ext <;> dsimp only; omega
        rw [heq]; exact Finset.mem_insert_self p _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by
          rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff]; omega, ?_⟩)
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : (p.1, p.2.1, z₀ - 1) = (m.1 - 1, m.2.1, z₀ - 1) := by
            ext <;> dsimp only <;> omega
          exact heq ▸ (hcol_above (z₀ - 1) (by omega) (by omega)).1
        · have heq : (p.1, p.2.1, z₀ - 1) = (m.1, m.2.1 - 1, z₀ - 1) := by
            ext <;> dsimp only <;> omega
          exact heq ▸ (hcol_above (z₀ - 1) (by omega) (by omega)).2
    have hw_lo_to_a₀ : Relation.ReflTransGen (AdjIn D₂) (p.1, p.2.1, z₀ - 1) a₀ := by
      have hadj : Adjacent (p.1, p.2.1, z₀ - 1) (m.1 - 1, m.2.1 - 1, z₀ - 1) := by
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : (p.1, p.2.1, z₀ - 1) = (m.1 - 1, m.2.1, z₀ - 1) := by ext <;> dsimp only <;> omega
          rw [this]; simpa using adjacent_step .negY (m.1 - 1, m.2.1, z₀ - 1)
        · have : (p.1, p.2.1, z₀ - 1) = (m.1, m.2.1 - 1, z₀ - 1) := by ext <;> dsimp only <;> omega
          rw [this]; simpa using adjacent_step .negX (m.1, m.2.1 - 1, z₀ - 1)
      exact (Relation.ReflTransGen.single ⟨hw_lo_in, hq_lo_in, hadj⟩).trans hq_lo_to_a₀
    -- Show every neighbor of `w` in `D₂` reaches `a₀`.
    have hnbr_w : ∀ u ∈ D₂, Adjacent w u → Relation.ReflTransGen (AdjIn D₂) u a₀ := by
      intro u hu hadj
      have huD₁ : u ∈ D₁ := Finset.mem_of_mem_erase hu
      have hbr_x2 : (m.1 - 2, m.2.1, z₀) ∈ D₂ := hnot_wx _
        (by rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [w, Prod.ext_iff] <;> omega)
        (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
        (hbox_x (m.1 - 2) m.2.1 z₀ (by omega) (by omega) (by omega) le_rfl (by omega) le_rfl
          (by omega))
      have hbr_x2_to_a₀ : Relation.ReflTransGen (AdjIn D₂) (m.1 - 2, m.2.1, z₀) a₀ :=
        Relation.ReflTransGen.single
          ⟨hbr_x2, ha₀_in, by simpa [a₀] using adjacent_step .negY (m.1 - 2, m.2.1, z₀)⟩
      rcases adjacent_coord_cases hadj with h | h | h | h | h | h
      · -- `u = (w.1 + 1, w.2.1, z₀)`
        have hu_ne_p : u ≠ p := by
          intro heq; rw [h] at heq
          have := congrArg (fun c : Cell ↦ c.2.2) heq; dsimp only [w] at this; omega
        have huC : u ∈ C :=
          Finset.mem_of_mem_erase ((Finset.mem_insert.mp huD₁).resolve_left hu_ne_p)
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- `w = (m.1 - 1, m.2.1, z₀)`, so `u = m`; route `m → (m.1, m.2.1, z₀ - 1) → hw_lo → a₀`.
          have hu_eq : u = m := by rw [h]; ext <;> dsimp only [w] <;> omega
          have hmz_lo_in : (m.1, m.2.1, z₀ - 1) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff])
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff]; omega) hmz_lo
          have hstep1 : AdjIn D₂ u (m.1, m.2.1, z₀ - 1) :=
            ⟨hu, hmz_lo_in, adj_of_l1 (by rw [hu_eq]; dsimp only; omega)⟩
          have hstep2 : AdjIn D₂ (m.1, m.2.1, z₀ - 1) (p.1, p.2.1, z₀ - 1) :=
            ⟨hmz_lo_in, hw_lo_in, adj_of_l1 (by dsimp only; omega)⟩
          exact ((Relation.ReflTransGen.single hstep1).tail hstep2).trans hw_lo_to_a₀
        · -- `w = (m.1, m.2.1 - 1, z₀)`, so `u = (m.1 + 1, m.2.1 - 1, z₀) ∈ S`, non-quasi-compact.
          have hu_eq : u = (m.1 + 1, m.2.1 - 1, z₀) := by rw [h]; ext <;> dsimp only [w] <;> omega
          have huS : u ∈ S := hSmax w hw_S u ((mem_slice_iff C z₀ u).mpr ⟨huC, by rw [hu_eq]⟩) hadj
          have hu_nqc : ¬ IsQuasiCompactCell C u := fun huqc ↦ hpnot <|
            (isQuasiCompactCell_iff C u).mp huqc p
              (dominates_of_coords (by rw [hu_eq]; dsimp only; omega))
              (by rw [hu_eq, isBelow_iff]; dsimp only; omega)
          have hu_loC : (u.1, u.2.1, u.2.2 - 1) ∈ C := hlow u huS hu_nqc
          have hu_lo_in : (m.1 + 1, m.2.1 - 1, z₀ - 1) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff])
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
            (by simpa [hu_eq] using hu_loC)
          have hstep1 : AdjIn D₂ u (m.1 + 1, m.2.1 - 1, z₀ - 1) :=
            ⟨hu, hu_lo_in, adj_of_l1 (by rw [hu_eq]; dsimp only; omega)⟩
          have hstep2 : AdjIn D₂ (m.1 + 1, m.2.1 - 1, z₀ - 1) (p.1, p.2.1, z₀ - 1) :=
            ⟨hu_lo_in, hw_lo_in, adj_of_l1 (by dsimp only; omega)⟩
          exact ((Relation.ReflTransGen.single hstep1).tail hstep2).trans hw_lo_to_a₀
      · -- `u = (w.1 - 1, w.2.1, z₀)`
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = (m.1 - 2, m.2.1, z₀) := by rw [h]; ext <;> dsimp only [w] <;> omega
          exact hu_eq ▸ hbr_x2_to_a₀
        · have hu_eq : u = qtop := by rw [h]; ext <;> dsimp only [w, qtop] <;> omega
          exact Relation.ReflTransGen.single
            ⟨hu, ha₀_in, adj_of_l1 (by rw [hu_eq]; dsimp only [qtop, a₀]; omega)⟩
      · -- `u = (w.1, w.2.1 + 1, z₀)`
        have hu_ne_p : u ≠ p := by
          intro heq; rw [h] at heq
          have := congrArg (fun c : Cell ↦ c.2.2) heq; dsimp only [w] at this; omega
        have huC : u ∈ C :=
          Finset.mem_of_mem_erase ((Finset.mem_insert.mp huD₁).resolve_left hu_ne_p)
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- `w = (m.1 - 1, m.2.1, z₀)`, so `u = (m.1 - 1, m.2.1 + 1, z₀) ∈ S`, non-quasi-compact.
          have hu_eq : u = (m.1 - 1, m.2.1 + 1, z₀) := by rw [h]; ext <;> dsimp only [w] <;> omega
          have huS : u ∈ S := hSmax w hw_S u ((mem_slice_iff C z₀ u).mpr ⟨huC, by rw [hu_eq]⟩) hadj
          have hu_nqc : ¬ IsQuasiCompactCell C u := fun huqc ↦ hpnot <|
            (isQuasiCompactCell_iff C u).mp huqc p
              (dominates_of_coords (by rw [hu_eq]; dsimp only; omega))
              (by rw [hu_eq, isBelow_iff]; dsimp only; omega)
          have hu_loC : (u.1, u.2.1, u.2.2 - 1) ∈ C := hlow u huS hu_nqc
          have hu_lo_in : (m.1 - 1, m.2.1 + 1, z₀ - 1) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff])
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
            (by simpa [hu_eq] using hu_loC)
          have hstep1 : AdjIn D₂ u (m.1 - 1, m.2.1 + 1, z₀ - 1) :=
            ⟨hu, hu_lo_in, adj_of_l1 (by rw [hu_eq]; dsimp only; omega)⟩
          have hstep2 : AdjIn D₂ (m.1 - 1, m.2.1 + 1, z₀ - 1) (p.1, p.2.1, z₀ - 1) :=
            ⟨hu_lo_in, hw_lo_in, adj_of_l1 (by dsimp only; omega)⟩
          exact ((Relation.ReflTransGen.single hstep1).tail hstep2).trans hw_lo_to_a₀
        · -- `w = (m.1, m.2.1 - 1, z₀)`, so `u = m`; route via `(m.1 - 1, m.2.1, z₀)`.
          have hu_eq : u = m := by rw [h]; ext <;> dsimp only [w] <;> omega
          have hmx1_in : (m.1 - 1, m.2.1, z₀) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff]; omega)
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff]; omega) hmx1
          have hstep1 : AdjIn D₂ u (m.1 - 1, m.2.1, z₀) :=
            ⟨hu, hmx1_in, adj_of_l1 (by rw [hu_eq]; dsimp only; omega)⟩
          have hstep2 : AdjIn D₂ (m.1 - 1, m.2.1, z₀) (m.1 - 2, m.2.1, z₀) :=
            ⟨hmx1_in, hbr_x2, adj_of_l1 (by dsimp only; omega)⟩
          exact ((Relation.ReflTransGen.single hstep1).tail hstep2).trans hbr_x2_to_a₀
      · -- `u = (w.1, w.2.1 - 1, z₀)`
        have hu_ne_p : u ≠ p := by
          intro heq; rw [h] at heq
          have := congrArg (fun c : Cell ↦ c.2.2) heq; dsimp only [w] at this; omega
        have huC : u ∈ C :=
          Finset.mem_of_mem_erase ((Finset.mem_insert.mp huD₁).resolve_left hu_ne_p)
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = qtop := by rw [h]; ext <;> dsimp only [w, qtop] <;> omega
          exact Relation.ReflTransGen.single
            ⟨hu, ha₀_in, adj_of_l1 (by rw [hu_eq]; dsimp only [qtop, a₀]; omega)⟩
        · have hu_eq : u = (m.1, m.2.1 - 2, z₀) := by rw [h]; ext <;> dsimp only [w] <;> omega
          have hmy2 : 0 ≤ m.2.1 - 2 := by
            have := ((isPositiveOrthant_iff C).mp hpos u huC).2.1; rw [hu_eq] at this; exact this
          have hb1_in : (m.1 - 1, m.2.1 - 2, z₀) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff]; omega)
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
            (hbox_x (m.1 - 1) (m.2.1 - 2) z₀ (by omega) le_rfl hmy2 (by omega) (by omega) le_rfl
              (by omega))
          have hb2_in : (m.1 - 2, m.2.1 - 2, z₀) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff]; omega)
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
            (hbox_x (m.1 - 2) (m.2.1 - 2) z₀ (by omega) (by omega) hmy2 (by omega) (by omega)
              le_rfl (by omega))
          have h1s : AdjIn D₂ u (m.1 - 1, m.2.1 - 2, z₀) :=
            ⟨hu, hb1_in, adj_of_l1 (by rw [hu_eq]; dsimp only; omega)⟩
          have h2s : AdjIn D₂ (m.1 - 1, m.2.1 - 2, z₀) (m.1 - 2, m.2.1 - 2, z₀) :=
            ⟨hb1_in, hb2_in, adj_of_l1 (by dsimp only; omega)⟩
          have h3s : AdjIn D₂ (m.1 - 2, m.2.1 - 2, z₀) a₀ :=
            ⟨hb2_in, ha₀_in, adj_of_l1 (by dsimp only [a₀]; omega)⟩
          exact ((Relation.ReflTransGen.single h1s).tail h2s).tail h3s
      · -- `u = (w.1, w.2.1, z₀ + 1)`: extremal cluster implies `u` is quasi-compact.
        have hu_ne_p : u ≠ p := by
          intro heq; rw [h] at heq
          have := congrArg (fun c : Cell ↦ c.2.2) heq; dsimp only [w] at this; omega
        have huC : u ∈ C :=
          Finset.mem_of_mem_erase ((Finset.mem_insert.mp huD₁).resolve_left hu_ne_p)
        have hu_eq : u = (w.1, w.2.1, z₀ + 1) := by rw [h]
        have hu_qc : IsQuasiCompactCell C u := hu_eq ▸ habove w hw_S (hu_eq ▸ huC)
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq' : u = (m.1 - 1, m.2.1, z₀ + 1) := by
            rw [hu_eq]; ext <;> dsimp only [w] <;> omega
          have hb_in : (m.1 - 2, m.2.1, z₀ + 1) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff])
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
            ((isQuasiCompactCell_iff C u).mp hu_qc _
              (dominates_of_coords (by rw [hu_eq']; dsimp only; omega))
              (by rw [hu_eq', isBelow_iff]; dsimp only; omega))
          have h1s : AdjIn D₂ u (m.1 - 2, m.2.1, z₀ + 1) :=
            ⟨hu, hb_in, adj_of_l1 (by rw [hu_eq']; dsimp only; omega)⟩
          have h2s : AdjIn D₂ (m.1 - 2, m.2.1, z₀ + 1) (m.1 - 2, m.2.1, z₀) :=
            ⟨hb_in, hbr_x2, adj_of_l1 (by dsimp only; omega)⟩
          exact ((Relation.ReflTransGen.single h1s).tail h2s).trans hbr_x2_to_a₀
        · have hu_eq' : u = (m.1, m.2.1 - 1, z₀ + 1) := by
            rw [hu_eq]; ext <;> dsimp only [w] <;> omega
          have hb1_in : (m.1 - 1, m.2.1 - 1, z₀ + 1) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff])
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
            ((isQuasiCompactCell_iff C u).mp hu_qc _
              (dominates_of_coords (by rw [hu_eq']; dsimp only; omega))
              (by rw [hu_eq', isBelow_iff]; dsimp only; omega))
          have hb2_in : (m.1 - 2, m.2.1 - 1, z₀ + 1) ∈ D₂ := hnot_wx _
            (by simp [w, Prod.ext_iff])
            (by rcases hx with rfl | rfl <;> simp [qtop, Prod.ext_iff])
            ((isQuasiCompactCell_iff C u).mp hu_qc _
              (dominates_of_coords (by rw [hu_eq']; dsimp only; omega))
              (by rw [hu_eq', isBelow_iff]; dsimp only; omega))
          have h1s : AdjIn D₂ u (m.1 - 1, m.2.1 - 1, z₀ + 1) :=
            ⟨hu, hb1_in, adj_of_l1 (by rw [hu_eq']; dsimp only; omega)⟩
          have h2s : AdjIn D₂ (m.1 - 1, m.2.1 - 1, z₀ + 1) (m.1 - 2, m.2.1 - 1, z₀ + 1) :=
            ⟨hb1_in, hb2_in, adj_of_l1 (by dsimp only; omega)⟩
          have h3s : AdjIn D₂ (m.1 - 2, m.2.1 - 1, z₀ + 1) a₀ :=
            ⟨hb2_in, ha₀_in, adj_of_l1 (by dsimp only [a₀]; omega)⟩
          exact ((Relation.ReflTransGen.single h1s).tail h2s).tail h3s
      · -- `u = (p.1, p.2.1, z₀ - 1)`: handled directly by `hw_lo_to_a₀`.
        have hu_eq : u = (p.1, p.2.1, z₀ - 1) := by rw [h]
        exact hu_eq ▸ hw_lo_to_a₀
    exact hD₁_conn.erase_of_neighbors_connected ⟨a₀, ha₀_in⟩ fun u hu v hv hwu hwv ↦
      (hnbr_w u hu hwu).trans (adjIn_symm (hnbr_w v hv hwv))
  -- Step 3 (line 536 move 1): slide `w → qtop`.
  set C₃ : Config := insert p (C.erase w)
  have hslide_wq : IsSlide (Dcol K) w qtop := by
    rw [hDcolK, isSlide_iff_dir]
    have hw_lo_mem : (p.1, p.2.1, z₀ - 1) ∈ insert p (C.erase qtop) := by
      by_cases hzp : p.2.2 = z₀ - 1
      · have heq : (p.1, p.2.1, z₀ - 1) = p := by ext <;> dsimp only; omega
        rw [heq]; exact Finset.mem_insert_self p _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [qtop, Prod.ext_iff], ?_⟩)
        rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : (p.1, p.2.1, z₀ - 1) = (m.1 - 1, m.2.1, z₀ - 1) := by
            ext <;> dsimp only <;> omega
          exact heq ▸ (hcol_above (z₀ - 1) (by omega) (by omega)).1
        · have heq : (p.1, p.2.1, z₀ - 1) = (m.1, m.2.1 - 1, z₀ - 1) := by
            ext <;> dsimp only <;> omega
          exact heq ▸ (hcol_above (z₀ - 1) (by omega) (by omega)).2
    have hq_lo_mem : (m.1 - 1, m.2.1 - 1, z₀ - 1) ∈ insert p (C.erase qtop) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [qtop, Prod.ext_iff],
        hqcol_mem (z₀ - 1) (by omega) (by omega)⟩)
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw_qtop, hwC⟩),
      fun h ↦ (Finset.mem_insert.mp h).elim hqtop_p (Finset.notMem_erase _ _),
      herase_w_conn qtop (Or.inl rfl), ?_⟩
    rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨.negY, .negZ, by simp [Dir.perp_iff],
        by ext <;> simp [w, qtop] <;> omega,
        by convert hw_lo_mem using 1; ext <;> simp [w],
        by convert hq_lo_mem using 1; ext <;> simp [w] <;> omega⟩
    · refine ⟨.negX, .negZ, by simp [Dir.perp_iff],
        by ext <;> simp [w, qtop] <;> omega,
        by convert hw_lo_mem using 1; ext <;> simp [w],
        by convert hq_lo_mem using 1; ext <;> simp [w] <;> omega⟩
  have hC₃_eq : insert qtop ((Dcol K).erase w) = C₃ := by
    rw [hDcolK]
    ext c
    simp only [C₃, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hcw, rfl | ⟨_, hcC⟩⟩)
      · exact Or.inr ⟨hw_qtop.symm, hqcol_mem z₀ (by omega) le_rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hcw, hcC⟩
    · rintro (rfl | ⟨hcw, hcC⟩)
      · exact Or.inr ⟨hwp.symm, Or.inl rfl⟩
      · by_cases hcq : c = qtop
        · exact Or.inl hcq
        · exact Or.inr ⟨hcw, Or.inr ⟨hcq, hcC⟩⟩
  have hmv_wq : ValidMove (Dcol K) C₃ := hC₃_eq ▸ ValidMove.of_slide hslide_wq
  -- Step 4 (line 536 move 2): slide `m → w`.
  have hC₃_er_m : C₃.erase m = (insert p (C.erase m)).erase w := by
    ext c
    simp only [C₃, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hcm, rfl | ⟨hcw, hcC⟩⟩
      · exact ⟨hwp.symm, Or.inl rfl⟩
      · exact ⟨hcw, Or.inr ⟨hcm, hcC⟩⟩
    · rintro ⟨hcw, rfl | ⟨hcm, hcC⟩⟩
      · exact ⟨hmp.symm, Or.inl rfl⟩
      · exact ⟨hcm, Or.inr ⟨hcw, hcC⟩⟩
  have hslide_mw : IsSlide C₃ m w := by
    rw [isSlide_iff_dir]
    have hqtop_in_C₃ : qtop ∈ C₃ :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw_qtop.symm, hqcol_mem z₀ (by omega) le_rfl⟩)
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwm.symm, hmC⟩),
      fun h ↦ (Finset.mem_insert.mp h).elim hwp (Finset.notMem_erase _ _),
      hC₃_er_m ▸ herase_w_conn m (Or.inr rfl), ?_⟩
    rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨.negX, .negY, by simp [Dir.perp_iff],
        by ext <;> simp [w] <;> omega,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [w, Prod.ext_iff]; omega,
          by convert hmy1 using 1; ext <;> simp [hmz0]⟩),
        by convert hqtop_in_C₃ using 1; ext <;> simp [qtop, hmz0]⟩
    · refine ⟨.negY, .negX, by simp [Dir.perp_iff],
        by ext <;> simp [w] <;> omega,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [w, Prod.ext_iff]; omega,
          by convert hmx1 using 1; ext <;> simp [hmz0]⟩),
        by convert hqtop_in_C₃ using 1; ext <;> simp [qtop, hmz0]⟩
  have hC₄_eq : insert w (C₃.erase m) = insert p (C.erase m) := by
    ext c
    simp only [C₃, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hcm, rfl | ⟨_, hcC⟩⟩)
      · exact Or.inr ⟨hwm, hwC⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hcm, hcC⟩
    · rintro (rfl | ⟨hcm, hcC⟩)
      · exact Or.inr ⟨hmp.symm, Or.inl rfl⟩
      · by_cases hcw : c = w
        · exact Or.inl hcw
        · exact Or.inr ⟨hcm, Or.inr ⟨hcw, hcC⟩⟩
  have hmv_mw : ValidMove C₃ (insert p (C.erase m)) := hC₄_eq ▸ ValidMove.of_slide hslide_mw
  -- Assemble the full trace: `[C, Dcol 0] ++ tcol.tail ++ [C₃, insert p (C.erase m)]`.
  have htr1 : IsValidTrace (C :: tcol) := by
    cases ht : tcol with
    | nil => exact absurd ht htcol_val.nonempty
    | cons a rest =>
      rw [ht, List.head?_cons, Option.some.injEq] at htcol_head
      subst htcol_head
      exact isValidTrace_cons_cons.mpr ⟨hDcol0 ▸ ValidMove.of_slide hslide_qp, ht ▸ htcol_val⟩
  have htr1_last : (C :: tcol).getLast? = some (Dcol K) := by
    cases ht : tcol with
    | nil => exact absurd ht htcol_val.nonempty
    | cons a rest => simpa [ht] using htcol_last
  have htr2 : IsValidTrace [Dcol K, C₃, insert p (C.erase m)] :=
    isValidTrace_cons_cons.mpr
      ⟨hmv_wq, isValidTrace_cons_cons.mpr ⟨hmv_mw, isValidTrace_singleton _⟩⟩
  let trace : List Config := (C :: tcol) ++ [C₃, insert p (C.erase m)]
  have htrace_val : IsValidTrace trace := htr1.append_tail htr2 htr1_last rfl
  have htrace_mv : traceMoves trace = l1Dist m p + 2 := by
    have h1 : traceMoves trace =
        traceMoves (C :: tcol) + traceMoves [Dcol K, C₃, insert p (C.erase m)] :=
      traceMoves_append_tail (t₁ := C :: tcol) (t₂ := [Dcol K, C₃, insert p (C.erase m)])
        (List.cons_ne_nil C tcol) (by simp)
    have h2 : traceMoves (C :: tcol) = K + 1 := by
      cases ht : tcol with
      | nil => exact absurd ht htcol_val.nonempty
      | cons a rest =>
        simp only [traceMoves_cons_cons]
        rw [ht] at htcol_mv
        omega
    have h3 : traceMoves [Dcol K, C₃, insert p (C.erase m)] = 2 := by simp
    have hl1 : l1Dist m p = K + 1 := by
      rw [l1Dist_eq_sum]
      rcases hpcol with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp only [K] <;> omega
    omega
  have hw_qc_final : IsQuasiCompactCell (insert p (C.erase m)) w := by
    rw [isQuasiCompactCell_iff]
    intro c hdom hnb
    have hw_qc : IsQuasiCompactCell C w := by
      rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : w = (m.1 - 1, m.2.1, z₀) := by ext <;> dsimp only [w] <;> omega
        exact this ▸ hmx1_qc
      · have : w = (m.1, m.2.1 - 1, z₀) := by ext <;> dsimp only [w] <;> omega
        exact this ▸ hmy1_qc
    have hcC : c ∈ C := (isQuasiCompactCell_iff C w).mp hw_qc c hdom hnb
    have hcm : c ≠ m := by
      intro heq; subst heq
      rcases hpcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [dominates_iff_of_nonneg (by dsimp only [w]; omega) (by dsimp only [w]; omega)
          (by dsimp only [w]; omega)] at hdom
        dsimp only [w] at hdom; omega
      · rw [dominates_iff_of_nonneg (by dsimp only [w]; omega) (by dsimp only [w]; omega)
          (by dsimp only [w]; omega)] at hdom
        dsimp only [w] at hdom; omega
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcm, hcC⟩)
  have htrace_last : trace.getLast? = some (insert p (C.erase m)) := by
    change ((C :: tcol) ++ [C₃, insert p (C.erase m)]).getLast? = some (insert p (C.erase m))
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  exact ⟨trace, htrace_val, rfl, htrace_last, htrace_mv, hmv_mw.isConnected_target, hw_qc_final⟩

/-- **Exact Soundness Boundary of Algorithm 2 `Fix` Case (iii) (`main.tex:531-536, 598-622`)**:
Whenever `FixCaseIiiSpec C z₀ S m p q` holds AND `2 ≤ m.1 ∨ 2 ≤ m.2.1`, the exact move sequence
of lines 532–536 preserves connectivity, executes in exactly `l1Dist m p + 2` valid moves,
produces `insert p (C.erase m)`, and leaves the relocated module `(p.1, p.2.1, z₀)` quasi-compact.
Together with `lem_fix_connected_refuted_line532` and `lem_fix_connected_refuted_line534` (where
`m.1 = 1 ∧ m.2.1 = 1`), this characterizes the exact boundary of Case (iii). -/
theorem fix_case_iii_sound_of_ge_two {C : Config} {z₀ : ℤ} {S : Config}
    {m p q : Cell} (hspec : FixCaseIiiSpec C z₀ S m p q) (hge : 2 ≤ m.1 ∨ 2 ≤ m.2.1) :
    ∃ trace : List Config,
      IsValidTrace trace ∧
      trace.head? = some C ∧
      trace.getLast? = some (insert p (C.erase m)) ∧
      traceMoves trace = l1Dist m p + 2 ∧
      IsConnected (insert p (C.erase m)) ∧
      IsQuasiCompactCell (insert p (C.erase m)) (p.1, p.2.1, z₀) := by
  rcases hge with hmx2 | hmy2
  · exact fix_case_iii_sound_of_two_le_x hspec hmx2
  · obtain ⟨t, ht_val, ht_head, ht_last, ht_mv, ht_conn, ht_qc⟩ :=
      fix_case_iii_sound_of_two_le_x (fixCaseIiiSpec_swapXY hspec) hmy2
    have himg_invol : ∀ X : Config, (X.image swapXY).image swapXY = X := by
      intro X; ext c; simp only [mem_image_swapXY]; rw [swapXY_involutive]
    have htarget : (insert (swapXY p) ((C.image swapXY).erase (swapXY m))).image swapXY =
        insert p (C.erase m) := by
      rw [image_swapXY_insert, image_swapXY_erase, himg_invol, swapXY_involutive, swapXY_involutive]
    refine ⟨t.map (Finset.image swapXY), isValidTrace_map_swapXY ht_val, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.head?_map, ht_head, Option.map_some, himg_invol]
    · simp only [List.getLast?_map, ht_last, Option.map_some, htarget]
    · have hmap_mv :
          ∀ L : List Config, traceMoves (L.map (Finset.image swapXY)) = traceMoves L := by
        intro L
        induction L with
        | nil => simp only [List.map_nil]
        | cons a as ih =>
          cases as with
          | nil => simp
          | cons b bs =>
            simp only [List.map_cons] at ih
            simp only [List.map_cons, traceMoves_cons_cons, ih]
      rw [hmap_mv, ht_mv, l1Dist_swapXY]
    · exact htarget ▸ isConnected_image_swapXY ht_conn
    · have hswap_w : swapXY ((swapXY p).1, (swapXY p).2.1, z₀) = (p.1, p.2.1, z₀) := by
        simp [swapXY]
      rw [← htarget, ← hswap_w]
      exact isQuasiCompactCell_swapXY.mpr ht_qc


/-- Concrete non-vacuity witness for `fix_case_iii_sound_of_ge_two` on a 14-module configuration
with `m = (2, 1, 2)`, `p = (1, 1, 1)`, and `q = (1, 0, 1)`. -/
theorem fix_case_iii_sound_witness :
    let C : Config :=
      {(0, 0, 0), (0, 1, 0), (1, 0, 0),
       (0, 0, 1), (0, 1, 1), (1, 0, 1), (2, 0, 1), (2, 1, 1),
       (0, 0, 2), (0, 1, 2), (1, 0, 2), (1, 1, 2), (2, 0, 2), (2, 1, 2)}
    let S : Config := {(0, 0, 2), (0, 1, 2), (1, 0, 2), (1, 1, 2), (2, 0, 2), (2, 1, 2)}
    FixCaseIiiSpec C 2 S (2, 1, 2) (1, 1, 1) (1, 0, 1) ∧ (2 ≤ (2 : ℤ) ∨ 2 ≤ (1 : ℤ)) ∧
    ∃ trace : List Config,
      IsValidTrace trace ∧ trace.head? = some C ∧
      trace.getLast? = some (insert (1, 1, 1) (C.erase (2, 1, 2))) ∧
      traceMoves trace = l1Dist (2, 1, 2) (1, 1, 1) + 2 ∧
      IsConnected (insert (1, 1, 1) (C.erase (2, 1, 2))) ∧
      IsQuasiCompactCell (insert (1, 1, 1) (C.erase (2, 1, 2))) (1, 1, 2) := by
  intro C S
  have hC_conn : IsConnected C := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 0)) (b := (0, 1, 0)) (by simp) adj_dy
    have h2 := h1.insert_of_adj (a := (0, 0, 0)) (b := (1, 0, 0)) (by simp) adj_dx
    have h3 := h2.insert_of_adj (a := (0, 0, 0)) (b := (0, 0, 1)) (by simp) adj_dz
    have h4 := h3.insert_of_adj (a := (0, 0, 1)) (b := (0, 1, 1)) (by simp) adj_dy
    have h5 := h4.insert_of_adj (a := (0, 0, 1)) (b := (1, 0, 1)) (by simp) adj_dx
    have h6 := h5.insert_of_adj (a := (1, 0, 1)) (b := (2, 0, 1)) (by simp) adj_dx
    have h7 := h6.insert_of_adj (a := (2, 0, 1)) (b := (2, 1, 1)) (by simp) adj_dy
    have h8 := h7.insert_of_adj (a := (0, 0, 1)) (b := (0, 0, 2)) (by simp) adj_dz
    have h9 := h8.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) adj_dy
    have h10 := h9.insert_of_adj (a := (0, 0, 2)) (b := (1, 0, 2)) (by simp) adj_dx
    have h11 := h10.insert_of_adj (a := (1, 0, 2)) (b := (1, 1, 2)) (by simp) adj_dy
    have h12 := h11.insert_of_adj (a := (1, 0, 2)) (b := (2, 0, 2)) (by simp) adj_dx
    have h13 := h12.insert_of_adj (a := (2, 0, 2)) (b := (2, 1, 2)) (by simp) adj_dy
    have heq : C = {(2, 1, 2), (2, 0, 2), (1, 1, 2), (1, 0, 2), (0, 1, 2), (0, 0, 2),
        (2, 1, 1), (2, 0, 1), (1, 0, 1), (0, 1, 1), (0, 0, 1),
        (1, 0, 0), (0, 1, 0), (0, 0, 0)} := by decide
    exact heq ▸ h13
  have hpos : IsPositiveOrthant C := by
    rw [isPositiveOrthant_iff]; intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩
  have hS_conn : IsConnected S := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) adj_dy
    have h2 := h1.insert_of_adj (a := (0, 0, 2)) (b := (1, 0, 2)) (by simp) adj_dx
    have h3 := h2.insert_of_adj (a := (1, 0, 2)) (b := (1, 1, 2)) (by simp) adj_dy
    have h4 := h3.insert_of_adj (a := (1, 0, 2)) (b := (2, 0, 2)) (by simp) adj_dx
    have h5 := h4.insert_of_adj (a := (2, 0, 2)) (b := (2, 1, 2)) (by simp) adj_dy
    have heq : S = {(2, 1, 2), (2, 0, 2), (1, 1, 2), (1, 0, 2), (0, 1, 2), (0, 0, 2)} := by decide
    exact heq ▸ h5
  have hS_clus : IsCluster C 2 S := by
    rw [isCluster_iff]
    refine ⟨fun c hc ↦ ?_, hS_conn, fun _ _ v hv _ ↦ ?_⟩
    · rw [mem_slice_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    · obtain ⟨hvC, hvz⟩ := (mem_slice_iff C 2 v).mp hv
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hvC
      rcases hvC with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at hvz; omega) | decide
  have hqc_S : ∀ w ∈ ({(0, 0, 2), (0, 1, 2), (1, 0, 2), (1, 1, 2), (2, 0, 2)} : Config),
      IsQuasiCompactCell C w := by
    intro w hw
    rw [isQuasiCompactCell_iff]; intro c hdom hnb
    rcases c with ⟨x, y, z⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
      rw [isBelow_iff] at hnb; dsimp only at hdom hnb
      have : x = 0 ∧ y = 0 ∧ z = 2 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩; decide
    · rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
      rw [isBelow_iff] at hnb; dsimp only at hdom hnb
      have hx0 : x = 0 := by omega
      subst hx0
      have hy : y = 0 ∨ y = 1 := by omega
      rcases hy with rfl | rfl
      · have hz : z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz with rfl | rfl | rfl <;> decide
      · have hz : z = 2 := by omega
        subst hz; decide
    · rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
      rw [isBelow_iff] at hnb; dsimp only at hdom hnb
      have hy0 : y = 0 := by omega
      subst hy0
      have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with rfl | rfl
      · have hz : z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz with rfl | rfl | rfl <;> decide
      · have hz : z = 2 := by omega
        subst hz; decide
    · rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
      rw [isBelow_iff] at hnb; dsimp only at hdom hnb
      have hx : x = 0 ∨ x = 1 := by omega
      have hy : y = 0 ∨ y = 1 := by omega
      have hz : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals first | omega | decide
    · rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
      rw [isBelow_iff] at hnb; dsimp only at hdom hnb
      have hy0 : y = 0 := by omega
      subst hy0
      have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      have hz : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals first | omega | decide
  have hm_nqc : ¬ IsQuasiCompactCell C (2, 1, 2) := fun h ↦ by
    have hmem : (1, 1, 1) ∈ C := (isQuasiCompactCell_iff C _).mp h (1, 1, 1)
      (by rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)]; decide)
      (by rw [isBelow_iff]; decide)
    exact absurd hmem (by decide)
  have hm_na : IsNonarticulate C (2, 1, 2) := by
    rw [isNonarticulate_iff]
    refine ⟨by decide, ?_⟩
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 0)) (b := (0, 1, 0)) (by simp) adj_dy
    have h2 := h1.insert_of_adj (a := (0, 0, 0)) (b := (1, 0, 0)) (by simp) adj_dx
    have h3 := h2.insert_of_adj (a := (0, 0, 0)) (b := (0, 0, 1)) (by simp) adj_dz
    have h4 := h3.insert_of_adj (a := (0, 0, 1)) (b := (0, 1, 1)) (by simp) adj_dy
    have h5 := h4.insert_of_adj (a := (0, 0, 1)) (b := (1, 0, 1)) (by simp) adj_dx
    have h6 := h5.insert_of_adj (a := (1, 0, 1)) (b := (2, 0, 1)) (by simp) adj_dx
    have h7 := h6.insert_of_adj (a := (2, 0, 1)) (b := (2, 1, 1)) (by simp) adj_dy
    have h8 := h7.insert_of_adj (a := (0, 0, 1)) (b := (0, 0, 2)) (by simp) adj_dz
    have h9 := h8.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) adj_dy
    have h10 := h9.insert_of_adj (a := (0, 0, 2)) (b := (1, 0, 2)) (by simp) adj_dx
    have h11 := h10.insert_of_adj (a := (1, 0, 2)) (b := (1, 1, 2)) (by simp) adj_dy
    have h12 := h11.insert_of_adj (a := (1, 0, 2)) (b := (2, 0, 2)) (by simp) adj_dx
    have heq : C.erase (2, 1, 2) =
        {(2, 0, 2), (1, 1, 2), (1, 0, 2), (0, 1, 2), (0, 0, 2),
         (2, 1, 1), (2, 0, 1), (1, 0, 1), (0, 1, 1), (0, 0, 1),
         (1, 0, 0), (0, 1, 0), (0, 0, 0)} := by decide
    exact heq ▸ h12
  have hspec : FixCaseIiiSpec C 2 S (2, 1, 2) (1, 1, 1) (1, 0, 1) := by
    refine ⟨hC_conn, hpos,
      (isExtremalCluster_iff C 2 S).mpr ⟨hS_clus, ⟨(2, 1, 2), by decide, hm_nqc⟩,
        fun w hw hup ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hup (by decide)⟩,
      (isFixable_iff C 2 S (2, 1, 2)).mpr ⟨hS_clus, by decide, fun w hw _ hne ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hqc_S _ (by decide)
        · exact hqc_S _ (by decide)
        · exact hqc_S _ (by decide)
        · exact hqc_S _ (by decide)
        · exact hqc_S _ (by decide)
        · exact absurd rfl hne⟩,
      hm_nqc, hm_na, fun w hw hnq ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hqc_S _ (by decide)) hnq
        · exact absurd (hqc_S _ (by decide)) hnq
        · exact absurd (hqc_S _ (by decide)) hnq
        · exact absurd (hqc_S _ (by decide)) hnq
        · exact absurd (hqc_S _ (by decide)) hnq
        · decide,
      by decide, by decide, by decide, by decide, fun _ ↦ by decide,
      Or.inl ⟨rfl, rfl⟩, by decide, by decide, by decide, fun z hz1 hz2 ↦ by
        dsimp only at hz1
        have : z = 2 := by omega
        subst this; exact ⟨by decide, by decide⟩, rfl⟩
  exact ⟨hspec, Or.inl le_rfl, fix_case_iii_sound_of_ge_two hspec (Or.inl le_rfl)⟩


end Papers.arxiv_2507_04170

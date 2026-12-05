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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2507_04170.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Reconfiguring Between Compact Configurations (Section 5, Lemma 8)

Formalizes Lemma 8 (`lem:comp2comp`, `main.tex:853-877`)
unconditionally under standard Lean axioms.

## Main definitions

- `compactWalkStepM`: a computable `O(1)`-time single-move selector (instrumented with
  `Cslib.Algorithms.Lean.TimeM ℕ`) that advances a module monotonically along the outer
  staircase of a compact backbone `D` toward a target compact-extending cell `m₂`.
- `compactWalkM`: iterates `compactWalkStepM` to produce the full surface-walk trace between
  `insert m₁ D` and `insert m₂ D` in `1` tick per move.

## Main results

- `lem_comp2comp`: any two compact `n`-module configurations `C₁, C₂` in the positive orthant
  can be reconfigured into one another in at most `totalL1Norm C₁ + totalL1Norm C₂` valid
  sliding-cube moves (in fact at most `(C₁ \ C₂).sum l1Norm + (C₂ \ C₁).sum l1Norm`),
  staying strictly inside the bounding box of `C₁ ∪ C₂` (`InPlaceTrace C₁ C₂ 0`).
- `compactWalkM_time_eq_moves`: each move of the single-module staircase walk is computed in
  exactly `1` `TimeM` tick (`O(1)` time per move).
- `lem_comp2comp_witness`: concrete non-degenerate 3D non-vacuity witness on two distinct
  4-cube compact configurations.
-/

public section

namespace Papers.arxiv_2507_04170

open Cslib.Algorithms.Lean

/-- Predicate stating that `d` is one of the three coordinate-decreasing directions. -/
def IsNegDir (d : Dir) : Prop := d = .negX ∨ d = .negY ∨ d = .negZ

/-- Predicate stating that cell `q` lies inside the coordinate box spanned by `a` and `b`. -/
def InPairBox (a b q : Cell) : Prop :=
  min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 ∧
  min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 ∧
  min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2

private theorem inPairBox_left (a b : Cell) : InPairBox a b a := by
  simp only [InPairBox]
  exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _,
    min_le_left _ _, le_max_left _ _⟩

private theorem inPairBox_trans {a b p q : Cell}
    (hp : InPairBox a b p) (hq : InPairBox p b q) : InPairBox a b q := by
  simp only [InPairBox] at hp hq ⊢
  omega

private theorem inBBox_of_inPairBox {S : Config} {a b q : Cell}
    (ha : a ∈ S) (hb : b ∈ S) (hq : InPairBox a b q) : InBBox S q := by
  rw [inBBox_iff]
  simp only [InPairBox] at hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : a.1 ≤ b.1
    · exact ⟨a, ha, by omega⟩
    · exact ⟨b, hb, by omega⟩
  · by_cases h : a.1 ≤ b.1
    · exact ⟨b, hb, by omega⟩
    · exact ⟨a, ha, by omega⟩
  · by_cases h : a.2.1 ≤ b.2.1
    · exact ⟨a, ha, by omega⟩
    · exact ⟨b, hb, by omega⟩
  · by_cases h : a.2.1 ≤ b.2.1
    · exact ⟨b, hb, by omega⟩
    · exact ⟨a, ha, by omega⟩
  · by_cases h : a.2.2 ≤ b.2.2
    · exact ⟨a, ha, by omega⟩
    · exact ⟨b, hb, by omega⟩
  · by_cases h : a.2.2 ≤ b.2.2
    · exact ⟨b, hb, by omega⟩
    · exact ⟨a, ha, by omega⟩

/-- One `O(1)`-time step advancing a module at `p` along the staircase of compact backbone `D`
strictly closer (in $L_1$ distance) to target `m₂`. -/
def compactWalkStepM (D : Config) (p m₂ : Cell) : TimeM ℕ Cell := do
  let _ ← TimeM.tick 1
  if m₂.1 < p.1 ∧ Dir.negX.step p ∉ D then pure (Dir.negX.step p)
  else if m₂.2.1 < p.2.1 ∧ Dir.negY.step p ∉ D then pure (Dir.negY.step p)
  else if m₂.2.2 < p.2.2 ∧ Dir.negZ.step p ∉ D then pure (Dir.negZ.step p)
  else
    let d : Dir :=
      if m₂.1 < p.1 then .negX
      else if m₂.2.1 < p.2.1 then .negY
      else .negZ
    let e : Dir :=
      if p.1 < m₂.1 then .posX
      else if p.2.1 < m₂.2.1 then .posY
      else .posZ
    if e.step (d.step p) ∈ D then pure (e.step p)
    else pure (d.step (e.step p))

/-- Each call to `compactWalkStepM` costs exactly `1` `TimeM` tick. -/
theorem compactWalkStepM_time (D : Config) (p m₂ : Cell) :
    (compactWalkStepM D p m₂).time = 1 := by
  simp only [compactWalkStepM, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp [TimeM.time_pure]

private theorem compact_step_neg_mem {D : Config} (hD : IsCompact D) (hpos : IsPositiveOrthant D)
    {c : Cell} (hc : c ∈ D) {d : Dir} (hd : IsNegDir d)
    (hge : (d = .negX → 0 < c.1) ∧ (d = .negY → 0 < c.2.1) ∧ (d = .negZ → 0 < c.2.2)) :
    d.step c ∈ D := by
  obtain ⟨hx, hy, hz⟩ := (isPositiveOrthant_iff D).mp hpos c hc
  apply (isCompactCell_iff D c).mp ((isCompact_iff D).mp hD c hc)
  rw [dominates_iff_of_nonneg hx hy hz]
  rcases hd with rfl | rfl | rfl
  · have := hge.1 rfl; simp only [Dir.step_negX]; omega
  · have := hge.2.1 rfl; simp only [Dir.step_negY]; omega
  · have := hge.2.2 rfl; simp only [Dir.step_negZ]; omega

private theorem compact_step_pos_notMem {D : Config} (hD : IsCompact D)
    {p : Cell} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) (hpD : p ∉ D)
    {e : Dir} (he : e = .posX ∨ e = .posY ∨ e = .posZ) : e.step p ∉ D := by
  intro hmem
  apply hpD
  apply (isCompactCell_iff D (e.step p)).mp ((isCompact_iff D).mp hD (e.step p) hmem)
  rcases he with rfl | rfl | rfl
  · rw [dominates_iff_of_nonneg (by simp; omega) (by simp; omega) (by simp; omega)]
    simp only [Dir.step_posX]; omega
  · rw [dominates_iff_of_nonneg (by simp; omega) (by simp; omega) (by simp; omega)]
    simp only [Dir.step_posY]; omega
  · rw [dominates_iff_of_nonneg (by simp; omega) (by simp; omega) (by simp; omega)]
    simp only [Dir.step_posZ]; omega

private theorem compact_dec_slide {D : Config} (hD : IsCompact D) (hpos : IsPositiveOrthant D)
    (hDne : D.Nonempty) {p m₂ : Cell}
    (hp_pos : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hm₂_pos : 0 ≤ m₂.1 ∧ 0 ≤ m₂.2.1 ∧ 0 ≤ m₂.2.2)
    (hpD : p ∉ D) (hnbr : ∃ k, IsNegDir k ∧ k.step p ∈ D)
    {d : Dir} (hd : IsNegDir d)
    (hdec : (d = .negX → m₂.1 < p.1) ∧ (d = .negY → m₂.2.1 < p.2.1) ∧
      (d = .negZ → m₂.2.2 < p.2.2))
    (hdnot : d.step p ∉ D) :
    let q := d.step p
    ValidMove (insert p D) (insert q D) ∧
    q ∉ D ∧ (0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2) ∧
    InPairBox p m₂ q ∧ (∃ k, IsNegDir k ∧ k.step q ∈ D) ∧
    l1Dist q m₂ + 1 = l1Dist p m₂ := by
  intro q
  obtain ⟨k, hk_neg, hkD⟩ := hnbr
  have hkd : k ≠ d := by rintro rfl; exact hdnot hkD
  have hperp : d.Perp k := by
    rw [Dir.perp_iff]
    rcases hd with rfl | rfl | rfl <;> rcases hk_neg with rfl | rfl | rfl <;>
      simp_all
  have hdkD : d.step (k.step p) ∈ D := by
    apply compact_step_neg_mem hD hpos hkD hd
    rcases hd with rfl | rfl | rfl <;> rcases hk_neg with rfl | rfl | rfl <;>
      simp_all <;> omega
  have hDconn : IsConnected D := hD.isConnected hpos hDne
  have her : (insert p D).erase p = D := Finset.erase_insert hpD
  have hslide : IsSlide (insert p D) p q := by
    rw [isSlide_iff_dir]
    refine ⟨Finset.mem_insert_self p D, ?_, by rwa [her], d, k, hperp, rfl,
      Finset.mem_insert_of_mem hkD, Finset.mem_insert_of_mem hdkD⟩
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmemD
    · exact Dir.step_ne_self d p heq
    · exact hdnot hmemD
  have hmv : ValidMove (insert p D) (insert q D) := by
    have := ValidMove.of_slide hslide
    rwa [her] at this
  refine ⟨hmv, hdnot, ?_, ?_, ⟨k, hk_neg, by rwa [Dir.step_comm]⟩, ?_⟩
  · rcases hd with rfl | rfl | rfl
    · have := hdec.1 rfl; simp only [q, Dir.step_negX]; omega
    · have := hdec.2.1 rfl; simp only [q, Dir.step_negY]; omega
    · have := hdec.2.2 rfl; simp only [q, Dir.step_negZ]; omega
  · simp only [InPairBox]
    rcases hd with rfl | rfl | rfl
    · have := hdec.1 rfl; simp only [q, Dir.step_negX]; omega
    · have := hdec.2.1 rfl; simp only [q, Dir.step_negY]; omega
    · have := hdec.2.2 rfl; simp only [q, Dir.step_negZ]; omega
  · simp only [l1Dist_eq_sum]
    rcases hd with rfl | rfl | rfl
    · have := hdec.1 rfl; simp only [q, Dir.step_negX]; omega
    · have := hdec.2.1 rfl; simp only [q, Dir.step_negY]; omega
    · have := hdec.2.2 rfl; simp only [q, Dir.step_negZ]; omega

private theorem compact_inc_step {D : Config} (hD : IsCompact D) (hpos : IsPositiveOrthant D)
    (hDne : D.Nonempty) {p m₂ : Cell}
    (hp_pos : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hm₂_pos : 0 ≤ m₂.1 ∧ 0 ≤ m₂.2.1 ∧ 0 ≤ m₂.2.2)
    (hpD : p ∉ D) {d e : Dir}
    (hd_neg : IsNegDir d)
    (hd_dec : (d = .negX → m₂.1 < p.1) ∧ (d = .negY → m₂.2.1 < p.2.1) ∧
      (d = .negZ → m₂.2.2 < p.2.2))
    (hd_mem : d.step p ∈ D)
    (he_pos : e = .posX ∨ e = .posY ∨ e = .posZ)
    (he_inc : (e = .posX → p.1 < m₂.1) ∧ (e = .posY → p.2.1 < m₂.2.1) ∧
      (e = .posZ → p.2.2 < m₂.2.2)) :
    let q := if e.step (d.step p) ∈ D then e.step p else d.step (e.step p)
    ValidMove (insert p D) (insert q D) ∧
    q ∉ D ∧ (0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2) ∧
    InPairBox p m₂ q ∧ (∃ k, IsNegDir k ∧ k.step q ∈ D) ∧
    l1Dist q m₂ < l1Dist p m₂ := by
  have hperp : d.Perp e := by
    rw [Dir.perp_iff]
    rcases hd_neg with rfl | rfl | rfl <;> rcases he_pos with rfl | rfl | rfl
    · have := hd_dec.1 rfl; have := he_inc.1 rfl; omega
    · exact ⟨by decide, by simp⟩
    · exact ⟨by decide, by simp⟩
    · exact ⟨by decide, by simp⟩
    · have := hd_dec.2.1 rfl; have := he_inc.2.1 rfl; omega
    · exact ⟨by decide, by simp⟩
    · exact ⟨by decide, by simp⟩
    · exact ⟨by decide, by simp⟩
    · have := hd_dec.2.2 rfl; have := he_inc.2.2 rfl; omega
  have he_notMem : e.step p ∉ D := compact_step_pos_notMem hD hp_pos hpD he_pos
  have hDconn : IsConnected D := hD.isConnected hpos hDne
  have her : (insert p D).erase p = D := Finset.erase_insert hpD
  dsimp only
  by_cases hed : e.step (d.step p) ∈ D
  · simp only [hed, ↓reduceIte]
    have hslide : IsSlide (insert p D) p (e.step p) := by
      rw [isSlide_iff_dir]
      refine ⟨Finset.mem_insert_self p D, ?_, by rwa [her], e, d, hperp.symm, rfl,
        Finset.mem_insert_of_mem hd_mem, Finset.mem_insert_of_mem hed⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact Dir.step_ne_self e p h1
      · exact he_notMem h2
    have hmv : ValidMove (insert p D) (insert (e.step p) D) := by
      have := ValidMove.of_slide hslide; rwa [her] at this
    refine ⟨hmv, he_notMem, ?_, ?_, ⟨d, hd_neg, by rwa [Dir.step_comm]⟩, ?_⟩
    · rcases he_pos with rfl | rfl | rfl <;> simp <;> omega
    · simp only [InPairBox]
      rcases he_pos with rfl | rfl | rfl
      · have := he_inc.1 rfl; simp only [Dir.step_posX]; omega
      · have := he_inc.2.1 rfl; simp only [Dir.step_posY]; omega
      · have := he_inc.2.2 rfl; simp only [Dir.step_posZ]; omega
    · simp only [l1Dist_eq_sum]
      rcases he_pos with rfl | rfl | rfl
      · have := he_inc.1 rfl; simp only [Dir.step_posX]; omega
      · have := he_inc.2.1 rfl; simp only [Dir.step_posY]; omega
      · have := he_inc.2.2 rfl; simp only [Dir.step_posZ]; omega
  · simp only [hed, ↓reduceIte]
    have hde_notMem : d.step (e.step p) ∉ D := by rwa [Dir.step_comm]
    have hconv : IsConvexTransition (insert p D) p (d.step (e.step p)) := by
      rw [isConvexTransition_iff_dir]
      refine ⟨Finset.mem_insert_self p D, ?_, by rwa [her], d, e, hperp,
        Finset.mem_insert_of_mem hd_mem, ?_, rfl⟩
      · intro hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact Dir.step_perp_ne_self hperp p h1
        · exact hde_notMem h2
      · intro hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact Dir.step_ne_self e p h1
        · exact he_notMem h2
    have hmv : ValidMove (insert p D) (insert (d.step (e.step p)) D) := by
      have := ValidMove.of_convexTransition hconv; rwa [her] at this
    have heneg_neg : IsNegDir e.neg := by
      rcases he_pos with rfl | rfl | rfl <;> simp [IsNegDir]
    have hnbr' : e.neg.step (d.step (e.step p)) ∈ D := by
      rw [Dir.step_comm, Dir.step_neg_step]; exact hd_mem
    refine ⟨hmv, hde_notMem, ?_, ?_, ⟨e.neg, heneg_neg, hnbr'⟩, ?_⟩
    · rcases hd_neg with rfl | rfl | rfl <;> rcases he_pos with rfl | rfl | rfl
      · have := hd_dec.1 rfl; simp; omega
      · have := hd_dec.1 rfl; simp; omega
      · have := hd_dec.1 rfl; simp; omega
      · have := hd_dec.2.1 rfl; simp; omega
      · have := hd_dec.2.1 rfl; simp; omega
      · have := hd_dec.2.1 rfl; simp; omega
      · have := hd_dec.2.2 rfl; simp; omega
      · have := hd_dec.2.2 rfl; simp; omega
      · have := hd_dec.2.2 rfl; simp; omega
    · simp only [InPairBox]
      rcases hd_neg with rfl | rfl | rfl <;> rcases he_pos with rfl | rfl | rfl
      · have := hd_dec.1 rfl; have := he_inc.1 rfl; omega
      · have := hd_dec.1 rfl; have := he_inc.2.1 rfl; simp; omega
      · have := hd_dec.1 rfl; have := he_inc.2.2 rfl; simp; omega
      · have := hd_dec.2.1 rfl; have := he_inc.1 rfl; simp; omega
      · have := hd_dec.2.1 rfl; have := he_inc.2.1 rfl; omega
      · have := hd_dec.2.1 rfl; have := he_inc.2.2 rfl; simp; omega
      · have := hd_dec.2.2 rfl; have := he_inc.1 rfl; simp; omega
      · have := hd_dec.2.2 rfl; have := he_inc.2.1 rfl; simp; omega
      · have := hd_dec.2.2 rfl; have := he_inc.2.2 rfl; omega
    · simp only [l1Dist_eq_sum]
      rcases hd_neg with rfl | rfl | rfl <;> rcases he_pos with rfl | rfl | rfl
      · have := hd_dec.1 rfl; have := he_inc.1 rfl; omega
      · have := hd_dec.1 rfl; have := he_inc.2.1 rfl; simp; omega
      · have := hd_dec.1 rfl; have := he_inc.2.2 rfl; simp; omega
      · have := hd_dec.2.1 rfl; have := he_inc.1 rfl; simp; omega
      · have := hd_dec.2.1 rfl; have := he_inc.2.1 rfl; omega
      · have := hd_dec.2.1 rfl; have := he_inc.2.2 rfl; simp; omega
      · have := hd_dec.2.2 rfl; have := he_inc.1 rfl; simp; omega
      · have := hd_dec.2.2 rfl; have := he_inc.2.1 rfl; simp; omega
      · have := hd_dec.2.2 rfl; have := he_inc.2.2 rfl; omega

/-- Core single-step invariant of `compactWalkStepM`: whenever `p ≠ m₂`, the selected cell `q`
is reached by a single valid move, stays in the box spanned by `p` and `m₂`, retains a lower
neighbor in `D`, and strictly decreases `l1Dist · m₂`. -/
theorem compactWalkStepM_spec {D : Config} (hD : IsCompact D) (hpos : IsPositiveOrthant D)
    (hDne : D.Nonempty) {p m₂ : Cell}
    (hp_pos : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hm₂_pos : 0 ≤ m₂.1 ∧ 0 ≤ m₂.2.1 ∧ 0 ≤ m₂.2.2)
    (hpD : p ∉ D) (hm₂D : m₂ ∉ D) (hm₂_comp : IsCompact (insert m₂ D))
    (hnbr : ∃ k, IsNegDir k ∧ k.step p ∈ D) (hne : p ≠ m₂) :
    let q := (compactWalkStepM D p m₂).ret
    ValidMove (insert p D) (insert q D) ∧
    q ∉ D ∧ (0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2) ∧
    InPairBox p m₂ q ∧ (∃ k, IsNegDir k ∧ k.step q ∈ D) ∧
    l1Dist q m₂ < l1Dist p m₂ := by
  have hret_eq : (compactWalkStepM D p m₂).ret =
      if m₂.1 < p.1 ∧ Dir.negX.step p ∉ D then Dir.negX.step p
      else if m₂.2.1 < p.2.1 ∧ Dir.negY.step p ∉ D then Dir.negY.step p
      else if m₂.2.2 < p.2.2 ∧ Dir.negZ.step p ∉ D then Dir.negZ.step p
      else
        let d : Dir :=
          if m₂.1 < p.1 then .negX
          else if m₂.2.1 < p.2.1 then .negY
          else .negZ
        let e : Dir :=
          if p.1 < m₂.1 then .posX
          else if p.2.1 < m₂.2.1 then .posY
          else .posZ
        if e.step (d.step p) ∈ D then e.step p
        else d.step (e.step p) := by
    simp only [compactWalkStepM, TimeM.ret_bind]
    split_ifs <;> simp [TimeM.ret_pure]
  dsimp only
  by_cases hx : m₂.1 < p.1 ∧ Dir.negX.step p ∉ D
  · have hq_eq : (compactWalkStepM D p m₂).ret = Dir.negX.step p := by
      rw [hret_eq]; simp only [hx, not_false_eq_true, and_self, ↓reduceIte]
    rw [hq_eq]
    have h := compact_dec_slide hD hpos hDne hp_pos hm₂_pos hpD hnbr (d := .negX) (Or.inl rfl)
      ⟨fun _ ↦ hx.1, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩ hx.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega⟩
  by_cases hy : m₂.2.1 < p.2.1 ∧ Dir.negY.step p ∉ D
  · have hq_eq : (compactWalkStepM D p m₂).ret = Dir.negY.step p := by
      rw [hret_eq]; simp only [hx, hy, not_false_eq_true, and_self, ↓reduceIte]
    rw [hq_eq]
    have h := compact_dec_slide hD hpos hDne hp_pos hm₂_pos hpD hnbr (d := .negY)
      (Or.inr (Or.inl rfl)) ⟨(fun h ↦ by cases h), fun _ ↦ hy.1, (fun h ↦ by cases h)⟩ hy.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega⟩
  by_cases hz : m₂.2.2 < p.2.2 ∧ Dir.negZ.step p ∉ D
  · have hq_eq : (compactWalkStepM D p m₂).ret = Dir.negZ.step p := by
      rw [hret_eq]; simp only [hx, hy, hz, not_false_eq_true, and_self, ↓reduceIte]
    rw [hq_eq]
    have h := compact_dec_slide hD hpos hDne hp_pos hm₂_pos hpD hnbr (d := .negZ)
      (Or.inr (Or.inr rfl)) ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ hz.1⟩ hz.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega⟩
  rw [hret_eq]
  simp only [hx, hy, hz, ↓reduceIte]
  have hex_dec : m₂.1 < p.1 ∨ m₂.2.1 < p.2.1 ∨ m₂.2.2 < p.2.2 := by
    by_contra hnone
    have hle : p.1 ≤ m₂.1 ∧ p.2.1 ≤ m₂.2.1 ∧ p.2.2 ≤ m₂.2.2 := by omega
    have hdom : Dominates m₂ p := by
      rw [dominates_iff_of_nonneg hm₂_pos.1 hm₂_pos.2.1 hm₂_pos.2.2]; omega
    have hp_in : p ∈ insert m₂ D :=
      (isCompactCell_iff _ m₂).mp
        ((isCompact_iff (insert m₂ D)).mp hm₂_comp m₂ (Finset.mem_insert_self m₂ D)) p hdom
    rcases Finset.mem_insert.mp hp_in with heq | hmem
    · exact hne heq
    · exact hpD hmem
  let d : Dir :=
    if m₂.1 < p.1 then .negX
    else if m₂.2.1 < p.2.1 then .negY
    else .negZ
  have hd_neg : IsNegDir d := by
    dsimp only [d]; split_ifs <;> simp [IsNegDir]
  have hd_dec : (d = .negX → m₂.1 < p.1) ∧ (d = .negY → m₂.2.1 < p.2.1) ∧
      (d = .negZ → m₂.2.2 < p.2.2) := by
    dsimp only [d]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> first | omega | cases h
  have hd_mem : d.step p ∈ D := by
    dsimp only [d]
    split_ifs with h1 h2
    · by_contra hnot; exact hx ⟨h1, hnot⟩
    · by_contra hnot; exact hy ⟨h2, hnot⟩
    · by_contra hnot
      have h3 : m₂.2.2 < p.2.2 := by omega
      exact hz ⟨h3, hnot⟩
  have hex_inc : p.1 < m₂.1 ∨ p.2.1 < m₂.2.1 ∨ p.2.2 < m₂.2.2 := by
    by_contra hnone
    have hdom : Dominates (d.step p) m₂ := by
      have hdpos := (isPositiveOrthant_iff D).mp hpos (d.step p) hd_mem
      rw [dominates_iff_of_nonneg hdpos.1 hdpos.2.1 hdpos.2.2]
      rcases hd_neg with hd' | hd' | hd'
      · have := hd_dec.1 hd'; rw [hd']; simp only [Dir.step_negX]; omega
      · have := hd_dec.2.1 hd'; rw [hd']; simp only [Dir.step_negY]; omega
      · have := hd_dec.2.2 hd'; rw [hd']; simp only [Dir.step_negZ]; omega
    exact hm₂D ((isCompactCell_iff D (d.step p)).mp
      ((isCompact_iff D).mp hD (d.step p) hd_mem) m₂ hdom)
  let e : Dir :=
    if p.1 < m₂.1 then .posX
    else if p.2.1 < m₂.2.1 then .posY
    else .posZ
  have he_pos : e = .posX ∨ e = .posY ∨ e = .posZ := by
    dsimp only [e]; split_ifs <;> simp
  have he_inc : (e = .posX → p.1 < m₂.1) ∧ (e = .posY → p.2.1 < m₂.2.1) ∧
      (e = .posZ → p.2.2 < m₂.2.2) := by
    dsimp only [e]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> first | omega | cases h
  exact compact_inc_step hD hpos hDne hp_pos hm₂_pos hpD hd_neg hd_dec hd_mem he_pos he_inc

/-- Fuel-bounded computable `TimeM ℕ` walk iterating `compactWalkStepM` along the compact
backbone `D`. -/
def compactWalkM (D : Config) (m₂ : Cell) : ℕ → Cell → TimeM ℕ (List Config)
  | 0, p => pure [insert p D]
  | fuel + 1, p =>
    if p = m₂ then pure [insert p D]
    else do
      let q ← compactWalkStepM D p m₂
      let rest ← compactWalkM D m₂ fuel q
      pure (insert p D :: rest)

/-- Every trace produced by `compactWalkM` spends exactly `1` `TimeM` tick per sliding move
(`O(1)` worst-case computation time per move). -/
theorem compactWalkM_time_eq_moves (D : Config) (m₂ : Cell) (fuel : ℕ) (p : Cell) :
    (compactWalkM D m₂ fuel p).time = traceMoves (compactWalkM D m₂ fuel p).ret := by
  induction fuel generalizing p with
  | zero => simp [compactWalkM, TimeM.time_pure, TimeM.ret_pure]
  | succ fuel ih =>
    by_cases h : p = m₂
    · simp [compactWalkM, h, TimeM.time_pure, TimeM.ret_pure]
    · simp only [compactWalkM, h, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
        TimeM.time_pure, TimeM.ret_pure, add_zero, compactWalkStepM_time]
      have hne : (compactWalkM D m₂ fuel (compactWalkStepM D p m₂).ret).ret ≠ [] := by
        cases fuel with
        | zero => simp [compactWalkM, TimeM.ret_pure]
        | succ f =>
          simp only [compactWalkM]
          split_ifs <;> simp [TimeM.ret_bind, TimeM.ret_pure]
      cases hrest : (compactWalkM D m₂ fuel (compactWalkStepM D p m₂).ret).ret with
      | nil => exact absurd hrest hne
      | cons hd tl =>
        have hih := ih (compactWalkStepM D p m₂).ret
        rw [hrest] at hih
        rw [hih, traceMoves_cons_cons]
        omega

/-- Full correctness of the computable staircase walk `compactWalkM`: moves a single module from
`p` to `m₂` around compact `D` in at most `l1Dist p m₂` moves, staying inside `InPairBox p m₂`. -/
theorem compactWalkM_spec {D : Config} (hD : IsCompact D) (hpos : IsPositiveOrthant D)
    (hDne : D.Nonempty) {m₂ : Cell} (hm₂_pos : 0 ≤ m₂.1 ∧ 0 ≤ m₂.2.1 ∧ 0 ≤ m₂.2.2)
    (hm₂D : m₂ ∉ D) (hm₂_comp : IsCompact (insert m₂ D)) :
    ∀ (fuel : ℕ) (p : Cell),
      l1Dist p m₂ ≤ fuel →
      (0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
      p ∉ D →
      (∃ k, IsNegDir k ∧ k.step p ∈ D) →
      let trace := (compactWalkM D m₂ fuel p).ret
      IsValidTrace trace ∧
      trace.head? = some (insert p D) ∧
      trace.getLast? = some (insert m₂ D) ∧
      traceMoves trace ≤ l1Dist p m₂ ∧
      (∀ C ∈ trace, ∃ q, InPairBox p m₂ q ∧ C = insert q D) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hle _ _ _
    have h0 : l1Dist p m₂ = 0 := Nat.eq_zero_of_le_zero hle
    have hp : p = m₂ := (l1Dist_eq_zero_iff p m₂).mp h0
    subst hp
    refine ⟨isValidTrace_singleton _, by simp [compactWalkM, TimeM.ret_pure],
      by simp [compactWalkM, TimeM.ret_pure], by simp [compactWalkM, TimeM.ret_pure], ?_⟩
    intro C hC
    simp only [compactWalkM, TimeM.ret_pure, List.mem_singleton] at hC
    exact ⟨p, inPairBox_left p p, hC⟩
  | succ fuel ih =>
    intro p hle hp_pos hpD hnbr
    by_cases hpm : p = m₂
    · subst hpm
      have hret_self : (compactWalkM D p (fuel + 1) p).ret = [insert p D] := by
        simp [compactWalkM, TimeM.ret_pure]
      dsimp only
      rw [hret_self]
      refine ⟨isValidTrace_singleton _, rfl, rfl, by simp, ?_⟩
      intro C hC
      exact ⟨p, inPairBox_left p p, List.mem_singleton.mp hC⟩
    · have hstep := compactWalkStepM_spec hD hpos hDne hp_pos hm₂_pos hpD hm₂D hm₂_comp hnbr hpm
      set q := (compactWalkStepM D p m₂).ret
      have hq_le : l1Dist q m₂ ≤ fuel := by omega
      have hrec := ih q hq_le hstep.2.2.1 hstep.2.1 hstep.2.2.2.2.1
      set rest := (compactWalkM D m₂ fuel q).ret
      have htrace_eq : (compactWalkM D m₂ (fuel + 1) p).ret = insert p D :: rest := by
        simp [compactWalkM, hpm, TimeM.ret_bind, q, rest]
      dsimp only
      rw [htrace_eq]
      cases hrest_cases : rest with
      | nil => exact absurd hrest_cases hrec.1.nonempty
      | cons hd tl =>
        rw [hrest_cases] at hrec
        have hhd : hd = insert q D := by simpa using hrec.2.1
        subst hhd
        refine ⟨isValidTrace_cons_cons.mpr ⟨hstep.1, hrec.1⟩, rfl, ?_, ?_, ?_⟩
        · simpa using hrec.2.2.1
        · rw [traceMoves_cons_cons]
          have := hrec.2.2.2.1
          have := hstep.2.2.2.2.2
          omega
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hCtl
          · exact ⟨p, inPairBox_left p m₂, rfl⟩
          · obtain ⟨r, hrbox, rfl⟩ := hrec.2.2.2.2 C hCtl
            exact ⟨r, inPairBox_trans hstep.2.2.2.1 hrbox, rfl⟩

/-- Existence of a maximal module in `C₁ \ C₂` whose removal preserves compactness
(`main.tex:861-863`). -/
theorem exists_maximal_sdiff_compact {C₁ C₂ : Config}
    (hcomp₁ : IsCompact C₁) (hcomp₂ : IsCompact C₂) (hne : (C₁ \ C₂).Nonempty) :
    ∃ m₁ ∈ C₁ \ C₂, IsCompact (C₁.erase m₁) := by
  obtain ⟨m₁, hm₁, hmax⟩ := Finset.exists_max_image (C₁ \ C₂) l1Norm hne
  refine ⟨m₁, hm₁, ?_⟩
  rw [isCompact_iff]
  intro x hx
  rw [isCompactCell_iff]
  intro c' hdom
  have hxC₁ : x ∈ C₁ := Finset.mem_of_mem_erase hx
  have hxm₁ : x ≠ m₁ := (Finset.mem_erase.mp hx).1
  have hc'C₁ : c' ∈ C₁ :=
    (isCompactCell_iff C₁ x).mp ((isCompact_iff C₁).mp hcomp₁ x hxC₁) c' hdom
  refine Finset.mem_erase.mpr ⟨?_, hc'C₁⟩
  intro heq
  subst heq
  have hlt : l1Norm c' < l1Norm x := l1Norm_lt_of_dominates_ne hdom hxm₁.symm
  by_cases hxC₂ : x ∈ C₂
  · have hc'C₂ : c' ∈ C₂ :=
      (isCompactCell_iff C₂ x).mp ((isCompact_iff C₂).mp hcomp₂ x hxC₂) c' hdom
    exact (Finset.mem_sdiff.mp hm₁).2 hc'C₂
  · have hx_sdiff : x ∈ C₁ \ C₂ := Finset.mem_sdiff.mpr ⟨hxC₁, hxC₂⟩
    have := hmax x hx_sdiff
    omega

/-- Existence of a minimal module in `C₂ \ C₁` whose insertion preserves compactness
(`main.tex:865-870`). -/
theorem exists_minimal_sdiff_compact {C₁ C₂ : Config}
    (hcomp₂ : IsCompact C₂)
    {m₁ : Cell} (hm₁ : m₁ ∈ C₁ \ C₂) (hcomp_er : IsCompact (C₁.erase m₁))
    (hne : (C₂ \ C₁).Nonempty) :
    ∃ m₂ ∈ C₂ \ C₁, IsCompact (insert m₂ (C₁.erase m₁)) := by
  obtain ⟨m₂, hm₂, hmin⟩ := Finset.exists_min_image (C₂ \ C₁) l1Norm hne
  refine ⟨m₂, hm₂, ?_⟩
  rw [isCompact_iff]
  intro x hx
  rw [isCompactCell_iff]
  intro c' hdom
  rcases Finset.mem_insert.mp hx with rfl | hxer
  · by_cases hcm : c' = x
    · subst hcm; exact Finset.mem_insert_self _ _
    · have hc'C₂ : c' ∈ C₂ :=
        (isCompactCell_iff C₂ x).mp
          ((isCompact_iff C₂).mp hcomp₂ x (Finset.mem_sdiff.mp hm₂).1) c' hdom
      have hlt : l1Norm c' < l1Norm x := l1Norm_lt_of_dominates_ne hdom hcm
      have hc'C₁ : c' ∈ C₁ := by
        by_contra hnot
        have := hmin c' (Finset.mem_sdiff.mpr ⟨hc'C₂, hnot⟩)
        omega
      have hc'ne : c' ≠ m₁ := by
        rintro rfl; exact (Finset.mem_sdiff.mp hm₁).2 hc'C₂
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hc'ne, hc'C₁⟩)
  · exact Finset.mem_insert_of_mem
      ((isCompactCell_iff _ x).mp ((isCompact_iff _).mp hcomp_er x hxer) c' hdom)

/-- Strong inductive helper for `lem_comp2comp` tracking exact difference sums and bounding box. -/
private theorem comp2comp_aux (U : Config) :
    ∀ (k : ℕ) (C₁ C₂ : Config),
      (C₁ \ C₂).card = k →
      C₁ ⊆ U → C₂ ⊆ U →
      IsPositiveOrthant C₁ → IsPositiveOrthant C₂ →
      IsCompact C₁ → IsCompact C₂ →
      C₁.card = C₂.card →
      ∃ trace : List Config,
        IsValidTrace trace ∧
        trace.head? = some C₁ ∧
        trace.getLast? = some C₂ ∧
        (∀ C ∈ trace, ∀ c ∈ C, InBBox U c) ∧
        traceMoves trace ≤ (C₁ \ C₂).sum l1Norm + (C₂ \ C₁).sum l1Norm := by
  intro k
  induction k with
  | zero =>
    intro C₁ C₂ hk hsub₁ _ _ _ _ _ hcard
    have hsdiff_empty : C₁ \ C₂ = ∅ := Finset.card_eq_zero.mp hk
    have hsub12 : C₁ ⊆ C₂ := Finset.sdiff_eq_empty_iff_subset.mp hsdiff_empty
    have heq : C₁ = C₂ := Finset.eq_of_subset_of_card_le hsub12 (le_of_eq hcard.symm)
    subst heq
    refine ⟨[C₁], isValidTrace_singleton C₁, rfl, rfl, ?_, by simp⟩
    intro C hC c hc
    rw [List.mem_singleton.mp hC] at hc
    exact mem_inBBox (hsub₁ hc)
  | succ k ih =>
    intro C₁ C₂ hk hsub₁ hsub₂ hpos₁ hpos₂ hcomp₁ hcomp₂ hcard
    have hne1 : (C₁ \ C₂).Nonempty := Finset.card_pos.mp (by omega)
    have hcard_sdiff_eq : (C₂ \ C₁).card = (C₁ \ C₂).card := by
      have h1 := Finset.card_sdiff_add_card_inter C₁ C₂
      have h2 := Finset.card_sdiff_add_card_inter C₂ C₁
      rw [Finset.inter_comm] at h2
      omega
    have hne2 : (C₂ \ C₁).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m₁, hm₁, hcomp_er⟩ := exists_maximal_sdiff_compact hcomp₁ hcomp₂ hne1
    obtain ⟨m₂, hm₂, hcomp_next⟩ := exists_minimal_sdiff_compact hcomp₂ hm₁ hcomp_er hne2
    set D : Config := C₁.erase m₁
    set C₁' : Config := insert m₂ D
    have hm₁C₁ : m₁ ∈ C₁ := (Finset.mem_sdiff.mp hm₁).1
    have hm₁notC₂ : m₁ ∉ C₂ := (Finset.mem_sdiff.mp hm₁).2
    have hm₂C₂ : m₂ ∈ C₂ := (Finset.mem_sdiff.mp hm₂).1
    have hm₂notC₁ : m₂ ∉ C₁ := (Finset.mem_sdiff.mp hm₂).2
    have hm₁D : m₁ ∉ D := Finset.notMem_erase m₁ C₁
    have hm₂D : m₂ ∉ D := fun h ↦ hm₂notC₁ (Finset.mem_of_mem_erase h)
    have hDne : D.Nonempty := by
      have h0C₁ : (0, 0, 0) ∈ C₁ := hcomp₁.origin_mem ⟨m₁, hm₁C₁⟩
      have h0C₂ : (0, 0, 0) ∈ C₂ := hcomp₂.origin_mem ⟨m₂, hm₂C₂⟩
      have hm₁ne0 : m₁ ≠ (0, 0, 0) := by rintro rfl; exact hm₁notC₂ h0C₂
      exact ⟨(0, 0, 0), Finset.mem_erase.mpr ⟨hm₁ne0.symm, h0C₁⟩⟩
    have hposD : IsPositiveOrthant D := (isPositiveOrthant_iff D).mpr fun c hc ↦
      (isPositiveOrthant_iff C₁).mp hpos₁ c (Finset.mem_of_mem_erase hc)
    have hm₁_pos := (isPositiveOrthant_iff C₁).mp hpos₁ m₁ hm₁C₁
    have hm₂_pos := (isPositiveOrthant_iff C₂).mp hpos₂ m₂ hm₂C₂
    have hm₁_nbr : ∃ d, IsNegDir d ∧ d.step m₁ ∈ D := by
      have h0C₂ : (0, 0, 0) ∈ C₂ := hcomp₂.origin_mem ⟨m₂, hm₂C₂⟩
      have hm₁ne0 : m₁ ≠ (0, 0, 0) := by rintro rfl; exact hm₁notC₂ h0C₂
      have hex_pos : 0 < m₁.1 ∨ 0 < m₁.2.1 ∨ 0 < m₁.2.2 := by
        rcases m₁ with ⟨x, y, z⟩
        dsimp only at hm₁_pos ⊢
        by_contra h0
        have : x = 0 ∧ y = 0 ∧ z = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl⟩
        exact hm₁ne0 rfl
      rcases hex_pos with hx | hy | hz
      · refine ⟨.negX, Or.inl rfl, Finset.mem_erase.mpr ⟨Dir.step_ne_self .negX m₁, ?_⟩⟩
        apply (isCompactCell_iff C₁ m₁).mp ((isCompact_iff C₁).mp hcomp₁ m₁ hm₁C₁)
        rw [dominates_iff_of_nonneg hm₁_pos.1 hm₁_pos.2.1 hm₁_pos.2.2]
        simp only [Dir.step_negX]; omega
      · refine ⟨.negY, Or.inr (Or.inl rfl), Finset.mem_erase.mpr ⟨Dir.step_ne_self .negY m₁, ?_⟩⟩
        apply (isCompactCell_iff C₁ m₁).mp ((isCompact_iff C₁).mp hcomp₁ m₁ hm₁C₁)
        rw [dominates_iff_of_nonneg hm₁_pos.1 hm₁_pos.2.1 hm₁_pos.2.2]
        simp only [Dir.step_negY]; omega
      · refine ⟨.negZ, Or.inr (Or.inr rfl), Finset.mem_erase.mpr ⟨Dir.step_ne_self .negZ m₁, ?_⟩⟩
        apply (isCompactCell_iff C₁ m₁).mp ((isCompact_iff C₁).mp hcomp₁ m₁ hm₁C₁)
        rw [dominates_iff_of_nonneg hm₁_pos.1 hm₁_pos.2.1 hm₁_pos.2.2]
        simp only [Dir.step_negZ]; omega
    -- Walk `m₁ → m₂` around compact `D`.
    have hwalk := compactWalkM_spec hcomp_er hposD hDne hm₂_pos hm₂D hcomp_next
      (l1Dist m₁ m₂) m₁ le_rfl hm₁_pos hm₁D hm₁_nbr
    set t₁ := (compactWalkM D m₂ (l1Dist m₁ m₂) m₁).ret
    have hins_m₁ : insert m₁ D = C₁ := Finset.insert_erase hm₁C₁
    rw [hins_m₁] at hwalk
    -- Set up the inductive step on `C₁' = insert m₂ D`.
    have hsub₁' : C₁' ⊆ U := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcD
      · exact hsub₂ hm₂C₂
      · exact hsub₁ (Finset.mem_of_mem_erase hcD)
    have hpos₁' : IsPositiveOrthant C₁' := by
      rw [isPositiveOrthant_iff]
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcD
      · exact hm₂_pos
      · exact (isPositiveOrthant_iff D).mp hposD c hcD
    have hcard₁' : C₁'.card = C₂.card := by
      rw [Finset.card_insert_of_notMem hm₂D, Finset.card_erase_of_mem hm₁C₁]
      have hpos_card : 0 < C₁.card := Finset.card_pos.mpr ⟨m₁, hm₁C₁⟩
      omega
    have hsdiff1_eq : C₁' \ C₂ = (C₁ \ C₂).erase m₁ := by
      ext c
      simp only [C₁', D, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hcm₁, hcC₁⟩, hcnotC₂⟩
        · exact absurd hm₂C₂ hcnotC₂
        · exact ⟨hcm₁, hcC₁, hcnotC₂⟩
      · rintro ⟨hcm₁, hcC₁, hcnotC₂⟩
        exact ⟨Or.inr ⟨hcm₁, hcC₁⟩, hcnotC₂⟩
    have hsdiff2_eq : C₂ \ C₁' = (C₂ \ C₁).erase m₂ := by
      ext c
      simp only [C₁', D, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hcC₂, hnot⟩
        push Not at hnot
        refine ⟨hnot.1, hcC₂, fun hcC₁ ↦ ?_⟩
        have hcm₁ : c ≠ m₁ := by rintro rfl; exact hm₁notC₂ hcC₂
        exact hnot.2 hcm₁ hcC₁
      · rintro ⟨hcm₂, hcC₂, hcnotC₁⟩
        refine ⟨hcC₂, ?_⟩
        rintro (rfl | ⟨_, hcC₁⟩)
        · exact hcm₂ rfl
        · exact hcnotC₁ hcC₁
    have hk' : (C₁' \ C₂).card = k := by
      rw [hsdiff1_eq, Finset.card_erase_of_mem hm₁, hk]
      omega
    obtain ⟨t₂, ht₂_val, ht₂_head, ht₂_last, ht₂_box, ht₂_moves⟩ :=
      ih C₁' C₂ hk' hsub₁' hsub₂ hpos₁' hpos₂ hcomp_next hcomp₂ hcard₁'
    refine ⟨t₁ ++ t₂.tail,
      hwalk.1.append_tail ht₂_val hwalk.2.2.1 ht₂_head, ?_, ?_, ?_, ?_⟩
    · cases ht₁ : t₁ with
      | nil => exact absurd ht₁ hwalk.1.nonempty
      | cons a as => simpa [ht₁] using hwalk.2.1
    · cases ht₂ : t₂ with
      | nil => exact absurd ht₂ ht₂_val.nonempty
      | cons b bs =>
        cases bs with
        | nil =>
          rw [ht₂] at ht₂_head ht₂_last
          simp only [List.head?_cons, Option.some.injEq] at ht₂_head
          simp only [List.getLast?_singleton, Option.some.injEq] at ht₂_last
          have heq : insert m₂ D = C₂ := ht₂_head.symm.trans ht₂_last
          rw [← heq]
          simpa using hwalk.2.2.1
        | cons c cs =>
          have hne_tail : (c :: cs) ≠ [] := List.cons_ne_nil c cs
          rw [List.tail_cons, List.getLast?_append_of_ne_nil _ hne_tail]
          simpa [ht₂] using ht₂_last
    · intro C hC c hc
      rcases List.mem_append.mp hC with hCt₁ | hCt₂
      · obtain ⟨q, hqbox, rfl⟩ := hwalk.2.2.2.2 C hCt₁
        rcases Finset.mem_insert.mp hc with rfl | hcD
        · exact inBBox_of_inPairBox (hsub₁ hm₁C₁) (hsub₂ hm₂C₂) hqbox
        · exact mem_inBBox (hsub₁ (Finset.mem_of_mem_erase hcD))
      · exact ht₂_box C (List.mem_of_mem_tail hCt₂) c hc
    · rw [traceMoves_append_tail hwalk.1.nonempty ht₂_val.nonempty]
      have hsum1 : (C₁ \ C₂).sum l1Norm = (C₁' \ C₂).sum l1Norm + l1Norm m₁ := by
        rw [hsdiff1_eq, Finset.sum_erase_add _ _ hm₁]
      have hsum2 : (C₂ \ C₁).sum l1Norm = (C₂ \ C₁').sum l1Norm + l1Norm m₂ := by
        rw [hsdiff2_eq, Finset.sum_erase_add _ _ hm₂]
      have hdist : l1Dist m₁ m₂ ≤ l1Norm m₁ + l1Norm m₂ := l1Dist_le_add_l1Norm m₁ m₂
      have hm1 := hwalk.2.2.2.1
      omega

/-- **Lemma 8 (`lem:comp2comp`, `main.tex:853-856`)**:
Given two compact configurations `C₁` and `C₂` with the same number of modules in the positive
orthant, there exists an in-place reconfiguration trace (0 modules outside the bounding box of
`C₁ ∪ C₂`) from `C₁` to `C₂` using at most `∑_{m ∈ C₁} ‖m‖₁ + ∑_{m ∈ C₂} ‖m‖₁` valid sliding-cube
moves. -/
theorem lem_comp2comp {C₁ C₂ : Config}
    (hpos₁ : IsPositiveOrthant C₁) (hpos₂ : IsPositiveOrthant C₂)
    (hcomp₁ : IsCompact C₁) (hcomp₂ : IsCompact C₂)
    (hcard : C₁.card = C₂.card) :
    ∃ trace : List Config,
      IsValidTrace trace ∧
      trace.head? = some C₁ ∧
      trace.getLast? = some C₂ ∧
      InPlaceTrace C₁ C₂ 0 trace ∧
      traceMoves trace ≤ totalL1Norm C₁ + totalL1Norm C₂ := by
  obtain ⟨trace, hval, hhead, hlast, hbox, hmoves⟩ :=
    comp2comp_aux (C₁ ∪ C₂) (C₁ \ C₂).card C₁ C₂ rfl
      Finset.subset_union_left Finset.subset_union_right
      hpos₁ hpos₂ hcomp₁ hcomp₂ hcard
  refine ⟨trace, hval, hhead, hlast, inPlaceTrace_zero_of_inBBox hbox, ?_⟩
  have hs1 : (C₁ \ C₂).sum l1Norm ≤ totalL1Norm C₁ := by
    rw [totalL1Norm_eq_sum]
    have h := Finset.sum_sdiff (s₁ := C₁ \ C₂) (s₂ := C₁) (f := l1Norm) Finset.sdiff_subset
    exact Nat.le_of_add_left_le (le_of_eq h)
  have hs2 : (C₂ \ C₁).sum l1Norm ≤ totalL1Norm C₂ := by
    rw [totalL1Norm_eq_sum]
    have h := Finset.sum_sdiff (s₁ := C₂ \ C₁) (s₂ := C₂) (f := l1Norm) Finset.sdiff_subset
    exact Nat.le_of_add_left_le (le_of_eq h)
  omega

/-- Concrete non-degenerate 3D non-vacuity witness for `lem_comp2comp` on two distinct 4-module
compact configurations in the positive orthant. -/
theorem lem_comp2comp_witness :
    let C₁ : Config := {(0, 0, 0), (1, 0, 0), (0, 1, 0), (2, 0, 0)}
    let C₂ : Config := {(0, 0, 0), (1, 0, 0), (0, 0, 1), (0, 0, 2)}
    C₁ ≠ C₂ ∧ IsPositiveOrthant C₁ ∧ IsPositiveOrthant C₂ ∧
      IsCompact C₁ ∧ IsCompact C₂ ∧ C₁.card = C₂.card := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_, by decide⟩
  · rw [isPositiveOrthant_iff]
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [isPositiveOrthant_iff]
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [isCompact_iff]
    intro m hm
    rw [isCompactCell_iff]
    intro c' hdom
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases c' with ⟨x, y, z⟩
    rw [dominates_iff] at hdom
    rcases hm with rfl | rfl | rfl | rfl <;> dsimp only at hdom
    · have : x = 0 ∧ y = 0 ∧ z = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩; exact Or.inl rfl
    · have : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 0) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 0) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 0) := by
        omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [isCompact_iff]
    intro m hm
    rw [isCompactCell_iff]
    intro c' hdom
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases c' with ⟨x, y, z⟩
    rw [dominates_iff] at hdom
    rcases hm with rfl | rfl | rfl | rfl <;> dsimp only at hdom
    · have : x = 0 ∧ y = 0 ∧ z = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩; exact Or.inl rfl
    · have : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 0) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 1) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 1) ∨ (x = 0 ∧ y = 0 ∧ z = 2) := by
        omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

end Papers.arxiv_2507_04170

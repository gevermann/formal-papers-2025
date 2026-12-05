module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Duc Bui, "Straight-line Orthogonal
   Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area", arXiv:2506.09269,
   https://arxiv.org/abs/2506.09269. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09269.GridMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric 1-2 Drawings, Recursion Formulas, and Literal-Wording Counterexample

Formalizes Definition `def_symmetric_construction_12` (`main.tex:188-205`), Lemma
`claim_recursion_formula` (`main.tex:219-225`), and the `2 × 3` counterexample to the literal
wording of `main.tex:242-246` without the empty-top-ray assumption:

* `Sym12Plan`: recursive recipes for symmetric 1-2 drawings of `T_l`, realized as concrete
  `StraightLineOrthogonalDrawing`s (`Sym12Plan.toDrawing`) satisfying subtree separation, odd
  width, root on middle vertical grid line, empty upward ray, and vertical symmetry.
* `claim_recursion_formula`: exact width and height formulas for Constructions 1 and 2.
* `exists_subtreeSep_drawing_not_dominated_by_sym12`: a `2 × 3` subtree-separated straight-line
  orthogonal drawing of `T_2` not dominated by any symmetric 1-2 drawing.
-/

public section

namespace Papers.arxiv_2506_09269

open Cslib.Orthogonal hiding segment

/-- Recursive recipe for a symmetric 1-2 drawing of `T_l` (`main.tex:188-205`). -/
inductive Sym12Plan : ℕ → Type
  | base : Sym12Plan 1
  | c1 {l : ℕ} (left bottom : Sym12Plan (l + 1)) : Sym12Plan (l + 2)
  | c2 {l : ℕ} (left bottom : Sym12Plan (l + 1)) : Sym12Plan (l + 2)

/-- Pair `(halfWidth, height)` of a symmetric 1-2 drawing. -/
@[expose] def Sym12Plan.size : {l : ℕ} → Sym12Plan l → ℕ × ℕ
  | _, .base => (0, 1)
  | _, .c1 pl pb =>
    let sl := pl.size
    let sb := pb.size
    (sl.2 + sb.1, sl.1 + 1 + max sl.1 sb.2)
  | _, .c2 pl pb =>
    let sl := pl.size
    let sb := pb.size
    (max sl.2 sb.1, 2 * sl.1 + 1 + sb.2)

/-- Half-width `k` of a symmetric 1-2 drawing (its width is `2 * k + 1`). -/
@[expose] def Sym12Plan.halfWidth {l : ℕ} (p : Sym12Plan l) : ℕ :=
  p.size.1

/-- Width `2 * halfWidth + 1` of a symmetric 1-2 drawing. -/
@[expose] def Sym12Plan.width {l : ℕ} (p : Sym12Plan l) : ℕ :=
  2 * p.halfWidth + 1

/-- Height of a symmetric 1-2 drawing. -/
@[expose] def Sym12Plan.height {l : ℕ} (p : Sym12Plan l) : ℕ :=
  p.size.2

/-- Simplification of `halfWidth` on `base`. -/
@[simp] theorem Sym12Plan.halfWidth_base : Sym12Plan.base.halfWidth = 0 := rfl

/-- Simplification of `height` on `base`. -/
@[simp] theorem Sym12Plan.height_base : Sym12Plan.base.height = 1 := rfl

/-- Simplification of `halfWidth` on `c1`. -/
@[simp] theorem Sym12Plan.halfWidth_c1 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    (Sym12Plan.c1 pl pb).halfWidth = pl.height + pb.halfWidth := rfl

/-- Simplification of `height` on `c1`. -/
@[simp] theorem Sym12Plan.height_c1 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    (Sym12Plan.c1 pl pb).height = pl.halfWidth + 1 + max pl.halfWidth pb.height := rfl

/-- Simplification of `halfWidth` on `c2`. -/
@[simp] theorem Sym12Plan.halfWidth_c2 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    (Sym12Plan.c2 pl pb).halfWidth = max pl.height pb.halfWidth := rfl

/-- Simplification of `height` on `c2`. -/
@[simp] theorem Sym12Plan.height_c2 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    (Sym12Plan.c2 pl pb).height = 2 * pl.halfWidth + 1 + pb.height := rfl

/-- Every symmetric 1-2 drawing has positive height. -/
theorem Sym12Plan.height_pos {l : ℕ} (p : Sym12Plan l) : 1 ≤ p.height := by
  cases p with
  | base => simp
  | c1 pl pb => simp only [height_c1]; omega
  | c2 pl pb => simp only [height_c2]; omega

/-- Every symmetric 1-2 drawing has odd width (`main.tex:221`). -/
theorem Sym12Plan.odd_width {l : ℕ} (p : Sym12Plan l) : Odd p.width :=
  ⟨p.halfWidth, rfl⟩

/-- `Sym12Plan.width` expressed in terms of `halfWidth`. -/
theorem Sym12Plan.width_eq_two_mul_halfWidth_add_one {l : ℕ} (p : Sym12Plan l) :
    p.width = 2 * p.halfWidth + 1 := rfl

/-- Simplification of `width` on `base`. -/
@[simp] theorem Sym12Plan.width_base : Sym12Plan.base.width = 1 := rfl

/-- Simplification of `width` on `c1`. -/
@[simp] theorem Sym12Plan.width_c1 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    (Sym12Plan.c1 pl pb).width = 2 * pl.height + pb.width := by
  dsimp [width, halfWidth_c1]; omega

/-- Simplification of `width` on `c2`. -/
@[simp] theorem Sym12Plan.width_c2 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    (Sym12Plan.c2 pl pb).width = max (2 * pl.height + 1) pb.width := by
  dsimp [width, halfWidth_c2]; omega

/-- Every symmetric 1-2 drawing has positive width. -/
theorem Sym12Plan.width_pos {l : ℕ} (p : Sym12Plan l) : 1 ≤ p.width := by
  dsimp [width]; omega

/-- Combined drawing builder for Constructions 1 and 2. -/
private structure GluedSubtrees (l w h : ℕ) where
  D : StraightLineOrthogonalDrawing (l + 2) w h
  hsep : HasSubtreeSeparation D
  hmid : RootOnMiddleLine D
  hray : HasEmptyTopRay D
  hsym : IsVerticallySymmetric D

/-- General geometric glue construction: given valid child drawings `Dl` (width `2 k_l + 1`,
height `h_l`) and `Db` (width `2 k_b + 1`, height `h_b`) placed by CW, CCW, and translation
motions into pairwise disjoint regions around `(k, y_r)`, produces a valid symmetric 1-2 drawing
with all structural invariants. -/
private def glueSubtrees {l k_l h_l k_b h_b k h : ℕ}
    (Dl : StraightLineOrthogonalDrawing (l + 1) (2 * k_l + 1) h_l)
    (hDl_sep : HasSubtreeSeparation Dl) (hDl_mid : RootOnMiddleLine Dl)
    (hDl_ray : HasEmptyTopRay Dl) (hDl_sym : IsVerticallySymmetric Dl)
    (Db : StraightLineOrthogonalDrawing (l + 1) (2 * k_b + 1) h_b)
    (hDb_sep : HasSubtreeSeparation Db) (hDb_mid : RootOnMiddleLine Db)
    (hDb_ray : HasEmptyTopRay Db) (hDb_sym : IsVerticallySymmetric Db)
    (cxL cyL cxR cyR dxB dyB y_r : ℤ)
    (hy_r_lo : 0 ≤ y_r) (hy_r_hi : y_r < h)
    (hcxR : cxR = 2 * (k : ℤ) - cxL)
    (hcyL : cyL = y_r + (k_l : ℤ))
    (hcyR : cyR = y_r - (k_l : ℤ))
    (hdxB : dxB = (k : ℤ) - (k_b : ℤ))
    (hL_xlo : 0 ≤ cxL) (hL_xhi : cxL + (h_l : ℤ) - 1 < k)
    (hL_ylo : 0 ≤ y_r - (k_l : ℤ)) (hL_yhi : y_r + (k_l : ℤ) < h)
    (hB_xlo : 0 ≤ dxB)
    (hB_ylo : 0 ≤ dyB) (hB_yhi : dyB + (h_b : ℤ) - 1 < y_r)
    (hLB_sep : cxL + (h_l : ℤ) - 1 < dxB ∨ dyB + (h_b : ℤ) - 1 < y_r - (k_l : ℤ)) :
    GluedSubtrees l (2 * k + 1) h := by
  let ML := gridRotCW cxL cyL
  let MR := gridRotCCW cxR cyR
  let MB := gridTranslate dxB dyB
  have hDl_mid' := (rootOnMiddleLine_iff Dl).1 hDl_mid
  have hDb_mid' := (rootOnMiddleLine_iff Db).1 hDb_mid
  have hDl_ray' := (hasEmptyTopRay_iff Dl).1 hDl_ray
  have hDb_ray' := (hasEmptyTopRay_iff Db).1 hDb_ray
  have hDl_sep' := (hasSubtreeSeparation_iff Dl).1 hDl_sep
  have hDb_sep' := (hasSubtreeSeparation_iff Db).1 hDb_sep
  have hDl_sym' := (isVerticallySymmetric_iff Dl).1 hDl_sym
  have hDb_sym' := (isVerticallySymmetric_iff Db).1 hDb_sym
  have hDl_root_x : (Dl.pos .root).1 = (k_l : ℤ) := by have := hDl_mid'.2; omega
  have hDb_root_x : (Db.pos .root).1 = (k_b : ℤ) := by have := hDb_mid'.2; omega
  have hDl_root_y : 0 ≤ (Dl.pos .root).2 ∧ (Dl.pos .root).2 < h_l := by
    have := Dl.inGrid .root; exact ⟨this.2.2.1, this.2.2.2⟩
  have hDb_root_y : 0 ≤ (Db.pos .root).2 ∧ (Db.pos .root).2 < h_b := by
    have := Db.inGrid .root; exact ⟨this.2.2.1, this.2.2.2⟩
  let posFn : TernaryNode (l + 2) → Point
    | .root => ((k : ℤ), y_r)
    | .child d u =>
      if d = 0 then ML.toPoint (Dl.pos u)
      else if d = 2 then MR.toPoint (Dl.pos u)
      else MB.toPoint (Db.pos u)
  have hL_box : ∀ u : TernaryNode (l + 1),
      cxL ≤ (ML.toPoint (Dl.pos u)).1 ∧ (ML.toPoint (Dl.pos u)).1 ≤ cxL + (h_l : ℤ) - 1 ∧
      y_r - (k_l : ℤ) ≤ (ML.toPoint (Dl.pos u)).2 ∧
        (ML.toPoint (Dl.pos u)).2 ≤ y_r + (k_l : ℤ) := fun u => by
    have hg := Dl.inGrid u; simp only [ML, gridRotCW_toPoint]; omega
  have hR_box : ∀ u : TernaryNode (l + 1),
      cxR - (h_l : ℤ) + 1 ≤ (MR.toPoint (Dl.pos u)).1 ∧ (MR.toPoint (Dl.pos u)).1 ≤ cxR ∧
      y_r - (k_l : ℤ) ≤ (MR.toPoint (Dl.pos u)).2 ∧
        (MR.toPoint (Dl.pos u)).2 ≤ y_r + (k_l : ℤ) := fun u => by
    have hg := Dl.inGrid u; simp only [MR, gridRotCCW_toPoint]; omega
  have hB_box : ∀ u : TernaryNode (l + 1),
      dxB ≤ (MB.toPoint (Db.pos u)).1 ∧ (MB.toPoint (Db.pos u)).1 ≤ dxB + 2 * (k_b : ℤ) ∧
      dyB ≤ (MB.toPoint (Db.pos u)).2 ∧ (MB.toPoint (Db.pos u)).2 ≤ dyB + (h_b : ℤ) - 1 :=
    fun u => by have hg := Db.inGrid u; simp only [MB, gridTranslate_toPoint]; omega
  have hpos_root_L : posFn (.child 0 .root) = (cxL + (Dl.pos .root).2, y_r) := by
    simp [posFn, ML, hDl_root_x, hcyL]
  have hpos_root_R : posFn (.child 2 .root) = (cxR - (Dl.pos .root).2, y_r) := by
    simp [posFn, MR, hDl_root_x, hcyR]
  have hpos_root_B : posFn (.child 1 .root) = ((k : ℤ), dyB + (Db.pos .root).2) := by
    simp only [posFn, Fin.reduceEq, ↓reduceIte, MB, gridTranslate_toPoint, hDb_root_x, hdxB]
    exact Prod.ext (by omega) (by omega)
  have hfin3 : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  have hinGrid : ∀ v, 0 ≤ (posFn v).1 ∧ (posFn v).1 < (2 * k + 1 : ℕ) ∧
      0 ≤ (posFn v).2 ∧ (posFn v).2 < h := by
    intro v
    cases v with
    | root => simp only [posFn]; omega
    | child d u =>
      rcases hfin3 d with rfl | rfl | rfl
      · simp only [posFn, ↓reduceIte]; have := hL_box u; omega
      · simp only [posFn, Fin.reduceEq, ↓reduceIte]; have := hB_box u; omega
      · simp only [posFn, Fin.reduceEq, ↓reduceIte]; have := hR_box u; omega
  have hinj : Function.Injective posFn := by
    intro u v huv
    cases u with
    | root =>
      cases v with
      | root => rfl
      | child d w =>
        rcases hfin3 d with rfl | rfl | rfl
        · simp only [posFn, ↓reduceIte] at huv
          have := hL_box w; have h1 := congrArg Prod.fst huv; dsimp at h1; omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have := hB_box w; have h2 := congrArg Prod.snd huv; dsimp at h2; omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have := hR_box w; have h1 := congrArg Prod.fst huv; dsimp at h1; omega
    | child d₁ u₁ =>
      cases v with
      | root =>
        rcases hfin3 d₁ with rfl | rfl | rfl
        · simp only [posFn, ↓reduceIte] at huv
          have := hL_box u₁; have h1 := congrArg Prod.fst huv; dsimp at h1; omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have := hB_box u₁; have h2 := congrArg Prod.snd huv; dsimp at h2; omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have := hR_box u₁; have h1 := congrArg Prod.fst huv; dsimp at h1; omega
      | child d₂ u₂ =>
        rcases hfin3 d₁ with rfl | rfl | rfl <;> rcases hfin3 d₂ with rfl | rfl | rfl
        · simp only [posFn, ↓reduceIte] at huv
          exact congrArg (TernaryNode.child 0) (Dl.injective (ML.injective huv))
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have h1 := hL_box u₁; have h2 := hB_box u₂
          have hx := congrArg Prod.fst huv; have hy := congrArg Prod.snd huv
          rcases hLB_sep with hsepX | hsepY <;> omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have h1 := hL_box u₁; have h2 := hR_box u₂; have hx := congrArg Prod.fst huv; omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have h1 := hB_box u₁; have h2 := hL_box u₂
          have hx := congrArg Prod.fst huv; have hy := congrArg Prod.snd huv
          rcases hLB_sep with hsepX | hsepY <;> omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          exact congrArg (TernaryNode.child 1) (Db.injective (MB.injective huv))
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have h1 := hB_box u₁; have h2 := hR_box u₂
          have hx := congrArg Prod.fst huv; have hy := congrArg Prod.snd huv
          rcases hLB_sep with hsepX | hsepY <;> omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have h1 := hR_box u₁; have h2 := hL_box u₂; have hx := congrArg Prod.fst huv; omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          have h1 := hR_box u₁; have h2 := hB_box u₂
          have hx := congrArg Prod.fst huv; have hy := congrArg Prod.snd huv
          rcases hLB_sep with hsepX | hsepY <;> omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at huv
          exact congrArg (TernaryNode.child 2) (Dl.injective (MR.injective huv))
  have hsegL_bounds : ∀ u v,
      ∀ p ∈ Cslib.Orthogonal.segment (ML.toPoint (Dl.pos u)) (ML.toPoint (Dl.pos v)),
      (cxL : ℝ) ≤ p.1 ∧ p.1 ≤ (cxL + (h_l : ℤ) - 1 : ℤ) ∧
      (y_r - (k_l : ℤ) : ℤ) ≤ p.2 ∧ p.2 ≤ (y_r + (k_l : ℤ) : ℤ) := fun u v p hp =>
    segment_bounds_int (hL_box u) (hL_box v) hp
  have hsegR_bounds : ∀ u v,
      ∀ p ∈ Cslib.Orthogonal.segment (MR.toPoint (Dl.pos u)) (MR.toPoint (Dl.pos v)),
      (cxR - (h_l : ℤ) + 1 : ℤ) ≤ p.1 ∧ p.1 ≤ cxR ∧
      (y_r - (k_l : ℤ) : ℤ) ≤ p.2 ∧ p.2 ≤ (y_r + (k_l : ℤ) : ℤ) := fun u v p hp =>
    segment_bounds_int (hR_box u) (hR_box v) hp
  have hsegB_bounds : ∀ u v,
      ∀ p ∈ Cslib.Orthogonal.segment (MB.toPoint (Db.pos u)) (MB.toPoint (Db.pos v)),
      (dxB : ℝ) ≤ p.1 ∧ p.1 ≤ (dxB + 2 * (k_b : ℤ) : ℤ) ∧
      (dyB : ℝ) ≤ p.2 ∧ p.2 ≤ (dyB + (h_b : ℤ) - 1 : ℤ) := fun u v p hp =>
    segment_bounds_int (hB_box u) (hB_box v) hp
  have hseg_rootL : ∀ p, p ∈ Cslib.Orthogonal.segment (posFn .root) (posFn (.child 0 .root)) ↔
      p.2 = (y_r : ℝ) ∧ ((cxL + (Dl.pos .root).2 : ℤ) : ℝ) ≤ p.1 ∧ p.1 ≤ (k : ℝ) := by
    intro p
    rw [hpos_root_L]
    simp only [posFn, Cslib.Orthogonal.segment, realPoint, Int.cast_natCast]
    rw [mem_horizontal, Set.mem_uIcc]
    have hlt : ((cxL + (Dl.pos .root).2 : ℤ) : ℝ) ≤ (k : ℝ) := by
      have : cxL + (Dl.pos .root).2 ≤ k := by omega
      exact_mod_cast this
    constructor
    · rintro ⟨hp2, h1 | h1⟩
      · exact ⟨hp2, by push_cast at hlt h1 ⊢; linarith, by push_cast at hlt h1 ⊢; linarith⟩
      · exact ⟨hp2, by push_cast at h1 ⊢; linarith, by linarith⟩
    · rintro ⟨hp2, hlo, hhi⟩
      refine ⟨hp2, Or.inr ⟨?_, ?_⟩⟩ <;> push_cast at hlo ⊢ <;> linarith
  have hseg_rootR : ∀ p, p ∈ Cslib.Orthogonal.segment (posFn .root) (posFn (.child 2 .root)) ↔
      p.2 = (y_r : ℝ) ∧ (k : ℝ) ≤ p.1 ∧ p.1 ≤ ((cxR - (Dl.pos .root).2 : ℤ) : ℝ) := by
    intro p
    rw [hpos_root_R]
    simp only [posFn, Cslib.Orthogonal.segment, realPoint, Int.cast_natCast]
    rw [mem_horizontal, Set.mem_uIcc]
    have hlt : (k : ℝ) ≤ ((cxR - (Dl.pos .root).2 : ℤ) : ℝ) := by
      have : (k : ℤ) ≤ cxR - (Dl.pos .root).2 := by omega
      exact_mod_cast this
    constructor
    · rintro ⟨hp2, h1 | h1⟩
      · exact ⟨hp2, by linarith, by push_cast at h1 ⊢; linarith⟩
      · exact ⟨hp2, by push_cast at hlt h1 ⊢; linarith, by push_cast at hlt h1 ⊢; linarith⟩
    · rintro ⟨hp2, hlo, hhi⟩
      refine ⟨hp2, Or.inl ⟨?_, ?_⟩⟩ <;> push_cast at hhi ⊢ <;> linarith
  have hseg_rootB : ∀ p, p ∈ Cslib.Orthogonal.segment (posFn .root) (posFn (.child 1 .root)) ↔
      p.1 = (k : ℝ) ∧ ((dyB + (Db.pos .root).2 : ℤ) : ℝ) ≤ p.2 ∧ p.2 ≤ (y_r : ℝ) := by
    intro p
    rw [hpos_root_B]
    simp only [posFn, Cslib.Orthogonal.segment, realPoint, Int.cast_natCast]
    rw [mem_vertical, Set.mem_uIcc]
    have hlt : ((dyB + (Db.pos .root).2 : ℤ) : ℝ) ≤ (y_r : ℝ) := by
      have : dyB + (Db.pos .root).2 ≤ y_r := by omega
      exact_mod_cast this
    constructor
    · rintro ⟨hp1, h2 | h2⟩
      · exact ⟨hp1, by push_cast at hlt h2 ⊢; linarith, by push_cast at hlt h2 ⊢; linarith⟩
      · exact ⟨hp1, by push_cast at h2 ⊢; linarith, by linarith⟩
    · rintro ⟨hp1, hlo, hhi⟩
      refine ⟨hp1, Or.inr ⟨?_, ?_⟩⟩ <;> push_cast at hlo ⊢ <;> linarith
  have hedgeAA : ∀ u v, (completeTernaryTree (l + 2)).Adj u v →
    AxisAligned (posFn u) (posFn v) := by
    have symm_aa : ∀ a b, AxisAligned a b → AxisAligned b a := fun a b ⟨h, hne⟩ =>
      ⟨h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm), hne.symm⟩
    have hrc_aa : ∀ d : Fin 3, AxisAligned (posFn .root) (posFn (.child d .root)) := by
      intro d
      rcases hfin3 d with rfl | rfl | rfl
      · rw [hpos_root_L]; simp only [posFn]; refine ⟨Or.inr rfl, ?_⟩
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      · rw [hpos_root_B]; simp only [posFn]; refine ⟨Or.inl rfl, ?_⟩
        intro h; have := congrArg Prod.snd h; dsimp at this; omega
      · rw [hpos_root_R]; simp only [posFn]; refine ⟨Or.inr rfl, ?_⟩
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
    intro u v hadj
    cases u with
    | root =>
      cases v with
      | root => exact absurd hadj ((completeTernaryTree (l + 2)).loopless.irrefl .root)
      | child d w =>
        have hw := (completeTernaryTree_adj_root_child d w).1 hadj
        subst hw; exact hrc_aa d
    | child d₁ u₁ =>
      cases v with
      | root =>
        have hu := (completeTernaryTree_adj_root_child d₁ u₁).1 hadj.symm
        subst hu; exact symm_aa _ _ (hrc_aa d₁)
      | child d₂ u₂ =>
        rcases (completeTernaryTree_adj_child_child d₁ d₂ u₁ u₂).1 hadj with ⟨rfl, hadj'⟩
        rcases hfin3 d₁ with rfl | rfl | rfl
        · simpa [posFn] using ML.preservesAxisAligned _ _ (Dl.edgeAxisAligned u₁ u₂ hadj')
        · simpa [posFn] using MB.preservesAxisAligned _ _ (Db.edgeAxisAligned u₁ u₂ hadj')
        · simpa [posFn] using MR.preservesAxisAligned _ _ (Dl.edgeAxisAligned u₁ u₂ hadj')
  have hroot_avoids : ∀ (d : Fin 3) (x : TernaryNode (l + 2)),
      realPoint (posFn x) ∈ Cslib.Orthogonal.segment (posFn .root) (posFn (.child d .root)) →
      x = .root ∨ x = .child d .root := by
    intro d x hx
    rcases hfin3 d with rfl | rfl | rfl
    · rw [hseg_rootL] at hx
      cases x with
      | root => exact Or.inl rfl
      | child d' w =>
        rcases hfin3 d' with rfl | rfl | rfl
        · right; congr 1
          simp only [posFn, ↓reduceIte, realPoint, ML, gridRotCW_toPoint] at hx
          have hy : (Dl.pos w).1 = (Dl.pos .root).1 := by
            have h1 : (cyL - (Dl.pos w).1 : ℤ) = y_r := by exact_mod_cast hx.1
            omega
          have hx' : (Dl.pos .root).2 ≤ (Dl.pos w).2 := by
            have h2 : cxL + (Dl.pos .root).2 ≤ cxL + (Dl.pos w).2 := by exact_mod_cast hx.2.1
            omega
          by_contra hne
          rcases lt_or_eq_of_le hx' with hlt | heq
          · exact hDl_ray'.1 w hne ⟨hy, hlt⟩
          · exact hne (Dl.injective (Prod.ext hy heq.symm))
        · exfalso; simp only [posFn, Fin.reduceEq, ↓reduceIte, realPoint] at hx
          have hb := hB_box w
          have h2 : (MB.toPoint (Db.pos w)).2 = y_r := by exact_mod_cast hx.1
          omega
        · exfalso; simp only [posFn, Fin.reduceEq, ↓reduceIte, realPoint] at hx
          have hr := hR_box w
          have h1 : (MR.toPoint (Dl.pos w)).1 ≤ k := by exact_mod_cast hx.2.2
          omega
    · rw [hseg_rootB] at hx
      cases x with
      | root => exact Or.inl rfl
      | child d' w =>
        rcases hfin3 d' with rfl | rfl | rfl
        · exfalso; simp only [posFn, ↓reduceIte, realPoint] at hx
          have hl := hL_box w
          have h1 : (ML.toPoint (Dl.pos w)).1 = k := by exact_mod_cast hx.1
          omega
        · right; congr 1
          simp only [posFn, Fin.reduceEq, ↓reduceIte, realPoint, MB, gridTranslate_toPoint] at hx
          have hx' : (Db.pos w).1 = (Db.pos .root).1 := by
            have h1 : (Db.pos w).1 + dxB = k := by exact_mod_cast hx.1
            omega
          have hy' : (Db.pos .root).2 ≤ (Db.pos w).2 := by
            have h2 : dyB + (Db.pos .root).2 ≤ (Db.pos w).2 + dyB := by exact_mod_cast hx.2.1
            omega
          by_contra hne
          rcases lt_or_eq_of_le hy' with hlt | heq
          · exact hDb_ray'.1 w hne ⟨hx', hlt⟩
          · exact hne (Db.injective (Prod.ext hx' heq.symm))
        · exfalso; simp only [posFn, Fin.reduceEq, ↓reduceIte, realPoint] at hx
          have hr := hR_box w
          have h1 : (MR.toPoint (Dl.pos w)).1 = k := by exact_mod_cast hx.1
          omega
    · rw [hseg_rootR] at hx
      cases x with
      | root => exact Or.inl rfl
      | child d' w =>
        rcases hfin3 d' with rfl | rfl | rfl
        · exfalso; simp only [posFn, ↓reduceIte, realPoint] at hx
          have hl := hL_box w
          have h1 : (k : ℤ) ≤ (ML.toPoint (Dl.pos w)).1 := by exact_mod_cast hx.2.1
          omega
        · exfalso; simp only [posFn, Fin.reduceEq, ↓reduceIte, realPoint] at hx
          have hb := hB_box w
          have h2 : (MB.toPoint (Db.pos w)).2 = y_r := by exact_mod_cast hx.1
          omega
        · right; congr 1
          simp only [posFn, Fin.reduceEq, ↓reduceIte, realPoint, MR, gridRotCCW_toPoint] at hx
          have hy : (Dl.pos w).1 = (Dl.pos .root).1 := by
            have h1 : cyR + (Dl.pos w).1 = y_r := by exact_mod_cast hx.1
            omega
          have hx' : (Dl.pos .root).2 ≤ (Dl.pos w).2 := by
            have h2 : cxR - (Dl.pos w).2 ≤ cxR - (Dl.pos .root).2 := by exact_mod_cast hx.2.2
            omega
          by_contra hne
          rcases lt_or_eq_of_le hx' with hlt | heq
          · exact hDl_ray'.1 w hne ⟨hy, hlt⟩
          · exact hne (Dl.injective (Prod.ext hy heq.symm))
  have hedgeAvoids : ∀ u v x, (completeTernaryTree (l + 2)).Adj u v →
      realPoint (posFn x) ∈ Cslib.Orthogonal.segment (posFn u) (posFn v) → x = u ∨ x = v := by
    intro u v x hadj hx
    cases u with
    | root =>
      cases v with
      | root => exact absurd hadj ((completeTernaryTree (l + 2)).loopless.irrefl .root)
      | child d w =>
        have hw := (completeTernaryTree_adj_root_child d w).1 hadj
        subst hw; exact hroot_avoids d x hx
    | child d₁ u₁ =>
      cases v with
      | root =>
        have hu := (completeTernaryTree_adj_root_child d₁ u₁).1 hadj.symm
        subst hu
        rw [Cslib.Orthogonal.segment, segment_symm] at hx
        exact (hroot_avoids d₁ x hx).symm
      | child d₂ u₂ =>
        rcases (completeTernaryTree_adj_child_child d₁ d₂ u₁ u₂).1 hadj with ⟨rfl, hadj'⟩
        rcases hfin3 d₁ with rfl | rfl | rfl
        · simp only [posFn, ↓reduceIte] at hx
          have hb := hsegL_bounds u₁ u₂ _ hx
          cases x with
          | root =>
            dsimp [posFn, realPoint] at hb
            have : (k : ℤ) ≤ cxL + (h_l : ℤ) - 1 := by exact_mod_cast hb.2.1
            omega
          | child dx wx =>
            rcases hfin3 dx with rfl | rfl | rfl
            · simp only [↓reduceIte] at hx
              rcases Dl.edgeAvoidsVertex u₁ u₂ wx hadj' (ML.realPoint_mem_segment_iff.1 hx) with
                rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            · simp only [Fin.reduceEq, ↓reduceIte] at hb
              dsimp [realPoint] at hb
              have hxb := hB_box wx
              have h1 : (MB.toPoint (Db.pos wx)).1 ≤ cxL + (h_l : ℤ) - 1 := by
                exact_mod_cast hb.2.1
              have h2 : y_r - (k_l : ℤ) ≤ (MB.toPoint (Db.pos wx)).2 := by
                exact_mod_cast hb.2.2.1
              rcases hLB_sep with hsepX | hsepY <;> omega
            · simp only [Fin.reduceEq, ↓reduceIte] at hb
              dsimp [realPoint] at hb
              have hxr := hR_box wx
              have h1 : (MR.toPoint (Dl.pos wx)).1 ≤ cxL + (h_l : ℤ) - 1 := by
                exact_mod_cast hb.2.1
              omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hx
          have hb := hsegB_bounds u₁ u₂ _ hx
          cases x with
          | root =>
            dsimp [posFn, realPoint] at hb
            have : y_r ≤ dyB + (h_b : ℤ) - 1 := by exact_mod_cast hb.2.2.2
            omega
          | child dx wx =>
            rcases hfin3 dx with rfl | rfl | rfl
            · simp only [↓reduceIte] at hb
              dsimp [realPoint] at hb
              have hxl := hL_box wx
              have h1 : dxB ≤ (ML.toPoint (Dl.pos wx)).1 := by exact_mod_cast hb.1
              have h2 : (ML.toPoint (Dl.pos wx)).2 ≤ dyB + (h_b : ℤ) - 1 := by
                exact_mod_cast hb.2.2.2
              rcases hLB_sep with hsepX | hsepY <;> omega
            · simp only [Fin.reduceEq, ↓reduceIte] at hx
              rcases Db.edgeAvoidsVertex u₁ u₂ wx hadj' (MB.realPoint_mem_segment_iff.1 hx) with
                rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            · simp only [Fin.reduceEq, ↓reduceIte] at hb
              dsimp [realPoint] at hb
              have hxr := hR_box wx
              have h1 : (MR.toPoint (Dl.pos wx)).1 ≤ dxB + 2 * (k_b : ℤ) := by
                exact_mod_cast hb.2.1
              have h2 : (MR.toPoint (Dl.pos wx)).2 ≤ dyB + (h_b : ℤ) - 1 := by
                exact_mod_cast hb.2.2.2
              rcases hLB_sep with hsepX | hsepY <;> omega
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hx
          have hb := hsegR_bounds u₁ u₂ _ hx
          cases x with
          | root =>
            dsimp [posFn, realPoint] at hb
            have : cxR - (h_l : ℤ) + 1 ≤ k := by exact_mod_cast hb.1
            omega
          | child dx wx =>
            rcases hfin3 dx with rfl | rfl | rfl
            · simp only [↓reduceIte] at hb
              dsimp [realPoint] at hb
              have hxl := hL_box wx
              have h1 : cxR - (h_l : ℤ) + 1 ≤ (ML.toPoint (Dl.pos wx)).1 := by
                exact_mod_cast hb.1
              omega
            · simp only [Fin.reduceEq, ↓reduceIte] at hb
              dsimp [realPoint] at hb
              have hxb := hB_box wx
              have h1 : cxR - (h_l : ℤ) + 1 ≤ (MB.toPoint (Db.pos wx)).1 := by
                exact_mod_cast hb.1
              have h2 : y_r - (k_l : ℤ) ≤ (MB.toPoint (Db.pos wx)).2 := by
                exact_mod_cast hb.2.2.1
              rcases hLB_sep with hsepX | hsepY <;> omega
            · simp only [Fin.reduceEq, ↓reduceIte] at hx
              rcases Dl.edgeAvoidsVertex u₁ u₂ wx hadj' (MR.realPoint_mem_segment_iff.1 hx) with
                rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
  have hroot_child_contact : ∀ (d d' : Fin 3) (u v : TernaryNode (l + 1)),
      (completeTernaryTree (l + 1)).Adj u v →
      ∀ p ∈ Cslib.Orthogonal.segment (posFn .root) (posFn (.child d .root)),
        p ∈ Cslib.Orthogonal.segment (posFn (.child d' u)) (posFn (.child d' v)) →
        d = d' ∧ (u = .root ∨ v = .root) ∧ p = realPoint (posFn (.child d .root)) := by
    intro d d' u v hadj' p hp1 hp2
    rcases hfin3 d with rfl | rfl | rfl <;> rcases hfin3 d' with rfl | rfl | rfl
    · rw [hseg_rootL] at hp1; simp only [posFn, ↓reduceIte] at hp2
      have hinv := ML.mem_segment_iff.1 hp2
      have hx_eq : (ML.invReal p).1 = ((Dl.pos .root).1 : ℝ) := by
        simp only [ML, gridRotCW_invReal]; rw [hp1.1, hcyL, hDl_root_x]; push_cast; ring
      have hy_le : (ML.invReal p).2 ≤ ((Dl.pos .root).2 : ℝ) :=
        hDl_ray'.2 u v hadj' (ML.invReal p) hinv hx_eq
      have hy_ge : ((Dl.pos .root).2 : ℝ) ≤ (ML.invReal p).2 := by
        simp only [ML, gridRotCW_invReal]; push_cast at hp1; linarith [hp1.2.1]
      have hpeq : ML.invReal p = realPoint (Dl.pos .root) :=
        Prod.ext hx_eq (le_antisymm hy_le hy_ge)
      have hrv : .root = u ∨ .root = v := Dl.edgeAvoidsVertex u v .root hadj' (hpeq ▸ hinv)
      refine ⟨rfl, hrv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), ?_⟩
      calc p = ML.toReal (ML.invReal p) := (ML.right_inv_real p).symm
        _ = ML.toReal (realPoint (Dl.pos .root)) := by rw [hpeq]
        _ = realPoint (ML.toPoint (Dl.pos .root)) := ML.compat _
        _ = realPoint (posFn (.child 0 .root)) := rfl
    · exfalso; rw [hseg_rootL] at hp1; simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp2
      have hb := hsegB_bounds u v p hp2
      have : y_r ≤ dyB + (h_b : ℤ) - 1 := by exact_mod_cast (hp1.1 ▸ hb.2.2.2)
      omega
    · exfalso; rw [hseg_rootL] at hp1; simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp2
      have hb := hsegR_bounds u v p hp2
      have : cxR - (h_l : ℤ) + 1 ≤ k := by exact_mod_cast (hb.1.trans hp1.2.2)
      omega
    · exfalso; rw [hseg_rootB] at hp1; simp only [posFn, ↓reduceIte] at hp2
      have hb := hsegL_bounds u v p hp2
      have : (k : ℤ) ≤ cxL + (h_l : ℤ) - 1 := by exact_mod_cast (hp1.1 ▸ hb.2.1)
      omega
    · rw [hseg_rootB] at hp1; simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp2
      have hinv := MB.mem_segment_iff.1 hp2
      have hx_eq : (MB.invReal p).1 = ((Db.pos .root).1 : ℝ) := by
        simp only [MB, gridTranslate_invReal]; rw [hp1.1, hdxB, hDb_root_x]; push_cast; ring
      have hy_le : (MB.invReal p).2 ≤ ((Db.pos .root).2 : ℝ) :=
        hDb_ray'.2 u v hadj' (MB.invReal p) hinv hx_eq
      have hy_ge : ((Db.pos .root).2 : ℝ) ≤ (MB.invReal p).2 := by
        simp only [MB, gridTranslate_invReal]; push_cast at hp1; linarith [hp1.2.1]
      have hpeq : MB.invReal p = realPoint (Db.pos .root) :=
        Prod.ext hx_eq (le_antisymm hy_le hy_ge)
      have hrv : .root = u ∨ .root = v := Db.edgeAvoidsVertex u v .root hadj' (hpeq ▸ hinv)
      refine ⟨rfl, hrv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), ?_⟩
      calc p = MB.toReal (MB.invReal p) := (MB.right_inv_real p).symm
        _ = MB.toReal (realPoint (Db.pos .root)) := by rw [hpeq]
        _ = realPoint (MB.toPoint (Db.pos .root)) := MB.compat _
        _ = realPoint (posFn (.child 1 .root)) := rfl
    · exfalso; rw [hseg_rootB] at hp1; simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp2
      have hb := hsegR_bounds u v p hp2
      have : cxR - (h_l : ℤ) + 1 ≤ k := by exact_mod_cast (hp1.1 ▸ hb.1)
      omega
    · exfalso; rw [hseg_rootR] at hp1; simp only [posFn, ↓reduceIte] at hp2
      have hb := hsegL_bounds u v p hp2
      have : (k : ℤ) ≤ cxL + (h_l : ℤ) - 1 := by exact_mod_cast (hp1.2.1.trans hb.2.1)
      omega
    · exfalso; rw [hseg_rootR] at hp1; simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp2
      have hb := hsegB_bounds u v p hp2
      have : y_r ≤ dyB + (h_b : ℤ) - 1 := by exact_mod_cast (hp1.1 ▸ hb.2.2.2)
      omega
    · rw [hseg_rootR] at hp1; simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp2
      have hinv := MR.mem_segment_iff.1 hp2
      have hx_eq : (MR.invReal p).1 = ((Dl.pos .root).1 : ℝ) := by
        simp only [MR, gridRotCCW_invReal]; rw [hp1.1, hcyR, hDl_root_x]; push_cast; ring
      have hy_le : (MR.invReal p).2 ≤ ((Dl.pos .root).2 : ℝ) :=
        hDl_ray'.2 u v hadj' (MR.invReal p) hinv hx_eq
      have hy_ge : ((Dl.pos .root).2 : ℝ) ≤ (MR.invReal p).2 := by
        simp only [MR, gridRotCCW_invReal]; push_cast at hp1; linarith [hp1.2.2]
      have hpeq : MR.invReal p = realPoint (Dl.pos .root) :=
        Prod.ext hx_eq (le_antisymm hy_le hy_ge)
      have hrv : .root = u ∨ .root = v := Dl.edgeAvoidsVertex u v .root hadj' (hpeq ▸ hinv)
      refine ⟨rfl, hrv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), ?_⟩
      calc p = MR.toReal (MR.invReal p) := (MR.right_inv_real p).symm
        _ = MR.toReal (realPoint (Dl.pos .root)) := by rw [hpeq]
        _ = realPoint (MR.toPoint (Dl.pos .root)) := MR.compat _
        _ = realPoint (posFn (.child 2 .root)) := rfl
  have hroot_root_contact : ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ →
      ∀ p ∈ Cslib.Orthogonal.segment (posFn .root) (posFn (.child d₁ .root)),
        p ∈ Cslib.Orthogonal.segment (posFn .root) (posFn (.child d₂ .root)) →
        p = realPoint (posFn .root) := by
    intro d₁ d₂ hne p hp1 hp2
    rcases hfin3 d₁ with rfl | rfl | rfl <;> rcases hfin3 d₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [hseg_rootL] at hp1; rw [hseg_rootB] at hp2; exact Prod.ext hp2.1 hp1.1
    · rw [hseg_rootL] at hp1; rw [hseg_rootR] at hp2
      exact Prod.ext (le_antisymm hp1.2.2 hp2.2.1) hp1.1
    · rw [hseg_rootB] at hp1; rw [hseg_rootL] at hp2; exact Prod.ext hp1.1 hp2.1
    · exact absurd rfl hne
    · rw [hseg_rootB] at hp1; rw [hseg_rootR] at hp2; exact Prod.ext hp1.1 hp2.1
    · rw [hseg_rootR] at hp1; rw [hseg_rootL] at hp2
      exact Prod.ext (le_antisymm hp2.2.2 hp1.2.1) hp1.1
    · rw [hseg_rootR] at hp1; rw [hseg_rootB] at hp2; exact Prod.ext hp2.1 hp1.1
    · exact absurd rfl hne
  have hedgeContacts : ∀ u₁ v₁ u₂ v₂,
      (completeTernaryTree (l + 2)).Adj u₁ v₁ → (completeTernaryTree (l + 2)).Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ p ∈ Cslib.Orthogonal.segment (posFn u₁) (posFn v₁),
        p ∈ Cslib.Orthogonal.segment (posFn u₂) (posFn v₂) →
        ∃ x, (x = u₁ ∨ x = v₁) ∧ (x = u₂ ∨ x = v₂) ∧ p = realPoint (posFn x) := by
    have edge_cases : ∀ a b : TernaryNode (l + 2), (completeTernaryTree (l + 2)).Adj a b →
        (∃ d : Fin 3, (a = .root ∧ b = .child d .root) ∨ (a = .child d .root ∧ b = .root)) ∨
        (∃ (d : Fin 3) (a' b' : TernaryNode (l + 1)),
          a = .child d a' ∧ b = .child d b' ∧ (completeTernaryTree (l + 1)).Adj a' b') := by
      intro a b hab
      cases a with
      | root =>
        cases b with
        | root => exact absurd hab ((completeTernaryTree (l + 2)).loopless.irrefl .root)
        | child d w =>
          have hw := (completeTernaryTree_adj_root_child d w).1 hab
          subst hw; exact Or.inl ⟨d, Or.inl ⟨rfl, rfl⟩⟩
      | child d₁ a' =>
        cases b with
        | root =>
          have ha := (completeTernaryTree_adj_root_child d₁ a').1 hab.symm
          subst ha; exact Or.inl ⟨d₁, Or.inr ⟨rfl, rfl⟩⟩
        | child d₂ b' =>
          rcases (completeTernaryTree_adj_child_child d₁ d₂ a' b').1 hab with ⟨rfl, h'⟩
          exact Or.inr ⟨d₁, a', b', rfl, rfl, h'⟩
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂
    rcases edge_cases u₁ v₁ h₁ with
      ⟨d₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d₁, a₁, b₁, rfl, rfl, h₁'⟩ <;>
    rcases edge_cases u₂ v₂ h₂ with
      ⟨d₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d₂, a₂, b₂, rfl, rfl, h₂'⟩
    · exact ⟨.root, Or.inl rfl, Or.inl rfl,
        hroot_root_contact d₁ d₂ (fun h => hne (by subst h; rfl)) p hp₁ hp₂⟩
    · rw [Cslib.Orthogonal.segment, segment_symm] at hp₂
      exact ⟨.root, Or.inl rfl, Or.inr rfl,
        hroot_root_contact d₁ d₂ (fun h => hne (by subst h; exact Sym2.eq_swap)) p hp₁ hp₂⟩
    · obtain ⟨rfl, hu, hp⟩ := hroot_child_contact d₁ d₂ a₂ b₂ h₂' p hp₁ hp₂
      exact ⟨.child d₁ .root, Or.inr rfl,
        hu.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), hp⟩
    · rw [Cslib.Orthogonal.segment, segment_symm] at hp₁
      exact ⟨.root, Or.inr rfl, Or.inl rfl,
        hroot_root_contact d₁ d₂ (fun h => hne (by subst h; exact Sym2.eq_swap)) p hp₁ hp₂⟩
    · rw [Cslib.Orthogonal.segment, segment_symm] at hp₁ hp₂
      exact ⟨.root, Or.inr rfl, Or.inr rfl,
        hroot_root_contact d₁ d₂ (fun h => hne (by subst h; rfl)) p hp₁ hp₂⟩
    · rw [Cslib.Orthogonal.segment, segment_symm] at hp₁
      obtain ⟨rfl, hu, hp⟩ := hroot_child_contact d₁ d₂ a₂ b₂ h₂' p hp₁ hp₂
      exact ⟨.child d₁ .root, Or.inl rfl,
        hu.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), hp⟩
    · obtain ⟨rfl, hu, hp⟩ := hroot_child_contact d₂ d₁ a₁ b₁ h₁' p hp₂ hp₁
      exact ⟨.child d₂ .root,
        hu.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), Or.inr rfl, hp⟩
    · rw [Cslib.Orthogonal.segment, segment_symm] at hp₂
      obtain ⟨rfl, hu, hp⟩ := hroot_child_contact d₂ d₁ a₁ b₁ h₁' p hp₂ hp₁
      exact ⟨.child d₂ .root,
        hu.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), Or.inl rfl, hp⟩
    · by_cases hd : d₁ = d₂
      · subst hd
        have hne' : s(a₁, b₁) ≠ s(a₂, b₂) := by
          intro heq; apply hne; rw [Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        rcases hfin3 d₁ with rfl | rfl | rfl
        · simp only [posFn, ↓reduceIte] at hp₁ hp₂
          obtain ⟨x, hx₁, hx₂, hpx⟩ := Dl.edgeContacts a₁ b₁ a₂ b₂ h₁' h₂' hne'
            (ML.invReal p) (ML.mem_segment_iff.1 hp₁) (ML.mem_segment_iff.1 hp₂)
          refine ⟨.child 0 x, hx₁.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])),
            hx₂.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), ?_⟩
          calc p = ML.toReal (ML.invReal p) := (ML.right_inv_real p).symm
            _ = ML.toReal (realPoint (Dl.pos x)) := by rw [hpx]
            _ = realPoint (posFn (.child 0 x)) := ML.compat _
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          obtain ⟨x, hx₁, hx₂, hpx⟩ := Db.edgeContacts a₁ b₁ a₂ b₂ h₁' h₂' hne'
            (MB.invReal p) (MB.mem_segment_iff.1 hp₁) (MB.mem_segment_iff.1 hp₂)
          refine ⟨.child 1 x, hx₁.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])),
            hx₂.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), ?_⟩
          calc p = MB.toReal (MB.invReal p) := (MB.right_inv_real p).symm
            _ = MB.toReal (realPoint (Db.pos x)) := by rw [hpx]
            _ = realPoint (posFn (.child 1 x)) := MB.compat _
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          obtain ⟨x, hx₁, hx₂, hpx⟩ := Dl.edgeContacts a₁ b₁ a₂ b₂ h₁' h₂' hne'
            (MR.invReal p) (MR.mem_segment_iff.1 hp₁) (MR.mem_segment_iff.1 hp₂)
          refine ⟨.child 2 x, hx₁.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])),
            hx₂.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), ?_⟩
          calc p = MR.toReal (MR.invReal p) := (MR.right_inv_real p).symm
            _ = MR.toReal (realPoint (Dl.pos x)) := by rw [hpx]
            _ = realPoint (posFn (.child 2 x)) := MR.compat _
      · exfalso
        rcases hfin3 d₁ with rfl | rfl | rfl <;> rcases hfin3 d₂ with rfl | rfl | rfl
        · exact hd rfl
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          have b1 := hsegL_bounds a₁ b₁ p hp₁; have b2 := hsegB_bounds a₂ b₂ p hp₂
          rcases hLB_sep with hsepX | hsepY
          · have : ((cxL + (h_l : ℤ) - 1 : ℤ) : ℝ) < (dxB : ℝ) := by exact_mod_cast hsepX
            linarith
          · have : ((dyB + (h_b : ℤ) - 1 : ℤ) : ℝ) < ((y_r - (k_l : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast hsepY
            linarith
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          have b1 := hsegL_bounds a₁ b₁ p hp₁; have b2 := hsegR_bounds a₂ b₂ p hp₂
          have hlt : ((cxL + (h_l : ℤ) - 1 : ℤ) : ℝ) < ((cxR - (h_l : ℤ) + 1 : ℤ) : ℝ) := by
            have : cxL + (h_l : ℤ) - 1 < cxR - (h_l : ℤ) + 1 := by omega
            exact_mod_cast this
          linarith
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          have b1 := hsegB_bounds a₁ b₁ p hp₁; have b2 := hsegL_bounds a₂ b₂ p hp₂
          rcases hLB_sep with hsepX | hsepY
          · have : ((cxL + (h_l : ℤ) - 1 : ℤ) : ℝ) < (dxB : ℝ) := by exact_mod_cast hsepX
            linarith
          · have : ((dyB + (h_b : ℤ) - 1 : ℤ) : ℝ) < ((y_r - (k_l : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast hsepY
            linarith
        · exact hd rfl
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          have b1 := hsegB_bounds a₁ b₁ p hp₁; have b2 := hsegR_bounds a₂ b₂ p hp₂
          rcases hLB_sep with hsepX | hsepY
          · have : ((dxB + 2 * (k_b : ℤ) : ℤ) : ℝ) < ((cxR - (h_l : ℤ) + 1 : ℤ) : ℝ) := by
              have : dxB + 2 * (k_b : ℤ) < cxR - (h_l : ℤ) + 1 := by omega
              exact_mod_cast this
            linarith
          · have : ((dyB + (h_b : ℤ) - 1 : ℤ) : ℝ) < ((y_r - (k_l : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast hsepY
            linarith
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          have b1 := hsegR_bounds a₁ b₁ p hp₁; have b2 := hsegL_bounds a₂ b₂ p hp₂
          have hlt : ((cxL + (h_l : ℤ) - 1 : ℤ) : ℝ) < ((cxR - (h_l : ℤ) + 1 : ℤ) : ℝ) := by
            have : cxL + (h_l : ℤ) - 1 < cxR - (h_l : ℤ) + 1 := by omega
            exact_mod_cast this
          linarith
        · simp only [posFn, Fin.reduceEq, ↓reduceIte] at hp₁ hp₂
          have b1 := hsegR_bounds a₁ b₁ p hp₁; have b2 := hsegB_bounds a₂ b₂ p hp₂
          rcases hLB_sep with hsepX | hsepY
          · have : ((dxB + 2 * (k_b : ℤ) : ℤ) : ℝ) < ((cxR - (h_l : ℤ) + 1 : ℤ) : ℝ) := by
              have : dxB + 2 * (k_b : ℤ) < cxR - (h_l : ℤ) + 1 := by omega
              exact_mod_cast this
            linarith
          · have : ((dyB + (h_b : ℤ) - 1 : ℤ) : ℝ) < ((y_r - (k_l : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast hsepY
            linarith
        · exact hd rfl
  let D : StraightLineOrthogonalDrawing (l + 2) (2 * k + 1) h :=
    { pos := posFn
      inGrid := hinGrid
      injective := hinj
      edgeAxisAligned := hedgeAA
      edgeAvoidsVertex := hedgeAvoids
      edgeContacts := hedgeContacts }
  have hsep : HasSubtreeSeparation D := by
    rw [hasSubtreeSeparation_iff]
    intro a b hdisj q ⟨ha, hb⟩
    cases a with
    | root => exact hdisj b ⟨trivial, isDescendant_refl b⟩
    | child d₁ a' =>
      cases b with
      | root => exact hdisj (.child d₁ a') ⟨isDescendant_refl _, trivial⟩
      | child d₂ b' =>
        have hbox_of_mem : ∀ (d : Fin 3) (u : TernaryNode (l + 1)),
            InSubtreeBBox posFn (.child d u) q →
            (d = 0 → cxL ≤ q.1 ∧ q.1 ≤ cxL + (h_l : ℤ) - 1 ∧
              y_r - (k_l : ℤ) ≤ q.2 ∧ q.2 ≤ y_r + (k_l : ℤ)) ∧
            (d = 1 → dxB ≤ q.1 ∧ q.1 ≤ dxB + 2 * (k_b : ℤ) ∧
              dyB ≤ q.2 ∧ q.2 ≤ dyB + (h_b : ℤ) - 1) ∧
            (d = 2 → cxR - (h_l : ℤ) + 1 ≤ q.1 ∧ q.1 ≤ cxR ∧
              y_r - (k_l : ℤ) ≤ q.2 ∧ q.2 ≤ y_r + (k_l : ℤ)) := by
          intro d u hq
          rcases (inSubtreeBBox_iff _ _ _).1 hq with
            ⟨⟨v₁, hv₁, h₁⟩, ⟨v₂, hv₂, h₂⟩, ⟨v₃, hv₃, h₃⟩, ⟨v₄, hv₄, h₄⟩⟩
          have extr : ∀ v, IsDescendant (.child d u) v →
              ∃ w, v = .child d w ∧ IsDescendant u w := by
            intro v hv; cases v with
            | root => exact False.elim hv
            | child dv w =>
                rw [isDescendant_child_child_iff] at hv; exact ⟨w, by rw [hv.1], hv.2⟩
          obtain ⟨w₁, rfl, _⟩ := extr v₁ hv₁
          obtain ⟨w₂, rfl, _⟩ := extr v₂ hv₂
          obtain ⟨w₃, rfl, _⟩ := extr v₃ hv₃
          obtain ⟨w₄, rfl, _⟩ := extr v₄ hv₄
          refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
          · subst hd; simp only [posFn, ↓reduceIte] at h₁ h₂ h₃ h₄
            have b1 := hL_box w₁; have b2 := hL_box w₂; have b3 := hL_box w₃; have b4 := hL_box w₄
            omega
          · subst hd; simp only [posFn, Fin.reduceEq, ↓reduceIte] at h₁ h₂ h₃ h₄
            have b1 := hB_box w₁; have b2 := hB_box w₂; have b3 := hB_box w₃; have b4 := hB_box w₄
            omega
          · subst hd; simp only [posFn, Fin.reduceEq, ↓reduceIte] at h₁ h₂ h₃ h₄
            have b1 := hR_box w₁; have b2 := hR_box w₂; have b3 := hR_box w₃; have b4 := hR_box w₄
            omega
        by_cases hd : d₁ = d₂
        · subst hd
          have hdisj' : ∀ w : TernaryNode (l + 1), ¬(IsDescendant a' w ∧ IsDescendant b' w) :=
            fun w ⟨hw1, hw2⟩ => hdisj (.child d₁ w) ⟨⟨rfl, hw1⟩, ⟨rfl, hw2⟩⟩
          have pull : ∀ (u : TernaryNode (l + 1)) (f : TernaryNode (l + 1) → Point),
              (∀ w, posFn (.child d₁ w) = f w) →
              InSubtreeBBox posFn (.child d₁ u) q → InSubtreeBBox f u q := by
            intro u f hf hq
            rcases (inSubtreeBBox_iff _ _ _).1 hq with
              ⟨⟨v₁, hv₁, h₁⟩, ⟨v₂, hv₂, h₂⟩, ⟨v₃, hv₃, h₃⟩, ⟨v₄, hv₄, h₄⟩⟩
            have extr : ∀ v, IsDescendant (.child d₁ u) v →
                ∃ w, v = .child d₁ w ∧ IsDescendant u w := by
              intro v hv; cases v with
              | root => exact False.elim hv
              | child dv w =>
                rw [isDescendant_child_child_iff] at hv; exact ⟨w, by rw [hv.1], hv.2⟩
            obtain ⟨w₁, rfl, hw₁⟩ := extr v₁ hv₁
            obtain ⟨w₂, rfl, hw₂⟩ := extr v₂ hv₂
            obtain ⟨w₃, rfl, hw₃⟩ := extr v₃ hv₃
            obtain ⟨w₄, rfl, hw₄⟩ := extr v₄ hv₄
            rw [hf] at h₁ h₂ h₃ h₄
            exact (inSubtreeBBox_iff _ _ _).2
              ⟨⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩, ⟨w₃, hw₃, h₃⟩, ⟨w₄, hw₄, h₄⟩⟩
          rcases hfin3 d₁ with rfl | rfl | rfl
          · have ha' := (inSubtreeBBox_rotCW Dl.pos cxL cyL a' q).1
              (pull a' _ (fun w => by simp [posFn, ML]) ha)
            have hb' := (inSubtreeBBox_rotCW Dl.pos cxL cyL b' q).1
              (pull b' _ (fun w => by simp [posFn, ML]) hb)
            exact hDl_sep' a' b' hdisj' _ ⟨ha', hb'⟩
          · have ha' := (inSubtreeBBox_translate Db.pos dxB dyB a' q).1
              (pull a' _ (fun w => by simp [posFn, MB]) ha)
            have hb' := (inSubtreeBBox_translate Db.pos dxB dyB b' q).1
              (pull b' _ (fun w => by simp [posFn, MB]) hb)
            exact hDb_sep' a' b' hdisj' _ ⟨ha', hb'⟩
          · have ha' := (inSubtreeBBox_rotCCW Dl.pos cxR cyR a' q).1
              (pull a' _ (fun w => by simp [posFn, MR]) ha)
            have hb' := (inSubtreeBBox_rotCCW Dl.pos cxR cyR b' q).1
              (pull b' _ (fun w => by simp [posFn, MR]) hb)
            exact hDl_sep' a' b' hdisj' _ ⟨ha', hb'⟩
        · have ba := hbox_of_mem d₁ a' ha
          have bb := hbox_of_mem d₂ b' hb
          rcases hfin3 d₁ with rfl | rfl | rfl <;> rcases hfin3 d₂ with rfl | rfl | rfl
          · exact hd rfl
          · have h1 := ba.1 rfl; have h2 := bb.2.1 rfl; rcases hLB_sep with hX | hY <;> omega
          · have h1 := ba.1 rfl; have h2 := bb.2.2 rfl; omega
          · have h1 := ba.2.1 rfl; have h2 := bb.1 rfl; rcases hLB_sep with hX | hY <;> omega
          · exact hd rfl
          · have h1 := ba.2.1 rfl; have h2 := bb.2.2 rfl; rcases hLB_sep with hX | hY <;> omega
          · have h1 := ba.2.2 rfl; have h2 := bb.1 rfl; omega
          · have h1 := ba.2.2 rfl; have h2 := bb.2.1 rfl; rcases hLB_sep with hX | hY <;> omega
          · exact hd rfl
  have hmid : RootOnMiddleLine D :=
    (rootOnMiddleLine_iff D).2 ⟨⟨k, rfl⟩, by change 2 * (k : ℤ) + 1 = _; omega⟩
  have hray : HasEmptyTopRay D := by
    rw [hasEmptyTopRay_iff]
    constructor
    · intro v hv ⟨hvx, hvy⟩
      cases v with
      | root => exact hv rfl
      | child d u =>
        rcases hfin3 d with rfl | rfl | rfl
        · simp only [D, posFn, ↓reduceIte] at hvx hvy; have := hL_box u; omega
        · simp only [D, posFn, Fin.reduceEq, ↓reduceIte] at hvx hvy; have := hB_box u; omega
        · simp only [D, posFn, Fin.reduceEq, ↓reduceIte] at hvx hvy; have := hR_box u; omega
    · intro u v hadj p hp hpx
      change p.1 = (k : ℝ) at hpx
      change p.2 ≤ (y_r : ℝ)
      cases u with
      | root =>
        cases v with
        | root => exact absurd hadj ((completeTernaryTree (l + 2)).loopless.irrefl .root)
        | child d w =>
          have hw := (completeTernaryTree_adj_root_child d w).1 hadj
          subst hw
          rcases hfin3 d with rfl | rfl | rfl
          · exact ((hseg_rootL p).1 hp).1.le
          · exact ((hseg_rootB p).1 hp).2.2
          · exact ((hseg_rootR p).1 hp).1.le
      | child d₁ u₁ =>
        cases v with
        | root =>
          have hu := (completeTernaryTree_adj_root_child d₁ u₁).1 hadj.symm
          subst hu
          change p ∈ Cslib.Orthogonal.segment (posFn (.child d₁ .root)) (posFn .root) at hp
          rw [Cslib.Orthogonal.segment, segment_symm] at hp
          rcases hfin3 d₁ with rfl | rfl | rfl
          · exact ((hseg_rootL p).1 hp).1.le
          · exact ((hseg_rootB p).1 hp).2.2
          · exact ((hseg_rootR p).1 hp).1.le
        | child d₂ u₂ =>
          rcases (completeTernaryTree_adj_child_child d₁ d₂ u₁ u₂).1 hadj with ⟨rfl, _⟩
          rcases hfin3 d₁ with rfl | rfl | rfl
          · simp only [D, posFn, ↓reduceIte] at hp
            have hb := hsegL_bounds u₁ u₂ p hp
            have : (k : ℤ) ≤ cxL + (h_l : ℤ) - 1 := by exact_mod_cast (hpx ▸ hb.2.1)
            omega
          · simp only [D, posFn, Fin.reduceEq, ↓reduceIte] at hp
            have hb := hsegB_bounds u₁ u₂ p hp
            have hlt : ((dyB + (h_b : ℤ) - 1 : ℤ) : ℝ) ≤ (y_r : ℝ) := by
              have : dyB + (h_b : ℤ) - 1 ≤ y_r := by omega
              exact_mod_cast this
            exact hb.2.2.2.trans hlt
          · simp only [D, posFn, Fin.reduceEq, ↓reduceIte] at hp
            have hb := hsegR_bounds u₁ u₂ p hp
            have : cxR - (h_l : ℤ) + 1 ≤ k := by exact_mod_cast (hpx ▸ hb.1)
            omega
  have hsym : IsVerticallySymmetric D := by
    rw [isVerticallySymmetric_iff]
    intro v
    cases v with
    | root =>
      change ((k : ℤ), y_r) = (((2 * k + 1 : ℕ) : ℤ) - 1 - (k : ℤ), y_r)
      exact Prod.ext (by omega) rfl
    | child d u =>
      rcases hfin3 d with rfl | rfl | rfl
      · change MR.toPoint (Dl.pos u.mirror) =
          (((2 * k + 1 : ℕ) : ℤ) - 1 - (ML.toPoint (Dl.pos u)).1, (ML.toPoint (Dl.pos u)).2)
        rw [hDl_sym' u]; simp only [ML, MR, gridRotCW_toPoint, gridRotCCW_toPoint]
        exact Prod.ext (by omega) (by omega)
      · change MB.toPoint (Db.pos u.mirror) =
          (((2 * k + 1 : ℕ) : ℤ) - 1 - (MB.toPoint (Db.pos u)).1, (MB.toPoint (Db.pos u)).2)
        rw [hDb_sym' u]; simp only [MB, gridTranslate_toPoint]; exact Prod.ext (by omega) rfl
      · change ML.toPoint (Dl.pos u.mirror) =
          (((2 * k + 1 : ℕ) : ℤ) - 1 - (MR.toPoint (Dl.pos u)).1, (MR.toPoint (Dl.pos u)).2)
        rw [hDl_sym' u]; simp only [ML, MR, gridRotCW_toPoint, gridRotCCW_toPoint]
        exact Prod.ext (by omega) (by omega)
  exact ⟨D, hsep, hmid, hray, hsym⟩

/-- Bundled symmetric 1-2 drawing together with all its structural invariants. -/
private def buildSym12 : {l : ℕ} → (p : Sym12Plan (l + 1)) →
    { D : StraightLineOrthogonalDrawing (l + 1) p.width p.height //
      HasSubtreeSeparation D ∧ RootOnMiddleLine D ∧ HasEmptyTopRay D ∧ IsVerticallySymmetric D }
  | 0, .base =>
    let D : StraightLineOrthogonalDrawing 1 1 1 :=
      { pos := fun _ => (0, 0)
        inGrid := fun _ => by omega
        injective := fun u v _ => by
          cases u with
          | root =>
            cases v with
            | root => rfl
            | child _ w => exact nomatch w
          | child _ w => exact nomatch w
        edgeAxisAligned := fun u v hadj => by
          cases u with
          | root =>
            cases v with
            | root => exact absurd hadj ((completeTernaryTree 1).loopless.irrefl .root)
            | child _ w => exact nomatch w
          | child _ w => exact nomatch w
        edgeAvoidsVertex := fun u v _ hadj => by
          cases u with
          | root =>
            cases v with
            | root => exact absurd hadj ((completeTernaryTree 1).loopless.irrefl .root)
            | child _ w => exact nomatch w
          | child _ w => exact nomatch w
        edgeContacts := fun u v _ _ hadj => by
          cases u with
          | root =>
            cases v with
            | root => exact absurd hadj ((completeTernaryTree 1).loopless.irrefl .root)
            | child _ w => exact nomatch w
          | child _ w => exact nomatch w }
    ⟨D, by
      refine ⟨(hasSubtreeSeparation_iff D).2 ?_, (rootOnMiddleLine_iff D).2 ⟨⟨0, rfl⟩, rfl⟩,
        (hasEmptyTopRay_iff D).2 ⟨?_, ?_⟩, (isVerticallySymmetric_iff D).2 ?_⟩
      · intro a b hdisj
        cases a with
        | root => exact False.elim (hdisj b ⟨trivial, isDescendant_refl b⟩)
        | child _ w => exact nomatch w
      · intro v hv
        cases v with
        | root => exact False.elim (hv rfl)
        | child _ w => exact nomatch w
      · intro u v hadj
        cases u with
        | root =>
          cases v with
          | root => exact absurd hadj ((completeTernaryTree 1).loopless.irrefl .root)
          | child _ w => exact nomatch w
        | child _ w => exact nomatch w
      · intro v
        cases v with
        | root => rfl
        | child _ w => exact nomatch w⟩
  | l + 1, .c1 pl pb =>
    let ⟨Dl, hDl_sep, hDl_mid, hDl_ray, hDl_sym⟩ := buildSym12 pl
    let ⟨Db, hDb_sep, hDb_mid, hDb_ray, hDb_sym⟩ := buildSym12 pb
    let k_l := pl.halfWidth
    let h_l := pl.height
    let k_b := pb.halfWidth
    let h_b := pb.height
    let k := h_l + k_b
    let y_r : ℤ := (max k_l h_b : ℕ)
    have hhl : 1 ≤ h_l := pl.height_pos
    have hhb : 1 ≤ h_b := pb.height_pos
    let g := glueSubtrees (k := k) (h := (Sym12Plan.c1 pl pb).height)
      Dl hDl_sep hDl_mid hDl_ray hDl_sym Db hDb_sep hDb_mid hDb_ray hDb_sym
      0 (y_r + k_l) (2 * (k : ℤ)) (y_r - k_l) (h_l : ℤ) (y_r - h_b) y_r
      (by omega) (by rw [Sym12Plan.height_c1]; dsimp [y_r, k_l, h_b]; omega)
      (by omega) (by omega) (by omega) (by dsimp [k]; omega)
      (by omega) (by dsimp [k]; omega)
      (by dsimp [y_r]; omega)
      (by rw [Sym12Plan.height_c1]; dsimp [y_r, k_l, h_b]; omega)
      (by omega)
      (by dsimp [y_r]; omega) (by omega)
      (Or.inl (by omega))
    ⟨g.D, g.hsep, g.hmid, g.hray, g.hsym⟩
  | l + 1, .c2 pl pb =>
    let ⟨Dl, hDl_sep, hDl_mid, hDl_ray, hDl_sym⟩ := buildSym12 pl
    let ⟨Db, hDb_sep, hDb_mid, hDb_ray, hDb_sym⟩ := buildSym12 pb
    let k_l := pl.halfWidth
    let h_l := pl.height
    let k_b := pb.halfWidth
    let h_b := pb.height
    let k := max h_l k_b
    let y_r : ℤ := (h_b + k_l : ℕ)
    have hhl : 1 ≤ h_l := pl.height_pos
    have hhb : 1 ≤ h_b := pb.height_pos
    let g := glueSubtrees (k := k) (h := (Sym12Plan.c2 pl pb).height)
      Dl hDl_sep hDl_mid hDl_ray hDl_sym Db hDb_sep hDb_mid hDb_ray hDb_sym
      ((k : ℤ) - h_l) (y_r + k_l) ((k : ℤ) + h_l) (y_r - k_l) ((k : ℤ) - k_b) 0 y_r
      (by omega) (by rw [Sym12Plan.height_c2]; dsimp [y_r, k_l, h_b]; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp [k]; omega) (by omega)
      (by dsimp [y_r]; omega)
      (by rw [Sym12Plan.height_c2]; dsimp [y_r, k_l, h_b]; omega)
      (by dsimp [k]; omega)
      (by omega) (by dsimp [y_r]; omega)
      (Or.inr (by dsimp [y_r]; omega))
    ⟨g.D, g.hsep, g.hmid, g.hray, g.hsym⟩

/-- Realization of a symmetric 1-2 plan as a concrete `StraightLineOrthogonalDrawing`. -/
def Sym12Plan.toDrawing {l : ℕ} (p : Sym12Plan (l + 1)) :
    StraightLineOrthogonalDrawing (l + 1) p.width p.height :=
  (buildSym12 p).1

/-- Every symmetric 1-2 drawing satisfies the subtree separation property. -/
theorem Sym12Plan.toDrawing_subtreeSeparation {l : ℕ} (p : Sym12Plan (l + 1)) :
    HasSubtreeSeparation p.toDrawing :=
  (buildSym12 p).2.1

/-- Every symmetric 1-2 drawing has its root on the middle vertical grid line. -/
theorem Sym12Plan.toDrawing_rootOnMiddleLine {l : ℕ} (p : Sym12Plan (l + 1)) :
    RootOnMiddleLine p.toDrawing :=
  (buildSym12 p).2.2.1

/-- Every symmetric 1-2 drawing has an empty vertical ray above the root. -/
theorem Sym12Plan.toDrawing_emptyTopRay {l : ℕ} (p : Sym12Plan (l + 1)) :
    HasEmptyTopRay p.toDrawing :=
  (buildSym12 p).2.2.2.1

/-- Every symmetric 1-2 drawing is vertically symmetric (`main.tex:221`). -/
theorem Sym12Plan.toDrawing_verticallySymmetric {l : ℕ} (p : Sym12Plan (l + 1)) :
    IsVerticallySymmetric p.toDrawing :=
  (buildSym12 p).2.2.2.2

/-- Every symmetric 1-2 drawing witnesses `T_{l+1} ≤ (p.width, p.height)`. -/
theorem Sym12Plan.treeFits {l : ℕ} (p : Sym12Plan (l + 1)) :
    TreeFits (l + 1) p.width p.height :=
  (treeFits_succ_iff l p.width p.height).2
    ⟨by dsimp [Sym12Plan.width]; omega, p.height_pos, p.toDrawing,
      p.toDrawing_subtreeSeparation, p.toDrawing_rootOnMiddleLine, p.toDrawing_emptyTopRay⟩

/-- Lemma `claim_recursion_formula` (`main.tex:219-225`): every symmetric 1-2 drawing has odd
width and is vertically symmetric, and Constructions 1 and 2 satisfy the exact size recursion
formulas `c1Map` and `c2Map`. -/
theorem claim_recursion_formula {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    Odd pl.width ∧ IsVerticallySymmetric pl.toDrawing ∧
    (((Sym12Plan.c1 pl pb).width : ℝ), ((Sym12Plan.c1 pl pb).height : ℝ)) =
      c1Map ((pl.width : ℝ), (pl.height : ℝ)) ((pb.width : ℝ), (pb.height : ℝ)) ∧
    (((Sym12Plan.c2 pl pb).width : ℝ), ((Sym12Plan.c2 pl pb).height : ℝ)) =
      c2Map ((pl.width : ℝ), (pl.height : ℝ)) ((pb.width : ℝ), (pb.height : ℝ)) := by
  refine ⟨pl.odd_width, pl.toDrawing_verticallySymmetric, ?_, ?_⟩
  · ext
    · simp only [c1Map_fst, Sym12Plan.width, Sym12Plan.halfWidth, Sym12Plan.height, Sym12Plan.size]
      push_cast; ring
    · simp only [c1Map_snd, Sym12Plan.width, Sym12Plan.halfWidth, Sym12Plan.height, Sym12Plan.size]
      rcases le_total pl.size.1 pb.size.2 with hle | hle
      · rw [max_eq_right hle]
        have hle' : ((2 * pl.size.1 + 1 : ℕ) : ℝ) / 2 ≤ (pb.size.2 : ℝ) + 1 / 2 := by
          push_cast; linarith [(show (pl.size.1 : ℝ) ≤ pb.size.2 by exact_mod_cast hle)]
        rw [max_eq_right hle']; push_cast; ring
      · rw [max_eq_left hle]
        have hle' : (pb.size.2 : ℝ) + 1 / 2 ≤ ((2 * pl.size.1 + 1 : ℕ) : ℝ) / 2 := by
          push_cast; linarith [(show (pb.size.2 : ℝ) ≤ pl.size.1 by exact_mod_cast hle)]
        rw [max_eq_left hle']; push_cast; ring
  · ext
    · simp only [c2Map_fst, Sym12Plan.width, Sym12Plan.halfWidth, Sym12Plan.height, Sym12Plan.size]
      rcases le_total pl.size.2 pb.size.1 with hle | hle
      · rw [max_eq_right hle]
        have hle' : 2 * (pl.size.2 : ℝ) + 1 ≤ ((2 * pb.size.1 + 1 : ℕ) : ℝ) := by
          push_cast; linarith [(show (pl.size.2 : ℝ) ≤ pb.size.1 by exact_mod_cast hle)]
        rw [max_eq_right hle']
      · rw [max_eq_left hle]
        have hle' : ((2 * pb.size.1 + 1 : ℕ) : ℝ) ≤ 2 * (pl.size.2 : ℝ) + 1 := by
          push_cast; linarith [(show (pb.size.1 : ℝ) ≤ pl.size.2 by exact_mod_cast hle)]
        rw [max_eq_left hle']; push_cast; ring
    · simp only [c2Map_snd, Sym12Plan.width, Sym12Plan.halfWidth, Sym12Plan.height, Sym12Plan.size]
      push_cast; ring

/-- Counterexample witnessing that the literal statement of `main.tex:242-246` requires the
empty-top-ray condition: `T_2` admits a `2 × 3` straight-line orthogonal drawing satisfying the
subtree separation property, whereas every symmetric 1-2 drawing of `T_2` has width `3 > 2`. -/
theorem exists_subtreeSep_drawing_not_dominated_by_sym12 :
    ∃ D : StraightLineOrthogonalDrawing 2 2 3,
      HasSubtreeSeparation D ∧ ∀ p : Sym12Plan 2, ¬(p.width ≤ 2 ∧ p.height ≤ 3) := by
  let pos2 : TernaryNode 2 → Point
    | .root => (0, 1)
    | .child d _ =>
      if d = 0 then (0, 0) else if d = 1 then (0, 2) else (1, 1)
  have hfin3 : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  have hchild_eq : ∀ (u : TernaryNode 1), u = .root := fun u => by
    cases u with
    | root => rfl
    | child _ w => exact nomatch w
  let D : StraightLineOrthogonalDrawing 2 2 3 :=
    { pos := pos2
      inGrid := fun v => by
        cases v with
        | root => simp only [pos2]; omega
        | child d u => rcases hfin3 d with rfl | rfl | rfl <;> simp only [pos2, Fin.reduceEq,
            ↓reduceIte] <;> omega
      injective := fun u v huv => by
        cases u with
        | root =>
          cases v with
          | root => rfl
          | child d _ => rcases hfin3 d with rfl | rfl | rfl <;> simp [pos2] at huv
        | child d₁ u₁ =>
          cases v with
          | root => rcases hfin3 d₁ with rfl | rfl | rfl <;> simp [pos2] at huv
          | child d₂ u₂ =>
            have hu1 := hchild_eq u₁; have hu2 := hchild_eq u₂; subst hu1; subst hu2
            rcases hfin3 d₁ with rfl | rfl | rfl <;> rcases hfin3 d₂ with rfl | rfl | rfl <;>
              simp [pos2] at huv ⊢
      edgeAxisAligned := fun u v hadj => by
        cases u with
        | root =>
          cases v with
          | root => exact absurd hadj ((completeTernaryTree 2).loopless.irrefl .root)
          | child d _ => rcases hfin3 d with rfl | rfl | rfl <;> simp [pos2, AxisAligned]
        | child d₁ u₁ =>
          cases v with
          | root => rcases hfin3 d₁ with rfl | rfl | rfl <;> simp [pos2, AxisAligned]
          | child d₂ u₂ =>
            rcases (completeTernaryTree_adj_child_child d₁ d₂ u₁ u₂).1 hadj with ⟨_, h'⟩
            have hu1 := hchild_eq u₁; have hu2 := hchild_eq u₂; subst hu1; subst hu2
            exact absurd h' ((completeTernaryTree 1).loopless.irrefl .root)
      edgeAvoidsVertex := fun u v x hadj hx => by
        have hcheck : ∀ (d : Fin 3) (y : TernaryNode 2),
            realPoint (pos2 y) ∈ Cslib.Orthogonal.segment (pos2 .root) (pos2 (.child d .root)) →
            y = .root ∨ y = .child d .root := by
          intro d y hy
          cases y with
          | root => exact Or.inl rfl
          | child dy wy =>
            have hwy := hchild_eq wy; subst hwy
            rcases hfin3 d with rfl | rfl | rfl <;> rcases hfin3 dy with rfl | rfl | rfl
            · exact Or.inr rfl
            · simp only [pos2, Fin.reduceEq, ↓reduceIte] at hy
              rw [realPoint_mem_segment_iff (by decide)] at hy; omega
            · simp only [pos2, Fin.reduceEq, ↓reduceIte] at hy
              rw [realPoint_mem_segment_iff (by decide)] at hy; omega
            · simp only [pos2, Fin.reduceEq, ↓reduceIte] at hy
              rw [realPoint_mem_segment_iff (by decide)] at hy; omega
            · exact Or.inr rfl
            · simp only [pos2, Fin.reduceEq, ↓reduceIte] at hy
              rw [realPoint_mem_segment_iff (by decide)] at hy; omega
            · simp only [pos2, Fin.reduceEq, ↓reduceIte] at hy
              rw [realPoint_mem_segment_iff (by decide)] at hy; omega
            · simp only [pos2, Fin.reduceEq, ↓reduceIte] at hy
              rw [realPoint_mem_segment_iff (by decide)] at hy; omega
            · exact Or.inr rfl
        cases u with
        | root =>
          cases v with
          | root => exact absurd hadj ((completeTernaryTree 2).loopless.irrefl .root)
          | child d w => have hw := hchild_eq w; subst hw; exact hcheck d x hx
        | child d₁ u₁ =>
          cases v with
          | root =>
            have hu := hchild_eq u₁; subst hu
            rw [Cslib.Orthogonal.segment, segment_symm] at hx
            exact (hcheck d₁ x hx).symm
          | child d₂ u₂ =>
            rcases (completeTernaryTree_adj_child_child d₁ d₂ u₁ u₂).1 hadj with ⟨_, h'⟩
            have hu1 := hchild_eq u₁; have hu2 := hchild_eq u₂; subst hu1; subst hu2
            exact absurd h' ((completeTernaryTree 1).loopless.irrefl .root)
      edgeContacts := fun u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂ => by
        have hrc : ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ →
            p ∈ Cslib.Orthogonal.segment (pos2 .root) (pos2 (.child d₁ .root)) →
            p ∈ Cslib.Orthogonal.segment (pos2 .root) (pos2 (.child d₂ .root)) →
            p = realPoint (pos2 .root) := by
          intro d₁ d₂ hd h1 h2
          rcases hfin3 d₁ with rfl | rfl | rfl <;> rcases hfin3 d₂ with rfl | rfl | rfl
          · exact absurd rfl hd
          · simp only [pos2, Fin.reduceEq, ↓reduceIte, Cslib.Orthogonal.segment, realPoint,
              Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h1 h2 ⊢
            rw [mem_vertical, Set.mem_uIcc] at h1 h2
            rcases h1.2 with h1' | h1' <;> rcases h2.2 with h2' | h2' <;>
              (ext <;> dsimp <;> linarith)
          · simp only [pos2, Fin.reduceEq, ↓reduceIte, Cslib.Orthogonal.segment, realPoint,
              Int.cast_zero, Int.cast_one] at h1 h2 ⊢
            rw [mem_vertical] at h1; rw [mem_horizontal] at h2; exact Prod.ext h1.1 h2.1
          · simp only [pos2, Fin.reduceEq, ↓reduceIte, Cslib.Orthogonal.segment, realPoint,
              Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h1 h2 ⊢
            rw [mem_vertical, Set.mem_uIcc] at h1 h2
            rcases h1.2 with h1' | h1' <;> rcases h2.2 with h2' | h2' <;>
              (ext <;> dsimp <;> linarith)
          · exact absurd rfl hd
          · simp only [pos2, Fin.reduceEq, ↓reduceIte, Cslib.Orthogonal.segment, realPoint,
              Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h1 h2 ⊢
            rw [mem_vertical] at h1; rw [mem_horizontal] at h2; exact Prod.ext h1.1 h2.1
          · simp only [pos2, Fin.reduceEq, ↓reduceIte, Cslib.Orthogonal.segment, realPoint,
              Int.cast_zero, Int.cast_one] at h1 h2 ⊢
            rw [mem_horizontal] at h1; rw [mem_vertical] at h2; exact Prod.ext h2.1 h1.1
          · simp only [pos2, Fin.reduceEq, ↓reduceIte, Cslib.Orthogonal.segment, realPoint,
              Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h1 h2 ⊢
            rw [mem_horizontal] at h1; rw [mem_vertical] at h2; exact Prod.ext h2.1 h1.1
          · exact absurd rfl hd
        have eform : ∀ a b : TernaryNode 2, (completeTernaryTree 2).Adj a b →
            ∃ d : Fin 3, (a = .root ∧ b = .child d .root) ∨ (a = .child d .root ∧ b = .root) := by
          intro a b hab
          cases a with
          | root =>
            cases b with
            | root => exact absurd hab ((completeTernaryTree 2).loopless.irrefl .root)
            | child d w => have := hchild_eq w; subst this; exact ⟨d, Or.inl ⟨rfl, rfl⟩⟩
          | child d₁ a' =>
            cases b with
            | root => have := hchild_eq a'; subst this; exact ⟨d₁, Or.inr ⟨rfl, rfl⟩⟩
            | child d₂ b' =>
              rcases (completeTernaryTree_adj_child_child d₁ d₂ a' b').1 hab with ⟨_, h'⟩
              have := hchild_eq a'; have := hchild_eq b'; subst_vars
              exact absurd h' ((completeTernaryTree 1).loopless.irrefl .root)
        rcases eform u₁ v₁ h₁ with ⟨d₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        rcases eform u₂ v₂ h₂ with ⟨d₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨.root, Or.inl rfl, Or.inl rfl,
            hrc d₁ d₂ (fun h => hne (by subst h; rfl)) hp₁ hp₂⟩
        · rw [Cslib.Orthogonal.segment, segment_symm] at hp₂
          exact ⟨.root, Or.inl rfl, Or.inr rfl,
            hrc d₁ d₂ (fun h => hne (by subst h; exact Sym2.eq_swap)) hp₁ hp₂⟩
        · rw [Cslib.Orthogonal.segment, segment_symm] at hp₁
          exact ⟨.root, Or.inr rfl, Or.inl rfl,
            hrc d₁ d₂ (fun h => hne (by subst h; exact Sym2.eq_swap)) hp₁ hp₂⟩
        · rw [Cslib.Orthogonal.segment, segment_symm] at hp₁ hp₂
          exact ⟨.root, Or.inr rfl, Or.inr rfl,
            hrc d₁ d₂ (fun h => hne (by subst h; rfl)) hp₁ hp₂⟩ }
  refine ⟨D, (hasSubtreeSeparation_iff D).2 ?_, ?_⟩
  · intro a b hdisj q ⟨ha, hb⟩
    cases a with
    | root => exact hdisj b ⟨trivial, isDescendant_refl b⟩
    | child d₁ u₁ =>
      cases b with
      | root => exact hdisj (.child d₁ u₁) ⟨isDescendant_refl _, trivial⟩
      | child d₂ u₂ =>
        have h1 := hchild_eq u₁; have h2 := hchild_eq u₂; subst h1; subst h2
        have hd : d₁ ≠ d₂ := fun heq => by
          subst heq; exact hdisj (.child d₁ .root) ⟨isDescendant_refl _, isDescendant_refl _⟩
        have hpt : ∀ (d : Fin 3), InSubtreeBBox pos2 (.child d .root) q →
            q = pos2 (.child d .root) := by
          intro d hq
          rcases (inSubtreeBBox_iff _ _ _).1 hq with
            ⟨⟨v₁, hv₁, h₁⟩, ⟨v₂, hv₂, h₂⟩, ⟨v₃, hv₃, h₃⟩, ⟨v₄, hv₄, h₄⟩⟩
          have eqv : ∀ v : TernaryNode 2, IsDescendant (.child d .root) v → v = .child d .root := by
            intro v hv; cases v with
            | root => exact False.elim hv
            | child dv w =>
              have := hchild_eq w; subst this; rw [isDescendant_child_child_iff] at hv; rw [hv.1]
          rw [eqv v₁ hv₁] at h₁; rw [eqv v₂ hv₂] at h₂
          rw [eqv v₃ hv₃] at h₃; rw [eqv v₄ hv₄] at h₄
          exact Prod.ext (le_antisymm h₂ h₁) (le_antisymm h₄ h₃)
        have hq := (hpt d₁ ha).symm.trans (hpt d₂ hb)
        rcases hfin3 d₁ with rfl | rfl | rfl <;> rcases hfin3 d₂ with rfl | rfl | rfl <;>
          simp [pos2] at hq hd
  · intro p ⟨hw, _⟩
    cases p with
    | c1 pl pb =>
      cases pl with | base => cases pb with | base =>
        simp [Sym12Plan.width] at hw
    | c2 pl pb =>
      cases pl with | base => cases pb with | base =>
        simp [Sym12Plan.width] at hw

end Papers.arxiv_2506_09269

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

public import Papers.arxiv_2506_09269.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid Grid Motions and Monotonicity of Grid Embeddability

Provides axis-preserving rigid integer-grid motions (`GridMotion`: translations, `90°` and `180°`
rotations, and reflections) preserving continuous real segments (`Cslib.Orthogonal.segment`),
axis alignment, and subtree bounding boxes, together with monotonicity of `TreeFits`
(`main.tex:235`).
-/

public section

namespace Papers.arxiv_2506_09269

open Cslib.Orthogonal

/-- Integer bounding box preservation along a continuous grid segment. -/
theorem segment_bounds_int {a b : Point} {x₀ x₁ y₀ y₁ : ℤ}
    (ha : x₀ ≤ a.1 ∧ a.1 ≤ x₁ ∧ y₀ ≤ a.2 ∧ a.2 ≤ y₁)
    (hb : x₀ ≤ b.1 ∧ b.1 ≤ x₁ ∧ y₀ ≤ b.2 ∧ b.2 ≤ y₁)
    {p : ℝ × ℝ} (hp : p ∈ Cslib.Orthogonal.segment a b) :
    (x₀ : ℝ) ≤ p.1 ∧ p.1 ≤ x₁ ∧ (y₀ : ℝ) ≤ p.2 ∧ p.2 ≤ y₁ := by
  obtain ⟨hx, hy⟩ := mem_segment_bounds hp
  rw [Set.mem_uIcc] at hx hy
  have ha' : (x₀ : ℝ) ≤ a.1 ∧ (a.1 : ℝ) ≤ x₁ ∧ (y₀ : ℝ) ≤ a.2 ∧ (a.2 : ℝ) ≤ y₁ := by
    exact_mod_cast ha
  have hb' : (x₀ : ℝ) ≤ b.1 ∧ (b.1 : ℝ) ≤ x₁ ∧ (y₀ : ℝ) ≤ b.2 ∧ (b.2 : ℝ) ≤ y₁ := by
    exact_mod_cast hb
  exact ⟨hx.elim (ha'.1.trans ·.1) (hb'.1.trans ·.1),
    hx.elim (·.2.trans hb'.2.1) (·.2.trans ha'.2.1),
    hy.elim (ha'.2.2.1.trans ·.1) (hb'.2.2.1.trans ·.1),
    hy.elim (·.2.trans hb'.2.2.2) (·.2.trans ha'.2.2.2)⟩

private theorem mem_segment_map_affine {f : Point → Point} {g : ℝ × ℝ → ℝ × ℝ}
    (hfg : ∀ q, g (realPoint q) = realPoint (f q))
    (haff : ∀ (s t : ℝ) (u v : ℝ × ℝ), s + t = 1 → g (s • u + t • v) = s • g u + t • g v)
    {a b : Point} {p : ℝ × ℝ} (hp : p ∈ Cslib.Orthogonal.segment a b) :
    g p ∈ Cslib.Orthogonal.segment (f a) (f b) := by
  rcases hp with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨s, t, hs, ht, hst, ?_⟩
  rw [haff s t _ _ hst, hfg a, hfg b]

/-- A signed axis-preserving rigid grid motion (translation, reflection, or `90°`/`180°`
rotation) bundled with its inverse and real affine extension. -/
structure GridMotion where
  /-- Integer map on grid points. -/
  toPoint : Point → Point
  /-- Inverse integer map on grid points. -/
  invPoint : Point → Point
  /-- Real affine extension. -/
  toReal : ℝ × ℝ → ℝ × ℝ
  /-- Inverse real affine extension. -/
  invReal : ℝ × ℝ → ℝ × ℝ
  /-- Compatibility of `toReal` with `realPoint ∘ toPoint`. -/
  compat : ∀ q, toReal (realPoint q) = realPoint (toPoint q)
  /-- Compatibility of `invReal` with `realPoint ∘ invPoint`. -/
  compatInv : ∀ q, invReal (realPoint q) = realPoint (invPoint q)
  /-- Left inverse on integer grid points. -/
  left_inv_pt : ∀ q, invPoint (toPoint q) = q
  /-- Right inverse on integer grid points. -/
  right_inv_pt : ∀ q, toPoint (invPoint q) = q
  /-- Left inverse on `ℝ × ℝ`. -/
  left_inv_real : ∀ p, invReal (toReal p) = p
  /-- Right inverse on `ℝ × ℝ`. -/
  right_inv_real : ∀ p, toReal (invReal p) = p
  /-- Affine combination preservation for `toReal`. -/
  affine : ∀ (s t : ℝ) (u v : ℝ × ℝ), s + t = 1 →
    toReal (s • u + t • v) = s • toReal u + t • toReal v
  /-- Affine combination preservation for `invReal`. -/
  affineInv : ∀ (s t : ℝ) (u v : ℝ × ℝ), s + t = 1 →
    invReal (s • u + t • v) = s • invReal u + t • invReal v
  /-- Preservation of proper axis-aligned pairs. -/
  preservesAxisAligned : ∀ a b, AxisAligned a b → AxisAligned (toPoint a) (toPoint b)

/-- Every `GridMotion` is injective on integer grid points. -/
theorem GridMotion.injective (M : GridMotion) : Function.Injective M.toPoint :=
  Function.LeftInverse.injective M.left_inv_pt

/-- Membership in a transformed continuous grid segment. -/
theorem GridMotion.mem_segment_iff (M : GridMotion) {a b : Point} {p : ℝ × ℝ} :
    p ∈ Cslib.Orthogonal.segment (M.toPoint a) (M.toPoint b) ↔
      M.invReal p ∈ Cslib.Orthogonal.segment a b := by
  constructor
  · intro hp
    have h := mem_segment_map_affine M.compatInv M.affineInv hp
    rwa [M.left_inv_pt a, M.left_inv_pt b] at h
  · intro hp
    have h := mem_segment_map_affine M.compat M.affine hp
    rwa [M.right_inv_real p] at h

/-- Membership of a transformed integer grid point in a transformed continuous segment. -/
theorem GridMotion.realPoint_mem_segment_iff (M : GridMotion) {a b x : Point} :
    realPoint (M.toPoint x) ∈ Cslib.Orthogonal.segment (M.toPoint a) (M.toPoint b) ↔
      realPoint x ∈ Cslib.Orthogonal.segment a b := by
  rw [M.mem_segment_iff, ← M.compat, M.left_inv_real]

/-- Grid translation `(x, y) ↦ (x + dx, y + dy)`. -/
@[expose] def gridTranslate (dx dy : ℤ) : GridMotion where
  toPoint p := (p.1 + dx, p.2 + dy)
  invPoint p := (p.1 - dx, p.2 - dy)
  toReal p := (p.1 + dx, p.2 + dy)
  invReal p := (p.1 - dx, p.2 - dy)
  compat q := by simp [realPoint]
  compatInv q := by simp [realPoint]
  left_inv_pt q := by ext <;> dsimp <;> omega
  right_inv_pt q := by ext <;> dsimp <;> omega
  left_inv_real p := by ext <;> dsimp <;> ring
  right_inv_real p := by ext <;> dsimp <;> ring
  affine s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc s * u.1 + t * v.1 + (dx : ℝ) = s * u.1 + t * v.1 + (s + t) * dx := by rw [hst, one_mul]
        _ = s * (u.1 + dx) + t * (v.1 + dx) := by ring
    · calc s * u.2 + t * v.2 + (dy : ℝ) = s * u.2 + t * v.2 + (s + t) * dy := by rw [hst, one_mul]
        _ = s * (u.2 + dy) + t * (v.2 + dy) := by ring
  affineInv s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc s * u.1 + t * v.1 - (dx : ℝ) = s * u.1 + t * v.1 - (s + t) * dx := by rw [hst, one_mul]
        _ = s * (u.1 - dx) + t * (v.1 - dx) := by ring
    · calc s * u.2 + t * v.2 - (dy : ℝ) = s * u.2 + t * v.2 - (s + t) * dy := by rw [hst, one_mul]
        _ = s * (u.2 - dy) + t * (v.2 - dy) := by ring
  preservesAxisAligned a b hab := by
    rcases hab with ⟨hx | hy, hne⟩
    · refine ⟨Or.inl (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
    · refine ⟨Or.inr (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega

/-- Motion `(x, y) ↦ (cx + y, cy - x)` (`90°` CW rotation + shift). -/
@[expose] def gridRotCW (cx cy : ℤ) : GridMotion where
  toPoint p := (cx + p.2, cy - p.1)
  invPoint p := (cy - p.2, p.1 - cx)
  toReal p := (cx + p.2, cy - p.1)
  invReal p := (cy - p.2, p.1 - cx)
  compat q := by simp [realPoint]
  compatInv q := by simp [realPoint]
  left_inv_pt q := by ext <;> dsimp <;> omega
  right_inv_pt q := by ext <;> dsimp <;> omega
  left_inv_real p := by ext <;> dsimp <;> ring
  right_inv_real p := by ext <;> dsimp <;> ring
  affine s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc (cx : ℝ) + (s * u.2 + t * v.2) = (s + t) * cx + (s * u.2 + t * v.2) := by
            rw [hst, one_mul]
        _ = s * (cx + u.2) + t * (cx + v.2) := by ring
    · calc (cy : ℝ) - (s * u.1 + t * v.1) = (s + t) * cy - (s * u.1 + t * v.1) := by
            rw [hst, one_mul]
        _ = s * (cy - u.1) + t * (cy - v.1) := by ring
  affineInv s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc (cy : ℝ) - (s * u.2 + t * v.2) = (s + t) * cy - (s * u.2 + t * v.2) := by
            rw [hst, one_mul]
        _ = s * (cy - u.2) + t * (cy - v.2) := by ring
    · calc s * u.1 + t * v.1 - (cx : ℝ) = s * u.1 + t * v.1 - (s + t) * cx := by
            rw [hst, one_mul]
        _ = s * (u.1 - cx) + t * (v.1 - cx) := by ring
  preservesAxisAligned a b hab := by
    rcases hab with ⟨hx | hy, hne⟩
    · refine ⟨Or.inr (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
    · refine ⟨Or.inl (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega

/-- Motion `(x, y) ↦ (cx - y, cy + x)` (`90°` CCW rotation + shift). -/
@[expose] def gridRotCCW (cx cy : ℤ) : GridMotion where
  toPoint p := (cx - p.2, cy + p.1)
  invPoint p := (p.2 - cy, cx - p.1)
  toReal p := (cx - p.2, cy + p.1)
  invReal p := (p.2 - cy, cx - p.1)
  compat q := by simp [realPoint]
  compatInv q := by simp [realPoint]
  left_inv_pt q := by ext <;> dsimp <;> omega
  right_inv_pt q := by ext <;> dsimp <;> omega
  left_inv_real p := by ext <;> dsimp <;> ring
  right_inv_real p := by ext <;> dsimp <;> ring
  affine s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc (cx : ℝ) - (s * u.2 + t * v.2) = (s + t) * cx - (s * u.2 + t * v.2) := by
            rw [hst, one_mul]
        _ = s * (cx - u.2) + t * (cx - v.2) := by ring
    · calc (cy : ℝ) + (s * u.1 + t * v.1) = (s + t) * cy + (s * u.1 + t * v.1) := by
            rw [hst, one_mul]
        _ = s * (cy + u.1) + t * (cy + v.1) := by ring
  affineInv s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc s * u.2 + t * v.2 - (cy : ℝ) = s * u.2 + t * v.2 - (s + t) * cy := by
            rw [hst, one_mul]
        _ = s * (u.2 - cy) + t * (v.2 - cy) := by ring
    · calc (cx : ℝ) - (s * u.1 + t * v.1) = (s + t) * cx - (s * u.1 + t * v.1) := by
            rw [hst, one_mul]
        _ = s * (cx - u.1) + t * (cx - v.1) := by ring
  preservesAxisAligned a b hab := by
    rcases hab with ⟨hx | hy, hne⟩
    · refine ⟨Or.inr (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
    · refine ⟨Or.inl (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega

/-- Motion `(x, y) ↦ (y - cy, x - cx)` (transpose + shift). -/
@[expose] def gridTransposeShift (cx cy : ℤ) : GridMotion where
  toPoint p := (p.2 - cy, p.1 - cx)
  invPoint p := (p.2 + cx, p.1 + cy)
  toReal p := (p.2 - cy, p.1 - cx)
  invReal p := (p.2 + cx, p.1 + cy)
  compat q := by simp [realPoint]
  compatInv q := by simp [realPoint]
  left_inv_pt q := by ext <;> dsimp <;> omega
  right_inv_pt q := by ext <;> dsimp <;> omega
  left_inv_real p := by ext <;> dsimp <;> ring
  right_inv_real p := by ext <;> dsimp <;> ring
  affine s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc s * u.2 + t * v.2 - (cy : ℝ) = s * u.2 + t * v.2 - (s + t) * cy := by
            rw [hst, one_mul]
        _ = s * (u.2 - cy) + t * (v.2 - cy) := by ring
    · calc s * u.1 + t * v.1 - (cx : ℝ) = s * u.1 + t * v.1 - (s + t) * cx := by
            rw [hst, one_mul]
        _ = s * (u.1 - cx) + t * (v.1 - cx) := by ring
  affineInv s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc s * u.2 + t * v.2 + (cx : ℝ) = s * u.2 + t * v.2 + (s + t) * cx := by
            rw [hst, one_mul]
        _ = s * (u.2 + cx) + t * (v.2 + cx) := by ring
    · calc s * u.1 + t * v.1 + (cy : ℝ) = s * u.1 + t * v.1 + (s + t) * cy := by
            rw [hst, one_mul]
        _ = s * (u.1 + cy) + t * (v.1 + cy) := by ring
  preservesAxisAligned a b hab := by
    rcases hab with ⟨hx | hy, hne⟩
    · refine ⟨Or.inr (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
    · refine ⟨Or.inl (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega

/-- Motion `(x, y) ↦ (y - cy, cx - x)` (negated transpose + shift). -/
@[expose] def gridNegTransposeShift (cx cy : ℤ) : GridMotion where
  toPoint p := (p.2 - cy, cx - p.1)
  invPoint p := (cx - p.2, p.1 + cy)
  toReal p := (p.2 - cy, cx - p.1)
  invReal p := (cx - p.2, p.1 + cy)
  compat q := by simp [realPoint]
  compatInv q := by simp [realPoint]
  left_inv_pt q := by ext <;> dsimp <;> omega
  right_inv_pt q := by ext <;> dsimp <;> omega
  left_inv_real p := by ext <;> dsimp <;> ring
  right_inv_real p := by ext <;> dsimp <;> ring
  affine s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc s * u.2 + t * v.2 - (cy : ℝ) = s * u.2 + t * v.2 - (s + t) * cy := by
            rw [hst, one_mul]
        _ = s * (u.2 - cy) + t * (v.2 - cy) := by ring
    · calc (cx : ℝ) - (s * u.1 + t * v.1) = (s + t) * cx - (s * u.1 + t * v.1) := by
            rw [hst, one_mul]
        _ = s * (cx - u.1) + t * (cx - v.1) := by ring
  affineInv s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc (cx : ℝ) - (s * u.2 + t * v.2) = (s + t) * cx - (s * u.2 + t * v.2) := by
            rw [hst, one_mul]
        _ = s * (cx - u.2) + t * (cx - v.2) := by ring
    · calc s * u.1 + t * v.1 + (cy : ℝ) = s * u.1 + t * v.1 + (s + t) * cy := by
            rw [hst, one_mul]
        _ = s * (u.1 + cy) + t * (v.1 + cy) := by ring
  preservesAxisAligned a b hab := by
    rcases hab with ⟨hx | hy, hne⟩
    · refine ⟨Or.inr (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
    · refine ⟨Or.inl (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega

/-- Motion `(x, y) ↦ (cx - x, cy - y)` (`180°` rotation). -/
@[expose] def gridRot180 (cx cy : ℤ) : GridMotion where
  toPoint p := (cx - p.1, cy - p.2)
  invPoint p := (cx - p.1, cy - p.2)
  toReal p := (cx - p.1, cy - p.2)
  invReal p := (cx - p.1, cy - p.2)
  compat q := by simp [realPoint]
  compatInv q := by simp [realPoint]
  left_inv_pt q := by ext <;> dsimp <;> omega
  right_inv_pt q := by ext <;> dsimp <;> omega
  left_inv_real p := by ext <;> dsimp <;> ring
  right_inv_real p := by ext <;> dsimp <;> ring
  affine s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc (cx : ℝ) - (s * u.1 + t * v.1) = (s + t) * cx - (s * u.1 + t * v.1) := by
            rw [hst, one_mul]
        _ = s * (cx - u.1) + t * (cx - v.1) := by ring
    · calc (cy : ℝ) - (s * u.2 + t * v.2) = (s + t) * cy - (s * u.2 + t * v.2) := by
            rw [hst, one_mul]
        _ = s * (cy - u.2) + t * (cy - v.2) := by ring
  affineInv s t u v hst := by
    ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    · calc (cx : ℝ) - (s * u.1 + t * v.1) = (s + t) * cx - (s * u.1 + t * v.1) := by
            rw [hst, one_mul]
        _ = s * (cx - u.1) + t * (cx - v.1) := by ring
    · calc (cy : ℝ) - (s * u.2 + t * v.2) = (s + t) * cy - (s * u.2 + t * v.2) := by
            rw [hst, one_mul]
        _ = s * (cy - u.2) + t * (cy - v.2) := by ring
  preservesAxisAligned a b hab := by
    rcases hab with ⟨hx | hy, hne⟩
    · refine ⟨Or.inl (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
    · refine ⟨Or.inr (by dsimp; omega), fun h => hne ?_⟩
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
      simp only [Prod.mk.injEq] at h ⊢; omega

/-- Point map of `gridTranslate`. -/
@[simp] theorem gridTranslate_toPoint (dx dy : ℤ) (p : Point) :
    (gridTranslate dx dy).toPoint p = (p.1 + dx, p.2 + dy) := rfl

/-- Inverse point map of `gridTranslate`. -/
@[simp] theorem gridTranslate_invPoint (dx dy : ℤ) (p : Point) :
    (gridTranslate dx dy).invPoint p = (p.1 - dx, p.2 - dy) := rfl

/-- Real map of `gridTranslate`. -/
@[simp] theorem gridTranslate_toReal (dx dy : ℤ) (p : ℝ × ℝ) :
    (gridTranslate dx dy).toReal p = (p.1 + dx, p.2 + dy) := rfl

/-- Inverse real map of `gridTranslate`. -/
@[simp] theorem gridTranslate_invReal (dx dy : ℤ) (p : ℝ × ℝ) :
    (gridTranslate dx dy).invReal p = (p.1 - dx, p.2 - dy) := rfl

/-- Point map of `gridRotCW`. -/
@[simp] theorem gridRotCW_toPoint (cx cy : ℤ) (p : Point) :
    (gridRotCW cx cy).toPoint p = (cx + p.2, cy - p.1) := rfl

/-- Inverse point map of `gridRotCW`. -/
@[simp] theorem gridRotCW_invPoint (cx cy : ℤ) (p : Point) :
    (gridRotCW cx cy).invPoint p = (cy - p.2, p.1 - cx) := rfl

/-- Real map of `gridRotCW`. -/
@[simp] theorem gridRotCW_toReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridRotCW cx cy).toReal p = (cx + p.2, cy - p.1) := rfl

/-- Inverse real map of `gridRotCW`. -/
@[simp] theorem gridRotCW_invReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridRotCW cx cy).invReal p = (cy - p.2, p.1 - cx) := rfl

/-- Point map of `gridRotCCW`. -/
@[simp] theorem gridRotCCW_toPoint (cx cy : ℤ) (p : Point) :
    (gridRotCCW cx cy).toPoint p = (cx - p.2, cy + p.1) := rfl

/-- Inverse point map of `gridRotCCW`. -/
@[simp] theorem gridRotCCW_invPoint (cx cy : ℤ) (p : Point) :
    (gridRotCCW cx cy).invPoint p = (p.2 - cy, cx - p.1) := rfl

/-- Real map of `gridRotCCW`. -/
@[simp] theorem gridRotCCW_toReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridRotCCW cx cy).toReal p = (cx - p.2, cy + p.1) := rfl

/-- Inverse real map of `gridRotCCW`. -/
@[simp] theorem gridRotCCW_invReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridRotCCW cx cy).invReal p = (p.2 - cy, cx - p.1) := rfl

/-- Point map of `gridTransposeShift`. -/
@[simp] theorem gridTransposeShift_toPoint (cx cy : ℤ) (p : Point) :
    (gridTransposeShift cx cy).toPoint p = (p.2 - cy, p.1 - cx) := rfl

/-- Inverse point map of `gridTransposeShift`. -/
@[simp] theorem gridTransposeShift_invPoint (cx cy : ℤ) (p : Point) :
    (gridTransposeShift cx cy).invPoint p = (p.2 + cx, p.1 + cy) := rfl

/-- Real map of `gridTransposeShift`. -/
@[simp] theorem gridTransposeShift_toReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridTransposeShift cx cy).toReal p = (p.2 - cy, p.1 - cx) := rfl

/-- Inverse real map of `gridTransposeShift`. -/
@[simp] theorem gridTransposeShift_invReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridTransposeShift cx cy).invReal p = (p.2 + cx, p.1 + cy) := rfl

/-- Point map of `gridNegTransposeShift`. -/
@[simp] theorem gridNegTransposeShift_toPoint (cx cy : ℤ) (p : Point) :
    (gridNegTransposeShift cx cy).toPoint p = (p.2 - cy, cx - p.1) := rfl

/-- Inverse point map of `gridNegTransposeShift`. -/
@[simp] theorem gridNegTransposeShift_invPoint (cx cy : ℤ) (p : Point) :
    (gridNegTransposeShift cx cy).invPoint p = (cx - p.2, p.1 + cy) := rfl

/-- Real map of `gridNegTransposeShift`. -/
@[simp] theorem gridNegTransposeShift_toReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridNegTransposeShift cx cy).toReal p = (p.2 - cy, cx - p.1) := rfl

/-- Inverse real map of `gridNegTransposeShift`. -/
@[simp] theorem gridNegTransposeShift_invReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridNegTransposeShift cx cy).invReal p = (cx - p.2, p.1 + cy) := rfl

/-- Point map of `gridRot180`. -/
@[simp] theorem gridRot180_toPoint (cx cy : ℤ) (p : Point) :
    (gridRot180 cx cy).toPoint p = (cx - p.1, cy - p.2) := rfl

/-- Inverse point map of `gridRot180`. -/
@[simp] theorem gridRot180_invPoint (cx cy : ℤ) (p : Point) :
    (gridRot180 cx cy).invPoint p = (cx - p.1, cy - p.2) := rfl

/-- Real map of `gridRot180`. -/
@[simp] theorem gridRot180_toReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridRot180 cx cy).toReal p = (cx - p.1, cy - p.2) := rfl

/-- Inverse real map of `gridRot180`. -/
@[simp] theorem gridRot180_invReal (cx cy : ℤ) (p : ℝ × ℝ) :
    (gridRot180 cx cy).invReal p = (cx - p.1, cy - p.2) := rfl

/-- Subtree bounding box under translation. -/
theorem inSubtreeBBox_translate {l : ℕ} (pos : TernaryNode l → Point)
    (dx dy : ℤ) (a : TernaryNode l) (q : Point) :
    InSubtreeBBox (fun v => ((pos v).1 + dx, (pos v).2 + dy)) a q ↔
      InSubtreeBBox pos a (q.1 - dx, q.2 - dy) := by
  simp only [inSubtreeBBox_iff]
  refine and_congr (exists_congr fun _ => and_congr_right fun _ => by omega)
    (and_congr (exists_congr fun _ => and_congr_right fun _ => by omega)
      (and_congr (exists_congr fun _ => and_congr_right fun _ => by omega)
        (exists_congr fun _ => and_congr_right fun _ => by omega)))

/-- Subtree bounding box under `90°` CW rotation + shift. -/
theorem inSubtreeBBox_rotCW {l : ℕ} (pos : TernaryNode l → Point)
    (cx cy : ℤ) (a : TernaryNode l) (q : Point) :
    InSubtreeBBox (fun v => (cx + (pos v).2, cy - (pos v).1)) a q ↔
      InSubtreeBBox pos a (cy - q.2, q.1 - cx) := by
  simp only [inSubtreeBBox_iff]
  constructor
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₄, hu₄, by omega⟩, ⟨u₃, hu₃, by omega⟩, ⟨u₁, hu₁, by omega⟩, ⟨u₂, hu₂, by omega⟩⟩
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₃, hu₃, by omega⟩, ⟨u₄, hu₄, by omega⟩, ⟨u₂, hu₂, by omega⟩, ⟨u₁, hu₁, by omega⟩⟩

/-- Subtree bounding box under `90°` CCW rotation + shift. -/
theorem inSubtreeBBox_rotCCW {l : ℕ} (pos : TernaryNode l → Point)
    (cx cy : ℤ) (a : TernaryNode l) (q : Point) :
    InSubtreeBBox (fun v => (cx - (pos v).2, cy + (pos v).1)) a q ↔
      InSubtreeBBox pos a (q.2 - cy, cx - q.1) := by
  simp only [inSubtreeBBox_iff]
  constructor
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₃, hu₃, by omega⟩, ⟨u₄, hu₄, by omega⟩, ⟨u₂, hu₂, by omega⟩, ⟨u₁, hu₁, by omega⟩⟩
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₄, hu₄, by omega⟩, ⟨u₃, hu₃, by omega⟩, ⟨u₁, hu₁, by omega⟩, ⟨u₂, hu₂, by omega⟩⟩

/-- Subtree bounding box under transpose + shift. -/
theorem inSubtreeBBox_transposeShift {l : ℕ} (pos : TernaryNode l → Point)
    (cx cy : ℤ) (a : TernaryNode l) (q : Point) :
    InSubtreeBBox (fun v => ((pos v).2 - cy, (pos v).1 - cx)) a q ↔
      InSubtreeBBox pos a (q.2 + cx, q.1 + cy) := by
  simp only [inSubtreeBBox_iff]
  constructor
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₃, hu₃, by omega⟩, ⟨u₄, hu₄, by omega⟩, ⟨u₁, hu₁, by omega⟩, ⟨u₂, hu₂, by omega⟩⟩
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₃, hu₃, by omega⟩, ⟨u₄, hu₄, by omega⟩, ⟨u₁, hu₁, by omega⟩, ⟨u₂, hu₂, by omega⟩⟩

/-- Subtree bounding box under negated transpose + shift. -/
theorem inSubtreeBBox_negTransposeShift {l : ℕ} (pos : TernaryNode l → Point)
    (cx cy : ℤ) (a : TernaryNode l) (q : Point) :
    InSubtreeBBox (fun v => ((pos v).2 - cy, cx - (pos v).1)) a q ↔
      InSubtreeBBox pos a (cx - q.2, q.1 + cy) := by
  simp only [inSubtreeBBox_iff]
  constructor
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₄, hu₄, by omega⟩, ⟨u₃, hu₃, by omega⟩, ⟨u₁, hu₁, by omega⟩, ⟨u₂, hu₂, by omega⟩⟩
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₃, hu₃, by omega⟩, ⟨u₄, hu₄, by omega⟩, ⟨u₂, hu₂, by omega⟩, ⟨u₁, hu₁, by omega⟩⟩

/-- Subtree bounding box under `180°` rotation. -/
theorem inSubtreeBBox_rot180 {l : ℕ} (pos : TernaryNode l → Point)
    (cx cy : ℤ) (a : TernaryNode l) (q : Point) :
    InSubtreeBBox (fun v => (cx - (pos v).1, cy - (pos v).2)) a q ↔
      InSubtreeBBox pos a (cx - q.1, cy - q.2) := by
  simp only [inSubtreeBBox_iff]
  constructor
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₂, hu₂, by omega⟩, ⟨u₁, hu₁, by omega⟩, ⟨u₄, hu₄, by omega⟩, ⟨u₃, hu₃, by omega⟩⟩
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact ⟨⟨u₂, hu₂, by omega⟩, ⟨u₁, hu₁, by omega⟩, ⟨u₄, hu₄, by omega⟩, ⟨u₃, hu₃, by omega⟩⟩

/-- Monotonicity of `TreeFits` (`main.tex:235`): increasing odd width and height preserves
embeddability. -/
theorem treeFits_mono {l w h w' h' : ℕ} (hfit : TreeFits l w h)
    (hw' : Odd w') (hw : w ≤ w') (hh : h ≤ h') : TreeFits l w' h' := by
  rcases (treeFits_iff l w h).1 hfit with ⟨l', rfl, hw0, hh0, D, hsep, hmid, hray⟩
  rcases (rootOnMiddleLine_iff D).1 hmid with ⟨⟨k, hk⟩, hmidEq⟩
  rcases (hasEmptyTopRay_iff D).1 hray with ⟨hray1, hray2⟩
  rcases hw' with ⟨k', hk'⟩
  let dx : ℤ := (k' : ℤ) - (k : ℤ)
  let M := gridTranslate dx 0
  have hpos_eq : ∀ v, M.toPoint (D.pos v) = ((D.pos v).1 + dx, (D.pos v).2) := fun v => by
    simp [M, gridTranslate]
  let D' : StraightLineOrthogonalDrawing (l' + 1) w' h' :=
    { pos := fun v => M.toPoint (D.pos v)
      inGrid := fun v => by
        have hg := D.inGrid v
        rw [hpos_eq v]; dsimp [dx]; omega
      injective := M.injective.comp D.injective
      edgeAxisAligned := fun u v hadj => M.preservesAxisAligned _ _ (D.edgeAxisAligned u v hadj)
      edgeAvoidsVertex := fun u v x hadj hx =>
        D.edgeAvoidsVertex u v x hadj (M.realPoint_mem_segment_iff.1 hx)
      edgeContacts := fun u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂ => by
        obtain ⟨x, hx₁, hx₂, hpx⟩ := D.edgeContacts u₁ v₁ u₂ v₂ h₁ h₂ hne (M.invReal p)
          (M.mem_segment_iff.1 hp₁) (M.mem_segment_iff.1 hp₂)
        refine ⟨x, hx₁, hx₂, ?_⟩
        calc p = M.toReal (M.invReal p) := (M.right_inv_real p).symm
          _ = M.toReal (realPoint (D.pos x)) := by rw [hpx]
          _ = realPoint (M.toPoint (D.pos x)) := M.compat _ }
  refine (treeFits_succ_iff l' w' h').2 ⟨by omega, by omega, D', ?_, ?_, ?_⟩
  · rw [hasSubtreeSeparation_iff]
    intro a b hdisj q ⟨ha, hb⟩
    have ha' := (inSubtreeBBox_translate D.pos dx 0 a q).1 (by simpa [D', hpos_eq] using ha)
    have hb' := (inSubtreeBBox_translate D.pos dx 0 b q).1 (by simpa [D', hpos_eq] using hb)
    exact (hasSubtreeSeparation_iff D).1 hsep a b hdisj (q.1 - dx, q.2 - 0) ⟨ha', hb'⟩
  · rw [rootOnMiddleLine_iff]
    refine ⟨⟨k', hk'⟩, ?_⟩
    change 2 * (M.toPoint (D.pos .root)).1 + 1 = (w' : ℤ)
    rw [hpos_eq]; dsimp [dx]; omega
  · rw [hasEmptyTopRay_iff]
    constructor
    · intro v hv h
      apply hray1 v hv
      change (M.toPoint (D.pos v)).1 = (M.toPoint (D.pos .root)).1 ∧
        (M.toPoint (D.pos .root)).2 < (M.toPoint (D.pos v)).2 at h
      rw [hpos_eq, hpos_eq] at h
      dsimp at h
      omega
    · intro u v hadj p hp hpx
      have hpinv := M.mem_segment_iff.1 hp
      have hpx' : (M.invReal p).1 = ((D.pos .root).1 : ℝ) := by
        change p.1 = ((M.toPoint (D.pos .root)).1 : ℝ) at hpx
        rw [hpos_eq] at hpx
        dsimp [M, gridTranslate] at hpx ⊢
        push_cast at hpx
        linarith
      have hy := hray2 u v hadj (M.invReal p) hpinv hpx'
      change p.2 ≤ ((M.toPoint (D.pos .root)).2 : ℝ)
      rw [hpos_eq]
      dsimp [M, gridTranslate] at hy ⊢
      push_cast at hy
      linarith

end Papers.arxiv_2506_09269

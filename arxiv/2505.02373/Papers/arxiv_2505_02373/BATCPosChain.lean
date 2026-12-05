module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2505_02373.AmortizedDeque
public import Papers.arxiv_2505_02373.BATCBasic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Slope Envelope Deque Chain for Bijective Altitude Terrain Cover

This file builds the amortized $O(1)$-per-edge positive-slope envelope deque machinery used by
Section 4.1 of Kang–Kim–Ahn (`arXiv:2505.02373`, `main.tex:1019-1088`), supporting **Lemma 19**
and **Theorem 4** in `BATCGuards.lean`.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.edgeAffineLine`, `constLine`, `lineInterX`: affine line
  representations and intersection $x$-coordinates.
- `Papers.arxiv_2505_02373.Terrain.posEnv`: the positive-slope half-plane upper envelope
  $F^+_{i, \ell}(x) = \max\bigl(y(T), \max_{i \le e < \ell,\, m_e > 0} \overline{e}(x)\bigr)$.
- `Papers.arxiv_2505_02373.Terrain.PosChainInv`: deque invariant maintaining the convex upper
  envelope of positive-slope edges to the right of the current lowest vertex $w(i, \ell)$.
- `Papers.arxiv_2505_02373.Terrain.batcAdvanceOneEdgeM`: amortized $O(1)$ one-edge update
  advancing `(w(i, ℓ), d)` across edge `e_ℓ`.

## Main results

- `Papers.arxiv_2505_02373.Terrain.edgeLine_le_of_max_slope`: slope-maximizer dominance on
  positive-slope terrain subchains.
- `Papers.arxiv_2505_02373.Terrain.batcAdvanceOneEdgeM_pot`, `batcAdvanceOneEdgeM_spec`:
  amortized $O(1)$ potential bound (`≤ d.pot + 36`) and exact `IsSubchainLowestVert` / `PosChainInv`
  preservation.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Edge affine lines, intersection $x$-coordinate, and positive-slope envelope -/

/-- Affine line $x \mapsto m_e x + (y(v_e) - m_e x(v_e))$ of terrain edge `e`. -/
noncomputable def edgeAffineLine (e : Fin T.numEdges) : AffineLine :=
  ⟨T.edgeSlope e, (T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1⟩

/-- Evaluating `edgeAffineLine e` at `x` equals `T.edgeLine e x`. -/
theorem edgeAffineLine_eval (e : Fin T.numEdges) (x : ℝ) :
    (T.edgeAffineLine e).eval x = T.edgeLine e x := by
  unfold edgeAffineLine; rw [AffineLine.eval_eq, T.edgeLine_eq]; ring

/-- Slope of `edgeAffineLine e` is `T.edgeSlope e`. -/
theorem edgeAffineLine_a (e : Fin T.numEdges) : (T.edgeAffineLine e).a = T.edgeSlope e := by rfl

/-- Constant horizontal line $x \mapsto y$. -/
def constLine (y : ℝ) : AffineLine := ⟨0, y⟩

/-- Evaluating `constLine y` gives `y`. -/
theorem constLine_eval (y x : ℝ) : (constLine y).eval x = y := by
  unfold constLine; rw [AffineLine.eval_eq]; ring

/-- Slope of `constLine y` is `0`. -/
theorem constLine_a (y : ℝ) : (constLine y).a = 0 := by rfl

/-- Intersection $x$-coordinate of two lines `ℓ₁, ℓ₂` with `ℓ₁.a < ℓ₂.a`. -/
noncomputable def lineInterX (ℓ₁ ℓ₂ : AffineLine) : ℝ :=
  AffineLine.interH ℓ₂ ℓ₁

/-- If `ℓ₁.a < ℓ₂.a`, then `ℓ₂.eval x ≤ ℓ₁.eval x ↔ x ≤ lineInterX ℓ₁ ℓ₂`. -/
theorem lineInterX_ge_iff {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₁.a < ℓ₂.a) (x : ℝ) :
    ℓ₂.eval x ≤ ℓ₁.eval x ↔ x ≤ lineInterX ℓ₁ ℓ₂ :=
  AffineLine.eval_le_iff_le_interH ha x

/-- If `ℓ₁.a < ℓ₂.a`, then `ℓ₁.eval x ≤ ℓ₂.eval x ↔ lineInterX ℓ₁ ℓ₂ ≤ x`. -/
theorem lineInterX_le_iff {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₁.a < ℓ₂.a) (x : ℝ) :
    ℓ₁.eval x ≤ ℓ₂.eval x ↔ lineInterX ℓ₁ ℓ₂ ≤ x :=
  AffineLine.eval_ge_iff_interH_le ha x

/-- Two lines with `ℓ₁.a < ℓ₂.a` agree at `lineInterX ℓ₁ ℓ₂`. -/
theorem eval_lineInterX {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₁.a < ℓ₂.a) :
    ℓ₁.eval (lineInterX ℓ₁ ℓ₂) = ℓ₂.eval (lineInterX ℓ₁ ℓ₂) :=
  (AffineLine.eval_interH ha).symm

/-- Strict comparison at `lineInterX`: `ℓ₁.eval x < ℓ₂.eval x ↔ lineInterX ℓ₁ ℓ₂ < x`. -/
theorem lineInterX_lt_iff {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₁.a < ℓ₂.a) (x : ℝ) :
    ℓ₁.eval x < ℓ₂.eval x ↔ lineInterX ℓ₁ ℓ₂ < x := by
  rw [← not_le, ← not_le, lineInterX_ge_iff ha]

/-- Strict comparison at `lineInterX`: `ℓ₂.eval x < ℓ₁.eval x ↔ x < lineInterX ℓ₁ ℓ₂`. -/
theorem lineInterX_gt_iff {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₁.a < ℓ₂.a) (x : ℝ) :
    ℓ₂.eval x < ℓ₁.eval x ↔ x < lineInterX ℓ₁ ℓ₂ := by
  rw [← not_le, ← not_le, lineInterX_le_iff ha]

/-- Upper envelope $F^+_{i, \ell}(x) = \max\bigl(y(T), \max_{i \le e < \ell,\, m_e > 0}
\overline{e}(x)\bigr)$ of the positive-slope half-planes and the floor $y = y(T)$. -/
noncomputable def posEnv (i ℓ : ℕ) (x : ℝ) : ℝ :=
  let _ := Classical.decPred fun e : Fin T.numEdges => i ≤ e.val ∧ e.val < ℓ ∧ 0 < T.edgeSlope e
  let S := (Finset.univ.filter fun e : Fin T.numEdges =>
    i ≤ e.val ∧ e.val < ℓ ∧ 0 < T.edgeSlope e).image (fun e => T.edgeLine e x)
  (insert T.maxY S).max' (Finset.insert_nonempty _ _)

/-- Exact characterization of `T.posEnv i ℓ x ≤ y`. -/
theorem posEnv_le_iff (i ℓ : ℕ) (x y : ℝ) :
    T.posEnv i ℓ x ≤ y ↔
      T.maxY ≤ y ∧ ∀ e : Fin T.numEdges, i ≤ e.val → e.val < ℓ → 0 < T.edgeSlope e →
        T.edgeLine e x ≤ y := by
  classical
  unfold posEnv
  rw [Finset.max'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h T.maxY (Or.inl rfl), fun e h1 h2 h3 => h _ (Or.inr ⟨e, ⟨h1, h2, h3⟩, rfl⟩)⟩
  · rintro ⟨hmax, hall⟩ z (rfl | ⟨e, ⟨h1, h2, h3⟩, rfl⟩)
    · exact hmax
    · exact hall e h1 h2 h3

/-- `T.maxY ≤ T.posEnv i ℓ x`. -/
theorem maxY_le_posEnv (i ℓ : ℕ) (x : ℝ) : T.maxY ≤ T.posEnv i ℓ x :=
  ((T.posEnv_le_iff i ℓ x _).mp le_rfl).1

/-- Every positive-slope edge `e` in `[i, ℓ)` satisfies `T.edgeLine e x ≤ T.posEnv i ℓ x`. -/
theorem edgeLine_le_posEnv {i ℓ : ℕ} {e : Fin T.numEdges} (h1 : i ≤ e.val) (h2 : e.val < ℓ)
    (h3 : 0 < T.edgeSlope e) (x : ℝ) : T.edgeLine e x ≤ T.posEnv i ℓ x :=
  ((T.posEnv_le_iff i ℓ x _).mp le_rfl).2 e h1 h2 h3

/-- `posEnv i ℓ` is monotone nondecreasing in `x`. -/
theorem posEnv_mono_x (i ℓ : ℕ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    T.posEnv i ℓ x₁ ≤ T.posEnv i ℓ x₂ := by
  rw [T.posEnv_le_iff]
  refine ⟨T.maxY_le_posEnv i ℓ x₂, fun e h1 h2 h3 => ?_⟩
  have hle : T.edgeLine e x₁ ≤ T.edgeLine e x₂ := by
    rw [T.edgeLine_eq, T.edgeLine_eq]; nlinarith
  exact hle.trans (T.edgeLine_le_posEnv h1 h2 h3 x₂)

/-- `posEnv i i x = T.maxY`. -/
theorem posEnv_self (i : ℕ) (x : ℝ) : T.posEnv i i x = T.maxY :=
  le_antisymm ((T.posEnv_le_iff i i x T.maxY).mpr ⟨le_rfl, fun _ h1 h2 _ => by omega⟩)
    (T.maxY_le_posEnv i i x)

/-- `posEnv` step equation when advancing from `ℓ` to `ℓ + 1`. -/
theorem posEnv_succ {i ℓ : ℕ} (hiℓ : i ≤ ℓ) (hℓ : ℓ < T.numEdges) (x : ℝ) :
    T.posEnv i (ℓ + 1) x =
      if 0 < T.edgeSlope ⟨ℓ, hℓ⟩ then max (T.posEnv i ℓ x) (T.edgeLine ⟨ℓ, hℓ⟩ x)
      else T.posEnv i ℓ x := by
  split_ifs with hpos
  · apply le_antisymm
    · rw [T.posEnv_le_iff]
      refine ⟨(T.maxY_le_posEnv i ℓ x).trans (le_max_left _ _), fun e h1 h2 h3 => ?_⟩
      rcases (Nat.lt_succ_iff.mp h2).eq_or_lt with heq | hlt
      · have : e = ⟨ℓ, hℓ⟩ := Fin.ext heq; rw [this]; exact le_max_right _ _
      · exact (T.edgeLine_le_posEnv h1 hlt h3 x).trans (le_max_left _ _)
    · exact max_le
        ((T.posEnv_le_iff i ℓ x _).mpr ⟨T.maxY_le_posEnv i (ℓ + 1) x, fun e h1 h2 h3 =>
          T.edgeLine_le_posEnv h1 (h2.trans (Nat.lt_succ_self ℓ)) h3 x⟩)
        (T.edgeLine_le_posEnv hiℓ (Nat.lt_succ_self ℓ) hpos x)
  · apply le_antisymm
    · rw [T.posEnv_le_iff]
      refine ⟨T.maxY_le_posEnv i ℓ x, fun e h1 h2 h3 => ?_⟩
      rcases (Nat.lt_succ_iff.mp h2).eq_or_lt with heq | hlt
      · have : e = ⟨ℓ, hℓ⟩ := Fin.ext heq; rw [this] at h3; exact (hpos h3).elim
      · exact T.edgeLine_le_posEnv h1 hlt h3 x
    · exact (T.posEnv_le_iff i ℓ x _).mpr ⟨T.maxY_le_posEnv i (ℓ + 1) x, fun e h1 h2 h3 =>
        T.edgeLine_le_posEnv h1 (h2.trans (Nat.lt_succ_self ℓ)) h3 x⟩

/-- Characterization of `posHalfPlanes` on `{y ≥ T.maxY}` via `posEnv`. -/
theorem posEnv_le_iff_mem_posHalfPlanes {i ℓ : ℕ} {x h : ℝ} :
    T.posEnv i ℓ x ≤ h ↔ T.maxY ≤ h ∧ (x, h) ∈ T.posHalfPlanes i ℓ := by
  rw [T.posEnv_le_iff, T.mem_posHalfPlanes_iff]
  simp only [T.mem_edgeUpperHalfPlane_iff]

/-- Telescoping slope dominance: if `e₀` maximizes edge slope over `[e₀, e]`, then
`T.edgeLine e x ≤ T.edgeLine e₀ x` for every `x ≥ (T.leftVert e).1`. -/
theorem edgeLine_le_of_max_slope {e₀ e : Fin T.numEdges} (hle : e₀.val ≤ e.val)
    (hmax : ∀ r : Fin T.numEdges, e₀.val ≤ r.val → r.val ≤ e.val → T.edgeSlope r ≤ T.edgeSlope e₀)
    {x : ℝ} (hx : (T.leftVert e).1 ≤ x) :
    T.edgeLine e x ≤ T.edgeLine e₀ x := by
  have hvert : ∀ (d k : ℕ) (hk : k < T.n), k - e₀.val = d → e₀.val ≤ k → k ≤ e.val →
      (T.verts ⟨k, hk⟩).2 ≤ T.edgeLine e₀ (T.verts ⟨k, hk⟩).1 := by
    intro d
    induction d with
    | zero =>
      intro k hk hd h1 _
      have heq : k = e₀.val := by omega
      have hv : T.verts ⟨k, hk⟩ = T.leftVert e₀ := by
        rw [T.leftVert_eq]; congr 1; exact Fin.ext heq
      rw [hv, T.edgeLine_left]
    | succ d ih =>
      intro k hk hd h1 h2
      have hk_prev : e₀.val ≤ k - 1 := by omega
      have hprev := ih (k - 1) (by omega) (by omega) hk_prev (by omega)
      set r : Fin T.numEdges := ⟨k - 1, by change k - 1 < T.n - 1; omega⟩
      have hrL : T.leftVert r = T.verts ⟨k - 1, by omega⟩ := by rw [T.leftVert_eq]; rfl
      have hrR : T.rightVert r = T.verts ⟨k, hk⟩ := by
        rw [T.rightVert_eq]; congr 1; exact Fin.ext (by change k - 1 + 1 = k; omega)
      have hsl : T.edgeSlope r ≤ T.edgeSlope e₀ := hmax r hk_prev (by change k - 1 ≤ e.val; omega)
      have hdx : 0 < (T.rightVert r).1 - (T.leftVert r).1 := T.edgeDx_pos r
      have hstep : (T.rightVert r).2 - (T.leftVert r).2 =
          T.edgeSlope r * ((T.rightVert r).1 - (T.leftVert r).1) := by
        rw [T.edgeSlope_eq]; field_simp [hdx.ne']
      have hline_diff : T.edgeLine e₀ (T.rightVert r).1 - T.edgeLine e₀ (T.leftVert r).1 =
          T.edgeSlope e₀ * ((T.rightVert r).1 - (T.leftVert r).1) := by
        rw [T.edgeLine_eq, T.edgeLine_eq]; ring
      rw [← hrL] at hprev; rw [← hrR]
      nlinarith
  have hL : (T.leftVert e).2 ≤ T.edgeLine e₀ (T.leftVert e).1 := by
    rw [T.leftVert_eq]; exact hvert (e.val - e₀.val) e.val (T.leftIdx e).isLt rfl hle le_rfl
  have hsl := hmax e hle le_rfl
  have hline_diff : T.edgeLine e₀ x - T.edgeLine e₀ (T.leftVert e).1 =
      T.edgeSlope e₀ * (x - (T.leftVert e).1) := by
    rw [T.edgeLine_eq, T.edgeLine_eq]; ring
  rw [T.edgeLine_eq]
  nlinarith

/-! ### Active positive-envelope chain invariant and algebraic helpers -/

/-- Structural invariant of the active upper-envelope list `L` representing `T.posEnv i ℓ` on
`[x0, ∞)`: non-empty, strictly increasing non-negative slopes, strictly increasing breakpoints
above `x0`, exact representation `max_{f ∈ L} f.eval x = T.posEnv i ℓ x` on `[x0, ∞)`, and
rightmost slope dominating every edge in `[i, ℓ)`. -/
def PosChainInv (i ℓ : ℕ) (x0 : ℝ) (L : List AffineLine) : Prop :=
  L ≠ [] ∧
  L.Pairwise (fun a b => a.a < b.a) ∧
  (∀ f ∈ L, f = constLine T.maxY ∨
    ∃ e : Fin T.numEdges, i ≤ e.val ∧ e.val < ℓ ∧ 0 < T.edgeSlope e ∧ f = T.edgeAffineLine e) ∧
  (∀ a b rest, L = a :: b :: rest → x0 < lineInterX a b) ∧
  (∀ l₁ a b c l₂, L = l₁ ++ a :: b :: c :: l₂ → lineInterX a b < lineInterX b c) ∧
  (∀ x, x0 ≤ x → ∃ f ∈ L, f.eval x = T.posEnv i ℓ x) ∧
  (∀ e : Fin T.numEdges, i ≤ e.val → e.val < ℓ →
    ∀ hne : L ≠ [], T.edgeSlope e ≤ (L.getLast hne).a)

/-- Every line in a valid chain has `0 ≤ f.a` and `f.eval x ≤ T.posEnv i ℓ x` for all `x`. -/
private lemma posChain_mem_bounds {i ℓ : ℕ} {x0 : ℝ} {L : List AffineLine}
    (hinv : T.PosChainInv i ℓ x0 L) {f : AffineLine} (hf : f ∈ L) :
    0 ≤ f.a ∧ ∀ x, f.eval x ≤ T.posEnv i ℓ x := by
  rcases hinv.2.2.1 f hf with rfl | ⟨e, h1, h2, h3, rfl⟩
  · exact ⟨le_rfl, fun x => by rw [constLine_eval]; exact T.maxY_le_posEnv i ℓ x⟩
  · exact ⟨h3.le, fun x => by rw [T.edgeAffineLine_eval]; exact T.edgeLine_le_posEnv h1 h2 h3 x⟩

/-- In a chain with strictly increasing slopes and breakpoints, the head dominates every element
for `x ≤ lineInterX a b`. -/
private lemma posChain_head_max_of_le_inter {L : List AffineLine}
    (hpw : L.Pairwise (fun a b => a.a < b.a))
    (hbp : ∀ l₁ a b c l₂, L = l₁ ++ a :: b :: c :: l₂ → lineInterX a b < lineInterX b c) :
    ∀ {a b : AffineLine} {rest : List AffineLine}, L = a :: b :: rest →
      ∀ {x : ℝ}, x ≤ lineInterX a b → ∀ f ∈ a :: b :: rest, f.eval x ≤ a.eval x := by
  intro a b rest hL
  induction rest generalizing a b L with
  | nil =>
    intro x hx f hf
    have hab : a.a < b.a := (List.pairwise_cons.mp (hL ▸ hpw)).1 b List.mem_cons_self
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact le_rfl
    · rw [List.mem_singleton.mp hf']; exact (lineInterX_ge_iff hab x).mpr hx
  | cons c tl ih =>
    intro x hx f hf
    have hpw_tl : (b :: c :: tl).Pairwise (fun u v => u.a < v.a) :=
      (List.pairwise_cons.mp (hL ▸ hpw)).2
    have hbp_tl : ∀ l₁ u v w l₂, b :: c :: tl = l₁ ++ u :: v :: w :: l₂ →
        lineInterX u v < lineInterX v w := fun l₁ u v w l₂ heq =>
      hbp (a :: l₁) u v w l₂ (by rw [hL, heq]; rfl)
    have hab : a.a < b.a := (List.pairwise_cons.mp (hL ▸ hpw)).1 b List.mem_cons_self
    have hbc_lt : lineInterX a b < lineInterX b c := hbp [] a b c tl hL
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact le_rfl
    · exact (ih hpw_tl hbp_tl rfl (hx.trans hbc_lt.le) f hf').trans
        ((lineInterX_ge_iff hab x).mpr hx)

/-- Head of a valid chain evaluates to `T.posEnv i ℓ x` for every `x ≥ x0` up to the first
breakpoint (or all `x ≥ x0` if `L` is a singleton). -/
private lemma posChain_head_eval {i ℓ : ℕ} {x0 : ℝ} {L : List AffineLine}
    (hinv : T.PosChainInv i ℓ x0 L) {a : AffineLine} {rest : List AffineLine} (hL : L = a :: rest)
    {x : ℝ} (hx0 : x0 ≤ x)
    (hx1 : match rest with | [] => True | b :: _ => x ≤ lineInterX a b) :
    a.eval x = T.posEnv i ℓ x := by
  apply le_antisymm ((T.posChain_mem_bounds hinv (hL ▸ List.mem_cons_self)).2 x)
  obtain ⟨f, hf, hfeq⟩ := hinv.2.2.2.2.2.1 x hx0
  rw [← hfeq]
  cases rest with
  | nil => rw [hL] at hf; rw [List.mem_singleton.mp hf]
  | cons b tl =>
    exact posChain_head_max_of_le_inter hinv.2.1 hinv.2.2.2.2.1 hL hx1 f (hL ▸ hf)

/-- Algebraic 3-line dominance: if `a.a < b.a < c.a` and `lineInterX b c ≤ lineInterX a b`, then
for every `x`, `b.eval x ≤ max (a.eval x) (c.eval x)`. -/
private lemma middle_line_dominated {a b c : AffineLine} (hab : a.a < b.a) (hbc : b.a < c.a)
    (hbp : lineInterX b c ≤ lineInterX a b) (x : ℝ) :
    b.eval x ≤ max (a.eval x) (c.eval x) := by
  rcases le_or_gt x (lineInterX a b) with hle | hgt
  · exact ((lineInterX_ge_iff hab x).mpr hle).trans (le_max_left _ _)
  · exact ((lineInterX_le_iff hbc x).mpr (hbp.trans hgt.le)).trans (le_max_right _ _)

/-- Algebraic 3-line strict breakpoint ordering: if `a.a < b.a < c.a` and
`lineInterX a b < lineInterX b c`, then `lineInterX a b < lineInterX a c < lineInterX b c`. -/
private lemma lineInterX_trans_lt {a b c : AffineLine} (hab : a.a < b.a) (hbc : b.a < c.a)
    (hbp : lineInterX a b < lineInterX b c) :
    lineInterX a b < lineInterX a c ∧ lineInterX a c < lineInterX b c := by
  have hac : a.a < c.a := hab.trans hbc
  have h1 : c.eval (lineInterX a b) < a.eval (lineInterX a b) := by
    rw [eval_lineInterX hab]; exact (lineInterX_gt_iff hbc _).mpr hbp
  have h2 : a.eval (lineInterX b c) < c.eval (lineInterX b c) := by
    rw [← eval_lineInterX hbc]; exact (lineInterX_lt_iff hab _).mpr hbp
  exact ⟨(lineInterX_gt_iff hac _).mp h1, (lineInterX_lt_iff hac _).mp h2⟩

/-- Dropping the last element from a list of length `≥ 2` preserves `Pairwise`. -/
private lemma pairwise_dropLast {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.Pairwise R) : L.dropLast.Pairwise R := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x tl ih =>
    cases tl with
    | nil => exact List.Pairwise.nil
    | cons y rest =>
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y rest)]
      rw [List.pairwise_cons] at h ⊢
      exact ⟨fun z hz => h.1 z (List.dropLast_subset _ hz), ih h.2⟩

/-! ### Amortized $O(1)$ deque updates for Lemma 19 -/

/-- Fuel-bounded back-trimming loop for inserting a new steepest positive-slope line `newL`. -/
noncomputable def trimBackPosM : ℕ → ℝ → AffineLine → Deque AffineLine → TimeM ℕ (Deque AffineLine)
  | 0, _, _, d => pure d
  | fuel + 1, x0, newL, d => do
    let (p2, d1) ← d.peekBack2M
    match p2 with
    | some (a, b) =>
      if lineInterX b newL ≤ lineInterX a b then
        let d2 ← d1.popBackM
        trimBackPosM fuel x0 newL d2
      else pure d1
    | none =>
      let (p1, d2) ← d1.peekBackM
      match p1 with
      | some a =>
        if lineInterX a newL ≤ x0 then d2.popBackM else pure d2
      | none => pure d2

/-- Amortized potential bound for `trimBackPosM`: adds at most `13` to `time + pot`. -/
private lemma trimBackPosM_pot (fuel : ℕ) (x0 : ℝ) (newL : AffineLine) {d : Deque AffineLine}
    (hv : d.Valid) :
    (trimBackPosM fuel x0 newL d).time + ⟪trimBackPosM fuel x0 newL d⟫.pot ≤ d.pot + 13 ∧
    ⟪trimBackPosM fuel x0 newL d⟫.Valid := by
  induction fuel generalizing d with
  | zero => simp [trimBackPosM, hv]
  | succ fuel ih =>
    unfold trimBackPosM
    simp only [time_bind, ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekBack2M_spec hv
    have hpot1 := d.peekBack2M_pot hv
    set d1 := ⟪d.peekBack2M⟫.2
    cases hmatch : ⟪d.peekBack2M⟫.1 with
    | some pr =>
      obtain ⟨a, b⟩ := pr
      by_cases htrim : lineInterX b newL ≤ lineInterX a b
      · simp only [htrim, ↓reduceIte, time_bind, ret_bind]
        have hne1 : d1.toList ≠ [] := by
          rw [hl1]; intro hnil; rw [hnil] at hp2; simp [hmatch] at hp2
        have ⟨hv2, _⟩ := d1.popBackM_spec hv1
        have hpot2 := d1.popBackM_pot hv1 hne1
        have ⟨hpot3, hv3⟩ := ih hv2
        exact ⟨by omega, hv3⟩
      · simp only [htrim, ↓reduceIte, time_pure, ret_pure]
        exact ⟨by omega, hv1⟩
    | none =>
      simp only [time_bind, ret_bind]
      have ⟨hv2, hl2, hp1⟩ := d1.peekBackM_spec hv1
      have hpot2 := d1.peekBackM_pot hv1
      set d2 := ⟪d1.peekBackM⟫.2
      cases hm1 : ⟪d1.peekBackM⟫.1 with
      | some a =>
        by_cases htrim : lineInterX a newL ≤ x0
        · simp only [htrim, ↓reduceIte]
          have hne2 : d2.toList ≠ [] := by
            rw [hl2]; intro hnil; rw [hnil] at hp1; simp [hm1] at hp1
          have ⟨hv3, _⟩ := d2.popBackM_spec hv2
          have hpot3 := d2.popBackM_pot hv2 hne2
          exact ⟨by omega, hv3⟩
        · simp only [htrim, ↓reduceIte, time_pure, ret_pure]
          exact ⟨by omega, hv2⟩
      | none =>
        simp only [time_pure, ret_pure]
        exact ⟨by omega, hv2⟩

/-- Exact list-model correctness of `trimBackPosM` + `pushBackM newL` on a valid chain when
`newL.a` strictly exceeds the slope of every line in `d`. -/
private lemma trimBackPosM_spec (fuel : ℕ) (x0 : ℝ) (newL : AffineLine) {d : Deque AffineLine}
    (hv : d.Valid) (hfuel : d.toList.length ≤ fuel)
    (hpw : d.toList.Pairwise (fun a b => a.a < b.a))
    (hgt : ∀ f ∈ d.toList, f.a < newL.a)
    (hx0_bp : ∀ a b rest, d.toList = a :: b :: rest → x0 < lineInterX a b)
    (hbp : ∀ l₁ a b c l₂, d.toList = l₁ ++ a :: b :: c :: l₂ → lineInterX a b < lineInterX b c) :
    let out := ⟪trimBackPosM fuel x0 newL d⟫.toList
    (∀ f ∈ out, f ∈ d.toList) ∧
    out.Pairwise (fun a b => a.a < b.a) ∧
    (∀ a b rest, out = a :: b :: rest → x0 < lineInterX a b) ∧
    (∀ l₁ a b c l₂, out = l₁ ++ a :: b :: c :: l₂ → lineInterX a b < lineInterX b c) ∧
    (match out.reverse with
     | [] => True
     | [a] => x0 < lineInterX a newL
     | b :: a :: _ => lineInterX a b < lineInterX b newL) ∧
    (∀ x, x0 ≤ x → ∀ f ∈ d.toList, f.eval x ≤ max (newL.eval x)
      (match out.reverse with
       | [] => newL.eval x
       | _ => out.foldr (fun g acc => max (g.eval x) acc) (newL.eval x))) ∧
    (∀ x, x0 ≤ x → (∃ f ∈ d.toList, f.eval x > newL.eval x) →
      ∃ g ∈ out, ∀ f ∈ d.toList, f.eval x ≤ g.eval x) := by
  induction fuel generalizing d with
  | zero =>
    have hnil : d.toList = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    simp only [trimBackPosM, ret_pure, hnil]
    refine ⟨fun _ h => h, List.Pairwise.nil, fun _ _ _ h => (by cases h),
      fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h), trivial,
      fun _ _ _ h => (List.not_mem_nil h).elim, fun _ _ ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩
  | succ fuel ih =>
    unfold trimBackPosM
    simp only [ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekBack2M_spec hv
    set d1 := ⟪d.peekBack2M⟫.2
    cases hmatch : ⟪d.peekBack2M⟫.1 with
    | some pr =>
      obtain ⟨a, b⟩ := pr
      rw [hmatch] at hp2
      cases hrev : d.toList.reverse with
      | nil => rw [hrev] at hp2; simp at hp2
      | cons b' tl =>
        cases tl with
        | nil => rw [hrev] at hp2; simp at hp2
        | cons a' preRev =>
          rw [hrev] at hp2
          have hpair : a = a' ∧ b = b' := by
            injection hp2 with h1; exact Prod.mk.inj h1
          rcases hpair with ⟨rfl, rfl⟩
          have hL_eq : d.toList = preRev.reverse ++ [a, b] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_cons, List.append_assoc] using this
          have hab : a.a < b.a := by
            have := List.pairwise_append.mp (hL_eq ▸ hpw)
            exact (List.pairwise_cons.mp this.2.1).1 b List.mem_cons_self
          have hbc : b.a < newL.a := hgt b (hL_eq ▸ by simp)
          by_cases htrim : lineInterX b newL ≤ lineInterX a b
          · simp only [htrim, ↓reduceIte, ret_bind]
            have ⟨hv2, hl2⟩ := d1.popBackM_spec hv1
            set d2 := ⟪d1.popBackM⟫
            have hL2_eq : d2.toList = preRev.reverse ++ [a] := by
              rw [hl2, hl1, hL_eq]
              simp [List.dropLast_append_of_ne_nil]
            have hsub2 : ∀ f ∈ d2.toList, f ∈ d.toList := by
              rw [hl2, hl1]; exact fun f hf => List.dropLast_subset _ hf
            have hlen2 : d2.toList.length ≤ fuel := by
              have hlen_d : d.toList.length = preRev.reverse.length + 2 := by rw [hL_eq]; simp
              have hlen_2 : d2.toList.length = preRev.reverse.length + 1 := by rw [hL2_eq]; simp
              omega
            have hpw2 : d2.toList.Pairwise (fun u v => u.a < v.a) := by
              rw [hl2, hl1]; exact pairwise_dropLast hpw
            have hx0_2 : ∀ u v rest, d2.toList = u :: v :: rest → x0 < lineInterX u v := by
              intro u v rest heq
              have hfull : d.toList = u :: v :: (rest ++ [b]) := by
                rw [hL_eq, show preRev.reverse ++ [a, b] = (preRev.reverse ++ [a]) ++ [b] by simp,
                  ← hL2_eq, heq]; rfl
              exact hx0_bp u v (rest ++ [b]) hfull
            have hbp2 : ∀ l₁ u v w l₂, d2.toList = l₁ ++ u :: v :: w :: l₂ →
                lineInterX u v < lineInterX v w := by
              intro l₁ u v w l₂ heq
              have hfull : d.toList = l₁ ++ u :: v :: w :: (l₂ ++ [b]) := by
                rw [hL_eq, show preRev.reverse ++ [a, b] = (preRev.reverse ++ [a]) ++ [b] by simp,
                  ← hL2_eq, heq]; simp [List.append_assoc]
              exact hbp l₁ u v w (l₂ ++ [b]) hfull
            obtain ⟨hs, hpw', hx0', hbp', hlast', hfold', hex'⟩ :=
              ih hv2 hlen2 hpw2 (fun f hf => hgt f (hsub2 f hf)) hx0_2 hbp2
            refine ⟨fun f hf => hsub2 f (hs f hf), hpw', hx0', hbp', hlast', ?_, ?_⟩
            · intro x hx f hf
              rcases (show f ∈ d2.toList ∨ f = b by
                rw [hL_eq] at hf; rw [hL2_eq]
                rcases List.mem_append.mp hf with h1 | h2
                · exact Or.inl (List.mem_append_left _ h1)
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
                  · exact Or.inr (List.mem_singleton.mp h3)) with hmem2 | rfl
              · exact hfold' x hx f hmem2
              · have ha_mem : a ∈ d2.toList := hL2_eq ▸ List.mem_append_right _ List.mem_cons_self
                exact (middle_line_dominated hab hbc htrim x).trans
                  (max_le (hfold' x hx a ha_mem) (le_max_left _ _))
            · intro x hx ⟨f, hf, hfg⟩
              have ha_mem : a ∈ d2.toList := hL2_eq ▸ List.mem_append_right _ List.mem_cons_self
              have hex2 : ∃ f' ∈ d2.toList, f'.eval x > newL.eval x := by
                rcases (show f ∈ d2.toList ∨ f = b by
                  rw [hL_eq] at hf; rw [hL2_eq]
                  rcases List.mem_append.mp hf with h1 | h2
                  · exact Or.inl (List.mem_append_left _ h1)
                  · rcases List.mem_cons.mp h2 with rfl | h3
                    · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
                    · exact Or.inr (List.mem_singleton.mp h3)) with hmem2 | rfl
                · exact ⟨f, hmem2, hfg⟩
                · have hdom := middle_line_dominated hab hbc htrim x
                  rcases le_max_iff.mp hdom with hba | hbc'
                  · exact ⟨a, ha_mem, hfg.trans_le hba⟩
                  · linarith
              obtain ⟨g, hg_mem, hg_max⟩ := hex' x hx hex2
              refine ⟨g, hg_mem, fun u hu => ?_⟩
              rcases (show u ∈ d2.toList ∨ u = b by
                rw [hL_eq] at hu; rw [hL2_eq]
                rcases List.mem_append.mp hu with h1 | h2
                · exact Or.inl (List.mem_append_left _ h1)
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
                  · exact Or.inr (List.mem_singleton.mp h3)) with hu2 | rfl
              · exact hg_max u hu2
              · have hg_gt : newL.eval x < g.eval x := by
                  obtain ⟨f', hf', hf'g⟩ := hex2; exact hf'g.trans_le (hg_max f' hf')
                exact (middle_line_dominated hab hbc htrim x).trans
                  (max_le (hg_max a ha_mem) hg_gt.le)
          · simp only [htrim, ↓reduceIte, ret_pure]
            rw [hl1]
            refine ⟨fun _ h => h, hpw, hx0_bp, hbp, ?_, ?_, ?_⟩
            · rw [hrev]; exact not_le.mp htrim
            · intro x _ f hf
              rw [hrev]
              have hle_fold : ∀ (L : List AffineLine) (y : ℝ), ∀ g ∈ L,
                  g.eval x ≤ L.foldr (fun u acc => max (u.eval x) acc) y := by
                intro L y; induction L with
                | nil => intro g hg; exact (List.not_mem_nil hg).elim
                | cons u tl iht =>
                  intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                  · exact le_max_left _ _
                  · exact (iht g hg').trans (le_max_right _ _)
              exact (hle_fold d.toList (newL.eval x) f hf).trans (le_max_right _ _)
            · intro x _ ⟨f, hf, _⟩
              classical
              have hne : d.toList.toFinset.Nonempty := ⟨f, List.mem_toFinset.mpr hf⟩
              obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image _ (fun u : AffineLine => u.eval x) hne
              exact ⟨g, List.mem_toFinset.mp hg, fun u hu => hmax u (List.mem_toFinset.mpr hu)⟩
    | none =>
      rw [hmatch] at hp2
      have hlen1 : d.toList.length ≤ 1 := by
        rw [← List.length_reverse]
        cases hrev : d.toList.reverse with
        | nil => simp
        | cons b tl =>
          cases tl with
          | nil => simp
          | cons a rest => rw [hrev] at hp2; simp at hp2
      have ⟨hv2, hl2, hp1⟩ := d1.peekBackM_spec hv1
      set d2 := ⟪d1.peekBackM⟫.2
      simp only [ret_bind]
      cases hm1 : ⟪d1.peekBackM⟫.1 with
      | some a =>
        rw [hm1, hl1] at hp1
        have hL_eq : d.toList = [a] := by
          cases hdl : d.toList with
          | nil => rw [hdl] at hp1; simp at hp1
          | cons u tl =>
            cases tl with
            | nil =>
              rw [hdl] at hp1
              simp only [List.getLast?_singleton, Option.some.injEq] at hp1
              rw [hp1]
            | cons v rest => rw [hdl] at hlen1; simp at hlen1
        have ha_lt : a.a < newL.a := hgt a (hL_eq ▸ List.mem_cons_self)
        by_cases htrim : lineInterX a newL ≤ x0
        · simp only [htrim, ↓reduceIte]
          have ⟨_, hl3⟩ := d2.popBackM_spec hv2
          have hnil3 : ⟪d2.popBackM⟫.toList = [] := by rw [hl3, hl2, hl1, hL_eq]; rfl
          rw [hnil3]
          refine ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil,
            fun _ _ _ h => (by cases h), fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h), trivial,
            ?_, ?_⟩
          · intro x hx f hf
            rw [hL_eq, List.mem_singleton] at hf; subst hf
            exact ((lineInterX_le_iff ha_lt x).mpr (htrim.trans hx)).trans (le_max_left _ _)
          · intro x hx ⟨f, hf, hfg⟩
            rw [hL_eq, List.mem_singleton] at hf; subst hf
            have := (lineInterX_le_iff ha_lt x).mpr (htrim.trans hx); linarith
        · simp only [htrim, ↓reduceIte, ret_pure]
          rw [hl2, hl1, hL_eq]
          refine ⟨fun _ h => h, List.pairwise_singleton _ _, fun _ _ _ h => (by cases h),
            fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h), not_le.mp htrim, ?_, ?_⟩
          · intro x _ f hf
            rw [List.mem_singleton.mp hf]; simp
          · intro x _ _
            exact ⟨a, List.mem_cons_self, fun f hf => by rw [List.mem_singleton.mp hf]⟩
      | none =>
        simp only [ret_pure]
        rw [hm1, hl1] at hp1
        have hnil : d.toList = [] := List.getLast?_eq_none_iff.mp hp1.symm
        rw [hl2, hl1, hnil]
        refine ⟨fun _ h => h, List.Pairwise.nil, fun _ _ _ h => (by cases h),
          fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h), trivial,
          fun _ _ _ h => (List.not_mem_nil h).elim, fun _ _ ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩

/-- Fuel-bounded front-popping loop for intersecting the positive-slope chain with a negative-slope
edge line `negL`. -/
noncomputable def popFrontNegM : ℕ → AffineLine → Deque AffineLine → TimeM ℕ (Deque AffineLine)
  | 0, _, d => pure d
  | fuel + 1, negL, d => do
    let (p2, d1) ← d.peekFront2M
    match p2 with
    | some (a, b) =>
      if a.eval (lineInterX a b) ≤ negL.eval (lineInterX a b) then
        let d2 ← d1.popFrontM
        popFrontNegM fuel negL d2
      else pure d1
    | none => pure d1

/-- Amortized potential bound for `popFrontNegM`: adds at most `7` to `time + pot`. -/
private lemma popFrontNegM_pot (fuel : ℕ) (negL : AffineLine) {d : Deque AffineLine}
    (hv : d.Valid) :
    (popFrontNegM fuel negL d).time + ⟪popFrontNegM fuel negL d⟫.pot ≤ d.pot + 7 ∧
    ⟪popFrontNegM fuel negL d⟫.Valid := by
  induction fuel generalizing d with
  | zero => simp [popFrontNegM, hv]
  | succ fuel ih =>
    unfold popFrontNegM
    simp only [time_bind, ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekFront2M_spec hv
    have hpot1 := d.peekFront2M_pot hv
    set d1 := ⟪d.peekFront2M⟫.2
    cases hmatch : ⟪d.peekFront2M⟫.1 with
    | some pr =>
      obtain ⟨a, b⟩ := pr
      by_cases hpop : a.eval (lineInterX a b) ≤ negL.eval (lineInterX a b)
      · simp only [hpop, ↓reduceIte, time_bind, ret_bind]
        have hne1 : d1.toList ≠ [] := by
          rw [hl1]; intro hnil; rw [hnil] at hp2; simp [hmatch] at hp2
        have ⟨hv2, _⟩ := d1.popFrontM_spec hv1
        have hpot2 := d1.popFrontM_pot hv1 hne1
        have ⟨hpot3, hv3⟩ := ih hv2
        exact ⟨by omega, hv3⟩
      · simp only [hpop, ↓reduceIte, time_pure, ret_pure]
        exact ⟨by omega, hv1⟩
    | none =>
      simp only [time_pure, ret_pure]
      exact ⟨by omega, hv1⟩

/-- Exact list-model correctness of `popFrontNegM` on a valid positive-envelope chain when
`negL.a < 0` and `negL.eval x0 > T.posEnv i ℓ x0`. -/
private lemma popFrontNegM_spec {i ℓ : ℕ} (fuel : ℕ) (negL : AffineLine) (hneg : negL.a < 0)
    {x0 : ℝ} {d : Deque AffineLine} (hv : d.Valid) (hfuel : d.toList.length ≤ fuel)
    (hinv : T.PosChainInv i ℓ x0 d.toList) (habove : T.posEnv i ℓ x0 < negL.eval x0) :
    let out := ⟪popFrontNegM fuel negL d⟫.toList
    ∃ a rest, out = a :: rest ∧
      let x1 := lineInterX negL a
      x0 < x1 ∧ a.eval x1 = negL.eval x1 ∧ a.eval x1 = T.posEnv i ℓ x1 ∧
      T.PosChainInv i ℓ x1 out := by
  induction fuel generalizing d x0 with
  | zero =>
    exfalso; exact hinv.1 (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel))
  | succ fuel ih =>
    unfold popFrontNegM
    simp only [ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekFront2M_spec hv
    set d1 := ⟪d.peekFront2M⟫.2
    cases hmatch : ⟪d.peekFront2M⟫.1 with
    | some pr =>
      obtain ⟨a, b⟩ := pr
      rw [hmatch] at hp2
      cases hdl : d.toList with
      | nil => exact (hinv.1 hdl).elim
      | cons a' tl =>
        cases tl with
        | nil => rw [hdl] at hp2; simp at hp2
        | cons b' rest =>
          rw [hdl] at hp2
          have hpair : a = a' ∧ b = b' := by injection hp2 with h1; exact Prod.mk.inj h1
          rcases hpair with ⟨rfl, rfl⟩
          have hab : a.a < b.a := (List.pairwise_cons.mp (hdl ▸ hinv.2.1)).1 b List.mem_cons_self
          have ha_nn : 0 ≤ a.a := (T.posChain_mem_bounds hinv (hdl ▸ List.mem_cons_self)).1
          have hna : negL.a < a.a := hneg.trans_le ha_nn
          have hx0_ab : x0 < lineInterX a b := hinv.2.2.2.1 a b rest hdl
          by_cases hpop : a.eval (lineInterX a b) ≤ negL.eval (lineInterX a b)
          · simp only [hpop, ↓reduceIte, ret_bind]
            have ⟨hv2, hl2⟩ := d1.popFrontM_spec hv1
            set d2 := ⟪d1.popFrontM⟫
            have hL2 : d2.toList = b :: rest := by rw [hl2, hl1, hdl]; rfl
            have hlen2 : d2.toList.length ≤ fuel := by
              rw [hdl] at hfuel; rw [hL2]; simp at hfuel ⊢; omega
            have hpos_ab : a.eval (lineInterX a b) = T.posEnv i ℓ (lineInterX a b) :=
              T.posChain_head_eval hinv hdl hx0_ab.le le_rfl
            have hinv2 : T.PosChainInv i ℓ (lineInterX a b) d2.toList := by
              rw [hL2]
              refine ⟨List.cons_ne_nil _ _, (List.pairwise_cons.mp (hdl ▸ hinv.2.1)).2,
                fun f hf => hinv.2.2.1 f (hdl ▸ List.mem_cons_of_mem _ hf), ?_, ?_, ?_, ?_⟩
              · intro u v r' heq
                injection heq with h1 h2; subst h1
                exact hinv.2.2.2.2.1 [] a b v r' (by rw [hdl, ← h2]; rfl)
              · intro l₁ u v w l₂ heq
                exact hinv.2.2.2.2.1 (a :: l₁) u v w l₂ (by rw [hdl, heq]; rfl)
              · intro x hx
                obtain ⟨f, hf, hfeq⟩ := hinv.2.2.2.2.2.1 x (hx0_ab.le.trans hx)
                rw [hdl] at hf
                rcases List.mem_cons.mp hf with rfl | hf'
                · have hb_mem : b ∈ d.toList := hdl ▸ List.mem_cons_of_mem _ List.mem_cons_self
                  refine ⟨b, List.mem_cons_self,
                    le_antisymm ((T.posChain_mem_bounds hinv hb_mem).2 x) ?_⟩
                  rw [← hfeq]; exact (lineInterX_le_iff hab x).mpr hx
                · exact ⟨f, hf', hfeq⟩
              · intro e he1 he2 hne
                have hne_d : d.toList ≠ [] := hinv.1
                have hgl : (b :: rest).getLast hne = d.toList.getLast hne_d := by
                  simp [hdl]
                rw [hgl]; exact hinv.2.2.2.2.2.2 e he1 he2 hne_d
            rcases hpop.eq_or_lt with heq_ab | hlt_ab
            · -- `negL` crosses `a` and `b` right at `lineInterX a b`!
              -- Check: `popFrontNegM` on `b :: rest` will immediately stop because `b` has
              -- `b.eval x_bc > b.eval x_ab = negL.eval x_ab > negL.eval x_bc`!
              have hstop : ⟪popFrontNegM fuel negL d2⟫.toList = b :: rest := by
                cases fuel with
                | zero => rw [hL2] at hlen2; simp at hlen2
                | succ fuel' =>
                  unfold popFrontNegM; simp only [ret_bind]
                  have ⟨_, hl3, hp3⟩ := d2.peekFront2M_spec hv2
                  cases hm3 : ⟪d2.peekFront2M⟫.1 with
                  | none => simp only [ret_pure, hl3, hL2]
                  | some pr3 =>
                    obtain ⟨u, v⟩ := pr3
                    rw [hm3, hL2] at hp3
                    cases hrest : rest with
                    | nil => rw [hrest] at hp3; simp at hp3
                    | cons c tl' =>
                      rw [hrest] at hp3
                      have hpr3 : b = u ∧ c = v := Prod.mk.inj (Option.some.inj hp3.symm)
                      rcases hpr3 with ⟨rfl, rfl⟩
                      have hbc_gt : lineInterX a b < lineInterX b c :=
                        hinv.2.2.2.2.1 [] a b c tl' (by rw [hdl, hrest]; rfl)
                      have hb_mem : b ∈ d.toList :=
                        hdl ▸ List.mem_cons_of_mem _ List.mem_cons_self
                      have hb_nn : 0 ≤ b.a := (T.posChain_mem_bounds hinv hb_mem).1
                      have hnot_pop : ¬ b.eval (lineInterX b c) ≤ negL.eval (lineInterX b c) := by
                        rw [not_le]
                        have h1 : b.eval (lineInterX a b) ≤ b.eval (lineInterX b c) := by
                          rw [AffineLine.eval_eq, AffineLine.eval_eq]; nlinarith
                        have h2 : negL.eval (lineInterX b c) < negL.eval (lineInterX a b) := by
                          rw [AffineLine.eval_eq, AffineLine.eval_eq]; nlinarith
                        have h3 : a.eval (lineInterX a b) = b.eval (lineInterX a b) :=
                          eval_lineInterX hab
                        linarith
                      simp only [hnot_pop, ↓reduceIte, ret_pure, hl3, hL2, hrest]
              have hnb : negL.a < b.a := hneg.trans_le
                (T.posChain_mem_bounds hinv (hdl ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
              have hx1_eq : lineInterX negL b = lineInterX a b := by
                have hbe : negL.eval (lineInterX a b) = b.eval (lineInterX a b) := by
                  rw [← heq_ab, eval_lineInterX hab]
                exact le_antisymm ((lineInterX_le_iff hnb _).mp hbe.le)
                  ((lineInterX_ge_iff hnb _).mp hbe.ge)
              refine ⟨b, rest, hstop, ?_, ?_, ?_, ?_⟩
              · rw [hx1_eq]; exact hx0_ab
              · rw [hx1_eq, ← eval_lineInterX hab, heq_ab]
              · rw [hx1_eq, ← eval_lineInterX hab, hpos_ab]
              · rw [hx1_eq, hstop, ← hL2]; exact hinv2
            · have habove2 : T.posEnv i ℓ (lineInterX a b) < negL.eval (lineInterX a b) := by
                rw [← hpos_ab]; exact hlt_ab
              obtain ⟨u, r', hout, hx1_gt, hu_neg, hu_env, hinv_out⟩ :=
                ih hv2 hlen2 hinv2 habove2
              exact ⟨u, r', hout, hx0_ab.trans hx1_gt, hu_neg, hu_env, hinv_out⟩
          · simp only [hpop, ↓reduceIte, ret_pure]
            rw [hl1, hdl]
            have hlt_ab : negL.eval (lineInterX a b) < a.eval (lineInterX a b) := not_le.mp hpop
            have ha_x0 : a.eval x0 = T.posEnv i ℓ x0 :=
              T.posChain_head_eval hinv hdl le_rfl hx0_ab.le
            have hx0_lt : x0 < lineInterX negL a := (lineInterX_gt_iff hna x0).mp (ha_x0 ▸ habove)
            have hx1_lt : lineInterX negL a < lineInterX a b :=
              (lineInterX_lt_iff hna (lineInterX a b)).mp hlt_ab
            refine ⟨a, b :: rest, rfl, hx0_lt, (eval_lineInterX hna).symm,
              T.posChain_head_eval hinv hdl hx0_lt.le hx1_lt.le, ?_⟩
            refine ⟨List.cons_ne_nil _ _, hdl ▸ hinv.2.1, fun f hf => hinv.2.2.1 f (hdl ▸ hf),
              fun u v r' heq => ?_,
                fun l₁ u v w l₂ heq => hinv.2.2.2.2.1 l₁ u v w l₂ (hdl.symm ▸ heq),
              fun x hx => hdl ▸ hinv.2.2.2.2.2.1 x (hx0_lt.le.trans hx),
              fun e he1 he2 hne => by
                have hgl : (a :: b :: rest).getLast hne = d.toList.getLast hinv.1 := by simp [hdl]
                rw [hgl]; exact hinv.2.2.2.2.2.2 e he1 he2 hinv.1⟩
            injection heq with h1 h2; injection h2 with h3 _; subst h1; subst h3
            exact hx1_lt
    | none =>
      simp only [ret_pure]
      rw [hmatch] at hp2
      cases hdl : d.toList with
      | nil => exact (hinv.1 hdl).elim
      | cons a tl =>
        cases tl with
        | cons b rest => rw [hdl] at hp2; simp at hp2
        | nil =>
          have ha_nn : 0 ≤ a.a := (T.posChain_mem_bounds hinv (hdl ▸ List.mem_cons_self)).1
          have hna : negL.a < a.a := hneg.trans_le ha_nn
          have ha_x0 : a.eval x0 = T.posEnv i ℓ x0 := T.posChain_head_eval hinv hdl le_rfl trivial
          have hx0_lt : x0 < lineInterX negL a := (lineInterX_gt_iff hna x0).mp (ha_x0 ▸ habove)
          refine ⟨a, [], by rw [hl1, hdl], hx0_lt, (eval_lineInterX hna).symm,
            T.posChain_head_eval hinv hdl hx0_lt.le trivial, ?_⟩
          rw [hl1, hdl]
          refine ⟨List.cons_ne_nil _ _, hdl ▸ hinv.2.1, fun f hf => hinv.2.2.1 f (hdl ▸ hf),
            fun _ _ _ h => (by cases h), fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
            fun x hx => hdl ▸ hinv.2.2.2.2.2.1 x (hx0_lt.le.trans hx),
            fun e he1 he2 hne => by
              have hgl : [a].getLast hne = d.toList.getLast hinv.1 := by simp [hdl]
              rw [hgl]; exact hinv.2.2.2.2.2.2 e he1 he2 hinv.1⟩

/-- Advance the lowest-vertex / positive-envelope state `(w, d)` by one terrain edge `e`. -/
noncomputable def batcAdvanceOneEdgeM (e : Fin T.numEdges) (w : ℝ × ℝ) (d : Deque AffineLine) :
    TimeM ℕ ((ℝ × ℝ) × Deque AffineLine) := do
  ✓
  let m := T.edgeSlope e
  let L_e := T.edgeAffineLine e
  if 0 < m then
    let (pb, d1) ← d.peekBackM
    match pb with
    | some lastL =>
      if lastL.a < m then
        let d2 ← trimBackPosM (d1.fLen + d1.bLen) w.1 L_e d1
        let d3 ← d2.pushBackM L_e
        pure (w, d3)
      else pure (w, d1)
    | none =>
      let d2 ← d1.pushBackM L_e
      pure (w, d2)
  else if m < 0 then
    if L_e.eval w.1 ≤ w.2 then
      pure (w, d)
    else
      let d1 ← popFrontNegM (d.fLen + d.bLen) L_e d
      let (pf, d2) ← d1.peekFrontM
      match pf with
      | some a =>
        let xNew := lineInterX L_e a
        pure ((xNew, a.eval xNew), d2)
      | none => pure (w, d2)
  else
    pure (w, d)

/-- Amortized potential bound for `batcAdvanceOneEdgeM`: adds at most `36` to `time + pot`. -/
theorem batcAdvanceOneEdgeM_pot (e : Fin T.numEdges) (w : ℝ × ℝ) {d : Deque AffineLine}
    (hv : d.Valid) :
    (T.batcAdvanceOneEdgeM e w d).time + ⟪T.batcAdvanceOneEdgeM e w d⟫.2.pot ≤ d.pot + 36 ∧
    ⟪T.batcAdvanceOneEdgeM e w d⟫.2.Valid := by
  unfold batcAdvanceOneEdgeM
  simp only [time_bind, time_tick, ret_bind]
  by_cases hpos : 0 < T.edgeSlope e
  · simp only [hpos, ↓reduceIte, time_bind, ret_bind]
    have ⟨hv1, _, _⟩ := d.peekBackM_spec hv
    have hpot1 := d.peekBackM_pot hv
    set d1 := ⟪d.peekBackM⟫.2
    cases hm : ⟪d.peekBackM⟫.1 with
    | some lastL =>
      by_cases hsl : lastL.a < T.edgeSlope e
      · simp only [hsl, ↓reduceIte, time_bind, time_pure, ret_bind, ret_pure]
        have ⟨hpot2, hv2⟩ := trimBackPosM_pot (d1.fLen + d1.bLen) w.1 (T.edgeAffineLine e) hv1
        have hpot3 := (⟪trimBackPosM (d1.fLen + d1.bLen) w.1 (T.edgeAffineLine e) d1⟫).pushBackM_pot
          (T.edgeAffineLine e)
        have ⟨hv3, _⟩ :=
          (⟪trimBackPosM (d1.fLen + d1.bLen) w.1 (T.edgeAffineLine e) d1⟫).pushBackM_spec
            (T.edgeAffineLine e) hv2
        exact ⟨by omega, hv3⟩
      · simp only [hsl, ↓reduceIte, time_pure, ret_pure]
        exact ⟨by omega, hv1⟩
    | none =>
      simp only [time_bind, time_pure, ret_bind, ret_pure]
      have hpot2 := d1.pushBackM_pot (T.edgeAffineLine e)
      have ⟨hv2, _⟩ := d1.pushBackM_spec (T.edgeAffineLine e) hv1
      exact ⟨by omega, hv2⟩
  · simp only [hpos, ↓reduceIte]
    by_cases hneg : T.edgeSlope e < 0
    · simp only [hneg, ↓reduceIte]
      by_cases hab : (T.edgeAffineLine e).eval w.1 ≤ w.2
      · simp only [hab, ↓reduceIte, time_pure, ret_pure]
        exact ⟨by omega, hv⟩
      · simp only [hab, ↓reduceIte, time_bind, ret_bind]
        have ⟨hpot1, hv1⟩ := popFrontNegM_pot (d.fLen + d.bLen) (T.edgeAffineLine e) hv
        set d1 := ⟪popFrontNegM (d.fLen + d.bLen) (T.edgeAffineLine e) d⟫
        have ⟨hv2, _, _⟩ := d1.peekFrontM_spec hv1
        have hpot2 := d1.peekFrontM_pot hv1
        cases hm : ⟪d1.peekFrontM⟫.1 with
        | some a => simp only [time_pure, ret_pure]; exact ⟨by omega, hv2⟩
        | none => simp only [time_pure, ret_pure]; exact ⟨by omega, hv2⟩
    · simp only [hneg, ↓reduceIte, time_pure, ret_pure]
      exact ⟨by omega, hv⟩

/-- Exact invariant preservation for `batcAdvanceOneEdgeM` when advancing from `ℓ = e.val` to
`ℓ + 1`. -/
theorem batcAdvanceOneEdgeM_spec {i : ℕ} (hi : i < T.n) (e : Fin T.numEdges)
    (hie : i ≤ e.val) {w : ℝ × ℝ} {d : Deque AffineLine} (hv : d.Valid)
    (hw : T.IsSubchainLowestVert i e.val hi w) (hinv : T.PosChainInv i e.val w.1 d.toList) :
    let res := ⟪T.batcAdvanceOneEdgeM e w d⟫
    res.2.Valid ∧ T.IsSubchainLowestVert i (e.val + 1) hi res.1 ∧
    T.PosChainInv i (e.val + 1) res.1.1 res.2.toList := by
  obtain ⟨hw_max, hw_x, hw_mem, hw_min⟩ := (T.isSubchainLowestVert_iff i e.val hi w).mp hw
  have hw_le_e : w.1 ≤ (T.leftVert e).1 := by
    rw [T.leftVert_eq]; exact T.isSubchainLowestVert_x_le (T.leftIdx e).isLt hie hw
  have hw_env_exact : T.posEnv i e.val w.1 = w.2 := by
    have hle : T.posEnv i e.val w.1 ≤ w.2 :=
      T.posEnv_le_iff_mem_posHalfPlanes.mpr
        ⟨hw_max, ((T.mem_subchainRegion_iff_pos_neg hw_max).mp hw_mem).1⟩
    apply le_antisymm hle
    by_contra hlt; push Not at hlt
    set δ := (w.2 - T.posEnv i e.val w.1) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hmax_le : T.maxY ≤ w.2 - δ := by
      have := T.maxY_le_posEnv i e.val w.1; dsimp only [δ]; linarith
    -- Choose `dx > 0` small enough that `posEnv (w.1 + dx) ≤ w.2 - δ` AND large enough? Wait:
    -- even simpler: moving RIGHT increases `posEnv` at slope at most `M = (d.toList.getLast).a`,
    -- while EVERY negative edge `e'` has `T.edgeLine e' (w.1 + dx) = T.edgeLine e' w.1 + m_{e'}
    -- dx`!
    -- Wait: if we move `w` slightly RIGHT by `dx`, `T.edgeLine e' (w.1 + dx) ≤ w.2 + m_{e'} dx`,
    -- which could still be `> w.2 - δ` if `dx` is tiny!
    -- Instead, choose `ε = min(δ, ...)`: set `dx > 0` first so `posEnv (w.1 + dx) < w.2`, then set
    -- `y' = max(posEnv (w.1 + dx), max_{neg e'} T.edgeLine e' (w.1 + dx))`!
    -- Check! For EVERY negative edge `e'` (`m_{e'} < 0`):
    -- `T.edgeLine e' (w.1 + dx) = T.edgeLine e' w.1 + m_{e'} * dx ≤ w.2 + m_{e'} * dx < w.2`!!
    -- And for `dx` small enough (`dx = δ / (M + 1)` where `M = (d.toList.getLast hinv.1).a ≥ 0`),
    -- for EVERY positive edge `e'` in `[i, e.val)`, `T.edgeSlope e' ≤ M`, so
    -- `T.edgeLine e' (w.1 + dx) ≤ T.edgeLine e' w.1 + M * dx ≤ posEnv w.1 + M * δ / (M + 1) <
    -- w.2`!!
    -- Therefore `y' < w.2` AND `(w.1 + dx, y') ∈ T.subchainRegion i e.val` AND `T.maxY ≤ y'`,
    -- contradicting optimality of `w.2`!!
    set M := (d.toList.getLast hinv.1).a
    have hM_nn : 0 ≤ M := (T.posChain_mem_bounds hinv (List.getLast_mem hinv.1)).1
    set dx := δ / (M + 1)
    have hdx_pos : 0 < dx := div_pos hδ (by linarith)
    have hpos_dx : T.posEnv i e.val (w.1 + dx) < w.2 := by
      have hle_y : T.posEnv i e.val (w.1 + dx) ≤ w.2 - δ := by
        rw [T.posEnv_le_iff]
        refine ⟨hmax_le, fun r hr1 hr2 hr3 => ?_⟩
        have hr_w : T.edgeLine r w.1 ≤ T.posEnv i e.val w.1 := T.edgeLine_le_posEnv hr1 hr2 hr3 w.1
        have hr_sl : T.edgeSlope r ≤ M := hinv.2.2.2.2.2.2 r hr1 hr2 hinv.1
        have hstep : T.edgeLine r (w.1 + dx) = T.edgeLine r w.1 + T.edgeSlope r * dx := by
          rw [T.edgeLine_eq, T.edgeLine_eq]; ring
        have hmul : T.edgeSlope r * dx ≤ δ := by
          have : M * dx ≤ δ := by
            dsimp only [dx]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
          nlinarith
        dsimp only [δ] at hmul ⊢; linarith
      linarith
    set negSet := (Finset.univ.filter fun r : Fin T.numEdges =>
      i ≤ r.val ∧ r.val < e.val ∧ T.edgeSlope r < 0).image (fun r => T.edgeLine r (w.1 + dx))
    set y' := (insert (T.posEnv i e.val (w.1 + dx)) negSet).max' (Finset.insert_nonempty _ _)
    have hy'_lt : y' < w.2 := by
      rw [Finset.max'_lt_iff]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hpos_dx
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz'
        have ⟨hr1, hr2, hr3⟩ := (Finset.mem_filter.mp hr).2
        have hr_w : T.edgeLine r w.1 ≤ w.2 :=
          (T.mem_edgeUpperHalfPlane_iff r w).mp
            ((T.mem_subchainRegion_iff i e.val w).mp hw_mem r hr1 hr2)
        have hstep : T.edgeLine r (w.1 + dx) = T.edgeLine r w.1 + T.edgeSlope r * dx := by
          rw [T.edgeLine_eq, T.edgeLine_eq]; ring
        nlinarith
    have hy'_pos : T.posEnv i e.val (w.1 + dx) ≤ y' :=
      Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hy'_max : T.maxY ≤ y' := (T.maxY_le_posEnv i e.val (w.1 + dx)).trans hy'_pos
    have hmem' : (w.1 + dx, y') ∈ T.subchainRegion i e.val := by
      rw [T.mem_subchainRegion_iff_pos_neg hy'_max]
      refine ⟨(T.posEnv_le_iff_mem_posHalfPlanes.mp hy'_pos).2,
        (T.mem_negHalfPlanes_iff i e.val _).mpr fun r hr1 hr2 hr3 => ?_⟩
      rw [T.mem_edgeUpperHalfPlane_iff]
      exact Finset.le_max' (insert (T.posEnv i e.val (w.1 + dx)) negSet) _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hr2, hr3⟩, rfl⟩))
    linarith [(hw_min (w.1 + dx, y') hy'_max hmem').1]
  -- Helper: adding any non-negative-slope edge `e` leaves `w` as `IsSubchainLowestVert i
  -- (e.val+1)`.
  have hkeep_w : 0 ≤ T.edgeSlope e → T.IsSubchainLowestVert i (e.val + 1) hi w := by
    intro hge0
    have hw_e : w ∈ T.edgeUpperHalfPlane e := by
      rw [T.mem_edgeUpperHalfPlane_iff, T.edgeLine_eq]
      have h1 : T.edgeSlope e * (w.1 - (T.leftVert e).1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hge0 (sub_nonpos.mpr hw_le_e)
      linarith [T.point_y_le_maxY (T.leftVert_mem_graph e), hw_max]
    rw [T.isSubchainLowestVert_iff]
    refine ⟨hw_max, hw_x, (T.mem_subchainRegion_iff i (e.val + 1) w).mpr fun r hr1 hr2 => ?_,
      fun p hp1 hp2 => hw_min p hp1 (T.subchainRegion_mono le_rfl (Nat.le_succ _) hp2)⟩
    rcases (Nat.lt_succ_iff.mp hr2).eq_or_lt with heq | hlt
    · exact Fin.ext heq ▸ hw_e
    · exact (T.mem_subchainRegion_iff i e.val w).mp hw_mem r hr1 hlt
  unfold batcAdvanceOneEdgeM
  simp only [ret_bind]
  by_cases hpos : 0 < T.edgeSlope e
  · simp only [hpos, ↓reduceIte, ret_bind]
    have ⟨hv1, hl1, hp1⟩ := d.peekBackM_spec hv
    set d1 := ⟪d.peekBackM⟫.2
    cases hm : ⟪d.peekBackM⟫.1 with
    | none =>
      exfalso; rw [hm] at hp1; exact hinv.1 (List.getLast?_eq_none_iff.mp hp1.symm)
    | some lastL =>
      rw [hm] at hp1
      have hlast_eq : lastL = d.toList.getLast hinv.1 := by
        rw [List.getLast?_eq_some_getLast hinv.1] at hp1; injection hp1
      by_cases hsl : lastL.a < T.edgeSlope e
      · simp only [hsl, ↓reduceIte, ret_bind, ret_pure]
        have hgt_all : ∀ f ∈ d1.toList, f.a < (T.edgeAffineLine e).a := by
          intro f hf; rw [hl1] at hf; rw [T.edgeAffineLine_a]
          have hle_last : f.a ≤ (d.toList.getLast hinv.1).a := by
            obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hf
            cases suf with
            | nil =>
              have hgl : d.toList.getLast hinv.1 = f := by simp [hsplit]
              rw [hgl]
            | cons u rest =>
              have hgl : d.toList.getLast hinv.1 ∈ u :: rest := by
                have hne : (u :: rest) ≠ [] := List.cons_ne_nil _ _
                have heq_gl : d.toList.getLast hinv.1 = (u :: rest).getLast hne := by
                  simp [hsplit]
                rw [heq_gl]; exact List.getLast_mem hne
              have hpw' := (List.pairwise_append.mp (hsplit ▸ hinv.2.1)).2.1
              exact ((List.pairwise_cons.mp hpw').1 _ hgl).le
          rw [← hlast_eq] at hle_last; linarith
        have ⟨_, hv2⟩ := trimBackPosM_pot (d1.fLen + d1.bLen) w.1 (T.edgeAffineLine e) hv1
        have hfuel1 : d1.toList.length ≤ d1.fLen + d1.bLen := (d1.toList_length hv1).le
        obtain ⟨hsub, hpw2, hx0_2, hbp2, hlast2, _, hex2⟩ :=
          trimBackPosM_spec (d1.fLen + d1.bLen) w.1 (T.edgeAffineLine e) hv1 hfuel1
            (hl1 ▸ hinv.2.1) hgt_all (hl1 ▸ hinv.2.2.2.1) (hl1 ▸ hinv.2.2.2.2.1)
        set d2 := ⟪trimBackPosM (d1.fLen + d1.bLen) w.1 (T.edgeAffineLine e) d1⟫
        have ⟨hv3, hl3⟩ := d2.pushBackM_spec (T.edgeAffineLine e) hv2
        refine ⟨hv3, hkeep_w hpos.le, ?_⟩
        rw [hl3]
        have hgt2 : ∀ f ∈ d2.toList, f.a < (T.edgeAffineLine e).a :=
          fun f hf => hgt_all f (hsub f hf)
        refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          List.pairwise_append.mpr ⟨hpw2, List.pairwise_singleton _ _,
            fun u hu v hv' => by rw [List.mem_singleton.mp hv']; exact hgt2 u hu⟩,
          fun f hf => ?_, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.mp hf with hf1 | hf2
          · rcases hinv.2.2.1 f (hl1 ▸ hsub f hf1) with rfl | ⟨r, hr1, hr2, hr3, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r, hr1, hr2.trans (Nat.lt_succ_self _), hr3, rfl⟩
          · rw [List.mem_singleton.mp hf2]
            exact Or.inr ⟨e, hie, Nat.lt_succ_self _, hpos, rfl⟩
        · intro a b rest heq
          cases hd2 : d2.toList with
          | nil => rw [hd2] at heq; simp at heq
          | cons u tl =>
            rw [hd2] at heq; injection heq with h1 h2; subst h1
            cases tl with
            | nil =>
              change [T.edgeAffineLine e] = b :: rest at h2
              injection h2 with h2a h2b; subst h2a; subst h2b
              simpa [hd2] using hlast2
            | cons v rest' =>
              change v :: (rest' ++ [T.edgeAffineLine e]) = b :: rest at h2
              injection h2 with h2a _; subst h2a
              exact hx0_2 u v rest' hd2
        · intro l₁ a b c l₂ heq
          cases hl₂ : l₂ with
          | nil =>
            have hc_eq : c = T.edgeAffineLine e := by
              have := congrArg (fun l => l.getLast?) heq
              simp [hl₂] at this; exact this.symm
            subst hc_eq
            have hd2_eq : d2.toList = l₁ ++ [a, b] := by
              have h1 : d2.toList ++ [T.edgeAffineLine e] =
                (l₁ ++ [a, b]) ++ [T.edgeAffineLine e] := by
                simpa [hl₂, List.append_assoc] using heq
              exact List.append_inj_left' h1 rfl
            have hrev2 : d2.toList.reverse = b :: a :: l₁.reverse := by
              rw [hd2_eq]; simp [List.reverse_cons]
            simpa [hrev2] using hlast2
          | cons z zs =>
            have hd2_eq : d2.toList = l₁ ++ a :: b :: c :: (z :: zs).dropLast := by
              have h1 := congrArg List.dropLast heq
              rw [hl₂, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at h1
              simp only [List.dropLast_singleton, List.append_nil] at h1
              rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact hbp2 l₁ a b c (z :: zs).dropLast hd2_eq
        · intro x hx
          rw [T.posEnv_succ hie e.isLt x, ite_eq_left hpos]
          rcases le_or_gt (T.posEnv i e.val x) (T.edgeLine e x) with hle | hgt
          · refine ⟨T.edgeAffineLine e, List.mem_append_right _ List.mem_cons_self, ?_⟩
            rw [T.edgeAffineLine_eval, max_eq_right hle]
          · obtain ⟨f, hf, hfeq⟩ := hinv.2.2.2.2.2.1 x hx
            obtain ⟨g, hg_mem, hg_max⟩ := hex2 x hx
              ⟨f, hl1.symm ▸ hf, by rw [T.edgeAffineLine_eval, hfeq]; exact hgt⟩
            refine ⟨g, List.mem_append_left _ hg_mem, ?_⟩
            rw [max_eq_left hgt.le]
            exact le_antisymm ((T.posChain_mem_bounds hinv (hl1 ▸ hsub g hg_mem)).2 x)
              (hfeq ▸ hg_max f (hl1.symm ▸ hf))
        · intro r hr1 hr2 hne
          have hgl : (d2.toList ++ [T.edgeAffineLine e]).getLast hne = T.edgeAffineLine e := by simp
          rw [hgl, T.edgeAffineLine_a]
          rcases (Nat.lt_succ_iff.mp hr2).eq_or_lt with heq | hlt
          · rw [show r = e from Fin.ext heq]
          · exact (hinv.2.2.2.2.2.2 r hr1 hlt hinv.1).trans (hlast_eq ▸ hsl.le)
      · -- `T.edgeSlope e ≤ lastL.a`: by `edgeLine_le_of_max_slope`, edge `e` is redundant!
        simp only [hsl, ↓reduceIte, ret_pure]
        have hred : ∀ x, T.posEnv i (e.val + 1) x = T.posEnv i e.val x := by
          intro x
          rw [T.posEnv_succ hie e.isLt x, ite_eq_left hpos, max_eq_left_iff]
          rcases le_or_gt x (T.leftVert e).1 with hxe | hex
          · have h1 : T.edgeLine e x ≤ (T.leftVert e).2 := by
              rw [T.edgeLine_eq]; nlinarith
            exact (h1.trans (T.point_y_le_maxY (T.leftVert_mem_graph e))).trans
              (T.maxY_le_posEnv i e.val x)
          · have hlast_mem : lastL ∈ d.toList := hlast_eq ▸ List.getLast_mem hinv.1
            rcases hinv.2.2.1 lastL hlast_mem with rfl | ⟨e₀, he₀1, he₀2, he₀3, rfl⟩
            · rw [constLine_a] at hsl; linarith
            · have hmax_r : ∀ r : Fin T.numEdges, e₀.val ≤ r.val → r.val ≤ e.val →
                  T.edgeSlope r ≤ T.edgeSlope e₀ := by
                intro r hr1 hr2
                rcases hr2.eq_or_lt with heq | hlt
                · rw [show r =
                  e from Fin.ext heq]; rw [T.edgeAffineLine_a] at hsl; exact not_lt.mp hsl
                · have := hinv.2.2.2.2.2.2 r (he₀1.trans hr1) hlt hinv.1
                  rwa [← hlast_eq, T.edgeAffineLine_a] at this
              exact (T.edgeLine_le_of_max_slope he₀2.le hmax_r hex.le).trans
                (T.edgeLine_le_posEnv he₀1 he₀2 he₀3 x)
        refine ⟨hv1, hkeep_w hpos.le, ?_⟩
        rw [hl1]
        refine ⟨hinv.1, hinv.2.1, fun f hf => ?_, hinv.2.2.2.1, hinv.2.2.2.2.1,
          fun x hx => by rw [hred x]; exact hinv.2.2.2.2.2.1 x hx, fun r hr1 hr2 hne => ?_⟩
        · rcases hinv.2.2.1 f hf with rfl | ⟨r, hr1, hr2, hr3, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨r, hr1, hr2.trans (Nat.lt_succ_self _), hr3, rfl⟩
        · rcases (Nat.lt_succ_iff.mp hr2).eq_or_lt with heq | hlt
          · rw [show r = e from Fin.ext heq]; rw [← hlast_eq]; exact not_lt.mp hsl
          · exact hinv.2.2.2.2.2.2 r hr1 hlt hne
  · simp only [hpos, ↓reduceIte]
    have hpos_unch : ∀ x, T.posEnv i (e.val + 1) x = T.posEnv i e.val x := fun x => by
      rw [T.posEnv_succ hie e.isLt x, ite_eq_right hpos]
    have hchain_lift : ∀ {x' : ℝ} {L' : List AffineLine},
        T.PosChainInv i e.val x' L' → T.PosChainInv i (e.val + 1) x' L' := by
      intro x' L' hL'
      refine ⟨hL'.1, hL'.2.1, fun f hf => ?_, hL'.2.2.2.1, hL'.2.2.2.2.1,
        fun x hx => by rw [hpos_unch x]; exact hL'.2.2.2.2.2.1 x hx, fun r hr1 hr2 hne => ?_⟩
      · rcases hL'.2.2.1 f hf with rfl | ⟨r, hr1, hr2, hr3, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨r, hr1, hr2.trans (Nat.lt_succ_self _), hr3, rfl⟩
      · rcases (Nat.lt_succ_iff.mp hr2).eq_or_lt with heq | hlt
        · rw [show r = e from Fin.ext heq]
          exact (not_lt.mp hpos).trans (T.posChain_mem_bounds hL' (List.getLast_mem hne)).1
        · exact hL'.2.2.2.2.2.2 r hr1 hlt hne
    by_cases hneg : T.edgeSlope e < 0
    · simp only [hneg, ↓reduceIte]
      by_cases hab : (T.edgeAffineLine e).eval w.1 ≤ w.2
      · simp only [hab, ↓reduceIte, ret_pure]
        have hw_e : w ∈ T.edgeUpperHalfPlane e := by
          rw [T.mem_edgeUpperHalfPlane_iff, ← T.edgeAffineLine_eval]; exact hab
        refine ⟨hv, (T.isSubchainLowestVert_iff i (e.val + 1) hi w).mpr
          ⟨hw_max, hw_x, (T.mem_subchainRegion_iff i (e.val + 1) w).mpr fun r hr1 hr2 => ?_,
            fun p hp1 hp2 => hw_min p hp1 (T.subchainRegion_mono le_rfl (Nat.le_succ _) hp2)⟩,
          hchain_lift hinv⟩
        rcases (Nat.lt_succ_iff.mp hr2).eq_or_lt with heq | hlt
        · exact Fin.ext heq ▸ hw_e
        · exact (T.mem_subchainRegion_iff i e.val w).mp hw_mem r hr1 hlt
      · simp only [hab, ↓reduceIte, ret_bind]
        have hlt_w : T.posEnv i e.val w.1 < (T.edgeAffineLine e).eval w.1 := by
          rw [hw_env_exact]; exact not_le.mp hab
        have ⟨_, hv1⟩ := popFrontNegM_pot (d.fLen + d.bLen) (T.edgeAffineLine e) hv
        obtain ⟨a, rest, hout, hx_gt, ha_neg, ha_env, hinv1⟩ :=
          T.popFrontNegM_spec (d.fLen + d.bLen) (T.edgeAffineLine e) (by rwa [T.edgeAffineLine_a])
            hv (d.toList_length hv).le hinv hlt_w
        set d1 := ⟪popFrontNegM (d.fLen + d.bLen) (T.edgeAffineLine e) d⟫
        have ⟨hv2, hl2, hpf⟩ := d1.peekFrontM_spec hv1
        rw [hout] at hpf; simp only [List.head?_cons] at hpf
        rw [hpf]; simp only [ret_pure]
        set x1 := lineInterX (T.edgeAffineLine e) a
        set y1 := a.eval x1
        have hy1_ge_w : w.2 ≤ y1 := by
          rw [← hw_env_exact]
          exact (T.posEnv_mono_x i e.val hx_gt.le).trans ha_env.symm.le
        have hy1_max : T.maxY ≤ y1 := hw_max.trans hy1_ge_w
        have hw1_mem : (x1, y1) ∈ T.subchainRegion i (e.val + 1) := by
          rw [T.mem_subchainRegion_iff_pos_neg hy1_max]
          refine ⟨(T.posEnv_le_iff_mem_posHalfPlanes.mp (by rw [hpos_unch, ← ha_env])).2,
            (T.mem_negHalfPlanes_iff i (e.val + 1) _).mpr fun r hr1 hr2 hr3 => ?_⟩
          rw [T.mem_edgeUpperHalfPlane_iff]
          rcases (Nat.lt_succ_iff.mp hr2).eq_or_lt with heq | hlt
          · rw [show r = e from Fin.ext heq, ← T.edgeAffineLine_eval]; exact ha_neg.ge
          · have hr_w : T.edgeLine r w.1 ≤ w.2 :=
              (T.mem_edgeUpperHalfPlane_iff r w).mp
                ((T.mem_subchainRegion_iff i e.val w).mp hw_mem r hr1 hlt)
            have hdec : T.edgeLine r x1 ≤ T.edgeLine r w.1 := by
              rw [T.edgeLine_eq, T.edgeLine_eq]; nlinarith
            exact (hdec.trans hr_w).trans hy1_ge_w
        refine ⟨hv2, (T.isSubchainLowestVert_iff i (e.val + 1) hi (x1, y1)).mpr
          ⟨hy1_max, hw_x.trans hx_gt.le, hw1_mem, fun p hp1 hp2 => ?_⟩,
          hl2.symm ▸ hchain_lift hinv1⟩
        have hp_pos : T.posEnv i e.val p.1 ≤ p.2 :=
          T.posEnv_le_iff_mem_posHalfPlanes.mpr
            ⟨hp1, ((T.mem_subchainRegion_iff_pos_neg hp1).mp
              (T.subchainRegion_mono le_rfl (Nat.le_succ _) hp2)).1⟩
        have hp_e : (T.edgeAffineLine e).eval p.1 ≤ p.2 := by
          rw [T.edgeAffineLine_eval]
          exact (T.mem_edgeUpperHalfPlane_iff e p).mp
            ((T.mem_subchainRegion_iff i (e.val + 1) p).mp hp2 e hie (Nat.lt_succ_self _))
        rcases le_or_gt x1 p.1 with hle | hlt
        · have hy_le : y1 ≤ p.2 := by
            rw [ha_env]; exact (T.posEnv_mono_x i e.val hle).trans hp_pos
          exact ⟨hy_le, fun _ _ => hle⟩
        · have hy_lt : y1 < p.2 := by
            have hdec : (T.edgeAffineLine e).eval x1 < (T.edgeAffineLine e).eval p.1 := by
              rw [AffineLine.eval_eq, AffineLine.eval_eq, T.edgeAffineLine_a]; nlinarith
            linarith
          exact ⟨hy_lt.le, fun heq _ => (hy_lt.ne heq.symm).elim⟩
    · simp only [hneg, ↓reduceIte, ret_pure]
      have h0 : T.edgeSlope e = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      exact ⟨hv, hkeep_w h0.ge, hchain_lift hinv⟩


/-- Initial singleton chain `[constLine T.maxY]` satisfies `PosChainInv i i x0`. -/
theorem posChainInv_init (i : ℕ) (x0 : ℝ) :
    T.PosChainInv i i x0 ([constLine T.maxY]) := by
  refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _,
    fun f hf => Or.inl (List.mem_singleton.mp hf), fun _ _ _ h => (by cases h),
    fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
    fun x _ => ⟨constLine T.maxY, List.mem_cons_self, by rw [constLine_eval, T.posEnv_self]⟩,
    fun _ h1 h2 _ => by omega⟩

end Terrain

end Papers.arxiv_2505_02373

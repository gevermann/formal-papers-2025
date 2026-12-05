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
public import Papers.arxiv_2505_02373.ATCMultiMono

import Mathlib.Tactic.Linarith

/-!
# SPT Backward-Ray Hit Extractors

This module provides the $O(n)$-time upper-convex-hull stack scans `computeRightRayHitsM` and
`computeLeftRayHitsM` used in Phase 1 of **Lemma 16** (`main.tex:897-907`) and **Theorem 3**.
They emit at most $n$ pairs `(e, qx)` containing every interior transition point on edge `e`
where two vertices of $\mathsf{S}_n$ (resp. $\mathsf{S}_1$) tie for maximum slope above `e`.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.UpperHullRightInv`, `UpperHullLeftInv`: upper-convex-hull
  stack invariants on suffix and prefix vertex subsets.
- `Papers.arxiv_2505_02373.Terrain.computeRightRayHitsM`, `computeLeftRayHitsM`: $O(n)$-time
  SPT backward-ray hit extractors.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeRightRayHitsM_time`, `computeRightRayHitsM_length_le`,
  `computeRightRayHitsM_complete` (and left-side counterparts).
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-- Index of the rightmost terrain vertex `T.n - 1`. -/
def lastIdx : Fin T.n := ⟨T.n - 1, by have := T.hn; omega⟩

/-- Value of `T.lastIdx` is `T.n - 1`. -/
@[simp] theorem lastIdx_val : T.lastIdx.val = T.n - 1 := by rfl

/-! ### Exact convex-hull algebra helpers -/

/-- Exact affine combination inequality: if `w` lies on or below the chord `a--b`, then for any
strictly left point `p`, `segSlope p w` is bounded above by the convex combination of
`segSlope p a` and `segSlope p b` with strictly positive weights `(b.1 - w.1) * (a.1 - p.1)` and
`(w.1 - a.1) * (b.1 - p.1)`. -/
private lemma segSlope_mid_convex {p a w b : ℝ × ℝ}
    (hpa : p.1 < a.1) (haw : a.1 < w.1) (hwb : w.1 < b.1)
    (hbelow : segSlope a w ≤ segSlope a b) :
    segSlope p w * ((b.1 - a.1) * (w.1 - p.1)) ≤
      segSlope p a * ((b.1 - w.1) * (a.1 - p.1)) +
      segSlope p b * ((w.1 - a.1) * (b.1 - p.1)) := by
  have dpa : 0 < a.1 - p.1 := sub_pos.mpr hpa
  have dpw : 0 < w.1 - p.1 := sub_pos.mpr (hpa.trans haw)
  have dpb : 0 < b.1 - p.1 := sub_pos.mpr ((hpa.trans haw).trans hwb)
  have daw : 0 < w.1 - a.1 := sub_pos.mpr haw
  have dab : 0 < b.1 - a.1 := sub_pos.mpr (haw.trans hwb)
  rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ daw dab] at hbelow
  rw [segSlope_eq, segSlope_eq, segSlope_eq]
  have h1 : (w.2 - p.2) / (w.1 - p.1) * ((b.1 - a.1) * (w.1 - p.1)) =
      (w.2 - p.2) * (b.1 - a.1) := by field_simp [dpw.ne']
  have h2 : (a.2 - p.2) / (a.1 - p.1) * ((b.1 - w.1) * (a.1 - p.1)) =
      (a.2 - p.2) * (b.1 - w.1) := by field_simp [dpa.ne']
  have h3 : (b.2 - p.2) / (b.1 - p.1) * ((w.1 - a.1) * (b.1 - p.1)) =
      (b.2 - p.2) * (w.1 - a.1) := by field_simp [dpb.ne']
  rw [h1, h2, h3]
  nlinarith

/-- A point below the chord `a--b` has slope from `p` strictly below `M` if one endpoint is `≤ M`
and the other is `< M`. -/
private lemma segSlope_mid_lt_of_le_or_lt {p a w b : ℝ × ℝ}
    (hpa : p.1 < a.1) (haw : a.1 < w.1) (hwb : w.1 < b.1)
    (hbelow : segSlope a w ≤ segSlope a b) {M : ℝ}
    (h1 : segSlope p a ≤ M) (h2 : segSlope p b ≤ M)
    (hstrict : segSlope p a < M ∨ segSlope p b < M) :
    segSlope p w < M := by
  have hc := segSlope_mid_convex hpa haw hwb hbelow
  have hden : 0 < (b.1 - a.1) * (w.1 - p.1) :=
    mul_pos (sub_pos.mpr (haw.trans hwb)) (sub_pos.mpr (hpa.trans haw))
  have hw1 : 0 < (b.1 - w.1) * (a.1 - p.1) := mul_pos (sub_pos.mpr hwb) (sub_pos.mpr hpa)
  have hw2 : 0 < (w.1 - a.1) * (b.1 - p.1) :=
    mul_pos (sub_pos.mpr haw) (sub_pos.mpr ((hpa.trans haw).trans hwb))
  have hsum : (b.1 - w.1) * (a.1 - p.1) + (w.1 - a.1) * (b.1 - p.1) =
      (b.1 - a.1) * (w.1 - p.1) := by ring
  rcases hstrict with hlt | hlt <;> nlinarith

/-- A point below the chord `a--b` has slope from `p` bounded by the endpoints. -/
lemma segSlope_mid_le_max {p a w b : ℝ × ℝ}
    (hpa : p.1 < a.1) (haw : a.1 < w.1) (hwb : w.1 < b.1)
    (hbelow : segSlope a w ≤ segSlope a b) :
    segSlope p w ≤ max (segSlope p a) (segSlope p b) := by
  by_contra hgt
  rw [not_le, max_lt_iff] at hgt
  exact lt_irrefl _
    (segSlope_mid_lt_of_le_or_lt hpa haw hwb hbelow hgt.1.le hgt.2.le (Or.inl hgt.1))

private lemma segSlope_mid_lt_of_lt_le {p a w b : ℝ × ℝ}
    (hpa : p.1 < a.1) (haw : a.1 < w.1) (hwb : w.1 < b.1)
    (hbelow : segSlope a w ≤ segSlope a b) {M : ℝ}
    (h1 : segSlope p a < M) (h2 : segSlope p b ≤ M) :
    segSlope p w < M :=
  segSlope_mid_lt_of_le_or_lt hpa haw hwb hbelow h1.le h2 (Or.inl h1)

private lemma segSlope_mid_lt_of_le_lt {p a w b : ℝ × ℝ}
    (hpa : p.1 < a.1) (haw : a.1 < w.1) (hwb : w.1 < b.1)
    (hbelow : segSlope a w ≤ segSlope a b) {M : ℝ}
    (h1 : segSlope p a ≤ M) (h2 : segSlope p b < M) :
    segSlope p w < M :=
  segSlope_mid_lt_of_le_or_lt hpa haw hwb hbelow h1 h2.le (Or.inr h2)

private lemma segSlope_le_of_trans {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hle : segSlope a b ≤ segSlope b c) :
    segSlope a b ≤ segSlope a c ∧ segSlope a c ≤ segSlope b c := by
  have d1 : 0 < b.1 - a.1 := sub_pos.mpr hab
  have d2 : 0 < c.1 - b.1 := sub_pos.mpr hbc
  have d3 : 0 < c.1 - a.1 := sub_pos.mpr (hab.trans hbc)
  rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ d1 d2] at hle
  exact ⟨by rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ d1 d3]; nlinarith,
    by rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ d3 d2]; nlinarith⟩

private lemma segSlope_lt_of_trans {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hlt : segSlope b c < segSlope a b) :
    segSlope a c < segSlope a b ∧ segSlope b c < segSlope a c := by
  have d1 : 0 < b.1 - a.1 := sub_pos.mpr hab
  have d2 : 0 < c.1 - b.1 := sub_pos.mpr hbc
  have d3 : 0 < c.1 - a.1 := sub_pos.mpr (hab.trans hbc)
  rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d2 d1] at hlt
  exact ⟨by rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d3 d1]; nlinarith,
    by rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d2 d3]; nlinarith⟩

private lemma concave_first_slope_gt_chord :
    ∀ (l : List (Fin T.n)), l.Pairwise (· < ·) →
      (∀ l₁ x y z l₂, l = l₁ ++ x :: y :: z :: l₂ →
        segSlope (T.verts y) (T.verts z) < segSlope (T.verts x) (T.verts y)) →
      ∀ a c b rest, l = a :: c :: rest → b ∈ rest →
        segSlope (T.verts a) (T.verts b) < segSlope (T.verts a) (T.verts c) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons a tail ih =>
    intro hpw hconc a' c b rest heq hb
    cases heq
    have hac : a < c := (List.pairwise_cons.mp hpw).1 c List.mem_cons_self
    cases rest with
    | nil => cases hb
    | cons d rest' =>
      have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 d
        List.mem_cons_self
      have h1 : segSlope (T.verts c) (T.verts d) < segSlope (T.verts a) (T.verts c) :=
        hconc [] a c d rest' rfl
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (segSlope_lt_of_trans (T.strictMono_x hac) (T.strictMono_x hcd) h1).1
      · have hpw' : (c :: d :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hconc' : ∀ l₁ x y z l₂, c :: d :: rest' = l₁ ++ x :: y :: z :: l₂ →
            segSlope (T.verts y) (T.verts z) < segSlope (T.verts x) (T.verts y) :=
          fun l₁ x y z l₂ h => hconc (a :: l₁) x y z l₂ (by simpa using congrArg (a :: ·) h)
        have hcb : segSlope (T.verts c) (T.verts b) < segSlope (T.verts c) (T.verts d) :=
          ih hpw' hconc' c d b rest' rfl hb'
        have hcb_lt : segSlope (T.verts c) (T.verts b) < segSlope (T.verts a) (T.verts c) :=
          hcb.trans h1
        have hcb_idx : c < b :=
          (List.pairwise_cons.mp hpw').1 b (List.mem_cons_of_mem d hb')
        exact (segSlope_lt_of_trans (T.strictMono_x hac) (T.strictMono_x hcb_idx) hcb_lt).1

/-! ### Right-to-left upper convex hull invariant and $O(n)$ ray-hit extractor -/

/-- Exact upper-convex-hull invariant on the suffix `{w : Fin T.n | k ≤ w.val}` (`k < T.n`):
`stk` is strictly increasing, strictly concave, and dominates every vertex `w ≥ k` via an adjacent
hull edge. -/
def UpperHullRightInv (k : ℕ) (stk : List (Fin T.n)) : Prop :=
  (∀ s ∈ stk, k ≤ s.val) ∧
  stk.Pairwise (· < ·) ∧
  (∀ l₁ x y z l₂, stk = l₁ ++ x :: y :: z :: l₂ →
    segSlope (T.verts y) (T.verts z) < segSlope (T.verts x) (T.verts y)) ∧
  (∀ w : Fin T.n, k ≤ w.val →
    w ∈ stk ∨ ∃ l₁ x y l₂, stk = l₁ ++ x :: y :: l₂ ∧ x < w ∧ w < y ∧
      segSlope (T.verts x) (T.verts w) ≤ segSlope (T.verts x) (T.verts y))

/-- Unfolding characterization of `UpperHullRightInv`. -/
theorem upperHullRightInv_iff (k : ℕ) (stk : List (Fin T.n)) :
    T.UpperHullRightInv k stk ↔
      (∀ s ∈ stk, k ≤ s.val) ∧
      stk.Pairwise (· < ·) ∧
      (∀ l₁ x y z l₂, stk = l₁ ++ x :: y :: z :: l₂ →
        segSlope (T.verts y) (T.verts z) < segSlope (T.verts x) (T.verts y)) ∧
      (∀ w : Fin T.n, k ≤ w.val →
        w ∈ stk ∨ ∃ l₁ x y l₂, stk = l₁ ++ x :: y :: l₂ ∧ x < w ∧ w < y ∧
          segSlope (T.verts x) (T.verts w) ≤ segSlope (T.verts x) (T.verts y)) := by rfl

/-- Intersection $x$-coordinate of the line through `T.verts a`, `T.verts b` with the line of edge
`e`. -/
noncomputable def edgeRayHitX (e : Fin T.numEdges) (a b : Fin T.n) : ℝ :=
  let s := segSlope (T.verts a) (T.verts b)
  let m := T.edgeSlope e
  ((T.leftVert e).2 - m * (T.leftVert e).1 - ((T.verts a).2 - s * (T.verts a).1)) / (s - m)

private lemma edgeRayHitX_eq_of_collinear {e : Fin T.numEdges} {p : ℝ × ℝ} {a b : Fin T.n}
    (hp : p ∈ T.edgeSeg e) (hpa : p.1 < (T.verts a).1) (_hab : a < b)
    (hcol : segSlope p (T.verts a) = segSlope (T.verts a) (T.verts b))
    (hsl : T.edgeSlope e < segSlope (T.verts a) (T.verts b)) :
    T.edgeRayHitX e a b = p.1 := by
  have hp' := (T.mem_edgeSeg_iff e p).mp hp
  unfold edgeRayHitX
  set s := segSlope (T.verts a) (T.verts b)
  set m := T.edgeSlope e
  have hsm : s - m ≠ 0 := (sub_pos.mpr hsl).ne'
  have h1 : p.2 = (T.leftVert e).2 + m * (p.1 - (T.leftVert e).1) := by
    rw [hp'.2.2, T.edgeLine_eq]
  have h2 : (T.verts a).2 - p.2 = s * ((T.verts a).1 - p.1) := by
    rw [← hcol, segSlope_eq, div_mul_cancel₀ _ (sub_pos.mpr hpa).ne']
  rw [div_eq_iff hsm]; linarith

/-- Pop step of the right-to-left upper-hull stack for edge `e`: pops `s₀` while
`segSlope (leftVert e) s₀ ≤ segSlope s₀ s₁`, emitting `(e, edgeRayHitX e s₀ s₁)` whenever
`edgeSlope e < segSlope s₀ s₁`. -/
noncomputable def rightRayPopM (e : Fin T.numEdges) :
    List (Fin T.n) → List (Fin T.numEdges × ℝ) →
      TimeM ℕ (List (Fin T.n) × List (Fin T.numEdges × ℝ))
  | s₀ :: s₁ :: rest, hits => do
    ✓
    if segSlope (T.leftVert e) (T.verts s₀) ≤ segSlope (T.verts s₀) (T.verts s₁) then
      let hits' :=
        if T.edgeSlope e < segSlope (T.verts s₀) (T.verts s₁) then
          (e, T.edgeRayHitX e s₀ s₁) :: hits
        else hits
      rightRayPopM e (s₁ :: rest) hits'
    else
      pure (s₀ :: s₁ :: rest, hits)
  | stk, hits => pure (stk, hits)

/-- Unfolding of `rightRayPopM` on the empty stack. -/
theorem rightRayPopM_nil (e : Fin T.numEdges) (hits : List (Fin T.numEdges × ℝ)) :
    T.rightRayPopM e [] hits = pure ([], hits) := by rfl

/-- Unfolding of `rightRayPopM` on a singleton stack. -/
theorem rightRayPopM_singleton (e : Fin T.numEdges) (a : Fin T.n)
    (hits : List (Fin T.numEdges × ℝ)) :
    T.rightRayPopM e [a] hits = pure ([a], hits) := by rfl

/-- Unfolding of `rightRayPopM` on a stack of length at least 2. -/
theorem rightRayPopM_cons_cons (e : Fin T.numEdges) (s₀ s₁ : Fin T.n) (rest : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ)) :
    T.rightRayPopM e (s₀ :: s₁ :: rest) hits = (do
      ✓
      if segSlope (T.leftVert e) (T.verts s₀) ≤ segSlope (T.verts s₀) (T.verts s₁) then
        let hits' :=
          if T.edgeSlope e < segSlope (T.verts s₀) (T.verts s₁) then
            (e, T.edgeRayHitX e s₀ s₁) :: hits
          else hits
        T.rightRayPopM e (s₁ :: rest) hits'
      else
        pure (s₀ :: s₁ :: rest, hits)) := by rfl

/-- Time, output-length, and monotonicity bounds for `rightRayPopM`. -/
lemma rightRayPopM_bounds (e : Fin T.numEdges) (stk : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ)) :
    (T.rightRayPopM e stk hits).time + ⟪T.rightRayPopM e stk hits⟫.1.length ≤ stk.length + 1 ∧
    ⟪T.rightRayPopM e stk hits⟫.2.length + ⟪T.rightRayPopM e stk hits⟫.1.length ≤
      hits.length + stk.length ∧
    (∀ h ∈ hits, h ∈ ⟪T.rightRayPopM e stk hits⟫.2) := by
  induction stk generalizing hits with
  | nil => simp [rightRayPopM]
  | cons s₀ tail ih =>
    cases tail with
    | nil => simp [rightRayPopM]
    | cons s₁ rest =>
      simp only [rightRayPopM, time_bind, time_tick, ret_bind]
      split_ifs with h1 h2
      · obtain ⟨ht, hl, hsub⟩ := ih ((e, T.edgeRayHitX e s₀ s₁) :: hits)
        simp only [List.length_cons] at ht hl ⊢
        exact ⟨by omega, by omega, fun x hx => hsub x (List.mem_cons_of_mem _ hx)⟩
      · obtain ⟨ht, hl, hsub⟩ := ih hits
        simp only [List.length_cons] at ht hl ⊢
        exact ⟨by omega, by omega, hsub⟩
      · simp only [time_pure, ret_pure, List.length_cons]
        exact ⟨by omega, by omega, fun _ hx => hx⟩

/-- Invariant preservation for the right upper-hull stack pop `rightRayPopM`. -/
lemma rightRayPopM_inv (e : Fin T.numEdges) (stk : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ))
    (hge : ∀ s ∈ stk, e.val + 1 ≤ s.val)
    (hpw : stk.Pairwise (· < ·))
    (hconc : ∀ l₁ x y z l₂, stk = l₁ ++ x :: y :: z :: l₂ →
      segSlope (T.verts y) (T.verts z) < segSlope (T.verts x) (T.verts y))
    (hdom : ∀ w : Fin T.n, e.val + 1 ≤ w.val →
      (∀ s₀ rest, stk = s₀ :: rest → w < s₀ →
        segSlope (T.leftVert e) (T.verts w) ≤ segSlope (T.leftVert e) (T.verts s₀)) ∧
      (∀ s₀ rest, stk = s₀ :: rest → s₀ ≤ w →
        w ∈ stk ∨ ∃ l₁ x y l₂, stk = l₁ ++ x :: y :: l₂ ∧ x < w ∧ w < y ∧
          segSlope (T.verts x) (T.verts w) ≤ segSlope (T.verts x) (T.verts y)))
    (hne : stk ≠ []) :
    let stk' := ⟪T.rightRayPopM e stk hits⟫.1
    T.UpperHullRightInv e.val (T.leftIdx e :: stk') := by
  induction stk generalizing hits with
  | nil => exact (hne rfl).elim
  | cons s₀ tail ih =>
    cases tail with
    | nil =>
      simp only [rightRayPopM, ret_pure]
      have he_lt : T.leftIdx e < s₀ := by
        change e.val < s₀.val; have := hge s₀ List.mem_cons_self; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact le_rfl
        · have := hge s hs'; omega
      · simp [he_lt]
      · intro l₁ x y z l₂ h
        have := congrArg List.length h; simp at this; omega
      · intro w hw
        rcases hw.eq_or_lt with heq | hlt
        · left; have hw' : w = T.leftIdx e := Fin.ext heq.symm; rw [hw']; exact List.mem_cons_self
        · have hw1 : e.val + 1 ≤ w.val := hlt
          rcases lt_or_ge w s₀ with hws | hsw
          · right
            refine ⟨[], T.leftIdx e, s₀, [], rfl, hlt, hws, ?_⟩
            rw [← T.leftVert_eq]
            exact (hdom w hw1).1 s₀ [] rfl hws
          · rcases (hdom w hw1).2 s₀ [] rfl hsw with hm | ⟨l₁, x, y, l₂, h, _⟩
            · left; exact List.mem_cons_of_mem _ hm
            · exfalso; have := congrArg List.length h; simp at this; omega
    | cons s₁ rest =>
      simp only [rightRayPopM, ret_bind]
      have hs01 : s₀ < s₁ := (List.pairwise_cons.mp hpw).1 s₁ List.mem_cons_self
      have he_s0 : T.leftIdx e < s₀ := by
        change e.val < s₀.val; have := hge s₀ List.mem_cons_self; omega
      by_cases hpop : segSlope (T.leftVert e) (T.verts s₀) ≤ segSlope (T.verts s₀) (T.verts s₁)
      · simp only [hpop, ↓reduceIte]
        have htr := segSlope_le_of_trans
          (by rw [T.leftVert_eq]; exact T.strictMono_x he_s0) (T.strictMono_x hs01) hpop
        have hdom' : ∀ w : Fin T.n, e.val + 1 ≤ w.val →
            (∀ a rs, s₁ :: rest = a :: rs → w < a →
              segSlope (T.leftVert e) (T.verts w) ≤ segSlope (T.leftVert e) (T.verts a)) ∧
            (∀ a rs, s₁ :: rest = a :: rs → a ≤ w →
              w ∈ s₁ :: rest ∨ ∃ l₁ x y l₂, s₁ :: rest = l₁ ++ x :: y :: l₂ ∧ x < w ∧ w < y ∧
                segSlope (T.verts x) (T.verts w) ≤ segSlope (T.verts x) (T.verts y)) := by
          intro w hw
          constructor
          · intro a rs heq hwa
            cases heq
            rcases lt_trichotomy w s₀ with hlt | rfl | hgt
            · exact ((hdom w hw).1 s₀ (s₁ :: rest) rfl hlt).trans htr.1
            · exact htr.1
            · rcases (hdom w hw).2 s₀ (s₁ :: rest) rfl hgt.le with hm | ⟨l₁, x, y, l₂, hl, hxw, hwy,
              hbl⟩
              · rcases List.mem_cons.mp hm with rfl | hm'
                · exact (hgt.ne rfl).elim
                · have : s₁ ≤ w := by
                    rcases List.mem_cons.mp hm' with rfl | hm''
                    · exact le_rfl
                    · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 w hm'').le
                  exact (this.not_gt hwa).elim
              · cases l₁ with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at hl
                  obtain ⟨rfl, rfl, _⟩ := hl
                  have hmax := segSlope_mid_le_max (p := T.leftVert e)
                    (by rw [T.leftVert_eq]; exact T.strictMono_x he_s0)
                    (T.strictMono_x hxw) (T.strictMono_x hwy) hbl
                  exact hmax.trans (max_le htr.1 le_rfl)
                | cons u l₁' =>
                  simp only [List.cons_append, List.cons.injEq] at hl
                  obtain ⟨rfl, hl'⟩ := hl
                  have hs1_le_x : s₁ ≤ x := by
                    have hx_mem : x ∈ s₁ :: rest := by rw [hl']; simp
                    rcases List.mem_cons.mp hx_mem with rfl | hx'
                    · exact le_rfl
                    · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 x hx').le
                  exact ((hs1_le_x.trans_lt hxw).not_gt hwa).elim
          · intro a rs heq haw
            cases heq
            rcases (hdom w hw).2 s₀ (s₁ :: rest) rfl (hs01.le.trans haw) with
                hm | ⟨l₁, x, y, l₂, hl, hxw, hwy, hbl⟩
            · left
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact ((hs01.trans_le haw).ne rfl).elim
              · exact hm'
            · right
              cases l₁ with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at hl
                obtain ⟨rfl, rfl, _⟩ := hl
                exact (hwy.not_ge haw).elim
              | cons u l₁' =>
                simp only [List.cons_append, List.cons.injEq] at hl
                obtain ⟨rfl, hl'⟩ := hl
                exact ⟨l₁', x, y, l₂, hl', hxw, hwy, hbl⟩
        exact ih _ (fun s hs => hge s (List.mem_cons_of_mem _ hs))
          (List.pairwise_cons.mp hpw).2
          (fun l₁ x y z l₂ h => hconc (s₀ :: l₁) x y z l₂ (by simpa using congrArg (s₀ :: ·) h))
          hdom' (List.cons_ne_nil _ _)
      · simp only [hpop, ↓reduceIte, ret_pure]
        have hgt := not_le.mp hpop
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact le_rfl
          · have := hge s hs'; omega
        · rw [List.pairwise_cons]
          exact ⟨fun s hs => by change e.val < s.val; have := hge s hs; omega, hpw⟩
        · intro l₁ x y z l₂ h
          cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl, rfl, _⟩ := h
            rwa [← T.leftVert_eq]
          | cons u l₁' =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact hconc l₁' x y z l₂ h.2
        · intro w hw
          rcases hw.eq_or_lt with heq | hlt
          · left; have hw' : w = T.leftIdx e := Fin.ext heq.symm; rw [hw']; exact List.mem_cons_self
          · rcases lt_or_ge w s₀ with hws | hsw
            · right
              refine ⟨[], T.leftIdx e, s₀, s₁ :: rest, rfl, hlt, hws, ?_⟩
              rw [← T.leftVert_eq]; exact (hdom w hlt).1 s₀ (s₁ :: rest) rfl hws
            · rcases (hdom w hlt).2 s₀ (s₁ :: rest) rfl hsw with hm | ⟨l₁, x, y, l₂, hl, hxw, hwy,
              hbl⟩
              · left; exact List.mem_cons_of_mem _ hm
              · right; exact ⟨T.leftIdx e :: l₁, x, y, l₂,
                by simpa using congrArg (T.leftIdx e :: ·) hl,
                  hxw, hwy, hbl⟩

/-- Right-to-left loop emitting all SPT backward-ray hits across edges `e = k - 1, ..., 0`. -/
noncomputable def rightRayAuxM :
    (k : ℕ) → k ≤ T.numEdges → List (Fin T.n) → List (Fin T.numEdges × ℝ) →
      TimeM ℕ (List (Fin T.n) × List (Fin T.numEdges × ℝ))
  | 0, _, stk, hits => pure (stk, hits)
  | j + 1, hj, stk, hits => do
    ✓
    let e : Fin T.numEdges := ⟨j, by omega⟩
    let (stk', hits') ← T.rightRayPopM e stk hits
    rightRayAuxM j (by omega) (T.leftIdx e :: stk') hits'

/-- $O(n)$-time algorithm computing at most $n$ SPT backward-ray hit points `(e, qx)` from
$\mathsf{S}_n$ (`main.tex:897-905`). -/
noncomputable def computeRightRayHitsM : TimeM ℕ (List (Fin T.numEdges × ℝ)) := do
  let res ← T.rightRayAuxM T.numEdges le_rfl [T.lastIdx] []
  pure res.2

private lemma rightRayAuxM_bounds (k : ℕ) (hk : k ≤ T.numEdges) (stk : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ)) :
    (T.rightRayAuxM k hk stk hits).time + ⟪T.rightRayAuxM k hk stk hits⟫.1.length ≤
      stk.length + 3 * k ∧
    ⟪T.rightRayAuxM k hk stk hits⟫.2.length + ⟪T.rightRayAuxM k hk stk hits⟫.1.length ≤
      hits.length + stk.length + k ∧
    (∀ h ∈ hits, h ∈ ⟪T.rightRayAuxM k hk stk hits⟫.2) := by
  induction k generalizing stk hits with
  | zero => simp [rightRayAuxM]
  | succ j ih =>
    simp only [rightRayAuxM, time_bind, time_tick, ret_bind]
    set e : Fin T.numEdges := ⟨j, by omega⟩
    obtain ⟨ht1, hl1, hsub1⟩ := T.rightRayPopM_bounds e stk hits
    set res1 := ⟪T.rightRayPopM e stk hits⟫
    obtain ⟨ht2, hl2, hsub2⟩ := ih (by omega) (T.leftIdx e :: res1.1) res1.2
    simp only [List.length_cons] at ht2 hl2
    exact ⟨by omega, by omega, fun x hx => hsub2 x (hsub1 x hx)⟩

/-- `computeRightRayHitsM` runs in at most `4 * T.n` ticks. -/
theorem computeRightRayHitsM_time : (T.computeRightRayHitsM).time ≤ 4 * T.n := by
  unfold computeRightRayHitsM
  simp only [time_bind, time_pure]
  have h := (T.rightRayAuxM_bounds T.numEdges le_rfl [T.lastIdx] []).1
  have hne : T.numEdges = T.n - 1 := rfl
  have := T.hn
  simp only [List.length_singleton] at h; omega

/-- `computeRightRayHitsM` outputs at most `T.n` ray-hit pairs. -/
theorem computeRightRayHitsM_length_le : ⟪T.computeRightRayHitsM⟫.length ≤ T.n := by
  unfold computeRightRayHitsM
  simp only [ret_bind, ret_pure]
  have h := (T.rightRayAuxM_bounds T.numEdges le_rfl [T.lastIdx] []).2.1
  have hne : T.numEdges = T.n - 1 := rfl
  have := T.hn
  simp only [List.length_nil, List.length_singleton, zero_add] at h; omega

private lemma rightRayPopM_emits_of_split (e : Fin T.numEdges) (a' b' : Fin T.n)
    (l₁ l₂ : List (Fin T.n)) (hits : List (Fin T.numEdges × ℝ))
    (hge : ∀ s ∈ l₁ ++ a' :: b' :: l₂, e.val + 1 ≤ s.val)
    (hpw : (l₁ ++ a' :: b' :: l₂).Pairwise (· < ·))
    (hconc : ∀ p₁ x y z p₂, l₁ ++ a' :: b' :: l₂ = p₁ ++ x :: y :: z :: p₂ →
      segSlope (T.verts y) (T.verts z) < segSlope (T.verts x) (T.verts y))
    (hL_above : ∀ w ∈ l₁, segSlope (T.leftVert e) (T.verts w) < segSlope (T.verts a') (T.verts b'))
    (hL_a' : segSlope (T.leftVert e) (T.verts a') < segSlope (T.verts a') (T.verts b'))
    (hw_below : ∀ w ∈ l₁, segSlope (T.verts a') (T.verts b') < segSlope (T.verts w) (T.verts a'))
    (hsl : T.edgeSlope e < segSlope (T.verts a') (T.verts b')) :
    (e, T.edgeRayHitX e a' b') ∈ ⟪T.rightRayPopM e (l₁ ++ a' :: b' :: l₂) hits⟫.2 := by
  induction l₁ generalizing hits with
  | nil =>
    simp only [List.nil_append, rightRayPopM, ret_bind]
    simp only [hL_a'.le, hsl, ↓reduceIte]
    exact (T.rightRayPopM_bounds e (b' :: l₂) ((e, T.edgeRayHitX e a' b') :: hits)).2.2 _
      List.mem_cons_self
  | cons w tail ih =>
    simp only [List.cons_append]
    have hnext : ∃ y rest, tail ++ a' :: b' :: l₂ = y :: rest ∧
        segSlope (T.verts w) (T.verts a') ≤ segSlope (T.verts w) (T.verts y) := by
      cases tail with
      | nil => exact ⟨a', b' :: l₂, rfl, le_rfl⟩
      | cons y tail' =>
        refine ⟨y, tail' ++ a' :: b' :: l₂, rfl, ?_⟩
        have hlt := T.concave_first_slope_gt_chord (w :: y :: (tail' ++ a' :: b' :: l₂))
          hpw hconc w y a' (tail' ++ a' :: b' :: l₂) rfl (by simp)
        exact hlt.le
    obtain ⟨y, rest, htail_eq, hwy_ge⟩ := hnext
    rw [htail_eq, rightRayPopM, ret_bind]
    have hpop : segSlope (T.leftVert e) (T.verts w) ≤ segSlope (T.verts w) (T.verts y) :=
      (hL_above w List.mem_cons_self).le.trans ((hw_below w List.mem_cons_self).le.trans hwy_ge)
    simp only [hpop, ↓reduceIte]
    rw [← htail_eq]
    exact ih _ (fun s hs => hge s (List.mem_cons_of_mem _ hs))
      (List.pairwise_cons.mp hpw).2
      (fun p₁ x y' z p₂ h => hconc (w :: p₁) x y' z p₂ (by simpa using congrArg (w :: ·) h))
      (fun u hu => hL_above u (List.mem_cons_of_mem _ hu))
      (fun u hu => hw_below u (List.mem_cons_of_mem _ hu))

/-- Exact completeness of `computeRightRayHitsM`: for any interior point `p ∈ T.edgeSeg e` where
two vertices `T.rightIdx e ≤ a < b` tie for the maximum slope `M = segSlope p v_a > T.edgeSlope e`
over all `w ≥ T.rightIdx e`, the pair `(e, p.1)` appears in `⟪T.computeRightRayHitsM⟫`. -/
theorem computeRightRayHitsM_complete {e : Fin T.numEdges} {p : ℝ × ℝ}
    (hp : p ∈ T.edgeSeg e) (hpL : (T.leftVert e).1 < p.1) (hpR : p.1 < (T.rightVert e).1)
    {a b : Fin T.n} (ha : T.rightIdx e ≤ a) (hab : a < b)
    (heq : segSlope p (T.verts a) = segSlope p (T.verts b))
    (hmax : ∀ w : Fin T.n, T.rightIdx e ≤ w →
      segSlope p (T.verts w) ≤ segSlope p (T.verts a))
    (hsl : T.edgeSlope e < segSlope p (T.verts a)) :
    (e, p.1) ∈ ⟪T.computeRightRayHitsM⟫ := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ T.numEdges) (stk : List (Fin T.n))
      (hits : List (Fin T.numEdges × ℝ)),
      T.UpperHullRightInv k stk → e.val < k →
      (e, p.1) ∈ ⟪T.rightRayAuxM k hk stk hits⟫.2 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ he; omega
    | succ j ih =>
      intro hk stk hits hinv he_lt
      simp only [rightRayAuxM, ret_bind]
      set e' : Fin T.numEdges := ⟨j, by omega⟩
      have hstk_ne : stk ≠ [] := by
        intro hnil
        have hlast := hinv.2.2.2 T.lastIdx (by
          change j + 1 ≤ T.n - 1; have : T.numEdges = T.n - 1 := rfl; omega)
        rw [hnil] at hlast
        rcases hlast with h1 | ⟨l₁, x, y, l₂, h2, _⟩
        · cases h1
        · cases l₁ <;> simp at h2
      have hinv' : T.UpperHullRightInv j (T.leftIdx e' :: ⟪T.rightRayPopM e' stk hits⟫.1) := by
        apply T.rightRayPopM_inv e' stk hits hinv.1 hinv.2.1 hinv.2.2.1 _ hstk_ne
        intro w hw
        refine ⟨fun s₀ rest hstk hws => ?_, fun s₀ rest hstk _ => hinv.2.2.2 w hw⟩
        rcases hinv.2.2.2 w hw with hm | ⟨l₁, x, y, l₂, hl, hxw, _⟩
        · rw [hstk] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact (hws.ne rfl).elim
          · exact (((List.pairwise_cons.mp (hstk ▸ hinv.2.1)).1 w hm').not_gt hws).elim
        · have hx_mem : x ∈ stk := by rw [hl]; simp
          rw [hstk] at hx_mem
          have hs0_le_x : s₀ ≤ x := by
            rcases List.mem_cons.mp hx_mem with rfl | hx'
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (hstk ▸ hinv.2.1)).1 x hx').le
          exact ((hs0_le_x.trans_lt hxw).not_gt hws).elim
      rcases (Nat.lt_succ_iff.mp he_lt).eq_or_lt with heq_j | hlt_j
      · have hee' : e' = e := Fin.ext heq_j.symm
        rw [hee']
        apply (T.rightRayAuxM_bounds j (by omega) _ _).2.2
        -- Find min `a'` and max `b'` attaining `M` over `w ≥ T.rightIdx e`.
        set M := segSlope p (T.verts a)
        set S : Finset (Fin T.n) := Finset.univ.filter
          (fun w => T.rightIdx e ≤ w ∧ segSlope p (T.verts w) = M)
        have haS : a ∈ S := by simp [S, ha, M]
        have hbS : b ∈ S := by simp [S, ha.trans hab.le, heq.symm, M]
        have hSne : S.Nonempty := ⟨a, haS⟩
        set a' := S.min' hSne
        set b' := S.max' hSne
        have ha'_mem := (Finset.mem_filter.mp (S.min'_mem hSne)).2
        have hb'_mem := (Finset.mem_filter.mp (S.max'_mem hSne)).2
        have ha'_lt_b' : a' < b' :=
          (S.min'_le a haS).trans_lt (hab.trans_le (S.le_max' b hbS))
        have hpa' : p.1 < (T.verts a').1 := hpR.trans_le (by
          rw [T.rightVert_eq]; exact T.strictMono_x.monotone ha'_mem.1)
        have hpb' : p.1 < (T.verts b').1 := hpa'.trans (T.strictMono_x ha'_lt_b')
        have hab_slope : segSlope (T.verts a') (T.verts b') = M := by
          have d1 : 0 < (T.verts a').1 - p.1 := sub_pos.mpr hpa'
          have d2 : 0 < (T.verts b').1 - p.1 := sub_pos.mpr hpb'
          have d3 : 0 < (T.verts b').1 - (T.verts a').1 := sub_pos.mpr (T.strictMono_x ha'_lt_b')
          have h1 := ha'_mem.2; have h2 := hb'_mem.2
          rw [segSlope_eq, div_eq_iff d1.ne'] at h1
          rw [segSlope_eq, div_eq_iff d2.ne'] at h2
          rw [segSlope_eq, div_eq_iff d3.ne']; linarith
        have hstk_dom := hinv.2.2.2
        have ha'_in : a' ∈ stk := by
          rcases hstk_dom a' (by rw [← heq_j]; exact ha'_mem.1) with
              hm | ⟨l₁, x, y, l₂, hl, hxa, hay, hbl⟩
          · exact hm
          · exfalso
            have hx_ge : T.rightIdx e ≤ x := by
              change e.val + 1 ≤ x.val; rw [heq_j]; exact hinv.1 x (by rw [hl]; simp)
            have hy_ge : T.rightIdx e ≤ y := ha'_mem.1.trans hay.le
            have hx_lt : segSlope p (T.verts x) < M :=
              lt_of_le_of_ne (hmax x hx_ge) fun hxm =>
                hxa.not_ge (S.min'_le x (by simp [S, hx_ge, hxm]))
            have hpx : p.1 < (T.verts x).1 :=
              hpR.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hx_ge)
            exact (segSlope_mid_lt_of_lt_le hpx (T.strictMono_x hxa) (T.strictMono_x hay) hbl
              hx_lt (hmax y hy_ge)).ne ha'_mem.2
        have hb'_in : b' ∈ stk := by
          rcases hstk_dom b' (by rw [← heq_j]; exact hb'_mem.1) with
              hm | ⟨l₁, x, y, l₂, hl, hxb, hby, hbl⟩
          · exact hm
          · exfalso
            have hx_ge : T.rightIdx e ≤ x := by
              change e.val + 1 ≤ x.val; rw [heq_j]; exact hinv.1 x (by rw [hl]; simp)
            have hy_ge : T.rightIdx e ≤ y := hb'_mem.1.trans hby.le
            have hy_lt : segSlope p (T.verts y) < M :=
              lt_of_le_of_ne (hmax y hy_ge) fun hym =>
                hby.not_ge (S.le_max' y (by simp [S, hy_ge, hym]))
            have hpx : p.1 < (T.verts x).1 :=
              hpR.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hx_ge)
            exact (segSlope_mid_lt_of_le_lt hpx (T.strictMono_x hxb) (T.strictMono_x hby) hbl
              (hmax x hx_ge) hy_lt).ne hb'_mem.2
        -- Show `a'` and `b'` are adjacent in `stk`!
        obtain ⟨l₁, l_after, hstk_a⟩ := List.append_of_mem ha'_in
        have hb'_after : b' ∈ l_after := by
          have hb_m : b' ∈ l₁ ++ a' :: l_after := hstk_a ▸ hb'_in
          rcases List.mem_append.mp hb_m with hb1 | hb2
          · exfalso
            have hpw' := hstk_a ▸ hinv.2.1
            have : b' < a' := (List.pairwise_append.mp hpw').2.2 b' hb1 a' List.mem_cons_self
            exact ha'_lt_b'.not_gt this
          · rcases List.mem_cons.mp hb2 with heq | hb3
            · exact (ha'_lt_b'.ne heq.symm).elim
            · exact hb3
        cases h_la : l_after with
        | nil => rw [h_la] at hb'_after; cases hb'_after
        | cons c l₂ =>
          rw [h_la] at hb'_after hstk_a
          have hcb : c = b' := by
            rcases List.mem_cons.mp hb'_after with rfl | hb2
            · rfl
            · exfalso
              have hpw_suf : (a' :: c :: l₂).Pairwise (· < ·) :=
                (List.pairwise_append.mp (hstk_a ▸ hinv.2.1)).2.1
              have hconc_suf : ∀ p₁ x y z p₂, a' :: c :: l₂ = p₁ ++ x :: y :: z :: p₂ →
                  segSlope (T.verts y) (T.verts z) < segSlope (T.verts x) (T.verts y) :=
                fun p₁ x y z p₂ h => hinv.2.2.1 (l₁ ++ p₁) x y z p₂
                  (by rw [hstk_a, List.append_assoc, h])
              have hgt := T.concave_first_slope_gt_chord (a' :: c :: l₂) hpw_suf hconc_suf
                a' c b' l₂ rfl hb2
              rw [hab_slope] at hgt
              have hac : a' < c := (List.pairwise_cons.mp hpw_suf).1 c List.mem_cons_self
              have hpc_gt : M < segSlope p (T.verts c) := by
                have d1 : 0 < (T.verts a').1 - p.1 := sub_pos.mpr hpa'
                have d2 : 0 < (T.verts c).1 - (T.verts a').1 := sub_pos.mpr (T.strictMono_x hac)
                have d3 : 0 < (T.verts c).1 - p.1 := sub_pos.mpr (hpa'.trans (T.strictMono_x hac))
                have h1 := ha'_mem.2
                rw [segSlope_eq, div_eq_iff d1.ne'] at h1
                rw [segSlope_eq, lt_div_iff₀ d2] at hgt
                rw [segSlope_eq, lt_div_iff₀ d3]; linarith
              exact hpc_gt.not_ge (hmax c (ha'_mem.1.trans hac.le))
          subst hcb
          have hp1_eq : T.edgeRayHitX e a' b' = p.1 :=
            T.edgeRayHitX_eq_of_collinear hp hpa' ha'_lt_b' (ha'_mem.2.trans hab_slope.symm)
              (hab_slope.symm ▸ hsl)
          rw [← hp1_eq, hstk_a]
          have hL_above_p : (T.leftVert e).2 > p.2 - M * (p.1 - (T.leftVert e).1) := by
            have hp' := (T.mem_edgeSeg_iff e p).mp hp
            have hpy : p.2 - (T.leftVert e).2 = T.edgeSlope e * (p.1 - (T.leftVert e).1) := by
              rw [hp'.2.2, T.edgeLine_eq]; ring
            nlinarith [sub_pos.mpr hpL]
          apply T.rightRayPopM_emits_of_split e a' b' l₁ l₂ hits
            (by rw [← hstk_a, heq_j]; exact hinv.1)
            (hstk_a ▸ hinv.2.1) (hstk_a ▸ hinv.2.2.1)
          · intro w hw
            have hwa' : w < a' :=
              (List.pairwise_append.mp (hstk_a ▸ hinv.2.1)).2.2 w hw a' List.mem_cons_self
            have hw_ge : T.rightIdx e ≤ w := by
              change e.val + 1 ≤ w.val; rw [heq_j]; exact hinv.1 w (by rw [hstk_a]; simp [hw])
            have hw_lt : segSlope p (T.verts w) < M :=
              lt_of_le_of_ne (hmax w hw_ge) fun hwm =>
                hwa'.not_ge (S.min'_le w (by simp [S, hw_ge, hwm]))
            have hpw_x : p.1 < (T.verts w).1 :=
              hpR.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hw_ge)
            rw [hab_slope, segSlope_eq, div_lt_iff₀ (sub_pos.mpr (hpL.trans hpw_x))]
            rw [segSlope_eq, div_lt_iff₀ (sub_pos.mpr hpw_x)] at hw_lt
            linarith
          · rw [hab_slope, segSlope_eq, div_lt_iff₀ (sub_pos.mpr (hpL.trans hpa'))]
            have h1 := ha'_mem.2
            rw [segSlope_eq, div_eq_iff (sub_pos.mpr hpa').ne'] at h1
            linarith
          · intro w hw
            have hwa' : w < a' :=
              (List.pairwise_append.mp (hstk_a ▸ hinv.2.1)).2.2 w hw a' List.mem_cons_self
            have hw_ge : T.rightIdx e ≤ w := by
              change e.val + 1 ≤ w.val; rw [heq_j]; exact hinv.1 w (by rw [hstk_a]; simp [hw])
            have hw_lt : segSlope p (T.verts w) < M :=
              lt_of_le_of_ne (hmax w hw_ge) fun hwm =>
                hwa'.not_ge (S.min'_le w (by simp [S, hw_ge, hwm]))
            have hpw_x : p.1 < (T.verts w).1 :=
              hpR.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hw_ge)
            rw [hab_slope, segSlope_eq, lt_div_iff₀ (sub_pos.mpr (T.strictMono_x hwa'))]
            rw [segSlope_eq, div_lt_iff₀ (sub_pos.mpr hpw_x)] at hw_lt
            have h1 := ha'_mem.2
            rw [segSlope_eq, div_eq_iff (sub_pos.mpr hpa').ne'] at h1
            linarith
          · rw [hab_slope]; exact hsl
      · exact ih (by omega) _ _ hinv' hlt_j
  unfold computeRightRayHitsM
  simp only [ret_bind, ret_pure]
  apply hgen T.numEdges le_rfl [T.lastIdx] [] _ e.isLt
  refine ⟨fun s hs => by rw [List.mem_singleton.mp hs]; rfl, by simp, fun l₁ x y z l₂ h => by
    exfalso; have := congrArg List.length h; simp at this; omega, fun w hw => by
      left; simp only [List.mem_singleton]
      exact Fin.ext (by have := w.isLt; change T.n - 1 ≤ w.val at hw; simp [lastIdx_val]; omega)⟩

/-! ### Symmetric left-to-right upper convex hull and $O(n)$ ray-hit extractor -/

/-- Exact upper-convex-hull invariant on the prefix `{w : Fin T.n | w.val ≤ k}`:
`stk` is strictly decreasing (`head = k`, ..., `last = 0`), strictly concave in `revSlope`, and
dominates every vertex `w ≤ k` via an adjacent hull edge. -/
def UpperHullLeftInv (k : ℕ) (stk : List (Fin T.n)) : Prop :=
  (∀ s ∈ stk, s.val ≤ k) ∧
  stk.Pairwise (· > ·) ∧
  (∀ l₁ x y z l₂, stk = l₁ ++ x :: y :: z :: l₂ →
    revSlope (T.verts y) (T.verts z) < revSlope (T.verts x) (T.verts y)) ∧
  (∀ w : Fin T.n, w.val ≤ k →
    w ∈ stk ∨ ∃ l₁ x y l₂, stk = l₁ ++ x :: y :: l₂ ∧ y < w ∧ w < x ∧
      revSlope (T.verts x) (T.verts w) ≤ revSlope (T.verts x) (T.verts y))

/-- Unfolding characterization of `UpperHullLeftInv`. -/
theorem upperHullLeftInv_iff (k : ℕ) (stk : List (Fin T.n)) :
    T.UpperHullLeftInv k stk ↔
      (∀ s ∈ stk, s.val ≤ k) ∧
      stk.Pairwise (· > ·) ∧
      (∀ l₁ x y z l₂, stk = l₁ ++ x :: y :: z :: l₂ →
        revSlope (T.verts y) (T.verts z) < revSlope (T.verts x) (T.verts y)) ∧
      (∀ w : Fin T.n, w.val ≤ k →
        w ∈ stk ∨ ∃ l₁ x y l₂, stk = l₁ ++ x :: y :: l₂ ∧ y < w ∧ w < x ∧
          revSlope (T.verts x) (T.verts w) ≤ revSlope (T.verts x) (T.verts y)) := by rfl

private lemma revSlope_eq_segSlope_neg (p q : ℝ × ℝ) :
    revSlope p q = segSlope (-p.1, p.2) (-q.1, q.2) := by
  rw [revSlope_eq, segSlope_eq]; ring_nf

/-- A point below the chord `a--b` (with `b.1 < w.1 < a.1 < p.1`) has reverse slope from `p`
bounded by the endpoints. -/
lemma revSlope_mid_le_max {p a w b : ℝ × ℝ}
    (hpa : a.1 < p.1) (haw : w.1 < a.1) (hwb : b.1 < w.1)
    (hbelow : revSlope a w ≤ revSlope a b) :
    revSlope p w ≤ max (revSlope p a) (revSlope p b) := by
  simp only [revSlope_eq_segSlope_neg] at hbelow ⊢
  exact segSlope_mid_le_max (neg_lt_neg hpa) (neg_lt_neg haw) (neg_lt_neg hwb) hbelow

private lemma revSlope_mid_lt_of_lt_le {p a w b : ℝ × ℝ}
    (hpa : a.1 < p.1) (haw : w.1 < a.1) (hwb : b.1 < w.1)
    (hbelow : revSlope a w ≤ revSlope a b) {M : ℝ}
    (h1 : revSlope p a < M) (h2 : revSlope p b ≤ M) :
    revSlope p w < M := by
  simp only [revSlope_eq_segSlope_neg] at hbelow h1 h2 ⊢
  exact segSlope_mid_lt_of_lt_le (neg_lt_neg hpa) (neg_lt_neg haw) (neg_lt_neg hwb) hbelow h1 h2

private lemma revSlope_mid_lt_of_le_lt {p a w b : ℝ × ℝ}
    (hpa : a.1 < p.1) (haw : w.1 < a.1) (hwb : b.1 < w.1)
    (hbelow : revSlope a w ≤ revSlope a b) {M : ℝ}
    (h1 : revSlope p a ≤ M) (h2 : revSlope p b < M) :
    revSlope p w < M := by
  simp only [revSlope_eq_segSlope_neg] at hbelow h1 h2 ⊢
  exact segSlope_mid_lt_of_le_lt (neg_lt_neg hpa) (neg_lt_neg haw) (neg_lt_neg hwb) hbelow h1 h2

private lemma revSlope_le_of_trans {a b c : ℝ × ℝ} (hab : b.1 < a.1) (hbc : c.1 < b.1)
    (hle : revSlope a b ≤ revSlope b c) :
    revSlope a b ≤ revSlope a c ∧ revSlope a c ≤ revSlope b c := by
  have d1 : 0 < a.1 - b.1 := sub_pos.mpr hab
  have d2 : 0 < b.1 - c.1 := sub_pos.mpr hbc
  have d3 : 0 < a.1 - c.1 := sub_pos.mpr (hbc.trans hab)
  rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ d1 d2] at hle
  exact ⟨by rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ d1 d3]; nlinarith,
    by rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ d3 d2]; nlinarith⟩

private lemma revSlope_lt_of_trans {a b c : ℝ × ℝ} (hab : b.1 < a.1) (hbc : c.1 < b.1)
    (hlt : revSlope b c < revSlope a b) :
    revSlope a c < revSlope a b ∧ revSlope b c < revSlope a c := by
  have d1 : 0 < a.1 - b.1 := sub_pos.mpr hab
  have d2 : 0 < b.1 - c.1 := sub_pos.mpr hbc
  have d3 : 0 < a.1 - c.1 := sub_pos.mpr (hbc.trans hab)
  rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d2 d1] at hlt
  exact ⟨by rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d3 d1]; nlinarith,
    by rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d2 d3]; nlinarith⟩

private lemma concave_left_first_slope_gt_chord :
    ∀ (l : List (Fin T.n)), l.Pairwise (· > ·) →
      (∀ l₁ x y z l₂, l = l₁ ++ x :: y :: z :: l₂ →
        revSlope (T.verts y) (T.verts z) < revSlope (T.verts x) (T.verts y)) →
      ∀ a c b rest, l = a :: c :: rest → b ∈ rest →
        revSlope (T.verts a) (T.verts b) < revSlope (T.verts a) (T.verts c) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons a tail ih =>
    intro hpw hconc a' c b rest heq hb
    cases heq
    have hca : c < a := (List.pairwise_cons.mp hpw).1 c List.mem_cons_self
    cases rest with
    | nil => cases hb
    | cons d rest' =>
      have hdc : d < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 d
        List.mem_cons_self
      have h1 : revSlope (T.verts c) (T.verts d) < revSlope (T.verts a) (T.verts c) :=
        hconc [] a c d rest' rfl
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (revSlope_lt_of_trans (T.strictMono_x hca) (T.strictMono_x hdc) h1).1
      · have hpw' : (c :: d :: rest').Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
        have hconc' : ∀ l₁ x y z l₂, c :: d :: rest' = l₁ ++ x :: y :: z :: l₂ →
            revSlope (T.verts y) (T.verts z) < revSlope (T.verts x) (T.verts y) :=
          fun l₁ x y z l₂ h => hconc (a :: l₁) x y z l₂ (by simpa using congrArg (a :: ·) h)
        have hcb := ih hpw' hconc' c d b rest' rfl hb'
        have hbc_idx : b < c := (List.pairwise_cons.mp hpw').1 b (List.mem_cons_of_mem d hb')
        exact (revSlope_lt_of_trans (T.strictMono_x hca) (T.strictMono_x hbc_idx) (hcb.trans h1)).1

/-- Intersection $x$-coordinate of the line through `T.verts a`, `T.verts b` (`b < a`) with the line
of edge `e`. -/
noncomputable def edgeLeftRayHitX (e : Fin T.numEdges) (a b : Fin T.n) : ℝ :=
  let s := -revSlope (T.verts a) (T.verts b)
  let m := T.edgeSlope e
  ((T.leftVert e).2 - m * (T.leftVert e).1 - ((T.verts a).2 - s * (T.verts a).1)) / (s - m)

private lemma edgeLeftRayHitX_eq_of_collinear {e : Fin T.numEdges} {p : ℝ × ℝ} {a b : Fin T.n}
    (hp : p ∈ T.edgeSeg e) (hap : (T.verts a).1 < p.1) (_hba : b < a)
    (hcol : revSlope p (T.verts a) = revSlope (T.verts a) (T.verts b))
    (hsl : -T.edgeSlope e < revSlope (T.verts a) (T.verts b)) :
    T.edgeLeftRayHitX e a b = p.1 := by
  have hp' := (T.mem_edgeSeg_iff e p).mp hp
  unfold edgeLeftRayHitX
  set s := -revSlope (T.verts a) (T.verts b)
  set m := T.edgeSlope e
  have hsm : s - m ≠ 0 := (by dsimp [s, m]; linarith : s - m < 0).ne
  have h1 : p.2 = (T.leftVert e).2 + m * (p.1 - (T.leftVert e).1) := by
    rw [hp'.2.2, T.edgeLine_eq]
  have h2 : (T.verts a).2 - p.2 = (-s) * (p.1 - (T.verts a).1) := by
    dsimp [s]; rw [neg_neg, ← hcol, revSlope_eq, div_mul_cancel₀ _ (sub_pos.mpr hap).ne']
  rw [div_eq_iff hsm]; linarith

/-- Pop step of the left-to-right upper-hull stack for edge `e`. -/
noncomputable def leftRayPopM (e : Fin T.numEdges) :
    List (Fin T.n) → List (Fin T.numEdges × ℝ) →
      TimeM ℕ (List (Fin T.n) × List (Fin T.numEdges × ℝ))
  | s₀ :: s₁ :: rest, hits => do
    ✓
    if revSlope (T.rightVert e) (T.verts s₀) ≤ revSlope (T.verts s₀) (T.verts s₁) then
      let hits' :=
        if -T.edgeSlope e < revSlope (T.verts s₀) (T.verts s₁) then
          (e, T.edgeLeftRayHitX e s₀ s₁) :: hits
        else hits
      leftRayPopM e (s₁ :: rest) hits'
    else
      pure (s₀ :: s₁ :: rest, hits)
  | stk, hits => pure (stk, hits)

/-- Unfolding of `leftRayPopM` on the empty stack. -/
theorem leftRayPopM_nil (e : Fin T.numEdges) (hits : List (Fin T.numEdges × ℝ)) :
    T.leftRayPopM e [] hits = pure ([], hits) := by rfl

/-- Unfolding of `leftRayPopM` on a singleton stack. -/
theorem leftRayPopM_singleton (e : Fin T.numEdges) (a : Fin T.n)
    (hits : List (Fin T.numEdges × ℝ)) :
    T.leftRayPopM e [a] hits = pure ([a], hits) := by rfl

/-- Unfolding of `leftRayPopM` on a stack of length at least 2. -/
theorem leftRayPopM_cons_cons (e : Fin T.numEdges) (s₀ s₁ : Fin T.n) (rest : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ)) :
    T.leftRayPopM e (s₀ :: s₁ :: rest) hits = (do
      ✓
      if revSlope (T.rightVert e) (T.verts s₀) ≤ revSlope (T.verts s₀) (T.verts s₁) then
        let hits' :=
          if -T.edgeSlope e < revSlope (T.verts s₀) (T.verts s₁) then
            (e, T.edgeLeftRayHitX e s₀ s₁) :: hits
          else hits
        T.leftRayPopM e (s₁ :: rest) hits'
      else
        pure (s₀ :: s₁ :: rest, hits)) := by rfl

/-- Time, output-length, and monotonicity bounds for `leftRayPopM`. -/
lemma leftRayPopM_bounds (e : Fin T.numEdges) (stk : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ)) :
    (T.leftRayPopM e stk hits).time + ⟪T.leftRayPopM e stk hits⟫.1.length ≤ stk.length + 1 ∧
    ⟪T.leftRayPopM e stk hits⟫.2.length + ⟪T.leftRayPopM e stk hits⟫.1.length ≤
      hits.length + stk.length ∧
    (∀ h ∈ hits, h ∈ ⟪T.leftRayPopM e stk hits⟫.2) := by
  induction stk generalizing hits with
  | nil => simp [leftRayPopM]
  | cons s₀ tail ih =>
    cases tail with
    | nil => simp [leftRayPopM]
    | cons s₁ rest =>
      simp only [leftRayPopM, time_bind, time_tick, ret_bind]
      split_ifs with h1 h2
      · obtain ⟨ht, hl, hsub⟩ := ih ((e, T.edgeLeftRayHitX e s₀ s₁) :: hits)
        simp only [List.length_cons] at ht hl ⊢
        exact ⟨by omega, by omega, fun x hx => hsub x (List.mem_cons_of_mem _ hx)⟩
      · obtain ⟨ht, hl, hsub⟩ := ih hits
        simp only [List.length_cons] at ht hl ⊢
        exact ⟨by omega, by omega, hsub⟩
      · simp only [time_pure, ret_pure, List.length_cons]
        exact ⟨by omega, by omega, fun _ hx => hx⟩

/-- Invariant preservation for the left upper-hull stack pop `leftRayPopM`. -/
lemma leftRayPopM_inv (e : Fin T.numEdges) (stk : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ))
    (hle : ∀ s ∈ stk, s.val ≤ e.val)
    (hpw : stk.Pairwise (· > ·))
    (hconc : ∀ l₁ x y z l₂, stk = l₁ ++ x :: y :: z :: l₂ →
      revSlope (T.verts y) (T.verts z) < revSlope (T.verts x) (T.verts y))
    (hdom : ∀ w : Fin T.n, w.val ≤ e.val →
      (∀ s₀ rest, stk = s₀ :: rest → s₀ < w →
        revSlope (T.rightVert e) (T.verts w) ≤ revSlope (T.rightVert e) (T.verts s₀)) ∧
      (∀ s₀ rest, stk = s₀ :: rest → w ≤ s₀ →
        w ∈ stk ∨ ∃ l₁ x y l₂, stk = l₁ ++ x :: y :: l₂ ∧ y < w ∧ w < x ∧
          revSlope (T.verts x) (T.verts w) ≤ revSlope (T.verts x) (T.verts y)))
    (hne : stk ≠ []) :
    T.UpperHullLeftInv (e.val + 1) (T.rightIdx e :: ⟪T.leftRayPopM e stk hits⟫.1) := by
  induction stk generalizing hits with
  | nil => exact (hne rfl).elim
  | cons s₀ tail ih =>
    cases tail with
    | nil =>
      simp only [leftRayPopM, ret_pure]
      have hs0_lt : s₀ < T.rightIdx e := by
        change s₀.val < e.val + 1; have := hle s₀ List.mem_cons_self; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact le_rfl
        · have := hle s hs'; omega
      · simp [hs0_lt]
      · intro l₁ x y z l₂ h; exfalso; have := congrArg List.length h; simp at this; omega
      · intro w hw
        rcases hw.eq_or_lt with heq | hlt
        · left
          have hw' : w = T.rightIdx e := Fin.ext (by change w.val = e.val + 1; exact heq)
          rw [hw']; exact List.mem_cons_self
        · have hw0 : w.val ≤ e.val := by omega
          rcases lt_or_ge s₀ w with hsw | hws
          · right
            refine ⟨[], T.rightIdx e, s₀, [], rfl, hsw, hlt, ?_⟩
            rw [← T.rightVert_eq]; exact (hdom w hw0).1 s₀ [] rfl hsw
          · rcases (hdom w hw0).2 s₀ [] rfl hws with hm | ⟨l₁, x, y, l₂, h, _⟩
            · left; exact List.mem_cons_of_mem _ hm
            · exfalso; have := congrArg List.length h; simp at this; omega
    | cons s₁ rest =>
      simp only [leftRayPopM, ret_bind]
      have hs10 : s₁ < s₀ := (List.pairwise_cons.mp hpw).1 s₁ List.mem_cons_self
      have hs0_lt : s₀ < T.rightIdx e := by
        change s₀.val < e.val + 1; have := hle s₀ List.mem_cons_self; omega
      by_cases hpop : revSlope (T.rightVert e) (T.verts s₀) ≤ revSlope (T.verts s₀) (T.verts s₁)
      · simp only [hpop, ↓reduceIte]
        have htr := revSlope_le_of_trans
          (by rw [T.rightVert_eq]; exact T.strictMono_x hs0_lt) (T.strictMono_x hs10) hpop
        have hdom' : ∀ w : Fin T.n, w.val ≤ e.val →
            (∀ a rs, s₁ :: rest = a :: rs → a < w →
              revSlope (T.rightVert e) (T.verts w) ≤ revSlope (T.rightVert e) (T.verts a)) ∧
            (∀ a rs, s₁ :: rest = a :: rs → w ≤ a →
              w ∈ s₁ :: rest ∨ ∃ l₁ x y l₂, s₁ :: rest = l₁ ++ x :: y :: l₂ ∧ y < w ∧ w < x ∧
                revSlope (T.verts x) (T.verts w) ≤ revSlope (T.verts x) (T.verts y)) := by
          intro w hw
          constructor
          · intro a rs heq haw
            cases heq
            rcases lt_trichotomy s₀ w with hlt | rfl | hgt
            · exact ((hdom w hw).1 s₀ (s₁ :: rest) rfl hlt).trans htr.1
            · exact htr.1
            · rcases (hdom w hw).2 s₀ (s₁ :: rest) rfl hgt.le with hm | ⟨l₁, x, y, l₂, hl, hyw, hwx,
              hbl⟩
              · rcases List.mem_cons.mp hm with rfl | hm'
                · exact (hgt.ne rfl).elim
                · have : w ≤ s₁ := by
                    rcases List.mem_cons.mp hm' with rfl | hm''
                    · exact le_rfl
                    · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 w hm'').le
                  exact (this.not_gt haw).elim
              · cases l₁ with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at hl
                  obtain ⟨rfl, rfl, _⟩ := hl
                  have hmax := revSlope_mid_le_max (p := T.rightVert e)
                    (by rw [T.rightVert_eq]; exact T.strictMono_x hs0_lt)
                    (T.strictMono_x hwx) (T.strictMono_x hyw) hbl
                  exact hmax.trans (max_le htr.1 le_rfl)
                | cons u l₁' =>
                  simp only [List.cons_append, List.cons.injEq] at hl
                  obtain ⟨rfl, hl'⟩ := hl
                  have hx_le : x ≤ s₁ := by
                    have hx_mem : x ∈ s₁ :: rest := by rw [hl']; simp
                    rcases List.mem_cons.mp hx_mem with rfl | hx'
                    · exact le_rfl
                    · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 x hx').le
                  exact ((hwx.trans_le hx_le).not_gt haw).elim
          · intro a rs heq hwa
            cases heq
            rcases (hdom w hw).2 s₀ (s₁ :: rest) rfl (hwa.trans hs10.le) with
                hm | ⟨l₁, x, y, l₂, hl, hyw, hwx, hbl⟩
            · left
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact ((hwa.trans_lt hs10).ne rfl).elim
              · exact hm'
            · right
              cases l₁ with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at hl
                obtain ⟨rfl, rfl, _⟩ := hl
                exact (hyw.not_ge hwa).elim
              | cons u l₁' =>
                simp only [List.cons_append, List.cons.injEq] at hl
                obtain ⟨rfl, hl'⟩ := hl
                exact ⟨l₁', x, y, l₂, hl', hyw, hwx, hbl⟩
        exact ih _ (fun s hs => hle s (List.mem_cons_of_mem _ hs))
          (List.pairwise_cons.mp hpw).2
          (fun l₁ x y z l₂ h => hconc (s₀ :: l₁) x y z l₂ (by simpa using congrArg (s₀ :: ·) h))
          hdom' (List.cons_ne_nil _ _)
      · simp only [hpop, ↓reduceIte, ret_pure]
        have hgt := not_le.mp hpop
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact le_rfl
          · have := hle s hs'; omega
        · rw [List.pairwise_cons]
          exact ⟨fun s hs => by change s.val < e.val + 1; have := hle s hs; omega, hpw⟩
        · intro l₁ x y z l₂ h
          cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl, rfl, _⟩ := h
            rwa [← T.rightVert_eq]
          | cons u l₁' =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact hconc l₁' x y z l₂ h.2
        · intro w hw
          rcases hw.eq_or_lt with heq | hlt
          · left
            have hw' : w = T.rightIdx e := Fin.ext (by change w.val = e.val + 1; exact heq)
            rw [hw']; exact List.mem_cons_self
          · have hw0 : w.val ≤ e.val := by omega
            rcases lt_or_ge s₀ w with hsw | hws
            · right
              refine ⟨[], T.rightIdx e, s₀, s₁ :: rest, rfl, hsw, hlt, ?_⟩
              rw [← T.rightVert_eq]; exact (hdom w hw0).1 s₀ (s₁ :: rest) rfl hsw
            · rcases (hdom w hw0).2 s₀ (s₁ :: rest) rfl hws with hm | ⟨l₁, x, y, l₂, hl, hyw, hwx,
              hbl⟩
              · left; exact List.mem_cons_of_mem _ hm
              · right; exact ⟨T.rightIdx e :: l₁, x, y, l₂,
                  by simpa using congrArg (T.rightIdx e :: ·) hl, hyw, hwx, hbl⟩

/-- Left-to-right loop emitting all SPT backward-ray hits across edges `e = k, ..., T.numEdges - 1`.
-/
noncomputable def leftRayAuxM (k : ℕ) (stk : List (Fin T.n)) (hits : List (Fin T.numEdges × ℝ)) :
    TimeM ℕ (List (Fin T.n) × List (Fin T.numEdges × ℝ)) :=
  if hk : k < T.numEdges then do
    ✓
    let e : Fin T.numEdges := ⟨k, hk⟩
    let (stk', hits') ← T.leftRayPopM e stk hits
    leftRayAuxM (k + 1) (T.rightIdx e :: stk') hits'
  else pure (stk, hits)
termination_by T.numEdges - k

/-- $O(n)$-time algorithm computing at most $n$ SPT backward-ray hit points `(e, qx)` from
$\mathsf{S}_1$ (`main.tex:897-905`). -/
noncomputable def computeLeftRayHitsM : TimeM ℕ (List (Fin T.numEdges × ℝ)) := do
  let res ← T.leftRayAuxM 0 [⟨0, by have := T.hn; omega⟩] []
  pure res.2

private lemma leftRayAuxM_bounds (k : ℕ) (stk : List (Fin T.n))
    (hits : List (Fin T.numEdges × ℝ)) :
    (T.leftRayAuxM k stk hits).time + ⟪T.leftRayAuxM k stk hits⟫.1.length ≤
      stk.length + 3 * (T.numEdges - k) ∧
    ⟪T.leftRayAuxM k stk hits⟫.2.length + ⟪T.leftRayAuxM k stk hits⟫.1.length ≤
      hits.length + stk.length + (T.numEdges - k) ∧
    (∀ h ∈ hits, h ∈ ⟪T.leftRayAuxM k stk hits⟫.2) := by
  induction hrem : T.numEdges - k generalizing k stk hits with
  | zero =>
    rw [leftRayAuxM]; simp only [show ¬ k < T.numEdges by omega, ↓reduceDIte, time_pure, ret_pure]
    exact ⟨by omega, by omega, fun _ h => h⟩
  | succ r ih =>
    have hk : k < T.numEdges := by omega
    rw [leftRayAuxM]; simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
    set e : Fin T.numEdges := ⟨k, hk⟩
    obtain ⟨ht1, hl1, hsub1⟩ := T.leftRayPopM_bounds e stk hits
    set res1 := ⟪T.leftRayPopM e stk hits⟫
    obtain ⟨ht2, hl2, hsub2⟩ := ih (k + 1) (T.rightIdx e :: res1.1) res1.2 (by omega)
    simp only [List.length_cons] at ht2 hl2
    exact ⟨by omega, by omega, fun x hx => hsub2 x (hsub1 x hx)⟩

/-- `computeLeftRayHitsM` runs in at most `4 * T.n` ticks. -/
theorem computeLeftRayHitsM_time : (T.computeLeftRayHitsM).time ≤ 4 * T.n := by
  unfold computeLeftRayHitsM
  simp only [time_bind, time_pure]
  have h := (T.leftRayAuxM_bounds 0 [⟨0, by have := T.hn; omega⟩] []).1
  have hne : T.numEdges = T.n - 1 := rfl
  have := T.hn
  simp only [List.length_singleton, Nat.sub_zero] at h; omega

/-- `computeLeftRayHitsM` outputs at most `T.n` ray-hit pairs. -/
theorem computeLeftRayHitsM_length_le : ⟪T.computeLeftRayHitsM⟫.length ≤ T.n := by
  unfold computeLeftRayHitsM
  simp only [ret_bind, ret_pure]
  have h := (T.leftRayAuxM_bounds 0 [⟨0, by have := T.hn; omega⟩] []).2.1
  have hne : T.numEdges = T.n - 1 := rfl
  have := T.hn
  simp only [List.length_nil, List.length_singleton, zero_add, Nat.sub_zero] at h; omega

private lemma leftRayPopM_emits_of_split (e : Fin T.numEdges) (a' b' : Fin T.n)
    (l₁ l₂ : List (Fin T.n)) (hits : List (Fin T.numEdges × ℝ))
    (hle : ∀ s ∈ l₁ ++ a' :: b' :: l₂, s.val ≤ e.val)
    (hpw : (l₁ ++ a' :: b' :: l₂).Pairwise (· > ·))
    (hconc : ∀ p₁ x y z p₂, l₁ ++ a' :: b' :: l₂ = p₁ ++ x :: y :: z :: p₂ →
      revSlope (T.verts y) (T.verts z) < revSlope (T.verts x) (T.verts y))
    (hR_above : ∀ w ∈ l₁, revSlope (T.rightVert e) (T.verts w) < revSlope (T.verts a') (T.verts b'))
    (hR_a' : revSlope (T.rightVert e) (T.verts a') < revSlope (T.verts a') (T.verts b'))
    (hw_below : ∀ w ∈ l₁, revSlope (T.verts a') (T.verts b') < revSlope (T.verts w) (T.verts a'))
    (hsl : -T.edgeSlope e < revSlope (T.verts a') (T.verts b')) :
    (e, T.edgeLeftRayHitX e a' b') ∈ ⟪T.leftRayPopM e (l₁ ++ a' :: b' :: l₂) hits⟫.2 := by
  induction l₁ generalizing hits with
  | nil =>
    simp only [List.nil_append, leftRayPopM, ret_bind]
    simp only [hR_a'.le, hsl, ↓reduceIte]
    exact (T.leftRayPopM_bounds e (b' :: l₂) ((e, T.edgeLeftRayHitX e a' b') :: hits)).2.2 _
      List.mem_cons_self
  | cons w tail ih =>
    simp only [List.cons_append]
    have hnext : ∃ y rest, tail ++ a' :: b' :: l₂ = y :: rest ∧
        revSlope (T.verts w) (T.verts a') ≤ revSlope (T.verts w) (T.verts y) := by
      cases tail with
      | nil => exact ⟨a', b' :: l₂, rfl, le_rfl⟩
      | cons y tail' =>
        refine ⟨y, tail' ++ a' :: b' :: l₂, rfl, ?_⟩
        exact (T.concave_left_first_slope_gt_chord (w :: y :: (tail' ++ a' :: b' :: l₂))
          hpw hconc w y a' (tail' ++ a' :: b' :: l₂) rfl (by simp)).le
    obtain ⟨y, rest, htail_eq, hwy_ge⟩ := hnext
    rw [htail_eq, leftRayPopM, ret_bind]
    have hpop : revSlope (T.rightVert e) (T.verts w) ≤ revSlope (T.verts w) (T.verts y) :=
      (hR_above w List.mem_cons_self).le.trans ((hw_below w List.mem_cons_self).le.trans hwy_ge)
    simp only [hpop, ↓reduceIte]
    rw [← htail_eq]
    exact ih _ (fun s hs => hle s (List.mem_cons_of_mem _ hs))
      (List.pairwise_cons.mp hpw).2
      (fun p₁ x y' z p₂ h => hconc (w :: p₁) x y' z p₂ (by simpa using congrArg (w :: ·) h))
      (fun u hu => hR_above u (List.mem_cons_of_mem _ hu))
      (fun u hu => hw_below u (List.mem_cons_of_mem _ hu))

/-- Exact completeness of `computeLeftRayHitsM`: symmetric counterpart of
`computeRightRayHitsM_complete`. -/
theorem computeLeftRayHitsM_complete {e : Fin T.numEdges} {p : ℝ × ℝ}
    (hp : p ∈ T.edgeSeg e) (hpL : (T.leftVert e).1 < p.1) (hpR : p.1 < (T.rightVert e).1)
    {a b : Fin T.n} (hb : b < a) (ha : a ≤ T.leftIdx e)
    (heq : revSlope p (T.verts a) = revSlope p (T.verts b))
    (hmax : ∀ w : Fin T.n, w ≤ T.leftIdx e →
      revSlope p (T.verts w) ≤ revSlope p (T.verts a))
    (hsl : -T.edgeSlope e < revSlope p (T.verts a)) :
    (e, p.1) ∈ ⟪T.computeLeftRayHitsM⟫ := by
  have hgen : ∀ (rem k : ℕ) (stk : List (Fin T.n)) (hits : List (Fin T.numEdges × ℝ)),
      T.numEdges - k = rem → T.UpperHullLeftInv k stk → k ≤ e.val →
      (e, p.1) ∈ ⟪T.leftRayAuxM k stk hits⟫.2 := by
    intro rem
    induction rem with
    | zero => intro k _ _ hrem _ hke; have := e.isLt; omega
    | succ r ih =>
      intro k stk hits hrem hinv hke
      have hk : k < T.numEdges := by omega
      rw [leftRayAuxM]; simp only [hk, ↓reduceDIte, ret_bind]
      set e' : Fin T.numEdges := ⟨k, hk⟩
      have hstk_ne : stk ≠ [] := by
        intro hnil
        have h0 := hinv.2.2.2 ⟨0, by have := T.hn; omega⟩ (Nat.zero_le k)
        rw [hnil] at h0
        rcases h0 with h1 | ⟨l₁, _, _, _, h2, _⟩
        · cases h1
        · cases l₁ <;> simp at h2
      have hinv' : T.UpperHullLeftInv (k + 1) (T.rightIdx e' :: ⟪T.leftRayPopM e' stk hits⟫.1) := by
        apply T.leftRayPopM_inv e' stk hits hinv.1 hinv.2.1 hinv.2.2.1 _ hstk_ne
        intro w hw
        refine ⟨fun s₀ rest hstk hsw => ?_, fun s₀ rest hstk _ => hinv.2.2.2 w hw⟩
        rcases hinv.2.2.2 w hw with hm | ⟨l₁, x, y, l₂, hl, _, hwx, _⟩
        · rw [hstk] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact (hsw.ne rfl).elim
          · exact (((List.pairwise_cons.mp (hstk ▸ hinv.2.1)).1 w hm').not_gt hsw).elim
        · have hx_mem : x ∈ stk := by rw [hl]; simp
          rw [hstk] at hx_mem
          have hx_le : x ≤ s₀ := by
            rcases List.mem_cons.mp hx_mem with rfl | hx'
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (hstk ▸ hinv.2.1)).1 x hx').le
          exact ((hwx.trans_le hx_le).not_gt hsw).elim
      rcases hke.eq_or_lt with rfl | hlt
      · have hee' : e' = e := Fin.ext rfl
        rw [hee']
        apply (T.leftRayAuxM_bounds (e.val + 1) _ _).2.2
        set M := revSlope p (T.verts a)
        set S : Finset (Fin T.n) := Finset.univ.filter
          (fun w => w ≤ T.leftIdx e ∧ revSlope p (T.verts w) = M)
        have haS : a ∈ S := by simp [S, ha, M]
        have hbS : b ∈ S := by simp [S, hb.le.trans ha, heq.symm, M]
        have hSne : S.Nonempty := ⟨a, haS⟩
        set a' := S.max' hSne
        set b' := S.min' hSne
        have ha'_mem := (Finset.mem_filter.mp (S.max'_mem hSne)).2
        have hb'_mem := (Finset.mem_filter.mp (S.min'_mem hSne)).2
        have hb'_lt_a' : b' < a' :=
          (S.min'_le b hbS).trans_lt (hb.trans_le (S.le_max' a haS))
        have ha'p : (T.verts a').1 < p.1 :=
          (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone ha'_mem.1 :
            (T.verts a').1 ≤ (T.leftVert e).1).trans_lt hpL
        have hb'p : (T.verts b').1 < p.1 := (T.strictMono_x hb'_lt_a').trans ha'p
        have hab_slope : revSlope (T.verts a') (T.verts b') = M := by
          have d1 : 0 < p.1 - (T.verts a').1 := sub_pos.mpr ha'p
          have d2 : 0 < p.1 - (T.verts b').1 := sub_pos.mpr hb'p
          have d3 : 0 < (T.verts a').1 - (T.verts b').1 := sub_pos.mpr (T.strictMono_x hb'_lt_a')
          have h1 := ha'_mem.2; have h2 := hb'_mem.2
          rw [revSlope_eq, div_eq_iff d1.ne'] at h1
          rw [revSlope_eq, div_eq_iff d2.ne'] at h2
          rw [revSlope_eq, div_eq_iff d3.ne']; linarith
        have ha'_in : a' ∈ stk := by
          rcases hinv.2.2.2 a' ha'_mem.1 with hm | ⟨l₁, x, y, l₂, hl, hya, hax, hbl⟩
          · exact hm
          · exfalso
            have hx_le : x ≤ T.leftIdx e := hinv.1 x (by rw [hl]; simp)
            have hy_le : y ≤ T.leftIdx e := hya.le.trans ha'_mem.1
            have hx_lt : revSlope p (T.verts x) < M :=
              lt_of_le_of_ne (hmax x hx_le) fun hxm =>
                hax.not_ge (S.le_max' x (by simp [S, hx_le, hxm]))
            have hxp : (T.verts x).1 < p.1 :=
              (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hx_le :
                (T.verts x).1 ≤ (T.leftVert e).1).trans_lt hpL
            exact (revSlope_mid_lt_of_lt_le hxp (T.strictMono_x hax) (T.strictMono_x hya) hbl
              hx_lt (hmax y hy_le)).ne ha'_mem.2
        have hb'_in : b' ∈ stk := by
          rcases hinv.2.2.2 b' hb'_mem.1 with hm | ⟨l₁, x, y, l₂, hl, hyb, hbx, hbl⟩
          · exact hm
          · exfalso
            have hx_le : x ≤ T.leftIdx e := hinv.1 x (by rw [hl]; simp)
            have hy_le : y ≤ T.leftIdx e := hyb.le.trans hb'_mem.1
            have hy_lt : revSlope p (T.verts y) < M :=
              lt_of_le_of_ne (hmax y hy_le) fun hym =>
                hyb.not_ge (S.min'_le y (by simp [S, hy_le, hym]))
            have hxp : (T.verts x).1 < p.1 :=
              (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hx_le :
                (T.verts x).1 ≤ (T.leftVert e).1).trans_lt hpL
            exact (revSlope_mid_lt_of_le_lt hxp (T.strictMono_x hbx) (T.strictMono_x hyb) hbl
              (hmax x hx_le) hy_lt).ne hb'_mem.2
        obtain ⟨l₁, l_after, hstk_a⟩ := List.append_of_mem ha'_in
        have hb'_after : b' ∈ l_after := by
          have hb_m : b' ∈ l₁ ++ a' :: l_after := hstk_a ▸ hb'_in
          rcases List.mem_append.mp hb_m with hb1 | hb2
          · exfalso
            have : a' < b' :=
              (List.pairwise_append.mp (hstk_a ▸ hinv.2.1)).2.2 b' hb1 a' List.mem_cons_self
            exact hb'_lt_a'.not_gt this
          · rcases List.mem_cons.mp hb2 with heq | hb3
            · exact (hb'_lt_a'.ne heq).elim
            · exact hb3
        cases h_la : l_after with
        | nil => rw [h_la] at hb'_after; cases hb'_after
        | cons c l₂ =>
          rw [h_la] at hb'_after hstk_a
          have hcb : c = b' := by
            rcases List.mem_cons.mp hb'_after with rfl | hb2
            · rfl
            · exfalso
              have hpw_suf : (a' :: c :: l₂).Pairwise (· > ·) :=
                (List.pairwise_append.mp (hstk_a ▸ hinv.2.1)).2.1
              have hconc_suf : ∀ p₁ x y z p₂, a' :: c :: l₂ = p₁ ++ x :: y :: z :: p₂ →
                  revSlope (T.verts y) (T.verts z) < revSlope (T.verts x) (T.verts y) :=
                fun p₁ x y z p₂ h => hinv.2.2.1 (l₁ ++ p₁) x y z p₂
                  (by rw [hstk_a, List.append_assoc, h])
              have hgt := T.concave_left_first_slope_gt_chord (a' :: c :: l₂) hpw_suf hconc_suf
                a' c b' l₂ rfl hb2
              rw [hab_slope] at hgt
              have hca : c < a' := (List.pairwise_cons.mp hpw_suf).1 c List.mem_cons_self
              have hpc_gt : M < revSlope p (T.verts c) := by
                have d1 : 0 < p.1 - (T.verts a').1 := sub_pos.mpr ha'p
                have d2 : 0 < (T.verts a').1 - (T.verts c).1 := sub_pos.mpr (T.strictMono_x hca)
                have d3 : 0 < p.1 - (T.verts c).1 := sub_pos.mpr ((T.strictMono_x hca).trans ha'p)
                have h1 := ha'_mem.2
                rw [revSlope_eq, div_eq_iff d1.ne'] at h1
                rw [revSlope_eq, lt_div_iff₀ d2] at hgt
                rw [revSlope_eq, lt_div_iff₀ d3]; linarith
              exact hpc_gt.not_ge (hmax c (hca.le.trans ha'_mem.1))
          subst hcb
          have hp1_eq : T.edgeLeftRayHitX e a' b' = p.1 :=
            T.edgeLeftRayHitX_eq_of_collinear hp ha'p hb'_lt_a' (ha'_mem.2.trans hab_slope.symm)
              (hab_slope.symm ▸ hsl)
          rw [← hp1_eq, hstk_a]
          have hR_above_p : (T.rightVert e).2 > p.2 - M * ((T.rightVert e).1 - p.1) := by
            have hp' := (T.mem_edgeSeg_iff e p).mp hp
            have hpy : (T.rightVert e).2 - p.2 = T.edgeSlope e * ((T.rightVert e).1 - p.1) := by
              rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
            nlinarith [sub_pos.mpr hpR]
          apply T.leftRayPopM_emits_of_split e a' b' l₁ l₂ hits
            (hstk_a ▸ hinv.1) (hstk_a ▸ hinv.2.1) (hstk_a ▸ hinv.2.2.1)
          · intro w hw
            have ha'w : a' < w :=
              (List.pairwise_append.mp (hstk_a ▸ hinv.2.1)).2.2 w hw a' List.mem_cons_self
            have hw_le : w ≤ T.leftIdx e := hinv.1 w (by rw [hstk_a]; simp [hw])
            have hw_lt : revSlope p (T.verts w) < M :=
              lt_of_le_of_ne (hmax w hw_le) fun hwm =>
                ha'w.not_ge (S.le_max' w (by simp [S, hw_le, hwm]))
            have hwp : (T.verts w).1 < p.1 :=
              (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hw_le :
                (T.verts w).1 ≤ (T.leftVert e).1).trans_lt hpL
            rw [hab_slope, revSlope_eq, div_lt_iff₀ (sub_pos.mpr (hwp.trans hpR))]
            rw [revSlope_eq, div_lt_iff₀ (sub_pos.mpr hwp)] at hw_lt
            linarith
          · rw [hab_slope, revSlope_eq, div_lt_iff₀ (sub_pos.mpr (ha'p.trans hpR))]
            have h1 := ha'_mem.2
            rw [revSlope_eq, div_eq_iff (sub_pos.mpr ha'p).ne'] at h1
            linarith
          · intro w hw
            have ha'w : a' < w :=
              (List.pairwise_append.mp (hstk_a ▸ hinv.2.1)).2.2 w hw a' List.mem_cons_self
            have hw_le : w ≤ T.leftIdx e := hinv.1 w (by rw [hstk_a]; simp [hw])
            have hw_lt : revSlope p (T.verts w) < M :=
              lt_of_le_of_ne (hmax w hw_le) fun hwm =>
                ha'w.not_ge (S.le_max' w (by simp [S, hw_le, hwm]))
            have hwp : (T.verts w).1 < p.1 :=
              (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hw_le :
                (T.verts w).1 ≤ (T.leftVert e).1).trans_lt hpL
            rw [hab_slope, revSlope_eq, lt_div_iff₀ (sub_pos.mpr (T.strictMono_x ha'w))]
            rw [revSlope_eq, div_lt_iff₀ (sub_pos.mpr hwp)] at hw_lt
            have h1 := ha'_mem.2
            rw [revSlope_eq, div_eq_iff (sub_pos.mpr ha'p).ne'] at h1
            linarith
          · rw [hab_slope]; exact hsl
      · exact ih (k + 1) _ _ (by omega) hinv' hlt
  unfold computeLeftRayHitsM
  simp only [ret_bind, ret_pure]
  exact hgen T.numEdges 0 [⟨0, by have := T.hn; omega⟩] [] (Nat.sub_zero _)
    ⟨fun s hs => by rw [List.mem_singleton.mp hs], by simp,
      fun l₁ x y z l₂ h => by exfalso; have := congrArg List.length h; simp at this; omega,
      fun w hw => by
        left; simp only [List.mem_singleton]; exact Fin.ext (by change w.val = 0; omega)⟩
    (Nat.zero_le _)


end Terrain

end Papers.arxiv_2505_02373

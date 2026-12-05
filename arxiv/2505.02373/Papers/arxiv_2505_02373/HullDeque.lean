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
public import Papers.arxiv_2505_02373.Visibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amortized $O(1)$ Lower-Hull Deque for Ray-Hit Minimization

This module implements the lower convex hull deque used by the linear-time fixed-altitude guard
algorithm (**Lemma 9**, `lem:ATC.comparison_time`, `main.tex:583-588`, Daescu et al. 2019).
Given a current guard upper bound $R \in \mathrm{WithTop}\ \mathbb{R}$ on $L(h)$ and a stream of
unseen terrain points $A$ in increasing $x$-order, the deque maintains a lower convex hull $C$
satisfying the front slope invariant `slopeToR c₁ R h < segSlope c₀ c₁`, supporting:

- `hullPushM`: append a point $a$ in amortized $O(1)$ time while preserving dominance over $A$.
- `hullTightenM`: tighten $R$ against an incoming vertex $v$ in amortized $O(1)$ time, computing
  the exact minimum of `R` and `{ rayHitX a v h | a ∈ A, a.2 < v.2 }`.

## Main definitions

- `Papers.arxiv_2505_02373.slopeToR`: slope from a point $c$ to $(R, h)$ (or $0$ when $R = \top$).
- `Papers.arxiv_2505_02373.HullInv`: lower-hull + front-slope + dominance invariant on `Deque`.
- `Papers.arxiv_2505_02373.hullPushM`, `hullTightenM`: amortized $O(1)$ deque operations.

## Main results

- `Papers.arxiv_2505_02373.hullPushM_spec`, `hullPushM_pot`: correctness and `+36` potential
  bound for `hullPushM`.
- `Papers.arxiv_2505_02373.hullTightenM_spec`, `hullTightenM_pot`: exactness and `+13`
  potential bound for `hullTightenM`.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Slope to $(R, h)$ and core convexity lemmas -/

/-- Slope from a point `c` to `(r, h)` when `R = some r`, or `0` when `R = ⊤`. -/
noncomputable def slopeToR (c : ℝ × ℝ) (R : WithTop ℝ) (h : ℝ) : ℝ :=
  match R with
  | ⊤ => 0
  | (r : ℝ) => (h - c.2) / (r - c.1)

/-- `slopeToR` at `⊤` is `0`. -/
theorem slopeToR_top (c : ℝ × ℝ) (h : ℝ) : slopeToR c ⊤ h = 0 := by rfl

/-- `slopeToR` at `(r : ℝ)` is `(h - c.2) / (r - c.1)`. -/
theorem slopeToR_coe (c : ℝ × ℝ) (r h : ℝ) :
    slopeToR c (r : WithTop ℝ) h = (h - c.2) / (r - c.1) := by rfl

/-- `slopeToR c R h ≥ 0` whenever `c.2 ≤ h` and `(c.1 : WithTop ℝ) < R`. -/
theorem slopeToR_nonneg {c : ℝ × ℝ} {R : WithTop ℝ} {h : ℝ}
    (hcR : (c.1 : WithTop ℝ) < R) (hch : c.2 ≤ h) : 0 ≤ slopeToR c R h := by
  cases R with
  | top => simp [slopeToR_top]
  | coe r =>
    rw [slopeToR_coe]
    have hr : c.1 < r := WithTop.coe_lt_coe.mp hcR
    exact div_nonneg (sub_nonneg.mpr hch) (sub_pos.mpr hr).le

/-- Exact equivalence between `slopeToR c R h < segSlope c v` and `c.2 < v.2 ∧ rayHitX c v h < R`.
-/
theorem slopeToR_lt_segSlope_iff {c v : ℝ × ℝ} {R : WithTop ℝ} {h : ℝ}
    (hcv : c.1 < v.1) (hvR : (v.1 : WithTop ℝ) < R) (hch : c.2 ≤ h) :
    slopeToR c R h < segSlope c v ↔ c.2 < v.2 ∧ (rayHitX c v h : WithTop ℝ) < R := by
  have hdx : 0 < v.1 - c.1 := sub_pos.mpr hcv
  cases R with
  | top =>
    rw [slopeToR_top, segSlope_eq, div_pos_iff_of_pos_right hdx]
    constructor
    · intro hlt
      exact ⟨by linarith, WithTop.coe_lt_top _⟩
    · intro ⟨hlt, _⟩
      linarith
  | coe r =>
    have hvr : v.1 < r := WithTop.coe_lt_coe.mp hvR
    have hcr : 0 < r - c.1 := sub_pos.mpr (hcv.trans hvr)
    rw [slopeToR_coe, segSlope_eq, div_lt_div_iff₀ hcr hdx, WithTop.coe_lt_coe]
    constructor
    · intro hlt
      have hdy : 0 < v.2 - c.2 := by nlinarith
      refine ⟨by linarith, ?_⟩
      rw [rayHitX_eq]
      have hdiv : (h - c.2) * (v.1 - c.1) / (v.2 - c.2) < r - c.1 :=
        (div_lt_iff₀ hdy).mpr (by linarith)
      linarith
    · intro ⟨hcy, hhit⟩
      have hdy : 0 < v.2 - c.2 := sub_pos.mpr hcy
      rw [rayHitX_eq] at hhit
      have hdiv : (h - c.2) * (v.1 - c.1) / (v.2 - c.2) < r - c.1 := by linarith
      have hmul := (div_lt_iff₀ hdy).mp hdiv
      linarith

/-- Same equivalence when `v.1 ≤ R` (including `v.1 = r`). -/
theorem rayHitX_lt_iff_slopeToR_lt {c v : ℝ × ℝ} {R : WithTop ℝ} {h : ℝ}
    (hcv : c.1 < v.1) (hvR : (v.1 : WithTop ℝ) ≤ R) :
    (c.2 < v.2 ∧ (rayHitX c v h : WithTop ℝ) < R) → slopeToR c R h < segSlope c v := by
  intro ⟨hcy, hhit⟩
  have hdx : 0 < v.1 - c.1 := sub_pos.mpr hcv
  have hdy : 0 < v.2 - c.2 := sub_pos.mpr hcy
  cases R with
  | top =>
    rw [slopeToR_top, segSlope_eq]
    exact div_pos hdy hdx
  | coe r =>
    have hvr : v.1 ≤ r := WithTop.coe_le_coe.mp hvR
    have hcr : 0 < r - c.1 := sub_pos.mpr (hcv.trans_le hvr)
    have hhit' : rayHitX c v h < r := WithTop.coe_lt_coe.mp hhit
    rw [rayHitX_eq] at hhit'
    have hdiv : (h - c.2) * (v.1 - c.1) / (v.2 - c.2) < r - c.1 := by linarith
    have hmul := (div_lt_iff₀ hdy).mp hdiv
    rw [slopeToR_coe, segSlope_eq, div_lt_div_iff₀ hcr hdx]
    linarith

/-- `v.1 ≤ rayHitX c v h` whenever `c.1 < v.1`, `c.2 < v.2`, and `v.2 ≤ h`. -/
theorem rayHitX_ge_right_x {c v : ℝ × ℝ} {h : ℝ}
    (hcv : c.1 < v.1) (hcy : c.2 < v.2) (hvh : v.2 ≤ h) :
    v.1 ≤ rayHitX c v h := by
  rw [rayHitX_eq]
  have hdx : 0 < v.1 - c.1 := sub_pos.mpr hcv
  have hdy : 0 < v.2 - c.2 := sub_pos.mpr hcy
  have h1 : (h - c.2) * (v.1 - c.1) / (v.2 - c.2) =
      (v.1 - c.1) + (h - v.2) * (v.1 - c.1) / (v.2 - c.2) := by
    field_simp [hdy.ne']
    ring
  have h2 : 0 ≤ (h - v.2) * (v.1 - c.1) / (v.2 - c.2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hvh) hdx.le) hdy.le
  linarith

/-- If `v.2 < h`, then `v.1 < rayHitX c v h` strictly. -/
theorem rayHitX_gt_right_x {c v : ℝ × ℝ} {h : ℝ}
    (hcv : c.1 < v.1) (hcy : c.2 < v.2) (hvh : v.2 < h) :
    v.1 < rayHitX c v h := by
  rw [rayHitX_eq]
  have hdx : 0 < v.1 - c.1 := sub_pos.mpr hcv
  have hdy : 0 < v.2 - c.2 := sub_pos.mpr hcy
  have h1 : (h - c.2) * (v.1 - c.1) / (v.2 - c.2) =
      (v.1 - c.1) + (h - v.2) * (v.1 - c.1) / (v.2 - c.2) := by
    field_simp [hdy.ne']
    ring
  have h2 : 0 < (h - v.2) * (v.1 - c.1) / (v.2 - c.2) :=
    div_pos (mul_pos (sub_pos.mpr hvh) hdx) hdy
  linarith

/-- If `v.2 = h`, then `rayHitX c v h = v.1`. -/
theorem rayHitX_eq_right_x_of_y_eq {c v : ℝ × ℝ} {h : ℝ}
    (hcy : c.2 < v.2) (hvh : v.2 = h) :
    rayHitX c v h = v.1 := by
  rw [rayHitX_eq, ← hvh]
  have hdy : v.2 - c.2 ≠ 0 := (sub_pos.mpr hcy).ne'
  field_simp [hdy]
  ring

/-- Monotonicity of `rayHitX` with respect to `segSlope`: larger slope gives smaller `rayHitX`. -/
theorem rayHitX_le_of_segSlope_le {a c v : ℝ × ℝ} {h : ℝ}
    (hav : a.1 < v.1) (hcv : c.1 < v.1) (hay : a.2 < v.2) (hvh : v.2 ≤ h)
    (hsl : segSlope a v ≤ segSlope c v) :
    c.2 < v.2 ∧ rayHitX c v h ≤ rayHitX a v h := by
  have dxa : 0 < v.1 - a.1 := sub_pos.mpr hav
  have dxc : 0 < v.1 - c.1 := sub_pos.mpr hcv
  have dya : 0 < v.2 - a.2 := sub_pos.mpr hay
  have hsa : 0 < segSlope a v := by rw [segSlope_eq]; exact div_pos dya dxa
  have hsc : 0 < segSlope c v := hsa.trans_le hsl
  have dyc : 0 < v.2 - c.2 := by
    rw [segSlope_eq] at hsc
    exact (div_pos_iff_of_pos_right dxc).mp hsc
  refine ⟨by linarith, ?_⟩
  have hfa : rayHitX a v h = v.1 + (h - v.2) / segSlope a v := by
    rw [rayHitX_eq, segSlope_eq]
    field_simp [dxa.ne', dya.ne']
    ring
  have hfc : rayHitX c v h = v.1 + (h - v.2) / segSlope c v := by
    rw [rayHitX_eq, segSlope_eq]
    field_simp [dxc.ne', dyc.ne']
    ring
  rw [hfa, hfc]
  have hdiv : (h - v.2) / segSlope c v ≤ (h - v.2) / segSlope a v :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hvh) hsa hsl
  linarith

/-- Equivalence of `segSlope c₀ c₁ ≤ slopeToR c₁ R h` and `segSlope c₀ c₁ ≤ slopeToR c₀ R h`. -/
theorem segSlope_le_slopeToR_iff {c₀ c₁ : ℝ × ℝ} {R : WithTop ℝ} {h : ℝ}
    (hx : c₀.1 < c₁.1) (hR : (c₁.1 : WithTop ℝ) < R) :
    segSlope c₀ c₁ ≤ slopeToR c₁ R h ↔ segSlope c₀ c₁ ≤ slopeToR c₀ R h := by
  have dx01 : 0 < c₁.1 - c₀.1 := sub_pos.mpr hx
  cases R with
  | top => simp [slopeToR_top]
  | coe r =>
    have hr : c₁.1 < r := WithTop.coe_lt_coe.mp hR
    have dx1r : 0 < r - c₁.1 := sub_pos.mpr hr
    have dx0r : 0 < r - c₀.1 := sub_pos.mpr (hx.trans hr)
    rw [segSlope_eq, slopeToR_coe, slopeToR_coe, div_le_div_iff₀ dx01 dx1r,
      div_le_div_iff₀ dx01 dx0r]
    constructor <;> intro hle <;> nlinarith

/-- Front-pop dominance: if `segSlope c₀ c₁ ≤ slopeToR c₁ R h`, then for any future `v` with
`c₁.1 < v.1 ≤ R` and `v.2 ≤ h`, whenever `c₀` beats `R` at `v`, `c₁` achieves a strictly larger
`segSlope` (hence smaller `rayHitX`) than `c₀`. -/
theorem front_pop_dominance {c₀ c₁ v : ℝ × ℝ} {R : WithTop ℝ} {h : ℝ}
    (hx01 : c₀.1 < c₁.1) (hx1v : c₁.1 < v.1) (hc₁R : (c₁.1 : WithTop ℝ) < R)
    (hvR : (v.1 : WithTop ℝ) ≤ R) (hvh : v.2 ≤ h)
    (hpop : segSlope c₀ c₁ ≤ slopeToR c₁ R h)
    (hc₀y : c₀.2 < v.2) (hc₀hit : (rayHitX c₀ v h : WithTop ℝ) < R) :
    c₁.2 < v.2 ∧ rayHitX c₁ v h ≤ rayHitX c₀ v h := by
  have hsl0 : slopeToR c₀ R h < segSlope c₀ v :=
    rayHitX_lt_iff_slopeToR_lt (hx01.trans hx1v) hvR ⟨hc₀y, hc₀hit⟩
  have hpop0 : segSlope c₀ c₁ ≤ slopeToR c₀ R h :=
    (segSlope_le_slopeToR_iff hx01 hc₁R).mp hpop
  have hlt : segSlope c₀ c₁ < segSlope c₀ v := hpop0.trans_lt hsl0
  have h01_lt_1v : segSlope c₀ v < segSlope c₁ v := by
    have dx01 : 0 < c₁.1 - c₀.1 := sub_pos.mpr hx01
    have dx1v : 0 < v.1 - c₁.1 := sub_pos.mpr hx1v
    have dx0v : 0 < v.1 - c₀.1 := sub_pos.mpr (hx01.trans hx1v)
    rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ dx01 dx0v] at hlt
    rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ dx0v dx1v]
    nlinarith
  exact rayHitX_le_of_segSlope_le (hx01.trans hx1v) hx1v hc₀y hvh h01_lt_1v.le

/-- Back-pop dominance for a lower convex hull: if `c₀.1 < c₁.1 < a.1` and
`segSlope c₁ a ≤ segSlope c₀ c₁`, then for any `v` with `a.1 < v.1`,
`segSlope c₁ v ≤ max (segSlope c₀ v) (segSlope a v)`. -/
theorem back_pop_dominance {c₀ c₁ a v : ℝ × ℝ}
    (hx01 : c₀.1 < c₁.1) (hx1a : c₁.1 < a.1) (hxav : a.1 < v.1)
    (hpop : segSlope c₁ a ≤ segSlope c₀ c₁) :
    segSlope c₁ v ≤ segSlope c₀ v ∨ segSlope c₁ v ≤ segSlope a v := by
  have dx01 : 0 < c₁.1 - c₀.1 := sub_pos.mpr hx01
  have dx1a : 0 < a.1 - c₁.1 := sub_pos.mpr hx1a
  have dxav : 0 < v.1 - a.1 := sub_pos.mpr hxav
  have dx1v : 0 < v.1 - c₁.1 := sub_pos.mpr (hx1a.trans hxav)
  have dx0v : 0 < v.1 - c₀.1 := sub_pos.mpr ((hx01.trans hx1a).trans hxav)
  rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ dx1a dx01] at hpop
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ dx0v dx1v] at h1
  rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ dxav dx1v] at h2
  nlinarith

/-- Along a lower convex chain starting at `c₀` with strictly increasing slopes all strictly
exceeding `slopeToR c₀ R h`, if `segSlope c₀ v ≤ slopeToR c₀ R h` then NO point `c` in the chain
can satisfy `slopeToR c R h < segSlope c v`. -/
theorem lowerChain_no_improve {l : List (ℝ × ℝ)} {c₀ v : ℝ × ℝ} {R : WithTop ℝ} {h : ℝ}
    (hmono : (c₀ :: l).Pairwise (fun p q => p.1 < q.1))
    (hR : ∀ c ∈ c₀ :: l, (c.1 : WithTop ℝ) < R)
    (hcv : ∀ c ∈ c₀ :: l, c.1 < v.1)
    (hvR : (v.1 : WithTop ℝ) < R)
    (hconvex : ∀ l₁ a b c l₂, c₀ :: l = l₁ ++ a :: b :: c :: l₂ →
      segSlope a b < segSlope b c)
    (hfront : ∀ c₁ rest, l = c₁ :: rest → slopeToR c₁ R h < segSlope c₀ c₁)
    (hno : segSlope c₀ v ≤ slopeToR c₀ R h) :
    ∀ c ∈ c₀ :: l, segSlope c v ≤ slopeToR c R h := by
  have hstep : ∀ {p q : ℝ × ℝ}, p.1 < q.1 → (q.1 : WithTop ℝ) < R →
      q.1 < v.1 → segSlope p v ≤ slopeToR p R h → slopeToR q R h < segSlope p q →
      segSlope q v ≤ slopeToR q R h := by
    intro p q hpq hqR hqv hpv hgt
    have hpq' : 0 < q.1 - p.1 := sub_pos.mpr hpq
    have hqv' : 0 < v.1 - q.1 := sub_pos.mpr hqv
    have hpv' : 0 < v.1 - p.1 := sub_pos.mpr (hpq.trans hqv)
    cases R with
    | top =>
      rw [slopeToR_top] at hpv hgt ⊢
      rw [segSlope_eq] at hpv hgt ⊢
      have h1 : v.2 - p.2 ≤ 0 := (div_nonpos_iff.mp hpv).elim (fun h => by linarith) (fun h => h.1)
      have h2 : 0 < q.2 - p.2 := (div_pos_iff_of_pos_right hpq').mp hgt
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hqv'.le
    | coe r =>
      have hvr : v.1 < r := WithTop.coe_lt_coe.mp hvR
      have hpr : 0 < r - p.1 := sub_pos.mpr ((hpq.trans hqv).trans hvr)
      have hqr : 0 < r - q.1 := sub_pos.mpr (hqv.trans hvr)
      rw [segSlope_eq, slopeToR_coe, div_le_div_iff₀ hpv' hpr] at hpv
      rw [slopeToR_coe, segSlope_eq, div_lt_div_iff₀ hqr hpq'] at hgt
      rw [segSlope_eq, slopeToR_coe, div_le_div_iff₀ hqv' hqr]
      nlinarith
  have haux : ∀ (xs : List (ℝ × ℝ)) (p : ℝ × ℝ),
      (p :: xs).Pairwise (fun a b => a.1 < b.1) →
      (∀ c ∈ p :: xs, (c.1 : WithTop ℝ) < R) →
      (∀ c ∈ p :: xs, c.1 < v.1) →
      (∀ l₁ a b c l₂, p :: xs = l₁ ++ a :: b :: c :: l₂ → segSlope a b < segSlope b c) →
      (∀ q rest, xs = q :: rest → slopeToR q R h < segSlope p q) →
      segSlope p v ≤ slopeToR p R h →
      ∀ c ∈ p :: xs, segSlope c v ≤ slopeToR c R h := by
    intro xs
    induction xs with
    | nil =>
      intro p _ _ _ _ _ hpv c hc
      rcases List.mem_singleton.mp hc with rfl
      exact hpv
    | cons q rest ih =>
      intro p hpw hR' hcv' hconv' hfr' hpv c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hpv
      · have hpq : p.1 < q.1 := (List.pairwise_cons.mp hpw).1 q List.mem_cons_self
        have hqR : (q.1 : WithTop ℝ) < R := hR' q (List.mem_cons_of_mem p List.mem_cons_self)
        have hqv : q.1 < v.1 := hcv' q (List.mem_cons_of_mem p List.mem_cons_self)
        have hgt : slopeToR q R h < segSlope p q := hfr' q rest rfl
        have hqv_le : segSlope q v ≤ slopeToR q R h := hstep hpq hqR hqv hpv hgt
        apply ih q (List.pairwise_cons.mp hpw).2
          (fun x hx => hR' x (List.mem_cons_of_mem p hx))
          (fun x hx => hcv' x (List.mem_cons_of_mem p hx))
          (fun l₁ a b d l₂ heq => hconv' (p :: l₁) a b d l₂ (by simp [heq]))
          (fun r' rest' hrest => ?_) hqv_le c hc'
        have hlt_qr : segSlope p q < segSlope q r' :=
          hconv' [] p q r' rest' (by simp [hrest])
        have hqr : q.1 < r'.1 := by
          have hsub := (List.pairwise_cons.mp hpw).2
          rw [hrest] at hsub
          exact (List.pairwise_cons.mp hsub).1 r' List.mem_cons_self
        have hrR : (r'.1 : WithTop ℝ) < R :=
          hR' r' (List.mem_cons_of_mem p
            (by rw [hrest]; exact List.mem_cons_of_mem q List.mem_cons_self))
        have hgt_q : slopeToR q R h < segSlope q r' := hgt.trans hlt_qr
        exact (not_le.mp fun hle =>
          hgt_q.not_ge ((segSlope_le_slopeToR_iff hqr hrR).mp hle))
  exact haux l c₀ hmono hR hcv hconvex hfront hno

/-- Strict monotonicity of `slopeToR c R h` as `R` decreases: if `R₁ ≤ R` then
`slopeToR c R h ≤ slopeToR c R₁ h`. -/
theorem slopeToR_anti_R {c : ℝ × ℝ} {R₁ R : WithTop ℝ} {h : ℝ}
    (hcR₁ : (c.1 : WithTop ℝ) < R₁) (hR : R₁ ≤ R) (hch : c.2 ≤ h) :
    slopeToR c R h ≤ slopeToR c R₁ h := by
  cases R with
  | top =>
    rw [slopeToR_top]
    exact slopeToR_nonneg hcR₁ hch
  | coe r =>
    cases R₁ with
    | top => exact (not_lt_of_ge hR (WithTop.coe_lt_top r)).elim
    | coe r₁ =>
      have h1 : c.1 < r₁ := WithTop.coe_lt_coe.mp hcR₁
      have hle : r₁ ≤ r := WithTop.coe_le_coe.mp hR
      rw [slopeToR_coe, slopeToR_coe]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hch) (sub_pos.mpr h1) (by linarith)

/-! ### Lower-hull deque invariant and amortized $O(1)$ operations -/

/-- Structural and dominance invariant for the lower-hull deque `d` relative to a list of unseen
endpoints `A` and current upper bound `R` on $L(h)$. -/
def HullInv (h : ℝ) (R : WithTop ℝ) (A : List (ℝ × ℝ)) (d : Deque (ℝ × ℝ)) : Prop :=
  d.Valid ∧
  (∀ c ∈ d.toList, c ∈ A) ∧
  (∀ a ∈ A, (a.1 : WithTop ℝ) < R ∧ a.2 ≤ h) ∧
  (d.toList = [] ↔ A = []) ∧
  d.toList.Pairwise (fun p q => p.1 < q.1) ∧
  (∀ l₁ a b c l₂, d.toList = l₁ ++ a :: b :: c :: l₂ → segSlope a b < segSlope b c) ∧
  (∀ c₀ c₁ rest, d.toList = c₀ :: c₁ :: rest → slopeToR c₁ R h < segSlope c₀ c₁) ∧
  (∀ v : ℝ × ℝ, (∀ a ∈ A, a.1 < v.1) → (v.1 : WithTop ℝ) ≤ R → v.2 ≤ h →
    ∀ a ∈ A, a.2 < v.2 → (rayHitX a v h : WithTop ℝ) < R →
      ∃ c ∈ d.toList, c.2 < v.2 ∧ rayHitX c v h ≤ rayHitX a v h)

/-- Empty deque satisfies `HullInv` for `A = []`. -/
theorem hullInv_empty (h : ℝ) (R : WithTop ℝ) : HullInv h R [] Deque.empty := by
  refine ⟨Deque.empty_valid, ?_, (fun _ ha => nomatch ha), ?_, ?_, ?_, ?_,
    (fun _ _ _ _ _ ha => nomatch ha)⟩
  · intro _ hc; rw [Deque.empty_toList] at hc; cases hc
  · simp [Deque.empty_toList]
  · rw [Deque.empty_toList]; exact List.Pairwise.nil
  · intro l₁ a b c l₂ heq
    have hlen := congrArg List.length heq
    simp only [Deque.empty_toList, List.length_nil, List.length_append, List.length_cons] at hlen
    omega
  · intro _ _ _ heq; rw [Deque.empty_toList] at heq; cases heq

/-- Front-trimming loop: pops `c₀` from front while `segSlope c₀ c₁ ≤ slopeToR c₁ R h`. -/
noncomputable def hullFrontTrimM (h : ℝ) (R : WithTop ℝ) :
    ℕ → Deque (ℝ × ℝ) → TimeM ℕ (Deque (ℝ × ℝ))
  | 0, d => pure d
  | fuel + 1, d => do
    let (p2, d₁) ← d.peekFront2M
    match p2 with
    | some (c₀, c₁) =>
      if segSlope c₀ c₁ ≤ slopeToR c₁ R h then
        let d₂ ← d₁.popFrontM
        hullFrontTrimM h R fuel d₂
      else
        pure d₁
    | none => pure d₁

/-- Potential bound for `hullFrontTrimM`: amortized cost is at most `+ 7` regardless of `fuel`. -/
theorem hullFrontTrimM_pot (h : ℝ) (R : WithTop ℝ) (fuel : ℕ) (d : Deque (ℝ × ℝ)) (hv : d.Valid) :
    (hullFrontTrimM h R fuel d).time + ⟪hullFrontTrimM h R fuel d⟫.pot ≤ d.pot + 7 := by
  induction fuel generalizing d with
  | zero =>
    simp [hullFrontTrimM]
  | succ fuel ih =>
    unfold hullFrontTrimM
    have ⟨hv₁, hlist₁, hp2⟩ := d.peekFront2M_spec hv
    have hpot₁ := d.peekFront2M_pot hv
    simp only [time_bind, ret_bind]
    set p2 := ⟪d.peekFront2M⟫.1
    set d₁ := ⟪d.peekFront2M⟫.2
    cases hp : p2 with
    | none =>
      simp only [time_pure, ret_pure]
      omega
    | some pair =>
      rcases pair with ⟨c₀, c₁⟩
      dsimp only
      split_ifs with hcond
      · have hne : d₁.toList ≠ [] := by
          rw [hlist₁]
          intro h0
          rw [h0] at hp2
          rw [hp] at hp2
          cases hp2
        have ⟨hv₂, _⟩ := d₁.popFrontM_spec hv₁
        have hpot₂ := d₁.popFrontM_pot hv₁ hne
        simp only [time_bind, ret_bind]
        have hrec := ih ⟪d₁.popFrontM⟫ hv₂
        omega
      · simp only [time_pure, ret_pure]
        omega

/-- Specification of `hullFrontTrimM`: restores the front slope invariant while preserving
all other `HullInv` properties (assuming `d.fLen + d.bLen ≤ fuel`). -/
theorem hullFrontTrimM_spec (h : ℝ) (R : WithTop ℝ) (A : List (ℝ × ℝ)) (fuel : ℕ)
    (d : Deque (ℝ × ℝ)) (hf : d.toList.length ≤ fuel)
    (hv : d.Valid)
    (hmem : ∀ c ∈ d.toList, c ∈ A)
    (hA : ∀ a ∈ A, (a.1 : WithTop ℝ) < R ∧ a.2 ≤ h)
    (hnil : d.toList = [] ↔ A = [])
    (hmono : d.toList.Pairwise (fun p q => p.1 < q.1))
    (hconv : ∀ l₁ a b c l₂, d.toList = l₁ ++ a :: b :: c :: l₂ → segSlope a b < segSlope b c)
    (hdom : ∀ v : ℝ × ℝ, (∀ a ∈ A, a.1 < v.1) → (v.1 : WithTop ℝ) ≤ R → v.2 ≤ h →
      ∀ a ∈ A, a.2 < v.2 → (rayHitX a v h : WithTop ℝ) < R →
        ∃ c ∈ d.toList, c.2 < v.2 ∧ rayHitX c v h ≤ rayHitX a v h) :
    HullInv h R A ⟪hullFrontTrimM h R fuel d⟫ := by
  induction fuel generalizing d with
  | zero =>
    have hlen0 : d.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hullFrontTrimM, ret_pure]
    refine ⟨hv, hmem, hA, hnil, hmono, hconv, ?_, hdom⟩
    intro _ _ _ heq
    rw [hlen0] at heq
    cases heq
  | succ fuel ih =>
    unfold hullFrontTrimM
    have ⟨hv₁, hlist₁, hp2⟩ := d.peekFront2M_spec hv
    simp only [ret_bind]
    set p2 := ⟪d.peekFront2M⟫.1
    set d₁ := ⟪d.peekFront2M⟫.2
    cases hdl : d.toList with
    | nil =>
      have hp_none : p2 = none := by rw [hp2, hdl]
      rw [hp_none]
      simp only [ret_pure]
      refine ⟨hv₁, by rwa [hlist₁], hA, by rwa [hlist₁], by rwa [hlist₁],
        by simpa [hlist₁] using hconv,
        (fun _ _ _ heq => by rw [hlist₁, hdl] at heq; cases heq),
        by simpa [hlist₁] using hdom⟩
    | cons c₀ tail =>
      cases tail with
      | nil =>
        have hp_none : p2 = none := by rw [hp2, hdl]
        rw [hp_none]
        simp only [ret_pure]
        refine ⟨hv₁, by rwa [hlist₁], hA, by rwa [hlist₁], by rwa [hlist₁],
          by simpa [hlist₁] using hconv,
          (fun _ _ _ heq => by rw [hlist₁, hdl] at heq; cases heq),
          by simpa [hlist₁] using hdom⟩
      | cons c₁ rest =>
        have hp_some : p2 = some (c₀, c₁) := by rw [hp2, hdl]
        rw [hp_some]
        dsimp only
        split_ifs with hcond
        · simp only [ret_bind]
          have ⟨hv₂, hlist₂⟩ := d₁.popFrontM_spec hv₁
          have hdl₂ : ⟪d₁.popFrontM⟫.toList = c₁ :: rest := by
            rw [hlist₂, hlist₁, hdl]; rfl
          have hf₂ : ⟪d₁.popFrontM⟫.toList.length ≤ fuel := by
            rw [hdl₂]; rw [hdl] at hf; simp only [List.length_cons] at hf ⊢; omega
          apply ih ⟪d₁.popFrontM⟫ hf₂ hv₂
          · intro c hc
            exact hmem c (by rw [hdl]; rw [hdl₂] at hc; exact List.mem_cons_of_mem c₀ hc)
          · rw [hdl₂]
            constructor
            · intro h; cases h
            · intro hA0
              have := hnil.mpr hA0
              rw [hdl] at this; cases this
          · rw [hdl₂]
            rw [hdl] at hmono
            exact (List.pairwise_cons.mp hmono).2
          · intro l₁ a b c l₂ heq
            rw [hdl₂] at heq
            exact hconv (c₀ :: l₁) a b c l₂ (by rw [hdl, heq]; rfl)
          · intro v hvA hvR hvh a ha hay hahit
            obtain ⟨c, hc, hcy, hchit⟩ := hdom v hvA hvR hvh a ha hay hahit
            rw [hdl] at hc
            rcases List.mem_cons.mp hc with hc_eq | hc'
            · rw [hc_eq] at hcy hchit
              have hx01 : c₀.1 < c₁.1 := by
                rw [hdl] at hmono
                exact (List.pairwise_cons.mp hmono).1 c₁ List.mem_cons_self
              have hc₀_mem : c₀ ∈ A := hmem c₀ (by rw [hdl]; exact List.mem_cons_self)
              have hc₁_mem : c₁ ∈ A :=
                hmem c₁ (by rw [hdl]; exact List.mem_cons_of_mem c₀ List.mem_cons_self)
              have hx1v : c₁.1 < v.1 := hvA c₁ hc₁_mem
              have hc₁hit : (rayHitX c₀ v h : WithTop ℝ) < R :=
                (WithTop.coe_le_coe.mpr hchit).trans_lt hahit
              have ⟨hc₁y, hc₁le⟩ := front_pop_dominance hx01 hx1v (hA c₁ hc₁_mem).1 hvR
                hvh hcond hcy hc₁hit
              exact ⟨c₁, by rw [hdl₂]; exact List.mem_cons_self, hc₁y, hc₁le.trans hchit⟩
            · exact ⟨c, by rw [hdl₂]; exact hc', hcy, hchit⟩
        · simp only [ret_pure]
          refine ⟨hv₁, by rwa [hlist₁], hA, by rwa [hlist₁], by rwa [hlist₁],
            by simpa [hlist₁] using hconv, ?_, by simpa [hlist₁] using hdom⟩
          intro a b r' heq
          rw [hlist₁, hdl] at heq
          cases heq
          exact not_le.mp hcond

/-- Back-popping loop for lower convex hull: pops `c₁` from back while
`segSlope c₁ a ≤ segSlope c₀ c₁`. -/
noncomputable def hullBackPopM (a : ℝ × ℝ) :
    ℕ → Deque (ℝ × ℝ) → TimeM ℕ (Deque (ℝ × ℝ))
  | 0, d => pure d
  | fuel + 1, d => do
    let (p2, d₁) ← d.peekBack2M
    match p2 with
    | some (c₀, c₁) =>
      if segSlope c₁ a ≤ segSlope c₀ c₁ then
        let d₂ ← d₁.popBackM
        hullBackPopM a fuel d₂
      else
        pure d₁
    | none => pure d₁

/-- Potential bound for `hullBackPopM`: amortized cost is at most `+ 7` regardless of `fuel`. -/
theorem hullBackPopM_pot (a : ℝ × ℝ) (fuel : ℕ) (d : Deque (ℝ × ℝ)) (hv : d.Valid) :
    (hullBackPopM a fuel d).time + ⟪hullBackPopM a fuel d⟫.pot ≤ d.pot + 7 := by
  induction fuel generalizing d with
  | zero => simp [hullBackPopM]
  | succ fuel ih =>
    unfold hullBackPopM
    have ⟨hv₁, hlist₁, hp2⟩ := d.peekBack2M_spec hv
    have hpot₁ := d.peekBack2M_pot hv
    simp only [time_bind, ret_bind]
    set p2 := ⟪d.peekBack2M⟫.1
    set d₁ := ⟪d.peekBack2M⟫.2
    cases hp : p2 with
    | none =>
      simp only [time_pure, ret_pure]
      omega
    | some pair =>
      rcases pair with ⟨c₀, c₁⟩
      dsimp only
      split_ifs with hcond
      · have hne : d₁.toList ≠ [] := by
          rw [hlist₁]
          intro h0
          rw [h0] at hp2
          rw [hp] at hp2
          cases hp2
        have ⟨hv₂, _⟩ := d₁.popBackM_spec hv₁
        have hpot₂ := d₁.popBackM_pot hv₁ hne
        simp only [time_bind, ret_bind]
        have hrec := ih ⟪d₁.popBackM⟫ hv₂
        omega
      · simp only [time_pure, ret_pure]
        omega

private lemma pairwise_prefix {α : Type*} {R : α → α → Prop} {l : List α} {x : α}
    (h : (l ++ [x]).Pairwise R) : l.Pairwise R :=
  (List.pairwise_append.mp h).1

private lemma hullBackPopM_spec (h : ℝ) (R : WithTop ℝ) (A : List (ℝ × ℝ)) (a : ℝ × ℝ) (fuel : ℕ)
    (d : Deque (ℝ × ℝ)) (hf : d.toList.length ≤ fuel)
    (hv : d.Valid)
    (hmem : ∀ c ∈ d.toList, c ∈ A)
    (ha_gt : ∀ c ∈ d.toList, c.1 < a.1)
    (hmono : d.toList.Pairwise (fun p q => p.1 < q.1))
    (hconv : ∀ l₁ x y z l₂, d.toList = l₁ ++ x :: y :: z :: l₂ → segSlope x y < segSlope y z)
    (hdom : ∀ v : ℝ × ℝ, (∀ p ∈ a :: A, p.1 < v.1) → (v.1 : WithTop ℝ) ≤ R → v.2 ≤ h →
      ∀ p ∈ a :: A, p.2 < v.2 → (rayHitX p v h : WithTop ℝ) < R →
        ∃ c ∈ d.toList ++ [a], c.2 < v.2 ∧ rayHitX c v h ≤ rayHitX p v h) :
    let d' := ⟪hullBackPopM a fuel d⟫
    d'.Valid ∧
    (∀ c ∈ d'.toList, c ∈ A) ∧
    (∀ c ∈ d'.toList, c.1 < a.1) ∧
    d'.toList.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ l₁ x y z l₂, d'.toList ++ [a] = l₁ ++ x :: y :: z :: l₂ → segSlope x y < segSlope y z) ∧
    (∀ v : ℝ × ℝ, (∀ p ∈ a :: A, p.1 < v.1) → (v.1 : WithTop ℝ) ≤ R → v.2 ≤ h →
      ∀ p ∈ a :: A, p.2 < v.2 → (rayHitX p v h : WithTop ℝ) < R →
        ∃ c ∈ d'.toList ++ [a], c.2 < v.2 ∧ rayHitX c v h ≤ rayHitX p v h) := by
  induction fuel generalizing d with
  | zero =>
    have hlen0 : d.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hullBackPopM, ret_pure]
    refine ⟨hv, hmem, ha_gt, hmono, ?_, hdom⟩
    intro l₁ x y z l₂ heq
    rw [hlen0] at heq
    have hlen := congrArg List.length heq
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  | succ fuel ih =>
    unfold hullBackPopM
    have ⟨hv₁, hlist₁, hp2⟩ := d.peekBack2M_spec hv
    simp only [ret_bind]
    set p2 := ⟪d.peekBack2M⟫.1
    set d₁ := ⟪d.peekBack2M⟫.2
    cases hrev : d.toList.reverse with
    | nil =>
      have hdl : d.toList = [] := List.reverse_eq_nil_iff.mp hrev
      have hp_none : p2 = none := by rw [hp2, hrev]
      rw [hp_none]
      simp only [ret_pure]
      refine ⟨hv₁, by rwa [hlist₁], by rwa [hlist₁], by rwa [hlist₁], ?_,
        by simpa [hlist₁] using hdom⟩
      intro l₁ x y z l₂ heq
      rw [hlist₁, hdl] at heq
      have hlen := congrArg List.length heq
      simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    | cons c₁ rest =>
      cases rest with
      | nil =>
        have hdl : d.toList = [c₁] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hp_none : p2 = none := by rw [hp2, hrev]
        rw [hp_none]
        simp only [ret_pure]
        refine ⟨hv₁, by rwa [hlist₁], by rwa [hlist₁], by rwa [hlist₁], ?_,
          by simpa [hlist₁] using hdom⟩
        intro l₁ x y z l₂ heq
        rw [hlist₁, hdl] at heq
        have hlen := congrArg List.length heq
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
          List.length_append] at hlen
        omega
      | cons c₀ rest' =>
        have hdl : d.toList = rest'.reverse ++ [c₀, c₁] := by
          have := congrArg List.reverse hrev
          simpa [List.append_assoc] using this
        have hp_some : p2 = some (c₀, c₁) := by rw [hp2, hrev]
        rw [hp_some]
        dsimp only
        split_ifs with hcond
        · simp only [ret_bind]
          have ⟨hv₂, hlist₂⟩ := d₁.popBackM_spec hv₁
          have hdl₂ : ⟪d₁.popBackM⟫.toList = rest'.reverse ++ [c₀] := by
            rw [hlist₂, hlist₁, hdl]
            simp [List.dropLast_append_of_ne_nil]
          have hf₂ : ⟪d₁.popBackM⟫.toList.length ≤ fuel := by
            rw [hdl₂]; rw [hdl] at hf
            simp only [List.length_append, List.length_cons, List.length_nil] at hf ⊢
            omega
          have hsub : ∀ c ∈ ⟪d₁.popBackM⟫.toList, c ∈ d.toList := by
            intro c hc
            rw [hdl₂] at hc
            rw [hdl]
            rcases List.mem_append.mp hc with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_singleton.mp h2 with rfl
              exact List.mem_append_right _ List.mem_cons_self
          have hmono₂ : ⟪d₁.popBackM⟫.toList.Pairwise (fun p q => p.1 < q.1) := by
            rw [hdl₂]
            have hdl' : d.toList = (rest'.reverse ++ [c₀]) ++ [c₁] := by
              rw [hdl, List.append_assoc]; rfl
            rw [hdl'] at hmono
            exact pairwise_prefix hmono
          have hconv₂ : ∀ l₁ x y z l₂, ⟪d₁.popBackM⟫.toList = l₁ ++ x :: y :: z :: l₂ →
              segSlope x y < segSlope y z := by
            intro l₁ x y z l₂ heq
            have heq' : d.toList = l₁ ++ x :: y :: z :: (l₂ ++ [c₁]) := by
              have hdl' : d.toList = (rest'.reverse ++ [c₀]) ++ [c₁] := by
                rw [hdl, List.append_assoc]; rfl
              rw [hdl', ← hdl₂, heq]
              simp [List.append_assoc]
            exact hconv l₁ x y z (l₂ ++ [c₁]) heq'
          apply ih ⟪d₁.popBackM⟫ hf₂ hv₂ (fun c hc => hmem c (hsub c hc))
            (fun c hc => ha_gt c (hsub c hc)) hmono₂ hconv₂
          intro v hvA hvR hvh p hp hpy hphit
          obtain ⟨c, hc, hcy, hchit⟩ := hdom v hvA hvR hvh p hp hpy hphit
          rcases List.mem_append.mp hc with hc_d | hc_a
          · rw [hdl] at hc_d
            rcases List.mem_append.mp hc_d with hc_r | hc_01
            · exact ⟨c, List.mem_append_left _ (by rw [hdl₂]; exact List.mem_append_left _ hc_r),
                hcy, hchit⟩
            · rcases List.mem_cons.mp hc_01 with hc_eq | hc_1
              · rw [hc_eq] at hcy hchit
                exact ⟨c₀, List.mem_append_left _
                  (by rw [hdl₂]; exact List.mem_append_right _ List.mem_cons_self), hcy, hchit⟩
              · rcases List.mem_singleton.mp hc_1 with hc_eq
                rw [hc_eq] at hcy hchit
                have hx01 : c₀.1 < c₁.1 := by
                  rw [hdl] at hmono
                  have hpair := (List.pairwise_append.mp hmono).2.1
                  exact (List.pairwise_cons.mp hpair).1 c₁ List.mem_cons_self
                have hx1a : c₁.1 < a.1 := ha_gt c₁ (by rw [hdl]; simp)
                have hxav : a.1 < v.1 := hvA a List.mem_cons_self
                rcases back_pop_dominance hx01 hx1a hxav hcond with hle0 | hlea
                · have ⟨hc₀y, hc₀le⟩ :=
                    rayHitX_le_of_segSlope_le (hx1a.trans hxav) (hx01.trans (hx1a.trans hxav))
                      hcy hvh hle0
                  exact ⟨c₀, List.mem_append_left _
                    (by rw [hdl₂]; exact List.mem_append_right _ List.mem_cons_self),
                    hc₀y, hc₀le.trans hchit⟩
                · have ⟨hay, hale⟩ :=
                    rayHitX_le_of_segSlope_le (hx1a.trans hxav) hxav hcy hvh hlea
                  exact ⟨a, List.mem_append_right _ List.mem_cons_self, hay, hale.trans hchit⟩
          · exact ⟨c, List.mem_append_right _ hc_a, hcy, hchit⟩
        · simp only [ret_pure]
          refine ⟨hv₁, by rwa [hlist₁], by rwa [hlist₁], by rwa [hlist₁], ?_,
            by simpa [hlist₁] using hdom⟩
          intro l₁ x y z l₂ heq
          rw [hlist₁] at heq
          cases l₂ with
          | nil =>
            have h1 : d.toList = l₁ ++ [x, y] ∧ a = z := by
              have hdrop' : d.toList = l₁ ++ [x, y] := by
                have h2 : (l₁ ++ [x, y, z]).dropLast = l₁ ++ [x, y] := by
                  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
                  rfl
                rw [← h2]
                simpa [List.dropLast_append_of_ne_nil] using congrArg List.dropLast heq
              have hlast' : a = z := by
                have h2 : (l₁ ++ [x, y, z]).getLast? = some z := by
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
                have h3 : (d.toList ++ [a]).getLast? = some a := by
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
                rw [heq, h2] at h3
                exact (Option.some.inj h3).symm
              exact ⟨hdrop', hlast'⟩
            obtain ⟨hd_eq, rfl⟩ := h1
            have hrev' : d.toList.reverse = y :: x :: l₁.reverse := by
              rw [hd_eq]; simp [List.reverse_append]
            rw [hrev'] at hrev
            cases hrev
            exact not_le.mp hcond
          | cons w l₂' =>
            have hd_eq : d.toList = l₁ ++ x :: y :: z :: (w :: l₂').dropLast := by
              have hdrop := congrArg List.dropLast heq
              have h1 : (d.toList ++ [a]).dropLast = d.toList := by
                rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
                simp
              rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hdrop
              simpa [List.dropLast_cons_of_ne_nil] using hdrop
            exact hconv l₁ x y z (w :: l₂').dropLast hd_eq

/-- Push a new unseen endpoint `a` onto the lower-hull deque `d` in amortized $O(1)$ time,
deduplicating if `a.1 ≤ last.1` and restoring both the back lower-hull and front-slope invariants.
-/
noncomputable def hullPushM (h : ℝ) (R : WithTop ℝ) (a : ℝ × ℝ) (d : Deque (ℝ × ℝ)) :
    TimeM ℕ (Deque (ℝ × ℝ)) := do
  let (last?, d₀) ← d.peekBackM
  match last? with
  | some b =>
    if a.1 ≤ b.1 then
      pure d₀
    else
      let d₁ ← hullBackPopM a (d₀.fLen + d₀.bLen) d₀
      let d₂ ← d₁.pushBackM a
      hullFrontTrimM h R (d₂.fLen + d₂.bLen) d₂
  | none =>
    let d₂ ← d₀.pushBackM a
    hullFrontTrimM h R (d₂.fLen + d₂.bLen) d₂

/-- Amortized potential bound for `hullPushM`: adds at most `36` to `time + pot`. -/
theorem hullPushM_pot (h : ℝ) (R : WithTop ℝ) (a : ℝ × ℝ) (d : Deque (ℝ × ℝ)) (hv : d.Valid) :
    (hullPushM h R a d).time + ⟪hullPushM h R a d⟫.pot ≤ d.pot + 36 := by
  unfold hullPushM
  have ⟨hv₀, _, _⟩ := d.peekBackM_spec hv
  have hpot₀ := d.peekBackM_pot hv
  simp only [time_bind, ret_bind]
  set last? := ⟪d.peekBackM⟫.1
  set d₀ := ⟪d.peekBackM⟫.2
  cases last? with
  | none =>
    simp only [time_bind, ret_bind]
    have ⟨hv₂, _⟩ := d₀.pushBackM_spec a hv₀
    have hpot₂ := d₀.pushBackM_pot a
    have hpot₃ := hullFrontTrimM_pot h R (⟪d₀.pushBackM a⟫.fLen + ⟪d₀.pushBackM a⟫.bLen)
      ⟪d₀.pushBackM a⟫ hv₂
    omega
  | some b =>
    dsimp only
    split_ifs
    · simp only [time_pure, ret_pure]
      omega
    · simp only [time_bind, ret_bind]
      have hpot₁ := hullBackPopM_pot a (d₀.fLen + d₀.bLen) d₀ hv₀
      have hv₁ : ⟪hullBackPopM a (d₀.fLen + d₀.bLen) d₀⟫.Valid := by
        have hval : ∀ (f : ℕ) (q : Deque (ℝ × ℝ)), q.Valid → ⟪hullBackPopM a f q⟫.Valid := by
          intro f
          induction f with
          | zero => intro q hq; simpa [hullBackPopM] using hq
          | succ f ih =>
            intro q hq
            unfold hullBackPopM
            have ⟨hq', _, _⟩ := q.peekBack2M_spec hq
            simp only [ret_bind]
            cases ⟪q.peekBack2M⟫.1 with
            | none => exact hq'
            | some pair =>
              rcases pair with ⟨c₀, c₁⟩
              dsimp only
              split_ifs
              · exact ih _ (⟪q.peekBack2M⟫.2.popBackM_spec hq').1
              · exact hq'
        exact hval _ _ hv₀
      set d₁ := ⟪hullBackPopM a (d₀.fLen + d₀.bLen) d₀⟫
      have ⟨hv₂, _⟩ := d₁.pushBackM_spec a hv₁
      have hpot₂ := d₁.pushBackM_pot a
      have hpot₃ := hullFrontTrimM_pot h R (⟪d₁.pushBackM a⟫.fLen + ⟪d₁.pushBackM a⟫.bLen)
        ⟪d₁.pushBackM a⟫ hv₂
      omega

/-- Exactness of `hullPushM`: if `a` lies strictly right of all prior points in `A` with
`(a.1 : WithTop ℝ) < R` and `a.2 ≤ h`, then `hullPushM h R a d` preserves `HullInv h R (a :: A)`.
-/
theorem hullPushM_spec (h : ℝ) (R : WithTop ℝ) (A : List (ℝ × ℝ)) (a : ℝ × ℝ) (d : Deque (ℝ × ℝ))
    (hinv : HullInv h R A d) (haR : (a.1 : WithTop ℝ) < R) (hah : a.2 ≤ h)
    (ha_gt : ∀ p ∈ A, p.1 < a.1) :
    HullInv h R (a :: A) ⟪hullPushM h R a d⟫ := by
  obtain ⟨hv, hmem, hA, hnil, hmono, hconv, _, hdom⟩ := hinv
  unfold hullPushM
  have ⟨hv₀, hlist₀, hlast⟩ := d.peekBackM_spec hv
  simp only [ret_bind]
  set last? := ⟪d.peekBackM⟫.1
  set d₀ := ⟪d.peekBackM⟫.2
  have hA' : ∀ p ∈ a :: A, (p.1 : WithTop ℝ) < R ∧ p.2 ≤ h := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨haR, hah⟩
    · exact hA p hp'
  have hdom' : ∀ v : ℝ × ℝ, (∀ p ∈ a :: A, p.1 < v.1) → (v.1 : WithTop ℝ) ≤ R → v.2 ≤ h →
      ∀ p ∈ a :: A, p.2 < v.2 → (rayHitX p v h : WithTop ℝ) < R →
        ∃ c ∈ d₀.toList ++ [a], c.2 < v.2 ∧ rayHitX c v h ≤ rayHitX p v h := by
    intro v hvA hvR hvh p hp hpy hphit
    rcases List.mem_cons.mp hp with hp_eq | hp'
    · rw [hp_eq] at hpy ⊢
      exact ⟨a, List.mem_append_right _ List.mem_cons_self, hpy, le_rfl⟩
    · obtain ⟨c, hc, hcy, hchit⟩ :=
        hdom v (fun q hq => hvA q (List.mem_cons_of_mem a hq)) hvR hvh p hp' hpy hphit
      exact ⟨c, List.mem_append_left _ (by rwa [hlist₀]), hcy, hchit⟩
  cases hlast_eq : last? with
  | none =>
    have hd_nil : d₀.toList = [] := by
      rw [hlist₀]
      exact List.getLast?_eq_none_iff.mp (hlast ▸ hlast_eq)
    simp only [ret_bind]
    have ⟨hv₂, hlist₂⟩ := d₀.pushBackM_spec a hv₀
    have htoList₂ : ⟪d₀.pushBackM a⟫.toList = [a] := by rw [hlist₂, hd_nil]; rfl
    apply hullFrontTrimM_spec h R (a :: A) _ _ (by rw [Deque.toList_length hv₂]) hv₂
    · intro c hc
      rw [htoList₂] at hc
      rcases List.mem_singleton.mp hc with rfl
      exact List.mem_cons_self
    · exact hA'
    · rw [htoList₂]; simp
    · rw [htoList₂]; exact List.pairwise_singleton _ _
    · intro l₁ x y z l₂ heq
      rw [htoList₂] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    · simpa [htoList₂, hd_nil] using hdom'
  | some b =>
    have hb_mem : b ∈ d.toList := List.mem_of_getLast? (hlast ▸ hlast_eq)
    have hba : b.1 < a.1 := ha_gt b (hmem b hb_mem)
    have hnot : ¬ a.1 ≤ b.1 := not_le.mpr hba
    dsimp only
    simp only [hnot, ↓reduceIte]
    simp only [ret_bind]
    have ⟨hv₁, hmem₁, hagt₁, hmono₁, hconv₁, hdom₁⟩ :=
      hullBackPopM_spec h R A a (d₀.fLen + d₀.bLen) d₀ (by rw [Deque.toList_length hv₀]) hv₀
        (by rwa [hlist₀]) (fun c hc => ha_gt c (hmem c (hlist₀ ▸ hc))) (by rwa [hlist₀])
        (by simpa [hlist₀] using hconv) hdom'
    set d₁ := ⟪hullBackPopM a (d₀.fLen + d₀.bLen) d₀⟫
    have ⟨hv₂, hlist₂⟩ := d₁.pushBackM_spec a hv₁
    apply hullFrontTrimM_spec h R (a :: A) _ _ (by rw [Deque.toList_length hv₂]) hv₂
    · intro c hc
      rw [hlist₂] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact List.mem_cons_of_mem a (hmem₁ c h1)
      · rcases List.mem_singleton.mp h2 with rfl
        exact List.mem_cons_self
    · exact hA'
    · rw [hlist₂]; simp
    · rw [hlist₂, List.pairwise_append]
      exact ⟨hmono₁, List.pairwise_singleton _ _, fun c hc y hy => by
        rcases List.mem_singleton.mp hy with rfl
        exact hagt₁ c hc⟩
    · intro l₁ x y z l₂ heq
      rw [hlist₂] at heq
      exact hconv₁ l₁ x y z l₂ heq
    · simpa [hlist₂] using hdom₁

/-- Tighten `R` against an incoming vertex `v` in amortized $O(1)$ time, popping obsolete front
elements of `d` whenever they are dominated under the current or tightened `R`. -/
noncomputable def hullTightenM (h : ℝ) (v : ℝ × ℝ) :
    ℕ → WithTop ℝ → Deque (ℝ × ℝ) → TimeM ℕ (WithTop ℝ × Deque (ℝ × ℝ))
  | 0, R, d => pure (R, d)
  | fuel + 1, R, d => do
    let (p2, d₁) ← d.peekFront2M
    match p2 with
    | some (c₀, c₁) =>
      if segSlope c₀ c₁ ≤ slopeToR c₁ R h then
        let d₂ ← d₁.popFrontM
        hullTightenM h v fuel R d₂
      else if segSlope c₀ v ≤ slopeToR c₀ R h then
        pure (R, d₁)
      else
        let R₁ : WithTop ℝ := (rayHitX c₀ v h : WithTop ℝ)
        if v.2 = h then
          pure (R₁, d₁)
        else if segSlope c₀ c₁ ≤ slopeToR c₁ R₁ h then
          let d₂ ← d₁.popFrontM
          hullTightenM h v fuel R₁ d₂
        else
          pure (R₁, d₁)
    | none =>
      let (p1, d₂) ← d₁.peekFrontM
      match p1 with
      | none => pure (R, d₂)
      | some c₀ =>
        if segSlope c₀ v ≤ slopeToR c₀ R h then
          pure (R, d₂)
        else
          pure ((rayHitX c₀ v h : WithTop ℝ), d₂)

/-- Amortized potential bound for `hullTightenM`: adds at most `13` to `time + pot`. -/
theorem hullTightenM_pot (h : ℝ) (v : ℝ × ℝ) (fuel : ℕ) (R : WithTop ℝ) (d : Deque (ℝ × ℝ))
    (hv : d.Valid) :
    (hullTightenM h v fuel R d).time + ⟪hullTightenM h v fuel R d⟫.2.pot ≤ d.pot + 13 := by
  induction fuel generalizing R d with
  | zero => simp [hullTightenM]
  | succ fuel ih =>
    unfold hullTightenM
    have ⟨hv₁, hlist₁, hp2⟩ := d.peekFront2M_spec hv
    have hpot₁ := d.peekFront2M_pot hv
    simp only [time_bind, ret_bind]
    set p2 := ⟪d.peekFront2M⟫.1
    set d₁ := ⟪d.peekFront2M⟫.2
    cases hp : p2 with
    | none =>
      have ⟨_, _, _⟩ := d₁.peekFrontM_spec hv₁
      have hpot₂ := d₁.peekFrontM_pot hv₁
      simp only [time_bind, ret_bind]
      cases ⟪d₁.peekFrontM⟫.1 with
      | none =>
        simp only [time_pure, ret_pure]
        omega
      | some c₀ =>
        dsimp only
        split_ifs <;> (simp only [time_pure, ret_pure]; omega)
    | some pair =>
      rcases pair with ⟨c₀, c₁⟩
      dsimp only
      have hne : d₁.toList ≠ [] := by
        rw [hlist₁]
        intro h0
        rw [h0] at hp2
        rw [hp] at hp2
        cases hp2
      split_ifs with h0 h1 h2 h3
      · have ⟨hv₂, _⟩ := d₁.popFrontM_spec hv₁
        have hpot₂ := d₁.popFrontM_pot hv₁ hne
        simp only [time_bind, ret_bind]
        have hrec := ih R ⟪d₁.popFrontM⟫ hv₂
        omega
      · simp only [time_pure, ret_pure]; omega
      · simp only [time_pure, ret_pure]; omega
      · have ⟨hv₂, _⟩ := d₁.popFrontM_spec hv₁
        have hpot₂ := d₁.popFrontM_pot hv₁ hne
        simp only [time_bind, ret_bind]
        have hrec := ih (rayHitX c₀ v h : WithTop ℝ) ⟪d₁.popFrontM⟫ hv₂
        omega
      · simp only [time_pure, ret_pure]; omega

/-- Weak invariant without the front-slope condition, used internally for `hullTightenM`
recursion. -/
private def PreHullInv (h : ℝ) (R : WithTop ℝ) (A : List (ℝ × ℝ)) (d : Deque (ℝ × ℝ)) : Prop :=
  d.Valid ∧
  (∀ c ∈ d.toList, c ∈ A) ∧
  (∀ a ∈ A, (a.1 : WithTop ℝ) < R ∧ a.2 ≤ h) ∧
  (d.toList = [] ↔ A = []) ∧
  d.toList.Pairwise (fun p q => p.1 < q.1) ∧
  (∀ l₁ a b c l₂, d.toList = l₁ ++ a :: b :: c :: l₂ → segSlope a b < segSlope b c) ∧
  (∀ v : ℝ × ℝ, (∀ a ∈ A, a.1 < v.1) → (v.1 : WithTop ℝ) ≤ R → v.2 ≤ h →
    ∀ a ∈ A, a.2 < v.2 → (rayHitX a v h : WithTop ℝ) < R →
      ∃ c ∈ d.toList, c.2 < v.2 ∧ rayHitX c v h ≤ rayHitX a v h)

private lemma hullTightenM_spec_aux (h : ℝ) (v : ℝ × ℝ) (A : List (ℝ × ℝ)) (fuel : ℕ)
    (R : WithTop ℝ) (d : Deque (ℝ × ℝ)) (hf : d.toList.length ≤ fuel)
    (hinv : PreHullInv h R A d)
    (hvA : ∀ a ∈ A, a.1 < v.1) (hvR : (v.1 : WithTop ℝ) < R) (hvh : v.2 ≤ h) :
    let res := ⟪hullTightenM h v fuel R d⟫
    res.1 ≤ R ∧
    (v.1 : WithTop ℝ) ≤ res.1 ∧
    (∀ a ∈ A, a.2 < v.2 → res.1 ≤ (rayHitX a v h : WithTop ℝ)) ∧
    (res.1 = R ∨ ∃ a ∈ A, a.2 < v.2 ∧ res.1 = (rayHitX a v h : WithTop ℝ)) ∧
    ((v.1 : WithTop ℝ) < res.1 → HullInv h res.1 A res.2) := by
  induction fuel generalizing R d with
  | zero =>
    obtain ⟨hv, hmem, hA, hnil, hmono, hconv, hdom⟩ := hinv
    have hlen0 : d.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hA0 : A = [] := hnil.mp hlen0
    subst hA0
    simp only [hullTightenM, ret_pure]
    refine ⟨le_rfl, hvR.le, (fun _ ha => nomatch ha), Or.inl trivial, fun _ => ?_⟩
    exact ⟨hv, hmem, hA, hnil, hmono, hconv,
      (fun _ _ _ heq => by rw [hlen0] at heq; cases heq), hdom⟩
  | succ fuel ih =>
    obtain ⟨hv, hmem, hA, hnil, hmono, hconv, hdom⟩ := hinv
    unfold hullTightenM
    have ⟨hv₁, hlist₁, hp2⟩ := d.peekFront2M_spec hv
    simp only [ret_bind]
    set p2 := ⟪d.peekFront2M⟫.1
    set d₁ := ⟪d.peekFront2M⟫.2
    cases hdl : d.toList with
    | nil =>
      have hp_none : p2 = none := by rw [hp2, hdl]
      rw [hp_none]
      have ⟨hv₂, hlist₂, hp1⟩ := d₁.peekFrontM_spec hv₁
      have hp1_none : ⟪d₁.peekFrontM⟫.1 = none := by rw [hp1, hlist₁, hdl]; rfl
      simp only [ret_bind, hp1_none, ret_pure]
      have hA0 : A = [] := hnil.mp hdl
      subst hA0
      refine ⟨le_rfl, hvR.le, (fun _ ha => nomatch ha), Or.inl trivial, fun _ => ?_⟩
      exact ⟨hv₂, by rwa [hlist₂, hlist₁], hA, by rwa [hlist₂, hlist₁],
        by rwa [hlist₂, hlist₁], by simp [hlist₂, hlist₁, hdl],
        (fun _ _ _ heq => by rw [hlist₂, hlist₁, hdl] at heq; cases heq),
        by simp [hlist₂, hlist₁]⟩
    | cons c₀ tail =>
      have hc₀A : c₀ ∈ A := hmem c₀ (by rw [hdl]; exact List.mem_cons_self)
      have hc₀v : c₀.1 < v.1 := hvA c₀ hc₀A
      have hc₀h : c₀.2 ≤ h := (hA c₀ hc₀A).2
      cases tail with
      | nil =>
        have hp_none : p2 = none := by rw [hp2, hdl]
        rw [hp_none]
        have ⟨hv₂, hlist₂, hp1⟩ := d₁.peekFrontM_spec hv₁
        have hp1_some : ⟪d₁.peekFrontM⟫.1 = some c₀ := by rw [hp1, hlist₁, hdl]; rfl
        simp only [ret_bind, hp1_some]
        set d₂ := ⟪d₁.peekFrontM⟫.2
        have hdl₂ : d₂.toList = [c₀] := by rw [hlist₂, hlist₁, hdl]
        split_ifs with hno
        · simp only [ret_pure]
          refine ⟨le_rfl, hvR.le, fun a ha hay => ?_, Or.inl trivial, fun _ => ?_⟩
          · by_contra hlt
            obtain ⟨c, hc, hcy, hchit⟩ := hdom v hvA hvR.le hvh a ha hay (not_le.mp hlt)
            rw [hdl] at hc
            rcases List.mem_singleton.mp hc with rfl
            have hgt := (slopeToR_lt_segSlope_iff hc₀v hvR hc₀h).mpr
              ⟨hcy, (WithTop.coe_le_coe.mpr hchit).trans_lt (not_le.mp hlt)⟩
            linarith
          · exact ⟨hv₂, by rwa [hlist₂, hlist₁], hA, by rwa [hlist₂, hlist₁],
              by rwa [hlist₂, hlist₁], by simpa [hlist₂, hlist₁] using hconv,
              (fun _ _ _ heq => by rw [hdl₂] at heq; cases heq),
              by simpa [hlist₂, hlist₁] using hdom⟩
        · simp only [ret_pure]
          have hgt : slopeToR c₀ R h < segSlope c₀ v := not_le.mp hno
          have ⟨hc₀y, hR₁lt⟩ := (slopeToR_lt_segSlope_iff hc₀v hvR hc₀h).mp hgt
          set R₁ : WithTop ℝ := (rayHitX c₀ v h : WithTop ℝ)
          have hvR₁ : (v.1 : WithTop ℝ) ≤ R₁ :=
            WithTop.coe_le_coe.mpr (rayHitX_ge_right_x hc₀v hc₀y hvh)
          refine ⟨hR₁lt.le, hvR₁, fun a ha hay => ?_, Or.inr ⟨c₀, hc₀A, hc₀y, rfl⟩,
            fun hvR₁_lt => ?_⟩
          · by_contra hlt
            have hlt' : (rayHitX a v h : WithTop ℝ) < R₁ := not_le.mp hlt
            obtain ⟨c, hc, _, hchit⟩ := hdom v hvA hvR.le hvh a ha hay (hlt'.trans hR₁lt)
            rw [hdl] at hc
            rcases List.mem_singleton.mp hc with rfl
            exact hlt'.not_ge (WithTop.coe_le_coe.mpr hchit)
          · refine ⟨hv₂, by rwa [hlist₂, hlist₁],
              (fun a ha => ⟨(WithTop.coe_lt_coe.mpr (hvA a ha)).trans hvR₁_lt, (hA a ha).2⟩),
              by rwa [hlist₂, hlist₁], by rwa [hlist₂, hlist₁],
              by simpa [hlist₂, hlist₁] using hconv,
              (fun _ _ _ heq => by rw [hdl₂] at heq; cases heq), ?_⟩
            intro v' hv'A hv'R₁ hv'h a ha hay hahit
            have ⟨c, hc, hcy, hchit⟩ :=
              hdom v' hv'A (hv'R₁.trans hR₁lt.le) hv'h a ha hay (hahit.trans hR₁lt)
            exact ⟨c, by rwa [hlist₂, hlist₁], hcy, hchit⟩
      | cons c₁ rest =>
        have hp_some : p2 = some (c₀, c₁) := by rw [hp2, hdl]
        rw [hp_some]
        have hx01 : c₀.1 < c₁.1 := by
          rw [hdl] at hmono; exact (List.pairwise_cons.mp hmono).1 c₁ List.mem_cons_self
        have hc₁A : c₁ ∈ A :=
          hmem c₁ (by rw [hdl]; exact List.mem_cons_of_mem c₀ List.mem_cons_self)
        dsimp only
        split_ifs with hpop0 hno hvh_eq hpop1
        · simp only [ret_bind]
          have ⟨hv₂, hlist₂⟩ := d₁.popFrontM_spec hv₁
          have hdl₂ : ⟪d₁.popFrontM⟫.toList = c₁ :: rest := by rw [hlist₂, hlist₁, hdl]; rfl
          have hf₂ : ⟪d₁.popFrontM⟫.toList.length ≤ fuel := by
            rw [hdl₂]; rw [hdl] at hf; simp only [List.length_cons] at hf ⊢; omega
          have hpre₂ : PreHullInv h R A ⟪d₁.popFrontM⟫ := by
            refine ⟨hv₂, ?_, hA, ?_, ?_, ?_, ?_⟩
            · intro c hc
              exact hmem c (by rw [hdl]; rw [hdl₂] at hc; exact List.mem_cons_of_mem c₀ hc)
            · rw [hdl₂]
              exact ⟨(fun h => nomatch h),
                fun hA0 => by have := hnil.mpr hA0; rw [hdl] at this; cases this⟩
            · rw [hdl₂]; rw [hdl] at hmono; exact (List.pairwise_cons.mp hmono).2
            · intro l₁ x y z l₂ heq; rw [hdl₂] at heq
              exact hconv (c₀ :: l₁) x y z l₂ (by rw [hdl, heq]; rfl)
            · intro v' hv'A hv'R hv'h a ha hay hahit
              obtain ⟨c, hc, hcy, hchit⟩ := hdom v' hv'A hv'R hv'h a ha hay hahit
              rw [hdl] at hc
              rcases List.mem_cons.mp hc with hc_eq | hc'
              · rw [hc_eq] at hcy hchit
                have hc₀hit : (rayHitX c₀ v' h : WithTop ℝ) < R :=
                  (WithTop.coe_le_coe.mpr hchit).trans_lt hahit
                have ⟨hc₁y, hc₁le⟩ := front_pop_dominance hx01 (hv'A c₁ hc₁A) (hA c₁ hc₁A).1 hv'R
                  hv'h hpop0 hcy hc₀hit
                exact ⟨c₁, by rw [hdl₂]; exact List.mem_cons_self, hc₁y, hc₁le.trans hchit⟩
              · exact ⟨c, by rw [hdl₂]; exact hc', hcy, hchit⟩
          exact ih R ⟪d₁.popFrontM⟫ hf₂ hpre₂ hvR
        · simp only [ret_pure]
          have hfr : ∀ a b r', d₁.toList = a :: b :: r' → slopeToR b R h < segSlope a b := by
            intro a b r' heq; rw [hlist₁, hdl] at heq; cases heq; exact not_le.mp hpop0
          have hinv₁ : HullInv h R A d₁ :=
            ⟨hv₁, by rwa [hlist₁], hA, by rwa [hlist₁], by rwa [hlist₁],
              by simpa [hlist₁] using hconv, hfr, by simpa [hlist₁] using hdom⟩
          refine ⟨le_rfl, hvR.le, fun a ha hay => ?_, Or.inl trivial, fun _ => hinv₁⟩
          by_contra hlt
          obtain ⟨c, hc, hcy, hchit⟩ := hdom v hvA hvR.le hvh a ha hay (not_le.mp hlt)
          have hall := lowerChain_no_improve (by rwa [← hdl])
            (fun x hx => (hA x (hmem x (by rwa [hdl]))).1)
            (fun x hx => hvA x (hmem x (by rwa [hdl]))) hvR
            (by simpa [← hdl] using hconv) (fun b r' heq => by cases heq; exact not_le.mp hpop0) hno
          have hcle := hall c (by rwa [← hdl])
          have hgt := (slopeToR_lt_segSlope_iff (hvA c (hmem c hc)) hvR (hA c (hmem c hc)).2).mpr
            ⟨hcy, (WithTop.coe_le_coe.mpr hchit).trans_lt (not_le.mp hlt)⟩
          linarith
        · simp only [ret_pure]
          have hgt : slopeToR c₀ R h < segSlope c₀ v := not_le.mp hno
          have ⟨hc₀y, hR₁lt⟩ := (slopeToR_lt_segSlope_iff hc₀v hvR hc₀h).mp hgt
          have heq_v : rayHitX c₀ v h = v.1 := rayHitX_eq_right_x_of_y_eq hc₀y hvh_eq
          refine ⟨hR₁lt.le, by rw [heq_v], fun a ha hay => ?_,
            Or.inr ⟨c₀, hc₀A, hc₀y, rfl⟩,
            fun hlt => by rw [heq_v] at hlt; exact (lt_irrefl _ hlt).elim⟩
          rw [heq_v]
          exact WithTop.coe_le_coe.mpr (rayHitX_ge_right_x (hvA a ha) hay hvh)
        · simp only [ret_bind]
          have hgt : slopeToR c₀ R h < segSlope c₀ v := not_le.mp hno
          have ⟨hc₀y, hR₁lt⟩ := (slopeToR_lt_segSlope_iff hc₀v hvR hc₀h).mp hgt
          have hvlt : v.2 < h := lt_of_le_of_ne hvh hvh_eq
          set R₁ : WithTop ℝ := (rayHitX c₀ v h : WithTop ℝ)
          have hvR₁ : (v.1 : WithTop ℝ) < R₁ :=
            WithTop.coe_lt_coe.mpr (rayHitX_gt_right_x hc₀v hc₀y hvlt)
          have ⟨hv₂, hlist₂⟩ := d₁.popFrontM_spec hv₁
          have hdl₂ : ⟪d₁.popFrontM⟫.toList = c₁ :: rest := by rw [hlist₂, hlist₁, hdl]; rfl
          have hf₂ : ⟪d₁.popFrontM⟫.toList.length ≤ fuel := by
            rw [hdl₂]; rw [hdl] at hf; simp only [List.length_cons] at hf ⊢; omega
          have hA₁ : ∀ a ∈ A, (a.1 : WithTop ℝ) < R₁ ∧ a.2 ≤ h :=
            fun a ha => ⟨(WithTop.coe_lt_coe.mpr (hvA a ha)).trans hvR₁, (hA a ha).2⟩
          have hpre₂ : PreHullInv h R₁ A ⟪d₁.popFrontM⟫ := by
            refine ⟨hv₂, ?_, hA₁, ?_, ?_, ?_, ?_⟩
            · intro c hc
              exact hmem c (by rw [hdl]; rw [hdl₂] at hc; exact List.mem_cons_of_mem c₀ hc)
            · rw [hdl₂]
              exact ⟨(fun h => nomatch h),
                fun hA0 => by have := hnil.mpr hA0; rw [hdl] at this; cases this⟩
            · rw [hdl₂]; rw [hdl] at hmono; exact (List.pairwise_cons.mp hmono).2
            · intro l₁ x y z l₂ heq; rw [hdl₂] at heq
              exact hconv (c₀ :: l₁) x y z l₂ (by rw [hdl, heq]; rfl)
            · intro v' hv'A hv'R₁ hv'h a ha hay hahit
              obtain ⟨c, hc, hcy, hchit⟩ :=
                hdom v' hv'A (hv'R₁.trans hR₁lt.le) hv'h a ha hay (hahit.trans hR₁lt)
              rw [hdl] at hc
              rcases List.mem_cons.mp hc with hc_eq | hc'
              · rw [hc_eq] at hcy hchit
                have hc₀hit : (rayHitX c₀ v' h : WithTop ℝ) < R₁ :=
                  (WithTop.coe_le_coe.mpr hchit).trans_lt hahit
                have ⟨hc₁y, hc₁le⟩ := front_pop_dominance hx01 (hv'A c₁ hc₁A) (hA₁ c₁ hc₁A).1 hv'R₁
                  hv'h hpop1 hcy hc₀hit
                exact ⟨c₁, by rw [hdl₂]; exact List.mem_cons_self, hc₁y, hc₁le.trans hchit⟩
              · exact ⟨c, by rw [hdl₂]; exact hc', hcy, hchit⟩
          obtain ⟨hle1, hv1, hall1, hwit1, hinv1⟩ := ih R₁ ⟪d₁.popFrontM⟫ hf₂ hpre₂ hvR₁
          refine ⟨hle1.trans hR₁lt.le, hv1, hall1, ?_, hinv1⟩
          rcases hwit1 with heq1 | ⟨a, ha, hay, heqa⟩
          · exact Or.inr ⟨c₀, hc₀A, hc₀y, heq1⟩
          · exact Or.inr ⟨a, ha, hay, heqa⟩
        · simp only [ret_pure]
          have hgt : slopeToR c₀ R h < segSlope c₀ v := not_le.mp hno
          have ⟨hc₀y, hR₁lt⟩ := (slopeToR_lt_segSlope_iff hc₀v hvR hc₀h).mp hgt
          have hvlt : v.2 < h := lt_of_le_of_ne hvh hvh_eq
          set R₁ : WithTop ℝ := (rayHitX c₀ v h : WithTop ℝ)
          have hvR₁ : (v.1 : WithTop ℝ) < R₁ :=
            WithTop.coe_lt_coe.mpr (rayHitX_gt_right_x hc₀v hc₀y hvlt)
          have hfr₁ : ∀ a b r', d₁.toList = a :: b :: r' → slopeToR b R₁ h < segSlope a b := by
            intro a b r' heq; rw [hlist₁, hdl] at heq; cases heq; exact not_le.mp hpop1
          have hno₁ : segSlope c₀ v ≤ slopeToR c₀ R₁ h := by
            rw [slopeToR_coe, segSlope_eq, rayHitX_eq]
            have d1 : v.2 - c₀.2 ≠ 0 := (sub_pos.mpr hc₀y).ne'
            have d2 : v.1 - c₀.1 ≠ 0 := (sub_pos.mpr hc₀v).ne'
            have d3 : h - c₀.2 ≠ 0 := (sub_pos.mpr (hc₀y.trans hvlt)).ne'
            have heq : (h - c₀.2) / (c₀.1 + (h - c₀.2) * (v.1 - c₀.1) / (v.2 - c₀.2) - c₀.1) =
                (v.2 - c₀.2) / (v.1 - c₀.1) := by
              field_simp [d1, d2, d3]
              ring
            rw [heq]
          have hinv' : HullInv h R₁ A d₁ := by
            refine ⟨hv₁, by rwa [hlist₁],
              (fun a ha => ⟨(WithTop.coe_lt_coe.mpr (hvA a ha)).trans hvR₁, (hA a ha).2⟩),
              by rwa [hlist₁], by rwa [hlist₁], by simpa [hlist₁] using hconv, hfr₁, ?_⟩
            intro v' hv'A hv'R₁ hv'h a ha hay hahit
            have ⟨c, hc, hcy, hchit⟩ :=
              hdom v' hv'A (hv'R₁.trans hR₁lt.le) hv'h a ha hay (hahit.trans hR₁lt)
            exact ⟨c, by rwa [hlist₁], hcy, hchit⟩
          refine ⟨hR₁lt.le, hvR₁.le, fun a ha hay => ?_, Or.inr ⟨c₀, hc₀A, hc₀y, rfl⟩,
            fun _ => hinv'⟩
          by_contra hlt
          obtain ⟨c, hc, hcy, hchit⟩ :=
            hdom v hvA hvR.le hvh a ha hay ((not_le.mp hlt).trans hR₁lt)
          have hall := lowerChain_no_improve (by rwa [← hdl])
            (fun x hx => (WithTop.coe_lt_coe.mpr (hvA x (hmem x (by rwa [hdl])))).trans hvR₁)
            (fun x hx => hvA x (hmem x (by rwa [hdl]))) hvR₁
            (by simpa [← hdl] using hconv) (fun b r' heq => by
              cases heq; exact not_le.mp hpop1) hno₁
          have hcle := hall c (by rwa [← hdl])
          have hgt' := (slopeToR_lt_segSlope_iff (hvA c (hmem c hc)) hvR₁ (hA c (hmem c hc)).2).mpr
            ⟨hcy, (WithTop.coe_le_coe.mpr hchit).trans_lt (not_le.mp hlt)⟩
          linarith

/-- Exactness of `hullTightenM`: computes `R' = min R (inf_{a ∈ A, a.2 < v.2} rayHitX a v h)`,
and whenever `(v.1 : WithTop ℝ) < R'`, preserves `HullInv h R' A d'`. -/
theorem hullTightenM_spec (h : ℝ) (v : ℝ × ℝ) (A : List (ℝ × ℝ)) (fuel : ℕ)
    (R : WithTop ℝ) (d : Deque (ℝ × ℝ)) (hf : d.toList.length ≤ fuel)
    (hinv : HullInv h R A d)
    (hvA : ∀ a ∈ A, a.1 < v.1) (hvR : (v.1 : WithTop ℝ) < R) (hvh : v.2 ≤ h) :
    let res := ⟪hullTightenM h v fuel R d⟫
    res.1 ≤ R ∧
    (v.1 : WithTop ℝ) ≤ res.1 ∧
    (∀ a ∈ A, a.2 < v.2 → res.1 ≤ (rayHitX a v h : WithTop ℝ)) ∧
    (res.1 = R ∨ ∃ a ∈ A, a.2 < v.2 ∧ res.1 = (rayHitX a v h : WithTop ℝ)) ∧
    ((v.1 : WithTop ℝ) < res.1 → HullInv h res.1 A res.2) :=
  hullTightenM_spec_aux h v A fuel R d hf
    ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
      hinv.2.2.2.2.2.2.2⟩ hvA hvR hvh

/-- Case-split helper unpacking `d.peekFront2M` on a valid deque. -/
private lemma peekFront2M_cases {α : Type*} {d : Deque α} (hv : d.Valid) :
    ⟪d.peekFront2M⟫.2.Valid ∧ ⟪d.peekFront2M⟫.2.toList = d.toList ∧
      ((d.toList = [] ∧ ⟪d.peekFront2M⟫.1 = none) ∨
       (∃ c₀, d.toList = [c₀] ∧ ⟪d.peekFront2M⟫.1 = none) ∨
       (∃ c₀ c₁ rest, d.toList = c₀ :: c₁ :: rest ∧ ⟪d.peekFront2M⟫.1 = some (c₀, c₁))) := by
  have ⟨hv₁, hlist₁, hp2⟩ := d.peekFront2M_spec hv
  refine ⟨hv₁, hlist₁, ?_⟩
  cases hdl : d.toList with
  | nil => exact Or.inl ⟨rfl, by rw [hp2, hdl]⟩
  | cons c₀ tail =>
    cases tail with
    | nil => exact Or.inr (Or.inl ⟨c₀, rfl, by rw [hp2, hdl]⟩)
    | cons c₁ rest => exact Or.inr (Or.inr ⟨c₀, c₁, rest, rfl, by rw [hp2, hdl]⟩)

/-- `hullFrontTrimM` preserves `getLast?`. -/
theorem hullFrontTrimM_getLast? (h : ℝ) (R : WithTop ℝ) (fuel : ℕ) (d : Deque (ℝ × ℝ))
    (hv : d.Valid) :
    ⟪hullFrontTrimM h R fuel d⟫.toList.getLast? = d.toList.getLast? := by
  induction fuel generalizing d with
  | zero => simp [hullFrontTrimM]
  | succ fuel ih =>
    unfold hullFrontTrimM
    obtain ⟨hv₁, hlist₁, hcases⟩ := peekFront2M_cases hv
    simp only [ret_bind]
    rcases hcases with ⟨hdl, hp_none⟩ | ⟨c₀, hdl, hp_none⟩ | ⟨c₀, c₁, rest, hdl, hp_some⟩
    · rw [hp_none]; simp [hlist₁]
    · rw [hp_none]; simp [hlist₁]
    · rw [hp_some]; dsimp only
      split_ifs
      · simp only [ret_bind]
        have ⟨hv₂, hlist₂⟩ := ⟪d.peekFront2M⟫.2.popFrontM_spec hv₁
        rw [ih _ hv₂, hlist₂, hlist₁, hdl]; rfl
      · simp [hlist₁]

/-- `hullTightenM` preserves `getLast?`. -/
theorem hullTightenM_getLast? (h : ℝ) (v : ℝ × ℝ) (fuel : ℕ) (R : WithTop ℝ) (d : Deque (ℝ × ℝ))
    (hv : d.Valid) :
    ⟪hullTightenM h v fuel R d⟫.2.toList.getLast? = d.toList.getLast? := by
  induction fuel generalizing R d with
  | zero => simp [hullTightenM]
  | succ fuel ih =>
    unfold hullTightenM
    obtain ⟨hv₁, hlist₁, hcases⟩ := peekFront2M_cases hv
    simp only [ret_bind]
    rcases hcases with ⟨hdl, hp_none⟩ | ⟨c₀, hdl, hp_none⟩ | ⟨c₀, c₁, rest, hdl, hp_some⟩
    · rw [hp_none]
      have ⟨_, hlist₂, hp1⟩ := ⟪d.peekFront2M⟫.2.peekFrontM_spec hv₁
      have hp1_none : ⟪⟪d.peekFront2M⟫.2.peekFrontM⟫.1 = none := by rw [hp1, hlist₁, hdl]; rfl
      simp [hp1_none, hlist₂, hlist₁]
    · rw [hp_none]
      have ⟨_, hlist₂, hp1⟩ := ⟪d.peekFront2M⟫.2.peekFrontM_spec hv₁
      have hp1_some : ⟪⟪d.peekFront2M⟫.2.peekFrontM⟫.1 = some c₀ := by rw [hp1, hlist₁, hdl]; rfl
      simp only [ret_bind, hp1_some]
      split_ifs <;> simp [hlist₂, hlist₁]
    · rw [hp_some]; dsimp only
      split_ifs
      · simp only [ret_bind]
        have ⟨hv₂, hlist₂⟩ := ⟪d.peekFront2M⟫.2.popFrontM_spec hv₁
        rw [ih _ _ hv₂, hlist₂, hlist₁, hdl]; rfl
      · simp [hlist₁]
      · simp [hlist₁]
      · simp only [ret_bind]
        have ⟨hv₂, hlist₂⟩ := ⟪d.peekFront2M⟫.2.popFrontM_spec hv₁
        rw [ih _ _ hv₂, hlist₂, hlist₁, hdl]; rfl
      · simp [hlist₁]

/-- `hullFrontTrimM` preserves `Deque.Valid`. -/
theorem hullFrontTrimM_valid (h : ℝ) (R : WithTop ℝ) (fuel : ℕ) (d : Deque (ℝ × ℝ))
    (hv : d.Valid) : ⟪hullFrontTrimM h R fuel d⟫.Valid := by
  induction fuel generalizing d with
  | zero => simpa [hullFrontTrimM] using hv
  | succ fuel ih =>
    unfold hullFrontTrimM; have hv₁ := (d.peekFront2M_spec hv).1; simp only [ret_bind]
    cases ⟪d.peekFront2M⟫.1 with
    | none => exact hv₁
    | some p => dsimp only; split_ifs; · exact ih _ (⟪d.peekFront2M⟫.2.popFrontM_spec hv₁).1
                · exact hv₁

/-- `hullBackPopM` preserves `Deque.Valid`. -/
theorem hullBackPopM_valid (a : ℝ × ℝ) (fuel : ℕ) (d : Deque (ℝ × ℝ)) (hv : d.Valid) :
    ⟪hullBackPopM a fuel d⟫.Valid := by
  induction fuel generalizing d with
  | zero => simpa [hullBackPopM] using hv
  | succ fuel ih =>
    unfold hullBackPopM; have hv₁ := (d.peekBack2M_spec hv).1; simp only [ret_bind]
    cases ⟪d.peekBack2M⟫.1 with
    | none => exact hv₁
    | some p => dsimp only; split_ifs; · exact ih _ (⟪d.peekBack2M⟫.2.popBackM_spec hv₁).1
                · exact hv₁

/-- `hullPushM` preserves `Deque.Valid`. -/
theorem hullPushM_valid (h : ℝ) (R : WithTop ℝ) (a : ℝ × ℝ) (d : Deque (ℝ × ℝ)) (hv : d.Valid) :
    ⟪hullPushM h R a d⟫.Valid := by
  unfold hullPushM; have hv₀ := (d.peekBackM_spec hv).1; simp only [ret_bind]
  cases ⟪d.peekBackM⟫.1 with
  | none =>
    simp only [ret_bind]
    exact hullFrontTrimM_valid h R _ _ (⟪d.peekBackM⟫.2.pushBackM_spec a hv₀).1
  | some b =>
    dsimp only; split_ifs; · exact hv₀
    · simp only [ret_bind]
      exact hullFrontTrimM_valid h R _ _
        (⟪hullBackPopM a _ ⟪d.peekBackM⟫.2⟫.pushBackM_spec a (hullBackPopM_valid a _ _ hv₀)).1

/-- `hullTightenM` preserves `Deque.Valid`. -/
theorem hullTightenM_valid (h : ℝ) (v : ℝ × ℝ) (fuel : ℕ) (R : WithTop ℝ) (d : Deque (ℝ × ℝ))
    (hv : d.Valid) : ⟪hullTightenM h v fuel R d⟫.2.Valid := by
  induction fuel generalizing R d with
  | zero => simpa [hullTightenM] using hv
  | succ fuel ih =>
    unfold hullTightenM; have hv₁ := (d.peekFront2M_spec hv).1; simp only [ret_bind]
    cases ⟪d.peekFront2M⟫.1 with
    | none =>
      dsimp only; simp only [ret_bind]
      have hv₂ := (⟪d.peekFront2M⟫.2.peekFrontM_spec hv₁).1
      cases ⟪⟪d.peekFront2M⟫.2.peekFrontM⟫.1 with
      | none => exact hv₂
      | some c₀ => dsimp only; split_ifs <;> exact hv₂
    | some p =>
      dsimp only; split_ifs <;> try exact hv₁
      all_goals exact ih _ _ (⟪d.peekFront2M⟫.2.popFrontM_spec hv₁).1

/-- `hullPushM` sets `getLast?` to `some a` (when `a` is strictly right of prior points) or
preserves `getLast? = some a` (when `d` already ends at `a`), assuming `A.head?` is the
maximum-`x` element of `A`. -/
theorem hullPushM_spec_and_last (h : ℝ) (R : WithTop ℝ) (A : List (ℝ × ℝ)) (a : ℝ × ℝ)
    (d : Deque (ℝ × ℝ)) (hinv : HullInv h R A d) (hlastA : d.toList.getLast? = A.head?)
    (hhead_max : ∀ b, A.head? = some b → ∀ p ∈ A, p.1 ≤ b.1)
    (haR : (a.1 : WithTop ℝ) < R) (hah : a.2 ≤ h)
    (ha_ge : ∀ p ∈ A, p.1 < a.1 ∨ p = a) :
    HullInv h R (a :: A) ⟪hullPushM h R a d⟫ ∧
    ⟪hullPushM h R a d⟫.toList.getLast? = some a := by
  by_cases hstrict : ∀ p ∈ A, p.1 < a.1
  · refine ⟨hullPushM_spec h R A a d hinv haR hah hstrict, ?_⟩
    obtain ⟨hv, hmem, _, _, _, _, _, _⟩ := hinv
    unfold hullPushM
    have ⟨hv₀, _, hlast⟩ := d.peekBackM_spec hv
    simp only [ret_bind]
    cases hlast_eq : ⟪d.peekBackM⟫.1 with
    | none =>
      simp only [ret_bind]
      have ⟨hv₂, hlist₂⟩ := ⟪d.peekBackM⟫.2.pushBackM_spec a hv₀
      rw [hullFrontTrimM_getLast? h R _ _ hv₂, hlist₂]
      simp
    | some b =>
      have hb_mem : b ∈ d.toList := List.mem_of_getLast? (hlast ▸ hlast_eq)
      have hnot : ¬ a.1 ≤ b.1 := not_le.mpr (hstrict b (hmem b hb_mem))
      dsimp only
      simp only [hnot, ↓reduceIte, ret_bind]
      have hv₁ := hullBackPopM_valid a (⟪d.peekBackM⟫.2.fLen + ⟪d.peekBackM⟫.2.bLen) _ hv₀
      set d_pop := ⟪hullBackPopM a (⟪d.peekBackM⟫.2.fLen + ⟪d.peekBackM⟫.2.bLen) ⟪d.peekBackM⟫.2⟫
      have ⟨hv₂, hlist₂⟩ := d_pop.pushBackM_spec a hv₁
      rw [hullFrontTrimM_getLast? h R _ _ hv₂, hlist₂]
      simp
  · push Not at hstrict
    obtain ⟨p₀, hp₀A, hp₀le⟩ := hstrict
    have hp₀_eq : p₀ = a := (ha_ge p₀ hp₀A).resolve_left (not_lt.mpr hp₀le)
    rw [hp₀_eq] at hp₀A
    have hA_ne : A ≠ [] := List.ne_nil_of_mem hp₀A
    cases hA_eq : A with
    | nil => exact (hA_ne hA_eq).elim
    | cons head tail =>
      have hhead_eq : head = a := by
        have hmem_head : head ∈ A := by rw [hA_eq]; exact List.mem_cons_self
        have ha_le_head : a.1 ≤ head.1 := hhead_max head (by rw [hA_eq]; rfl) a hp₀A
        rcases ha_ge head hmem_head with hlt | heq
        · linarith
        · exact heq
      obtain ⟨hv, hmem, hA, hnil, hmono, hconv, hfront, hdom⟩ := hinv
      unfold hullPushM
      have ⟨hv₀, hlist₀, hlast⟩ := d.peekBackM_spec hv
      have hlast_a : ⟪d.peekBackM⟫.1 = some a := by
        rw [hlast, hlastA, hA_eq, hhead_eq]; rfl
      simp only [ret_bind, hlast_a]
      simp only [le_refl, ↓reduceIte, ret_pure]
      refine ⟨⟨hv₀, ?_, ?_, ?_, by rwa [hlist₀], by simpa [hlist₀] using hconv,
        by simpa [hlist₀] using hfront, ?_⟩, ?_⟩
      · intro c hc; exact List.mem_cons_of_mem a (by rw [← hA_eq]; exact hmem c (hlist₀ ▸ hc))
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨haR, hah⟩
        · exact hA p (by rwa [hA_eq])
      · rw [hlist₀]
        exact ⟨(fun h0 => by have := hnil.mp h0; rw [hA_eq] at this; cases this),
          fun h => nomatch h⟩
      · intro v hvA hvR hvh p hp hpy hphit
        have hpA : p ∈ A := by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hp₀A
          · rwa [hA_eq]
        have ⟨c, hc, hcy, hchit⟩ :=
          hdom v (fun q hq => hvA q (List.mem_cons_of_mem a (by rwa [← hA_eq]))) hvR hvh p hpA
            hpy hphit
        exact ⟨c, by rwa [hlist₀], hcy, hchit⟩
      · rw [hlist₀, hlastA, hA_eq, hhead_eq]; rfl

/-- `HullInv` implies the underlying deque is valid. -/
theorem hullInv_valid {h : ℝ} {R : WithTop ℝ} {A : List (ℝ × ℝ)} {d : Deque (ℝ × ℝ)}
    (hinv : HullInv h R A d) : d.Valid := hinv.1

/-- `HullInv` implies every element of `d.toList` belongs to `A`. -/
theorem hullInv_mem {h : ℝ} {R : WithTop ℝ} {A : List (ℝ × ℝ)} {d : Deque (ℝ × ℝ)}
    (hinv : HullInv h R A d) {c : ℝ × ℝ} (hc : c ∈ d.toList) : c ∈ A := hinv.2.1 c hc

/-- `HullInv` implies `d.toList = [] ↔ A = []`. -/
theorem hullInv_nil_iff {h : ℝ} {R : WithTop ℝ} {A : List (ℝ × ℝ)} {d : Deque (ℝ × ℝ)}
    (hinv : HullInv h R A d) : d.toList = [] ↔ A = [] := hinv.2.2.2.1

/-- A singleton deque `[a]` satisfies `HullInv h ⊤ [a] d` whenever `a.2 ≤ h`. -/
theorem hullInv_singleton {h : ℝ} {a : ℝ × ℝ} {d : Deque (ℝ × ℝ)}
    (hv : d.Valid) (hlist : d.toList = [a]) (hah : a.2 ≤ h) : HullInv h ⊤ [a] d := by
  refine ⟨hv, fun c hc => by rwa [hlist] at hc, fun p hp => ?_, by simp [hlist],
    by rw [hlist]; simp, ?_, ?_, ?_⟩
  · rcases List.mem_singleton.mp hp with rfl; exact ⟨WithTop.coe_lt_top _, hah⟩
  · intro l₁ x y z l₂ heq
    have hlen := congrArg List.length heq
    simp only [hlist, List.length_nil, List.length_append, List.length_cons] at hlen
    omega
  · intro x y rest heq; rw [hlist] at heq; cases heq
  · intro v _ _ _ p hp hpy _
    rcases List.mem_singleton.mp hp with rfl
    exact ⟨p, by rw [hlist]; exact List.mem_singleton_self _, hpy, le_refl _⟩

end Papers.arxiv_2505_02373

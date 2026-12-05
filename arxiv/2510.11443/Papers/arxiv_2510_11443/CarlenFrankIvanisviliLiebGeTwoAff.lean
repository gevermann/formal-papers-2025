module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoEst

/-!
# Affine Interval Arithmetic for `cfilHtilde` Mid-Range Certification ($p \ge 2$)

This module provides $10^9$-scaled interval arithmetic `Iv`, 2D affine interval arithmetic `AffIv`
with `exp` linearization (`affExpZero`) and Horner polynomial evaluation (`affHorner`),
$576$-grid exponential certification (`exp576Lo`, `exp576Hi`), and step-2 cover helpers used to
certify `cfilHtilde r t ≤ 0` on the medium-$t$ regimes for $r \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2510_11443.Iv`, `AffIv`: $10^9$-scaled interval and 2D affine interval types.
* `Papers.arxiv_2510_11443.ebIv`: certified interval bounds on $\exp(n/576)$.
* `Papers.arxiv_2510_11443.affIn`, `nonpos_of_affUbCheck`: soundness of `AffIv` evaluation.
* `Papers.arxiv_2510_11443.two_rpow_one_sub_24_bounds`: bounds on $2^{1 - m/24}$ for $m \le 24$.
* `Papers.arxiv_2510_11443.covers24Step2_mem`: uniform grid interval covering lemma.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

/-- Closed real interval represented by scaled endpoints `(lo, hi)` meaning
`lo ≤ x * 10^9 ≤ hi`. -/
abbrev Iv := ℤ × ℤ

/-- Sound interval enclosure for the rational number `n / d`. -/
@[expose] def ivPt (n : ℤ) (d : ℕ) : Iv :=
  ((n * 1000000000) / (d : ℤ), (n * 1000000000 + (d : ℤ) - 1) / (d : ℤ))

/-- Interval addition. -/
@[expose] def ivAdd (x y : Iv) : Iv := (x.1 + y.1, x.2 + y.2)

/-- Interval subtraction. -/
@[expose] def ivSub (x y : Iv) : Iv := (x.1 - y.2, x.2 - y.1)

/-- Interval negation. -/
@[expose] def ivNeg (x : Iv) : Iv := (-x.2, -x.1)

/-- Interval multiplication. -/
@[expose] def ivMul (x y : Iv) : Iv :=
  let p1 := x.1 * y.1
  let p2 := x.1 * y.2
  let p3 := x.2 * y.1
  let p4 := x.2 * y.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (lo / 1000000000, (hi + 999999999) / 1000000000)

/-- Interval absolute value. -/
@[expose] def ivAbs (x : Iv) : Iv :=
  if 0 ≤ x.1 then x else if x.2 ≤ 0 then (-x.2, -x.1) else (0, max (-x.1) x.2)

/-- Certified $10^6$-scaled lower bound for `(num / den)^k`. -/
@[expose] def pow6LoZ (num : ℤ) (den : ℕ) : ℕ → ℤ
  | 0 => 1000000
  | k + 1 => (num * pow6LoZ num den k) / (den : ℤ)

/-- Certified $10^6$-scaled upper bound for `(num / den)^k`. -/
@[expose] def pow6HiZ (num : ℤ) (den : ℕ) : ℕ → ℤ
  | 0 => 1000000
  | k + 1 => (num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ)

/-- Certified $10^6$-scaled lower bound for `Real.exp (n / 576)`. -/
@[expose] def exp576Lo (n : ℤ) : ℤ :=
  if 0 ≤ n then
    let k := n.toNat
    let ab := (pow6LoZ 271828 100000 (k / 576) * pow6LoZ 521273 500000 ((k % 576) / 24)) /
      1000000
    (ab * pow6LoZ 1001737 1000000 (k % 24)) / 1000000
  else
    let k := (-n).toNat
    let ab := (pow6LoZ 367878 1000000 (k / 576) * pow6LoZ 959189 1000000 ((k % 576) / 24)) /
      1000000
    (ab * pow6LoZ 199653 200000 (k % 24)) / 1000000

/-- Certified $10^6$-scaled upper bound for `Real.exp (n / 576)`. -/
@[expose] def exp576Hi (n : ℤ) : ℤ :=
  if 0 ≤ n then
    let k := n.toNat
    let ab := (pow6HiZ 271829 100000 (k / 576) * pow6HiZ 1042547 1000000 ((k % 576) / 24) +
      999999) / 1000000
    (ab * pow6HiZ 500869 500000 (k % 24) + 999999) / 1000000
  else
    let k := (-n).toNat
    let ab := (pow6HiZ 367881 1000000 (k / 576) * pow6HiZ 959191 1000000 ((k % 576) / 24) +
      999999) / 1000000
    (ab * pow6HiZ 998267 1000000 (k % 24) + 999999) / 1000000

/-- $10^9$-scaled interval enclosure for `Real.exp (n / 576)`. -/
@[expose] def ebIv (n : ℤ) : Iv := (exp576Lo n * 1000, exp576Hi n * 1000)

/-- 2D first-order affine enclosure `((c, cx, cy, err), valid)` representing
`f δx δy ≈ c + cx * δx + cy * δy ± err` for `|δx| ≤ dx`, `|δy| ≤ dy`. -/
abbrev AffIv := (Iv × Iv × Iv × Iv) × Bool

/-- Exact/enclosing constant affine form from an interval `C`. -/
@[expose] def affIv (C : Iv) : AffIv :=
  let m := (C.1 + C.2) / 2
  let r := C.2 - m
  (((m, m), (0, 0), (0, 0), (r, r)), decide (C.1 ≤ C.2))

/-- Coordinate affine form `δx`. -/
@[expose] def affX : AffIv := (((0, 0), ivPt 1 1, (0, 0), (0, 0)), true)

/-- Coordinate affine form `δy`. -/
@[expose] def affY : AffIv := (((0, 0), (0, 0), ivPt 1 1, (0, 0)), true)

/-- Affine form addition. -/
@[expose] def affAdd (A B : AffIv) : AffIv :=
  ((ivAdd A.1.1 B.1.1, ivAdd A.1.2.1 B.1.2.1, ivAdd A.1.2.2.1 B.1.2.2.1,
    ivAdd A.1.2.2.2 B.1.2.2.2), A.2 && B.2)

/-- Affine form subtraction. -/
@[expose] def affSub (A B : AffIv) : AffIv :=
  ((ivSub A.1.1 B.1.1, ivSub A.1.2.1 B.1.2.1, ivSub A.1.2.2.1 B.1.2.2.1,
    ivAdd A.1.2.2.2 B.1.2.2.2), A.2 && B.2)

/-- Affine form negation. -/
@[expose] def affNeg (A : AffIv) : AffIv :=
  ((ivNeg A.1.1, ivNeg A.1.2.1, ivNeg A.1.2.2.1, A.1.2.2.2), A.2)

/-- Affine form error inflation by an interval `err` with `0 ≤ err.1`. -/
@[expose] def affAddErr (A : AffIv) (err : Iv) : AffIv :=
  ((A.1.1, A.1.2.1, A.1.2.2.1, ivAdd A.1.2.2.2 err), A.2 && decide (0 ≤ err.1))

/-- Affine form multiplication over `|δx| ≤ dx`, `|δy| ≤ dy`. -/
@[expose] def affMul (dx dy : Iv) (A B : AffIv) : AffIv :=
  let (c1, cx1, cy1, e1) := A.1
  let (c2, cx2, cy2, e2) := B.1
  let c := ivMul c1 c2
  let cx := ivAdd (ivMul c1 cx2) (ivMul c2 cx1)
  let cy := ivAdd (ivMul c1 cy2) (ivMul c2 cy1)
  let L1 := ivAdd (ivMul (ivAbs cx1) dx) (ivMul (ivAbs cy1) dy)
  let L2 := ivAdd (ivMul (ivAbs cx2) dx) (ivMul (ivAbs cy2) dy)
  let e := ivAdd (ivMul (ivAdd L1 e1) (ivAdd L2 e2))
    (ivAdd (ivMul e1 (ivAbs c2)) (ivMul e2 (ivAbs c1)))
  ((c, cx, cy, e), A.2 && B.2)

/-- Affine enclosure for `Real.exp Δ` when `Δ` is centered at `0` with `|Δ| ≤ 1 / 5`. -/
@[expose] def affExpZero (dx dy : Iv) (A : AffIv) : AffIv :=
  let (_, cx, cy, e) := A.1
  let B := ivAdd (ivAdd (ivMul (ivAbs cx) dx) (ivMul (ivAbs cy) dy)) e
  let ok := A.2 && decide (A.1.1 = (0, 0) ∧ B.2 ≤ 200000000)
  let err := ivAdd (ivMul (ivPt 55 100) (ivMul B B)) e
  ((ivPt 1 1, cx, cy, err), ok)

/-- Evaluates a polynomial in Horner form over `AffIv`. -/
@[expose] def affHorner (dx dy : Iv) (Y : AffIv) : List Iv → AffIv
  | [] => (((0, 0), (0, 0), (0, 0), (0, 0)), true)
  | [c] => affIv c
  | c :: cs => affAdd (affIv c) (affMul dx dy Y (affHorner dx dy Y cs))

/-- Evaluates a real polynomial in Horner form. -/
@[expose] def hornerEval (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | [c] => c
  | c :: cs => c + x * hornerEval x cs

@[simp] lemma hornerEval_nil (x : ℝ) : hornerEval x [] = 0 := rfl

@[simp] lemma hornerEval_singleton (x c : ℝ) : hornerEval x [c] = c := rfl

@[simp] lemma hornerEval_cons_cons (x c d : ℝ) (cs : List ℝ) :
    hornerEval x (c :: d :: cs) = c + x * hornerEval x (d :: cs) := rfl

/-- Boolean upper-bound check proving `f δx δy ≤ 0` over `|δx| ≤ dx`, `|δy| ≤ dy`. -/
@[expose] def affUbCheck (dx dy : Iv) (A : AffIv) : Bool :=
  let (c, cx, cy, e) := A.1
  let ub := ivAdd c (ivAdd (ivAdd (ivMul (ivAbs cx) dx) (ivMul (ivAbs cy) dy)) e)
  A.2 && decide (ub.2 ≤ 0)

/-- Checks a contiguous step-2 cover of `[cur / 24, target / 24]` by centers `nt :: rest`. -/
@[expose] def covers24Step2 (cur target : ℕ) : List ℕ → Bool
  | [] => cur == target
  | nt :: rest => (cur + 1 == nt) && covers24Step2 (nt + 1) target rest

noncomputable section

/-- Membership in a $10^9$-scaled interval `I`. -/
def ivIn (x : ℝ) (I : Iv) : Prop :=
  (I.1 : ℝ) ≤ x * 1000000000 ∧ x * 1000000000 ≤ (I.2 : ℝ)

/-- Characterization of membership in a $10^9$-scaled interval. -/
lemma ivIn_iff {x : ℝ} {I : Iv} :
    ivIn x I ↔ (I.1 : ℝ) ≤ x * 1000000000 ∧ x * 1000000000 ≤ (I.2 : ℝ) := Iff.rfl

private lemma ivIn_nonneg {x : ℝ} {I : Iv} (hx : ivIn x I) (h0 : 0 ≤ I.1) : 0 ≤ x := by
  have h1 : (0 : ℝ) ≤ (I.1 : ℝ) := Int.cast_nonneg h0
  linarith only [hx.1, h1]

lemma ivIn_pt {n : ℤ} {d : ℕ} (hd : 0 < d) : ivIn ((n : ℝ) / (d : ℝ)) (ivPt n d) := by
  dsimp only [ivIn, ivPt]
  have hd_z : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul : ((n : ℝ) / (d : ℝ)) * 1000000000 = ((n * 1000000000 : ℤ) : ℝ) / (d : ℝ) := by
    push_cast; ring
  rw [hmul]
  constructor
  · have h1 := Int.mul_ediv_add_emod (n * 1000000000) (d : ℤ)
    have h2 := Int.emod_nonneg (n * 1000000000) hd_z.ne'
    have hq : ((n * 1000000000 / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) ≤
        ((n * 1000000000 : ℤ) : ℝ) := by
      exact_mod_cast (by linarith only [h1, h2] :
        (n * 1000000000 / (d : ℤ)) * (d : ℤ) ≤ n * 1000000000)
    exact (le_div_iff₀ hd_r).mpr hq
  · have h1 := Int.mul_ediv_add_emod (n * 1000000000 + (d : ℤ) - 1) (d : ℤ)
    have h2 := Int.emod_lt_of_pos (n * 1000000000 + (d : ℤ) - 1) hd_z
    have hq : ((n * 1000000000 : ℤ) : ℝ) ≤
        (((n * 1000000000 + (d : ℤ) - 1) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) := by
      exact_mod_cast (by linarith only [h1, h2] :
        n * 1000000000 ≤ ((n * 1000000000 + (d : ℤ) - 1) / (d : ℤ)) * (d : ℤ))
    exact (div_le_iff₀ hd_r).mpr hq

private lemma ivIn_add {x y : ℝ} {I J : Iv} (hx : ivIn x I) (hy : ivIn y J) :
    ivIn (x + y) (ivAdd I J) := by
  dsimp only [ivIn, ivAdd] at *; push_cast
  exact ⟨by linarith only [hx.1, hy.1], by linarith only [hx.2, hy.2]⟩

private lemma ivIn_sub {x y : ℝ} {I J : Iv} (hx : ivIn x I) (hy : ivIn y J) :
    ivIn (x - y) (ivSub I J) := by
  dsimp only [ivIn, ivSub] at *; push_cast
  exact ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

private lemma ivIn_neg {x : ℝ} {I : Iv} (hx : ivIn x I) : ivIn (-x) (ivNeg I) := by
  dsimp only [ivIn, ivNeg] at *; push_cast
  exact ⟨by linarith only [hx.2], by linarith only [hx.1]⟩

private lemma ivIn_abs {x : ℝ} {I : Iv} (hx : ivIn x I) : ivIn |x| (ivAbs I) := by
  dsimp only [ivIn, ivAbs] at *
  split_ifs with h1 h2
  · have hx0 : 0 ≤ x := by
      have : (0 : ℝ) ≤ (I.1 : ℝ) := Int.cast_nonneg h1
      linarith only [hx.1, this]
    rwa [abs_of_nonneg hx0]
  · have hx0 : x ≤ 0 := by
      have : (I.2 : ℝ) ≤ 0 := (Int.cast_nonpos).mpr h2
      linarith only [hx.2, this]
    push_cast; rw [abs_of_nonpos hx0]; exact ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  · push_cast
    refine ⟨by positivity, ?_⟩
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1000000000), ← abs_mul, abs_le]
    exact ⟨by linarith only [hx.1, le_max_left (-(I.1 : ℝ)) (I.2 : ℝ)],
      by linarith only [hx.2, le_max_right (-(I.1 : ℝ)) (I.2 : ℝ)]⟩

private lemma mulIv_r_bounds {x x_lo x_hi y y_lo y_hi : ℝ}
    (hx : x_lo ≤ x ∧ x ≤ x_hi) (hy : y_lo ≤ y ∧ y ≤ y_hi) :
    min (min (x_lo * y_lo) (x_lo * y_hi)) (min (x_hi * y_lo) (x_hi * y_hi)) ≤ x * y ∧
      x * y ≤ max (max (x_lo * y_lo) (x_lo * y_hi)) (max (x_hi * y_lo) (x_hi * y_hi)) := by
  have hx_bound : ∀ z, min (x_lo * z) (x_hi * z) ≤ x * z ∧ x * z ≤ max (x_lo * z) (x_hi * z) := by
    intro z
    rcases le_or_gt 0 z with hz | hz
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hz),
        (mul_le_mul_of_nonneg_right hx.2 hz).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hz.le),
        (mul_le_mul_of_nonpos_right hx.1 hz.le).trans (le_max_left _ _)⟩
  obtain ⟨hlo, hhi⟩ := hx_bound y
  constructor
  · refine le_trans ?_ hlo
    rcases le_or_gt 0 x_lo with h | h
    · have hx_hi0 : 0 ≤ x_hi := h.trans (hx.1.trans hx.2)
      exact le_min
        ((min_le_left _ _).trans ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h)))
        ((min_le_right _ _).trans ((min_le_left _ _).trans
          (mul_le_mul_of_nonneg_left hy.1 hx_hi0)))
    · rcases le_or_gt 0 x_hi with h' | h'
      · exact le_min
          ((min_le_left _ _).trans ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h.le)))
          ((min_le_right _ _).trans ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h')))
      · exact le_min
          ((min_le_left _ _).trans ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h.le)))
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            (mul_le_mul_of_nonpos_left hy.2 h'.le)))
  · refine le_trans hhi ?_
    rcases le_or_gt 0 x_hi with h | h
    · rcases le_or_gt 0 x_lo with h' | h'
      · exact max_le ((mul_le_mul_of_nonneg_left hy.2 h').trans ((le_max_right _ _).trans
          (le_max_left _ _))) ((mul_le_mul_of_nonneg_left hy.2 h).trans ((le_max_right _ _).trans
          (le_max_right _ _)))
      · exact max_le ((mul_le_mul_of_nonpos_left hy.1 h'.le).trans ((le_max_left _ _).trans
          (le_max_left _ _))) ((mul_le_mul_of_nonneg_left hy.2 h).trans ((le_max_right _ _).trans
          (le_max_right _ _)))
    · have a1 : x_lo * y ≤ x_lo * y_lo :=
        mul_le_mul_of_nonpos_left hy.1 (hx.1.trans hx.2 |>.trans h.le)
      have a2 : x_hi * y ≤ x_hi * y_lo := mul_le_mul_of_nonpos_left hy.1 h.le
      exact max_le (a1.trans ((le_max_left _ _).trans (le_max_left _ _)))
        (a2.trans ((le_max_left _ _).trans (le_max_right _ _)))

private lemma ivIn_mul {x y : ℝ} {I J : Iv} (hx : ivIn x I) (hy : ivIn y J) :
    ivIn (x * y) (ivMul I J) := by
  dsimp only [ivIn, ivMul] at *
  set lo := min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2))
  set hi := max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2))
  have hm := mulIv_r_bounds hx hy
  have heq : (x * 1000000000) * (y * 1000000000) = (x * y * 1000000000) * 1000000000 := by ring
  have hlo_cast : (lo : ℝ) = min (min ((I.1 : ℝ) * J.1) ((I.1 : ℝ) * J.2))
      (min ((I.2 : ℝ) * J.1) ((I.2 : ℝ) * J.2)) := by dsimp only [lo]; push_cast; rfl
  have hhi_cast : (hi : ℝ) = max (max ((I.1 : ℝ) * J.1) ((I.1 : ℝ) * J.2))
      (max ((I.2 : ℝ) * J.1) ((I.2 : ℝ) * J.2)) := by dsimp only [hi]; push_cast; rfl
  have hS_z : (0 : ℤ) < 1000000000 := by norm_num
  have hS_r : (0 : ℝ) < 1000000000 := by norm_num
  constructor
  · have h1 := Int.mul_ediv_add_emod lo 1000000000
    have h2 := Int.emod_nonneg lo hS_z.ne'
    have hq : ((lo / 1000000000 : ℤ) : ℝ) * 1000000000 ≤ (lo : ℝ) := by
      exact_mod_cast (by linarith only [h1, h2] : (lo / 1000000000) * 1000000000 ≤ lo)
    have hmul := hq.trans (hlo_cast ▸ hm.1)
    rw [heq] at hmul; nlinarith only [hmul, hS_r]
  · have h1 := Int.mul_ediv_add_emod (hi + 999999999) 1000000000
    have h2 := Int.emod_lt_of_pos (hi + 999999999) hS_z
    have hq : (hi : ℝ) ≤ (((hi + 999999999) / 1000000000 : ℤ) : ℝ) * 1000000000 := by
      exact_mod_cast (by linarith only [h1, h2] :
        hi ≤ ((hi + 999999999) / 1000000000) * 1000000000)
    have hmul := (hhi_cast ▸ hm.2).trans hq
    rw [heq] at hmul; nlinarith only [hmul, hS_r]

private lemma pow6LoZ_bounds {num : ℤ} {den : ℕ} (hnum : 0 ≤ num) (hden : 0 < den) :
    ∀ k : ℕ, 0 ≤ pow6LoZ num den k ∧
      (pow6LoZ num den k : ℝ) / 1000000 ≤ ((num : ℝ) / (den : ℝ)) ^ k
  | 0 => ⟨by norm_num [pow6LoZ], by norm_num [pow6LoZ]⟩
  | k + 1 => by
      obtain ⟨h0, hk⟩ := pow6LoZ_bounds hnum hden k
      have hden_z : (0 : ℤ) < (den : ℤ) := Int.natCast_pos.mpr hden
      have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
      have hnum_r : (0 : ℝ) ≤ (num : ℝ) := Int.cast_nonneg hnum
      refine ⟨Int.ediv_nonneg (mul_nonneg hnum h0) hden_z.le, ?_⟩
      dsimp only [pow6LoZ]
      have h1 := Int.mul_ediv_add_emod (num * pow6LoZ num den k) (den : ℤ)
      have h2 := Int.emod_nonneg (num * pow6LoZ num den k) hden_z.ne'
      have hq : ((num * pow6LoZ num den k / (den : ℤ) : ℤ) : ℝ) * (den : ℝ) ≤
          (num : ℝ) * (pow6LoZ num den k : ℝ) := by
        exact_mod_cast (by linarith only [h1, h2] :
          (num * pow6LoZ num den k / (den : ℤ)) * (den : ℤ) ≤ num * pow6LoZ num den k)
      have hdiv : ((num * pow6LoZ num den k / (den : ℤ) : ℤ) : ℝ) / 1000000 ≤
          ((num : ℝ) / (den : ℝ)) * ((pow6LoZ num den k : ℝ) / 1000000) := by
        rw [show (num : ℝ) / (den : ℝ) * ((pow6LoZ num den k : ℝ) / 1000000) =
            ((num : ℝ) * (pow6LoZ num den k : ℝ) / (den : ℝ)) / 1000000 by ring,
          div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000), le_div_iff₀ hden_r]
        exact hq
      calc _ ≤ ((num : ℝ) / (den : ℝ)) * ((pow6LoZ num den k : ℝ) / 1000000) := hdiv
        _ ≤ ((num : ℝ) / (den : ℝ)) * ((num : ℝ) / (den : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hk (div_nonneg hnum_r hden_r.le)
        _ = ((num : ℝ) / (den : ℝ)) ^ (k + 1) := (pow_succ' _ k).symm

private lemma pow6HiZ_bounds {num : ℤ} {den : ℕ} (hnum : 0 ≤ num) (hden : 0 < den) :
    ∀ k : ℕ, 0 ≤ pow6HiZ num den k ∧
      ((num : ℝ) / (den : ℝ)) ^ k ≤ (pow6HiZ num den k : ℝ) / 1000000
  | 0 => ⟨by norm_num [pow6HiZ], by norm_num [pow6HiZ]⟩
  | k + 1 => by
      obtain ⟨h0, hk⟩ := pow6HiZ_bounds hnum hden k
      have hden_z : (0 : ℤ) < (den : ℤ) := Int.natCast_pos.mpr hden
      have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
      have hnum_r : (0 : ℝ) ≤ (num : ℝ) := Int.cast_nonneg hnum
      have h1 := Int.mul_ediv_add_emod (num * pow6HiZ num den k + (den : ℤ) - 1) (den : ℤ)
      have h2 := Int.emod_lt_of_pos (num * pow6HiZ num den k + (den : ℤ) - 1) hden_z
      have hdiv_z : num * pow6HiZ num den k ≤
          ((num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ)) * (den : ℤ) := by
        linarith only [h1, h2]
      have hnonneg_z : 0 ≤ (num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ) :=
        nonneg_of_mul_nonneg_left ((mul_nonneg hnum h0).trans hdiv_z) hden_z
      refine ⟨hnonneg_z, ?_⟩
      dsimp only [pow6HiZ]
      have hq : (num : ℝ) * (pow6HiZ num den k : ℝ) ≤
          (((num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ) : ℤ) : ℝ) * (den : ℝ) := by
        exact_mod_cast hdiv_z
      have hdiv : ((num : ℝ) / (den : ℝ)) * ((pow6HiZ num den k : ℝ) / 1000000) ≤
          (((num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ) : ℤ) : ℝ) / 1000000 := by
        rw [show (num : ℝ) / (den : ℝ) * ((pow6HiZ num den k : ℝ) / 1000000) =
            ((num : ℝ) * (pow6HiZ num den k : ℝ) / (den : ℝ)) / 1000000 by ring,
          div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000), div_le_iff₀ hden_r]
        exact hq
      calc ((num : ℝ) / (den : ℝ)) ^ (k + 1)
          = ((num : ℝ) / (den : ℝ)) * ((num : ℝ) / (den : ℝ)) ^ k := pow_succ' _ k
        _ ≤ ((num : ℝ) / (den : ℝ)) * ((pow6HiZ num den k : ℝ) / 1000000) :=
            mul_le_mul_of_nonneg_left hk (div_nonneg hnum_r hden_r.le)
        _ ≤ _ := hdiv

private lemma exp_1_bounds :
    271828 / 100000 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 271829 / 100000 := by
  have h1 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1; norm_num at h1
  have h2 := Real.exp_bound' (zero_le_one : (0 : ℝ) ≤ 1) le_rfl (n := 9) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2; norm_num at h2
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma exp_neg_1_bounds :
    367878 / 1000000 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 367881 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := exp_1_bounds
  rw [Real.exp_neg 1]
  exact ⟨(by norm_num : (367878 / 1000000 : ℝ) ≤ (271829 / 100000)⁻¹).trans
      (inv_anti₀ (Real.exp_pos 1) hhi),
    (inv_anti₀ (by norm_num) hlo).trans (by norm_num)⟩

private lemma exp_div_24_bounds {a s_lo s_hi si_lo si_hi : ℝ} (_ha0 : 0 ≤ a) (ha32 : a ≤ 3 / 2)
    (hs0 : 0 < s_lo) (hsi0 : 0 ≤ si_lo)
    (hs_p1 : s_lo ≤ 1 + (a / 24) + (a / 24) ^ 2 / 2 + (a / 24) ^ 3 / 6 +
      (a / 24) ^ 4 / 24 + (a / 24) ^ 5 / 120)
    (hs_p2 : 1 + (a / 24) + (a / 24) ^ 2 / 2 + (a / 24) ^ 3 / 6 + (a / 24) ^ 4 / 24 +
      (a / 24) ^ 5 / 120 + (a / 24) ^ 6 / 617 ≤ s_hi)
    (hsi1 : si_lo * s_hi ≤ 1) (hsi2 : 1 ≤ s_lo * si_hi) :
    (s_lo ≤ Real.exp (a / 24) ∧ Real.exp (a / 24) ≤ s_hi) ∧
      (si_lo ≤ Real.exp (-(a / 24)) ∧ Real.exp (-(a / 24)) ≤ si_hi) := by
  have hz0 : 0 ≤ a / 24 := by positivity
  have hz1 : a / 24 ≤ 1 := by linarith only [ha32]
  have hs := Real.sum_le_exp_of_nonneg hz0 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; norm_num at hs
  have hb := Real.exp_bound' hz0 hz1 (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
  have hz6 : (a / 24) ^ 6 * 7 / 4320 ≤ (a / 24) ^ 6 / 617 := by
    have := pow_nonneg hz0 6; linarith only [this]
  have hs_lo : s_lo ≤ Real.exp (a / 24) := by linarith only [hs_p1, hs]
  have hs_hi : Real.exp (a / 24) ≤ s_hi := by linarith only [hb, hz6, hs_p2]
  have hmul : Real.exp (a / 24) * Real.exp (-(a / 24)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he_pos := Real.exp_pos (a / 24)
  have hsi_lo : si_lo ≤ Real.exp (-(a / 24)) := by
    have h1 : si_lo * Real.exp (a / 24) ≤ Real.exp (-(a / 24)) * Real.exp (a / 24) := by
      rw [mul_comm (Real.exp _), hmul]
      exact (mul_le_mul_of_nonneg_left hs_hi hsi0).trans hsi1
    exact le_of_mul_le_mul_right h1 he_pos
  have hsi_hi : Real.exp (-(a / 24)) ≤ si_hi := by
    have h1 : s_lo * Real.exp (-(a / 24)) ≤ s_lo * si_hi := by
      have hle : s_lo * Real.exp (-(a / 24)) ≤ Real.exp (a / 24) * Real.exp (-(a / 24)) :=
        mul_le_mul_of_nonneg_right hs_lo (Real.exp_pos _).le
      rw [hmul] at hle; exact hle.trans hsi2
    exact le_of_mul_le_mul_left h1 hs0
  exact ⟨⟨hs_lo, hs_hi⟩, ⟨hsi_lo, hsi_hi⟩⟩

private lemma exp_24_1_bounds :
    (521273 / 500000 ≤ Real.exp (1 / 24) ∧ Real.exp (1 / 24) ≤ 1042547 / 1000000) ∧
      (959189 / 1000000 ≤ Real.exp (-(1 / 24)) ∧
        Real.exp (-(1 / 24)) ≤ 959191 / 1000000) :=
  exp_div_24_bounds zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_576_1_bounds :
    (1001737 / 1000000 ≤ Real.exp (1 / 576) ∧ Real.exp (1 / 576) ≤ 500869 / 500000) ∧
      (199653 / 200000 ≤ Real.exp (-(1 / 576)) ∧
        Real.exp (-(1 / 576)) ≤ 998267 / 1000000) := by
  have h := exp_div_24_bounds (a := 1 / 24) (s_lo := 1001737 / 1000000) (s_hi := 500869 / 500000)
    (si_lo := 199653 / 200000) (si_hi := 998267 / 1000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [show (1 / 24 : ℝ) / 24 = 1 / 576 by norm_num] at h

private lemma nat_split_576 (k : ℕ) :
    576 * (k / 576) + 24 * ((k % 576) / 24) + k % 24 = k := by
  have hm : k % 576 % 24 = k % 24 := Nat.mod_mod_of_dvd k (by norm_num)
  have h1 := Nat.div_add_mod k 576
  have h2 := Nat.div_add_mod (k % 576) 24
  omega

private lemma z_div_e6_mul {a b : ℤ} :
    ((a * b / 1000000 : ℤ) : ℝ) / 1000000 ≤
      ((a : ℝ) / 1000000) * ((b : ℝ) / 1000000) := by
  have h1 := Int.mul_ediv_add_emod (a * b) 1000000
  have h2 := Int.emod_nonneg (a * b) (by norm_num : (1000000 : ℤ) ≠ 0)
  have hq : ((a * b / 1000000 : ℤ) : ℝ) * 1000000 ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast (by linarith only [h1, h2] : (a * b / 1000000) * 1000000 ≤ a * b)
  nlinarith only [hq]

private lemma z_ceil_e6_mul {a b : ℤ} :
    ((a : ℝ) / 1000000) * ((b : ℝ) / 1000000) ≤
      (((a * b + 999999) / 1000000 : ℤ) : ℝ) / 1000000 := by
  have h1 := Int.mul_ediv_add_emod (a * b + 999999) 1000000
  have h2 := Int.emod_lt_of_pos (a * b + 999999) (by norm_num : (0 : ℤ) < 1000000)
  have hq : (a : ℝ) * (b : ℝ) ≤ (((a * b + 999999) / 1000000 : ℤ) : ℝ) * 1000000 := by
    exact_mod_cast (by linarith only [h1, h2] : a * b ≤ ((a * b + 999999) / 1000000) * 1000000)
  nlinarith only [hq]

private lemma exp576_bounds_pos {n : ℤ} (hn : 0 ≤ n) :
    (exp576Lo n : ℝ) / 1000000 ≤ Real.exp ((n : ℝ) / 576) ∧
      Real.exp ((n : ℝ) / 576) ≤ (exp576Hi n : ℝ) / 1000000 := by
  set k := n.toNat
  have hk : (n : ℝ) = (k : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have hsplit : (n : ℝ) / 576 = ((k / 576 : ℕ) : ℝ) * 1 +
      (((k % 576) / 24 : ℕ) : ℝ) * (1 / 24) + ((k % 24 : ℕ) : ℝ) * (1 / 576) := by
    have hs : (576 : ℝ) * ((k / 576 : ℕ) : ℝ) + (24 : ℝ) * (((k % 576) / 24 : ℕ) : ℝ) +
        ((k % 24 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast nat_split_576 k
    rw [hk, ← hs]; ring
  have hexp : Real.exp ((n : ℝ) / 576) = (Real.exp 1) ^ (k / 576) *
      (Real.exp (1 / 24)) ^ ((k % 576) / 24) * (Real.exp (1 / 576)) ^ (k % 24) := by
    rw [hsplit, Real.exp_add, Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
  have h1 := exp_1_bounds
  have h24 := exp_24_1_bounds.1
  have h576 := exp_576_1_bounds.1
  dsimp only [exp576Lo, exp576Hi]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  constructor
  · obtain ⟨_, h1_le⟩ := pow6LoZ_bounds (num := 271828) (den := 100000) (by norm_num) (by norm_num)
      (k / 576)
    obtain ⟨_, h2_le⟩ := pow6LoZ_bounds (num := 521273) (den := 500000) (by norm_num) (by norm_num)
      ((k % 576) / 24)
    obtain ⟨_, h3_le⟩ := pow6LoZ_bounds (num := 1001737) (den := 1000000) (by norm_num)
      (by norm_num) (k % 24)
    set ab := (pow6LoZ 271828 100000 (k / 576) * pow6LoZ 521273 500000 ((k % 576) / 24)) /
      1000000
    have hc := z_div_e6_mul (a := ab) (b := pow6LoZ 1001737 1000000 (k % 24)) |>.trans
      (mul_le_mul_of_nonneg_right (z_div_e6_mul (a := pow6LoZ 271828 100000 (k / 576))
        (b := pow6LoZ 521273 500000 ((k % 576) / 24))) (by
          obtain ⟨h3_0, _⟩ := pow6LoZ_bounds (num := 1001737) (den := 1000000)
            (by norm_num) (by norm_num) (k % 24)
          positivity))
    have p1 : (pow6LoZ 271828 100000 (k / 576) : ℝ) / 1000000 ≤ (Real.exp 1) ^ (k / 576) :=
      h1_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h1.1]) _)
    have p2 : (pow6LoZ 521273 500000 ((k % 576) / 24) : ℝ) / 1000000 ≤
        (Real.exp (1 / 24)) ^ ((k % 576) / 24) :=
      h2_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h24.1]) _)
    have p3 : (pow6LoZ 1001737 1000000 (k % 24) : ℝ) / 1000000 ≤
        (Real.exp (1 / 576)) ^ (k % 24) :=
      h3_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h576.1]) _)
    rw [hexp]; exact hc.trans (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity))
      p3 (by positivity) (by positivity))
  · obtain ⟨_, h1h_ge⟩ := pow6HiZ_bounds (num := 271829) (den := 100000) (by norm_num)
      (by norm_num) (k / 576)
    obtain ⟨_, h2h_ge⟩ := pow6HiZ_bounds (num := 1042547) (den := 1000000) (by norm_num)
      (by norm_num) ((k % 576) / 24)
    obtain ⟨_, h3h_ge⟩ := pow6HiZ_bounds (num := 500869) (den := 500000) (by norm_num)
      (by norm_num) (k % 24)
    set abh := (pow6HiZ 271829 100000 (k / 576) * pow6HiZ 1042547 1000000 ((k % 576) / 24) +
      999999) / 1000000
    have ha := z_ceil_e6_mul (a := pow6HiZ 271829 100000 (k / 576))
      (b := pow6HiZ 1042547 1000000 ((k % 576) / 24))
    have hb := z_ceil_e6_mul (a := abh) (b := pow6HiZ 500869 500000 (k % 24))
    have h3h_0 := (pow6HiZ_bounds (num := 500869) (den := 500000) (by norm_num)
      (by norm_num) (k % 24)).1
    have hc := (mul_le_mul_of_nonneg_right ha (by positivity)).trans hb
    have p1 := (pow_le_pow_left₀ (Real.exp_pos _).le h1.2 (k / 576)).trans h1h_ge
    have p2 := (pow_le_pow_left₀ (Real.exp_pos _).le h24.2 ((k % 576) / 24)).trans h2h_ge
    have p3 := (pow_le_pow_left₀ (Real.exp_pos _).le h576.2 (k % 24)).trans h3h_ge
    rw [hexp]; exact (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity))
      p3 (by positivity) (by positivity)).trans hc

private lemma exp576_bounds_neg {n : ℤ} (hn : ¬ 0 ≤ n) :
    (exp576Lo n : ℝ) / 1000000 ≤ Real.exp ((n : ℝ) / 576) ∧
      Real.exp ((n : ℝ) / 576) ≤ (exp576Hi n : ℝ) / 1000000 := by
  set k := (-n).toNat
  have hk : -(n : ℝ) = (k : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  have hsplit : (n : ℝ) / 576 = ((k / 576 : ℕ) : ℝ) * (-1) +
      (((k % 576) / 24 : ℕ) : ℝ) * (-(1 / 24)) + ((k % 24 : ℕ) : ℝ) * (-(1 / 576)) := by
    have hs : (576 : ℝ) * ((k / 576 : ℕ) : ℝ) + (24 : ℝ) * (((k % 576) / 24 : ℕ) : ℝ) +
        ((k % 24 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast nat_split_576 k
    have hneg : (n : ℝ) = -((k : ℝ)) := by linarith only [hk]
    rw [hneg, ← hs]; ring
  have hexp : Real.exp ((n : ℝ) / 576) = (Real.exp (-1)) ^ (k / 576) *
      (Real.exp (-(1 / 24))) ^ ((k % 576) / 24) * (Real.exp (-(1 / 576))) ^ (k % 24) := by
    rw [hsplit, Real.exp_add, Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
  have h1 := exp_neg_1_bounds
  have h24 := exp_24_1_bounds.2
  have h576 := exp_576_1_bounds.2
  dsimp only [exp576Lo, exp576Hi]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
  constructor
  · obtain ⟨_, h1_le⟩ := pow6LoZ_bounds (num := 367878) (den := 1000000) (by norm_num)
      (by norm_num) (k / 576)
    obtain ⟨_, h2_le⟩ := pow6LoZ_bounds (num := 959189) (den := 1000000) (by norm_num)
      (by norm_num) ((k % 576) / 24)
    obtain ⟨_, h3_le⟩ := pow6LoZ_bounds (num := 199653) (den := 200000) (by norm_num)
      (by norm_num) (k % 24)
    set ab := (pow6LoZ 367878 1000000 (k / 576) * pow6LoZ 959189 1000000 ((k % 576) / 24)) /
      1000000
    have h3_0 := (pow6LoZ_bounds (num := 199653) (den := 200000) (by norm_num)
      (by norm_num) (k % 24)).1
    have hc := z_div_e6_mul (a := ab) (b := pow6LoZ 199653 200000 (k % 24)) |>.trans
      (mul_le_mul_of_nonneg_right (z_div_e6_mul (a := pow6LoZ 367878 1000000 (k / 576))
        (b := pow6LoZ 959189 1000000 ((k % 576) / 24))) (by positivity))
    have p1 : (pow6LoZ 367878 1000000 (k / 576) : ℝ) / 1000000 ≤
        (Real.exp (-1)) ^ (k / 576) :=
      h1_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h1.1]) _)
    have p2 : (pow6LoZ 959189 1000000 ((k % 576) / 24) : ℝ) / 1000000 ≤
        (Real.exp (-(1 / 24))) ^ ((k % 576) / 24) :=
      h2_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h24.1]) _)
    have p3 : (pow6LoZ 199653 200000 (k % 24) : ℝ) / 1000000 ≤
        (Real.exp (-(1 / 576))) ^ (k % 24) :=
      h3_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h576.1]) _)
    rw [hexp]; exact hc.trans (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity))
      p3 (by positivity) (by positivity))
  · obtain ⟨_, h1h_ge⟩ := pow6HiZ_bounds (num := 367881) (den := 1000000) (by norm_num)
      (by norm_num) (k / 576)
    obtain ⟨_, h2h_ge⟩ := pow6HiZ_bounds (num := 959191) (den := 1000000) (by norm_num)
      (by norm_num) ((k % 576) / 24)
    obtain ⟨_, h3h_ge⟩ := pow6HiZ_bounds (num := 998267) (den := 1000000) (by norm_num)
      (by norm_num) (k % 24)
    set abh := (pow6HiZ 367881 1000000 (k / 576) * pow6HiZ 959191 1000000 ((k % 576) / 24) +
      999999) / 1000000
    have ha := z_ceil_e6_mul (a := pow6HiZ 367881 1000000 (k / 576))
      (b := pow6HiZ 959191 1000000 ((k % 576) / 24))
    have hb := z_ceil_e6_mul (a := abh) (b := pow6HiZ 998267 1000000 (k % 24))
    have h3h_0 := (pow6HiZ_bounds (num := 998267) (den := 1000000) (by norm_num)
      (by norm_num) (k % 24)).1
    have hc := (mul_le_mul_of_nonneg_right ha (by positivity)).trans hb
    have p1 := (pow_le_pow_left₀ (Real.exp_pos _).le h1.2 (k / 576)).trans h1h_ge
    have p2 := (pow_le_pow_left₀ (Real.exp_pos _).le h24.2 ((k % 576) / 24)).trans h2h_ge
    have p3 := (pow_le_pow_left₀ (Real.exp_pos _).le h576.2 (k % 24)).trans h3h_ge
    rw [hexp]; exact (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity))
      p3 (by positivity) (by positivity)).trans hc

/-- Certified interval enclosure for `Real.exp (n / 576)`. -/
lemma ivIn_eb (n : ℤ) : ivIn (Real.exp ((n : ℝ) / 576)) (ebIv n) := by
  dsimp only [ivIn, ebIv]
  obtain ⟨h1, h2⟩ := if hn : 0 ≤ n then exp576_bounds_pos hn else exp576_bounds_neg hn
  push_cast; exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- Affine enclosure relation on `|δx| ≤ dx`, `|δy| ≤ dy`. -/
def affIn (f : ℝ → ℝ → ℝ) (A : AffIv) (dx dy : ℝ) : Prop :=
  A.2 = true →
    ∃ c cx cy e : ℝ, ivIn c A.1.1 ∧ ivIn cx A.1.2.1 ∧ ivIn cy A.1.2.2.1 ∧ ivIn e A.1.2.2.2 ∧
      0 ≤ e ∧ ∀ δx δy : ℝ, |δx| ≤ dx → |δy| ≤ dy →
        |f δx δy - (c + cx * δx + cy * δy)| ≤ e

lemma affIn_iv {v : ℝ} {C : Iv} {dx dy : ℝ} (hv : ivIn v C) :
    affIn (fun _ _ ↦ v) (affIv C) dx dy := by
  dsimp only [affIn, affIv]
  intro hok
  rw [decide_eq_true_eq] at hok
  set m : ℤ := (C.1 + C.2) / 2
  set r : ℤ := C.2 - m
  have hdiv := Int.mul_ediv_add_emod (C.1 + C.2) 2
  have hmod_nn := Int.emod_nonneg (C.1 + C.2) (by norm_num : (2 : ℤ) ≠ 0)
  have hmod_lt := Int.emod_lt_of_pos (C.1 + C.2) (by norm_num : (0 : ℤ) < 2)
  have hr0 : 0 ≤ r := by dsimp only [r, m]; omega
  have hm_lo : m - r ≤ C.1 := by dsimp only [r, m]; omega
  refine ⟨(m : ℝ) / 1000000000, 0, 0, (r : ℝ) / 1000000000, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ivIn]; constructor <;> linarith
  · simp [ivIn]
  · simp [ivIn]
  · dsimp only [ivIn]; constructor <;> linarith
  · exact div_nonneg (Int.cast_nonneg hr0) (by norm_num)
  · intro _ _ _ _
    simp only [zero_mul, add_zero, abs_le]
    have hcm_hi : (m : ℝ) - (r : ℝ) ≤ (C.1 : ℝ) := by exact_mod_cast hm_lo
    have hmr : (m : ℝ) + (r : ℝ) = (C.2 : ℝ) := by exact_mod_cast (by dsimp only [r]; ring)
    have hv1 : (C.1 : ℝ) / 1000000000 ≤ v := by linarith only [hv.1]
    have hv2 : v ≤ (C.2 : ℝ) / 1000000000 := by linarith only [hv.2]
    have hl : (m : ℝ) / 1000000000 - (r : ℝ) / 1000000000 ≤ (C.1 : ℝ) / 1000000000 := by
      linarith only [hcm_hi]
    have hu : (C.2 : ℝ) / 1000000000 = (m : ℝ) / 1000000000 + (r : ℝ) / 1000000000 := by
      linarith only [hmr]
    exact ⟨by linarith only [hv1, hl], by linarith only [hv2, hu]⟩

lemma affIn_pt {n : ℤ} {d : ℕ} {dx dy : ℝ} (hd : 0 < d) :
    affIn (fun _ _ ↦ (n : ℝ) / (d : ℝ)) (affIv (ivPt n d)) dx dy :=
  affIn_iv (ivIn_pt hd)

private lemma ivIn_one : ivIn (1 : ℝ) (ivPt 1 1) := by
  have h1 : (1 : ℝ) = ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
  rw [h1]; exact ivIn_pt one_pos

lemma affIn_x (dx dy : ℝ) : affIn (fun δx _ ↦ δx) affX dx dy := by
  dsimp only [affIn, affX]; intro _
  refine ⟨0, 1, 0, 0, by simp [ivIn], ivIn_one,
    by simp [ivIn], by simp [ivIn], le_rfl, fun δx _ _ _ ↦ by simp⟩

lemma affIn_y (dx dy : ℝ) : affIn (fun _ δy ↦ δy) affY dx dy := by
  dsimp only [affIn, affY]; intro _
  refine ⟨0, 0, 1, 0, by simp [ivIn], by simp [ivIn],
    ivIn_one, by simp [ivIn], le_rfl, fun _ δy _ _ ↦ by simp⟩

lemma affIn_add {f g : ℝ → ℝ → ℝ} {A B : AffIv} {dx dy : ℝ}
    (hf : affIn f A dx dy) (hg : affIn g B dx dy) :
    affIn (fun δx δy ↦ f δx δy + g δx δy) (affAdd A B) dx dy := by
  dsimp only [affIn, affAdd]; intro hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨c1, cx1, cy1, e1, hc1, hcx1, hcy1, he1, he10, hfa⟩ := hf hok.1
  obtain ⟨c2, cx2, cy2, e2, hc2, hcx2, hcy2, he2, he20, hga⟩ := hg hok.2
  refine ⟨c1 + c2, cx1 + cx2, cy1 + cy2, e1 + e2,
    ivIn_add hc1 hc2, ivIn_add hcx1 hcx2, ivIn_add hcy1 hcy2, ivIn_add he1 he2,
    add_nonneg he10 he20, fun δx δy hx hy ↦ ?_⟩
  have h1 := hfa δx δy hx hy
  have h2 := hga δx δy hx hy
  have hid : f δx δy + g δx δy - (c1 + c2 + (cx1 + cx2) * δx + (cy1 + cy2) * δy) =
      (f δx δy - (c1 + cx1 * δx + cy1 * δy)) + (g δx δy - (c2 + cx2 * δx + cy2 * δy)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma affIn_sub {f g : ℝ → ℝ → ℝ} {A B : AffIv} {dx dy : ℝ}
    (hf : affIn f A dx dy) (hg : affIn g B dx dy) :
    affIn (fun δx δy ↦ f δx δy - g δx δy) (affSub A B) dx dy := by
  dsimp only [affIn, affSub]; intro hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨c1, cx1, cy1, e1, hc1, hcx1, hcy1, he1, he10, hfa⟩ := hf hok.1
  obtain ⟨c2, cx2, cy2, e2, hc2, hcx2, hcy2, he2, he20, hga⟩ := hg hok.2
  refine ⟨c1 - c2, cx1 - cx2, cy1 - cy2, e1 + e2,
    ivIn_sub hc1 hc2, ivIn_sub hcx1 hcx2, ivIn_sub hcy1 hcy2, ivIn_add he1 he2,
    add_nonneg he10 he20, fun δx δy hx hy ↦ ?_⟩
  have h1 := hfa δx δy hx hy
  have h2 := hga δx δy hx hy
  have hid : f δx δy - g δx δy - (c1 - c2 + (cx1 - cx2) * δx + (cy1 - cy2) * δy) =
      (f δx δy - (c1 + cx1 * δx + cy1 * δy)) - (g δx δy - (c2 + cx2 * δx + cy2 * δy)) := by ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma affIn_neg {f : ℝ → ℝ → ℝ} {A : AffIv} {dx dy : ℝ} (hf : affIn f A dx dy) :
    affIn (fun δx δy ↦ -f δx δy) (affNeg A) dx dy := by
  dsimp only [affIn, affNeg]; intro hok
  obtain ⟨c, cx, cy, e, hc, hcx, hcy, he, he0, hfa⟩ := hf hok
  refine ⟨-c, -cx, -cy, e, ivIn_neg hc, ivIn_neg hcx, ivIn_neg hcy, he, he0, fun δx δy hx hy ↦ ?_⟩
  have hid : -f δx δy - (-c + -cx * δx + -cy * δy) = -(f δx δy - (c + cx * δx + cy * δy)) := by
    ring
  rw [hid, abs_neg]; exact hfa δx δy hx hy

lemma affIn_addErr {f g : ℝ → ℝ → ℝ} {A : AffIv} {err : Iv} {err_r dx dy : ℝ}
    (hf : affIn f A dx dy) (herr : ivIn err_r err)
    (hdiff : ∀ δx δy : ℝ, |δx| ≤ dx → |δy| ≤ dy → |g δx δy - f δx δy| ≤ err_r) :
    affIn g (affAddErr A err) dx dy := by
  dsimp only [affIn, affAddErr]; intro hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨c, cx, cy, e, hc, hcx, hcy, he, he0, hfa⟩ := hf hok.1
  have herr0 : 0 ≤ err_r := ivIn_nonneg herr hok.2
  refine ⟨c, cx, cy, e + err_r, hc, hcx, hcy, ivIn_add he herr, add_nonneg he0 herr0, ?_⟩
  intro δx δy hx hy
  have h1 := hfa δx δy hx hy
  have h2 := hdiff δx δy hx hy
  have hid : g δx δy - (c + cx * δx + cy * δy) =
      (f δx δy - (c + cx * δx + cy * δy)) + (g δx δy - f δx δy) := by ring
  rw [hid]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma affIn_mul {f g : ℝ → ℝ → ℝ} {A B : AffIv} {Idx Idy : Iv} {dx dy : ℝ}
    (hdx : ivIn dx Idx) (hdy : ivIn dy Idy) (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy)
    (hf : affIn f A dx dy) (hg : affIn g B dx dy) :
    affIn (fun δx δy ↦ f δx δy * g δx δy) (affMul Idx Idy A B) dx dy := by
  dsimp only [affIn, affMul]; intro hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨c1, cx1, cy1, e1, hc1, hcx1, hcy1, he1, he10, hfa⟩ := hf hok.1
  obtain ⟨c2, cx2, cy2, e2, hc2, hcx2, hcy2, he2, he20, hga⟩ := hg hok.2
  set L1 := |cx1| * dx + |cy1| * dy
  set L2 := |cx2| * dx + |cy2| * dy
  set e := (L1 + e1) * (L2 + e2) + (e1 * |c2| + e2 * |c1|)
  have hL1 : ivIn L1 (ivAdd (ivMul (ivAbs A.1.2.1) Idx) (ivMul (ivAbs A.1.2.2.1) Idy)) :=
    ivIn_add (ivIn_mul (ivIn_abs hcx1) hdx) (ivIn_mul (ivIn_abs hcy1) hdy)
  have hL2 : ivIn L2 (ivAdd (ivMul (ivAbs B.1.2.1) Idx) (ivMul (ivAbs B.1.2.2.1) Idy)) :=
    ivIn_add (ivIn_mul (ivIn_abs hcx2) hdx) (ivIn_mul (ivIn_abs hcy2) hdy)
  have he_iv : ivIn e _ :=
    ivIn_add (ivIn_mul (ivIn_add hL1 he1) (ivIn_add hL2 he2))
      (ivIn_add (ivIn_mul he1 (ivIn_abs hc2)) (ivIn_mul he2 (ivIn_abs hc1)))
  have hL10 : 0 ≤ L1 := by dsimp only [L1]; positivity
  have hL20 : 0 ≤ L2 := by dsimp only [L2]; positivity
  have he0 : 0 ≤ e := by dsimp only [e]; positivity
  refine ⟨c1 * c2, c1 * cx2 + c2 * cx1, c1 * cy2 + c2 * cy1, e,
    ivIn_mul hc1 hc2, ivIn_add (ivIn_mul hc1 hcx2) (ivIn_mul hc2 hcx1),
    ivIn_add (ivIn_mul hc1 hcy2) (ivIn_mul hc2 hcy1), he_iv, he0, fun δx δy hx hy ↦ ?_⟩
  set lin1 := cx1 * δx + cy1 * δy
  set η1 := f δx δy - (c1 + lin1)
  set lin2 := cx2 * δx + cy2 * δy
  set η2 := g δx δy - (c2 + lin2)
  have hη1 : |η1| ≤ e1 := by
    dsimp only [η1, lin1]; convert hfa δx δy hx hy using 2; ring
  have hη2 : |η2| ≤ e2 := by
    dsimp only [η2, lin2]; convert hga δx δy hx hy using 2; ring
  have hlin1 : |lin1| ≤ L1 := by
    calc |lin1| ≤ |cx1 * δx| + |cy1 * δy| := abs_add_le _ _
      _ = |cx1| * |δx| + |cy1| * |δy| := by rw [abs_mul, abs_mul]
      _ ≤ |cx1| * dx + |cy1| * dy := by gcongr
  have hlin2 : |lin2| ≤ L2 := by
    calc |lin2| ≤ |cx2 * δx| + |cy2 * δy| := abs_add_le _ _
      _ = |cx2| * |δx| + |cy2| * |δy| := by rw [abs_mul, abs_mul]
      _ ≤ |cx2| * dx + |cy2| * dy := by gcongr
  have hd1 : |lin1 + η1| ≤ L1 + e1 := (abs_add_le _ _).trans (add_le_add hlin1 hη1)
  have hd2 : |lin2 + η2| ≤ L2 + e2 := (abs_add_le _ _).trans (add_le_add hlin2 hη2)
  have hadd2 : |c2 * η1 + c1 * η2| ≤ |c2| * |η1| + |c1| * |η2| := by
    rw [← abs_mul c2 η1, ← abs_mul c1 η2]; exact abs_add_le _ _
  have hid : f δx δy * g δx δy - (c1 * c2 + (c1 * cx2 + c2 * cx1) * δx +
      (c1 * cy2 + c2 * cy1) * δy) = (lin1 + η1) * (lin2 + η2) + (c2 * η1 + c1 * η2) := by
    dsimp only [η1, η2, lin1, lin2]; ring
  rw [hid]
  calc |(lin1 + η1) * (lin2 + η2) + (c2 * η1 + c1 * η2)|
      ≤ |(lin1 + η1) * (lin2 + η2)| + |c2 * η1 + c1 * η2| := abs_add_le _ _
    _ ≤ |lin1 + η1| * |lin2 + η2| + (|c2| * |η1| + |c1| * |η2|) := by
        rw [abs_mul]; exact add_le_add_right hadd2 _
    _ ≤ (L1 + e1) * (L2 + e2) + (e1 * |c2| + e2 * |c1|) := by
        rw [mul_comm e1 |c2|, mul_comm e2 |c1|]; gcongr

lemma affIn_expZero {f : ℝ → ℝ → ℝ} {A : AffIv} {Idx Idy : Iv} {dx dy : ℝ}
    (hdx : ivIn dx Idx) (hdy : ivIn dy Idy) (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy)
    (hf : affIn f A dx dy) :
    affIn (fun δx δy ↦ Real.exp (f δx δy)) (affExpZero Idx Idy A) dx dy := by
  dsimp only [affIn, affExpZero]; intro hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨c, cx, cy, e, hc, hcx, hcy, he, he0, hfa⟩ := hf hok.1
  have hc0 : c = 0 := by
    rw [hok.2.1] at hc; dsimp only [ivIn] at hc; push_cast at hc; linarith only [hc.1, hc.2]
  set B := |cx| * dx + |cy| * dy + e
  have hB_iv : ivIn B (ivAdd (ivAdd (ivMul (ivAbs A.1.2.1) Idx) (ivMul (ivAbs A.1.2.2.1) Idy))
      A.1.2.2.2) :=
    ivIn_add (ivIn_add (ivIn_mul (ivIn_abs hcx) hdx) (ivIn_mul (ivIn_abs hcy) hdy)) he
  have hB_15 : B ≤ 1 / 5 := by
    have h1 : B * 1000000000 ≤ (200000000 : ℝ) :=
      hB_iv.2.trans (by exact_mod_cast hok.2.2)
    linarith only [h1]
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hp55 : ivIn (55 / 100 : ℝ) (ivPt 55 100) := by
    have h55 : (55 / 100 : ℝ) = ((55 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := by norm_num
    rw [h55]; exact ivIn_pt (by norm_num)
  have herr_iv : ivIn ((55 / 100) * (B * B) + e) _ :=
    ivIn_add (ivIn_mul hp55 (ivIn_mul hB_iv hB_iv)) he
  refine ⟨1, cx, cy, (55 / 100) * (B * B) + e, ivIn_one, hcx, hcy, herr_iv, by positivity,
    fun δx δy hx hy ↦ ?_⟩
  have hfe := hfa δx δy hx hy
  rw [hc0, zero_add] at hfe
  have hfb : |f δx δy| ≤ B := by
    have hlin : |cx * δx + cy * δy| ≤ |cx| * dx + |cy| * dy := by
      calc |cx * δx + cy * δy| ≤ |cx * δx| + |cy * δy| := abs_add_le _ _
        _ = |cx| * |δx| + |cy| * |δy| := by rw [abs_mul, abs_mul]
        _ ≤ |cx| * dx + |cy| * dy := by gcongr
    have h1 : |f δx δy| ≤ |cx * δx + cy * δy| + e := by
      have := abs_sub_abs_le_abs_sub (f δx δy) (cx * δx + cy * δy); linarith only [this, hfe]
    linarith only [h1, hlin]
  have hf15 : |f δx δy| ≤ 1 / 5 := hfb.trans hB_15
  have hb := Real.exp_bound (by linarith only [hf15] : |f δx δy| ≤ 1) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
  set z := f δx δy
  have hz3 : |z| ^ 3 * (2 / 9) ≤ (2 / 45) * z ^ 2 := by
    calc |z| ^ 3 * (2 / 9) = |z| * |z| ^ 2 * (2 / 9) := by ring
      _ ≤ (1 / 5) * |z| ^ 2 * (2 / 9) := by gcongr
      _ = (2 / 45) * z ^ 2 := by rw [sq_abs]; ring
  have hexp_lin : |Real.exp z - (1 + z)| ≤ (55 / 100) * (B * B) := by
    have hzB : z ^ 2 ≤ B * B := by
      rw [← sq_abs z, sq]; exact mul_self_le_mul_self (abs_nonneg z) hfb
    have h1 : |Real.exp z - (1 + z)| ≤ |Real.exp z - (1 + z + z ^ 2 / 2)| + |z ^ 2 / 2| := by
      have heq : Real.exp z - (1 + z) = (Real.exp z - (1 + z + z ^ 2 / 2)) + z ^ 2 / 2 := by ring
      rw [heq]; exact abs_add_le _ _
    have h2 : |z ^ 2 / 2| = z ^ 2 / 2 := abs_of_nonneg (by positivity)
    have h3 : (1 / 2 + 2 / 45 : ℝ) * z ^ 2 ≤ (55 / 100) * (B * B) := by
      nlinarith only [hzB, sq_nonneg z]
    linarith only [h1, h2, hb, hz3, h3]
  have hid : Real.exp z - (1 + cx * δx + cy * δy) =
      (Real.exp z - (1 + z)) + (z - (cx * δx + cy * δy)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hexp_lin hfe)

lemma affIn_horner {g : ℝ → ℝ → ℝ} {Y : AffIv} {Idx Idy : Iv} {dx dy : ℝ}
    (hdx : ivIn dx Idx) (hdy : ivIn dy Idy) (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy)
    (hg : affIn g Y dx dy) :
    ∀ {rs : List ℝ} {cs : List Iv}, List.Forall₂ ivIn rs cs →
      affIn (fun δx δy ↦ hornerEval (g δx δy) rs) (affHorner Idx Idy Y cs) dx dy
  | [], [], _ => by
      dsimp only [affIn, affHorner, hornerEval]
      intro _
      refine ⟨0, 0, 0, 0, by simp [ivIn], by simp [ivIn], by simp [ivIn], by simp [ivIn], le_rfl,
        fun _ _ _ _ ↦ by simp⟩
  | [r], [c], h => by
      obtain ⟨hrc, _⟩ := List.forall₂_cons.mp h
      simpa [hornerEval, affHorner] using affIn_iv hrc
  | r :: r' :: rs, c :: c' :: cs, h => by
      obtain ⟨hrc, hrest⟩ := List.forall₂_cons.mp h
      have ih := affIn_horner hdx hdy hdx0 hdy0 hg hrest
      simpa [hornerEval, affHorner] using
        affIn_add (affIn_iv hrc) (affIn_mul hdx hdy hdx0 hdy0 hg ih)

lemma nonpos_of_affUbCheck {f : ℝ → ℝ → ℝ} {A : AffIv} {Idx Idy : Iv} {dx dy δx δy : ℝ}
    (hdx : ivIn dx Idx) (hdy : ivIn dy Idy) (_hdx0 : 0 ≤ dx) (_hdy0 : 0 ≤ dy)
    (hf : affIn f A dx dy) (hchk : affUbCheck Idx Idy A = true)
    (hx : |δx| ≤ dx) (hy : |δy| ≤ dy) : f δx δy ≤ 0 := by
  dsimp only [affUbCheck] at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨c, cx, cy, e, hc, hcx, hcy, he, _, hfa⟩ := hf hchk.1
  have hfe := (abs_le.mp (hfa δx δy hx hy)).2
  have hub_iv := ivIn_add hc (ivIn_add (ivIn_add (ivIn_mul (ivIn_abs hcx) hdx)
    (ivIn_mul (ivIn_abs hcy) hdy)) he)
  have hub_nonpos : c + (|cx| * dx + |cy| * dy + e) ≤ 0 := by
    have h1 : (c + (|cx| * dx + |cy| * dy + e)) * 1000000000 ≤ 0 :=
      hub_iv.2.trans (by exact_mod_cast hchk.2)
    linarith only [h1]
  have hlin_ub : cx * δx + cy * δy ≤ |cx| * dx + |cy| * dy := by
    calc cx * δx + cy * δy ≤ |cx * δx| + |cy * δy| := add_le_add (le_abs_self _) (le_abs_self _)
      _ = |cx| * |δx| + |cy| * |δy| := by rw [abs_mul, abs_mul]
      _ ≤ |cx| * dx + |cy| * dy := by gcongr
  linarith only [hfe, hlin_ub, hub_nonpos]

/-- Certifies `lo ≤ 2 ^ (1 - m / 24) ≤ hi` from integer `24`-th power inequalities for `m ≤ 24`. -/
lemma two_rpow_one_sub_24_bounds {m : ℕ} {lo hi : ℝ} (hm : m ≤ 24)
    (hc_hi0 : 0 ≤ hi) (h1 : lo ^ 24 ≤ (2 : ℝ) ^ (24 - m : ℕ))
    (h2 : (2 : ℝ) ^ (24 - m : ℕ) ≤ hi ^ 24) :
    lo ≤ (2 : ℝ) ^ (1 - (m : ℝ) / 24) ∧ (2 : ℝ) ^ (1 - (m : ℝ) / 24) ≤ hi := by
  have h2p : ((2 : ℝ) ^ (1 - (m : ℝ) / 24)) ^ 24 = (2 : ℝ) ^ (24 - m : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - (m : ℝ) / 24)) 24, ← Real.rpow_mul zero_le_two]
    have hexp : (1 - (m : ℝ) / 24) * (24 : ℕ) = ((24 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hlo : lo ≤ (2 : ℝ) ^ (1 - (m : ℝ) / 24) := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg zero_le_two _) (by norm_num : 24 ≠ 0)
    linarith only [this, h2p, h1]
  have hhi : (2 : ℝ) ^ (1 - (m : ℝ) / 24) ≤ hi := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt hc_hi0 (by norm_num : 24 ≠ 0)
    linarith only [this, h2p, h2]
  exact ⟨hlo, hhi⟩

/-- Extracts a covering index `nt ∈ bs` with `|t - nt / 24| ≤ 1 / 24` from `covers24Step2`. -/
lemma covers24Step2_mem :
    ∀ {cur target : ℕ} {bs : List ℕ} {t : ℝ},
      covers24Step2 cur target bs = true → cur < target →
      (cur : ℝ) / 24 ≤ t → t ≤ (target : ℝ) / 24 →
      ∃ nt ∈ bs, |t - (nt : ℝ) / 24| ≤ 1 / 24
  | cur, target, [], _, hcov, hlt, _, _ => by
      dsimp only [covers24Step2] at hcov
      have hct : cur = target := by simpa using hcov
      omega
  | cur, target, nt :: rest, t, hcov, _, hcur, htar => by
      dsimp only [covers24Step2] at hcov
      rw [Bool.and_eq_true, beq_iff_eq] at hcov
      rcases le_or_gt t (((nt + 1 : ℕ) : ℝ) / 24) with hle | hgt
      · refine ⟨nt, List.mem_cons_self, abs_le.mpr ⟨?_, ?_⟩⟩
        · have h1 : (nt : ℝ) - 1 = (cur : ℝ) := by exact_mod_cast (by omega : (nt : ℤ) - 1 = cur)
          linarith only [hcur, h1]
        · push_cast at hle; linarith only [hle]
      · have hnt1_lt : nt + 1 < target := by
          have h1 : ((nt + 1 : ℕ) : ℝ) / 24 < (target : ℝ) / 24 := hgt.trans_le htar
          have h2 : ((nt + 1 : ℕ) : ℝ) < (target : ℝ) := by linarith only [h1]
          exact_mod_cast h2
        obtain ⟨nt', hmem, hbd⟩ := covers24Step2_mem hcov.2 hnt1_lt hgt.le htar
        exact ⟨nt', List.mem_cons_of_mem _ hmem, hbd⟩

end

end Papers.arxiv_2510_11443

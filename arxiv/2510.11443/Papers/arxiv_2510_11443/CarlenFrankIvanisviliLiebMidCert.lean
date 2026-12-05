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

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebMidCore

/-!
# Mid-Interval Box Certification for the Carlen–Frank–Ivanisvili–Lieb Inequality

This module proves the linear $\delta$-slope bounds (`cfil_mid_d1_lin`), remainder lower bounds
(`cfil_mid_rem_lb`), and the unified box certification theorem (`cfil_mid_box_cert`) for
`cfilHtilde (r0 + δ) t` on $r_0 \in [9/8, 15/8]$ and $[a, b] \subseteq [1/2, 3/2]$.

## Main declarations

* `Papers.arxiv_2510_11443.midBTerm`, `midD1Lin`, `midBoxMargin`: computable polymorphic
  interval-bound expressions for the centered $\delta$-expansion.
* `Papers.arxiv_2510_11443.cfil_mid_d1_lin`: linear interval bounds on the $\delta$-coefficient.
* `Papers.arxiv_2510_11443.cfil_mid_rem_lb`: lower bound on the $\delta^2, \delta^3, \delta^4$
  remainder terms.
* `Papers.arxiv_2510_11443.cfil_mid_box_cert`, `cfil_mid_box_cert_q`: box certificates proving
  `0 ≤ cfilHtilde (r0 + δ) t`.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

/-- Computes interval linear-in-`τ` bounds `((uE_lo, sl_lo), (uE_hi, sl_hi))` for
`(u + v * τ) * E * exp (ce * τ)` over `τ ∈ [0, 1/12]`. -/
@[expose] def midBTerm {α : Type*} [Field α] [LinearOrder α]
    (u_lo u_hi v_lo v_hi E_lo E_hi ce : α) : (α × α) × (α × α) :=
  let uE_lo := min (u_lo * E_lo) (u_lo * E_hi)
  let uE_hi := max (u_hi * E_lo) (u_hi * E_hi)
  let l_lo := ce
  let l_hi := ce + (9 / 200) * ce ^ 2
  let e_min := min 1 (1 + l_lo / 12)
  let e_max := max 1 (1 + l_hi / 12)
  let vE_lo := min (v_lo * E_lo) (v_lo * E_hi)
  let vE_hi := max (v_hi * E_lo) (v_hi * E_hi)
  ((uE_lo, min (min (uE_lo * l_lo) (uE_lo * l_hi)) (min (uE_hi * l_lo) (uE_hi * l_hi)) +
      min (min (vE_lo * e_min) (vE_lo * e_max)) (min (vE_hi * e_min) (vE_hi * e_max))),
    (uE_hi, max (max (uE_lo * l_lo) (uE_lo * l_hi)) (max (uE_hi * l_lo) (uE_hi * l_hi)) +
      max (max (vE_lo * e_min) (vE_lo * e_max)) (max (vE_hi * e_min) (vE_hi * e_max))))

/-- Unfolding lemma for `midBTerm`. -/
lemma midBTerm_def {α : Type*} [Field α] [LinearOrder α]
    (u_lo u_hi v_lo v_hi E_lo E_hi ce : α) :
    midBTerm u_lo u_hi v_lo v_hi E_lo E_hi ce =
      let uE_lo := min (u_lo * E_lo) (u_lo * E_hi)
      let uE_hi := max (u_hi * E_lo) (u_hi * E_hi)
      let l_lo := ce
      let l_hi := ce + (9 / 200) * ce ^ 2
      let e_min := min 1 (1 + l_lo / 12)
      let e_max := max 1 (1 + l_hi / 12)
      let vE_lo := min (v_lo * E_lo) (v_lo * E_hi)
      let vE_hi := max (v_hi * E_lo) (v_hi * E_hi)
      ((uE_lo, min (min (uE_lo * l_lo) (uE_lo * l_hi)) (min (uE_hi * l_lo) (uE_hi * l_hi)) +
          min (min (vE_lo * e_min) (vE_lo * e_max)) (min (vE_hi * e_min) (vE_hi * e_max))),
        (uE_hi, max (max (uE_lo * l_lo) (uE_lo * l_hi)) (max (uE_hi * l_lo) (uE_hi * l_hi)) +
          max (max (vE_lo * e_min) (vE_lo * e_max)) (max (vE_hi * e_min) (vE_hi * e_max)))) :=
  rfl

/-- Computes linear-in-`τ` lower and upper bounds `((d1_lo0, d1_lo1), (d1_hi0, d1_hi1))` for
the `δ`-coefficient `d1`. -/
@[expose] def midD1Lin {α : Type*} [Field α] [LinearOrder α]
    (r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
     E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi : α) : (α × α) × (α × α) :=
  let q0 := r0 * (r0 - 1) / 2
  let q1 := r0 - 1 / 2
  let aL_lo := a - 69315 / 100000
  let aL_hi := a - 69314 / 100000
  let caL := (min (min (c_lo * aL_lo) (c_lo * aL_hi)) (min (c_hi * aL_lo) (c_hi * aL_hi)),
    max (max (c_lo * aL_lo) (c_lo * aL_hi)) (max (c_hi * aL_lo) (c_hi * aL_hi)))
  let ctaL := (min (min (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (min (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))),
    max (max (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (max (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))))
  let t1 := midBTerm (-1 + (2 - r0) * a - caL.2) (-1 + (2 - r0) * a - caL.1)
    (2 - r0 - c_hi) (2 - r0 - c_lo) E1_lo E1_hi r0
  let t2 := midBTerm 1 1 0 0 E2_lo E2_hi (-2)
  let t3 := midBTerm (1 + r0 * a) (1 + r0 * a) r0 r0 E3_lo E3_hi (-(2 - r0))
  let t4 := midBTerm (-caL.2 * r0 - c_hi) (-caL.1 * r0 - c_lo) (-c_hi * r0) (-c_lo * r0)
    E3_lo E3_hi (r0 - 2)
  let t5 := midBTerm (-caL.2 * q0 - c_hi * q1) (-caL.1 * q0 - c_lo * q1)
    (-c_hi * q0) (-c_lo * q0) E5_lo E5_hi (r0 - 4)
  let t6 := midBTerm ctaL.1 ctaL.2 (2 * c_lo) (2 * c_hi) E6_lo E6_hi (2 * r0 - 2)
  let t7 := midBTerm (ctaL.1 * r0 + c_lo) (ctaL.2 * r0 + c_hi) (2 * c_lo * r0) (2 * c_hi * r0)
    E7_lo E7_hi (2 * r0 - 4)
  let t8 := midBTerm (ctaL.1 * q0 + c_lo * q1) (ctaL.2 * q0 + c_hi * q1)
    (2 * c_lo * q0) (2 * c_hi * q0) E8_lo E8_hi (2 * r0 - 6)
  ((-1 + t1.1.1 + t2.1.1 + t3.1.1 + t4.1.1 + t5.1.1 + t6.1.1 + t7.1.1 + t8.1.1,
    t1.1.2 + t2.1.2 + t3.1.2 + t4.1.2 + t5.1.2 + t6.1.2 + t7.1.2 + t8.1.2),
   (-1 + t1.2.1 + t2.2.1 + t3.2.1 + t4.2.1 + t5.2.1 + t6.2.1 + t7.2.1 + t8.2.1,
    t1.2.2 + t2.2.2 + t3.2.2 + t4.2.2 + t5.2.2 + t6.2.2 + t7.2.2 + t8.2.2))

/-- Unfolding lemma for `midD1Lin`. -/
lemma midD1Lin_def {α : Type*} [Field α] [LinearOrder α]
    (r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
     E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi : α) :
    midD1Lin r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
      E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi =
      let q0 := r0 * (r0 - 1) / 2
      let q1 := r0 - 1 / 2
      let aL_lo := a - 69315 / 100000
      let aL_hi := a - 69314 / 100000
      let caL := (min (min (c_lo * aL_lo) (c_lo * aL_hi)) (min (c_hi * aL_lo) (c_hi * aL_hi)),
        max (max (c_lo * aL_lo) (c_lo * aL_hi)) (max (c_hi * aL_lo) (c_hi * aL_hi)))
      let ctaL := (min (min (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
          (min (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))),
        max (max (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
          (max (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))))
      let t1 := midBTerm (-1 + (2 - r0) * a - caL.2) (-1 + (2 - r0) * a - caL.1)
        (2 - r0 - c_hi) (2 - r0 - c_lo) E1_lo E1_hi r0
      let t2 := midBTerm 1 1 0 0 E2_lo E2_hi (-2)
      let t3 := midBTerm (1 + r0 * a) (1 + r0 * a) r0 r0 E3_lo E3_hi (-(2 - r0))
      let t4 := midBTerm (-caL.2 * r0 - c_hi) (-caL.1 * r0 - c_lo) (-c_hi * r0) (-c_lo * r0)
        E3_lo E3_hi (r0 - 2)
      let t5 := midBTerm (-caL.2 * q0 - c_hi * q1) (-caL.1 * q0 - c_lo * q1)
        (-c_hi * q0) (-c_lo * q0) E5_lo E5_hi (r0 - 4)
      let t6 := midBTerm ctaL.1 ctaL.2 (2 * c_lo) (2 * c_hi) E6_lo E6_hi (2 * r0 - 2)
      let t7 := midBTerm (ctaL.1 * r0 + c_lo) (ctaL.2 * r0 + c_hi) (2 * c_lo * r0) (2 * c_hi * r0)
        E7_lo E7_hi (2 * r0 - 4)
      let t8 := midBTerm (ctaL.1 * q0 + c_lo * q1) (ctaL.2 * q0 + c_hi * q1)
        (2 * c_lo * q0) (2 * c_hi * q0) E8_lo E8_hi (2 * r0 - 6)
      ((-1 + t1.1.1 + t2.1.1 + t3.1.1 + t4.1.1 + t5.1.1 + t6.1.1 + t7.1.1 + t8.1.1,
        t1.1.2 + t2.1.2 + t3.1.2 + t4.1.2 + t5.1.2 + t6.1.2 + t7.1.2 + t8.1.2),
       (-1 + t1.2.1 + t2.2.1 + t3.2.1 + t4.2.1 + t5.2.1 + t6.2.1 + t7.2.1 + t8.2.1,
        t1.2.2 + t2.2.2 + t3.2.2 + t4.2.2 + t5.2.2 + t6.2.2 + t7.2.2 + t8.2.2)) := rfl

/-- Computes a verified lower bound on `cfilHtilde (r0 + δ) t` over a box. -/
@[expose] def midBoxMargin {α : Type*} [Field α] [LinearOrder α]
    (r0 c_lo c_hi dmax a b
     E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
     E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo : α) : α :=
  let q0 := r0 * (r0 - 1) / 2
  let q1 := r0 - 1 / 2
  let w := b - a
  let A0 := -r0 + (2 - r0 - c_hi) * E1_hi - (2 - r0) * E2_hi + r0 * E3_lo -
    c_hi * r0 * E3_hi - c_hi * q0 * E5_hi + c_lo * E6_lo + c_lo * r0 * E7_lo +
    c_lo * q0 * E8_lo
  let B0 := (2 - r0 - c_hi) * E1_hi * r0 + (2 - r0) * E2_lo * 2 -
    r0 * E3_hi * (2 - r0) + c_lo * r0 * E3_lo * (2 - r0) +
    c_lo * q0 * E5_lo * (4 - r0) + c_lo * E6_lo * (2 * r0 - 2) -
    c_hi * r0 * E7_hi * (4 - 2 * r0) - c_hi * q0 * E8_hi * (6 - 2 * r0)
  let C0 := (2 - r0 - c_hi) * E1_hi * (54 / 100) * r0 ^ 2 - (2 - r0) * E2_hi * 2 +
    r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 - c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 -
    c_hi * q0 * E5_hi * (1 / 2) * (4 - r0) ^ 2 + c_lo * E6_lo * (1 / 2) * (2 * r0 - 2) ^ 2 +
    c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 +
    c_lo * q0 * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2
  let d0_min := A0 + if 0 ≤ C0 then min 0 (B0 * w) else min 0 (B0 * w + C0 * w ^ 2)
  let bds := midD1Lin r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
    E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
  let d1_min := bds.1.1 + min 0 (bds.1.2 * w)
  let d1_max := bds.2.1 + max 0 (bds.2.2 * w)
  let d1_abs := max (-d1_min) d1_max
  let tl2_abs := max (|a - 69315 / 100000|) (|b - 69314 / 100000|)
  let d2_lo := ((2 - r0) * (11 / 24) * a ^ 2 - b) * max E1_hi E1b_hi +
    (r0 * (11 / 24) * a ^ 2 + a) * min E3_lo E3b_lo -
    c_hi * (13 / 24) * tl2_abs ^ 2 * (max E1_hi E1b_hi + r0 * E3_hi + q0 * E5_hi) -
    c_hi * max 0 (b - 69314 / 100000) * (E3_hi + q1 * E5_hi) -
    c_lo * min 0 (b - 69314 / 100000) * (E3b_lo + q1 * E5b_lo) - (c_hi / 2) * E5_hi +
    c_lo * (11 / 24) * (2 * a - 69315 / 100000) ^ 2 *
      (min E6_lo E6b_lo + r0 * min E7_lo E7b_lo + q0 * min E8_lo E8b_lo) +
    c_lo * (2 * a - 69315 / 100000) * (min E7_lo E7b_lo + q1 * min E8_lo E8b_lo) +
    (c_lo / 2) * min E8_lo E8b_lo
  let d3_abs := (11 / 24) * b ^ 2 * max E1_hi E1b_hi + (11 / 24) * b ^ 2 * E3_hi +
    c_hi * (13 / 24) * tl2_abs ^ 2 * (E3_hi + q1 * E5_hi) +
    (c_hi / 2) * tl2_abs * E5_hi +
    c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E7_hi + q1 * E8_hi) +
    (c_hi / 2) * (2 * b - 69314 / 100000) * E8_hi
  let d4_abs := c_hi * (13 / 24) * tl2_abs ^ 2 * (E5_hi / 2) +
    c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E8_hi / 2)
  let rem := dmax ^ 2 * min 0 d2_lo - dmax ^ 3 * d3_abs - dmax ^ 4 * d4_abs
  d0_min - dmax * d1_abs + rem

/-- Unfolding lemma for `midBoxMargin`. -/
lemma midBoxMargin_def {α : Type*} [Field α] [LinearOrder α]
    (r0 c_lo c_hi dmax a b
     E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
     E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo : α) :
    midBoxMargin r0 c_lo c_hi dmax a b E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
      E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo =
      let q0 := r0 * (r0 - 1) / 2
      let q1 := r0 - 1 / 2
      let w := b - a
      let A0 := -r0 + (2 - r0 - c_hi) * E1_hi - (2 - r0) * E2_hi + r0 * E3_lo -
        c_hi * r0 * E3_hi - c_hi * q0 * E5_hi + c_lo * E6_lo + c_lo * r0 * E7_lo +
        c_lo * q0 * E8_lo
      let B0 := (2 - r0 - c_hi) * E1_hi * r0 + (2 - r0) * E2_lo * 2 -
        r0 * E3_hi * (2 - r0) + c_lo * r0 * E3_lo * (2 - r0) +
        c_lo * q0 * E5_lo * (4 - r0) + c_lo * E6_lo * (2 * r0 - 2) -
        c_hi * r0 * E7_hi * (4 - 2 * r0) - c_hi * q0 * E8_hi * (6 - 2 * r0)
      let C0 := (2 - r0 - c_hi) * E1_hi * (54 / 100) * r0 ^ 2 - (2 - r0) * E2_hi * 2 +
        r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 - c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 -
        c_hi * q0 * E5_hi * (1 / 2) * (4 - r0) ^ 2 + c_lo * E6_lo * (1 / 2) * (2 * r0 - 2) ^ 2 +
        c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 +
        c_lo * q0 * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2
      let d0_min := A0 + if 0 ≤ C0 then min 0 (B0 * w) else min 0 (B0 * w + C0 * w ^ 2)
      let bds := midD1Lin r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
        E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
      let d1_min := bds.1.1 + min 0 (bds.1.2 * w)
      let d1_max := bds.2.1 + max 0 (bds.2.2 * w)
      let d1_abs := max (-d1_min) d1_max
      let tl2_abs := max (|a - 69315 / 100000|) (|b - 69314 / 100000|)
      let d2_lo := ((2 - r0) * (11 / 24) * a ^ 2 - b) * max E1_hi E1b_hi +
        (r0 * (11 / 24) * a ^ 2 + a) * min E3_lo E3b_lo -
        c_hi * (13 / 24) * tl2_abs ^ 2 * (max E1_hi E1b_hi + r0 * E3_hi + q0 * E5_hi) -
        c_hi * max 0 (b - 69314 / 100000) * (E3_hi + q1 * E5_hi) -
        c_lo * min 0 (b - 69314 / 100000) * (E3b_lo + q1 * E5b_lo) - (c_hi / 2) * E5_hi +
        c_lo * (11 / 24) * (2 * a - 69315 / 100000) ^ 2 *
          (min E6_lo E6b_lo + r0 * min E7_lo E7b_lo + q0 * min E8_lo E8b_lo) +
        c_lo * (2 * a - 69315 / 100000) * (min E7_lo E7b_lo + q1 * min E8_lo E8b_lo) +
        (c_lo / 2) * min E8_lo E8b_lo
      let d3_abs := (11 / 24) * b ^ 2 * max E1_hi E1b_hi + (11 / 24) * b ^ 2 * E3_hi +
        c_hi * (13 / 24) * tl2_abs ^ 2 * (E3_hi + q1 * E5_hi) +
        (c_hi / 2) * tl2_abs * E5_hi +
        c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E7_hi + q1 * E8_hi) +
        (c_hi / 2) * (2 * b - 69314 / 100000) * E8_hi
      let d4_abs := c_hi * (13 / 24) * tl2_abs ^ 2 * (E5_hi / 2) +
        c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E8_hi / 2)
      let rem := dmax ^ 2 * min 0 d2_lo - dmax ^ 3 * d3_abs - dmax ^ 4 * d4_abs
      d0_min - dmax * d1_abs + rem := rfl

private lemma mulPosIv_bounds {u u_lo u_hi E E_lo E_hi : ℝ} (hE0 : 0 ≤ E_lo)
    (hu : u_lo ≤ u ∧ u ≤ u_hi) (hE : E_lo ≤ E ∧ E ≤ E_hi) :
    min (u_lo * E_lo) (u_lo * E_hi) ≤ u * E ∧ u * E ≤ max (u_hi * E_lo) (u_hi * E_hi) := by
  have h1 : u_lo * E ≤ u * E := mul_le_mul_of_nonneg_right hu.1 (hE0.trans hE.1)
  have h2 : u * E ≤ u_hi * E := mul_le_mul_of_nonneg_right hu.2 (hE0.trans hE.1)
  constructor
  · rcases le_or_gt 0 u_lo with h | h
    · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hE.1 h).trans h1)
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_left hE.2 h.le).trans h1)
  · rcases le_or_gt 0 u_hi with h | h
    · exact h2.trans ((mul_le_mul_of_nonneg_left hE.2 h).trans (le_max_right _ _))
    · exact h2.trans ((mul_le_mul_of_nonpos_left hE.1 h.le).trans (le_max_left _ _))

private lemma mulIv_bounds {x x_lo x_hi y y_lo y_hi : ℝ}
    (hx : x_lo ≤ x ∧ x ≤ x_hi) (hy : y_lo ≤ y ∧ y ≤ y_hi) :
    min (min (x_lo * y_lo) (x_lo * y_hi)) (min (x_hi * y_lo) (x_hi * y_hi)) ≤ x * y ∧
      x * y ≤ max (max (x_lo * y_lo) (x_lo * y_hi)) (max (x_hi * y_lo) (x_hi * y_hi)) := by
  have hx_bound : ∀ z, y_lo ≤ z → z ≤ y_hi →
      min (x_lo * z) (x_hi * z) ≤ x * z ∧ x * z ≤ max (x_lo * z) (x_hi * z) := by
    intro z _ _
    rcases le_or_gt 0 z with hz | hz
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hz),
        (mul_le_mul_of_nonneg_right hx.2 hz).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hz.le),
        (mul_le_mul_of_nonpos_right hx.1 hz.le).trans (le_max_left _ _)⟩
  obtain ⟨hlo, hhi⟩ := hx_bound y hy.1 hy.2
  constructor
  · refine le_trans ?_ hlo
    rcases le_or_gt 0 x_lo with h | h
    · have hx_hi0 : 0 ≤ x_hi := h.trans (hx.1.trans hx.2)
      exact le_min
        ((min_le_left _ _).trans ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h)))
        ((min_le_right _ _).trans ((min_le_left _ _).trans
          (mul_le_mul_of_nonneg_left hy.1 hx_hi0)))
    · rcases le_or_gt 0 x_hi with h' | h'
      · have a1 : x_lo * y_hi ≤ x_lo * y := mul_le_mul_of_nonpos_left hy.2 h.le
        have a2 : x_hi * y_lo ≤ x_hi * y := mul_le_mul_of_nonneg_left hy.1 h'
        exact le_min ((min_le_left _ _).trans ((min_le_right _ _).trans a1))
          ((min_le_right _ _).trans ((min_le_left _ _).trans a2))
      · have a1 : x_lo * y_hi ≤ x_lo * y := mul_le_mul_of_nonpos_left hy.2 h.le
        have a2 : x_hi * y_hi ≤ x_hi * y := mul_le_mul_of_nonpos_left hy.2 h'.le
        exact le_min ((min_le_left _ _).trans ((min_le_right _ _).trans a1))
          ((min_le_right _ _).trans ((min_le_right _ _).trans a2))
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

private lemma d1_term_bounds {u u_lo u_hi v v_lo v_hi E E_lo E_hi ce a t : ℝ}
    (hc_lo : -4 ≤ ce) (hc_hi : ce ≤ 2) (hat : a ≤ t) (htb : t ≤ a + 1 / 12) (hE0 : 0 ≤ E_lo)
    (hu : u_lo ≤ u ∧ u ≤ u_hi) (hv : v_lo ≤ v ∧ v ≤ v_hi) (hE : E_lo ≤ E ∧ E ≤ E_hi) :
    let bt := midBTerm u_lo u_hi v_lo v_hi E_lo E_hi ce
    bt.1.1 + bt.1.2 * (t - a) ≤ (u + v * (t - a)) * (E * Real.exp (ce * (t - a))) ∧
      (u + v * (t - a)) * (E * Real.exp (ce * (t - a))) ≤ bt.2.1 + bt.2.2 * (t - a) := by
  dsimp only [midBTerm]
  set τ := t - a
  set uE_lo := min (u_lo * E_lo) (u_lo * E_hi)
  set uE_hi := max (u_hi * E_lo) (u_hi * E_hi)
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr hat
  have hτ1 : τ ≤ 1 / 12 := by linarith only [htb]
  have huE : uE_lo ≤ u * E ∧ u * E ≤ uE_hi := mulPosIv_bounds hE0 hu hE
  have hvE := mulPosIv_bounds hE0 hv hE
  have hexp := exp_tau_lin_bounds hc_lo hc_hi hτ0 hτ1
  have he_bd : min 1 (1 + ce / 12) ≤ Real.exp (ce * τ) ∧
      Real.exp (ce * τ) ≤ max 1 (1 + (ce + (9 / 200) * ce ^ 2) / 12) := by
    refine ⟨?_, ?_⟩
    · rcases le_or_gt 0 ce with hc0 | hc_neg
      · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg hc0 hτ0))
      · exact (min_le_right _ _).trans ((by nlinarith only [hc_neg, hτ1] :
          1 + ce / 12 ≤ 1 + ce * τ).trans hexp.1)
    · rcases le_or_gt 0 (ce + (9 / 200) * ce ^ 2) with h0 | h_neg
      · exact hexp.2.trans ((by nlinarith only [h0, hτ1] :
          1 + (ce + (9 / 200) * ce ^ 2) * τ ≤ 1 + (ce + (9 / 200) * ce ^ 2) / 12).trans
          (le_max_right _ _))
      · exact hexp.2.trans ((by nlinarith only [h_neg, hτ0] :
          1 + (ce + (9 / 200) * ce ^ 2) * τ ≤ 1).trans (le_max_left _ _))
  have hmul1 : ∀ z, ce ≤ z → z ≤ ce + (9 / 200) * ce ^ 2 →
      min (min (uE_lo * ce) (uE_lo * (ce + (9 / 200) * ce ^ 2)))
        (min (uE_hi * ce) (uE_hi * (ce + (9 / 200) * ce ^ 2))) ≤ (u * E) * z ∧
      (u * E) * z ≤ max (max (uE_lo * ce) (uE_lo * (ce + (9 / 200) * ce ^ 2)))
        (max (uE_hi * ce) (uE_hi * (ce + (9 / 200) * ce ^ 2))) :=
    fun z hzl hzh ↦ mulIv_bounds huE ⟨hzl, hzh⟩
  have hl_le : ce ≤ ce + (9 / 200) * ce ^ 2 := by linarith only [sq_nonneg ce]
  have h1_lo : min (min (uE_lo * ce) (uE_lo * (ce + (9 / 200) * ce ^ 2)))
      (min (uE_hi * ce) (uE_hi * (ce + (9 / 200) * ce ^ 2))) * τ + uE_lo ≤
      (u * E) * Real.exp (ce * τ) := by
    rcases le_or_gt 0 (u * E) with huE0 | huE_neg
    · have h := mul_le_mul_of_nonneg_left hexp.1 huE0
      have hm := (hmul1 ce le_rfl hl_le).1
      nlinarith only [h, hm, huE.1, hτ0]
    · have h := mul_le_mul_of_nonpos_left hexp.2 huE_neg.le
      have hm := (hmul1 (ce + (9 / 200) * ce ^ 2) hl_le le_rfl).1
      nlinarith only [h, hm, huE.1, hτ0]
  have h1_hi : (u * E) * Real.exp (ce * τ) ≤
      max (max (uE_lo * ce) (uE_lo * (ce + (9 / 200) * ce ^ 2)))
        (max (uE_hi * ce) (uE_hi * (ce + (9 / 200) * ce ^ 2))) * τ + uE_hi := by
    rcases le_or_gt 0 (u * E) with huE0 | huE_neg
    · have h := mul_le_mul_of_nonneg_left hexp.2 huE0
      have hm := (hmul1 (ce + (9 / 200) * ce ^ 2) hl_le le_rfl).2
      nlinarith only [h, hm, huE.2, hτ0]
    · have h := mul_le_mul_of_nonpos_left hexp.1 huE_neg.le
      have hm := (hmul1 ce le_rfl hl_le).2
      nlinarith only [h, hm, huE.2, hτ0]
  have h2 := mulIv_bounds hvE he_bd
  have hid : (u + v * τ) * (E * Real.exp (ce * τ)) =
      (u * E) * Real.exp (ce * τ) + ((v * E) * Real.exp (ce * τ)) * τ := by ring
  rw [hid]
  exact ⟨by nlinarith only [h1_lo, h2.1, hτ0], by nlinarith only [h1_hi, h2.2, hτ0]⟩

lemma cfil_mid_d1_lin {r0 c_lo c_hi a t E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
    E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi : ℝ}
    (hr0_lo : 9 / 8 ≤ r0) (hr0_hi : r0 ≤ 15 / 8) (hc_bd : c_lo ≤ 2 ^ (1 - r0) ∧
      2 ^ (1 - r0) ≤ c_hi)
    (hat : a ≤ t) (htb : t ≤ a + 1 / 12)
    (hE0 : 0 ≤ E1_lo ∧ 0 ≤ E2_lo ∧ 0 ≤ E3_lo ∧ 0 ≤ E5_lo ∧ 0 ≤ E6_lo ∧ 0 ≤ E7_lo ∧ 0 ≤ E8_lo)
    (hE1 : E1_lo ≤ Real.exp (r0 * a) ∧ Real.exp (r0 * a) ≤ E1_hi)
    (hE2 : E2_lo ≤ Real.exp (-2 * a) ∧ Real.exp (-2 * a) ≤ E2_hi)
    (hE3 : E3_lo ≤ Real.exp (-(2 - r0) * a) ∧ Real.exp (-(2 - r0) * a) ≤ E3_hi)
    (hE5 : E5_lo ≤ Real.exp ((r0 - 4) * a) ∧ Real.exp ((r0 - 4) * a) ≤ E5_hi)
    (hE6 : E6_lo ≤ Real.exp ((2 * r0 - 2) * a) ∧ Real.exp ((2 * r0 - 2) * a) ≤ E6_hi)
    (hE7 : E7_lo ≤ Real.exp ((2 * r0 - 4) * a) ∧ Real.exp ((2 * r0 - 4) * a) ≤ E7_hi)
    (hE8 : E8_lo ≤ Real.exp ((2 * r0 - 6) * a) ∧ Real.exp ((2 * r0 - 6) * a) ≤ E8_hi) :
    let c := (2 : ℝ) ^ (1 - r0)
    let L2 := Real.log 2
    let q0 := r0 * (r0 - 1) / 2
    let q1 := r0 - 1 / 2
    let bds := midD1Lin r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
      E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
    let τ := t - a
    let d1 := (-1 + (2 - r0) * t - c * (t - L2)) * Real.exp (r0 * t) + Real.exp (-2 * t) - 1 +
      (1 + r0 * t) * Real.exp (-(2 - r0) * t) +
      (-c * r0 * (t - L2) - c) * Real.exp ((r0 - 2) * t) +
      (-c * q0 * (t - L2) - c * q1) * Real.exp ((r0 - 4) * t) +
      c * (2 * t - L2) * Real.exp ((2 * r0 - 2) * t) +
      (c * r0 * (2 * t - L2) + c) * Real.exp ((2 * r0 - 4) * t) +
      (c * q0 * (2 * t - L2) + c * q1) * Real.exp ((2 * r0 - 6) * t)
    bds.1.1 + bds.1.2 * τ ≤ d1 ∧ d1 ≤ bds.2.1 + bds.2.2 * τ := by
  have ht_eq : t = a + (t - a) := by ring
  have hsplit : ∀ ce : ℝ, Real.exp (ce * t) = Real.exp (ce * a) * Real.exp (ce * (t - a)) :=
    fun ce ↦ by rw [← Real.exp_add]; congr 1; ring
  have hL2_lo : 69314 / 100000 ≤ Real.log 2 := log_two_bounds.1
  have hL2_hi : Real.log 2 ≤ 69315 / 100000 := log_two_le_tight
  have haL : a - 69315 / 100000 ≤ a - Real.log 2 ∧ a - Real.log 2 ≤ a - 69314 / 100000 :=
    ⟨by linarith only [hL2_hi], by linarith only [hL2_lo]⟩
  have htaL : 2 * a - 69315 / 100000 ≤ 2 * a - Real.log 2 ∧
      2 * a - Real.log 2 ≤ 2 * a - 69314 / 100000 :=
    ⟨by linarith only [hL2_hi], by linarith only [hL2_lo]⟩
  have hcaL := mulIv_bounds hc_bd haL
  have hctaL := mulIv_bounds hc_bd htaL
  have hr0_nn : 0 ≤ r0 := by linarith only [hr0_lo]
  have hq0_nn : 0 ≤ r0 * (r0 - 1) / 2 := by nlinarith only [hr0_lo]
  have hq1_nn : 0 ≤ r0 - 1 / 2 := by linarith only [hr0_lo]
  have hE3' : E3_lo ≤ Real.exp ((r0 - 2) * a) ∧ Real.exp ((r0 - 2) * a) ≤ E3_hi := by
    simpa only [show (r0 - 2) * a = -(2 - r0) * a by ring] using hE3
  have hb1 := d1_term_bounds
    (u := -1 + (2 - r0) * a - (2 : ℝ) ^ (1 - r0) * (a - Real.log 2))
    (u_lo := -1 + (2 - r0) * a - max (max (c_lo * (a - 69315 / 100000))
      (c_lo * (a - 69314 / 100000))) (max (c_hi * (a - 69315 / 100000))
      (c_hi * (a - 69314 / 100000))))
    (u_hi := -1 + (2 - r0) * a - min (min (c_lo * (a - 69315 / 100000))
      (c_lo * (a - 69314 / 100000))) (min (c_hi * (a - 69315 / 100000))
      (c_hi * (a - 69314 / 100000))))
    (v := 2 - r0 - (2 : ℝ) ^ (1 - r0)) (v_lo := 2 - r0 - c_hi) (v_hi := 2 - r0 - c_lo)
    (E := Real.exp (r0 * a)) (ce := r0)
    (by linarith only [hr0_lo]) (by linarith only [hr0_hi]) hat htb hE0.1
    ⟨by linarith only [hcaL.2], by linarith only [hcaL.1]⟩
    ⟨by linarith only [hc_bd.2], by linarith only [hc_bd.1]⟩ hE1
  have hb2 := d1_term_bounds
    (u := (1 : ℝ)) (u_lo := (1 : ℝ)) (u_hi := (1 : ℝ))
    (v := (0 : ℝ)) (v_lo := (0 : ℝ)) (v_hi := (0 : ℝ))
    (E := Real.exp (-2 * a)) (ce := -2)
    (by norm_num) (by norm_num) hat htb hE0.2.1 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hE2
  have hb3 := d1_term_bounds
    (u := 1 + r0 * a) (u_lo := 1 + r0 * a) (u_hi := 1 + r0 * a)
    (v := r0) (v_lo := r0) (v_hi := r0) (E := Real.exp (-(2 - r0) * a)) (ce := -(2 - r0))
    (by linarith only [hr0_lo]) (by linarith only [hr0_hi]) hat htb hE0.2.2.1
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hE3
  have hb4 := d1_term_bounds
    (u := -(2 : ℝ) ^ (1 - r0) * r0 * (a - Real.log 2) - (2 : ℝ) ^ (1 - r0))
    (u_lo := -max (max (c_lo * (a - 69315 / 100000)) (c_lo * (a - 69314 / 100000)))
      (max (c_hi * (a - 69315 / 100000)) (c_hi * (a - 69314 / 100000))) * r0 - c_hi)
    (u_hi := -min (min (c_lo * (a - 69315 / 100000)) (c_lo * (a - 69314 / 100000)))
      (min (c_hi * (a - 69315 / 100000)) (c_hi * (a - 69314 / 100000))) * r0 - c_lo)
    (v := -(2 : ℝ) ^ (1 - r0) * r0) (v_lo := -c_hi * r0) (v_hi := -c_lo * r0)
    (E := Real.exp ((r0 - 2) * a)) (ce := r0 - 2)
    (by linarith only [hr0_lo]) (by linarith only [hr0_hi]) hat htb hE0.2.2.1
    ⟨by nlinarith only [hcaL.2, hc_bd.2, hr0_nn], by nlinarith only [hcaL.1, hc_bd.1, hr0_nn]⟩
    ⟨by nlinarith only [hc_bd.2, hr0_nn], by nlinarith only [hc_bd.1, hr0_nn]⟩ hE3'
  have hb5 := d1_term_bounds
    (u := -(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * (a - Real.log 2) -
      (2 : ℝ) ^ (1 - r0) * (r0 - 1 / 2))
    (u_lo := -max (max (c_lo * (a - 69315 / 100000)) (c_lo * (a - 69314 / 100000)))
      (max (c_hi * (a - 69315 / 100000)) (c_hi * (a - 69314 / 100000))) *
      (r0 * (r0 - 1) / 2) - c_hi * (r0 - 1 / 2))
    (u_hi := -min (min (c_lo * (a - 69315 / 100000)) (c_lo * (a - 69314 / 100000)))
      (min (c_hi * (a - 69315 / 100000)) (c_hi * (a - 69314 / 100000))) *
      (r0 * (r0 - 1) / 2) - c_lo * (r0 - 1 / 2))
    (v := -(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2))
    (v_lo := -c_hi * (r0 * (r0 - 1) / 2)) (v_hi := -c_lo * (r0 * (r0 - 1) / 2))
    (E := Real.exp ((r0 - 4) * a)) (ce := r0 - 4)
    (by linarith only [hr0_lo]) (by linarith only [hr0_hi]) hat htb hE0.2.2.2.1
    ⟨by nlinarith only [hcaL.2, hc_bd.2, hq0_nn, hq1_nn],
      by nlinarith only [hcaL.1, hc_bd.1, hq0_nn, hq1_nn]⟩
    ⟨by nlinarith only [hc_bd.2, hq0_nn], by nlinarith only [hc_bd.1, hq0_nn]⟩ hE5
  have hb6 := d1_term_bounds
    (u := (2 : ℝ) ^ (1 - r0) * (2 * a - Real.log 2))
    (u_lo := min (min (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (min (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))))
    (u_hi := max (max (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (max (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))))
    (v := 2 * (2 : ℝ) ^ (1 - r0)) (v_lo := 2 * c_lo) (v_hi := 2 * c_hi)
    (E := Real.exp ((2 * r0 - 2) * a)) (ce := 2 * r0 - 2)
    (by linarith only [hr0_lo]) (by linarith only [hr0_hi]) hat htb
    hE0.2.2.2.2.1 hctaL ⟨by linarith only [hc_bd.1], by linarith only [hc_bd.2]⟩ hE6
  have hb7 := d1_term_bounds
    (u := (2 : ℝ) ^ (1 - r0) * r0 * (2 * a - Real.log 2) + (2 : ℝ) ^ (1 - r0))
    (u_lo := min (min (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (min (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))) * r0 + c_lo)
    (u_hi := max (max (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (max (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))) * r0 + c_hi)
    (v := 2 * (2 : ℝ) ^ (1 - r0) * r0) (v_lo := 2 * c_lo * r0) (v_hi := 2 * c_hi * r0)
    (E := Real.exp ((2 * r0 - 4) * a)) (ce := 2 * r0 - 4)
    (by linarith only [hr0_lo]) (by linarith only [hr0_hi]) hat htb hE0.2.2.2.2.2.1
    ⟨by nlinarith only [hctaL.1, hc_bd.1, hr0_nn], by nlinarith only [hctaL.2, hc_bd.2, hr0_nn]⟩
    ⟨by nlinarith only [hc_bd.1, hr0_nn], by nlinarith only [hc_bd.2, hr0_nn]⟩ hE7
  have hb8 := d1_term_bounds
    (u := (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * (2 * a - Real.log 2) +
      (2 : ℝ) ^ (1 - r0) * (r0 - 1 / 2))
    (u_lo := min (min (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (min (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))) *
      (r0 * (r0 - 1) / 2) + c_lo * (r0 - 1 / 2))
    (u_hi := max (max (c_lo * (2 * a - 69315 / 100000)) (c_lo * (2 * a - 69314 / 100000)))
      (max (c_hi * (2 * a - 69315 / 100000)) (c_hi * (2 * a - 69314 / 100000))) *
      (r0 * (r0 - 1) / 2) + c_hi * (r0 - 1 / 2))
    (v := 2 * (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2))
    (v_lo := 2 * c_lo * (r0 * (r0 - 1) / 2)) (v_hi := 2 * c_hi * (r0 * (r0 - 1) / 2))
    (E := Real.exp ((2 * r0 - 6) * a)) (ce := 2 * r0 - 6)
    (by linarith only [hr0_lo]) (by linarith only [hr0_hi]) hat htb hE0.2.2.2.2.2.2
    ⟨by nlinarith only [hctaL.1, hc_bd.1, hq0_nn, hq1_nn],
      by nlinarith only [hctaL.2, hc_bd.2, hq0_nn, hq1_nn]⟩
    ⟨by nlinarith only [hc_bd.1, hq0_nn], by nlinarith only [hc_bd.2, hq0_nn]⟩ hE8
  dsimp only [midD1Lin] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 ⊢
  rw [← hsplit r0] at hb1
  rw [← hsplit (-2)] at hb2
  simp only [zero_mul, add_zero, one_mul] at hb2
  rw [← hsplit (-(2 - r0))] at hb3
  rw [← hsplit (r0 - 2)] at hb4
  rw [← hsplit (r0 - 4)] at hb5
  rw [← hsplit (2 * r0 - 2)] at hb6
  rw [← hsplit (2 * r0 - 4)] at hb7
  rw [← hsplit (2 * r0 - 6)] at hb8
  have e1 : -1 + (2 - r0) * t - (2 : ℝ) ^ (1 - r0) * (t - Real.log 2) =
      (-1 + (2 - r0) * a - (2 : ℝ) ^ (1 - r0) * (a - Real.log 2)) +
        (2 - r0 - (2 : ℝ) ^ (1 - r0)) * (t - a) := by
    nth_rw 1 [ht_eq]; nth_rw 2 [ht_eq]; ring
  have e3 : 1 + r0 * t = (1 + r0 * a) + r0 * (t - a) := by nth_rw 1 [ht_eq]; ring
  have e4 : -(2 : ℝ) ^ (1 - r0) * r0 * (t - Real.log 2) - (2 : ℝ) ^ (1 - r0) =
      (-(2 : ℝ) ^ (1 - r0) * r0 * (a - Real.log 2) - (2 : ℝ) ^ (1 - r0)) +
        (-(2 : ℝ) ^ (1 - r0) * r0) * (t - a) := by
    nth_rw 1 [ht_eq]; ring
  have e5 : -(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * (t - Real.log 2) -
      (2 : ℝ) ^ (1 - r0) * (r0 - 1 / 2) =
      (-(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * (a - Real.log 2) -
        (2 : ℝ) ^ (1 - r0) * (r0 - 1 / 2)) +
        (-(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2)) * (t - a) := by
    nth_rw 1 [ht_eq]; ring
  have e6 : (2 : ℝ) ^ (1 - r0) * (2 * t - Real.log 2) =
      (2 : ℝ) ^ (1 - r0) * (2 * a - Real.log 2) + (2 * (2 : ℝ) ^ (1 - r0)) * (t - a) := by
    nth_rw 1 [ht_eq]; ring
  have e7 : (2 : ℝ) ^ (1 - r0) * r0 * (2 * t - Real.log 2) + (2 : ℝ) ^ (1 - r0) =
      ((2 : ℝ) ^ (1 - r0) * r0 * (2 * a - Real.log 2) + (2 : ℝ) ^ (1 - r0)) +
        (2 * (2 : ℝ) ^ (1 - r0) * r0) * (t - a) := by
    nth_rw 1 [ht_eq]; ring
  have e8 : (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * (2 * t - Real.log 2) +
      (2 : ℝ) ^ (1 - r0) * (r0 - 1 / 2) =
      ((2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * (2 * a - Real.log 2) +
        (2 : ℝ) ^ (1 - r0) * (r0 - 1 / 2)) +
        (2 * (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2)) * (t - a) := by
    nth_rw 1 [ht_eq]; ring
  rw [e1, e3, e4, e5, e6, e7, e8]
  exact ⟨by linarith only [hb1.1, hb2.1, hb3.1, hb4.1, hb5.1, hb6.1, hb7.1, hb8.1],
    by linarith only [hb1.2, hb2.2, hb3.2, hb4.2, hb5.2, hb6.2, hb7.2, hb8.2]⟩

lemma cfil_mid_rem_lb {r0 c_lo c_hi dmax a b t
    E1_hi E3_lo E3_hi E5_lo E5_hi E6_lo E7_lo E7_hi E8_lo E8_hi
    E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo δ : ℝ}
    (hr0_lo : 9 / 8 ≤ r0) (hr0_hi : r0 ≤ 15 / 8) (hc0 : 0 ≤ c_lo)
    (hc_bd : c_lo ≤ 2 ^ (1 - r0) ∧ 2 ^ (1 - r0) ≤ c_hi)
    (hδ : |δ| ≤ dmax) (hdmax : 0 ≤ dmax)
    (ha12 : 1 / 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2)
    (hE0 : 0 ≤ E3b_lo ∧ 0 ≤ E5b_lo ∧ 0 ≤ E6b_lo ∧ 0 ≤ E7b_lo ∧ 0 ≤ E8b_lo ∧ 0 ≤ E3_lo ∧
      0 ≤ E5_lo ∧ 0 ≤ E6_lo ∧ 0 ≤ E7_lo ∧ 0 ≤ E8_lo)
    (_hE1a : Real.exp (r0 * a) ≤ E1_hi) (hE1b : Real.exp (r0 * b) ≤ E1b_hi)
    (hE3a : E3_lo ≤ Real.exp (-(2 - r0) * a) ∧ Real.exp (-(2 - r0) * a) ≤ E3_hi)
    (hE3b : E3b_lo ≤ Real.exp (-(2 - r0) * b))
    (hE5a : E5_lo ≤ Real.exp ((r0 - 4) * a) ∧ Real.exp ((r0 - 4) * a) ≤ E5_hi)
    (hE5b : E5b_lo ≤ Real.exp ((r0 - 4) * b))
    (hE6a : E6_lo ≤ Real.exp ((2 * r0 - 2) * a)) (_hE6b : E6b_lo ≤ Real.exp ((2 * r0 - 2) * b))
    (hE7a : E7_lo ≤ Real.exp ((2 * r0 - 4) * a) ∧ Real.exp ((2 * r0 - 4) * a) ≤ E7_hi)
    (hE7b : E7b_lo ≤ Real.exp ((2 * r0 - 4) * b))
    (hE8a : E8_lo ≤ Real.exp ((2 * r0 - 6) * a) ∧ Real.exp ((2 * r0 - 6) * a) ≤ E8_hi)
    (hE8b : E8b_lo ≤ Real.exp ((2 * r0 - 6) * b)) :
    let c := (2 : ℝ) ^ (1 - r0)
    let L2 := Real.log 2
    let q0 := r0 * (r0 - 1) / 2
    let q1 := r0 - 1 / 2
    let E1 := Real.exp (r0 * t)
    let E3 := Real.exp (-(2 - r0) * t)
    let E4 := Real.exp ((r0 - 2) * t)
    let E5 := Real.exp ((r0 - 4) * t)
    let E6 := Real.exp ((2 * r0 - 2) * t)
    let E7 := Real.exp ((2 * r0 - 4) * t)
    let E8 := Real.exp ((2 * r0 - 6) * t)
    let tl2_abs := max (|a - 69315 / 100000|) (|b - 69314 / 100000|)
    let d2_lo := ((2 - r0) * (11 / 24) * a ^ 2 - b) * max E1_hi E1b_hi +
      (r0 * (11 / 24) * a ^ 2 + a) * min E3_lo E3b_lo -
      c_hi * (13 / 24) * tl2_abs ^ 2 * (max E1_hi E1b_hi + r0 * E3_hi + q0 * E5_hi) -
      c_hi * max 0 (b - 69314 / 100000) * (E3_hi + q1 * E5_hi) -
      c_lo * min 0 (b - 69314 / 100000) * (E3b_lo + q1 * E5b_lo) - (c_hi / 2) * E5_hi +
      c_lo * (11 / 24) * (2 * a - 69315 / 100000) ^ 2 *
        (min E6_lo E6b_lo + r0 * min E7_lo E7b_lo + q0 * min E8_lo E8b_lo) +
      c_lo * (2 * a - 69315 / 100000) * (min E7_lo E7b_lo + q1 * min E8_lo E8b_lo) +
      (c_lo / 2) * min E8_lo E8b_lo
    let d3_abs := (11 / 24) * b ^ 2 * max E1_hi E1b_hi + (11 / 24) * b ^ 2 * E3_hi +
      c_hi * (13 / 24) * tl2_abs ^ 2 * (E3_hi + q1 * E5_hi) +
      (c_hi / 2) * tl2_abs * E5_hi +
      c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E7_hi + q1 * E8_hi) +
      (c_hi / 2) * (2 * b - 69314 / 100000) * E8_hi
    let d4_abs := c_hi * (13 / 24) * tl2_abs ^ 2 * (E5_hi / 2) +
      c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E8_hi / 2)
    let rem := dmax ^ 2 * min 0 d2_lo - dmax ^ 3 * d3_abs - dmax ^ 4 * d4_abs
    let d2 := ((2 - r0) * (11 / 24) * t ^ 2 - t) * E1 + (r0 * (11 / 24) * t ^ 2 + t) * E3 -
      c * (13 / 24) * (t - L2) ^ 2 * (E1 + r0 * E4 + q0 * E5) -
      c * (t - L2) * (E4 + q1 * E5) - c / 2 * E5 +
      c * (11 / 24) * (2 * t - L2) ^ 2 * (E6 + r0 * E7 + q0 * E8) +
      c * (2 * t - L2) * (E7 + q1 * E8) + c / 2 * E8
    let d3 := -(11 / 24) * t ^ 2 * E1 + (11 / 24) * t ^ 2 * E3 -
      c * (13 / 24) * (t - L2) ^ 2 * (E4 + q1 * E5) - c / 2 * (t - L2) * E5 +
      c * (11 / 24) * (2 * t - L2) ^ 2 * (E7 + q1 * E8) + c / 2 * (2 * t - L2) * E8
    let d4 := -c * (13 / 24) * (t - L2) ^ 2 * (E5 / 2) +
      c * (11 / 24) * (2 * t - L2) ^ 2 * (E8 / 2)
    rem ≤ δ ^ 2 * d2 + δ ^ 3 * d3 + δ ^ 4 * d4 := by
  have ha0 : 0 ≤ a := by linarith only [ha12]
  have ht0 : 0 ≤ t := by linarith only [ha12, hat]
  have hb0 : 0 ≤ b := ht0.trans htb
  have hr0_nn : 0 ≤ r0 := by linarith only [hr0_lo]
  have hq0_nn : 0 ≤ r0 * (r0 - 1) / 2 := by nlinarith only [hr0_lo]
  have hq1_nn : 0 ≤ r0 - 1 / 2 := by linarith only [hr0_lo]
  have hc_hi_nn : 0 ≤ c_hi := hc0.trans (hc_bd.1.trans hc_bd.2)
  have hc_pos : 0 ≤ (2 : ℝ) ^ (1 - r0) := Real.rpow_nonneg zero_le_two _
  have hE1_ub : Real.exp (r0 * t) ≤ max E1_hi E1b_hi :=
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htb hr0_nn)).trans hE1b).trans
      (le_max_right _ _)
  have hE3_lo : min E3_lo E3b_lo ≤ Real.exp (-(2 - r0) * t) :=
    (min_le_right _ _).trans (hE3b.trans (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, htb])))
  have hE3_ub : Real.exp (-(2 - r0) * t) ≤ E3_hi :=
    (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, hat])).trans hE3a.2
  have hE4_eq : Real.exp ((r0 - 2) * t) = Real.exp (-(2 - r0) * t) := by congr 1; ring
  have hE5_lo : E5b_lo ≤ Real.exp ((r0 - 4) * t) :=
    hE5b.trans (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, htb]))
  have hE5_ub : Real.exp ((r0 - 4) * t) ≤ E5_hi :=
    (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, hat])).trans hE5a.2
  have hE6_lo : min E6_lo E6b_lo ≤ Real.exp ((2 * r0 - 2) * t) :=
    (min_le_left _ _).trans (hE6a.trans (Real.exp_le_exp.mpr (by nlinarith only [hr0_lo, hat])))
  have hE7_lo : min E7_lo E7b_lo ≤ Real.exp ((2 * r0 - 4) * t) :=
    (min_le_right _ _).trans (hE7b.trans (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, htb])))
  have hE7_ub : Real.exp ((2 * r0 - 4) * t) ≤ E7_hi :=
    (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, hat])).trans hE7a.2
  have hE8_lo : min E8_lo E8b_lo ≤ Real.exp ((2 * r0 - 6) * t) :=
    (min_le_right _ _).trans (hE8b.trans (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, htb])))
  have hE8_ub : Real.exp ((2 * r0 - 6) * t) ≤ E8_hi :=
    (Real.exp_le_exp.mpr (by nlinarith only [hr0_hi, hat])).trans hE8a.2
  have htl2_lo : a - 69315 / 100000 ≤ t - Real.log 2 := by linarith only [hat, log_two_le_tight]
  have htl2_hi : t - Real.log 2 ≤ b - 69314 / 100000 := by linarith only [htb, log_two_bounds.1]
  have htl2_abs : |t - Real.log 2| ≤ max (|a - 69315 / 100000|) (|b - 69314 / 100000|) := by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans htl2_lo),
      htl2_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have htl2_sq : (t - Real.log 2) ^ 2 ≤ (max (|a - 69315 / 100000|) (|b - 69314 / 100000|)) ^ 2
      := by
    rw [← sq_abs (t - Real.log 2)]; gcongr
  have h2tL_lo : 0 ≤ 2 * a - 69315 / 100000 := by linarith only [ha12]
  have h2tL : 2 * a - 69315 / 100000 ≤ 2 * t - Real.log 2 ∧
      2 * t - Real.log 2 ≤ 2 * b - 69314 / 100000 :=
    ⟨by linarith only [hat, log_two_le_tight], by linarith only [htb, log_two_bounds.1]⟩
  have hd2_1 : ((2 - r0) * (11 / 24) * a ^ 2 - b) * max E1_hi E1b_hi ≤
      ((2 - r0) * (11 / 24) * t ^ 2 - t) * Real.exp (r0 * t) := by
    have hcoef_np : (2 - r0) * (11 / 24) * t ^ 2 - t ≤ 0 := by nlinarith only [hr0_lo, ht0, htb,
        hb32]
    have hcoef_le : (2 - r0) * (11 / 24) * a ^ 2 - b ≤ (2 - r0) * (11 / 24) * t ^ 2 - t := by
      have : a ^ 2 ≤ t ^ 2 := by gcongr
      nlinarith only [hr0_hi, htb, this]
    exact (mul_le_mul_of_nonpos_left hE1_ub (hcoef_le.trans hcoef_np)).trans
      (mul_le_mul_of_nonneg_right hcoef_le (Real.exp_pos _).le)
  have hd2_2 : (r0 * (11 / 24) * a ^ 2 + a) * min E3_lo E3b_lo ≤
      (r0 * (11 / 24) * t ^ 2 + t) * Real.exp (-(2 - r0) * t) := by
    have : 0 ≤ min E3_lo E3b_lo := le_min hE0.2.2.2.2.2.1 hE0.1
    gcongr
  have hd2_3 : (2 : ℝ) ^ (1 - r0) * (13 / 24) * (t - Real.log 2) ^ 2 *
      (Real.exp (r0 * t) + r0 * Real.exp ((r0 - 2) * t) +
        r0 * (r0 - 1) / 2 * Real.exp ((r0 - 4) * t)) ≤
      c_hi * (13 / 24) * (max (|a - 69315 / 100000|) (|b - 69314 / 100000|)) ^ 2 *
        (max E1_hi E1b_hi + r0 * E3_hi + r0 * (r0 - 1) / 2 * E5_hi) := by
    have h4 : Real.exp ((r0 - 2) * t) ≤ E3_hi := by rw [hE4_eq]; exact hE3_ub
    have hsum : Real.exp (r0 * t) + r0 * Real.exp ((r0 - 2) * t) +
        r0 * (r0 - 1) / 2 * Real.exp ((r0 - 4) * t) ≤
        max E1_hi E1b_hi + r0 * E3_hi + r0 * (r0 - 1) / 2 * E5_hi := by gcongr
    gcongr; exact hc_bd.2
  have hd2_4 : (2 : ℝ) ^ (1 - r0) * (t - Real.log 2) *
      (Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t)) ≤
      c_hi * max 0 (b - 69314 / 100000) * (E3_hi + (r0 - 1 / 2) * E5_hi) +
        c_lo * min 0 (b - 69314 / 100000) * (E3b_lo + (r0 - 1 / 2) * E5b_lo) := by
    have hS_bd : E3b_lo + (r0 - 1 / 2) * E5b_lo ≤
        Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t) ∧
        Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t) ≤
        E3_hi + (r0 - 1 / 2) * E5_hi := by
      rw [hE4_eq]; constructor
      · have : E3b_lo ≤ Real.exp (-(2 - r0) * t) := hE3b.trans (Real.exp_le_exp.mpr
            (by nlinarith only [hr0_hi, htb]))
        gcongr
      · gcongr
    have hS_nn : 0 ≤ Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t) := by
      positivity
    have hS_lo_nn : 0 ≤ E3b_lo + (r0 - 1 / 2) * E5b_lo := by nlinarith only [hE0.1, hE0.2.1, hq1_nn]
    rcases le_or_gt 0 (b - 69314 / 100000) with hbx | hbx
    · rw [max_eq_right hbx, min_eq_left hbx, mul_zero, zero_mul, add_zero]
      rcases le_or_gt 0 (t - Real.log 2) with hpos | hneg
      · have h1 : (2 : ℝ) ^ (1 - r0) * (t - Real.log 2) ≤ c_hi * (b - 69314 / 100000) :=
          mul_le_mul hc_bd.2 htl2_hi hpos hc_hi_nn
        exact mul_le_mul h1 hS_bd.2 hS_nn (mul_nonneg hc_hi_nn hbx)
      · have h1 : (2 : ℝ) ^ (1 - r0) * (t - Real.log 2) * (Real.exp ((r0 - 2) * t) +
            (r0 - 1 / 2) * Real.exp ((r0 - 4) * t)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc_pos hneg.le) hS_nn
        exact h1.trans (mul_nonneg (mul_nonneg hc_hi_nn hbx)
          (hS_lo_nn.trans (hS_bd.1.trans hS_bd.2)))
    · rw [max_eq_left hbx.le, min_eq_right hbx.le, mul_zero, zero_mul, zero_add]
      have hneg1 : 0 ≤ -(b - 69314 / 100000) := by linarith only [hbx]
      have hneg2 : -(b - 69314 / 100000) ≤ -(t - Real.log 2) := by linarith only [htl2_hi]
      have h1 : c_lo * (-(b - 69314 / 100000)) * (E3b_lo + (r0 - 1 / 2) * E5b_lo) ≤
          (2 : ℝ) ^ (1 - r0) * (-(t - Real.log 2)) *
            (Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t)) :=
        mul_le_mul (mul_le_mul hc_bd.1 hneg2 hneg1 hc_pos) hS_bd.1 hS_lo_nn
          (mul_nonneg hc_pos (hneg1.trans hneg2))
      linarith only [h1]
  have hd2_5 : (2 : ℝ) ^ (1 - r0) / 2 * Real.exp ((r0 - 4) * t) ≤ (c_hi / 2) * E5_hi := by
    have := mul_le_mul hc_bd.2 hE5_ub (Real.exp_pos ((r0 - 4) * t)).le hc_hi_nn
    linarith only [this]
  have hd2_6 : c_lo * (11 / 24) * (2 * a - 69315 / 100000) ^ 2 *
      (min E6_lo E6b_lo + r0 * min E7_lo E7b_lo + r0 * (r0 - 1) / 2 * min E8_lo E8b_lo) ≤
      (2 : ℝ) ^ (1 - r0) * (11 / 24) * (2 * t - Real.log 2) ^ 2 *
        (Real.exp ((2 * r0 - 2) * t) + r0 * Real.exp ((2 * r0 - 4) * t) +
          r0 * (r0 - 1) / 2 * Real.exp ((2 * r0 - 6) * t)) := by
    have h6_nn : 0 ≤ min E6_lo E6b_lo := le_min hE0.2.2.2.2.2.2.2.1 hE0.2.2.1
    have h7_nn : 0 ≤ min E7_lo E7b_lo := le_min hE0.2.2.2.2.2.2.2.2.1 hE0.2.2.2.1
    have h8_nn : 0 ≤ min E8_lo E8b_lo := le_min hE0.2.2.2.2.2.2.2.2.2 hE0.2.2.2.2.1
    have hsum : min E6_lo E6b_lo + r0 * min E7_lo E7b_lo + r0 * (r0 - 1) / 2 * min E8_lo E8b_lo ≤
        Real.exp ((2 * r0 - 2) * t) + r0 * Real.exp ((2 * r0 - 4) * t) +
          r0 * (r0 - 1) / 2 * Real.exp ((2 * r0 - 6) * t) := by gcongr
    gcongr; exacts [hc_bd.1, log_two_le_tight]
  have hd2_7 : c_lo * (2 * a - 69315 / 100000) *
      (min E7_lo E7b_lo + (r0 - 1 / 2) * min E8_lo E8b_lo) ≤
      (2 : ℝ) ^ (1 - r0) * (2 * t - Real.log 2) *
        (Real.exp ((2 * r0 - 4) * t) + (r0 - 1 / 2) * Real.exp ((2 * r0 - 6) * t)) := by
    have h7_nn : 0 ≤ min E7_lo E7b_lo := le_min hE0.2.2.2.2.2.2.2.2.1 hE0.2.2.2.1
    have h8_nn : 0 ≤ min E8_lo E8b_lo := le_min hE0.2.2.2.2.2.2.2.2.2 hE0.2.2.2.2.1
    have hsum : min E7_lo E7b_lo + (r0 - 1 / 2) * min E8_lo E8b_lo ≤
        Real.exp ((2 * r0 - 4) * t) + (r0 - 1 / 2) * Real.exp ((2 * r0 - 6) * t) := by gcongr
    gcongr; exacts [mul_nonneg hc_pos (h2tL_lo.trans h2tL.1), hc_bd.1, log_two_le_tight]
  have hd2_8 : (c_lo / 2) * min E8_lo E8b_lo ≤ (2 : ℝ) ^ (1 - r0) / 2 * Real.exp ((2 * r0 - 6) * t)
      := by
    have h8_nn : 0 ≤ min E8_lo E8b_lo := le_min hE0.2.2.2.2.2.2.2.2.2 hE0.2.2.2.2.1
    have := mul_le_mul hc_bd.1 hE8_lo h8_nn hc_pos
    linarith only [this]
  have hd2_le : ((2 - r0) * (11 / 24) * a ^ 2 - b) * max E1_hi E1b_hi +
      (r0 * (11 / 24) * a ^ 2 + a) * min E3_lo E3b_lo -
      c_hi * (13 / 24) * (max (|a - 69315 / 100000|) (|b - 69314 / 100000|)) ^ 2 *
        (max E1_hi E1b_hi + r0 * E3_hi + r0 * (r0 - 1) / 2 * E5_hi) -
      c_hi * max 0 (b - 69314 / 100000) * (E3_hi + (r0 - 1 / 2) * E5_hi) -
      c_lo * min 0 (b - 69314 / 100000) * (E3b_lo + (r0 - 1 / 2) * E5b_lo) - (c_hi / 2) * E5_hi +
      c_lo * (11 / 24) * (2 * a - 69315 / 100000) ^ 2 *
        (min E6_lo E6b_lo + r0 * min E7_lo E7b_lo + r0 * (r0 - 1) / 2 * min E8_lo E8b_lo) +
      c_lo * (2 * a - 69315 / 100000) * (min E7_lo E7b_lo + (r0 - 1 / 2) * min E8_lo E8b_lo) +
      (c_lo / 2) * min E8_lo E8b_lo ≤
      ((2 - r0) * (11 / 24) * t ^ 2 - t) * Real.exp (r0 * t) +
      (r0 * (11 / 24) * t ^ 2 + t) * Real.exp (-(2 - r0) * t) -
      (2 : ℝ) ^ (1 - r0) * (13 / 24) * (t - Real.log 2) ^ 2 *
        (Real.exp (r0 * t) + r0 * Real.exp ((r0 - 2) * t) +
          r0 * (r0 - 1) / 2 * Real.exp ((r0 - 4) * t)) -
      (2 : ℝ) ^ (1 - r0) * (t - Real.log 2) *
        (Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t)) -
      (2 : ℝ) ^ (1 - r0) / 2 * Real.exp ((r0 - 4) * t) +
      (2 : ℝ) ^ (1 - r0) * (11 / 24) * (2 * t - Real.log 2) ^ 2 *
        (Real.exp ((2 * r0 - 2) * t) + r0 * Real.exp ((2 * r0 - 4) * t) +
          r0 * (r0 - 1) / 2 * Real.exp ((2 * r0 - 6) * t)) +
      (2 : ℝ) ^ (1 - r0) * (2 * t - Real.log 2) *
        (Real.exp ((2 * r0 - 4) * t) + (r0 - 1 / 2) * Real.exp ((2 * r0 - 6) * t)) +
      (2 : ℝ) ^ (1 - r0) / 2 * Real.exp ((2 * r0 - 6) * t) := by
    linarith only [hd2_1, hd2_2, hd2_3, hd2_4, hd2_5, hd2_6, hd2_7, hd2_8]
  have hd3_abs_le :
      |-(11 / 24) * t ^ 2 * Real.exp (r0 * t) + (11 / 24) * t ^ 2 * Real.exp (-(2 - r0) * t) -
        (2 : ℝ) ^ (1 - r0) * (13 / 24) * (t - Real.log 2) ^ 2 *
          (Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t)) -
        (2 : ℝ) ^ (1 - r0) / 2 * (t - Real.log 2) * Real.exp ((r0 - 4) * t) +
        (2 : ℝ) ^ (1 - r0) * (11 / 24) * (2 * t - Real.log 2) ^ 2 *
          (Real.exp ((2 * r0 - 4) * t) + (r0 - 1 / 2) * Real.exp ((2 * r0 - 6) * t)) +
        (2 : ℝ) ^ (1 - r0) / 2 * (2 * t - Real.log 2) * Real.exp ((2 * r0 - 6) * t)| ≤
      (11 / 24) * b ^ 2 * max E1_hi E1b_hi + (11 / 24) * b ^ 2 * E3_hi +
      c_hi * (13 / 24) * (max (|a - 69315 / 100000|) (|b - 69314 / 100000|)) ^ 2 *
        (E3_hi + (r0 - 1 / 2) * E5_hi) +
      (c_hi / 2) * max (|a - 69315 / 100000|) (|b - 69314 / 100000|) * E5_hi +
      c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E7_hi + (r0 - 1 / 2) * E8_hi) +
      (c_hi / 2) * (2 * b - 69314 / 100000) * E8_hi := by
    have h4 : Real.exp ((r0 - 2) * t) ≤ E3_hi := by rw [hE4_eq]; exact hE3_ub
    have ha1 : |-(11 / 24) * t ^ 2 * Real.exp (r0 * t)| ≤ (11 / 24) * b ^ 2 * max E1_hi E1b_hi := by
      rw [abs_of_nonpos (by nlinarith only [ht0, Real.exp_pos (r0 * t)])]
      have : (11 / 24) * t ^ 2 * Real.exp (r0 * t) ≤ (11 / 24) * b ^ 2 * max E1_hi E1b_hi := by
        gcongr
      linarith only [this]
    have ha2 : |(11 / 24) * t ^ 2 * Real.exp (-(2 - r0) * t)| ≤ (11 / 24) * b ^ 2 * E3_hi := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    have ha3 : |(2 : ℝ) ^ (1 - r0) * (13 / 24) * (t - Real.log 2) ^ 2 *
        (Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t))| ≤
        c_hi * (13 / 24) * (max (|a - 69315 / 100000|) (|b - 69314 / 100000|)) ^ 2 *
          (E3_hi + (r0 - 1 / 2) * E5_hi) := by
      rw [abs_of_nonneg (by positivity)]
      have : Real.exp ((r0 - 2) * t) + (r0 - 1 / 2) * Real.exp ((r0 - 4) * t) ≤
          E3_hi + (r0 - 1 / 2) * E5_hi := by gcongr
      gcongr; exact hc_bd.2
    have ha4 : |(2 : ℝ) ^ (1 - r0) / 2 * (t - Real.log 2) * Real.exp ((r0 - 4) * t)| ≤
        (c_hi / 2) * max (|a - 69315 / 100000|) (|b - 69314 / 100000|) * E5_hi := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      gcongr; exact hc_bd.2
    have ha5 : |(2 : ℝ) ^ (1 - r0) * (11 / 24) * (2 * t - Real.log 2) ^ 2 *
        (Real.exp ((2 * r0 - 4) * t) + (r0 - 1 / 2) * Real.exp ((2 * r0 - 6) * t))| ≤
        c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E7_hi + (r0 - 1 / 2) * E8_hi) := by
      rw [abs_of_nonneg (by positivity)]
      have h78 : Real.exp ((2 * r0 - 4) * t) + (r0 - 1 / 2) * Real.exp ((2 * r0 - 6) * t) ≤
          E7_hi + (r0 - 1 / 2) * E8_hi := by gcongr
      have h2tl : 0 ≤ 2 * t - Real.log 2 := h2tL_lo.trans h2tL.1
      have hsq : (2 * t - Real.log 2) ^ 2 ≤ (2 * b - 69314 / 100000) ^ 2 :=
        pow_le_pow_left₀ h2tl h2tL.2 2
      gcongr; exact hc_bd.2
    have ha6 : |(2 : ℝ) ^ (1 - r0) / 2 * (2 * t - Real.log 2) * Real.exp ((2 * r0 - 6) * t)| ≤
        (c_hi / 2) * (2 * b - 69314 / 100000) * E8_hi := by
      have h2tl : 0 ≤ 2 * t - Real.log 2 := h2tL_lo.trans h2tL.1
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hc_bd.2 zero_le_two) h2tL.2
        h2tl (div_nonneg hc_hi_nn zero_le_two)) hE8_ub (Real.exp_pos _).le
        (mul_nonneg (div_nonneg hc_hi_nn zero_le_two) (h2tl.trans h2tL.2))
    have htri2 := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ha1 ha2)) ha3)) ha4)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add htri2 ha5)) ha6)
  have hd4_abs_le :
      |-(2 : ℝ) ^ (1 - r0) * (13 / 24) * (t - Real.log 2) ^ 2 *
          (Real.exp ((r0 - 4) * t) / 2) +
        (2 : ℝ) ^ (1 - r0) * (11 / 24) * (2 * t - Real.log 2) ^ 2 *
          (Real.exp ((2 * r0 - 6) * t) / 2)| ≤
      c_hi * (13 / 24) * (max (|a - 69315 / 100000|) (|b - 69314 / 100000|)) ^ 2 * (E5_hi / 2) +
      c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E8_hi / 2) := by
    have ha1 : |-(2 : ℝ) ^ (1 - r0) * (13 / 24) * (t - Real.log 2) ^ 2 *
        (Real.exp ((r0 - 4) * t) / 2)| ≤
        c_hi * (13 / 24) * (max (|a - 69315 / 100000|) (|b - 69314 / 100000|)) ^ 2 *
          (E5_hi / 2) := by
      rw [neg_mul, neg_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      gcongr; exact hc_bd.2
    have ha2 : |(2 : ℝ) ^ (1 - r0) * (11 / 24) * (2 * t - Real.log 2) ^ 2 *
        (Real.exp ((2 * r0 - 6) * t) / 2)| ≤
        c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E8_hi / 2) := by
      have h2tl : 0 ≤ 2 * t - Real.log 2 := h2tL_lo.trans h2tL.1
      have hsq : (2 * t - Real.log 2) ^ 2 ≤ (2 * b - 69314 / 100000) ^ 2 :=
        pow_le_pow_left₀ h2tl h2tL.2 2
      rw [abs_of_nonneg (by positivity)]; gcongr; exact hc_bd.2
    exact (abs_add_le _ _).trans (add_le_add ha1 ha2)
  set c := (2 : ℝ) ^ (1 - r0)
  set L2 := Real.log 2
  set q0 := r0 * (r0 - 1) / 2
  set q1 := r0 - 1 / 2
  set tl2_abs := max (|a - 69315 / 100000|) (|b - 69314 / 100000|)
  set d2_lo := ((2 - r0) * (11 / 24) * a ^ 2 - b) * max E1_hi E1b_hi +
    (r0 * (11 / 24) * a ^ 2 + a) * min E3_lo E3b_lo -
    c_hi * (13 / 24) * tl2_abs ^ 2 * (max E1_hi E1b_hi + r0 * E3_hi + q0 * E5_hi) -
    c_hi * max 0 (b - 69314 / 100000) * (E3_hi + q1 * E5_hi) -
    c_lo * min 0 (b - 69314 / 100000) * (E3b_lo + q1 * E5b_lo) - (c_hi / 2) * E5_hi +
    c_lo * (11 / 24) * (2 * a - 69315 / 100000) ^ 2 *
      (min E6_lo E6b_lo + r0 * min E7_lo E7b_lo + q0 * min E8_lo E8b_lo) +
    c_lo * (2 * a - 69315 / 100000) * (min E7_lo E7b_lo + q1 * min E8_lo E8b_lo) +
    (c_lo / 2) * min E8_lo E8b_lo
  set d3_abs := (11 / 24) * b ^ 2 * max E1_hi E1b_hi + (11 / 24) * b ^ 2 * E3_hi +
    c_hi * (13 / 24) * tl2_abs ^ 2 * (E3_hi + q1 * E5_hi) +
    (c_hi / 2) * tl2_abs * E5_hi +
    c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E7_hi + q1 * E8_hi) +
    (c_hi / 2) * (2 * b - 69314 / 100000) * E8_hi
  set d4_abs := c_hi * (13 / 24) * tl2_abs ^ 2 * (E5_hi / 2) +
    c_hi * (11 / 24) * (2 * b - 69314 / 100000) ^ 2 * (E8_hi / 2)
  set d2 := ((2 - r0) * (11 / 24) * t ^ 2 - t) * Real.exp (r0 * t) +
    (r0 * (11 / 24) * t ^ 2 + t) * Real.exp (-(2 - r0) * t) -
    c * (13 / 24) * (t - L2) ^ 2 *
      (Real.exp (r0 * t) + r0 * Real.exp ((r0 - 2) * t) + q0 * Real.exp ((r0 - 4) * t)) -
    c * (t - L2) * (Real.exp ((r0 - 2) * t) + q1 * Real.exp ((r0 - 4) * t)) -
    c / 2 * Real.exp ((r0 - 4) * t) +
    c * (11 / 24) * (2 * t - L2) ^ 2 *
      (Real.exp ((2 * r0 - 2) * t) + r0 * Real.exp ((2 * r0 - 4) * t) +
        q0 * Real.exp ((2 * r0 - 6) * t)) +
    c * (2 * t - L2) * (Real.exp ((2 * r0 - 4) * t) + q1 * Real.exp ((2 * r0 - 6) * t)) +
    c / 2 * Real.exp ((2 * r0 - 6) * t)
  set d3 := -(11 / 24) * t ^ 2 * Real.exp (r0 * t) +
    (11 / 24) * t ^ 2 * Real.exp (-(2 - r0) * t) -
    c * (13 / 24) * (t - L2) ^ 2 * (Real.exp ((r0 - 2) * t) + q1 * Real.exp ((r0 - 4) * t)) -
    c / 2 * (t - L2) * Real.exp ((r0 - 4) * t) +
    c * (11 / 24) * (2 * t - L2) ^ 2 *
      (Real.exp ((2 * r0 - 4) * t) + q1 * Real.exp ((2 * r0 - 6) * t)) +
    c / 2 * (2 * t - L2) * Real.exp ((2 * r0 - 6) * t)
  set d4 := -c * (13 / 24) * (t - L2) ^ 2 * (Real.exp ((r0 - 4) * t) / 2) +
    c * (11 / 24) * (2 * t - L2) ^ 2 * (Real.exp ((2 * r0 - 6) * t) / 2)
  have hterm2 : dmax ^ 2 * min 0 d2_lo ≤ δ ^ 2 * d2 := by
    have hδsq : δ ^ 2 ≤ dmax ^ 2 := by rw [← sq_abs δ]; gcongr
    have h1 : dmax ^ 2 * min 0 d2_lo ≤ δ ^ 2 * min 0 d2_lo :=
      mul_le_mul_of_nonpos_right hδsq (min_le_left _ _)
    have h2 : δ ^ 2 * min 0 d2_lo ≤ δ ^ 2 * d2 :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hd2_le) (sq_nonneg δ)
    exact h1.trans h2
  have hterm3 : -(dmax ^ 3 * d3_abs) ≤ δ ^ 3 * d3 := by
    have h1 : |δ ^ 3 * d3| ≤ dmax ^ 3 * d3_abs := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg δ) hδ 3) hd3_abs_le (abs_nonneg _)
        (pow_nonneg hdmax 3)
    linarith only [(abs_le.mp h1).1]
  have hterm4 : -(dmax ^ 4 * d4_abs) ≤ δ ^ 4 * d4 := by
    have h1 : |δ ^ 4 * d4| ≤ dmax ^ 4 * d4_abs := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg δ) hδ 4) hd4_abs_le (abs_nonneg _)
        (pow_nonneg hdmax 4)
    linarith only [(abs_le.mp h1).1]
  dsimp only [c, L2, q0, q1, tl2_abs, d2_lo, d3_abs, d4_abs, d2, d3, d4] at hterm2 hterm3 hterm4 ⊢
  linarith only [hterm2, hterm3, hterm4]

private lemma quad_chord_min {B C w τ : ℝ} (hw : 0 < w) (hτ0 : 0 ≤ τ) (hτw : τ ≤ w) :
    (if 0 ≤ C then min 0 (B * w) else min 0 (B * w + C * w ^ 2)) ≤ B * τ + C * τ ^ 2 := by
  split_ifs with hC
  · have h1 : min 0 (B * w) ≤ B * τ := by
      rcases le_or_gt 0 B with hB | hB
      · exact (min_le_left _ _).trans (mul_nonneg hB hτ0)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hτw hB.le)
    linarith only [h1, mul_nonneg hC (sq_nonneg τ)]
  · push Not at hC
    have hconc : w * (B * τ + C * τ ^ 2) =
        τ * (B * w + C * w ^ 2) - C * τ * (w - τ) * w := by ring
    have hrem : C * τ * (w - τ) * w ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hC.le hτ0) (sub_nonneg.mpr hτw)) hw.le
    have hmin_le : w * min 0 (B * w + C * w ^ 2) ≤ τ * (B * w + C * w ^ 2) := by
      rcases le_or_gt 0 (B * w + C * w ^ 2) with hS | hS
      · rw [min_eq_left hS, mul_zero]; exact mul_nonneg hτ0 hS
      · rw [min_eq_right hS.le]; exact mul_le_mul_of_nonpos_right hτw hS.le
    nlinarith only [hw, hconc, hrem, hmin_le]

private lemma lin_iv_abs_neg_bd {δ dmax v x0 x1 y0 y1 w τ : ℝ}
    (hδ : |δ| ≤ dmax) (hdmax : 0 ≤ dmax) (hτ0 : 0 ≤ τ) (hτw : τ ≤ w)
    (hlo : x0 + x1 * τ ≤ v) (hhi : v ≤ y0 + y1 * τ) :
    -(dmax * max (-(x0 + min 0 (x1 * w))) (y0 + max 0 (y1 * w))) ≤ δ * v := by
  have hv1 : x0 + min 0 (x1 * w) ≤ v := by
    refine le_trans ?_ hlo
    rcases le_or_gt 0 x1 with h | h
    · linarith only [min_le_left (0 : ℝ) (x1 * w), mul_nonneg h hτ0]
    · linarith only [min_le_right (0 : ℝ) (x1 * w), mul_le_mul_of_nonpos_left hτw h.le]
  have hv2 : v ≤ y0 + max 0 (y1 * w) := by
    refine hhi.trans ?_
    rcases le_or_gt 0 y1 with h | h
    · linarith only [le_max_right (0 : ℝ) (y1 * w), mul_le_mul_of_nonneg_left hτw h]
    · linarith only [le_max_left (0 : ℝ) (y1 * w), mul_nonpos_of_nonpos_of_nonneg h.le hτ0]
  have habs : |v| ≤ max (-(x0 + min 0 (x1 * w))) (y0 + max 0 (y1 * w)) :=
    abs_le.mpr ⟨by linarith only [hv1, le_max_left (-(x0 + min 0 (x1 * w))) (y0 + max 0 (y1 * w))],
      by linarith only [hv2, le_max_right (-(x0 + min 0 (x1 * w))) (y0 + max 0 (y1 * w))]⟩
  have hm : |δ * v| ≤ dmax * max (-(x0 + min 0 (x1 * w))) (y0 + max 0 (y1 * w)) := by
    rw [abs_mul]; exact mul_le_mul hδ habs (abs_nonneg _) hdmax
  linarith only [(abs_le.mp hm).1]

lemma cfil_mid_box_cert {r0 c_lo c_hi dmax a b δ t
    E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
    E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo : ℝ}
    (hr0_lo : 9 / 8 ≤ r0) (hr0_hi : r0 ≤ 15 / 8) (hc0 : 0 ≤ c_lo)
    (hc_bd : c_lo ≤ 2 ^ (1 - r0) ∧ 2 ^ (1 - r0) ≤ c_hi) (hc_neg : 2 - r0 - c_hi ≤ 0)
    (hδ : |δ| ≤ dmax) (hdmax : 0 ≤ dmax) (hdmax12 : dmax ≤ 1 / 12)
    (ha12 : 1 / 2 ≤ a) (hab : a < b) (hw : b - a ≤ 1 / 12)
    (hat : a ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2)
    (hE0 : 0 ≤ E1_lo ∧ 0 ≤ E2_lo ∧ 0 ≤ E3_lo ∧ 0 ≤ E5_lo ∧ 0 ≤ E6_lo ∧ 0 ≤ E7_lo ∧ 0 ≤ E8_lo ∧
      0 ≤ E3b_lo ∧ 0 ≤ E5b_lo ∧ 0 ≤ E6b_lo ∧ 0 ≤ E7b_lo ∧ 0 ≤ E8b_lo)
    (hE1 : E1_lo ≤ Real.exp (r0 * a) ∧ Real.exp (r0 * a) ≤ E1_hi)
    (hE2 : E2_lo ≤ Real.exp (-2 * a) ∧ Real.exp (-2 * a) ≤ E2_hi)
    (hE3 : E3_lo ≤ Real.exp (-(2 - r0) * a) ∧ Real.exp (-(2 - r0) * a) ≤ E3_hi)
    (hE5 : E5_lo ≤ Real.exp ((r0 - 4) * a) ∧ Real.exp ((r0 - 4) * a) ≤ E5_hi)
    (hE6 : E6_lo ≤ Real.exp ((2 * r0 - 2) * a) ∧ Real.exp ((2 * r0 - 2) * a) ≤ E6_hi)
    (hE7 : E7_lo ≤ Real.exp ((2 * r0 - 4) * a) ∧ Real.exp ((2 * r0 - 4) * a) ≤ E7_hi)
    (hE8 : E8_lo ≤ Real.exp ((2 * r0 - 6) * a) ∧ Real.exp ((2 * r0 - 6) * a) ≤ E8_hi)
    (hE1b : Real.exp (r0 * b) ≤ E1b_hi)
    (hE3b : E3b_lo ≤ Real.exp (-(2 - r0) * b))
    (hE5b : E5b_lo ≤ Real.exp ((r0 - 4) * b))
    (hE6b : E6b_lo ≤ Real.exp ((2 * r0 - 2) * b))
    (hE7b : E7b_lo ≤ Real.exp ((2 * r0 - 4) * b))
    (hE8b : E8b_lo ≤ Real.exp ((2 * r0 - 6) * b))
    (hpos : 0 ≤ midBoxMargin r0 c_lo c_hi dmax a b
      E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
      E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo) :
    0 ≤ cfilHtilde (r0 + δ) t := by
  have ht_ub : t ≤ a + 1 / 12 := by linarith only [htb, hw]
  have hred := cfil_mid_delta_reduce hr0_lo hr0_hi (hδ.trans hdmax12) (ha12.trans hat)
    (htb.trans hb32)
  have hE4_eq : Real.exp ((r0 - 2) * t) = Real.exp (r0 * t) * Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE5_eq : Real.exp ((r0 - 4) * t) = Real.exp ((r0 - 2) * t) * Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE6_eq : Real.exp ((2 * r0 - 2) * t) = Real.exp (r0 * t) * Real.exp (-(2 - r0) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE7_eq : Real.exp ((2 * r0 - 4) * t) = Real.exp ((2 * r0 - 2) * t) * Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE8_eq : Real.exp ((2 * r0 - 6) * t) = Real.exp ((2 * r0 - 4) * t) * Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hring := cfil_mid_delta_ring r0 δ t (Real.log 2) ((2 : ℝ) ^ (1 - r0))
    (Real.exp (r0 * t)) (Real.exp (-2 * t)) (Real.exp (-(2 - r0) * t))
    (Real.exp ((r0 - 2) * t)) (Real.exp ((r0 - 4) * t))
    (Real.exp ((2 * r0 - 2) * t)) (Real.exp ((2 * r0 - 4) * t)) (Real.exp ((2 * r0 - 6) * t))
    hE4_eq hE5_eq hE6_eq hE7_eq hE8_eq
  have hd0 := cfil_mid_d0_quad hr0_lo hr0_hi hc0 hc_bd hc_neg hat ht_ub
    ⟨hE0.1, hE0.2.1, hE0.2.2.1, hE0.2.2.2.1, hE0.2.2.2.2.1, hE0.2.2.2.2.2.1, hE0.2.2.2.2.2.2.1⟩
    hE1 hE2 hE3 hE5 hE6 hE7 hE8
  have hd1 := cfil_mid_d1_lin hr0_lo hr0_hi hc_bd hat ht_ub
    ⟨hE0.1, hE0.2.1, hE0.2.2.1, hE0.2.2.2.1, hE0.2.2.2.2.1, hE0.2.2.2.2.2.1, hE0.2.2.2.2.2.2.1⟩
    hE1 hE2 hE3 hE5 hE6 hE7 hE8
  have hrem := cfil_mid_rem_lb hr0_lo hr0_hi hc0 hc_bd hδ hdmax ha12 hat htb hb32
    ⟨hE0.2.2.2.2.2.2.2.1, hE0.2.2.2.2.2.2.2.2.1, hE0.2.2.2.2.2.2.2.2.2.1,
      hE0.2.2.2.2.2.2.2.2.2.2.1, hE0.2.2.2.2.2.2.2.2.2.2.2, hE0.2.2.1, hE0.2.2.2.1,
      hE0.2.2.2.2.1, hE0.2.2.2.2.2.1, hE0.2.2.2.2.2.2.1⟩
    hE1.2 hE1b hE3 hE3b hE5 hE5b hE6.1 hE6b hE7 hE7b hE8 hE8b
  have hτ0 : 0 ≤ t - a := sub_nonneg.mpr hat
  have hτw : t - a ≤ b - a := sub_le_sub_right htb a
  have hw_pos : 0 < b - a := sub_pos.mpr hab
  dsimp only at hd0 hd1 hrem
  have hd0_le : (-r0 + (2 - r0 - c_hi) * E1_hi - (2 - r0) * E2_hi + r0 * E3_lo -
      c_hi * r0 * E3_hi - c_hi * (r0 * (r0 - 1) / 2) * E5_hi + c_lo * E6_lo + c_lo * r0 * E7_lo +
      c_lo * (r0 * (r0 - 1) / 2) * E8_lo) +
      (if 0 ≤ (2 - r0 - c_hi) * E1_hi * (54 / 100) * r0 ^ 2 - (2 - r0) * E2_hi * 2 +
        r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 -
        c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 -
        c_hi * (r0 * (r0 - 1) / 2) * E5_hi * (1 / 2) * (4 - r0) ^ 2 +
        c_lo * E6_lo * (1 / 2) * (2 * r0 - 2) ^ 2 +
        c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 +
        c_lo * (r0 * (r0 - 1) / 2) * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2
      then min 0 (((2 - r0 - c_hi) * E1_hi * r0 + (2 - r0) * E2_lo * 2 -
        r0 * E3_hi * (2 - r0) + c_lo * r0 * E3_lo * (2 - r0) +
        c_lo * (r0 * (r0 - 1) / 2) * E5_lo * (4 - r0) + c_lo * E6_lo * (2 * r0 - 2) -
        c_hi * r0 * E7_hi * (4 - 2 * r0) - c_hi * (r0 * (r0 - 1) / 2) * E8_hi * (6 - 2 * r0)) *
        (b - a))
      else min 0 (((2 - r0 - c_hi) * E1_hi * r0 + (2 - r0) * E2_lo * 2 -
        r0 * E3_hi * (2 - r0) + c_lo * r0 * E3_lo * (2 - r0) +
        c_lo * (r0 * (r0 - 1) / 2) * E5_lo * (4 - r0) + c_lo * E6_lo * (2 * r0 - 2) -
        c_hi * r0 * E7_hi * (4 - 2 * r0) - c_hi * (r0 * (r0 - 1) / 2) * E8_hi * (6 - 2 * r0)) *
        (b - a) +
        ((2 - r0 - c_hi) * E1_hi * (54 / 100) * r0 ^ 2 - (2 - r0) * E2_hi * 2 +
        r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 -
        c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 -
        c_hi * (r0 * (r0 - 1) / 2) * E5_hi * (1 / 2) * (4 - r0) ^ 2 +
        c_lo * E6_lo * (1 / 2) * (2 * r0 - 2) ^ 2 +
        c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 +
        c_lo * (r0 * (r0 - 1) / 2) * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2) * (b - a) ^ 2)) ≤
      (2 - r0 - (2 : ℝ) ^ (1 - r0)) * Real.exp (r0 * t) - (2 - r0) * Real.exp (-2 * t) - r0 +
        r0 * Real.exp (-(2 - r0) * t) - (2 : ℝ) ^ (1 - r0) * r0 * Real.exp ((r0 - 2) * t) -
        (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((r0 - 4) * t) +
        (2 : ℝ) ^ (1 - r0) * Real.exp ((2 * r0 - 2) * t) +
        (2 : ℝ) ^ (1 - r0) * r0 * Real.exp ((2 * r0 - 4) * t) +
        (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((2 * r0 - 6) * t) := by
    have hq := quad_chord_min (B := (2 - r0 - c_hi) * E1_hi * r0 + (2 - r0) * E2_lo * 2 -
      r0 * E3_hi * (2 - r0) + c_lo * r0 * E3_lo * (2 - r0) +
      c_lo * (r0 * (r0 - 1) / 2) * E5_lo * (4 - r0) + c_lo * E6_lo * (2 * r0 - 2) -
      c_hi * r0 * E7_hi * (4 - 2 * r0) - c_hi * (r0 * (r0 - 1) / 2) * E8_hi * (6 - 2 * r0))
      (C := (2 - r0 - c_hi) * E1_hi * (54 / 100) * r0 ^ 2 - (2 - r0) * E2_hi * 2 +
      r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 - c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 -
      c_hi * (r0 * (r0 - 1) / 2) * E5_hi * (1 / 2) * (4 - r0) ^ 2 +
      c_lo * E6_lo * (1 / 2) * (2 * r0 - 2) ^ 2 +
      c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 +
      c_lo * (r0 * (r0 - 1) / 2) * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2)
      hw_pos hτ0 hτw
    linarith only [hq, hd0]
  have hd1_neg_bd := lin_iv_abs_neg_bd hδ hdmax hτ0 hτw hd1.1 hd1.2
  dsimp only [midBoxMargin] at hpos
  linarith only [hred, hring, hd0_le, hd1_neg_bd, hrem, hpos]

private lemma rat_cast_min (x y : ℚ) : ((min x y : ℚ) : ℝ) = min (x : ℝ) (y : ℝ) :=
  Rat.cast_strictMono.monotone.map_min

private lemma rat_cast_max (x y : ℚ) : ((max x y : ℚ) : ℝ) = max (x : ℝ) (y : ℝ) :=
  Rat.cast_strictMono.monotone.map_max

private lemma rat_cast_abs (x : ℚ) : ((|x| : ℚ) : ℝ) = |(x : ℝ)| := by
  rw [abs_eq_max_neg, abs_eq_max_neg, rat_cast_max, Rat.cast_neg]

private lemma rat_cast_le_real {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) :=
  Rat.cast_strictMono.monotone h

private lemma rat_cast_lt_real {x y : ℚ} (h : x < y) : (x : ℝ) < (y : ℝ) :=
  Rat.cast_strictMono h

private lemma rat_cast_nonneg_iff (x : ℚ) : (0 : ℝ) ≤ (x : ℝ) ↔ 0 ≤ x := by
  simpa only [Rat.cast_zero] using (Rat.cast_strictMono (K := ℝ).le_iff_le (a := 0) (b := x))

private lemma midBoxMargin_rat_cast (r0 c_lo c_hi dmax a b
    E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
    E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo : ℚ) :
    midBoxMargin (r0 : ℝ) c_lo c_hi dmax a b E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
      E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo =
      ((midBoxMargin r0 c_lo c_hi dmax a b E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
        E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo :
        ℚ) : ℝ) := by
  dsimp only [midBoxMargin, midD1Lin, midBTerm]
  simp only [apply_ite (Rat.cast : ℚ → ℝ), rat_cast_min, rat_cast_max, rat_cast_abs,
    Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; apply h2; rw [← rat_cast_nonneg_iff]
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using h1
  · exfalso; apply h1; rw [← rat_cast_nonneg_iff] at h3
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using h3
  · rfl

/-- Rational box-certificate wrapper for `cfil_mid_box_cert`: verifies all polynomial box bounds
over `ℚ` while taking real-analytic bounds on $2^{1 - r_0}$ and the grid exponentials. -/
lemma cfil_mid_box_cert_q {r0 c_lo c_hi dmax a b : ℚ} {δ t : ℝ}
    {E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
     E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo : ℚ}
    (hq : 9 / 8 ≤ r0 ∧ r0 ≤ 15 / 8 ∧ 0 ≤ c_lo ∧ 2 - r0 - c_hi ≤ 0 ∧ 0 ≤ dmax ∧
      dmax ≤ 1 / 12 ∧ 1 / 2 ≤ a ∧ a < b ∧ b - a ≤ 1 / 12 ∧ b ≤ 3 / 2 ∧
      0 ≤ E1_lo ∧ 0 ≤ E2_lo ∧ 0 ≤ E3_lo ∧ 0 ≤ E5_lo ∧ 0 ≤ E6_lo ∧ 0 ≤ E7_lo ∧ 0 ≤ E8_lo ∧
      0 ≤ E3b_lo ∧ 0 ≤ E5b_lo ∧ 0 ≤ E6b_lo ∧ 0 ≤ E7b_lo ∧ 0 ≤ E8b_lo ∧
      0 ≤ midBoxMargin r0 c_lo c_hi dmax a b E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
        E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo)
    (hc_bd : (c_lo : ℝ) ≤ (2 : ℝ) ^ (1 - (r0 : ℝ)) ∧ (2 : ℝ) ^ (1 - (r0 : ℝ)) ≤ c_hi)
    (hδ : |δ| ≤ dmax) (hat : (a : ℝ) ≤ t) (htb : t ≤ b)
    (hE1 : (E1_lo : ℝ) ≤ Real.exp ((r0 : ℝ) * a) ∧ Real.exp ((r0 : ℝ) * a) ≤ E1_hi)
    (hE2 : (E2_lo : ℝ) ≤ Real.exp (-2 * (a : ℝ)) ∧ Real.exp (-2 * (a : ℝ)) ≤ E2_hi)
    (hE3 : (E3_lo : ℝ) ≤ Real.exp (-(2 - (r0 : ℝ)) * a) ∧ Real.exp (-(2 - (r0 : ℝ)) * a) ≤ E3_hi)
    (hE5 : (E5_lo : ℝ) ≤ Real.exp (((r0 : ℝ) - 4) * a) ∧ Real.exp (((r0 : ℝ) - 4) * a) ≤ E5_hi)
    (hE6 : (E6_lo : ℝ) ≤ Real.exp ((2 * (r0 : ℝ) - 2) * a) ∧
      Real.exp ((2 * (r0 : ℝ) - 2) * a) ≤ E6_hi)
    (hE7 : (E7_lo : ℝ) ≤ Real.exp ((2 * (r0 : ℝ) - 4) * a) ∧
      Real.exp ((2 * (r0 : ℝ) - 4) * a) ≤ E7_hi)
    (hE8 : (E8_lo : ℝ) ≤ Real.exp ((2 * (r0 : ℝ) - 6) * a) ∧
      Real.exp ((2 * (r0 : ℝ) - 6) * a) ≤ E8_hi)
    (hE1b : Real.exp ((r0 : ℝ) * b) ≤ E1b_hi)
    (hE3b : (E3b_lo : ℝ) ≤ Real.exp (-(2 - (r0 : ℝ)) * b))
    (hE5b : (E5b_lo : ℝ) ≤ Real.exp (((r0 : ℝ) - 4) * b))
    (hE6b : (E6b_lo : ℝ) ≤ Real.exp ((2 * (r0 : ℝ) - 2) * b))
    (hE7b : (E7b_lo : ℝ) ≤ Real.exp ((2 * (r0 : ℝ) - 4) * b))
    (hE8b : (E8b_lo : ℝ) ≤ Real.exp ((2 * (r0 : ℝ) - 6) * b)) :
    0 ≤ cfilHtilde ((r0 : ℝ) + δ) t := by
  obtain ⟨hr0_lo, hr0_hi, hc0, hc_neg, hdmax, hdmax12, ha12, hab, hw, hb32,
    hE10, hE20, hE30, hE50, hE60, hE70, hE80, hE3b0, hE5b0, hE6b0, hE7b0, hE8b0, hpos⟩ := hq
  refine cfil_mid_box_cert (by simpa using rat_cast_le_real hr0_lo)
    (by simpa using rat_cast_le_real hr0_hi) (by simpa using rat_cast_le_real hc0) hc_bd
    (by simpa using rat_cast_le_real hc_neg) hδ (by simpa using rat_cast_le_real hdmax)
    (by simpa using rat_cast_le_real hdmax12) (by simpa using rat_cast_le_real ha12)
    (rat_cast_lt_real hab) (by simpa using rat_cast_le_real hw) hat htb
    (by simpa using rat_cast_le_real hb32)
    ⟨by simpa using rat_cast_le_real hE10, by simpa using rat_cast_le_real hE20,
      by simpa using rat_cast_le_real hE30, by simpa using rat_cast_le_real hE50,
      by simpa using rat_cast_le_real hE60, by simpa using rat_cast_le_real hE70,
      by simpa using rat_cast_le_real hE80, by simpa using rat_cast_le_real hE3b0,
      by simpa using rat_cast_le_real hE5b0, by simpa using rat_cast_le_real hE6b0,
      by simpa using rat_cast_le_real hE7b0, by simpa using rat_cast_le_real hE8b0⟩
    hE1 hE2 hE3 hE5 hE6 hE7 hE8 hE1b hE3b hE5b hE6b hE7b hE8b ?_
  rw [midBoxMargin_rat_cast]
  simpa using rat_cast_le_real hpos

end Papers.arxiv_2510_11443

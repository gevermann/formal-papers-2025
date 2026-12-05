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

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLieb
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebLow
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebHigh
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebMidCore
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebMidCert

/-!
# Mid-Interval Positivity Estimates for the Carlen–Frank–Ivanisvili–Lieb Inequality

This module establishes the positivity of `cfilHtilde r t` on $t \in [1/2, 3/2]$ for all
$r \in (1, 2)$ by combining `CarlenFrankIvanisviliLiebLow`, `CarlenFrankIvanisviliLiebHigh`, and
the certified box decomposition in `CarlenFrankIvanisviliLiebMidCert`.

## Main declarations

* `Papers.arxiv_2510_11443.cfilHtilde_nonneg_of_Icc_mid`: nonnegativity of `cfilHtilde r t` on
  $t \in [1/2, 3/2]$ for all $r \in (1, 2)$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

private abbrev Iv := ℤ × ℤ

private def ivPt (n : ℤ) (d : ℕ) : Iv :=
  ((n * 1000000000) / (d : ℤ), (n * 1000000000 + (d : ℤ) - 1) / (d : ℤ))

private def ivAdd (x y : Iv) : Iv := (x.1 + y.1, x.2 + y.2)

private def ivSub (x y : Iv) : Iv := (x.1 - y.2, x.2 - y.1)

private def ivNeg (x : Iv) : Iv := (-x.2, -x.1)

private def ivMul (x y : Iv) : Iv :=
  let p1 := x.1 * y.1
  let p2 := x.1 * y.2
  let p3 := x.2 * y.1
  let p4 := x.2 * y.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (lo / 1000000000, (hi + 999999999) / 1000000000)

private def ivDiv (x : Iv) (k : ℕ) : Iv :=
  (x.1 / (k : ℤ), (x.2 + (k : ℤ) - 1) / (k : ℤ))

private def ivMin (x y : Iv) : Iv := (min x.1 y.1, min x.2 y.2)

private def ivMax (x y : Iv) : Iv := (max x.1 y.1, max x.2 y.2)

private def ivAbs (x : Iv) : Iv :=
  if 0 ≤ x.1 then x else if x.2 ≤ 0 then (-x.2, -x.1) else (0, max (-x.1) x.2)

private def pow6LoZ (num : ℤ) (den : ℕ) : ℕ → ℤ
  | 0 => 1000000
  | k + 1 => (num * pow6LoZ num den k) / (den : ℤ)

private def pow6HiZ (num : ℤ) (den : ℕ) : ℕ → ℤ
  | 0 => 1000000
  | k + 1 => (num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ)

private def midExp576Lo (n : ℤ) : ℤ :=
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

private def midExp576Hi (n : ℤ) : ℤ :=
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

private def ebIv (n : ℤ) : Iv := (midExp576Lo n * 1000, midExp576Hi n * 1000)

section IvOps
local infixl:65 " +i " => ivAdd
local infixl:65 " -i " => ivSub
local infixl:70 " *i " => ivMul
local infixl:70 " /i " => ivDiv

private def midBTermIv (u_lo u_hi v_lo v_hi E_lo E_hi ce : Iv) : (Iv × Iv) × (Iv × Iv) :=
  let uE_lo := ivMin (u_lo *i E_lo) (u_lo *i E_hi)
  let uE_hi := ivMax (u_hi *i E_lo) (u_hi *i E_hi)
  let l_lo := ce
  let l_hi := ce +i ivPt 9 200 *i (ce *i ce)
  let i1 := ivPt 1 1
  let e_min := ivMin i1 (i1 +i l_lo /i 12)
  let e_max := ivMax i1 (i1 +i l_hi /i 12)
  let vE_lo := ivMin (v_lo *i E_lo) (v_lo *i E_hi)
  let vE_hi := ivMax (v_hi *i E_lo) (v_hi *i E_hi)
  ((uE_lo,
      ivMin (ivMin (uE_lo *i l_lo) (uE_lo *i l_hi)) (ivMin (uE_hi *i l_lo) (uE_hi *i l_hi)) +i
        ivMin (ivMin (vE_lo *i e_min) (vE_lo *i e_max)) (ivMin (vE_hi *i e_min) (vE_hi *i e_max))),
    (uE_hi,
      ivMax (ivMax (uE_lo *i l_lo) (uE_lo *i l_hi)) (ivMax (uE_hi *i l_lo) (uE_hi *i l_hi)) +i
        ivMax (ivMax (vE_lo *i e_min) (vE_lo *i e_max)) (ivMax (vE_hi *i e_min) (vE_hi *i e_max))))

private def midD1LinIv
    (r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
     E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi : Iv) : (Iv × Iv) × (Iv × Iv) :=
  let i1 := ivPt 1 1
  let i2 := ivPt 2 1
  let i4 := ivPt 4 1
  let i6 := ivPt 6 1
  let z0 : Iv := (0, 0)
  let q0 := (r0 *i (r0 -i i1)) /i 2
  let q1 := r0 -i ivPt 1 2
  let aL_lo := a -i ivPt 69315 100000
  let aL_hi := a -i ivPt 69314 100000
  let caL := (ivMin (ivMin (c_lo *i aL_lo) (c_lo *i aL_hi)) (ivMin (c_hi *i aL_lo) (c_hi *i aL_hi)),
    ivMax (ivMax (c_lo *i aL_lo) (c_lo *i aL_hi)) (ivMax (c_hi *i aL_lo) (c_hi *i aL_hi)))
  let ctaL := (ivMin (ivMin (c_lo *i (i2 *i a -i ivPt 69315 100000))
      (c_lo *i (i2 *i a -i ivPt 69314 100000)))
      (ivMin (c_hi *i (i2 *i a -i ivPt 69315 100000))
        (c_hi *i (i2 *i a -i ivPt 69314 100000))),
    ivMax (ivMax (c_lo *i (i2 *i a -i ivPt 69315 100000))
      (c_lo *i (i2 *i a -i ivPt 69314 100000)))
      (ivMax (c_hi *i (i2 *i a -i ivPt 69315 100000))
        (c_hi *i (i2 *i a -i ivPt 69314 100000))))
  let t1 := midBTermIv (ivPt (-1) 1 +i (i2 -i r0) *i a -i caL.2)
    (ivPt (-1) 1 +i (i2 -i r0) *i a -i caL.1)
    (i2 -i r0 -i c_hi) (i2 -i r0 -i c_lo) E1_lo E1_hi r0
  let t2 := midBTermIv i1 i1 z0 z0 E2_lo E2_hi (ivPt (-2) 1)
  let t3 := midBTermIv (i1 +i r0 *i a) (i1 +i r0 *i a) r0 r0 E3_lo E3_hi (ivNeg (i2 -i r0))
  let t4 := midBTermIv (ivNeg caL.2 *i r0 -i c_hi) (ivNeg caL.1 *i r0 -i c_lo)
    (ivNeg c_hi *i r0) (ivNeg c_lo *i r0) E3_lo E3_hi (r0 -i i2)
  let t5 := midBTermIv (ivNeg caL.2 *i q0 -i c_hi *i q1) (ivNeg caL.1 *i q0 -i c_lo *i q1)
    (ivNeg c_hi *i q0) (ivNeg c_lo *i q0) E5_lo E5_hi (r0 -i i4)
  let t6 := midBTermIv ctaL.1 ctaL.2 (i2 *i c_lo) (i2 *i c_hi) E6_lo E6_hi (i2 *i r0 -i i2)
  let t7 := midBTermIv (ctaL.1 *i r0 +i c_lo) (ctaL.2 *i r0 +i c_hi)
    (i2 *i c_lo *i r0) (i2 *i c_hi *i r0) E7_lo E7_hi (i2 *i r0 -i i4)
  let t8 := midBTermIv (ctaL.1 *i q0 +i c_lo *i q1) (ctaL.2 *i q0 +i c_hi *i q1)
    (i2 *i c_lo *i q0) (i2 *i c_hi *i q0) E8_lo E8_hi (i2 *i r0 -i i6)
  ((ivPt (-1) 1 +i t1.1.1 +i t2.1.1 +i t3.1.1 +i t4.1.1 +i t5.1.1 +i t6.1.1 +i t7.1.1 +i t8.1.1,
    t1.1.2 +i t2.1.2 +i t3.1.2 +i t4.1.2 +i t5.1.2 +i t6.1.2 +i t7.1.2 +i t8.1.2),
   (ivPt (-1) 1 +i t1.2.1 +i t2.2.1 +i t3.2.1 +i t4.2.1 +i t5.2.1 +i t6.2.1 +i t7.2.1 +i t8.2.1,
    t1.2.2 +i t2.2.2 +i t3.2.2 +i t4.2.2 +i t5.2.2 +i t6.2.2 +i t7.2.2 +i t8.2.2))

private def midBoxMarginIv
    (r0 c_lo c_hi dmax a b
     E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
     E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo : Iv) : Iv :=
  let i1 := ivPt 1 1
  let i2 := ivPt 2 1
  let i4 := ivPt 4 1
  let i6 := ivPt 6 1
  let z0 : Iv := (0, 0)
  let q0 := (r0 *i (r0 -i i1)) /i 2
  let q1 := r0 -i ivPt 1 2
  let w := b -i a
  let A0 := ivNeg r0 +i (i2 -i r0 -i c_hi) *i E1_hi -i (i2 -i r0) *i E2_hi +i
    r0 *i E3_lo -i c_hi *i r0 *i E3_hi -i c_hi *i q0 *i E5_hi +i c_lo *i E6_lo +i
    c_lo *i r0 *i E7_lo +i c_lo *i q0 *i E8_lo
  let B0 := (i2 -i r0 -i c_hi) *i E1_hi *i r0 +i (i2 -i r0) *i E2_lo *i i2 -i
    r0 *i E3_hi *i (i2 -i r0) +i c_lo *i r0 *i E3_lo *i (i2 -i r0) +i
    c_lo *i q0 *i E5_lo *i (i4 -i r0) +i c_lo *i E6_lo *i (i2 *i r0 -i i2) -i
    c_hi *i r0 *i E7_hi *i (i4 -i i2 *i r0) -i c_hi *i q0 *i E8_hi *i (i6 -i i2 *i r0)
  let C0 := (i2 -i r0 -i c_hi) *i E1_hi *i ivPt 54 100 *i (r0 *i r0) -i
    (i2 -i r0) *i E2_hi *i i2 +i
    r0 *i E3_lo *i ivPt 44 100 *i ((i2 -i r0) *i (i2 -i r0)) -i
    c_hi *i r0 *i E3_hi *i ivPt 1 2 *i ((i2 -i r0) *i (i2 -i r0)) -i
    c_hi *i q0 *i E5_hi *i ivPt 1 2 *i ((i4 -i r0) *i (i4 -i r0)) +i
    c_lo *i E6_lo *i ivPt 1 2 *i ((i2 *i r0 -i i2) *i (i2 *i r0 -i i2)) +i
    c_lo *i r0 *i E7_lo *i ivPt 44 100 *i ((i4 -i i2 *i r0) *i (i4 -i i2 *i r0)) +i
    c_lo *i q0 *i E8_lo *i ivPt 44 100 *i ((i6 -i i2 *i r0) *i (i6 -i i2 *i r0))
  let br1 := ivMin z0 (B0 *i w)
  let br2 := ivMin z0 (B0 *i w +i C0 *i (w *i w))
  let cond := if 0 ≤ C0.1 then br1 else if C0.2 ≤ 0 then br2 else ivMin br1 br2
  let d0_min := A0 +i cond
  let bds := midD1LinIv r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
    E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
  let d1_min := bds.1.1 +i ivMin z0 (bds.1.2 *i w)
  let d1_max := bds.2.1 +i ivMax z0 (bds.2.2 *i w)
  let d1_abs := ivMax (ivNeg d1_min) d1_max
  let tl2_abs := ivMax (ivAbs (a -i ivPt 69315 100000)) (ivAbs (b -i ivPt 69314 100000))
  let d2_lo := ((i2 -i r0) *i ivPt 11 24 *i (a *i a) -i b) *i ivMax E1_hi E1b_hi +i
    (r0 *i ivPt 11 24 *i (a *i a) +i a) *i ivMin E3_lo E3b_lo -i
    c_hi *i ivPt 13 24 *i (tl2_abs *i tl2_abs) *i
      (ivMax E1_hi E1b_hi +i r0 *i E3_hi +i q0 *i E5_hi) -i
    c_hi *i ivMax z0 (b -i ivPt 69314 100000) *i (E3_hi +i q1 *i E5_hi) -i
    c_lo *i ivMin z0 (b -i ivPt 69314 100000) *i (E3b_lo +i q1 *i E5b_lo) -i
    (c_hi /i 2) *i E5_hi +i
    c_lo *i ivPt 11 24 *i
      ((i2 *i a -i ivPt 69315 100000) *i (i2 *i a -i ivPt 69315 100000)) *i
      (ivMin E6_lo E6b_lo +i r0 *i ivMin E7_lo E7b_lo +i q0 *i ivMin E8_lo E8b_lo) +i
    c_lo *i (i2 *i a -i ivPt 69315 100000) *i
      (ivMin E7_lo E7b_lo +i q1 *i ivMin E8_lo E8b_lo) +i
    (c_lo /i 2) *i ivMin E8_lo E8b_lo
  let d3_abs := ivPt 11 24 *i (b *i b) *i ivMax E1_hi E1b_hi +i
    ivPt 11 24 *i (b *i b) *i E3_hi +i
    c_hi *i ivPt 13 24 *i (tl2_abs *i tl2_abs) *i (E3_hi +i q1 *i E5_hi) +i
    (c_hi /i 2) *i tl2_abs *i E5_hi +i
    c_hi *i ivPt 11 24 *i
      ((i2 *i b -i ivPt 69314 100000) *i (i2 *i b -i ivPt 69314 100000)) *i
      (E7_hi +i q1 *i E8_hi) +i
    (c_hi /i 2) *i (i2 *i b -i ivPt 69314 100000) *i E8_hi
  let d4_abs := c_hi *i ivPt 13 24 *i (tl2_abs *i tl2_abs) *i (E5_hi /i 2) +i
    c_hi *i ivPt 11 24 *i
      ((i2 *i b -i ivPt 69314 100000) *i (i2 *i b -i ivPt 69314 100000)) *i
      (E8_hi /i 2)
  let rem := (dmax *i dmax) *i ivMin z0 d2_lo -i
    (dmax *i dmax *i dmax) *i d3_abs -i (dmax *i dmax *i dmax *i dmax) *i d4_abs
  d0_min -i dmax *i d1_abs +i rem

private def midBoxOk (m cn1 cd1 cn2 cd2 dm_n dm_d ai bi : ℕ) : Bool :=
  let m0 := (m : ℤ)
  let a0 := (ai : ℤ)
  let b0 := (bi : ℤ)
  let E1 := ebIv (m0 * a0)
  let E2 := ebIv (-48 * a0)
  let E3 := ebIv ((m0 - 48) * a0)
  let E5 := ebIv ((m0 - 96) * a0)
  let E6 := ebIv ((2 * m0 - 48) * a0)
  let E7 := ebIv ((2 * m0 - 96) * a0)
  let E8 := ebIv ((2 * m0 - 144) * a0)
  let E1b := ebIv (m0 * b0)
  let E3b := ebIv ((m0 - 48) * b0)
  let E5b := ebIv ((m0 - 96) * b0)
  let E6b := ebIv ((2 * m0 - 48) * b0)
  let E7b := ebIv ((2 * m0 - 96) * b0)
  let E8b := ebIv ((2 * m0 - 144) * b0)
  let margin := midBoxMarginIv (ivPt m0 24) (ivPt cn1 cd1) (ivPt cn2 cd2)
    (ivPt dm_n dm_d) (ivPt a0 24) (ivPt b0 24)
    E1 E1 E2 E2 E3 E3 E5 E5 E6 E6 E7 E7 E8 E8 E1b E3b E5b E6b E7b E8b
  decide (27 ≤ m ∧ m ≤ 45 ∧ 0 < cd1 ∧ 0 < cd2 ∧ (48 - m) * cd2 ≤ 24 * cn2 ∧
    0 < dm_d ∧ 12 * dm_n ≤ dm_d ∧ 12 ≤ ai ∧ ai < bi ∧ bi - ai ≤ 2 ∧ bi ≤ 36 ∧ 0 ≤ margin.1)

end IvOps

private def coversFrom (cur target : ℕ) : List (ℕ × ℕ) → Bool
  | [] => cur = target
  | (a, b) :: rest => (a == cur) && (cur < b) && coversFrom b target rest

private def centerOk (m cn1 cd1 cn2 cd2 dm_n dm_d : ℕ) (bs : List (ℕ × ℕ)) : Bool :=
  coversFrom 12 36 bs && bs.all (fun p ↦ midBoxOk m cn1 cd1 cn2 cd2 dm_n dm_d p.1 p.2)

noncomputable section

private def ivIn (x : ℝ) (I : Iv) : Prop :=
  (I.1 : ℝ) ≤ x * 1000000000 ∧ x * 1000000000 ≤ (I.2 : ℝ)

private lemma ivIn_nonneg {x : ℝ} {I : Iv} (hx : ivIn x I) (h0 : 0 ≤ I.1) : 0 ≤ x := by
  have h1 : (0 : ℝ) ≤ (I.1 : ℝ) := Int.cast_nonneg h0
  linarith only [hx.1, h1]

private lemma ivIn_zero : ivIn 0 (0, 0) := by simp [ivIn]

private lemma ivIn_pt {n : ℤ} {d : ℕ} (hd : 0 < d) : ivIn ((n : ℝ) / (d : ℝ)) (ivPt n d) := by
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

private lemma ivIn_rat {n : ℤ} {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x = (n : ℝ) / (d : ℝ)) :
    ivIn x (ivPt n d) := hx ▸ ivIn_pt hd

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

private lemma ivIn_min {x y : ℝ} {I J : Iv} (hx : ivIn x I) (hy : ivIn y J) :
    ivIn (min x y) (ivMin I J) := by
  dsimp only [ivIn, ivMin] at *; push_cast
  constructor
  · rcases min_choice x y with h | h <;> rw [h]
    · exact (min_le_left (I.1 : ℝ) _).trans hx.1
    · exact (min_le_right (I.1 : ℝ) _).trans hy.1
  · exact le_min (by linarith only [min_le_left x y, hx.2])
      (by linarith only [min_le_right x y, hy.2])

private lemma ivIn_max {x y : ℝ} {I J : Iv} (hx : ivIn x I) (hy : ivIn y J) :
    ivIn (max x y) (ivMax I J) := by
  dsimp only [ivIn, ivMax] at *; push_cast
  constructor
  · exact max_le (by linarith only [le_max_left x y, hx.1])
      (by linarith only [le_max_right x y, hy.1])
  · rcases max_choice x y with h | h <;> rw [h]
    · exact hx.2.trans (le_max_left (I.2 : ℝ) _)
    · exact hy.2.trans (le_max_right (I.2 : ℝ) _)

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

private lemma ivIn_div {x : ℝ} {I : Iv} {k : ℕ} (hk : 0 < k) (hx : ivIn x I) :
    ivIn (x / (k : ℝ)) (ivDiv I k) := by
  dsimp only [ivIn, ivDiv] at *
  have hk_z : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have heq : x / (k : ℝ) * 1000000000 = (x * 1000000000) / (k : ℝ) := by ring
  rw [heq]
  constructor
  · have h1 := Int.mul_ediv_add_emod I.1 (k : ℤ)
    have h2 := Int.emod_nonneg I.1 hk_z.ne'
    have hq : ((I.1 / (k : ℤ) : ℤ) : ℝ) * (k : ℝ) ≤ (I.1 : ℝ) := by
      exact_mod_cast (by linarith only [h1, h2] : (I.1 / (k : ℤ)) * (k : ℤ) ≤ I.1)
    exact (le_div_iff₀ hk_r).mpr (hq.trans hx.1)
  · have h1 := Int.mul_ediv_add_emod (I.2 + (k : ℤ) - 1) (k : ℤ)
    have h2 := Int.emod_lt_of_pos (I.2 + (k : ℤ) - 1) hk_z
    have hq : (I.2 : ℝ) ≤ (((I.2 + (k : ℤ) - 1) / (k : ℤ) : ℤ) : ℝ) * (k : ℝ) := by
      exact_mod_cast (by linarith only [h1, h2] :
        I.2 ≤ ((I.2 + (k : ℤ) - 1) / (k : ℤ)) * (k : ℤ))
    exact (div_le_iff₀ hk_r).mpr (hx.2.trans hq)

private lemma mulIv_r_bounds {x x_lo x_hi y y_lo y_hi : ℝ}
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
      (min ((I.2 : ℝ) * J.1) ((I.2 : ℝ) * J.2)) := by
    dsimp only [lo]; push_cast; rfl
  have hhi_cast : (hi : ℝ) = max (max ((I.1 : ℝ) * J.1) ((I.1 : ℝ) * J.2))
      (max ((I.2 : ℝ) * J.1) ((I.2 : ℝ) * J.2)) := by
    dsimp only [hi]; push_cast; rfl
  have hS_z : (0 : ℤ) < 1000000000 := by norm_num
  have hS_r : (0 : ℝ) < 1000000000 := by norm_num
  constructor
  · have h1 := Int.mul_ediv_add_emod lo 1000000000
    have h2 := Int.emod_nonneg lo hS_z.ne'
    have hq : ((lo / 1000000000 : ℤ) : ℝ) * 1000000000 ≤ (lo : ℝ) := by
      exact_mod_cast (by linarith only [h1, h2] : (lo / 1000000000) * 1000000000 ≤ lo)
    have hmul := hq.trans (hlo_cast ▸ hm.1)
    rw [heq] at hmul
    nlinarith only [hmul, hS_r]
  · have h1 := Int.mul_ediv_add_emod (hi + 999999999) 1000000000
    have h2 := Int.emod_lt_of_pos (hi + 999999999) hS_z
    have hq : (hi : ℝ) ≤ (((hi + 999999999) / 1000000000 : ℤ) : ℝ) * 1000000000 := by
      exact_mod_cast (by linarith only [h1, h2] :
        hi ≤ ((hi + 999999999) / 1000000000) * 1000000000)
    have hmul := (hhi_cast ▸ hm.2).trans hq
    rw [heq] at hmul
    nlinarith only [hmul, hS_r]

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
          div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000),
          le_div_iff₀ hden_r]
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
      have hnonneg_z : 0 ≤ (num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ) := by
        have hmul : 0 ≤ ((num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ)) * (den : ℤ) :=
          (mul_nonneg hnum h0).trans hdiv_z
        exact nonneg_of_mul_nonneg_left hmul hden_z
      refine ⟨hnonneg_z, ?_⟩
      dsimp only [pow6HiZ]
      have hq : (num : ℝ) * (pow6HiZ num den k : ℝ) ≤
          (((num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ) : ℤ) : ℝ) * (den : ℝ) := by
        exact_mod_cast hdiv_z
      have hdiv : ((num : ℝ) / (den : ℝ)) * ((pow6HiZ num den k : ℝ) / 1000000) ≤
          (((num * pow6HiZ num den k + (den : ℤ) - 1) / (den : ℤ) : ℤ) : ℝ) / 1000000 := by
        rw [show (num : ℝ) / (den : ℝ) * ((pow6HiZ num den k : ℝ) / 1000000) =
            ((num : ℝ) * (pow6HiZ num den k : ℝ) / (den : ℝ)) / 1000000 by ring,
          div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000),
          div_le_iff₀ hden_r]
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

private lemma exp_24_1_bounds :
    (521273 / 500000 ≤ Real.exp (1 / 24) ∧ Real.exp (1 / 24) ≤ 1042547 / 1000000) ∧
      (959189 / 1000000 ≤ Real.exp (-(1 / 24)) ∧
        Real.exp (-(1 / 24)) ≤ 959191 / 1000000) :=
  exp_24_bounds zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_576_1_bounds :
    (1001737 / 1000000 ≤ Real.exp (1 / 576) ∧ Real.exp (1 / 576) ≤ 500869 / 500000) ∧
      (199653 / 200000 ≤ Real.exp (-(1 / 576)) ∧
        Real.exp (-(1 / 576)) ≤ 998267 / 1000000) := by
  have h := exp_24_bounds (a := 1 / 24) (s_lo := 1001737 / 1000000) (s_hi := 500869 / 500000)
    (si_lo := 199653 / 200000) (si_hi := 998267 / 1000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [show (1 / 24 : ℝ) / 24 = 1 / 576 by norm_num] at h

private lemma nat_split_576 (k : ℕ) :
    576 * (k / 576) + 24 * ((k % 576) / 24) + k % 24 = k := by
  have hm : k % 576 % 24 = k % 24 := Nat.mod_mod_of_dvd k (by norm_num)
  have h1 := Nat.div_add_mod k 576
  have h2 := Nat.div_add_mod (k % 576) 24
  omega

private lemma z_div_e6_mul {a b : ℤ} (_hb : 0 ≤ b) :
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

private lemma midExp576_bounds (n : ℤ) :
    0 ≤ midExp576Lo n ∧
      (midExp576Lo n : ℝ) / 1000000 ≤ Real.exp ((n : ℝ) / 576) ∧
      Real.exp ((n : ℝ) / 576) ≤ (midExp576Hi n : ℝ) / 1000000 := by
  by_cases hn : 0 ≤ n
  · set k := n.toNat
    have hk : (n : ℝ) = (k : ℝ) := by
      have : n = (k : ℤ) := (Int.toNat_of_nonneg hn).symm
      exact_mod_cast this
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
    dsimp only [midExp576Lo, midExp576Hi]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    obtain ⟨h1_0, h1_le⟩ := pow6LoZ_bounds (num := 271828) (den := 100000) (by norm_num)
      (by norm_num) (k / 576)
    obtain ⟨h2_0, h2_le⟩ := pow6LoZ_bounds (num := 521273) (den := 500000) (by norm_num)
      (by norm_num) ((k % 576) / 24)
    obtain ⟨h3_0, h3_le⟩ := pow6LoZ_bounds (num := 1001737) (den := 1000000) (by norm_num)
      (by norm_num) (k % 24)
    set ab := (pow6LoZ 271828 100000 (k / 576) * pow6LoZ 521273 500000 ((k % 576) / 24)) / 1000000
    have hab_0 : 0 ≤ ab := Int.ediv_nonneg (mul_nonneg h1_0 h2_0) (by norm_num)
    refine ⟨Int.ediv_nonneg (mul_nonneg hab_0 h3_0) (by norm_num), ?_, ?_⟩
    · have ha : (ab : ℝ) / 1000000 ≤
          ((pow6LoZ 271828 100000 (k / 576) : ℝ) / 1000000) *
            ((pow6LoZ 521273 500000 ((k % 576) / 24) : ℝ) / 1000000) := z_div_e6_mul (by omega)
      have hb : ((ab * pow6LoZ 1001737 1000000 (k % 24) / 1000000 : ℤ) : ℝ) / 1000000 ≤
          ((ab : ℝ) / 1000000) * ((pow6LoZ 1001737 1000000 (k % 24) : ℝ) / 1000000) :=
        z_div_e6_mul (by omega)
      have hc : ((ab * pow6LoZ 1001737 1000000 (k % 24) / 1000000 : ℤ) : ℝ) / 1000000 ≤
          ((pow6LoZ 271828 100000 (k / 576) : ℝ) / 1000000) *
            ((pow6LoZ 521273 500000 ((k % 576) / 24) : ℝ) / 1000000) *
            ((pow6LoZ 1001737 1000000 (k % 24) : ℝ) / 1000000) :=
        hb.trans (mul_le_mul_of_nonneg_right ha (by positivity))
      have p1 : (pow6LoZ 271828 100000 (k / 576) : ℝ) / 1000000 ≤ (Real.exp 1) ^ (k / 576) :=
        h1_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h1.1]) _)
      have p2 : (pow6LoZ 521273 500000 ((k % 576) / 24) : ℝ) / 1000000 ≤
          (Real.exp (1 / 24)) ^ ((k % 576) / 24) :=
        h2_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h24.1]) _)
      have p3 : (pow6LoZ 1001737 1000000 (k % 24) : ℝ) / 1000000 ≤
          (Real.exp (1 / 576)) ^ (k % 24) :=
        h3_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h576.1]) _)
      rw [hexp]
      exact hc.trans (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity)) p3
        (by positivity) (by positivity))
    · obtain ⟨h1h_0, h1h_ge⟩ := pow6HiZ_bounds (num := 271829) (den := 100000) (by norm_num)
        (by norm_num) (k / 576)
      obtain ⟨h2h_0, h2h_ge⟩ := pow6HiZ_bounds (num := 1042547) (den := 1000000) (by norm_num)
        (by norm_num) ((k % 576) / 24)
      obtain ⟨h3h_0, h3h_ge⟩ := pow6HiZ_bounds (num := 500869) (den := 500000) (by norm_num)
        (by norm_num) (k % 24)
      set abh := (pow6HiZ 271829 100000 (k / 576) * pow6HiZ 1042547 1000000 ((k % 576) / 24) +
        999999) / 1000000
      have ha := z_ceil_e6_mul (a := pow6HiZ 271829 100000 (k / 576))
        (b := pow6HiZ 1042547 1000000 ((k % 576) / 24))
      have hb := z_ceil_e6_mul (a := abh) (b := pow6HiZ 500869 500000 (k % 24))
      have hc : ((pow6HiZ 271829 100000 (k / 576) : ℝ) / 1000000) *
            ((pow6HiZ 1042547 1000000 ((k % 576) / 24) : ℝ) / 1000000) *
            ((pow6HiZ 500869 500000 (k % 24) : ℝ) / 1000000) ≤
          (((abh * pow6HiZ 500869 500000 (k % 24) + 999999) / 1000000 : ℤ) : ℝ) / 1000000 :=
        (mul_le_mul_of_nonneg_right ha (by positivity)).trans hb
      have p1 : (Real.exp 1) ^ (k / 576) ≤ (pow6HiZ 271829 100000 (k / 576) : ℝ) / 1000000 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1.2]) _).trans h1h_ge
      have p2 : (Real.exp (1 / 24)) ^ ((k % 576) / 24) ≤
          (pow6HiZ 1042547 1000000 ((k % 576) / 24) : ℝ) / 1000000 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h24.2]) _).trans h2h_ge
      have p3 : (Real.exp (1 / 576)) ^ (k % 24) ≤
          (pow6HiZ 500869 500000 (k % 24) : ℝ) / 1000000 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h576.2]) _).trans h3h_ge
      rw [hexp]
      exact (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity)) p3 (by positivity)
        (by positivity)).trans hc
  · set k := (-n).toNat
    have hk : -(n : ℝ) = (k : ℝ) := by
      have : -n = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      exact_mod_cast this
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
    dsimp only [midExp576Lo, midExp576Hi]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    obtain ⟨h1_0, h1_le⟩ := pow6LoZ_bounds (num := 367878) (den := 1000000) (by norm_num)
      (by norm_num) (k / 576)
    obtain ⟨h2_0, h2_le⟩ := pow6LoZ_bounds (num := 959189) (den := 1000000) (by norm_num)
      (by norm_num) ((k % 576) / 24)
    obtain ⟨h3_0, h3_le⟩ := pow6LoZ_bounds (num := 199653) (den := 200000) (by norm_num)
      (by norm_num) (k % 24)
    set ab := (pow6LoZ 367878 1000000 (k / 576) * pow6LoZ 959189 1000000 ((k % 576) / 24)) / 1000000
    have hab_0 : 0 ≤ ab := Int.ediv_nonneg (mul_nonneg h1_0 h2_0) (by norm_num)
    refine ⟨Int.ediv_nonneg (mul_nonneg hab_0 h3_0) (by norm_num), ?_, ?_⟩
    · have ha := z_div_e6_mul (a := pow6LoZ 367878 1000000 (k / 576))
        (b := pow6LoZ 959189 1000000 ((k % 576) / 24)) h2_0
      have hb := z_div_e6_mul (a := ab) (b := pow6LoZ 199653 200000 (k % 24)) h3_0
      have hc : ((ab * pow6LoZ 199653 200000 (k % 24) / 1000000 : ℤ) : ℝ) / 1000000 ≤
          ((pow6LoZ 367878 1000000 (k / 576) : ℝ) / 1000000) *
            ((pow6LoZ 959189 1000000 ((k % 576) / 24) : ℝ) / 1000000) *
            ((pow6LoZ 199653 200000 (k % 24) : ℝ) / 1000000) :=
        hb.trans (mul_le_mul_of_nonneg_right ha (by positivity))
      have p1 : (pow6LoZ 367878 1000000 (k / 576) : ℝ) / 1000000 ≤ (Real.exp (-1)) ^ (k / 576) :=
        h1_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h1.1]) _)
      have p2 : (pow6LoZ 959189 1000000 ((k % 576) / 24) : ℝ) / 1000000 ≤
          (Real.exp (-(1 / 24))) ^ ((k % 576) / 24) :=
        h2_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h24.1]) _)
      have p3 : (pow6LoZ 199653 200000 (k % 24) : ℝ) / 1000000 ≤
          (Real.exp (-(1 / 576))) ^ (k % 24) :=
        h3_le.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h576.1]) _)
      rw [hexp]
      exact hc.trans (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity)) p3
        (by positivity) (by positivity))
    · obtain ⟨h1h_0, h1h_ge⟩ := pow6HiZ_bounds (num := 367881) (den := 1000000) (by norm_num)
        (by norm_num) (k / 576)
      obtain ⟨h2h_0, h2h_ge⟩ := pow6HiZ_bounds (num := 959191) (den := 1000000) (by norm_num)
        (by norm_num) ((k % 576) / 24)
      obtain ⟨h3h_0, h3h_ge⟩ := pow6HiZ_bounds (num := 998267) (den := 1000000) (by norm_num)
        (by norm_num) (k % 24)
      set abh := (pow6HiZ 367881 1000000 (k / 576) * pow6HiZ 959191 1000000 ((k % 576) / 24) +
        999999) / 1000000
      have ha := z_ceil_e6_mul (a := pow6HiZ 367881 1000000 (k / 576))
        (b := pow6HiZ 959191 1000000 ((k % 576) / 24))
      have hb := z_ceil_e6_mul (a := abh) (b := pow6HiZ 998267 1000000 (k % 24))
      have hc : ((pow6HiZ 367881 1000000 (k / 576) : ℝ) / 1000000) *
            ((pow6HiZ 959191 1000000 ((k % 576) / 24) : ℝ) / 1000000) *
            ((pow6HiZ 998267 1000000 (k % 24) : ℝ) / 1000000) ≤
          (((abh * pow6HiZ 998267 1000000 (k % 24) + 999999) / 1000000 : ℤ) : ℝ) / 1000000 :=
        (mul_le_mul_of_nonneg_right ha (by positivity)).trans hb
      have p1 : (Real.exp (-1)) ^ (k / 576) ≤ (pow6HiZ 367881 1000000 (k / 576) : ℝ) / 1000000 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1.2]) _).trans h1h_ge
      have p2 : (Real.exp (-(1 / 24))) ^ ((k % 576) / 24) ≤
          (pow6HiZ 959191 1000000 ((k % 576) / 24) : ℝ) / 1000000 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h24.2]) _).trans h2h_ge
      have p3 : (Real.exp (-(1 / 576))) ^ (k % 24) ≤
          (pow6HiZ 998267 1000000 (k % 24) : ℝ) / 1000000 :=
        (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h576.2]) _).trans h3h_ge
      rw [hexp]
      exact (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity)) p3 (by positivity)
        (by positivity)).trans hc

private lemma ivIn_eb_lo (n : ℤ) :
    ivIn ((midExp576Lo n : ℝ) / 1000000) (ebIv n) := by
  dsimp only [ivIn, ebIv]
  obtain ⟨_, h1, h2⟩ := midExp576_bounds n
  push_cast
  exact ⟨by ring_nf; exact le_rfl, by linarith only [h1, h2]⟩

private lemma ivIn_eb_hi (n : ℤ) :
    ivIn ((midExp576Hi n : ℝ) / 1000000) (ebIv n) := by
  dsimp only [ivIn, ebIv]
  obtain ⟨_, h1, h2⟩ := midExp576_bounds n
  push_cast
  exact ⟨by linarith only [h1, h2], by ring_nf; exact le_rfl⟩

private lemma ivIn_midBTerm {u_lo u_hi v_lo v_hi E_lo E_hi ce : ℝ}
    {Iu_lo Iu_hi Iv_lo Iv_hi IE_lo IE_hi Ice : Iv}
    (hu_lo : ivIn u_lo Iu_lo) (hu_hi : ivIn u_hi Iu_hi)
    (hv_lo : ivIn v_lo Iv_lo) (hv_hi : ivIn v_hi Iv_hi)
    (hE_lo : ivIn E_lo IE_lo) (hE_hi : ivIn E_hi IE_hi) (hce : ivIn ce Ice) :
    let rr := midBTerm u_lo u_hi v_lo v_hi E_lo E_hi ce
    let ii := midBTermIv Iu_lo Iu_hi Iv_lo Iv_hi IE_lo IE_hi Ice
    ivIn rr.1.1 ii.1.1 ∧ ivIn rr.1.2 ii.1.2 ∧ ivIn rr.2.1 ii.2.1 ∧ ivIn rr.2.2 ii.2.2 := by
  dsimp only [midBTermIv]
  rw [midBTerm_def]
  have huE_lo := ivIn_min (ivIn_mul hu_lo hE_lo) (ivIn_mul hu_lo hE_hi)
  have huE_hi := ivIn_max (ivIn_mul hu_hi hE_lo) (ivIn_mul hu_hi hE_hi)
  have hp9 := ivIn_rat (n := 9) (d := 200) (by norm_num) (x := (9 / 200 : ℝ)) (by push_cast; rfl)
  have hl_hi : ivIn (ce + (9 / 200) * ce ^ 2)
      (ivAdd Ice (ivMul (ivPt 9 200) (ivMul Ice Ice))) := by
    rw [sq]; exact ivIn_add hce (ivIn_mul hp9 (ivIn_mul hce hce))
  have hi1 : ivIn 1 (ivPt 1 1) := ivIn_rat (n := 1) (d := 1) (by norm_num) (by norm_num)
  have he_min := ivIn_min hi1 (ivIn_add hi1 (ivIn_div (k := 12) (by norm_num) hce))
  have he_max := ivIn_max hi1 (ivIn_add hi1 (ivIn_div (k := 12) (by norm_num) hl_hi))
  have hvE_lo := ivIn_min (ivIn_mul hv_lo hE_lo) (ivIn_mul hv_lo hE_hi)
  have hvE_hi := ivIn_max (ivIn_mul hv_hi hE_lo) (ivIn_mul hv_hi hE_hi)
  refine ⟨huE_lo, ivIn_add ?_ ?_, huE_hi, ivIn_add ?_ ?_⟩
  · exact ivIn_min (ivIn_min (ivIn_mul huE_lo hce) (ivIn_mul huE_lo hl_hi))
      (ivIn_min (ivIn_mul huE_hi hce) (ivIn_mul huE_hi hl_hi))
  · exact ivIn_min (ivIn_min (ivIn_mul hvE_lo he_min) (ivIn_mul hvE_lo he_max))
      (ivIn_min (ivIn_mul hvE_hi he_min) (ivIn_mul hvE_hi he_max))
  · exact ivIn_max (ivIn_max (ivIn_mul huE_lo hce) (ivIn_mul huE_lo hl_hi))
      (ivIn_max (ivIn_mul huE_hi hce) (ivIn_mul huE_hi hl_hi))
  · exact ivIn_max (ivIn_max (ivIn_mul hvE_lo he_min) (ivIn_mul hvE_lo he_max))
      (ivIn_max (ivIn_mul hvE_hi he_min) (ivIn_mul hvE_hi he_max))

private lemma ivIn_midD1Lin {r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
    E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi : ℝ}
    {Ir0 Ic_lo Ic_hi Ia IE1_lo IE1_hi IE2_lo IE2_hi IE3_lo IE3_hi
     IE5_lo IE5_hi IE6_lo IE6_hi IE7_lo IE7_hi IE8_lo IE8_hi : Iv}
    (hr0 : ivIn r0 Ir0) (hc_lo : ivIn c_lo Ic_lo) (hc_hi : ivIn c_hi Ic_hi) (ha : ivIn a Ia)
    (hE1_lo : ivIn E1_lo IE1_lo) (hE1_hi : ivIn E1_hi IE1_hi)
    (hE2_lo : ivIn E2_lo IE2_lo) (hE2_hi : ivIn E2_hi IE2_hi)
    (hE3_lo : ivIn E3_lo IE3_lo) (hE3_hi : ivIn E3_hi IE3_hi)
    (hE5_lo : ivIn E5_lo IE5_lo) (hE5_hi : ivIn E5_hi IE5_hi)
    (hE6_lo : ivIn E6_lo IE6_lo) (hE6_hi : ivIn E6_hi IE6_hi)
    (hE7_lo : ivIn E7_lo IE7_lo) (hE7_hi : ivIn E7_hi IE7_hi)
    (hE8_lo : ivIn E8_lo IE8_lo) (hE8_hi : ivIn E8_hi IE8_hi) :
    let rr := midD1Lin r0 c_lo c_hi a E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
      E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
    let ii := midD1LinIv Ir0 Ic_lo Ic_hi Ia IE1_lo IE1_hi IE2_lo IE2_hi IE3_lo IE3_hi
      IE5_lo IE5_hi IE6_lo IE6_hi IE7_lo IE7_hi IE8_lo IE8_hi
    ivIn rr.1.1 ii.1.1 ∧ ivIn rr.1.2 ii.1.2 ∧ ivIn rr.2.1 ii.2.1 ∧ ivIn rr.2.2 ii.2.2 := by
  dsimp only [midD1LinIv]
  rw [midD1Lin_def]
  have hi1 : ivIn 1 (ivPt 1 1) := ivIn_rat (n := 1) (d := 1) (by norm_num) (by norm_num)
  have hi2 : ivIn 2 (ivPt 2 1) := ivIn_rat (n := 2) (d := 1) (by norm_num) (by norm_num)
  have hi4 : ivIn 4 (ivPt 4 1) := ivIn_rat (n := 4) (d := 1) (by norm_num) (by norm_num)
  have hi6 : ivIn 6 (ivPt 6 1) := ivIn_rat (n := 6) (d := 1) (by norm_num) (by norm_num)
  have him1 : ivIn (-1) (ivPt (-1) 1) := ivIn_rat (n := -1) (d := 1) (by norm_num) (by norm_num)
  have him2 : ivIn (-2) (ivPt (-2) 1) := ivIn_rat (n := -2) (d := 1) (by norm_num) (by norm_num)
  have hp12 : ivIn (1 / 2 : ℝ) (ivPt 1 2) :=
    ivIn_rat (n := 1) (d := 2) (by norm_num) (by push_cast; rfl)
  have hp695 : ivIn (69315 / 100000 : ℝ) (ivPt 69315 100000) :=
    ivIn_rat (n := 69315) (d := 100000) (by norm_num) (by push_cast; rfl)
  have hp694 : ivIn (69314 / 100000 : ℝ) (ivPt 69314 100000) :=
    ivIn_rat (n := 69314) (d := 100000) (by norm_num) (by push_cast; rfl)
  have hq0 := ivIn_div (k := 2) (by norm_num) (ivIn_mul hr0 (ivIn_sub hr0 hi1))
  have hq1 := ivIn_sub hr0 hp12
  have haL_lo := ivIn_sub ha hp695
  have haL_hi := ivIn_sub ha hp694
  have hcaL1 := ivIn_min (ivIn_min (ivIn_mul hc_lo haL_lo) (ivIn_mul hc_lo haL_hi))
    (ivIn_min (ivIn_mul hc_hi haL_lo) (ivIn_mul hc_hi haL_hi))
  have hcaL2 := ivIn_max (ivIn_max (ivIn_mul hc_lo haL_lo) (ivIn_mul hc_lo haL_hi))
    (ivIn_max (ivIn_mul hc_hi haL_lo) (ivIn_mul hc_hi haL_hi))
  have htaL_lo := ivIn_sub (ivIn_mul hi2 ha) hp695
  have htaL_hi := ivIn_sub (ivIn_mul hi2 ha) hp694
  have hcta1 := ivIn_min (ivIn_min (ivIn_mul hc_lo htaL_lo) (ivIn_mul hc_lo htaL_hi))
    (ivIn_min (ivIn_mul hc_hi htaL_lo) (ivIn_mul hc_hi htaL_hi))
  have hcta2 := ivIn_max (ivIn_max (ivIn_mul hc_lo htaL_lo) (ivIn_mul hc_lo htaL_hi))
    (ivIn_max (ivIn_mul hc_hi htaL_lo) (ivIn_mul hc_hi htaL_hi))
  have ht1 := ivIn_midBTerm (ivIn_sub (ivIn_add him1 (ivIn_mul (ivIn_sub hi2 hr0) ha)) hcaL2)
    (ivIn_sub (ivIn_add him1 (ivIn_mul (ivIn_sub hi2 hr0) ha)) hcaL1)
    (ivIn_sub (ivIn_sub hi2 hr0) hc_hi) (ivIn_sub (ivIn_sub hi2 hr0) hc_lo)
    hE1_lo hE1_hi hr0
  have ht2 := ivIn_midBTerm hi1 hi1 ivIn_zero ivIn_zero hE2_lo hE2_hi him2
  have ht3 := ivIn_midBTerm (ivIn_add hi1 (ivIn_mul hr0 ha)) (ivIn_add hi1 (ivIn_mul hr0 ha))
    hr0 hr0 hE3_lo hE3_hi (ivIn_neg (ivIn_sub hi2 hr0))
  have ht4 := ivIn_midBTerm (ivIn_sub (ivIn_mul (ivIn_neg hcaL2) hr0) hc_hi)
    (ivIn_sub (ivIn_mul (ivIn_neg hcaL1) hr0) hc_lo)
    (ivIn_mul (ivIn_neg hc_hi) hr0) (ivIn_mul (ivIn_neg hc_lo) hr0)
    hE3_lo hE3_hi (ivIn_sub hr0 hi2)
  have ht5 := ivIn_midBTerm (ivIn_sub (ivIn_mul (ivIn_neg hcaL2) hq0) (ivIn_mul hc_hi hq1))
    (ivIn_sub (ivIn_mul (ivIn_neg hcaL1) hq0) (ivIn_mul hc_lo hq1))
    (ivIn_mul (ivIn_neg hc_hi) hq0) (ivIn_mul (ivIn_neg hc_lo) hq0)
    hE5_lo hE5_hi (ivIn_sub hr0 hi4)
  have ht6 := ivIn_midBTerm hcta1 hcta2 (ivIn_mul hi2 hc_lo) (ivIn_mul hi2 hc_hi)
    hE6_lo hE6_hi (ivIn_sub (ivIn_mul hi2 hr0) hi2)
  have ht7 := ivIn_midBTerm (ivIn_add (ivIn_mul hcta1 hr0) hc_lo)
    (ivIn_add (ivIn_mul hcta2 hr0) hc_hi)
    (ivIn_mul (ivIn_mul hi2 hc_lo) hr0) (ivIn_mul (ivIn_mul hi2 hc_hi) hr0)
    hE7_lo hE7_hi (ivIn_sub (ivIn_mul hi2 hr0) hi4)
  have ht8 := ivIn_midBTerm (ivIn_add (ivIn_mul hcta1 hq0) (ivIn_mul hc_lo hq1))
    (ivIn_add (ivIn_mul hcta2 hq0) (ivIn_mul hc_hi hq1))
    (ivIn_mul (ivIn_mul hi2 hc_lo) hq0) (ivIn_mul (ivIn_mul hi2 hc_hi) hq0)
    hE8_lo hE8_hi (ivIn_sub (ivIn_mul hi2 hr0) hi6)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add him1 ht1.1)
      ht2.1) ht3.1) ht4.1) ht5.1) ht6.1) ht7.1) ht8.1
  · exact ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add ht1.2.1 ht2.2.1)
      ht3.2.1) ht4.2.1) ht5.2.1) ht6.2.1) ht7.2.1) ht8.2.1
  · exact ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add him1
      ht1.2.2.1) ht2.2.2.1) ht3.2.2.1) ht4.2.2.1) ht5.2.2.1) ht6.2.2.1) ht7.2.2.1) ht8.2.2.1
  · exact ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add ht1.2.2.2
      ht2.2.2.2) ht3.2.2.2) ht4.2.2.2) ht5.2.2.2) ht6.2.2.2) ht7.2.2.2) ht8.2.2.2

private lemma ivIn_cond_quad {B C w : ℝ} {IB IC Iw : Iv}
    (hB : ivIn B IB) (hC : ivIn C IC) (hw : ivIn w Iw) :
    ivIn (if 0 ≤ C then min 0 (B * w) else min 0 (B * w + C * w ^ 2))
      (if 0 ≤ IC.1 then ivMin (0, 0) (ivMul IB Iw)
       else if IC.2 ≤ 0 then ivMin (0, 0) (ivAdd (ivMul IB Iw) (ivMul IC (ivMul Iw Iw)))
       else ivMin (ivMin (0, 0) (ivMul IB Iw))
         (ivMin (0, 0) (ivAdd (ivMul IB Iw) (ivMul IC (ivMul Iw Iw))))) := by
  have hw_sq : ivIn (w ^ 2) (ivMul Iw Iw) := by rw [sq]; exact ivIn_mul hw hw
  have hbr1 := ivIn_min ivIn_zero (ivIn_mul hB hw)
  have hbr2 := ivIn_min ivIn_zero (ivIn_add (ivIn_mul hB hw) (ivIn_mul hC hw_sq))
  by_cases hC0 : 0 ≤ C
  · rw [ite_eq_left hC0]
    by_cases h1 : 0 ≤ IC.1
    · rw [ite_eq_left h1]; exact hbr1
    · rw [ite_eq_right h1]
      by_cases h2 : IC.2 ≤ 0
      · rw [ite_eq_left h2]
        have hC_le : C ≤ (0 : ℝ) := by
          have : (IC.2 : ℝ) ≤ 0 := (Int.cast_nonpos).mpr h2
          linarith only [hC.2, this]
        have hCeq : C = 0 := le_antisymm hC_le hC0
        rwa [show B * w = B * w + C * w ^ 2 by rw [hCeq]; ring]
      · rw [ite_eq_right h2]
        have hle : min 0 (B * w) ≤ min 0 (B * w + C * w ^ 2) :=
          min_le_min_left 0 (by nlinarith only [hC0, sq_nonneg w])
        rw [← min_eq_left hle]
        exact ivIn_min hbr1 hbr2
  · rw [ite_eq_right hC0]
    by_cases h1 : 0 ≤ IC.1
    · exact absurd (ivIn_nonneg hC h1) hC0
    · rw [ite_eq_right h1]
      by_cases h2 : IC.2 ≤ 0
      · rw [ite_eq_left h2]; exact hbr2
      · rw [ite_eq_right h2]
        have hle : min 0 (B * w + C * w ^ 2) ≤ min 0 (B * w) :=
          min_le_min_left 0 (by nlinarith only [hC0, sq_nonneg w])
        rw [← min_eq_right hle]
        exact ivIn_min hbr1 hbr2

private lemma ivIn_midBoxMargin {r0 c_lo c_hi dmax a b
    E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi
    E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo : ℝ}
    {Ir0 Ic_lo Ic_hi Idmax Ia Ib
     IE1_lo IE1_hi IE2_lo IE2_hi IE3_lo IE3_hi IE5_lo IE5_hi IE6_lo IE6_hi IE7_lo IE7_hi
     IE8_lo IE8_hi IE1b_hi IE3b_lo IE5b_lo IE6b_lo IE7b_lo IE8b_lo : Iv}
    (hr0 : ivIn r0 Ir0) (hc_lo : ivIn c_lo Ic_lo) (hc_hi : ivIn c_hi Ic_hi)
    (hdmax : ivIn dmax Idmax) (ha : ivIn a Ia) (hb : ivIn b Ib)
    (hE1_lo : ivIn E1_lo IE1_lo) (hE1_hi : ivIn E1_hi IE1_hi)
    (hE2_lo : ivIn E2_lo IE2_lo) (hE2_hi : ivIn E2_hi IE2_hi)
    (hE3_lo : ivIn E3_lo IE3_lo) (hE3_hi : ivIn E3_hi IE3_hi)
    (hE5_lo : ivIn E5_lo IE5_lo) (hE5_hi : ivIn E5_hi IE5_hi)
    (hE6_lo : ivIn E6_lo IE6_lo) (hE6_hi : ivIn E6_hi IE6_hi)
    (hE7_lo : ivIn E7_lo IE7_lo) (hE7_hi : ivIn E7_hi IE7_hi)
    (hE8_lo : ivIn E8_lo IE8_lo) (hE8_hi : ivIn E8_hi IE8_hi)
    (hE1b_hi : ivIn E1b_hi IE1b_hi) (hE3b_lo : ivIn E3b_lo IE3b_lo)
    (hE5b_lo : ivIn E5b_lo IE5b_lo) (hE6b_lo : ivIn E6b_lo IE6b_lo)
    (hE7b_lo : ivIn E7b_lo IE7b_lo) (hE8b_lo : ivIn E8b_lo IE8b_lo) :
    ivIn (midBoxMargin r0 c_lo c_hi dmax a b E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
      E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi E1b_hi E3b_lo E5b_lo E6b_lo E7b_lo E8b_lo)
      (midBoxMarginIv Ir0 Ic_lo Ic_hi Idmax Ia Ib IE1_lo IE1_hi IE2_lo IE2_hi IE3_lo IE3_hi
        IE5_lo IE5_hi IE6_lo IE6_hi IE7_lo IE7_hi IE8_lo IE8_hi IE1b_hi IE3b_lo IE5b_lo IE6b_lo
        IE7b_lo IE8b_lo) := by
  dsimp only [midBoxMarginIv]
  rw [midBoxMargin_def]
  have hi1 : ivIn 1 (ivPt 1 1) := ivIn_rat (n := 1) (d := 1) (by norm_num) (by norm_num)
  have hi2 : ivIn 2 (ivPt 2 1) := ivIn_rat (n := 2) (d := 1) (by norm_num) (by norm_num)
  have hi4 : ivIn 4 (ivPt 4 1) := ivIn_rat (n := 4) (d := 1) (by norm_num) (by norm_num)
  have hi6 : ivIn 6 (ivPt 6 1) := ivIn_rat (n := 6) (d := 1) (by norm_num) (by norm_num)
  have hp54 : ivIn (54 / 100 : ℝ) (ivPt 54 100) :=
    ivIn_rat (n := 54) (d := 100) (by norm_num) (by push_cast; rfl)
  have hp44 : ivIn (44 / 100 : ℝ) (ivPt 44 100) :=
    ivIn_rat (n := 44) (d := 100) (by norm_num) (by push_cast; rfl)
  have hp12 : ivIn (1 / 2 : ℝ) (ivPt 1 2) :=
    ivIn_rat (n := 1) (d := 2) (by norm_num) (by push_cast; rfl)
  have hp11 : ivIn (11 / 24 : ℝ) (ivPt 11 24) :=
    ivIn_rat (n := 11) (d := 24) (by norm_num) (by push_cast; rfl)
  have hp13 : ivIn (13 / 24 : ℝ) (ivPt 13 24) :=
    ivIn_rat (n := 13) (d := 24) (by norm_num) (by push_cast; rfl)
  have hp695 : ivIn (69315 / 100000 : ℝ) (ivPt 69315 100000) :=
    ivIn_rat (n := 69315) (d := 100000) (by norm_num) (by push_cast; rfl)
  have hp694 : ivIn (69314 / 100000 : ℝ) (ivPt 69314 100000) :=
    ivIn_rat (n := 69314) (d := 100000) (by norm_num) (by push_cast; rfl)
  have hq0 := ivIn_div (k := 2) (by norm_num) (ivIn_mul hr0 (ivIn_sub hr0 hi1))
  have hq1 := ivIn_sub hr0 hp12
  have hw := ivIn_sub hb ha
  have hA0 := ivIn_add (ivIn_add (ivIn_add (ivIn_sub (ivIn_sub (ivIn_add (ivIn_sub (ivIn_add
    (ivIn_neg hr0) (ivIn_mul (ivIn_sub (ivIn_sub hi2 hr0) hc_hi) hE1_hi))
    (ivIn_mul (ivIn_sub hi2 hr0) hE2_hi)) (ivIn_mul hr0 hE3_lo))
    (ivIn_mul (ivIn_mul hc_hi hr0) hE3_hi)) (ivIn_mul (ivIn_mul hc_hi hq0) hE5_hi))
    (ivIn_mul hc_lo hE6_lo)) (ivIn_mul (ivIn_mul hc_lo hr0) hE7_lo))
    (ivIn_mul (ivIn_mul hc_lo hq0) hE8_lo)
  have hB0 := ivIn_sub (ivIn_sub (ivIn_add (ivIn_add (ivIn_add (ivIn_sub (ivIn_add
    (ivIn_mul (ivIn_mul (ivIn_sub (ivIn_sub hi2 hr0) hc_hi) hE1_hi) hr0)
    (ivIn_mul (ivIn_mul (ivIn_sub hi2 hr0) hE2_lo) hi2))
    (ivIn_mul (ivIn_mul hr0 hE3_hi) (ivIn_sub hi2 hr0)))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_lo hr0) hE3_lo) (ivIn_sub hi2 hr0)))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_lo hq0) hE5_lo) (ivIn_sub hi4 hr0)))
    (ivIn_mul (ivIn_mul hc_lo hE6_lo) (ivIn_sub (ivIn_mul hi2 hr0) hi2)))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hr0) hE7_hi) (ivIn_sub hi4 (ivIn_mul hi2 hr0))))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hq0) hE8_hi) (ivIn_sub hi6 (ivIn_mul hi2 hr0)))
  have hr0_sq : ivIn (r0 ^ 2) (ivMul Ir0 Ir0) := by rw [sq]; exact ivIn_mul hr0 hr0
  have h2r_sq : ivIn ((2 - r0) ^ 2) (ivMul (ivSub (ivPt 2 1) Ir0) (ivSub (ivPt 2 1) Ir0)) := by
    rw [sq]; exact ivIn_mul (ivIn_sub hi2 hr0) (ivIn_sub hi2 hr0)
  have h4r_sq : ivIn ((4 - r0) ^ 2) (ivMul (ivSub (ivPt 4 1) Ir0) (ivSub (ivPt 4 1) Ir0)) := by
    rw [sq]; exact ivIn_mul (ivIn_sub hi4 hr0) (ivIn_sub hi4 hr0)
  have h2r2_sq : ivIn ((2 * r0 - 2) ^ 2)
      (ivMul (ivSub (ivMul (ivPt 2 1) Ir0) (ivPt 2 1))
        (ivSub (ivMul (ivPt 2 1) Ir0) (ivPt 2 1))) := by
    rw [sq]; exact ivIn_mul (ivIn_sub (ivIn_mul hi2 hr0) hi2) (ivIn_sub (ivIn_mul hi2 hr0) hi2)
  have h42r_sq : ivIn ((4 - 2 * r0) ^ 2)
      (ivMul (ivSub (ivPt 4 1) (ivMul (ivPt 2 1) Ir0))
        (ivSub (ivPt 4 1) (ivMul (ivPt 2 1) Ir0))) := by
    rw [sq]; exact ivIn_mul (ivIn_sub hi4 (ivIn_mul hi2 hr0)) (ivIn_sub hi4 (ivIn_mul hi2 hr0))
  have h62r_sq : ivIn ((6 - 2 * r0) ^ 2)
      (ivMul (ivSub (ivPt 6 1) (ivMul (ivPt 2 1) Ir0))
        (ivSub (ivPt 6 1) (ivMul (ivPt 2 1) Ir0))) := by
    rw [sq]; exact ivIn_mul (ivIn_sub hi6 (ivIn_mul hi2 hr0)) (ivIn_sub hi6 (ivIn_mul hi2 hr0))
  have hC0 := ivIn_add (ivIn_add (ivIn_add (ivIn_sub (ivIn_sub (ivIn_add (ivIn_sub
    (ivIn_mul (ivIn_mul (ivIn_mul (ivIn_sub (ivIn_sub hi2 hr0) hc_hi) hE1_hi) hp54) hr0_sq)
    (ivIn_mul (ivIn_mul (ivIn_sub hi2 hr0) hE2_hi) hi2))
    (ivIn_mul (ivIn_mul (ivIn_mul hr0 hE3_lo) hp44) h2r_sq))
    (ivIn_mul (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hr0) hE3_hi) hp12) h2r_sq))
    (ivIn_mul (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hq0) hE5_hi) hp12) h4r_sq))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_lo hE6_lo) hp12) h2r2_sq))
    (ivIn_mul (ivIn_mul (ivIn_mul (ivIn_mul hc_lo hr0) hE7_lo) hp44) h42r_sq))
    (ivIn_mul (ivIn_mul (ivIn_mul (ivIn_mul hc_lo hq0) hE8_lo) hp44) h62r_sq)
  have hcond := ivIn_cond_quad hB0 hC0 hw
  have hd0_min := ivIn_add hA0 hcond
  have hbds := ivIn_midD1Lin hr0 hc_lo hc_hi ha hE1_lo hE1_hi hE2_lo hE2_hi hE3_lo hE3_hi
    hE5_lo hE5_hi hE6_lo hE6_hi hE7_lo hE7_hi hE8_lo hE8_hi
  have hd1_min := ivIn_add hbds.1 (ivIn_min ivIn_zero (ivIn_mul hbds.2.1 hw))
  have hd1_max := ivIn_add hbds.2.2.1 (ivIn_max ivIn_zero (ivIn_mul hbds.2.2.2 hw))
  have hd1_abs := ivIn_max (ivIn_neg hd1_min) hd1_max
  have htl2 := ivIn_max (ivIn_abs (ivIn_sub ha hp695)) (ivIn_abs (ivIn_sub hb hp694))
  have htl2_sq := ivIn_mul htl2 htl2
  rw [← sq] at htl2_sq
  have ha_sq : ivIn (a ^ 2) (ivMul Ia Ia) := by rw [sq]; exact ivIn_mul ha ha
  have hb_sq : ivIn (b ^ 2) (ivMul Ib Ib) := by rw [sq]; exact ivIn_mul hb hb
  have h2a_sq := ivIn_mul (ivIn_sub (ivIn_mul hi2 ha) hp695) (ivIn_sub (ivIn_mul hi2 ha) hp695)
  rw [← sq] at h2a_sq
  have h2b_sq := ivIn_mul (ivIn_sub (ivIn_mul hi2 hb) hp694) (ivIn_sub (ivIn_mul hi2 hb) hp694)
  rw [← sq] at h2b_sq
  have hd2_lo := ivIn_add (ivIn_add (ivIn_add (ivIn_sub (ivIn_sub (ivIn_sub (ivIn_sub (ivIn_add
    (ivIn_mul (ivIn_sub (ivIn_mul (ivIn_mul (ivIn_sub hi2 hr0) hp11) ha_sq) hb)
      (ivIn_max hE1_hi hE1b_hi))
    (ivIn_mul (ivIn_add (ivIn_mul (ivIn_mul hr0 hp11) ha_sq) ha) (ivIn_min hE3_lo hE3b_lo)))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hp13) htl2_sq)
      (ivIn_add (ivIn_add (ivIn_max hE1_hi hE1b_hi) (ivIn_mul hr0 hE3_hi)) (ivIn_mul hq0 hE5_hi))))
    (ivIn_mul (ivIn_mul hc_hi (ivIn_max ivIn_zero (ivIn_sub hb hp694)))
      (ivIn_add hE3_hi (ivIn_mul hq1 hE5_hi))))
    (ivIn_mul (ivIn_mul hc_lo (ivIn_min ivIn_zero (ivIn_sub hb hp694)))
      (ivIn_add hE3b_lo (ivIn_mul hq1 hE5b_lo))))
    (ivIn_mul (ivIn_div (k := 2) (by norm_num) hc_hi) hE5_hi))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_lo hp11) h2a_sq)
      (ivIn_add (ivIn_add (ivIn_min hE6_lo hE6b_lo) (ivIn_mul hr0 (ivIn_min hE7_lo hE7b_lo)))
        (ivIn_mul hq0 (ivIn_min hE8_lo hE8b_lo)))))
    (ivIn_mul (ivIn_mul hc_lo (ivIn_sub (ivIn_mul hi2 ha) hp695))
      (ivIn_add (ivIn_min hE7_lo hE7b_lo) (ivIn_mul hq1 (ivIn_min hE8_lo hE8b_lo)))))
    (ivIn_mul (ivIn_div (k := 2) (by norm_num) hc_lo) (ivIn_min hE8_lo hE8b_lo))
  have hd3_abs := ivIn_add (ivIn_add (ivIn_add (ivIn_add (ivIn_add
    (ivIn_mul (ivIn_mul hp11 hb_sq) (ivIn_max hE1_hi hE1b_hi))
    (ivIn_mul (ivIn_mul hp11 hb_sq) hE3_hi))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hp13) htl2_sq) (ivIn_add hE3_hi (ivIn_mul hq1 hE5_hi))))
    (ivIn_mul (ivIn_mul (ivIn_div (k := 2) (by norm_num) hc_hi) htl2) hE5_hi))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hp11) h2b_sq) (ivIn_add hE7_hi (ivIn_mul hq1 hE8_hi))))
    (ivIn_mul (ivIn_mul (ivIn_div (k := 2) (by norm_num) hc_hi)
      (ivIn_sub (ivIn_mul hi2 hb) hp694)) hE8_hi)
  have hd4_abs := ivIn_add
    (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hp13) htl2_sq) (ivIn_div (k := 2) (by norm_num) hE5_hi))
    (ivIn_mul (ivIn_mul (ivIn_mul hc_hi hp11) h2b_sq) (ivIn_div (k := 2) (by norm_num) hE8_hi))
  have hd2 : ivIn (dmax ^ 2) (ivMul Idmax Idmax) := by rw [sq]; exact ivIn_mul hdmax hdmax
  have hd3 : ivIn (dmax ^ 3) (ivMul (ivMul Idmax Idmax) Idmax) := by
    rw [show dmax ^ 3 = dmax ^ 2 * dmax by ring]; exact ivIn_mul hd2 hdmax
  have hd4 : ivIn (dmax ^ 4) (ivMul (ivMul (ivMul Idmax Idmax) Idmax) Idmax) := by
    rw [show dmax ^ 4 = dmax ^ 3 * dmax by ring]; exact ivIn_mul hd3 hdmax
  have hrem := ivIn_sub (ivIn_sub (ivIn_mul hd2 (ivIn_min ivIn_zero hd2_lo)) (ivIn_mul hd3 hd3_abs))
    (ivIn_mul hd4 hd4_abs)
  exact ivIn_add (ivIn_sub hd0_min (ivIn_mul hdmax hd1_abs)) hrem

private lemma mid_box_of_check {m cn1 cd1 cn2 cd2 dm_n dm_d ai bi : ℕ} {δ t : ℝ}
    (hchk : midBoxOk m cn1 cd1 cn2 cd2 dm_n dm_d ai bi = true)
    (hc_bd : (cn1 : ℝ) / (cd1 : ℝ) ≤ (2 : ℝ) ^ (1 - (m : ℝ) / 24) ∧
      (2 : ℝ) ^ (1 - (m : ℝ) / 24) ≤ (cn2 : ℝ) / (cd2 : ℝ))
    (hδ : |δ| ≤ (dm_n : ℝ) / (dm_d : ℝ)) (hat : (ai : ℝ) / 24 ≤ t) (htb : t ≤ (bi : ℝ) / 24) :
    0 ≤ cfilHtilde ((m : ℝ) / 24 + δ) t := by
  dsimp only [midBoxOk] at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hm_lo, hm_hi, hcd1, hcd2, hc_neg, hdm_d, hdm12, hai12, hab, hbw, hbi36, hmarg⟩
  have hmargin_in := ivIn_midBoxMargin
    (ivIn_pt (n := (m : ℤ)) (d := 24) (by norm_num))
    (ivIn_pt (n := (cn1 : ℤ)) (d := cd1) hcd1)
    (ivIn_pt (n := (cn2 : ℤ)) (d := cd2) hcd2)
    (ivIn_pt (n := (dm_n : ℤ)) (d := dm_d) hdm_d)
    (ivIn_pt (n := (ai : ℤ)) (d := 24) (by norm_num))
    (ivIn_pt (n := (bi : ℤ)) (d := 24) (by norm_num))
    (ivIn_eb_lo ((m : ℤ) * ai)) (ivIn_eb_hi ((m : ℤ) * ai))
    (ivIn_eb_lo (-48 * ai)) (ivIn_eb_hi (-48 * ai))
    (ivIn_eb_lo (((m : ℤ) - 48) * ai)) (ivIn_eb_hi (((m : ℤ) - 48) * ai))
    (ivIn_eb_lo (((m : ℤ) - 96) * ai)) (ivIn_eb_hi (((m : ℤ) - 96) * ai))
    (ivIn_eb_lo ((2 * (m : ℤ) - 48) * ai)) (ivIn_eb_hi ((2 * (m : ℤ) - 48) * ai))
    (ivIn_eb_lo ((2 * (m : ℤ) - 96) * ai)) (ivIn_eb_hi ((2 * (m : ℤ) - 96) * ai))
    (ivIn_eb_lo ((2 * (m : ℤ) - 144) * ai)) (ivIn_eb_hi ((2 * (m : ℤ) - 144) * ai))
    (ivIn_eb_hi ((m : ℤ) * bi)) (ivIn_eb_lo (((m : ℤ) - 48) * bi))
    (ivIn_eb_lo (((m : ℤ) - 96) * bi)) (ivIn_eb_lo ((2 * (m : ℤ) - 48) * bi))
    (ivIn_eb_lo ((2 * (m : ℤ) - 96) * bi)) (ivIn_eb_lo ((2 * (m : ℤ) - 144) * bi))
  have hmargin_nn := ivIn_nonneg hmargin_in hmarg
  push_cast at hmargin_nn
  have hE1 : (midExp576Lo ((m : ℤ) * ai) : ℝ) / 1000000 ≤
      Real.exp (((m : ℝ) / 24) * ((ai : ℝ) / 24)) ∧
      Real.exp (((m : ℝ) / 24) * ((ai : ℝ) / 24)) ≤
        (midExp576Hi ((m : ℤ) * ai) : ℝ) / 1000000 := by
    have heq : ((m : ℝ) / 24) * ((ai : ℝ) / 24) = (((m : ℤ) * ai : ℤ) : ℝ) / 576 := by
      push_cast; ring
    rw [heq]; exact ⟨(midExp576_bounds _).2.1, (midExp576_bounds _).2.2⟩
  have hE2 : (midExp576Lo (-48 * ai) : ℝ) / 1000000 ≤ Real.exp (-2 * ((ai : ℝ) / 24)) ∧
      Real.exp (-2 * ((ai : ℝ) / 24)) ≤ (midExp576Hi (-48 * ai) : ℝ) / 1000000 := by
    have heq : -2 * ((ai : ℝ) / 24) = (((-48 * (ai : ℤ) : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact ⟨(midExp576_bounds _).2.1, (midExp576_bounds _).2.2⟩
  have hE3 : (midExp576Lo (((m : ℤ) - 48) * ai) : ℝ) / 1000000 ≤
      Real.exp (-(2 - (m : ℝ) / 24) * ((ai : ℝ) / 24)) ∧
      Real.exp (-(2 - (m : ℝ) / 24) * ((ai : ℝ) / 24)) ≤
        (midExp576Hi (((m : ℤ) - 48) * ai) : ℝ) / 1000000 := by
    have heq : -(2 - (m : ℝ) / 24) * ((ai : ℝ) / 24) =
        (((((m : ℤ) - 48) * ai : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact ⟨(midExp576_bounds _).2.1, (midExp576_bounds _).2.2⟩
  have hE5 : (midExp576Lo (((m : ℤ) - 96) * ai) : ℝ) / 1000000 ≤
      Real.exp (((m : ℝ) / 24 - 4) * ((ai : ℝ) / 24)) ∧
      Real.exp (((m : ℝ) / 24 - 4) * ((ai : ℝ) / 24)) ≤
        (midExp576Hi (((m : ℤ) - 96) * ai) : ℝ) / 1000000 := by
    have heq : ((m : ℝ) / 24 - 4) * ((ai : ℝ) / 24) =
        (((((m : ℤ) - 96) * ai : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact ⟨(midExp576_bounds _).2.1, (midExp576_bounds _).2.2⟩
  have hE6 : (midExp576Lo ((2 * (m : ℤ) - 48) * ai) : ℝ) / 1000000 ≤
      Real.exp ((2 * ((m : ℝ) / 24) - 2) * ((ai : ℝ) / 24)) ∧
      Real.exp ((2 * ((m : ℝ) / 24) - 2) * ((ai : ℝ) / 24)) ≤
        (midExp576Hi ((2 * (m : ℤ) - 48) * ai) : ℝ) / 1000000 := by
    have heq : (2 * ((m : ℝ) / 24) - 2) * ((ai : ℝ) / 24) =
        ((((2 * (m : ℤ) - 48) * ai : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact ⟨(midExp576_bounds _).2.1, (midExp576_bounds _).2.2⟩
  have hE7 : (midExp576Lo ((2 * (m : ℤ) - 96) * ai) : ℝ) / 1000000 ≤
      Real.exp ((2 * ((m : ℝ) / 24) - 4) * ((ai : ℝ) / 24)) ∧
      Real.exp ((2 * ((m : ℝ) / 24) - 4) * ((ai : ℝ) / 24)) ≤
        (midExp576Hi ((2 * (m : ℤ) - 96) * ai) : ℝ) / 1000000 := by
    have heq : (2 * ((m : ℝ) / 24) - 4) * ((ai : ℝ) / 24) =
        ((((2 * (m : ℤ) - 96) * ai : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact ⟨(midExp576_bounds _).2.1, (midExp576_bounds _).2.2⟩
  have hE8 : (midExp576Lo ((2 * (m : ℤ) - 144) * ai) : ℝ) / 1000000 ≤
      Real.exp ((2 * ((m : ℝ) / 24) - 6) * ((ai : ℝ) / 24)) ∧
      Real.exp ((2 * ((m : ℝ) / 24) - 6) * ((ai : ℝ) / 24)) ≤
        (midExp576Hi ((2 * (m : ℤ) - 144) * ai) : ℝ) / 1000000 := by
    have heq : (2 * ((m : ℝ) / 24) - 6) * ((ai : ℝ) / 24) =
        ((((2 * (m : ℤ) - 144) * ai : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact ⟨(midExp576_bounds _).2.1, (midExp576_bounds _).2.2⟩
  have hE1b : Real.exp (((m : ℝ) / 24) * ((bi : ℝ) / 24)) ≤
      (midExp576Hi ((m : ℤ) * bi) : ℝ) / 1000000 := by
    have heq : ((m : ℝ) / 24) * ((bi : ℝ) / 24) = (((m : ℤ) * bi : ℤ) : ℝ) / 576 := by
      push_cast; ring
    rw [heq]; exact (midExp576_bounds _).2.2
  have hE3b : (midExp576Lo (((m : ℤ) - 48) * bi) : ℝ) / 1000000 ≤
      Real.exp (-(2 - (m : ℝ) / 24) * ((bi : ℝ) / 24)) := by
    have heq : -(2 - (m : ℝ) / 24) * ((bi : ℝ) / 24) =
        (((((m : ℤ) - 48) * bi : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact (midExp576_bounds _).2.1
  have hE5b : (midExp576Lo (((m : ℤ) - 96) * bi) : ℝ) / 1000000 ≤
      Real.exp (((m : ℝ) / 24 - 4) * ((bi : ℝ) / 24)) := by
    have heq : ((m : ℝ) / 24 - 4) * ((bi : ℝ) / 24) =
        (((((m : ℤ) - 96) * bi : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact (midExp576_bounds _).2.1
  have hE6b : (midExp576Lo ((2 * (m : ℤ) - 48) * bi) : ℝ) / 1000000 ≤
      Real.exp ((2 * ((m : ℝ) / 24) - 2) * ((bi : ℝ) / 24)) := by
    have heq : (2 * ((m : ℝ) / 24) - 2) * ((bi : ℝ) / 24) =
        ((((2 * (m : ℤ) - 48) * bi : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact (midExp576_bounds _).2.1
  have hE7b : (midExp576Lo ((2 * (m : ℤ) - 96) * bi) : ℝ) / 1000000 ≤
      Real.exp ((2 * ((m : ℝ) / 24) - 4) * ((bi : ℝ) / 24)) := by
    have heq : (2 * ((m : ℝ) / 24) - 4) * ((bi : ℝ) / 24) =
        ((((2 * (m : ℤ) - 96) * bi : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact (midExp576_bounds _).2.1
  have hE8b : (midExp576Lo ((2 * (m : ℤ) - 144) * bi) : ℝ) / 1000000 ≤
      Real.exp ((2 * ((m : ℝ) / 24) - 6) * ((bi : ℝ) / 24)) := by
    have heq : (2 * ((m : ℝ) / 24) - 6) * ((bi : ℝ) / 24) =
        ((((2 * (m : ℤ) - 144) * bi : ℤ) : ℝ) / 576) := by push_cast; ring
    rw [heq]; exact (midExp576_bounds _).2.1
  have hc_neg_r : 2 - (m : ℝ) / 24 - (cn2 : ℝ) / (cd2 : ℝ) ≤ 0 := by
    have hcd2_r : (0 : ℝ) < (cd2 : ℝ) := Nat.cast_pos.mpr hcd2
    have hq_nat : 48 * cd2 ≤ 24 * cn2 + m * cd2 := by
      calc 48 * cd2 = (48 - m) * cd2 + m * cd2 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        _ ≤ 24 * cn2 + m * cd2 := Nat.add_le_add_right hc_neg _
    have hq : 48 * (cd2 : ℝ) ≤ 24 * (cn2 : ℝ) + (m : ℝ) * (cd2 : ℝ) := by exact_mod_cast hq_nat
    rw [sub_nonpos, sub_le_iff_le_add]
    have hd : (2 - (m : ℝ) / 24) ≤ (cn2 : ℝ) / (cd2 : ℝ) := by
      rw [le_div_iff₀ hcd2_r]; linarith only [hq]
    linarith only [hd]
  have hdm12_r : (dm_n : ℝ) / (dm_d : ℝ) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hdm_d) (by norm_num)]
    exact_mod_cast (by omega : dm_n * 12 ≤ 1 * dm_d)
  have he_nn : ∀ z, 0 ≤ midExp576Lo z → (0 : ℝ) ≤ (midExp576Lo z : ℝ) / 1000000 := fun z hz ↦
    div_nonneg (Int.cast_nonneg hz) (by norm_num)
  have hm_lo_r : (27 : ℝ) ≤ m := by exact_mod_cast hm_lo
  have hm_hi_r : (m : ℝ) ≤ 45 := by exact_mod_cast hm_hi
  have hai_r : (12 : ℝ) ≤ ai := by exact_mod_cast hai12
  have hab_r : (ai : ℝ) < bi := by exact_mod_cast hab
  have hbi_r : (bi : ℝ) ≤ 36 := by exact_mod_cast hbi36
  have hbw_r : (bi : ℝ) - (ai : ℝ) ≤ 2 := by
    have hnat : bi ≤ ai + 2 := by omega
    have hr : (bi : ℝ) ≤ (ai : ℝ) + 2 := by exact_mod_cast hnat
    linarith only [hr]
  refine cfil_mid_box_cert (by linarith only [hm_lo_r]) (by linarith only [hm_hi_r])
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc_bd hc_neg_r hδ
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hdm12_r
    (by linarith only [hai_r]) (by linarith only [hab_r]) (by linarith only [hbw_r])
    hat htb (by linarith only [hbi_r])
    ⟨he_nn _ (midExp576_bounds _).1, he_nn _ (midExp576_bounds _).1,
      he_nn _ (midExp576_bounds _).1, he_nn _ (midExp576_bounds _).1,
      he_nn _ (midExp576_bounds _).1, he_nn _ (midExp576_bounds _).1,
      he_nn _ (midExp576_bounds _).1, he_nn _ (midExp576_bounds _).1,
      he_nn _ (midExp576_bounds _).1, he_nn _ (midExp576_bounds _).1,
      he_nn _ (midExp576_bounds _).1, he_nn _ (midExp576_bounds _).1⟩
    hE1 hE2 hE3 hE5 hE6 hE7 hE8 hE1b hE3b hE5b hE6b hE7b hE8b hmargin_nn

private lemma covers_mem :
    ∀ {cur target : ℕ} {bs : List (ℕ × ℕ)} {t : ℝ},
      coversFrom cur target bs = true → cur < target →
      (cur : ℝ) / 24 ≤ t → t ≤ (target : ℝ) / 24 →
      ∃ p ∈ bs, (p.1 : ℝ) / 24 ≤ t ∧ t ≤ (p.2 : ℝ) / 24
  | cur, target, [], t, hcov, hlt, _, _ => by
      dsimp only [coversFrom] at hcov
      have hct : cur = target := by simpa using hcov
      omega
  | cur, target, (a, b) :: rest, t, hcov, _, hcur, htar => by
      dsimp only [coversFrom] at hcov
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcov
      rcases hcov with ⟨⟨hac, _⟩, hrest⟩
      rcases le_or_gt t ((b : ℝ) / 24) with htb | hbt
      · exact ⟨(a, b), List.mem_cons_self, by rw [hac]; exact hcur, htb⟩
      · have hbt_lt : b < target := by
          have h1 : (b : ℝ) / 24 < (target : ℝ) / 24 := hbt.trans_le htar
          have h2 : (b : ℝ) < (target : ℝ) := by linarith only [h1]
          exact_mod_cast h2
        obtain ⟨p, hp, ha, hb⟩ := covers_mem hrest hbt_lt hbt.le htar
        exact ⟨p, List.mem_cons_of_mem _ hp, ha, hb⟩

private lemma cfil_mid_center_cover {m cn1 cd1 cn2 cd2 dm_n dm_d : ℕ} {bs : List (ℕ × ℕ)}
    {r t : ℝ} (hcov : centerOk m cn1 cd1 cn2 cd2 dm_n dm_d bs = true)
    (hc_bd : (cn1 : ℝ) / (cd1 : ℝ) ≤ (2 : ℝ) ^ (1 - (m : ℝ) / 24) ∧
      (2 : ℝ) ^ (1 - (m : ℝ) / 24) ≤ (cn2 : ℝ) / (cd2 : ℝ))
    (hr : |r - (m : ℝ) / 24| ≤ (dm_n : ℝ) / (dm_d : ℝ)) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    0 ≤ cfilHtilde r t := by
  dsimp only [centerOk] at hcov
  simp only [Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨⟨ai, bi⟩, hmem, hat, htb⟩ :=
    covers_mem hcov.1 (by omega) (by norm_num; exact ht1) (by norm_num; exact ht2)
  have hchk := hcov.2 (ai, bi) hmem
  have hr_eq : (m : ℝ) / 24 + (r - (m : ℝ) / 24) = r := by ring
  rw [← hr_eq]
  exact mid_box_of_check hchk hc_bd hr hat htb

lemma cfilHtilde_nonneg_of_Icc_mid {r t : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) : 0 ≤ cfilHtilde r t := by
  rcases le_or_gt r (13 / 12) with h_low | h_not_low
  · exact cfilHtilde_nonneg_branch1 hr1 h_low ht1 ht2
  rcases le_or_gt (23 / 12) r with h_high | h_not_high
  · exact cfilHtilde_nonneg_branch2 h_high hr2 ht1 ht2
  rcases le_or_gt r (28 / 24) with h27 | h27'
  · refine cfil_mid_center_cover (m := 27) (cn1 := 917) (cd1 := 1000)
      (cn2 := 91701) (cd2 := 100000) (dm_n := 1) (dm_d := 24)
      (bs := [(12, 13), (13, 15), (15, 17), (17, 19), (19, 21), (21, 23),
        (23, 25), (25, 27), (27, 29), (29, 31), (31, 33), (33, 35), (35, 36)])
      (by decide +kernel) ?_ ?_ ht1 ht2
    · simpa only [Nat.cast_ofNat] using rpow_two_sub_bounds (m := 27) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [h_not_low, h27]
  rcases le_or_gt r (32 / 24) with h30 | h30'
  · refine cfil_mid_center_cover (m := 30) (cn1 := 84089) (cd1 := 100000)
      (cn2 := 8409) (cd2 := 10000) (dm_n := 1) (dm_d := 12)
      (bs := [(12, 13), (13, 14), (14, 15), (15, 17), (17, 19), (19, 21),
        (21, 23), (23, 25), (25, 27), (27, 29), (29, 31), (31, 33), (33, 35), (35, 36)])
      (by decide +kernel) ?_ ?_ ht1 ht2
    · simpa only [Nat.cast_ofNat] using rpow_two_sub_bounds (m := 30) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [h27', h30]
  rcases le_or_gt r (34 / 24) with h32 | h32'
  · refine cfil_mid_center_cover (m := 32) (cn1 := 7937) (cd1 := 10000)
      (cn2 := 79371) (cd2 := 100000) (dm_n := 1) (dm_d := 12)
      (bs := [(12, 13), (13, 15), (15, 17), (17, 19), (19, 21), (21, 23),
        (23, 25), (25, 27), (27, 29), (29, 31), (31, 33), (33, 35), (35, 36)])
      (by decide +kernel) ?_ ?_ ht1 ht2
    · simpa only [Nat.cast_ofNat] using rpow_two_sub_bounds (m := 32) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [h30', h32]
  rcases le_or_gt r (38 / 24) with h36 | h36'
  · refine cfil_mid_center_cover (m := 36) (cn1 := 7071) (cd1 := 10000)
      (cn2 := 70711) (cd2 := 100000) (dm_n := 1) (dm_d := 12)
      (bs := [(12, 14), (14, 16), (16, 18), (18, 20), (20, 22), (22, 24),
        (24, 26), (26, 28), (28, 30), (30, 32), (32, 34), (34, 36)])
      (by decide +kernel) ?_ ?_ ht1 ht2
    · simpa only [Nat.cast_ofNat] using rpow_two_sub_bounds (m := 36) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [h32', h36]
  rcases le_or_gt r (42 / 24) with h40 | h40'
  · refine cfil_mid_center_cover (m := 40) (cn1 := 15749) (cd1 := 25000)
      (cn2 := 62997) (cd2 := 100000) (dm_n := 1) (dm_d := 12)
      (bs := [(12, 14), (14, 16), (16, 18), (18, 20), (20, 22), (22, 24),
        (24, 26), (26, 28), (28, 30), (30, 32), (32, 34), (34, 36)])
      (by decide +kernel) ?_ ?_ ht1 ht2
    · simpa only [Nat.cast_ofNat] using rpow_two_sub_bounds (m := 40) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [h36', h40]
  rcases le_or_gt r (44 / 24) with h43 | h43'
  · refine cfil_mid_center_cover (m := 43) (cn1 := 57767) (cd1 := 100000)
      (cn2 := 7221) (cd2 := 12500) (dm_n := 1) (dm_d := 24)
      (bs := [(12, 14), (14, 16), (16, 18), (18, 20), (20, 22), (22, 24),
        (24, 26), (26, 28), (28, 30), (30, 32), (32, 34), (34, 36)])
      (by decide +kernel) ?_ ?_ ht1 ht2
    · simpa only [Nat.cast_ofNat] using rpow_two_sub_bounds (m := 43) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [h40', h43]
  · refine cfil_mid_center_cover (m := 45) (cn1 := 2181) (cd1 := 4000)
      (cn2 := 27263) (cd2 := 50000) (dm_n := 1) (dm_d := 24)
      (bs := [(12, 14), (14, 16), (16, 18), (18, 20), (20, 22), (22, 24),
        (24, 26), (26, 28), (28, 30), (30, 32), (32, 34), (34, 35), (35, 36)])
      (by decide +kernel) ?_ ?_ ht1 ht2
    · simpa only [Nat.cast_ofNat] using rpow_two_sub_bounds (m := 45) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [h43', h_not_high]

end

end Papers.arxiv_2510_11443

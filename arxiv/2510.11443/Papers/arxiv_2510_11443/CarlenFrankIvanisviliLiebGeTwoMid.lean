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
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoAff
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoSmall
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoLow

/-!
# Mid-Range and Cutoff Nonpositivity of `cfilHtilde` ($p \ge 2$)

This module proves `cfilHtilde r t ≤ 0` on the remaining medium-$t$ bands (`1/3 ≤ r ≤ 1/2`,
`4/5 ≤ t ≤ 27/10` and `1/2 < r < 1`, `4/5 ≤ t ≤ 22/10`) using 2D affine interval arithmetic from
`CarlenFrankIvanisviliLiebGeTwoAff`, and combines all sub-regimes into the global cutoff theorem
`cfilHtilde_nonpos_Ioc_tCut` for `r ∈ (0, 1)` and `t ∈ (0, tCut r]`.

## Main declarations

* `Papers.arxiv_2510_11443.cfilHtilde_nonpos_Ioc_tCut`: nonpositivity of `cfilHtilde r t` for
  all $r \in (0, 1)$ and $0 < t \le t_{\mathrm{cut}}(r)$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

private def box1CAff (nr nt : ℕ) (twoIv : Iv) : AffIv :=
  let dx := ivPt 1 48
  let dy := ivPt 1 24
  let i1 := affIv (ivPt 1 1)
  let i2 := affIv (ivPt 2 1)
  let l2 := affIv (693140000, 693150000)
  let r0 := affIv (ivPt nr 24)
  let t0 := affIv (ivPt nt 24)
  let rAff := affAdd r0 affX
  let two1mr := affMul dx dy (affIv twoIv)
    (affExpZero dx dy (affNeg (affMul dx dy l2 affX)))
  let dzRt := affAdd (affAdd (affMul dx dy r0 affY) (affMul dx dy t0 affX))
    (affMul dx dy affX affY)
  let emr := affMul dx dy (affIv (ebIv (-(nr : ℤ) * nt))) (affExpZero dx dy (affNeg dzRt))
  let e2 := affMul dx dy (affIv (ebIv (-48 * (nt : ℤ))))
    (affExpZero dx dy (affNeg (affMul dx dy i2 affY)))
  let dzEm2r := affAdd (affSub (affMul dx dy t0 affX) (affMul dx dy (affSub i2 r0) affY))
    (affMul dx dy affX affY)
  let em2r := affMul dx dy (affIv (ebIv (-((48 - (nr : ℤ)) * nt))))
    (affExpZero dx dy dzEm2r)
  let dzEp2r := affSub (affNeg (affAdd (affMul dx dy t0 affX)
    (affMul dx dy (affAdd i2 r0) affY))) (affMul dx dy affX affY)
  let ep2r := affMul dx dy (affIv (ebIv (-((48 + (nr : ℤ)) * nt))))
    (affExpZero dx dy dzEp2r)
  let twomr := affSub i2 rAff
  let onemrHalf := affMul dx dy (affIv (ivPt 1 2)) (affSub i1 rAff)
  let onemEm2r := affSub i1 em2r
  let term1 := affMul dx dy (affSub (affSub twomr two1mr) (affMul dx dy rAff emr)) onemEm2r
  let term2 := affMul dx dy twomr (affSub em2r ep2r)
  let term3 := affMul dx dy (affMul dx dy (affMul dx dy two1mr rAff) e2)
    (affMul dx dy (affSub i1 (affMul dx dy onemrHalf e2)) onemEm2r)
  affSub (affAdd term1 term2) term3

private def ts1C : List ℕ :=
  [20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64]

private def row1COk (nr : ℕ) (twoIv : Iv) : Bool :=
  covers24Step2 19 65 ts1C &&
    ts1C.all (fun nt ↦ affUbCheck (ivPt 1 48) (ivPt 1 24) (box1CAff nr nt twoIv))

private def box1DAff (un ud dud tn td dtd : ℕ) (m_t : ℤ) : AffIv :=
  let dx := ivPt 1 dud
  let dy := ivPt 1 dtd
  let i1 := affIv (ivPt 1 1)
  let i2 := affIv (ivPt 2 1)
  let l2 := affIv (693140000, 693150000)
  let uAff := affAdd (affIv (ivPt un ud)) affX
  let tAff := affAdd (affIv (ivPt tn td)) affY
  let em := affMul dx dy (affIv (ebIv m_t)) (affExpZero dx dy (affNeg affY))
  let e2 := affMul dx dy em em
  let yut := affMul dx dy uAff tAff
  let pSu := affAddErr (affHorner dx dy yut
    [ivPt 1 1, ivPt (-1) 2, ivPt 1 6, ivPt (-1) 24, ivPt 1 120, ivPt (-1) 720, ivPt 1 5040])
    (50000, 50000)
  let suDivU := affMul dx dy tAff pSu
  let su := affMul dx dy uAff suDivU
  let lu := affMul dx dy l2 uAff
  let pDu := affAddErr (affHorner dx dy lu [ivPt 1 1, ivPt 1 2, ivPt 1 6, ivPt 1 24])
    (160000, 160000)
  let duDivU := affMul dx dy l2 pDu
  let du := affMul dx dy uAff duDivU
  let qAff := affMul dx dy e2
    (affAdd i1 (affMul dx dy (affIv (ivPt 1 2)) (affMul dx dy (affSub i1 uAff) e2)))
  let pAff := affSub (affAdd i1 e2) (affMul dx dy uAff qAff)
  let oneMEm := affSub i1 em
  let onePE2 := affAdd i1 e2
  let oneM2Em := affSub i1 (affMul dx dy i2 em)
  let tA := affAdd (affAdd (affSub (affAdd i1 em) (affMul dx dy (affMul dx dy i2 e2) em))
      (affMul dx dy (affMul dx dy (affIv (ivPt 1 2)) (affSub i1 uAff))
        (affMul dx dy (affMul dx dy e2 e2) oneMEm)))
    (affMul dx dy du (affMul dx dy qAff oneMEm))
  let cSu := affAdd (affAdd (affSub (affSub (affNeg (affMul dx dy (affMul dx dy i2 em) onePE2))
        (affMul dx dy uAff (affSub i1 e2)))
      (affMul dx dy uAff (affMul dx dy qAff oneM2Em)))
      (affMul dx dy du (affMul dx dy pAff oneM2Em)))
    (affMul dx dy (affAdd i1 du) (affMul dx dy pAff (affMul dx dy em su)))
  let tB := affMul dx dy cSu suDivU
  let tC := affMul dx dy duDivU (affMul dx dy onePE2 oneMEm)
  affSub (affAdd tA tB) tC

private def ts1D : List ℕ :=
  [20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50]

private def row1DOk (un ud dud : ℕ) : Bool :=
  covers24Step2 19 51 ts1D &&
    ts1D.all (fun nt ↦ affUbCheck (ivPt 1 dud) (ivPt 1 24)
      (box1DAff un ud dud nt 24 24 (-((nt : ℤ) * 24)))) &&
    affUbCheck (ivPt 1 dud) (ivPt 1 48) (box1DAff un ud dud 103 48 48 (-1236)) &&
    affUbCheck (ivPt 1 dud) (ivPt 1 48) (box1DAff un ud dud 105 48 48 (-1260))

private lemma row1COk_8 : row1COk 8 (1587400 * 1000, 1587403 * 1000) = true := by decide +kernel
private lemma row1COk_9 : row1COk 9 (1542209 * 1000, 1542212 * 1000) = true := by decide +kernel
private lemma row1COk_10 : row1COk 10 (1498306 * 1000, 1498309 * 1000) = true := by decide +kernel
private lemma row1COk_11 : row1COk 11 (1455652 * 1000, 1455655 * 1000) = true := by decide +kernel
private lemma row1COk_12 : row1COk 12 (1414212 * 1000, 1414215 * 1000) = true := by decide +kernel

private lemma row1DOk_1_48 : row1DOk 1 48 48 = true := by decide +kernel
private lemma row1DOk_3_48 : row1DOk 3 48 48 = true := by decide +kernel
private lemma row1DOk_3_24 : row1DOk 3 24 24 = true := by decide +kernel
private lemma row1DOk_5_24 : row1DOk 5 24 24 = true := by decide +kernel
private lemma row1DOk_7_24 : row1DOk 7 24 24 = true := by decide +kernel
private lemma row1DOk_9_24 : row1DOk 9 24 24 = true := by decide +kernel
private lemma row1DOk_11_24 : row1DOk 11 24 24 = true := by decide +kernel

private lemma ts1D_bounds : ∀ x ∈ ts1D, 20 ≤ x ∧ x ≤ 50 := by decide

noncomputable section

private lemma ivIn_frac (n : ℤ) (d : ℕ) (hd : 0 < d) (x : ℝ)
    (hx : x = (n : ℝ) / (d : ℝ)) : ivIn x (ivPt n d) := hx ▸ ivIn_pt hd

private lemma ivIn_log2 : ivIn (Real.log 2) (693140000, 693150000) := by
  rw [ivIn_iff]
  constructor
  · have h := log_two_bounds.1; norm_num at *; linarith only [h]
  · have h := log_two_le_tight; norm_num at *; linarith only [h]

private lemma ivIn_two_rpow_24 (m : ℕ) (lo6 hi6 : ℤ) (hm : m ≤ 24) (hhi0 : 0 ≤ hi6)
    (h1 : (lo6 : ℝ) ^ 24 ≤ (2 : ℝ) ^ (24 - m : ℕ) * (1000000 : ℝ) ^ 24)
    (h2 : (2 : ℝ) ^ (24 - m : ℕ) * (1000000 : ℝ) ^ 24 ≤ (hi6 : ℝ) ^ 24) :
    ivIn ((2 : ℝ) ^ (1 - (m : ℝ) / 24)) (lo6 * 1000, hi6 * 1000) := by
  have h1' : ((lo6 : ℝ) / 1000000) ^ 24 ≤ (2 : ℝ) ^ (24 - m : ℕ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]; exact h1
  have h2' : (2 : ℝ) ^ (24 - m : ℕ) ≤ ((hi6 : ℝ) / 1000000) ^ 24 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact h2
  have hb := two_rpow_one_sub_24_bounds (m := m) (lo := (lo6 : ℝ) / 1000000)
    (hi := (hi6 : ℝ) / 1000000) hm (by positivity) h1' h2'
  rw [ivIn_iff]; push_cast
  exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩

private lemma cfil_1C_em_ub {r t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (ht0 : 0 < t) :
    Real.exp (-r * t) * cfilHtilde r t ≤
      (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-r * t)) * (1 - Real.exp (-(2 - r) * t)) +
      (2 - r) * (Real.exp (-(2 - r) * t) - Real.exp (-(2 + r) * t)) -
      (2 : ℝ) ^ (1 - r) * r * Real.exp (-2 * t) * (1 - (1 - r) / 2 * Real.exp (-2 * t)) *
        (1 - Real.exp (-(2 - r) * t)) := by
  set E := Real.exp (r * t)
  set Em := Real.exp (-r * t)
  set E2 := Real.exp (-2 * t)
  have hcoshr := cosh_rpow_ge_half_exp (t := t) hr0.le (by linarith only [hr1])
  have h2r : 2 * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (1 - r) := by
    rw [show (1 - r : ℝ) = 1 + -r by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  have h2c : (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) ≤
      2 * (Real.cosh t) ^ r := by
    have hmul := mul_le_mul_of_nonneg_left hcoshr zero_le_two
    have hlhs : 2 * ((2 : ℝ) ^ (-r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2)) =
        (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) := by
      linear_combination E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) * h2r
    linarith only [hmul, hlhs]
  have he2em : E2 * Em = Real.exp (-(2 + r) * t) := by
    dsimp only [E2, Em]; rw [← Real.exp_add]; congr 1; ring
  have hEmE : Em * E = 1 := by
    dsimp only [Em, E]; rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have h1mx_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, ht0]))
  have hH_ub : cfilHtilde r t ≤
      (2 - r) * (E - E2) -
        (r + (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2)) *
          (1 - Real.exp (-(2 - r) * t)) := by
    rw [cfilHtilde_def]
    have hmul := mul_le_mul_of_nonneg_right (by linarith only [h2c] :
      r + (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) ≤
        r + 2 * (Real.cosh t) ^ r) h1mx_nn
    linarith only [hmul]
  have hEm_mul := mul_le_mul_of_nonneg_left hH_ub (Real.exp_pos (-r * t)).le
  have hid : Em * ((2 - r) * (E - E2) -
        (r + (2 : ℝ) ^ (1 - r) * E * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2)) *
          (1 - Real.exp (-(2 - r) * t))) =
      (2 - r - (2 : ℝ) ^ (1 - r) - r * Em) * (1 - Real.exp (-(2 - r) * t)) +
        (2 - r) * (Real.exp (-(2 - r) * t) - Real.exp (-(2 + r) * t)) -
        (2 : ℝ) ^ (1 - r) * r * E2 * (1 - (1 - r) / 2 * E2) *
          (1 - Real.exp (-(2 - r) * t)) := by
    linear_combination
      ((2 - r) - (2 : ℝ) ^ (1 - r) * (1 + r * E2 - r * (1 - r) / 2 * E2 ^ 2) *
        (1 - Real.exp (-(2 - r) * t))) * hEmE - (2 - r) * he2em
  linarith only [hEm_mul, hid]

private lemma cfilHtilde_1C_row {nr : ℕ} {twoIv : Iv} {r t : ℝ}
    (htwo : ivIn ((2 : ℝ) ^ (1 - (nr : ℝ) / 24)) twoIv)
    (hchk : row1COk nr twoIv = true)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hr_box : |r - (nr : ℝ) / 24| ≤ 1 / 48)
    (ht0 : 4 / 5 ≤ t) (ht1 : t ≤ 27 / 10) : cfilHtilde r t ≤ 0 := by
  dsimp only [row1COk] at hchk
  rw [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨nt, hmem, ht_box⟩ := covers24Step2_mem (t := t) hchk.1 (by norm_num)
    (by norm_num; linarith only [ht0]) (by norm_num; linarith only [ht1])
  have hbox := hchk.2 nt hmem
  set r0 : ℝ := (nr : ℝ) / 24
  set t0 : ℝ := (nt : ℝ) / 24
  set δr : ℝ := r - r0
  set δt : ℝ := t - t0
  have hdx : ivIn (1 / 48 : ℝ) (ivPt 1 48) := ivIn_frac 1 48 (by norm_num) _ (by push_cast; rfl)
  have hdy : ivIn (1 / 24 : ℝ) (ivPt 1 24) := ivIn_frac 1 24 (by norm_num) _ (by push_cast; rfl)
  have hdx0 : (0 : ℝ) ≤ 1 / 48 := by norm_num
  have hdy0 : (0 : ℝ) ≤ 1 / 24 := by norm_num
  have aI1 := affIn_pt (n := 1) (d := 1) one_pos (dx := 1 / 48) (dy := 1 / 24)
  have aI2 := affIn_pt (n := 2) (d := 1) one_pos (dx := 1 / 48) (dy := 1 / 24)
  have aHalf := affIn_pt (n := 1) (d := 2) (by norm_num) (dx := 1 / 48) (dy := 1 / 24)
  have aL2 := affIn_iv ivIn_log2 (dx := 1 / 48) (dy := 1 / 24)
  have aR0 := affIn_pt (n := (nr : ℤ)) (d := 24) (by norm_num) (dx := 1 / 48) (dy := 1 / 24)
  have aT0 := affIn_pt (n := (nt : ℤ)) (d := 24) (by norm_num) (dx := 1 / 48) (dy := 1 / 24)
  have aX := affIn_x (1 / 48) (1 / 24)
  have aY := affIn_y (1 / 48) (1 / 24)
  have aR := affIn_add aR0 aX
  have aTwo1mr := affIn_mul hdx hdy hdx0 hdy0 (affIn_iv htwo)
    (affIn_expZero hdx hdy hdx0 hdy0 (affIn_neg (affIn_mul hdx hdy hdx0 hdy0 aL2 aX)))
  have adzRt := affIn_add (affIn_add (affIn_mul hdx hdy hdx0 hdy0 aR0 aY)
    (affIn_mul hdx hdy hdx0 hdy0 aT0 aX)) (affIn_mul hdx hdy hdx0 hdy0 aX aY)
  have aEmr := affIn_mul hdx hdy hdx0 hdy0
    (affIn_iv (ivIn_eb (-(nr : ℤ) * nt)))
    (affIn_expZero hdx hdy hdx0 hdy0 (affIn_neg adzRt))
  have aE2 := affIn_mul hdx hdy hdx0 hdy0
    (affIn_iv (ivIn_eb (-48 * (nt : ℤ))))
    (affIn_expZero hdx hdy hdx0 hdy0 (affIn_neg (affIn_mul hdx hdy hdx0 hdy0 aI2 aY)))
  have adzEm2r := affIn_add (affIn_sub (affIn_mul hdx hdy hdx0 hdy0 aT0 aX)
    (affIn_mul hdx hdy hdx0 hdy0 (affIn_sub aI2 aR0) aY)) (affIn_mul hdx hdy hdx0 hdy0 aX aY)
  have aEm2r := affIn_mul hdx hdy hdx0 hdy0
    (affIn_iv (ivIn_eb (-((48 - (nr : ℤ)) * nt))))
    (affIn_expZero hdx hdy hdx0 hdy0 adzEm2r)
  have adzEp2r := affIn_sub (affIn_neg (affIn_add (affIn_mul hdx hdy hdx0 hdy0 aT0 aX)
    (affIn_mul hdx hdy hdx0 hdy0 (affIn_add aI2 aR0) aY))) (affIn_mul hdx hdy hdx0 hdy0 aX aY)
  have aEp2r := affIn_mul hdx hdy hdx0 hdy0
    (affIn_iv (ivIn_eb (-((48 + (nr : ℤ)) * nt))))
    (affIn_expZero hdx hdy hdx0 hdy0 adzEp2r)
  have aTwomr := affIn_sub aI2 aR
  have aOnemrHalf := affIn_mul hdx hdy hdx0 hdy0 aHalf (affIn_sub aI1 aR)
  have aOnemEm2r := affIn_sub aI1 aEm2r
  have aTerm1 := affIn_mul hdx hdy hdx0 hdy0
    (affIn_sub (affIn_sub aTwomr aTwo1mr) (affIn_mul hdx hdy hdx0 hdy0 aR aEmr)) aOnemEm2r
  have aTerm2 := affIn_mul hdx hdy hdx0 hdy0 aTwomr (affIn_sub aEm2r aEp2r)
  have aTerm3 := affIn_mul hdx hdy hdx0 hdy0
    (affIn_mul hdx hdy hdx0 hdy0 (affIn_mul hdx hdy hdx0 hdy0 aTwo1mr aR) aE2)
    (affIn_mul hdx hdy hdx0 hdy0 (affIn_sub aI1 (affIn_mul hdx hdy hdx0 hdy0 aOnemrHalf aE2))
      aOnemEm2r)
  have aExpr := affIn_sub (affIn_add aTerm1 aTerm2) aTerm3
  have hle := nonpos_of_affUbCheck hdx hdy hdx0 hdy0 aExpr hbox hr_box ht_box
  have hr_eq : ((nr : ℤ) : ℝ) / (24 : ℕ) + δr = r := by dsimp only [δr, r0]; push_cast; ring
  have h1_eq : (1 : ℤ) / (1 : ℕ) = (1 : ℝ) := by norm_num
  have h2_eq : (2 : ℤ) / (1 : ℕ) = (2 : ℝ) := by norm_num
  have hh_eq : (1 : ℤ) / (2 : ℕ) = (1 / 2 : ℝ) := by norm_num
  have h2r_eq : (2 : ℝ) ^ (1 - r0) * Real.exp (-(Real.log 2 * δr)) = (2 : ℝ) ^ (1 - r) := by
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]
    congr 1; dsimp only [δr]; ring
  have hemr_eq : Real.exp (((-(nr : ℤ) * nt : ℤ) : ℝ) / 576) *
      Real.exp (-((((nr : ℤ) : ℝ) / (24 : ℕ) * δt + ((nt : ℤ) : ℝ) / (24 : ℕ) * δr) + δr * δt)) =
      Real.exp (-r * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [δr, δt, r0, t0]; push_cast; ring
  have he2_eq : Real.exp (((-48 * (nt : ℤ) : ℤ) : ℝ) / 576) *
      Real.exp (-((2 : ℤ) / (1 : ℕ) * δt)) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [δt, t0]; push_cast; ring
  have hem2r_eq : Real.exp (((-((48 - (nr : ℤ)) * nt) : ℤ) : ℝ) / 576) *
      Real.exp ((((nt : ℤ) : ℝ) / (24 : ℕ) * δr -
        ((2 : ℤ) / (1 : ℕ) - ((nr : ℤ) : ℝ) / (24 : ℕ)) * δt) + δr * δt) =
      Real.exp (-(2 - r) * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [δr, δt, r0, t0]; push_cast; ring
  have hep2r_eq : Real.exp (((-((48 + (nr : ℤ)) * nt) : ℤ) : ℝ) / 576) *
      Real.exp (-(((nt : ℤ) : ℝ) / (24 : ℕ) * δr +
        ((2 : ℤ) / (1 : ℕ) + ((nr : ℤ) : ℝ) / (24 : ℕ)) * δt) - δr * δt) =
      Real.exp (-(2 + r) * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [δr, δt, r0, t0]; push_cast; ring
  rw [hr_eq, h2r_eq, hemr_eq, he2_eq, hem2r_eq, hep2r_eq, h1_eq, h2_eq, hh_eq] at hle
  have hub := cfil_1C_em_ub hr0 hr1 (by linarith only [ht0])
  have hle' :
      (2 - r - (2 : ℝ) ^ (1 - r) - r * Real.exp (-r * t)) * (1 - Real.exp (-(2 - r) * t)) +
        (2 - r) * (Real.exp (-(2 - r) * t) - Real.exp (-(2 + r) * t)) -
        (2 : ℝ) ^ (1 - r) * r * Real.exp (-2 * t) * (1 - (1 - r) / 2 * Real.exp (-2 * t)) *
          (1 - Real.exp (-(2 - r) * t)) ≤ 0 := by
    convert hle using 1; ring
  exact nonpos_of_mul_nonpos_right (hub.trans hle') (Real.exp_pos (-r * t))

private lemma cfilHtilde_nonpos_1C_hi {r t : ℝ} (hr0 : 1 / 3 ≤ r) (hr1 : r ≤ 1 / 2)
    (ht0 : 4 / 5 ≤ t) (ht1 : t ≤ 27 / 10) : cfilHtilde r t ≤ 0 := by
  have hr_pos : 0 < r := by linarith only [hr0]
  rcases le_or_gt r (17 / 48) with h8 | h8
  · exact cfilHtilde_1C_row
      (ivIn_two_rpow_24 8 1587400 1587403 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      row1COk_8 hr_pos hr1
      (abs_le.mpr ⟨by norm_num; linarith only [hr0], by norm_num; linarith only [h8]⟩) ht0 ht1
  rcases le_or_gt r (19 / 48) with h9 | h9
  · exact cfilHtilde_1C_row
      (ivIn_two_rpow_24 9 1542209 1542212 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      row1COk_9 hr_pos hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h8], by norm_num; linarith only [h9]⟩) ht0 ht1
  rcases le_or_gt r (21 / 48) with h10 | h10
  · exact cfilHtilde_1C_row
      (ivIn_two_rpow_24 10 1498306 1498309 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      row1COk_10 hr_pos hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h9], by norm_num; linarith only [h10]⟩) ht0 ht1
  rcases le_or_gt r (23 / 48) with h11 | h11
  · exact cfilHtilde_1C_row
      (ivIn_two_rpow_24 11 1455652 1455655 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      row1COk_11 hr_pos hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h10], by norm_num; linarith only [h11]⟩) ht0 ht1
  · exact cfilHtilde_1C_row
      (ivIn_two_rpow_24 12 1414212 1414215 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      row1COk_12 hr_pos hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h11], by norm_num; linarith only [hr1]⟩) ht0 ht1

private noncomputable def gSu (y : ℝ) : ℝ :=
  if y = 0 then 1 else (1 - Real.exp (-y)) / y

private lemma gSu_err {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 53 / 48) :
    |gSu y - hornerEval y [1, -1 / 2, 1 / 6, -1 / 24, 1 / 120, -1 / 720, 1 / 5040]| ≤
      5 / 100000 := by
  simp only [hornerEval_cons_cons, hornerEval_singleton]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [gSu]; norm_num
  · dsimp only [gSu]
    rw [ite_eq_right hy_pos.ne']
    have h8 := exp_neg_alternating_nonneg 8 hy0
    have h9 := exp_neg_alternating_nonneg 9 hy0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h8 h9
    norm_num at h8 h9
    set p : ℝ := 1 + y * (-1 / 2 + y * (1 / 6 + y * (-1 / 24 + y * (1 / 120 +
      y * (-1 / 720 + y * (1 / 5040))))))
    have hid : y * p = y - y ^ 2 / 2 + y ^ 3 / 6 - y ^ 4 / 24 + y ^ 5 / 120 - y ^ 6 / 720 +
        y ^ 7 / 5040 := by dsimp only [p]; ring
    have hlo : y * p - y ^ 8 / 40320 ≤ 1 - Real.exp (-y) := by linarith only [h9, hid]
    have hhi : 1 - Real.exp (-y) ≤ y * p := by linarith only [h8, hid]
    have hdiv1 : p - y ^ 7 / 40320 ≤ (1 - Real.exp (-y)) / y := by
      rw [le_div_iff₀ hy_pos]; linarith only [hlo, show (p - y ^ 7 / 40320) * y =
        y * p - y ^ 8 / 40320 by ring]
    have hdiv2 : (1 - Real.exp (-y)) / y ≤ p := by
      rw [div_le_iff₀ hy_pos]; linarith only [hhi]
    have hy7 : y ^ 7 / 40320 ≤ 5 / 100000 := by
      calc y ^ 7 / 40320 ≤ (53 / 48) ^ 7 / 40320 := by gcongr
        _ ≤ 5 / 100000 := by norm_num
    rw [abs_le]
    exact ⟨by linarith only [hdiv1, hy7], by linarith only [hdiv2, hy7, pow_nonneg hy0 7]⟩

private noncomputable def gDuLog2 (u : ℝ) : ℝ :=
  if u = 0 then 1 else ((2 : ℝ) ^ u - 1) / (u * Real.log 2)

private lemma gDuLog2_err {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |gDuLog2 u - hornerEval (Real.log 2 * u) [1, 1 / 2, 1 / 6, 1 / 24]| ≤ 16 / 100000 := by
  simp only [hornerEval_cons_cons, hornerEval_singleton]
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp [gDuLog2]; norm_num
  · dsimp only [gDuLog2]
    rw [ite_eq_right hu_pos.ne']
    have hl2 : 0 < Real.log 2 := by linarith only [log_two_bounds.1]
    set z : ℝ := Real.log 2 * u
    have hz0 : 0 < z := mul_pos hl2 hu_pos
    have hz1 : z ≤ 7 / 20 := by nlinarith only [hu0, hu1, log_two_bounds.2]
    have heq : (2 : ℝ) ^ u = Real.exp z := by rw [Real.rpow_def_of_pos zero_lt_two]
    have hlb := Real.sum_le_exp_of_nonneg hz0.le 5
    have hub := Real.exp_bound' hz0.le (by linarith only [hz1]) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hlb hub
    norm_num at hlb hub
    set p : ℝ := 1 + z * (1 / 2 + z * (1 / 6 + z * (1 / 24)))
    have hid : z * p = z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by dsimp only [p]; ring
    have hdiv1 : p ≤ ((2 : ℝ) ^ u - 1) / z := by
      rw [le_div_iff₀ hz0, heq]; linarith only [hlb, hid]
    have hdiv2 : ((2 : ℝ) ^ u - 1) / z ≤ p + z ^ 4 / 100 := by
      rw [div_le_iff₀ hz0, heq]
      linarith only [hub, hid, show (p + z ^ 4 / 100) * z = z * p + z ^ 5 / 100 by ring]
    have hz4 : z ^ 4 / 100 ≤ 16 / 100000 := by
      calc z ^ 4 / 100 ≤ (7 / 20) ^ 4 / 100 := by gcongr
        _ ≤ 16 / 100000 := by norm_num
    rw [show u * Real.log 2 = z by dsimp only [z]; ring, abs_le]
    exact ⟨by linarith only [hdiv1, hz4, pow_nonneg hz0.le 4], by linarith only [hdiv2, hz4]⟩

private lemma cfil_1D_em_mul_div_ub {r t : ℝ} (hr_half : 1 / 2 < r) (hr1 : r < 1) (ht0 : 0 < t) :
    let u := 1 - r
    let Em := Real.exp (-t)
    let E2 := Em ^ 2
    let Su := 1 - Real.exp (-u * t)
    let Du := (2 : ℝ) ^ u - 1
    let Q := E2 * (1 + (1 - u) / 2 * E2)
    let P := 1 + E2 - u * Q
    Real.exp (-t) * cfilHtilde r t / u ≤
      ((1 + Em - 2 * E2 * Em) + (1 - u) / 2 * E2 ^ 2 * (1 - Em) + Du * Q * (1 - Em)) +
      (-2 * Em * (1 + E2) - u * (1 - E2) - u * Q * (1 - 2 * Em) + Du * P * (1 - 2 * Em) +
        (1 + Du) * P * Em * Su) * (Su / u) -
      (Du / u) * (1 + E2) * (1 - Em) := by
  set u := 1 - r
  have hu0 : 0 < u := sub_pos.mpr hr1
  have hr0 : 0 < r := by linarith only [hr_half]
  set Em := Real.exp (-t)
  set E2 := Em ^ 2
  set Su := 1 - Real.exp (-u * t)
  set Du := (2 : ℝ) ^ u - 1
  set Q := E2 * (1 + (1 - u) / 2 * E2)
  set P := 1 + E2 - u * Q
  have hE2_eq : Real.exp (-2 * t) = E2 := by
    dsimp only [E2, Em]; rw [sq, ← Real.exp_add]; congr 1; ring
  have h2r : 2 * (2 : ℝ) ^ (-r) = 1 + Du := by
    dsimp only [Du, u]
    rw [show (1 - r : ℝ) = 1 + -r by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    ring
  have hcoshr := cosh_rpow_ge_half_exp (t := t) hr0.le hr1.le
  have h2c : (1 + Du) * Real.exp (r * t) * P ≤ 2 * (Real.cosh t) ^ r := by
    have hmul := mul_le_mul_of_nonneg_left hcoshr zero_le_two
    have hP_eq : P = 1 + r * Real.exp (-2 * t) - r * (1 - r) / 2 * (Real.exp (-2 * t)) ^ 2 := by
      dsimp only [P, Q, u]; rw [hE2_eq]; ring
    rw [hP_eq]
    have hlhs : 2 * ((2 : ℝ) ^ (-r) * Real.exp (r * t) *
        (1 + r * Real.exp (-2 * t) - r * (1 - r) / 2 * (Real.exp (-2 * t)) ^ 2)) =
        (1 + Du) * Real.exp (r * t) *
          (1 + r * Real.exp (-2 * t) - r * (1 - r) / 2 * (Real.exp (-2 * t)) ^ 2) := by
      linear_combination Real.exp (r * t) *
        (1 + r * Real.exp (-2 * t) - r * (1 - r) / 2 * (Real.exp (-2 * t)) ^ 2) * h2r
    linarith only [hmul, hlhs]
  have he_m_rt : Em * Real.exp (r * t) = 1 - Su := by
    dsimp only [Em, Su]; rw [← Real.exp_add, sub_sub_cancel]; congr 1; dsimp only [u]; ring
  have he_mrt : Real.exp (-(2 - r) * t) = Em * (1 - Su) := by
    dsimp only [Em, Su]; rw [sub_sub_cancel, ← Real.exp_add]; congr 1; dsimp only [u]; ring
  have h1mx_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, ht0]))
  have hH_ub : cfilHtilde r t ≤
      (2 - r) * (Real.exp (r * t) - E2) -
        (r + (1 + Du) * Real.exp (r * t) * P) * (1 - Real.exp (-(2 - r) * t)) := by
    rw [cfilHtilde_def, hE2_eq]
    have hmul := mul_le_mul_of_nonneg_right (by linarith only [h2c] :
      r + (1 + Du) * Real.exp (r * t) * P ≤ r + 2 * (Real.cosh t) ^ r) h1mx_nn
    linarith only [hmul]
  have hEm_mul := mul_le_mul_of_nonneg_left hH_ub (Real.exp_pos (-t)).le
  have hdiv := div_le_div_of_nonneg_right hEm_mul hu0.le
  have hid : Em * ((2 - r) * (Real.exp (r * t) - E2) -
        (r + (1 + Du) * Real.exp (r * t) * P) * (1 - Real.exp (-(2 - r) * t))) =
      u * ((1 + Em - 2 * E2 * Em) + (1 - u) / 2 * E2 ^ 2 * (1 - Em) + Du * Q * (1 - Em)) +
        (-2 * Em * (1 + E2) - u * (1 - E2) - u * Q * (1 - 2 * Em) + Du * P * (1 - 2 * Em) +
          (1 + Du) * P * Em * Su) * Su -
        Du * (1 + E2) * (1 - Em) := by
    have h1 : Em * ((2 - r) * (Real.exp (r * t) - E2) -
          (r + (1 + Du) * Real.exp (r * t) * P) * (1 - Real.exp (-(2 - r) * t))) =
        (1 + u) * ((1 - Su) - Em * E2) -
          ((1 - u) * Em * (1 - Em * (1 - Su)) +
            (1 + Du) * P * (1 - Su) * (1 - Em * (1 - Su))) := by
      have hid1 : Em * ((2 - r) * (Real.exp (r * t) - E2) -
            (r + (1 + Du) * Real.exp (r * t) * P) * (1 - Real.exp (-(2 - r) * t))) =
          (2 - r) * ((1 - Su) - Em * E2) -
            (r * Em * (1 - Em * (1 - Su)) +
              (1 + Du) * P * (1 - Su) * (1 - Em * (1 - Su))) := by
        rw [he_mrt]
        linear_combination ((2 - r) - (1 + Du) * P * (1 - Em * (1 - Su))) * he_m_rt
      rw [hid1, show 2 - r = 1 + u by dsimp only [u]; ring,
        show r = 1 - u by dsimp only [u]; ring]
    rw [h1]
    dsimp only [P, Q, E2]
    ring
  have hdiv_rhs : (u * ((1 + Em - 2 * E2 * Em) + (1 - u) / 2 * E2 ^ 2 * (1 - Em) +
        Du * Q * (1 - Em)) +
      (-2 * Em * (1 + E2) - u * (1 - E2) - u * Q * (1 - 2 * Em) + Du * P * (1 - 2 * Em) +
        (1 + Du) * P * Em * Su) * Su - Du * (1 + E2) * (1 - Em)) / u =
      ((1 + Em - 2 * E2 * Em) + (1 - u) / 2 * E2 ^ 2 * (1 - Em) + Du * Q * (1 - Em)) +
      (-2 * Em * (1 + E2) - u * (1 - E2) - u * Q * (1 - 2 * Em) + Du * P * (1 - 2 * Em) +
        (1 + Du) * P * Em * Su) * (Su / u) -
      (Du / u) * (1 + E2) * (1 - Em) := by field_simp [hu0.ne']
  rw [hid] at hdiv
  exact hdiv.trans_eq hdiv_rhs

private lemma cfilHtilde_1D_box (un ud dud tn td dtd : ℕ) (m_t : ℤ) {r t : ℝ}
    (hud : 0 < ud) (hdud : 0 < dud) (htd : 0 < td) (hdtd : 0 < dtd)
    (hm_t : ((m_t : ℝ) / 576) = -((tn : ℝ) / (td : ℝ)))
    (hun_lo : 0 ≤ (un : ℝ) / (ud : ℝ) - 1 / (dud : ℝ))
    (hun_hi : (un : ℝ) / (ud : ℝ) + 1 / (dud : ℝ) ≤ 1 / 2)
    (htn_lo : 19 / 24 ≤ (tn : ℝ) / (td : ℝ) - 1 / (dtd : ℝ))
    (htn_hi : (tn : ℝ) / (td : ℝ) + 1 / (dtd : ℝ) ≤ 53 / 24)
    (hchk : affUbCheck (ivPt 1 dud) (ivPt 1 dtd) (box1DAff un ud dud tn td dtd m_t) = true)
    (hr_half : 1 / 2 < r) (hr1 : r < 1)
    (hu_box : |(1 - r) - (un : ℝ) / (ud : ℝ)| ≤ 1 / (dud : ℝ))
    (ht_box : |t - (tn : ℝ) / (td : ℝ)| ≤ 1 / (dtd : ℝ)) : cfilHtilde r t ≤ 0 := by
  set u : ℝ := 1 - r
  set u0 : ℝ := (un : ℝ) / (ud : ℝ)
  set t0 : ℝ := (tn : ℝ) / (td : ℝ)
  set δu : ℝ := u - u0
  set δt : ℝ := t - t0
  have hu0_pos : 0 < u := sub_pos.mpr hr1
  have ht_pos : 0 < t := by
    have := (abs_le.mp ht_box).1
    linarith only [htn_lo, this]
  have hdx : ivIn (1 / (dud : ℝ)) (ivPt 1 dud) :=
    ivIn_frac 1 dud hdud _ (by push_cast; rfl)
  have hdy : ivIn (1 / (dtd : ℝ)) (ivPt 1 dtd) :=
    ivIn_frac 1 dtd hdtd _ (by push_cast; rfl)
  have hdx0 : (0 : ℝ) ≤ 1 / (dud : ℝ) := by positivity
  have hdy0 : (0 : ℝ) ≤ 1 / (dtd : ℝ) := by positivity
  have aI1 := affIn_pt (n := 1) (d := 1) one_pos (dx := 1 / (dud : ℝ)) (dy := 1 / (dtd : ℝ))
  have aI2 := affIn_pt (n := 2) (d := 1) one_pos (dx := 1 / (dud : ℝ)) (dy := 1 / (dtd : ℝ))
  have aHalf := affIn_pt (n := 1) (d := 2) (by norm_num)
    (dx := 1 / (dud : ℝ)) (dy := 1 / (dtd : ℝ))
  have aL2 := affIn_iv ivIn_log2 (dx := 1 / (dud : ℝ)) (dy := 1 / (dtd : ℝ))
  have aU0 := affIn_pt (n := (un : ℤ)) (d := ud) hud (dx := 1 / (dud : ℝ)) (dy := 1 / (dtd : ℝ))
  have aT0 := affIn_pt (n := (tn : ℤ)) (d := td) htd (dx := 1 / (dud : ℝ)) (dy := 1 / (dtd : ℝ))
  have aX := affIn_x (1 / (dud : ℝ)) (1 / (dtd : ℝ))
  have aY := affIn_y (1 / (dud : ℝ)) (1 / (dtd : ℝ))
  have aU := affIn_add aU0 aX
  have aT := affIn_add aT0 aY
  have aEm := affIn_mul hdx hdy hdx0 hdy0 (affIn_iv (ivIn_eb m_t))
    (affIn_expZero hdx hdy hdx0 hdy0 (affIn_neg aY))
  have aE2 := affIn_mul hdx hdy hdx0 hdy0 aEm aEm
  have aYut := affIn_mul hdx hdy hdx0 hdy0 aU aT
  have hrs_su : List.Forall₂ ivIn
      [1, -1 / 2, 1 / 6, -1 / 24, 1 / 120, -1 / 720, 1 / 5040]
      [ivPt 1 1, ivPt (-1) 2, ivPt 1 6, ivPt (-1) 24, ivPt 1 120, ivPt (-1) 720,
        ivPt 1 5040] := by
    refine List.Forall₂.cons (ivIn_frac 1 1 one_pos _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac (-1) 2 (by norm_num) _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac 1 6 (by norm_num) _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac (-1) 24 (by norm_num) _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac 1 120 (by norm_num) _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac (-1) 720 (by norm_num) _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac 1 5040 (by norm_num) _ (by norm_num)) List.Forall₂.nil))))))
  have h50k : ivIn (5 / 100000 : ℝ) (50000, 50000) := by
    rw [ivIn_iff]; norm_num
  have apSu := affIn_addErr (affIn_horner hdx hdy hdx0 hdy0 aYut hrs_su) h50k
    fun x y hx hy ↦ by
      have hx' := abs_le.mp hx
      have hy' := abs_le.mp hy
      have hu_nn : 0 ≤ ((un : ℤ) : ℝ) / (ud : ℝ) + x := by
        push_cast at hx' ⊢; linarith only [hun_lo, hx'.1]
      have hu_ub : ((un : ℤ) : ℝ) / (ud : ℝ) + x ≤ 1 / 2 := by
        push_cast at hx' ⊢; linarith only [hun_hi, hx'.2]
      have ht_nn : 0 ≤ ((tn : ℤ) : ℝ) / (td : ℝ) + y := by
        push_cast at hy' ⊢; linarith only [htn_lo, hy'.1]
      have ht_ub : ((tn : ℤ) : ℝ) / (td : ℝ) + y ≤ 53 / 24 := by
        push_cast at hy' ⊢; linarith only [htn_hi, hy'.2]
      have hy_nn : 0 ≤ (((un : ℤ) : ℝ) / (ud : ℝ) + x) *
          (((tn : ℤ) : ℝ) / (td : ℝ) + y) := mul_nonneg hu_nn ht_nn
      have hy_ub : (((un : ℤ) : ℝ) / (ud : ℝ) + x) *
          (((tn : ℤ) : ℝ) / (td : ℝ) + y) ≤ 53 / 48 := by
        nlinarith only [hu_nn, hu_ub, ht_nn, ht_ub]
      exact gSu_err hy_nn hy_ub
  have aSuDivU := affIn_mul hdx hdy hdx0 hdy0 aT apSu
  have aSu := affIn_mul hdx hdy hdx0 hdy0 aU aSuDivU
  have aLu := affIn_mul hdx hdy hdx0 hdy0 aL2 aU
  have hrs_du : List.Forall₂ ivIn [1, 1 / 2, 1 / 6, 1 / 24]
      [ivPt 1 1, ivPt 1 2, ivPt 1 6, ivPt 1 24] :=
    List.Forall₂.cons (ivIn_frac 1 1 one_pos _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac 1 2 (by norm_num) _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac 1 6 (by norm_num) _ (by norm_num))
      (List.Forall₂.cons (ivIn_frac 1 24 (by norm_num) _ (by norm_num)) List.Forall₂.nil)))
  have h160k : ivIn (16 / 100000 : ℝ) (160000, 160000) := by
    rw [ivIn_iff]; norm_num
  have apDu := affIn_addErr (affIn_horner hdx hdy hdx0 hdy0 aLu hrs_du) h160k
    fun x y hx _ ↦ by
      have hx' := abs_le.mp hx
      have hu_nn : 0 ≤ ((un : ℤ) : ℝ) / (ud : ℝ) + x := by
        push_cast at hx' ⊢; linarith only [hun_lo, hx'.1]
      have hu_ub : ((un : ℤ) : ℝ) / (ud : ℝ) + x ≤ 1 / 2 := by
        push_cast at hx' ⊢; linarith only [hun_hi, hx'.2]
      exact gDuLog2_err hu_nn hu_ub
  have aDuDivU := affIn_mul hdx hdy hdx0 hdy0 aL2 apDu
  have aDu := affIn_mul hdx hdy hdx0 hdy0 aU aDuDivU
  have aQ := affIn_mul hdx hdy hdx0 hdy0 aE2
    (affIn_add aI1 (affIn_mul hdx hdy hdx0 hdy0 aHalf
      (affIn_mul hdx hdy hdx0 hdy0 (affIn_sub aI1 aU) aE2)))
  have aP := affIn_sub (affIn_add aI1 aE2) (affIn_mul hdx hdy hdx0 hdy0 aU aQ)
  have aOneMEm := affIn_sub aI1 aEm
  have aOnePE2 := affIn_add aI1 aE2
  have aOneM2Em := affIn_sub aI1 (affIn_mul hdx hdy hdx0 hdy0 aI2 aEm)
  have aTA := affIn_add (affIn_add
      (affIn_sub (affIn_add aI1 aEm)
        (affIn_mul hdx hdy hdx0 hdy0 (affIn_mul hdx hdy hdx0 hdy0 aI2 aE2) aEm))
      (affIn_mul hdx hdy hdx0 hdy0
        (affIn_mul hdx hdy hdx0 hdy0 aHalf (affIn_sub aI1 aU))
        (affIn_mul hdx hdy hdx0 hdy0 (affIn_mul hdx hdy hdx0 hdy0 aE2 aE2) aOneMEm)))
    (affIn_mul hdx hdy hdx0 hdy0 aDu (affIn_mul hdx hdy hdx0 hdy0 aQ aOneMEm))
  have aCSu := affIn_add (affIn_add (affIn_sub (affIn_sub
      (affIn_neg (affIn_mul hdx hdy hdx0 hdy0 (affIn_mul hdx hdy hdx0 hdy0 aI2 aEm) aOnePE2))
      (affIn_mul hdx hdy hdx0 hdy0 aU (affIn_sub aI1 aE2)))
      (affIn_mul hdx hdy hdx0 hdy0 aU (affIn_mul hdx hdy hdx0 hdy0 aQ aOneM2Em)))
      (affIn_mul hdx hdy hdx0 hdy0 aDu (affIn_mul hdx hdy hdx0 hdy0 aP aOneM2Em)))
    (affIn_mul hdx hdy hdx0 hdy0 (affIn_add aI1 aDu)
      (affIn_mul hdx hdy hdx0 hdy0 aP (affIn_mul hdx hdy hdx0 hdy0 aEm aSu)))
  have aTB := affIn_mul hdx hdy hdx0 hdy0 aCSu aSuDivU
  have aTC := affIn_mul hdx hdy hdx0 hdy0 aDuDivU (affIn_mul hdx hdy hdx0 hdy0 aOnePE2 aOneMEm)
  have aExpr := affIn_sub (affIn_add aTA aTB) aTC
  have hle := nonpos_of_affUbCheck hdx hdy hdx0 hdy0 aExpr hchk hu_box ht_box
  have hu_eq : ((un : ℤ) : ℝ) / (ud : ℝ) + δu = u := by dsimp only [δu, u0]; push_cast; ring
  have ht_eq : ((tn : ℤ) : ℝ) / (td : ℝ) + δt = t := by dsimp only [δt, t0]; push_cast; ring
  have h1_eq : (1 : ℤ) / (1 : ℕ) = (1 : ℝ) := by norm_num
  have h2_eq : (2 : ℤ) / (1 : ℕ) = (2 : ℝ) := by norm_num
  have hh_eq : (1 : ℤ) / (2 : ℕ) = (1 / 2 : ℝ) := by norm_num
  have hem_eq : Real.exp ((m_t : ℝ) / 576) * Real.exp (-δt) = Real.exp (-t) := by
    rw [← Real.exp_add, hm_t]; congr 1; dsimp only [δt, t0]; ring
  have hl2_ne : Real.log 2 ≠ 0 := ne_of_gt (by linarith only [log_two_bounds.1])
  have hsu_div : t * gSu (u * t) = (1 - Real.exp (-u * t)) / u := by
    dsimp only [gSu]
    have hut : u * t ≠ 0 := (mul_pos hu0_pos ht_pos).ne'
    rw [ite_eq_right hut]; field_simp [hu0_pos.ne', ht_pos.ne']
  have hsu_eq : u * (t * gSu (u * t)) = 1 - Real.exp (-u * t) := by
    rw [hsu_div, mul_div_cancel₀ _ hu0_pos.ne']
  have hdu_div : Real.log 2 * gDuLog2 u = ((2 : ℝ) ^ u - 1) / u := by
    dsimp only [gDuLog2]
    rw [ite_eq_right hu0_pos.ne']; field_simp [hu0_pos.ne', hl2_ne]
  have hdu_eq : u * (Real.log 2 * gDuLog2 u) = (2 : ℝ) ^ u - 1 := by
    rw [hdu_div, mul_div_cancel₀ _ hu0_pos.ne']
  rw [hu_eq, ht_eq, h1_eq, h2_eq, hh_eq, hem_eq, hsu_eq, hsu_div, hdu_eq, hdu_div] at hle
  have hub := cfil_1D_em_mul_div_ub hr_half hr1 ht_pos
  have hle' :
      ((1 + Real.exp (-t) - 2 * Real.exp (-t) ^ 2 * Real.exp (-t)) +
        (1 - u) / 2 * (Real.exp (-t) ^ 2) ^ 2 * (1 - Real.exp (-t)) +
        ((2 : ℝ) ^ u - 1) * (Real.exp (-t) ^ 2 * (1 + (1 - u) / 2 * Real.exp (-t) ^ 2)) *
          (1 - Real.exp (-t))) +
      (-2 * Real.exp (-t) * (1 + Real.exp (-t) ^ 2) - u * (1 - Real.exp (-t) ^ 2) -
        u * (Real.exp (-t) ^ 2 * (1 + (1 - u) / 2 * Real.exp (-t) ^ 2)) *
          (1 - 2 * Real.exp (-t)) +
        ((2 : ℝ) ^ u - 1) * (1 + Real.exp (-t) ^ 2 -
          u * (Real.exp (-t) ^ 2 * (1 + (1 - u) / 2 * Real.exp (-t) ^ 2))) *
          (1 - 2 * Real.exp (-t)) +
        (1 + ((2 : ℝ) ^ u - 1)) * (1 + Real.exp (-t) ^ 2 -
          u * (Real.exp (-t) ^ 2 * (1 + (1 - u) / 2 * Real.exp (-t) ^ 2))) *
          Real.exp (-t) * (1 - Real.exp (-u * t))) * ((1 - Real.exp (-u * t)) / u) -
      (((2 : ℝ) ^ u - 1) / u) * (1 + Real.exp (-t) ^ 2) * (1 - Real.exp (-t)) ≤ 0 := by
    convert hle using 1; ring
  have hcomb : Real.exp (-t) * cfilHtilde r t / u ≤ 0 := by
    dsimp only at hub
    exact hub.trans hle'
  have hmul := mul_nonpos_of_nonpos_of_nonneg hcomb hu0_pos.le
  rw [div_mul_cancel₀ _ hu0_pos.ne'] at hmul
  exact nonpos_of_mul_nonpos_right hmul (Real.exp_pos (-t))

private lemma cfilHtilde_1D_row (un ud dud : ℕ) {r t : ℝ}
    (hud : 0 < ud) (hdud : 0 < dud)
    (hun_lo : 0 ≤ (un : ℝ) / (ud : ℝ) - 1 / (dud : ℝ))
    (hun_hi : (un : ℝ) / (ud : ℝ) + 1 / (dud : ℝ) ≤ 1 / 2)
    (hchk : row1DOk un ud dud = true)
    (hr_half : 1 / 2 < r) (hr1 : r < 1)
    (hu_box : |(1 - r) - (un : ℝ) / (ud : ℝ)| ≤ 1 / (dud : ℝ))
    (ht0 : 4 / 5 ≤ t) (ht1 : t ≤ 22 / 10) : cfilHtilde r t ≤ 0 := by
  dsimp only [row1DOk] at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hcov, h24⟩, h103⟩, h105⟩
  rcases le_or_gt t (51 / 24) with ht51 | ht51
  · obtain ⟨nt, hmem, ht_box⟩ := covers24Step2_mem (t := t) hcov (by norm_num)
      (by norm_num; linarith only [ht0]) (by norm_num; linarith only [ht51])
    obtain ⟨hnt_lo, hnt_hi⟩ := ts1D_bounds nt hmem
    have hlo : (19 / 24 : ℝ) ≤ (nt : ℝ) / 24 - 1 / 24 := by
      have : (20 : ℝ) ≤ nt := by exact_mod_cast hnt_lo
      linarith only [this]
    have hhi : (nt : ℝ) / 24 + 1 / 24 ≤ 53 / 24 := by
      have : (nt : ℝ) ≤ 50 := by exact_mod_cast hnt_hi
      linarith only [this]
    exact cfilHtilde_1D_box un ud dud nt 24 24 (-((nt : ℤ) * 24)) hud hdud (by norm_num)
      (by norm_num) (by push_cast; ring) hun_lo hun_hi hlo hhi (h24 nt hmem) hr_half hr1
      hu_box (by norm_num; exact ht_box)
  rcases le_or_gt t (104 / 48) with ht104 | ht104
  · exact cfilHtilde_1D_box un ud dud 103 48 48 (-1236) hud hdud (by norm_num) (by norm_num)
      (by norm_num) hun_lo hun_hi (by norm_num) (by norm_num) h103 hr_half hr1 hu_box
      (abs_le.mpr ⟨by norm_num at ht51 ⊢; linarith only [ht51],
        by norm_num at ht104 ⊢; linarith only [ht104]⟩)
  · exact cfilHtilde_1D_box un ud dud 105 48 48 (-1260) hud hdud (by norm_num) (by norm_num)
      (by norm_num) hun_lo hun_hi (by norm_num) (by norm_num) h105 hr_half hr1 hu_box
      (abs_le.mpr ⟨by norm_num at ht104 ⊢; linarith only [ht104],
        by norm_num; linarith only [ht1]⟩)

private lemma cfilHtilde_nonpos_1D {r t : ℝ} (hr_half : 1 / 2 < r) (hr1 : r < 1)
    (ht0 : 4 / 5 ≤ t) (ht1 : t ≤ 22 / 10) : cfilHtilde r t ≤ 0 := by
  set u := 1 - r
  have hu0 : 0 < u := sub_pos.mpr hr1
  have hu1 : u < 1 / 2 := by dsimp only [u]; linarith only [hr_half]
  rcases le_or_gt u (1 / 24) with h1 | h1
  · exact cfilHtilde_1D_row 1 48 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      row1DOk_1_48 hr_half hr1
      (abs_le.mpr ⟨by norm_num; linarith only [hu0], by norm_num; linarith only [h1]⟩) ht0 ht1
  rcases le_or_gt u (1 / 12) with h2 | h2
  · exact cfilHtilde_1D_row 3 48 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      row1DOk_3_48 hr_half hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h1], by norm_num; linarith only [h2]⟩) ht0 ht1
  rcases le_or_gt u (1 / 6) with h3 | h3
  · exact cfilHtilde_1D_row 3 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      row1DOk_3_24 hr_half hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h2], by norm_num; linarith only [h3]⟩) ht0 ht1
  rcases le_or_gt u (1 / 4) with h4 | h4
  · exact cfilHtilde_1D_row 5 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      row1DOk_5_24 hr_half hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h3], by norm_num; linarith only [h4]⟩) ht0 ht1
  rcases le_or_gt u (1 / 3) with h5 | h5
  · exact cfilHtilde_1D_row 7 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      row1DOk_7_24 hr_half hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h4], by norm_num; linarith only [h5]⟩) ht0 ht1
  rcases le_or_gt u (5 / 12) with h6 | h6
  · exact cfilHtilde_1D_row 9 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      row1DOk_9_24 hr_half hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h5], by norm_num; linarith only [h6]⟩) ht0 ht1
  · exact cfilHtilde_1D_row 11 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      row1DOk_11_24 hr_half hr1
      (abs_le.mpr ⟨by norm_num; linarith only [h6], by norm_num; linarith only [hu1]⟩) ht0 ht1

/-- For `r ∈ (0, 1)` and `0 < t ≤ tCut r`, `cfilHtilde r t ≤ 0`. -/
lemma cfilHtilde_nonpos_Ioc_tCut {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht_cut : t ≤ tCut r) : cfilHtilde r t ≤ 0 := by
  rcases le_or_gt t (4 / 5) with ht_sm | ht_sm
  · exact cfilHtilde_nonpos_small hr0 hr1 ht0 ht_sm
  rcases le_or_gt r (1 / 2) with hr_half | hr_half
  · rcases le_or_gt r (1 / 3) with hr13 | hr13
    · rcases le_or_gt t (7 / 2) with ht72 | ht72
      · exact cfilHtilde_nonpos_1C_lo hr0 hr13 ht_sm.le ht72 ht_cut
      · exact cfilHtilde_nonpos_1C_large hr0 hr_half ht72.le ht_cut
    · have h9 : 9 / (10 * r) ≤ 27 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hr13]
      have ht27 : t ≤ 27 / 10 := by
        rwa [tCut_of_le_half hr_half, max_eq_left h9] at ht_cut
      exact cfilHtilde_nonpos_1C_hi hr13.le hr_half ht_sm.le ht27
  · rw [tCut_of_gt_half hr_half] at ht_cut
    exact cfilHtilde_nonpos_1D hr_half hr1 ht_sm.le ht_cut

end

end Papers.arxiv_2510_11443

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.CertifiedOrbits

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Fast Shallow-Depth Scaled Interval Arithmetic for the Cylindrical Kamiyama Map

Kernel-decidable (`decide`) `ScaledInterval` (scale `ivScaleNat = 10 ^ 22`) balanced-tree Taylor
enclosures for `Real.exp` and `Real.tanh` used by
`Papers.arxiv_2509_12943.KamiyamaCylinder.Certifiers`.

## Main declarations

* Balanced interval sum & exponential enclosure: `kcSum4`, `kcExpFast`.
* Fast hyperbolic tangent enclosure & domain check: `kcTanhSmallThr`, `kamiyamaTanhOk`,
  `kcTanhFast`, `kamiyamaTanh_mem_of_ok`.

## Source correspondence

* Specification file: `main.tex`.
* Fast interval evaluator supporting Section 5.1 and Section 5.5 rigorous orbit certifications.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12943

@[expose] public section

/-! ### Section 1: Fast shallow-depth `ScaledInterval` exponential and tanh enclosures -/

/-- Balanced 4-term `ScaledInterval` sum `(a + b) + (c + d)`. -/
def kcSum4 (a b c d : ScaledInterval) : ScaledInterval := (a.add b).add (c.add d)

private lemma kcSum4Mem {A B C D : ScaledInterval} {a b c d : ℝ}
    (ha : A.mem ivScaleNat a) (hb : B.mem ivScaleNat b)
    (hc : C.mem ivScaleNat c) (hd : D.mem ivScaleNat d) :
    (kcSum4 A B C D).mem ivScaleNat ((a + b) + (c + d)) :=
  ScaledInterval.mem_add (ScaledInterval.mem_add ha hb) (ScaledInterval.mem_add hc hd)

/-- Depth-5 balanced degree-22 Taylor enclosure of `Real.exp` on `[-1, 1]`. -/
def kcExpFast (x : ScaledInterval) : ScaledInterval :=
  let one := ScaledInterval.ofInt ivScaleNat 1
  let x2 := x.sq ivScaleNat; let x3 := x2.mul ivScaleNat x; let x4 := x2.sq ivScaleNat
  let x5 := x4.mul ivScaleNat x; let x6 := x4.mul ivScaleNat x2; let x7 := x6.mul ivScaleNat x
  let x8 := x4.sq ivScaleNat; let x9 := x8.mul ivScaleNat x; let x10 := x8.mul ivScaleNat x2
  let x11 := x10.mul ivScaleNat x; let x12 := x8.mul ivScaleNat x4
  let x13 := x12.mul ivScaleNat x; let x14 := x12.mul ivScaleNat x2
  let x15 := x14.mul ivScaleNat x; let x16 := x8.sq ivScaleNat
  let x17 := x16.mul ivScaleNat x; let x18 := x16.mul ivScaleNat x2
  let x19 := x18.mul ivScaleNat x; let x20 := x16.mul ivScaleNat x4
  let x21 := x20.mul ivScaleNat x; let x22 := x20.mul ivScaleNat x2
  let s0 := kcSum4 one x (ivDivNat x2 2) (ivDivNat x3 6)
  let s1 := kcSum4 (ivDivNat x4 24) (ivDivNat x5 120) (ivDivNat x6 720) (ivDivNat x7 5040)
  let s2 := kcSum4 (ivDivNat x8 40320) (ivDivNat x9 362880)
    (ivDivNat x10 3628800) (ivDivNat x11 39916800)
  let s3 := kcSum4 (ivDivNat x12 479001600) (ivDivNat x13 6227020800)
    (ivDivNat x14 87178291200) (ivDivNat x15 1307674368000)
  let s4 := kcSum4 (ivDivNat x16 20922789888000) (ivDivNat x17 355687428096000)
    (ivDivNat x18 6402373705728000) (ivDivNat x19 121645100408832000)
  let s5 := ((ivDivNat x20 2432902008176640000).add
    (ivDivNat x21 51090942171709440000)).add (ivDivNat x22 1124000727777607680000)
  let sum := (s0.add s1).add ((s2.add s3).add (s4.add s5))
  ivWiden sum 1

private lemma kcExpFast_mem {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x)
    (hlo : -ivScale ≤ I.lo) (hhi : I.hi ≤ ivScale) :
    (kcExpFast I).mem ivScaleNat (Real.exp x) := by
  have hS := ivScale_real_pos
  have hx1 : |x| ≤ 1 := abs_le.mpr
    ⟨((le_div_iff₀ hS).mpr (by rw [neg_one_mul]; exact_mod_cast hlo)).trans (ivMem_lo_div_le hx),
     (ivMem_le_hi_div hx).trans ((div_le_iff₀ hS).mpr (by rw [one_mul]; exact_mod_cast hhi))⟩
  have hbd := Real.exp_bound hx1 (n := 23) (by decide)
  have hpow : |x| ^ 23 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
  have hrem : (24 * ivScale : ℤ) ≤ (Nat.factorial 23 * 23 : ℤ) := by decide
  have happrox : |Real.exp x - ∑ m ∈ Finset.range 23, x ^ m / (m.factorial : ℝ)| ≤
      ((1 : ℤ) : ℝ) / ivScale := by
    refine hbd.trans ((mul_le_of_le_one_left (by positivity) hpow).trans ?_)
    rw [div_le_div_iff₀ (by positivity) hS]
    simpa using (by exact_mod_cast hrem : (24 : ℝ) * ivScale ≤ (Nat.factorial 23 * 23 : ℕ))
  let one := ScaledInterval.ofInt ivScaleNat 1
  let x2 := I.sq ivScaleNat; let x3 := x2.mul ivScaleNat I; let x4 := x2.sq ivScaleNat
  let x5 := x4.mul ivScaleNat I; let x6 := x4.mul ivScaleNat x2; let x7 := x6.mul ivScaleNat I
  let x8 := x4.sq ivScaleNat; let x9 := x8.mul ivScaleNat I; let x10 := x8.mul ivScaleNat x2
  let x11 := x10.mul ivScaleNat I; let x12 := x8.mul ivScaleNat x4
  let x13 := x12.mul ivScaleNat I; let x14 := x12.mul ivScaleNat x2
  let x15 := x14.mul ivScaleNat I; let x16 := x8.sq ivScaleNat
  let x17 := x16.mul ivScaleNat I; let x18 := x16.mul ivScaleNat x2
  let x19 := x18.mul ivScaleNat I; let x20 := x16.mul ivScaleNat x4
  let x21 := x20.mul ivScaleNat I; let x22 := x20.mul ivScaleNat x2
  have hone : one.mem ivScaleNat (1 : ℝ) := by
    simpa [one] using ScaledInterval.mem_ofInt ivScaleNat_pos 1
  have pw {n : ℕ} {J : ScaledInterval} (hJ : J.mem ivScaleNat (x ^ n)) :
      (J.mul ivScaleNat I).mem ivScaleNat (x ^ (n + 1)) := by
    rw [pow_succ]; exact ScaledInterval.mem_mul ivScaleNat_pos hJ hx
  have pwa {a b : ℕ} {J K : ScaledInterval} (hJ : J.mem ivScaleNat (x ^ a))
      (hK : K.mem ivScaleNat (x ^ b)) : (J.mul ivScaleNat K).mem ivScaleNat (x ^ (a + b)) := by
    rw [pow_add]; exact ScaledInterval.mem_mul ivScaleNat_pos hJ hK
  have sqw {a : ℕ} {J : ScaledInterval} (hJ : J.mem ivScaleNat (x ^ a)) :
      (J.sq ivScaleNat).mem ivScaleNat (x ^ (a + a)) := by
    rw [← two_mul, pow_mul']; exact ScaledInterval.mem_sq ivScaleNat_pos hJ
  have h2 : x2.mem ivScaleNat (x ^ 2) := ScaledInterval.mem_sq ivScaleNat_pos hx
  have h3 : x3.mem ivScaleNat (x ^ 3) := pw h2
  have h4 : x4.mem ivScaleNat (x ^ 4) := sqw h2; have h5 : x5.mem ivScaleNat (x ^ 5) := pw h4
  have h6 : x6.mem ivScaleNat (x ^ 6) := pwa h4 h2; have h7 : x7.mem ivScaleNat (x ^ 7) := pw h6
  have h8 : x8.mem ivScaleNat (x ^ 8) := sqw h4; have h9 : x9.mem ivScaleNat (x ^ 9) := pw h8
  have h10 : x10.mem ivScaleNat (x ^ 10) := pwa h8 h2
  have h11 : x11.mem ivScaleNat (x ^ 11) := pw h10
  have h12 : x12.mem ivScaleNat (x ^ 12) := pwa h8 h4
  have h13 : x13.mem ivScaleNat (x ^ 13) := pw h12
  have h14 : x14.mem ivScaleNat (x ^ 14) := pwa h12 h2
  have h15 : x15.mem ivScaleNat (x ^ 15) := pw h14
  have h16 : x16.mem ivScaleNat (x ^ 16) := sqw h8
  have h17 : x17.mem ivScaleNat (x ^ 17) := pw h16
  have h18 : x18.mem ivScaleNat (x ^ 18) := pwa h16 h2
  have h19 : x19.mem ivScaleNat (x ^ 19) := pw h18
  have h20 : x20.mem ivScaleNat (x ^ 20) := pwa h16 h4
  have h21 : x21.mem ivScaleNat (x ^ 21) := pw h20
  have h22 : x22.mem ivScaleNat (x ^ 22) := pwa h20 h2
  let s0 := kcSum4 one I (ivDivNat x2 2) (ivDivNat x3 6)
  let s1 := kcSum4 (ivDivNat x4 24) (ivDivNat x5 120) (ivDivNat x6 720) (ivDivNat x7 5040)
  let s2 := kcSum4 (ivDivNat x8 40320) (ivDivNat x9 362880)
    (ivDivNat x10 3628800) (ivDivNat x11 39916800)
  let s3 := kcSum4 (ivDivNat x12 479001600) (ivDivNat x13 6227020800)
    (ivDivNat x14 87178291200) (ivDivNat x15 1307674368000)
  let s4 := kcSum4 (ivDivNat x16 20922789888000) (ivDivNat x17 355687428096000)
    (ivDivNat x18 6402373705728000) (ivDivNat x19 121645100408832000)
  let s5 := ((ivDivNat x20 2432902008176640000).add
    (ivDivNat x21 51090942171709440000)).add (ivDivNat x22 1124000727777607680000)
  have hs0 : s0.mem ivScaleNat ((1 + x) + (x ^ 2 / 2 + x ^ 3 / 6)) :=
    kcSum4Mem hone hx (ivDivNat_mem h2 (by decide)) (ivDivNat_mem h3 (by decide))
  have hs1 : s1.mem ivScaleNat ((x ^ 4 / 24 + x ^ 5 / 120) + (x ^ 6 / 720 + x ^ 7 / 5040)) :=
    kcSum4Mem (ivDivNat_mem h4 (by decide)) (ivDivNat_mem h5 (by decide))
      (ivDivNat_mem h6 (by decide)) (ivDivNat_mem h7 (by decide))
  have hs2 : s2.mem ivScaleNat ((x ^ 8 / 40320 + x ^ 9 / 362880) +
      (x ^ 10 / 3628800 + x ^ 11 / 39916800)) :=
    kcSum4Mem (ivDivNat_mem h8 (by decide)) (ivDivNat_mem h9 (by decide))
      (ivDivNat_mem h10 (by decide)) (ivDivNat_mem h11 (by decide))
  have hs3 : s3.mem ivScaleNat ((x ^ 12 / 479001600 + x ^ 13 / 6227020800) +
      (x ^ 14 / 87178291200 + x ^ 15 / 1307674368000)) :=
    kcSum4Mem (ivDivNat_mem h12 (by decide)) (ivDivNat_mem h13 (by decide))
      (ivDivNat_mem h14 (by decide)) (ivDivNat_mem h15 (by decide))
  have hs4 : s4.mem ivScaleNat ((x ^ 16 / 20922789888000 + x ^ 17 / 355687428096000) +
      (x ^ 18 / 6402373705728000 + x ^ 19 / 121645100408832000)) :=
    kcSum4Mem (ivDivNat_mem h16 (by decide)) (ivDivNat_mem h17 (by decide))
      (ivDivNat_mem h18 (by decide)) (ivDivNat_mem h19 (by decide))
  have hs5 : s5.mem ivScaleNat ((x ^ 20 / 2432902008176640000 + x ^ 21 / 51090942171709440000) +
      x ^ 22 / 1124000727777607680000) :=
    ScaledInterval.mem_add
      (ScaledInterval.mem_add (ivDivNat_mem h20 (by decide)) (ivDivNat_mem h21 (by decide)))
      (ivDivNat_mem h22 (by decide))
  let sum := (s0.add s1).add ((s2.add s3).add (s4.add s5))
  have hsum : sum.mem ivScaleNat (∑ m ∈ Finset.range 23, x ^ m / (m.factorial : ℝ)) := by
    rw [show ∑ m ∈ Finset.range 23, x ^ m / (m.factorial : ℝ) =
      (((1 + x) + (x ^ 2 / 2 + x ^ 3 / 6)) +
        ((x ^ 4 / 24 + x ^ 5 / 120) + (x ^ 6 / 720 + x ^ 7 / 5040))) +
      ((((x ^ 8 / 40320 + x ^ 9 / 362880) + (x ^ 10 / 3628800 + x ^ 11 / 39916800)) +
        ((x ^ 12 / 479001600 + x ^ 13 / 6227020800) +
          (x ^ 14 / 87178291200 + x ^ 15 / 1307674368000))) +
        (((x ^ 16 / 20922789888000 + x ^ 17 / 355687428096000) +
          (x ^ 18 / 6402373705728000 + x ^ 19 / 121645100408832000)) +
          ((x ^ 20 / 2432902008176640000 + x ^ 21 / 51090942171709440000) +
            x ^ 22 / 1124000727777607680000))) by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
        norm_num [Nat.factorial]; ring]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add hs0 hs1)
      (ScaledInterval.mem_add (ScaledInterval.mem_add hs2 hs3) (ScaledInterval.mem_add hs4 hs5))
  exact ivWiden_mem hsum happrox

/-- Small-interval threshold `10 ^ 14` (`|x| ≤ 10^{-8}`) for O(1) `tanh` enclosure. -/
def kcTanhSmallThr : ℤ := 100000000000000

/-- Fast domain check for `kcTanhFast`: `|2 * x| ≤ 1` and valid `div?` denominator. -/
def kamiyamaTanhOk (I : ScaledInterval) : Bool :=
  if I.lo = 0 ∧ I.hi = 0 then true
  else if ivAbsMax I ≤ kcTanhSmallThr then true
  else
    let e := kcExpFast (ivScaleInt 2 I)
    let one := ScaledInterval.ofInt ivScaleNat 1
    decide (-ivScale ≤ 2 * I.lo) && decide (2 * I.hi ≤ ivScale) &&
      ((e.sub one).div? ivScaleNat (e.add one)).isSome

/-- Fast `tanh` enclosure: O(1) `⟨0,0⟩` at zero, `ivWiden I 1` for `|x| ≤ 10^{-8}`, else
`kcExpFast`. -/
def kcTanhFast (I : ScaledInterval) : ScaledInterval :=
  if I.lo = 0 ∧ I.hi = 0 then ⟨0, 0⟩
  else if ivAbsMax I ≤ kcTanhSmallThr then ivWiden I 1
  else
    let e := kcExpFast (ivScaleInt 2 I)
    let one := ScaledInterval.ofInt ivScaleNat 1
    ivDiv (e.sub one) (e.add one)

private lemma abs_tanh_le_abs (t : ℝ) : |Real.tanh t| ≤ |t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.tanh) (s := Set.univ)
    (C := 1) (x := 0) (y := t) (fun u _ ↦ (Real.hasDerivAt_tanh u).differentiableAt)
    (fun u _ ↦ by
      rw [(Real.hasDerivAt_tanh u).deriv, ← Real.one_sub_tanh_sq, Real.norm_eq_abs, abs_le]
      have hsq : Real.tanh u ^ 2 ≤ 1 := by
        nlinarith [abs_lt.mp (Real.abs_tanh_lt_one u), sq_nonneg (Real.tanh u)]
      exact ⟨by linarith [sq_nonneg (Real.tanh u)], by linarith [sq_nonneg (Real.tanh u)]⟩)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simpa [Real.tanh_zero, Real.norm_eq_abs] using h

private lemma abs_tanh_sub_self_le (x : ℝ) : |Real.tanh x - x| ≤ |x| ^ 3 := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ ↦ Real.tanh t - t)
    (s := Set.Icc (-|x|) |x|) (C := x ^ 2) (x := 0) (y := x)
    (fun u _ ↦ (Real.hasDerivAt_tanh u).differentiableAt.sub differentiableAt_id)
    (fun u hu ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.tanh t - t) (-Real.tanh u ^ 2) u := by
        rw [show -Real.tanh u ^ 2 = (1 - Real.tanh u ^ 2) - 1 by ring, Real.one_sub_tanh_sq]
        exact (Real.hasDerivAt_tanh u).sub (hasDerivAt_id u)
      rw [hd.deriv, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _), ← sq_abs (Real.tanh u),
        ← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_tanh_le_abs u).trans (abs_le.mpr hu)) 2)
    (convex_Icc _ _) ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
    ⟨neg_abs_le x, le_abs_self x⟩
  simpa [Real.tanh_zero, Real.norm_eq_abs, pow_succ, sq_abs] using h

/-- Soundness of `kcTanhFast` whenever `kamiyamaTanhOk I = true`. -/
lemma kamiyamaTanh_mem_of_ok {I : ScaledInterval} {z : ℝ} (hz : I.mem ivScaleNat z)
    (hok : kamiyamaTanhOk I = true) : (kcTanhFast I).mem ivScaleNat (Real.tanh z) := by
  dsimp [kamiyamaTanhOk] at hok; dsimp [kcTanhFast]
  split_ifs with h0 hs
  · rw [ScaledInterval.mem_def, h0.1, h0.2] at hz
    have hz0 : z = 0 := by
      have h1 : (0 : ℝ) ≤ z := by simpa using hz.1
      have h2 : z ≤ 0 := by simpa using hz.2
      linarith
    rw [hz0, Real.tanh_zero, ScaledInterval.mem_def]; norm_num
  · have hS := ivScale_real_pos
    have habs : |z| ≤ (kcTanhSmallThr : ℝ) / ivScale := by
      rw [le_div_iff₀ hS, mul_comm]; exact (abs_le_ivAbsMax_of_mem hz).trans (by exact_mod_cast hs)
    have hcub_bd : (kcTanhSmallThr : ℝ) ^ 3 ≤ ivScale ^ 2 := by
      have : (kcTanhSmallThr : ℤ) ^ 3 ≤ ivScale ^ 2 := by decide
      exact_mod_cast this
    have herr : |Real.tanh z - z| ≤ ((1 : ℤ) : ℝ) / ivScale := by
      refine (abs_tanh_sub_self_le z).trans ?_
      have hp : |z| ^ 3 ≤ ((kcTanhSmallThr : ℝ) / ivScale) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg z) habs 3
      refine hp.trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) hS]; push_cast; nlinarith [hS]
    exact ivWiden_mem hz herr
  · split_ifs at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have h2z : (ivScaleInt 2 I).mem ivScaleNat (2 * z) := by
      simpa using ivScaleInt_mem 2 hz
    have he : (kcExpFast (ivScaleInt 2 I)).mem ivScaleNat (Real.exp (2 * z)) :=
      kcExpFast_mem h2z (by simpa [ivScaleInt_def] using hok.1.1)
        (by simpa [ivScaleInt_def] using hok.1.2)
    have hone : (ScaledInterval.ofInt ivScaleNat 1).mem ivScaleNat (1 : ℝ) := by
      simpa using ScaledInterval.mem_ofInt ivScaleNat_pos 1
    have htanh : Real.tanh z = (Real.exp (2 * z) - 1) / (Real.exp (2 * z) + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
        show Real.exp (2 * z) = Real.exp z * Real.exp z by rw [two_mul, Real.exp_add], Real.exp_neg]
      field_simp [(Real.exp_pos z).ne']
    rw [htanh]
    exact ivDiv_mem_of_isSome (ScaledInterval.mem_sub he hone) (ScaledInterval.mem_add he hone)
      hok.2

end

end Papers.arxiv_2509_12943

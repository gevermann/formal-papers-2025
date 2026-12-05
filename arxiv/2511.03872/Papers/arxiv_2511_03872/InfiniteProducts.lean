module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, Clayton McDonald, "Complex
   analytic proofs of two probabilistic theorems", arXiv:2511.03872,
   https://arxiv.org/abs/2511.03872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Papers.arxiv_2511_03872.DiskGreen

/-!
# Infinite Product Identities

This module formalizes Section 5 ("Infinite product identities") of Greg Markowsky and
Clayton McDonald, *Complex analytic proofs of two probabilistic theorems* (`arXiv:2511.03872v1`)
under standard Lean axioms.

Following the paper's exact derivation chain directly from Theorem 3
(`Papers.arxiv_2511_03872.hasSum_diskGreenTerm_of_exp_eq` in `DiskGreen.lean`), we substitute
`a = Complex.exp (-r)` and `z = Complex.exp (-c + b * Complex.I)` (`0 < r`, `0 < c`, `z ≠ a`)
into the doubly-infinite logarithmic series for the unit-disk Green's function and exponentiate
to obtain the mirror infinite product identity over `ℤ`. Setting `b = 0` (`r ≠ c`) yields the
hyperbolic sine ratio identity, taking the limit `c → r` via dominated convergence gives the
real infinite product for `Real.sinh`, and setting `b = Real.pi`, `c = r` yields the real
infinite product for `Real.cosh`. Locally uniform convergence on compact subsets of `ℂ` shows
that both infinite products define entire functions on `ℂ`, so the identity principle extends
both formulas to all `z : ℂ`, and substituting `Complex.sin z = Complex.I * Complex.sinh (-I * z)`
and `Complex.cos z = Complex.cosh (I * z)` yields Euler's infinite products for `sin` and `cos`.

## Main declarations

- `Papers.arxiv_2511_03872.exp_mirror_ne_iff`: characterization of the non-coincidence guard
  `Complex.exp (-c + b * Complex.I) ≠ Complex.exp (-r)` avoiding the singular locus.
- `Papers.arxiv_2511_03872.hasProd_mirror_identity` & `tprod_mirror_identity`: the doubly-infinite
  mirror product identity over `ℤ` for `0 < r`, `0 < c`, and
  `Complex.exp (-c + b * Complex.I) ≠ Complex.exp (-r)`.
- `Papers.arxiv_2511_03872.hasProd_sinh_ratio_identity` & `tprod_sinh_ratio_identity`: the
  `b = 0` specialization expressing the ratio of products over `Set.Ici (1 : ℕ)` via `Real.sinh`.
- `Papers.arxiv_2511_03872.hasProd_sinh_div_real` & `sinh_eq_mul_tprod` (plus `0`-indexed and
  complex variants): the infinite product expansion for `sinh`.
- `Papers.arxiv_2511_03872.hasProd_cosh_real` & `cosh_eq_tprod` (plus `0`-indexed and complex
  variants): the infinite product expansion for `cosh`.
- `Papers.arxiv_2511_03872.sin_eq_mul_tprod` & `cos_eq_tprod` (plus `HasProd`, `0`-indexed, and
  complex variants): Euler's infinite product expansions for `sin` and `cos`.

## Source correspondence

- Mirror infinite product identity: `exp_mirror_ne_iff`,
  `hasProd_mirror_identity`, `tprod_mirror_identity`.
- Hyperbolic sine ratio identity (`b = 0`): `tprod_sinh_ratio_identity`,
  `hasProd_sinh_ratio_identity`.
- Hyperbolic sine infinite product (`c → r` and analytic continuation): `hasProd_sinh_div_real`,
  `sinh_eq_mul_tprod`, `hasProd_sinh_div_real_nat`, `sinh_eq_mul_tprod_nat`,
  `complex_sinh_eq_mul_tprod_nat`, `hasProd_sinh_div_complex_nat`, `hasProd_sinh_div_complex`,
  `complex_sinh_eq_mul_tprod`.
- Hyperbolic cosine infinite product (`b = π`, `c = r` and analytic continuation):
  `cosh_eq_tprod_nat`, `hasProd_cosh_real_nat`, `hasProd_cosh_real`, `cosh_eq_tprod`,
  `complex_cosh_eq_tprod_nat`, `hasProd_cosh_complex_nat`, `hasProd_cosh_complex`,
  `complex_cosh_eq_tprod`.
- Euler sine and cosine infinite products: `hasProd_sin_div_complex`, `complex_sin_eq_mul_tprod`,
  `hasProd_sin_div_complex_nat`, `complex_sin_eq_mul_tprod_nat`, `hasProd_sin_div_real`,
  `sin_eq_mul_tprod`, `hasProd_sin_div_real_nat`, `sin_eq_mul_tprod_nat`, `hasProd_cos_complex`,
  `complex_cos_eq_tprod`, `hasProd_cos_complex_nat`, `complex_cos_eq_tprod_nat`,
  `hasProd_cos_real`, `cos_eq_tprod`, `hasProd_cos_real_nat`, `cos_eq_tprod_nat`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Topology

namespace Papers.arxiv_2511_03872

/-! ### Index equivalences and `ℤ`-splitting helpers -/

private def iciOneEquivNat : Set.Ici (1 : ℕ) ≃ ℕ where
  toFun n := n.1 - 1
  invFun k := ⟨k + 1, by simp⟩
  left_inv n := Subtype.ext (Nat.sub_add_cancel n.2)
  right_inv k := Nat.add_sub_cancel k 1

private lemma iciOneEquivNat_apply (n : Set.Ici (1 : ℕ)) :
    iciOneEquivNat n = n.1 - 1 := rfl

private lemma iciOneEquivNat_symm_coe (k : ℕ) :
    ((iciOneEquivNat.symm k : Set.Ici (1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by
  simp [iciOneEquivNat]

private def iciOneEquivIoiInt : Set.Ici (1 : ℕ) ≃ Set.Ioi (0 : ℤ) where
  toFun n := ⟨(n.1 : ℤ), by have hn : 1 ≤ n.1 := n.2; simp; omega⟩
  invFun m := ⟨m.1.toNat, by have hm : (0 : ℤ) < m.1 := m.2; simp; omega⟩
  left_inv n := Subtype.ext (by simp)
  right_inv m := Subtype.ext (by have hm : (0 : ℤ) < m.1 := m.2; simp; omega)

private lemma iciOneEquivIoiInt_coe (n : Set.Ici (1 : ℕ)) :
    ((iciOneEquivIoiInt n : Set.Ioi (0 : ℤ)) : ℤ) = (n.1 : ℤ) := rfl

private def ioiIntEquivIioInt : Set.Ioi (0 : ℤ) ≃ Set.Iio (0 : ℤ) where
  toFun m := ⟨-m.1, by have hm : (0 : ℤ) < m.1 := m.2; simp; omega⟩
  invFun m := ⟨-m.1, by have hm : m.1 < (0 : ℤ) := m.2; simp; omega⟩
  left_inv m := Subtype.ext (neg_neg m.1)
  right_inv m := Subtype.ext (neg_neg m.1)

private lemma ioiIntEquivIioInt_coe (m : Set.Ioi (0 : ℤ)) :
    ((ioiIntEquivIioInt m : Set.Iio (0 : ℤ)) : ℤ) = -m.1 := rfl

private lemma hasProd_ofReal {ι : Type*} {g : ι → ℝ} {a : ℝ}
    (h : HasProd (fun i ↦ (g i : ℂ)) (a : ℂ)) : HasProd g a := by
  have hRe := (Complex.continuous_re.tendsto (a : ℂ)).comp h
  simpa [HasProd, Function.comp_def, ← Complex.ofReal_prod] using hRe

private lemma tprod_ofReal {ι : Type*} {g : ι → ℝ} (hg : Multipliable g) :
    (∏' i, (g i : ℂ)) = ((∏' i, g i : ℝ) : ℂ) := by
  have h : HasProd (fun i ↦ (g i : ℂ)) ((∏' i, g i : ℝ) : ℂ) := by
    have hC := (Complex.continuous_ofReal.tendsto (∏' i, g i)).comp hg.hasProd
    simpa [HasProd, Function.comp_def, ← Complex.ofReal_prod] using hC
  exact h.tprod_eq

private lemma hasProd_int_split_zero {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {f : ℤ → M} {aPos aNeg : M}
    (hPos : HasProd (fun n : Set.Ioi (0 : ℤ) ↦ f n) aPos)
    (hNeg : HasProd (fun n : Set.Iio (0 : ℤ) ↦ f n) aNeg) :
    HasProd f (f 0 * (aPos * aNeg)) := by
  have hDisj : Disjoint (Set.Ioi (0 : ℤ)) (Set.Iio (0 : ℤ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Ioi] at hx1
    simp only [Set.mem_Iio] at hx2
    omega
  have hUnion : HasProd (fun x : ↑(Set.Ioi (0 : ℤ) ∪ Set.Iio (0 : ℤ)) ↦ f x) (aPos * aNeg) :=
    hPos.mul_disjoint hDisj hNeg
  let hEquiv : ↑({0} : Set ℤ)ᶜ ≃ ↑(Set.Ioi (0 : ℤ) ∪ Set.Iio (0 : ℤ)) :=
    { toFun := fun x ↦ ⟨x.1, by
        rcases lt_trichotomy x.1 0 with h | h | h
        · exact Or.inr h
        · exact False.elim (x.2 h)
        · exact Or.inl h⟩
      invFun := fun x ↦ ⟨x.1, by
        intro h0
        rcases x.2 with h | h <;> simp_all⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hCompl : HasProd (fun x : ↑({0} : Set ℤ)ᶜ ↦ f x) (aPos * aNeg) :=
    (hEquiv.hasProd_iff).mpr hUnion
  exact (hasProd_singleton (0 : ℤ) f).mul_compl hCompl

/-! ### Section 5.1: Mirror Infinite Product Identity -/

private noncomputable def mirrorTerm (r c b : ℝ) (n : ℤ) : ℝ :=
  ((b + 2 * Real.pi * n) ^ 2 + (r + c) ^ 2) / ((b + 2 * Real.pi * n) ^ 2 + (r - c) ^ 2)

private noncomputable def mirrorTarget (r c b : ℝ) : ℝ :=
  ‖(1 - Complex.exp (-r - c + b * Complex.I)) /
    (Complex.exp (-r) - Complex.exp (-c + b * Complex.I))‖ ^ 2

/-- Non-coincidence of `Complex.exp (-c + b * Complex.I)` and `Complex.exp (-r)` is equivalent to
requiring `r ≠ c` or `b` not to be an integer multiple of `2 * Real.pi`, avoiding the singular
locus where `(b + 2 * Real.pi * k) ^ 2 + (r - c) ^ 2 = 0`. -/
theorem exp_mirror_ne_iff {r c b : ℝ} :
    Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ)) ↔
      r ≠ c ∨ ∀ k : ℤ, b + 2 * Real.pi * k ≠ 0 := by
  rw [ne_eq, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨rfl, k, hk⟩ := hcon
    refine h ⟨-k, ?_⟩
    have hb : (b : ℂ) = (-k : ℤ) * (2 * Real.pi) := by
      exact_mod_cast (show b = (-k : ℤ) * (2 * Real.pi) by simp; linarith)
    rw [hb]
    ring
  · rintro h ⟨m, hm⟩
    have hre := congr_arg Complex.re hm
    have him := congr_arg Complex.im hm
    simp at hre him
    rcases h with hrc | hb
    · exact hrc (by linarith)
    · exact hb (-m) (by simp; linarith)

private lemma mirrorDen_pos {r c b : ℝ}
    (hne : Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ))) (n : ℤ) :
    0 < (b + 2 * Real.pi * n) ^ 2 + (r - c) ^ 2 := by
  rcases exp_mirror_ne_iff.mp hne with hrc | hb
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hrc))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hb n)) (sq_nonneg _)

private lemma mirrorTerm_pos {r c b : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hne : Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ))) (n : ℤ) :
    0 < mirrorTerm r c b n :=
  div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (add_pos hr hc)))
    (mirrorDen_pos hne n)

private lemma two_mul_diskGreenTerm_mirror (r c b : ℝ) (n : ℤ) :
    2 * diskGreenTerm (-(r : ℂ)) (-(c : ℂ) + (b : ℂ) * Complex.I) n =
      Real.log (mirrorTerm r c b n) := by
  set w : ℂ := -(c : ℂ) + (b : ℂ) * Complex.I + 2 * Real.pi * n * Complex.I
  have hNumSq : ‖w + starRingEnd ℂ (-(r : ℂ))‖ ^ 2 = (b + 2 * Real.pi * n) ^ 2 + (r + c) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]; ring
  have hDenSq : ‖w - -(r : ℂ)‖ ^ 2 = (b + 2 * Real.pi * n) ^ 2 + (r - c) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]; ring
  rw [diskGreenTerm_def, mirrorTerm]
  have hpow : Real.log ((‖w + starRingEnd ℂ (-(r : ℂ))‖ / ‖w - -(r : ℂ)‖) ^ 2) =
      2 * Real.log (‖w + starRingEnd ℂ (-(r : ℂ))‖ / ‖w - -(r : ℂ)‖) := by
    rw [Real.log_pow]; norm_num
  rw [← hpow, div_pow, hNumSq, hDenSq]

private lemma two_mul_diskGreen_mirror {r c b : ℝ} :
    2 * diskGreen (Complex.exp (-(r : ℂ))) (Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I)) =
      Real.log (mirrorTarget r c b) := by
  have hConj : starRingEnd ℂ (Complex.exp (-(r : ℂ))) = Complex.exp (-(r : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hProd :
      starRingEnd ℂ (Complex.exp (-(r : ℂ))) * Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) =
        Complex.exp (-r - c + b * Complex.I) := by
    rw [hConj, ← Complex.exp_add]; congr 1; ring
  rw [diskGreen_def, mirrorTarget, hProd, ← norm_div, Real.log_pow]; norm_num

private lemma hasSum_log_mirrorTerm {r c b : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hne : Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ))) :
    HasSum (fun n : ℤ ↦ Real.log (mirrorTerm r c b n)) (Real.log (mirrorTarget r c b)) := by
  have ha : Complex.exp (-(r : ℂ)) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    refine ⟨mem_ball_zero_iff.mpr ?_, Complex.exp_ne_zero _⟩
    rw [Complex.norm_exp]
    simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hz : Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    refine ⟨mem_ball_zero_iff.mpr ?_, Complex.exp_ne_zero _⟩
    rw [Complex.norm_exp]
    simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hSum := (hasSum_diskGreenTerm_of_exp_eq ha hz hne rfl rfl).mul_left 2
  rw [two_mul_diskGreen_mirror] at hSum
  exact hSum.congr_fun fun n ↦ (two_mul_diskGreenTerm_mirror r c b n).symm

private lemma mirrorTarget_pos {r c b : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hne : Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ))) :
    0 < mirrorTarget r c b := by
  rw [mirrorTarget]
  have hNum : 1 - Complex.exp (-r - c + b * Complex.I) ≠ 0 := by
    intro h0
    have hnorm := congr_arg norm (sub_eq_zero.mp h0)
    rw [norm_one, Complex.norm_exp] at hnorm
    have hre : (-(r : ℂ) - c + b * Complex.I).re = -(r + c) := by simp; ring
    have hlt : Real.exp (-(r + c)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hre] at hnorm; linarith
  exact sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hNum (sub_ne_zero.mpr hne.symm)))

/-- The mirror infinite product identity over `ℤ` in `HasProd` form (Section 5),
obtained by substituting `a = exp (-r)` and `z = exp (-c + b * I)` (`z ≠ a`) into the unit-disk
Green's function expansion (`hasSum_diskGreenTerm_of_exp_eq`) and exponentiating: for `0 < r`,
`0 < c`, and `Complex.exp (-c + b * Complex.I) ≠ Complex.exp (-r)`,
`HasProd (fun n : ℤ ↦ ((b + 2πn)^2 + (r + c)^2) / ((b + 2πn)^2 + (r - c)^2))`
`‖(1 - exp (-r - c + b * I)) / (exp (-r) - exp (-c + b * I))‖ ^ 2`. -/
theorem hasProd_mirror_identity {r c b : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hne : Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ))) :
    HasProd
      (fun n : ℤ ↦ ((b + 2 * Real.pi * n) ^ 2 + (r + c) ^ 2) /
        ((b + 2 * Real.pi * n) ^ 2 + (r - c) ^ 2))
      (‖(1 - Complex.exp (-r - c + b * Complex.I)) /
        (Complex.exp (-r) - Complex.exp (-c + b * Complex.I))‖ ^ 2) := by
  change HasProd (mirrorTerm r c b) (mirrorTarget r c b)
  have hProd := Real.hasProd_of_hasSum_log (mirrorTerm_pos hr hc hne)
    (hasSum_log_mirrorTerm hr hc hne)
  rwa [Real.exp_log (mirrorTarget_pos hr hc hne)] at hProd

/-- The mirror infinite product identity over `ℤ` in `tprod` form, for `0 < r`, `0 < c`, and
`Complex.exp (-c + b * Complex.I) ≠ Complex.exp (-r)`. -/
theorem tprod_mirror_identity {r c b : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hne : Complex.exp (-(c : ℂ) + (b : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ))) :
    (∏' n : ℤ, ((b + 2 * Real.pi * n) ^ 2 + (r + c) ^ 2) /
        ((b + 2 * Real.pi * n) ^ 2 + (r - c) ^ 2)) =
      ‖(1 - Complex.exp (-r - c + b * Complex.I)) /
        (Complex.exp (-r) - Complex.exp (-c + b * Complex.I))‖ ^ 2 :=
  (hasProd_mirror_identity hr hc hne).tprod_eq

/-! ### Section 5.2: Hyperbolic Sine Ratio Identity (`b = 0`) -/

private lemma real_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

private lemma real_sinh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.sinh x < 0 := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (show x < -x by linarith)]

private lemma real_sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 :=
  (lt_or_gt_of_ne hx).elim (fun h ↦ (real_sinh_neg_of_neg h).ne)
    (fun h ↦ (real_sinh_pos_of_pos h).ne')

private lemma sinh_ratio_target_eq {r c : ℝ} (hrc : r ≠ c) :
    mirrorTarget r c 0 = Real.sinh ((r + c) / 2) ^ 2 / Real.sinh ((r - c) / 2) ^ 2 := by
  have hExpNe : Real.exp (-r) - Real.exp (-c) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_injective.ne (neg_inj.ne.mpr hrc))
  have hSinhNe : Real.sinh ((r - c) / 2) ≠ 0 :=
    real_sinh_ne_zero_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hrc) two_ne_zero)
  have hAlg : (1 - Real.exp (-r - c)) / (Real.exp (-r) - Real.exp (-c)) =
      -(Real.sinh ((r + c) / 2) / Real.sinh ((r - c) / 2)) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have hNum : 1 - Real.exp (-r - c) =
        Real.exp (-(r + c) / 2) * (Real.exp ((r + c) / 2) - Real.exp (-((r + c) / 2))) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add,
        show -(r + c) / 2 + (r + c) / 2 = 0 by ring,
        show -(r + c) / 2 + -((r + c) / 2) = -r - c by ring, Real.exp_zero]
    have hDen : Real.exp (-r) - Real.exp (-c) =
        -Real.exp (-(r + c) / 2) * (Real.exp ((r - c) / 2) - Real.exp (-((r - c) / 2))) := by
      rw [neg_mul, mul_sub, ← Real.exp_add, ← Real.exp_add,
        show -(r + c) / 2 + (r - c) / 2 = -c by ring,
        show -(r + c) / 2 + -((r - c) / 2) = -r by ring]
      ring
    rw [hNum, hDen]
    have hExpPos : Real.exp (-(r + c) / 2) ≠ 0 := Real.exp_ne_zero _
    field_simp
  have hC : (1 - Complex.exp (-r - c + (0 : ℝ) * Complex.I)) /
      (Complex.exp (-r) - Complex.exp (-c + (0 : ℝ) * Complex.I)) =
      (((1 - Real.exp (-r - c)) / (Real.exp (-r) - Real.exp (-c)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    push_cast [Complex.ofReal_exp]; rfl
  rw [mirrorTarget, hC, Complex.norm_real, Real.norm_eq_abs, sq_abs, hAlg, neg_sq, div_pow]

private lemma mirrorTerm_zero_ici_eq (r c : ℝ) (n : Set.Ici (1 : ℕ)) :
    mirrorTerm r c 0 (iciOneEquivIoiInt n) =
      (1 + ((r + c) / (2 * Real.pi * n)) ^ 2) / (1 + ((r - c) / (2 * Real.pi * n)) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by
    have hn : 1 ≤ n.1 := n.2
    exact_mod_cast (by omega : 0 < n.1)
  have h2pi : 2 * Real.pi * (n.1 : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn_pos.ne'
  rw [iciOneEquivIoiInt_coe]
  simp only [mirrorTerm, zero_add, Int.cast_natCast]
  field_simp

/-- The hyperbolic sine ratio identity in `tprod` form (deduced from `b = 0` in the mirror
identity by splitting `ℤ` into `{0}`, `Set.Ioi (0 : ℤ)`, and `Set.Iio (0 : ℤ)`): for `0 < r`,
`0 < c`, and `r ≠ c`, the product over `Set.Ici (1 : ℕ)` satisfies
`((r + c) / 2) ^ 2 / ((r - c) / 2) ^ 2 * (∏' n : Set.Ici (1 : ℕ), ... ) ^ 2 =
  Real.sinh ((r + c) / 2) ^ 2 / Real.sinh ((r - c) / 2) ^ 2`. -/
theorem tprod_sinh_ratio_identity {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hrc : r ≠ c) :
    ((r + c) / 2) ^ 2 / ((r - c) / 2) ^ 2 *
        (∏' n : Set.Ici (1 : ℕ),
          (1 + ((r + c) / (2 * Real.pi * n)) ^ 2) /
            (1 + ((r - c) / (2 * Real.pi * n)) ^ 2)) ^ 2 =
      Real.sinh ((r + c) / 2) ^ 2 / Real.sinh ((r - c) / 2) ^ 2 := by
  have hne : Complex.exp (-(c : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ)) :=
    exp_mirror_ne_iff.mpr (Or.inl hrc)
  have hLogSum := (hasSum_log_mirrorTerm hr hc hne).summable
  have hPosMult : Multipliable (fun n : Set.Ioi (0 : ℤ) ↦ mirrorTerm r c 0 n) :=
    Real.multipliable_of_summable_log (fun n ↦ mirrorTerm_pos hr hc hne n)
      (hLogSum.comp_injective Subtype.val_injective)
  have hNegMult : Multipliable (fun n : Set.Iio (0 : ℤ) ↦ mirrorTerm r c 0 n) :=
    Real.multipliable_of_summable_log (fun n ↦ mirrorTerm_pos hr hc hne n)
      (hLogSum.comp_injective Subtype.val_injective)
  have hTprodZ : (∏' n : ℤ, mirrorTerm r c 0 n) =
      mirrorTerm r c 0 0 * ((∏' n : Set.Ioi (0 : ℤ), mirrorTerm r c 0 n) *
        (∏' n : Set.Iio (0 : ℤ), mirrorTerm r c 0 n)) :=
    (hasProd_int_split_zero hPosMult.hasProd hNegMult.hasProd).tprod_eq
  have hNegEq : (∏' n : Set.Iio (0 : ℤ), mirrorTerm r c 0 n) =
      (∏' n : Set.Ioi (0 : ℤ), mirrorTerm r c 0 n) := by
    refine (ioiIntEquivIioInt.tprod_eq (fun n : Set.Iio (0 : ℤ) ↦ mirrorTerm r c 0 n)).symm.trans
      (tprod_congr fun n ↦ ?_)
    rw [ioiIntEquivIioInt_coe]
    simp only [mirrorTerm, zero_add, Int.cast_neg, mul_neg, neg_sq]
  have hIciEq : (∏' n : Set.Ioi (0 : ℤ), mirrorTerm r c 0 n) =
      ∏' n : Set.Ici (1 : ℕ),
        (1 + ((r + c) / (2 * Real.pi * n)) ^ 2) / (1 + ((r - c) / (2 * Real.pi * n)) ^ 2) :=
    (iciOneEquivIoiInt.tprod_eq (fun n : Set.Ioi (0 : ℤ) ↦ mirrorTerm r c 0 n)).symm.trans
      (tprod_congr (mirrorTerm_zero_ici_eq r c))
  have hZero : mirrorTerm r c 0 0 = ((r + c) / 2) ^ 2 / ((r - c) / 2) ^ 2 := by
    simp only [mirrorTerm, Int.cast_zero, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [div_pow, div_pow, div_div_div_cancel_right₀ (by norm_num)]
  have hMir : (∏' n : ℤ, mirrorTerm r c 0 n) =
      Real.sinh ((r + c) / 2) ^ 2 / Real.sinh ((r - c) / 2) ^ 2 := by
    have h0 := tprod_mirror_identity (r := r) (c := c) (b := 0) hr hc hne
    change (∏' n : ℤ, mirrorTerm r c 0 n) = mirrorTarget r c 0 at h0
    exact h0.trans (sinh_ratio_target_eq hrc)
  rw [← hMir, hTprodZ, hNegEq, ← sq, hIciEq, hZero]

private lemma sinh_div_self_pos {x : ℝ} (hx : x ≠ 0) : 0 < Real.sinh x / x :=
  (lt_or_gt_of_ne hx).elim (fun h ↦ div_pos_of_neg_of_neg (real_sinh_neg_of_neg h) h)
    (fun h ↦ div_pos (real_sinh_pos_of_pos h) h)

/-- The hyperbolic sine ratio identity in `HasProd` form over `Set.Ici (1 : ℕ)` for `0 < r`,
`0 < c`, and `r ≠ c`. -/
theorem hasProd_sinh_ratio_identity {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hrc : r ≠ c) :
    HasProd
      (fun n : Set.Ici (1 : ℕ) ↦
        (1 + ((r + c) / (2 * Real.pi * n)) ^ 2) /
          (1 + ((r - c) / (2 * Real.pi * n)) ^ 2))
      ((Real.sinh ((r + c) / 2) / ((r + c) / 2)) /
        (Real.sinh ((r - c) / 2) / ((r - c) / 2))) := by
  have hne : Complex.exp (-(c : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ)) :=
    exp_mirror_ne_iff.mpr (Or.inl hrc)
  have hMultIoi : Multipliable (fun n : Set.Ioi (0 : ℤ) ↦ mirrorTerm r c 0 n) :=
    Real.multipliable_of_summable_log (fun n ↦ mirrorTerm_pos hr hc hne n)
      ((hasSum_log_mirrorTerm hr hc hne).summable.comp_injective Subtype.val_injective)
  have hMult : Multipliable (fun n : Set.Ici (1 : ℕ) ↦
      (1 + ((r + c) / (2 * Real.pi * n)) ^ 2) / (1 + ((r - c) / (2 * Real.pi * n)) ^ 2)) :=
    (iciOneEquivIoiInt.multipliable_iff.mpr hMultIoi).congr (mirrorTerm_zero_ici_eq r c)
  set P : ℝ := ∏' n : Set.Ici (1 : ℕ),
    (1 + ((r + c) / (2 * Real.pi * n)) ^ 2) / (1 + ((r - c) / (2 * Real.pi * n)) ^ 2)
  set Q : ℝ := (Real.sinh ((r + c) / 2) / ((r + c) / 2)) /
    (Real.sinh ((r - c) / 2) / ((r - c) / 2))
  have hP_nonneg : 0 ≤ P := tprod_nonneg fun _ ↦ by positivity
  have hQ_pos : 0 < Q := div_pos (sinh_div_self_pos (by linarith))
    (sinh_div_self_pos (div_ne_zero (sub_ne_zero.mpr hrc) two_ne_zero))
  have hSq : P ^ 2 = Q ^ 2 := by
    have hId := tprod_sinh_ratio_identity hr hc hrc
    have h1 : (r + c) / 2 ≠ 0 := by linarith
    have h2 : (r - c) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hrc) two_ne_zero
    have hPref : ((r + c) / 2) ^ 2 / ((r - c) / 2) ^ 2 ≠ 0 := by positivity
    rw [← mul_right_inj' hPref]
    calc
      ((r + c) / 2) ^ 2 / ((r - c) / 2) ^ 2 * P ^ 2
          = Real.sinh ((r + c) / 2) ^ 2 / Real.sinh ((r - c) / 2) ^ 2 := hId
      _ = ((r + c) / 2) ^ 2 / ((r - c) / 2) ^ 2 * Q ^ 2 := by dsimp only [Q]; field_simp
  rw [← (sq_eq_sq₀ hP_nonneg hQ_pos.le).mp hSq]
  exact hMult.hasProd

/-! ### Section 5.3: Real Hyperbolic Sine Infinite Product via `c → r` -/

private lemma multipliable_sinh_real (r : ℝ) :
    Multipliable (fun n : Set.Ici (1 : ℕ) ↦ 1 + (r / (Real.pi * n)) ^ 2) := by
  refine multipliable_one_add_of_summable ?_
  have hBase : Summable (fun n : Set.Ici (1 : ℕ) ↦ (r / Real.pi) ^ 2 * (1 / (n.1 : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      Subtype.val_injective).mul_left ((r / Real.pi) ^ 2)
  refine hBase.congr fun n ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  ring

private lemma tendsto_sinh_div_self_zero :
    Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0)
  simpa [Real.sinh_zero, Real.cosh_zero, smul_eq_mul, div_eq_inv_mul] using h

private lemma hasProd_sinh_div_real_of_pos {r : ℝ} (hr : 0 < r) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 + (r / (Real.pi * n)) ^ 2) (Real.sinh r / r) := by
  set c : ℕ → ℝ := fun k ↦ r + r / ((k : ℝ) + 2)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by dsimp only [c]; positivity
  have hc_ne : ∀ k : ℕ, r ≠ c k := fun k ↦ by
    have hpos : 0 < r / ((k : ℝ) + 2) := by positivity
    dsimp only [c]; linarith
  have hc_le : ∀ k : ℕ, c k ≤ 2 * r := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : r / ((k : ℝ) + 2) ≤ r := div_le_self hr.le h1
    dsimp only [c]; linarith
  have hc_lim : Tendsto c atTop (𝓝 r) := by
    have h0 : Tendsto (fun k : ℕ ↦ r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [c] using tendsto_const_nhds.add h0
  have hLHS_lim : Tendsto
      (fun k : ℕ ↦
        (Real.sinh ((r + c k) / 2) / ((r + c k) / 2)) /
          (Real.sinh ((r - c k) / 2) / ((r - c k) / 2)))
      atTop (𝓝 (Real.sinh r / r)) := by
    have hPlus : Tendsto (fun k : ℕ ↦ (r + c k) / 2) atTop (𝓝 r) := by
      simpa [show (r + r) / 2 = r by ring] using
        ((tendsto_const_nhds (x := r)).add hc_lim).div_const 2
    have hNum : Tendsto (fun k : ℕ ↦ Real.sinh ((r + c k) / 2) / ((r + c k) / 2))
        atTop (𝓝 (Real.sinh r / r)) :=
      ((Real.continuous_sinh.tendsto r).comp hPlus).div hPlus hr.ne'
    have hMinus : Tendsto (fun k : ℕ ↦ (r - c k) / 2) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [sub_self] using ((tendsto_const_nhds (x := r)).sub hc_lim).div_const 2
      · refine Eventually.of_forall fun k ↦ ?_
        exact div_ne_zero (sub_ne_zero.mpr (hc_ne k)) two_ne_zero
    have hDen : Tendsto (fun k : ℕ ↦ Real.sinh ((r - c k) / 2) / ((r - c k) / 2))
        atTop (𝓝 1) :=
      tendsto_sinh_div_self_zero.comp hMinus
    simpa only [Pi.div_def, div_one] using hNum.div hDen one_ne_zero
  set f : ℕ → Set.Ici (1 : ℕ) → ℝ := fun k n ↦
    (1 + ((r + c k) / (2 * Real.pi * n)) ^ 2) /
      (1 + ((r - c k) / (2 * Real.pi * n)) ^ 2) - 1
  set bound : Set.Ici (1 : ℕ) → ℝ := fun n ↦
    (2 * r ^ 2 / Real.pi ^ 2) * (1 / (n.1 : ℝ) ^ 2)
  have hSum : Summable bound :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      Subtype.val_injective).mul_left (2 * r ^ 2 / Real.pi ^ 2)
  have hf_eq : ∀ k : ℕ, ∀ n : Set.Ici (1 : ℕ),
      f k n = (r * c k / (Real.pi ^ 2 * (n.1 : ℝ) ^ 2)) /
        (1 + ((r - c k) / (2 * Real.pi * n)) ^ 2) := fun k n ↦ by
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by
      have hn : 1 ≤ n.1 := n.2
      exact_mod_cast (by omega : 0 < n.1)
    have hden_pos : 0 < 1 + ((r - c k) / (2 * Real.pi * n)) ^ 2 := by positivity
    have h2pi : 2 * Real.pi * (n.1 : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn_pos.ne'
    dsimp only [f]
    rw [div_sub_one hden_pos.ne']
    field_simp
    ring
  have hPt : ∀ n : Set.Ici (1 : ℕ),
      Tendsto (fun k : ℕ ↦ f k n) atTop (𝓝 ((r / (Real.pi * n)) ^ 2)) := fun n ↦ by
    have hNum : Tendsto (fun k : ℕ ↦ r * c k / (Real.pi ^ 2 * (n.1 : ℝ) ^ 2))
        atTop (𝓝 ((r / (Real.pi * n)) ^ 2)) := by
      have hEq : r * r / (Real.pi ^ 2 * (n.1 : ℝ) ^ 2) = (r / (Real.pi * n)) ^ 2 := by ring
      rw [← hEq]
      exact (hc_lim.const_mul r).div_const (Real.pi ^ 2 * (n.1 : ℝ) ^ 2)
    have hDen : Tendsto (fun k : ℕ ↦ 1 + ((r - c k) / (2 * Real.pi * n)) ^ 2)
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (r - c k) / (2 * Real.pi * n)) atTop (𝓝 0) := by
        simpa [sub_self] using
          ((tendsto_const_nhds (x := r)).sub hc_lim).div_const (2 * Real.pi * (n.1 : ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h0.pow 2)
    have hDiv : Tendsto (fun k : ℕ ↦ (r * c k / (Real.pi ^ 2 * (n.1 : ℝ) ^ 2)) /
        (1 + ((r - c k) / (2 * Real.pi * n)) ^ 2)) atTop (𝓝 ((r / (Real.pi * n)) ^ 2)) := by
      simpa only [Pi.div_def, div_one] using hNum.div hDen one_ne_zero
    exact hDiv.congr fun k ↦ (hf_eq k n).symm
  have hBound : ∀ᶠ k in atTop, ∀ n : Set.Ici (1 : ℕ), ‖f k n‖ ≤ bound n := by
    refine Eventually.of_forall fun k n ↦ ?_
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by
      have hn : 1 ≤ n.1 := n.2
      exact_mod_cast (by omega : 0 < n.1)
    have hck : 0 < c k := hc_pos k
    have hden_ge : 1 ≤ 1 + ((r - c k) / (2 * Real.pi * n)) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    rw [hf_eq k n, Real.norm_of_nonneg (by positivity)]
    calc
      (r * c k / (Real.pi ^ 2 * (n.1 : ℝ) ^ 2)) / (1 + ((r - c k) / (2 * Real.pi * n)) ^ 2)
          ≤ r * c k / (Real.pi ^ 2 * (n.1 : ℝ) ^ 2) := div_le_self (by positivity) hden_ge
      _ ≤ r * (2 * r) / (Real.pi ^ 2 * (n.1 : ℝ) ^ 2) := by
          gcongr; exact hc_le k
      _ = bound n := by dsimp only [bound]; ring
  have hRHS_lim : Tendsto
      (fun k : ℕ ↦ ∏' n : Set.Ici (1 : ℕ),
        (1 + ((r + c k) / (2 * Real.pi * n)) ^ 2) /
          (1 + ((r - c k) / (2 * Real.pi * n)) ^ 2))
      atTop (𝓝 (∏' n : Set.Ici (1 : ℕ), (1 + (r / (Real.pi * n)) ^ 2))) := by
    have hDom := tendsto_tprod_one_add_of_dominated_convergence hSum hPt hBound
    refine hDom.congr fun k ↦ tprod_congr fun n ↦ ?_
    dsimp only [f]; ring
  have hEqSeq : ∀ k : ℕ,
      (∏' n : Set.Ici (1 : ℕ),
        (1 + ((r + c k) / (2 * Real.pi * n)) ^ 2) /
          (1 + ((r - c k) / (2 * Real.pi * n)) ^ 2)) =
      (Real.sinh ((r + c k) / 2) / ((r + c k) / 2)) /
        (Real.sinh ((r - c k) / 2) / ((r - c k) / 2)) :=
    fun k ↦ (hasProd_sinh_ratio_identity hr (hc_pos k) (hc_ne k)).tprod_eq
  have hVal : (∏' n : Set.Ici (1 : ℕ), (1 + (r / (Real.pi * n)) ^ 2)) = Real.sinh r / r :=
    tendsto_nhds_unique (hRHS_lim.congr hEqSeq) hLHS_lim
  rw [← hVal]
  exact (multipliable_sinh_real r).hasProd

/-- Real hyperbolic sine product in `HasProd` form over `Set.Ici (1 : ℕ)` for `r ≠ 0` (derived
by letting `c → r` in `hasProd_sinh_ratio_identity` and using oddness of `Real.sinh`):
`HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 + (r / (Real.pi * n)) ^ 2) (Real.sinh r / r)`. -/
theorem hasProd_sinh_div_real {r : ℝ} (hr : r ≠ 0) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 + (r / (Real.pi * n)) ^ 2) (Real.sinh r / r) := by
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have h := hasProd_sinh_div_real_of_pos (neg_pos.mpr hr_neg)
    rw [Real.sinh_neg, neg_div_neg_eq] at h
    refine h.congr_fun fun n ↦ ?_
    rw [neg_div, neg_sq]
  · exact hasProd_sinh_div_real_of_pos hr_pos

/-- Real hyperbolic sine product in `tprod` form over `Set.Ici (1 : ℕ)` for all `r : ℝ`:
`Real.sinh r = r * ∏' n : Set.Ici (1 : ℕ), (1 + (r / (Real.pi * n)) ^ 2)`. -/
theorem sinh_eq_mul_tprod (r : ℝ) :
    Real.sinh r = r * ∏' n : Set.Ici (1 : ℕ), (1 + (r / (Real.pi * n)) ^ 2) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [(hasProd_sinh_div_real hr).tprod_eq, mul_div_cancel₀ _ hr]

/-- Real hyperbolic sine product in `HasProd` form over `0`-indexed `ℕ` for `r ≠ 0`. -/
theorem hasProd_sinh_div_real_nat {r : ℝ} (hr : r ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 + (r / (Real.pi * (n + 1))) ^ 2) (Real.sinh r / r) := by
  have h := (iciOneEquivNat.symm.hasProd_iff).mpr (hasProd_sinh_div_real hr)
  refine h.congr_fun fun n ↦ ?_
  rw [Function.comp_apply, iciOneEquivNat_symm_coe]

/-- Real hyperbolic sine product in `tprod` form over `0`-indexed `ℕ` for all `r : ℝ`:
`Real.sinh r = r * ∏' n : ℕ, (1 + (r / (Real.pi * (n + 1))) ^ 2)`. -/
theorem sinh_eq_mul_tprod_nat (r : ℝ) :
    Real.sinh r = r * ∏' n : ℕ, (1 + (r / (Real.pi * (n + 1))) ^ 2) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [(hasProd_sinh_div_real_nat hr).tprod_eq, mul_div_cancel₀ _ hr]

/-! ### Section 5.4: Real Hyperbolic Cosine Infinite Product (`b = π`, `c = r`) -/

private lemma div_pi_add_half_sq_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2 ≤
      4 * (x / Real.pi) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 / 2 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 2 := by positivity
  have hn2 : ((n + 1 : ℕ) : ℝ) / 2 ≤ (n : ℝ) + 1 / 2 := by push_cast; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hDiv : x / (Real.pi * ((n : ℝ) + 1 / 2)) ≤ x / (Real.pi * (((n + 1 : ℕ) : ℝ) / 2)) :=
    div_le_div_of_nonneg_left hx (mul_pos hpi hn1) (mul_le_mul_of_nonneg_left hn2 hpi.le)
  have hSq : (x / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2 ≤
      (x / (Real.pi * (((n + 1 : ℕ) : ℝ) / 2))) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hx (mul_pos hpi hn0).le) hDiv 2
  have hR : (x / (Real.pi * (((n + 1 : ℕ) : ℝ) / 2))) ^ 2 =
      4 * (x / Real.pi) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : x / (Real.pi * (((n + 1 : ℕ) : ℝ) / 2)) =
        2 * (x / Real.pi) * (1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_div_eq_mul_div, mul_comm x 2,
        mul_div_assoc', mul_one, ← mul_div_assoc, div_div]
    rw [h1, mul_pow, mul_pow, div_pow, div_pow, one_pow]
    ring
  exact hSq.trans_eq hR

private lemma multipliable_cosh_real_nat (r : ℝ) :
    Multipliable (fun n : ℕ ↦ 1 + (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) := by
  refine multipliable_one_add_of_summable ?_
  have hBase : Summable
      (fun n : ℕ ↦ 4 * (|r| / Real.pi) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective 1)).mul_left (4 * (|r| / Real.pi) ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hBase
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hSq : (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2 =
      (|r| / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2 := by
    rw [div_pow, div_pow, sq_abs]
  rw [hSq]
  exact div_pi_add_half_sq_le (abs_nonneg r) n

private lemma cosh_mirrorTerm_eq (r : ℝ) (k : ℤ) :
    ((Real.pi + 2 * Real.pi * k) ^ 2 + (r + r) ^ 2) /
      ((Real.pi + 2 * Real.pi * k) ^ 2 + (r - r) ^ 2) =
    1 + (r / (Real.pi * ((k : ℝ) + 1 / 2))) ^ 2 := by
  have hk : (k : ℝ) + 1 / 2 ≠ 0 := by
    intro hk0
    have hk1 : (2 * k + 1 : ℤ) = 0 := by
      have hk2 : (2 * (k : ℝ) + 1 : ℝ) = 0 := by linarith
      exact_mod_cast hk2
    omega
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : Real.pi + 2 * Real.pi * (k : ℝ) = 2 * (Real.pi * ((k : ℝ) + 1 / 2)) := by ring
  have h2 : Real.pi * ((k : ℝ) + 1 / 2) ≠ 0 := mul_ne_zero hpi hk
  have hZero : (r - r) ^ 2 = 0 := by ring
  rw [hZero, add_zero, h1]
  have h3 : (2 * (Real.pi * ((k : ℝ) + 1 / 2))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero h2)
  rw [add_div, div_self h3, show r + r = 2 * r by ring, div_pow, mul_pow, mul_pow,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ^ 2 ≠ 0)]

private lemma cosh_mirrorTarget_eq (r : ℝ) :
    ‖(1 - Complex.exp (-r - r + Real.pi * Complex.I)) /
      (Complex.exp (-r) - Complex.exp (-r + Real.pi * Complex.I))‖ ^ 2 = Real.cosh r ^ 2 := by
  have h1 : Complex.exp (-r - r + Real.pi * Complex.I) = -Complex.exp (-2 * r) := by
    rw [show -(r : ℂ) - r + Real.pi * Complex.I = -2 * r + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h2 : Complex.exp (-r + Real.pi * Complex.I) = -Complex.exp (-r) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [h1, h2]
  have hNum : (1 - -Complex.exp (-2 * (r : ℂ))) =
      Complex.exp (-r) * (Complex.exp r + Complex.exp (-r)) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    ring_nf
  have hDen : Complex.exp (-(r : ℂ)) - -Complex.exp (-r) = Complex.exp (-r) * 2 := by ring
  have hC : (1 - -Complex.exp (-2 * r)) / (Complex.exp (-r) - -Complex.exp (-r)) =
      ((Real.cosh r : ℝ) : ℂ) := by
    rw [hNum, hDen, mul_div_mul_left _ _ (Complex.exp_ne_zero _), Real.cosh_eq]
    push_cast
    rfl
  rw [hC, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma cosh_eq_tprod_nat_of_pos {r : ℝ} (hr : 0 < r) :
    Real.cosh r = ∏' n : ℕ, (1 + (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) := by
  let g : ℤ → ℝ := fun k ↦ 1 + (r / (Real.pi * ((k : ℝ) + 1 / 2))) ^ 2
  have hne : Complex.exp (-(r : ℂ) + (Real.pi : ℂ) * Complex.I) ≠ Complex.exp (-(r : ℂ)) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    intro h
    have h2 : (2 : ℂ) * Complex.exp (-(r : ℂ)) = 0 := by linear_combination -h
    exact Complex.exp_ne_zero _ ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hMir := tprod_mirror_identity (r := r) (c := r) (b := Real.pi) hr hr hne
  have hSymm : ∀ n : ℕ, g (-(n + 1 : ℕ)) = g n := fun n ↦ by
    dsimp only [g]
    have hEq : Real.pi * (((-(n + 1 : ℕ) : ℤ) : ℝ) + 1 / 2) =
        -(Real.pi * (((n : ℤ) : ℝ) + 1 / 2)) := by push_cast; ring
    rw [hEq, div_neg, neg_sq]
  have hMultPos : Multipliable (fun n : ℕ ↦ g n) := multipliable_cosh_real_nat r
  have hMultNeg : Multipliable (fun n : ℕ ↦ g (-(n + 1 : ℕ))) :=
    hMultPos.congr fun n ↦ (hSymm n).symm
  have hSplit : ∏' k : ℤ, g k = (∏' n : ℕ, g n) * ∏' n : ℕ, g (-(n + 1 : ℕ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using tprod_of_nat_of_neg_add_one hMultPos hMultNeg
  have hMir' : (∏' k : ℤ, g k) = Real.cosh r ^ 2 :=
    (tprod_congr (cosh_mirrorTerm_eq r)).symm.trans (hMir.trans (cosh_mirrorTarget_eq r))
  have hProdSq : (∏' k : ℤ, g k) = (∏' n : ℕ, g n) ^ 2 := by
    rw [hSplit, tprod_congr hSymm, sq]
  have hNonneg : 0 ≤ ∏' n : ℕ, g n :=
    tprod_nonneg fun _ ↦ add_nonneg zero_le_one (sq_nonneg _)
  exact (sq_eq_sq₀ (Real.cosh_pos r).le hNonneg).mp (hMir'.symm.trans hProdSq)

/-- Real hyperbolic cosine product in `tprod` form over `0`-indexed `ℕ` for all `r : ℝ` (derived
from `b = π, c = r` in the mirror identity):
`Real.cosh r = ∏' n : ℕ, (1 + (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2)`. -/
theorem cosh_eq_tprod_nat (r : ℝ) :
    Real.cosh r = ∏' n : ℕ, (1 + (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have h := cosh_eq_tprod_nat_of_pos (neg_pos.mpr hr_neg)
    rw [Real.cosh_neg] at h
    refine h.trans (tprod_congr fun n ↦ ?_)
    rw [neg_div, neg_sq]
  · simp
  · exact cosh_eq_tprod_nat_of_pos hr_pos

/-- Real hyperbolic cosine product in `HasProd` form over `0`-indexed `ℕ` for all `r : ℝ`. -/
theorem hasProd_cosh_real_nat (r : ℝ) :
    HasProd (fun n : ℕ ↦ 1 + (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) (Real.cosh r) := by
  rw [cosh_eq_tprod_nat r]
  exact (multipliable_cosh_real_nat r).hasProd

/-- Real hyperbolic cosine product in `HasProd` form over `Set.Ici (1 : ℕ)` for all `r : ℝ`:
`HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 + (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2) (Real.cosh r)`. -/
theorem hasProd_cosh_real (r : ℝ) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 + (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)
      (Real.cosh r) := by
  have h := (iciOneEquivNat.hasProd_iff).mpr (hasProd_cosh_real_nat r)
  refine h.congr_fun fun n ↦ ?_
  have hn : 1 ≤ n.1 := n.2
  have hSub : ((n.1 - 1 : ℕ) : ℝ) + 1 / 2 = (n.1 : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [Function.comp_apply, iciOneEquivNat_apply, hSub]

/-- Real hyperbolic cosine product in `tprod` form over `Set.Ici (1 : ℕ)` for all `r : ℝ`:
`Real.cosh r = ∏' n : Set.Ici (1 : ℕ), (1 + (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)`. -/
theorem cosh_eq_tprod (r : ℝ) :
    Real.cosh r = ∏' n : Set.Ici (1 : ℕ), (1 + (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2) :=
  (hasProd_cosh_real r).tprod_eq.symm

/-! ### Section 5.5: Analytic Continuation to `ℂ` via Uniform Convergence & Identity Principle -/

private lemma analyticOnNhd_tprod_one_add_mul_sq {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∏' n : ℕ, (1 + c n * z ^ 2)) Set.univ := by
  let P : ℕ → ℂ → ℂ := fun N z ↦ ∏ n ∈ Finset.range N, (1 + c n * z ^ 2)
  let f : ℂ → ℂ := fun z ↦ ∏' n : ℕ, (1 + c n * z ^ 2)
  have hlim_z : ∀ z : ℂ, Tendsto (fun N ↦ P N z) atTop (𝓝 (f z)) := fun z ↦ by
    have hsum : Summable (fun n ↦ ‖c n * z ^ 2‖) := by
      simpa only [norm_mul, norm_pow] using hc.mul_right (‖z‖ ^ 2)
    have hmult : Multipliable (fun n ↦ 1 + c n * z ^ 2) := multipliable_one_add_of_summable hsum
    exact hmult.hasProd_iff_tendsto_nat.mp hmult.hasProd
  have hUnif : ∀ M : ℝ, TendstoUniformlyOn P f atTop (Metric.closedBall (0 : ℂ) M) := by
    intro M
    set S : ℝ := ∑' n : ℕ, ‖c n‖
    set B : ℝ := Real.exp (M ^ 2 * S)
    set tail : ℕ → ℝ := fun N ↦ S - ∑ n ∈ Finset.range N, ‖c n‖
    have hdist_le : ∀ z ∈ Metric.closedBall (0 : ℂ) M, ∀ N : ℕ,
        ‖f z - P N z‖ ≤ B * (Real.exp (M ^ 2 * tail N) - 1) := by
      intro z hz_mem N
      have hz2 : ‖z‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz_mem) 2
      have hP_le : ‖P N z‖ ≤ B := by
        have h1 := Finset.norm_prod_one_add_sub_one_le (Finset.range N) (fun n ↦ c n * z ^ 2)
        have htri : ‖P N z‖ ≤ ‖P N z - 1‖ + 1 := by
          simpa using norm_add_le (P N z - 1) 1
        have hsum_le : (∑ n ∈ Finset.range N, ‖c n * z ^ 2‖) ≤ M ^ 2 * S := by
          calc
            (∑ n ∈ Finset.range N, ‖c n * z ^ 2‖)
                = (∑ n ∈ Finset.range N, ‖c n‖) * ‖z‖ ^ 2 := by
                  simp only [norm_mul, norm_pow, ← Finset.sum_mul]
            _ ≤ S * M ^ 2 := mul_le_mul
                (hc.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _))
                hz2 (sq_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
            _ = M ^ 2 * S := mul_comm _ _
        calc
          ‖P N z‖ ≤ ‖P N z - 1‖ + 1 := htri
          _ ≤ Real.exp (∑ n ∈ Finset.range N, ‖c n * z ^ 2‖) := by linarith
          _ ≤ B := Real.exp_le_exp.mpr hsum_le
      have hdiff_le : ∀ K : ℕ, N ≤ K →
          ‖P K z - P N z‖ ≤ B * (Real.exp (M ^ 2 * tail N) - 1) := fun K hNK ↦ by
        have hsub : P K z - P N z =
            P N z * ((∏ n ∈ Finset.Ico N K, (1 + c n * z ^ 2)) - 1) := by
          rw [show P K z = P N z * ∏ n ∈ Finset.Ico N K, (1 + c n * z ^ 2) from
            (Finset.prod_range_mul_prod_Ico (fun n ↦ 1 + c n * z ^ 2) hNK).symm]; ring
        rw [hsub, norm_mul]
        have htail_sum : (∑ n ∈ Finset.Ico N K, ‖c n‖) ≤ tail N := by
          have hadd := Finset.sum_range_add_sum_Ico (fun n ↦ ‖c n‖) hNK
          have hK_le := hc.sum_le_tsum (Finset.range K) (fun _ _ ↦ norm_nonneg _)
          dsimp only [tail, S]; linarith
        have htail_nonneg : 0 ≤ tail N :=
          sub_nonneg.mpr (hc.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _))
        have hIco_sum : (∑ n ∈ Finset.Ico N K, ‖c n * z ^ 2‖) ≤ M ^ 2 * tail N := by
          calc
            (∑ n ∈ Finset.Ico N K, ‖c n * z ^ 2‖)
                = (∑ n ∈ Finset.Ico N K, ‖c n‖) * ‖z‖ ^ 2 := by
                  simp only [norm_mul, norm_pow, ← Finset.sum_mul]
            _ ≤ tail N * M ^ 2 := mul_le_mul htail_sum hz2 (sq_nonneg _) htail_nonneg
            _ = M ^ 2 * tail N := mul_comm _ _
        have h2 := (Finset.norm_prod_one_add_sub_one_le (Finset.Ico N K)
          (fun n ↦ c n * z ^ 2)).trans (sub_le_sub_right (Real.exp_le_exp.mpr hIco_sum) 1)
        exact mul_le_mul hP_le h2 (norm_nonneg _) (Real.exp_pos _).le
      exact le_of_tendsto (((hlim_z z).sub tendsto_const_nhds).norm)
        (eventually_atTop.mpr ⟨N, hdiff_le⟩)
    have htail_lim : Tendsto tail atTop (𝓝 0) := by
      simpa [tail, S] using (tendsto_const_nhds (x := S)).sub hc.hasSum.tendsto_sum_nat
    have hbound_lim : Tendsto (fun N ↦ B * (Real.exp (M ^ 2 * tail N) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ M ^ 2 * tail N) atTop (𝓝 0) := by
        simpa using htail_lim.const_mul (M ^ 2)
      have h2 : Tendsto (fun N ↦ Real.exp (M ^ 2 * tail N) - 1) atTop (𝓝 0) := by
        simpa using
          ((Real.continuous_exp.tendsto 0).comp h1).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using h2.const_mul B
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp hbound_lim).2 ε hε] with N hN z hz
    rw [dist_eq_norm]
    exact (hdist_le z hz N).trans_lt hN
  have hLoc : TendstoLocallyUniformlyOn P f atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact (hUnif M).mono hM
  have hDiff : ∀ N : ℕ, DifferentiableOn ℂ (P N) Set.univ := fun N ↦ by
    refine Differentiable.differentiableOn ?_; dsimp only [P]; fun_prop
  exact (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    (hLoc.differentiableOn (Eventually.of_forall hDiff) isOpen_univ)

private lemma eq_of_analyticOnNhd_univ_of_eq_real {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hreal : ∀ r : ℝ, f (r : ℂ) = g (r : ℂ)) :
    ∀ z : ℂ, f z = g z := by
  let u : ℕ → ℂ := fun n ↦ (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
  have hu_lim : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity))
    have h0R : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [u, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0R
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu_lim hU)
    exact ⟨u N, hN N le_rfl, hreal _⟩
  exact fun z ↦ hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z)

private lemma summable_norm_inv_pi_add_one_sq :
    Summable (fun n : ℕ ↦ ‖(1 : ℂ) / ((Real.pi : ℂ) * ((n : ℂ) + 1)) ^ 2‖) := by
  have hBase : Summable (fun n : ℕ ↦ (1 / Real.pi ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective 1)).mul_left (1 / Real.pi ^ 2)
  refine hBase.congr fun n ↦ ?_
  simp only [norm_div, norm_one, norm_pow]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hNorm : ‖(Real.pi : ℂ) * ((n : ℂ) + 1)‖ = Real.pi * ((n : ℝ) + 1) := by
    have hEq : (Real.pi : ℂ) * ((n : ℂ) + 1) = ((Real.pi * ((n : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos Real.pi_pos h1)]
  have hCast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hNorm, hCast]
  field_simp

private lemma multipliable_sinh_complex_nat (z : ℂ) :
    Multipliable (fun n : ℕ ↦ 1 + (z / (Real.pi * (n + 1))) ^ 2) := by
  refine multipliable_one_add_of_summable ?_
  refine (summable_norm_inv_pi_add_one_sq.mul_right (‖z‖ ^ 2)).congr fun n ↦ ?_
  simp only [norm_div, norm_one, norm_pow]
  ring

private lemma multipliable_sinh_real_nat (r : ℝ) :
    Multipliable (fun n : ℕ ↦ 1 + (r / (Real.pi * (n + 1))) ^ 2) := by
  refine (iciOneEquivNat.symm.multipliable_iff.mpr (multipliable_sinh_real r)).congr fun n ↦ ?_
  rw [Function.comp_apply, iciOneEquivNat_symm_coe]

/-- Complex hyperbolic sine product in `tprod` form over `0`-indexed `ℕ` for all `z : ℂ`
(extended from `sinh_eq_mul_tprod_nat` via locally uniform convergence and the identity principle):
`Complex.sinh z = z * ∏' n : ℕ, (1 + (z / (Real.pi * (n + 1))) ^ 2)`. -/
theorem complex_sinh_eq_mul_tprod_nat (z : ℂ) :
    Complex.sinh z = z * ∏' n : ℕ, (1 + (z / (Real.pi * (n + 1))) ^ 2) := by
  have hProdEq :
      (fun w : ℂ ↦ ∏' n : ℕ, (1 + ((1 : ℂ) / ((Real.pi : ℂ) * ((n : ℂ) + 1)) ^ 2) * w ^ 2)) =
      (fun w : ℂ ↦ ∏' n : ℕ, (1 + (w / (Real.pi * (n + 1))) ^ 2)) :=
    funext fun w ↦ tprod_congr fun n ↦ by rw [div_pow]; ring
  have hProdAna : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∏' n : ℕ, (1 + (w / (Real.pi * (n + 1))) ^ 2)) Set.univ := by
    rw [← hProdEq]
    exact analyticOnNhd_tprod_one_add_mul_sq summable_norm_inv_pi_add_one_sq
  have hLHS_ana : AnalyticOnNhd ℂ Complex.sinh Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      Complex.differentiable_sinh.differentiableOn
  refine eq_of_analyticOnNhd_univ_of_eq_real hLHS_ana (analyticOnNhd_id.mul hProdAna) (fun r ↦ ?_) z
  rw [← Complex.ofReal_sinh, sinh_eq_mul_tprod_nat r, Complex.ofReal_mul,
    ← tprod_ofReal (multipliable_sinh_real_nat r)]
  congr 1
  refine tprod_congr fun n ↦ ?_
  push_cast; rfl

/-- Complex hyperbolic sine product in `HasProd` form over `0`-indexed `ℕ` for `z ≠ 0`. -/
theorem hasProd_sinh_div_complex_nat {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 + (z / (Real.pi * (n + 1))) ^ 2) (Complex.sinh z / z) := by
  have hEq : (∏' n : ℕ, (1 + (z / (Real.pi * (n + 1))) ^ 2)) = Complex.sinh z / z := by
    rw [complex_sinh_eq_mul_tprod_nat z, mul_div_cancel_left₀ _ hz]
  rw [← hEq]
  exact (multipliable_sinh_complex_nat z).hasProd

/-- Complex hyperbolic sine product in `HasProd` form over `Set.Ici (1 : ℕ)` for `z ≠ 0`. -/
theorem hasProd_sinh_div_complex {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 + (z / (Real.pi * n)) ^ 2) (Complex.sinh z / z) := by
  have h := (iciOneEquivNat.hasProd_iff).mpr (hasProd_sinh_div_complex_nat hz)
  refine h.congr_fun fun n ↦ ?_
  have hn : 1 ≤ n.1 := n.2
  rw [Function.comp_apply, iciOneEquivNat_apply]
  congr 3; rw [Nat.cast_sub hn, Nat.cast_one]; ring

/-- Complex hyperbolic sine product in `tprod` form over `Set.Ici (1 : ℕ)` for all `z : ℂ`:
`Complex.sinh z = z * ∏' n : Set.Ici (1 : ℕ), (1 + (z / (Real.pi * n)) ^ 2)`. -/
theorem complex_sinh_eq_mul_tprod (z : ℂ) :
    Complex.sinh z = z * ∏' n : Set.Ici (1 : ℕ), (1 + (z / (Real.pi * n)) ^ 2) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [(hasProd_sinh_div_complex hz).tprod_eq, mul_div_cancel₀ _ hz]

private lemma summable_norm_inv_pi_add_half_sq :
    Summable (fun n : ℕ ↦ ‖(1 : ℂ) / ((Real.pi : ℂ) * ((n : ℝ) + 1 / 2)) ^ 2‖) := by
  have hBase : Summable
      (fun n : ℕ ↦ 4 * (1 / Real.pi) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective 1)).mul_left (4 * (1 / Real.pi) ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hBase
  simp only [norm_div, norm_one, norm_pow]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hNorm : ‖(Real.pi : ℂ) * ((n : ℝ) + 1 / 2)‖ = Real.pi * ((n : ℝ) + 1 / 2) := by
    have hEq : (Real.pi : ℂ) * ((n : ℝ) + 1 / 2) =
        ((Real.pi * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos Real.pi_pos hn1)]
  rw [hNorm, ← one_div_pow]
  exact div_pi_add_half_sq_le zero_le_one n

private lemma multipliable_cosh_complex_nat (z : ℂ) :
    Multipliable (fun n : ℕ ↦ 1 + (z / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) := by
  refine multipliable_one_add_of_summable ?_
  refine (summable_norm_inv_pi_add_half_sq.mul_right (‖z‖ ^ 2)).congr fun n ↦ ?_
  simp only [norm_div, norm_one, norm_pow]
  ring

/-- Complex hyperbolic cosine product in `tprod` form over `0`-indexed `ℕ` for all `z : ℂ`
(extended from `cosh_eq_tprod_nat` via locally uniform convergence and the identity principle):
`Complex.cosh z = ∏' n : ℕ, (1 + (z / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2)`. -/
theorem complex_cosh_eq_tprod_nat (z : ℂ) :
    Complex.cosh z = ∏' n : ℕ, (1 + (z / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) := by
  have hProdEq :
      (fun w : ℂ ↦ ∏' n : ℕ, (1 + ((1 : ℂ) / ((Real.pi : ℂ) * ((n : ℝ) + 1 / 2)) ^ 2) * w ^ 2)) =
      (fun w : ℂ ↦ ∏' n : ℕ, (1 + (w / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2)) :=
    funext fun w ↦ tprod_congr fun n ↦ by rw [div_pow]; ring
  have hRHS_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∏' n : ℕ, (1 + (w / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2)) Set.univ := by
    rw [← hProdEq]
    exact analyticOnNhd_tprod_one_add_mul_sq summable_norm_inv_pi_add_half_sq
  have hLHS_ana : AnalyticOnNhd ℂ Complex.cosh Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      Complex.differentiable_cosh.differentiableOn
  refine eq_of_analyticOnNhd_univ_of_eq_real hLHS_ana hRHS_ana (fun r ↦ ?_) z
  rw [← Complex.ofReal_cosh, cosh_eq_tprod_nat r, ← tprod_ofReal (multipliable_cosh_real_nat r)]
  refine tprod_congr fun n ↦ ?_
  push_cast; rfl

/-- Complex hyperbolic cosine product in `HasProd` form over `0`-indexed `ℕ` for all `z : ℂ`. -/
theorem hasProd_cosh_complex_nat (z : ℂ) :
    HasProd (fun n : ℕ ↦ 1 + (z / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) (Complex.cosh z) := by
  rw [complex_cosh_eq_tprod_nat z]
  exact (multipliable_cosh_complex_nat z).hasProd

/-- Complex hyperbolic cosine product in `HasProd` form over `Set.Ici (1 : ℕ)` for all `z : ℂ`. -/
theorem hasProd_cosh_complex (z : ℂ) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 + (z / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)
      (Complex.cosh z) := by
  have h := (iciOneEquivNat.hasProd_iff).mpr (hasProd_cosh_complex_nat z)
  refine h.congr_fun fun n ↦ ?_
  have hn : 1 ≤ n.1 := n.2
  have hDen : ((Real.pi : ℂ) * ((n : ℝ) - 1 / 2)) =
      (Real.pi : ℂ) * (((n.1 - 1 : ℕ) : ℝ) + 1 / 2) := by
    have hSub : (((n.1 - 1 : ℕ) : ℝ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      push_cast
      rfl
    rw [hSub, Complex.ofReal_natCast]
    ring
  rw [Function.comp_apply, iciOneEquivNat_apply, hDen]

/-- Complex hyperbolic cosine product in `tprod` form over `Set.Ici (1 : ℕ)` for all `z : ℂ`:
`Complex.cosh z = ∏' n : Set.Ici (1 : ℕ), (1 + (z / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)`. -/
theorem complex_cosh_eq_tprod (z : ℂ) :
    Complex.cosh z = ∏' n : Set.Ici (1 : ℕ), (1 + (z / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2) :=
  (hasProd_cosh_complex z).tprod_eq.symm

/-! ### Section 5.6: Euler Sine and Cosine Infinite Products -/

private lemma complex_sin_eq_I_mul_sinh (z : ℂ) :
    Complex.sin z = Complex.I * Complex.sinh (-Complex.I * z) := by
  rw [Complex.sin, Complex.sinh]
  ring_nf

private lemma complex_cos_eq_cosh_I_mul (z : ℂ) :
    Complex.cos z = Complex.cosh (Complex.I * z) := by
  rw [Complex.cos, Complex.cosh]
  ring_nf

/-- Euler's complex sine product in `HasProd` form over `Set.Ici (1 : ℕ)` for `z ≠ 0` (derived
from `Complex.sin z = Complex.I * Complex.sinh (-Complex.I * z)`). -/
theorem hasProd_sin_div_complex {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 - (z / (Real.pi * n)) ^ 2) (Complex.sin z / z) := by
  have hIz : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  have h := hasProd_sinh_div_complex hIz
  have hEqVal : Complex.sinh (-Complex.I * z) / (-Complex.I * z) = Complex.sin z / z := by
    rw [← mul_div_mul_left _ _ Complex.I_ne_zero, ← complex_sin_eq_I_mul_sinh z]
    have hDen : Complex.I * (-Complex.I * z) = z := by
      calc
        Complex.I * (-Complex.I * z) = -(Complex.I ^ 2) * z := by ring
        _ = z := by rw [Complex.I_sq]; ring
    rw [hDen]
  rw [hEqVal] at h
  refine h.congr_fun fun n ↦ ?_
  have hDiv : (-Complex.I * z) / ((Real.pi : ℂ) * n) = -Complex.I * (z / ((Real.pi : ℂ) * n)) := by
    ring
  rw [hDiv, mul_pow, neg_sq, Complex.I_sq]
  ring

/-- Euler's complex sine product in `tprod` form over `Set.Ici (1 : ℕ)` for all `z : ℂ`:
`Complex.sin z = z * ∏' n : Set.Ici (1 : ℕ), (1 - (z / (Real.pi * n)) ^ 2)`. -/
theorem complex_sin_eq_mul_tprod (z : ℂ) :
    Complex.sin z = z * ∏' n : Set.Ici (1 : ℕ), (1 - (z / (Real.pi * n)) ^ 2) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [(hasProd_sin_div_complex hz).tprod_eq, mul_div_cancel₀ _ hz]

/-- Euler's complex sine product in `HasProd` form over `0`-indexed `ℕ` for `z ≠ 0`. -/
theorem hasProd_sin_div_complex_nat {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 - (z / (Real.pi * (n + 1))) ^ 2) (Complex.sin z / z) := by
  have h := (iciOneEquivNat.symm.hasProd_iff).mpr (hasProd_sin_div_complex hz)
  refine h.congr_fun fun n ↦ ?_
  have hCoe : ((iciOneEquivNat.symm n : Set.Ici (1 : ℕ)) : ℂ) = (n : ℂ) + 1 := by
    simp [iciOneEquivNat]
  rw [Function.comp_apply, hCoe]

/-- Euler's complex sine product in `tprod` form over `0`-indexed `ℕ` for all `z : ℂ`. -/
theorem complex_sin_eq_mul_tprod_nat (z : ℂ) :
    Complex.sin z = z * ∏' n : ℕ, (1 - (z / (Real.pi * (n + 1))) ^ 2) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [(hasProd_sin_div_complex_nat hz).tprod_eq, mul_div_cancel₀ _ hz]

/-- Euler's real sine product in `HasProd` form over `Set.Ici (1 : ℕ)` for `r ≠ 0`:
`HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 - (r / (Real.pi * n)) ^ 2) (Real.sin r / r)`. -/
theorem hasProd_sin_div_real {r : ℝ} (hr : r ≠ 0) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 - (r / (Real.pi * n)) ^ 2) (Real.sin r / r) := by
  have hC := hasProd_sin_div_complex (Complex.ofReal_ne_zero.mpr hr)
  rw [← Complex.ofReal_sin, ← Complex.ofReal_div] at hC
  refine hasProd_ofReal (hC.congr_fun fun n ↦ ?_)
  push_cast
  rfl

/-- Euler's infinite product for `Real.sin` over `Set.Ici (1 : ℕ)`:
`Real.sin r = r * ∏' n : Set.Ici (1 : ℕ), (1 - (r / (Real.pi * n)) ^ 2)` for all `r : ℝ`. -/
theorem sin_eq_mul_tprod (r : ℝ) :
    Real.sin r = r * ∏' n : Set.Ici (1 : ℕ), (1 - (r / (Real.pi * n)) ^ 2) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [(hasProd_sin_div_real hr).tprod_eq, mul_div_cancel₀ _ hr]

/-- Euler's real sine product in `HasProd` form over `0`-indexed `ℕ` for `r ≠ 0`. -/
theorem hasProd_sin_div_real_nat {r : ℝ} (hr : r ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 - (r / (Real.pi * (n + 1))) ^ 2) (Real.sin r / r) := by
  have h := (iciOneEquivNat.symm.hasProd_iff).mpr (hasProd_sin_div_real hr)
  refine h.congr_fun fun n ↦ ?_
  rw [Function.comp_apply, iciOneEquivNat_symm_coe]

/-- Euler's infinite product for `Real.sin` over `0`-indexed `ℕ` for all `r : ℝ`. -/
theorem sin_eq_mul_tprod_nat (r : ℝ) :
    Real.sin r = r * ∏' n : ℕ, (1 - (r / (Real.pi * (n + 1))) ^ 2) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [(hasProd_sin_div_real_nat hr).tprod_eq, mul_div_cancel₀ _ hr]

/-- Euler's complex cosine product in `HasProd` form over `Set.Ici (1 : ℕ)` for all `z : ℂ`
(derived from `Complex.cos z = Complex.cosh (Complex.I * z)`). -/
theorem hasProd_cos_complex (z : ℂ) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 - (z / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)
      (Complex.cos z) := by
  have h := hasProd_cosh_complex (Complex.I * z)
  rw [← complex_cos_eq_cosh_I_mul z] at h
  refine h.congr_fun fun n ↦ ?_
  have hDiv : (Complex.I * z) / ((Real.pi : ℂ) * ((n : ℝ) - 1 / 2)) =
      Complex.I * (z / ((Real.pi : ℂ) * ((n : ℝ) - 1 / 2))) := by
    ring
  rw [hDiv, mul_pow, Complex.I_sq]
  ring

/-- Euler's complex cosine product in `tprod` form over `Set.Ici (1 : ℕ)` for all `z : ℂ`:
`Complex.cos z = ∏' n : Set.Ici (1 : ℕ), (1 - (z / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)`. -/
theorem complex_cos_eq_tprod (z : ℂ) :
    Complex.cos z = ∏' n : Set.Ici (1 : ℕ), (1 - (z / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2) :=
  (hasProd_cos_complex z).tprod_eq.symm

/-- Euler's complex cosine product in `HasProd` form over `0`-indexed `ℕ` for all `z : ℂ`. -/
theorem hasProd_cos_complex_nat (z : ℂ) :
    HasProd (fun n : ℕ ↦ 1 - (z / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) (Complex.cos z) := by
  have h := (iciOneEquivNat.symm.hasProd_iff).mpr (hasProd_cos_complex z)
  refine h.congr_fun fun n ↦ ?_
  have hDen : ((Real.pi : ℂ) * ((n : ℝ) + 1 / 2)) =
      (Real.pi : ℂ) * (((iciOneEquivNat.symm n : Set.Ici (1 : ℕ)) : ℝ) - 1 / 2) := by
    simp [iciOneEquivNat]; ring
  rw [Function.comp_apply, hDen]

/-- Euler's complex cosine product in `tprod` form over `0`-indexed `ℕ` for all `z : ℂ`. -/
theorem complex_cos_eq_tprod_nat (z : ℂ) :
    Complex.cos z = ∏' n : ℕ, (1 - (z / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) :=
  (hasProd_cos_complex_nat z).tprod_eq.symm

/-- Euler's real cosine product in `HasProd` form over `Set.Ici (1 : ℕ)` for all `r : ℝ`:
`HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 - (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2) (Real.cos r)`. -/
theorem hasProd_cos_real (r : ℝ) :
    HasProd (fun n : Set.Ici (1 : ℕ) ↦ 1 - (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)
      (Real.cos r) := by
  have hC := hasProd_cos_complex (r : ℂ)
  rw [← Complex.ofReal_cos] at hC
  refine hasProd_ofReal (hC.congr_fun fun n ↦ ?_)
  push_cast
  rfl

/-- Euler's infinite product for `Real.cos` over `Set.Ici (1 : ℕ)`:
`Real.cos r = ∏' n : Set.Ici (1 : ℕ), (1 - (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2)`
for all `r : ℝ`. -/
theorem cos_eq_tprod (r : ℝ) :
    Real.cos r = ∏' n : Set.Ici (1 : ℕ), (1 - (r / (Real.pi * ((n : ℝ) - 1 / 2))) ^ 2) :=
  (hasProd_cos_real r).tprod_eq.symm

/-- Euler's real cosine product in `HasProd` form over `0`-indexed `ℕ` for all `r : ℝ`. -/
theorem hasProd_cos_real_nat (r : ℝ) :
    HasProd (fun n : ℕ ↦ 1 - (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) (Real.cos r) := by
  have h := (iciOneEquivNat.symm.hasProd_iff).mpr (hasProd_cos_real r)
  refine h.congr_fun fun n ↦ ?_
  rw [Function.comp_apply, iciOneEquivNat_symm_coe]
  congr 3
  ring

/-- Euler's infinite product for `Real.cos` over `0`-indexed `ℕ` for all `r : ℝ`. -/
theorem cos_eq_tprod_nat (r : ℝ) :
    Real.cos r = ∏' n : ℕ, (1 - (r / (Real.pi * ((n : ℝ) + 1 / 2))) ^ 2) :=
  (hasProd_cos_real_nat r).tprod_eq.symm

end Papers.arxiv_2511_03872

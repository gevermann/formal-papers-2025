module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.BaskakovBasisBasic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Baskakov Kernel Bounds for Lemmas 5.1 and 6.2 (`arXiv:2506.14392`)

Re-exports `BaskakovBasisBasic` (eqs. (4.1)–(4.6), Propositions 4.1–4.2) and proves the kernel
bounds for Lemma 5.1 (eq. (5.4)), the exact identity for `\widetilde{\mathcal{D}}
\widetilde{\mathcal{P}}_{n,k}`, the sharp elementary second-derivative bound (eq. (6.5)), and the
combined `17 n` kernel bound for Lemma 6.2 (eqs. (6.5)–(6.9)) in Gadjev, Parvanov, and Uluchev
(`arXiv:2506.14392`).
-/

namespace Papers.arxiv_2506_14392

public section

open Filter Topology

/-! ### Weighted Cauchy–Schwarz Helpers -/

private theorem summable_weighted_cauchy_schwarz {a b w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (ha : Summable (fun k => a k ^ 2 * w k)) (hb : Summable (fun k => b k ^ 2 * w k)) :
    Summable (fun k => |a k| * |b k| * w k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hw k)) (fun k => ?_)
    ((ha.add hb).mul_left (1 / 2 : ℝ))
  have hsq : 0 ≤ (|a k| - |b k|) ^ 2 := sq_nonneg _
  have hab : |a k| * |b k| ≤ (a k ^ 2 + b k ^ 2) / 2 := by
    have : (|a k| - |b k|) ^ 2 = a k ^ 2 - 2 * (|a k| * |b k|) + b k ^ 2 := by
      rw [sub_sq, sq_abs, sq_abs]; ring
    linarith
  have hw' := hw k
  nlinarith

private theorem tsum_weighted_cauchy_schwarz {a b w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (ha : Summable (fun k => a k ^ 2 * w k)) (hb : Summable (fun k => b k ^ 2 * w k)) :
    ∑' k : ℕ, |a k| * |b k| * w k ≤
      Real.sqrt (∑' k : ℕ, a k ^ 2 * w k) * Real.sqrt (∑' k : ℕ, b k ^ 2 * w k) := by
  refine Real.tsum_le_of_sum_range_le (fun k => mul_nonneg (by positivity) (hw k)) fun N => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun k => |a k| * Real.sqrt (w k)) (fun k => |b k| * Real.sqrt (w k))
  have hterm : ∑ k ∈ Finset.range N, (|a k| * Real.sqrt (w k)) * (|b k| * Real.sqrt (w k)) =
      ∑ k ∈ Finset.range N, |a k| * |b k| * w k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show |a k| * Real.sqrt (w k) * (|b k| * Real.sqrt (w k)) =
      |a k| * |b k| * (Real.sqrt (w k) * Real.sqrt (w k)) by ring, Real.mul_self_sqrt (hw k)]
  have hsqA : ∑ k ∈ Finset.range N, (|a k| * Real.sqrt (w k)) ^ 2 =
      ∑ k ∈ Finset.range N, a k ^ 2 * w k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw k)]
  have hsqB : ∑ k ∈ Finset.range N, (|b k| * Real.sqrt (w k)) ^ 2 =
      ∑ k ∈ Finset.range N, b k ^ 2 * w k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw k)]
  rw [hterm, hsqA, hsqB] at hcs
  have hleA : ∑ k ∈ Finset.range N, a k ^ 2 * w k ≤ ∑' k : ℕ, a k ^ 2 * w k :=
    ha.sum_le_tsum (Finset.range N) (fun k _ => mul_nonneg (sq_nonneg _) (hw k))
  have hleB : ∑ k ∈ Finset.range N, b k ^ 2 * w k ≤ ∑' k : ℕ, b k ^ 2 * w k :=
    hb.sum_le_tsum (Finset.range N) (fun k _ => mul_nonneg (sq_nonneg _) (hw k))
  have hprod : (∑ k ∈ Finset.range N, |a k| * |b k| * w k) ^ 2 ≤
      (∑' k : ℕ, a k ^ 2 * w k) * (∑' k : ℕ, b k ^ 2 * w k) :=
    hcs.trans (mul_le_mul hleA hleB
      (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hw k))
      (tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (hw k)))
  rw [← Real.sqrt_mul (tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (hw k))]
  exact Real.le_sqrt_of_sq_le hprod

private theorem hasSum_add_div_sq_mul_baskakovBasis {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (((n : ℝ) + k) / (n : ℝ)) ^ 2 * baskakovBasis n k x)
      ((1 + x) ^ 2 + psiWeight x / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (((hasSum_baskakovBasis hn hx).mul_left ((1 + x) ^ 2)).add
    ((hasSum_baskakovMoment_one hn hx).mul_left (2 * (1 + x)))).add
    (hasSum_baskakovMoment_two hn hx)
  rw [mul_one, mul_zero, add_zero] at h
  refine h.congr_fun fun k => ?_
  field_simp [hn0]
  ring

/-! ### Kernel Bound Eq. (5.4) for Lemma 5.1 -/

/-- Summability of `((n + k) / n) |\widetilde{\mathcal{P}}_{n,k}(x)|` for `1 ≤ n`, `0 ≤ x`. -/
theorem summable_abs_modBaskakovBasis {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ => (((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x|) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    rw [modBaskakovBasis_eq hn le_rfl, baskakovBasis_at_zero]
    simp [hk0]
  · have hcs := summable_weighted_cauchy_schwarz
      (w := fun k => baskakovBasis n k x) (fun _ => baskakovBasis_nonneg hxpos.le)
      (hasSum_baskakovPhi hn 1 hxpos).summable
      (hasSum_add_div_sq_mul_baskakovBasis hn hxpos.le).summable
    refine hcs.congr fun k => ?_
    rw [modBaskakovBasis_eq hn hxpos.le, abs_mul, abs_of_nonneg (baskakovBasis_nonneg hxpos.le),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + k) / (n : ℝ))]
    ring

/-- Kernel bound eq. (5.4) for Lemma 5.1:
`w(x) \sum_{k=0}^\infty ((n + k)/n) |\widetilde{\mathcal{P}}_{n,k}(x)| \le \sqrt{6}`
for `n ≥ 2` and `x ≥ 0`. -/
theorem weightW_mul_tsum_abs_modBaskakovBasis_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    weightW x * ∑' k : ℕ, (((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x| ≤
      Real.sqrt 6 := by
  have hn1 : 1 ≤ n := by omega
  rcases hx.eq_or_lt with rfl | hxpos
  · have htsum : ∑' k : ℕ, (((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k 0| = 1 := by
      rw [tsum_eq_single 0]
      · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [modBaskakovBasis_eq hn1 le_rfl, baskakovBasis_at_zero]
        simp [baskakovT_apply, div_self hn0]
      · intro k hk
        rw [modBaskakovBasis_eq hn1 le_rfl, baskakovBasis_at_zero]
        simp [hk]
    rw [weightW_apply, htsum]
    norm_num
  · have h1x : 0 < 1 + x := by linarith
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hcs := tsum_weighted_cauchy_schwarz
      (w := fun k => baskakovBasis n k x) (fun _ => baskakovBasis_nonneg hxpos.le)
      (hasSum_baskakovPhi hn1 1 hxpos).summable
      (hasSum_add_div_sq_mul_baskakovBasis hn1 hxpos.le).summable
    have hcongr : ∑' k : ℕ, (((n : ℝ) + k) / (n : ℝ)) * |modBaskakovBasis n k x| =
        ∑' k : ℕ, |1 - (n : ℝ)⁻¹ * baskakovT n k x| * |((n : ℝ) + k) / (n : ℝ)| *
          baskakovBasis n k x := by
      congr 1; ext k
      rw [modBaskakovBasis_eq hn1 hxpos.le, abs_mul,
        abs_of_nonneg (baskakovBasis_nonneg hxpos.le),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + k) / (n : ℝ))]
      ring
    rw [hcongr]
    have hphi : ∑' k : ℕ, (1 - (n : ℝ)⁻¹ * baskakovT n k x) ^ 2 * baskakovBasis n k x =
        3 + 2 / (n : ℝ) := by
      have h := baskakovPhi_eq hn1 1 hxpos
      rw [baskakovPhi_def] at h
      linarith
    have hsq : ∑' k : ℕ, (((n : ℝ) + k) / (n : ℝ)) ^ 2 * baskakovBasis n k x =
        (1 + x) ^ 2 + psiWeight x / (n : ℝ) :=
      (hasSum_add_div_sq_mul_baskakovBasis hn1 hxpos.le).tsum_eq
    rw [hphi, hsq] at hcs
    have hstep1 : (1 + x) ^ 2 + psiWeight x / (n : ℝ) ≤ (1 + x) ^ 2 * (1 + 1 / (n : ℝ)) := by
      have : psiWeight x / (n : ℝ) ≤ (1 + x) ^ 2 * (1 / (n : ℝ)) := by
        rw [psiWeight_apply, mul_one_div]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    have hsqrt2 : Real.sqrt ((1 + x) ^ 2 + psiWeight x / (n : ℝ)) ≤
        (1 + x) * Real.sqrt (1 + 1 / (n : ℝ)) := by
      calc
        Real.sqrt ((1 + x) ^ 2 + psiWeight x / (n : ℝ))
          ≤ Real.sqrt ((1 + x) ^ 2 * (1 + 1 / (n : ℝ))) := Real.sqrt_le_sqrt hstep1
        _ = Real.sqrt ((1 + x) ^ 2) * Real.sqrt (1 + 1 / (n : ℝ)) :=
          Real.sqrt_mul (sq_nonneg _) _
        _ = (1 + x) * Real.sqrt (1 + 1 / (n : ℝ)) := by rw [Real.sqrt_sq h1x.le]
    have hprod6 : (3 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ≤ 6 := by
      have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have h1 : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h2 : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    calc
      weightW x * ∑' k : ℕ, |1 - (n : ℝ)⁻¹ * baskakovT n k x| * |((n : ℝ) + k) / (n : ℝ)| *
          baskakovBasis n k x
        ≤ (1 + x)⁻¹ * (Real.sqrt (3 + 2 / (n : ℝ)) *
          Real.sqrt ((1 + x) ^ 2 + psiWeight x / (n : ℝ))) := by
          rw [weightW_apply]
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (1 + x)⁻¹ * (Real.sqrt (3 + 2 / (n : ℝ)) * ((1 + x) * Real.sqrt (1 + 1 / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt2 (Real.sqrt_nonneg _))
          (by positivity)
      _ = Real.sqrt (3 + 2 / (n : ℝ)) * Real.sqrt (1 + 1 / (n : ℝ)) := by field_simp [h1x.ne']
      _ = Real.sqrt ((3 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ))) :=
        (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt 6 := Real.sqrt_le_sqrt hprod6

/-! ### Exact Identity for `\widetilde{\mathcal{D}} \widetilde{\mathcal{P}}_{n,k}` -/

/-- Exact identity for `\widetilde{\mathcal{D}} \widetilde{\mathcal{P}}_{n,k}(x)` (Section 6,
proof of Lemma 6.2). -/
theorem wcD_modBaskakovBasis_eq {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    wcD (modBaskakovBasis n k) x =
      (psiWeight x / (n : ℝ)) * deriv (deriv (baskakovT n k)) x * baskakovBasis n k x +
      2 * ((if k = 0 then 0 else baskakovT (n + 1) (k - 1) x * baskakovBasis (n + 1) (k - 1) x) +
        baskakovT (n + 1) k x * baskakovBasis (n + 1) k x) +
      (1 - (n : ℝ)⁻¹ * baskakovT n k x) * baskakovT n k x * baskakovBasis n k x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : x ≠ 0 := hx.ne'
  have h1x : 1 + x ≠ 0 := by linarith
  have hderiv1 : ∀ y : ℝ, 0 < y →
      HasDerivAt (modBaskakovBasis n k)
        (-((n : ℝ)⁻¹ * deriv (baskakovT n k) y) * baskakovBasis n k y +
          (1 - (n : ℝ)⁻¹ * baskakovT n k y) * deriv (baskakovBasis n k) y) y := by
    intro y hy
    have heq_y : modBaskakovBasis n k =ᶠ[𝓝 y]
        fun z => (1 - (n : ℝ)⁻¹ * baskakovT n k z) * baskakovBasis n k z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact modBaskakovBasis_eq hn hz.le
    have hdT := hasDerivAt_baskakovT (n := n) (k := k) hy
    have hdP := hasDerivAt_baskakovBasis (n := n) (k := k) hn hy.le
    have hmul := ((hasDerivAt_const y (1 : ℝ)).fun_sub (hdT.const_mul (n : ℝ)⁻¹)).fun_mul hdP
    have hmul' : HasDerivAt (fun z => (1 - (n : ℝ)⁻¹ * baskakovT n k z) * baskakovBasis n k z)
        (-((n : ℝ)⁻¹ * deriv (baskakovT n k) y) * baskakovBasis n k y +
          (1 - (n : ℝ)⁻¹ * baskakovT n k y) * deriv (baskakovBasis n k) y) y := by
      rw [hdT.deriv, hdP.deriv]
      convert hmul using 1
      ring
    exact hmul'.congr_of_eventuallyEq heq_y
  have heq1 : deriv (modBaskakovBasis n k) =ᶠ[𝓝 x]
      fun y => -((n : ℝ)⁻¹ * deriv (baskakovT n k) y) * baskakovBasis n k y +
        (1 - (n : ℝ)⁻¹ * baskakovT n k y) * deriv (baskakovBasis n k) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hderiv1 y hy).deriv
  have hdT1 := hasDerivAt_baskakovT (n := n) (k := k) hx
  have hdT2 := hasDerivAt_deriv_baskakovT (n := n) (k := k) hx
  have hdP1 := hasDerivAt_baskakovBasis (n := n) (k := k) hn hx.le
  have hdP2 := hasDerivAt_deriv_baskakovBasis (n := n) (k := k) hn hx.le
  have hpart1 : HasDerivAt (fun y => -((n : ℝ)⁻¹ * deriv (baskakovT n k) y) * baskakovBasis n k y)
      (-((n : ℝ)⁻¹ * deriv (deriv (baskakovT n k)) x) * baskakovBasis n k x +
        -((n : ℝ)⁻¹ * deriv (baskakovT n k) x) * deriv (baskakovBasis n k) x) x := by
    have h := ((hdT2.const_mul (n : ℝ)⁻¹).neg).fun_mul hdP1
    rw [hdT2.deriv, hdP1.deriv]
    exact h
  have hpart2 : HasDerivAt
      (fun y => (1 - (n : ℝ)⁻¹ * baskakovT n k y) * deriv (baskakovBasis n k) y)
      (-((n : ℝ)⁻¹ * deriv (baskakovT n k) x) * deriv (baskakovBasis n k) x +
        (1 - (n : ℝ)⁻¹ * baskakovT n k x) * deriv (deriv (baskakovBasis n k)) x) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hdT1.const_mul (n : ℝ)⁻¹)).fun_mul hdP2
    rw [hdT1.deriv, hdP2.deriv]
    convert h using 1
    ring
  rw [wcD_apply, ((hpart1.fun_add hpart2).congr_of_eventuallyEq heq1).deriv]
  have hwcP : psiWeight x * deriv (deriv (baskakovBasis n k)) x =
      baskakovT n k x * baskakovBasis n k x := by
    simpa [wcD_apply] using wcD_baskakovBasis_eq hn hx.le
  have hcross : -(psiWeight x / (n : ℝ)) *
      (deriv (deriv (baskakovT n k)) x * baskakovBasis n k x +
        deriv (baskakovT n k) x * deriv (baskakovBasis n k) x) =
      (if k = 0 then 0 else baskakovT (n + 1) (k - 1) x * baskakovBasis (n + 1) (k - 1) x) +
        baskakovT (n + 1) k x * baskakovBasis (n + 1) k x := by
    rw [hdT1.deriv, hdT2.deriv, deriv_baskakovBasis hn hx.le]
    have hPk : baskakovBasis (n + 1) k x =
        ((n : ℝ) + k) / ((n : ℝ) * (1 + x)) * baskakovBasis n k x := by
      have h := add_mul_baskakovBasis_eq (n := n) (k := k) hn hx.le
      push_cast at h; field_simp [hn0, h1x]; linarith
    cases k with
    | zero =>
      simp only [ite_true, zero_sub, zero_add, Nat.cast_zero, add_zero,
        psiWeight_apply, baskakovT_apply]
      rw [hPk]; push_cast; field_simp [hn0, hx0, h1x]; ring
    | succ j =>
      have hPkm1 : baskakovBasis (n + 1) j x =
          ((j : ℝ) + 1) / ((n : ℝ) * x) * baskakovBasis n (j + 1) x := by
        have h := mul_baskakovBasis_eq (n := n) (k := j) (x := x)
        push_cast at h; field_simp [hn0, hx0]; linarith
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
        psiWeight_apply, baskakovT_apply]
      rw [hPk, hPkm1]; push_cast; field_simp [hn0, hx0, h1x]; ring
  calc
    psiWeight x *
      (-((n : ℝ)⁻¹ * deriv (deriv (baskakovT n k)) x) * baskakovBasis n k x +
        -((n : ℝ)⁻¹ * deriv (baskakovT n k) x) * deriv (baskakovBasis n k) x +
        (-((n : ℝ)⁻¹ * deriv (baskakovT n k) x) * deriv (baskakovBasis n k) x +
          (1 - (n : ℝ)⁻¹ * baskakovT n k x) * deriv (deriv (baskakovBasis n k)) x))
      = (psiWeight x / (n : ℝ)) * deriv (deriv (baskakovT n k)) x * baskakovBasis n k x +
        2 * (-(psiWeight x / (n : ℝ)) *
          (deriv (deriv (baskakovT n k)) x * baskakovBasis n k x +
            deriv (baskakovT n k) x * deriv (baskakovBasis n k) x)) +
        (1 - (n : ℝ)⁻¹ * baskakovT n k x) *
          (psiWeight x * deriv (deriv (baskakovBasis n k)) x) := by
        ring
    _ = (psiWeight x / (n : ℝ)) * deriv (deriv (baskakovT n k)) x * baskakovBasis n k x +
        2 * ((if k = 0 then 0 else
            baskakovT (n + 1) (k - 1) x * baskakovBasis (n + 1) (k - 1) x) +
          baskakovT (n + 1) k x * baskakovBasis (n + 1) k x) +
        (1 - (n : ℝ)⁻¹ * baskakovT n k x) * baskakovT n k x * baskakovBasis n k x := by
        rw [hcross, hwcP]; ring

/-! ### Sharp Bound for `T''_{n,k}` (Eq. (6.5)) -/

private theorem psi_div_n_mul_deriv2_baskakovT_mul_basis {n k : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    (psiWeight x / (n : ℝ)) * deriv (deriv (baskakovT n k)) x * baskakovBasis n k x =
      2 * ((n : ℝ) + 1) *
        ((1 + x) * (if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
          x * baskakovBasis (n + 2) k x) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  have h1x : 1 + x ≠ 0 := by linarith
  rw [(hasDerivAt_deriv_baskakovT (n := n) (k := k) hx).deriv, psiWeight_apply]
  have hP2k := baskakovBasis_add_two_eq (n := n) (k := k) hn hx.le
  cases k with
  | zero =>
    simp only [Nat.zero_lt_two, ite_true, mul_zero, zero_sub, Nat.cast_zero, add_zero]
    rw [hP2k]; field_simp [hn0, hn1, hx0, h1x]; ring
  | succ j =>
    cases j with
    | zero =>
      simp only [Nat.lt_succ_self, ite_true, mul_zero, zero_sub]
      rw [hP2k]; push_cast; field_simp [hn0, hn1, hx0, h1x]; ring
    | succ m =>
      have hnotlt : ¬(m + 1 + 1 < 2) := by omega
      have hP2km2 := baskakovBasis_add_two_sub_two_eq (n := n) (m := m) hn hx
      simp only [hnotlt, ite_false]
      rw [show m + 1 + 1 - 2 = m by omega, hP2k, hP2km2]
      push_cast
      field_simp [hn0, hn1, hx0, h1x]
      ring

private theorem x_mul_baskakovBasis_diff_eq {n j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x * ((if j = 0 then 0 else baskakovBasis (n + 2) (j - 1) x) - baskakovBasis (n + 2) j x) =
      (1 + x)⁻¹ * ((j : ℝ) / ((n : ℝ) + 1) - x) * baskakovBasis (n + 1) j x := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1x : 1 + x ≠ 0 := by linarith
  have hPj : baskakovBasis (n + 2) j x =
      ((n : ℝ) + 1 + j) / (((n : ℝ) + 1) * (1 + x)) * baskakovBasis (n + 1) j x := by
    have h := add_mul_baskakovBasis_eq (n := n + 1) (k := j) (by omega) hx
    push_cast at h; field_simp [hn1, h1x]; linarith
  cases j with
  | zero =>
    simp only [ite_true, zero_sub, Nat.cast_zero, zero_div]
    rw [hPj]; field_simp [hn1, h1x]; ring
  | succ m =>
    have hPm : x * baskakovBasis (n + 2) m x =
        ((m : ℝ) + 1) / ((n : ℝ) + 1) * baskakovBasis (n + 1) (m + 1) x := by
      have h := mul_baskakovBasis_eq (n := n + 1) (k := m) (x := x)
      push_cast at h; field_simp [hn1]; linarith
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [mul_sub, hPm, hPj]; push_cast; field_simp [hn1, h1x]; ring

private theorem summable_abs_x_mul_diff {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ =>
      |x * ((if j = 0 then 0 else baskakovBasis (n + 2) (j - 1) x) -
        baskakovBasis (n + 2) j x)|) := by
  have h1 : Summable (fun j : ℕ => (1 : ℝ) ^ 2 * baskakovBasis (n + 1) j x) := by
    simpa using (hasSum_baskakovBasis (n := n + 1) (by omega) hx).summable
  have hcs := summable_weighted_cauchy_schwarz
    (b := fun _ => (1 : ℝ)) (w := fun j => baskakovBasis (n + 1) j x)
    (fun _ => baskakovBasis_nonneg hx)
    (hasSum_baskakovMoment_two (n := n + 1) (by omega) hx).summable h1
  refine (hcs.mul_left (1 + x)⁻¹).congr fun j => ?_
  rw [x_mul_baskakovBasis_diff_eq hx, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + x)⁻¹),
    abs_of_nonneg (baskakovBasis_nonneg hx), abs_one, mul_one]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private theorem tsum_abs_x_mul_diff_le {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∑' j : ℕ, |x * ((if j = 0 then 0 else baskakovBasis (n + 2) (j - 1) x) -
        baskakovBasis (n + 2) j x)| ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
  have h1x : 0 < 1 + x := by linarith
  have h1 : Summable (fun j : ℕ => (1 : ℝ) ^ 2 * baskakovBasis (n + 1) j x) := by
    simpa using (hasSum_baskakovBasis (n := n + 1) (by omega) hx).summable
  have hcs := tsum_weighted_cauchy_schwarz
    (b := fun _ => (1 : ℝ)) (w := fun j => baskakovBasis (n + 1) j x)
    (fun _ => baskakovBasis_nonneg hx)
    (hasSum_baskakovMoment_two (n := n + 1) (by omega) hx).summable h1
  have hcongr : ∑' j : ℕ, |x * ((if j = 0 then 0 else baskakovBasis (n + 2) (j - 1) x) -
        baskakovBasis (n + 2) j x)| =
      (1 + x)⁻¹ * ∑' j : ℕ, |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - x| * |(1 : ℝ)| *
        baskakovBasis (n + 1) j x := by
    rw [← tsum_mul_left]
    congr 1; ext j
    rw [x_mul_baskakovBasis_diff_eq hx, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + x)⁻¹),
      abs_of_nonneg (baskakovBasis_nonneg hx), abs_one, mul_one]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [hcongr]
  have hm2 : ∑' j : ℕ, ((j : ℝ) / ((n + 1 : ℕ) : ℝ) - x) ^ 2 * baskakovBasis (n + 1) j x =
      psiWeight x / ((n : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (hasSum_baskakovMoment_two (n := n + 1) (by omega) hx).tsum_eq
  have hm0 : ∑' j : ℕ, (1 : ℝ) ^ 2 * baskakovBasis (n + 1) j x = 1 := by
    simpa using tsum_baskakovBasis (n := n + 1) (by omega) hx
  rw [hm2, hm0, Real.sqrt_one, mul_one] at hcs
  have hpsi_le : psiWeight x / ((n : ℝ) + 1) ≤ (1 + x) ^ 2 / ((n : ℝ) + 1) := by
    rw [psiWeight_apply]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  calc
    (1 + x)⁻¹ * ∑' j : ℕ, |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - x| * |(1 : ℝ)| *
        baskakovBasis (n + 1) j x
      ≤ (1 + x)⁻¹ * Real.sqrt (psiWeight x / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (1 + x)⁻¹ * Real.sqrt ((1 + x) ^ 2 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpsi_le) (by positivity)
    _ = (1 + x)⁻¹ * ((1 + x) / Real.sqrt ((n : ℝ) + 1)) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h1x.le]
    _ = 1 / Real.sqrt ((n : ℝ) + 1) := by field_simp [h1x.ne']

private theorem abs_deriv2_baskakovT_pointwise_le {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (psiWeight x / (n : ℝ)) * (|deriv (deriv (baskakovT n k)) x| * baskakovBasis n k x) ≤
      (2 * ((n : ℝ) + 1)) *
        ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) +
          |x * ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
            (if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x))| +
          |x * ((if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x) -
            baskakovBasis (n + 2) k x)|) := by
  have hpsi_pos : 0 < psiWeight x / (n : ℝ) := by rw [psiWeight_apply]; positivity
  have hid := psi_div_n_mul_deriv2_baskakovT_mul_basis hn hx (k := k)
  have habs : (psiWeight x / (n : ℝ)) *
      (|deriv (deriv (baskakovT n k)) x| * baskakovBasis n k x) =
      2 * ((n : ℝ) + 1) *
        |(1 + x) * (if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
          x * baskakovBasis (n + 2) k x| := by
    have := congrArg abs hid
    rw [abs_mul, abs_mul, abs_of_nonneg hpsi_pos.le,
      abs_of_nonneg (baskakovBasis_nonneg hx.le), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))] at this
    linarith
  rw [habs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set Q := if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x
  set R := if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x
  set P := baskakovBasis (n + 2) k x
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    split_ifs
    · exact le_rfl
    · exact baskakovBasis_nonneg hx.le
  rw [show (1 + x) * Q - x * P = Q + x * (Q - R) + x * (R - P) by ring]
  calc
    |Q + x * (Q - R) + x * (R - P)|
      ≤ |Q + x * (Q - R)| + |x * (R - P)| := abs_add_le _ _
    _ ≤ |Q| + |x * (Q - R)| + |x * (R - P)| := by linarith [abs_add_le Q (x * (Q - R))]
    _ = Q + |x * (Q - R)| + |x * (R - P)| := by rw [abs_of_nonneg hQ0]

/-- Summability of `|T''_{n,k}(x)| \mathcal{P}_{n,k}(x)` for `1 ≤ n` and `0 < x`. -/
theorem summable_abs_deriv2_baskakovT_mul_basis {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ => |deriv (deriv (baskakovT n k)) x| * baskakovBasis n k x) := by
  have hpsi_pos : 0 < psiWeight x / (n : ℝ) := by rw [psiWeight_apply]; positivity
  have hQ : Summable (fun k : ℕ => if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) := by
    rw [← summable_nat_add_iff 2]
    refine (hasSum_baskakovBasis (n := n + 2) (by omega) hx.le).summable.congr fun j => ?_
    have hnotlt : ¬(j + 2 < 2) := by omega
    simp [hnotlt]
  have hD1 : Summable (fun k : ℕ =>
      |x * ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
        (if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x))|) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_abs_x_mul_diff (n := n) hx.le).congr fun j => ?_
    cases j with
    | zero => simp
    | succ m =>
      have hnotlt : ¬(m + 1 + 1 < 2) := by omega
      simp [hnotlt]
  have hdom := ((hQ.add hD1).add (summable_abs_x_mul_diff (n := n) hx.le)).mul_left
    (2 * ((n : ℝ) + 1) / (psiWeight x / (n : ℝ)))
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (baskakovBasis_nonneg hx.le))
    (fun _ => ?_) hdom
  rw [div_mul_eq_mul_div, le_div_iff₀ hpsi_pos, mul_comm _ (psiWeight x / (n : ℝ))]
  exact abs_deriv2_baskakovT_pointwise_le hn hx

/-- Sharp elementary bound (sharpening eq. (6.5) / Lemma 4 eq. (30) of Gadjev–Parvanov–Uluchev):
`(\psi(x) / n) \sum_{k=0}^\infty |T''_{n,k}(x)| \mathcal{P}_{n,k}(x)
  \le 2(n + 1) + 4 \sqrt{n + 1}` for all `1 ≤ n`, `0 < x`. -/
theorem psi_div_n_mul_tsum_abs_deriv2_baskakovT_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    (psiWeight x / (n : ℝ)) *
        ∑' k : ℕ, |deriv (deriv (baskakovT n k)) x| * baskakovBasis n k x ≤
      2 * ((n : ℝ) + 1) + 4 * Real.sqrt ((n : ℝ) + 1) := by
  have hQ_sum : HasSum (fun k : ℕ => if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) 1 := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_lt_two, ite_true,
      Nat.lt_succ_self, add_zero, sub_zero]
    refine (hasSum_baskakovBasis (n := n + 2) (by omega) hx.le).congr_fun fun j => ?_
    have hnotlt : ¬(j + 2 < 2) := by omega
    simp [hnotlt]
  have hD2_summ := summable_abs_x_mul_diff (n := n) hx.le
  have hD1_summ : Summable (fun k : ℕ =>
      |x * ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
        (if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x))|) := by
    rw [← summable_nat_add_iff 1]
    refine hD2_summ.congr fun j => ?_
    cases j with
    | zero => simp
    | succ m =>
      have hnotlt : ¬(m + 1 + 1 < 2) := by omega
      simp [hnotlt]
  have hD1_eq : ∑' k : ℕ, |x * ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
        (if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x))| =
      ∑' j : ℕ, |x * ((if j = 0 then 0 else baskakovBasis (n + 2) (j - 1) x) -
        baskakovBasis (n + 2) j x)| := by
    rw [hD1_summ.tsum_eq_zero_add]
    simp only [Nat.zero_lt_two, ite_true, sub_self, mul_zero, abs_zero, zero_add]
    congr 1; ext j
    cases j with
    | zero => simp
    | succ m =>
      have hnotlt : ¬(m + 1 + 1 < 2) := by omega
      simp [hnotlt]
  have hD2_le := tsum_abs_x_mul_diff_le (n := n) hx.le
  have hle : ∑' k : ℕ, (psiWeight x / (n : ℝ)) *
        (|deriv (deriv (baskakovT n k)) x| * baskakovBasis n k x) ≤
      ∑' k : ℕ, (2 * ((n : ℝ) + 1)) *
        ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) +
          |x * ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
            (if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x))| +
          |x * ((if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x) -
            baskakovBasis (n + 2) k x)|) :=
    ((summable_abs_deriv2_baskakovT_mul_basis hn hx).mul_left _).tsum_le_tsum
      (fun k => abs_deriv2_baskakovT_pointwise_le hn hx)
      (((hQ_sum.summable.add hD1_summ).add hD2_summ).mul_left _)
  rw [tsum_mul_left, tsum_mul_left, (hQ_sum.summable.add hD1_summ).tsum_add hD2_summ,
    hQ_sum.summable.tsum_add hD1_summ, hQ_sum.tsum_eq, hD1_eq] at hle
  have hsqrt_id : 2 * ((n : ℝ) + 1) * (1 + 2 * (1 / Real.sqrt ((n : ℝ) + 1))) =
      2 * ((n : ℝ) + 1) + 4 * Real.sqrt ((n : ℝ) + 1) := by
    have hsq : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul : ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) := by
      rw [div_eq_iff hsq, Real.mul_self_sqrt (by positivity)]
    calc
      2 * ((n : ℝ) + 1) * (1 + 2 * (1 / Real.sqrt ((n : ℝ) + 1)))
        = 2 * ((n : ℝ) + 1) + 4 * (((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) := by ring
      _ = 2 * ((n : ℝ) + 1) + 4 * Real.sqrt ((n : ℝ) + 1) := by rw [hmul]
  calc
    _ ≤ 2 * ((n : ℝ) + 1) * (1 + _ + _) := hle
    _ ≤ 2 * ((n : ℝ) + 1) * (1 + 2 * (1 / Real.sqrt ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * ((n : ℝ) + 1) + 4 * Real.sqrt ((n : ℝ) + 1) := hsqrt_id

/-- Eq. (6.5): `(\psi(x) / n) \sum_{k=0}^\infty |T''_{n,k}(x)| \mathcal{P}_{n,k}(x) \le 6n`
for `n ≥ 3` (in particular `n ≥ 17`) and `0 < x`. -/
theorem psi_div_n_mul_tsum_abs_deriv2_baskakovT_le_six_mul {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    (psiWeight x / (n : ℝ)) *
        ∑' k : ℕ, |deriv (deriv (baskakovT n k)) x| * baskakovBasis n k x ≤ 6 * (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := psi_div_n_mul_tsum_abs_deriv2_baskakovT_le (n := n) (by omega) hx
  have hsqrt : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) - 1 / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-! ### Combined Kernel Bound for Lemma 6.2 (Eqs. (6.5)–(6.9)) -/

private theorem hasSum_baskakovT_sq_shift {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => baskakovT n k x ^ 2 * baskakovBasis (n + 1) k x)
      (((n : ℝ) + 1) ^ 2 * (2 + 2 / ((n : ℝ) + 1)) +
        4 * ((n : ℝ) + 1) ^ 2 / (1 + x) ^ 2 * (psiWeight x / ((n : ℝ) + 1))) := by
  have h1 : HasSum (fun k : ℕ => baskakovT (n + 1) k x ^ 2 * baskakovBasis (n + 1) k x)
      (((n : ℝ) + 1) ^ 2 * (2 + 2 / ((n : ℝ) + 1))) := by
    have h := (hasSum_baskakovPhi (n := n + 1) (by omega) 0 hx).mul_left (((n : ℝ) + 1) ^ 2)
    rw [show ((n : ℝ) + 1) ^ 2 * (0 ^ 2 + 2 + 2 / ((n + 1 : ℕ) : ℝ)) =
        ((n : ℝ) + 1) ^ 2 * (2 + 2 / ((n : ℝ) + 1)) by push_cast; ring] at h
    refine h.congr_fun fun k => ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hn1]; ring
  have h2 := (hasSum_baskakovT_mul_sub (n := n + 1) (by omega) hx.le).mul_left
    (4 * ((n : ℝ) + 1) / (1 + x))
  have h3 := (hasSum_baskakovMoment_two (n := n + 1) (by omega) hx.le).mul_left
    (4 * ((n : ℝ) + 1) ^ 2 / (1 + x) ^ 2)
  have hsum := (h1.add h2).add h3
  rw [mul_zero, add_zero] at hsum
  simp only [Nat.cast_add, Nat.cast_one] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [baskakovT_eq_succ_add hx]
  have h1x : 1 + x ≠ 0 := by linarith
  field_simp [h1x]
  ring

private theorem hasSum_one_sub_baskakovT_sq_shift {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (1 - (n : ℝ)⁻¹ * baskakovT n k x) ^ 2 * baskakovBasis (n + 1) k x)
      (1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2 +
        4 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 * (1 + x) ^ 2) * (psiWeight x / ((n : ℝ) + 1))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : HasSum (fun k : ℕ =>
        (1 - (n : ℝ)⁻¹ * baskakovT (n + 1) k x) ^ 2 * baskakovBasis (n + 1) k x)
      (1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2) := by
    have h := (hasSum_baskakovPhi (n := n + 1) (by omega) ((n : ℝ) / ((n : ℝ) + 1)) hx).mul_left
      ((((n : ℝ) + 1) / (n : ℝ)) ^ 2)
    rw [show (((n : ℝ) + 1) / (n : ℝ)) ^ 2 *
        (((n : ℝ) / ((n : ℝ) + 1)) ^ 2 + 2 + 2 / ((n + 1 : ℕ) : ℝ)) =
        1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2 by
      push_cast; field_simp [hn0, hn1]; ring] at h
    refine h.congr_fun fun k => ?_
    push_cast; field_simp [hn0, hn1]
  have h2 := (hasSum_baskakovMoment_one (n := n + 1) (by omega) hx.le).mul_left
    (-(4 * ((n : ℝ) + 1) / ((n : ℝ) * (1 + x))))
  have h3 := (hasSum_baskakovT_mul_sub (n := n + 1) (by omega) hx.le).mul_left
    (4 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (1 + x)))
  have h4 := (hasSum_baskakovMoment_two (n := n + 1) (by omega) hx.le).mul_left
    (4 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 * (1 + x) ^ 2))
  have hsum := ((h1.add h2).add h3).add h4
  simp only [mul_zero, add_zero, Nat.cast_add, Nat.cast_one] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [baskakovT_eq_succ_add hx]
  have h1x : 1 + x ≠ 0 := by linarith
  field_simp [hn0, hn1, h1x]; ring

private theorem summable_pieceA {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ =>
      (psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
        baskakovBasis (n + 1) k x) := by
  have h1 := (summable_abs_deriv2_baskakovT_mul_basis (n := n + 1) (by omega) hx).mul_left
    (psiWeight x / (n : ℝ))
  have h2 := (((hasSum_baskakovBasis (n := n + 1) (by omega) hx.le).summable.mul_left
    ((n : ℝ) + 1)).add (hasSum_mul_baskakovBasis (n := n + 1) hx.le).summable).mul_left
    (4 * psiWeight x / ((n : ℝ) * (1 + x) ^ 3))
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (mul_nonneg (by rw [psiWeight_apply]; positivity) (abs_nonneg _))
      (baskakovBasis_nonneg hx.le))
    (fun k => ?_) (h1.add h2)
  rw [deriv2_baskakovT_eq_succ_add hx]
  have hpos : 0 ≤ 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3 := by positivity
  have htri : |deriv (deriv (baskakovT (n + 1) k)) x + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3| ≤
      |deriv (deriv (baskakovT (n + 1) k)) x| + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3 :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg hpos])
  have hnn : 0 ≤ psiWeight x / (n : ℝ) * baskakovBasis (n + 1) k x := by
    rw [psiWeight_apply]; exact mul_nonneg (by positivity) (baskakovBasis_nonneg hx.le)
  calc
    psiWeight x / (n : ℝ) *
        |deriv (deriv (baskakovT (n + 1) k)) x + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3| *
        baskakovBasis (n + 1) k x
      = |deriv (deriv (baskakovT (n + 1) k)) x + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3| *
        (psiWeight x / (n : ℝ) * baskakovBasis (n + 1) k x) := by ring
    _ ≤ (|deriv (deriv (baskakovT (n + 1) k)) x| + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3) *
        (psiWeight x / (n : ℝ) * baskakovBasis (n + 1) k x) :=
      mul_le_mul_of_nonneg_right htri hnn
    _ = psiWeight x / (n : ℝ) *
          (|deriv (deriv (baskakovT (n + 1) k)) x| * baskakovBasis (n + 1) k x) +
        4 * psiWeight x / ((n : ℝ) * (1 + x) ^ 3) *
          (((n : ℝ) + 1) * baskakovBasis (n + 1) k x + (k : ℝ) * baskakovBasis (n + 1) k x) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1x : 1 + x ≠ 0 := by positivity
      field_simp [hn0, h1x]; ring

private theorem summable_pieceB_core {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ =>
      |baskakovT (n + 1) k x| * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) *
        baskakovBasis (n + 1) k x) := by
  have hTsq : Summable (fun k : ℕ => baskakovT (n + 1) k x ^ 2 * baskakovBasis (n + 1) k x) := by
    have h := (hasSum_baskakovPhi (n := n + 1) (by omega) 0 hx).summable.mul_left
      (((n : ℝ) + 1) ^ 2)
    refine h.congr fun k => ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hn1]; ring
  have hcs := summable_weighted_cauchy_schwarz
    (w := fun k => baskakovBasis (n + 1) k x) (fun _ => baskakovBasis_nonneg hx.le)
    hTsq (hasSum_add_div_sq_mul_baskakovBasis (n := n + 1) (by omega) hx.le).summable
  refine hcs.congr fun k => ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + k) / ((n + 1 : ℕ) : ℝ))]
  push_cast; ring

private theorem summable_pieceB1 {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ =>
      2 * ((((n : ℝ) + k) / (n : ℝ)) *
        (if k = 0 then 0 else
          |baskakovT (n + 1) (k - 1) x| * baskakovBasis (n + 1) (k - 1) x))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← summable_nat_add_iff 1]
  refine ((summable_pieceB_core hn hx).mul_left (2 * (((n : ℝ) + 1) / (n : ℝ)))).congr fun j => ?_
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  push_cast; field_simp [hn0, hn1]; ring

private theorem summable_pieceB2 {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ =>
      2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (baskakovBasis_nonneg hx.le)))
    (fun k => ?_) ((summable_pieceB_core hn hx).mul_left (2 * (((n : ℝ) + 1) / (n : ℝ))))
  have hle : ((n : ℝ) + k) / (n : ℝ) ≤ (((n : ℝ) + 1) / (n : ℝ)) *
      (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) := by
    field_simp [hn0, hn1]; nlinarith
  calc
    2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)
      = (((n : ℝ) + k) / (n : ℝ)) * (2 * (|baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)) :=
        by ring
    _ ≤ ((((n : ℝ) + 1) / (n : ℝ)) * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1))) *
        (2 * (|baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)) :=
      mul_le_mul_of_nonneg_right hle
        (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (baskakovBasis_nonneg hx.le)))
    _ = 2 * (((n : ℝ) + 1) / (n : ℝ)) *
        (|baskakovT (n + 1) k x| * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) *
          baskakovBasis (n + 1) k x) := by ring

private theorem summable_pieceC {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ =>
      |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| * baskakovBasis (n + 1) k x) :=
  summable_weighted_cauchy_schwarz
    (w := fun k => baskakovBasis (n + 1) k x) (fun _ => baskakovBasis_nonneg hx.le)
    (hasSum_baskakovT_sq_shift hn hx).summable
    (hasSum_one_sub_baskakovT_sq_shift hn hx).summable

private theorem abs_wcD_modBaskakovBasis_pointwise_le {n k : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    (((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) x| ≤
      (((1 + x) * ((psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
            baskakovBasis (n + 1) k x) +
          2 * ((((n : ℝ) + k) / (n : ℝ)) *
            (if k = 0 then 0 else |baskakovT (n + 1) (k - 1) x| *
              baskakovBasis (n + 1) (k - 1) x))) +
        2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)) +
        (1 + x) * (|baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
          baskakovBasis (n + 1) k x) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [wcD_modBaskakovBasis_eq hn hx]
  have hPk : (((n : ℝ) + k) / (n : ℝ)) * baskakovBasis n k x =
      (1 + x) * baskakovBasis (n + 1) k x := by
    have h := add_mul_baskakovBasis_eq (n := n) (k := k) hn hx.le
    push_cast at h; field_simp [hn0]; linarith
  set A := (psiWeight x / (n : ℝ)) * deriv (deriv (baskakovT n k)) x * baskakovBasis n k x
  set B1 := if k = 0 then 0 else baskakovT (n + 1) (k - 1) x * baskakovBasis (n + 1) (k - 1) x
  set B2 := baskakovT (n + 1) k x * baskakovBasis (n + 1) k x
  set C := (1 - (n : ℝ)⁻¹ * baskakovT n k x) * baskakovT n k x * baskakovBasis n k x
  have habsA : |A| = (psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
      baskakovBasis n k x := by
    dsimp [A]; rw [abs_mul, abs_mul, abs_of_nonneg (by rw [psiWeight_apply]; positivity),
      abs_of_nonneg (baskakovBasis_nonneg hx.le)]
  have habsB1 : |B1| = if k = 0 then 0 else
      |baskakovT (n + 1) (k - 1) x| * baskakovBasis (n + 1) (k - 1) x := by
    dsimp [B1]; split_ifs
    · simp
    · rw [abs_mul, abs_of_nonneg (baskakovBasis_nonneg hx.le)]
  have habsB2 : |B2| = |baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x := by
    dsimp [B2]; rw [abs_mul, abs_of_nonneg (baskakovBasis_nonneg hx.le)]
  have habsC : |C| = |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
      baskakovBasis n k x := by
    dsimp [C]; rw [abs_mul, abs_mul, abs_of_nonneg (baskakovBasis_nonneg hx.le)]; ring
  have htri : |A + 2 * (B1 + B2) + C| ≤ |A| + 2 * |B1| + 2 * |B2| + |C| := by
    have h1 := abs_add_le (A + 2 * (B1 + B2)) C
    have h2 := abs_add_le A (2 * (B1 + B2))
    have h3 := abs_add_le B1 B2
    have h2' : |2 * (B1 + B2)| = 2 * |B1 + B2| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  rw [habsA, habsB1, habsB2, habsC] at htri
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((n : ℝ) + k) / (n : ℝ))
  have h1' : (((n : ℝ) + k) / (n : ℝ)) *
      ((psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| * baskakovBasis n k x) =
      (1 + x) * ((psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
        baskakovBasis (n + 1) k x) := by
    calc
      _ = (psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
          ((((n : ℝ) + k) / (n : ℝ)) * baskakovBasis n k x) := by ring
      _ = _ := by rw [hPk]; ring
  have h2' : (((n : ℝ) + k) / (n : ℝ)) *
      (|baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| * baskakovBasis n k x) =
      (1 + x) * (|baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
        baskakovBasis (n + 1) k x) := by
    calc
      _ = |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
          ((((n : ℝ) + k) / (n : ℝ)) * baskakovBasis n k x) := by ring
      _ = _ := by rw [hPk]; ring
  linarith

/-- Summability of `((n + k) / n) |\widetilde{\mathcal{D}} \widetilde{\mathcal{P}}_{n,k}(x)|`
for `1 ≤ n` and `0 < x`. -/
theorem summable_abs_wcD_modBaskakovBasis {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ =>
      (((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) x|) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun _ => abs_wcD_modBaskakovBasis_pointwise_le hn hx)
    (((((summable_pieceA hn hx).mul_left (1 + x)).add (summable_pieceB1 hn hx)).add
      (summable_pieceB2 hn hx)).add ((summable_pieceC hn hx).mul_left (1 + x)))

private theorem pieceA_le {n : ℕ} (hn : 17 ≤ n) {x : ℝ} (hx : 0 < x) :
    ∑' k : ℕ, (psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
        baskakovBasis (n + 1) k x ≤ 6 * (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnR : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := (summable_abs_deriv2_baskakovT_mul_basis (n := n + 1) (by omega) hx).mul_left
    (psiWeight x / (n : ℝ))
  have h2 := (((hasSum_baskakovBasis (n := n + 1) (by omega) hx.le).summable.mul_left
    ((n : ℝ) + 1)).add (hasSum_mul_baskakovBasis (n := n + 1) hx.le).summable).mul_left
    (4 * psiWeight x / ((n : ℝ) * (1 + x) ^ 3))
  have hle : ∑' k : ℕ, (psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
        baskakovBasis (n + 1) k x ≤
      ∑' k : ℕ, ((psiWeight x / (n : ℝ)) *
          (|deriv (deriv (baskakovT (n + 1) k)) x| * baskakovBasis (n + 1) k x) +
        4 * psiWeight x / ((n : ℝ) * (1 + x) ^ 3) *
          (((n : ℝ) + 1) * baskakovBasis (n + 1) k x + (k : ℝ) * baskakovBasis (n + 1) k x)) := by
    refine (summable_pieceA (by omega) hx).tsum_le_tsum (fun k => ?_) (h1.add h2)
    rw [deriv2_baskakovT_eq_succ_add hx]
    have hpos : 0 ≤ 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3 := by positivity
    have htri : |deriv (deriv (baskakovT (n + 1) k)) x + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3| ≤
        |deriv (deriv (baskakovT (n + 1) k)) x| + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hpos])
    have hnn : 0 ≤ psiWeight x / (n : ℝ) * baskakovBasis (n + 1) k x := by
      rw [psiWeight_apply]; exact mul_nonneg (by positivity) (baskakovBasis_nonneg hx.le)
    calc
      psiWeight x / (n : ℝ) *
          |deriv (deriv (baskakovT (n + 1) k)) x + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3| *
          baskakovBasis (n + 1) k x
        = |deriv (deriv (baskakovT (n + 1) k)) x + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3| *
          (psiWeight x / (n : ℝ) * baskakovBasis (n + 1) k x) := by ring
      _ ≤ (|deriv (deriv (baskakovT (n + 1) k)) x| + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3) *
          (psiWeight x / (n : ℝ) * baskakovBasis (n + 1) k x) :=
        mul_le_mul_of_nonneg_right htri hnn
      _ = psiWeight x / (n : ℝ) *
            (|deriv (deriv (baskakovT (n + 1) k)) x| * baskakovBasis (n + 1) k x) +
          4 * psiWeight x / ((n : ℝ) * (1 + x) ^ 3) *
            (((n : ℝ) + 1) * baskakovBasis (n + 1) k x + (k : ℝ) * baskakovBasis (n + 1) k x) := by
        have h1x : 1 + x ≠ 0 := by positivity
        field_simp [hn0, h1x]; ring
  rw [h1.tsum_add h2, tsum_mul_left, tsum_mul_left,
    ((hasSum_baskakovBasis (n := n + 1) (by omega) hx.le).summable.mul_left _).tsum_add
      (hasSum_mul_baskakovBasis (n := n + 1) hx.le).summable,
    tsum_mul_left, tsum_baskakovBasis (n := n + 1) (by omega) hx.le,
    tsum_mul_baskakovBasis (n := n + 1) hx.le] at hle
  have hsharp := psi_div_n_mul_tsum_abs_deriv2_baskakovT_le (n := n + 1) (by omega) hx
  push_cast at hsharp hle
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hsharp
  have hterm1 : (psiWeight x / (n : ℝ)) *
      ∑' k : ℕ, |deriv (deriv (baskakovT (n + 1) k)) x| * baskakovBasis (n + 1) k x ≤
      (((n : ℝ) + 1) / (n : ℝ)) * (2 * ((n : ℝ) + 2) + 4 * Real.sqrt ((n : ℝ) + 2)) := by
    have heq : (psiWeight x / (n : ℝ)) *
        ∑' k : ℕ, |deriv (deriv (baskakovT (n + 1) k)) x| * baskakovBasis (n + 1) k x =
        (((n : ℝ) + 1) / (n : ℝ)) * ((psiWeight x / ((n : ℝ) + 1)) *
          ∑' k : ℕ, |deriv (deriv (baskakovT (n + 1) k)) x| * baskakovBasis (n + 1) k x) := by
      field_simp [hn0, hn1]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsharp (by positivity)
  have hterm2 : 4 * psiWeight x / ((n : ℝ) * (1 + x) ^ 3) *
      (((n : ℝ) + 1) * 1 + ((n : ℝ) + 1) * x) ≤ 4 * (((n : ℝ) + 1) / (n : ℝ)) := by
    have h1x : 1 + x ≠ 0 := by linarith
    have heq : 4 * psiWeight x / ((n : ℝ) * (1 + x) ^ 3) *
        (((n : ℝ) + 1) * 1 + ((n : ℝ) + 1) * x) =
        4 * (((n : ℝ) + 1) / (n : ℝ)) * (x / (1 + x)) := by
      rw [psiWeight_apply]; field_simp [hn0, h1x]
    rw [heq]
    have hxle : x / (1 + x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [show (0 : ℝ) ≤ 4 * (((n : ℝ) + 1) / (n : ℝ)) by positivity]
  have hsqrt : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hfinal : (((n : ℝ) + 1) / (n : ℝ)) * (2 * ((n : ℝ) + 2) + 4 * ((n : ℝ) / 2) + 4) ≤
      6 * (n : ℝ) := by
    rw [show (((n : ℝ) + 1) / (n : ℝ)) * (2 * ((n : ℝ) + 2) + 4 * ((n : ℝ) / 2) + 4) =
        (((n : ℝ) + 1) * (4 * (n : ℝ) + 8)) / (n : ℝ) by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hcomb : (((n : ℝ) + 1) / (n : ℝ)) * (2 * ((n : ℝ) + 2) + 4 * Real.sqrt ((n : ℝ) + 2)) +
      4 * (((n : ℝ) + 1) / (n : ℝ)) ≤
      (((n : ℝ) + 1) / (n : ℝ)) * (2 * ((n : ℝ) + 2) + 4 * ((n : ℝ) / 2) + 4) := by
    have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := by positivity
    nlinarith
  linarith

private theorem pieceB_le {n : ℕ} (hn : 17 ≤ n) {x : ℝ} (hx : 0 < x) :
    weightW x * (∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) *
        (if k = 0 then 0 else |baskakovT (n + 1) (k - 1) x| * baskakovBasis (n + 1) (k - 1) x)) +
      ∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| *
        baskakovBasis (n + 1) k x)) ≤ 7 * (n : ℝ) := by
  have hn1_le : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1x : 0 < 1 + x := by linarith
  have hnR : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hcore := summable_pieceB_core hn1_le hx
  have hB1_eq : ∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) *
        (if k = 0 then 0 else |baskakovT (n + 1) (k - 1) x| * baskakovBasis (n + 1) (k - 1) x)) =
      2 * (((n : ℝ) + 1) / (n : ℝ)) *
        ∑' j : ℕ, |baskakovT (n + 1) j x| * (((n : ℝ) + 1 + j) / ((n : ℝ) + 1)) *
          baskakovBasis (n + 1) j x := by
    rw [(summable_pieceB1 hn1_le hx).tsum_eq_zero_add]
    simp only [ite_true, mul_zero, zero_add, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [← tsum_mul_left]
    congr 1; ext j
    push_cast; field_simp [hn0, hn1]; ring
  have hB2_le : ∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| *
        baskakovBasis (n + 1) k x) ≤
      2 * (((n : ℝ) + 1) / (n : ℝ)) *
        ∑' k : ℕ, |baskakovT (n + 1) k x| * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) *
          baskakovBasis (n + 1) k x := by
    rw [← tsum_mul_left]
    refine (summable_pieceB2 hn1_le hx).tsum_le_tsum (fun k => ?_) (hcore.mul_left _)
    have hle : ((n : ℝ) + k) / (n : ℝ) ≤ (((n : ℝ) + 1) / (n : ℝ)) *
        (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) := by
      field_simp [hn0, hn1]; nlinarith
    calc
      2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)
        = (((n : ℝ) + k) / (n : ℝ)) *
          (2 * (|baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)) := by ring
      _ ≤ ((((n : ℝ) + 1) / (n : ℝ)) * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1))) *
          (2 * (|baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)) :=
        mul_le_mul_of_nonneg_right hle
          (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (baskakovBasis_nonneg hx.le)))
      _ = 2 * (((n : ℝ) + 1) / (n : ℝ)) *
          (|baskakovT (n + 1) k x| * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) *
            baskakovBasis (n + 1) k x) := by ring
  have hTsq : HasSum (fun k : ℕ => baskakovT (n + 1) k x ^ 2 * baskakovBasis (n + 1) k x)
      (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have h := (hasSum_baskakovPhi (n := n + 1) (by omega) 0 hx).mul_left (((n : ℝ) + 1) ^ 2)
    rw [show ((n : ℝ) + 1) ^ 2 * (0 ^ 2 + 2 + 2 / ((n + 1 : ℕ) : ℝ)) =
        2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) by push_cast; field_simp [hn1]; ring] at h
    refine h.congr_fun fun k => ?_
    push_cast; field_simp [hn1]; ring
  have hcs := tsum_weighted_cauchy_schwarz
    (w := fun k => baskakovBasis (n + 1) k x) (fun _ => baskakovBasis_nonneg hx.le)
    hTsq.summable (hasSum_add_div_sq_mul_baskakovBasis (n := n + 1) (by omega) hx.le).summable
  have hcs_eq : ∑' k : ℕ, |baskakovT (n + 1) k x| * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) *
        baskakovBasis (n + 1) k x =
      ∑' k : ℕ, |baskakovT (n + 1) k x| * |(((n + 1 : ℕ) : ℝ) + k) / ((n + 1 : ℕ) : ℝ)| *
        baskakovBasis (n + 1) k x := by
    congr 1; ext k
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + k) / ((n + 1 : ℕ) : ℝ))]
    push_cast; ring
  rw [hTsq.tsum_eq, (hasSum_add_div_sq_mul_baskakovBasis (n := n + 1) (by omega) hx.le).tsum_eq]
    at hcs
  have hsq2 : (1 + x) ^ 2 + psiWeight x / ((n + 1 : ℕ) : ℝ) ≤
      (1 + x) ^ 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    rw [psiWeight_apply]; push_cast
    have : x * (1 + x) / ((n : ℝ) + 1) ≤ (1 + x) ^ 2 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have heq : (1 + x) ^ 2 + (1 + x) ^ 2 / ((n : ℝ) + 1) =
        (1 + x) ^ 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by field_simp [hn1]; ring
    linarith
  have hsqrt_prod : Real.sqrt (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) *
      Real.sqrt ((1 + x) ^ 2 + psiWeight x / ((n + 1 : ℕ) : ℝ)) ≤
      (1 + x) * ((n : ℝ) + 2) * Real.sqrt 2 := by
    calc
      Real.sqrt (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) *
          Real.sqrt ((1 + x) ^ 2 + psiWeight x / ((n + 1 : ℕ) : ℝ))
        ≤ Real.sqrt (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) *
          Real.sqrt ((1 + x) ^ 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq2) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) *
          ((1 + x) ^ 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) :=
        (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (((1 + x) * ((n : ℝ) + 2)) ^ 2 * 2) := by
        congr 1; field_simp [hn1]
      _ = (1 + x) * ((n : ℝ) + 2) * Real.sqrt 2 := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hnum : 4 * (((n : ℝ) + 1) / (n : ℝ)) * (((n : ℝ) + 2) * Real.sqrt 2) ≤ 7 * (n : ℝ) := by
    have hsq_ineq : (4 * (((n : ℝ) + 1) / (n : ℝ)) * (((n : ℝ) + 2) * Real.sqrt 2)) ^ 2 ≤
        (7 * (n : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow,
        show (4 : ℝ) ^ 2 * (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * (((n : ℝ) + 2) ^ 2 * 2) =
          (32 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) / (n : ℝ) ^ 2 by ring,
        div_le_iff₀ (by positivity)]
      set m : ℝ := (n : ℝ) - 17
      have hm : 0 ≤ m := by linarith
      have hpoly : (7 * (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 -
          32 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2 =
          17 * m ^ 4 + 964 * m ^ 3 + 19270 * m ^ 2 + 153092 * m + 349681 := by
        dsimp [m]; ring
      have hpos : 0 ≤ 17 * m ^ 4 + 964 * m ^ 3 + 19270 * m ^ 2 + 153092 * m + 349681 := by
        positivity
      linarith
    nlinarith [Real.sqrt_nonneg 2,
      show (0 : ℝ) ≤ 4 * (((n : ℝ) + 1) / (n : ℝ)) * (((n : ℝ) + 2) * Real.sqrt 2) by positivity]
  calc
    weightW x * (_ + _)
      ≤ (1 + x)⁻¹ * (4 * (((n : ℝ) + 1) / (n : ℝ)) *
          ∑' k : ℕ, |baskakovT (n + 1) k x| * (((n : ℝ) + 1 + k) / ((n : ℝ) + 1)) *
            baskakovBasis (n + 1) k x) := by
        rw [weightW_apply]
        exact mul_le_mul_of_nonneg_left (by linarith [hB1_eq, hB2_le]) (by positivity)
    _ ≤ (1 + x)⁻¹ * (4 * (((n : ℝ) + 1) / (n : ℝ)) * ((1 + x) * ((n : ℝ) + 2) * Real.sqrt 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        rw [hcs_eq]
        exact hcs.trans hsqrt_prod
    _ = 4 * (((n : ℝ) + 1) / (n : ℝ)) * (((n : ℝ) + 2) * Real.sqrt 2) := by
        field_simp [h1x.ne']
    _ ≤ 7 * (n : ℝ) := hnum

private theorem pieceC_le {n : ℕ} (hn : 17 ≤ n) {x : ℝ} (hx : 0 < x) :
    ∑' k : ℕ, |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
        baskakovBasis (n + 1) k x ≤ 4 * (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1x : 0 < 1 + x := by linarith
  have hnR : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hcs := tsum_weighted_cauchy_schwarz
    (w := fun k => baskakovBasis (n + 1) k x) (fun _ => baskakovBasis_nonneg hx.le)
    (hasSum_baskakovT_sq_shift (by omega) hx).summable
    (hasSum_one_sub_baskakovT_sq_shift (by omega) hx).summable
  rw [(hasSum_baskakovT_sq_shift (by omega) hx).tsum_eq,
    (hasSum_one_sub_baskakovT_sq_shift (by omega) hx).tsum_eq] at hcs
  have hfrac : psiWeight x / ((1 + x) ^ 2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
    rw [psiWeight_apply]
    have h1 : x * (1 + x) / ((1 + x) ^ 2 * ((n : ℝ) + 1)) ≤
        (1 + x) ^ 2 / ((1 + x) ^ 2 * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : (1 + x) ^ 2 / ((1 + x) ^ 2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      field_simp [h1x.ne', hn1]
    linarith
  have hsum1 : ((n : ℝ) + 1) ^ 2 * (2 + 2 / ((n : ℝ) + 1)) +
      4 * ((n : ℝ) + 1) ^ 2 / (1 + x) ^ 2 * (psiWeight x / ((n : ℝ) + 1)) ≤
      2 * ((n : ℝ) + 1) * ((n : ℝ) + 4) := by
    have heq1 : ((n : ℝ) + 1) ^ 2 * (2 + 2 / ((n : ℝ) + 1)) =
        2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by field_simp [hn1]; ring
    have heq2 : 4 * ((n : ℝ) + 1) ^ 2 / (1 + x) ^ 2 * (psiWeight x / ((n : ℝ) + 1)) =
        4 * ((n : ℝ) + 1) ^ 2 * (psiWeight x / ((1 + x) ^ 2 * ((n : ℝ) + 1))) := by
      field_simp [h1x.ne', hn1]
    have hle2 : 4 * ((n : ℝ) + 1) ^ 2 * (psiWeight x / ((1 + x) ^ 2 * ((n : ℝ) + 1))) ≤
        4 * ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    have heq3 : 4 * ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) = 4 * ((n : ℝ) + 1) := by
      field_simp [hn1]
    linarith
  have hsum2 : 1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2 +
      4 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 * (1 + x) ^ 2) * (psiWeight x / ((n : ℝ) + 1)) ≤
      1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 4) / (n : ℝ) ^ 2 := by
    have heq2 : 4 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 * (1 + x) ^ 2) *
        (psiWeight x / ((n : ℝ) + 1)) =
        (4 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * (psiWeight x / ((1 + x) ^ 2 * ((n : ℝ) + 1))) := by
      field_simp [hn0, hn1, h1x.ne']
    have hle2 : (4 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) *
        (psiWeight x / ((1 + x) ^ 2 * ((n : ℝ) + 1))) ≤
        (4 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    have heq3 : (4 * ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * (1 / ((n : ℝ) + 1)) =
        4 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 := by field_simp [hn0, hn1]
    have heq4 : 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2 +
        4 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 =
        2 * ((n : ℝ) + 1) * ((n : ℝ) + 4) / (n : ℝ) ^ 2 := by ring
    linarith
  have hprod : (2 * ((n : ℝ) + 1) * ((n : ℝ) + 4)) *
      (1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 4) / (n : ℝ) ^ 2) ≤ (4 * (n : ℝ)) ^ 2 := by
    set u : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 4)
    have hu_le : u ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by dsimp [u]; nlinarith
    have hu_pos : 0 ≤ u := by dsimp [u]; positivity
    have hdiv_le : 2 * u / (n : ℝ) ^ 2 ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : (2 * u) * (1 + 2 * u / (n : ℝ) ^ 2) ≤ (3 * (n : ℝ) ^ 2) * 4 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw [show 2 * ((n : ℝ) + 1) * ((n : ℝ) + 4) = 2 * u by dsimp [u]; ring]
    nlinarith
  calc
    ∑' k : ℕ, |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| * baskakovBasis (n + 1) k x
      ≤ Real.sqrt _ * Real.sqrt _ := hcs
    _ ≤ Real.sqrt (2 * ((n : ℝ) + 1) * ((n : ℝ) + 4)) *
        Real.sqrt (1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 4) / (n : ℝ) ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hsum1) (Real.sqrt_le_sqrt hsum2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((2 * ((n : ℝ) + 1) * ((n : ℝ) + 4)) *
        (1 + 2 * ((n : ℝ) + 1) * ((n : ℝ) + 4) / (n : ℝ) ^ 2)) :=
      (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt ((4 * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = 4 * (n : ℝ) := Real.sqrt_sq (by positivity)

/-- Combined kernel bound for Lemma 6.2 (eqs. (6.5)–(6.9)):
`w(x) \sum_{k=0}^\infty ((n + k)/n) |\widetilde{\mathcal{D}} \widetilde{\mathcal{P}}_{n,k}(x)|
  \le 17 n` for `n ≥ 17` and `x > 0`. -/
theorem weightW_mul_tsum_abs_wcD_modBaskakovBasis_le {n : ℕ} (hn : 17 ≤ n) {x : ℝ} (hx : 0 < x) :
    weightW x * ∑' k : ℕ, (((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) x| ≤
      17 * (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have h1x : 0 < 1 + x := by linarith
  have hA := (summable_pieceA hn1 hx).mul_left (1 + x)
  have hB1 := summable_pieceB1 hn1 hx
  have hB2 := summable_pieceB2 hn1 hx
  have hC := (summable_pieceC hn1 hx).mul_left (1 + x)
  have hle : ∑' k : ℕ, (((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) x| ≤
      ∑' k : ℕ, ((((1 + x) * ((psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
            baskakovBasis (n + 1) k x) +
          2 * ((((n : ℝ) + k) / (n : ℝ)) *
            (if k = 0 then 0 else |baskakovT (n + 1) (k - 1) x| *
              baskakovBasis (n + 1) (k - 1) x))) +
        2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| * baskakovBasis (n + 1) k x)) +
        (1 + x) * (|baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
          baskakovBasis (n + 1) k x)) :=
    (summable_abs_wcD_modBaskakovBasis hn1 hx).tsum_le_tsum
      (fun _ => abs_wcD_modBaskakovBasis_pointwise_le hn1 hx) (((hA.add hB1).add hB2).add hC)
  rw [((hA.add hB1).add hB2).tsum_add hC, (hA.add hB1).tsum_add hB2, hA.tsum_add hB1] at hle
  have hA_eq : ∑' k : ℕ, (1 + x) * ((psiWeight x / (n : ℝ)) *
        |deriv (deriv (baskakovT n k)) x| * baskakovBasis (n + 1) k x) =
      (1 + x) * ∑' k : ℕ, (psiWeight x / (n : ℝ)) *
        |deriv (deriv (baskakovT n k)) x| * baskakovBasis (n + 1) k x := tsum_mul_left
  have hC_eq : ∑' k : ℕ, (1 + x) * (|baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
        baskakovBasis (n + 1) k x) =
      (1 + x) * ∑' k : ℕ, |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
        baskakovBasis (n + 1) k x := tsum_mul_left
  rw [hA_eq, hC_eq] at hle
  have hmulW := mul_le_mul_of_nonneg_left hle (by rw [weightW_apply]; positivity : 0 ≤ weightW x)
  have hsplit : weightW x * ((((1 + x) * (∑' k : ℕ, (psiWeight x / (n : ℝ)) *
          |deriv (deriv (baskakovT n k)) x| * baskakovBasis (n + 1) k x) +
        ∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) *
          (if k = 0 then 0 else |baskakovT (n + 1) (k - 1) x| * baskakovBasis (n + 1) (k - 1) x))) +
        ∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| *
          baskakovBasis (n + 1) k x)) +
        (1 + x) * ∑' k : ℕ, |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
          baskakovBasis (n + 1) k x) =
      (∑' k : ℕ, (psiWeight x / (n : ℝ)) * |deriv (deriv (baskakovT n k)) x| *
          baskakovBasis (n + 1) k x) +
      weightW x * (∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) *
          (if k = 0 then 0 else |baskakovT (n + 1) (k - 1) x| * baskakovBasis (n + 1) (k - 1) x)) +
        ∑' k : ℕ, 2 * ((((n : ℝ) + k) / (n : ℝ)) * |baskakovT (n + 1) k x| *
          baskakovBasis (n + 1) k x)) +
      (∑' k : ℕ, |baskakovT n k x| * |1 - (n : ℝ)⁻¹ * baskakovT n k x| *
          baskakovBasis (n + 1) k x) := by
    rw [weightW_apply]; field_simp [h1x.ne']; ring
  rw [hsplit] at hmulW
  have hPa := pieceA_le hn hx
  have hPb := pieceB_le hn hx
  have hPc := pieceC_le hn hx
  linarith

end

end Papers.arxiv_2506_14392

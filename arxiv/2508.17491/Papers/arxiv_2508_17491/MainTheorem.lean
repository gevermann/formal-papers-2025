module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E Andrews, Moshe Newman, "A
   Refinement of the Crank-Mex Theorem", arXiv:2508.17491, https://arxiv.org/abs/2508.17491,
   DOI: https://doi.org/10.1007/s11139-025-01236-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17491.CrankGenFun
public import Papers.arxiv_2508_17491.Defs
public import Papers.arxiv_2508_17491.MexGenFun
public import Papers.arxiv_2508_17491.SeriesIdentities

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Proof of the Refinement of the Crank--Mex Theorem

Formalization of Section 3 and the main theorems of Andrews--Newman (`arXiv:2508.17491`):

1. Expanding `(z * q ^ 2; q)_∞ * mexGenFun z q` and `(z * q ^ 2; q)_∞ * crankGenFun z q` as power
   series in `z` for fixed `q` with `‖q‖ < 1` via Euler's second $q$-exponential identity.
2. Cancellation of the first two right-hand terms and evaluation of the third term's `z^N`
   coefficient via the alternating $q$-binomial identity and Cauchy's finite $q$-binomial theorem.
3. Equality `mexGenFun z q = crankGenFun z q` on `‖z‖ < 1`, `‖q‖ < 1`, coefficient extraction via
   analytic power-series uniqueness (`HasFPowerSeriesAt`), proofs of the refined Crank--Mex
   equality (`theorem2`, generalized to all `n, k : ℕ`) and total Crank--Mex equality (`theorem1`),
   and concrete non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2508_17491.mexGenFun_eq_crankGenFun`: equality $M(z, q) = K(z, q)$ on the
  bidisk $\lVert z \rVert < 1$, $\lVert q \rVert < 1$.
* `Papers.arxiv_2508_17491.hasSum_crankGenFun`: combinatorial generating-function expansion of
  `crankGenFun z q`.
* `Papers.arxiv_2508_17491.theorem2`: refined Crank--Mex equality for all `n, k : ℕ`
  (generalizing the $n \ge 1$ statement).
* `Papers.arxiv_2508_17491.theorem1`: total Crank--Mex equality for all $n \in \mathbb{N}$.
* `Papers.arxiv_2508_17491.crank_mex_witnesses`: concrete non-vacuity checks on small
  partitions including the swapping witness at $n = 4, k = 1$.

## Source correspondence

* `Crank-Mex_Theorem.tex`:
  - Section 3: `mexGenFun_eq_crankGenFun`.
  - `\label{thm2}`: `theorem2`.
  - `\label{thm1}`: `theorem1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17491

open scoped Finset

/-! ### Section 3 helpers: infinite-product clearing and $z^N$ coefficient identities -/

private lemma norm_mul_sq_lt_one {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) : ‖z * q ^ 2‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz

private lemma qPochhammer_ne_zero_of_norm_lt_one {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (k : ℕ) : TauCeti.qPochhammer a q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  have hlt : ‖a * q ^ j‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : 1 - q ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq; exact lt_irrefl 1 hq

private lemma exists_norm_inv_qPochhammer_le {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖(TauCeti.qPochhammer a q k)⁻¹‖ ≤ C := by
  have hainf : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (TauCeti.qPochhammer a q k)⁻¹)
      Filter.atTop (nhds (TauCeti.qPochhammerInf a q)⁻¹) :=
    (TauCeti.tendsto_qPochhammer hq a).inv₀ hainf
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ‖(TauCeti.qPochhammer a q k)⁻¹‖ ≤ ‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ one_pos)] with k hk
    change dist _ _ < 1 at hk
    rw [dist_eq_norm] at hk
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a q k)⁻¹ (TauCeti.qPochhammerInf a q)⁻¹]
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ ‖(TauCeti.qPochhammer a q k)⁻¹‖
  refine ⟨max (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1) B, by positivity, fun k ↦ ?_⟩
  rcases le_or_gt N k with hle | hlt
  · exact (hN k hle).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun j ↦ ‖(TauCeti.qPochhammer a q j)⁻¹‖)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma choose_two_add_two (n : ℕ) : (n + 2).choose 2 = n.choose 2 + 2 * n + 1 := by
  rw [choose_two_succ, choose_two_succ]; ring

private lemma neg_one_pow_sub {m k : ℕ} (h : k ≤ m) :
    (-1 : ℂ) ^ (m - k) = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k := by
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : ℂ) ^ (m - k) = (-1 : ℂ) ^ (m - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq, mul_one]
    _ = ((-1 : ℂ) ^ (m - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
    _ = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k := by rw [← pow_add, Nat.sub_add_cancel h]

private noncomputable def lhsZCoeff (q : ℂ) (N : ℕ) : ℂ :=
  if N = 0 then 1 else (-1 : ℂ) ^ (N + 1) * q ^ ((N + 2).choose 2) / (1 - q)

private lemma hasSum_qPochhammerInf_mul_mexGenFun {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ lhsZCoeff q N * z ^ N)
      (TauCeti.qPochhammerInf (z * q ^ 2) q * mexGenFun z q) := by
  have hpinf : TauCeti.qPochhammerInf (z * q ^ 2) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_mul_sq_lt_one hz hq)
  rw [mexGenFun_eq_inv_qPochhammerInf_mul z q hq, ← mul_assoc, mul_inv_cancel₀ hpinf, one_mul]
  have hs := summable_mexGenFun_alt_term z q hq
  have hzero : lhsZCoeff q 0 * z ^ 0 = 1 := by simp [lhsZCoeff]
  have hsucc : ∀ n : ℕ, lhsZCoeff q (n + 1) * z ^ (n + 1) =
      (-1 : ℂ) ^ (n + 2) * z ^ (n + 1) * q ^ ((n + 3).choose 2) / (1 - q) := fun n ↦ by
    simp only [lhsZCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega]
    ring
  have hsum_eq :
      (1 : ℂ) + ∑' n : ℕ, (-1 : ℂ) ^ (n + 2) * z ^ (n + 1) * q ^ ((n + 3).choose 2) / (1 - q) =
        lhsZCoeff q 0 * z ^ 0 + ∑' n : ℕ, lhsZCoeff q (n + 1) * z ^ (n + 1) := by
    rw [hzero, tsum_congr fun n ↦ (hsucc n).symm]
  rw [hsum_eq]
  have hs' : Summable fun n : ℕ ↦ lhsZCoeff q (n + 1) * z ^ (n + 1) :=
    hs.congr fun n ↦ (hsucc n).symm
  exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hs'.hasSum)

private lemma crankFirstTwo_zCoeff_cancel {q : ℂ} (hq : ‖q‖ < 1) {N : ℕ} (hN : 1 ≤ N) :
    ((-1 : ℂ) ^ N * q ^ ((N + 1).choose 2) / TauCeti.qPochhammer q q N) +
      ∑' n : ℕ, (-1 : ℂ) ^ (N - 1) * q ^ (n + 1) *
        q ^ ((N - 1) * (n + 2) + (N - 1).choose 2) / TauCeti.qPochhammer q q (N - 1) =
      0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  rw [Nat.succ_eq_add_one]
  simp only [Nat.add_sub_cancel]
  have hqN : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hterm : ∀ n : ℕ,
      (-1 : ℂ) ^ k * q ^ (n + 1) * q ^ (k * (n + 2) + k.choose 2) / TauCeti.qPochhammer q q k =
        ((-1 : ℂ) ^ k * q ^ (2 * k + 1 + k.choose 2) / TauCeti.qPochhammer q q k) *
          (q ^ (k + 1)) ^ n := fun n ↦ by
    rw [← pow_mul, div_mul_eq_mul_div, mul_assoc ((-1 : ℂ) ^ k) (q ^ (n + 1)),
      mul_assoc ((-1 : ℂ) ^ k) (q ^ (2 * k + 1 + k.choose 2)), ← pow_add, ← pow_add]
    congr 2
    rw [show (n + 1) + (k * (n + 2) + k.choose 2) = (2 * k + 1 + k.choose 2) + (k + 1) * n by
      ring]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqN]
  have hch : k.choose 2 + 2 * k + 1 = (k + 2).choose 2 := by
    rw [choose_two_succ (k + 1), choose_two_succ k]; ring
  have hpoch : TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) = TauCeti.qPochhammer q q (k + 1) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have hne1 : 1 - q ^ (k + 1) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hqN; exact lt_irrefl 1 hqN
  have hnek : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_norm_lt_one hq hq k
  rw [← hpoch, pow_succ (-1 : ℂ) k]
  field_simp [hne1, hnek]
  rw [show 2 * k + 1 + k.choose 2 = k.choose 2 + 2 * k + 1 by ring, hch]
  ring

private lemma qPochhammerInf_mul_crankGenFun_prefix {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (z * q ^ 2) q *
        ((1 - z * q) + ∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) =
      1 := by
  have hw : ‖z * q ^ 2‖ < 1 := norm_mul_sq_lt_one hz hq
  have hshift1 : TauCeti.qPochhammerInf (z * q ^ 2) q * (1 - z * q) =
      TauCeti.qPochhammerInf (z * q) q := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift hq (z * q)
    rw [show z * q * q = z * q ^ 2 by ring] at hs
    rw [mul_comm, ← hs]
  have hsum1 : HasSum
      (fun N : ℕ ↦ ((-1 : ℂ) ^ N * q ^ ((N + 1).choose 2) / TauCeti.qPochhammer q q N) * z ^ N)
      (TauCeti.qPochhammerInf (z * q ^ 2) q * (1 - z * q)) := by
    rw [hshift1]
    refine (QCalculus.hasSum_euler_qPochhammerInf hq (z * q)).congr_fun fun N ↦ ?_
    rw [mul_pow, choose_two_succ N, pow_add q (N.choose 2) N]
    ring
  let G : ℕ × ℕ → ℂ := fun p ↦
    (-1 : ℂ) ^ p.2 * q ^ (p.1 + 1) * q ^ (p.2 * (p.1 + 2) + p.2.choose 2) /
      TauCeti.qPochhammer q q p.2 * z ^ (p.2 + 1)
  have hG_sum : Summable G := by
    obtain ⟨C, hC, hle⟩ := exists_norm_inv_qPochhammer_le hq hq
    have hgeom : Summable fun p : ℕ × ℕ ↦ C * (‖q‖ ^ p.1 * ‖z‖ ^ p.2) :=
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg z) hz)
        (fun _ ↦ pow_nonneg (norm_nonneg q) _)
        (fun _ ↦ pow_nonneg (norm_nonneg z) _)).mul_left C
    refine Summable.of_norm_bounded hgeom fun p ↦ ?_
    dsimp only [G]
    have hpowq : ‖q‖ ^ (p.1 + 1) * ‖q‖ ^ (p.2 * (p.1 + 2) + p.2.choose 2) ≤ ‖q‖ ^ p.1 := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have hpowz : ‖z‖ ^ (p.2 + 1) ≤ ‖z‖ ^ p.2 :=
      pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.le_succ p.2)
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_pow, norm_pow, norm_pow]
    calc ‖q‖ ^ (p.1 + 1) * ‖q‖ ^ (p.2 * (p.1 + 2) + p.2.choose 2) *
          ‖(TauCeti.qPochhammer q q p.2)⁻¹‖ * ‖z‖ ^ (p.2 + 1)
        ≤ ‖q‖ ^ p.1 * C * ‖z‖ ^ p.2 := by gcongr; exact hle p.2
      _ = C * (‖q‖ ^ p.1 * ‖z‖ ^ p.2) := by ring
  have hG1 : ∀ n : ℕ, Summable fun s : ℕ ↦ G (n, s) :=
    fun n ↦ hG_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have hprod_eq : (∑' p : ℕ × ℕ, G p) =
      TauCeti.qPochhammerInf (z * q ^ 2) q *
        ∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n := by
    rw [hG_sum.tsum_prod' hG1]
    have hrow : ∀ n : ℕ, (∑' s : ℕ, G (n, s)) =
        TauCeti.qPochhammerInf (z * q ^ 2) q *
          (z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) := fun n ↦ by
      have heuler := QCalculus.tsum_euler_qPochhammerInf hq (z * q ^ (n + 2))
      have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (z * q ^ 2) n
      have hne : TauCeti.qPochhammer (z * q ^ 2) q n ≠ 0 :=
        qPochhammer_ne_zero_of_norm_lt_one hw hq n
      rw [show z * q ^ 2 * q ^ n = z * q ^ (n + 2) by rw [mul_assoc, ← pow_add, add_comm 2 n]]
        at hfac
      have hshift_n :
          TauCeti.qPochhammerInf (z * q ^ 2) q *
              (z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) =
            z * q ^ (n + 1) * TauCeti.qPochhammerInf (z * q ^ (n + 2)) q := by
        rw [hfac]; field_simp [hne]
      rw [hshift_n, ← heuler, ← tsum_mul_left]
      refine tsum_congr fun s ↦ ?_
      dsimp only [G]
      rw [mul_pow, ← pow_mul, mul_comm (n + 2) s, pow_add q (s * (n + 2)) (s.choose 2),
        pow_succ z s]
      ring
    simp_rw [hrow]
    have hs_div : Summable fun n : ℕ ↦ z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n := by
      have hs_rows : Summable fun n : ℕ ↦ ∑' s : ℕ, G (n, s) := hG_sum.prod
      simp_rw [hrow] at hs_rows
      refine (hs_rows.mul_left (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹).congr fun n ↦ ?_
      have hpinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hw
      rw [← mul_assoc, inv_mul_cancel₀ hpinf, one_mul]
    rw [hs_div.tsum_mul_left]
  have hG_s : HasSum (fun s : ℕ ↦ ∑' n : ℕ, G (n, s))
      (TauCeti.qPochhammerInf (z * q ^ 2) q *
        ∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) := by
    rw [← hprod_eq]
    have hswap := hG_sum.prod_symm.hasSum.prod_fiberwise fun s ↦
      (hG_sum.prod_symm.prod_factor s).hasSum
    rwa [← (Equiv.prodComm ℕ ℕ).tsum_eq G]
  have hsum2 : HasSum
      (fun N : ℕ ↦
        (if N = 0 then (0 : ℂ) else
          ∑' n : ℕ, (-1 : ℂ) ^ (N - 1) * q ^ (n + 1) *
            q ^ ((N - 1) * (n + 2) + (N - 1).choose 2) / TauCeti.qPochhammer q q (N - 1)) *
          z ^ N)
      (TauCeti.qPochhammerInf (z * q ^ 2) q *
        ∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) := by
    have hshifted : HasSum
        (fun s : ℕ ↦
          (∑' n : ℕ, (-1 : ℂ) ^ s * q ^ (n + 1) *
            q ^ (s * (n + 2) + s.choose 2) / TauCeti.qPochhammer q q s) * z ^ (s + 1))
        (TauCeti.qPochhammerInf (z * q ^ 2) q *
          ∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) := by
      refine hG_s.congr_fun fun s ↦ ?_
      rw [← tsum_mul_right]
    refine (Nat.succ_injective.hasSum_iff fun N hN ↦ ?_).mp (hshifted.congr_fun fun s ↦ ?_)
    · rcases N with _ | k
      · simp
      · exact absurd ⟨k, rfl⟩ hN
    · dsimp only [Function.comp_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero s)), Nat.succ_sub_one]
  have hcomb : HasSum (fun N : ℕ ↦ if N = 0 then (1 : ℂ) else 0)
      (TauCeti.qPochhammerInf (z * q ^ 2) q *
        ((1 - z * q) + ∑' n : ℕ, z * q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n)) := by
    rw [mul_add]
    refine (hsum1.add hsum2).congr_fun fun N ↦ ?_
    rcases N with _ | K
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero K)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero K)), ← add_mul,
        crankFirstTwo_zCoeff_cancel hq (Nat.succ_pos K), zero_mul]
  exact hcomb.unique (hasSum_ite_eq 0 (1 : ℂ))

private lemma crankThird_qExponent_step1 {n m N : ℕ} (hmn : m + n + 1 ≤ N) :
    (n + 1) + (m + n + 1) * (n + 2) + (N - (m + n + 1) + 1).choose 2 +
        (N - (m + n + 1)) * (n + 1) =
      N + (n + 1) + (n + 1) * N + (N - (m + n + 1)).choose 2 := by
  have hadd : (m + n + 1) + (N - (m + n + 1)) = N := Nat.add_sub_of_le hmn
  rw [choose_two_succ]
  nlinarith

private lemma crankThird_qExponent_step2 {n N : ℕ} (hn : n < N) :
    N + (n + 1) + (n + 1) * N + (N - n).choose 2 =
      (N + 1).choose 2 + N + (n + 2).choose 2 := by
  have h2 : 2 * (N + (n + 1) + (n + 1) * N + (N - n).choose 2) =
      2 * ((N + 1).choose 2 + N + (n + 2).choose 2) := by
    simp only [mul_add, two_mul_choose_two]
    rw [show N + 1 - 1 = N by omega, show n + 2 - 1 = n + 1 by omega]
    have hn1 : 1 ≤ N - n := by omega
    zify [hn.le, hn1]
    ring
  omega

private noncomputable def crankThirdTriple (z q : ℂ) (x : ℕ × ℕ × ℕ) : ℂ :=
  q ^ ((x.1 + 1) + (x.2.1 + x.1 + 1) * (x.1 + 2) + (x.2.2 + 1).choose 2 + x.2.2 * (x.1 + 1)) *
      (-1 : ℂ) ^ x.2.2 /
    (TauCeti.qPochhammer q q (x.2.1 + x.1 + 1) * TauCeti.qPochhammer q q x.2.2) *
    z ^ (x.2.1 + x.1 + 1 + x.2.2)

private lemma summable_crankThirdTriple {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    Summable (crankThirdTriple z q) := by
  obtain ⟨C, hC, hle⟩ := exists_norm_inv_qPochhammer_le hq hq
  have hgeom :
      Summable fun x : ℕ × ℕ × ℕ ↦ (C * C) * (‖q‖ ^ x.1 * (‖q‖ ^ x.2.1 * ‖q‖ ^ x.2.2)) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun _ ↦ pow_nonneg (norm_nonneg q) _))
      (fun _ ↦ pow_nonneg (norm_nonneg q) _)
      (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg q) _))).mul_left
      (C * C)
  refine Summable.of_norm_bounded hgeom fun x ↦ ?_
  dsimp only [crankThirdTriple]
  have hexp : x.1 + x.2.1 + x.2.2 ≤
      (x.1 + 1) + (x.2.1 + x.1 + 1) * (x.1 + 2) + (x.2.2 + 1).choose 2 + x.2.2 * (x.1 + 1) := by
    have hmul1 : x.2.1 ≤ (x.2.1 + x.1 + 1) * (x.1 + 2) :=
      (Nat.le_add_right x.2.1 (x.1 + 1)).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hmul2 : x.2.2 ≤ x.2.2 * (x.1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpowq :
      ‖q‖ ^ ((x.1 + 1) + (x.2.1 + x.1 + 1) * (x.1 + 2) + (x.2.2 + 1).choose 2 +
          x.2.2 * (x.1 + 1)) ≤
        ‖q‖ ^ (x.1 + x.2.1 + x.2.2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have hpowz : ‖z‖ ^ (x.2.1 + x.1 + 1 + x.2.2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
    norm_one, one_pow, mul_one, norm_pow]
  calc
    ‖q‖ ^ ((x.1 + 1) + (x.2.1 + x.1 + 1) * (x.1 + 2) + (x.2.2 + 1).choose 2 +
          x.2.2 * (x.1 + 1)) *
        (‖(TauCeti.qPochhammer q q (x.2.1 + x.1 + 1))⁻¹‖ *
          ‖(TauCeti.qPochhammer q q x.2.2)⁻¹‖) *
        ‖z‖ ^ (x.2.1 + x.1 + 1 + x.2.2)
        ≤ ‖q‖ ^ (x.1 + x.2.1 + x.2.2) * (C * C) * 1 := by
          gcongr
          · exact hle (x.2.1 + x.1 + 1)
          · exact hle x.2.2
    _ = (C * C) * (‖q‖ ^ x.1 * (‖q‖ ^ x.2.1 * ‖q‖ ^ x.2.2)) := by
          rw [mul_one, pow_add, pow_add]; ring

private lemma qPochhammerInf_mul_crankThird_eq_tsum {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (z * q ^ 2) q *
        (∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
          ∑' m : ℕ, z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
            TauCeti.qPochhammer q q (m + n + 1)) =
      ∑' x : ℕ × ℕ × ℕ, crankThirdTriple z q x := by
  have hw : ‖z * q ^ 2‖ < 1 := norm_mul_sq_lt_one hz hq
  have hs := summable_crankThirdTriple hz hq
  have h1 : ∀ n : ℕ, Summable fun p : ℕ × ℕ ↦ crankThirdTriple z q (n, p) :=
    fun n ↦ hs.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have h2 : ∀ n m : ℕ, Summable fun s : ℕ ↦ crankThirdTriple z q (n, m, s) :=
    fun n m ↦ (h1 n).comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  rw [← tsum_mul_left, hs.tsum_prod' h1]
  refine tsum_congr fun n ↦ ?_
  rw [(h1 n).tsum_prod' (h2 n)]
  have hshift :
      TauCeti.qPochhammerInf (z * q ^ 2) q *
          (q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n) =
        q ^ (n + 1) * TauCeti.qPochhammerInf (z * q ^ (n + 2)) q := by
    have hne : TauCeti.qPochhammer (z * q ^ 2) q n ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hw hq n
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (z * q ^ 2) n
    rw [show z * q ^ 2 * q ^ n = z * q ^ (n + 2) by rw [mul_assoc, ← pow_add, add_comm 2 n]]
      at hfac
    rw [hfac]
    field_simp [hne]
  rw [← mul_assoc, hshift, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have heuler := QCalculus.tsum_euler_qPochhammerInf hq (z * q ^ (n + 2))
  have hprod_eq :
      (q ^ (n + 1) * TauCeti.qPochhammerInf (z * q ^ (n + 2)) q) *
          (z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) / TauCeti.qPochhammer q q (m + n + 1)) =
        (q ^ (n + 1) *
            (z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) / TauCeti.qPochhammer q q (m + n + 1))) *
          ∑' s : ℕ, (-1 : ℂ) ^ s * q ^ (s.choose 2) * (z * q ^ (n + 2)) ^ s /
            TauCeti.qPochhammer q q s := by
    rw [heuler]; ring
  rw [hprod_eq, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  dsimp only [crankThirdTriple]
  rw [mul_pow, ← pow_mul, choose_two_succ s,
    show (n + 1) + (m + n + 1) * (n + 2) + (s.choose 2 + s) + s * (n + 1) =
        ((n + 1) + (m + n + 1) * (n + 2)) + (s.choose 2 + (n + 2) * s) by ring,
    pow_add q ((n + 1) + (m + n + 1) * (n + 2)),
    pow_add q (n + 1) ((m + n + 1) * (n + 2)),
    pow_add q (s.choose 2),
    pow_add z (m + n + 1) s]
  ring

private noncomputable def crankThirdZCoeff (q : ℂ) (N : ℕ) : ℂ :=
  if N = 0 then 0 else
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (N - n),
      q ^ ((n + 1) + (m + n + 1) * (n + 2) + (N - (m + n + 1) + 1).choose 2 +
          (N - (m + n + 1)) * (n + 1)) * (-1 : ℂ) ^ (N - (m + n + 1)) /
        (TauCeti.qPochhammer q q (m + n + 1) * TauCeti.qPochhammer q q (N - (m + n + 1)))

private lemma crankThirdZCoeff_eq_lhsZCoeff {q : ℂ} (hq : ‖q‖ < 1) {N : ℕ} (hN : 1 ≤ N) :
    crankThirdZCoeff q N = lhsZCoeff q N := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  rw [Nat.succ_eq_add_one]
  simp only [crankThirdZCoeff, lhsZCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hqN_ne : TauCeti.qPochhammer q q (K + 1) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one hq hq (K + 1)
  have hstep1 :
      (∑ n ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1 - n),
        q ^ ((n + 1) + (m + n + 1) * (n + 2) + (K + 1 - (m + n + 1) + 1).choose 2 +
            (K + 1 - (m + n + 1)) * (n + 1)) * (-1 : ℂ) ^ (K + 1 - (m + n + 1)) /
          (TauCeti.qPochhammer q q (m + n + 1) * TauCeti.qPochhammer q q (K + 1 - (m + n + 1)))) =
      ∑ n ∈ Finset.range (K + 1),
        q ^ ((K + 1) + (n + 1) + (n + 1) * (K + 1)) / TauCeti.qPochhammer q q (K + 1) *
          ∑ m ∈ Finset.range (K + 1 - n),
            (-1 : ℂ) ^ (K - n - m) * q ^ ((K - n - m).choose 2) *
              QAnalogue.qBinom q (K + 1) (m + n + 1) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hmn : m + n + 1 ≤ K + 1 := by omega
    have hsub : K + 1 - (m + n + 1) = K - n - m := by omega
    have hbin := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmn
    have hexp := crankThird_qExponent_step1 hmn
    have hm1_ne : TauCeti.qPochhammer q q (m + n + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hq hq (m + n + 1)
    have hsub_ne : TauCeti.qPochhammer q q (K + 1 - (m + n + 1)) ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hq hq (K + 1 - (m + n + 1))
    rw [hexp, pow_add q ((K + 1) + (n + 1) + (n + 1) * (K + 1)), hsub, hbin, ← hsub]
    field_simp [hqN_ne, hm1_ne, hsub_ne]
  have hstep2 :
      (∑ n ∈ Finset.range (K + 1),
        q ^ ((K + 1) + (n + 1) + (n + 1) * (K + 1)) / TauCeti.qPochhammer q q (K + 1) *
          ∑ m ∈ Finset.range (K + 1 - n),
            (-1 : ℂ) ^ (K - n - m) * q ^ ((K - n - m).choose 2) *
              QAnalogue.qBinom q (K + 1) (m + n + 1)) =
      ∑ n ∈ Finset.range (K + 1),
        q ^ ((K + 1) + (n + 1) + (n + 1) * (K + 1)) / TauCeti.qPochhammer q q (K + 1) *
          ((-1 : ℂ) ^ (K - n) * q ^ ((K - n + 1).choose 2) * QAnalogue.qBinom q K n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    congr 1
    have href :
        (∑ m ∈ Finset.range (K + 1 - n),
          (-1 : ℂ) ^ (K - n - m) * q ^ ((K - n - m).choose 2) *
            QAnalogue.qBinom q (K + 1) (m + n + 1)) =
        ∑ j ∈ Finset.range (K + 1 - n),
          (-1 : ℂ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q (K + 1) j := by
      rw [← Finset.sum_range_reflect (fun j ↦
        (-1 : ℂ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q (K + 1) j) (K + 1 - n)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h1 : K + 1 - n - 1 - j = K - n - j := by omega
      have h2 : K + 1 - (K - n - j) = j + n + 1 := by omega
      rw [h1, ← h2, QAnalogue.qBinom_sub_self q (by omega : K - n - j ≤ K + 1)]
    rw [href, show K + 1 - n = (K - n) + 1 by omega, lemma3_qBinom q K (K - n),
      QAnalogue.qBinom_sub_self q (by omega : n ≤ K)]
  have hstep3 :
      (∑ n ∈ Finset.range (K + 1),
        q ^ ((K + 1) + (n + 1) + (n + 1) * (K + 1)) / TauCeti.qPochhammer q q (K + 1) *
          ((-1 : ℂ) ^ (K - n) * q ^ ((K - n + 1).choose 2) * QAnalogue.qBinom q K n)) =
      ((-1 : ℂ) ^ (K + 2) * q ^ ((K + 3).choose 2) / TauCeti.qPochhammer q q (K + 1)) *
        ∑ n ∈ Finset.range (K + 1),
          (-1 : ℂ) ^ n * q ^ (n.choose 2) * QAnalogue.qBinom q K n * (q ^ 2) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have hpowq := crankThird_qExponent_step2 hn
    have hsub1 : K + 1 - n = K - n + 1 := by omega
    have hch_n := choose_two_add_two n
    have hch_K : (K + 3).choose 2 = (K + 2).choose 2 + (K + 1) + 1 := by
      rw [choose_two_succ (K + 2)]; ring
    have hsign : (-1 : ℂ) ^ (K - n) = (-1 : ℂ) ^ (K + 2) * (-1 : ℂ) ^ n := by
      rw [neg_one_pow_sub (by omega : n ≤ K), pow_add (-1 : ℂ) K 2, neg_one_sq, mul_one]
    calc
      q ^ ((K + 1) + (n + 1) + (n + 1) * (K + 1)) / TauCeti.qPochhammer q q (K + 1) *
          ((-1 : ℂ) ^ (K - n) * q ^ ((K - n + 1).choose 2) * QAnalogue.qBinom q K n)
          = (-1 : ℂ) ^ (K - n) *
              q ^ (((K + 1) + (n + 1) + (n + 1) * (K + 1)) + (K + 1 - n).choose 2) *
              QAnalogue.qBinom q K n / TauCeti.qPochhammer q q (K + 1) := by
            rw [← hsub1, pow_add q ((K + 1) + (n + 1) + (n + 1) * (K + 1))]; ring
      _ = (-1 : ℂ) ^ (K + 2) * (-1 : ℂ) ^ n *
              q ^ ((K + 2).choose 2 + (K + 1) + (n + 2).choose 2) *
              QAnalogue.qBinom q K n / TauCeti.qPochhammer q q (K + 1) := by
            rw [hsign, hpowq, show K + 1 + 1 = K + 2 by omega]
      _ = ((-1 : ℂ) ^ (K + 2) * q ^ ((K + 3).choose 2) / TauCeti.qPochhammer q q (K + 1)) *
            ((-1 : ℂ) ^ n * q ^ (n.choose 2) * QAnalogue.qBinom q K n * (q ^ 2) ^ n) := by
            rw [hch_n, hch_K, ← pow_mul,
              pow_add q ((K + 2).choose 2 + (K + 1)) (n.choose 2 + 2 * n + 1),
              pow_add q ((K + 2).choose 2 + (K + 1)) 1,
              pow_add q (n.choose 2 + 2 * n) 1, pow_add q (n.choose 2) (2 * n)]
            ring
  rw [hstep1, hstep2, hstep3, ← QCalculus.qPochhammer_eq_sum_qBinom (q ^ 2) q K,
    TauCeti.qPochhammer_succ_left q q K, show q * q = q ^ 2 by ring]
  have h1q : 1 - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq
  have hq2_ne : TauCeti.qPochhammer (q ^ 2) q K ≠ 0 := by
    rw [TauCeti.qPochhammer_succ_left q q K, show q * q = q ^ 2 by ring] at hqN_ne
    exact right_ne_zero_of_mul hqN_ne
  rw [show K + 1 + 1 = K + 2 by omega, show K + 1 + 2 = K + 3 by omega]
  field_simp [h1q, hq2_ne]

private lemma hasSum_qPochhammerInf_mul_crankThird {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ crankThirdZCoeff q N * z ^ N)
      (TauCeti.qPochhammerInf (z * q ^ 2) q *
        (∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
          ∑' m : ℕ, z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
            TauCeti.qPochhammer q q (m + n + 1))) := by
  rw [qPochhammerInf_mul_crankThird_eq_tsum hz hq]
  have hs := summable_crankThirdTriple hz hq
  let S : ℕ → Finset (Σ _ : ℕ, ℕ) :=
    fun N ↦ (Finset.range N).sigma (fun n ↦ Finset.range (N - n))
  let e : (N : ℕ) × ↥(S N) ≃ ℕ × ℕ × ℕ :=
    { toFun := fun p ↦ (p.2.1.1, p.2.1.2, p.1 - (p.2.1.1 + p.2.1.2 + 1))
      invFun := fun x ↦ ⟨x.2.1 + x.1 + 1 + x.2.2, ⟨⟨x.1, x.2.1⟩, by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega⟩⟩
      left_inv := fun ⟨N, ⟨⟨n, m⟩, h⟩⟩ ↦ by
        have hmem : n + m + 1 ≤ N := by
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at h
          dsimp only at h
          omega
        have hN : m + n + 1 + (N - (n + m + 1)) = N := by omega
        refine Sigma.ext (by dsimp only; omega) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hN])).mpr
          (Sigma.ext rfl (heq_of_eq rfl))
      right_inv := fun ⟨n, m, s⟩ ↦ by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · dsimp only; omega }
  have hs_sigma : HasSum (fun p : (N : ℕ) × ↥(S N) ↦ crankThirdTriple z q (e p))
      (∑' x : ℕ × ℕ × ℕ, crankThirdTriple z q x) :=
    (Equiv.hasSum_iff e).mpr hs.hasSum
  have hfib : HasSum (fun N : ℕ ↦ ∑ c : ↥(S N), crankThirdTriple z q (e ⟨N, c⟩))
      (∑' x : ℕ × ℕ × ℕ, crankThirdTriple z q x) :=
    hs_sigma.sigma fun N ↦ hasSum_fintype _
  refine hfib.congr_fun fun N ↦ ?_
  rcases N with _ | K
  · simp only [crankThirdZCoeff, ↓reduceIte, zero_mul]
    symm
    exact Finset.sum_eq_zero fun c _ ↦ absurd c.2 (by simp [S])
  · simp only [crankThirdZCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hsum_coe :
        (∑ c : ↥(S (K + 1)), crankThirdTriple z q (e ⟨K + 1, c⟩)) =
          ∑ p ∈ S (K + 1), crankThirdTriple z q (p.1, p.2, K + 1 - (p.1 + p.2 + 1)) :=
      Finset.sum_coe_sort (S (K + 1))
        (fun p ↦ crankThirdTriple z q (p.1, p.2, K + 1 - (p.1 + p.2 + 1)))
    rw [hsum_coe]
    dsimp only [S]
    rw [Finset.sum_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    dsimp only [crankThirdTriple]
    rw [show K + 1 - (n + m + 1) = K + 1 - (m + n + 1) by omega]
    rw [show m + n + 1 + (K + 1 - (m + n + 1)) = K + 1 by omega]

/-! ### Equality $M(z, q) = K(z, q)$ and Theorems 1 and 2 -/

/-- Bivariate generating-function identity $M(z, q) = K(z, q)$ on $\lVert z \rVert < 1$,
$\lVert q \rVert < 1$. -/
theorem mexGenFun_eq_crankGenFun {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    mexGenFun z q = crankGenFun z q := by
  have hpinf : TauCeti.qPochhammerInf (z * q ^ 2) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_mul_sq_lt_one hz hq)
  have hL := hasSum_qPochhammerInf_mul_mexGenFun hz hq
  have hR3 := hasSum_qPochhammerInf_mul_crankThird hz hq
  have hR_sum :
      HasSum (fun N : ℕ ↦ ((if N = 0 then (1 : ℂ) else 0) + crankThirdZCoeff q N) * z ^ N)
        (1 + TauCeti.qPochhammerInf (z * q ^ 2) q *
          (∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
            ∑' m : ℕ, z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
              TauCeti.qPochhammer q q (m + n + 1))) := by
    have h1 : HasSum (fun N : ℕ ↦ (if N = 0 then (1 : ℂ) else 0) * z ^ N) 1 := by
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun N ↦ ?_
      split_ifs with hN <;> simp [hN]
    exact (h1.add hR3).congr_fun fun N ↦ by rw [add_mul]
  have hR_eq :
      1 + TauCeti.qPochhammerInf (z * q ^ 2) q *
          (∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer (z * q ^ 2) q n *
            ∑' m : ℕ, z ^ (m + n + 1) * q ^ ((m + n + 1) * (n + 2)) /
              TauCeti.qPochhammer q q (m + n + 1)) =
        TauCeti.qPochhammerInf (z * q ^ 2) q * crankGenFun z q := by
    rw [crankGenFun_def, mul_add, qPochhammerInf_mul_crankGenFun_prefix hz hq]
  have hcoeff : ∀ N : ℕ, (if N = 0 then (1 : ℂ) else 0) + crankThirdZCoeff q N = lhsZCoeff q N := by
    intro N
    rcases N with _ | K
    · simp [crankThirdZCoeff, lhsZCoeff]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      exact crankThirdZCoeff_eq_lhsZCoeff hq (Nat.succ_pos K)
  have hmul :
      TauCeti.qPochhammerInf (z * q ^ 2) q * mexGenFun z q =
        TauCeti.qPochhammerInf (z * q ^ 2) q * crankGenFun z q := by
    rw [← hR_eq]
    exact hL.unique (hR_sum.congr_fun fun N ↦ by rw [hcoeff N])
  exact mul_left_cancel₀ hpinf hmul

/-- Combinatorial generating-function expansion of `crankGenFun z q` on $\lVert z \rVert < 1$,
$\lVert q \rVert < 1$. -/
theorem hasSum_crankGenFun {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (nonnegCrankCount n k : ℂ) * z ^ k) * q ^ n)
      (crankGenFun z q) := by
  rw [crankGenFun_eq_inv_qPochhammerInf_add hz hq]
  exact hasSum_crankGenFun_decomp hz hq

private lemma coeff_eq_of_hasSum_eq {f g : ℂ → ℂ} {a b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ a n * w ^ n) (f w))
    (hb : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ b n * w ^ n) (g w))
    (hfg : ∀ w : ℂ, ‖w‖ < r → f w = g w) :
    a = b := by
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    simpa [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm] using ha w hw
  have hq : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    simpa [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm] using hb w hw
  have hev : ∀ᶠ w in nhds (0 : ℂ), f w = g w := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    exact hfg w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff (𝕜 := ℂ) ℂ a b).mp
    (hp.eq_formalMultilinearSeries_of_eventually hq hev)

private lemma hasSum_finset_range_mul_pow (n : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    HasSum (fun j : ℕ ↦ (if j ≤ n then c j else 0) * z ^ j)
      (∑ j ∈ Finset.range (n + 1), c j * z ^ j) := by
  refine (hasSum_sum (s := Finset.range (n + 1)) fun i _ ↦
    hasSum_ite_eq i (c i * z ^ i)).congr_fun fun j ↦ ?_
  by_cases hj : j ≤ n
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) j (fun i ↦ c i * z ^ i),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) j (fun i ↦ c i * z ^ i),
      ite_eq_right_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)) hj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]

/-- Refined Crank--Mex equality (`Theorem 2`): for every `n, k : ℕ` (generalizing the paper's
$n \ge 1$ statement to include $n = 0$), the number of partitions of `n` with nonnegative crank and
`k` parts that are not ones equals the number of partitions of `n` with odd minimal excludant and
`k` parts that are not ones. -/
theorem theorem2 (n k : ℕ) :
    nonnegCrankCount n k = oddMexCount n k := by
  have hpoly : ∀ z : ℂ, ‖z‖ < 1 →
      (∑ j ∈ Finset.range (n + 1), (nonnegCrankCount n j : ℂ) * z ^ j) =
        ∑ j ∈ Finset.range (n + 1), (oddMexCount n j : ℂ) * z ^ j := fun z hz ↦ by
    have hqeq := coeff_eq_of_hasSum_eq (r := 1) one_pos
      (fun q hq ↦ hasSum_crankGenFun hz hq)
      (fun q hq ↦ hasSum_mexGenFun hz hq)
      (fun q hq ↦ (mexGenFun_eq_crankGenFun hz hq).symm)
    exact congrFun hqeq n
  by_cases hkn : k ≤ n
  · let a : ℕ → ℂ := fun j ↦ if j ≤ n then (nonnegCrankCount n j : ℂ) else 0
    let b : ℕ → ℂ := fun j ↦ if j ≤ n then (oddMexCount n j : ℂ) else 0
    have hcoeff : a = b := coeff_eq_of_hasSum_eq (r := 1) one_pos
      (fun z _ ↦ hasSum_finset_range_mul_pow n (fun j ↦ (nonnegCrankCount n j : ℂ)) z)
      (fun z _ ↦ hasSum_finset_range_mul_pow n (fun j ↦ (oddMexCount n j : ℂ)) z)
      hpoly
    have hchk := congrFun hcoeff k
    simp only [a, b, hkn, ↓reduceIte, Nat.cast_inj] at hchk
    exact hchk
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [nonnegCrankCount_eq_zero_of_lt hlt, oddMexCount_eq_zero_of_lt hlt]

/-- Total Crank--Mex equality: for every $n \in \mathbb{N}$, the number of partitions of `n` with
nonnegative crank equals the number of partitions of `n` with odd minimal excludant. -/
theorem theorem1 (n : ℕ) : totalNonnegCrankCount n = totalOddMexCount n := by
  rw [totalNonnegCrankCount_eq_sum, totalOddMexCount_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ theorem2 n k

/-! ### Concrete non-vacuity witnesses -/

private lemma ofSums_parts_eq_of_not_mem_zero {n : ℕ} (l : Multiset ℕ) (hl : l.sum = n)
    (h0 : 0 ∉ l) : (Nat.Partition.ofSums n l hl).parts = l :=
  Multiset.ext.mpr fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Nat.Partition.count_ofSums_zero, Multiset.count_eq_zero.mpr h0]
    · exact Nat.Partition.count_ofSums_of_ne_zero hl hi

/-- Non-vacuity and swap witnesses at $n = 1$ and $n = 4$:
1. At $n = 1$, the unique partition `(1)` has crank `-1` and `mex = 2`, so both counts vanish.
2. At $n = 4$, `(3, 1)` has nonnegative crank `0` and even `mex = 2`, while `(2, 1, 1)` has
   negative crank `-2` and odd `mex = 3`, both with `1` part greater than `1`; in particular,
   both `nonnegCrankCount 4 1` and `oddMexCount 4 1` are at least `2` and equal. -/
theorem crank_mex_witnesses :
    (totalNonnegCrankCount 1 = 0 ∧ totalOddMexCount 1 = 0) ∧
      (let p31 : Nat.Partition 4 := Nat.Partition.ofSums 4 {3, 1} (by decide)
       let p211 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)
       crank p31 = 0 ∧ p31.mex = 2 ∧ nonOnePartsCount p31 = 1 ∧
         crank p211 = -2 ∧ p211.mex = 3 ∧ nonOnePartsCount p211 = 1 ∧
         2 ≤ nonnegCrankCount 4 1 ∧ nonnegCrankCount 4 1 = oddMexCount 4 1 ∧
         totalNonnegCrankCount 4 = totalOddMexCount 4) := by
  have h1c : totalNonnegCrankCount 1 = 0 := by
    rw [totalNonnegCrankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    rw [crank_one p] at hp
    omega
  have h1m : totalOddMexCount 1 = 0 := by
    rw [totalOddMexCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hp_parts : p.parts = {1} := Nat.Partition.partition_one_parts p
    have hmex : p.mex = 2 := by
      rw [Nat.Partition.mex_eq_iff, hp_parts]
      refine ⟨by decide, by decide, fun t ht1 ht2 ↦ ?_⟩
      have : t = 1 := by omega
      subst this; decide
    rw [hmex] at hp
    exact absurd hp (by decide)
  let p31 : Nat.Partition 4 := Nat.Partition.ofSums 4 {3, 1} (by decide)
  let p211 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)
  let p4 : Nat.Partition 4 := Nat.Partition.indiscrete 4
  have hp31_parts : p31.parts = {3, 1} := ofSums_parts_eq_of_not_mem_zero {3, 1} _ (by decide)
  have hp211_parts : p211.parts = {2, 1, 1} :=
    ofSums_parts_eq_of_not_mem_zero {2, 1, 1} _ (by decide)
  have hp4_parts : p4.parts = {4} := Nat.Partition.indiscrete_parts (by decide)
  have hw31 : onesCount p31 = 1 := by rw [onesCount_def, hp31_parts]; decide
  have hg31 : gtOnesCount p31 = 1 := by rw [gtOnesCount_def, hw31, hp31_parts]; decide
  have hcr31 : crank p31 = 0 := by rw [crank_of_onesCount_pos (by omega), hw31, hg31]; decide
  have hmex31 : p31.mex = 2 := by
    rw [Nat.Partition.mex_eq_iff, hp31_parts]
    refine ⟨by decide, by decide, fun t ht1 ht2 ↦ ?_⟩
    have : t = 1 := by omega
    subst this; decide
  have hn31 : nonOnePartsCount p31 = 1 := by rw [nonOnePartsCount_def, hp31_parts]; decide
  have hw211 : onesCount p211 = 2 := by rw [onesCount_def, hp211_parts]; decide
  have hg211 : gtOnesCount p211 = 0 := by rw [gtOnesCount_def, hw211, hp211_parts]; decide
  have hcr211 : crank p211 = -2 := by rw [crank_of_onesCount_pos (by omega), hw211, hg211]; decide
  have hmex211 : p211.mex = 3 := by
    rw [Nat.Partition.mex_eq_iff, hp211_parts]
    refine ⟨by decide, by decide, fun t ht1 ht2 ↦ ?_⟩
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl <;> decide
  have hn211 : nonOnePartsCount p211 = 1 := by rw [nonOnePartsCount_def, hp211_parts]; decide
  have hw4 : onesCount p4 = 0 := by rw [onesCount_def, hp4_parts]; decide
  have hcr4 : 0 ≤ crank p4 := nonneg_crank_of_onesCount_eq_zero hw4
  have hn4 : nonOnePartsCount p4 = 1 := by rw [nonOnePartsCount_def, hp4_parts]; decide
  have hne431 : p4 ≠ p31 := by
    intro h
    have hp := congrArg Nat.Partition.parts h
    rw [hp4_parts, hp31_parts] at hp
    revert hp; decide
  have h2le : 2 ≤ nonnegCrankCount 4 1 := by
    rw [nonnegCrankCount_def]
    calc
      2 = ({p4, p31} : Finset (Nat.Partition 4)).card := (Finset.card_pair hne431).symm
      _ ≤ #{p : Nat.Partition 4 | 0 ≤ crank p ∧ nonOnePartsCount p = 1} := by
        refine Finset.card_le_card fun p hp ↦ ?_
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr4, hn4⟩
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr31.symm ▸ le_refl 0, hn31⟩
  exact ⟨⟨h1c, h1m⟩, hcr31, hmex31, hn31, hcr211, hmex211, hn211, h2le,
    theorem2 4 1, theorem1 4⟩

end Papers.arxiv_2508_17491

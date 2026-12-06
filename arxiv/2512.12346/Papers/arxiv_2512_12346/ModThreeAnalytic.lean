module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12346.ErrorSeries

/-!
# Analytic Euler Identities and Analytic Theorem 1.5 on the Open Unit Disk

This module formalizes the complex open-unit-disk ($\lVert q \rVert < 1$) proofs of Euler's
identities `(2.2.5)` and `(2.2.6)`, Section 3 eq. `(3.1)`, the quadratic-factor expansion, and
Theorem 1.5 for the repaired `v3` series `errorSeries 3 q`
from George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`,
2026).

## Main declarations

* `hasSum_pow_div_qPochhammer`, `tsum_pow_div_qPochhammer`: analytic Euler `(2.2.5)`.
* `hasSum_choose_qPochhammer`, `tsum_choose_qPochhammer`: analytic Euler `(2.2.6)`.
* `errorSeries_three_eq_omega`, `errorSeries_three_eq_tsum_quad`, `errorSeries_three_eq`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped Topology

private def addTwoSubtypeEquiv : ℕ ≃ {n : ℕ // 2 ≤ n} where
  toFun k := ⟨k + 2, by omega⟩
  invFun n := (n : ℕ) - 2
  left_inv k := by simp
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.2)

private theorem choose_succ_two_add_mul (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem two_mul_choose_succ_two (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [choose_succ_two_add_mul, mul_add, ih]; ring

private theorem le_choose_succ_two (k : ℕ) : k ≤ (k + 1).choose 2 := by
  rw [choose_succ_two_add_mul]; omega

private theorem zeta_three_sq_eq_omega_inv : zeta 3 ^ 2 = omega⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [omega_def, ← pow_succ', zeta_pow_self (by omega)]

private theorem norm_omega : ‖omega‖ = 1 := by
  rw [omega_def, zeta_def, show (2 * Real.pi * Complex.I / (3 : ℕ)) =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem chi_three_neg_one : chi 3 (-1) = -1 := by
  rw [chi_eq_ite (by omega) (-1)]
  simp [show ¬ (3 : ℤ) ∣ -1 by omega]

private theorem chi_three_zero : chi 3 0 = 2 := by
  rw [chi_eq_ite (by omega) 0]; norm_num

private theorem exists_norm_inv_qPochhammer_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ M := by
  let L : ℝ := ‖(TauCeti.qPochhammerInf q q)⁻¹‖
  have htend : Tendsto (fun n : ℕ ↦ ‖(TauCeti.qPochhammer q q n)⁻¹‖) atTop (𝓝 L) :=
    ((TauCeti.tendsto_qPochhammer hq q).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)).norm
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend 1 zero_lt_one
  refine ⟨(L + 1) + ∑ k ∈ Finset.range N₀, ‖(TauCeti.qPochhammer q q k)⁻¹‖,
    add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have hd := hN₀ n hn
    rw [Real.dist_eq] at hd
    have hlt := (abs_lt.mp hd).2
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N₀, ‖(TauCeti.qPochhammer q q k)⁻¹‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle : ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤
        ∑ k ∈ Finset.range N₀, ‖(TauCeti.qPochhammer q q k)⁻¹‖ :=
      Finset.single_le_sum (f := fun k : ℕ ↦ ‖(TauCeti.qPochhammer q q k)⁻¹‖)
        (fun _ _ ↦ norm_nonneg _) hmem
    have hL_nonneg : 0 ≤ L + 1 := by positivity
    linarith

private theorem qPochhammer_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hlt : ‖q * q ^ k‖ < 1 := by
    rw [← pow_succ']
    exact TauCeti.norm_pow_lt_one hq (Nat.succ_ne_zero k)
  rw [hk, norm_one] at hlt
  exact lt_irrefl 1 hlt

private theorem one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q ^ (n + 1) ≠ 0 := by
  intro h
  have hlt : ‖q ^ (n + 1)‖ < 1 := TauCeti.norm_pow_lt_one hq (Nat.succ_ne_zero n)
  rw [sub_eq_zero.mp h |>.symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private theorem summable_pow_div_qPochhammer {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Summable fun n : ℕ ↦ t ^ n / TauCeti.qPochhammer q q n := by
  obtain ⟨M, _, hM⟩ := exists_norm_inv_qPochhammer_le hq
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left M) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg (norm_nonneg t) n)

/-- **Analytic Euler's first identity** (`Andrews-Kumar-Yee_generalization_v1.tex:187`, Andrews
`(2.2.5)`) on $\mathbb{C}$: for $\lVert q \rVert < 1$ and $\lVert t \rVert < 1$,
$$\sum_{n=0}^{\infty} \frac{t^n}{(q; q)_n} = \frac{1}{(t; q)_\infty}.$$ -/
theorem hasSum_pow_div_qPochhammer {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n / TauCeti.qPochhammer q q n) (TauCeti.qPochhammerInf t q)⁻¹ := by
  let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, w ^ n / TauCeti.qPochhammer q q n
  have hstep : ∀ w : ℂ, ‖w‖ < 1 → F w * (1 - w) = F (w * q) := by
    intro w hw
    have hwq : ‖w * q‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg w) hq.le).trans_lt hw
    have hFw := (summable_pow_div_qPochhammer hq hw).hasSum
    have hFwq := (summable_pow_div_qPochhammer hq hwq).hasSum
    have hdiff := (hasSum_nat_add_iff' 1).mpr (hFw.sub hFwq)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, sub_self, sub_zero]
      at hdiff
    have hterm : (fun n : ℕ ↦ w ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) -
          (w * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)) =
        fun n : ℕ ↦ w * (w ^ n / TauCeti.qPochhammer q q n) := by
      ext1 n
      have hne := one_sub_pow_succ_ne_zero hq n
      have hqp : TauCeti.qPochhammer q q (n + 1) =
          TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      have hnum : w ^ (n + 1) - (w * q) ^ (n + 1) = (w * w ^ n) * (1 - q ^ (n + 1)) := by
        rw [mul_pow, pow_succ']
        ring
      rw [← sub_div, hnum, hqp, mul_div_mul_right _ _ hne, mul_div_assoc]
    rw [hterm] at hdiff
    have hu := hdiff.unique (hFw.mul_left w)
    change F w - F (w * q) = w * F w at hu
    linear_combination hu
  have hind : ∀ N : ℕ, F t * TauCeti.qPochhammer t q N = F (t * q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have htw : ‖t * q ^ N‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg t)
          (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ht
      rw [TauCeti.qPochhammer_succ, ← mul_assoc, ih, hstep (t * q ^ N) htw, mul_assoc, ← pow_succ]
  obtain ⟨M, hM0, hM⟩ := exists_norm_inv_qPochhammer_le hq
  have htail_bdd : ∀ w : ℂ, ‖w‖ ≤ ‖t‖ →
      ‖F w - 1‖ ≤ M * (∑' n : ℕ, ‖t‖ ^ n) * ‖w‖ := by
    intro w hw_le
    have hw_lt : ‖w‖ < 1 := hw_le.trans_lt ht
    have hFw := (summable_pow_div_qPochhammer hq hw_lt).hasSum
    have hsh := (hasSum_nat_add_iff' 1).mpr hFw
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, TauCeti.qPochhammer_zero,
      div_one] at hsh
    have hg : Summable fun n : ℕ ↦ (M * ‖w‖) * ‖t‖ ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left (M * ‖w‖)
    have hle_norm : ∀ n : ℕ,
        ‖w ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)‖ ≤ (M * ‖w‖) * ‖t‖ ^ n := fun n ↦ by
      rw [div_eq_mul_inv, pow_succ', norm_mul, norm_mul, norm_pow]
      calc
        ‖w‖ * ‖w‖ ^ n * ‖(TauCeti.qPochhammer q q (n + 1))⁻¹‖
            ≤ ‖w‖ * ‖t‖ ^ n * M := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg w) hw_le n) (norm_nonneg w)) (hM (n + 1))
                (norm_nonneg _) (mul_nonneg (norm_nonneg w) (pow_nonneg (norm_nonneg t) n))
        _ = (M * ‖w‖) * ‖t‖ ^ n := by ring
    have hsum_norm : Summable fun n : ℕ ↦ ‖w ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_norm hg
    calc
      ‖F w - 1‖ = ‖∑' n : ℕ, w ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)‖ := by
            rw [hsh.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖w ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)‖ :=
            norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (M * ‖w‖) * ‖t‖ ^ n := hsum_norm.tsum_le_tsum hle_norm hg
      _ = M * (∑' n : ℕ, ‖t‖ ^ n) * ‖w‖ := by
            rw [tsum_mul_left]
            ring
  have ht_rhs : Tendsto (fun N : ℕ ↦ F (t * q ^ N)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ ↦ M * (∑' n : ℕ, ‖t‖ ^ n) * (‖t‖ * ‖q‖ ^ N)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖t‖).const_mul
          (M * ∑' n : ℕ, ‖t‖ ^ n)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
    rw [← norm_pow, ← norm_mul]
    refine htail_bdd (t * q ^ N) ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg t) (pow_le_one₀ (norm_nonneg q) hq.le)
  have ht_lhs : Tendsto (fun N : ℕ ↦ F t * TauCeti.qPochhammer t q N) atTop
      (𝓝 (F t * TauCeti.qPochhammerInf t q)) :=
    (TauCeti.tendsto_qPochhammer hq t).const_mul (F t)
  have hmul_eq : F t * TauCeti.qPochhammerInf t q = 1 :=
    tendsto_nhds_unique (ht_lhs.congr hind) ht_rhs
  have hne : TauCeti.qPochhammerInf t q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht
  have hFt : F t = (TauCeti.qPochhammerInf t q)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul_eq
  exact hFt ▸ (summable_pow_div_qPochhammer hq ht).hasSum

/-- `tsum` form of analytic Euler's first identity (`Andrews-Kumar-Yee_generalization_v1.tex:187`,
Andrews `(2.2.5)`). -/
theorem tsum_pow_div_qPochhammer {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, t ^ n / TauCeti.qPochhammer q q n) = (TauCeti.qPochhammerInf t q)⁻¹ :=
  (hasSum_pow_div_qPochhammer hq ht).tsum_eq

private theorem summable_norm_choose_bound {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ ‖q‖ ^ (n.choose 2) * R ^ n := by
  have ht0 : Tendsto (fun K : ℕ ↦ ‖q‖ ^ K * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const R
  rw [Metric.tendsto_atTop] at ht0
  obtain ⟨K, hK⟩ := ht0 1 zero_lt_one
  have hKR : ‖q‖ ^ K * R ≤ 1 := by
    have hd := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) K) hR)] at hd
    exact hd.le
  refine (summable_nat_add_iff (2 * K + 3)).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg q) _)
      (pow_nonneg hR _)) (fun m ↦ ?_)
    ((summable_nat_add_iff (2 * K + 3)).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq))
  set n := m + (2 * K + 3)
  have hch_ge : K * n + n ≤ n.choose 2 := by
    obtain ⟨t, ht⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    have h2 := two_mul_choose_succ_two t
    rw [← ht] at h2
    have hle2 : 2 * (K * n + n) ≤ 2 * n.choose 2 := by
      rw [h2]
      calc
        2 * (K * n + n) = n * (2 * (K + 1)) := by ring
        _ ≤ n * t := Nat.mul_le_mul_left n (by omega)
    exact Nat.le_of_mul_le_mul_left hle2 zero_lt_two
  calc
    ‖q‖ ^ (n.choose 2) * R ^ n
        ≤ ‖q‖ ^ (K * n + n) * R ^ n :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (norm_nonneg q) hq.le hch_ge) (pow_nonneg hR n)
    _ = (‖q‖ ^ K * R) ^ n * ‖q‖ ^ n := by
          rw [pow_add, pow_mul, mul_pow]
          ring
    _ ≤ 1 ^ n * ‖q‖ ^ n :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (norm_nonneg q) K) hR) hKR n)
            (pow_nonneg (norm_nonneg q) n)
    _ = ‖q‖ ^ n := by rw [one_pow, one_mul]

private theorem summable_choose_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer q q n := by
  obtain ⟨M, _, hM⟩ := exists_norm_inv_qPochhammer_le hq
  refine Summable.of_norm_bounded
    ((summable_norm_choose_bound hq ‖z‖ (norm_nonneg z)).mul_left M) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, norm_pow, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM n)
    (mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg z) _))

/-- **Analytic Euler's second identity** (Andrews `(2.2.6)`) on $\mathbb{C}$: for
$\lVert q \rVert < 1$ and any $z \in \mathbb{C}$,
$$\sum_{n=0}^{\infty} \frac{(-1)^n q^{\binom{n}{2}} z^n}{(q; q)_n} = (z; q)_\infty.$$ -/
theorem hasSum_choose_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer q q n)
      (TauCeti.qPochhammerInf z q) := by
  let G : ℂ → ℂ := fun w ↦
    ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * w ^ n / TauCeti.qPochhammer q q n
  have hstep : ∀ w : ℂ, G w = (1 - w) * G (w * q) := by
    intro w
    have hGw := (summable_choose_qPochhammer hq w).hasSum
    have hGwq := (summable_choose_qPochhammer hq (w * q)).hasSum
    have hdiff := (hasSum_nat_add_iff' 1).mpr (hGw.sub hGwq)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_succ, one_mul,
      sub_self, sub_zero] at hdiff
    have hterm : (fun n : ℕ ↦
          (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * w ^ (n + 1) /
            TauCeti.qPochhammer q q (n + 1) -
          (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * (w * q) ^ (n + 1) /
            TauCeti.qPochhammer q q (n + 1)) =
        fun n : ℕ ↦ -w * ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (w * q) ^ n /
          TauCeti.qPochhammer q q n) := by
      ext1 n
      have hne := one_sub_pow_succ_ne_zero hq n
      have hqp : TauCeti.qPochhammer q q (n + 1) =
          TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      have hnum : (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * w ^ (n + 1) -
            (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * (w * q) ^ (n + 1) =
          (-w * ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (w * q) ^ n)) * (1 - q ^ (n + 1)) := by
        rw [choose_succ_two_add_mul, pow_add q (n.choose 2) n, pow_succ' (-1 : ℂ), pow_succ' w,
          mul_pow w q (n + 1), mul_pow w q n]
        ring
      rw [← sub_div, hnum, hqp, mul_div_mul_right _ _ hne, mul_div_assoc]
    rw [hterm] at hdiff
    have hu := hdiff.unique (hGwq.mul_left (-w))
    change G w - G (w * q) = -w * G (w * q) at hu
    linear_combination hu
  have hind : ∀ N : ℕ, G z = TauCeti.qPochhammer z q N * G (z * q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, hstep (z * q ^ N), TauCeti.qPochhammer_succ, mul_assoc, mul_assoc, ← pow_succ]
  obtain ⟨M, hM0, hM⟩ := exists_norm_inv_qPochhammer_le hq
  have hB_sum : Summable fun n : ℕ ↦ M * (‖q‖ ^ ((n + 1).choose 2) * ‖z‖ ^ n) := by
    have hsh := (summable_nat_add_iff 1).mpr
      (summable_norm_choose_bound hq (‖z‖ + 1) (by positivity))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hsh.mul_left M)
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have hpow : ‖z‖ ^ n ≤ (‖z‖ + 1) ^ (n + 1) := by
      by_cases hz1 : ‖z‖ + 1 ≥ 1
      · calc
          ‖z‖ ^ n ≤ (‖z‖ + 1) ^ n := pow_le_pow_left₀ (norm_nonneg z) (by linarith) n
          _ ≤ (‖z‖ + 1) ^ (n + 1) := pow_le_pow_right₀ hz1 (Nat.le_succ n)
      · linarith [norm_nonneg z]
    exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (norm_nonneg q) _)
  let B : ℝ := ∑' n : ℕ, M * (‖q‖ ^ ((n + 1).choose 2) * ‖z‖ ^ n)
  have htail_bdd : ∀ w : ℂ, ‖w‖ ≤ ‖z‖ → ‖G w - 1‖ ≤ B * ‖w‖ := by
    intro w hw_le
    have hsh := (hasSum_nat_add_iff' 1).mpr (summable_choose_qPochhammer hq w).hasSum
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_succ, one_mul,
      TauCeti.qPochhammer_zero, div_one] at hsh
    have hg : Summable fun n : ℕ ↦ ‖w‖ * (M * (‖q‖ ^ ((n + 1).choose 2) * ‖z‖ ^ n)) :=
      hB_sum.mul_left ‖w‖
    have hle_norm : ∀ n : ℕ,
        ‖(-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * w ^ (n + 1) /
            TauCeti.qPochhammer q q (n + 1)‖ ≤
          ‖w‖ * (M * (‖q‖ ^ ((n + 1).choose 2) * ‖z‖ ^ n)) := fun n ↦ by
      rw [div_eq_mul_inv, pow_succ' w, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow, norm_pow]
      have hw_pow : ‖w‖ ^ n ≤ ‖z‖ ^ n := pow_le_pow_left₀ (norm_nonneg w) hw_le n
      have h1 : ‖q‖ ^ ((n + 1).choose 2) * (‖w‖ * ‖w‖ ^ n) *
            ‖(TauCeti.qPochhammer q q (n + 1))⁻¹‖ ≤
          ‖q‖ ^ ((n + 1).choose 2) * (‖w‖ * ‖z‖ ^ n) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw_pow (norm_nonneg w)) (pow_nonneg (norm_nonneg q) _))
          (hM (n + 1)) (norm_nonneg _) (by positivity)
      linarith
    have hsum_norm : Summable fun n : ℕ ↦
        ‖(-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * w ^ (n + 1) /
          TauCeti.qPochhammer q q (n + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_norm hg
    calc
      ‖G w - 1‖ = ‖∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * w ^ (n + 1) /
            TauCeti.qPochhammer q q (n + 1)‖ := by rw [hsh.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖(-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) * w ^ (n + 1) /
            TauCeti.qPochhammer q q (n + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, ‖w‖ * (M * (‖q‖ ^ ((n + 1).choose 2) * ‖z‖ ^ n)) :=
            hsum_norm.tsum_le_tsum hle_norm hg
      _ = B * ‖w‖ := by
            rw [tsum_mul_left, mul_comm]
  have ht_tail : Tendsto (fun N : ℕ ↦ G (z * q ^ N)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ ↦ B * (‖z‖ * ‖q‖ ^ N)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖z‖).const_mul B
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
    rw [← norm_pow, ← norm_mul]
    refine htail_bdd (z * q ^ N) ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)
  have ht_mul := (TauCeti.tendsto_qPochhammer hq z).mul ht_tail
  rw [mul_one] at ht_mul
  have hGz : G z = TauCeti.qPochhammerInf z q :=
    tendsto_nhds_unique tendsto_const_nhds (ht_mul.congr fun N ↦ (hind N).symm)
  exact hGz ▸ (summable_choose_qPochhammer hq z).hasSum

/-- `tsum` form of analytic Euler's second identity (Andrews `(2.2.6)`). -/
theorem tsum_choose_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer q q n) =
      TauCeti.qPochhammerInf z q :=
  (hasSum_choose_qPochhammer hq z).tsum_eq

private theorem norm_chi_three_le (n : ℤ) : ‖chi 3 n‖ ≤ 2 := by
  rw [chi_eq_ite (by omega) n]; split_ifs <;> norm_num

/-- **Analytic Section 3 eq. `(3.1)`** for $\lVert q \rVert < 1$ in $\mathbb{C}$:
$$\varepsilon_3(q) = (q; q)_\infty \sum_{j=0}^{\infty} \frac{q^{3 j}}{(q; q)_j}
\left((\omega q^{j+1}; q)_\infty + (\omega^{-1} q^{j+1}; q)_\infty\right).$$ -/
theorem errorSeries_three_eq_omega {q : ℂ} (hq : ‖q‖ < 1) :
    errorSeries 3 q =
      TauCeti.qPochhammerInf q q *
        ∑' j : ℕ, q ^ (3 * j) / TauCeti.qPochhammer q q j *
          (TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q +
            TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q) := by
  rw [errorSeries_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hsum_inv : ∑ r ∈ Finset.Icc 1 (3 - 1),
      (TauCeti.qPochhammerInf (zeta 3 ^ r * q ^ (j + 1)) q)⁻¹ =
      (TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q)⁻¹ +
        (TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q)⁻¹ := by
    rw [show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide), pow_one, zeta_three_sq_eq_omega_inv, ← omega_def]
  have hprod3 : TauCeti.qPochhammerInf (q ^ (3 * (j + 1))) (q ^ 3) =
      TauCeti.qPochhammerInf (q ^ (j + 1)) q *
        TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q *
        TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q := by
    have h := (prod_qPochhammerInf_zeta (m := 3) (s := j + 1) (by omega) hq).symm
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, pow_zero, one_mul, pow_one,
      zeta_three_sq_eq_omega_inv, ← omega_def] at h
    exact h
  have hq_pow : ‖q ^ (j + 1)‖ < 1 := TauCeti.norm_pow_lt_one hq (Nat.succ_ne_zero j)
  have h_om_ne : TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa [norm_mul, norm_omega] using hq_pow)
  have h_om_inv_ne : TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by simpa [norm_mul, norm_inv, norm_omega] using hq_pow)
  have hprod_sum :
      TauCeti.qPochhammerInf (q ^ (3 * (j + 1))) (q ^ 3) *
          ((TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q)⁻¹ +
            (TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q)⁻¹) =
        TauCeti.qPochhammerInf (q ^ (j + 1)) q *
          (TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q +
            TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q) := by
    rw [hprod3]
    set a := TauCeti.qPochhammerInf (q ^ (j + 1)) q
    set b := TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q
    set c := TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q
    have hb : b ≠ 0 := h_om_ne
    have hc : c ≠ 0 := h_om_inv_ne
    calc a * b * c * (b⁻¹ + c⁻¹)
        = a * (b * b⁻¹) * c + a * b * (c * c⁻¹) := by ring
      _ = a * (b + c) := by rw [mul_inv_cancel₀ hb, mul_inv_cancel₀ hc]; ring
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q j
  rw [← pow_succ' q j] at hfac
  have hdiv : TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q j =
      TauCeti.qPochhammerInf (q ^ (j + 1)) q :=
    div_eq_of_eq_mul (qPochhammer_ne_zero_of_norm_lt_one hq j) (by rw [hfac, mul_comm])
  rw [hsum_inv, mul_assoc, hprod_sum, ← hdiv]; ring

/-- **Analytic Section 3 quadratic-factor expansion**
(`Andrews-Kumar-Yee_generalization_v1.tex:233`) for $\lVert q \rVert < 1$ in $\mathbb{C}$:
$$\varepsilon_3(q) = \sum_{n=0}^{\infty} (-1)^n \chi_3(n) q^{\binom{n+1}{2}}
(1 - q^{n+1})(1 - q^{n+2}).$$ -/
theorem errorSeries_three_eq_tsum_quad {q : ℂ} (hq : ‖q‖ < 1) :
    errorSeries 3 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * chi 3 n * q ^ ((n + 1).choose 2) *
        (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) := by
  rw [errorSeries_three_eq_omega hq, ← tsum_mul_left]
  let T : ℕ × ℕ → ℂ := fun p ↦
    TauCeti.qPochhammerInf q q * (q ^ (3 * p.1) / TauCeti.qPochhammer q q p.1) *
      ((-1 : ℂ) ^ p.2 * chi 3 p.2 * q ^ ((p.2 + 1).choose 2 + p.2 * p.1) /
        TauCeti.qPochhammer q q p.2)
  obtain ⟨M, hM0, hM⟩ := exists_norm_inv_qPochhammer_le hq
  have hq3 : ‖q ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by omega)
  let A : ℕ → ℝ := fun j ↦ ‖TauCeti.qPochhammerInf q q‖ * M * ‖q ^ 3‖ ^ j
  let B : ℕ → ℝ := fun n ↦ 2 * M * ‖q‖ ^ n
  have hSA : Summable A :=
    (summable_geometric_of_lt_one (norm_nonneg (q ^ 3)) hq3).mul_left
      (‖TauCeti.qPochhammerInf q q‖ * M)
  have hSB : Summable B :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 * M)
  have hST : Summable T := by
    refine Summable.of_norm_bounded (hSA.mul_of_nonneg hSB (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)) fun ⟨j, n⟩ ↦ ?_
    dsimp only [T, A, B]
    rw [div_eq_mul_inv, div_eq_mul_inv, pow_mul q 3 j, pow_add q ((n + 1).choose 2) (n * j),
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow (-1 : ℂ),
      norm_neg, norm_one, one_pow, one_mul, norm_pow (q ^ 3) j, norm_pow q ((n + 1).choose 2),
      norm_pow q (n * j)]
    have hj_part : ‖TauCeti.qPochhammerInf q q‖ * (‖q ^ 3‖ ^ j *
          ‖(TauCeti.qPochhammer q q j)⁻¹‖) ≤
        ‖TauCeti.qPochhammerInf q q‖ * M * ‖q ^ 3‖ ^ j :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hM j) (pow_nonneg (norm_nonneg _) j))
        (norm_nonneg _)).trans_eq (by ring)
    have hn_part : ‖chi 3 (n : ℤ)‖ * (‖q‖ ^ ((n + 1).choose 2) * ‖q‖ ^ (n * j)) *
          ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ 2 * M * ‖q‖ ^ n := by
      have hprod : ‖q‖ ^ ((n + 1).choose 2) * ‖q‖ ^ (n * j) ≤ ‖q‖ ^ n :=
        (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) _)
          (pow_le_one₀ (norm_nonneg q) hq.le)).trans
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_choose_succ_two n))
      exact (mul_le_mul (mul_le_mul (norm_chi_three_le n) hprod (by positivity) (by positivity))
        (hM n) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact mul_le_mul hj_part hn_part (by positivity) (by positivity)
  have hrow : ∀ j : ℕ,
      TauCeti.qPochhammerInf q q * (q ^ (3 * j) / TauCeti.qPochhammer q q j *
          (TauCeti.qPochhammerInf (omega * q ^ (j + 1)) q +
            TauCeti.qPochhammerInf (omega⁻¹ * q ^ (j + 1)) q)) =
        ∑' n : ℕ, T (j, n) := by
    intro j
    have he1 := hasSum_choose_qPochhammer hq (omega * q ^ (j + 1))
    have he2 := hasSum_choose_qPochhammer hq (omega⁻¹ * q ^ (j + 1))
    rw [← (he1.add he2).tsum_eq, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [T]
    have hom : (omega * q ^ (j + 1)) ^ n + (omega⁻¹ * q ^ (j + 1)) ^ n =
        chi 3 (n : ℤ) * q ^ (n + n * j) := by
      rw [mul_pow, mul_pow, ← add_mul, chi_three_eq_omega_add, zpow_natCast, zpow_neg,
        zpow_natCast, inv_pow, ← pow_mul, show (j + 1) * n = n + n * j by ring]
    rw [← add_div, ← mul_add, hom, choose_succ_two_add_mul,
      show n.choose 2 + n + n * j = n.choose 2 + (n + n * j) by ring, pow_add]
    ring
  simp_rw [hrow]
  have hcomm : (∑' j : ℕ, ∑' n : ℕ, T (j, n)) = ∑' n : ℕ, ∑' j : ℕ, T (j, n) :=
    (hST.tsum_comm' (fun j ↦ hST.comp_injective (Prod.mk_right_injective j))
      (fun n ↦ hST.comp_injective (Prod.mk_left_injective n))).symm
  rw [hcomm]
  refine tsum_congr fun n ↦ ?_
  have hqn3 : ‖q ^ (n + 3)‖ < 1 := TauCeti.norm_pow_lt_one hq (by omega)
  have hcol : (∑' j : ℕ, T (j, n)) =
      (-1 : ℂ) ^ n * chi 3 n * q ^ ((n + 1).choose 2) *
        (TauCeti.qPochhammerInf q q /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ (n + 3)) q)) := by
    have hrew : (fun j : ℕ ↦ T (j, n)) =
        fun j : ℕ ↦ ((-1 : ℂ) ^ n * chi 3 n * q ^ ((n + 1).choose 2) *
          TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q n) *
          ((q ^ (n + 3)) ^ j / TauCeti.qPochhammer q q j) := by
      ext1 j
      dsimp only [T]
      rw [pow_add q ((n + 1).choose 2) (n * j), ← pow_mul,
        show (n + 3) * j = 3 * j + n * j by ring, pow_add q (3 * j) (n * j)]
      ring
    rw [hrew, tsum_mul_left, tsum_pow_div_qPochhammer hq hqn3]
    ring
  rw [hcol]
  have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
  rw [← pow_succ' q n] at hfac1
  have hfac2 := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ (n + 1))
  rw [← pow_succ q (n + 1)] at hfac2
  have hfac3 := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ (n + 2))
  rw [← pow_succ q (n + 2)] at hfac3
  have hne1 := qPochhammer_ne_zero_of_norm_lt_one hq n
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqn3
  have hquot : TauCeti.qPochhammerInf q q /
      (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ (n + 3)) q) =
      (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) := by
    refine div_eq_of_eq_mul (mul_ne_zero hne1 hne2) ?_
    rw [hfac1, hfac2, hfac3]
    ring
  rw [hquot]
  ring

/-- **Analytic Theorem 1.5** on the open unit disk
$\lVert q \rVert < 1$ in $\mathbb{C}$:
$$\varepsilon_3(q) = 2 - q - 2 q^2 + \sum_{n=2}^{\infty} (-1)^n \chi_3(n - 1)
q^{\binom{n+1}{2} + 1}.$$ -/
theorem errorSeries_three_eq {q : ℂ} (hq : ‖q‖ < 1) :
    errorSeries 3 q =
      2 - q - 2 * q ^ 2 +
        ∑' n : {n : ℕ // 2 ≤ n}, (-1 : ℂ) ^ (n : ℕ) *
          chi 3 (((n : ℕ) : ℤ) - 1) * q ^ (((n : ℕ) + 1).choose 2 + 1) := by
  rw [errorSeries_three_eq_tsum_quad hq]
  let u : ℤ → ℕ → ℂ := fun s n ↦ (-1 : ℂ) ^ n * chi 3 ((n : ℤ) - s) * q ^ ((n + 1).choose 2)
  have hSu : ∀ s : ℤ, Summable (u s) := fun s ↦ by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2) fun n ↦ ?_
    dsimp only [u]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact mul_le_mul (norm_chi_three_le _)
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_choose_succ_two n))
      (pow_nonneg (norm_nonneg q) _) (by positivity)
  have hu0 := (hasSum_nat_add_iff' 2).mpr (hSu 0).hasSum
  have hu1 := (hasSum_nat_add_iff' 1).mpr (hSu 1).hasSum
  have hu1_2 := (hasSum_nat_add_iff' 2).mpr (hSu 1).hasSum
  have hsplit : ∀ n : ℕ,
      (-1 : ℂ) ^ n * chi 3 n * q ^ ((n + 1).choose 2) * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) =
        u 0 n + (1 + q) * u 1 (n + 1) + u 2 (n + 2) := by
    intro n
    dsimp only [u]
    have hc1 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := choose_succ_two_add_mul (n + 1)
    have hc2 : (n + 3).choose 2 = (n + 1).choose 2 + ((n + 1) + (n + 2)) := by
      rw [choose_succ_two_add_mul (n + 2), hc1, add_assoc]
    have hz0 : (n : ℤ) - 0 = (n : ℤ) := sub_zero _
    have hz1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    have hz2 : ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) := by omega
    rw [hz0, hz1, hz2, hc1, hc2, pow_add q ((n + 1).choose 2) (n + 1),
      pow_add q ((n + 1).choose 2) ((n + 1) + (n + 2)), pow_add q (n + 1) (n + 2),
      pow_succ q n, pow_succ' (-1 : ℂ) n, pow_add (-1 : ℂ) n 2]
    norm_num
    ring
  have hS_part1 : HasSum (fun n : ℕ ↦ u 0 n) (∑' n : ℕ, u 0 n) := (hSu 0).hasSum
  have hS_part2 : HasSum (fun n : ℕ ↦ (1 + q) * u 1 (n + 1))
      ((1 + q) * (∑' n : ℕ, u 1 n - ∑ i ∈ Finset.range 1, u 1 i)) := hu1.mul_left (1 + q)
  have hS_part3 : HasSum (fun n : ℕ ↦ u 2 (n + 2))
      (∑' n : ℕ, u 2 n - ∑ i ∈ Finset.range 2, u 2 i) :=
    (hasSum_nat_add_iff' 2).mpr (hSu 2).hasSum
  rw [((hS_part1.add hS_part2).add hS_part3 |>.congr_fun fun n ↦ hsplit n).tsum_eq]
  have ht0 : ∑' n : ℕ, u 0 n = (∑ i ∈ Finset.range 2, u 0 i) + ∑' k : ℕ, u 0 (k + 2) := by
    linear_combination -hu0.tsum_eq
  have ht1 : ∑' n : ℕ, u 1 n = (∑ i ∈ Finset.range 2, u 1 i) + ∑' k : ℕ, u 1 (k + 2) := by
    linear_combination -hu1_2.tsum_eq
  have hsum_zero : ∀ k : ℕ, u 0 (k + 2) + u 1 (k + 2) + u 2 (k + 2) = 0 := by
    intro k
    dsimp only [u]
    have hchi := sum_chi_eq_zero (m := 3) (by omega) ((k + 2 : ℕ) : ℤ)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at hchi
    linear_combination (-1 : ℂ) ^ (k + 2) * q ^ ((k + 2 + 1).choose 2) * hchi
  have hcomb_tails : (∑' k : ℕ, u 0 (k + 2)) +
      (1 + q) * (∑' k : ℕ, u 1 (k + 2)) + (∑' k : ℕ, u 2 (k + 2)) =
      ∑' k : ℕ, q * u 1 (k + 2) := by
    have hs0 := (hasSum_nat_add_iff' 2).mpr (hSu 0).hasSum
    have hs1 := (hasSum_nat_add_iff' 2).mpr (hSu 1).hasSum
    have hs2 := (hasSum_nat_add_iff' 2).mpr (hSu 2).hasSum
    have hall := (hs0.add (hs1.mul_left (1 + q))).add hs2
    have hq_sum := hs1.mul_left q
    rw [hs0.tsum_eq, hs1.tsum_eq, hs2.tsum_eq]
    have hu := (hall.congr_fun fun k ↦ by linear_combination -(hsum_zero k)).unique hq_sum
    rw [← hq_sum.tsum_eq] at hu
    linear_combination hu
  have hinit0 : ∑ i ∈ Finset.range 2, u 0 i = 2 + q := by
    simp only [u, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.choose_self, sub_zero, Nat.cast_zero, Nat.cast_one]
    have hchi1 : chi 3 1 = -1 := by
      rw [chi_eq_ite (by omega) 1]; simp [show ¬ (3 : ℤ) ∣ 1 by omega]
    rw [show Nat.choose 1 2 = 0 from rfl, pow_zero, chi_three_zero, hchi1]; ring
  have hinit1_1 : ∑ i ∈ Finset.range 1, u 1 i = -1 := by
    simp only [u, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, zero_sub,
      chi_three_neg_one]
    rw [show Nat.choose 1 2 = 0 from rfl, pow_zero]; ring
  have hinit1_2 : ∑ i ∈ Finset.range 2, u 1 i = -1 - 2 * q := by
    simp only [u, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.choose_self, Nat.cast_zero, zero_sub, Nat.cast_one, sub_self, chi_three_neg_one,
      chi_three_zero]
    rw [show Nat.choose 1 2 = 0 from rfl, pow_zero]; ring
  have hsub_tsum : (∑' n : {n : ℕ // 2 ≤ n}, (-1 : ℂ) ^ (n : ℕ) *
        chi 3 (((n : ℕ) : ℤ) - 1) * q ^ (((n : ℕ) + 1).choose 2 + 1)) =
      ∑' k : ℕ, q * u 1 (k + 2) := by
    rw [← addTwoSubtypeEquiv.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [addTwoSubtypeEquiv, Equiv.coe_fn_mk, u]
    rw [pow_succ]; ring
  rw [hsub_tsum, ← hS_part3.tsum_eq, ht0, ht1, hinit0, hinit1_1, hinit1_2]
  linear_combination hcomb_tails

end Papers.arxiv_2512_12346

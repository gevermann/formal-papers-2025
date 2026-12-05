module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FockSpace

/-!
# Fock-Space $\mathbb{V}$-Form Boundary Asymptotics and Completeness (Section 4.2)

For Sergey Sergeev, *On algebraic structures underlying the rational Kashiwara-Miwa-type models*
(`arXiv:2508.12537v1`), under standard Lean axioms:

- Uniform polynomial bounds on the Fock-space $\mathbb{V}$-basis coefficients $\chi_{a, m}$
  (`fockChi_uniform_bound`).
- Exponential boundary convergence $|\chi_{N+1, m} - \chi_{N, m}| = O(|q|^N)$ and
  $\|(\mu/\lambda)\psi_N - \psi_{N+1}\| = O(|\mu/\lambda|^N |q|^N)$ for the type `(I)` truncation
  residual (`fockChi_diff_bound`, `fockKet_truncTypeI_boundary_bound`).
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; have h0 : 0 ≤ ‖q‖ := norm_nonneg q; nlinarith

private lemma qPochhammer_self_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (n : ℕ) :
    qPochhammer Q Q n ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]
  intro k _ h
  have hn : ‖Q * Q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ.le) (norm_nonneg _))
      (by simpa using hQ)
  rw [h, norm_one] at hn; exact lt_irrefl 1 hn

private lemma exists_qPochhammer_self_bounds {Q : ℂ} (hQ : ‖Q‖ < 1) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖qPochhammer Q Q n‖) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖qPochhammer Q Q n‖ ≤ M) := by
  have hne : qPochhammerInf Q Q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have ht := (TauCeti.tendsto_qPochhammer hQ Q).norm
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (ht.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hne))))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (ht.eventually (ge_mem_nhds (lt_add_one _)))
  let f : ℕ → ℝ := fun n => ‖qPochhammer Q Q n‖
  let S₁ : Finset ℝ := insert (‖qPochhammerInf Q Q‖ / 2) ((Finset.range N₁).image f)
  let S₂ : Finset ℝ := insert (‖qPochhammerInf Q Q‖ + 1) ((Finset.range N₂).image f)
  refine ⟨⟨S₁.min' (Finset.insert_nonempty _ _), ?_, fun n => ?_⟩,
    ⟨S₂.max' (Finset.insert_nonempty _ _), ?_, fun n => ?_⟩⟩
  · rw [Finset.lt_min'_iff]; rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact half_pos (norm_pos_iff.mpr hne)
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact norm_pos_iff.mpr (qPochhammer_self_ne_zero hQ k)
  · by_cases hn : n < N₁
    · exact Finset.min'_le S₁ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · exact le_trans (Finset.min'_le S₁ _ (Finset.mem_insert_self _ _)) (hN₁ n (by omega))
  · exact lt_of_lt_of_le (by positivity) (Finset.le_max' S₂ _ (Finset.mem_insert_self _ _))
  · by_cases hn : n < N₂
    · exact Finset.le_max' S₂ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · exact le_trans (hN₂ n (by omega)) (Finset.le_max' S₂ _ (Finset.mem_insert_self _ _))

private lemma norm_cpow_half_one_sub_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 - z) ^ (1 / 2 : ℂ) - 1‖ ≤ ‖z‖ := by
  have hsq : ((1 - z) ^ (1 / 2 : ℂ) - 1) * ((1 - z) ^ (1 / 2 : ℂ) + 1) = -z := by
    linear_combination cpow_half_sq (1 - z)
  have hre : 0 < (1 - z).re := by
    have hzr : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1nz : 1 - z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have harg : |(1 - z).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hre_half : 0 < ((1 - z) ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero h1nz, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have him : ((1 - z).log * (1 / 2 : ℂ)).im = (1 - z).arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.log_im]
      ring
    rw [him]
    have ha := abs_lt.mp harg
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hge1 : 1 ≤ ‖(1 - z) ^ (1 / 2 : ℂ) + 1‖ := by
    calc (1 : ℝ) ≤ ((1 - z) ^ (1 / 2 : ℂ) + 1).re := by
          simp only [Complex.add_re, Complex.one_re]; linarith
      _ ≤ ‖(1 - z) ^ (1 / 2 : ℂ) + 1‖ := Complex.re_le_norm _
  have hnorm := congr_arg norm hsq
  rw [norm_mul, norm_neg] at hnorm
  calc ‖(1 - z) ^ (1 / 2 : ℂ) - 1‖
      ≤ ‖(1 - z) ^ (1 / 2 : ℂ) - 1‖ * ‖(1 - z) ^ (1 / 2 : ℂ) + 1‖ :=
        le_mul_of_one_le_right (norm_nonneg _) hge1
    _ = ‖z‖ := hnorm

private lemma fockChi_term_norm_le {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (m : ℤ),
      ‖fockChi qh a m‖ ≤ C * (a + 1 : ℝ) *
        (Finset.range (a + 1)).sup' Finset.nonempty_range_add_one
          (fun k : ℕ => ‖qh‖ ^ ((m - (a : ℤ) + 2 * (k : ℤ)) * (m - (a : ℤ) + 2 * (k : ℤ) +
            1))) := by
  have hq2 : ‖(qh ^ 2) ^ 2‖ < 1 := norm_sq_lt_one (norm_sq_lt_one hqh)
  obtain ⟨⟨δ, hδpos, hδ⟩, ⟨B, hBpos, hB⟩⟩ := exists_qPochhammer_self_bounds hq2
  have hqb : ∀ a k : ℕ, k ≤ a → ‖QAnalogue.qBinom ((qh ^ 2) ^ 2) a k‖ ≤ B / δ ^ 2 :=
    fun a k hk => by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 hk, norm_div, norm_mul, pow_two δ]
    exact div_le_div₀ hBpos.le (hB a) (mul_pos hδpos hδpos)
      (mul_le_mul (hδ k) (hδ (a - k)) hδpos.le (norm_nonneg _))
  refine ⟨B / δ ^ 2 / Real.sqrt δ, by positivity, fun a m => ?_⟩
  have hsp : Real.sqrt δ ≤ ‖fockSqrtPoch (qh ^ 2) a‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, fockSqrtPoch_sq]
    exact Real.sqrt_le_sqrt (hδ a)
  set S : ℝ := (Finset.range (a + 1)).sup' Finset.nonempty_range_add_one
    (fun k : ℕ => ‖qh‖ ^ ((m - (a : ℤ) + 2 * (k : ℤ)) * (m - (a : ℤ) + 2 * (k : ℤ) + 1)))
  have hrew : fockChi qh a m = ∑ k ∈ Finset.range (a + 1),
      qh ^ ((m - (a : ℤ) + 2 * (k : ℤ)) * (m - (a : ℤ) + 2 * (k : ℤ) + 1)) *
        QAnalogue.qBinom ((qh ^ 2) ^ 2) a k * (fockSqrtPoch (qh ^ 2) a)⁻¹ := by
    rw [fockChi_def, polyP_def, div_eq_mul_inv]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : qh ^ (a ^ 2 : ℕ) * (qh ^ (2 * m + 1)) ^ ((2 * k : ℤ) - (a : ℤ)) *
        (qh ^ 2) ^ (-(2 * (k * (a - k)) : ℤ)) * qh ^ (m * (m + 1)) =
        qh ^ ((m - (a : ℤ) + 2 * (k : ℤ)) * (m - (a : ℤ) + 2 * (k : ℤ) + 1)) := by
      rw [← zpow_natCast qh (a ^ 2), ← zpow_mul, ← zpow_natCast qh 2, ← zpow_mul,
        ← zpow_add₀ hqh0, ← zpow_add₀ hqh0, ← zpow_add₀ hqh0]
      congr 1; have hsub : ((a - k : ℕ) : ℤ) = (a : ℤ) - (k : ℤ) := Int.ofNat_sub hka
      push_cast [hsub]; ring
    rw [← hexp]; ring
  rw [hrew]
  calc ‖∑ k ∈ Finset.range (a + 1),
        qh ^ ((m - (a : ℤ) + 2 * (k : ℤ)) * (m - (a : ℤ) + 2 * (k : ℤ) + 1)) *
          QAnalogue.qBinom ((qh ^ 2) ^ 2) a k * (fockSqrtPoch (qh ^ 2) a)⁻¹‖
      ≤ ∑ k ∈ Finset.range (a + 1),
          ‖qh ^ ((m - (a : ℤ) + 2 * (k : ℤ)) * (m - (a : ℤ) + 2 * (k : ℤ) + 1)) *
            QAnalogue.qBinom ((qh ^ 2) ^ 2) a k * (fockSqrtPoch (qh ^ 2) a)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (a + 1), (B / δ ^ 2 / Real.sqrt δ) * S := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_mul, norm_zpow, norm_inv]
        have hle : ‖qh‖ ^ ((m - (a : ℤ) + 2 * (k : ℤ)) * (m - (a : ℤ) + 2 * (k : ℤ) + 1)) ≤ S :=
          Finset.le_sup' (f := fun j : ℕ =>
            ‖qh‖ ^ ((m - (a : ℤ) + 2 * (j : ℤ)) * (m - (a : ℤ) + 2 * (j : ℤ) + 1))) hk
        have hSnn : 0 ≤ S := le_trans (zpow_nonneg (norm_nonneg _) _) hle
        calc _ ≤ S * (B / δ ^ 2) * (Real.sqrt δ)⁻¹ :=
              mul_le_mul (mul_le_mul hle (hqb a k hka) (norm_nonneg _) hSnn)
                (inv_anti₀ (Real.sqrt_pos.mpr hδpos) hsp) (inv_nonneg.mpr (norm_nonneg _))
                (by positivity)
          _ = (B / δ ^ 2 / Real.sqrt δ) * S := by rw [div_eq_mul_inv (B / δ ^ 2)]; ring
    _ = B / δ ^ 2 / Real.sqrt δ * (a + 1 : ℝ) * S := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma fockChi_uniform_bound {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (m : ℤ), ‖fockChi qh a m‖ ≤ C * (a + 1 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := fockChi_term_norm_le hqh hqh0
  refine ⟨C, hCpos, fun a m => le_trans (hC a m) ?_⟩
  refine mul_le_of_le_one_right (by positivity) (Finset.sup'_le _ _ fun k _ => ?_)
  set d : ℤ := m - (a : ℤ) + 2 * (k : ℤ)
  have hd : 0 ≤ d * (d + 1) := by
    rcases le_or_gt 0 d with h | h <;> [exact mul_nonneg h (by omega);
      exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]
  lift (d * (d + 1)) to ℕ using hd with e he
  rw [zpow_natCast]; exact pow_le_one₀ (norm_nonneg _) hqh.le

private lemma cauchyProd_pow_summable_and_eq {a b : ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha : Summable fun k => ‖a k‖ * R ^ k) (hb : Summable fun k => ‖b k‖ * R ^ k) :
    (Summable fun n => ‖∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2‖ * R ^ n) ∧
      ∀ z : ℂ, ‖z‖ ≤ R →
        (∑' k, a k * z ^ k) * (∑' k, b k * z ^ k) =
          ∑' n, (∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2) * z ^ n := by
  have hnormR : ∀ f : ℕ → ℂ, (Summable fun k => ‖f k‖ * R ^ k) →
      Summable fun k => ‖f k * (R : ℂ) ^ k‖ := fun f hf =>
    hf.congr fun k => by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR]
  have hprod := summable_norm_sum_mul_antidiagonal_of_summable_norm (hnormR a ha) (hnormR b hb)
  have hanti : ∀ (w : ℂ) (n : ℕ),
      (∑ kl ∈ Finset.antidiagonal n, (a kl.1 * w ^ kl.1) * (b kl.2 * w ^ kl.2)) =
        (∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2) * w ^ n := fun w n => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  refine ⟨hprod.congr fun n => by
      rw [hanti, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR], fun z hz => ?_⟩
  have hsumz : ∀ f : ℕ → ℂ, (Summable fun k => ‖f k‖ * R ^ k) →
      Summable fun k => ‖f k * z ^ k‖ := fun f hf =>
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_nonneg _)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsumz a ha) (hsumz b hb)]
  exact tsum_congr (hanti z)

private lemma pow_series_coeff_eq {a b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun n => ‖a n‖ * r ^ n) (hb : Summable fun n => ‖b n‖ * r ^ n)
    (heq : ∀ z : ℂ, ‖z‖ < r → ∑' n, a n * z ^ n = ∑' n, b n * z ^ n) :
    ∀ n : ℕ, a n = b n := by
  let d : ℕ → ℂ := fun n => a n - b n
  have hd_sum : Summable fun n => ‖d n‖ * r ^ n :=
    (ha.add hb).of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) fun n =>
      le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hr.le _))
        (by rw [add_mul])
  have hsum_of : ∀ (f : ℕ → ℂ) (z : ℂ), ‖z‖ ≤ r → (Summable fun n => ‖f n‖ * r ^ n) →
      Summable fun n => f n * z ^ n := fun f z hz hf =>
    (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n)
        (norm_nonneg _)).of_norm
  have hd_zero : ∀ z : ℂ, ‖z‖ < r → ∑' n, d n * z ^ n = 0 := fun z hz => by
    have : (fun n => d n * z ^ n) = fun n => a n * z ^ n - b n * z ^ n := by
      ext n; simp [d, sub_mul]
    rw [this, (hsum_of a z hz.le ha).tsum_sub (hsum_of b z hz.le hb), heq z hz, sub_self]
  suffices h : ∀ n : ℕ, d n = 0 from fun n => sub_eq_zero.mp (h n)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra hdn
    have htail_sum : Summable fun k : ℕ => ‖d (n + 1 + k)‖ * r ^ k := by
      refine (((summable_nat_add_iff (n + 1)).mpr hd_sum).mul_right
        (r ^ (n + 1))⁻¹).congr fun k => ?_
      rw [show k + (n + 1) = n + 1 + k by omega, pow_add]; field_simp [hr.ne']
    set M : ℝ := ∑' k : ℕ, ‖d (n + 1 + k)‖ * r ^ k
    have hMnn : 0 ≤ M := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
    set t : ℝ := min (r / 2) (‖d n‖ / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min (half_pos hr) (div_pos (norm_pos_iff.mpr hdn) (by positivity))
    have ht_lt : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have htz : ‖(t : ℂ)‖ < r := by rwa [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hsum_t := hsum_of d (t : ℂ) htz.le hd_sum
    have hsplit := hsum_t.sum_add_tsum_nat_add n
    rw [Finset.sum_eq_zero (fun k hk => by rw [ih k (Finset.mem_range.mp hk), zero_mul]),
      zero_add, hd_zero (t : ℂ) htz] at hsplit
    have hsplit2 := ((summable_nat_add_iff n).mpr hsum_t).tsum_eq_zero_add
    rw [hsplit] at hsplit2; simp only [zero_add] at hsplit2
    have htail_eq : (∑' k : ℕ, d (k + 1 + n) * (t : ℂ) ^ (k + 1 + n)) =
        (t : ℂ) ^ n * ((t : ℂ) * ∑' k : ℕ, d (n + 1 + k) * (t : ℂ) ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun k => by
        rw [show k + 1 + n = n + 1 + k by omega, pow_add, pow_add, pow_one]; ring
    rw [htail_eq] at hsplit2
    have hdn_eq : d n = -((t : ℂ) * ∑' k : ℕ, d (n + 1 + k) * (t : ℂ) ^ k) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show (t : ℂ) ^ n * (d n +
        (t : ℂ) * ∑' k : ℕ, d (n + 1 + k) * (t : ℂ) ^ k) = 0 by
          linear_combination -hsplit2)).resolve_left
        (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht_pos.ne')))
    have htail_norm : ‖∑' k : ℕ, d (n + 1 + k) * (t : ℂ) ^ k‖ ≤ M := by
      have hle : ∀ k, ‖d (n + 1 + k) * (t : ℂ) ^ k‖ ≤ ‖d (n + 1 + k)‖ * r ^ k := fun k => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_lt.le k) (norm_nonneg _)
      have hns := htail_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      exact le_trans (norm_tsum_le_tsum_norm hns) (hns.tsum_le_tsum hle htail_sum)
    have hbound : t * ‖∑' k : ℕ, d (n + 1 + k) * (t : ℂ) ^ k‖ ≤ ‖d n‖ / 2 := by
      calc t * ‖∑' k : ℕ, d (n + 1 + k) * (t : ℂ) ^ k‖
          ≤ (‖d n‖ / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
        _ = ‖d n‖ / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    have hcontra : ‖d n‖ ≤ ‖d n‖ / 2 := by
      conv_lhs => rw [hdn_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact hbound
    linarith [norm_pos_iff.mpr hdn]

private lemma fockRatio_diff_bound {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ‖qPochhammer q q n / fockSqrtPoch q n‖ ≤ C) ∧
      (∀ n : ℕ, ‖qPochhammer q q (n + 1) / fockSqrtPoch q (n + 1) -
          qPochhammer q q n / fockSqrtPoch q n‖ ≤ C * ‖q‖ ^ n) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  obtain ⟨⟨δ, hδpos, hδ⟩, _⟩ := exists_qPochhammer_self_bounds hq2
  obtain ⟨_, ⟨M, hMpos, hM⟩⟩ := exists_qPochhammer_self_bounds hq
  have hrb : ∀ n : ℕ, ‖qPochhammer q q n / fockSqrtPoch q n‖ ≤ M / Real.sqrt δ := fun n => by
    rw [norm_div]
    exact div_le_div₀ hMpos.le (hM n) (Real.sqrt_pos.mpr hδpos)
      (by rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, fockSqrtPoch_sq]
          exact Real.sqrt_le_sqrt (hδ n))
  have htend : Filter.Tendsto (fun n : ℕ => ‖q ^ (2 * n + 2)‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq2).mul_const ‖q ^ 2‖).congr
        fun n => by
          rw [← norm_pow (q ^ 2) n, ← norm_mul, ← pow_succ, ← pow_mul]
          congr 2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let S : Finset ℝ := insert ((M / Real.sqrt δ) * 4)
    ((Finset.range N).image fun n =>
      ‖qPochhammer q q (n + 1) / fockSqrtPoch q (n + 1) -
        qPochhammer q q n / fockSqrtPoch q n‖ / ‖q‖ ^ n)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨max (M / Real.sqrt δ) (S.max' hSne), by positivity,
    fun n => le_trans (hrb n) (le_max_left _ _), fun n => ?_⟩
  by_cases hn : n < N
  · have hle := Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    rw [← div_mul_cancel₀ (‖qPochhammer q q (n + 1) / fockSqrtPoch q (n + 1) -
      qPochhammer q q n / fockSqrtPoch q n‖) (pow_ne_zero n hqpos.ne')]
    exact mul_le_mul_of_nonneg_right (le_trans hle (le_max_right _ _)) (pow_nonneg hqpos.le _)
  · have h12 : ‖q ^ (2 * n + 2)‖ ≤ 1 / 2 := hN n (by omega)
    have hrt_sub := norm_cpow_half_one_sub_sub_one_le h12
    have hrt_ge : (1 / 2 : ℝ) ≤ ‖(1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ)‖ := by
      have htri := norm_sub_norm_le 1 ((1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ))
      rw [norm_one, norm_sub_rev] at htri; linarith
    have hrt_ne : (1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ) ≠ 0 :=
      fun h => by rw [h, norm_zero] at hrt_ge; linarith
    have hdiff : qPochhammer q q (n + 1) / fockSqrtPoch q (n + 1) -
        qPochhammer q q n / fockSqrtPoch q n =
        (qPochhammer q q n / fockSqrtPoch q n) *
          ((-(q ^ (n + 1)) - ((1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ) - 1)) /
            (1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ)) := by
      rw [qPochhammer_succ, fockSqrtPoch_succ, ← pow_succ']
      field_simp [fockSqrtPoch_ne_zero hq n, hrt_ne]; ring
    rw [hdiff, norm_mul, norm_div, norm_div]
    have hnum : ‖-(q ^ (n + 1)) - ((1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ) - 1)‖ ≤ 2 * ‖q‖ ^ n := by
      have h1 : ‖q ^ (n + 1)‖ ≤ ‖q‖ ^ n := by
        rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
      have h2 : ‖q ^ (2 * n + 2)‖ ≤ ‖q‖ ^ n := by
        rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
      have := norm_sub_le (-(q ^ (n + 1))) ((1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ) - 1)
      rw [norm_neg] at this; linarith
    have hbound : ‖qPochhammer q q n‖ / ‖fockSqrtPoch q n‖ *
        (‖-(q ^ (n + 1)) - ((1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ) - 1)‖ /
          ‖(1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ)‖) ≤ (M / Real.sqrt δ) * 4 * ‖q‖ ^ n := by
      calc ‖qPochhammer q q n‖ / ‖fockSqrtPoch q n‖ *
            (‖-(q ^ (n + 1)) - ((1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ) - 1)‖ /
              ‖(1 - q ^ (2 * n + 2)) ^ (1 / 2 : ℂ)‖)
          ≤ (M / Real.sqrt δ) * ((2 * ‖q‖ ^ n) / (1 / 2)) :=
            mul_le_mul (by simpa [norm_div] using hrb n)
              (div_le_div₀ (by positivity) hnum (by norm_num) hrt_ge)
              (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = (M / Real.sqrt δ) * 4 * ‖q‖ ^ n := by ring
    exact le_trans hbound (mul_le_mul_of_nonneg_right
      (le_trans (Finset.le_max' S _ (Finset.mem_insert_self _ _)) (le_max_right _ _))
      (pow_nonneg hqpos.le _))

private noncomputable def fockTermA1 (qh : ℂ) (m k : ℕ) : ℂ :=
  let q : ℂ := qh ^ 2
  (-1 : ℂ) ^ k * q ^ (k.choose 2) * (qh ^ (2 * m + 1)) ^ k / qPochhammer q q k

private noncomputable def fockTermA2 (qh : ℂ) (k : ℕ) : ℂ :=
  let q : ℂ := qh ^ 2
  (-1 : ℂ) ^ k * q ^ (k.choose 2) * qh ^ k / qPochhammer q q k

private noncomputable def fockTermA3 (qh : ℂ) (m k : ℕ) : ℂ :=
  let q : ℂ := qh ^ 2
  if k ≤ m then (-1 : ℂ) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q m k *
    ((qh ^ (2 * m + 1))⁻¹) ^ k else 0

private noncomputable def fockTermA4 (qh : ℂ) (k : ℕ) : ℂ :=
  let q : ℂ := qh ^ 2
  if k % 2 = 0 then (q ^ 3) ^ (k / 2) / qPochhammer (q ^ 2) (q ^ 2) (k / 2) else 0

private noncomputable def fockProd12 (qh : ℂ) (m n : ℕ) : ℂ :=
  ∑ kl ∈ Finset.antidiagonal n, fockTermA1 qh m kl.1 * fockTermA2 qh kl.2

private noncomputable def fockProd34 (qh : ℂ) (m n : ℕ) : ℂ :=
  ∑ kl ∈ Finset.antidiagonal n, fockTermA3 qh m kl.1 * fockTermA4 qh kl.2

private noncomputable def fockFourProdCoeff (qh : ℂ) (m n : ℕ) : ℂ :=
  ∑ kl ∈ Finset.antidiagonal n, fockProd12 qh m kl.1 * fockProd34 qh m kl.2

private lemma fock_qh_setup {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) :
    ‖qh ^ 2‖ < 1 ∧ qh ^ 2 ≠ 0 ∧ ‖(qh ^ 2) ^ 2‖ < 1 ∧ 0 < ‖qh‖ ∧ 0 < ‖qh ^ 2‖ ∧
      ‖qh ^ 2‖ = ‖qh‖ ^ 2 :=
  ⟨norm_sq_lt_one hqh, pow_ne_zero 2 hqh0, norm_sq_lt_one (norm_sq_lt_one hqh),
    norm_pos_iff.mpr hqh0, norm_pos_iff.mpr (pow_ne_zero 2 hqh0), norm_pow qh 2⟩

private lemma fockFourProdCoeff_bound_and_eval {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℕ) :
    (∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ k : ℕ, ‖fockFourProdCoeff qh m k‖ ≤ C0 * ‖qh ^ 2‖ ^ k) ∧
      (Summable fun k => ‖fockFourProdCoeff qh m k‖ * (‖qh‖ / 2) ^ k) ∧
      (∀ z : ℂ, ‖z‖ < ‖qh‖ / 2 →
        ∑' k, fockFourProdCoeff qh m k * z ^ k =
          qPochhammerInf (z * qh ^ (2 * m + 1)) (qh ^ 2) * qPochhammerInf (z * qh) (qh ^ 2) *
            qPochhammer (z * (qh ^ (2 * m + 1))⁻¹) (qh ^ 2) m /
              qPochhammerInf ((qh ^ 2) ^ 3 * z ^ 2) ((qh ^ 2) ^ 2)) := by
  set q : ℂ := qh ^ 2
  obtain ⟨hq, hq0, hq2, hqhpos, hqpos, hnorm_q⟩ := fock_qh_setup hqh hqh0
  set R : ℝ := ‖q‖⁻¹
  have hRpos : 0 < R := inv_pos.mpr hqpos
  have ha1_sum : Summable fun k => ‖fockTermA1 qh m k‖ * R ^ k :=
    (QCalculus.summable_norm_euler_qPochhammerInf hq ((R : ℂ) * qh ^ (2 * m + 1))).congr fun k => by
      dsimp only [fockTermA1, q]; rw [mul_pow, norm_div, norm_mul, norm_mul, norm_mul, norm_div,
        norm_mul, norm_mul, norm_pow (R : ℂ), Complex.norm_real, Real.norm_of_nonneg hRpos.le]; ring
  have ha2_sum : Summable fun k => ‖fockTermA2 qh k‖ * R ^ k :=
    (QCalculus.summable_norm_euler_qPochhammerInf hq ((R : ℂ) * qh)).congr fun k => by
      dsimp only [fockTermA2, q]; rw [mul_pow, norm_div, norm_mul, norm_mul, norm_mul, norm_div,
        norm_mul, norm_mul, norm_pow (R : ℂ), Complex.norm_real, Real.norm_of_nonneg hRpos.le]; ring
  have ha3_sum : Summable fun k => ‖fockTermA3 qh m k‖ * R ^ k :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk => by
      have : ¬ k ≤ m := by simp [Finset.mem_range] at hk; omega
      simp [fockTermA3, this]
  have ha4_sum : Summable fun k => ‖fockTermA4 qh k‖ * R ^ k := by
    obtain ⟨⟨δ, hδpos, hδ⟩, _⟩ := exists_qPochhammer_self_bounds hq2
    refine ((summable_geometric_of_lt_one hqhpos.le hqh).mul_left δ⁻¹).of_nonneg_of_le
      (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hRpos.le _)) fun k => ?_
    dsimp only [fockTermA4, q]; split_ifs with hev
    · rw [norm_div, norm_pow, norm_pow]
      have hpow : (‖qh ^ 2‖ ^ 3) ^ (k / 2) * R ^ k = ‖qh‖ ^ k := by
        have hk2 : 2 * (k / 2) = k := by omega
        have hbase : ‖qh ^ 2‖ ^ 3 * R ^ 2 = ‖qh‖ ^ 2 := by
          dsimp only [R]; rw [norm_pow qh 2]; field_simp [hqhpos.ne']
        calc (‖qh ^ 2‖ ^ 3) ^ (k / 2) * R ^ k
            = (‖qh ^ 2‖ ^ 3) ^ (k / 2) * (R ^ 2) ^ (k / 2) := by
              rw [show R ^ k = (R ^ 2) ^ (k / 2) by rw [← pow_mul, hk2]]
          _ = (‖qh ^ 2‖ ^ 3 * R ^ 2) ^ (k / 2) := (mul_pow _ _ _).symm
          _ = (‖qh‖ ^ 2) ^ (k / 2) := by rw [hbase]
          _ = ‖qh‖ ^ k := by rw [← pow_mul, hk2]
      calc _ = ‖qh‖ ^ k / ‖qPochhammer ((qh ^ 2) ^ 2) ((qh ^ 2) ^ 2) (k / 2)‖ := by
              rw [← hpow]; ring
        _ ≤ δ⁻¹ * ‖qh‖ ^ k := by
            rw [div_eq_mul_inv, mul_comm]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hδpos (hδ (k / 2))) (pow_nonneg hqhpos.le _)
    · simp only [norm_zero, zero_mul]; positivity
  obtain ⟨hp12_sum, hp12_eq⟩ := cauchyProd_pow_summable_and_eq hRpos.le ha1_sum ha2_sum
  obtain ⟨hp34_sum, hp34_eq⟩ := cauchyProd_pow_summable_and_eq hRpos.le ha3_sum ha4_sum
  obtain ⟨hh_sum, hh_eq⟩ := cauchyProd_pow_summable_and_eq hRpos.le hp12_sum hp34_sum
  have hltR : ‖qh‖ / 2 ≤ R := by
    have h2 : 1 ≤ R := (one_le_inv₀ hqpos).mpr hq.le; linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hh_sum.tendsto_atTop_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    let S : Finset ℝ :=
      insert 1 ((Finset.range N).image fun k => ‖fockFourProdCoeff qh m k‖ * R ^ k)
    refine ⟨S.max' (Finset.insert_nonempty _ _),
      le_trans zero_le_one (Finset.le_max' _ _ (Finset.mem_insert_self _ _)), fun k => ?_⟩
    have hle : ‖fockFourProdCoeff qh m k‖ * R ^ k ≤ S.max' (Finset.insert_nonempty _ _) := by
      by_cases hk : k < N
      · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
      · exact le_trans (hN k (by omega))
          (Finset.le_max' S _ (Finset.mem_insert_self _ _))
    calc ‖fockFourProdCoeff qh m k‖
        = (‖fockFourProdCoeff qh m k‖ * R ^ k) * ‖q‖ ^ k := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hqpos.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (pow_nonneg hqpos.le _)
  · exact hh_sum.of_nonneg_of_le (fun _ => by positivity) fun n =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hltR n) (norm_nonneg _)
  · intro z hz
    have hzR : ‖z‖ ≤ R := le_trans hz.le hltR
    dsimp only [fockFourProdCoeff, fockProd12, fockProd34]
    rw [← hh_eq z hzR, ← hp12_eq z hzR, ← hp34_eq z hzR]
    have hs1 : ∑' k, fockTermA1 qh m k * z ^ k = qPochhammerInf (z * qh ^ (2 * m + 1)) q := by
      rw [← QCalculus.tsum_euler_qPochhammerInf hq (z * qh ^ (2 * m + 1))]
      exact tsum_congr fun k => by dsimp only [fockTermA1, q]; rw [mul_pow]; ring
    have hs2 : ∑' k, fockTermA2 qh k * z ^ k = qPochhammerInf (z * qh) q := by
      rw [← QCalculus.tsum_euler_qPochhammerInf hq (z * qh)]
      exact tsum_congr fun k => by dsimp only [fockTermA2, q]; rw [mul_pow]; ring
    have hs3 : ∑' k, fockTermA3 qh m k * z ^ k = qPochhammer (z * (qh ^ (2 * m + 1))⁻¹) q m := by
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk => by
            have : ¬ k ≤ m := by simp [Finset.mem_range] at hk; omega
            simp [fockTermA3, this],
          QCalculus.qPochhammer_eq_sum_qBinom]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [fockTermA3, q, hkm, ↓reduceIte, mul_pow]; ring
    have hs4 : ∑' k, fockTermA4 qh k * z ^ k = 1 / qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2) := by
      have hq3z : ‖q ^ 3 * z ^ 2‖ < 1 := by
        rw [norm_mul, norm_pow q 3, norm_pow z 2]
        calc ‖q‖ ^ 3 * ‖z‖ ^ 2 ≤ ‖q‖ ^ 3 * R ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzR 2) (by positivity)
          _ = ‖q‖ := by dsimp only [R]; field_simp [hqpos.ne']
          _ < 1 := hq
      have hsum4 : Summable fun k => fockTermA4 qh k * z ^ k := by
        refine (ha4_sum.of_nonneg_of_le (fun k => norm_nonneg (fockTermA4 qh k * z ^ k))
          fun k => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzR k)
              (norm_nonneg _)).of_norm
      have hsum_even : Summable fun n : ℕ => fockTermA4 qh (2 * n) * z ^ (2 * n) :=
        hsum4.comp_injective fun _ _ h => by omega
      have hsum_odd : Summable fun n : ℕ => fockTermA4 qh (2 * n + 1) * z ^ (2 * n + 1) :=
        hsum4.comp_injective fun _ _ h => by omega
      have hodd : (∑' n : ℕ, fockTermA4 qh (2 * n + 1) * z ^ (2 * n + 1)) = 0 := by
        have hz_odd : ∀ n : ℕ, fockTermA4 qh (2 * n + 1) * z ^ (2 * n + 1) = 0 := fun n => by
          simp only [fockTermA4, Nat.mul_add_mod_self_left, show (1 : ℕ) % 2 ≠ 0 by decide,
            ↓reduceIte, zero_mul]
        simp only [hz_odd, tsum_zero]
      have heven : (∑' n : ℕ, fockTermA4 qh (2 * n) * z ^ (2 * n)) =
          ∑' n : ℕ, (q ^ 3 * z ^ 2) ^ n / qPochhammer (q ^ 2) (q ^ 2) n := by
        refine tsum_congr fun k => ?_
        simp only [fockTermA4, q, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by decide : 0 < 2)]
        rw [mul_pow, pow_mul]; ring
      rw [← QCalculus.tsum_inv_qPochhammer_mul_pow hq2 hq3z,
        ← tsum_even_add_odd hsum_even hsum_odd, heven, hodd, add_zero]
    rw [hs1, hs2, hs3, hs4]; ring

private noncomputable def fockSeriesC (qh : ℂ) (m n : ℕ) : ℂ :=
  let q : ℂ := qh ^ 2
  (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * polyP q n (qh ^ (2 * m + 1)) / qPochhammer q q n

private noncomputable def fockSeriesG (qh : ℂ) (m : ℕ) : ℕ → ℂ
  | 0 => fockSeriesC qh m 0
  | k + 1 => fockSeriesC qh m (k + 1) + qh⁻¹ * fockSeriesC qh m k

private lemma fockSeriesC_summable {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℕ) :
    Summable fun n => ‖fockSeriesC qh m n‖ * (‖qh‖ / 2) ^ n := by
  set q : ℂ := qh ^ 2
  obtain ⟨hq, -, hq2, hqhpos, -, -⟩ := fock_qh_setup hqh hqh0
  have hqn : ∀ n : ℕ, q ^ (n * (n - 1) / 2) = qh ^ (n * (n - 1)) := fun n => by
    dsimp only [q]; rw [← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hqnsq : ∀ n : ℕ, qh ^ (n * (n - 1)) * qh ^ n = qh ^ (n ^ 2) := fun n => by
    rw [← pow_add]; congr 1
    cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
  obtain ⟨Cχ, hCχpos, hCχ⟩ := fockChi_uniform_bound hqh hqh0
  obtain ⟨⟨δ1, hδ1pos, hδ1⟩, _⟩ := exists_qPochhammer_self_bounds hq
  obtain ⟨_, ⟨M2, hM2pos, hM2⟩⟩ := exists_qPochhammer_self_bounds hq2
  have hlin : Summable fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
    have h1 : Summable fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
    have h2 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.add h2).congr fun n => by ring
  refine (hlin.mul_left (Cχ * (Real.sqrt M2 / δ1) * ‖qh ^ (m * (m + 1))‖⁻¹)).of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)) fun n => ?_
  have hqhm_ne : qh ^ (m * (m + 1)) ≠ 0 := pow_ne_zero _ hqh0
  have hcrel : fockSeriesC qh m n = (-1 : ℂ) ^ n * fockChi qh n m *
      (fockSqrtPoch q n / qPochhammer q q n) * (qh ^ (m * (m + 1)))⁻¹ * (qh ^ n)⁻¹ := by
    dsimp only [fockSeriesC, q]; rw [fockChi_def, hqn, ← hqnsq n]
    have hz2 : qh ^ (2 * (m : ℤ) + 1) = qh ^ (2 * m + 1) := by norm_cast
    have hz3 : qh ^ ((m : ℤ) * ((m : ℤ) + 1)) = qh ^ (m * (m + 1)) := by norm_cast
    rw [hz2, hz3]
    have hqp_ne : qPochhammer (qh ^ 2) (qh ^ 2) n ≠ 0 := qPochhammer_self_ne_zero hq n
    have hsp_ne : fockSqrtPoch (qh ^ 2) n ≠ 0 := fockSqrtPoch_ne_zero hq n
    field_simp [hqh0, hqhm_ne, hqp_ne, hsp_ne]
  have hsp_le : ‖fockSqrtPoch q n‖ ≤ Real.sqrt M2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, fockSqrtPoch_sq]
    exact Real.sqrt_le_sqrt (hM2 n)
  rw [hcrel, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_inv, norm_inv,
    norm_pow (-1 : ℂ), norm_pow qh n, norm_neg, norm_one, one_pow, one_mul]
  have hrat : ‖fockSqrtPoch q n‖ / ‖qPochhammer q q n‖ ≤ Real.sqrt M2 / δ1 :=
    div_le_div₀ (Real.sqrt_nonneg _) hsp_le hδ1pos (hδ1 n)
  have hhalf : (‖qh‖ ^ n)⁻¹ * (‖qh‖ / 2) ^ n = (1 / 2 : ℝ) ^ n := by
    rw [div_pow, inv_mul_eq_div, div_div, mul_comm (2 ^ n), ← div_div,
      div_self (pow_ne_zero n hqhpos.ne'), ← one_div_pow]
  calc ‖fockChi qh n m‖ * (‖fockSqrtPoch q n‖ / ‖qPochhammer q q n‖) *
        ‖qh ^ (m * (m + 1))‖⁻¹ * (‖qh‖ ^ n)⁻¹ * (‖qh‖ / 2) ^ n
      = ‖fockChi qh n m‖ * (‖fockSqrtPoch q n‖ / ‖qPochhammer q q n‖) *
          ‖qh ^ (m * (m + 1))‖⁻¹ * ((‖qh‖ ^ n)⁻¹ * (‖qh‖ / 2) ^ n) := by ring
    _ ≤ (Cχ * (n + 1 : ℝ)) * (Real.sqrt M2 / δ1) * ‖qh ^ (m * (m + 1))‖⁻¹ * (1 / 2 : ℝ) ^ n := by
        rw [hhalf]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (hCχ n m) hrat (by positivity) (by positivity))
          (inv_nonneg.mpr (norm_nonneg _))) (by positivity)
    _ = Cχ * (Real.sqrt M2 / δ1) * ‖qh ^ (m * (m + 1))‖⁻¹ * (((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) :=
        by ring

private lemma fockSeriesG_bound {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ‖fockSeriesG qh m n‖ ≤ A * ‖qh‖ ^ n := by
  set q : ℂ := qh ^ 2
  obtain ⟨hq, hq0, hq2, hqhpos, hqpos, hnorm_q⟩ := fock_qh_setup hqh hqh0
  obtain ⟨⟨C0, hC0nn, hC0⟩, hh_sum_half, hH_val⟩ := fockFourProdCoeff_bound_and_eval hqh hqh0 m
  have hc_sum : Summable fun n => ‖fockSeriesC qh m n‖ * (‖qh‖ / 2) ^ n :=
    fockSeriesC_summable hqh hqh0 m
  let lhs : ℕ → ℂ := fun n => match n with
    | 0 => fockSeriesG qh m 0 | 1 => fockSeriesG qh m 1
    | k + 2 => fockSeriesG qh m (k + 2) - q * fockSeriesG qh m k
  have hg_sum : Summable fun n => ‖fockSeriesG qh m n‖ * (‖qh‖ / 2) ^ n := by
    rw [← summable_nat_add_iff 1]
    have h1 := (summable_nat_add_iff 1).mpr hc_sum
    have h2 : Summable fun k => ‖qh⁻¹‖ * (‖qh‖ / 2) * (‖fockSeriesC qh m k‖ * (‖qh‖ / 2) ^ k) :=
      hc_sum.mul_left _
    refine (h1.add h2).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
    dsimp only [fockSeriesG]
    calc ‖fockSeriesC qh m (k + 1) + qh⁻¹ * fockSeriesC qh m k‖ * (‖qh‖ / 2) ^ (k + 1)
        ≤ (‖fockSeriesC qh m (k + 1)‖ + ‖qh⁻¹‖ * ‖fockSeriesC qh m k‖) * (‖qh‖ / 2) ^ (k + 1) := by
          rw [← norm_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
      _ = ‖fockSeriesC qh m (k + 1)‖ * (‖qh‖ / 2) ^ (k + 1) +
            ‖qh⁻¹‖ * (‖qh‖ / 2) * (‖fockSeriesC qh m k‖ * (‖qh‖ / 2) ^ k) := by rw [pow_succ]; ring
  have hlhs_sum : Summable fun n => ‖lhs n‖ * (‖qh‖ / 2) ^ n := by
    rw [← summable_nat_add_iff 2]
    have h1 := (summable_nat_add_iff 2).mpr hg_sum
    have h2 : Summable fun k => ‖q‖ * (‖qh‖ / 2) ^ 2 * (‖fockSeriesG qh m k‖ * (‖qh‖ / 2) ^ k) :=
      hg_sum.mul_left _
    refine (h1.add h2).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
    dsimp only [lhs]
    calc ‖fockSeriesG qh m (k + 2) - q * fockSeriesG qh m k‖ * (‖qh‖ / 2) ^ (k + 2)
        ≤ (‖fockSeriesG qh m (k + 2)‖ + ‖q‖ * ‖fockSeriesG qh m k‖) * (‖qh‖ / 2) ^ (k + 2) := by
          rw [← norm_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ = ‖fockSeriesG qh m (k + 2)‖ * (‖qh‖ / 2) ^ (k + 2) +
            ‖q‖ * (‖qh‖ / 2) ^ 2 * (‖fockSeriesG qh m k‖ * (‖qh‖ / 2) ^ k) := by rw [pow_add]; ring
  have hlhs_eq : ∀ z : ℂ, ‖z‖ < ‖qh‖ / 2 →
      ∑' n, lhs n * z ^ n = ∑' n, fockFourProdCoeff qh m n * z ^ n := by
    intro z hz
    have hcz : Summable fun n => fockSeriesC qh m n * z ^ n :=
      (hc_sum.of_nonneg_of_le (fun n => norm_nonneg (fockSeriesC qh m n * z ^ n)) fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n)
          (norm_nonneg _)).of_norm
    have hgz : Summable fun n => fockSeriesG qh m n * z ^ n :=
      (hg_sum.of_nonneg_of_le (fun n => norm_nonneg (fockSeriesG qh m n * z ^ n)) fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n)
          (norm_nonneg _)).of_norm
    have h1g : ∑' n, fockSeriesG qh m n * z ^ n =
      (1 + z / qh) * ∑' n, fockSeriesC qh m n * z ^ n := by
      have hsc : Summable fun n => fockSeriesC qh m (n + 1) * z ^ (n + 1) :=
        (summable_nat_add_iff 1).mpr hcz
      have hsc' : Summable fun n => qh⁻¹ * fockSeriesC qh m n * z ^ (n + 1) :=
        (hcz.mul_left (qh⁻¹ * z)).congr fun n => by rw [pow_succ]; ring
      have hrew : (fun n => fockSeriesG qh m (n + 1) * z ^ (n + 1)) =
          fun n => fockSeriesC qh m (n + 1) * z ^ (n + 1) + qh⁻¹ * fockSeriesC qh m n * z ^ (n +
            1) := by
        ext n; dsimp only [fockSeriesG]; ring
      have hg0 : fockSeriesG qh m 0 * z ^ 0 = fockSeriesC qh m 0 * z ^ 0 := rfl
      calc ∑' n, fockSeriesG qh m n * z ^ n
          = fockSeriesG qh m 0 * z ^ 0 + ∑' n, fockSeriesG qh m (n + 1) * z ^ (n + 1) :=
            hgz.tsum_eq_zero_add
        _ = fockSeriesC qh m 0 * z ^ 0 +
              (∑' n, fockSeriesC qh m (n + 1) * z ^ (n + 1) +
                ∑' n, qh⁻¹ * fockSeriesC qh m n * z ^ (n + 1)) := by
            rw [hg0, hrew, hsc.tsum_add hsc']
        _ = (fockSeriesC qh m 0 * z ^ 0 + ∑' n, fockSeriesC qh m (n + 1) * z ^ (n + 1)) +
              (z / qh) * ∑' n, fockSeriesC qh m n * z ^ n := by
            have hmul : (∑' n, qh⁻¹ * fockSeriesC qh m n * z ^ (n + 1)) =
                (z / qh) * ∑' n, fockSeriesC qh m n * z ^ n := by
              rw [← tsum_mul_left]
              exact tsum_congr fun n => by rw [pow_succ, div_eq_mul_inv]; ring
            rw [hmul]
            ring
        _ = (1 + z / qh) * ∑' n, fockSeriesC qh m n * z ^ n := by
            rw [← hcz.tsum_eq_zero_add]; ring
    have h2l : ∑' n, lhs n * z ^ n = (1 - q * z ^ 2) * ∑' n, fockSeriesG qh m n * z ^ n := by
      have hlz : Summable fun n => lhs n * z ^ n :=
        (hlhs_sum.of_nonneg_of_le (fun n => norm_nonneg (lhs n * z ^ n)) fun n => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n)
            (norm_nonneg _)).of_norm
      have hsg2 : Summable fun n => fockSeriesG qh m (n + 2) * z ^ (n + 2) :=
        (summable_nat_add_iff 2).mpr hgz
      have hsg' : Summable fun n => q * fockSeriesG qh m n * z ^ (n + 2) :=
        (hgz.mul_left (q * z ^ 2)).congr fun n => by rw [pow_add]; ring
      have hrew : (fun n => lhs (n + 2) * z ^ (n + 2)) =
          fun n => fockSeriesG qh m (n + 2) * z ^ (n + 2) - q * fockSeriesG qh m n * z ^ (n +
            2) := by
        ext n; dsimp only [lhs]; ring
      have hl0 : lhs 0 * z ^ 0 = fockSeriesG qh m 0 * z ^ 0 := rfl
      have hl1 : lhs 1 * z ^ 1 = fockSeriesG qh m 1 * z ^ 1 := rfl
      calc ∑' n, lhs n * z ^ n
          = (∑ k ∈ Finset.range 2, lhs k * z ^ k) + ∑' n, lhs (n + 2) * z ^ (n + 2) :=
            (hlz.sum_add_tsum_nat_add 2).symm
        _ = fockSeriesG qh m 0 * z ^ 0 + fockSeriesG qh m 1 * z ^ 1 +
              (∑' n, fockSeriesG qh m (n + 2) * z ^ (n + 2) -
                ∑' n, q * fockSeriesG qh m n * z ^ (n + 2)) := by
            rw [Finset.sum_range_succ, Finset.sum_range_one, hl0, hl1, hrew, hsg2.tsum_sub hsg']
        _ = ((∑ k ∈ Finset.range 2, fockSeriesG qh m k * z ^ k) +
                ∑' n, fockSeriesG qh m (n + 2) * z ^ (n + 2)) -
              q * z ^ 2 * ∑' n, fockSeriesG qh m n * z ^ n := by
            rw [Finset.sum_range_succ, Finset.sum_range_one,
              show (∑' n, q * fockSeriesG qh m n * z ^ (n + 2)) =
                  q * z ^ 2 * ∑' n, fockSeriesG qh m n * z ^ n by
                rw [← tsum_mul_left]; exact tsum_congr fun n => by rw [pow_add]; ring]
            ring
        _ = (1 - q * z ^ 2) * ∑' n, fockSeriesG qh m n * z ^ n := by
            rw [hgz.sum_add_tsum_nat_add 2]; ring
    rw [h2l, h1g, hH_val z hz]
    have hz_sqrt : ‖z‖ < Real.sqrt ‖q‖ := by
      rw [hnorm_q, Real.sqrt_sq hqhpos.le]; linarith
    have hA6 := polyP_gen_fun (q := q) (xi := qh ^ (2 * m + 1)) (z := z)
      hq hq0 (pow_ne_zero _ hqh0) hz_sqrt
    have hFc : (∑' n, fockSeriesC qh m n * z ^ n) =
        qPochhammerInf (z * qh ^ (2 * m + 1)) q * qPochhammerInf (z / qh ^ (2 * m + 1)) q /
          qPochhammerInf (z ^ 2 / q) (q ^ 2) := by
      rw [← hA6]; exact tsum_congr fun n => by dsimp only [fockSeriesC]; ring
    rw [hFc]
    have hnum_split : qPochhammerInf (z / qh ^ (2 * m + 1)) q =
        qPochhammer (z * (qh ^ (2 * m + 1))⁻¹) q m * (1 - z / qh) *
          qPochhammerInf (z * qh) q := by
      rw [div_eq_mul_inv, qPochhammerInf_eq_qPochhammer_mul hq _ (m + 1), qPochhammer_succ]
      have h1 : z * (qh ^ (2 * m + 1))⁻¹ * q ^ m = z / qh := by
        dsimp only [q]; rw [← pow_mul, pow_succ qh (2 * m)]; field_simp [hqh0]
      have h2 : z * (qh ^ (2 * m + 1))⁻¹ * q ^ (m + 1) = z * qh := by
        dsimp only [q]; rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ]
        field_simp [hqh0]; ring
      rw [h1, h2]
    have hden_split : qPochhammerInf (z ^ 2 / q) (q ^ 2) =
        (1 - z / qh) * (1 + z / qh) * (1 - q * z ^ 2) *
          qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2) := by
      rw [qPochhammerInf_eq_mul_shift hq2 (z ^ 2 / q),
        qPochhammerInf_eq_mul_shift hq2 (z ^ 2 / q * q ^ 2)]
      have h1 : 1 - z ^ 2 / q = (1 - z / qh) * (1 + z / qh) := by
        dsimp only [q]; field_simp [hqh0]; ring
      have h2 : z ^ 2 / q * q ^ 2 = q * z ^ 2 := by field_simp [hq0]
      have h3 : q * z ^ 2 * q ^ 2 = q ^ 3 * z ^ 2 := by ring
      rw [h1, h2, h3]; ring
    have hden_ne : qPochhammerInf (z ^ 2 / q) (q ^ 2) ≠ 0 := by
      apply qPochhammerInf_ne_zero_of_norm_lt_one hq2
      rw [norm_div, norm_pow, div_lt_one hqpos, hnorm_q]
      exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero
    have hq3_ne : qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2) ≠ 0 := by
      intro h0; rw [hden_split, h0, mul_zero] at hden_ne; exact hden_ne rfl
    have h1m_ne : 1 - z / qh ≠ 0 := fun h0 => by
      rw [hden_split, h0, zero_mul, zero_mul, zero_mul] at hden_ne; exact hden_ne rfl
    have h1p_ne : 1 + z / qh ≠ 0 := fun h0 => by
      rw [hden_split, h0, mul_zero, zero_mul, zero_mul] at hden_ne; exact hden_ne rfl
    have h1q_ne : 1 - q * z ^ 2 ≠ 0 := fun h0 => by
      rw [hden_split, h0, mul_zero, zero_mul] at hden_ne; exact hden_ne rfl
    rw [hnum_split, hden_split]
    have hcancel : ((1 - q * z ^ 2) * (1 + z / qh)) /
        ((1 - z / qh) * (1 + z / qh) * (1 - q * z ^ 2) *
          qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2)) =
        (1 - z / qh)⁻¹ / qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2) := by
      have h1 : (1 - z / qh) * (1 + z / qh) * (1 - q * z ^ 2) *
          qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2) =
          (1 - q * z ^ 2) * (1 + z / qh) *
            ((1 - z / qh) * qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2)) := by ring
      rw [h1, div_mul_eq_div_div, div_self (mul_ne_zero h1q_ne h1p_ne), one_div,
        mul_inv, ← div_eq_mul_inv]
    calc (1 - q * z ^ 2) * ((1 + z / qh) *
            (qPochhammerInf (z * qh ^ (2 * m + 1)) q *
                (qPochhammer (z * (qh ^ (2 * m + 1))⁻¹) q m * (1 - z / qh) *
                  qPochhammerInf (z * qh) q) /
              ((1 - z / qh) * (1 + z / qh) * (1 - q * z ^ 2) *
                qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2))))
        = qPochhammerInf (z * qh ^ (2 * m + 1)) q *
            qPochhammer (z * (qh ^ (2 * m + 1))⁻¹) q m *
            qPochhammerInf (z * qh) q * (1 - z / qh) *
            (((1 - q * z ^ 2) * (1 + z / qh)) /
              ((1 - z / qh) * (1 + z / qh) * (1 - q * z ^ 2) *
                qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2))) := by ring
      _ = qPochhammerInf (z * qh ^ (2 * m + 1)) q *
            qPochhammer (z * (qh ^ (2 * m + 1))⁻¹) q m *
            qPochhammerInf (z * qh) q * (1 - z / qh) *
            ((1 - z / qh)⁻¹ / qPochhammerInf (q ^ 3 * z ^ 2) (q ^ 2)) := by rw [hcancel]
      _ = qPochhammerInf (z * qh ^ (2 * m + 1)) (qh ^ 2) *
            qPochhammerInf (z * qh) (qh ^ 2) *
            qPochhammer (z * (qh ^ (2 * m + 1))⁻¹) (qh ^ 2) m /
            qPochhammerInf ((qh ^ 2) ^ 3 * z ^ 2) ((qh ^ 2) ^ 2) := by
            rw [mul_assoc _ (1 - z / qh), mul_div_assoc', mul_inv_cancel₀ h1m_ne, one_div,
              ← div_eq_mul_inv]
            dsimp only [q]
            rw [show (qh ^ 2) ^ 3 * z ^ 2 = qh ^ 6 * z ^ 2 by ring,
              show (qh ^ 2) ^ 2 = qh ^ 4 by ring]
            ring
  have hcoeff_eq : ∀ n, lhs n = fockFourProdCoeff qh m n :=
    pow_series_coeff_eq (half_pos hqhpos) hlhs_sum hh_sum_half hlhs_eq
  set A : ℝ := C0 / (1 - ‖q‖)
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hAnn : 0 ≤ A := div_nonneg hC0nn h1q_pos.le
  refine ⟨A, hAnn, fun n => ?_⟩
  suffices hsharp : ∀ n : ℕ,
      ‖fockSeriesG qh m n‖ ≤ A * (‖qh‖ ^ n - ‖qh‖ ^ (n + 2 * (n / 2 + 1))) from
    le_trans (hsharp n) (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hqhpos.le _)) hAnn)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 : fockSeriesG qh m 0 = fockFourProdCoeff qh m 0 := hcoeff_eq 0
      rw [h0]; simp only [pow_zero, Nat.zero_div, zero_add, mul_one]
      have hne0 : 1 - ‖qh‖ ^ 2 ≠ 0 := by rw [← hnorm_q]; exact h1q_pos.ne'
      calc ‖fockFourProdCoeff qh m 0‖ ≤ C0 * ‖q‖ ^ 0 := hC0 0
        _ = A * (1 - ‖qh‖ ^ 2) := by
            dsimp only [A]; rw [pow_zero, mul_one, norm_pow qh 2]; field_simp [hne0]
    | 1 =>
      have h1 : fockSeriesG qh m 1 = fockFourProdCoeff qh m 1 := hcoeff_eq 1
      rw [h1]; simp only [pow_one, show 1 / 2 = 0 by rfl, zero_add, mul_one]
      calc ‖fockFourProdCoeff qh m 1‖ ≤ C0 * ‖q‖ ^ 1 := hC0 1
        _ ≤ C0 * ‖qh‖ := by
            rw [pow_one, hnorm_q, sq]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hqhpos.le hqh.le) hC0nn
        _ = A * (‖qh‖ - ‖qh‖ ^ 3) := by
            dsimp only [A]; rw [show ‖qh‖ - ‖qh‖ ^ 3 = ‖qh‖ * (1 - ‖q‖) by rw [hnorm_q]; ring]
            field_simp [h1q_pos.ne']
    | k + 2 =>
      have hrec : fockSeriesG qh m (k + 2) =
        fockFourProdCoeff qh m (k + 2) + q * fockSeriesG qh m k := by
        have hk := hcoeff_eq (k + 2); dsimp only [lhs] at hk; linear_combination hk
      rw [hrec]
      have hih := ih k (by omega)
      have hexp_le : k + 2 + 2 * (k / 2 + 1) ≤ 2 * (k + 2) := by omega
      have hpow_le : ‖qh‖ ^ (2 * (k + 2)) ≤ ‖qh‖ ^ (k + 2 + 2 * (k / 2 + 1)) :=
        pow_le_pow_of_le_one hqhpos.le hqh.le hexp_le
      have hq_mul : ‖q‖ * (‖qh‖ ^ k - ‖qh‖ ^ (k + 2 * (k / 2 + 1))) =
          ‖qh‖ ^ (k + 2) - ‖qh‖ ^ (k + 2 + 2 * (k / 2 + 1)) := by
        rw [hnorm_q]; ring
      have hlast : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
      calc ‖fockFourProdCoeff qh m (k + 2) + q * fockSeriesG qh m k‖
          ≤ ‖fockFourProdCoeff qh m (k + 2)‖ + ‖q‖ * ‖fockSeriesG qh m k‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ C0 * ‖q‖ ^ (k + 2) +
              ‖q‖ * (A * (‖qh‖ ^ k - ‖qh‖ ^ (k + 2 * (k / 2 + 1)))) :=
            add_le_add (hC0 (k + 2)) (mul_le_mul_of_nonneg_left hih hqpos.le)
        _ = A * ((1 - ‖q‖) * ‖qh‖ ^ (2 * (k + 2)) +
              (‖qh‖ ^ (k + 2) - ‖qh‖ ^ (k + 2 + 2 * (k / 2 + 1)))) := by
            rw [← mul_assoc, mul_comm ‖q‖ A, mul_assoc, hq_mul]
            dsimp only [A]; field_simp [h1q_pos.ne']
            rw [hnorm_q, ← pow_mul]; ring
        _ ≤ A * ((1 - ‖q‖) * ‖qh‖ ^ (k + 2 + 2 * (k / 2 + 1)) +
              (‖qh‖ ^ (k + 2) - ‖qh‖ ^ (k + 2 + 2 * (k / 2 + 1)))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hpow_le h1q_pos.le) le_rfl) hAnn
        _ = A * (‖qh‖ ^ (k + 2) - ‖qh‖ ^ (k + 2 + 2 * ((k + 2) / 2 + 1))) := by
            rw [hlast, show ‖qh‖ ^ (k + 2 + 2 * (k / 2 + 1 + 1)) =
                ‖qh‖ ^ (k + 2 + 2 * (k / 2 + 1)) * ‖q‖ by
              rw [hnorm_q, ← pow_add]; congr 1]
            ring

private lemma fockChi_diff_bound_nat {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖fockChi qh (N + 1) m - fockChi qh N m‖ ≤ C * ‖qh ^ 2‖ ^ N := by
  set q : ℂ := qh ^ 2
  obtain ⟨hq, hq0, -, hqhpos, hqpos, hnorm_q⟩ := fock_qh_setup hqh hqh0
  have h1q_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  obtain ⟨A, hAnn, hg_bound⟩ := fockSeriesG_bound hqh hqh0 m
  let u : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * qh ^ n * fockSeriesC qh m n
  have hu_diff : ∀ n : ℕ, ‖u (n + 1) - u n‖ ≤ A * ‖q‖ ^ n := fun n => by
    have heq : u (n + 1) - u n = (-1 : ℂ) ^ (n + 1) * qh ^ (n + 1) * fockSeriesG qh m (n + 1) := by
      dsimp only [u, fockSeriesG]; rw [pow_succ (-1 : ℂ), pow_succ qh]; field_simp [hqh0]; ring
    rw [heq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    calc ‖qh‖ ^ (n + 1) * ‖fockSeriesG qh m (n + 1)‖
        ≤ ‖qh‖ ^ (n + 1) * (A * ‖qh‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (hg_bound (n + 1)) (pow_nonneg hqhpos.le _)
      _ = A * ‖q‖ ^ (n + 1) := by rw [hnorm_q, ← pow_mul]; ring
      _ ≤ A * ‖q‖ ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hqpos.le hq.le (Nat.le_succ n)) hAnn
  have hu_bound : ∀ n : ℕ, ‖u n‖ ≤ ‖u 0‖ + A / (1 - ‖q‖) := fun n => by
    induction n with
    | zero => linarith [div_nonneg hAnn h1q_pos.le]
    | succ k ih =>
      have htel : u (k + 1) = u 0 + ∑ j ∈ Finset.range (k + 1), (u (j + 1) - u j) := by
        rw [Finset.sum_range_sub u (k + 1)]; ring
      rw [htel]
      have hsum_le : ∑ j ∈ Finset.range (k + 1), ‖u (j + 1) - u j‖ ≤ A / (1 - ‖q‖) := by
        calc _ ≤ ∑ j ∈ Finset.range (k + 1), A * ‖q‖ ^ j :=
              Finset.sum_le_sum fun j _ => hu_diff j
          _ = A * ∑ j ∈ Finset.range (k + 1), ‖q‖ ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ A * (1 - ‖q‖)⁻¹ := mul_le_mul_of_nonneg_left
              (le_trans ((summable_geometric_of_lt_one hqpos.le hq).sum_le_tsum
                (Finset.range (k + 1)) (fun _ _ => pow_nonneg hqpos.le _))
                (le_of_eq (tsum_geometric_of_lt_one hqpos.le hq))) hAnn
          _ = A / (1 - ‖q‖) := by rw [div_eq_mul_inv]
      exact le_trans (norm_add_le _ _) (add_le_add_right (le_trans (norm_sum_le _ _) hsum_le) _)
  obtain ⟨Cr, hCrnn, hCrb, hCrd⟩ := fockRatio_diff_bound hq hq0
  let r : ℕ → ℂ := fun n => qPochhammer q q n / fockSqrtPoch q n
  have hqn : ∀ n : ℕ, q ^ (n * (n - 1) / 2) = qh ^ (n * (n - 1)) := fun n => by
    dsimp only [q]; rw [← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hqnsq : ∀ n : ℕ, qh ^ (n * (n - 1)) * qh ^ n = qh ^ (n ^ 2) := fun n => by
    rw [← pow_add]; congr 1
    cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
  have hchi_eq : ∀ n : ℕ, fockChi qh n m = qh ^ (m * (m + 1)) * (r n * u n) := fun n => by
    dsimp only [r, u, fockSeriesC, q]; rw [fockChi_def, hqn]
    have hz2 : qh ^ (2 * (m : ℤ) + 1) = qh ^ (2 * m + 1) := by norm_cast
    have hz3 : qh ^ ((m : ℤ) * ((m : ℤ) + 1)) = qh ^ (m * (m + 1)) := by norm_cast
    rw [hz2, hz3]
    have hneg : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul]; norm_num
    have hqp_ne : qPochhammer (qh ^ 2) (qh ^ 2) n ≠ 0 := qPochhammer_self_ne_zero hq n
    have hsp_ne : fockSqrtPoch (qh ^ 2) n ≠ 0 := fockSqrtPoch_ne_zero hq n
    rw [← hqnsq n]
    field_simp [hqh0, hqp_ne, hsp_ne]
    rw [hneg]; ring
  refine ⟨‖qh ^ (m * (m + 1))‖ * (Cr * A + Cr * (‖u 0‖ +
    A / (1 - ‖q‖))), by positivity, fun N => ?_⟩
  rw [hchi_eq (N + 1), hchi_eq N, ← mul_sub,
    show r (N + 1) * u (N + 1) - r N * u N =
      r (N + 1) * (u (N + 1) - u N) + (r (N + 1) - r N) * u N by ring, norm_mul]
  calc ‖qh ^ (m * (m + 1))‖ * ‖r (N + 1) * (u (N + 1) - u N) + (r (N + 1) - r N) * u N‖
      ≤ ‖qh ^ (m * (m + 1))‖ * (‖r (N + 1)‖ * ‖u (N + 1) - u N‖ + ‖r (N + 1) - r N‖ * ‖u N‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa only [norm_mul] using norm_add_le (r (N + 1) * (u (N + 1) - u N)) ((r (N +
          1) - r N) * u N)
    _ ≤ ‖qh ^ (m * (m + 1))‖ * (Cr * (A * ‖q‖ ^ N) + (Cr * ‖q‖ ^ N) * (‖u 0‖ + A / (1 - ‖q‖))) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (hCrb (N + 1)) (hu_diff N) (norm_nonneg _) hCrnn)
          (mul_le_mul (hCrd N) (hu_bound N) (norm_nonneg _) (by positivity))) (norm_nonneg _)
    _ = _ := by ring

/-- Exponential boundary convergence $|\chi_{N+1, m} - \chi_{N, m}| = O(|q|^N)$ for all
$m \in \mathbb{Z}$ when $|q^{1/2}| < 1$ (Section 4.2, type `(I)` truncation asymptotics). -/
theorem fockChi_diff_bound {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖fockChi qh (N + 1) m - fockChi qh N m‖ ≤ C * ‖qh ^ 2‖ ^ N := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm; exact fockChi_diff_bound_nat hqh hqh0 m
  · have hm' : 0 ≤ -1 - m := by omega
    lift (-1 - m) to ℕ using hm' with k hk
    obtain ⟨C, hCnn, hC⟩ := fockChi_diff_bound_nat hqh hqh0 k
    refine ⟨C, hCnn, fun N => ?_⟩
    rw [← fockChi_reflect qh (N + 1) m, ← fockChi_reflect qh N m, ← hk]
    exact hC N

/-- Boundary mismatch bound for the type `(I)` truncation residual (`fockTruncH_typeI_residual`):
$\|(\mu/\lambda)\psi_N - \psi_{N+1}\| = O(|\mu/\lambda|^N |q|^N)$ (Section 4.2). -/
theorem fockKet_truncTypeI_boundary_bound {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (m : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(mu / lam) * fockKet qh lam mu N m - fockKet qh lam mu (N + 1) m‖ ≤
        C * ‖mu / lam‖ ^ N * ‖qh ^ 2‖ ^ N := by
  obtain ⟨C, hCnn, hC⟩ := fockChi_diff_bound hqh hqh0 m
  refine ⟨‖(normFock qh)⁻¹‖ * ‖mu / lam‖ * C, by positivity, fun N => ?_⟩
  have hrew : (mu / lam) * fockKet qh lam mu N m - fockKet qh lam mu (N + 1) m =
      -(normFock qh)⁻¹ * (mu / lam) * (mu / lam) ^ N *
        (fockChi qh (N + 1) m - fockChi qh N m) := by
    rw [fockKet_def, fockKet_def, pow_succ]; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow]
  calc ‖(normFock qh)⁻¹‖ * ‖mu / lam‖ * ‖mu / lam‖ ^ N * ‖fockChi qh (N + 1) m - fockChi qh N m‖
      ≤ ‖(normFock qh)⁻¹‖ * ‖mu / lam‖ * ‖mu / lam‖ ^ N * (C * ‖qh ^ 2‖ ^ N) :=
        mul_le_mul_of_nonneg_left (hC N) (by positivity)
    _ = ‖(normFock qh)⁻¹‖ * ‖mu / lam‖ * C * ‖mu / lam‖ ^ N * ‖qh ^ 2‖ ^ N := by ring

end Papers.arxiv_2508_12537

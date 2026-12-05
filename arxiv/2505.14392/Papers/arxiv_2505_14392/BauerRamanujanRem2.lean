module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14392.Defs
public import Papers.arxiv_2505_14392.GammaKernel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2505_14392.GammaBounds
import Papers.arxiv_2505_14392.PochhammerBridge


/-!
# Remark 2 Unmixed-Denominator Bauer–Ramanujan Accelerations

This module proves under standard Lean axioms the alternating Bauer–Ramanujan-rate (`z = -1`)
unmixed-denominator iterated Wilf–Zeilberger series accelerations on `rem2Input` from Remark 2
of Section 4.1 of John M. Campbell, *An iterative approach toward hypergeometric accelerations*
(`arXiv:2505.14392v1`), covering both conditionally convergent (`O(j^{-1/4})`) and absolutely
summable (`O(j^{-7/4})`) Bauer–Ramanujan series.

## Main declarations

* `Papers.arxiv_2505_14392.rem2R`, `Papers.arxiv_2505_14392.rem2P1`,
  `Papers.arxiv_2505_14392.rem2P2`, `Papers.arxiv_2505_14392.rem2Rcal`,
  `Papers.arxiv_2505_14392.rem2P3`, `Papers.arxiv_2505_14392.rem2P4`: explicit primary and
  secondary Zeilberger certificates for `rem2Input`.
* `Papers.arxiv_2505_14392.rem2_wz1`, `Papers.arxiv_2505_14392.rem2_wz2`,
  `Papers.arxiv_2505_14392.rem2_acceleration`,
  `Papers.arxiv_2505_14392.rem2_tendsto_of_term_eq`,
  `Papers.arxiv_2505_14392.rem2_hasSum_of_term_eq`: WZ difference equations and rate-`-1`
  partial-sum and `HasSum` accelerations for `rem2Input`.

## Source correspondence

* Section 4.1, Remark 2 (`IterativeV227.tex`, lines 1537–1555):
  `rem2R`–`rem2P4`, `rem2_wz1`, `rem2_wz2`, `rem2_acceleration`, `rem2_tendsto_of_term_eq`,
  `rem2_hasSum_of_term_eq`.
-/

public section

namespace Papers.arxiv_2505_14392

open Filter Topology

/-! ### Internal asymptotic, trajectory-scaling, and Gamma-kernel helpers -/

private theorem nat_succ_iterate_zero (i : ℕ) : (Nat.succ^[i]) 0 = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]

private theorem ne_zero_of_eq {x y : ℝ} (h : x ≠ 0) (heq : y = x) : y ≠ 0 := heq ▸ h

private theorem ne_neg_nat_of_add {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (k : ℕ) : x ≠ -k :=
  fun hk ↦ hx k (by linarith)

private theorem ne_neg_nat_of_eq {x : ℝ} (y : ℝ) (hx : ∀ m : ℕ, x + m ≠ 0) (s : ℕ)
    (hy : y = x + s) : ∀ k : ℕ, y ≠ -k := by
  subst hy
  exact fun k hk ↦ hx (s + k) (by push_cast; linarith)

private theorem gamma_ne_zero_of_add {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) : Real.Gamma x ≠ 0 :=
  Real.Gamma_ne_zero (ne_neg_nat_of_add hx)

private theorem gamma_ne_zero_of_eq {x : ℝ} (y : ℝ) (hx : ∀ m : ℕ, x + m ≠ 0) (s : ℕ)
    (hy : y = x + s) : Real.Gamma y ≠ 0 :=
  Real.Gamma_ne_zero (ne_neg_nat_of_eq y hx s hy)

private theorem gammaKernelTerm_zero_ne_zero {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + m ≠ 0) (hl₂ : ∀ m : ℕ, l₂ + m ≠ 0) :
    gammaKernelTerm u₁ u₂ l₁ l₂ 0 ≠ 0 := by
  rw [gammaKernelTerm_def]
  simp only [Nat.cast_zero, add_zero]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (gamma_ne_zero_of_add hu₁) (gamma_ne_zero_of_add hu₂))
      (inv_ne_zero (gamma_ne_zero_of_add hl₁)))
    (inv_ne_zero (gamma_ne_zero_of_add hl₂))

private theorem div_mul_mul_cancel_of_ne_zero {K G₀ X : ℝ} (hG₀ : G₀ ≠ 0) :
    K / G₀ * (G₀ * X) = K * X := by
  field_simp [hG₀]

private theorem div_eq_of_succ_eq {x y N D : ℝ} (hy : y ≠ 0) (hN : N ≠ 0) (hD : D ≠ 0)
    (h : y = (D / N) * x) : x / y = N / D := by
  rw [div_eq_iff hy, h]; field_simp [hN, hD]

private theorem shiftedPochhammer_quot_uncond (u₁₀ u₂₀ l₁₀ l₂₀ f e d c : ℝ) (k : ℕ) :
    shiftedPochhammer u₁₀ (k + f) * shiftedPochhammer u₂₀ (k + e) /
        (shiftedPochhammer l₁₀ (k + d) * shiftedPochhammer l₂₀ (k + c)) =
      (Real.Gamma l₁₀ * Real.Gamma l₂₀ / (Real.Gamma u₁₀ * Real.Gamma u₂₀)) *
        gammaKernelTerm (u₁₀ + f) (u₂₀ + e) (l₁₀ + d) (l₂₀ + c) k := by
  simp only [shiftedPochhammer_def, gammaKernelTerm_def, div_eq_mul_inv, mul_inv, inv_inv,
    add_comm (k : ℝ), ← add_assoc]
  ring

private theorem scale_gammaKernelSum_eq {u₁ u₂ l₁ l₂ d₁ d₂ B K targetVal : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + d₁ + m ≠ 0) (hl₂ : ∀ m : ℕ, l₂ + d₂ + m ≠ 0)
    (hbase : gammaKernelSum u₁ u₂ l₁ l₂ = B)
    (hval : targetVal =
      K * (Real.Gamma (l₁ + d₁) * Real.Gamma (l₂ + d₂) /
        (Real.Gamma u₁ * Real.Gamma u₂) * B)) :
    (K / gammaKernelTerm u₁ u₂ (l₁ + d₁) (l₂ + d₂) 0) *
      gammaKernelSum u₁ u₂ l₁ l₂ = targetVal := by
  rw [hbase, hval, gammaKernelTerm_def]
  simp only [Nat.cast_zero, add_zero]
  field_simp [gamma_ne_zero_of_add hu₁, gamma_ne_zero_of_add hu₂,
    gamma_ne_zero_of_add hl₁, gamma_ne_zero_of_add hl₂]

private theorem linear_div_scale_eq (α β c : ℝ) (M j : ℕ) (hc : c ≠ 0) :
    (α + c * ((M + j : ℕ) : ℝ)) / (β + c * ((M + j : ℕ) : ℝ)) =
      (α / c + M + j) / (β / c + M + j) := by
  push_cast
  calc (α + c * ((M : ℝ) + j)) / (β + c * ((M : ℝ) + j))
      = (c * (α / c + M + j)) / (c * (β / c + M + j)) := by
        congr 1 <;> (field_simp [hc]; ring)
    _ = (α / c + M + j) / (β / c + M + j) := mul_div_mul_left _ _ hc

private theorem prod_linear (α β : ℝ) (hα : α ≠ 0) (j : ℕ) :
    (∏ x ∈ Finset.range j, (β + α * (x : ℝ))) = α ^ j * pochhammer (β / α) j := by
  simpa [add_comm] using prod_range_linear_eq_pow_mul_pochhammer β hα j

private theorem prod_linear_one (β : ℝ) (j : ℕ) :
    (∏ x ∈ Finset.range j, (β + (x : ℝ))) = pochhammer β j := by
  simpa [add_comm] using prod_range_linear_eq_pow_mul_pochhammer β (α := 1) one_ne_zero j

private theorem prod_div_succ_mul {P : ℕ → ℝ} (hP : ∀ i : ℕ, P i ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, P i / P (i + 1)) * P j = P 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ (hP (j + 1)), ih]

private theorem scale_traj_term_eq {A B A' B' P : ℕ → ℝ}
    (hP : ∀ i : ℕ, P i ≠ 0)
    (hB : ∀ i : ℕ, B' i = (P i / P (i + 1)) * B i)
    (hA : ∀ j : ℕ, A' j = P j * A j) (j : ℕ) :
    (∏ i ∈ Finset.range j, B' i) * A' j = P 0 * ((∏ i ∈ Finset.range j, B i) * A j) := by
  simp_rw [hB, hA, Finset.prod_mul_distrib]
  calc ((∏ i ∈ Finset.range j, P i / P (i + 1)) * ∏ i ∈ Finset.range j, B i) * (P j * A j)
      = ((∏ i ∈ Finset.range j, P i / P (i + 1)) * P j) *
          ((∏ i ∈ Finset.range j, B i) * A j) := by ring
    _ = P 0 * ((∏ i ∈ Finset.range j, B i) * A j) := by rw [prod_div_succ_mul hP j]

private theorem sub_nat_rpow_isBigO (M : ℕ) (p : ℝ) :
    (fun m : ℕ ↦ ((m - M : ℕ) : ℝ) ^ p) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ p) := by
  let B : ℝ := max 1 ((2 : ℝ) ^ (-p))
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop (2 * M + 1)] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsub_cast : ((m - M : ℕ) : ℝ) = (m : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
  have hm_ge : 2 * (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub_ge : (m : ℝ) / 2 ≤ ((m - M : ℕ) : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < ((m - M : ℕ) : ℝ) := by linarith
  have hsub_le : ((m - M : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m M
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hsub_pos p),
    abs_of_pos (Real.rpow_pos_of_pos hm_pos p)]
  by_cases hp : 0 ≤ p
  · have h1B : 1 ≤ B := le_max_left _ _
    exact (Real.rpow_le_rpow hsub_pos.le hsub_le hp).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h1B (Real.rpow_pos_of_pos hm_pos p).le)
  · push Not at hp
    have hpow_le := Real.rpow_le_rpow (by positivity) hsub_ge (show 0 ≤ -p by linarith)
    have hinv_le := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (-p)) hpow_le
    rw [← Real.rpow_neg hsub_pos.le, neg_neg,
      Real.div_rpow hm_pos.le (by norm_num) (-p), inv_div,
      div_eq_mul_inv, ← Real.rpow_neg hm_pos.le, neg_neg] at hinv_le
    exact hinv_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hm_pos p).le)

private theorem isBigO_rpow_of_shift {g : ℕ → ℝ} {p : ℝ} (M : ℕ)
    (hO : (fun k : ℕ ↦ g (M + k)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ p)) :
    g =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ p) := by
  have hsub : Tendsto (fun m : ℕ ↦ m - M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + M, fun m hm ↦ by omega⟩
  refine ((hO.comp_tendsto hsub).congr' ?_ EventuallyEq.rfl).trans (sub_nat_rpow_isBigO M p)
  filter_upwards [eventually_ge_atTop M] with m hm
  exact congrArg g (Nat.add_sub_of_le hm)

private theorem prod_range_linear_div_isBigO_any (u l : ℝ) :
    (fun m : ℕ ↦ ∏ i ∈ Finset.range m, (u + i) / (l + i)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (u - l)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-u) (-l))
  have huN : 0 < u + N := by linarith [le_max_left (-u) (-l)]
  have hlN : 0 < l + N := by linarith [le_max_right (-u) (-l)]
  have hO := (prod_range_linear_div_isBigO (u := u + N) (l := l + N)
    (fun j ↦ by positivity) (fun j ↦ by positivity)).const_mul_left
    (∏ i ∈ Finset.range N, (u + i) / (l + i))
  refine isBigO_rpow_of_shift N (hO.congr' ?_ (Eventually.of_forall fun k ↦ by
    dsimp only; rw [show (u + (N : ℝ)) - (l + N) = u - l by ring]))
  refine Eventually.of_forall fun k ↦ ?_
  dsimp only
  rw [Finset.prod_range_add]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by push_cast; ring)

private theorem isBigO_rpow_mul {f₁ f₂ : ℕ → ℝ} {p₁ p₂ : ℝ}
    (h₁ : f₁ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ p₁))
    (h₂ : f₂ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ p₂)) :
    (fun k : ℕ ↦ f₁ k * f₂ k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (p₁ + p₂)) := by
  refine (h₁.mul h₂).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (Real.rpow_add (by exact_mod_cast hk) p₁ p₂).symm

private theorem isBigO_neg_one_pow_mul {f g : ℕ → ℝ} (h : f =O[atTop] g) :
    (fun k : ℕ ↦ (-1 : ℝ) ^ k * f k) =O[atTop] g :=
  (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by simp [Real.norm_eq_abs])).trans h

private theorem prod_mul_shift_eq {B w : ℕ → ℝ} {M : ℕ}
    (hw : ∀ j : ℕ, w (M + j) ≠ 0) (k : ℕ) :
    (∏ i ∈ Finset.range (M + k), B i) * w (M + k) =
      ((∏ i ∈ Finset.range M, B i) * w M) *
        ∏ j ∈ Finset.range k, (B (M + j) * (w (M + j + 1) / w (M + j))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw_k : w (M + k) ≠ 0 := hw k
    rw [← add_assoc, Finset.prod_range_succ, Finset.prod_range_succ _ k]
    calc (∏ i ∈ Finset.range (M + k), B i) * B (M + k) * w (M + k + 1)
        = ((∏ i ∈ Finset.range (M + k), B i) * w (M + k)) *
            (B (M + k) * (w (M + k + 1) / w (M + k))) := by field_simp [hw_k]
      _ = ((∏ i ∈ Finset.range M, B i) * w M) *
            ((∏ j ∈ Finset.range k, B (M + j) * (w (M + j + 1) / w (M + j))) *
              (B (M + k) * (w (M + k + 1) / w (M + k)))) := by rw [ih]; ring

private theorem tendsto_kernel_of_step_and_rpow {u₁₀ u₂ l₁₀ l₂₀ p : ℝ}
    {du₁ dl₁ dl₂ : ℕ} {A B : ℕ → ℝ}
    (hdu_pos : 1 ≤ du₁) (hdu : du₁ ≤ dl₁) (hdl₁ : 1 ≤ dl₁) (hdl₂ : 1 ≤ dl₂)
    (hp : p < 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hrec : ∀ i : ℕ,
      gammaKernelSum (u₁₀ + du₁ * i) u₂ (l₁₀ + dl₁ * i) (l₂₀ + dl₂ * i) =
        A i + B i * gammaKernelSum
          (u₁₀ + du₁ * (i + 1 : ℕ)) u₂ (l₁₀ + dl₁ * (i + 1 : ℕ)) (l₂₀ + dl₂ * (i + 1 : ℕ)))
    (hO_term : (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B i) *
        gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ p)) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, (∏ i ∈ Finset.range j, B i) * A j)
      atTop (𝓝 (gammaKernelSum u₁₀ u₂ l₁₀ l₂₀)) := by
  let f : ℕ → ℝ := fun i ↦ gammaKernelSum (u₁₀ + du₁ * i) u₂ (l₁₀ + dl₁ * i) (l₂₀ + dl₂ * i)
  obtain ⟨M₀, C, _, hC⟩ := exists_uniform_abs_gammaKernelSum_le u₁₀ u₂ l₁₀ l₂₀
    hdu hdl₁ hdl₂ hu₂ (fun h0 ↦ by omega)
  have hO_f : (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B i) * f m) =O[atTop]
      (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B i) *
        gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop M₀] with m hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |∏ i ∈ Finset.range m, B i| * |f m|
        ≤ |∏ i ∈ Finset.range m, B i| *
            (C * |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) := by
          gcongr; exact hC m hm
      _ = C * (|∏ i ∈ Finset.range m, B i| *
            |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) := by ring
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (show 0 < -p by linarith)).comp tendsto_natCast_atTop_atTop
  have hrem := (hO_f.trans hO_term).trans_tendsto hlim
  have htraj := tendsto_iterated_recurrence f A B Nat.succ 0 hrec
    (by simpa [nat_succ_iterate_zero] using hrem)
  have h0 : f 0 = gammaKernelSum u₁₀ u₂ l₁₀ l₂₀ := by dsimp only [f]; simp
  simpa only [nat_succ_iterate_zero, h0] using htraj

/-! ### Remark 2 unmixed-denominator Bauer–Ramanujan acceleration (`rem2Input`) -/

/-- Primary Zeilberger rational certificate `R(n, k, a)` for `rem2Input`. -/
def rem2R (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  n ^ 2 * (-(2 * n + c + d - a - b - e - f) * k -
    ((n + c - 1) * (2 * n + c + d - a - b - e - f) + (n + d - a - f) * (n + d - b - e)))

/-- Unfolding identity for `rem2R`. -/
theorem rem2R_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    rem2R b c d e f n k a =
      n ^ 2 * (-(2 * n + c + d - a - b - e - f) * k -
        ((n + c - 1) * (2 * n + c + d - a - b - e - f) +
          (n + d - a - f) * (n + d - b - e))) := by rfl

/-- Primary `n`-shift polynomial `p₁(n, a)` for `rem2Input`. -/
def rem2P1 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  -(n + d - a - f) * (n + d - b - e) * (n + c - a - f) * (n + c - b - e)

/-- Unfolding identity for `rem2P1`. -/
theorem rem2P1_def (b c d e f : ℝ) (n a : ℝ) :
    rem2P1 b c d e f n a =
      -(n + d - a - f) * (n + d - b - e) * (n + c - a - f) * (n + c - b - e) := by rfl

/-- Primary `n`-shift polynomial `p₂(n, a)` for `rem2Input`. -/
def rem2P2 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  n ^ 2 * (2 * n + c + d - a - b - e - f - 1) * (2 * n + c + d - a - b - e - f)

/-- Unfolding identity for `rem2P2`. -/
theorem rem2P2_def (b c d e f : ℝ) (n a : ℝ) :
    rem2P2 b c d e f n a =
      n ^ 2 * (2 * n + c + d - a - b - e - f - 1) * (2 * n + c + d - a - b - e - f) := by rfl

/-- Secondary `a`-shift Zeilberger certificate `\mathcal{R}(n, k, a)` for `rem2Input`. -/
def rem2Rcal (c d : ℝ) (n : ℝ) (k : ℕ) (_a : ℝ) : ℝ :=
  (n + d + k - 1) * (n + c + k - 1)

/-- Unfolding identity for `rem2Rcal`. -/
theorem rem2Rcal_def (c d : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    rem2Rcal c d n k a = (n + d + k - 1) * (n + c + k - 1) := by rfl

/-- Secondary `a`-shift polynomial `p₃(n, a)` for `rem2Input`. -/
def rem2P3 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  a * (2 - (2 * n + c + d - a - b - e - f))

/-- Unfolding identity for `rem2P3`. -/
theorem rem2P3_def (b c d e f : ℝ) (n a : ℝ) :
    rem2P3 b c d e f n a = a * (2 - (2 * n + c + d - a - b - e - f)) := by rfl

/-- Secondary `a`-shift polynomial `p₄(n, a)` for `rem2Input`. -/
def rem2P4 (c d f : ℝ) (n a : ℝ) : ℝ :=
  -(n + d - a - f - 1) * (n + c - a - f - 1)

/-- Unfolding identity for `rem2P4`. -/
theorem rem2P4_def (c d f : ℝ) (n a : ℝ) :
    rem2P4 c d f n a = -(n + d - a - f - 1) * (n + c - a - f - 1) := by rfl

private theorem rem2Input_base_eq (a b c d e f n : ℝ) (k : ℕ)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0) :
    rem2Input b c d e f n k a =
      (n + d + k) * (n + c + k) *
        ((Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
          gammaKernelTerm (a + f) (b + e) (n + d + 1) (n + c + 1) k) := by
  rw [rem2Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c
      (ne_neg_nat_of_add ha) (ne_neg_nat_of_add hb)
      (ne_neg_nat_of_add hn) (ne_neg_nat_of_add hn) k,
    ← mul_gammaKernelTerm_add_l2 (a + f) (b + e) (n + d) (n + c) k,
    ← mul_gammaKernelTerm_add_l1 (a + f) (b + e) (n + d) (n + c + 1) k]
  ring

private theorem rem2Input_n_succ_eq (a b c d e f n : ℝ) (k : ℕ)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0) :
    rem2Input b c d e f (n + 1) k a =
      n ^ 2 * ((Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
        gammaKernelTerm (a + f) (b + e) (n + d + 1) (n + c + 1) k) := by
  have hn1 := ne_neg_nat_of_eq (n + 1) hn 1 (by simp)
  rw [rem2Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c
      (ne_neg_nat_of_add ha) (ne_neg_nat_of_add hb) hn1 hn1 k,
    Real.Gamma_add_one (by simpa using hn 0),
    show n + 1 + d = n + d + 1 by ring, show n + 1 + c = n + c + 1 by ring]
  field_simp [gamma_ne_zero_of_add ha, gamma_ne_zero_of_add hb]

private theorem rem2Input_k_succ_eq (a b c d e f n : ℝ) (k : ℕ)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : a + f + k ≠ 0) (hbe : b + e + k ≠ 0) :
    rem2Input b c d e f n (k + 1) a =
      (a + f + k) * (b + e + k) *
        ((Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
          gammaKernelTerm (a + f) (b + e) (n + d + 1) (n + c + 1) k) := by
  rw [rem2Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c
      (ne_neg_nat_of_add ha) (ne_neg_nat_of_add hb)
      (ne_neg_nat_of_add hn) (ne_neg_nat_of_add hn) (k + 1),
    gammaKernelTerm_succ haf hbe]
  ring

/-- Primary `n`-shift Zeilberger difference equation for `rem2Input`. -/
theorem rem2_wz1 {a b c d e f n : ℝ} {k : ℕ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : a + f + k ≠ 0) (hbe : b + e + k ≠ 0) :
    rem2P1 b c d e f n a * rem2Input b c d e f (n + 1) k a +
      rem2P2 b c d e f n a * rem2Input b c d e f n k a =
      rem2R b c d e f n (k + 1) a * rem2Input b c d e f n (k + 1) a -
        rem2R b c d e f n k a * rem2Input b c d e f n k a := by
  rw [rem2Input_n_succ_eq a b c d e f n k ha hb hn,
    rem2Input_base_eq a b c d e f n k ha hb hn,
    rem2Input_k_succ_eq a b c d e f n k ha hb hn haf hbe,
    rem2P1_def, rem2P2_def, rem2R_def, rem2R_def]
  push_cast; ring

/-- Secondary `a`-shift Zeilberger difference equation for `rem2Input`. -/
theorem rem2_wz2 {a b c d e f n : ℝ} {k : ℕ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : a + f + k ≠ 0) (hbe : b + e + k ≠ 0) :
    rem2P3 b c d e f n a * rem2Input b c d e f n k (a + 1) +
      rem2P4 c d f n a * rem2Input b c d e f n k a =
      rem2Rcal c d n (k + 1) a * rem2Input b c d e f n (k + 1) a -
        rem2Rcal c d n k a * rem2Input b c d e f n k a := by
  have ha1 := ne_neg_nat_of_eq (a + 1) ha 1 (by simp)
  have ha0 : a ≠ 0 := by simpa using ha 0
  let PT := (Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
    gammaKernelTerm (a + f) (b + e) (n + d + 1) (n + c + 1) k
  have hFa1 : rem2Input b c d e f n k (a + 1) =
      ((a + f + k) * (n + d + k) * (n + c + k) / a) * PT := by
    rw [rem2Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c ha1
        (ne_neg_nat_of_add hb) (ne_neg_nat_of_add hn) (ne_neg_nat_of_add hn) k,
      Real.Gamma_add_one ha0, show a + 1 + f = (a + f) + 1 by ring, gammaKernelTerm_add_u1 haf,
      ← mul_gammaKernelTerm_add_l2 (a + f) (b + e) (n + d) (n + c) k,
      ← mul_gammaKernelTerm_add_l1 (a + f) (b + e) (n + d) (n + c + 1) k]
    dsimp only [PT]; field_simp [ha0, gamma_ne_zero_of_add ha, gamma_ne_zero_of_add hb]
  rw [hFa1, rem2Input_base_eq a b c d e f n k ha hb hn,
    rem2Input_k_succ_eq a b c d e f n k ha hb hn haf hbe,
    rem2P3_def, rem2P4_def, rem2Rcal_def, rem2Rcal_def]
  change a * (2 - (2 * n + c + d - a - b - e - f)) *
      (((a + f + k) * (n + d + k) * (n + c + k) / a) * PT) +
      -(n + d - a - f - 1) * (n + c - a - f - 1) * ((n + d + k) * (n + c + k) * PT) =
    (n + d + (k + 1 : ℕ) - 1) * (n + c + (k + 1 : ℕ) - 1) *
        ((a + f + k) * (b + e + k) * PT) -
      (n + d + k - 1) * (n + c + k - 1) * ((n + d + k) * (n + c + k) * PT)
  have ha_mul : a * (2 - (2 * n + c + d - a - b - e - f)) *
      (((a + f + k) * (n + d + k) * (n + c + k) / a) * PT) =
      (2 - (2 * n + c + d - a - b - e - f)) *
        (a + f + k) * (n + d + k) * (n + c + k) * PT := by field_simp [ha0]
  rw [ha_mul]; push_cast; ring

private theorem rem2_prod_mul_term_isBigO {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    (fun m : ℕ ↦
      (∏ i ∈ Finset.range m,
        -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (l₁ + l₂ - u₁ - u₂ - 1 + i))) *
        gammaKernelTerm (u₁ + m) u₂ (l₁ + m) (l₂ + m) 0) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (2 * u₁ - u₂ - l₁ - l₂ + 1)) := by
  let s := l₁ + l₂ - u₁ - u₂
  let B : ℕ → ℝ := fun i ↦ -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (s - 1 + i))
  let w : ℕ → ℝ := fun i ↦ gammaKernelTerm (u₁ + i) u₂ (l₁ + i) (l₂ + i) 0
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 - l₁) (1 - l₂))
  have hl1_pos : ∀ j : ℕ, 0 < l₁ + ((M + j : ℕ) : ℝ) := fun j ↦ by
    have h1 : 1 - l₁ < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have h2 : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M j
    linarith
  have hl2_pos : ∀ j : ℕ, 0 < l₂ + ((M + j : ℕ) : ℝ) := fun j ↦ by
    have h1 : 1 - l₂ < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have h2 : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M j
    linarith
  have hw_ne : ∀ j : ℕ, w (M + j) ≠ 0 := fun j ↦
    gammaKernelTerm_zero_ne_zero
      (fun m ↦ ne_zero_of_eq (hu₁ (M + j + m)) (by push_cast; ring)) hu₂
      (fun m ↦ by linarith [hl1_pos j, Nat.cast_nonneg (α := ℝ) m])
      (fun m ↦ by linarith [hl2_pos j, Nat.cast_nonneg (α := ℝ) m])
  have hstep_eq : ∀ j : ℕ,
      B (M + j) * (w (M + j + 1) / w (M + j)) =
        -(((l₁ - u₂ + M + j) / (l₁ + M + j)) *
          ((l₂ - u₂ + M + j) / (l₂ + M + j)) *
          ((u₁ + M + j) / (s - 1 + M + j))) := fun j ↦ by
    let i : ℕ := M + j
    have hu_step : w (i + 1) =
        (u₁ + i) * gammaKernelTerm (u₁ + i) u₂ (l₁ + i + 1) (l₂ + i + 1) 0 := by
      dsimp only [w]
      rw [Nat.cast_succ, show u₁ + ((i : ℝ) + 1) = (u₁ + i) + 1 by ring,
        show l₁ + ((i : ℝ) + 1) = l₁ + i + 1 by ring,
        show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
        gammaKernelTerm_add_u1 (ne_zero_of_eq (hu₁ i) (by push_cast; ring))]
      simp only [Nat.cast_zero, add_zero]
    have hl_step : w i =
        (l₁ + i) * (l₂ + i) * gammaKernelTerm (u₁ + i) u₂ (l₁ + i + 1) (l₂ + i + 1) 0 := by
      dsimp only [w]
      rw [← mul_gammaKernelTerm_add_l2 (u₁ + i) u₂ (l₁ + i) (l₂ + i) 0,
        ← mul_gammaKernelTerm_add_l1 (u₁ + i) u₂ (l₁ + i) (l₂ + i + 1) 0]
      simp only [Nat.cast_zero, add_zero]; ring
    have hD := mul_ne_zero (hl1_pos j).ne' (hl2_pos j).ne'
    have hdiv : w (i + 1) / w i = (u₁ + i) / ((l₁ + i) * (l₂ + i)) := by
      rw [div_eq_iff (hw_ne j), hu_step, hl_step]
      linear_combination
        gammaKernelTerm (u₁ + i) u₂ (l₁ + i + 1) (l₂ + i + 1) 0 *
          (div_mul_cancel₀ (u₁ + (i : ℝ)) hD).symm
    change B i * (w (i + 1) / w i) = _
    rw [hdiv]; dsimp only [B]
    rw [show (i : ℝ) = (M : ℝ) + j from Nat.cast_add M j]
    simp only [div_eq_mul_inv, mul_inv, neg_mul]; ring
  have o_all := isBigO_neg_one_pow_mul (isBigO_rpow_mul (isBigO_rpow_mul
    (prod_range_linear_div_isBigO_any (l₁ - u₂ + M) (l₁ + M))
    (prod_range_linear_div_isBigO_any (l₂ - u₂ + M) (l₂ + M)))
    (prod_range_linear_div_isBigO_any (u₁ + M) (s - 1 + M)))
  have o_prod : (fun k : ℕ ↦ ∏ j ∈ Finset.range k, (B (M + j) * (w (M + j + 1) / w (M + j))))
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (2 * u₁ - u₂ - l₁ - l₂ + 1)) :=
    o_all.congr'
      (Eventually.of_forall fun k ↦ by
        simp_rw [hstep_eq, Finset.prod_neg, Finset.card_range, Finset.prod_mul_distrib])
      (Eventually.of_forall fun k ↦ by dsimp only [s]; congr 1; ring)
  exact isBigO_rpow_of_shift M
    ((o_prod.const_mul_left ((∏ i ∈ Finset.range M, B i) * w M)).congr'
      (Eventually.of_forall fun k ↦ (prod_mul_shift_eq hw_ne k).symm) EventuallyEq.rfl)

private theorem gammaKernelSum_tendsto_rem2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hexp : 2 * u₁ + 1 < l₁ + l₂ + u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j,
          -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (l₁ + l₂ - u₁ - u₂ - 1 + i))) *
        (((l₁ + j) * (l₂ + j) * (l₁ + l₂ - u₂ - 1 + 2 * j) /
            (l₁ + l₂ - u₁ - u₂ - 1 + j)) *
          gammaKernelTerm (u₁ + j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0))
      atTop (𝓝 (gammaKernelSum u₁ u₂ l₁ l₂)) := by
  refine tendsto_kernel_of_step_and_rpow (du₁ := 1) (dl₁ := 1) (dl₂ := 1)
    (p := 2 * u₁ - u₂ - l₁ - l₂ + 1)
    (by omega) (by omega) (by omega) (by omega) (by linarith) hu₂ (fun i ↦ ?_)
    (by simpa using rem2_prod_mul_term_isBigO hu₁ hu₂)
  have hstep := gammaKernelSum_step_rem2
    (u₁ := u₁ + i) (u₂ := u₂) (l₁ := l₁ + i) (l₂ := l₂ + i) (by linarith)
    (fun k ↦ ne_zero_of_eq (hu₁ (i + k)) (by push_cast; ring)) hu₂
  push_cast at hstep ⊢
  rw [show u₁ + 1 * ((i : ℝ) + 1) = u₁ + i + 1 by ring,
    show l₁ + 1 * ((i : ℝ) + 1) = l₁ + i + 1 by ring,
    show l₂ + 1 * ((i : ℝ) + 1) = l₂ + i + 1 by ring,
    show u₁ + 1 * (i : ℝ) = u₁ + i by ring,
    show l₁ + 1 * (i : ℝ) = l₁ + i by ring, show l₂ + 1 * (i : ℝ) = l₂ + i by ring,
    show l₁ + 1 + (i : ℝ) = l₁ + i + 1 by ring,
    show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring, hstep,
    show (l₁ + (i : ℝ)) + (l₂ + i) - (u₁ + i) - u₂ - 1 = l₁ + l₂ - u₁ - u₂ - 1 + i by ring,
    show (l₁ + (i : ℝ)) + (l₂ + i) - u₂ - 1 = l₁ + l₂ - u₂ - 1 + 2 * i by ring]
  ring

private theorem gammaKernelSum_hasSum_rem2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hexp : 2 * u₁ + 2 < l₁ + l₂ + u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (l₁ + l₂ - u₁ - u₂ - 1 + i))) *
        (((l₁ + j) * (l₂ + j) * (l₁ + l₂ - u₂ - 1 + 2 * j) /
            (l₁ + l₂ - u₁ - u₂ - 1 + j)) *
          gammaKernelTerm (u₁ + j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  have htend := gammaKernelSum_tendsto_rem2 hs (by linarith) hu₁ hu₂
  have hrat_lim : Tendsto
      (fun j : ℕ ↦ (l₁ + l₂ - u₂ - 1 + 2 * (j : ℝ)) / (l₁ + l₂ - u₁ - u₂ - 1 + j))
      atTop (𝓝 2) := by
    simpa [add_comm, div_one] using
      tendsto_linear_div_linear 2 (l₁ + l₂ - u₂ - 1) 1 (l₁ + l₂ - u₁ - u₂ - 1) one_ne_zero
  have hrat_O : (fun j : ℕ ↦ (l₁ + l₂ - u₂ - 1 + 2 * (j : ℝ)) / (l₁ + l₂ - u₁ - u₂ - 1 + j))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards [(tendsto_order.mp hrat_lim.abs).2 3 (by norm_num)] with j hj
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    exact hj.le
  have hterm_O : (fun j : ℕ ↦
        (∏ i ∈ Finset.range j, -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (l₁ + l₂ - u₁ - u₂ - 1 + i))) *
        (((l₁ + j) * (l₂ + j) * (l₁ + l₂ - u₂ - 1 + 2 * j) / (l₁ + l₂ - u₁ - u₂ - 1 + j)) *
          gammaKernelTerm (u₁ + j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0)) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ) ^ (2 * u₁ - u₂ - l₁ - l₂ + 1)) := by
    refine ((rem2_prod_mul_term_isBigO hu₁ hu₂).mul hrat_O).congr'
      (Eventually.of_forall fun j ↦ ?_) (Eventually.of_forall fun _ ↦ mul_one _)
    dsimp only
    rw [← mul_gammaKernelTerm_add_l2 (u₁ + j) u₂ (l₁ + j) (l₂ + j) 0,
      ← mul_gammaKernelTerm_add_l1 (u₁ + j) u₂ (l₁ + j) (l₂ + j + 1) 0,
      show l₁ + (j : ℝ) + 1 = l₁ + 1 + j by ring, show l₂ + (j : ℝ) + 1 = l₂ + 1 + j by ring]
    simp only [Nat.cast_zero, add_zero]; ring
  have hrpow_sum : Summable (fun j : ℕ ↦ (j : ℝ) ^ (2 * u₁ - u₂ - l₁ - l₂ + 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  obtain ⟨C, hC⟩ := hterm_O.bound
  have hsum : Summable (fun j : ℕ ↦
      (∏ i ∈ Finset.range j, -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (l₁ + l₂ - u₁ - u₂ - 1 + i))) *
      (((l₁ + j) * (l₂ + j) * (l₁ + l₂ - u₂ - 1 + 2 * j) / (l₁ + l₂ - u₁ - u₂ - 1 + j)) *
        gammaKernelTerm (u₁ + j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0)) := by
    refine Summable.of_norm_bounded_eventually_nat (hrpow_sum.mul_left C) ?_
    filter_upwards [hC, eventually_ge_atTop 1] with j hj _
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) _)] using hj
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend ▸ hsum.hasSum

private theorem wzG5_rem2_rat_eq (r u₁ u₂ l₁ l₂ s Pk T₁ : ℝ)
    (hs_def : s = l₁ + l₂ - u₁ - u₂) (hr0 : r ≠ 0) (hs1 : s - 1 ≠ 0) (hs0 : s ≠ 0)
    (hdaf : l₁ - u₁ ≠ 0) (hcaf : l₂ - u₁ ≠ 0) :
    -(r ^ 2 * (-((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂))) * (Pk * (l₁ * l₂ * T₁))) /
        (r ^ 2 * (s - 1) * s) +
      (-(-(l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂)) / (r ^ 2 * (s - 1) * s)) *
        (-(l₁ * l₂ * (r ^ 2 * Pk * T₁)) / (-(l₁ - u₁) * (l₂ - u₁))) =
      Pk * ((l₁ * l₂ * (l₁ + l₂ - u₂ - 1) / (s - 1)) * T₁) := by
  have p1 : -(r ^ 2 * (-((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂))) * (Pk * (l₁ * l₂ * T₁))) /
      (r ^ 2 * (s - 1) * s) =
      Pk * (l₁ * l₂ * ((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂)) / ((s - 1) * s)) * T₁ := by
    field_simp [hr0, hs1, hs0]
  have p2 : (-(-(l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂)) / (r ^ 2 * (s - 1) * s)) *
      (-(l₁ * l₂ * (r ^ 2 * Pk * T₁)) / (-(l₁ - u₁) * (l₂ - u₁))) =
      Pk * (l₁ * l₂ * (l₁ - u₂) * (l₂ - u₂) / ((s - 1) * s)) * T₁ := by
    field_simp [hr0, hs1, hs0, hdaf, hcaf]
  rw [p1, p2]
  field_simp [hs1, hs0]
  subst hs_def; ring

private theorem rem2_term_eq_kernel {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + d - a - b - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hdaf : n + d - a - f ≠ 0) (hcaf : n + c - a - f ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
        wzG6 (rem2P1 b c d e f) (rem2P2 b c d e f) (rem2P3 b c d e f) (rem2P4 c d f)
          (n + i) (a + i)) *
      wzG5 (rem2P1 b c d e f) (rem2P2 b c d e f)
        (fun r α ↦ rem2R b c d e f r 0 α * rem2Input b c d e f r 0 α)
        (rem2P4 c d f)
        (fun r α ↦ rem2Rcal c d r 0 α * rem2Input b c d e f r 0 α)
        (n + j) (a + j) =
      (Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
        ((∏ i ∈ Finset.range j,
          -((n + d - (b + e) + i) * (n + c - (b + e) + i) /
            ((n + d) + (n + c) - (a + f) - (b + e) - 1 + i))) *
        (((n + d + j) * (n + c + j) * ((n + d) + (n + c) - (b + e) - 1 + 2 * j) /
            ((n + d) + (n + c) - (a + f) - (b + e) - 1 + j)) *
          gammaKernelTerm (a + f + j) (b + e) (n + d + 1 + j) (n + c + 1 + j) 0)) := by
  let P : ℕ → ℝ := fun i ↦
    Real.Gamma (n + i) * Real.Gamma (n + i) / (Real.Gamma (a + i) * Real.Gamma b)
  let B_ker : ℕ → ℝ := fun i ↦
    -((n + d - (b + e) + i) * (n + c - (b + e) + i) /
      ((n + d) + (n + c) - (a + f) - (b + e) - 1 + i))
  let A_ker : ℕ → ℝ := fun k ↦
    ((n + d + k) * (n + c + k) * ((n + d) + (n + c) - (b + e) - 1 + 2 * k) /
        ((n + d) + (n + c) - (a + f) - (b + e) - 1 + k)) *
      gammaKernelTerm (a + f + k) (b + e) (n + d + 1 + k) (n + c + 1 + k) 0
  have hP_ne : ∀ i : ℕ, P i ≠ 0 := fun i ↦ div_ne_zero
    (mul_ne_zero (gamma_ne_zero_of_eq (n + i) hn i rfl) (gamma_ne_zero_of_eq (n + i) hn i rfl))
    (mul_ne_zero (gamma_ne_zero_of_eq (a + i) ha i rfl) (gamma_ne_zero_of_add hb))
  have hP0 : P 0 = Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b) := by
    dsimp [P]; simp
  have hP_step : ∀ i : ℕ, P i / P (i + 1) = (a + i) / (n + i) ^ 2 := fun i ↦ by
    have ha0 := ha i; have hn0 := hn i
    have hsucc : P (i + 1) = ((n + i) ^ 2 / (a + i)) * P i := by
      dsimp only [P]; push_cast
      rw [show n + ((i : ℝ) + 1) = (n + i) + 1 by ring, Real.Gamma_add_one hn0,
        show a + ((i : ℝ) + 1) = (a + i) + 1 by ring, Real.Gamma_add_one ha0]
      field_simp [ha0, gamma_ne_zero_of_eq (a + i) ha i rfl, gamma_ne_zero_of_add hb]
    rw [div_eq_iff (hP_ne (i + 1)), hsucc]; field_simp [ha0, hn0]
  have hB : ∀ i : ℕ,
      wzG6 (rem2P1 b c d e f) (rem2P2 b c d e f) (rem2P3 b c d e f) (rem2P4 c d f)
        (n + i) (a + i) = (P i / P (i + 1)) * B_ker i := fun i ↦ by
    let s_i := (n + d) + (n + c) - (a + f) - (b + e) + (i : ℝ)
    have hs_i0 : s_i ≠ 0 := by dsimp [s_i]; linarith
    have hs_i1 : s_i - 1 ≠ 0 := by dsimp [s_i]; linarith
    rw [hP_step i, wzG6_def, wzG2_def, wzG4_def,
      rem2P1_def, rem2P2_def, rem2P3_def, rem2P4_def]; dsimp only [B_ker]
    rw [show 2 * (n + (i : ℝ)) + c + d - (a + i) - b - e - f = s_i by dsimp [s_i]; ring,
      show 2 - (2 * (n + (i : ℝ) + 1) + c + d - (a + i) - b - e - f) = -s_i by dsimp [s_i]; ring,
      show n + (i : ℝ) + 1 + d - (a + i) - f - 1 = n + d - a - f by ring,
      show n + (i : ℝ) + 1 + c - (a + i) - f - 1 = n + c - a - f by ring,
      show n + (i : ℝ) + d - (a + i) - f = n + d - a - f by ring,
      show n + (i : ℝ) + c - (a + i) - f = n + c - a - f by ring,
      show (n + d) + (n + c) - (a + f) - (b + e) - 1 + (i : ℝ) = s_i - 1 by dsimp [s_i]; ring]
    field_simp [hn i, hs_i0, hs_i1, hdaf, hcaf]; ring
  have hA : ∀ k : ℕ,
      wzG5 (rem2P1 b c d e f) (rem2P2 b c d e f)
        (fun r α ↦ rem2R b c d e f r 0 α * rem2Input b c d e f r 0 α)
        (rem2P4 c d f)
        (fun r α ↦ rem2Rcal c d r 0 α * rem2Input b c d e f r 0 α)
        (n + k) (a + k) = P k * A_ker k := fun k ↦ by
    let r := n + (k : ℝ); let α := a + (k : ℝ)
    let u₁ := α + f; let u₂ := b + e; let l₁ := r + d; let l₂ := r + c
    let s := l₁ + l₂ - u₁ - u₂
    let T₁ := gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0
    have hr_add : ∀ m : ℕ, r + m ≠ 0 := fun m ↦
      ne_zero_of_eq (hn (k + m)) (by dsimp only [r]; push_cast; ring)
    have hα_add : ∀ m : ℕ, α + m ≠ 0 := fun m ↦
      ne_zero_of_eq (ha (k + m)) (by dsimp only [α]; push_cast; ring)
    have hF00 : rem2Input b c d e f r 0 α = P k * (l₁ * l₂ * T₁) := by
      rw [rem2Input_base_eq α b c d e f r 0 hα_add hb hr_add]
      dsimp only [P, T₁, u₁, u₂, l₁, l₂, r, α]; simp only [Nat.cast_zero, add_zero]; ring
    have hF10 : rem2Input b c d e f (r + 1) 0 α = r ^ 2 * P k * T₁ := by
      rw [rem2Input_n_succ_eq α b c d e f r 0 hα_add hb hr_add]
      dsimp only [P, T₁, u₁, u₂, l₁, l₂, r, α]; ring
    have hA_eq : A_ker k = (l₁ * l₂ * (l₁ + l₂ - u₂ - 1) / (s - 1)) * T₁ := by
      have hT_eq : gammaKernelTerm (a + f + k) (b + e) (n + d + 1 + k) (n + c + 1 + k) 0 = T₁ := by
        dsimp only [T₁, u₁, u₂, l₁, l₂, r, α]
        rw [show a + (k : ℝ) + f = a + f + k by ring,
          show n + (k : ℝ) + d + 1 = n + d + 1 + k by ring,
          show n + (k : ℝ) + c + 1 = n + c + 1 + k by ring]
      dsimp only [A_ker]
      rw [hT_eq]
      exact congrArg (· * T₁) (congrArg₂ (· / ·)
        (by dsimp only [u₂, l₁, l₂, r]; ring)
        (by dsimp only [s, u₁, u₂, l₁, l₂, r, α]; ring))
    change wzG5 _ _ _ _ _ r α = P k * A_ker k
    simp only [wzG5_def, wzG1_def, wzG2_def, wzG3_def]
    rw [hF00, hF10, hA_eq,
      show rem2R b c d e f r 0 α = r ^ 2 * (-((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂))) by
        rw [rem2R_def]; dsimp only [u₁, u₂, l₁, l₂, s]; simp only [Nat.cast_zero]; ring,
      show rem2P1 b c d e f r α = -(l₁ - u₁) * (l₁ - u₂) * (l₂ - u₁) * (l₂ - u₂) by
        rw [rem2P1_def]; dsimp only [u₁, u₂, l₁, l₂]; ring,
      show rem2P2 b c d e f r α = r ^ 2 * (s - 1) * s by
        rw [rem2P2_def]; dsimp only [u₁, u₂, l₁, l₂, s]; ring,
      show rem2Rcal c d (r + 1) 0 α = l₁ * l₂ by
        rw [rem2Rcal_def]; dsimp only [l₁, l₂]; simp only [Nat.cast_zero]; ring,
      show rem2P4 c d f (r + 1) α = -(l₁ - u₁) * (l₂ - u₁) by
        rw [rem2P4_def]; dsimp only [l₁, l₂, u₁]; ring]
    exact wzG5_rem2_rat_eq r u₁ u₂ l₁ l₂ s (P k) T₁ rfl (hn k)
      (by dsimp [s, l₁, l₂, u₁, u₂, r, α]; linarith)
      (by dsimp [s, l₁, l₂, u₁, u₂, r, α]; linarith)
      (ne_zero_of_eq hdaf (by dsimp [l₁, u₁, r, α]; ring))
      (ne_zero_of_eq hcaf (by dsimp [l₂, u₁, r, α]; ring))
  rw [← hP0]
  exact scale_traj_term_eq hP_ne hB hA j

/-- Iterated WZ partial-sum acceleration of `rem2Input` along `(n + i, a + i)`, converging at
Bauer–Ramanujan rate `-1` whenever `2 * (a + f) + 1 < 2 * n + c + d + b + e`. -/
theorem rem2_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + d - a - b - e - f)
    (hexp : 2 * (a + f) + 1 < 2 * n + c + d + b + e)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : ∀ m : ℕ, a + f + m ≠ 0) (hbe : ∀ m : ℕ, b + e + m ≠ 0)
    (hdaf : n + d - a - f ≠ 0) (hcaf : n + c - a - f ≠ 0) :
    Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j,
          wzG6 (rem2P1 b c d e f) (rem2P2 b c d e f) (rem2P3 b c d e f) (rem2P4 c d f)
            (n + i) (a + i)) *
          wzG5 (rem2P1 b c d e f) (rem2P2 b c d e f)
            (fun r α ↦ rem2R b c d e f r 0 α * rem2Input b c d e f r 0 α)
            (rem2P4 c d f)
            (fun r α ↦ rem2Rcal c d r 0 α * rem2Input b c d e f r 0 α)
            (n + j) (a + j))
      atTop (𝓝 (inputSum (rem2Input b c d e f) n a)) := by
  have hf₀ : inputSum (rem2Input b c d e f) n a =
      (Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
        gammaKernelSum (a + f) (b + e) (n + d) (n + c) := by
    rw [inputSum_def]; simp_rw [rem2Input_def]
    exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e d c
      (ne_neg_nat_of_add ha) (ne_neg_nat_of_add hb)
      (ne_neg_nat_of_add hn) (ne_neg_nat_of_add hn)
  have hker := (gammaKernelSum_tendsto_rem2
    (u₁ := a + f) (u₂ := b + e) (l₁ := n + d) (l₂ := n + c)
    (by linarith) (by linarith) haf hbe).const_mul
    (Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b))
  rw [hf₀]
  refine hker.congr fun m ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (rem2_term_eq_kernel hs ha hb hn hdaf hcaf j).symm

private theorem rearrange_rem2_poch (sgn p1 p2 p3 q1 q2 q3 G₀ rf : ℝ) :
    (sgn * (p2 * p3 / q1)) * (rf * (G₀ * (p1 / (q2 * q3)))) =
      G₀ * (sgn * (p1 * p2 * p3 / (q1 * q2 * q3)) * rf) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

private theorem rem2_kernel_term_eq_pochhammer {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hl₁ : ∀ k : ℕ, l₁ + 1 + k ≠ 0)
    (hl₂ : ∀ k : ℕ, l₂ + 1 + k ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
        -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (l₁ + l₂ - u₁ - u₂ - 1 + i))) *
      (((l₁ + j) * (l₂ + j) * (l₁ + l₂ - u₂ - 1 + 2 * j) /
          (l₁ + l₂ - u₁ - u₂ - 1 + j)) *
        gammaKernelTerm (u₁ + j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0) =
      gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 *
        ((-1 : ℝ) ^ j *
          (pochhammer u₁ j * pochhammer (l₁ - u₂) j * pochhammer (l₂ - u₂) j /
            (pochhammer (l₁ + l₂ - u₁ - u₂ - 1) j *
              pochhammer (l₁ + 1) j * pochhammer (l₂ + 1) j)) *
          ((l₁ + j) * (l₂ + j) * (l₁ + l₂ - u₂ - 1 + 2 * j) /
            (l₁ + l₂ - u₁ - u₂ - 1 + j))) := by
  have hB : (∏ i ∈ Finset.range j,
      -((l₁ - u₂ + i) * (l₂ - u₂ + i) / (l₁ + l₂ - u₁ - u₂ - 1 + i))) =
      (-1 : ℝ) ^ j *
        (pochhammer (l₁ - u₂) j * pochhammer (l₂ - u₂) j /
          pochhammer (l₁ + l₂ - u₁ - u₂ - 1) j) := by
    simp_rw [Finset.prod_neg, Finset.card_range, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, prod_linear_one]
  have hK : gammaKernelTerm (u₁ + j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0 =
      gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) 0 *
        (pochhammer u₁ j / (pochhammer (l₁ + 1) j * pochhammer (l₂ + 1) j)) := by
    rw [gammaKernelTerm_def, gammaKernelTerm_def]; simp only [Nat.cast_zero, add_zero]
    rw [Gamma_add_nat_eq_mul_pochhammer hu₁ j, inv_Gamma_add_nat_eq hl₁ j,
      inv_Gamma_add_nat_eq hl₂ j]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hB, hK, rearrange_rem2_poch]

private theorem rem2_pochhammer_summand_eq {a b c d e f n K : ℝ} {targetTerm : ℕ → ℝ}
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + d + 1 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer (n + d - b - e) j *
          pochhammer (n + c - b - e) j /
          (pochhammer (2 * n + c + d - a - b - e - f - 1) j *
            pochhammer (n + d + 1) j * pochhammer (n + c + 1) j)) *
        ((n + d + j) * (n + c + j) * (2 * n + c + d - b - e - 1 + 2 * j) /
          (2 * n + c + d - a - b - e - f - 1 + j)))) (j : ℕ) :
    (K / gammaKernelTerm (a + f) (b + e) (n + d + 1) (n + c + 1) 0) *
        ((∏ i ∈ Finset.range j,
          -((n + d - (b + e) + i) * (n + c - (b + e) + i) /
            ((n + d) + (n + c) - (a + f) - (b + e) - 1 + i))) *
        (((n + d + j) * (n + c + j) * ((n + d) + (n + c) - (b + e) - 1 + 2 * j) /
            ((n + d) + (n + c) - (a + f) - (b + e) - 1 + j)) *
          gammaKernelTerm (a + f + j) (b + e) (n + d + 1 + j) (n + c + 1 + j) 0)) =
      targetTerm j := by
  have hG₀ := gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂
  rw [rem2_kernel_term_eq_pochhammer hu₁ hl₁ hl₂ j, hterm j, div_mul_mul_cancel_of_ne_zero hG₀,
    show (n + d) + (n + c) - (a + f) - (b + e) = 2 * n + c + d - a - b - e - f by ring,
    show (n + d) + (n + c) - (b + e) = 2 * n + c + d - b - e by ring,
    show n + d - (b + e) = n + d - b - e by ring,
    show n + c - (b + e) = n + c - b - e by ring]

/-- Explicit Pochhammer partial-sum evaluation for the unmixed-denominator `rem2Input` kernel,
supporting conditionally convergent Bauer–Ramanujan series. -/
theorem rem2_tendsto_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - a - b - e - f)
    (hexp : 2 * (a + f) + 1 < 2 * n + c + d + b + e)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + d + 1 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (a + f) (b + e) (n + d) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + d + 1) * Real.Gamma (n + c + 1) /
        (Real.Gamma (a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer (n + d - b - e) j *
          pochhammer (n + c - b - e) j /
          (pochhammer (2 * n + c + d - a - b - e - f - 1) j *
            pochhammer (n + d + 1) j * pochhammer (n + c + 1) j)) *
        ((n + d + j) * (n + c + j) * (2 * n + c + d - b - e - 1 + 2 * j) /
          (2 * n + c + d - a - b - e - f - 1 + j)))) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, targetTerm j) atTop (𝓝 targetVal) := by
  have hker := (gammaKernelSum_tendsto_rem2
    (u₁ := a + f) (u₂ := b + e) (l₁ := n + d) (l₂ := n + c)
    (by linarith) (by linarith) hu₁ hu₂).const_mul
    (K / gammaKernelTerm (a + f) (b + e) (n + d + 1) (n + c + 1) 0)
  rw [← scale_gammaKernelSum_eq hu₁ hu₂ hl₁ hl₂ hbase hval]
  refine hker.congr fun m ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ rem2_pochhammer_summand_eq hu₁ hu₂ hl₁ hl₂ hterm j

/-- Absolutely summable `HasSum` companion to `rem2_tendsto_of_term_eq` when
`2 * (a + f) + 2 < 2 * n + c + d + b + e`. -/
theorem rem2_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - a - b - e - f)
    (hexp : 2 * (a + f) + 2 < 2 * n + c + d + b + e)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + d + 1 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (a + f) (b + e) (n + d) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + d + 1) * Real.Gamma (n + c + 1) /
        (Real.Gamma (a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer (n + d - b - e) j *
          pochhammer (n + c - b - e) j /
          (pochhammer (2 * n + c + d - a - b - e - f - 1) j *
            pochhammer (n + d + 1) j * pochhammer (n + c + 1) j)) *
        ((n + d + j) * (n + c + j) * (2 * n + c + d - b - e - 1 + 2 * j) /
          (2 * n + c + d - a - b - e - f - 1 + j)))) :
    HasSum targetTerm targetVal := by
  have hker := (gammaKernelSum_hasSum_rem2
    (u₁ := a + f) (u₂ := b + e) (l₁ := n + d) (l₂ := n + c)
    (by linarith) (by linarith) hu₁ hu₂).mul_left
    (K / gammaKernelTerm (a + f) (b + e) (n + d + 1) (n + c + 1) 0)
  rw [← scale_gammaKernelSum_eq hu₁ hu₂ hl₁ hl₂ hbase hval]
  exact hker.congr_fun fun j ↦ (rem2_pochhammer_summand_eq hu₁ hu₂ hl₁ hl₂ hterm j).symm

end Papers.arxiv_2505_14392

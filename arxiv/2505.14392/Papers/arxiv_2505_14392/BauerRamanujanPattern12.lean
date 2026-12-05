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
# Pattern-`(1, 2)` Bauer–Ramanujan Hypergeometric Acceleration

This module proves under standard Lean axioms the alternating Bauer–Ramanujan-rate (`z = -1`)
iterated Wilf–Zeilberger series acceleration of iteration pattern `(1, 2)` on `thm1Input` from
Section 4.1 of John M. Campbell, *An iterative approach toward hypergeometric accelerations*
(`arXiv:2505.14392v1`), doubling the secondary `a`-shift recursion along `(n + i, a + 2i)`.

## Main declarations

* `Papers.arxiv_2505_14392.thm1Pattern12Poly`: numerator polynomial in `j` of the pattern-`(1, 2)`
  acceleration.
* `Papers.arxiv_2505_14392.thm1_pattern12_acceleration`: iterated WZ partial-sum convergence of
  `thm1Input` along `(n + i, a + 2i)` for `0 < b + e`.
* `Papers.arxiv_2505_14392.thm1_pattern12_tendsto_of_term_eq`: explicit Pochhammer partial-sum
  specialization supporting Example 33.

## Source correspondence

* Section 4.1, Pattern `(1, 2)` (`IterativeV227.tex`, lines 1500–1535):
  `thm1Pattern12Poly`, `thm1_pattern12_acceleration`, `thm1_pattern12_tendsto_of_term_eq`.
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

/-! ### Iteration pattern `(1, 2)` on `thm1Input` -/

/-- Numerator polynomial in `j` of the pattern-`(1, 2)` iterated WZ acceleration along
`(u₁ + 2j, u₂, l₁ + 3j, l₂ + j)`. -/
def thm1Pattern12Poly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  let u₁' := u₁ + 2 * j
  let l₁' := l₁ + 3 * j
  let l₂' := l₂ + j
  (l₁' + 2) * l₂' *
    ((l₁' + 1) * (u₁' + 1 - l₂') *
        (l₁' * (l₁' + l₂' - u₂ - 1) * (l₁' + l₂' - u₁' - u₂) -
          (l₁' - u₂) * (l₂' - u₂) * u₁') +
      (l₁' - u₁') * (l₁' - u₂) * (l₂' - u₂) * (l₁' + 1 - u₂) * u₁')

/-- Unfolding identity for `thm1Pattern12Poly`. -/
theorem thm1Pattern12Poly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    thm1Pattern12Poly u₁ u₂ l₁ l₂ j =
      (l₁ + 3 * j + 2) * (l₂ + j) *
        ((l₁ + 3 * j + 1) * (u₁ + 2 * j + 1 - (l₂ + j)) *
            ((l₁ + 3 * j) * (l₁ + 3 * j + (l₂ + j) - u₂ - 1) *
                (l₁ + 3 * j + (l₂ + j) - (u₁ + 2 * j) - u₂) -
              (l₁ + 3 * j - u₂) * (l₂ + j - u₂) * (u₁ + 2 * j)) +
          (l₁ + 3 * j - (u₁ + 2 * j)) * (l₁ + 3 * j - u₂) * (l₂ + j - u₂) *
            (l₁ + 3 * j + 1 - u₂) * (u₁ + 2 * j)) := by rfl

private theorem thm1Pattern12Poly_zero_shift (u₁ u₂ l₁ l₂ : ℝ) (k : ℕ) :
    thm1Pattern12Poly (u₁ + 2 * k) u₂ (l₁ + 3 * k) (l₂ + k) 0 =
      thm1Pattern12Poly u₁ u₂ l₁ l₂ k := by
  simp only [thm1Pattern12Poly_def, Nat.cast_zero, mul_zero, add_zero]

private theorem linear_div_one_shift (α β : ℝ) (M j : ℕ) :
    (α + ((M + j : ℕ) : ℝ)) / (β + ((M + j : ℕ) : ℝ)) = (α + M + j) / (β + M + j) := by
  push_cast; simp only [add_assoc]

private theorem gammaKernelSum_step_u1_l1 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) (hd : u₁ - l₂ + 1 ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      -((l₂ - 1) / (u₁ - l₂ + 1)) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 +
        ((l₁ - u₂) / (u₁ - l₂ + 1)) * gammaKernelSum (u₁ + 1) u₂ (l₁ + 1) l₂ := by
  let G : ℕ → ℝ := fun k ↦ (l₂ + k - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ k
  have hdiff : ∀ k : ℕ,
      (u₁ - l₂ + 1) * gammaKernelTerm u₁ u₂ l₁ l₂ k +
          (-(l₁ - u₂)) * gammaKernelTerm (u₁ + 1) u₂ (l₁ + 1) l₂ k =
        G (k + 1) - G k := fun k ↦ by
    have hGk1 : G (k + 1) = (u₁ + k) * (u₂ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ k := by
      dsimp [G]
      rw [Nat.cast_succ, show l₂ + (k + 1 : ℝ) - 1 = l₂ + k by ring,
        gammaKernelTerm_succ (hu₁ k) (hu₂ k),
        ← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + 1) l₂ k]
      ring
    have h0 := (mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ l₂ k).symm
    have hGk : G k = (l₂ + k - 1) * (l₁ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) l₂ k := by
      dsimp [G]; rw [h0]; ring
    rw [hGk1, hGk, h0, gammaKernelTerm_add_u1 (hu₁ k)]; ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    simpa [G, show ∀ k : ℕ, l₂ + (k : ℝ) - 1 = 1 * k + (l₂ - 1) from fun _ ↦ by ring] using
      tendsto_linear_mul_gammaKernelTerm hs (l₂ - 1) 1
  have htel := wz_tsum_telescope (summable_gammaKernelTerm hs)
    (summable_gammaKernelTerm (u₁ := u₁ + 1) (u₂ := u₂) (l₁ := l₁ + 1) (l₂ := l₂) (by linarith))
    hdiff hlim
  have hG0 : G 0 = (l₂ - 1) * gammaKernelTerm u₁ u₂ l₁ l₂ 0 := by
    dsimp [G]; simp only [Nat.cast_zero, add_zero]
  rw [hG0, ← gammaKernelSum_def, ← gammaKernelSum_def] at htel
  field_simp [hd]; linarith

private theorem gammaKernelSum_step_pattern12 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) (hd : u₁ + 1 - l₂ ≠ 0) :
    gammaKernelSum u₁ u₂ l₁ l₂ =
      (thm1Pattern12Poly u₁ u₂ l₁ l₂ 0 /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (u₁ + 1 - l₂))) *
          gammaKernelTerm u₁ u₂ (l₁ + 3) (l₂ + 1) 0 -
        ((l₁ - u₂) * (l₂ - u₂) * (l₁ - u₁) * (l₁ + 1 - u₂) * (l₁ + 2 - u₂) /
          ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (u₁ + 1 - l₂))) *
          gammaKernelSum (u₁ + 2) u₂ (l₁ + 3) (l₂ + 1) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hs1 : s - 1 ≠ 0 := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by dsimp [s]; linarith
  have hu₁' : ∀ k : ℕ, u₁ + 1 + k ≠ 0 := fun k ↦
    ne_zero_of_eq (hu₁ (k + 1)) (by push_cast; ring)
  have h1 := gammaKernelSum_step_thm1 hs hu₁ hu₂
  have h2 := gammaKernelSum_step_u1_l1 (u₁ := u₁ + 1) (u₂ := u₂) (l₁ := l₁ + 2) (l₂ := l₂ + 1)
    (by linarith) hu₁' hu₂ (ne_zero_of_eq hd (by ring))
  have h00 : gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 =
      (l₁ + 2) * gammaKernelTerm u₁ u₂ (l₁ + 3) (l₂ + 1) 0 := by
    rw [← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 2) (l₂ + 1) 0, show l₁ + 2 + 1 = l₁ + 3 by ring]
    simp only [Nat.cast_zero, add_zero]
  have h01 : gammaKernelTerm (u₁ + 1) u₂ (l₁ + 2) (l₂ + 1) 0 =
      u₁ * (l₁ + 2) * gammaKernelTerm u₁ u₂ (l₁ + 3) (l₂ + 1) 0 := by
    rw [gammaKernelTerm_add_u1 (hu₁ 0), h00]; simp only [Nat.cast_zero, add_zero]; ring
  rw [h1, h2, h00, h01, thm1Pattern12Poly_def]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  rw [show (u₁ + 1) - (l₂ + 1) + 1 = u₁ + 1 - l₂ by ring,
    show l₂ + 1 - 1 = l₂ by ring, show u₁ + 1 + 1 = u₁ + 2 by ring,
    show l₁ + 2 + 1 = l₁ + 3 by ring]
  change _ = _ / ((s - 1) * s * (u₁ + 1 - l₂)) * _ - _ / ((s - 1) * s * (u₁ + 1 - l₂)) * _
  field_simp [hs1, hs0, hd]; ring

private theorem pattern12_prod_mul_term_isBigO {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    (fun m : ℕ ↦
      (∏ i ∈ Finset.range m,
        -((l₁ - u₂ + 3 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) *
            (l₁ + 1 - u₂ + 3 * i) * (l₁ + 2 - u₂ + 3 * i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i) *
            (u₁ + 1 - l₂ + i)))) *
        gammaKernelTerm (u₁ + 2 * m) u₂ (l₁ + 3 * m) (l₂ + m) 0) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-u₂)) := by
  let s := l₁ + l₂ - u₁ - u₂
  let B : ℕ → ℝ := fun i ↦
    -((l₁ - u₂ + 3 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) *
        (l₁ + 1 - u₂ + 3 * i) * (l₁ + 2 - u₂ + 3 * i) /
      ((s - 1 + 2 * i) * (s + 2 * i) * (u₁ + 1 - l₂ + i)))
  let w : ℕ → ℝ := fun i ↦ gammaKernelTerm (u₁ + 2 * i) u₂ (l₁ + 3 * i) (l₂ + i) 0
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 - l₁) (1 - l₂))
  have hl1_pos : ∀ j : ℕ, 0 < l₁ + 3 * ((M + j : ℕ) : ℝ) := fun j ↦ by
    have h1 : 1 - l₁ < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have h2 : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M j
    linarith
  have hl2_pos : ∀ j : ℕ, 0 < l₂ + ((M + j : ℕ) : ℝ) := fun j ↦ by
    have h1 : 1 - l₂ < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have h2 : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M j
    linarith
  have hw_ne : ∀ j : ℕ, w (M + j) ≠ 0 := fun j ↦
    gammaKernelTerm_zero_ne_zero
      (fun m ↦ ne_zero_of_eq (hu₁ (2 * (M + j) + m)) (by push_cast; ring)) hu₂
      (fun m ↦ by linarith [hl1_pos j, Nat.cast_nonneg (α := ℝ) m])
      (fun m ↦ by linarith [hl2_pos j, Nat.cast_nonneg (α := ℝ) m])
  have hstep_eq : ∀ j : ℕ,
      B (M + j) * (w (M + j + 1) / w (M + j)) =
        -((((l₁ - u₂) / 3 + M + j) / (l₁ / 3 + M + j)) *
          (((l₁ + 1 - u₂) / 3 + M + j) / ((l₁ + 1) / 3 + M + j)) *
          (((l₁ + 2 - u₂) / 3 + M + j) / ((l₁ + 2) / 3 + M + j)) *
          ((l₁ - u₁ + M + j) / (u₁ + 1 - l₂ + M + j)) *
          ((l₂ - u₂ + M + j) / (l₂ + M + j)) *
          ((u₁ / 2 + M + j) / ((s - 1) / 2 + M + j)) *
          (((u₁ + 1) / 2 + M + j) / (s / 2 + M + j))) := fun j ↦ by
    let i : ℕ := M + j
    have hu_step : w (i + 1) = (u₁ + 2 * i) * (u₁ + 1 + 2 * i) *
        gammaKernelTerm (u₁ + 2 * i) u₂ (l₁ + 3 * i + 3) (l₂ + i + 1) 0 := by
      dsimp only [w]
      rw [Nat.cast_succ, show u₁ + 2 * ((i : ℝ) + 1) = (u₁ + 2 * i + 1) + 1 by ring,
        show l₁ + 3 * ((i : ℝ) + 1) = l₁ + 3 * i + 3 by ring,
        show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
        gammaKernelTerm_add_u1 (ne_zero_of_eq (hu₁ (2 * i + 1)) (by push_cast; ring)),
        gammaKernelTerm_add_u1 (ne_zero_of_eq (hu₁ (2 * i)) (by push_cast; ring))]
      simp only [Nat.cast_zero, add_zero]; ring
    have hl_step : w i = (l₁ + 3 * i) * (l₁ + 1 + 3 * i) * (l₁ + 2 + 3 * i) * (l₂ + i) *
        gammaKernelTerm (u₁ + 2 * i) u₂ (l₁ + 3 * i + 3) (l₂ + i + 1) 0 := by
      dsimp only [w]
      rw [← mul_gammaKernelTerm_add_l2 (u₁ + 2 * i) u₂ (l₁ + 3 * i) (l₂ + i) 0,
        ← mul_gammaKernelTerm_add_l1 (u₁ + 2 * i) u₂ (l₁ + 3 * i) (l₂ + i + 1) 0,
        ← mul_gammaKernelTerm_add_l1 (u₁ + 2 * i) u₂ (l₁ + 3 * i + 1) (l₂ + i + 1) 0,
        ← mul_gammaKernelTerm_add_l1 (u₁ + 2 * i) u₂ (l₁ + 3 * i + 1 + 1) (l₂ + i + 1) 0,
        show l₁ + 3 * (i : ℝ) + 1 + 1 + 1 = l₁ + 3 * i + 3 by ring]
      simp only [Nat.cast_zero, add_zero]; ring
    have d1 : l₁ + 3 * (i : ℝ) ≠ 0 := (hl1_pos j).ne'
    have d2 : l₁ + 1 + 3 * (i : ℝ) ≠ 0 := by linarith [hl1_pos j]
    have d3 : l₁ + 2 + 3 * (i : ℝ) ≠ 0 := by linarith [hl1_pos j]
    have hD := mul_ne_zero (mul_ne_zero (mul_ne_zero d1 d2) d3) (hl2_pos j).ne'
    have hdiv : w (i + 1) / w i = ((u₁ + 2 * i) * (u₁ + 1 + 2 * i)) /
        ((l₁ + 3 * i) * (l₁ + 1 + 3 * i) * (l₁ + 2 + 3 * i) * (l₂ + i)) := by
      rw [div_eq_iff (hw_ne j), hu_step, hl_step]
      linear_combination
        gammaKernelTerm (u₁ + 2 * i) u₂ (l₁ + 3 * i + 3) (l₂ + i + 1) 0 *
          (div_mul_cancel₀ ((u₁ + 2 * (i : ℝ)) * (u₁ + 1 + 2 * i)) hD).symm
    change B i * (w (i + 1) / w i) = _
    rw [hdiv]; dsimp only [B, i]
    calc -((l₁ - u₂ + 3 * ((M + j : ℕ) : ℝ)) * (l₂ - u₂ + (M + j : ℕ)) *
            (l₁ - u₁ + (M + j : ℕ)) * (l₁ + 1 - u₂ + 3 * (M + j : ℕ)) *
            (l₁ + 2 - u₂ + 3 * (M + j : ℕ)) /
            ((s - 1 + 2 * (M + j : ℕ)) * (s + 2 * (M + j : ℕ)) *
              (u₁ + 1 - l₂ + (M + j : ℕ)))) *
            (((u₁ + 2 * (M + j : ℕ)) * (u₁ + 1 + 2 * (M + j : ℕ))) /
              ((l₁ + 3 * (M + j : ℕ)) * (l₁ + 1 + 3 * (M + j : ℕ)) *
                (l₁ + 2 + 3 * (M + j : ℕ)) * (l₂ + (M + j : ℕ))))
        = -(((l₁ - u₂ + 3 * (M + j : ℕ)) / (l₁ + 3 * (M + j : ℕ))) *
            ((l₁ + 1 - u₂ + 3 * (M + j : ℕ)) / (l₁ + 1 + 3 * (M + j : ℕ))) *
            ((l₁ + 2 - u₂ + 3 * (M + j : ℕ)) / (l₁ + 2 + 3 * (M + j : ℕ))) *
            ((l₁ - u₁ + (M + j : ℕ)) / (u₁ + 1 - l₂ + (M + j : ℕ))) *
            ((l₂ - u₂ + (M + j : ℕ)) / (l₂ + (M + j : ℕ))) *
            ((u₁ + 2 * (M + j : ℕ)) / (s - 1 + 2 * (M + j : ℕ))) *
            ((u₁ + 1 + 2 * (M + j : ℕ)) / (s + 2 * (M + j : ℕ)))) := by
          simp only [div_eq_mul_inv, mul_inv, neg_mul]; ring
      _ = _ := by
          rw [linear_div_scale_eq (l₁ - u₂) l₁ 3 M j (by norm_num),
            linear_div_scale_eq (l₁ + 1 - u₂) (l₁ + 1) 3 M j (by norm_num),
            linear_div_scale_eq (l₁ + 2 - u₂) (l₁ + 2) 3 M j (by norm_num),
            linear_div_one_shift (l₁ - u₁) (u₁ + 1 - l₂) M j,
            linear_div_one_shift (l₂ - u₂) l₂ M j,
            linear_div_scale_eq u₁ (s - 1) 2 M j (by norm_num),
            linear_div_scale_eq (u₁ + 1) s 2 M j (by norm_num)]
  have o_all := isBigO_neg_one_pow_mul
    (isBigO_rpow_mul (isBigO_rpow_mul (isBigO_rpow_mul (isBigO_rpow_mul (isBigO_rpow_mul
      (isBigO_rpow_mul
        (prod_range_linear_div_isBigO_any ((l₁ - u₂) / 3 + M) (l₁ / 3 + M))
        (prod_range_linear_div_isBigO_any ((l₁ + 1 - u₂) / 3 + M) ((l₁ + 1) / 3 + M)))
      (prod_range_linear_div_isBigO_any ((l₁ + 2 - u₂) / 3 + M) ((l₁ + 2) / 3 + M)))
      (prod_range_linear_div_isBigO_any (l₁ - u₁ + M) (u₁ + 1 - l₂ + M)))
      (prod_range_linear_div_isBigO_any (l₂ - u₂ + M) (l₂ + M)))
      (prod_range_linear_div_isBigO_any (u₁ / 2 + M) ((s - 1) / 2 + M)))
      (prod_range_linear_div_isBigO_any ((u₁ + 1) / 2 + M) (s / 2 + M)))
  have o_prod : (fun k : ℕ ↦ ∏ j ∈ Finset.range k, (B (M + j) * (w (M + j + 1) / w (M + j))))
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-u₂)) :=
    o_all.congr'
      (Eventually.of_forall fun k ↦ by
        simp_rw [hstep_eq, Finset.prod_neg, Finset.card_range, Finset.prod_mul_distrib])
      (Eventually.of_forall fun k ↦ by dsimp only [s]; congr 1; ring)
  exact isBigO_rpow_of_shift M
    ((o_prod.const_mul_left ((∏ i ∈ Finset.range M, B i) * w M)).congr'
      (Eventually.of_forall fun k ↦ (prod_mul_shift_eq hw_ne k).symm) EventuallyEq.rfl)

private theorem gammaKernelSum_tendsto_pattern12 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₂_pos : 0 < u₂) (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hd : ∀ i : ℕ, u₁ + 1 - l₂ + i ≠ 0) :
    Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j,
          -((l₁ - u₂ + 3 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) *
              (l₁ + 1 - u₂ + 3 * i) * (l₁ + 2 - u₂ + 3 * i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i) *
              (u₁ + 1 - l₂ + i)))) *
        ((thm1Pattern12Poly u₁ u₂ l₁ l₂ j /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) *
              (u₁ + 1 - l₂ + j))) *
          gammaKernelTerm (u₁ + 2 * j) u₂ (l₁ + 3 + 3 * j) (l₂ + 1 + j) 0))
      atTop (𝓝 (gammaKernelSum u₁ u₂ l₁ l₂)) := by
  have hu₂ : ∀ k : ℕ, u₂ + k ≠ 0 := fun k ↦ by positivity
  refine tendsto_kernel_of_step_and_rpow (du₁ := 2) (dl₁ := 3) (dl₂ := 1) (p := -u₂)
    (by omega) (by omega) (by omega) (by omega) (by linarith) hu₂ (fun i ↦ ?_)
    (by simpa using pattern12_prod_mul_term_isBigO hu₁ hu₂)
  have hstep := gammaKernelSum_step_pattern12
    (u₁ := u₁ + 2 * i) (u₂ := u₂) (l₁ := l₁ + 3 * i) (l₂ := l₂ + i) (by linarith)
    (fun k ↦ ne_zero_of_eq (hu₁ (2 * i + k)) (by push_cast; ring)) hu₂
    (ne_zero_of_eq (hd i) (by ring))
  push_cast at hstep ⊢
  rw [show u₁ + 2 * ((i : ℝ) + 1) = u₁ + 2 * i + 2 by ring,
    show l₁ + 3 * ((i : ℝ) + 1) = l₁ + 3 * i + 3 by ring,
    show l₂ + 1 * ((i : ℝ) + 1) = l₂ + i + 1 by ring,
    show l₂ + 1 * (i : ℝ) = l₂ + i by ring,
    show l₁ + 3 + 3 * (i : ℝ) = l₁ + 3 * i + 3 by ring,
    show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring, hstep,
    thm1Pattern12Poly_zero_shift u₁ u₂ l₁ l₂ i]
  ring

private theorem wzG6Bar_thm1_rat_eq (f1 f2 f3 f4 f5 α α1 r rα0 rα1 rα2 s1 s0 d0 d1 : ℝ)
    (hd0 : d0 ≠ 0) :
    (-(f1 * d0 * f2 * f3) / (r * rα0 * (s1 * s0))) *
      ((-(-α * f4) / (rα1 * d0)) * (-(-α1 * f5) / (rα2 * d1))) =
      (α * α1 / (r * rα0 * rα1 * rα2)) * (-(f3 * f2 * f1 * f4 * f5 / (s1 * s0 * d1))) := by
  calc (-(f1 * d0 * f2 * f3) / (r * rα0 * (s1 * s0))) *
          ((-(-α * f4) / (rα1 * d0)) * (-(-α1 * f5) / (rα2 * d1)))
      = (d0 / d0) * ((α * α1 / (r * rα0 * rα1 * rα2)) *
          (-(f3 * f2 * f1 * f4 * f5 / (s1 * s0 * d1)))) := by
        simp only [div_eq_mul_inv, mul_inv, neg_mul]; ring
    _ = _ := by rw [div_self hd0, one_mul]

private theorem wzG5Bar_thm1_rat_eq (r α u₁ u₂ l₁ l₂ s Pk T₃ : ℝ)
    (hs_def : s = l₁ + l₂ - u₁ - u₂)
    (hr0 : r ≠ 0) (hα0 : α ≠ 0) (hrα0 : r + α ≠ 0) (hrα1 : r + 1 + α ≠ 0)
    (hrα2 : r + 1 + (α + 1) ≠ 0) (hs1 : s - 1 ≠ 0) (hs0 : s ≠ 0)
    (hcf0 : u₁ - l₂ ≠ 0) (hcf1 : u₁ + 1 - l₂ ≠ 0) :
    -((-r * (r + α) * ((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂))) *
        (Pk * (l₁ * (l₁ + 1) * (l₁ + 2) * l₂ * T₃))) / (r * (r + α) * ((s - 1) * s)) +
      (-((l₁ - u₁) * (u₁ - l₂) * (l₂ - u₂) * (l₁ - u₂)) / (r * (r + α) * ((s - 1) * s))) *
        (-((r + 1 + α) * l₂ * (r * (r + α) * Pk * ((l₁ + 1) * (l₁ + 2) * T₃))) /
            ((r + 1 + α) * (u₁ - l₂)) +
          (-(-α * (l₁ + 1 - u₂)) / ((r + 1 + α) * (u₁ - l₂))) *
            (-((r + 1 + (α + 1)) * l₂ *
                ((r * (r + α) * (r + 1 + α) / α) * Pk * (u₁ * (l₁ + 2) * T₃))) /
              ((r + 1 + (α + 1)) * (u₁ + 1 - l₂)))) =
      Pk * ((thm1Pattern12Poly u₁ u₂ l₁ l₂ 0 / ((s - 1) * s * (u₁ + 1 - l₂))) * T₃) := by
  have p1 : -((-r * (r + α) * ((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂))) *
      (Pk * (l₁ * (l₁ + 1) * (l₁ + 2) * l₂ * T₃))) / (r * (r + α) * ((s - 1) * s)) =
      Pk * (((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂)) * l₁ * (l₁ + 1) * (l₁ + 2) * l₂ /
        ((s - 1) * s)) * T₃ := by field_simp [hr0, hrα0, hs1, hs0]
  have p2 : (-((l₁ - u₁) * (u₁ - l₂) * (l₂ - u₂) * (l₁ - u₂)) / (r * (r + α) * ((s - 1) * s))) *
      (-((r + 1 + α) * l₂ * (r * (r + α) * Pk * ((l₁ + 1) * (l₁ + 2) * T₃))) /
        ((r + 1 + α) * (u₁ - l₂))) =
      Pk * ((l₁ - u₁) * (l₂ - u₂) * (l₁ - u₂) * (l₁ + 1) * (l₁ + 2) * l₂ /
        ((s - 1) * s)) * T₃ := by field_simp [hr0, hrα0, hrα1, hs1, hs0, hcf0]
  have p3 : (-((l₁ - u₁) * (u₁ - l₂) * (l₂ - u₂) * (l₁ - u₂)) / (r * (r + α) * ((s - 1) * s))) *
      ((-(-α * (l₁ + 1 - u₂)) / ((r + 1 + α) * (u₁ - l₂))) *
        (-((r + 1 + (α + 1)) * l₂ *
            ((r * (r + α) * (r + 1 + α) / α) * Pk * (u₁ * (l₁ + 2) * T₃))) /
          ((r + 1 + (α + 1)) * (u₁ + 1 - l₂)))) =
      Pk * ((l₁ + 2) * l₂ * (l₁ - u₁) * (l₁ - u₂) * (l₂ - u₂) * (l₁ + 1 - u₂) * u₁ /
        ((s - 1) * s * (u₁ + 1 - l₂))) * T₃ := by
    field_simp [hr0, hrα0, hrα1, hrα2, hα0, hs1, hs0, hcf0, hcf1]
  calc _ = Pk * (((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂)) * l₁ * (l₁ + 1) * (l₁ + 2) * l₂ /
            ((s - 1) * s)) * T₃ +
          (Pk * ((l₁ - u₁) * (l₂ - u₂) * (l₁ - u₂) * (l₁ + 1) * (l₁ + 2) * l₂ /
            ((s - 1) * s)) * T₃ +
          Pk * ((l₁ + 2) * l₂ * (l₁ - u₁) * (l₁ - u₂) * (l₂ - u₂) * (l₁ + 1 - u₂) * u₁ /
            ((s - 1) * s * (u₁ + 1 - l₂))) * T₃) := by rw [p1, ← p2, ← p3, ← mul_add]
    _ = _ := by
      rw [thm1Pattern12Poly_def]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [← hs_def]
      field_simp [hs1, hs0, hcf1]
      subst hs_def; ring

private theorem thm1_pattern12_term_eq_kernel {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : ∀ m : ℕ, a + f + m ≠ 0)
    (hcf : ∀ i : ℕ, a - c + f - n + i ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
        wzG6Bar (thm1P1 b c d e f) (thm1P2 b c d e f) (thm1P3 b d e) (thm1P4 c f)
          (n + i) (a + 2 * i)) *
      wzG5Bar (thm1P1 b c d e f) (thm1P2 b c d e f)
        (fun r α ↦ thm1R b c d e f r 0 α * thm1Input b c d e f r 0 α)
        (thm1P3 b d e) (thm1P4 c f)
        (fun r α ↦ thm1Rcal c r 0 α * thm1Input b c d e f r 0 α)
        (n + j) (a + 2 * j) =
      (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
        ((∏ i ∈ Finset.range j,
          -((n + a + d - (b + e) + 3 * i) * (n + c - (b + e) + i) *
              (n + a + d - (a + f) + i) *
              (n + a + d + 1 - (b + e) + 3 * i) * (n + a + d + 2 - (b + e) + 3 * i) /
            (((n + a + d) + (n + c) - (a + f) - (b + e) - 1 + 2 * i) *
              ((n + a + d) + (n + c) - (a + f) - (b + e) + 2 * i) *
              ((a + f) + 1 - (n + c) + i)))) *
        ((thm1Pattern12Poly (a + f) (b + e) (n + a + d) (n + c) j /
            (((n + a + d) + (n + c) - (a + f) - (b + e) - 1 + 2 * j) *
              ((n + a + d) + (n + c) - (a + f) - (b + e) + 2 * j) *
              ((a + f) + 1 - (n + c) + j))) *
          gammaKernelTerm (a + f + 2 * j) (b + e) (n + a + d + 3 + 3 * j) (n + c + 1 + j) 0)) := by
  let P : ℕ → ℝ := fun i ↦
    Real.Gamma (n + a + 3 * i) * Real.Gamma (n + i) / (Real.Gamma (a + 2 * i) * Real.Gamma b)
  let B_ker : ℕ → ℝ := fun i ↦
    -((n + a + d - (b + e) + 3 * i) * (n + c - (b + e) + i) * (n + a + d - (a + f) + i) *
        (n + a + d + 1 - (b + e) + 3 * i) * (n + a + d + 2 - (b + e) + 3 * i) /
      (((n + a + d) + (n + c) - (a + f) - (b + e) - 1 + 2 * i) *
        ((n + a + d) + (n + c) - (a + f) - (b + e) + 2 * i) * ((a + f) + 1 - (n + c) + i)))
  let A_ker : ℕ → ℝ := fun k ↦
    (thm1Pattern12Poly (a + f) (b + e) (n + a + d) (n + c) k /
        (((n + a + d) + (n + c) - (a + f) - (b + e) - 1 + 2 * k) *
           ((n + a + d) + (n + c) - (a + f) - (b + e) + 2 * k) *
           ((a + f) + 1 - (n + c) + k))) *
      gammaKernelTerm (a + f + 2 * k) (b + e) (n + a + d + 3 + 3 * k) (n + c + 1 + k) 0
  have hP_ne : ∀ i : ℕ, P i ≠ 0 := fun i ↦ div_ne_zero
    (mul_ne_zero
      (gamma_ne_zero_of_eq (n + a + 3 * i) hna (3 * i) (by push_cast; ring))
      (gamma_ne_zero_of_eq (n + i) hn i rfl))
    (mul_ne_zero
      (gamma_ne_zero_of_eq (a + 2 * i) ha (2 * i) (by push_cast; ring))
      (gamma_ne_zero_of_add hb))
  have hP0 : P 0 = Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma a * Real.Gamma b) := by
    dsimp [P]; simp
  have hP_step : ∀ i : ℕ, P i / P (i + 1) =
      (a + 2 * i) * (a + 2 * i + 1) /
        ((n + i) * (n + a + 3 * i) * (n + a + 3 * i + 1) * (n + a + 3 * i + 2)) := fun i ↦ by
    have ha0 : a + 2 * (i : ℝ) ≠ 0 := ne_zero_of_eq (ha (2 * i)) (by push_cast; ring)
    have ha1 : a + 2 * (i : ℝ) + 1 ≠ 0 := ne_zero_of_eq (ha (2 * i + 1)) (by push_cast; ring)
    have hn0 : n + (i : ℝ) ≠ 0 := hn i
    have hna0 : n + a + 3 * (i : ℝ) ≠ 0 := ne_zero_of_eq (hna (3 * i)) (by push_cast; ring)
    have hna1 : n + a + 3 * (i : ℝ) + 1 ≠ 0 := ne_zero_of_eq (hna (3 * i + 1)) (by push_cast; ring)
    have hna2 : n + a + 3 * (i : ℝ) + 2 ≠ 0 := ne_zero_of_eq (hna (3 * i + 2)) (by push_cast; ring)
    have hsucc : P (i + 1) =
        ((n + i) * (n + a + 3 * i) * (n + a + 3 * i + 1) * (n + a + 3 * i + 2) /
          ((a + 2 * i) * (a + 2 * i + 1))) * P i := by
      dsimp only [P]; push_cast
      rw [show n + a + 3 * ((i : ℝ) + 1) = (n + a + 3 * i + 2) + 1 by ring,
        Real.Gamma_add_one hna2,
        show n + a + 3 * (i : ℝ) + 2 = (n + a + 3 * i + 1) + 1 by ring,
        Real.Gamma_add_one hna1,
        show n + a + 3 * (i : ℝ) + 1 = (n + a + 3 * i) + 1 by ring,
        Real.Gamma_add_one hna0,
        show n + ((i : ℝ) + 1) = (n + i) + 1 by ring, Real.Gamma_add_one hn0,
        show a + 2 * ((i : ℝ) + 1) = (a + 2 * i + 1) + 1 by ring, Real.Gamma_add_one ha1,
        show a + 2 * (i : ℝ) + 1 = (a + 2 * i) + 1 by ring, Real.Gamma_add_one ha0]
      have ga := gamma_ne_zero_of_eq (a + 2 * i) ha (2 * i) (by push_cast; ring)
      field_simp [ha0, ha1, ga, gamma_ne_zero_of_add hb]
    exact div_eq_of_succ_eq (hP_ne (i + 1)) (mul_ne_zero ha0 ha1)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hna0) hna1) hna2) hsucc
  have hB : ∀ i : ℕ,
      wzG6Bar (thm1P1 b c d e f) (thm1P2 b c d e f) (thm1P3 b d e) (thm1P4 c f)
        (n + i) (a + 2 * i) = (P i / P (i + 1)) * B_ker i := fun i ↦ by
    let r := n + (i : ℝ); let α := a + 2 * (i : ℝ)
    let u₁ := α + f; let u₂ := b + e; let l₁ := r + α + d; let l₂ := r + c
    let s := l₁ + l₂ - u₁ - u₂
    rw [hP_step i]
    change wzG6Bar _ _ _ _ r α =
      (α * (α + 1) / (r * (n + a + 3 * i) * (n + a + 3 * i + 1) * (n + a + 3 * i + 2))) * B_ker i
    simp only [wzG6Bar_def, wzG4Bar_def, wzG2_def, wzG4_def]
    rw [show thm1P1 b c d e f r α = (l₁ - u₁) * (u₁ - l₂) * (l₂ - u₂) * (l₁ - u₂) by
        rw [thm1P1_def]; dsimp only [u₁, u₂, l₁, l₂]; ring,
      show thm1P2 b c d e f r α = r * (r + α) * ((s - 1) * s) by
        rw [thm1P2_def]; dsimp only [u₁, u₂, l₁, l₂, s]; ring,
      show thm1P3 b d e (r + 1) α = -α * (l₁ + 1 - u₂) by
        rw [thm1P3_def]; dsimp only [l₁, u₂]; ring,
      show thm1P4 c f (r + 1) α = (r + 1 + α) * (u₁ - l₂) by
        rw [thm1P4_def]; dsimp only [u₁, l₂]; ring,
      show thm1P3 b d e (r + 1) (α + 1) = -(α + 1) * (l₁ + 2 - u₂) by
        rw [thm1P3_def]; dsimp only [l₁, u₂]; ring,
      show thm1P4 c f (r + 1) (α + 1) = (r + 1 + (α + 1)) * (u₁ + 1 - l₂) by
        rw [thm1P4_def]; dsimp only [u₁, l₂]; ring,
      wzG6Bar_thm1_rat_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (ne_zero_of_eq (hcf i) (by dsimp [u₁, l₂, r, α]; ring)),
      show r + α = n + a + 3 * i by dsimp [r, α]; ring,
      show r + 1 + α = n + a + 3 * i + 1 by dsimp [r, α]; ring,
      show r + 1 + (α + 1) = n + a + 3 * i + 2 by dsimp [r, α]; ring]
    refine congrArg (_ * ·) (congrArg Neg.neg (congrArg₂ (· / ·) ?_ ?_))
    · dsimp only [B_ker, u₁, u₂, l₁, l₂, r, α]; ring
    · dsimp only [B_ker, s, u₁, u₂, l₁, l₂, r, α]; ring
  have hA : ∀ k : ℕ,
      wzG5Bar (thm1P1 b c d e f) (thm1P2 b c d e f)
        (fun r α ↦ thm1R b c d e f r 0 α * thm1Input b c d e f r 0 α)
        (thm1P3 b d e) (thm1P4 c f)
        (fun r α ↦ thm1Rcal c r 0 α * thm1Input b c d e f r 0 α)
        (n + k) (a + 2 * k) = P k * A_ker k := fun k ↦ by
    let r := n + (k : ℝ); let α := a + 2 * (k : ℝ)
    let u₁ := α + f; let u₂ := b + e; let l₁ := r + α + d; let l₂ := r + c
    let s := l₁ + l₂ - u₁ - u₂
    let T₃ := gammaKernelTerm u₁ u₂ (l₁ + 3) (l₂ + 1) 0
    have hr_ne := ne_neg_nat_of_eq r hn k rfl
    have hr1_ne := ne_neg_nat_of_eq (r + 1) hn (k + 1) (by dsimp [r]; push_cast; ring)
    have hα_ne := ne_neg_nat_of_eq α ha (2 * k) (by dsimp [α]; push_cast; ring)
    have hα1_ne := ne_neg_nat_of_eq (α + 1) ha (2 * k + 1) (by dsimp [α]; push_cast; ring)
    have hb_ne := ne_neg_nat_of_add hb
    have hrα_ne := ne_neg_nat_of_eq (r + α) hna (3 * k) (by dsimp [r, α]; push_cast; ring)
    have hr1α_ne := ne_neg_nat_of_eq (r + 1 + α) hna (3 * k + 1)
      (by dsimp [r, α]; push_cast; ring)
    have hr1α1_ne := ne_neg_nat_of_eq (r + 1 + (α + 1)) hna (3 * k + 2)
      (by dsimp [r, α]; push_cast; ring)
    have hr0 : r ≠ 0 := hn k
    have hα0 : α ≠ 0 := ne_zero_of_eq (ha (2 * k)) (by dsimp [α]; push_cast; ring)
    have hrα0 : r + α ≠ 0 := ne_zero_of_eq (hna (3 * k)) (by dsimp [r, α]; push_cast; ring)
    have hrα1 : r + 1 + α ≠ 0 := ne_zero_of_eq (hna (3 * k + 1)) (by dsimp [r, α]; push_cast; ring)
    have hrα2 : r + 1 + (α + 1) ≠ 0 :=
      ne_zero_of_eq (hna (3 * k + 2)) (by dsimp [r, α]; push_cast; ring)
    have hPk_eq : Real.Gamma (r + α) * Real.Gamma r / (Real.Gamma α * Real.Gamma b) = P k := by
      dsimp [P, r, α]; rw [show n + (k : ℝ) + (a + 2 * k) = n + a + 3 * k by ring]
    have hF00 : thm1Input b c d e f r 0 α = P k * (l₁ * (l₁ + 1) * (l₁ + 2) * l₂ * T₃) := by
      rw [thm1Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c hα_ne hb_ne hrα_ne hr_ne,
        hPk_eq]
      congr 1; dsimp only [T₃]
      rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ l₁ l₂ 0,
        ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (l₂ + 1) 0,
        ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 1) (l₂ + 1) 0,
        ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 1 + 1) (l₂ + 1) 0,
        show l₁ + 1 + 1 + 1 = l₁ + 3 by ring, show l₁ + 1 + 1 = l₁ + 2 by ring]
      simp only [Nat.cast_zero, add_zero]; ring
    have hT10 : gammaKernelTerm (α + f) (b + e) (r + 1 + α + d) (r + 1 + c) 0 =
        (l₁ + 1) * (l₁ + 2) * T₃ := by
      dsimp only [T₃, u₁, u₂]
      rw [show r + 1 + α + d = l₁ + 1 by dsimp [l₁]; ring,
        show r + 1 + c = l₂ + 1 by dsimp [l₂]; ring,
        ← mul_gammaKernelTerm_add_l1 (α + f) (b + e) (l₁ + 1) (l₂ + 1) 0,
        ← mul_gammaKernelTerm_add_l1 (α + f) (b + e) (l₁ + 1 + 1) (l₂ + 1) 0,
        show l₁ + 1 + 1 + 1 = l₁ + 3 by ring, show l₁ + 1 + 1 = l₁ + 2 by ring]
      simp only [Nat.cast_zero, add_zero]; ring
    have hF10 : thm1Input b c d e f (r + 1) 0 α =
        r * (r + α) * P k * ((l₁ + 1) * (l₁ + 2) * T₃) := by
      rw [thm1Input_def,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e d c hα_ne hb_ne hr1α_ne hr1_ne, hT10,
        show r + 1 + α = (r + α) + 1 by ring, Real.Gamma_add_one hrα0,
        Real.Gamma_add_one hr0, ← hPk_eq]
      field_simp [Real.Gamma_ne_zero hα_ne, Real.Gamma_ne_zero hb_ne]
    have hT11 : gammaKernelTerm (α + 1 + f) (b + e) (r + 1 + (α + 1) + d) (r + 1 + c) 0 =
        u₁ * (l₁ + 2) * T₃ := by
      have hu₁0 : u₁ + ((0 : ℕ) : ℝ) ≠ 0 :=
        ne_zero_of_eq (haf (2 * k)) (by dsimp [u₁, α]; push_cast; ring)
      dsimp only [T₃, u₂]
      rw [show α + 1 + f = u₁ + 1 by dsimp [u₁]; ring,
        show r + 1 + (α + 1) + d = l₁ + 2 by dsimp [l₁]; ring,
        show r + 1 + c = l₂ + 1 by dsimp [l₂]; ring, gammaKernelTerm_add_u1 hu₁0,
        ← mul_gammaKernelTerm_add_l1 u₁ (b + e) (l₁ + 2) (l₂ + 1) 0,
        show l₁ + 2 + 1 = l₁ + 3 by ring]
      simp only [Nat.cast_zero, add_zero]; ring
    have hF11 : thm1Input b c d e f (r + 1) 0 (α + 1) =
        (r * (r + α) * (r + 1 + α) / α) * P k * (u₁ * (l₁ + 2) * T₃) := by
      rw [thm1Input_def,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e d c hα1_ne hb_ne hr1α1_ne hr1_ne, hT11,
        show r + 1 + (α + 1) = (r + 1 + α) + 1 by ring, Real.Gamma_add_one hrα1,
        show r + 1 + α = (r + α) + 1 by ring, Real.Gamma_add_one hrα0,
        Real.Gamma_add_one hr0, Real.Gamma_add_one hα0, ← hPk_eq]
      field_simp [hα0, Real.Gamma_ne_zero hα_ne, Real.Gamma_ne_zero hb_ne]
    have hA_eq : A_ker k =
        (thm1Pattern12Poly u₁ u₂ l₁ l₂ 0 / ((s - 1) * s * (u₁ + 1 - l₂))) * T₃ := by
      have hp : thm1Pattern12Poly u₁ u₂ l₁ l₂ 0 =
          thm1Pattern12Poly (a + f) (b + e) (n + a + d) (n + c) k := by
        dsimp only [u₁, u₂, l₁, l₂, r, α]
        rw [show a + 2 * (k : ℝ) + f = (a + f) + 2 * k by ring,
          show n + (k : ℝ) + (a + 2 * k) + d = (n + a + d) + 3 * k by ring,
          show n + (k : ℝ) + c = (n + c) + k by ring]
        exact thm1Pattern12Poly_zero_shift (a + f) (b + e) (n + a + d) (n + c) k
      have hd_eq : (s - 1) * s * (u₁ + 1 - l₂) =
          ((n + a + d) + (n + c) - (a + f) - (b + e) - 1 + 2 * k) *
            ((n + a + d) + (n + c) - (a + f) - (b + e) + 2 * k) *
            ((a + f) + 1 - (n + c) + k) := by
        dsimp only [s, u₁, u₂, l₁, l₂, r, α]; ring
      have hT_eq : T₃ =
          gammaKernelTerm (a + f + 2 * k) (b + e) (n + a + d + 3 + 3 * k) (n + c + 1 + k) 0 := by
        dsimp only [T₃, u₁, u₂, l₁, l₂, r, α]
        rw [show a + 2 * (k : ℝ) + f = a + f + 2 * k by ring,
          show n + (k : ℝ) + (a + 2 * k) + d + 3 = n + a + d + 3 + 3 * k by ring,
          show n + (k : ℝ) + c + 1 = n + c + 1 + k by ring]
      dsimp only [A_ker]
      rw [hp, hd_eq, hT_eq]
    change wzG5Bar _ _ _ _ _ _ r α = P k * A_ker k
    simp only [wzG5Bar_def, wzG3Bar_def, wzG1_def, wzG2_def, wzG3_def, wzG4_def]
    rw [hF00, hF10, hF11, hA_eq,
      show thm1R b c d e f r 0 α = -r * (r + α) * ((l₂ - 1) * s + (l₁ - u₁) * (l₁ - u₂)) by
        rw [thm1R_def]; dsimp only [u₁, u₂, l₁, l₂, s]; simp only [Nat.cast_zero]; ring,
      show thm1P1 b c d e f r α = (l₁ - u₁) * (u₁ - l₂) * (l₂ - u₂) * (l₁ - u₂) by
        rw [thm1P1_def]; dsimp only [u₁, u₂, l₁, l₂]; ring,
      show thm1P2 b c d e f r α = r * (r + α) * ((s - 1) * s) by
        rw [thm1P2_def]; dsimp only [u₁, u₂, l₁, l₂, s]; ring,
      show thm1Rcal c (r + 1) 0 α = (r + 1 + α) * l₂ by
        rw [thm1Rcal_def]; dsimp only [l₂]; simp only [Nat.cast_zero]; ring,
      show thm1Rcal c (r + 1) 0 (α + 1) = (r + 1 + (α + 1)) * l₂ by
        rw [thm1Rcal_def]; dsimp only [l₂]; simp only [Nat.cast_zero]; ring,
      show thm1P3 b d e (r + 1) α = -α * (l₁ + 1 - u₂) by
        rw [thm1P3_def]; dsimp only [l₁, u₂]; ring,
      show thm1P4 c f (r + 1) α = (r + 1 + α) * (u₁ - l₂) by
        rw [thm1P4_def]; dsimp only [u₁, l₂]; ring,
      show thm1P4 c f (r + 1) (α + 1) = (r + 1 + (α + 1)) * (u₁ + 1 - l₂) by
        rw [thm1P4_def]; dsimp only [u₁, l₂]; ring]
    exact wzG5Bar_thm1_rat_eq r α u₁ u₂ l₁ l₂ s (P k) T₃ rfl hr0 hα0 hrα0 hrα1 hrα2
      (by dsimp [s, l₁, l₂, u₁, u₂, r, α]; linarith)
      (by dsimp [s, l₁, l₂, u₁, u₂, r, α]; linarith)
      (ne_zero_of_eq (hcf k) (by dsimp [u₁, l₂, r, α]; ring))
      (ne_zero_of_eq (hcf (k + 1)) (by dsimp [u₁, l₂, r, α]; push_cast; ring))
  rw [← hP0]
  exact scale_traj_term_eq hP_ne hB hA j

/-- Iterated WZ partial-sum acceleration of `thm1Input` under iteration pattern `(1, 2)` along
`(n + i, a + 2i)`, converging at Bauer–Ramanujan rate `-1` whenever `0 < b + e`. -/
theorem thm1_pattern12_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f) (hbe_pos : 0 < b + e)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : ∀ m : ℕ, a + f + m ≠ 0)
    (hcf : ∀ i : ℕ, a - c + f - n + i ≠ 0) :
    Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j,
          wzG6Bar (thm1P1 b c d e f) (thm1P2 b c d e f) (thm1P3 b d e) (thm1P4 c f)
            (n + i) (a + 2 * i)) *
          wzG5Bar (thm1P1 b c d e f) (thm1P2 b c d e f)
            (fun r α ↦ thm1R b c d e f r 0 α * thm1Input b c d e f r 0 α)
            (thm1P3 b d e) (thm1P4 c f)
            (fun r α ↦ thm1Rcal c r 0 α * thm1Input b c d e f r 0 α)
            (n + j) (a + 2 * j))
      atTop (𝓝 (inputSum (thm1Input b c d e f) n a)) := by
  have hf₀ : inputSum (thm1Input b c d e f) n a =
      (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma a * Real.Gamma b)) *
        gammaKernelSum (a + f) (b + e) (n + a + d) (n + c) := by
    rw [inputSum_def]; simp_rw [thm1Input_def]
    exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e d c
      (ne_neg_nat_of_add ha) (ne_neg_nat_of_add hb)
      (ne_neg_nat_of_add hna) (ne_neg_nat_of_add hn)
  have hker := (gammaKernelSum_tendsto_pattern12
    (u₁ := a + f) (u₂ := b + e) (l₁ := n + a + d) (l₂ := n + c)
    (by linarith) hbe_pos haf
    (fun i ↦ ne_zero_of_eq (hcf (i + 1)) (by push_cast; ring))).const_mul
    (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma a * Real.Gamma b))
  rw [hf₀]
  refine hker.congr fun m ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (thm1_pattern12_term_eq_kernel hs ha hb hna hn haf hcf j).symm

private theorem rearrange_pattern12_poch
    (sgn c1 c2 p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 G₀ kp dl : ℝ)
    (hc : c1 * c2 = 1) :
    (sgn * c1 * (p3 * p4 * p5 * p6 * p7 / (q1 * q2 * q3))) *
        ((kp / dl) * (G₀ * c2 * (p1 * p2 / (q4 * q5 * q6 * q7)))) =
      G₀ * (sgn * (p1 * p2 * p3 * p4 * p5 * p6 * p7 /
        (q1 * q2 * q3 * q4 * q5 * q6 * q7)) * (kp / dl)) := by
  calc (sgn * c1 * (p3 * p4 * p5 * p6 * p7 / (q1 * q2 * q3))) *
          ((kp / dl) * (G₀ * c2 * (p1 * p2 / (q4 * q5 * q6 * q7))))
      = (c1 * c2) * (G₀ * (sgn * (p1 * p2 * p3 * p4 * p5 * p6 * p7 /
          (q1 * q2 * q3 * q4 * q5 * q6 * q7)) * (kp / dl))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hc, one_mul]

private theorem pattern12_kernel_term_eq_pochhammer {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hl₁ : ∀ k : ℕ, l₁ + 3 + k ≠ 0)
    (hl₂ : ∀ k : ℕ, l₂ + 1 + k ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
        -((l₁ - u₂ + 3 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) *
            (l₁ + 1 - u₂ + 3 * i) * (l₁ + 2 - u₂ + 3 * i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i) *
            (u₁ + 1 - l₂ + i)))) *
      ((thm1Pattern12Poly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) *
            (u₁ + 1 - l₂ + j))) *
        gammaKernelTerm (u₁ + 2 * j) u₂ (l₁ + 3 + 3 * j) (l₂ + 1 + j) 0) =
      gammaKernelTerm u₁ u₂ (l₁ + 3) (l₂ + 1) 0 *
        ((-1 : ℝ) ^ j *
          (pochhammer (u₁ / 2) j * pochhammer ((u₁ + 1) / 2) j *
              pochhammer ((l₁ - u₂) / 3) j * pochhammer ((l₁ + 1 - u₂) / 3) j *
              pochhammer ((l₁ + 2 - u₂) / 3) j * pochhammer (l₂ - u₂) j *
              pochhammer (l₁ - u₁) j /
            (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
              pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j * pochhammer (u₁ + 1 - l₂) j *
              pochhammer ((l₁ + 3) / 3) j * pochhammer ((l₁ + 4) / 3) j *
              pochhammer ((l₁ + 5) / 3) j * pochhammer (l₂ + 1) j)) *
          (thm1Pattern12Poly u₁ u₂ l₁ l₂ j /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) *
              (u₁ + 1 - l₂ + j)))) := by
  let s := l₁ + l₂ - u₁ - u₂
  have h27 : (3 : ℝ) ^ j * (3 : ℝ) ^ j * (3 : ℝ) ^ j = (27 : ℝ) ^ j := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h4 : (2 : ℝ) ^ j * (2 : ℝ) ^ j = (4 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have hB : (∏ i ∈ Finset.range j,
      -((l₁ - u₂ + 3 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) *
          (l₁ + 1 - u₂ + 3 * i) * (l₁ + 2 - u₂ + 3 * i) /
        ((s - 1 + 2 * i) * (s + 2 * i) * (u₁ + 1 - l₂ + i)))) =
      (-1 : ℝ) ^ j * ((27 : ℝ) ^ j / (4 : ℝ) ^ j) *
        (pochhammer ((l₁ - u₂) / 3) j * pochhammer ((l₁ + 1 - u₂) / 3) j *
            pochhammer ((l₁ + 2 - u₂) / 3) j * pochhammer (l₂ - u₂) j *
            pochhammer (l₁ - u₁) j /
          (pochhammer ((s - 1) / 2) j * pochhammer (s / 2) j * pochhammer (u₁ + 1 - l₂) j)) := by
    simp_rw [Finset.prod_neg, Finset.card_range, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [prod_linear 3 (l₁ - u₂) (by norm_num), prod_linear_one (l₂ - u₂),
      prod_linear_one (l₁ - u₁), prod_linear 3 (l₁ + 1 - u₂) (by norm_num),
      prod_linear 3 (l₁ + 2 - u₂) (by norm_num), prod_linear 2 (s - 1) (by norm_num),
      prod_linear 2 s (by norm_num), prod_linear_one (u₁ + 1 - l₂), ← h27, ← h4]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hK : gammaKernelTerm (u₁ + 2 * j) u₂ (l₁ + 3 + 3 * j) (l₂ + 1 + j) 0 =
      gammaKernelTerm u₁ u₂ (l₁ + 3) (l₂ + 1) 0 * ((4 : ℝ) ^ j / (27 : ℝ) ^ j) *
        (pochhammer (u₁ / 2) j * pochhammer ((u₁ + 1) / 2) j /
          (pochhammer ((l₁ + 3) / 3) j * pochhammer ((l₁ + 4) / 3) j *
            pochhammer ((l₁ + 5) / 3) j * pochhammer (l₂ + 1) j)) := by
    rw [gammaKernelTerm_def, gammaKernelTerm_def]; simp only [Nat.cast_zero, add_zero]
    rw [Gamma_add_two_mul_nat_eq hu₁ j, inv_Gamma_add_three_mul_nat_eq hl₁ j,
      inv_Gamma_add_nat_eq hl₂ j, show l₁ + 3 + 1 = l₁ + 4 by ring,
      show l₁ + 3 + 2 = l₁ + 5 by ring]
    simp only [div_eq_mul_inv, mul_inv]; ring
  change (∏ i ∈ Finset.range j,
        -((l₁ - u₂ + 3 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) *
            (l₁ + 1 - u₂ + 3 * i) * (l₁ + 2 - u₂ + 3 * i) /
          ((s - 1 + 2 * i) * (s + 2 * i) * (u₁ + 1 - l₂ + i)))) *
      ((thm1Pattern12Poly u₁ u₂ l₁ l₂ j /
          ((s - 1 + 2 * j) * (s + 2 * j) * (u₁ + 1 - l₂ + j))) *
        gammaKernelTerm (u₁ + 2 * j) u₂ (l₁ + 3 + 3 * j) (l₂ + 1 + j) 0) = _
  rw [hB, hK]
  exact rearrange_pattern12_poch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by have h4n : (4 : ℝ) ^ j ≠ 0 := by positivity
        have h27n : (27 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h4n, h27n])

/-- Explicit Pochhammer partial-sum evaluation for iteration pattern `(1, 2)` on `thm1Input`. -/
theorem thm1_pattern12_tendsto_of_term_eq {a b c d e f n B K targetVal : ℝ}
    {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f) (hbe_pos : 0 < b + e)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0)
    (hd : ∀ i : ℕ, a - c + f - n + 1 + i ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + d + 3 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (a + f) (b + e) (n + a + d) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 3) * Real.Gamma (n + c + 1) /
        (Real.Gamma (a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 : ℝ) ^ j *
        (pochhammer ((a + f) / 2) j * pochhammer ((a + f + 1) / 2) j *
          pochhammer ((n + a + d - b - e) / 3) j *
          pochhammer ((n + a + d + 1 - b - e) / 3) j *
          pochhammer ((n + a + d + 2 - b - e) / 3) j *
          pochhammer (n + c - b - e) j * pochhammer (n + d - f) j /
          (pochhammer ((2 * n + c + d - b - e - f - 1) / 2) j *
            pochhammer ((2 * n + c + d - b - e - f) / 2) j *
            pochhammer (a - c + f - n + 1) j *
            pochhammer ((n + a + d + 3) / 3) j *
            pochhammer ((n + a + d + 4) / 3) j *
            pochhammer ((n + a + d + 5) / 3) j *
            pochhammer (n + c + 1) j)) *
        (thm1Pattern12Poly (a + f) (b + e) (n + a + d) (n + c) j /
          ((2 * n + c + d - b - e - f - 1 + 2 * j) *
            (2 * n + c + d - b - e - f + 2 * j) *
            (a - c + f - n + 1 + j))))) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, targetTerm j) atTop (𝓝 targetVal) := by
  let u₁ := a + f; let u₂ := b + e; let l₁ := n + a + d; let l₂ := n + c
  let G₀ := gammaKernelTerm u₁ u₂ (l₁ + 3) (l₂ + 1) 0
  have hu₂ : ∀ m : ℕ, u₂ + m ≠ 0 := fun m ↦ by dsimp [u₂]; positivity
  have hG₀ : G₀ ≠ 0 := gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂
  have hker := (gammaKernelSum_tendsto_pattern12
    (u₁ := u₁) (u₂ := u₂) (l₁ := l₁) (l₂ := l₂)
    (by dsimp [u₁, u₂, l₁, l₂]; linarith) hbe_pos hu₁
    (fun i ↦ ne_zero_of_eq (hd i) (by dsimp [u₁, l₂]; ring))).const_mul (K / G₀)
  rw [← scale_gammaKernelSum_eq hu₁ hu₂ hl₁ hl₂ hbase hval]
  refine hker.congr fun m ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pattern12_kernel_term_eq_pochhammer hu₁ hl₁ hl₂ j, hterm j]
  dsimp only [G₀, u₁, u₂, l₁, l₂]
  rw [div_mul_mul_cancel_of_ne_zero hG₀,
    show (n + a + d) + (n + c) - (a + f) - (b + e) = 2 * n + c + d - b - e - f by ring,
    show n + a + d - (b + e) = n + a + d - b - e by ring,
    show n + a + d + 1 - (b + e) = n + a + d + 1 - b - e by ring,
    show n + a + d + 2 - (b + e) = n + a + d + 2 - b - e by ring,
    show n + c - (b + e) = n + c - b - e by ring,
    show n + a + d - (a + f) = n + d - f by ring,
    show a + f + 1 - (n + c) = a - c + f - n + 1 by ring]


end Papers.arxiv_2505_14392

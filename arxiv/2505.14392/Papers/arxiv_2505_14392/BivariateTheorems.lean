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
public import Papers.arxiv_2505_14392.MainTheorems
import Papers.arxiv_2505_14392.PochhammerBridge

/-!
# Bivariate Iterative Wilf–Zeilberger Hypergeometric Accelerations (Theorems 1–3)

This module proves under standard Lean axioms the Ramanujan binomial-to-Pochhammer summand
identity and the first three main bivariate pattern-`(1, 1)` Wilf–Zeilberger hypergeometric series
accelerations (rate `-1/4`, together with their primary and secondary Zeilberger difference
equations and explicit rising-factorial specializations) from John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`). Theorem 4
(rate `+1/4`) resides in `Papers.arxiv_2505_14392.BivariateThm4`.

## Main declarations

* `Papers.arxiv_2505_14392.ramanujan_binomial_eq_ramanujanTypeTerm`: exact rewrite of Ramanujan's
  factorial summand as a `ramanujanTypeTerm` with parameters `(1/96059601; 1/4, 1/2, 3/4; 1, 1, 1)`.
* `Papers.arxiv_2505_14392.thm1_wz1`, `Papers.arxiv_2505_14392.thm1_wz2`,
  `Papers.arxiv_2505_14392.thm1_acceleration`,
  `Papers.arxiv_2505_14392.thm1_hasSum_of_term_eq`: primary and secondary WZ difference
  equations, pattern-`(1, 1)` acceleration, and Pochhammer series for `thm1Input`.
* `Papers.arxiv_2505_14392.thm2_wz1`, `Papers.arxiv_2505_14392.thm2_wz2`,
  `Papers.arxiv_2505_14392.thm2_acceleration`,
  `Papers.arxiv_2505_14392.thm2_hasSum_of_term_eq`: primary and secondary WZ difference
  equations, pattern-`(1, 1)` acceleration, and Pochhammer series for `thm2Input`.
* `Papers.arxiv_2505_14392.thm3_wz1`, `Papers.arxiv_2505_14392.thm3_wz2`,
  `Papers.arxiv_2505_14392.thm3_acceleration`,
  `Papers.arxiv_2505_14392.thm3_hasSum_of_term_eq`: primary and secondary WZ difference
  equations, pattern-`(1, 1)` acceleration, and Pochhammer series for `thm3Input`.

## Source correspondence

* Section 1 (`IterativeV227.tex`, lines 53–84): `ramanujan_binomial_eq_ramanujanTypeTerm`.
* Section 4.1, Theorem 1 (`IterativeV227.tex`, lines 1034–1110): `thm1_wz1`, `thm1_wz2`,
  `thm1_acceleration`, `thm1_hasSum_of_term_eq`.
* Section 4.2, Theorem 2 (`IterativeV227.tex`, lines 1571–1640): `thm2_wz1`, `thm2_wz2`,
  `thm2_acceleration`, `thm2_hasSum_of_term_eq`.
* Section 4.2, Theorem 3 (`IterativeV227.tex`, lines 1781–1807): `thm3_wz1`, `thm3_wz2`,
  `thm3_acceleration`, `thm3_hasSum_of_term_eq`.
-/

public section

namespace Papers.arxiv_2505_14392

open Filter Topology

/-! ### Internal trajectory, cancellation, and Gamma-nonvanishing helpers -/

private theorem ne_neg_nat_of_add_ne_zero {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) :
    ∀ m : ℕ, x ≠ -m := fun m hm ↦ hx m (by linarith)

private theorem shift_ne_neg_nat {x y : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (i : ℕ) (hy : y = x + i) :
    ∀ q : ℕ, y ≠ -q :=
  ne_neg_nat_of_add_ne_zero fun q ↦ by
    have heq : y + q = x + ((i + q : ℕ) : ℝ) := by rw [hy]; push_cast; ring
    rw [heq]; exact hx (i + q)

private theorem gamma_ne_zero_of_shift {x y : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (i : ℕ)
    (hy : y = x + i) : Real.Gamma y ≠ 0 :=
  Real.Gamma_ne_zero (shift_ne_neg_nat hx i hy)

private theorem gamma_ne_zero_of_add {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) : Real.Gamma x ≠ 0 :=
  Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hx)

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

private theorem mul_gammaKernelTerm_zero_l12_l21 (P u₁ u₂ l₁ l₂ : ℝ) (m : ℕ) :
    P * gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + m) 0 =
      (l₁ + 2 * m) * (l₁ + 2 * m + 1) * (l₂ + m) *
        (P * gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 + 2 * m) (l₂ + 1 + m) 0) := by
  rw [← mul_gammaKernelTerm_add_l2 (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + m) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + m + 1) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + m) u₂ (l₁ + 2 * m + 1) (l₂ + m + 1) 0,
    show l₁ + 2 * (m : ℝ) + 1 + 1 = l₁ + 2 + 2 * m by ring,
    show l₂ + (m : ℝ) + 1 = l₂ + 1 + m by ring]
  simp only [Nat.cast_zero, add_zero]; ring

private theorem mul_gammaKernelTerm_zero_l11 (cm P u₁ u₂ l₁ l₂ : ℝ) (m : ℕ) :
    (cm * P) * gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 * m + 1) (l₂ + 1 + m) 0 =
      cm * (l₁ + 2 * m + 1) *
        (P * gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 + 2 * m) (l₂ + 1 + m) 0) := by
  rw [← mul_gammaKernelTerm_add_l1 (u₁ + m) u₂ (l₁ + 2 * m + 1) (l₂ + 1 + m) 0,
    show l₁ + 2 * (m : ℝ) + 1 + 1 = l₁ + 2 + 2 * m by ring]
  simp only [Nat.cast_zero, add_zero]; ring

private theorem prod_div_succ_mul {P : ℕ → ℝ} (hP : ∀ i : ℕ, P i ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, P i / P (i + 1)) * P j = P 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ (hP (j + 1)), ih]

private theorem scale_traj_term_eq {B B' P : ℕ → ℝ} {a a' : ℝ} {j : ℕ}
    (hP : ∀ i : ℕ, P i ≠ 0)
    (hB : ∀ i : ℕ, B' i = (P i / P (i + 1)) * B i)
    (hA : a' = P j * a) :
    (∏ i ∈ Finset.range j, B' i) * a' = P 0 * ((∏ i ∈ Finset.range j, B i) * a) := by
  simp_rw [hB, hA, Finset.prod_mul_distrib]
  calc ((∏ i ∈ Finset.range j, P i / P (i + 1)) * ∏ i ∈ Finset.range j, B i) * (P j * a)
      = ((∏ i ∈ Finset.range j, P i / P (i + 1)) * P j) *
          ((∏ i ∈ Finset.range j, B i) * a) := by ring
    _ = P 0 * ((∏ i ∈ Finset.range j, B i) * a) := by rw [prod_div_succ_mul hP j]

private theorem wzG6_cancel_eq {p₁ p₂ p₃ p₄ : ℝ → ℝ → ℝ}
    {m α numP denP c₄P c₁₄ c₂₃ bNum₁ bNum₂ bDen : ℝ}
    (hc₁₄ : c₁₄ ≠ 0) (hc₂₃ : c₂₃ ≠ 0)
    (hp₁ : -p₁ m α = c₁₄ * bNum₁)
    (hp₂ : p₂ m α = denP * (c₂₃ * bDen))
    (hp₃ : -p₃ (m + 1) α = numP * (c₂₃ * bNum₂))
    (hp₄ : p₄ (m + 1) α = c₄P * c₁₄) :
    wzG6 p₁ p₂ p₃ p₄ m α = (numP / (denP * c₄P)) * ((bNum₁ * bNum₂) / bDen) := by
  rw [wzG6_def, wzG2_def, wzG4_def, hp₁, hp₂, hp₃, hp₄]
  calc (c₁₄ * bNum₁ / (denP * (c₂₃ * bDen))) * (numP * (c₂₃ * bNum₂) / (c₄P * c₁₄))
      = ((c₁₄ * c₂₃) * (numP * (bNum₁ * bNum₂))) /
          ((c₁₄ * c₂₃) * ((denP * c₄P) * bDen)) := by
        simp only [div_mul_div_comm]; congr 1 <;> ring
    _ = (numP * (bNum₁ * bNum₂)) / ((denP * c₄P) * bDen) :=
        mul_div_mul_left _ _ (mul_ne_zero hc₁₄ hc₂₃)
    _ = (numP / (denP * c₄P)) * ((bNum₁ * bNum₂) / bDen) := by
        rw [div_mul_div_comm]

private theorem thm123_wzG6_eq {p₁ p₂ p₃ p₄ : ℝ → ℝ → ℝ}
    {m α r numP denP c₄P c₁₄ : ℝ} (u₁ u₂ l₁ l₂ : ℝ) (i : ℕ)
    (hr : r = numP / (denP * c₄P)) (hc₁₄ : c₁₄ ≠ 0)
    (hp₁ : -p₁ m α = c₁₄ * -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i)))
    (hp₂ : p₂ m α = denP * (1 * ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) *
      (l₁ + l₂ - u₁ - u₂ + 2 * i))))
    (hp₃ : -p₃ (m + 1) α = numP * (1 * (l₁ + 1 - u₂ + 2 * i)))
    (hp₄ : p₄ (m + 1) α = c₄P * c₁₄) :
    wzG6 p₁ p₂ p₃ p₄ m α =
      r * -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) *
        (l₁ + 1 - u₂ + 2 * i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) := by
  rw [hr, wzG6_cancel_eq hc₁₄ one_ne_zero hp₁ hp₂ hp₃ hp₄]
  ring

private theorem wzG5_cancel_eq {p₁ p₂ G₀ p₄ Gcal₀ : ℝ → ℝ → ℝ}
    {m α cm c₂ ds c₁₄ c₄ N₁ N₂ N₃ Km P T : ℝ}
    (hcm : cm ≠ 0) (hc₂ : c₂ ≠ 0) (hc₁₄ : c₁₄ ≠ 0) (hc₄ : c₄ ≠ 0)
    (hp₂ : p₂ m α = cm * (c₂ * ds))
    (hG₀ : -G₀ m α = cm * (N₁ * (P * T)))
    (hp₁ : -p₁ m α = c₁₄ * N₂)
    (hGcal₀ : -Gcal₀ (m + 1) α = (c₄ * cm) * (N₃ * (P * T)))
    (hp₄ : p₄ (m + 1) α = c₄ * c₁₄)
    (hpoly : N₁ + N₂ * N₃ = c₂ * Km) :
    wzG5 p₁ p₂ G₀ p₄ Gcal₀ m α = P * ((Km / ds) * T) := by
  rw [wzG5_def, wzG1_def, wzG2_def, wzG3_def, hp₂, hG₀, hp₁, hGcal₀, hp₄]
  have t1 : cm * (N₁ * (P * T)) / (cm * (c₂ * ds)) = (N₁ * (P * T)) / (c₂ * ds) :=
    mul_div_mul_left _ _ hcm
  have t2 : (c₄ * cm) * (N₃ * (P * T)) / (c₄ * c₁₄) = (cm * (N₃ * (P * T))) / c₁₄ := by
    rw [mul_assoc c₄ cm, mul_div_mul_left _ _ hc₄]
  have t3 : (c₁₄ * N₂ / (cm * (c₂ * ds))) * ((cm * (N₃ * (P * T))) / c₁₄) =
      ((N₂ * N₃) * (P * T)) / (c₂ * ds) := by
    calc (c₁₄ * N₂ / (cm * (c₂ * ds))) * ((cm * (N₃ * (P * T))) / c₁₄)
        = ((c₁₄ * cm) * ((N₂ * N₃) * (P * T))) / ((c₁₄ * cm) * (c₂ * ds)) := by
          simp only [div_mul_div_comm]; congr 1 <;> ring
      _ = ((N₂ * N₃) * (P * T)) / (c₂ * ds) :=
          mul_div_mul_left _ _ (mul_ne_zero hc₁₄ hcm)
  rw [t1, t2, t3, ← add_div, ← add_mul, hpoly,
    show (c₂ * Km) * (P * T) = c₂ * (P * Km * T) by ring,
    mul_div_mul_left _ _ hc₂]
  ring

private theorem thm123_wzG5_eq (u₁ u₂ l₁ l₂ Qm : ℝ) (m : ℕ)
    {p₁ p₂ G₀ p₄ Gcal₀ : ℝ → ℝ → ℝ} {nm α cm c₁₄ c₄ P T : ℝ}
    (hcm : cm ≠ 0) (hc₁₄ : c₁₄ ≠ 0) (hc₄ : c₄ ≠ 0)
    (hp₂ : p₂ nm α = cm * (1 * ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * m) *
      (l₁ + l₂ - u₁ - u₂ + 2 * m))))
    (hG₀ : -G₀ nm α = cm * ((Qm * (l₁ + 2 * m) * (l₁ + 2 * m + 1) * (l₂ + m)) * (P * T)))
    (hp₁ : -p₁ nm α = c₁₄ * -((l₁ - u₁ + m) * (l₂ - u₂ + m) * (l₁ - u₂ + 2 * m)))
    (hGcal₀ : -Gcal₀ (nm + 1) α = (c₄ * cm) * (-((l₂ + m) * (l₁ + 2 * m + 1)) * (P * T)))
    (hp₄ : p₄ (nm + 1) α = c₄ * c₁₄)
    (hpoly : Qm * (l₁ + 2 * m) * (l₁ + 2 * m + 1) * (l₂ + m) +
        -((l₁ - u₁ + m) * (l₂ - u₂ + m) * (l₁ - u₂ + 2 * m)) *
          -((l₂ + m) * (l₁ + 2 * m + 1)) =
      1 * thm1KernelPoly u₁ u₂ l₁ l₂ m) :
    wzG5 p₁ p₂ G₀ p₄ Gcal₀ nm α =
      P * ((thm1KernelPoly u₁ u₂ l₁ l₂ m /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * m) * (l₁ + l₂ - u₁ - u₂ + 2 * m))) * T) :=
  wzG5_cancel_eq hcm one_ne_zero hc₁₄ hc₄ hp₂ hG₀ hp₁ hGcal₀ hp₄ hpoly

private theorem thm123_kernelPoly_eq (u₁ u₂ l₁ l₂ : ℝ) (m : ℕ) :
    (((l₁ + 2 * m) + (l₂ + m) - u₂ - 1) *
        ((l₁ + 2 * m) + (l₂ + m) - (u₁ + m) - u₂) -
      ((l₁ + 2 * m) - u₂) * ((l₂ + m) - u₂)) *
        (l₁ + 2 * m) * (l₁ + 2 * m + 1) * (l₂ + m) +
      -((l₁ - u₁ + m) * (l₂ - u₂ + m) * (l₁ - u₂ + 2 * m)) *
        -((l₂ + m) * (l₁ + 2 * m + 1)) =
      1 * thm1KernelPoly u₁ u₂ l₁ l₂ m := by
  rw [thm1KernelPoly_def]; ring

private theorem thm1R_eq_kernel (b c d e f n a : ℝ) :
    thm1R b c d e f n 0 a =
      -n * (a + n) *
        (((n + a + d) + (n + c) - (b + e) - 1) *
            ((n + a + d) + (n + c) - (a + f) - (b + e)) -
          ((n + a + d) - (b + e)) * ((n + c) - (b + e))) := by
  rw [thm1R_def]; simp only [Nat.cast_zero]; ring

private theorem thm2R_eq_kernel (b c d e f n a : ℝ) :
    thm2R b c d e f n 0 a =
      n ^ 2 *
        (-(((n + a + d) + (n + c) - (b + e) - 1) *
            ((n + a + d) + (n + c) - (a + f) - (b + e)) -
          ((n + a + d) - (b + e)) * ((n + c) - (b + e)))) := by
  rw [thm2R_def]; simp only [Nat.cast_zero]; ring

private theorem thm3R_eq_kernel (b c d e f n a : ℝ) :
    thm3R b c d e f n 0 a =
      -n * (a + n) *
        (((n + a + f) + (n + c) - (b + e) - 1) *
            ((n + a + f) + (n + c) - (d + a) - (b + e)) -
          ((n + a + f) - (b + e)) * ((n + c) - (b + e))) := by
  rw [thm3R_def]; simp only [Nat.cast_zero]; ring

private theorem mul_eq_div_mul_assoc {K G₀ a b c : ℝ} (hG₀ : G₀ ≠ 0) :
    K * (a * b * c) = K / G₀ * (G₀ * a * b * c) := by
  field_simp [hG₀]

private theorem kernel_pochhammer_thm1_wrapper {u₁ u₂ l₁ l₂ B K targetVal : ℝ}
    {targetTerm : ℕ → ℝ}
    (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, l₂ + 1 + m ≠ 0)
    (hbase : gammaKernelSum u₁ u₂ l₁ l₂ = B)
    (hval : targetVal =
      K * (Real.Gamma (l₁ + 2) * Real.Gamma (l₂ + 1) /
        (Real.Gamma u₁ * Real.Gamma u₂) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer u₁ j * pochhammer ((l₁ - u₂) / 2) j *
          pochhammer ((l₁ + 1 - u₂) / 2) j * pochhammer (l₂ - u₂) j *
          pochhammer (l₁ - u₁) j /
          (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 2) j *
            pochhammer ((l₁ + l₂ - u₁ - u₂) / 2) j *
            pochhammer ((l₁ + 2) / 2) j * pochhammer ((l₁ + 3) / 2) j *
            pochhammer (l₂ + 1) j)) *
        (thm1KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))))) :
    HasSum targetTerm targetVal := by
  let G₀ := gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0
  have hG₀ : G₀ ≠ 0 := gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂
  have hpoch := gammaKernelSum_pochhammer_thm1 hs hu₁ hu₂ hl₁ hl₂
  rw [hbase] at hpoch
  have hsum : (K / G₀) * B = targetVal := by
    rw [hval]
    have gu₁ := gamma_ne_zero_of_add hu₁
    have gu₂ := gamma_ne_zero_of_add hu₂
    have gl₁ := gamma_ne_zero_of_add hl₁
    have gl₂ := gamma_ne_zero_of_add hl₂
    dsimp only [G₀]
    rw [gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    field_simp [gu₁, gu₂, gl₁, gl₂]
  rw [← hsum]
  refine (hpoch.mul_left (K / G₀)).congr_fun fun j ↦ ?_
  rw [hterm j]
  exact mul_eq_div_mul_assoc hG₀

/-! ### Ramanujan binomial-to-Pochhammer summand rewrite -/

private theorem ramanujan_hypergeom_factor_eq (n : ℕ) :
    ((4 * n).factorial : ℝ) / (((n.factorial : ℝ) ^ 4) * (396 : ℝ) ^ (4 * n)) =
      (1 / 96059601 : ℝ) ^ n * hyperPochhammer [1 / 4, 1 / 2, 3 / 4] [1, 1, 1] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac4 : ((4 * (n + 1)).factorial : ℝ) =
        ((4 * (n : ℝ) + 1) * (4 * n + 2) * (4 * n + 3) * (4 * n + 4)) *
          ((4 * n).factorial : ℝ) := by
      have h4 : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by omega
      rw [h4, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : (((n + 1).factorial : ℝ) ^ 4) = ((n : ℝ) + 1) ^ 4 * (n.factorial : ℝ) ^ 4 := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h396 : (396 : ℝ) ^ (4 * (n + 1)) = (256 * 96059601) * (396 : ℝ) ^ (4 * n) := by
      rw [show 4 * (n + 1) = 4 * n + 4 by omega, pow_add]; norm_num; ring
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hrat :
        ((4 * (n : ℝ) + 1) * (4 * n + 2) * (4 * n + 3) * (4 * n + 4)) /
            (((n : ℝ) + 1) ^ 4 * (256 * 96059601)) =
          (1 / 96059601 : ℝ) *
            (((1 / 4 + n) * ((1 / 2 + n) * (3 / 4 + n))) /
              ((1 + n) * ((1 + n) * (1 + n)))) := by
      field_simp [hn1]; ring
    rw [hfac4, hfac1, h396, hyperPochhammer_succ, pow_succ (1 / 96059601 : ℝ) n]
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    calc (((4 * (n : ℝ) + 1) * (4 * n + 2) * (4 * n + 3) * (4 * n + 4)) * (4 * n).factorial) /
          (((n + 1) ^ 4 * (n.factorial : ℝ) ^ 4) * (256 * 96059601 * 396 ^ (4 * n)))
        = (((4 * (n : ℝ) + 1) * (4 * n + 2) * (4 * n + 3) * (4 * n + 4)) /
            (((n : ℝ) + 1) ^ 4 * (256 * 96059601))) *
          (((4 * n).factorial : ℝ) / (((n.factorial : ℝ) ^ 4) * (396 : ℝ) ^ (4 * n))) := by
          simp only [div_mul_div_comm]; congr 1; ring
      _ = _ := by rw [hrat, ih]; ring

/-- Rewrite of Ramanujan's classical factorial summand into rising-factorial `ramanujanTypeTerm`
form with parameter tuple `(1/96059601; 1/4, 1/2, 3/4; 1, 1, 1; 26390, 1103)`. -/
theorem ramanujan_binomial_eq_ramanujanTypeTerm (n : ℕ) :
    (((4 * n).factorial : ℝ) * (1103 + 26390 * (n : ℝ))) /
        (((n.factorial : ℝ) ^ 4) * (396 : ℝ) ^ (4 * n)) =
      ramanujanTypeTerm (1 / 96059601) (1 / 4) (1 / 2) (3 / 4) 1 1 1 26390 1103 n := by
  rw [ramanujanTypeTerm_def, mul_div_right_comm, ramanujan_hypergeom_factor_eq]
  ring

/-! ### First bivariate hypergeometric family (`thm1Input`, rate `-1/4`) -/

/-- Primary `n`-shift Zeilberger difference equation for `thm1Input`. -/
theorem thm1_wz1 {a b c d e f n : ℝ} {k : ℕ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : a + f + k ≠ 0) (hbe : b + e + k ≠ 0) :
    thm1P1 b c d e f n a * thm1Input b c d e f (n + 1) k a +
        thm1P2 b c d e f n a * thm1Input b c d e f n k a =
      thm1R b c d e f n (k + 1) a * thm1Input b c d e f n (k + 1) a -
        thm1R b c d e f n k a * thm1Input b c d e f n k a := by
  have ha' := ne_neg_nat_of_add_ne_zero ha
  have hb' := ne_neg_nat_of_add_ne_zero hb
  have hna' := ne_neg_nat_of_add_ne_zero hna
  have hn' := ne_neg_nat_of_add_ne_zero hn
  let P := Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma a * Real.Gamma b)
  let T := gammaKernelTerm (a + f) (b + e) (n + a + d + 1) (n + c + 1) k
  have hFn1 : thm1Input b c d e f (n + 1) k a = (n + a) * n * (P * T) := by
    rw [thm1Input_def,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e d c ha' hb'
        (shift_ne_neg_nat hna 1 (by push_cast; ring))
        (shift_ne_neg_nat hn 1 (by push_cast; ring)) k,
      show n + 1 + a = (n + a) + 1 by ring, Real.Gamma_add_one (by simpa using hna 0),
      Real.Gamma_add_one (by simpa using hn 0),
      show (n + a) + 1 + d = n + a + d + 1 by ring, show n + 1 + c = n + c + 1 by ring]
    dsimp only [P, T]; ring
  have hFn0 : thm1Input b c d e f n k a = (n + a + d + k) * (n + c + k) * (P * T) := by
    rw [thm1Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c ha' hb' hna' hn' k,
      ← mul_gammaKernelTerm_add_l1 (a + f) (b + e) (n + a + d) (n + c) k,
      ← mul_gammaKernelTerm_add_l2 (a + f) (b + e) (n + a + d + 1) (n + c) k]
    dsimp only [P, T]; ring
  have hFk1 : thm1Input b c d e f n (k + 1) a = (a + f + k) * (b + e + k) * (P * T) := by
    rw [thm1Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c ha' hb' hna' hn' (k + 1),
      gammaKernelTerm_succ haf hbe]
    dsimp only [P, T]; ring
  have hpoly :
      thm1P1 b c d e f n a * ((n + a) * n) +
          thm1P2 b c d e f n a * ((n + a + d + k) * (n + c + k)) =
        thm1R b c d e f n (k + 1) a * ((a + f + k) * (b + e + k)) -
          thm1R b c d e f n k a * ((n + a + d + k) * (n + c + k)) := by
    rw [thm1P1_def, thm1P2_def, thm1R_def, thm1R_def, Nat.cast_succ]; ring
  rw [hFn1, hFn0, hFk1]
  linear_combination (P * T) * hpoly

/-- Secondary `a`-shift Zeilberger difference equation for `thm1Input`. -/
theorem thm1_wz2 {a b c d e f n : ℝ} {k : ℕ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : a + f + k ≠ 0) (hbe : b + e + k ≠ 0) :
    thm1P3 b d e n a * thm1Input b c d e f n k (a + 1) +
        thm1P4 c f n a * thm1Input b c d e f n k a =
      thm1Rcal c n (k + 1) a * thm1Input b c d e f n (k + 1) a -
        thm1Rcal c n k a * thm1Input b c d e f n k a := by
  have ha' := ne_neg_nat_of_add_ne_zero ha
  have hb' := ne_neg_nat_of_add_ne_zero hb
  have hna' := ne_neg_nat_of_add_ne_zero hna
  have hn' := ne_neg_nat_of_add_ne_zero hn
  let P := Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma a * Real.Gamma b)
  let T := gammaKernelTerm (a + f) (b + e) (n + a + d + 1) (n + c + 1) k
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hFa1 : thm1P3 b d e n a * thm1Input b c d e f n k (a + 1) =
      (b - d + e - n - a) * (n + a) * (n + c + k) * (a + f + k) * (P * T) := by
    rw [thm1Input_def,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e d c
        (shift_ne_neg_nat ha 1 (by push_cast; ring)) hb'
        (shift_ne_neg_nat hna 1 (by push_cast; ring)) hn' k,
      show n + (a + 1) = (n + a) + 1 by ring, Real.Gamma_add_one (by simpa using hna 0),
      Real.Gamma_add_one ha0, show a + 1 + f = (a + f) + 1 by ring,
      show (n + a) + 1 + d = n + a + d + 1 by ring,
      ← mul_gammaKernelTerm_add_l2 ((a + f) + 1) (b + e) (n + a + d + 1) (n + c) k,
      gammaKernelTerm_add_u1 haf, thm1P3_def]
    have ga := gamma_ne_zero_of_add ha
    have gb := gamma_ne_zero_of_add hb
    dsimp only [P, T]; field_simp [ha0, ga, gb]
  have hFn0 : thm1Input b c d e f n k a = (n + a + d + k) * (n + c + k) * (P * T) := by
    rw [thm1Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c ha' hb' hna' hn' k,
      ← mul_gammaKernelTerm_add_l1 (a + f) (b + e) (n + a + d) (n + c) k,
      ← mul_gammaKernelTerm_add_l2 (a + f) (b + e) (n + a + d + 1) (n + c) k]
    dsimp only [P, T]; ring
  have hFk1 : thm1Input b c d e f n (k + 1) a = (a + f + k) * (b + e + k) * (P * T) := by
    rw [thm1Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c ha' hb' hna' hn' (k + 1),
      gammaKernelTerm_succ haf hbe]
    dsimp only [P, T]; ring
  have hpoly :
      (b - d + e - n - a) * (n + a) * (n + c + k) * (a + f + k) +
          thm1P4 c f n a * ((n + a + d + k) * (n + c + k)) =
        thm1Rcal c n (k + 1) a * ((a + f + k) * (b + e + k)) -
          thm1Rcal c n k a * ((n + a + d + k) * (n + c + k)) := by
    rw [thm1P4_def, thm1Rcal_def, thm1Rcal_def, Nat.cast_succ]; ring
  rw [hFa1, hFn0, hFk1]
  linear_combination (P * T) * hpoly

/-- Pattern-`(1, 1)` bivariate WZ series acceleration for `thm1Input` with rate `-1/4`. -/
theorem thm1_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : ∀ m : ℕ, a + f + m ≠ 0) (hbe : ∀ m : ℕ, b + e + m ≠ 0)
    (hcf : a - c + f - n ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          wzG6 (thm1P1 b c d e f) (thm1P2 b c d e f) (thm1P3 b d e) (thm1P4 c f)
            (n + i) (a + i)) *
          wzG5 (thm1P1 b c d e f) (thm1P2 b c d e f)
            (fun m α ↦ thm1R b c d e f m 0 α * thm1Input b c d e f m 0 α)
            (thm1P4 c f)
            (fun m α ↦ thm1Rcal c m 0 α * thm1Input b c d e f m 0 α)
            (n + j) (a + j))
      (inputSum (thm1Input b c d e f) n a) := by
  let u₁ := a + f; let u₂ := b + e; let l₁ := n + a + d; let l₂ := n + c
  let P : ℕ → ℝ := fun i ↦
    Real.Gamma (n + i + (a + i)) * Real.Gamma (n + i) / (Real.Gamma (a + i) * Real.Gamma b)
  have hP0 : P 0 = Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma a * Real.Gamma b) := by simp [P]
  have hf₀ : inputSum (thm1Input b c d e f) n a = P 0 * gammaKernelSum u₁ u₂ l₁ l₂ := by
    rw [inputSum_def, hP0]; simp_rw [thm1Input_def]
    exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e d c
      (ne_neg_nat_of_add_ne_zero ha) (ne_neg_nat_of_add_ne_zero hb)
      (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hn)
  have hP_ne : ∀ i : ℕ, P i ≠ 0 := fun i ↦
    div_ne_zero
      (mul_ne_zero (gamma_ne_zero_of_shift hna (2 * i) (by push_cast; ring))
        (gamma_ne_zero_of_shift hn i rfl))
      (mul_ne_zero (gamma_ne_zero_of_shift ha i rfl) (gamma_ne_zero_of_add hb))
  rw [hf₀]
  refine ((gammaKernelSum_hasSum_thm1 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁) (l₂ := l₂)
    (by dsimp [u₁, u₂, l₁, l₂]; linarith) haf hbe).mul_left (P 0)).congr_fun fun m ↦ ?_
  refine scale_traj_term_eq hP_ne (fun i ↦ ?_) ?_
  · have hai : a + (i : ℝ) ≠ 0 := ha i
    have hni : n + (i : ℝ) ≠ 0 := hn i
    have hnai0 : n + (i : ℝ) + (a + i) ≠ 0 := by
      simpa [show n + (i : ℝ) + (a + i) = n + a + ((2 * i : ℕ) : ℝ) by push_cast; ring] using
        hna (2 * i)
    have hnai1 : n + (i : ℝ) + (a + i) + 1 ≠ 0 := by
      simpa [show n + (i : ℝ) + (a + i) + 1 = n + a + ((2 * i + 1 : ℕ) : ℝ) by push_cast; ring]
        using hna (2 * i + 1)
    have hPratio : P i / P (i + 1) =
        (a + i) / (((n + i) * (n + i + (a + i))) * (n + i + (a + i) + 1)) := by
      dsimp only [P]
      rw [Nat.cast_succ,
        show n + ((i : ℝ) + 1) + (a + ((i : ℝ) + 1)) = (n + i + (a + i) + 1) + 1 by ring,
        Real.Gamma_add_one hnai1,
        show n + (i : ℝ) + (a + i) + 1 = (n + i + (a + i)) + 1 by ring,
        show n + ((i : ℝ) + 1) = (n + i) + 1 by ring,
        show a + ((i : ℝ) + 1) = (a + i) + 1 by ring,
        Real.Gamma_add_one hnai0, Real.Gamma_add_one hni, Real.Gamma_add_one hai]
      have g1 := gamma_ne_zero_of_shift hna (2 * i) (y := n + i + (a + i)) (by push_cast; ring)
      have g2 := gamma_ne_zero_of_shift hn i (y := n + i) rfl
      have g3 := gamma_ne_zero_of_shift ha i (y := a + i) rfl
      have g4 := gamma_ne_zero_of_add hb
      field_simp [hai, hni, hnai0, hnai1, g1, g2, g3, g4]
    exact thm123_wzG6_eq u₁ u₂ l₁ l₂ i hPratio hcf
      (by rw [thm1P1_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [thm1P2_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [thm1P3_def]; dsimp [u₂, l₁]; ring)
      (by rw [thm1P4_def]; ring)
  · have hm_ne : n + (m : ℝ) ≠ 0 := hn m
    have hma_ne : n + (m : ℝ) + (a + m) ≠ 0 := by
      simpa [show n + (m : ℝ) + (a + m) = n + a + ((2 * m : ℕ) : ℝ) by push_cast; ring] using
        hna (2 * m)
    have hma1_ne : n + (m : ℝ) + 1 + (a + m) ≠ 0 := by
      simpa [show n + (m : ℝ) + 1 + (a + m) = n + a + ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring]
        using hna (2 * m + 1)
    let Tm := gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 + 2 * m) (l₂ + 1 + m) 0
    have hInp0 : thm1Input b c d e f (n + m) 0 (a + m) =
        (l₁ + 2 * m) * (l₁ + 2 * m + 1) * (l₂ + m) * (P m * Tm) := by
      rw [thm1Input_def,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e d c
          (shift_ne_neg_nat ha m rfl) (ne_neg_nat_of_add_ne_zero hb)
          (shift_ne_neg_nat hna (2 * m) (by push_cast; ring)) (shift_ne_neg_nat hn m rfl) 0,
        show a + (m : ℝ) + f = u₁ + m by dsimp [u₁]; ring,
        show n + (m : ℝ) + (a + m) + d = l₁ + 2 * m by dsimp [l₁]; ring,
        show n + (m : ℝ) + c = l₂ + m by dsimp [l₂]; ring]
      exact mul_gammaKernelTerm_zero_l12_l21 (P m) u₁ u₂ l₁ l₂ m
    have hInp1 : thm1Input b c d e f (n + m + 1) 0 (a + m) =
        ((n + m) * (n + m + (a + m))) * (l₁ + 2 * m + 1) * (P m * Tm) := by
      rw [thm1Input_def,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e d c
          (shift_ne_neg_nat ha m rfl) (ne_neg_nat_of_add_ne_zero hb)
          (shift_ne_neg_nat hna (2 * m + 1) (by push_cast; ring))
          (shift_ne_neg_nat hn (m + 1) (by push_cast; ring)) 0,
        show n + (m : ℝ) + 1 + (a + m) = (n + m + (a + m)) + 1 by ring,
        Real.Gamma_add_one hma_ne, Real.Gamma_add_one hm_ne,
        show a + (m : ℝ) + f = u₁ + m by dsimp [u₁]; ring,
        show (n + (m : ℝ) + (a + m)) + 1 + d = l₁ + 2 * m + 1 by dsimp [l₁]; ring,
        show n + (m : ℝ) + 1 + c = l₂ + 1 + m by dsimp [l₂]; ring,
        show ((n + m + (a + m)) * Real.Gamma (n + m + (a + m))) * ((n + m) * Real.Gamma (n + m)) /
            (Real.Gamma (a + m) * Real.Gamma b) = ((n + m) * (n + m + (a + m))) * P m by
          dsimp [P]; ring]
      exact mul_gammaKernelTerm_zero_l11 ((n + m) * (n + m + (a + m))) (P m) u₁ u₂ l₁ l₂ m
    let Qm := ((l₁ + 2 * m) + (l₂ + m) - u₂ - 1) *
        ((l₁ + 2 * m) + (l₂ + m) - (u₁ + m) - u₂) -
      ((l₁ + 2 * m) - u₂) * ((l₂ + m) - u₂)
    have hQm_eq : thm1R b c d e f (n + m) 0 (a + m) =
        -((n + m) * (n + m + (a + m))) * Qm := by
      rw [thm1R_eq_kernel,
        show (n + (m : ℝ)) + (a + m) + d = l₁ + 2 * m by dsimp [l₁]; ring,
        show (n + (m : ℝ)) + c = l₂ + m by dsimp [l₂]; ring,
        show (a + (m : ℝ)) + f = u₁ + m by dsimp [u₁]; ring]
      dsimp only [u₂, Qm]; ring
    exact thm123_wzG5_eq u₁ u₂ l₁ l₂ Qm m (mul_ne_zero hm_ne hma_ne) hcf hma1_ne
      (by rw [thm1P2_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [hInp0, hQm_eq]; ring)
      (by rw [thm1P1_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [hInp1, thm1Rcal_def]; simp only [Nat.cast_zero]; dsimp [l₂]; ring)
      (by rw [thm1P4_def]; ring)
      (thm123_kernelPoly_eq u₁ u₂ l₁ l₂ m)

/-- Explicit rising-factorial series evaluation for `thm1Input` with convergence rate `-1/4`. -/
theorem thm1_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + d + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (a + f) (b + e) (n + a + d) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 2) * Real.Gamma (n + c + 1) /
        (Real.Gamma (a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer ((n + a + d - b - e) / 2) j *
          pochhammer ((n + a + d + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + d - f) j /
          (pochhammer ((2 * n + c + d - b - e - f - 1) / 2) j *
            pochhammer ((2 * n + c + d - b - e - f) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (a + f) (b + e) (n + a + d) (n + c) j /
          ((2 * n + c + d - b - e - f - 1 + 2 * j) *
            (2 * n + c + d - b - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  refine kernel_pochhammer_thm1_wrapper (u₁ := a + f) (u₂ := b + e) (l₁ := n + a + d)
    (l₂ := n + c) (by linarith) hu₁ hu₂ hl₁ hl₂ hbase hval fun j ↦ ?_
  rw [hterm j,
    show n + a + d - (b + e) = n + a + d - b - e by ring,
    show n + a + d + 1 - (b + e) = n + a + d + 1 - b - e by ring,
    show n + c - (b + e) = n + c - b - e by ring,
    show n + a + d - (a + f) = n + d - f by ring,
    show n + a + d + (n + c) - (a + f) - (b + e) = 2 * n + c + d - b - e - f by ring]

/-! ### Second bivariate hypergeometric family (`thm2Input`, rate `-1/4`) -/

/-- Primary `n`-shift Zeilberger difference equation for `thm2Input`. -/
theorem thm2_wz1 {a b c d e f n : ℝ} {k : ℕ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : a + f + k ≠ 0) (hbe : b + e + k ≠ 0) :
    thm2P1 b c d e f n a * thm2Input b c d e f (n + 1) k a +
        thm2P2 b c d e f n a * thm2Input b c d e f n k a =
      thm2R b c d e f n (k + 1) a * thm2Input b c d e f n (k + 1) a -
        thm2R b c d e f n k a * thm2Input b c d e f n k a := by
  have ha' := ne_neg_nat_of_add_ne_zero ha
  have hb' := ne_neg_nat_of_add_ne_zero hb
  have hn' := ne_neg_nat_of_add_ne_zero hn
  have hn1 := shift_ne_neg_nat hn 1 (y := n + 1) (by push_cast; ring)
  let P := Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)
  let T := gammaKernelTerm (a + f) (b + e) (n + a + d + 1) (n + c + 1) k
  have hFn1 : thm2Input b c d e f (n + 1) k a = n ^ 2 * (P * T) := by
    rw [thm2Input_def, show (k : ℝ) + d + a = k + (d + a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + a) c ha' hb' hn1 hn1 k,
      Real.Gamma_add_one (by simpa using hn 0),
      show n + 1 + (d + a) = n + a + d + 1 by ring, show n + 1 + c = n + c + 1 by ring]
    dsimp only [P, T]; ring
  have hFn0 : thm2Input b c d e f n k a = (n + a + d + k) * (n + c + k) * (P * T) := by
    rw [thm2Input_def, show (k : ℝ) + d + a = k + (d + a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + a) c ha' hb' hn' hn' k,
      show n + (d + a) = n + a + d by ring,
      ← mul_gammaKernelTerm_add_l1 (a + f) (b + e) (n + a + d) (n + c) k,
      ← mul_gammaKernelTerm_add_l2 (a + f) (b + e) (n + a + d + 1) (n + c) k]
    dsimp only [P, T]; ring
  have hFk1 : thm2Input b c d e f n (k + 1) a = (a + f + k) * (b + e + k) * (P * T) := by
    rw [thm2Input_def, show ((k + 1 : ℕ) : ℝ) + d + a = (k + 1 : ℕ) + (d + a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + a) c ha' hb' hn' hn' (k + 1),
      show n + (d + a) = n + a + d by ring, gammaKernelTerm_succ haf hbe]
    dsimp only [P, T]; ring
  have hpoly :
      thm2P1 b c d e f n a * n ^ 2 +
          thm2P2 b c d e f n a * ((n + a + d + k) * (n + c + k)) =
        thm2R b c d e f n (k + 1) a * ((a + f + k) * (b + e + k)) -
          thm2R b c d e f n k a * ((n + a + d + k) * (n + c + k)) := by
    rw [thm2P1_def, thm2P2_def, thm2R_def, thm2R_def, Nat.cast_succ]; ring
  rw [hFn1, hFn0, hFk1]
  linear_combination (P * T) * hpoly

/-- Secondary `a`-shift Zeilberger difference equation for `thm2Input`. -/
theorem thm2_wz2 {a b c d e f n : ℝ} {k : ℕ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : a + f + k ≠ 0) (hbe : b + e + k ≠ 0) :
    thm2P3 b d e n a * thm2Input b c d e f n k (a + 1) +
        thm2P4 c f n a * thm2Input b c d e f n k a =
      thm2Rcal c n (k + 1) a * thm2Input b c d e f n (k + 1) a -
        thm2Rcal c n k a * thm2Input b c d e f n k a := by
  have ha' := ne_neg_nat_of_add_ne_zero ha
  have hb' := ne_neg_nat_of_add_ne_zero hb
  have hn' := ne_neg_nat_of_add_ne_zero hn
  let P := Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b)
  let T := gammaKernelTerm (a + f) (b + e) (n + a + d + 1) (n + c + 1) k
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hFa1 : thm2P3 b d e n a * thm2Input b c d e f n k (a + 1) =
      (-a + b - d + e - n) * (n + c + k) * (a + f + k) * (P * T) := by
    rw [thm2Input_def, show (k : ℝ) + d + (a + 1) = k + (d + a + 1) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + a + 1) c
        (shift_ne_neg_nat ha 1 (by push_cast; ring)) hb' hn' hn' k,
      Real.Gamma_add_one ha0, show a + 1 + f = (a + f) + 1 by ring,
      show n + (d + a + 1) = n + a + d + 1 by ring,
      ← mul_gammaKernelTerm_add_l2 ((a + f) + 1) (b + e) (n + a + d + 1) (n + c) k,
      gammaKernelTerm_add_u1 haf, thm2P3_def]
    have ga := gamma_ne_zero_of_add ha
    have gb := gamma_ne_zero_of_add hb
    dsimp only [P, T]; field_simp [ha0, ga, gb]
  have hFn0 : thm2Input b c d e f n k a = (n + a + d + k) * (n + c + k) * (P * T) := by
    rw [thm2Input_def, show (k : ℝ) + d + a = k + (d + a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + a) c ha' hb' hn' hn' k,
      show n + (d + a) = n + a + d by ring,
      ← mul_gammaKernelTerm_add_l1 (a + f) (b + e) (n + a + d) (n + c) k,
      ← mul_gammaKernelTerm_add_l2 (a + f) (b + e) (n + a + d + 1) (n + c) k]
    dsimp only [P, T]; ring
  have hFk1 : thm2Input b c d e f n (k + 1) a = (a + f + k) * (b + e + k) * (P * T) := by
    rw [thm2Input_def, show ((k + 1 : ℕ) : ℝ) + d + a = (k + 1 : ℕ) + (d + a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + a) c ha' hb' hn' hn' (k + 1),
      show n + (d + a) = n + a + d by ring, gammaKernelTerm_succ haf hbe]
    dsimp only [P, T]; ring
  have hpoly :
      (-a + b - d + e - n) * (n + c + k) * (a + f + k) +
          thm2P4 c f n a * ((n + a + d + k) * (n + c + k)) =
        thm2Rcal c n (k + 1) a * ((a + f + k) * (b + e + k)) -
          thm2Rcal c n k a * ((n + a + d + k) * (n + c + k)) := by
    rw [thm2P4_def, thm2Rcal_def, thm2Rcal_def, Nat.cast_succ]; ring
  rw [hFa1, hFn0, hFk1]
  linear_combination (P * T) * hpoly

/-- Pattern-`(1, 1)` bivariate WZ series acceleration for `thm2Input` with rate `-1/4`. -/
theorem thm2_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hn : ∀ m : ℕ, n + m ≠ 0)
    (haf : ∀ m : ℕ, a + f + m ≠ 0) (hbe : ∀ m : ℕ, b + e + m ≠ 0)
    (hcf : a - c + f - n ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          wzG6 (thm2P1 b c d e f) (thm2P2 b c d e f) (thm2P3 b d e) (thm2P4 c f)
            (n + i) (a + i)) *
          wzG5 (thm2P1 b c d e f) (thm2P2 b c d e f)
            (fun m α ↦ thm2R b c d e f m 0 α * thm2Input b c d e f m 0 α)
            (thm2P4 c f)
            (fun m α ↦ thm2Rcal c m 0 α * thm2Input b c d e f m 0 α)
            (n + j) (a + j))
      (inputSum (thm2Input b c d e f) n a) := by
  let u₁ := a + f; let u₂ := b + e; let l₁ := n + a + d; let l₂ := n + c
  let P : ℕ → ℝ := fun i ↦
    Real.Gamma (n + i) * Real.Gamma (n + i) / (Real.Gamma (a + i) * Real.Gamma b)
  have hP0 : P 0 = Real.Gamma n * Real.Gamma n / (Real.Gamma a * Real.Gamma b) := by simp [P]
  have hf₀ : inputSum (thm2Input b c d e f) n a = P 0 * gammaKernelSum u₁ u₂ l₁ l₂ := by
    rw [inputSum_def, hP0]
    have heq : ∀ k : ℕ, thm2Input b c d e f n k a =
        shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
          (shiftedPochhammer n (k + (d + a)) * shiftedPochhammer n (k + c)) := fun k ↦ by
      rw [thm2Input_def, show (k : ℝ) + d + a = k + (d + a) by ring]
    simp_rw [heq]
    rw [tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e (d + a) c
      (ne_neg_nat_of_add_ne_zero ha) (ne_neg_nat_of_add_ne_zero hb)
      (ne_neg_nat_of_add_ne_zero hn) (ne_neg_nat_of_add_ne_zero hn),
      show n + (d + a) = l₁ by dsimp [l₁]; ring]
  have hP_ne : ∀ i : ℕ, P i ≠ 0 := fun i ↦
    div_ne_zero
      (mul_ne_zero (gamma_ne_zero_of_shift hn i rfl) (gamma_ne_zero_of_shift hn i rfl))
      (mul_ne_zero (gamma_ne_zero_of_shift ha i rfl) (gamma_ne_zero_of_add hb))
  rw [hf₀]
  refine ((gammaKernelSum_hasSum_thm1 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁) (l₂ := l₂)
    (by dsimp [u₁, u₂, l₁, l₂]; linarith) haf hbe).mul_left (P 0)).congr_fun fun m ↦ ?_
  refine scale_traj_term_eq hP_ne (fun i ↦ ?_) ?_
  · have hai : a + (i : ℝ) ≠ 0 := ha i
    have hni : n + (i : ℝ) ≠ 0 := hn i
    have hPratio : P i / P (i + 1) = (a + i) / ((n + i) ^ 2 * 1) := by
      dsimp only [P]
      rw [Nat.cast_succ, show n + ((i : ℝ) + 1) = (n + i) + 1 by ring,
        show a + ((i : ℝ) + 1) = (a + i) + 1 by ring,
        Real.Gamma_add_one hni, Real.Gamma_add_one hai]
      have g1 := gamma_ne_zero_of_shift hn i (y := n + i) rfl
      have g2 := gamma_ne_zero_of_shift ha i (y := a + i) rfl
      have g3 := gamma_ne_zero_of_add hb
      field_simp [hai, hni, g1, g2, g3]
    exact thm123_wzG6_eq u₁ u₂ l₁ l₂ i hPratio hcf
      (by rw [thm2P1_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [thm2P2_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [thm2P3_def]; dsimp [u₂, l₁]; ring)
      (by rw [thm2P4_def]; ring)
  · have hm_ne : n + (m : ℝ) ≠ 0 := hn m
    have hn_m := shift_ne_neg_nat hn m (y := n + m) rfl
    have hn_m1 := shift_ne_neg_nat hn (m + 1) (y := n + m + 1) (by push_cast; ring)
    let Tm := gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 + 2 * m) (l₂ + 1 + m) 0
    have hInp0 : thm2Input b c d e f (n + m) 0 (a + m) =
        (l₁ + 2 * m) * (l₁ + 2 * m + 1) * (l₂ + m) * (P m * Tm) := by
      rw [thm2Input_def, show ((0 : ℕ) : ℝ) + d + (a + m) = (0 : ℕ) + (d + (a + m)) by ring,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + (a + m)) c
          (shift_ne_neg_nat ha m rfl) (ne_neg_nat_of_add_ne_zero hb) hn_m hn_m 0,
        show a + (m : ℝ) + f = u₁ + m by dsimp [u₁]; ring,
        show n + (m : ℝ) + (d + (a + m)) = l₁ + 2 * m by dsimp [l₁]; ring,
        show n + (m : ℝ) + c = l₂ + m by dsimp [l₂]; ring]
      exact mul_gammaKernelTerm_zero_l12_l21 (P m) u₁ u₂ l₁ l₂ m
    have hInp1 : thm2Input b c d e f (n + m + 1) 0 (a + m) =
        (n + m) ^ 2 * (l₁ + 2 * m + 1) * (P m * Tm) := by
      rw [thm2Input_def, show ((0 : ℕ) : ℝ) + d + (a + m) = (0 : ℕ) + (d + (a + m)) by ring,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e (d + (a + m)) c
          (shift_ne_neg_nat ha m rfl) (ne_neg_nat_of_add_ne_zero hb) hn_m1 hn_m1 0,
        Real.Gamma_add_one hm_ne, show a + (m : ℝ) + f = u₁ + m by dsimp [u₁]; ring,
        show n + (m : ℝ) + 1 + (d + (a + m)) = l₁ + 2 * m + 1 by dsimp [l₁]; ring,
        show n + (m : ℝ) + 1 + c = l₂ + 1 + m by dsimp [l₂]; ring,
        show ((n + m) * Real.Gamma (n + m)) * ((n + m) * Real.Gamma (n + m)) /
            (Real.Gamma (a + m) * Real.Gamma b) = (n + m) ^ 2 * P m by dsimp [P]; ring]
      exact mul_gammaKernelTerm_zero_l11 ((n + m) ^ 2) (P m) u₁ u₂ l₁ l₂ m
    let Qm := ((l₁ + 2 * m) + (l₂ + m) - u₂ - 1) *
        ((l₁ + 2 * m) + (l₂ + m) - (u₁ + m) - u₂) -
      ((l₁ + 2 * m) - u₂) * ((l₂ + m) - u₂)
    have hQm_eq : thm2R b c d e f (n + m) 0 (a + m) = -(n + m) ^ 2 * Qm := by
      rw [thm2R_eq_kernel,
        show (n + (m : ℝ)) + (a + m) + d = l₁ + 2 * m by dsimp [l₁]; ring,
        show (n + (m : ℝ)) + c = l₂ + m by dsimp [l₂]; ring,
        show (a + (m : ℝ)) + f = u₁ + m by dsimp [u₁]; ring]
      dsimp only [u₂, Qm]; ring
    exact thm123_wzG5_eq u₁ u₂ l₁ l₂ Qm m (pow_ne_zero 2 hm_ne) hcf one_ne_zero
      (by rw [thm2P2_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [hInp0, hQm_eq]; ring)
      (by rw [thm2P1_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [hInp1, thm2Rcal_def]; simp only [Nat.cast_zero]; dsimp [l₂]; ring)
      (by rw [thm2P4_def]; ring)
      (thm123_kernelPoly_eq u₁ u₂ l₁ l₂ m)

/-- Explicit rising-factorial series evaluation for `thm2Input` with convergence rate `-1/4`. -/
theorem thm2_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + d + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (a + f) (b + e) (n + a + d) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 2) * Real.Gamma (n + c + 1) /
        (Real.Gamma (a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer ((n + a + d - b - e) / 2) j *
          pochhammer ((n + a + d + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + d - f) j /
          (pochhammer ((2 * n + c + d - b - e - f - 1) / 2) j *
            pochhammer ((2 * n + c + d - b - e - f) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (a + f) (b + e) (n + a + d) (n + c) j /
          ((2 * n + c + d - b - e - f - 1 + 2 * j) *
            (2 * n + c + d - b - e - f + 2 * j))))) :
    HasSum targetTerm targetVal :=
  thm1_hasSum_of_term_eq hs hu₁ hu₂ hl₁ hl₂ hbase hval hterm

/-! ### Third bivariate hypergeometric family (`thm3Input`, rate `-1/4`) -/

/-- Primary `n`-shift Zeilberger difference equation for `thm3Input`. -/
theorem thm3_wz1 {a b c d e f n : ℝ} {k : ℕ}
    (hd : ∀ m : ℕ, d + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hda : d + a + k ≠ 0) (hbe : b + e + k ≠ 0) :
    thm3P1 b c d e f n a * thm3Input b c d e f (n + 1) k a +
        thm3P2 b c d e f n a * thm3Input b c d e f n k a =
      thm3R b c d e f n (k + 1) a * thm3Input b c d e f n (k + 1) a -
        thm3R b c d e f n k a * thm3Input b c d e f n k a := by
  have hd' := ne_neg_nat_of_add_ne_zero hd
  have hb' := ne_neg_nat_of_add_ne_zero hb
  have hna' := ne_neg_nat_of_add_ne_zero hna
  have hn' := ne_neg_nat_of_add_ne_zero hn
  let P := Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma d * Real.Gamma b)
  let T := gammaKernelTerm (d + a) (b + e) (n + a + f + 1) (n + c + 1) k
  have hFn1 : thm3Input b c d e f (n + 1) k a = (n + a) * n * (P * T) := by
    rw [thm3Input_def,
      shiftedPochhammer_quot_eq_gammaKernelTerm a e f c hd' hb'
        (shift_ne_neg_nat hna 1 (by push_cast; ring))
        (shift_ne_neg_nat hn 1 (by push_cast; ring)) k,
      show n + 1 + a = (n + a) + 1 by ring, Real.Gamma_add_one (by simpa using hna 0),
      Real.Gamma_add_one (by simpa using hn 0),
      show (n + a) + 1 + f = n + a + f + 1 by ring, show n + 1 + c = n + c + 1 by ring]
    dsimp only [P, T]; ring
  have hFn0 : thm3Input b c d e f n k a = (n + a + f + k) * (n + c + k) * (P * T) := by
    rw [thm3Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm a e f c hd' hb' hna' hn' k,
      ← mul_gammaKernelTerm_add_l1 (d + a) (b + e) (n + a + f) (n + c) k,
      ← mul_gammaKernelTerm_add_l2 (d + a) (b + e) (n + a + f + 1) (n + c) k]
    dsimp only [P, T]; ring
  have hFk1 : thm3Input b c d e f n (k + 1) a = (d + a + k) * (b + e + k) * (P * T) := by
    rw [thm3Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm a e f c hd' hb' hna' hn' (k + 1),
      gammaKernelTerm_succ hda hbe]
    dsimp only [P, T]; ring
  have hpoly :
      thm3P1 b c d e f n a * ((n + a) * n) +
          thm3P2 b c d e f n a * ((n + a + f + k) * (n + c + k)) =
        thm3R b c d e f n (k + 1) a * ((d + a + k) * (b + e + k)) -
          thm3R b c d e f n k a * ((n + a + f + k) * (n + c + k)) := by
    rw [thm3P1_def, thm3P2_def, thm3R_def, thm3R_def, Nat.cast_succ]; ring
  rw [hFn1, hFn0, hFk1]
  linear_combination (P * T) * hpoly

/-- Secondary `a`-shift Zeilberger difference equation for `thm3Input`. -/
theorem thm3_wz2 {a b c d e f n : ℝ} {k : ℕ}
    (hd : ∀ m : ℕ, d + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hda : d + a + k ≠ 0) (hbe : b + e + k ≠ 0) :
    thm3P3 b e f n a * thm3Input b c d e f n k (a + 1) +
        thm3P4 c d n a * thm3Input b c d e f n k a =
      thm3Rcal c n (k + 1) a * thm3Input b c d e f n (k + 1) a -
        thm3Rcal c n k a * thm3Input b c d e f n k a := by
  have hd' := ne_neg_nat_of_add_ne_zero hd
  have hb' := ne_neg_nat_of_add_ne_zero hb
  have hna' := ne_neg_nat_of_add_ne_zero hna
  have hn' := ne_neg_nat_of_add_ne_zero hn
  let P := Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma d * Real.Gamma b)
  let T := gammaKernelTerm (d + a) (b + e) (n + a + f + 1) (n + c + 1) k
  have hFa1 : thm3Input b c d e f n k (a + 1) =
      (n + a) * (n + c + k) * (d + a + k) * (P * T) := by
    rw [thm3Input_def,
      shiftedPochhammer_quot_eq_gammaKernelTerm (a + 1) e f c hd' hb'
        (shift_ne_neg_nat hna 1 (by push_cast; ring)) hn' k,
      show n + (a + 1) = (n + a) + 1 by ring, Real.Gamma_add_one (by simpa using hna 0),
      show d + (a + 1) = (d + a) + 1 by ring, show (n + a) + 1 + f = n + a + f + 1 by ring,
      ← mul_gammaKernelTerm_add_l2 ((d + a) + 1) (b + e) (n + a + f + 1) (n + c) k,
      gammaKernelTerm_add_u1 hda]
    dsimp only [P, T]; ring
  have hFn0 : thm3Input b c d e f n k a = (n + a + f + k) * (n + c + k) * (P * T) := by
    rw [thm3Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm a e f c hd' hb' hna' hn' k,
      ← mul_gammaKernelTerm_add_l1 (d + a) (b + e) (n + a + f) (n + c) k,
      ← mul_gammaKernelTerm_add_l2 (d + a) (b + e) (n + a + f + 1) (n + c) k]
    dsimp only [P, T]; ring
  have hFk1 : thm3Input b c d e f n (k + 1) a = (d + a + k) * (b + e + k) * (P * T) := by
    rw [thm3Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm a e f c hd' hb' hna' hn' (k + 1),
      gammaKernelTerm_succ hda hbe]
    dsimp only [P, T]; ring
  have hpoly :
      thm3P3 b e f n a * ((n + a) * (n + c + k) * (d + a + k)) +
          thm3P4 c d n a * ((n + a + f + k) * (n + c + k)) =
        thm3Rcal c n (k + 1) a * ((d + a + k) * (b + e + k)) -
          thm3Rcal c n k a * ((n + a + f + k) * (n + c + k)) := by
    rw [thm3P3_def, thm3P4_def, thm3Rcal_def, thm3Rcal_def, Nat.cast_succ]; ring
  rw [hFa1, hFn0, hFk1]
  linear_combination (P * T) * hpoly

/-- Pattern-`(1, 1)` bivariate WZ series acceleration for `thm3Input` with rate `-1/4`. -/
theorem thm3_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + f - b - d - e)
    (hd : ∀ m : ℕ, d + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hda : ∀ m : ℕ, d + a + m ≠ 0) (hbe : ∀ m : ℕ, b + e + m ≠ 0)
    (hcd : a - c + d - n ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          wzG6 (thm3P1 b c d e f) (thm3P2 b c d e f) (thm3P3 b e f) (thm3P4 c d)
            (n + i) (a + i)) *
          wzG5 (thm3P1 b c d e f) (thm3P2 b c d e f)
            (fun m α ↦ thm3R b c d e f m 0 α * thm3Input b c d e f m 0 α)
            (thm3P4 c d)
            (fun m α ↦ thm3Rcal c m 0 α * thm3Input b c d e f m 0 α)
            (n + j) (a + j))
      (inputSum (thm3Input b c d e f) n a) := by
  let u₁ := d + a; let u₂ := b + e; let l₁ := n + a + f; let l₂ := n + c
  let P : ℕ → ℝ := fun i ↦
    Real.Gamma (n + i + (a + i)) * Real.Gamma (n + i) / (Real.Gamma d * Real.Gamma b)
  have hP0 : P 0 = Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma d * Real.Gamma b) := by simp [P]
  have hf₀ : inputSum (thm3Input b c d e f) n a = P 0 * gammaKernelSum u₁ u₂ l₁ l₂ := by
    rw [inputSum_def, hP0]; simp_rw [thm3Input_def]
    exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum a e f c
      (ne_neg_nat_of_add_ne_zero hd) (ne_neg_nat_of_add_ne_zero hb)
      (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hn)
  have hP_ne : ∀ i : ℕ, P i ≠ 0 := fun i ↦
    div_ne_zero
      (mul_ne_zero (gamma_ne_zero_of_shift hna (2 * i) (by push_cast; ring))
        (gamma_ne_zero_of_shift hn i rfl))
      (mul_ne_zero (gamma_ne_zero_of_add hd) (gamma_ne_zero_of_add hb))
  rw [hf₀]
  refine ((gammaKernelSum_hasSum_thm1 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁) (l₂ := l₂)
    (by dsimp [u₁, u₂, l₁, l₂]; linarith) hda hbe).mul_left (P 0)).congr_fun fun m ↦ ?_
  refine scale_traj_term_eq hP_ne (fun i ↦ ?_) ?_
  · have hni : n + (i : ℝ) ≠ 0 := hn i
    have hnai0 : n + (i : ℝ) + (a + i) ≠ 0 := by
      simpa [show n + (i : ℝ) + (a + i) = n + a + ((2 * i : ℕ) : ℝ) by push_cast; ring] using
        hna (2 * i)
    have hnai1 : n + (i : ℝ) + (a + i) + 1 ≠ 0 := by
      simpa [show n + (i : ℝ) + (a + i) + 1 = n + a + ((2 * i + 1 : ℕ) : ℝ) by push_cast; ring]
        using hna (2 * i + 1)
    have hPratio : P i / P (i + 1) =
        1 / (((n + i) * (n + i + (a + i))) * (n + i + (a + i) + 1)) := by
      dsimp only [P]
      rw [Nat.cast_succ,
        show n + ((i : ℝ) + 1) + (a + ((i : ℝ) + 1)) = (n + i + (a + i) + 1) + 1 by ring,
        Real.Gamma_add_one hnai1,
        show n + (i : ℝ) + (a + i) + 1 = (n + i + (a + i)) + 1 by ring,
        show n + ((i : ℝ) + 1) = (n + i) + 1 by ring,
        Real.Gamma_add_one hnai0, Real.Gamma_add_one hni]
      have g1 := gamma_ne_zero_of_shift hna (2 * i) (y := n + i + (a + i)) (by push_cast; ring)
      have g2 := gamma_ne_zero_of_shift hn i (y := n + i) rfl
      have g3 := gamma_ne_zero_of_add hd
      have g4 := gamma_ne_zero_of_add hb
      field_simp [hni, hnai0, hnai1, g1, g2, g3, g4]
    exact thm123_wzG6_eq u₁ u₂ l₁ l₂ i hPratio hcd
      (by rw [thm3P1_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [thm3P2_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [thm3P3_def]; dsimp [u₂, l₁]; ring)
      (by rw [thm3P4_def]; ring)
  · have hm_ne : n + (m : ℝ) ≠ 0 := hn m
    have hma_ne : n + (m : ℝ) + (a + m) ≠ 0 := by
      simpa [show n + (m : ℝ) + (a + m) = n + a + ((2 * m : ℕ) : ℝ) by push_cast; ring] using
        hna (2 * m)
    have hma1_ne : n + (m : ℝ) + 1 + (a + m) ≠ 0 := by
      simpa [show n + (m : ℝ) + 1 + (a + m) = n + a + ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring]
        using hna (2 * m + 1)
    let Tm := gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 + 2 * m) (l₂ + 1 + m) 0
    have hInp0 : thm3Input b c d e f (n + m) 0 (a + m) =
        (l₁ + 2 * m) * (l₁ + 2 * m + 1) * (l₂ + m) * (P m * Tm) := by
      rw [thm3Input_def,
        shiftedPochhammer_quot_eq_gammaKernelTerm (a + m) e f c
          (ne_neg_nat_of_add_ne_zero hd) (ne_neg_nat_of_add_ne_zero hb)
          (shift_ne_neg_nat hna (2 * m) (by push_cast; ring)) (shift_ne_neg_nat hn m rfl) 0,
        show d + (a + (m : ℝ)) = u₁ + m by dsimp [u₁]; ring,
        show n + (m : ℝ) + (a + m) + f = l₁ + 2 * m by dsimp [l₁]; ring,
        show n + (m : ℝ) + c = l₂ + m by dsimp [l₂]; ring]
      exact mul_gammaKernelTerm_zero_l12_l21 (P m) u₁ u₂ l₁ l₂ m
    have hInp1 : thm3Input b c d e f (n + m + 1) 0 (a + m) =
        ((n + m) * (n + m + (a + m))) * (l₁ + 2 * m + 1) * (P m * Tm) := by
      rw [thm3Input_def,
        shiftedPochhammer_quot_eq_gammaKernelTerm (a + m) e f c
          (ne_neg_nat_of_add_ne_zero hd) (ne_neg_nat_of_add_ne_zero hb)
          (shift_ne_neg_nat hna (2 * m + 1) (by push_cast; ring))
          (shift_ne_neg_nat hn (m + 1) (by push_cast; ring)) 0,
        show n + (m : ℝ) + 1 + (a + m) = (n + m + (a + m)) + 1 by ring,
        Real.Gamma_add_one hma_ne, Real.Gamma_add_one hm_ne,
        show d + (a + (m : ℝ)) = u₁ + m by dsimp [u₁]; ring,
        show (n + (m : ℝ) + (a + m)) + 1 + f = l₁ + 2 * m + 1 by dsimp [l₁]; ring,
        show n + (m : ℝ) + 1 + c = l₂ + 1 + m by dsimp [l₂]; ring,
        show ((n + m + (a + m)) * Real.Gamma (n + m + (a + m))) * ((n + m) * Real.Gamma (n + m)) /
            (Real.Gamma d * Real.Gamma b) = ((n + m) * (n + m + (a + m))) * P m by dsimp [P]; ring]
      exact mul_gammaKernelTerm_zero_l11 ((n + m) * (n + m + (a + m))) (P m) u₁ u₂ l₁ l₂ m
    let Qm := ((l₁ + 2 * m) + (l₂ + m) - u₂ - 1) *
        ((l₁ + 2 * m) + (l₂ + m) - (u₁ + m) - u₂) -
      ((l₁ + 2 * m) - u₂) * ((l₂ + m) - u₂)
    have hQm_eq : thm3R b c d e f (n + m) 0 (a + m) =
        -((n + m) * (n + m + (a + m))) * Qm := by
      rw [thm3R_eq_kernel,
        show (n + (m : ℝ)) + (a + m) + f = l₁ + 2 * m by dsimp [l₁]; ring,
        show (n + (m : ℝ)) + c = l₂ + m by dsimp [l₂]; ring,
        show d + (a + (m : ℝ)) = u₁ + m by dsimp [u₁]; ring]
      dsimp only [u₂, Qm]; ring
    exact thm123_wzG5_eq u₁ u₂ l₁ l₂ Qm m (mul_ne_zero hm_ne hma_ne) hcd hma1_ne
      (by rw [thm3P2_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [hInp0, hQm_eq]; ring)
      (by rw [thm3P1_def]; dsimp [u₁, u₂, l₁, l₂]; ring)
      (by rw [hInp1, thm3Rcal_def]; simp only [Nat.cast_zero]; dsimp [l₂]; ring)
      (by rw [thm3P4_def]; ring)
      (thm123_kernelPoly_eq u₁ u₂ l₁ l₂ m)

/-- Explicit rising-factorial series evaluation for `thm3Input` with convergence rate `-1/4`. -/
theorem thm3_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + f - b - d - e)
    (hu₁ : ∀ m : ℕ, d + a + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + f + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (d + a) (b + e) (n + a + f) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + f + 2) * Real.Gamma (n + c + 1) /
        (Real.Gamma (d + a) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (d + a) j * pochhammer ((n + a + f - b - e) / 2) j *
          pochhammer ((n + a + f + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + f - d) j /
          (pochhammer ((2 * n + c + f - b - d - e - 1) / 2) j *
            pochhammer ((2 * n + c + f - b - d - e) / 2) j *
            pochhammer ((n + a + f + 2) / 2) j * pochhammer ((n + a + f + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (d + a) (b + e) (n + a + f) (n + c) j /
          ((2 * n + c + f - b - d - e - 1 + 2 * j) *
            (2 * n + c + f - b - d - e + 2 * j))))) :
    HasSum targetTerm targetVal := by
  refine kernel_pochhammer_thm1_wrapper (u₁ := d + a) (u₂ := b + e) (l₁ := n + a + f)
    (l₂ := n + c) (by linarith) hu₁ hu₂ hl₁ hl₂ hbase hval fun j ↦ ?_
  rw [hterm j,
    show n + a + f - (b + e) = n + a + f - b - e by ring,
    show n + a + f + 1 - (b + e) = n + a + f + 1 - b - e by ring,
    show n + c - (b + e) = n + c - b - e by ring,
    show n + a + f - (d + a) = n + f - d by ring,
    show n + a + f + (n + c) - (d + a) - (b + e) = 2 * n + c + f - b - d - e by ring]

end Papers.arxiv_2505_14392

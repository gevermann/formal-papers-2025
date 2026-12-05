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
# Bivariate Theorem 4 Hypergeometric Acceleration (`thm4Input`, Rate `+1/4`)

This module proves under standard Lean axioms the fourth main bivariate pattern-`(1, 1)`
Wilf–Zeilberger hypergeometric series acceleration (`thm4Input`, convergence rate `+1/4`), together
with its explicit primary and secondary Zeilberger certificates, difference equations, and
rising-factorial series specialization from John M. Campbell, *An iterative approach toward
hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.thm4R`–`Papers.arxiv_2505_14392.thm4P4`: explicit primary and
  secondary Zeilberger certificates and polynomial coefficients for `thm4Input`.
* `Papers.arxiv_2505_14392.thm4_wz1`, `Papers.arxiv_2505_14392.thm4_wz2`,
  `Papers.arxiv_2505_14392.thm4_acceleration`,
  `Papers.arxiv_2505_14392.thm4_hasSum_of_term_eq`: primary and secondary WZ difference
  equations, rate-`+1/4` pattern-`(1, 1)` acceleration, and Pochhammer series for `thm4Input`.

## Source correspondence

* Section 4.2, Theorem 4 (`IterativeV227.tex`, lines 1863–1874): `thm4R`–`thm4P4`, `thm4_wz1`,
  `thm4_wz2`, `thm4_acceleration`, `thm4_hasSum_of_term_eq`.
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
    rw [hy, show x + (i : ℝ) + (q : ℝ) = x + ((i + q : ℕ) : ℝ) by push_cast; ring]
    exact hx (i + q)

private theorem gamma_ne_zero_of_shift {x y : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (i : ℕ)
    (hy : y = x + i) : Real.Gamma y ≠ 0 :=
  Real.Gamma_ne_zero (shift_ne_neg_nat hx i hy)

private theorem gamma_ne_zero_of_add {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) : Real.Gamma x ≠ 0 :=
  Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hx)

private theorem gammaKernelTerm_zero_ne_zero {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + m ≠ 0) (hl₂ : ∀ m : ℕ, l₂ + m ≠ 0) :
    gammaKernelTerm u₁ u₂ l₁ l₂ 0 ≠ 0 := by
  simp only [gammaKernelTerm_def, Nat.cast_zero, add_zero]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (gamma_ne_zero_of_add hu₁) (gamma_ne_zero_of_add hu₂))
      (inv_ne_zero (gamma_ne_zero_of_add hl₁)))
    (inv_ne_zero (gamma_ne_zero_of_add hl₂))

private theorem prod_div_succ_mul {P : ℕ → ℝ} (hP : ∀ i : ℕ, P i ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, P i / P (i + 1)) * P j = P 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ (hP (j + 1)), ih]

private theorem scale_traj_term_eq {B B' P : ℕ → ℝ} {a a' : ℝ} {j : ℕ}
    (hP : ∀ i : ℕ, P i ≠ 0) (hB : ∀ i : ℕ, B' i = (P i / P (i + 1)) * B i)
    (hA : a' = P j * a) :
    (∏ i ∈ Finset.range j, B' i) * a' = P 0 * ((∏ i ∈ Finset.range j, B i) * a) := by
  simp_rw [hB, hA, Finset.prod_mul_distrib]
  rw [show ((∏ i ∈ Finset.range j, P i / P (i + 1)) * ∏ i ∈ Finset.range j, B i) * (P j * a) =
      ((∏ i ∈ Finset.range j, P i / P (i + 1)) * P j) *
        ((∏ i ∈ Finset.range j, B i) * a) by ring, prod_div_succ_mul hP j]

private theorem wzG6_cancel_eq {p₁ p₂ p₃ p₄ : ℝ → ℝ → ℝ}
    {m α numP denP c₄P c₁₄ c₂₃ bNum₁ bNum₂ bDen : ℝ}
    (hc₁₄ : c₁₄ ≠ 0) (hc₂₃ : c₂₃ ≠ 0)
    (hp₁ : -p₁ m α = c₁₄ * bNum₁)
    (hp₂ : p₂ m α = denP * (c₂₃ * bDen))
    (hp₃ : -p₃ (m + 1) α = numP * (c₂₃ * bNum₂))
    (hp₄ : p₄ (m + 1) α = c₄P * c₁₄) :
    wzG6 p₁ p₂ p₃ p₄ m α = (numP / (denP * c₄P)) * ((bNum₁ * bNum₂) / bDen) := by
  rw [wzG6_def, wzG2_def, wzG4_def, hp₁, hp₂, hp₃, hp₄, div_mul_div_comm,
    show (c₁₄ * bNum₁) * (numP * (c₂₃ * bNum₂)) = (c₁₄ * c₂₃) * (numP * (bNum₁ * bNum₂)) by ring,
    show (denP * (c₂₃ * bDen)) * (c₄P * c₁₄) = (c₁₄ * c₂₃) * ((denP * c₄P) * bDen) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hc₁₄ hc₂₃), div_mul_div_comm]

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
  rw [wzG5_def, wzG1_def, wzG2_def, wzG3_def, hp₂, hG₀, hp₁, hGcal₀, hp₄,
    mul_div_mul_left _ _ hcm, mul_assoc c₄ cm, mul_div_mul_left _ _ hc₄, div_mul_div_comm,
    show (c₁₄ * N₂) * (cm * (N₃ * (P * T))) = (c₁₄ * cm) * ((N₂ * N₃) * (P * T)) by ring,
    show (cm * (c₂ * ds)) * c₁₄ = (c₁₄ * cm) * (c₂ * ds) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hc₁₄ hcm), ← add_div, ← add_mul, hpoly,
    show (c₂ * Km) * (P * T) = c₂ * (P * Km * T) by ring, mul_div_mul_left _ _ hc₂]
  ring

private theorem mul_eq_div_mul_assoc {K G₀ a b c : ℝ} (hG₀ : G₀ ≠ 0) :
    K * (a * b * c) = K / G₀ * (G₀ * a * b * c) := by
  field_simp [hG₀]

/-! ### Fourth bivariate hypergeometric family (`thm4Input`, rate `+1/4`) -/

/-- Primary Zeilberger rational certificate `R(n, k, a)` for `thm4Input`. -/
noncomputable def thm4R (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (2 * n * (2 * n + 1) * n / (2 * n - a + k)) *
    (-(3 * n - a + d - b - c - e - f) * (3 * n - a + d - b - c - e - f + 1) *
        (n + d + k - 1) * (2 * n - a + k) -
      (2 * n - a - b - f) * (2 * n - a - c - e) *
        ((3 * n - a + d - b - c - e - f + 1) * (n + d + k - 1) +
          (2 * n + 1 - a - b - f) * (2 * n + 1 - a - c - e)))

/-- Unfolding identity for `thm4R`. -/
theorem thm4R_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm4R b c d e f n k a =
      (2 * n * (2 * n + 1) * n / (2 * n - a + k)) *
        (-(3 * n - a + d - b - c - e - f) * (3 * n - a + d - b - c - e - f + 1) *
            (n + d + k - 1) * (2 * n - a + k) -
          (2 * n - a - b - f) * (2 * n - a - c - e) *
            ((3 * n - a + d - b - c - e - f + 1) * (n + d + k - 1) +
              (2 * n + 1 - a - b - f) * (2 * n + 1 - a - c - e))) := by rfl

/-- Primary `n`-shift polynomial `p₁(n, a)` for `thm4Input`. -/
def thm4P1 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  -(2 * n - a - b - f) * (2 * n - a - c - e) * (2 * n + 1 - a - b - f) *
    (2 * n + 1 - a - c - e) * (n + d - b - f) * (n + d - c - e)

/-- Unfolding identity for `thm4P1`. -/
theorem thm4P1_def (b c d e f : ℝ) (n a : ℝ) :
    thm4P1 b c d e f n a =
      -(2 * n - a - b - f) * (2 * n - a - c - e) * (2 * n + 1 - a - b - f) *
        (2 * n + 1 - a - c - e) * (n + d - b - f) * (n + d - c - e) := by rfl

/-- Primary `n`-shift polynomial `p₂(n, a)` for `thm4Input`. -/
def thm4P2 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  2 * n * (2 * n + 1) * n * (3 * n - a + d - b - c - e - f - 1) *
    (3 * n - a + d - b - c - e - f) * (3 * n - a + d - b - c - e - f + 1)

/-- Unfolding identity for `thm4P2`. -/
theorem thm4P2_def (b c d e f : ℝ) (n a : ℝ) :
    thm4P2 b c d e f n a =
      2 * n * (2 * n + 1) * n * (3 * n - a + d - b - c - e - f - 1) *
        (3 * n - a + d - b - c - e - f) * (3 * n - a + d - b - c - e - f + 1) := by rfl

/-- Secondary `a`-shift Zeilberger certificate `\mathcal{R}(n, k, a)` for `thm4Input`. -/
def thm4Rcal (d : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (n + d + k - 1) * (2 * n - a - 1 + k)

/-- Unfolding identity for `thm4Rcal`. -/
theorem thm4Rcal_def (d : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm4Rcal d n k a = (n + d + k - 1) * (2 * n - a - 1 + k) := by rfl

/-- Secondary `a`-shift polynomial `p₃(n, a)` for `thm4Input`. -/
def thm4P3 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  b + c - d + e + f + a - 3 * n + 2

/-- Unfolding identity for `thm4P3`. -/
theorem thm4P3_def (b c d e f : ℝ) (n a : ℝ) :
    thm4P3 b c d e f n a = b + c - d + e + f + a - 3 * n + 2 := by rfl

/-- Secondary `a`-shift polynomial `p₄(n, a)` for `thm4Input`. -/
def thm4P4 (b c e f : ℝ) (n a : ℝ) : ℝ :=
  (b + f - 2 * n + a + 1) * (c + e - 2 * n + a + 1)

/-- Unfolding identity for `thm4P4`. -/
theorem thm4P4_def (b c e f : ℝ) (n a : ℝ) :
    thm4P4 b c e f n a = (b + f - 2 * n + a + 1) * (c + e - 2 * n + a + 1) := by rfl

private def thm4KernelRPoly (u₁ u₂ l₁ l₂ kr : ℝ) : ℝ :=
  -(l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1) * (l₂ + kr - 1) * (l₁ + kr) -
    (l₁ - u₁) * (l₁ - u₂) *
      ((l₁ + l₂ - u₁ - u₂ + 1) * (l₂ + kr - 1) + (l₁ + 1 - u₁) * (l₁ + 1 - u₂))

private theorem neg_mul6_group (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    -a₁ * a₂ * b₁ * b₂ * c₁ * c₂ = -((a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂)) := by ring

private theorem neg_thm4p1_perm (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    -(-a₁ * a₂ * b₁ * b₂ * c₁ * c₂) = (b₁ * b₂) * (a₁ * a₂ * c₁ * c₂) := by ring

private theorem mul6_perm_p2 (c₁ c₂ c₃ s₁ s₀ s₂ : ℝ) :
    c₁ * c₂ * c₃ * s₁ * s₀ * s₂ = (c₁ * c₂ * c₃) * (s₂ * (s₁ * s₀)) := by ring

private theorem thm4_wz1_poly_core {s A₁ A₂ A₃ U L₁ L₂ : ℝ}
    (step1 : (s - 1) * L₁ - A₁ = -U + (L₂ - 1) * L₁)
    (step2 : s * (L₁ + 1) - A₂ = -U + (L₂ - 1) * (L₁ + 1))
    (step3 : (s + 1) * L₂ - A₃ = -U + (L₁ + 1) * L₂) :
    -(A₁ * A₂ * A₃) + (s - 1) * s * (s + 1) * (L₁ * (L₁ + 1) * L₂) =
      (-s * (s + 1) * L₂ * (L₁ + 1) - A₁ * ((s + 1) * L₂ + A₂)) * U -
        (-s * (s + 1) * (L₂ - 1) * L₁ - A₁ * ((s + 1) * (L₂ - 1) + A₂)) * ((L₁ + 1) * L₂) := by
  linear_combination s * (s + 1) * (L₁ + 1) * L₂ * step1 +
    A₁ * (s + 1) * L₂ * step2 + A₁ * A₂ * step3

private theorem thm4_wz1_poly (u₁ u₂ l₁ l₂ kr : ℝ) :
    -(l₁ - u₁) * (l₁ - u₂) * (l₁ + 1 - u₁) * (l₁ + 1 - u₂) * (l₂ - u₁) * (l₂ - u₂) +
        ((l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₁ + l₂ - u₁ - u₂ + 1)) *
          ((l₁ + kr) * (l₁ + 1 + kr) * (l₂ + kr)) =
      thm4KernelRPoly u₁ u₂ l₁ l₂ (kr + 1) * ((u₁ + kr) * (u₂ + kr)) -
        thm4KernelRPoly u₁ u₂ l₁ l₂ kr * ((l₁ + 1 + kr) * (l₂ + kr)) := by
  have step1 : (l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + kr) - (l₁ - u₁) * (l₁ - u₂) =
      -((u₁ + kr) * (u₂ + kr)) + (l₂ + kr - 1) * (l₁ + kr) := by ring
  have step2 : (l₁ + l₂ - u₁ - u₂) * (l₁ + 1 + kr) - (l₁ + 1 - u₁) * (l₁ + 1 - u₂) =
      -((u₁ + kr) * (u₂ + kr)) + (l₂ + kr - 1) * (l₁ + 1 + kr) := by ring
  have step3 : (l₁ + l₂ - u₁ - u₂ + 1) * (l₂ + kr) - (l₂ - u₁) * (l₂ - u₂) =
      -((u₁ + kr) * (u₂ + kr)) + (l₁ + 1 + kr) * (l₂ + kr) := by ring
  rw [neg_mul6_group]
  simp only [thm4KernelRPoly]
  rw [show l₂ + (kr + 1) - 1 = l₂ + kr by ring, show l₁ + (kr + 1) = l₁ + 1 + kr by ring]
  rw [show l₁ + 1 + kr = (l₁ + kr) + 1 by ring] at step2 step3 ⊢
  generalize l₁ + l₂ - u₁ - u₂ = s at step1 step2 step3 ⊢
  generalize (l₁ - u₁) * (l₁ - u₂) = A₁ at step1 ⊢
  generalize (l₁ + 1 - u₁) * (l₁ + 1 - u₂) = A₂ at step2 ⊢
  generalize (l₂ - u₁) * (l₂ - u₂) = A₃ at step3 ⊢
  generalize (u₁ + kr) * (u₂ + kr) = U at step1 step2 step3 ⊢
  generalize l₁ + kr = L₁ at step1 step2 step3 ⊢
  generalize l₂ + kr = L₂ at step1 step2 step3 ⊢
  exact thm4_wz1_poly_core step1 step2 step3

private theorem thm4_g5_poly (u₁ u₂ l₁ l₂ : ℝ) (m : ℕ) :
    -thm4KernelRPoly u₁ u₂ (l₁ + m) (l₂ + m) 0 * (l₂ + m) +
        ((l₁ - u₁ + m) * (l₁ - u₂ + m) * (l₂ - u₁ + m) * (l₂ - u₂ + m)) * (-(l₂ + m)) =
      (l₁ + l₂ - u₁ - u₂ + 1 + 2 * m) * thm4KernelPoly u₁ u₂ l₁ l₂ m := by
  rw [thm4KernelPoly_def]
  simp only [thm4KernelRPoly, add_zero]
  rw [show l₁ + (m : ℝ) - u₁ = l₁ - u₁ + m by ring, show l₁ + (m : ℝ) - u₂ = l₁ - u₂ + m by ring,
    show l₁ + (m : ℝ) + 1 - u₁ = l₁ + 1 - u₁ + m by ring,
    show l₁ + (m : ℝ) + 1 - u₂ = l₁ + 1 - u₂ + m by ring,
    show l₁ + (m : ℝ) + (l₂ + m) - u₁ - u₂ = l₁ + l₂ - u₁ - u₂ + 2 * m by ring,
    show l₁ + l₂ - u₁ - u₂ + 1 + 2 * (m : ℝ) = (l₁ + l₂ - u₁ - u₂ + 2 * m) + 1 by ring,
    show (l₁ - u₁ + (m : ℝ)) * (l₁ - u₂ + m) * (l₂ - u₁ + m) * (l₂ - u₂ + m) =
      ((l₁ - u₁ + m) * (l₁ - u₂ + m)) * ((l₂ - u₁ + m) * (l₂ - u₂ + m)) by ring]
  have hsub : ((l₁ + l₂ - u₁ - u₂ + 2 * (m : ℝ)) + 1) * (l₂ + m - 1) +
        (l₁ + 1 - u₁ + m) * (l₁ + 1 - u₂ + m) - (l₂ - u₁ + m) * (l₂ - u₂ + m) =
      ((l₁ + l₂ - u₁ - u₂ + 2 * m) + 1) * (l₁ + m) := by ring
  generalize l₁ + l₂ - u₁ - u₂ + 2 * (m : ℝ) = sm at hsub ⊢
  generalize (l₁ - u₁ + (m : ℝ)) * (l₁ - u₂ + m) = A₁
  generalize (l₁ + 1 - u₁ + (m : ℝ)) * (l₁ + 1 - u₂ + m) = A₂ at hsub ⊢
  generalize (l₂ - u₁ + (m : ℝ)) * (l₂ - u₂ + m) = A₃ at hsub ⊢
  linear_combination A₁ * (l₂ + m) * hsub

private theorem thm4R_mul_eq_kernel (b c d e f m α : ℝ) (r : ℕ) (h : 2 * m - α + r ≠ 0) :
    thm4R b c d e f m r α * (2 * m - α + r) =
      (2 * m * (2 * m + 1) * m) * thm4KernelRPoly (b + f) (c + e) (2 * m - α) (m + d) r := by
  rw [thm4R_def, mul_right_comm, div_mul_cancel₀ _ h]
  simp only [thm4KernelRPoly]
  rw [show 2 * m - α + (m + d) - (b + f) - (c + e) = 3 * m - α + d - b - c - e - f by ring,
    show 2 * m - α - (b + f) = 2 * m - α - b - f by ring,
    show 2 * m - α - (c + e) = 2 * m - α - c - e by ring,
    show 2 * m - α + 1 - (b + f) = 2 * m + 1 - α - b - f by ring,
    show 2 * m - α + 1 - (c + e) = 2 * m + 1 - α - c - e by ring]

private theorem thm4_wz1_fn1_norm (n g2n gn gb gc T : ℝ) :
    (2 * n + 1) * (2 * n * g2n) * (n * gn) / (gb * gc) * T =
      2 * n * (2 * n + 1) * n * (g2n * gn / (gb * gc) * T) := by ring

private theorem thm4_wz1_fn0_norm (l1 l1p l2 P T : ℝ) :
    P * (l2 * (l1 * (l1p * T))) = l1 * l1p * l2 * (P * T) := by ring

private theorem thm4_wz1_fk1_norm (u1 u2 l1p P T : ℝ) :
    P * (u1 * u2 * (l1p * T)) = u1 * u2 * l1p * (P * T) := by ring

private theorem thm4_wz1_combine {p1 fn1 p2 fn0 r1 fk1 r0 cn pt s1 rk1 rk0 U L1p L2 L1 : ℝ}
    (hfn1 : fn1 = cn * pt) (hfn0 : fn0 = L1 * L1p * L2 * pt) (hfk1 : fk1 = U * L1p * pt)
    (hp2 : p2 = cn * s1) (hr0 : r0 * L1 = cn * rk0) (hr1 : r1 * L1p = cn * rk1)
    (hpoly : p1 + s1 * (L1 * L1p * L2) = rk1 * U - rk0 * (L1p * L2)) :
    p1 * fn1 + p2 * fn0 = r1 * fk1 - r0 * fn0 := by
  rw [hfn1, hfn0, hfk1, hp2]
  have hl : p1 * (cn * pt) + cn * s1 * (L1 * L1p * L2 * pt) =
      cn * (p1 + s1 * (L1 * L1p * L2)) * pt := by ring
  have hr : r1 * (U * L1p * pt) - r0 * (L1 * L1p * L2 * pt) =
      cn * (rk1 * U - rk0 * (L1p * L2)) * pt := by
    calc r1 * (U * L1p * pt) - r0 * (L1 * L1p * L2 * pt)
        = (r1 * L1p) * U * pt - (r0 * L1) * (L1p * L2) * pt := by ring
      _ = cn * (rk1 * U - rk0 * (L1p * L2)) * pt := by rw [hr1, hr0]; ring
  rw [hl, hr, hpoly]

private theorem thm4_wz2_fn0_norm (l1 l2 P T : ℝ) :
    P * (l2 * (l1 * T)) = l1 * l2 * (P * T) := by ring

private theorem thm4_wz2_fk1_norm (u1 u2 P T : ℝ) :
    P * (u1 * u2 * T) = u1 * u2 * (P * T) := by ring

private theorem thm4_wz2_combine {p3 fa1 p4 fn0 rc1 fk1 rc0 L1m L1 L2 U PT : ℝ}
    (hfa1 : fa1 = L1m * L1 * L2 * PT) (hfn0 : fn0 = L1 * L2 * PT) (hfk1 : fk1 = U * PT)
    (hpoly : p3 * (L1m * L1 * L2) + p4 * (L1 * L2) = rc1 * U - rc0 * (L1 * L2)) :
    p3 * fa1 + p4 * fn0 = rc1 * fk1 - rc0 * fn0 := by
  rw [hfa1, hfn0, hfk1]; linear_combination PT * hpoly

private theorem thm4_wz2_poly (u₁ u₂ l₁ l₂ kr : ℝ) :
    -(l₁ + l₂ - u₁ - u₂ - 2) * ((l₁ - 1 + kr) * (l₁ + kr) * (l₂ + kr)) +
        (u₁ - l₁ + 1) * (u₂ - l₁ + 1) * ((l₁ + kr) * (l₂ + kr)) =
      (l₂ + kr) * (l₁ + kr) * ((u₁ + kr) * (u₂ + kr)) -
        (l₂ + kr - 1) * (l₁ - 1 + kr) * ((l₁ + kr) * (l₂ + kr)) := by
  have step1 : -(l₁ + l₂ - u₁ - u₂ - 2) * (l₁ - 1 + kr) + (u₁ - l₁ + 1) * (u₂ - l₁ + 1) =
      (u₁ + kr) * (u₂ + kr) - (l₂ + kr - 1) * (l₁ - 1 + kr) := by ring
  linear_combination (l₁ + kr) * (l₂ + kr) * step1

private theorem thm4_P_ratio {x x1 y g1 g2 g3 g4 : ℝ}
    (hx : x ≠ 0) (hx1 : x1 ≠ 0) (hy : y ≠ 0)
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) (hg4 : g4 ≠ 0) :
    (g1 * g2 / (g3 * g4)) / ((x1 * (x * g1)) * (y * g2) / (g3 * g4)) =
      1 / ((x * x1 * y) * 1) := by
  field_simp [hx, hx1, hy, hg1, hg2, hg3, hg4]

private theorem thm4_inp0_rearrange (P L2 L1 T : ℝ) :
    P * (L2 * (L1 * T)) = L1 * L2 * (P * T) := by ring

private theorem thm4_gcal_rearrange {L2 L1p x1 x y g2n gn gb gc T' Tm : ℝ}
    (hmul : L1p * T' = Tm) :
    L2 * L1p * ((x1 * (x * g2n)) * (y * gn) / (gb * gc) * T') =
      x * x1 * y * L2 * (g2n * gn / (gb * gc) * Tm) := by
  calc L2 * L1p * ((x1 * (x * g2n)) * (y * gn) / (gb * gc) * T')
      = x * x1 * y * L2 * (g2n * gn / (gb * gc) * (L1p * T')) := by ring
    _ = x * x1 * y * L2 * (g2n * gn / (gb * gc) * Tm) := by rw [hmul]

private theorem thm4_wzG5_hG0 {R F L1 L2 P T cm K : ℝ}
    (hInp0 : F = L1 * L2 * (P * T)) (hRm0 : R * L1 = cm * K) :
    -(R * F) = cm * (-K * L2 * (P * T)) := by
  rw [hInp0]
  calc -(R * (L1 * L2 * (P * T))) = -((R * L1) * L2 * (P * T)) := by ring
    _ = cm * (-K * L2 * (P * T)) := by rw [hRm0]; ring

private theorem thm4_wzG5_hGcal {Gcal cm L2 P T : ℝ}
    (hGcal : Gcal = cm * L2 * (P * T)) :
    -Gcal = 1 * cm * (-L2 * (P * T)) := by
  rw [hGcal]; ring

/-- Primary `n`-shift Zeilberger difference equation for `thm4Input`. -/
theorem thm4_wz1 {a b c d e f n : ℝ} {k : ℕ}
    (hb : ∀ m : ℕ, b + m ≠ 0) (hc : ∀ m : ℕ, c + m ≠ 0) (h2n : ∀ m : ℕ, 2 * n + m ≠ 0)
    (hbf : b + f + k ≠ 0) (hce : c + e + k ≠ 0)
    (hla0 : 2 * n - a + k ≠ 0) (hla1 : 2 * n - a + k + 1 ≠ 0) :
    thm4P1 b c d e f n a * thm4Input b c d e f (n + 1) k a +
        thm4P2 b c d e f n a * thm4Input b c d e f n k a =
      thm4R b c d e f n (k + 1) a * thm4Input b c d e f n (k + 1) a -
        thm4R b c d e f n k a * thm4Input b c d e f n k a := by
  have hn : ∀ m : ℕ, n + m ≠ 0 := fun m h0 ↦ h2n (2 * m) (by push_cast; linarith)
  have hb' := ne_neg_nat_of_add_ne_zero hb; have hc' := ne_neg_nat_of_add_ne_zero hc
  have h2n' := ne_neg_nat_of_add_ne_zero h2n; have hn' := ne_neg_nat_of_add_ne_zero hn
  let cn := 2 * n * (2 * n + 1) * n
  let P := Real.Gamma (2 * n) * Real.Gamma n / (Real.Gamma b * Real.Gamma c)
  let T := gammaKernelTerm (b + f) (c + e) (2 * n - a + 2) (n + d + 1) k
  have hFn1 : thm4Input b c d e f (n + 1) k a = cn * (P * T) := by
    rw [thm4Input_def, show (k : ℝ) - a = k + (-a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (-a) d hb' hc'
        (shift_ne_neg_nat h2n 2 (by push_cast; ring))
        (shift_ne_neg_nat hn 1 (by push_cast; ring)) k,
      show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Real.Gamma_add_one (by simpa using h2n 1),
      Real.Gamma_add_one (by simpa using h2n 0), Real.Gamma_add_one (by simpa using hn 0),
      show (2 * n + 1) + 1 + (-a) = 2 * n - a + 2 by ring, show n + 1 + d = n + d + 1 by ring]
    dsimp only [cn, P, T]; exact thm4_wz1_fn1_norm _ _ _ _ _ _
  have hFn0 : thm4Input b c d e f n k a =
      (2 * n - a + k) * (2 * n - a + 1 + k) * (n + d + k) * (P * T) := by
    rw [thm4Input_def, show (k : ℝ) - a = k + (-a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (-a) d hb' hc' h2n' hn' k,
      show 2 * n + (-a) = 2 * n - a by ring,
      ← mul_gammaKernelTerm_add_l2 (b + f) (c + e) (2 * n - a) (n + d) k,
      ← mul_gammaKernelTerm_add_l1 (b + f) (c + e) (2 * n - a) (n + d + 1) k,
      ← mul_gammaKernelTerm_add_l1 (b + f) (c + e) (2 * n - a + 1) (n + d + 1) k,
      show 2 * n - a + 1 + 1 = 2 * n - a + 2 by ring]
    dsimp only [P, T]; exact thm4_wz1_fn0_norm _ _ _ _ _
  have hFk1 : thm4Input b c d e f n (k + 1) a =
      (b + f + k) * (c + e + k) * (2 * n - a + 1 + k) * (P * T) := by
    rw [thm4Input_def, show ((k + 1 : ℕ) : ℝ) - a = (k + 1 : ℕ) + (-a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (-a) d hb' hc' h2n' hn' (k + 1),
      show 2 * n + (-a) = 2 * n - a by ring, gammaKernelTerm_succ hbf hce,
      ← mul_gammaKernelTerm_add_l1 (b + f) (c + e) (2 * n - a + 1) (n + d + 1) k,
      show 2 * n - a + 1 + 1 = 2 * n - a + 2 by ring]
    dsimp only [P, T]; exact thm4_wz1_fk1_norm _ _ _ _ _
  have hR0 := thm4R_mul_eq_kernel b c d e f n a k hla0
  have hR1 : thm4R b c d e f n (k + 1) a * (2 * n - a + 1 + k) =
      cn * thm4KernelRPoly (b + f) (c + e) (2 * n - a) (n + d) (k + 1) := by
    have hla1' : 2 * n - a + ((k + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦ hla1 (by push_cast at h; linarith)
    have h := thm4R_mul_eq_kernel b c d e f n a (k + 1) hla1'
    rwa [show 2 * n - a + ((k + 1 : ℕ) : ℝ) = 2 * n - a + 1 + k by push_cast; ring,
      Nat.cast_succ] at h
  let s := 3 * n - a + d - b - c - e - f
  have hpoly0 : thm4P1 b c d e f n a +
        ((s - 1) * s * (s + 1)) * ((2 * n - a + k) * (2 * n - a + 1 + k) * (n + d + k)) =
      thm4KernelRPoly (b + f) (c + e) (2 * n - a) (n + d) (k + 1) * ((b + f + k) * (c + e + k)) -
        thm4KernelRPoly (b + f) (c + e) (2 * n - a) (n + d) k *
          ((2 * n - a + 1 + k) * (n + d + k)) := by
    have hp := thm4_wz1_poly (b + f) (c + e) (2 * n - a) (n + d) k
    rwa [show 2 * n - a - (b + f) = 2 * n - a - b - f by ring,
      show 2 * n - a - (c + e) = 2 * n - a - c - e by ring,
      show 2 * n - a + 1 - (b + f) = 2 * n + 1 - a - b - f by ring,
      show 2 * n - a + 1 - (c + e) = 2 * n + 1 - a - c - e by ring,
      show n + d - (b + f) = n + d - b - f by ring,
      show n + d - (c + e) = n + d - c - e by ring,
      show 2 * n - a + (n + d) - (b + f) - (c + e) = s by dsimp [s]; ring, ← thm4P1_def] at hp
  have hp2_eq : thm4P2 b c d e f n a = cn * ((s - 1) * s * (s + 1)) := by
    rw [thm4P2_def]
    dsimp only [cn, s]
    rw [mul_assoc (2 * n * (2 * n + 1) * n), mul_assoc (2 * n * (2 * n + 1) * n)]
  exact thm4_wz1_combine hFn1 hFn0 hFk1 hp2_eq hR0 hR1 hpoly0

/-- Secondary `a`-shift Zeilberger difference equation for `thm4Input`. -/
theorem thm4_wz2 {a b c d e f n : ℝ} {k : ℕ}
    (hb : ∀ m : ℕ, b + m ≠ 0) (hc : ∀ m : ℕ, c + m ≠ 0) (h2n : ∀ m : ℕ, 2 * n + m ≠ 0)
    (hbf : b + f + k ≠ 0) (hce : c + e + k ≠ 0) :
    thm4P3 b c d e f n a * thm4Input b c d e f n k (a + 1) +
        thm4P4 b c e f n a * thm4Input b c d e f n k a =
      thm4Rcal d n (k + 1) a * thm4Input b c d e f n (k + 1) a -
        thm4Rcal d n k a * thm4Input b c d e f n k a := by
  have hn : ∀ m : ℕ, n + m ≠ 0 := fun m h0 ↦ h2n (2 * m) (by push_cast; linarith)
  have hb' := ne_neg_nat_of_add_ne_zero hb; have hc' := ne_neg_nat_of_add_ne_zero hc
  have h2n' := ne_neg_nat_of_add_ne_zero h2n; have hn' := ne_neg_nat_of_add_ne_zero hn
  let P := Real.Gamma (2 * n) * Real.Gamma n / (Real.Gamma b * Real.Gamma c)
  let T := gammaKernelTerm (b + f) (c + e) (2 * n - a + 1) (n + d + 1) k
  have hFa1 : thm4Input b c d e f n k (a + 1) =
      (2 * n - a - 1 + k) * (2 * n - a + k) * (n + d + k) * (P * T) := by
    rw [thm4Input_def, show (k : ℝ) - (a + 1) = k + (-(a + 1)) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (-(a + 1)) d hb' hc' h2n' hn' k,
      show 2 * n + (-(a + 1)) = 2 * n - a - 1 by ring,
      ← mul_gammaKernelTerm_add_l2 (b + f) (c + e) (2 * n - a - 1) (n + d) k,
      ← mul_gammaKernelTerm_add_l1 (b + f) (c + e) (2 * n - a - 1) (n + d + 1) k,
      show 2 * n - a - 1 + 1 = 2 * n - a by ring,
      ← mul_gammaKernelTerm_add_l1 (b + f) (c + e) (2 * n - a) (n + d + 1) k]
    dsimp only [P, T]; exact thm4_wz1_fn0_norm _ _ _ _ _
  have hFn0 : thm4Input b c d e f n k a = (2 * n - a + k) * (n + d + k) * (P * T) := by
    rw [thm4Input_def, show (k : ℝ) - a = k + (-a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (-a) d hb' hc' h2n' hn' k,
      show 2 * n + (-a) = 2 * n - a by ring,
      ← mul_gammaKernelTerm_add_l2 (b + f) (c + e) (2 * n - a) (n + d) k,
      ← mul_gammaKernelTerm_add_l1 (b + f) (c + e) (2 * n - a) (n + d + 1) k]
    dsimp only [P, T]; exact thm4_wz2_fn0_norm _ _ _ _
  have hFk1 : thm4Input b c d e f n (k + 1) a = (b + f + k) * (c + e + k) * (P * T) := by
    rw [thm4Input_def, show ((k + 1 : ℕ) : ℝ) - a = (k + 1 : ℕ) + (-a) by ring,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e (-a) d hb' hc' h2n' hn' (k + 1),
      show 2 * n + (-a) = 2 * n - a by ring, gammaKernelTerm_succ hbf hce]
    dsimp only [P, T]; exact thm4_wz2_fk1_norm _ _ _ _
  have hpoly : thm4P3 b c d e f n a * ((2 * n - a - 1 + k) * (2 * n - a + k) * (n + d + k)) +
        thm4P4 b c e f n a * ((2 * n - a + k) * (n + d + k)) =
      thm4Rcal d n (k + 1) a * ((b + f + k) * (c + e + k)) -
        thm4Rcal d n k a * ((2 * n - a + k) * (n + d + k)) := by
    rw [thm4P3_def, thm4P4_def, thm4Rcal_def, thm4Rcal_def, Nat.cast_succ,
      show b + c - d + e + f + a - 3 * n + 2 =
          -((2 * n - a) + (n + d) - (b + f) - (c + e) - 2) by ring,
      show b + f - 2 * n + a + 1 = (b + f) - (2 * n - a) + 1 by ring,
      show c + e - 2 * n + a + 1 = (c + e) - (2 * n - a) + 1 by ring,
      show n + d + ((k : ℝ) + 1) - 1 = (n + d) + k by ring,
      show 2 * n - a - 1 + ((k : ℝ) + 1) = 2 * n - a + k by ring,
      show n + d + (k : ℝ) - 1 = (n + d) + k - 1 by ring]
    exact thm4_wz2_poly (b + f) (c + e) (2 * n - a) (n + d) k
  exact thm4_wz2_combine hFa1 hFn0 hFk1 hpoly

/-- Pattern-`(1, 1)` bivariate WZ series acceleration for `thm4Input` with rate `+1/4`. -/
theorem thm4_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 3 * n - a + d - b - c - e - f)
    (hb : ∀ m : ℕ, b + m ≠ 0) (hc : ∀ m : ℕ, c + m ≠ 0) (h2n : ∀ m : ℕ, 2 * n + m ≠ 0)
    (hbf : ∀ m : ℕ, b + f + m ≠ 0) (hce : ∀ m : ℕ, c + e + m ≠ 0)
    (hla : ∀ i : ℕ, 2 * n - a + i ≠ 0)
    (hbf1 : ∀ i : ℕ, 2 * n + 1 - a - b - f + i ≠ 0)
    (hce1 : ∀ i : ℕ, 2 * n + 1 - a - c - e + i ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          wzG6 (thm4P1 b c d e f) (thm4P2 b c d e f) (thm4P3 b c d e f) (thm4P4 b c e f)
            (n + i) (a + i)) *
          wzG5 (thm4P1 b c d e f) (thm4P2 b c d e f)
            (fun m α ↦ thm4R b c d e f m 0 α * thm4Input b c d e f m 0 α)
            (thm4P4 b c e f)
            (fun m α ↦ thm4Rcal d m 0 α * thm4Input b c d e f m 0 α)
            (n + j) (a + j))
      (inputSum (thm4Input b c d e f) n a) := by
  have hn : ∀ m : ℕ, n + m ≠ 0 := fun m h0 ↦ h2n (2 * m) (by push_cast; linarith)
  let u₁ := b + f; let u₂ := c + e; let l₁ := 2 * n - a; let l₂ := n + d
  let s := 3 * n - a + d - b - c - e - f
  let P : ℕ → ℝ := fun i ↦
    Real.Gamma (2 * (n + i)) * Real.Gamma (n + i) / (Real.Gamma b * Real.Gamma c)
  have hP0 : P 0 = Real.Gamma (2 * n) * Real.Gamma n / (Real.Gamma b * Real.Gamma c) := by simp [P]
  have hf₀ : inputSum (thm4Input b c d e f) n a = P 0 * gammaKernelSum u₁ u₂ l₁ l₂ := by
    rw [inputSum_def, hP0]
    have heq : ∀ k : ℕ, thm4Input b c d e f n k a =
        shiftedPochhammer b (k + f) * shiftedPochhammer c (k + e) /
          (shiftedPochhammer (2 * n) (k + (-a)) * shiftedPochhammer n (k + d)) := fun k ↦ by
      rw [thm4Input_def, show (k : ℝ) - a = k + (-a) by ring]
    simp_rw [heq]
    rw [tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e (-a) d
      (ne_neg_nat_of_add_ne_zero hb) (ne_neg_nat_of_add_ne_zero hc)
      (ne_neg_nat_of_add_ne_zero h2n) (ne_neg_nat_of_add_ne_zero hn),
      show 2 * n + (-a) = l₁ by dsimp [l₁]; ring]
  have hP_ne : ∀ i : ℕ, P i ≠ 0 := fun i ↦
    div_ne_zero (mul_ne_zero (gamma_ne_zero_of_shift h2n (2 * i) (by push_cast; ring))
      (gamma_ne_zero_of_shift hn i rfl))
      (mul_ne_zero (gamma_ne_zero_of_add hb) (gamma_ne_zero_of_add hc))
  rw [hf₀]
  refine ((gammaKernelSum_hasSum_thm4 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁) (l₂ := l₂)
    (by dsimp [u₁, u₂, l₁, l₂]; linarith) hbf hce).mul_left (P 0)).congr_fun fun m ↦ ?_
  refine scale_traj_term_eq hP_ne (fun i ↦ ?_) ?_
  · have hni : n + (i : ℝ) ≠ 0 := hn i
    have h2ni0 : 2 * (n + (i : ℝ)) ≠ 0 := by
      simpa [show 2 * (n + (i : ℝ)) = 2 * n + ((2 * i : ℕ) : ℝ) by push_cast; ring] using
        h2n (2 * i)
    have h2ni1 : 2 * (n + (i : ℝ)) + 1 ≠ 0 := by
      simpa [show 2 * (n + (i : ℝ)) + 1 = 2 * n + ((2 * i + 1 : ℕ) : ℝ) by push_cast; ring] using
        h2n (2 * i + 1)
    have hPratio : P i / P (i + 1) =
        1 / ((2 * (n + i) * (2 * (n + i) + 1) * (n + i)) * 1) := by
      dsimp only [P]
      rw [Nat.cast_succ, show 2 * (n + ((i : ℝ) + 1)) = (2 * (n + i) + 1) + 1 by ring,
        show n + ((i : ℝ) + 1) = (n + i) + 1 by ring,
        Real.Gamma_add_one h2ni1, Real.Gamma_add_one h2ni0, Real.Gamma_add_one hni]
      have g1 := gamma_ne_zero_of_shift h2n (2 * i) (y := 2 * (n + i)) (by push_cast; ring)
      have g2 := gamma_ne_zero_of_shift hn i (y := n + i) rfl
      have g3 := gamma_ne_zero_of_add hb; have g4 := gamma_ne_zero_of_add hc
      exact thm4_P_ratio h2ni0 h2ni1 hni g1 g2 g3 g4
    rw [hPratio, show (l₁ - u₁ + (i : ℝ)) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)) =
        (((l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i)) * 1) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)) by ring]
    exact wzG6_cancel_eq (c₂₃ := s + 1 + 2 * i)
      (mul_ne_zero (hbf1 i) (hce1 i)) (by dsimp [s]; linarith)
      (by
        rw [thm4P1_def,
          show 2 * (n + (i : ℝ)) - (a + i) - b - f = l₁ - u₁ + i by dsimp [l₁, u₁]; ring,
          show 2 * (n + (i : ℝ)) - (a + i) - c - e = l₁ - u₂ + i by dsimp [l₁, u₂]; ring,
          show 2 * (n + (i : ℝ)) + 1 - (a + i) - b - f = 2 * n + 1 - a - b - f + i by ring,
          show 2 * (n + (i : ℝ)) + 1 - (a + i) - c - e = 2 * n + 1 - a - c - e + i by ring,
          show n + (i : ℝ) + d - b - f = l₂ - u₁ + i by dsimp [l₂, u₁]; ring,
          show n + (i : ℝ) + d - c - e = l₂ - u₂ + i by dsimp [l₂, u₂]; ring]
        exact neg_thm4p1_perm _ _ _ _ _ _)
      (by
        rw [thm4P2_def, show 3 * (n + (i : ℝ)) - (a + i) + d - b - c - e - f =
            l₁ + l₂ - u₁ - u₂ + 2 * i by dsimp [u₁, u₂, l₁, l₂]; ring,
          show l₁ + l₂ - u₁ - u₂ + 2 * (i : ℝ) - 1 = l₁ + l₂ - u₁ - u₂ - 1 + 2 * i by ring,
          show l₁ + l₂ - u₁ - u₂ + 2 * (i : ℝ) + 1 = s + 1 + 2 * i by
            dsimp [u₁, u₂, l₁, l₂, s]; ring]
        exact mul6_perm_p2 _ _ _ _ _ _)
      (by rw [thm4P3_def]; dsimp [s]; ring)
      (by rw [thm4P4_def]; ring)
  · have hm_ne : n + (m : ℝ) ≠ 0 := hn m
    have h2nm0 : 2 * (n + (m : ℝ)) ≠ 0 := by
      simpa [show 2 * (n + (m : ℝ)) = 2 * n + ((2 * m : ℕ) : ℝ) by push_cast; ring] using
        h2n (2 * m)
    have h2nm1 : 2 * (n + (m : ℝ)) + 1 ≠ 0 := by
      simpa [show 2 * (n + (m : ℝ)) + 1 = 2 * n + ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring] using
        h2n (2 * m + 1)
    let cm := 2 * (n + (m : ℝ)) * (2 * (n + m) + 1) * (n + m)
    let Tm := gammaKernelTerm u₁ u₂ (l₁ + 1 + m) (l₂ + 1 + m) 0
    have hInp0 : thm4Input b c d e f (n + m) 0 (a + m) = (l₁ + m) * (l₂ + m) * (P m * Tm) := by
      rw [thm4Input_def, show ((0 : ℕ) : ℝ) - (a + m) = (0 : ℕ) + (-(a + m)) by ring,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e (-(a + m)) d
          (ne_neg_nat_of_add_ne_zero hb) (ne_neg_nat_of_add_ne_zero hc)
          (shift_ne_neg_nat h2n (2 * m) (by push_cast; ring)) (shift_ne_neg_nat hn m rfl) 0,
        show 2 * (n + (m : ℝ)) + (-(a + m)) = l₁ + m by dsimp [l₁]; ring,
        show n + (m : ℝ) + d = l₂ + m by dsimp [l₂]; ring,
        ← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + m) (l₂ + m) 0,
        ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + m) (l₂ + m + 1) 0,
        show l₁ + (m : ℝ) + 1 = l₁ + 1 + m by ring, show l₂ + (m : ℝ) + 1 = l₂ + 1 + m by ring]
      dsimp only [P, Tm, u₁, u₂]; simp only [Nat.cast_zero, add_zero]
      exact thm4_inp0_rearrange _ _ _ _
    have hGcal_m :
        thm4Rcal d (n + m + 1) 0 (a + m) * thm4Input b c d e f (n + m + 1) 0 (a + m) =
          cm * (l₂ + m) * (P m * Tm) := by
      rw [thm4Input_def, show ((0 : ℕ) : ℝ) - (a + m) = (0 : ℕ) + (-(a + m)) by ring,
        shiftedPochhammer_quot_eq_gammaKernelTerm f e (-(a + m)) d
          (ne_neg_nat_of_add_ne_zero hb) (ne_neg_nat_of_add_ne_zero hc)
          (shift_ne_neg_nat h2n (2 * m + 2) (by push_cast; ring))
          (shift_ne_neg_nat hn (m + 1) (by push_cast; ring)) 0,
        show 2 * (n + (m : ℝ) + 1) = (2 * (n + m) + 1) + 1 by ring,
        Real.Gamma_add_one h2nm1, Real.Gamma_add_one h2nm0, Real.Gamma_add_one hm_ne,
        show (2 * (n + (m : ℝ)) + 1) + 1 + (-(a + m)) = (l₁ + 1 + m) + 1 by dsimp [l₁]; ring,
        show n + (m : ℝ) + 1 + d = l₂ + 1 + m by dsimp [l₂]; ring, thm4Rcal_def]
      simp only [Nat.cast_zero, add_zero]
      have hmul_l1 := mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 1 + m) (l₂ + 1 + m) 0
      simp only [Nat.cast_zero, add_zero] at hmul_l1
      dsimp only [P, Tm, cm, u₁, u₂]
      rw [show n + (m : ℝ) + 1 + d - 1 = l₂ + m by dsimp [l₂]; ring,
        show 2 * (n + (m : ℝ) + 1) - (a + m) - 1 = l₁ + 1 + m by dsimp [l₁]; ring]
      exact thm4_gcal_rearrange hmul_l1
    have hRm0 : thm4R b c d e f (n + m) 0 (a + m) * (l₁ + m) =
        cm * thm4KernelRPoly u₁ u₂ (l₁ + m) (l₂ + m) 0 := by
      have hlam : 2 * (n + (m : ℝ)) - (a + m) + ((0 : ℕ) : ℝ) ≠ 0 := by
        rw [show 2 * (n + (m : ℝ)) - (a + m) + ((0 : ℕ) : ℝ) = 2 * n - a + m by push_cast; ring]
        exact hla m
      have h := thm4R_mul_eq_kernel b c d e f (n + m) (a + m) 0 hlam
      rwa [Nat.cast_zero, add_zero, show 2 * (n + (m : ℝ)) - (a + m) = l₁ + m by dsimp [l₁]; ring,
        show n + (m : ℝ) + d = l₂ + m by dsimp [l₂]; ring] at h
    exact wzG5_cancel_eq (cm := cm) (c₂ := s + 1 + 2 * m)
      (ds := (l₁ + l₂ - u₁ - u₂ - 1 + 2 * m) * (l₁ + l₂ - u₁ - u₂ + 2 * m))
      (c₁₄ := (2 * n + 1 - a - b - f + m) * (2 * n + 1 - a - c - e + m)) (c₄ := 1)
      (N₁ := -thm4KernelRPoly u₁ u₂ (l₁ + m) (l₂ + m) 0 * (l₂ + m))
      (N₂ := (l₁ - u₁ + m) * (l₁ - u₂ + m) * (l₂ - u₁ + m) * (l₂ - u₂ + m))
      (N₃ := -(l₂ + m)) (Km := thm4KernelPoly u₁ u₂ l₁ l₂ m) (P := P m) (T := Tm)
      (mul_ne_zero (mul_ne_zero h2nm0 h2nm1) hm_ne) (by dsimp [s]; linarith)
      (mul_ne_zero (hbf1 m) (hce1 m)) one_ne_zero
      (by
        rw [thm4P2_def, show 3 * (n + (m : ℝ)) - (a + m) + d - b - c - e - f =
            l₁ + l₂ - u₁ - u₂ + 2 * m by dsimp [u₁, u₂, l₁, l₂]; ring,
          show l₁ + l₂ - u₁ - u₂ + 2 * (m : ℝ) - 1 = l₁ + l₂ - u₁ - u₂ - 1 + 2 * m by ring,
          show l₁ + l₂ - u₁ - u₂ + 2 * (m : ℝ) + 1 = s + 1 + 2 * m by
            dsimp [u₁, u₂, l₁, l₂, s]; ring]
        dsimp only [cm]; exact mul6_perm_p2 _ _ _ _ _ _)
      (thm4_wzG5_hG0 hInp0 hRm0)
      (by
        rw [thm4P1_def,
          show 2 * (n + (m : ℝ)) - (a + m) - b - f = l₁ - u₁ + m by dsimp [l₁, u₁]; ring,
          show 2 * (n + (m : ℝ)) - (a + m) - c - e = l₁ - u₂ + m by dsimp [l₁, u₂]; ring,
          show 2 * (n + (m : ℝ)) + 1 - (a + m) - b - f = 2 * n + 1 - a - b - f + m by ring,
          show 2 * (n + (m : ℝ)) + 1 - (a + m) - c - e = 2 * n + 1 - a - c - e + m by ring,
          show n + (m : ℝ) + d - b - f = l₂ - u₁ + m by dsimp [l₂, u₁]; ring,
          show n + (m : ℝ) + d - c - e = l₂ - u₂ + m by dsimp [l₂, u₂]; ring]
        exact neg_thm4p1_perm _ _ _ _ _ _)
      (thm4_wzG5_hGcal hGcal_m)
      (by
        rw [thm4P4_def,
          show b + f - 2 * (n + (m : ℝ) + 1) + (a + m) + 1 = -(2 * n + 1 - a - b - f + m) by ring,
          show c + e - 2 * (n + (m : ℝ) + 1) + (a + m) + 1 = -(2 * n + 1 - a - c - e + m) by ring]
        exact (neg_mul_neg _ _).trans (one_mul _).symm)
      (by
        rw [thm4_g5_poly u₁ u₂ l₁ l₂ m,
          show l₁ + l₂ - u₁ - u₂ + 1 + 2 * (m : ℝ) = s + 1 + 2 * m by
            dsimp [u₁, u₂, l₁, l₂, s]; ring])

/-- Explicit rising-factorial series evaluation for `thm4Input` with convergence rate `+1/4`. -/
theorem thm4_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n - a + d - b - c - e - f)
    (hu₁ : ∀ m : ℕ, b + f + m ≠ 0) (hu₂ : ∀ m : ℕ, c + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, 2 * n - a + 1 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + d + 1 + m ≠ 0)
    (hbase : gammaKernelSum (b + f) (c + e) (2 * n - a) (n + d) = B)
    (hval : targetVal =
      K * (Real.Gamma (2 * n - a + 1) * Real.Gamma (n + d + 1) /
        (Real.Gamma (b + f) * Real.Gamma (c + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((1 / 4 : ℝ) ^ j *
        (pochhammer (2 * n - a - b - f) j * pochhammer (2 * n - a - c - e) j *
          pochhammer (n + d - b - f) j * pochhammer (n + d - c - e) j /
          (pochhammer ((3 * n - a + d - b - c - e - f - 1) / 2) j *
            pochhammer ((3 * n - a + d - b - c - e - f) / 2) j *
            pochhammer (2 * n - a + 1) j * pochhammer (n + d + 1) j)) *
        (thm4KernelPoly (b + f) (c + e) (2 * n - a) (n + d) j /
          ((3 * n - a + d - b - c - e - f - 1 + 2 * j) *
            (3 * n - a + d - b - c - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  let G₀ := gammaKernelTerm (b + f) (c + e) (2 * n - a + 1) (n + d + 1) 0
  have hG₀ : G₀ ≠ 0 := gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂
  have hpoch := gammaKernelSum_pochhammer_thm4 (u₁ := b + f) (u₂ := c + e)
    (l₁ := 2 * n - a) (l₂ := n + d) (by linarith) hu₁ hu₂ hl₁ hl₂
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
  rw [hterm j,
    show 2 * n - a - (b + f) = 2 * n - a - b - f by ring,
    show 2 * n - a - (c + e) = 2 * n - a - c - e by ring,
    show n + d - (b + f) = n + d - b - f by ring,
    show n + d - (c + e) = n + d - c - e by ring,
    show 2 * n - a + (n + d) - (b + f) - (c + e) =
      3 * n - a + d - b - c - e - f by ring]
  exact mul_eq_div_mul_assoc hG₀

end Papers.arxiv_2505_14392

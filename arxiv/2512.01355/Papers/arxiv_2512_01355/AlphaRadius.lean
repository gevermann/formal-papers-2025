module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kisun Lee, "A priori bounds for certified
   Krawczyk homotopy tracking", arXiv:2512.01355, https://arxiv.org/abs/2512.01355. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01355.Krawczyk

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Certification Radius Bounds via Smale's Alpha Theory

Formalization of Section 4.2 (Proposition 5) of `arXiv:2512.01355`:

- **Smale's alpha-theory quantities**:
  $\beta(F, x) := \|JF(x)^{-1} F(x)\|$ (`smaleBeta`) and
  $\gamma(F, x) := \sup_{k \ge 2} \left\| \frac{JF(x)^{-1} J^k F(x)}{k!} \right\|^{\frac{1}{k-1}}$
  (`smaleGamma`).
- **Geometric derivative series bound**: for $0 \le u \le 1 - \frac{\sqrt{2}}{2}$,
  $\sum_{k=2}^\infty k u^{k-1} = \frac{1}{(1 - u)^2} - 1 \le 1$.
- **Proposition 5 (`prop_radii_bound`, Eq. (9))**:
  if $y_i$ is a $\rho$-approximate solution to $F_{t_i} = 0$ with certification radius $r_i > 0$
  and $u := \gamma(F_{t_i}, y_i) r_i \le 1 - \frac{\sqrt{2}}{2}$, then
  $$r_i \ge \frac{\beta(F_{t_i}, y_i)}{\rho + 1}.$$

## Main declarations

- `Papers.arxiv_2512_01355.smaleBeta`, `Papers.arxiv_2512_01355.smaleGamma`,
  `Papers.arxiv_2512_01355.HasSmaleTaylorBound`,
  `Papers.arxiv_2512_01355.one_div_one_sub_sq_sub_one_le_one`,
  `Papers.arxiv_2512_01355.prop_radii_bound`.

## Source correspondence

From `main.tex` (`arXiv:2512.01355`, Section 4.2):
- Definitions of $\beta(F, x)$ and $\gamma(F, x)$ (lines 466–469) and
  Proposition 5 / Eq. (9) (lines 476–505).
-/

@[expose] public section

namespace Papers.arxiv_2512_01355

open NumericalAnalysis

noncomputable section

/-! ### 1. Smale's $\beta$ and $\gamma$ Quantities -/

/-- Smale's Newton step norm $\beta(F, x) := \|JF(x)^{-1} F(x)\|$ (line 467). -/
def smaleBeta {n : ℕ}
    (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) : ℝ :=
  boxNorm ((JF x)⁻¹.mulVec (F x))

/-- Nonnegativity of `smaleBeta`. -/
theorem smaleBeta_nonneg {n : ℕ}
    (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    0 ≤ smaleBeta F JF x :=
  boxNorm_nonneg _

/-- $k$-th term $\left\|\frac{JF(x)^{-1} J^k F(x)}{k!}\right\|^{\frac{1}{k-1}}$ in Smale's
$\gamma(F, x)$ for $k \ge 2$. -/
def smaleGammaTerm {n : ℕ}
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (JkF : ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (k : ℕ) : ℝ :=
  if 2 ≤ k then
    (matrixBoxNorm ((JF x)⁻¹ * JkF k x) / (Nat.factorial k : ℝ)) ^
      ((1 : ℝ) / ((k : ℝ) - 1))
  else 0

/-- Definitional formula for `smaleGammaTerm`. -/
theorem smaleGammaTerm_def {n : ℕ}
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (JkF : ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (k : ℕ) :
    smaleGammaTerm JF JkF x k =
      if 2 ≤ k then
        (matrixBoxNorm ((JF x)⁻¹ * JkF k x) / (Nat.factorial k : ℝ)) ^
          ((1 : ℝ) / ((k : ℝ) - 1))
      else 0 := rfl

/-- Nonnegativity of `smaleGammaTerm`. -/
theorem smaleGammaTerm_nonneg {n : ℕ}
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (JkF : ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (k : ℕ) :
    0 ≤ smaleGammaTerm JF JkF x k := by
  unfold smaleGammaTerm
  split_ifs
  · exact Real.rpow_nonneg
      (div_nonneg (matrixBoxNorm_nonneg _) (Nat.cast_nonneg _)) _
  · exact le_rfl

/-- Smale's higher-derivative nonlinearity invariant
$\gamma(F, x) := \sup_{k \ge 2} \left\|\frac{JF(x)^{-1} J^k F(x)}{k!}\right\|^{\frac{1}{k-1}}$
(line 468). -/
def smaleGamma {n : ℕ}
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (JkF : ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) : ℝ :=
  ⨆ k : ℕ, smaleGammaTerm JF JkF x k

/-- Definitional formula for `smaleGamma`. -/
theorem smaleGamma_def {n : ℕ}
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (JkF : ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    smaleGamma JF JkF x = ⨆ k : ℕ, smaleGammaTerm JF JkF x k := rfl

/-- Each higher-derivative term $k \ge 2$ satisfies
$\left\|\frac{JF(x)^{-1} J^k F(x)}{k!}\right\| \le \gamma(F, x)^{k-1}$ when `smaleGammaTerm` is
bounded above. -/
theorem term_le_smaleGamma_pow {n : ℕ}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {JkF : ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ}
    (hbdd : BddAbove (Set.range (smaleGammaTerm JF JkF x)))
    {k : ℕ} (hk : 2 ≤ k) :
    matrixBoxNorm ((JF x)⁻¹ * JkF k x) / (Nat.factorial k : ℝ) ≤
      smaleGamma JF JkF x ^ (k - 1) := by
  have hterm : smaleGammaTerm JF JkF x k ≤ smaleGamma JF JkF x :=
    le_ciSup hbdd k
  unfold smaleGammaTerm at hterm
  simp only [hk, ↓reduceIte] at hterm
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hbase_nonneg : 0 ≤ matrixBoxNorm ((JF x)⁻¹ * JkF k x) / (Nat.factorial k : ℝ) :=
    div_nonneg (matrixBoxNorm_nonneg _) (Nat.cast_nonneg _)
  have hpow := Real.rpow_le_rpow (smaleGammaTerm_nonneg JF JkF x k)
    (le_ciSup hbdd k) (Nat.cast_nonneg (k - 1))
  unfold smaleGammaTerm at hpow
  simp only [hk, ↓reduceIte] at hpow
  rw [← Real.rpow_mul hbase_nonneg] at hpow
  have hexp : ((1 : ℝ) / ((k : ℝ) - 1)) * ((k - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (le_trans (by norm_num) hk), Nat.cast_one]
    field_simp [hk1_pos.ne']
  rw [hexp, Real.rpow_one, Real.rpow_natCast] at hpow
  exact hpow

/-! ### 2. Series and Threshold Estimates for Smale's Alpha Theory -/

/-- Taylor Jacobian remainder bound along the radial segment $z = y + r w$ ($\|w\| = 1$):
$$\|JF(y)^{-1}(JF(y) - JF(z))\| \le
  \sum_{k=2}^\infty k \left\|\frac{JF(y)^{-1} J^k F(y)}{k!}\right\| r^{k-1}.$$ -/
def HasSmaleTaylorBound {n : ℕ}
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (JkF : ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (y : Fin n → ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ closedBox y r,
    matrixBoxNorm ((JF y)⁻¹ * (JF y - JF z)) ≤
      ∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (matrixBoxNorm ((JF y)⁻¹ * JkF k y) / (Nat.factorial k : ℝ)) * r ^ (k - 1)
      else 0

/-- For $0 \le u \le 1 - \frac{\sqrt{2}}{2}$, we have $\frac{1}{(1 - u)^2} - 1 \le 1$ (line 500). -/
theorem one_div_one_sub_sq_sub_one_le_one {u : ℝ} (hu : u ≤ 1 - Real.sqrt 2 / 2) :
    1 / (1 - u) ^ 2 - 1 ≤ 1 := by
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have h1u : Real.sqrt 2 / 2 ≤ 1 - u := by linarith
  have hsq : (1 : ℝ) / 2 ≤ (1 - u) ^ 2 := by
    calc
      (1 : ℝ) / 2 = (Real.sqrt 2 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      _ ≤ (1 - u) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h1u 2
  have hdiv : 1 / (1 - u) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- `HasSum` witness for $\sum_{k=2}^\infty k u^{k-1} = \frac{1}{(1 - u)^2} - 1$ when
$0 \le u < 1$. -/
theorem hasSum_k_mul_pow_sub_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) * u ^ (k - 1) else 0)
      (1 / (1 - u) ^ 2 - 1) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · have hzero : (fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) * (0 : ℝ) ^ (k - 1) else 0) = fun _ ↦ 0 := by
      ext k
      split_ifs with hk
      · have hk1 : k - 1 ≠ 0 := by omega
        simp [zero_pow hk1]
      · rfl
    rw [hzero]
    have hval0 : (1 : ℝ) / (1 - 0) ^ 2 - 1 = 0 := by norm_num
    rw [hval0]
    exact hasSum_zero
  · have hnorm : ‖u‖ < 1 := by
      rw [Real.norm_of_nonneg hu0]
      exact hu1
    have h0 : HasSum (fun n : ℕ ↦ (n : ℝ) * u ^ n) (u / (1 - u) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    have h0_shift : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * u ^ (n + 2))
        (u / (1 - u) ^ 2 - ∑ i ∈ Finset.range 2, (i : ℝ) * u ^ i) :=
      (hasSum_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) * u ^ n) 2).mpr
        (by simpa only [sub_add_cancel] using h0)
    have h1 := h0_shift.mul_right u⁻¹
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hfn : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * u ^ (n + 2) * u⁻¹) =
        (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * u ^ (n + 1)) := by
      ext n
      rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hu_ne]
    have hval : (u / (1 - u) ^ 2 - ∑ i ∈ Finset.range 2, (i : ℝ) * u ^ i) * u⁻¹ =
        (1 / (1 - u) ^ 2 - 1) -
          ∑ i ∈ Finset.range 2, (if 2 ≤ i then (i : ℝ) * u ^ (i - 1) else 0) := by
      have hs1 : (∑ i ∈ Finset.range 2, (i : ℝ) * u ^ i) = u := by
        simp [Finset.sum_range_succ]
      have hs2 : (∑ i ∈ Finset.range 2, (if 2 ≤ i then (i : ℝ) * u ^ (i - 1) else 0)) = 0 := by
        simp [Finset.sum_range_succ]
      rw [hs1, hs2, sub_zero, sub_mul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hu_ne,
        one_mul, one_div]
    rw [hfn, hval] at h1
    have h2 : HasSum (fun n : ℕ ↦
        if 2 ≤ n + 2 then ((n + 2 : ℕ) : ℝ) * u ^ (n + 2 - 1) else 0)
        ((1 / (1 - u) ^ 2 - 1) -
          ∑ i ∈ Finset.range 2, (if 2 ≤ i then (i : ℝ) * u ^ (i - 1) else 0)) := by
      simp only [Nat.reduceLeDiff, ↓reduceIte]
      exact h1
    simpa only [sub_add_cancel] using
      (hasSum_nat_add_iff
        (f := fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) * u ^ (k - 1) else 0) 2).mp h2

/-- For $0 \le u < 1$, the derivative geometric series satisfies
$\sum_{k=2}^\infty k u^{k-1} = \frac{1}{(1 - u)^2} - 1$ (line 495). -/
theorem tsum_k_mul_pow_sub_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∑' k : ℕ, if 2 ≤ k then (k : ℝ) * u ^ (k - 1) else 0) = 1 / (1 - u) ^ 2 - 1 :=
  (hasSum_k_mul_pow_sub_one hu0 hu1).tsum_eq

/-! ### 3. Proposition 5 -/

/-- **Proposition 5 (`\label{prop:radii_bound}`, lines 476–505)**:
Let $F_t : \mathbb{C}^n \times [0, 1] \to \mathbb{C}^n$ ($n \ge 1$) be a homotopy, and let $y_i$ be
a $\rho$-approximate solution to $F_{t_i} = 0$ with certification radius $r_i > 0$ and
preconditioner $Y = JF_{t_i}(y_i)^{-1}$. Assume that
$u := \gamma(F_{t_i}, y_i) r_i \le 1 - \frac{\sqrt{2}}{2}$. Then
$$r_i \ge \frac{\beta(F_{t_i}, y_i)}{\rho + 1}.$$ -/
theorem prop_radii_bound {n : ℕ} [NeZero n]
    {F : ℝ → (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : ℝ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {JkF : ℝ → ℕ → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {t_i : ℝ} {y_i : Fin n → ℂ} {r_i ρ : ℝ}
    {JBox : IntervalMat n}
    (hApprox : IsApproxSol (F t_i) (JF t_i) y_i r_i (JF t_i y_i)⁻¹ JBox ρ)
    (hbdd : BddAbove (Set.range (smaleGammaTerm (JF t_i) (JkF t_i) y_i)))
    (hTaylor : HasSmaleTaylorBound (JF t_i) (JkF t_i) y_i r_i)
    (hu : smaleGamma (JF t_i) (JkF t_i) y_i * r_i ≤ 1 - Real.sqrt 2 / 2) :
    r_i ≥ smaleBeta (F t_i) (JF t_i) y_i / (ρ + 1) := by
  obtain ⟨hr, hρ, hY, _, hEnc, hK⟩ := hApprox
  let Y : Matrix (Fin n) (Fin n) ℂ := (JF t_i y_i)⁻¹
  let γ : ℝ := smaleGamma (JF t_i) (JkF t_i) y_i
  let u : ℝ := γ * r_i
  have hγ0 : 0 ≤ γ := by
    have h0 := smaleGammaTerm_nonneg (JF t_i) (JkF t_i) y_i 0
    exact le_trans h0 (le_ciSup hbdd 0)
  have hu0 : 0 ≤ u := mul_nonneg hγ0 hr.le
  have hu1 : u < 1 := by
    have hsqrt : 0 < Real.sqrt 2 / 2 := by positivity
    linarith
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let v : Fin n → ℂ := fun i ↦ if i = i₀ then 1 else 0
  have hv_norm : boxNorm v = 1 := by
    refine le_antisymm ?_ ?_
    · rw [boxNorm_le_iff zero_le_one]
      intro i
      simp only [v]
      split_ifs <;> simp [complexBoxNorm_def]
    · have hi₀ : complexBoxNorm (v i₀) ≤ boxNorm v := complexBoxNorm_apply_le_boxNorm v i₀
      simpa only [v, ↓reduceIte, complexBoxNorm_def, Complex.one_re, Complex.one_im,
        abs_one, abs_zero, max_eq_left zero_le_one] using hi₀
  let w : Fin n → ℂ := r_i • v
  have hw_norm : boxNorm w = r_i := by
    rw [boxNorm_real_smul, abs_of_pos hr, hv_norm, mul_one]
  let z : Fin n → ℂ := y_i + w
  have hz_mem : z ∈ closedBox y_i r_i := by
    rw [mem_closedBox_iff, add_sub_cancel_left, hw_norm]
  have hJac_pert : matrixBoxNorm (Y * (JF t_i y_i - JF t_i z)) ≤ 1 := by
    have h1 := hTaylor z hz_mem
    have hterm_le : ∀ k : ℕ,
        (if 2 ≤ k then
          (k : ℝ) * (matrixBoxNorm (Y * JkF t_i k y_i) / (Nat.factorial k : ℝ)) * r_i ^ (k - 1)
        else 0) ≤
        (if 2 ≤ k then (k : ℝ) * u ^ (k - 1) else 0) := by
      intro k
      split_ifs with hk
      · have hg := term_le_smaleGamma_pow hbdd hk
        calc
          (k : ℝ) * (matrixBoxNorm (Y * JkF t_i k y_i) / (Nat.factorial k : ℝ)) * r_i ^ (k - 1)
            ≤ (k : ℝ) * (γ ^ (k - 1)) * r_i ^ (k - 1) := by gcongr
          _ = (k : ℝ) * (γ * r_i) ^ (k - 1) := by rw [mul_pow, mul_assoc]
          _ = (k : ℝ) * u ^ (k - 1) := rfl
      · exact le_rfl
    have hsum_u : Summable (fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) * u ^ (k - 1) else 0) :=
      (hasSum_k_mul_pow_sub_one hu0 hu1).summable
    have hsum_lhs : Summable (fun k : ℕ ↦
        if 2 ≤ k then
          (k : ℝ) * (matrixBoxNorm (Y * JkF t_i k y_i) / (Nat.factorial k : ℝ)) * r_i ^ (k - 1)
        else 0) :=
      Summable.of_nonneg_of_le
        (fun k ↦ by
          split_ifs
          · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg (matrixBoxNorm_nonneg _) (Nat.cast_nonneg _))) (pow_nonneg hr.le _)
          · exact le_rfl)
        hterm_le hsum_u
    calc
      matrixBoxNorm (Y * (JF t_i y_i - JF t_i z))
        ≤ ∑' k : ℕ, if 2 ≤ k then
            (k : ℝ) * (matrixBoxNorm (Y * JkF t_i k y_i) / (Nat.factorial k : ℝ)) * r_i ^ (k - 1)
          else 0 := h1
      _ ≤ ∑' k : ℕ, if 2 ≤ k then (k : ℝ) * u ^ (k - 1) else 0 :=
          Summable.tsum_le_tsum hterm_le hsum_lhs hsum_u
      _ = 1 / (1 - u) ^ 2 - 1 := tsum_k_mul_pow_sub_one hu0 hu1
      _ ≤ 1 := one_div_one_sub_sq_sub_one_le_one hu
  have hK_z : boxNorm (-(Y.mulVec (F t_i y_i)) + (1 - Y * JF t_i z).mulVec w) ≤ r_i * ρ :=
    le_trans (boxNorm_le_intervalVecNorm
      (mem_krawczykOperator (F t_i) y_i hr.le Y (hEnc z hz_mem) hw_norm.le)) hK
  have hJF_unit : IsUnit (JF t_i y_i).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    have hinv0 : ((JF t_i y_i)⁻¹).det = 0 := by
      rw [Matrix.det_nonsing_inv, hdet0, Ring.inverse_zero]
    exact hY.ne_zero hinv0
  have hY_mul : Y * JF t_i y_i = 1 := Matrix.nonsing_inv_mul (JF t_i y_i) hJF_unit
  have hId_eq : 1 - Y * JF t_i z = Y * (JF t_i y_i - JF t_i z) := by
    calc
      1 - Y * JF t_i z
        = Y * JF t_i y_i - Y * JF t_i z := by rw [hY_mul]
      _ = Y * (JF t_i y_i - JF t_i z) := (Matrix.mul_sub _ _ _).symm
  rw [hId_eq] at hK_z
  have hbeta_le : smaleBeta (F t_i) (JF t_i) y_i ≤ r_i * (ρ + 1) := by
    have hneg : boxNorm (-(Y.mulVec (F t_i y_i))) = smaleBeta (F t_i) (JF t_i) y_i :=
      boxNorm_neg _
    have hdecomp : -(Y.mulVec (F t_i y_i)) =
        (-(Y.mulVec (F t_i y_i)) + (Y * (JF t_i y_i - JF t_i z)).mulVec w) -
          (Y * (JF t_i y_i - JF t_i z)).mulVec w := by
      abel
    have hpert_w : boxNorm ((Y * (JF t_i y_i - JF t_i z)).mulVec w) ≤ r_i := by
      calc
        boxNorm ((Y * (JF t_i y_i - JF t_i z)).mulVec w)
          ≤ matrixBoxNorm (Y * (JF t_i y_i - JF t_i z)) * boxNorm w :=
            boxNorm_mulVec_le _ _
        _ ≤ 1 * r_i := mul_le_mul hJac_pert hw_norm.le (boxNorm_nonneg w) zero_le_one
        _ = r_i := one_mul r_i
    calc
      smaleBeta (F t_i) (JF t_i) y_i
        = boxNorm (-(Y.mulVec (F t_i y_i))) := hneg.symm
      _ ≤ boxNorm (-(Y.mulVec (F t_i y_i)) + (Y * (JF t_i y_i - JF t_i z)).mulVec w) +
            boxNorm ((Y * (JF t_i y_i - JF t_i z)).mulVec w) := by
          conv_lhs => rw [hdecomp]
          exact boxNorm_sub_le _ _
      _ ≤ r_i * ρ + r_i := add_le_add hK_z hpert_w
      _ = r_i * (ρ + 1) := by ring
  rw [ge_iff_le, div_le_iff₀ (by linarith)]
  exact hbeta_le

end

end Papers.arxiv_2512_01355

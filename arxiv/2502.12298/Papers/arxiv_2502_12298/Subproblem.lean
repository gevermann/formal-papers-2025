module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ranganath, Mukesh Singhal, Roummel
   Marcia, "Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic
   Regularization", arXiv:2502.12298, https://arxiv.org/abs/2502.12298v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12298.WindowSpectral

/-!
# Shape-Changing Cubic Subproblems and Algorithm 1 Invariants (`arXiv:2502.12298`)

Formalizes the cubic regularization subproblem derivations and Algorithm 1 transition invariants in
`Sections/LimitedSimRank1.tex`:

1. **Shape-changing $\ell_3$-rotated norm and closed-form cubic subproblems**: `n^{-1/6} ‖s‖₂ ≤
‖s‖_U ≤ ‖s‖₂`, explicit 1D positive/negative-gradient
   roots, full diagonalized step, $U_\perp$-free practical step, global optimality, unconditional
   Cauchy-ray optimality, and bridge to `Optimization.hilbertCubicModel`.
2. **Algorithm 1 invariants**: objective monotonicity, regularization
   positivity, and finite termination along `arcsLsr1BoundedIter`.

## Source correspondence

- `Sections/LimitedSimRank1.tex`:
  - Shape-changing norm bounds: `shapeNorm_equiv_l2`.
  - `\label{eq:modcr1}`, `\label{eq:sstar}`: `paperCubic1DStep_eq_cubic1DMin_of`,
    `cubic1D_zero_neg_paperCubic1DStep`, `cubic1D_paperCubic1DStep_le_ray`,
    `paperCubic1DStep_of_pos`, `paperCubic1DStep_of_neg`, `paperFullCubicStep_eq_rotated`,
    `paperFullCubicStep_isMin_of_smooth`, `paperFullCubicStep_le_ray`,
    `cubicModel_paperStep_le_ray`.
  - `\label{eq:mparallel}`–`\label{eq:alphastar}`: `cubicModel_eq_parallel_add_perp`,
    `paperPracticalCubicStep_eq_cubicPracticalStep_of`, `paperPracticalCubicStep_isMin`,
    `paperPracticalCubicStep_le_ray`, `hilbertCubicModel_lsr1_eq_cubicModel`,
    `arcsLsr1TrialStep_isMin`.
  - `\label{alg:LSR1ARC}`: `arcsLsr1Step_f_antitone`, `arcsLsr1Step_mu_pos`,
    `arcsLsr1BoundedIter_mu_pos`, `arcsLsr1BoundedIter_antitone`,
    `arcsLsr1BoundedIter_stabilizes`.

## Formalization notes

See `Papers/arxiv_2502_12298/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2502_12298/Errata.lean`.
-/

public section

namespace Papers.arxiv_2502_12298

open Matrix Optimization PaperLib.Optimization
open scoped InnerProductSpace

section ShapeNormAndCubic

/-- Shape-changing $\ell_3$-rotated norm equivalence: for `0 < n` and orthogonal `U`
(`Uᵀ * U = 1`), `n ^ (-(1 / 6)) * ‖s‖₂ ≤ shapeNorm U s ≤ ‖s‖₂`. -/
theorem shapeNorm_equiv_l2 {n : ℕ} (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (s : Fin n → ℝ) :
    (n : ℝ) ^ (-(1 / 6 : ℝ)) * ‖WithLp.toLp 2 s‖ ≤ shapeNorm U s ∧
      shapeNorm U s ≤ ‖WithLp.toLp 2 s‖ := by
  refine ⟨?_, shapeNorm_le_norm hU s⟩
  have hle : ‖WithLp.toLp 2 s‖ ≤ (n : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s := by
    simpa [Fintype.card_fin] using norm_le_card_rpow_mul_shapeNorm hU s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hmul : (n : ℝ) ^ (-(1 / 6 : ℝ)) * ‖WithLp.toLp 2 s‖ ≤
      (n : ℝ) ^ (-(1 / 6 : ℝ)) * ((n : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s) :=
    mul_le_mul_of_nonneg_left hle hrpow_pos.le
  calc (n : ℝ) ^ (-(1 / 6 : ℝ)) * ‖WithLp.toLp 2 s‖
      ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) * ((n : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s) := hmul
    _ = ((n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ)) * shapeNorm U s :=
      (mul_assoc _ _ _).symm
    _ = shapeNorm U s := by
      rw [Real.rpow_neg hn_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', one_mul]

/-- Outside the degenerate zero-gradient negative-curvature case (`g = 0 ∧ lam < 0`),
`paperCubic1DStep` agrees with `cubic1DMin`. -/
theorem paperCubic1DStep_eq_cubic1DMin_of {g lam mu : ℝ} (h : g ≠ 0 ∨ 0 ≤ lam) :
    paperCubic1DStep g lam mu = cubic1DMin g lam mu := by
  rw [paperCubic1DStep_def, paperCubicCoeff_def]
  exact smoothCubicCoeff_mul_neg_eq_cubic1DMin_of h

/-- At `g = 0` and `lam < 0` with `0 < mu`, `paperCubic1DStep` vanishes at `0` (value `0`),
while `cubic1DMin` selects `-lam / mu > 0` with negative objective value `lam^3 / (6 * mu^2)`. -/
theorem cubic1D_zero_neg_paperCubic1DStep {lam mu : ℝ} (hlam : lam < 0) (hmu : 0 < mu) :
    paperCubic1DStep 0 lam mu = 0 ∧
      cubic1D 0 lam mu 0 = 0 ∧
      cubic1DMin 0 lam mu = -lam / mu ∧
      0 < cubic1DMin 0 lam mu ∧
      cubic1D 0 lam mu (cubic1DMin 0 lam mu) = lam ^ 3 / (6 * mu ^ 2) ∧
      cubic1D 0 lam mu (cubic1DMin 0 lam mu) < 0 := by
  have hmin : cubic1DMin 0 lam mu = -lam / mu := by
    rw [cubic1DMin_def, ite_eq_left ⟨rfl, hlam⟩]
  have hpos : 0 < -lam / mu := div_pos (neg_pos.mpr hlam) hmu
  have hval : cubic1D 0 lam mu (-lam / mu) = lam ^ 3 / (6 * mu ^ 2) := by
    rw [cubic1D_def, abs_of_pos hpos, zero_mul, zero_add]
    have hmu_ne : mu ≠ 0 := hmu.ne'
    field_simp
    ring
  have hlt : lam ^ 3 / (6 * mu ^ 2) < 0 := by
    have hnum : lam ^ 3 < 0 := Odd.pow_neg (by decide) hlam
    exact div_neg_of_neg_of_pos hnum (by positivity)
  refine ⟨paperCubic1DStep_zero lam mu, cubic1D_zero 0 lam mu, hmin, ?_, ?_, ?_⟩
  · rwa [hmin]
  · rwa [hmin]
  · rw [hmin, hval]
    exact hlt

/-- Cauchy-ray optimality of `paperCubic1DStep`: for `0 < mu` and `0 ≤ t`,
`cubic1D g lam mu (paperCubic1DStep g lam mu) ≤ cubic1D g lam mu (-t * g)`. -/
theorem cubic1D_paperCubic1DStep_le_ray (g lam : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    ∀ t : ℝ, 0 ≤ t →
      cubic1D g lam mu (paperCubic1DStep g lam mu) ≤ cubic1D g lam mu (-t * g) := by
  intro t _
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [paperCubic1DStep_eq_cubic1DMin_of (Or.inl hg)]
    exact cubic1DMin_isMinOn g lam hmu (-t * g)

/-- Positive-gradient 1D closed-form branch: when `0 < g` and `0 < mu`, `paperCubic1DStep g lam mu`
equals `(-lam + √(lam² + 4 g μ)) / (-2μ)`, is strictly negative, and solves
`m'_-(s) = g + lam * s - mu * s² = 0`. -/
theorem paperCubic1DStep_of_pos {g lam mu : ℝ} (hg : 0 < g) (hmu : 0 < mu) :
    let s := paperCubic1DStep g lam mu;
    s = (-lam + Real.sqrt (lam ^ 2 + 4 * g * mu)) / (-2 * mu) ∧
      s < 0 ∧ g + lam * s - mu * s ^ 2 = 0 := by
  dsimp only
  set S := Real.sqrt (lam ^ 2 + 4 * g * mu)
  have habs : |g| = g := abs_of_pos hg
  have hsq : S ^ 2 = lam ^ 2 + 4 * g * mu := Real.sq_sqrt (by positivity)
  have hlt : |lam| < S := by
    have h1 : lam ^ 2 < lam ^ 2 + 4 * g * mu := by linarith [mul_pos hg hmu]
    calc |lam| = Real.sqrt (lam ^ 2) := (Real.sqrt_sq_eq_abs lam).symm
      _ < S := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hden_pos : 0 < lam + S := by linarith [neg_abs_le lam, hlt]
  have hs_eq : paperCubic1DStep g lam mu = (-lam + S) / (-2 * mu) := by
    rw [paperCubic1DStep_def, paperCubicCoeff_eq, habs]
    change -(2 / (lam + S)) * g = (-lam + S) / (-2 * mu)
    have hmul : (lam + S) * (-lam + S) = 4 * g * mu := by nlinarith [hsq]
    have hmu_ne : mu ≠ 0 := hmu.ne'
    have hden_ne : lam + S ≠ 0 := hden_pos.ne'
    field_simp
    nlinarith [hmul]
  have hs_neg : paperCubic1DStep g lam mu < 0 := by
    rw [paperCubic1DStep_def, paperCubicCoeff_eq, habs]
    have : 0 < 2 / (lam + S) * g := mul_pos (div_pos zero_lt_two hden_pos) hg
    linarith
  have hs_root : g + lam * paperCubic1DStep g lam mu -
      mu * (paperCubic1DStep g lam mu) ^ 2 = 0 := by
    rw [hs_eq]
    have hmu_ne : mu ≠ 0 := hmu.ne'
    field_simp
    nlinarith [hsq]
  exact ⟨hs_eq, hs_neg, hs_root⟩

/-- Negative-gradient 1D closed-form branch: when `g < 0` and `0 < mu`, `paperCubic1DStep g lam mu`
equals `(-lam + √(lam² - 4 g μ)) / (2μ)`, is strictly positive, and solves
`m'_+(s) = g + lam * s + mu * s² = 0`. -/
theorem paperCubic1DStep_of_neg {g lam mu : ℝ} (hg : g < 0) (hmu : 0 < mu) :
    let s := paperCubic1DStep g lam mu;
    s = (-lam + Real.sqrt (lam ^ 2 - 4 * g * mu)) / (2 * mu) ∧
      0 < s ∧ g + lam * s + mu * s ^ 2 = 0 := by
  dsimp only
  set S := Real.sqrt (lam ^ 2 - 4 * g * mu)
  have habs : |g| = -g := abs_of_neg hg
  have hsq : S ^ 2 = lam ^ 2 - 4 * g * mu :=
    Real.sq_sqrt (by nlinarith [sq_nonneg lam, mul_neg_of_neg_of_pos hg hmu])
  have hlt : |lam| < S := by
    have h1 : lam ^ 2 < lam ^ 2 - 4 * g * mu := by nlinarith [mul_neg_of_neg_of_pos hg hmu]
    calc |lam| = Real.sqrt (lam ^ 2) := (Real.sqrt_sq_eq_abs lam).symm
      _ < S := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hden_pos : 0 < lam + S := by linarith [neg_abs_le lam, hlt]
  have hs_eq : paperCubic1DStep g lam mu = (-lam + S) / (2 * mu) := by
    rw [paperCubic1DStep_def, paperCubicCoeff_eq, habs]
    have hrad : lam ^ 2 + 4 * -g * mu = lam ^ 2 - 4 * g * mu := by ring
    rw [hrad]
    change -(2 / (lam + S)) * g = (-lam + S) / (2 * mu)
    have hmul : (lam + S) * (-lam + S) = -4 * g * mu := by nlinarith [hsq]
    have hmu_ne : mu ≠ 0 := hmu.ne'
    have hden_ne : lam + S ≠ 0 := hden_pos.ne'
    field_simp
    nlinarith [hmul]
  have hs_pos : 0 < paperCubic1DStep g lam mu := by
    rw [hs_eq]
    refine div_pos ?_ (by positivity)
    have : 0 < S - lam := by linarith [le_abs_self lam, hlt]
    linarith
  have hs_root : g + lam * paperCubic1DStep g lam mu +
      mu * (paperCubic1DStep g lam mu) ^ 2 = 0 := by
    rw [hs_eq]
    have hmu_ne : mu ≠ 0 := hmu.ne'
    field_simp
    nlinarith [hsq]
  exact ⟨hs_eq, hs_pos, hs_root⟩

/-- Diagonalized `paperFullCubicStep` equals the orthogonal transform
`U *ᵥ (fun i ↦ paperCubic1DStep ((Uᵀ *ᵥ g) i) (lam i) mu)`. -/
theorem paperFullCubicStep_eq_rotated {n : ℕ} (g lam : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (mu : ℝ) :
    paperFullCubicStep g lam U mu =
      U *ᵥ (fun i ↦ paperCubic1DStep ((Uᵀ *ᵥ g) i) (lam i) mu) := by
  rw [paperFullCubicStep_def, ← Matrix.mulVec_neg]
  refine congrArg (U *ᵥ ·) ?_
  ext i
  rw [Pi.neg_apply, Matrix.mulVec_diagonal, paperCubic1DStep_def]
  ring

/-- Global optimality of `paperFullCubicStep` whenever every eigenmode satisfies
`(Uᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ lam i`. -/
theorem paperFullCubicStep_isMin_of_smooth {n : ℕ} (f0 : ℝ) (g : Fin n → ℝ)
    {B U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (hU : Uᵀ * U = 1)
    (hB : B = U * Matrix.diagonal lam * Uᵀ) {mu : ℝ} (hmu : 0 < mu)
    (hSmooth : ∀ i : Fin n, (Uᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ lam i) (s : Fin n → ℝ) :
    cubicModel f0 g B U mu (paperFullCubicStep g lam U mu) ≤ cubicModel f0 g B U mu s := by
  have heq : paperFullCubicStep g lam U mu =
      U *ᵥ (fun i ↦ cubic1DMin ((Uᵀ *ᵥ g) i) (lam i) mu) := by
    rw [paperFullCubicStep_eq_rotated]
    refine congrArg (U *ᵥ ·) ?_
    ext i
    exact paperCubic1DStep_eq_cubic1DMin_of (hSmooth i)
  rw [heq]
  exact cubicModel_min_of_diag f0 g hU hB hmu s

/-- Cauchy-ray optimality of the rotated smooth-branch step `paperCubic1DStep` on `cubicModel`
for all `0 ≤ t`. -/
theorem cubicModel_paperStep_le_ray {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f0 : ℝ) (g : ι → ℝ) {B U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hU : Uᵀ * U = 1) (hB : B = U * Matrix.diagonal lam * Uᵀ) {mu : ℝ} (hmu : 0 < mu)
    (t : ℝ) (ht : 0 ≤ t) :
    cubicModel f0 g B U mu (U *ᵥ fun i ↦ paperCubic1DStep ((Uᵀ *ᵥ g) i) (lam i) mu) ≤
      cubicModel f0 g B U mu (-t • g) := by
  rw [cubicModel_eq_sum f0 g hU hB mu, cubicModel_eq_sum f0 g hU hB mu]
  have hrot : Uᵀ *ᵥ (U *ᵥ fun i ↦ paperCubic1DStep ((Uᵀ *ᵥ g) i) (lam i) mu) =
      fun i ↦ paperCubic1DStep ((Uᵀ *ᵥ g) i) (lam i) mu := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hray : Uᵀ *ᵥ (-t • g) = fun i ↦ -t * (Uᵀ *ᵥ g) i := by
    ext i
    rw [neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul]
    simp [smul_eq_mul]
  rw [hrot, hray]
  gcongr with i
  exact cubic1D_paperCubic1DStep_le_ray ((Uᵀ *ᵥ g) i) (lam i) hmu t ht

/-- Unconditional Cauchy-ray optimality of `paperFullCubicStep` along `{-t • g | t ≥ 0}`, even
without the non-degeneracy hypothesis `(Uᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ lam i`. -/
theorem paperFullCubicStep_le_ray {n : ℕ} (f0 : ℝ) (g : Fin n → ℝ)
    {B U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (hU : Uᵀ * U = 1)
    (hB : B = U * Matrix.diagonal lam * Uᵀ) {mu : ℝ} (hmu : 0 < mu)
    (t : ℝ) (ht : 0 ≤ t) :
    cubicModel f0 g B U mu (paperFullCubicStep g lam U mu) ≤ cubicModel f0 g B U mu (-t • g) := by
  rw [paperFullCubicStep_eq_rotated]
  exact cubicModel_paperStep_le_ray f0 g hU hB hmu t ht

private lemma sum_split_fin {n k : ℕ} (hkn : k ≤ n) (φ : Fin n → ℝ) :
    ∑ i : Fin n, φ i =
      (∑ p : Fin k, φ (Fin.castLE hkn p)) + (∑ j : Fin (n - k), φ ⟨k + j.1, by omega⟩) := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := {
    toFun := Sum.elim (Fin.castLE hkn) (fun j ↦ ⟨k + j.1, by omega⟩)
    invFun := fun i ↦ if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k, by omega⟩
    left_inv := fun x ↦ by
      rcases x with p | j
      · simp [p.isLt]
      · have : ¬(k + j.1 < k) := by omega
        simp [this]
    right_inv := fun i ↦ by
      dsimp only; split_ifs with h
      · rfl
      · apply Fin.ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun x ↦ φ (e x)) φ (fun _ ↦ rfl), Fintype.sum_sum_type]
  rfl

private lemma mul_diagonal_mul_transpose_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (d : κ → ℝ) (r₁ r₂ : ι) :
    (A * Matrix.diagonal d * Aᵀ) r₁ r₂ = ∑ i : κ, A r₁ i * (d i * A r₂ i) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.transpose_apply]

/-- Parallel/orthogonal block separation of `cubicModel`. -/
theorem cubicModel_eq_parallel_add_perp {n k : ℕ} (hkn : k ≤ n) (f0 : ℝ) (g : Fin n → ℝ)
    {U_par : Matrix (Fin n) (Fin k) ℝ} {U_perp : Matrix (Fin n) (Fin (n - k)) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_par : U_par = U.submatrix id (Fin.castLE hkn))
    (hU_perp : U_perp = U.submatrix id (fun j ↦ ⟨k + j.1, by omega⟩))
    (hU : Uᵀ * U = 1) {B : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin k → ℝ} {delta : ℝ}
    (hB : B = U_par * Matrix.diagonal lam_hat * U_parᵀ + delta • 1)
    (mu : ℝ) (s : Fin n → ℝ) :
    let gPar := U_parᵀ *ᵥ g;
    let gPerp := U_perpᵀ *ᵥ g;
    let sPar := U_parᵀ *ᵥ s;
    let sPerp := U_perpᵀ *ᵥ s;
    cubicModel f0 g B U mu s = f0 +
      (gPar ⬝ᵥ sPar + (1 / 2) * (sPar ⬝ᵥ (Matrix.diagonal (fun p ↦ delta + lam_hat p) *ᵥ sPar)) +
        (mu / 3) * ∑ p : Fin k, |sPar p| ^ 3) +
      (gPerp ⬝ᵥ sPerp + (delta / 2) * (sPerp ⬝ᵥ sPerp) +
        (mu / 3) * ∑ j : Fin (n - k), |sPerp j| ^ 3) := by
  dsimp only
  have hUT : U * Uᵀ = 1 := mul_eq_one_comm.mpr hU
  let lam : Fin n → ℝ := fun i ↦ if h : i.1 < k then delta + lam_hat ⟨i.1, h⟩ else delta
  have hB_diag : B = U * Matrix.diagonal lam * Uᵀ := by
    ext r₁ r₂
    have hpar_part : ∑ p : Fin k,
        U r₁ (Fin.castLE hkn p) * (lam (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p)) =
        (∑ p : Fin k, U_par r₁ p * (lam_hat p * U_par r₂ p)) +
          delta * ∑ p : Fin k, U r₁ (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp : lam (Fin.castLE hkn p) = delta + lam_hat p := by simp [lam, p.isLt]
      rw [hp, hU_par]; simp only [Matrix.submatrix_apply, id_eq]; ring
    have hperp_part : ∑ j : Fin (n - k),
        U r₁ ⟨k + j.1, by omega⟩ * (lam ⟨k + j.1, by omega⟩ * U r₂ ⟨k + j.1, by omega⟩) =
        delta * ∑ j : Fin (n - k), U r₁ ⟨k + j.1, by omega⟩ * U r₂ ⟨k + j.1, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : ¬(k + j.1 < k) := by omega
      have hj : lam ⟨k + j.1, by omega⟩ = delta := by simp [lam, this]
      rw [hj]; ring
    have hUT_entry :
        (∑ p : Fin k, U r₁ (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p)) +
          (∑ j : Fin (n - k), U r₁ ⟨k + j.1, by omega⟩ * U r₂ ⟨k + j.1, by omega⟩) =
          if r₁ = r₂ then 1 else 0 := by
      rw [← sum_split_fin hkn (fun i ↦ U r₁ i * U r₂ i)]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hUT r₁) r₂
    rw [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_diagonal_mul_transpose_apply U_par lam_hat,
      mul_diagonal_mul_transpose_apply U lam, sum_split_fin hkn, hpar_part, hperp_part]
    have hsum_delta :
        delta * ∑ p : Fin k, U r₁ (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p) +
          delta * ∑ j : Fin (n - k), U r₁ ⟨k + j.1, by omega⟩ * U r₂ ⟨k + j.1, by omega⟩ =
          delta * if r₁ = r₂ then 1 else 0 := by rw [← mul_add, hUT_entry]
    linarith [hsum_delta]
  rw [cubicModel_eq_sum f0 g hU hB_diag mu s, sum_split_fin hkn]
  have hpar_g : ∀ p : Fin k, (Uᵀ *ᵥ g) (Fin.castLE hkn p) = (U_parᵀ *ᵥ g) p := fun p ↦ by
    simp [Matrix.mulVec, dotProduct, hU_par]
  have hpar_s : ∀ p : Fin k, (Uᵀ *ᵥ s) (Fin.castLE hkn p) = (U_parᵀ *ᵥ s) p := fun p ↦ by
    simp [Matrix.mulVec, dotProduct, hU_par]
  have hperp_g : ∀ j : Fin (n - k), (Uᵀ *ᵥ g) ⟨k + j.1, by omega⟩ = (U_perpᵀ *ᵥ g) j :=
    fun j ↦ by simp [Matrix.mulVec, dotProduct, hU_perp]
  have hperp_s : ∀ j : Fin (n - k), (Uᵀ *ᵥ s) ⟨k + j.1, by omega⟩ = (U_perpᵀ *ᵥ s) j :=
    fun j ↦ by simp [Matrix.mulVec, dotProduct, hU_perp]
  have hpar_block :
      ∑ p : Fin k, cubic1D ((Uᵀ *ᵥ g) (Fin.castLE hkn p)) (lam (Fin.castLE hkn p)) mu
        ((Uᵀ *ᵥ s) (Fin.castLE hkn p)) =
      (U_parᵀ *ᵥ g) ⬝ᵥ (U_parᵀ *ᵥ s) +
        (1 / 2) * ((U_parᵀ *ᵥ s) ⬝ᵥ
          (Matrix.diagonal (fun p ↦ delta + lam_hat p) *ᵥ (U_parᵀ *ᵥ s))) +
        (mu / 3) * ∑ p : Fin k, |(U_parᵀ *ᵥ s) p| ^ 3 := by
    have h1 : ∀ p : Fin k, lam (Fin.castLE hkn p) = delta + lam_hat p := fun p ↦ by
      simp [lam, p.isLt]
    simp_rw [hpar_g, hpar_s, h1, cubic1D_def, Finset.sum_add_distrib]
    have hquad_par :
        ∑ p : Fin k, 1 / 2 * (delta + lam_hat p) * (U_parᵀ *ᵥ s) p ^ 2 =
          (1 / 2) * ((U_parᵀ *ᵥ s) ⬝ᵥ
            (Matrix.diagonal (fun p ↦ delta + lam_hat p) *ᵥ (U_parᵀ *ᵥ s))) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mulVec_diagonal]
      ring
    have hcub_par :
        ∑ p : Fin k, mu / 3 * |(U_parᵀ *ᵥ s) p| ^ 3 =
          (mu / 3) * ∑ p : Fin k, |(U_parᵀ *ᵥ s) p| ^ 3 := by
      rw [Finset.mul_sum]
    rw [hquad_par, hcub_par]
    rfl
  have hperp_block :
      ∑ j : Fin (n - k), cubic1D ((Uᵀ *ᵥ g) ⟨k + j.1, by omega⟩) (lam ⟨k + j.1, by omega⟩) mu
        ((Uᵀ *ᵥ s) ⟨k + j.1, by omega⟩) =
      (U_perpᵀ *ᵥ g) ⬝ᵥ (U_perpᵀ *ᵥ s) + (delta / 2) * ((U_perpᵀ *ᵥ s) ⬝ᵥ (U_perpᵀ *ᵥ s)) +
        (mu / 3) * ∑ j : Fin (n - k), |(U_perpᵀ *ᵥ s) j| ^ 3 := by
    have h2 : ∀ j : Fin (n - k), lam ⟨k + j.1, by omega⟩ = delta := fun j ↦ by
      have : ¬(k + j.1 < k) := by omega
      simp [lam, this]
    simp_rw [hperp_g, hperp_s, h2, cubic1D_def, Finset.sum_add_distrib]
    have hquad_perp :
        ∑ j : Fin (n - k), 1 / 2 * delta * (U_perpᵀ *ᵥ s) j ^ 2 =
          (delta / 2) * ((U_perpᵀ *ᵥ s) ⬝ᵥ (U_perpᵀ *ᵥ s)) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hcub_perp :
        ∑ j : Fin (n - k), mu / 3 * |(U_perpᵀ *ᵥ s) j| ^ 3 =
          (mu / 3) * ∑ j : Fin (n - k), |(U_perpᵀ *ᵥ s) j| ^ 3 := by
      rw [Finset.mul_sum]
    rw [hquad_perp, hcub_perp]
    rfl
  rw [hpar_block, hperp_block]
  ring

/-- When every parallel gradient coordinate satisfies `(U_parᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ delta + lam_hat i`,
the paper's practical step `paperPracticalCubicStep` equals `Optimization.cubicPracticalStep`. -/
theorem paperPracticalCubicStep_eq_cubicPracticalStep_of {n k : ℕ}
    (U_par : Matrix (Fin n) (Fin k) ℝ) (g : Fin n → ℝ) (lam_hat : Fin k → ℝ) {delta mu : ℝ}
    (hReg : ∀ i : Fin k, (U_parᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ delta + lam_hat i) :
    paperPracticalCubicStep U_par g lam_hat delta mu =
      cubicPracticalStep U_par g lam_hat delta mu := by
  rw [paperPracticalCubicStep_def]
  dsimp only
  simp_rw [paperCubicCoeff_def]
  exact (cubicPracticalStep_eq_matrix_formula U_par g lam_hat hReg).symm

/-- Global optimality of `paperPracticalCubicStep` when `0 < delta`, `0 < mu`,
`U = [U_par | U_perp]` is orthogonal with `U_perp` aligned to `g`, and the smooth-branch
condition holds on parallel coordinates. -/
theorem paperPracticalCubicStep_isMin {n k : ℕ} (hkn : k ≤ n)
    {U_par : Matrix (Fin n) (Fin k) ℝ} {U_perp : Matrix (Fin n) (Fin (n - k)) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_par : U_par = U.submatrix id (Fin.castLE hkn))
    (hU_perp : U_perp = U.submatrix id (fun j ↦ ⟨k + j.1, by omega⟩))
    (hU : Uᵀ * U = 1) {g : Fin n → ℝ}
    (hAlign : ∀ j : Fin (n - k), 0 < (j : ℕ) → (fun r ↦ U_perp r j) ⬝ᵥ g = 0)
    {B : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin k → ℝ} {delta : ℝ}
    (hB : B = U_par * Matrix.diagonal lam_hat * U_parᵀ + delta • 1)
    (hdelta : 0 < delta) {mu : ℝ} (hmu : 0 < mu)
    (hReg : ∀ i : Fin k, (U_parᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ delta + lam_hat i)
    (f0 : ℝ) (s : Fin n → ℝ) :
    cubicModel f0 g B U mu (paperPracticalCubicStep U_par g lam_hat delta mu) ≤
      cubicModel f0 g B U mu s := by
  rw [paperPracticalCubicStep_eq_cubicPracticalStep_of U_par g lam_hat hReg]
  exact cubicPracticalStep_isMin hkn hU_par hU_perp hU hAlign hB hdelta hmu f0 s

/-- Unconditional Cauchy-ray optimality of `paperPracticalCubicStep` along `{-t • g | t ≥ 0}` for
`0 < mu` and aligned `U_perp`, even when `(U_parᵀ *ᵥ g) i = 0` and `delta + lam_hat i < 0`. -/
theorem paperPracticalCubicStep_le_ray {n k : ℕ} (hkn : k ≤ n)
    {U_par : Matrix (Fin n) (Fin k) ℝ} {U_perp : Matrix (Fin n) (Fin (n - k)) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_par : U_par = U.submatrix id (Fin.castLE hkn))
    (hU_perp : U_perp = U.submatrix id (fun j ↦ ⟨k + j.1, by omega⟩))
    (hU : Uᵀ * U = 1) {g : Fin n → ℝ}
    (hAlign : ∀ j : Fin (n - k), 0 < (j : ℕ) → (fun r ↦ U_perp r j) ⬝ᵥ g = 0)
    {B : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin k → ℝ} {delta : ℝ}
    (hB : B = U_par * Matrix.diagonal lam_hat * U_parᵀ + delta • 1)
    {mu : ℝ} (hmu : 0 < mu) (f0 t : ℝ) (ht : 0 ≤ t) :
    cubicModel f0 g B U mu (paperPracticalCubicStep U_par g lam_hat delta mu) ≤
      cubicModel f0 g B U mu (-t • g) := by
  let sStar := paperPracticalCubicStep U_par g lam_hat delta mu
  rw [cubicModel_eq_parallel_add_perp hkn f0 g hU_par hU_perp hU hB mu sStar,
    cubicModel_eq_parallel_add_perp hkn f0 g hU_par hU_perp hU hB mu (-t • g)]
  have hUU_par : U_parᵀ * U_par = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hU_par,
      Matrix.submatrix_apply, id_eq]
    have hdot := congrFun (congrFun hU (Fin.castLE hkn p)) (Fin.castLE hkn q)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hdot
  have hUU_par_perp : U_perpᵀ * U_par = 0 := by
    ext j p
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, hU_par, hU_perp,
      Matrix.submatrix_apply, id_eq]
    have hne : (⟨k + j.1, by omega⟩ : Fin n) ≠ Fin.castLE hkn p := by
      simp [Fin.ext_iff]; omega
    have hdot := congrFun (congrFun hU ⟨k + j.1, by omega⟩) (Fin.castLE hkn p)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne] using hdot
  let gPar := U_parᵀ *ᵥ g
  let gPerpNorm := Real.sqrt (max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar))
  let α := practicalAlphaStar delta mu gPerpNorm
  have hsStar_par : U_parᵀ *ᵥ sStar = fun p ↦ paperCubic1DStep (gPar p) (delta + lam_hat p) mu := by
    change U_parᵀ *ᵥ paperPracticalCubicStep U_par g lam_hat delta mu = _
    rw [paperPracticalCubicStep_def]
    dsimp only
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU_par, Matrix.one_mulVec]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, paperCubic1DStep_def, gPar]
    ring
  have hsStar_perp : U_perpᵀ *ᵥ sStar = (-α) • (U_perpᵀ *ᵥ g) := by
    change U_perpᵀ *ᵥ paperPracticalCubicStep U_par g lam_hat delta mu = _
    rw [paperPracticalCubicStep_def]
    dsimp only
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU_par_perp,
      Matrix.zero_mulVec, add_zero]
  have hray_par : U_parᵀ *ᵥ (-t • g) = fun p ↦ -t * gPar p := by
    ext p; rw [neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul]; simp [gPar, smul_eq_mul]
  have hray_perp : U_perpᵀ *ᵥ (-t • g) = (-t) • (U_perpᵀ *ᵥ g) := by
    rw [neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_smul]
  have hgPerpNorm : gPerpNorm = ‖WithLp.toLp 2 (U_perpᵀ *ᵥ g)‖ :=
    gPerpNorm_eq_norm_perp hkn hU_par hU_perp hU g
  have hperp_zero : ∀ j : Fin (n - k), 0 < (j : ℕ) → (U_perpᵀ *ᵥ g) j = 0 := fun j hj ↦ by
    simpa [Matrix.mulVec, dotProduct] using hAlign j hj
  have hpar_le :
      (gPar ⬝ᵥ (U_parᵀ *ᵥ sStar) + (1 / 2) * ((U_parᵀ *ᵥ sStar) ⬝ᵥ
          (Matrix.diagonal (fun p ↦ delta + lam_hat p) *ᵥ (U_parᵀ *ᵥ sStar))) +
        (mu / 3) * ∑ p : Fin k, |(U_parᵀ *ᵥ sStar) p| ^ 3) ≤
      (gPar ⬝ᵥ (U_parᵀ *ᵥ (-t • g)) + (1 / 2) * ((U_parᵀ *ᵥ (-t • g)) ⬝ᵥ
          (Matrix.diagonal (fun p ↦ delta + lam_hat p) *ᵥ (U_parᵀ *ᵥ (-t • g)))) +
        (mu / 3) * ∑ p : Fin k, |(U_parᵀ *ᵥ (-t • g)) p| ^ 3) := by
    have hsum_eq : ∀ v : Fin k → ℝ,
        gPar ⬝ᵥ v + (1 / 2) * (v ⬝ᵥ (Matrix.diagonal (fun p ↦ delta + lam_hat p) *ᵥ v)) +
          (mu / 3) * ∑ p : Fin k, |v p| ^ 3 =
        ∑ p : Fin k, cubic1D (gPar p) (delta + lam_hat p) mu (v p) := fun v ↦ by
      simp_rw [cubic1D_def, Finset.sum_add_distrib]
      have hq : ∑ p : Fin k, 1 / 2 * (delta + lam_hat p) * v p ^ 2 =
          (1 / 2) * (v ⬝ᵥ (Matrix.diagonal (fun p ↦ delta + lam_hat p) *ᵥ v)) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.mulVec_diagonal]; ring
      have hc : ∑ p : Fin k, mu / 3 * |v p| ^ 3 = (mu / 3) * ∑ p : Fin k, |v p| ^ 3 := by
        rw [Finset.mul_sum]
      rw [hq, hc]; rfl
    rw [hsum_eq _, hsum_eq _, hsStar_par, hray_par]
    gcongr with p
    exact cubic1D_paperCubic1DStep_le_ray (gPar p) (delta + lam_hat p) hmu t ht
  have hperp_le :
      ((U_perpᵀ *ᵥ g) ⬝ᵥ (U_perpᵀ *ᵥ sStar) +
          (delta / 2) * ((U_perpᵀ *ᵥ sStar) ⬝ᵥ (U_perpᵀ *ᵥ sStar)) +
        (mu / 3) * ∑ j : Fin (n - k), |(U_perpᵀ *ᵥ sStar) j| ^ 3) ≤
      ((U_perpᵀ *ᵥ g) ⬝ᵥ (U_perpᵀ *ᵥ (-t • g)) +
          (delta / 2) * ((U_perpᵀ *ᵥ (-t • g)) ⬝ᵥ (U_perpᵀ *ᵥ (-t • g))) +
        (mu / 3) * ∑ j : Fin (n - k), |(U_perpᵀ *ᵥ (-t • g)) j| ^ 3) := by
    have hsum_eq : ∀ v : Fin (n - k) → ℝ,
        (U_perpᵀ *ᵥ g) ⬝ᵥ v + (delta / 2) * (v ⬝ᵥ v) +
          (mu / 3) * ∑ j : Fin (n - k), |v j| ^ 3 =
        ∑ j : Fin (n - k), cubic1D ((U_perpᵀ *ᵥ g) j) delta mu (v j) := fun v ↦ by
      simp_rw [cubic1D_def, Finset.sum_add_distrib]
      have hq : ∑ j : Fin (n - k), 1 / 2 * delta * v j ^ 2 = (delta / 2) * (v ⬝ᵥ v) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have hc : ∑ j : Fin (n - k), mu / 3 * |v j| ^ 3 =
          (mu / 3) * ∑ j : Fin (n - k), |v j| ^ 3 := by
        rw [Finset.mul_sum]
      rw [hq, hc]; rfl
    rw [hsum_eq _, hsum_eq _, hsStar_perp, hray_perp]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : 0 < (j : ℕ)
    · simp [hperp_zero j hj, Pi.smul_apply, smul_eq_mul]
    · have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hj
      have hother : ∀ j' : Fin (n - k), j' ≠ j → (U_perpᵀ *ᵥ g) j' = 0 := fun j' hne ↦
        hperp_zero j' (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext (h0.trans hj0.symm)))
      have hnorm_j : gPerpNorm = |(U_perpᵀ *ᵥ g) j| := by
        rw [hgPerpNorm, PiLp.norm_eq_of_L2]
        have hsum_sq :
            ∑ j' : Fin (n - k), ‖(U_perpᵀ *ᵥ g) j'‖ ^ 2 = |(U_perpᵀ *ᵥ g) j| ^ 2 := by
          rw [Finset.sum_eq_single j]
          · simp [Real.norm_eq_abs]
          · intro j' _ hne
            simp [hother j' hne]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
        rw [hsum_sq, Real.sqrt_sq (abs_nonneg _)]
      have hα_eq : ((-α) • (U_perpᵀ *ᵥ g)) j =
          paperCubic1DStep ((U_perpᵀ *ᵥ g) j) delta mu := by
        simp only [Pi.smul_apply, smul_eq_mul, paperCubic1DStep_def, paperCubicCoeff_eq,
          α, practicalAlphaStar_def, hnorm_j, mul_right_comm 4 mu |(U_perpᵀ *ᵥ g) j|]
      rw [hα_eq, Pi.smul_apply, smul_eq_mul]
      exact cubic1D_paperCubic1DStep_le_ray ((U_perpᵀ *ᵥ g) j) delta hmu t ht
  linarith

/-- Bridge identifying `hilbertCubicModel` on `EuclideanSpace ℝ (Fin n)` with `cubicModel` on
coordinate vectors `Fin n → ℝ`. -/
theorem hilbertCubicModel_lsr1_eq_cubicModel {n : ℕ} (f0 : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (B U : Matrix (Fin n) (Fin n) ℝ)
    (mu : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    hilbertCubicModel f0 g
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap B)
        (fun v ↦ shapeNorm U v.ofLp) mu s =
      cubicModel f0 g.ofLp B U mu s.ofLp := by
  rw [hilbertCubicModel_def, cubicModel_def]
  have hg : ⟪g, s⟫_ℝ = g.ofLp ⬝ᵥ s.ofLp := by
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  have hB : ⟪s, ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap B) s⟫_ℝ = s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) := by
    rw [PiLp.inner_apply]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.trans_apply,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hg, hB]

/-- Existence of an aligned orthogonal complement makes `arcsLsr1TrialStep` a global minimizer of
`hilbertCubicModel` over `EuclideanSpace ℝ (Fin n)` without computing `U_perp` explicitly. -/
theorem arcsLsr1TrialStep_isMin {n k : ℕ} (hkn : k ≤ n) (f0 : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) {U_par : Matrix (Fin n) (Fin k) ℝ}
    (hUpar : U_parᵀ * U_par = 1) {B : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin k → ℝ}
    {delta : ℝ} (hB : B = U_par * Matrix.diagonal lam_hat * U_parᵀ + delta • 1)
    (hdelta : 0 < delta) {mu : ℝ} (hmu : 0 < mu) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ), Uᵀ * U = 1 ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        hilbertCubicModel f0 g
          ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
            LinearMap.toContinuousLinearMap B)
          (fun w ↦ shapeNorm U w.ofLp) mu
          (arcsLsr1TrialStep U_par g lam_hat delta mu) ≤
        hilbertCubicModel f0 g
          ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
            LinearMap.toContinuousLinearMap B)
          (fun w ↦ shapeNorm U w.ofLp) mu v := by
  obtain ⟨U_perp, U, _, _, hUTU, _, hU_par_sub, hU_perp_sub, _, hAlign⟩ :=
    exists_orthonormal_complement_aligned hkn U_par hUpar g.ofLp
  refine ⟨U, hUTU, fun v ↦ ?_⟩
  rw [hilbertCubicModel_lsr1_eq_cubicModel, hilbertCubicModel_lsr1_eq_cubicModel,
    arcsLsr1TrialStep_ofLp]
  exact cubicPracticalStep_isMin hkn hU_par_sub hU_perp_sub hUTU hAlign hB hdelta hmu
    f0 v.ofLp

end ShapeNormAndCubic

section AlgorithmInvariants

/-- Objective monotonicity under a single repaired ARCs-LSR1 transition whenever `0 < η₁` and the
zero-centered cubic model at the trial step is nonpositive. -/
theorem arcsLsr1Step_f_antitone {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B U : Matrix (Fin n) (Fin n) ℝ} {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁)
    {θ s : EuclideanSpace ℝ (Fin n)} {mu : ℝ}
    (hm : cubicModel 0 (gradient f θ).ofLp B U mu s.ofLp ≤ 0) :
    f (arcsLsr1Step f B U η₁ η₂ γ₁ γ₂ θ s mu).1 ≤ f θ := by
  rw [arcsLsr1Step_def]
  dsimp only
  set mVal := cubicModel 0 (gradient f θ).ofLp B U mu s.ofLp
  set ρ := arcsRatio f θ mVal s
  by_cases hacc : η₁ ≤ ρ
  · rw [arcsNextTheta_of_le hacc]
    have hm_ne : mVal ≠ 0 := by
      intro h0
      have hρ0 : ρ = 0 := by simp [ρ, h0, arcsRatio_zero_model]
      linarith
    have hm_neg : mVal < 0 := lt_of_le_of_ne hm hm_ne
    have hneg_m_pos : 0 < -mVal := neg_pos.mpr hm_neg
    have hmul : η₁ * (-mVal) ≤ f θ - f (θ + s) := by
      dsimp only [ρ] at hacc
      rw [arcsRatio_def] at hacc
      exact (le_div_iff₀ hneg_m_pos).mp hacc
    linarith [mul_pos hη₁ hneg_m_pos]
  · rw [arcsNextTheta_of_lt (not_le.mp hacc)]

/-- Strict positivity of the regularization weight along a single ARCs-LSR1 transition. -/
theorem arcsLsr1Step_mu_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : Matrix (Fin n) (Fin n) ℝ) {η₁ η₂ γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂)
    (θ s : EuclideanSpace ℝ (Fin n)) {mu : ℝ} (hmu : 0 < mu) :
    0 < (arcsLsr1Step f B U η₁ η₂ γ₁ γ₂ θ s mu).2 := by
  rw [arcsLsr1Step_def]
  exact arcsNextMu_pos hmu hγ₁ hγ₁₂

/-- Positivity of the regularization parameter along all iterations of `arcsLsr1BoundedIter`. -/
theorem arcsLsr1BoundedIter_mu_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (εtilde η₁ η₂ : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (kMax k : ℕ) :
    0 < (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2 := by
  classical
  induction k with
  | zero => simpa using hμ₀
  | succ k ih =>
    by_cases hk : k < kMax
    · by_cases hterm : lsr1TerminateCond εtilde (B k)
        (step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
          (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2).ofLp
        (gradient f ((arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1 +
          step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
            (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2) -
          gradient f (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1).ofLp
      · rw [arcsLsr1BoundedIter_succ_stop (hstop := Or.inr hterm)]
        exact ih
      · rw [arcsLsr1BoundedIter_succ_active (hk := hk) (hterm := hterm)]
        exact arcsLsr1Step_mu_pos f (B k) (U k) hγ₁ hγ₁₂ _ _ ih
    · rw [arcsLsr1BoundedIter_succ_stop (hstop := Or.inl (not_lt.mp hk))]
      exact ih

/-- Objective non-increase along `arcsLsr1BoundedIter` whenever `0 < η₁` and each active step
yields a nonpositive zero-centered cubic model value. -/
theorem arcsLsr1BoundedIter_antitone {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B U : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (εtilde : ℝ) {η₁ η₂ γ₁ γ₂ : ℝ} (hη₁ : 0 < η₁)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (kMax : ℕ)
    (hModel : ∀ k, k < kMax →
      let cur := arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k;
      cubicModel 0 (gradient f cur.1).ofLp (B k) (U k) cur.2 (step k cur.1 cur.2).ofLp ≤ 0)
    (k : ℕ) :
    f (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax (k + 1)).1 ≤
      f (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1 := by
  classical
  by_cases hk : k < kMax
  · by_cases hterm : lsr1TerminateCond εtilde (B k)
      (step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
        (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2).ofLp
      (gradient f ((arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1 +
        step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
          (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2) -
        gradient f (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1).ofLp
    · rw [arcsLsr1BoundedIter_succ_stop (hstop := Or.inr hterm)]
    · rw [arcsLsr1BoundedIter_succ_active (hk := hk) (hterm := hterm)]
      exact arcsLsr1Step_f_antitone hη₁ (hModel k hk)
  · rw [arcsLsr1BoundedIter_succ_stop (hstop := Or.inl (not_lt.mp hk))]

/-- Once `k ≥ kMax`, `arcsLsr1BoundedIter` freezes its iterate and regularization weight. -/
theorem arcsLsr1BoundedIter_stabilizes {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (εtilde η₁ η₂ γ₁ γ₂ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (kMax k : ℕ)
    (hk : kMax ≤ k) :
    arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k =
      arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax kMax := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc,
      arcsLsr1BoundedIter_succ_stop (hstop := Or.inl (by omega))]
    exact ih (by omega)

end AlgorithmInvariants

end Papers.arxiv_2502_12298

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09933.Defs
public import Papers.arxiv_2508_09933.Method
public import Papers.arxiv_2508_09933.SpinThreeHalf

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Irrational-Multiple Dichotomy and Counterexample for Spin-3/2 QKT Dynamics

Formalization of the irrational-multiple dichotomy and counterexample for `main.tex:297` from
*Quantum recurrences and the arithmetic of Floquet dynamics* (`arXiv:2508.09933v3`):

* `rat_mul_pi_of_qktUnitary_pow_eq_one`: strict periodicity `U ^ n = 1` (`0 < n`) forces
  `κ ∈ ℚ * π`.
* `not_isQuasiPeriodic_of_transcendental_qktMu`: transcendental `μ` precludes `IsQuasiPeriodic`.
* `qktIrrationalKappa`, `qktIrrationalMu`: counterexample `κ = 3 * arcsin √(2 - √2)`.
* `qktIrrationalKappa_not_rat_mul_pi`: proof that `κ ∉ ℚ * π`.
* `isAlgebraic_qktIrrationalMu`: proof that `μ` is algebraic over `ℚ`.
* `qktUnitary_qktIrrationalMu_pow_eight`, `hasQuasiPeriod_qktUnitary_qktIrrationalMu`,
  `quasiPeriod_qktUnitary_qktIrrationalMu`: proof that `U ^ 8 = (-μ ^ 40) • 1` and exact minimal
  quasi-period `n = 8`.

## Source correspondence

* `main.tex` line 297 (Subsection 3.1; see `README.md#formalization-notes` for details of the
  irrational-multiple counterexample and sharp repairs).
-/

public section

noncomputable section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2508_09933

section IrrationalMultiple

private lemma units_conj_pow {d : ℕ} (u : GL (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    (((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (u : Matrix (Fin d) (Fin d) ℂ)) ^ m =
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A ^ m *
        (u : Matrix (Fin d) (Fin d) ℂ) := by
  induction m with
  | zero => simp [Matrix.mul_assoc]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [Matrix.mul_assoc]
    have hmul : (u : Matrix (Fin d) (Fin d) ℂ) *
        (((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * (A * (u : Matrix (Fin d) (Fin d) ℂ))) =
        A * (u : Matrix (Fin d) (Fin d) ℂ) := by
      simp [← Matrix.mul_assoc]
    rw [hmul]

/-- **Sharp repair 1 (`main.tex:297`)**: strict periodicity `(qktUnitary μ) ^ n = 1` (`0 < n`)
forces `κ` to be a rational multiple of `π`. -/
theorem rat_mul_pi_of_qktUnitary_pow_eq_one {κ : ℝ} {n : ℕ} (hn : 0 < n)
    (hpow : (qktUnitary (Complex.exp (-((κ : ℂ) / 12) * Complex.I))) ^ n = 1) :
    ∃ q : ℚ, κ = (q : ℝ) * Real.pi := by
  have hdet := congrArg Matrix.det hpow
  rw [Matrix.det_pow, det_qktUnitary, Matrix.det_one, ← pow_mul] at hdet
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hdet
  obtain ⟨k, hk⟩ := hdet
  have him := congrArg Complex.im hk
  have him1 :
      ((20 * n : ℕ) * (-((κ : ℂ) / 12) * Complex.I)).im = -((20 * n : ℕ) : ℝ) * (κ / 12) := by
    have heq : (20 * n : ℕ) * (-((κ : ℂ) / 12) * Complex.I) =
        (((-((20 * n : ℕ) : ℝ) * (κ / 12) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [heq]
    simp
  have him2 : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
    have heq : (k : ℂ) * (2 * Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq]
    simp
  rw [him1, him2] at him
  push_cast at him
  refine ⟨-(24 * k) / (20 * (n : ℤ)), ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp [hnR]
  linarith

/-- **Sharp repair 2 (`main.tex:297`)**: if `μ` is transcendental over `ℚ`, then `qktUnitary μ` is
not quasi-periodic (`Tr(U)^4 / det(U)` forces algebraicity of `μ`). -/
theorem not_isQuasiPeriodic_of_transcendental_qktMu {μ : ℂ} (hμ_u : μ ∈ unitary ℂ)
    (htrans : Transcendental ℚ μ) : ¬ IsQuasiPeriodic (qktUnitary μ) := by
  intro hqp_ex
  rw [isQuasiPeriodic_iff] at hqp_ex
  rcases hqp_ex with ⟨n, τ, hqp_w⟩
  have hqp : IsQuasiPeriodicWith (qktUnitary μ) n τ := hqp_w
  rw [isQuasiPeriodicWith_iff] at hqp_w
  rcases hqp_w with ⟨hn, _, _⟩
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have := mem_unitary_complex_iff_norm.mp hμ_u
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨τ₀, hτ₀⟩ := IsAlgClosed.exists_pow_nat_eq τ hn
  obtain ⟨u, lam, k, hdiag, hlam, _⟩ :=
    exists_eigenvalue_representation_of_isQuasiPeriodicWith hqp hζ hτ₀
  have hchar_lam :
      (qktUnitary μ).charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (lam i)) := by
    have hc : (Matrix.diagonal lam).charpoly = (qktUnitary μ).charpoly := by
      rw [← hdiag, Matrix.coe_units_inv u]
      exact Matrix.charpoly_units_conj' u (qktUnitary μ)
    rw [← hc, Matrix.charpoly_diagonal]
  have hprod : ∏ i : Fin 4, lam i = τ₀ ^ 4 * ∏ i : Fin 4, ζ ^ k i := by
    calc ∏ i : Fin 4, lam i = ∏ i : Fin 4, ζ ^ k i * τ₀ :=
          Finset.prod_congr rfl fun i _ ↦ hlam i
      _ = (∏ i : Fin 4, ζ ^ k i) * ∏ _i : Fin 4, τ₀ := Finset.prod_mul_distrib
      _ = τ₀ ^ 4 * ∏ i : Fin 4, ζ ^ k i := by simp [mul_comm]
  have hsum : ∑ i : Fin 4, lam i = τ₀ * ∑ i : Fin 4, ζ ^ k i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlam i, mul_comm]
  let e₁ : ℂ := lam 0 + lam 1 + lam 2 + lam 3
  let e₂ : ℂ := lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 +
    lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3
  let e₃ : ℂ := lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 +
    lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3
  let e₄ : ℂ := lam 0 * lam 1 * lam 2 * lam 3
  have hpoly_lam :
      (∏ i : Fin 4, (Polynomial.X - Polynomial.C (lam i))) =
        Polynomial.X ^ 4 - Polynomial.C e₁ * Polynomial.X ^ 3 +
          Polynomial.C e₂ * Polynomial.X ^ 2 - Polynomial.C e₃ * Polynomial.X +
          Polynomial.C e₄ := by
    have he1C : Polynomial.C e₁ =
        Polynomial.C (lam 0) + Polynomial.C (lam 1) + Polynomial.C (lam 2) +
          Polynomial.C (lam 3) := by
      simp only [e₁, map_add]
    have he2C : Polynomial.C e₂ =
        Polynomial.C (lam 0) * Polynomial.C (lam 1) +
          Polynomial.C (lam 0) * Polynomial.C (lam 2) +
          Polynomial.C (lam 0) * Polynomial.C (lam 3) +
          Polynomial.C (lam 1) * Polynomial.C (lam 2) +
          Polynomial.C (lam 1) * Polynomial.C (lam 3) +
          Polynomial.C (lam 2) * Polynomial.C (lam 3) := by
      simp only [e₂, map_add, map_mul]
    have he3C : Polynomial.C e₃ =
        Polynomial.C (lam 0) * Polynomial.C (lam 1) * Polynomial.C (lam 2) +
          Polynomial.C (lam 0) * Polynomial.C (lam 1) * Polynomial.C (lam 3) +
          Polynomial.C (lam 0) * Polynomial.C (lam 2) * Polynomial.C (lam 3) +
          Polynomial.C (lam 1) * Polynomial.C (lam 2) * Polynomial.C (lam 3) := by
      simp only [e₃, map_add, map_mul]
    have he4C : Polynomial.C e₄ =
        Polynomial.C (lam 0) * Polynomial.C (lam 1) * Polynomial.C (lam 2) *
          Polynomial.C (lam 3) := by
      simp only [e₄, map_mul]
    rw [Fin.prod_univ_four, he1C, he2C, he3C, he4C]
    ring
  have hpoly_eq :
      Polynomial.C (μ ^ 20) +
        Polynomial.C (2 * qktA * (μ ^ 8 - 1) * μ ^ 11) * Polynomial.X +
        Polynomial.C (2 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (2 * qktA * (μ ^ 8 - 1) * μ) * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 =
      Polynomial.X ^ 4 - Polynomial.C e₁ * Polynomial.X ^ 3 +
        Polynomial.C e₂ * Polynomial.X ^ 2 - Polynomial.C e₃ * Polynomial.X +
        Polynomial.C e₄ := by
    rw [← charpoly_qktUnitary_eq_292 μ, hchar_lam, hpoly_lam]
  have hdet_eq : ∏ i : Fin 4, lam i = μ ^ 20 := by
    have hc0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hpoly_eq
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc0
    norm_num at hc0
    rw [Fin.prod_univ_four]
    exact hc0.symm
  have htr_eq : ∑ i : Fin 4, lam i = 2 * qktA * (μ ^ 8 - 1) * μ := by
    have hc3 := congrArg (fun p : ℂ[X] ↦ p.coeff 3) hpoly_eq
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc3
    norm_num at hc3
    rw [Fin.sum_univ_four]
    exact hc3.symm
  let α : ℂ := ∏ i : Fin 4, ζ ^ k i
  let β : ℂ := (∑ i : Fin 4, ζ ^ k i) ^ 4
  have hα_ne : α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    zpow_ne_zero _ (hζ.ne_zero hn.ne')
  have h2a4 : (2 * qktA) ^ 4 = (1 / 4 : ℂ) := by
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [qktA_def]
    push_cast
    field_simp [hne2]
    ring_nf
    rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hsq2]
    norm_num
  have hrel : α * (μ ^ 8 - 1) ^ 4 - 4 * β * μ ^ 16 = 0 := by
    have h4 : (2 * qktA * (μ ^ 8 - 1) * μ) ^ 4 * α = (μ ^ 20) * β := by
      calc (2 * qktA * (μ ^ 8 - 1) * μ) ^ 4 * α
          = (τ₀ * ∑ i : Fin 4, ζ ^ k i) ^ 4 * α := by rw [← htr_eq, hsum]
        _ = (τ₀ ^ 4 * α) * β := by dsimp [α, β]; ring
        _ = (μ ^ 20) * β := by rw [← hprod, hdet_eq]
    have h4' : μ ^ 4 * (α * (μ ^ 8 - 1) ^ 4 - 4 * β * μ ^ 16) = 0 := by
      calc μ ^ 4 * (α * (μ ^ 8 - 1) ^ 4 - 4 * β * μ ^ 16)
          = 4 * ((1 / 4 : ℂ) * (μ ^ 8 - 1) ^ 4 * μ ^ 4 * α - μ ^ 20 * β) := by ring
        _ = 4 * ((2 * qktA * (μ ^ 8 - 1) * μ) ^ 4 * α - μ ^ 20 * β) := by
          rw [← h2a4]; ring
        _ = 0 := by rw [h4, sub_self, mul_zero]
    exact (mul_eq_zero.mp h4').resolve_left (pow_ne_zero 4 hμ_ne)
  let K : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have hintζ : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hζ.pow_eq_one]⟩
  have hfinK : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hintζ
  have hζ_mem : ζ ∈ K := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hα_mem : α ∈ K := prod_mem fun i _ ↦ zpow_mem hζ_mem (k i)
  have hβ_mem : β ∈ K := pow_mem (sum_mem fun i _ ↦ zpow_mem hζ_mem (k i)) 4
  let αK : K := ⟨α, hα_mem⟩
  let βK : K := ⟨β, hβ_mem⟩
  let Q : K[X] :=
    Polynomial.C αK * (Polynomial.X ^ 8 - 1) ^ 4 - Polynomial.C (4 * βK) * Polynomial.X ^ 16
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc32 := congrArg (fun p : K[X] ↦ p.coeff 32) h0
    have hcoeff1 : (Polynomial.C αK * (Polynomial.X ^ 8 - 1) ^ 4).coeff 32 = αK := by
      have hpow : (Polynomial.X ^ 8 - 1 : K[X]) ^ 4 =
          Polynomial.X ^ 32 - 4 * Polynomial.X ^ 24 + 6 * Polynomial.X ^ 16 - 4 * Polynomial.X ^ 8 +
            1 := by ring
      rw [Polynomial.coeff_C_mul, hpow]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hcoeff2 : (Polynomial.C (4 * βK) * Polynomial.X ^ 16).coeff 32 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    rw [Polynomial.coeff_sub, hcoeff1, hcoeff2, sub_zero, Polynomial.coeff_zero] at hc32
    exact hα_ne (congrArg Subtype.val hc32)
  have hQ_aev : Polynomial.aeval μ Q = 0 := by
    simp only [Q, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hrel
  have halgK : IsAlgebraic K μ := ⟨Q, hQ_ne, hQ_aev⟩
  have hintK : IsIntegral K μ := isAlgebraic_iff_isIntegral.mp halgK
  have hintQ : IsIntegral ℚ μ := isIntegral_trans (R := ℚ) (A := K) μ hintK
  exact htrans (isAlgebraic_iff_isIntegral.mpr hintQ)

/-- Counterexample parameter `κ = 3 * arcsin √(2 - √2)` for `main.tex:297`. -/
def qktIrrationalKappa : ℝ := 3 * Real.arcsin (Real.sqrt (2 - Real.sqrt 2))

theorem qktIrrationalKappa_def :
    qktIrrationalKappa = 3 * Real.arcsin (Real.sqrt (2 - Real.sqrt 2)) := by rfl

/-- Complex twist parameter `μ = exp(-i * κ / 12)` at `κ = qktIrrationalKappa`. -/
def qktIrrationalMu : ℂ := Complex.exp (-((qktIrrationalKappa : ℂ) / 12) * Complex.I)

theorem qktIrrationalMu_def :
    qktIrrationalMu = Complex.exp (-((qktIrrationalKappa : ℂ) / 12) * Complex.I) := by rfl

private lemma qktIrrational_c_sq : (Real.sqrt (2 - Real.sqrt 2)) ^ 2 = 2 - Real.sqrt 2 := by
  have hlt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact Real.sq_sqrt (by linarith)

private lemma qktIrrationalMu_pow_four_sub_inv :
    qktIrrationalMu ^ 4 - qktIrrationalMu⁻¹ ^ 4 =
      -2 * Complex.I * ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) := by
  have hlt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub_le_one : 2 - Real.sqrt 2 ≤ 1 := by linarith
  have hc_nonneg : 0 ≤ Real.sqrt (2 - Real.sqrt 2) := Real.sqrt_nonneg _
  have hc_le_one : Real.sqrt (2 - Real.sqrt 2) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hsub_le_one
  have hsin : Real.sin (qktIrrationalKappa / 3) = Real.sqrt (2 - Real.sqrt 2) := by
    rw [qktIrrationalKappa_def, show 3 * Real.arcsin (Real.sqrt (2 - Real.sqrt 2)) / 3 =
      Real.arcsin (Real.sqrt (2 - Real.sqrt 2)) by ring]
    exact Real.sin_arcsin (by linarith) hc_le_one
  have hm4 : qktIrrationalMu ^ 4 =
      Complex.exp (((-(qktIrrationalKappa / 3) : ℝ) : ℂ) * Complex.I) := by
    rw [qktIrrationalMu_def, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hi4 : qktIrrationalMu⁻¹ ^ 4 =
      Complex.exp (((qktIrrationalKappa / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [inv_pow, hm4, ← Complex.exp_neg]
    congr 1; push_cast; ring
  rw [hm4, hi4, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hsin]
  push_cast; ring

private lemma qktIrrational_zeta_sq :
    (qktIrrationalMu ^ 4 - (qktIrrationalMu ^ 4)⁻¹) ^ 2 =
      ((-8 + 4 * Real.sqrt 2 : ℝ) : ℂ) := by
  have hinv : (qktIrrationalMu ^ 4)⁻¹ = qktIrrationalMu⁻¹ ^ 4 := (inv_pow qktIrrationalMu 4).symm
  rw [hinv, qktIrrationalMu_pow_four_sub_inv]
  have hsq2 : (Real.sqrt (2 - Real.sqrt 2) : ℂ) ^ 2 = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by
    exact_mod_cast qktIrrational_c_sq
  calc (-2 * Complex.I * ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ)) ^ 2
      = -4 * ((Real.sqrt (2 - Real.sqrt 2) : ℂ) ^ 2) := by
        rw [mul_pow, mul_pow, neg_sq, Complex.I_sq]; norm_num
    _ = -4 * ((2 - Real.sqrt 2 : ℝ) : ℂ) := by rw [hsq2]
    _ = ((-8 + 4 * Real.sqrt 2 : ℝ) : ℂ) := by push_cast; ring

/-- The twist parameter `qktIrrationalMu` is algebraic over `ℚ`. -/
theorem isAlgebraic_qktIrrationalMu : IsAlgebraic ℚ qktIrrationalMu := by
  let ζ : ℂ := qktIrrationalMu ^ 4
  let u : ℂ := ((-8 + 4 * Real.sqrt 2 : ℝ) : ℂ)
  have hμ_ne : qktIrrationalMu ≠ 0 := by rw [qktIrrationalMu_def]; exact Complex.exp_ne_zero _
  have hζ_ne : ζ ≠ 0 := pow_ne_zero 4 hμ_ne
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hu_root : u ^ 2 + 16 * u + 32 = 0 := by
    dsimp [u]; push_cast; ring_nf; rw [hsq2]; norm_num
  have hrel : (ζ ^ 2 - 1) ^ 4 + 16 * ζ ^ 2 * (ζ ^ 2 - 1) ^ 2 + 32 * ζ ^ 4 = 0 := by
    have hzu : ζ ^ 2 - 1 = (ζ - ζ⁻¹) * ζ := by field_simp [hζ_ne]
    have hzu2 : (ζ ^ 2 - 1) ^ 2 = u * ζ ^ 2 := by
      dsimp [u]; rw [hzu, mul_pow, ← qktIrrational_zeta_sq]
    calc (ζ ^ 2 - 1) ^ 4 + 16 * ζ ^ 2 * (ζ ^ 2 - 1) ^ 2 + 32 * ζ ^ 4
        = ((ζ ^ 2 - 1) ^ 2) ^ 2 + 16 * ζ ^ 2 * (ζ ^ 2 - 1) ^ 2 + 32 * ζ ^ 4 := by ring
      _ = (u * ζ ^ 2) ^ 2 + 16 * ζ ^ 2 * (u * ζ ^ 2) + 32 * ζ ^ 4 := by rw [hzu2]
      _ = (u ^ 2 + 16 * u + 32) * ζ ^ 4 := by ring
      _ = 0 := by rw [hu_root, zero_mul]
  let P : ℚ[X] :=
    (Polynomial.X ^ 8 - 1) ^ 4 + 16 * Polynomial.X ^ 8 * (Polynomial.X ^ 8 - 1) ^ 2 +
      32 * Polynomial.X ^ 16
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc32 := congrArg (fun p : ℚ[X] ↦ p.coeff 32) h0
    have hexp : P = Polynomial.X ^ 32 + 12 * Polynomial.X ^ 24 + 6 * Polynomial.X ^ 16 +
        12 * Polynomial.X ^ 8 + 1 := by
      dsimp [P]; ring
    rw [hexp] at hc32
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc32
  have hP_aev : Polynomial.aeval qktIrrationalMu P = 0 := by
    simp only [P, map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, Polynomial.aeval_X]
    simpa [ζ, ← pow_mul] using hrel
  exact ⟨P, hP_ne, hP_aev⟩

/-- Counterexample (`main.tex:297`), part 1: `qktIrrationalKappa` is not a rational multiple of
`π`. -/
theorem qktIrrationalKappa_not_rat_mul_pi : ¬ ∃ q : ℚ, qktIrrationalKappa = (q : ℝ) * Real.pi := by
  rintro ⟨q, hq⟩
  let ζ : ℂ := qktIrrationalMu ^ 4
  let N : ℕ := 6 * q.den
  have hN_pos : 0 < N := by positivity [q.den_pos]
  have hζ_pow : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [qktIrrationalMu_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨-q.num, ?_⟩
    have hq_num : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num q
    have hqC : (qktIrrationalKappa : ℂ) = (q : ℂ) * Real.pi := by exact_mod_cast hq
    rw [hqC]
    calc (N : ℂ) * ((4 : ℕ) * (-((q : ℂ) * Real.pi / 12) * Complex.I))
        = -(((q : ℂ) * (q.den : ℂ))) * (2 * Real.pi * Complex.I) := by
          dsimp [N]; push_cast; ring
      _ = ((-q.num : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [hq_num]; push_cast; ring
  have hζ_eq : (ζ - ζ⁻¹) ^ 2 = ((-8 + 4 * Real.sqrt 2 : ℝ) : ℂ) := qktIrrational_zeta_sq
  let pN : ℚ[X] := Polynomial.X ^ N - 1
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (pN.rootSet ℂ)
  have hζ_mem : ζ ∈ M := by
    refine IntermediateField.subset_adjoin ℚ (pN.rootSet ℂ) ?_
    have hpN_ne : pN ≠ 0 := by
      simpa [pN] using (Polynomial.monic_X_pow_sub_C (1 : ℚ) hN_pos.ne').ne_zero
    rw [Polynomial.mem_rootSet_of_ne hpN_ne]
    simp [pN, hζ_pow]
  let u : ℂ := ((-8 + 4 * Real.sqrt 2 : ℝ) : ℂ)
  let u' : ℂ := ((-8 - 4 * Real.sqrt 2 : ℝ) : ℂ)
  have hu_mem : u ∈ M := by
    change ((-8 + 4 * Real.sqrt 2 : ℝ) : ℂ) ∈ M
    rw [← hζ_eq]
    exact pow_mem (sub_mem hζ_mem (inv_mem hζ_mem)) 2
  have hu'_eq : u' = -16 - u := by dsimp [u, u']; push_cast; ring
  have hu'_mem : u' ∈ M := by rw [hu'_eq]; exact sub_mem (neg_mem (ofNat_mem M 16)) hu_mem
  let Q : ℚ[X] := Polynomial.X ^ 2 + 16 * Polynomial.X + 32
  have hlin_deg : (16 * Polynomial.X + 32 : ℚ[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
    have h16 : ((16 : ℚ[X]) * Polynomial.X).degree ≤ 1 := by
      rw [← map_ofNat Polynomial.C 16]
      exact (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    have h32 : (32 : ℚ[X]).degree ≤ 0 := by
      rw [← map_ofNat Polynomial.C 32]
      exact Polynomial.degree_C_le
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (h16.trans_lt (by decide)) (h32.trans_lt (by decide)))
  have hQ_eq : Q = Polynomial.X ^ 2 + (16 * Polynomial.X + 32) := by simp only [Q]; ring
  have hQ_monic : Q.Monic := by rw [hQ_eq]; exact Polynomial.monic_X_pow_add hlin_deg
  have hQ_deg : Q.natDegree = 2 := by
    have h1 : (16 * Polynomial.X + 32 : ℚ[X]).natDegree < (Polynomial.X ^ 2 : ℚ[X]).natDegree := by
      have h1' : (16 * Polynomial.X + 32 : ℚ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
      omega
    rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_pow,
      Polynomial.natDegree_X, mul_one]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hu_root : Polynomial.aeval u Q = 0 := by
    simp only [Q, u, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    push_cast; ring_nf; rw [hsq2]; norm_num
  have hint_u : IsIntegral ℚ u := ⟨Q, hQ_monic, hu_root⟩
  have hu_not_rat : ∀ q : ℚ, u ≠ (q : ℂ) := by
    intro q hq
    have hR : -8 + 4 * Real.sqrt 2 = (q : ℝ) := Complex.ofReal_injective hq
    exact irrational_sqrt_two ⟨(q + 8) / 4, by push_cast; linarith⟩
  have hmin_eq : minpoly ℚ u = Q := by
    have hdvd := minpoly.dvd ℚ u hu_root
    have hpos := (minpoly.irreducible hint_u).natDegree_pos
    have hle := hQ_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hQ_monic.ne_zero
    have hne1 : (minpoly ℚ u).natDegree ≠ 1 := by
      intro h1
      have hm_eq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      have hm_c1 : (minpoly ℚ u).coeff 1 = 1 := by
        simpa [← h1] using (minpoly.monic hint_u).leadingCoeff
      rw [hm_c1, Polynomial.C_1, one_mul] at hm_eq
      have haev1 : Polynomial.aeval u (minpoly ℚ u) = 0 := minpoly.aeval ℚ u
      rw [hm_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev1
      exact hu_not_rat (-((minpoly ℚ u).coeff 0))
        (by simpa using eq_neg_of_add_eq_zero_left haev1)
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_u) hQ_monic hdvd
      (by omega)).symm
  let u'M : M := ⟨u', hu'_mem⟩
  have hu'_rootM : u'M ∈ (minpoly ℚ u).aroots M := by
    rw [hmin_eq, Polynomial.mem_roots (hQ_monic.map (algebraMap ℚ M)).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    apply Subtype.ext
    change M.val (Polynomial.aeval u'M Q) = 0
    rw [← Polynomial.aeval_algHom_apply M.val u'M Q]
    change Polynomial.aeval u' Q = 0
    simp only [Q, u', map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    push_cast; ring_nf; rw [hsq2]; norm_num
  let φ : ℚ⟮u⟯ →ₐ[ℚ] M :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint_u).symm ⟨u'M, hu'_rootM⟩
  have hspl : Polynomial.IsSplittingField ℚ M pN := by
    rw [show M = IntermediateField.adjoin ℚ (pN.rootSet ℂ) from rfl]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : Normal ℚ M := Normal.of_isSplittingField pN
  let hle : ℚ⟮u⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.mpr hu_mem
  let : Algebra ℚ⟮u⟯ M := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower ℚ ℚ⟮u⟯ M := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : M →ₐ[ℚ] M := φ.liftNormal M
  have hψ_u : ψ ⟨u, hu_mem⟩ = u'M := by
    change ψ (algebraMap ℚ⟮u⟯ M (IntermediateField.AdjoinSimple.gen ℚ u)) = u'M
    rw [AlgHom.liftNormal_commutes]
    exact congrArg (algebraMap M M)
      (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint_u ⟨u'M, hu'_rootM⟩)
  let ξ : ℂ := (ψ ⟨ζ, hζ_mem⟩ : ℂ)
  have hξ_pow : ξ ^ N = 1 := by
    have hM1 : (ψ ⟨ζ, hζ_mem⟩) ^ N = 1 := by
      rw [← map_pow, show (⟨ζ, hζ_mem⟩ : M) ^ N = 1 from Subtype.ext hζ_pow, map_one]
    exact congrArg Subtype.val hM1
  have hξ_norm : ‖ξ‖ = 1 := by
    have hp : ‖ξ‖ ^ N = 1 := by rw [← norm_pow, hξ_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN_pos.ne').mp hp
  have hξ_sq : (ξ - ξ⁻¹) ^ 2 = u' := by
    have hM2 : (⟨ζ, hζ_mem⟩ - (⟨ζ, hζ_mem⟩ : M)⁻¹) ^ 2 = ⟨u, hu_mem⟩ :=
      Subtype.ext hζ_eq
    have hmap := congrArg (fun x : M ↦ (ψ x : ℂ)) hM2
    simpa [map_pow, map_sub, map_inv₀, hψ_u, ξ, u'M] using hmap
  have hbound : ‖u'‖ ≤ 4 := by
    calc ‖u'‖ = ‖(ξ - ξ⁻¹) ^ 2‖ := by rw [hξ_sq]
      _ = ‖ξ - ξ⁻¹‖ ^ 2 := norm_pow _ 2
      _ ≤ (‖ξ‖ + ‖ξ⁻¹‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ξ ξ⁻¹) 2
      _ = (1 + 1) ^ 2 := by rw [norm_inv, hξ_norm, inv_one]
      _ = 4 := by norm_num
  have hu'_norm : 8 + 4 * Real.sqrt 2 ≤ ‖u'‖ := by
    dsimp [u']
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [Real.sqrt_nonneg 2])]
    linarith
  linarith [Real.sqrt_nonneg 2]

private lemma qktIrrational_m0_sq :
    (2 * qktA * (qktIrrationalMu ^ 8 - 1) * qktIrrationalMu) ^ 2 =
      (-2 : ℂ) * ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) ^ 2 * qktIrrationalMu ^ 10 := by
  let μ : ℂ := qktIrrationalMu
  let c : ℂ := ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ)
  have hμ_ne : μ ≠ 0 := by dsimp [μ]; rw [qktIrrationalMu_def]; exact Complex.exp_ne_zero _
  have hfactor : (μ ^ 8 - 1) * μ = (μ ^ 4 - μ⁻¹ ^ 4) * μ ^ 5 := by field_simp [hμ_ne]
  have h2a_sq : (2 * qktA) ^ 2 = (1 / 2 : ℂ) := by
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [qktA_def]; push_cast; field_simp [hne2]; rw [hsq2]
  calc (2 * qktA * (qktIrrationalMu ^ 8 - 1) * qktIrrationalMu) ^ 2
      = (2 * qktA) ^ 2 * ((qktIrrationalMu ^ 4 - qktIrrationalMu⁻¹ ^ 4) * μ ^ 5) ^ 2 := by
        rw [← hfactor]; ring
    _ = (1 / 2 : ℂ) * ((-2 * Complex.I * c * μ ^ 5) ^ 2) := by
        rw [h2a_sq, qktIrrationalMu_pow_four_sub_inv]
    _ = -2 * c ^ 2 * μ ^ 10 := by
        rw [mul_pow, mul_pow, mul_pow, neg_sq, Complex.I_sq]; ring

private lemma charpoly_qktUnitary_M0 (μ : ℂ) :
    let M₀ : ℂ := 2 * qktA * (μ ^ 8 - 1) * μ
    (qktUnitary μ).charpoly =
      Polynomial.X ^ 4 - Polynomial.C M₀ * Polynomial.X ^ 3 +
        Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (M₀ * μ ^ 10) * Polynomial.X + Polynomial.C (μ ^ 20) := by
  intro M₀
  have hc1 : 2 * qktA * (μ ^ 8 - 1) * μ ^ 11 = M₀ * μ ^ 10 := by dsimp [M₀]; ring
  have hc2 : 2 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2 = (1 / 2 : ℂ) * M₀ ^ 2 := by dsimp [M₀]; ring
  rw [charpoly_qktUnitary_eq_292 μ, hc1, hc2]
  change Polynomial.C (μ ^ 20) + Polynomial.C (M₀ * μ ^ 10) * Polynomial.X +
      Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C M₀ * Polynomial.X ^ 3 + Polynomial.X ^ 4 = _
  ring

/-- Counterexample (`main.tex:297`), part 2: at `κ = qktIrrationalKappa`, the spin-`3/2` QKT
Floquet unitary satisfies `(qktUnitary qktIrrationalMu) ^ 8 = (-qktIrrationalMu ^ 40) • 1`. -/
theorem qktUnitary_qktIrrationalMu_pow_eight :
    (qktUnitary qktIrrationalMu) ^ 8 =
      (-qktIrrationalMu ^ 40) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  let μ : ℂ := qktIrrationalMu
  let U : Matrix (Fin 4) (Fin 4) ℂ := qktUnitary μ
  let c : ℂ := ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ)
  let M₀ : ℂ := 2 * qktA * (μ ^ 8 - 1) * μ
  have hc2 : c ^ 2 = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp [c]; exact_mod_cast qktIrrational_c_sq
  have hc_quartic : c ^ 4 - 4 * c ^ 2 + 2 = 0 := by
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
    push_cast; ring_nf; rw [hsq2]; norm_num
  have hM₀_sq : M₀ ^ 2 = -2 * c ^ 2 * μ ^ 10 := qktIrrational_m0_sq
  let A : ℂ[X] :=
    Polynomial.X ^ 4 + Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (μ ^ 20)
  let B : ℂ[X] := Polynomial.C M₀ * Polynomial.X ^ 3 - Polynomial.C (M₀ * μ ^ 10) * Polynomial.X
  have hchar : U.charpoly = A - B := by
    dsimp [U, M₀, A, B]; rw [charpoly_qktUnitary_M0 μ]; ring
  let Q : ℂ[X] := A + B
  have hprod : U.charpoly * Q = Polynomial.X ^ 8 + Polynomial.C (μ ^ 40) := by
    have hcoeff : 2 * μ ^ 20 + (1 / 4 : ℂ) * M₀ ^ 4 + 2 * M₀ ^ 2 * μ ^ 10 = 0 := by
      calc 2 * μ ^ 20 + (1 / 4 : ℂ) * M₀ ^ 4 + 2 * M₀ ^ 2 * μ ^ 10
          = 2 * μ ^ 20 + (1 / 4 : ℂ) * (M₀ ^ 2) ^ 2 + 2 * M₀ ^ 2 * μ ^ 10 := by ring
        _ = (c ^ 4 - 4 * c ^ 2 + 2) * μ ^ 20 := by rw [hM₀_sq]; ring
        _ = 0 := by rw [hc_quartic, zero_mul]
    have hX6 : (2 : ℂ[X]) * Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) - Polynomial.C M₀ ^ 2 = 0 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_pow, ← Polynomial.C_sub,
        show (2 : ℂ) * ((1 / 2 : ℂ) * M₀ ^ 2) - M₀ ^ 2 = 0 by ring, map_zero]
    have hX2 : (2 : ℂ[X]) * Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) * Polynomial.C (μ ^ 20) -
        Polynomial.C (M₀ * μ ^ 10) ^ 2 = 0 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_pow,
        ← Polynomial.C_sub,
        show (2 : ℂ) * ((1 / 2 : ℂ) * M₀ ^ 2) * μ ^ 20 - (M₀ * μ ^ 10) ^ 2 = 0 by ring,
        map_zero]
    have hX4 : (2 : ℂ[X]) * Polynomial.C (μ ^ 20) + Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) ^ 2 +
        2 * Polynomial.C M₀ * Polynomial.C (M₀ * μ ^ 10) = 0 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_pow, ← Polynomial.C_mul,
        ← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_add,
        show 2 * μ ^ 20 + ((1 / 2 : ℂ) * M₀ ^ 2) ^ 2 + 2 * M₀ * (M₀ * μ ^ 10) = 0 by
          linear_combination hcoeff, map_zero]
    have hX0 : Polynomial.C (μ ^ 20) ^ 2 = Polynomial.C (μ ^ 40) := by
      rw [← Polynomial.C_pow]; congr 1; ring
    have hdiff : A ^ 2 - B ^ 2 = Polynomial.X ^ 8 + Polynomial.C (μ ^ 40) := by
      calc A ^ 2 - B ^ 2
          = Polynomial.X ^ 8 +
              ((2 : ℂ[X]) * Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) - Polynomial.C M₀ ^ 2) *
                Polynomial.X ^ 6 +
              ((2 : ℂ[X]) * Polynomial.C (μ ^ 20) + Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) ^ 2 +
                2 * Polynomial.C M₀ * Polynomial.C (M₀ * μ ^ 10)) * Polynomial.X ^ 4 +
              ((2 : ℂ[X]) * Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) * Polynomial.C (μ ^ 20) -
                Polynomial.C (M₀ * μ ^ 10) ^ 2) * Polynomial.X ^ 2 +
              Polynomial.C (μ ^ 20) ^ 2 := by dsimp [A, B]; ring
        _ = Polynomial.X ^ 8 + Polynomial.C (μ ^ 40) := by
            rw [hX6, hX4, hX2, hX0]; ring
    rw [hchar, show (A - B) * Q = A ^ 2 - B ^ 2 by dsimp [Q]; ring, hdiff]
  have haev : Polynomial.aeval U (Polynomial.X ^ 8 + Polynomial.C (μ ^ 40)) = 0 := by
    rw [← hprod, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    at haev
  rw [eq_neg_of_add_eq_zero_left haev, neg_smul]

/-- Counterexample (`main.tex:297`), part 3: for the irrational-multiple twist parameter
`κ = qktIrrationalKappa`, `qktUnitary qktIrrationalMu` is genuinely quasi-periodic with minimal
period `n = 8`. -/
theorem hasQuasiPeriod_qktUnitary_qktIrrationalMu :
    HasQuasiPeriod (qktUnitary qktIrrationalMu) 8 := by
  let μ : ℂ := qktIrrationalMu
  let U : Matrix (Fin 4) (Fin 4) ℂ := qktUnitary μ
  have hμ_u : μ ∈ unitary ℂ :=
    mem_unitary_complex_iff_exists_exp.mpr ⟨-(qktIrrationalKappa / 12), by
      dsimp [μ]; rw [qktIrrationalMu_def]; push_cast; rfl⟩
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have := mem_unitary_complex_iff_norm.mp hμ_u
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have htau8_u : (-μ ^ 40) ∈ unitary ℂ :=
    mem_unitary_complex_iff_norm.mpr (by
      rw [norm_neg, mem_unitary_complex_iff_norm.mp (Submonoid.pow_mem _ hμ_u 40)])
  have h8 : U ^ 8 = (-μ ^ 40) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    qktUnitary_qktIrrationalMu_pow_eight
  rw [hasQuasiPeriod_iff]
  refine ⟨⟨-μ ^ 40, isQuasiPeriodicWith_iff.mpr ⟨by decide, htau8_u, h8⟩⟩, ?_⟩
  intro m hm0 hm8 ⟨τ, hqp⟩
  have hpow := (isQuasiPeriodicWith_iff.mp hqp).2.2
  have hτ_u : τ ∈ unitary ℂ := (isQuasiPeriodicWith_iff.mp hqp).2.1
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by
    have := mem_unitary_complex_iff_norm.mp hτ_u
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hne1 : ¬ ∃ c : ℂ, U = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rintro ⟨c, hc⟩
    have h01 := congr_fun₂ hc 0 1
    simp only [U, qktUnitary_def, qktKappa_def, qktAlpha_def, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1), smul_zero,
      ne_eq, Fin.reduceEq, not_false_eq_true, zero_mul, add_zero] at h01
    have hB_ne : qktB ≠ 0 := by
      rw [qktB_def]
      have hpos : (0 : ℝ) < Real.sqrt 3 / (2 * Real.sqrt 2) := by
        positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3),
          Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast hpos.ne'
    rcases mul_eq_zero.mp h01 with hpow0 | hB0
    · exact pow_ne_zero 9 hμ_ne hpow0
    · exact neg_ne_zero.mpr hB_ne hB0
  have hne4 : ¬ ∃ c : ℂ, c ≠ 0 ∧ U ^ 4 = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rintro ⟨c₄, hc₄_ne, hc₄⟩
    have hdiag_ex : U.IsDiagonalizable := isDiagonalizable_of_pow_eq_smul (by decide) hc₄_ne hc₄
    rw [Matrix.isDiagonalizable_iff] at hdiag_ex
    obtain ⟨u, lam, hdiag⟩ := hdiag_ex
    have hlam4 : ∀ i : Fin 4, lam i ^ 4 = c₄ := by
      have hdiag_pow : (Matrix.diagonal lam) ^ 4 = c₄ • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [← hdiag, units_conj_pow, hc₄, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          ← Units.val_mul, inv_mul_cancel, Units.val_one]
      intro i
      simpa [Matrix.diagonal_pow] using congr_fun₂ hdiag_pow i i
    have hchar_lam : U.charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (lam i)) := by
      have hc : (Matrix.diagonal lam).charpoly = U.charpoly := by
        rw [← hdiag, Matrix.coe_units_inv u]
        exact Matrix.charpoly_units_conj' u U
      rw [← hc, Matrix.charpoly_diagonal]
    let M₀ : ℂ := 2 * qktA * (μ ^ 8 - 1) * μ
    let e₁ : ℂ := lam 0 + lam 1 + lam 2 + lam 3
    let e₂ : ℂ := lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 +
      lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3
    let e₃ : ℂ := lam 0 * lam 1 * lam 2 + lam 0 * lam 1 * lam 3 +
      lam 0 * lam 2 * lam 3 + lam 1 * lam 2 * lam 3
    let e₄ : ℂ := lam 0 * lam 1 * lam 2 * lam 3
    have hpoly_eq :
        Polynomial.X ^ 4 - Polynomial.C M₀ * Polynomial.X ^ 3 +
          Polynomial.C ((1 / 2 : ℂ) * M₀ ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (M₀ * μ ^ 10) * Polynomial.X + Polynomial.C (μ ^ 20) =
        Polynomial.X ^ 4 - Polynomial.C e₁ * Polynomial.X ^ 3 +
          Polynomial.C e₂ * Polynomial.X ^ 2 - Polynomial.C e₃ * Polynomial.X +
          Polynomial.C e₄ := by
      have hlhs := charpoly_qktUnitary_M0 μ
      have he1C : Polynomial.C e₁ =
          Polynomial.C (lam 0) + Polynomial.C (lam 1) + Polynomial.C (lam 2) +
            Polynomial.C (lam 3) := by simp only [e₁, map_add]
      have he2C : Polynomial.C e₂ =
          Polynomial.C (lam 0) * Polynomial.C (lam 1) +
            Polynomial.C (lam 0) * Polynomial.C (lam 2) +
            Polynomial.C (lam 0) * Polynomial.C (lam 3) +
            Polynomial.C (lam 1) * Polynomial.C (lam 2) +
            Polynomial.C (lam 1) * Polynomial.C (lam 3) +
            Polynomial.C (lam 2) * Polynomial.C (lam 3) := by simp only [e₂, map_add, map_mul]
      have he3C : Polynomial.C e₃ =
          Polynomial.C (lam 0) * Polynomial.C (lam 1) * Polynomial.C (lam 2) +
            Polynomial.C (lam 0) * Polynomial.C (lam 1) * Polynomial.C (lam 3) +
            Polynomial.C (lam 0) * Polynomial.C (lam 2) * Polynomial.C (lam 3) +
            Polynomial.C (lam 1) * Polynomial.C (lam 2) * Polynomial.C (lam 3) := by
        simp only [e₃, map_add, map_mul]
      have he4C : Polynomial.C e₄ =
          Polynomial.C (lam 0) * Polynomial.C (lam 1) * Polynomial.C (lam 2) *
            Polynomial.C (lam 3) := by simp only [e₄, map_mul]
      have hrhs : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (lam i))) =
          Polynomial.X ^ 4 - Polynomial.C e₁ * Polynomial.X ^ 3 +
            Polynomial.C e₂ * Polynomial.X ^ 2 - Polynomial.C e₃ * Polynomial.X +
            Polynomial.C e₄ := by
        rw [Fin.prod_univ_four, he1C, he2C, he3C, he4C]
        ring
      exact hlhs.symm.trans (hchar_lam.trans hrhs)
    have he1 : e₁ = M₀ := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 3) hpoly_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc.symm
    have he2 : e₂ = (1 / 2 : ℂ) * M₀ ^ 2 := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hpoly_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc.symm
    have he3 : e₃ = -(M₀ * μ ^ 10) := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact neg_eq_iff_eq_neg.mp hc.symm
    have he4 : e₄ = μ ^ 20 := by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hpoly_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc.symm
    let c : ℂ := ((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ)
    have hc2 : c ^ 2 = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by
      dsimp [c]; exact_mod_cast qktIrrational_c_sq
    have hc_quartic : c ^ 4 - 4 * c ^ 2 + 2 = 0 := by
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
      push_cast; ring_nf; rw [hsq2]; norm_num
    have hM₀_sq : M₀ ^ 2 = -2 * c ^ 2 * μ ^ 10 := qktIrrational_m0_sq
    have hnewton : lam 0 ^ 4 + lam 1 ^ 4 + lam 2 ^ 4 + lam 3 ^ 4 =
        e₁ ^ 4 - 4 * e₁ ^ 2 * e₂ + 2 * e₂ ^ 2 + 4 * e₁ * e₃ - 4 * e₄ := by
      dsimp [e₁, e₂, e₃, e₄]; ring
    have hp4_zero : lam 0 ^ 4 + lam 1 ^ 4 + lam 2 ^ 4 + lam 3 ^ 4 = 0 := by
      rw [hnewton, he1, he2, he3, he4]
      calc M₀ ^ 4 - 4 * M₀ ^ 2 * ((1 / 2 : ℂ) * M₀ ^ 2) + 2 * ((1 / 2 : ℂ) * M₀ ^ 2) ^ 2 +
            4 * M₀ * -(M₀ * μ ^ 10) - 4 * μ ^ 20
          = -(1 / 2 : ℂ) * (M₀ ^ 2) ^ 2 - 4 * M₀ ^ 2 * μ ^ 10 - 4 * μ ^ 20 := by ring
        _ = -2 * (c ^ 4 - 4 * c ^ 2 + 2) * μ ^ 20 := by rw [hM₀_sq]; ring
        _ = 0 := by rw [hc_quartic]; ring
    rw [hlam4 0, hlam4 1, hlam4 2, hlam4 3] at hp4_zero
    exact hc₄_ne (by linear_combination (1 / 4 : ℂ) * hp4_zero)
  have hmu40_ne : (-μ ^ 40 : ℂ) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 40 hμ_ne)
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hne1 ⟨τ, by simpa using hpow⟩
  · exact hne4 ⟨τ ^ 2, pow_ne_zero 2 hτ_ne, by
      rw [show U ^ 4 = (U ^ 2) ^ 2 by rw [← pow_mul], hpow, smul_pow, one_pow]⟩
  · have h9 : U ^ 8 * U = (U ^ 3) ^ 3 := by rw [← pow_succ, ← pow_mul]
    rw [h8, hpow, Matrix.smul_mul, one_mul, smul_pow, one_pow] at h9
    refine hne1 ⟨τ ^ 3 / (-μ ^ 40), ?_⟩
    calc U = (-μ ^ 40)⁻¹ • ((-μ ^ 40) • U) := by
          rw [smul_smul, inv_mul_cancel₀ hmu40_ne, one_smul]
      _ = (τ ^ 3 / (-μ ^ 40)) • 1 := by rw [h9, smul_smul, div_eq_mul_inv, mul_comm]
  · exact hne4 ⟨τ, hτ_ne, hpow⟩
  · have h8' : U ^ 5 * U ^ 3 = (-μ ^ 40) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [← pow_add]; exact h8
    rw [hpow, Matrix.smul_mul, one_mul] at h8'
    have h3 : U ^ 3 = ((-μ ^ 40) / τ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      calc U ^ 3 = τ⁻¹ • (τ • U ^ 3) := by rw [smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]
        _ = ((-μ ^ 40) / τ) • 1 := by rw [h8', smul_smul, div_eq_inv_mul]
    have h9 : U ^ 8 * U = (U ^ 3) ^ 3 := by rw [← pow_succ, ← pow_mul]
    rw [h8, h3, Matrix.smul_mul, one_mul, smul_pow, one_pow] at h9
    refine hne1 ⟨((-μ ^ 40) / τ) ^ 3 / (-μ ^ 40), ?_⟩
    calc U = (-μ ^ 40)⁻¹ • ((-μ ^ 40) • U) := by
          rw [smul_smul, inv_mul_cancel₀ hmu40_ne, one_smul]
      _ = (((-μ ^ 40) / τ) ^ 3 / (-μ ^ 40)) • 1 := by
          rw [h9, smul_smul]; congr 1; ring
  · have h8' : U ^ 6 * U ^ 2 = (-μ ^ 40) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [← pow_add]; exact h8
    rw [hpow, Matrix.smul_mul, one_mul] at h8'
    have h2 : U ^ 2 = ((-μ ^ 40) / τ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      calc U ^ 2 = τ⁻¹ • (τ • U ^ 2) := by rw [smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]
        _ = ((-μ ^ 40) / τ) • 1 := by rw [h8', smul_smul, div_eq_inv_mul]
    refine hne4 ⟨((-μ ^ 40) / τ) ^ 2, pow_ne_zero 2 (div_ne_zero hmu40_ne hτ_ne), ?_⟩
    rw [show U ^ 4 = (U ^ 2) ^ 2 by rw [← pow_mul], h2, smul_pow, one_pow]
  · have h8' : U ^ 7 * U = (-μ ^ 40) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [← pow_succ]; exact h8
    rw [hpow, Matrix.smul_mul, one_mul] at h8'
    refine hne1 ⟨(-μ ^ 40) / τ, ?_⟩
    calc U = τ⁻¹ • (τ • U) := by rw [smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]
      _ = ((-μ ^ 40) / τ) • 1 := by rw [h8', smul_smul, div_eq_inv_mul]

/-- The canonical minimal quasi-period of `qktUnitary qktIrrationalMu` is `8`. -/
theorem quasiPeriod_qktUnitary_qktIrrationalMu : quasiPeriod (qktUnitary qktIrrationalMu) = 8 :=
  hasQuasiPeriod_qktUnitary_qktIrrationalMu.eq_quasiPeriod.symm

end IrrationalMultiple

end Papers.arxiv_2508_09933

end

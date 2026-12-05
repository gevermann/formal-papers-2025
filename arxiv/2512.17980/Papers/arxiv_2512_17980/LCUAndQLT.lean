module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar Singh, Ashish Kumar Patra,
   Anurag K. S. V., Sai Shankar P., Ruchika Bhat, Jaiganesh G, "A Polylogarithmic-Time Quantum
   Algorithm for the Laplace Transform", arXiv:2512.17980, https://arxiv.org/abs/2512.17980.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17980.SelectCircuit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Matrix Laplace Transform, LCU Block Encoding, End-to-End QLT, and 1-Qubit LCU Circuits

This module formalizes:

1. **Continuous Matrix Laplace Transform (`main.tex:153-163`, `main.tex:235-239`)**:
   `integrableOn_exp_mul_of_re_nonneg` and `matrixLaplaceTransform_diagonal`, proving that for
   `g ∈ L¹([0, ∞))` and `A = diag(s_0, ..., s_{2^n - 1})` with `Re(s_m) ≥ 0`, the matrix Laplace
   integral `∫_{t ≥ 0} g(t) e^{-A t} dt` exists and equals `diag(𝓛{g}(s_m))`.
2. **Two-Register Complex-Weighted LCU with Transpose Unpreparation (`main.tex:278-286`,
   `main.tex:358-361`, `main.tex:422-461`)**:
   `transpose_mem_unitaryGroup`, `exists_coeffPrep` (unconditional existence of state-preparation
   unitaries via Householder reflection), `lcu_topLeftBlock`, `lcu_isBlockEncoding`.
3. **End-to-End QLT Theorem on `H^{⊗ n}|0^n⟩` (`main.tex:165`, `main.tex:424-461`)**:
   `hadamardLayer_eval_ket_zero`, `qlt_main_theorem`, combining PREP, `selectCircuit` (and
   `selectTwoQubitCircuit`), transpose UNPREP, equal-superposition readout, exact width
   `d + d' + n`, and exact gate count `(d' + d * d') * (n + 1)`.
4. **Real-Weighted and Complex-Weighted 1-Qubit LCU Circuits (`main.tex:972-1025`)** plus
   **Formalization Notes 2 & 3**:
   `gateRY_two_arccos`, `realLCU_topLeftBlock`, `realLCU_paper_angle_counterexample`,
   `complexUnprep_eq_transpose`, `complexLCU_topLeftBlock`,
   `complexLCU_paper_angle_counterexample`.
5. **Unconditional Non-Degenerate Intended-Domain Witness (`qlt_joint_nonvacuity`)** for `n = 2`,
   `d = 2`, `d' = 2` (`N = 4` grid points, 6-qubit QLT circuit).
-/

public section

namespace Papers.arxiv_2512_17980

open Matrix Complex MeasureTheory
open Cslib (BitString)
open Cslib.Quantum (Gate PlacedGate Circuit)
open scoped Finset MeasureTheory Kronecker ComplexOrder

/-! ### Continuous Matrix Laplace Transform of a Diagonal Matrix -/

/-- The entrywise matrix Laplace transform `h(A) = ∫_{t ≥ 0} g(t) exp(-t A) dt`
(`main.tex:235-239`). -/
noncomputable def matrixLaplaceTransform {n : ℕ} (g : ℝ → ℂ)
    (A : Matrix (BitString n) (BitString n) ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  fun y x => ∫ t in Set.Ici (0 : ℝ), g t * NormedSpace.exp (-(t : ℂ) • A) y x

/-- For `g ∈ L¹([0, ∞), ℂ)` and `Re(s) ≥ 0`, the Laplace integrand `t ↦ e^{-s t} g(t)` is
integrable on `[0, ∞)` (`main.tex:148`). -/
theorem integrableOn_exp_mul_of_re_nonneg {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ici (0 : ℝ)))
    {s : ℂ} (hs : 0 ≤ s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * g t) (Set.Ici (0 : ℝ)) := by
  have hcont : Continuous fun t : ℝ => Complex.exp (-s * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine Integrable.mono hg (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hre : (-s * (t : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [Set.mem_Ici.mp ht]
  rw [norm_mul, Complex.norm_exp]
  have hexp : Real.exp (-s * (t : ℂ)).re ≤ 1 := Real.exp_le_one_iff.mpr hre
  nlinarith [norm_nonneg (g t)]

/-- **Encoding the Laplace Variable (`main.tex:153-163`)**:
For any diagonal matrix `A = diag(s)` and function `g : ℝ → ℂ`, the matrix Laplace transform
`h(A) = ∫_{t ≥ 0} g(t) exp(-t A) dt` is the diagonal matrix with entries `𝓛{g}(s_x)`. -/
theorem matrixLaplaceTransform_diagonal {n : ℕ} (g : ℝ → ℂ) (s : BitString n → ℂ) :
    matrixLaplaceTransform g (diagLaplaceMatrix s) =
      Matrix.diagonal (fun x => laplaceTransform g (s x)) := by
  ext y x
  rw [matrixLaplaceTransform, Matrix.diagonal_apply]
  have hexp : ∀ t : ℝ, NormedSpace.exp (-(t : ℂ) • diagLaplaceMatrix s) y x =
      if y = x then Complex.exp (-s y * (t : ℂ)) else 0 := by
    intro t
    have hdiag : -(t : ℂ) • diagLaplaceMatrix s = Matrix.diagonal fun z => -s z * (t : ℂ) := by
      ext u v
      rw [Matrix.smul_apply, smul_eq_mul, diagLaplaceMatrix_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hdiag, exp_diagonal_complex, Matrix.diagonal_apply]
  simp_rw [hexp]
  by_cases hyx : y = x
  · subst hyx
    rw [laplaceTransform_eq_integral]
    simp only [↓reduceIte, mul_comm (g _)]
  · simp [hyx]

/-! ### Transpose Unitarity and State-Preparation Unitary Existence -/

/-- The transpose of any unitary matrix over `ℂ` is unitary (`main.tex:284`, `main.tex:459`). -/
theorem transpose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h1 : (Uᵀ)ᴴ = (Uᴴ)ᵀ := rfl
  rw [h1, ← Matrix.transpose_mul, hU, Matrix.transpose_one]

/-- The `ℓ₁`-norm `‖c‖₁ = ∑_j ‖c_j‖` of a complex coefficient vector (`main.tex:279`,
`main.tex:1172`). -/
noncomputable def l1Norm {ι : Type*} [Fintype ι] (c : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖c i‖

/-- `l1Norm` is always nonnegative. -/
theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (c : ι → ℂ) : 0 ≤ l1Norm c :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Predicate stating that `U` is a state-preparation unitary for complex weights `c` in LCU:
`‖c‖₁ > 0` and `(U_{j, 0})² = c_j / ‖c‖₁` for all `j` (`main.tex:279`, `main.tex:430-435`). -/
def IsCoeffPrep {d : ℕ} (c : BitString d → ℂ) (U : Matrix.unitaryGroup (BitString d) ℂ) : Prop :=
  0 < l1Norm c ∧ ∀ j : BitString d, (U : Matrix (BitString d) (BitString d) ℂ) j 0 ^ 2 =
    c j / (l1Norm c : ℂ)

/-- Characterization of `IsCoeffPrep` without unfolding. -/
theorem isCoeffPrep_iff {d : ℕ} {c : BitString d → ℂ}
    {U : Matrix.unitaryGroup (BitString d) ℂ} :
    IsCoeffPrep c U ↔
      0 < l1Norm c ∧ ∀ j : BitString d, (U : Matrix (BitString d) (BitString d) ℂ) j 0 ^ 2 =
        c j / (l1Norm c : ℂ) := by
  rfl

private theorem exists_unitary_col_zero {d : ℕ} (v : BitString d → ℂ)
    (hv : ∑ j : BitString d, ‖v j‖ ^ 2 = 1) :
    ∃ U : Matrix.unitaryGroup (BitString d) ℂ,
      ∀ j : BitString d, (U : Matrix (BitString d) (BitString d) ℂ) j 0 = v j := by
  let ω : ℂ := if v 0 = 0 then 1 else -(v 0 / (‖v 0‖ : ℂ))
  have hω_mul : ω * star ω = 1 := by
    by_cases h0 : v 0 = 0
    · simp [ω, h0]
    · simp only [ω, h0, ↓reduceIte, Complex.star_def, map_neg, map_div₀, Complex.conj_ofReal]
      have hn : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hsq : v 0 * (starRingEnd ℂ) (v 0) = (‖v 0‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      field_simp [hn]
      exact hsq
  have hω_v0 : star ω * v 0 = -(‖v 0‖ : ℂ) := by
    by_cases h0 : v 0 = 0
    · simp [ω, h0]
    · simp only [ω, h0, ↓reduceIte, Complex.star_def, map_neg, map_div₀, Complex.conj_ofReal]
      have hn : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hsq : (starRingEnd ℂ) (v 0) * v 0 = (‖v 0‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      field_simp [hn]
      linear_combination -hsq
  have hv0_ω : star (v 0) * ω = -(‖v 0‖ : ℂ) := by
    have := congrArg star hω_v0
    simpa [mul_comm] using this
  let u : BitString d → ℂ := fun j => v j - if j = 0 then ω else 0
  let s : ℂ := ∑ j : BitString d, u j * star (u j)
  have hs_eq : s = (2 + 2 * ‖v 0‖ : ℝ) := by
    have hterm : ∀ j : BitString d,
        u j * star (u j) = ((‖v j‖ ^ 2 : ℝ) : ℂ) +
          if j = 0 then ω * star ω - star ω * v 0 - star (v 0) * ω else 0 := by
      intro j
      have hvv : v j * star (v j) = ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      by_cases hj : j = 0
      · subst hj
        simp only [u, ↓reduceIte, star_sub]
        linear_combination hvv
      · simp only [u, hj, ↓reduceIte, sub_zero, add_zero]
        exact hvv
    calc s = ∑ j : BitString d, (((‖v j‖ ^ 2 : ℝ) : ℂ) +
          if j = 0 then ω * star ω - star ω * v 0 - star (v 0) * ω else 0) :=
          Finset.sum_congr rfl fun j _ => hterm j
      _ = (∑ j : BitString d, ((‖v j‖ ^ 2 : ℝ) : ℂ)) +
          (ω * star ω - star ω * v 0 - star (v 0) * ω) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
      _ = ((∑ j : BitString d, ‖v j‖ ^ 2 : ℝ) : ℂ) + (1 + 2 * (‖v 0‖ : ℂ)) := by
          rw [Complex.ofReal_sum, hω_mul, hω_v0, hv0_ω]
          ring
      _ = (2 + 2 * ‖v 0‖ : ℝ) := by
          rw [hv]
          push_cast
          ring
  have hs_ne : s ≠ 0 := by
    rw [hs_eq]
    exact Complex.ofReal_ne_zero.mpr (by linarith [norm_nonneg (v 0)])
  have hs_star : star s = s := by
    rw [hs_eq, Complex.star_def, Complex.conj_ofReal]
  let Hmat : Matrix (BitString d) (BitString d) ℂ :=
    fun y x => (if y = x then 1 else 0) - (2 / s) * u y * star (u x)
  have hH_herm : Hmat.IsHermitian := by
    ext y x
    rw [Matrix.conjTranspose_apply]
    simp only [Hmat, star_sub, star_mul, star_div₀, hs_star, Complex.star_def, Complex.conj_conj,
      map_ofNat]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte, map_one]; ring
    · simp only [h, Ne.symm h, ↓reduceIte, map_zero]; ring
  have hH_sq : Hmat * Hmat = 1 := by
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsplit : (∑ z : BitString d, Hmat y z * Hmat z x) =
        (if y = x then (1 : ℂ) else 0) -
          (2 / s) * u y * star (u x) - (2 / s) * u y * star (u x) +
          (2 / s) ^ 2 * u y * star (u x) * s := by
      have hexp : ∀ z : BitString d, Hmat y z * Hmat z x =
          (if y = z then (if z = x then (1 : ℂ) else 0) else 0) -
            (if y = z then (2 / s) * u z * star (u x) else 0) -
            (if z = x then (2 / s) * u y * star (u z) else 0) +
            (2 / s) ^ 2 * u y * star (u x) * (u z * star (u z)) := by
        intro z
        simp only [Hmat]
        rcases eq_or_ne y z with rfl | hyz
        · rcases eq_or_ne y x with rfl | hzx
          · simp; ring
          · simp [hzx]; ring
        · rcases eq_or_ne z x with rfl | hzx
          · simp [hyz]; ring
          · simp [hyz, hzx]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, s]
    rw [hsplit]
    field_simp [hs_ne]
    ring
  let Umat : Matrix (BitString d) (BitString d) ℂ := ω • Hmat
  have hU_mem : Umat ∈ Matrix.unitaryGroup (BitString d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hω_mul' : star ω * ω = 1 := by rw [mul_comm, hω_mul]
    simp only [Umat, Matrix.conjTranspose_smul, hH_herm.eq, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hH_sq, hω_mul', one_smul]
  refine ⟨⟨Umat, hU_mem⟩, fun j => ?_⟩
  change ω * ((if j = 0 then (1 : ℂ) else 0) - (2 / s) * u j * star (u 0)) = v j
  have hu0_ω : ω * star (u 0) = -(s / 2) := by
    have : star (u 0) = star (v 0) - star ω := by simp [u]
    rw [this, mul_sub, mul_comm ω (star (v 0)), hv0_ω, hω_mul, hs_eq]
    push_cast
    ring
  have hcalc : ω * ((if j = 0 then (1 : ℂ) else 0) - (2 / s) * u j * star (u 0)) =
      (if j = 0 then ω else 0) - (2 / s) * u j * (ω * star (u 0)) := by
    by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte] <;> ring
  rw [hcalc, hu0_ω]
  have hcancel : (2 / s) * u j * -(s / 2) = -u j := by
    field_simp [hs_ne]
  rw [hcancel]
  simp only [u]
  ring

/-- **Unconditional existence of LCU state-preparation unitaries**:
For every nonzero complex weight vector `c : BitString d → ℂ` (`0 < l1Norm c`), there exists a
unitary matrix `U ∈ Matrix.unitaryGroup (BitString d) ℂ` satisfying `IsCoeffPrep c U`. -/
theorem exists_coeffPrep {d : ℕ} {c : BitString d → ℂ} (hc : 0 < l1Norm c) :
    ∃ U : Matrix.unitaryGroup (BitString d) ℂ, IsCoeffPrep c U := by
  let v : BitString d → ℂ := fun j =>
    ((Real.sqrt (‖c j‖ / l1Norm c) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg (c j) / 2 :
      ℝ) : ℂ))
  have hv_sq : ∀ j : BitString d, v j ^ 2 = c j / (l1Norm c : ℂ) := by
    intro j
    by_cases hcj : c j = 0
    · simp [v, hcj]
    · simp only [v, mul_pow, ← Complex.exp_nat_mul]
      have hsq : ((Real.sqrt (‖c j‖ / l1Norm c) : ℝ) : ℂ) ^ 2 =
          ((‖c j‖ / l1Norm c : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le)]
      have harg : ((2 : ℕ) : ℂ) * (Complex.I * ((Complex.arg (c j) / 2 : ℝ) : ℂ)) =
          (Complex.arg (c j) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hsq, harg, Complex.ofReal_div, div_mul_eq_mul_div,
        Complex.norm_mul_exp_arg_mul_I]
  have hv_norm : ∑ j : BitString d, ‖v j‖ ^ 2 = 1 := by
    have hterm : ∀ j : BitString d, ‖v j‖ ^ 2 = ‖c j‖ / l1Norm c := by
      intro j
      have hexp : ‖Complex.exp (Complex.I * ((Complex.arg (c j) / 2 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le)]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hc.ne'
  obtain ⟨U, hU⟩ := exists_unitary_col_zero v hv_norm
  exact ⟨U, hc, fun j => by rw [hU j, hv_sq j]⟩

/-! ### General Two-Register Complex-Weighted LCU Block Encoding -/

/-- Equivalence packing the two ancilla registers `(BitString d × BitString d')` into
`BitString (d + d')`. -/
def ancEquiv (d d' : ℕ) : BitString d × BitString d' ≃ BitString (d + d') :=
  Fin.appendEquiv d d'

private theorem ancEquiv_zero (d d' : ℕ) : ancEquiv d d' (0, 0) = 0 := by
  funext i
  change Fin.append (0 : BitString d) (0 : BitString d') i = false
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

/-- The full two-register LCU unitary `(Ucᵀ ⊗ UcHatᵀ ⊗ I) · S · (Uc ⊗ UcHat ⊗ I)` acting on
`BitString (d + d') × BitString n` (`main.tex:360`, `main.tex:430-461`). -/
noncomputable def lcuUnitary {d d' n : ℕ}
    (Uc : Matrix.unitaryGroup (BitString d) ℂ)
    (UcHat : Matrix.unitaryGroup (BitString d') ℂ)
    (S : Matrix.unitaryGroup ((BitString d × BitString d') × BitString n) ℂ) :
    Matrix.unitaryGroup (BitString (d + d') × BitString n) ℂ :=
  let prep : Matrix.unitaryGroup ((BitString d × BitString d') × BitString n) ℂ :=
    ⟨(Uc.1 ⊗ₖ UcHat.1) ⊗ₖ (1 : Matrix (BitString n) (BitString n) ℂ),
      Matrix.kronecker_mem_unitary (Matrix.kronecker_mem_unitary Uc.2 UcHat.2) (one_mem _)⟩
  let unprep : Matrix.unitaryGroup ((BitString d × BitString d') × BitString n) ℂ :=
    ⟨(Uc.1ᵀ ⊗ₖ UcHat.1ᵀ) ⊗ₖ (1 : Matrix (BitString n) (BitString n) ℂ),
      Matrix.kronecker_mem_unitary
        (Matrix.kronecker_mem_unitary (transpose_mem_unitaryGroup Uc.2)
          (transpose_mem_unitaryGroup UcHat.2))
        (one_mem _)⟩
  let e : BitString (d + d') × BitString n ≃ (BitString d × BitString d') × BitString n :=
    Equiv.prodCongr (ancEquiv d d').symm (Equiv.refl (BitString n))
  ⟨(unprep * S * prep).1.submatrix e e,
    Matrix.submatrix_equiv_mem_unitary.mpr (unprep * S * prep).2⟩

/-- **Two-Register LCU Top-Left Block Identity (`main.tex:360`, `main.tex:459-461`)**:
Using `PREP = Uc ⊗ UcHat` and transpose `UNPREP = Ucᵀ ⊗ UcHatᵀ` around `selectOp K h_k h_t L H`,
the post-selected `⟨0^{d+d'}| · |0^{d+d'}⟩` block equals `(‖c‖₁ ‖ĉ‖₁)⁻¹ • discretizedLapLchs`. -/
theorem lcu_topLeftBlock {d d' n : ℕ}
    {c : BitString d → ℂ} {cHat : BitString d' → ℂ}
    {Uc : Matrix.unitaryGroup (BitString d) ℂ}
    {UcHat : Matrix.unitaryGroup (BitString d') ℂ}
    (hc : IsCoeffPrep c Uc) (hcHat : IsCoeffPrep cHat UcHat)
    (K h_k h_t : ℝ) {L H : Matrix (BitString n) (BitString n) ℂ}
    (hL : L.IsHermitian) (hH : H.IsHermitian) :
    topLeftBlock (lcuUnitary Uc UcHat
        ⟨selectOp K h_k h_t L H, selectOp_mem_unitaryGroup K h_k h_t hL hH⟩).1 =
      (((l1Norm c * l1Norm cHat : ℝ) : ℂ)⁻¹) • discretizedLapLchs c cHat K h_k h_t L H := by
  ext y x
  rw [topLeftBlock_apply, Matrix.smul_apply, smul_eq_mul, discretizedLapLchs_apply]
  simp only [lcuUnitary, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Submonoid.coe_mul]
  have hzero : (ancEquiv d d').symm 0 = (0, 0) :=
    (ancEquiv d d').symm_apply_eq.mpr (ancEquiv_zero d d').symm
  rw [hzero, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply, selectOp_apply]
  have houter :
      (∑ a : BitString d, ∑ b : BitString d', ∑ c₁ : BitString n,
        (∑ j₁ : BitString d, ∑ l₁ : BitString d', ∑ z₁ : BitString n,
          Uc.1 j₁ 0 * UcHat.1 l₁ 0 * (if y = z₁ then 1 else 0) *
            if (j₁, l₁) = (a, b) then
              lapLchsUnitary L H (gridK K h_k j₁) (gridT h_t l₁) z₁ c₁
            else 0) *
          (Uc.1 a 0 * UcHat.1 b 0 * if c₁ = x then 1 else 0)) =
      ∑ j : BitString d, ∑ l : BitString d',
        (Uc.1 j 0 ^ 2 * UcHat.1 l 0 ^ 2) *
          lapLchsUnitary L H (gridK K h_k j) (gridT h_t l) y x := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single j
      (fun j₁ _ hj => Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun z₁ _ => by
        simp [Prod.mk.injEq, hj]) (by simp)]
    rw [Finset.sum_eq_single l
      (fun l₁ _ hl => Finset.sum_eq_zero fun z₁ _ => by simp [Prod.mk.injEq, hl]) (by simp)]
    rw [Finset.sum_eq_single y (fun z₁ _ hz => by simp [hz.symm]) (by simp)]
    simp only [↓reduceIte, mul_one]
    ring
  rw [houter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc.2 j, hcHat.2 l]
  push_cast
  have h1 : (l1Norm c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.1.ne'
  have h2 : (l1Norm cHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcHat.1.ne'
  field_simp [h1, h2]

/-- **Exact LCU Block Encoding Theorem (`main.tex:360`)**:
`lcuUnitary` is an exact `(‖c‖₁ ‖ĉ‖₁, d + d', 0)`-block encoding of `discretizedLapLchs`. -/
theorem lcu_isBlockEncoding {d d' n : ℕ}
    {c : BitString d → ℂ} {cHat : BitString d' → ℂ}
    {Uc : Matrix.unitaryGroup (BitString d) ℂ}
    {UcHat : Matrix.unitaryGroup (BitString d') ℂ}
    (hc : IsCoeffPrep c Uc) (hcHat : IsCoeffPrep cHat UcHat)
    (K h_k h_t : ℝ) {L H : Matrix (BitString n) (BitString n) ℂ}
    (hL : L.IsHermitian) (hH : H.IsHermitian) :
    IsBlockEncoding (l1Norm c * l1Norm cHat) 0
      (lcuUnitary Uc UcHat
        ⟨selectOp K h_k h_t L H, selectOp_mem_unitaryGroup K h_k h_t hL hH⟩)
      (discretizedLapLchs c cHat K h_k h_t L H) :=
  isBlockEncoding_zero_of_eq (mul_pos hc.1 hcHat.1)
    (lcu_topLeftBlock hc hcHat K h_k h_t hL hH)

/-! ### Equal Superposition `H^{⊗ n}|0^n⟩` and End-to-End QLT Theorem -/

/-- The `n`-qubit Hadamard layer circuit `H^{⊗ n}` (`main.tex:424`, `main.tex:469`). -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map fun k : Fin n => ⟨1, Gate.hadamard, singleWireEmb k⟩

/-- The equal superposition state `|+⟩^{⊗ n} = 2^{-n/2} ∑_x |x⟩` (`main.tex:424`). -/
noncomputable def equalSuperposition (n : ℕ) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun _ : BitString n => (((Real.sqrt (2 : ℝ))⁻¹) ^ n : ℂ)

/-- Applying the Hadamard layer `H^{⊗ n}` to `|0^n⟩` prepares `equalSuperposition n`
(`main.tex:424`). -/
theorem hadamardLayer_eval_ket_zero (n : ℕ) :
    Circuit.eval (hadamardLayer n) (Cslib.Quantum.ket (0 : BitString n)) =
      equalSuperposition n := by
  have hind : ∀ (l : List (Fin n)) (hnodup : l.Nodup),
      Circuit.eval (l.map fun k : Fin n => (⟨1, Gate.hadamard, singleWireEmb k⟩ : PlacedGate n))
          (Cslib.Quantum.ket (0 : BitString n)) =
        WithLp.toLp 2 fun y : BitString n =>
          if ∀ j : Fin n, j ∉ l → y j = false then
            (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) ^ l.length
          else 0 := by
    intro l hnodup
    induction l with
    | nil =>
      ext y
      simp only [List.map_nil, Circuit.eval_nil, Cslib.Quantum.ket_apply, List.not_mem_nil,
        not_false_eq_true, forall_const, List.length_nil, pow_zero]
      have h0 : (y = (0 : BitString n)) ↔ ∀ j : Fin n, y j = false := by
        simp [funext_iff]
        rfl
      rw [if_congr h0 rfl rfl]
    | cons k t ih =>
      rw [List.nodup_cons] at hnodup
      obtain ⟨hkt, ht_nd⟩ := hnodup
      simp only [List.map_cons, Circuit.eval_cons]
      have hg : (PlacedGate.mk 1 Gate.hadamard (singleWireEmb k)).eval
          (Cslib.Quantum.ket (0 : BitString n)) =
          (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) •
            (Cslib.Quantum.ket (0 : BitString n) +
              Cslib.Quantum.ket (Function.update (0 : BitString n) k true)) := by
        ext y
        rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.hadamard_apply]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
          Cslib.Quantum.ket_apply, smul_eq_mul, Function.comp_apply, singleWireEmb_apply,
          exists_const]
        by_cases hy0 : y = 0
        · subst hy0
          have hne : (0 : BitString n) ≠ Function.update (0 : BitString n) k true := by
            intro h
            have hk := congrFun h k
            simp [Function.update] at hk
          simp [hne]
        · by_cases hy1 : y = Function.update (0 : BitString n) k true
          · subst hy1
            have hall : ∀ j : Fin n, ¬k = j →
                Function.update (0 : BitString n) k true j = (0 : BitString n) j := fun j hkj => by
              simp [Function.update, Ne.symm hkj]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
            simp [hy0]
          · have hnot : ¬∀ j : Fin n, ¬k = j → y j = (0 : BitString n) j := by
              intro hall
              cases hyk : y k
              · apply hy0
                funext j
                by_cases hjk : j = k
                · subst hjk; exact hyk
                · exact hall j (Ne.symm hjk)
              · apply hy1
                funext j
                by_cases hjk : j = k
                · subst hjk; simp [Function.update, hyk]
                · simp [Function.update, hjk, hall j (Ne.symm hjk)]
            simp only [hy0, hy1, ↓reduceIte, add_zero, mul_zero]
            rw [ite_eq_right_iff]
            intro hall
            exact absurd hall hnot
      -- Compute entrywise using `Circuit.eval` linearity on `t` and a general ket `x`:
      have hmat_t : ∀ x : BitString n,
          (Circuit.eval (t.map fun j => (⟨1, Gate.hadamard, singleWireEmb j⟩ : PlacedGate n))
              (Cslib.Quantum.ket x)).ofLp =
            fun y : BitString n =>
              if ∀ j : Fin n, j ∉ t → y j = x j then
                (∏ j ∈ t.toFinset, if y j && x j then (-1 : ℂ) else 1) *
                  (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) ^ t.length
              else 0 := by
        clear ih hg hkt
        induction t with
        | nil =>
          intro x
          funext y
          simp only [List.map_nil, Circuit.eval_nil, Cslib.Quantum.ket_apply, List.not_mem_nil,
            not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty, List.length_nil,
            pow_zero, mul_one]
          exact if_congr funext_iff rfl rfl
        | cons a s ihs =>
          rw [List.nodup_cons] at ht_nd
          obtain ⟨has, hs_nd⟩ := ht_nd
          intro x
          funext y
          simp only [List.map_cons, Circuit.eval_cons]
          have hstep : (PlacedGate.mk 1 Gate.hadamard (singleWireEmb a)).eval
              (Cslib.Quantum.ket x) =
              (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) •
                (Cslib.Quantum.ket (Function.update x a false) +
                  (if x a then (-1 : ℂ) else 1) •
                    Cslib.Quantum.ket (Function.update x a true)) := by
            ext z
            rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.hadamard_apply]
            simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
              Cslib.Quantum.ket_apply, smul_eq_mul, Function.comp_apply, singleWireEmb_apply,
              exists_const]
            have hne : Function.update x a false ≠ Function.update x a true := by
              intro h; have := congrFun h a; simp [Function.update] at this
            by_cases hzf : z = Function.update x a false
            · subst hzf
              have hall : ∀ j : Fin n, ¬a = j →
                  Function.update x a false j = x j := fun j haj => by
                simp [Function.update, Ne.symm haj]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
              simp [hne]
            · by_cases hzt : z = Function.update x a true
              · subst hzt
                have hall : ∀ j : Fin n, ¬a = j →
                    Function.update x a true j = x j := fun j haj => by
                  simp [Function.update, Ne.symm haj]
                rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
                cases hxa : x a <;> simp [hzf]
              · have hnot : ¬∀ j : Fin n, ¬a = j → z j = x j := by
                  intro hall
                  cases hza : z a
                  · apply hzf; funext j
                    by_cases hja : j = a
                    · subst hja; simp [Function.update, hza]
                    · simp [Function.update, hja, hall j (Ne.symm hja)]
                  · apply hzt; funext j
                    by_cases hja : j = a
                    · subst hja; simp [Function.update, hza]
                    · simp [Function.update, hja, hall j (Ne.symm hja)]
                simp [hzf, hzt, hnot]
          rw [hstep, map_smul, map_add, map_smul]
          simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
            ihs hs_nd]
          have hfin : (a :: s).toFinset = insert a s.toFinset := List.toFinset_cons
          have hanot : a ∉ s.toFinset := by simpa using has
          rw [hfin, Finset.prod_insert hanot, List.length_cons, pow_succ]
          by_cases hrest : ∀ j : Fin n, j ∉ a :: s → y j = x j
          · have hcondF : (∀ j : Fin n, j ∉ s → y j = Function.update x a false j) ↔
                y a = false := by
              constructor
              · intro h; simpa [Function.update] using h a has
              · intro hya j hj
                by_cases hja : j = a
                · subst hja; simpa [Function.update] using hya
                · simp [Function.update, hja, hrest j (by simp [hj, hja])]
            have hcondT : (∀ j : Fin n, j ∉ s → y j = Function.update x a true j) ↔
                y a = true := by
              constructor
              · intro h; simpa [Function.update] using h a has
              · intro hya j hj
                by_cases hja : j = a
                · subst hja; simpa [Function.update] using hya
                · simp [Function.update, hja, hrest j (by simp [hj, hja])]
            have hprodF : (∏ j ∈ s.toFinset,
                if y j && Function.update x a false j then (-1 : ℂ) else 1) =
                ∏ j ∈ s.toFinset, if y j && x j then (-1 : ℂ) else 1 :=
              Finset.prod_congr rfl fun j hj => by
                have hja : j ≠ a := fun h => hanot (h ▸ hj)
                simp [Function.update, hja]
            have hprodT : (∏ j ∈ s.toFinset,
                if y j && Function.update x a true j then (-1 : ℂ) else 1) =
                ∏ j ∈ s.toFinset, if y j && x j then (-1 : ℂ) else 1 :=
              Finset.prod_congr rfl fun j hj => by
                have hja : j ≠ a := fun h => hanot (h ▸ hj)
                simp [Function.update, hja]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hrest), if_congr hcondF rfl rfl,
              if_congr hcondT rfl rfl, hprodF, hprodT]
            cases hya : y a <;> cases hxa : x a <;> simp <;> ring
          · have hnotF : ¬∀ j : Fin n, j ∉ s → y j = Function.update x a false j := by
              intro h; apply hrest; intro j hj
              have hja : j ≠ a := fun heq => hj (heq ▸ List.mem_cons_self)
              have hjs : j ∉ s := fun hmem => hj (List.mem_cons_of_mem _ hmem)
              simpa [Function.update, hja] using h j hjs
            have hnotT : ¬∀ j : Fin n, j ∉ s → y j = Function.update x a true j := by
              intro h; apply hrest; intro j hj
              have hja : j ≠ a := fun heq => hj (heq ▸ List.mem_cons_self)
              have hjs : j ∉ s := fun hmem => hj (List.mem_cons_of_mem _ hmem)
              simpa [Function.update, hja] using h j hjs
            simp only [hrest, hnotF, hnotT, ↓reduceIte, mul_zero, add_zero]
      rw [hg, map_smul, map_add]
      ext y
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hmat_t, List.length_cons, pow_succ]
      have hprod0 : ∀ b : Bool,
          (∏ j ∈ t.toFinset,
            if y j && Function.update (0 : BitString n) k b j then (-1 : ℂ) else 1) = 1 := by
        intro b
        refine Finset.prod_eq_one fun j hj => ?_
        have hjk : j ≠ k := fun h => hkt (by simpa [h] using hj)
        simp [Function.update, hjk]
      have hprod0' :
          (∏ j ∈ t.toFinset, if y j && (0 : BitString n) j then (-1 : ℂ) else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        simp
      rw [hprod0', hprod0 true]
      by_cases hrest : ∀ j : Fin n, j ∉ k :: t → y j = false
      · have hcond0 : (∀ j : Fin n, j ∉ t → y j = (0 : BitString n) j) ↔ y k = false := by
          constructor
          · intro h; exact h k hkt
          · intro hyk j hj
            by_cases hjk : j = k
            · subst hjk; exact hyk
            · exact hrest j (by simp [hj, hjk])
        have hcond1 : (∀ j : Fin n, j ∉ t → y j = Function.update (0 : BitString n) k true j) ↔
            y k = true := by
          constructor
          · intro h; simpa [Function.update] using h k hkt
          · intro hyk j hj
            by_cases hjk : j = k
            · subst hjk; simpa [Function.update] using hyk
            · simp [Function.update, hjk, hrest j (by simp [hj, hjk])]
              rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true hrest), if_congr hcond0 rfl rfl,
          if_congr hcond1 rfl rfl]
        cases y k <;> simp <;> ring
      · have hnot0 : ¬∀ j : Fin n, j ∉ t → y j = (0 : BitString n) j := by
          intro h; apply hrest; intro j hj
          exact h j (fun hmem => hj (List.mem_cons_of_mem _ hmem))
        have hnot1 : ¬∀ j : Fin n, j ∉ t → y j = Function.update (0 : BitString n) k true j := by
          intro h; apply hrest; intro j hj
          have hjk : j ≠ k := fun heq => hj (heq ▸ List.mem_cons_self)
          have hjt : j ∉ t := fun hmem => hj (List.mem_cons_of_mem _ hmem)
          have hj' := h j hjt
          rw [Function.update_of_ne hjk] at hj'
          exact hj'
        simp only [hrest, hnot0, hnot1, ↓reduceIte, add_zero, mul_zero]
  rw [hadamardLayer, hind (List.finRange n) (List.nodup_finRange n)]
  ext y
  simp [equalSuperposition]

/-- **End-to-End QLT Main Theorem (`main.tex:165-179`, `main.tex:422-461`, `main.tex:936-948`)**:
For arithmetic-progression Laplace variables `s_m = (a₀ + δ_a m) + i (b₀ + δ_b m)`, any
coefficient preparation unitaries `Uc, UcHat` for `c, cHat`, and `SELECT` realized by the
explicit `selectCircuit` (or `selectTwoQubitCircuit`):
1. The combined LCU unitary `U_QLT` is an exact `(‖c‖₁ ‖ĉ‖₁, d + d', 0)`-block encoding of the
   discretized Lap-LCHS operator `discretizedLapLchs c cHat K h_k h_t L H`;
2. Applying `U_QLT` to `|0^{d+d'}⟩ ⊗ H^{⊗ n}|0^n⟩` produces the post-selected amplitudes
   `(2^{-n/2} / (‖c‖₁ ‖ĉ‖₁)) ∑_{j, l} c_j ĉ_l e^{-i t_l (k_j a_m + b_m)}`;
3. `selectCircuit` has width `d + d' + n`, gate count `(d' + d * d') * (n + 1)`, and every gate
   is controlled on at most 2 ancilla qubits (`arity ≤ 3`). -/
theorem qlt_main_theorem {d d' n : ℕ}
    (K h_k h_t a₀ δ_a b₀ δ_b : ℝ)
    {c : BitString d → ℂ} {cHat : BitString d' → ℂ}
    {Uc : Matrix.unitaryGroup (BitString d) ℂ}
    {UcHat : Matrix.unitaryGroup (BitString d') ℂ}
    (hc : IsCoeffPrep c Uc) (hcHat : IsCoeffPrep cHat UcHat) :
    let L := apDiagMatrix (n := n) a₀ δ_a
    let H := apDiagMatrix (n := n) b₀ δ_b
    let selMat : Matrix.unitaryGroup ((BitString d × BitString d') × BitString n) ℂ :=
      ⟨(Circuit.matrix (selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b) :
          Matrix (BitString (d + d' + n)) (BitString (d + d' + n)) ℂ).submatrix
        (regEquiv d d' n) (regEquiv d d' n),
        Matrix.submatrix_equiv_mem_unitary.mpr
          (Circuit.matrix (selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b)).2⟩
    let Uqlt := lcuUnitary Uc UcHat selMat
    IsBlockEncoding (l1Norm c * l1Norm cHat) 0 Uqlt (discretizedLapLchs c cHat K h_k h_t L H) ∧
    (∀ m : BitString n,
      (Uqlt.1 *ᵥ (fun p : BitString (d + d') × BitString n =>
          if p.1 = 0 then (equalSuperposition n).ofLp p.2 else 0)) (0, m) =
        (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) ^ n *
          (((l1Norm c * l1Norm cHat : ℝ) : ℂ)⁻¹) *
          ∑ j : BitString d, ∑ l : BitString d',
            c j * cHat l *
              Complex.exp (-Complex.I * (gridT h_t l : ℂ) *
                ((gridK K h_k j : ℂ) * (apSeq a₀ δ_a m : ℂ) + (apSeq b₀ δ_b m : ℂ)))) ∧
    (selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b).length = (d' + d * d') * (n + 1) ∧
    (∀ g ∈ selectCircuit d d' n K h_k h_t a₀ δ_a b₀ δ_b, g.arity ≤ 3) := by
  intro L H selMat Uqlt
  have hsel_eq : selMat =
      ⟨selectOp K h_k h_t L H,
        selectOp_mem_unitaryGroup K h_k h_t (apDiagMatrix_isHermitian a₀ δ_a)
          (apDiagMatrix_isHermitian b₀ δ_b)⟩ :=
    Subtype.ext (selectCircuit_matrix_eq_selectOp d d' n K h_k h_t a₀ δ_a b₀ δ_b)
  have hblock : topLeftBlock Uqlt.1 =
      (((l1Norm c * l1Norm cHat : ℝ) : ℂ)⁻¹) • discretizedLapLchs c cHat K h_k h_t L H := by
    simp only [Uqlt, hsel_eq]
    exact lcu_topLeftBlock hc hcHat K h_k h_t (apDiagMatrix_isHermitian a₀ δ_a)
      (apDiagMatrix_isHermitian b₀ δ_b)
  refine ⟨isBlockEncoding_zero_of_eq (mul_pos hc.1 hcHat.1) hblock, ?_,
    selectCircuit_length d d' n K h_k h_t a₀ δ_a b₀ δ_b,
    fun g hg => selectCircuit_max_arity d d' n K h_k h_t a₀ δ_a b₀ δ_b hg⟩
  intro m
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : BitString (d + d'))
    (fun a _ ha => Finset.sum_eq_zero fun x _ => by simp [ha]) (by simp)]
  have hsum : (∑ x : BitString n, Uqlt.1 (0, m) (0, x) *
      if (0 : BitString (d + d')) = 0 then (equalSuperposition n).ofLp x else 0) =
      ∑ x : BitString n, topLeftBlock Uqlt.1 m x * (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) ^ n := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [topLeftBlock_apply, equalSuperposition]
  rw [hsum, hblock]
  simp only [Matrix.smul_apply, smul_eq_mul, discretizedLapLchs_apply, L, H,
    apDiagMatrix_eq_diagonal, lapLchsUnitary_diagonal, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]
    ring
  · intro x _ hx
    have h0 : (∑ j : BitString d, ∑ l : BitString d',
        c j * cHat l * if m = x then
          Complex.exp (-Complex.I * (gridT h_t l : ℂ) *
            ((gridK K h_k j : ℂ) * (apSeq a₀ δ_a m : ℂ) + (apSeq b₀ δ_b m : ℂ)))
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by simp [hx.symm]
    rw [h0, mul_zero, zero_mul]
  · simp

/-! ### Section 5.2.1: Real-Weighted 1-Qubit LCU and Formalization Note 2 -/

/-- One-qubit controlled `SELECT` operator `|0⟩⟨0| ⊗ U₀ + |1⟩⟨1| ⊗ U₁`
(`main.tex:975-977`). -/
def oneQubitSelect (U₀ U₁ : Gate 1) :
    Matrix (BitString 1 × BitString 1) (BitString 1 × BitString 1) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      if p.1 0 then (U₁ : Matrix (BitString 1) (BitString 1) ℂ) p.2 q.2
      else (U₀ : Matrix (BitString 1) (BitString 1) ℂ) p.2 q.2
    else 0

/-- One-qubit LCU sandwich `(UNPREP ⊗ I) · SELECT · (PREP ⊗ I)`. -/
def oneQubitLCU (prep unprep U₀ U₁ : Gate 1) :
    Matrix (BitString 1 × BitString 1) (BitString 1 × BitString 1) ℂ :=
  ((unprep : Matrix (BitString 1) (BitString 1) ℂ) ⊗ₖ (1 : Matrix (BitString 1) (BitString 1) ℂ)) *
    oneQubitSelect U₀ U₁ *
    ((prep : Matrix (BitString 1) (BitString 1) ℂ) ⊗ₖ (1 : Matrix (BitString 1) (BitString 1) ℂ))

private theorem oneQubitLCU_topLeftBlock (prep U₀ U₁ : Gate 1) :
    topLeftBlock (oneQubitLCU prep ⟨prep.1ᵀ, transpose_mem_unitaryGroup prep.2⟩ U₀ U₁) =
      (prep.1 (fun _ => false) (fun _ => false) ^ 2) • U₀.1 +
        (prep.1 (fun _ => true) (fun _ => false) ^ 2) • U₁.1 := by
  ext y x
  rw [topLeftBlock_apply, oneQubitLCU, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
    oneQubitSelect, Fintype.sum_prod_type]
  have hsum : (∑ a : BitString 1, ∑ b : BitString 1,
      (∑ c₁ : BitString 1, ∑ d₁ : BitString 1,
        prep.1 c₁ 0 * (if y = d₁ then 1 else 0) *
          if c₁ = a then (if c₁ 0 then U₁.1 d₁ b else U₀.1 d₁ b) else 0) *
        (prep.1 a 0 * if b = x then 1 else 0)) =
      ∑ a : BitString 1, prep.1 a 0 ^ 2 * (if a 0 then U₁.1 y x else U₀.1 y x) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single a
      (fun c₁ _ hc => Finset.sum_eq_zero fun d₁ _ => by simp [hc]) (by simp)]
    rw [Finset.sum_eq_single y (fun d₁ _ hd => by simp [hd.symm]) (by simp)]
    simp only [↓reduceIte, mul_one]
    ring
  rw [hsum]
  let eqv : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← Fintype.sum_equiv eqv.symm
    (fun b : Bool => prep.1 (fun _ => b) 0 ^ 2 * (if b then U₁.1 y x else U₀.1 y x))
    (fun a : BitString 1 => prep.1 a 0 ^ 2 * (if a 0 then U₁.1 y x else U₀.1 y x))
    (fun _ => rfl), Fintype.sum_bool]
  have h0 : (0 : BitString 1) = fun _ => false := rfl
  rw [h0]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- **Real-Weighted `R_Y` Encoding (`main.tex:987-994`)**:
For `a, b ∈ ℝ` with `0 ≤ b` and `0 < a² + b²`, setting `γ = 2 arccos(a / √(a² + b²))`, the gate
`R_Y(γ)` equals `(1 / √(a² + b²)) [[a, -b], [b, a]]`. -/
theorem gateRY_two_arccos {a b : ℝ} (hb : 0 ≤ b) (hab : 0 < a ^ 2 + b ^ 2) :
    let γ := 2 * Real.arccos (a / Real.sqrt (a ^ 2 + b ^ 2))
    (gateRY γ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ)⁻¹) •
        Matrix.of fun y x : Fin 1 → Bool =>
          if y 0 = x 0 then (a : ℂ) else if y 0 then (b : ℂ) else -(b : ℂ) := by
  intro γ
  have hsq_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab
  have habs : |a / Real.sqrt (a ^ 2 + b ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsq_pos, div_le_one hsq_pos]
    have : a ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_right (sq_nonneg b)
    calc |a| = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt this
  have hle1 : -1 ≤ a / Real.sqrt (a ^ 2 + b ^ 2) := (abs_le.mp habs).1
  have hge1 : a / Real.sqrt (a ^ 2 + b ^ 2) ≤ 1 := (abs_le.mp habs).2
  have hhalf : γ / 2 = Real.arccos (a / Real.sqrt (a ^ 2 + b ^ 2)) := by simp only [γ]; ring
  have hcos : Real.cos (γ / 2) = a / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [hhalf, Real.cos_arccos hle1 hge1]
  have hsin : Real.sin (γ / 2) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [hhalf, Real.sin_arccos]
    have hsub : 1 - (a / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = (b / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hab.le]
      field_simp [hab.ne']
      ring
    rw [hsub, Real.sqrt_sq (div_nonneg hb hsq_pos.le)]
  ext y x
  simp only [gateRY_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hcos, hsin]
  cases y 0 <;> cases x 0 <;> simp [div_eq_inv_mul]

/-- **Repaired Real-Weighted 1-Qubit LCU (`main.tex:972-997`)**:
For nonnegative weights `c₁, c₂` with `0 < c₁ + c₂`, setting the repaired angle
`γ = 2 arccos(√(c₁ / (c₁ + c₂)))`, `PREP = R_Y(γ)`, and `UNPREP = R_Y(γ)ᵀ = R_Y(-γ)`, the
top-left LCU block equals `(c₁ + c₂)⁻¹ • (c₁ U₀ + c₂ U₁)`. -/
theorem realLCU_topLeftBlock {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : 0 < c₁ + c₂)
    (U₀ U₁ : Gate 1) :
    let γ := 2 * Real.arccos (Real.sqrt (c₁ / (c₁ + c₂)))
    topLeftBlock (oneQubitLCU (gateRY γ) (gateRY (-γ)) U₀ U₁) =
      (((c₁ + c₂ : ℝ) : ℂ)⁻¹) • ((c₁ : ℂ) • U₀.1 + (c₂ : ℂ) • U₁.1) := by
  intro γ
  have hunprep : gateRY (-γ) = ⟨(gateRY γ).1ᵀ, transpose_mem_unitaryGroup (gateRY γ).2⟩ :=
    Subtype.ext (gateRY_transpose γ).symm
  rw [hunprep, oneQubitLCU_topLeftBlock]
  have hdiv_nn : 0 ≤ c₁ / (c₁ + c₂) := div_nonneg hc₁ hsum.le
  have hdiv_le : c₁ / (c₁ + c₂) ≤ 1 := (div_le_one hsum).mpr (by linarith)
  have hsqrt_le : Real.sqrt (c₁ / (c₁ + c₂)) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv_le
  have hhalf : γ / 2 = Real.arccos (Real.sqrt (c₁ / (c₁ + c₂))) := by simp only [γ]; ring
  have hcos : Real.cos (γ / 2) = Real.sqrt (c₁ / (c₁ + c₂)) := by
    rw [hhalf, Real.cos_arccos (by linarith [Real.sqrt_nonneg (c₁ / (c₁ + c₂))]) hsqrt_le]
  have hsin : Real.sin (γ / 2) = Real.sqrt (c₂ / (c₁ + c₂)) := by
    rw [hhalf, Real.sin_arccos, Real.sq_sqrt hdiv_nn]
    congr 1
    field_simp [hsum.ne']
    ring
  have hp0 : (gateRY γ).1 (fun _ => false) (fun _ => false) ^ 2 = (c₁ : ℂ) / (c₁ + c₂ : ℂ) := by
    rw [gateRY_apply]
    simp only [↓reduceIte, hcos]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hdiv_nn]
    push_cast
    rfl
  have hp1 : (gateRY γ).1 (fun _ => true) (fun _ => false) ^ 2 = (c₂ : ℂ) / (c₁ + c₂ : ℂ) := by
    rw [gateRY_apply]
    simp only [Bool.true_eq_false, ↓reduceIte, hsin]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hc₂ hsum.le)]
    push_cast
    rfl
  rw [hp0, hp1, smul_add, smul_smul, smul_smul]
  congr 1 <;> (congr 1; push_cast; ring)

/-- **Formalization Note 2 (Counterexample to Real-Weighted LCU Angle Formula, `main.tex:996`)**:
For `c₁ = 2, c₂ = 2` (positive real weights), the formula `γ_paper = 2 arccos(√(c₁ / √(c₁ + c₂)))`
printed at `main.tex:996` has an extra square root in the denominator, yielding `γ_paper = 0` and
producing `U₀` instead of `(1/2)(U₀ + U₁)` (witnessed on `U₀ = 1, U₁ = Gate.pauliZ`). -/
theorem realLCU_paper_angle_counterexample :
    let c₁ : ℝ := 2
    let c₂ : ℝ := 2
    let γ_paper : ℝ := 2 * Real.arccos (Real.sqrt (c₁ / Real.sqrt (c₁ + c₂)))
    topLeftBlock (oneQubitLCU (gateRY γ_paper) (gateRY (-γ_paper)) 1 Cslib.Quantum.Gate.pauliZ) ≠
      (((c₁ + c₂ : ℝ) : ℂ)⁻¹) •
        ((c₁ : ℂ) • (1 : Matrix (BitString 1) (BitString 1) ℂ) +
          (c₂ : ℂ) • (Cslib.Quantum.Gate.pauliZ : Matrix (BitString 1) (BitString 1) ℂ)) := by
  intro c₁ c₂ γ_paper heq
  have hγ : γ_paper = 0 := by
    have h4 : Real.sqrt (c₁ + c₂) = 2 := by
      have : c₁ + c₂ = (2 : ℝ) ^ 2 := by norm_num [c₁, c₂]
      rw [this, Real.sqrt_sq (by norm_num)]
    simp [γ_paper, h4, c₁]
  have hunprep : gateRY (-γ_paper) =
      ⟨(gateRY γ_paper).1ᵀ, transpose_mem_unitaryGroup (gateRY γ_paper).2⟩ :=
    Subtype.ext (gateRY_transpose γ_paper).symm
  rw [hunprep, oneQubitLCU_topLeftBlock] at heq
  have hEntry := congrFun (congrFun heq (fun _ => true)) (fun _ => true)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gateRY_apply, hγ, zero_div,
    Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_pow, zero_pow,
    Matrix.one_apply, Cslib.Quantum.Gate.pauliZ_apply, ↓reduceIte, Bool.true_eq_false, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_one, zero_mul, add_zero, c₁, c₂] at hEntry
  norm_num at hEntry

/-! ### Section 5.2.2: Complex-Weighted 1-Qubit LCU and Formalization Note 3 -/

/-- State-preparation unitary `PREP = X · P(θ₁) · X · P(θ₂) · R_Y(θ)` for 1-qubit
complex-weighted LCU (`main.tex:1018`). -/
noncomputable def complexPrep (θ θ₁ θ₂ : ℝ) : Gate 1 :=
  Gate.not * gateP θ₁ * Gate.not * gateP θ₂ * gateRY θ

/-- Unpreparation unitary `UNPREP = R_Y(-θ) · P(θ₂) · X · P(θ₁) · X` for 1-qubit
complex-weighted LCU (`main.tex:1018`). -/
noncomputable def complexUnprep (θ θ₁ θ₂ : ℝ) : Gate 1 :=
  gateRY (-θ) * gateP θ₂ * Gate.not * gateP θ₁ * Gate.not

private theorem gateNot_transpose :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᵀ =
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  simp only [Matrix.transpose_apply, Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply,
    Function.Involutive.toPerm, Equiv.coe_fn_mk]
  have hiff : (x = fun _ => !y 0) ↔ (y = fun _ => !x 0) := by
    constructor
    · intro h
      funext i
      rw [Fin.eq_zero i]
      have hx0 := congrFun h 0
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
    · intro h
      funext i
      rw [Fin.eq_zero i]
      have hy0 := congrFun h 0
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
  exact if_congr hiff rfl rfl

private theorem gateP_transpose (φ : ℝ) :
    (gateP φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᵀ =
      (gateP φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  simp only [Matrix.transpose_apply, gateP_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Exact Transpose Identity (`main.tex:1018`)**:
`complexUnprep θ θ₁ θ₂` equals the transpose `(complexPrep θ θ₁ θ₂)ᵀ`. -/
theorem complexUnprep_eq_transpose (θ θ₁ θ₂ : ℝ) :
    (complexUnprep θ θ₁ θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (complexPrep θ θ₁ θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᵀ := by
  simp only [complexUnprep, complexPrep, Submonoid.coe_mul, Matrix.transpose_mul,
    gateRY_transpose, gateP_transpose, gateNot_transpose, Matrix.mul_assoc]

private theorem complexPrep_col_zero (θ θ₁ θ₂ : ℝ) :
    (complexPrep θ θ₁ θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false)
        (fun _ => false) =
      Complex.exp (Complex.I * (θ₁ : ℂ)) * (Real.cos (θ / 2) : ℂ) ∧
    (complexPrep θ θ₁ θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true)
        (fun _ => false) =
      Complex.exp (Complex.I * (θ₂ : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
  have hnot_apply : ∀ y x : Fin 1 → Bool,
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
        if y 0 = !x 0 then 1 else 0 := by
    intro y x
    simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.toPerm,
      Equiv.coe_fn_mk]
    exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
      rfl rfl
  have hXPX : ∀ y x : Fin 1 → Bool,
      ((Gate.not * gateP θ₁ * Gate.not : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
        if y = x then (if x 0 then 1 else Complex.exp (Complex.I * (θ₁ : ℂ))) else 0 := by
    intro y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    let eqv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, (∑ z : Fin 1 → Bool, f z) =
        f (fun _ => true) + f (fun _ => false) := fun f => by
      rw [← Fintype.sum_equiv eqv.symm (fun b => f (fun _ => b)) f (fun _ => rfl),
        Fintype.sum_bool]
    simp_rw [hsum1, hnot_apply, gateP_apply]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    have heqF : ∀ u : Fin 1 → Bool, (u = fun _ => false) ↔ u 0 = false := fun u =>
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    have heqT : ∀ u : Fin 1 → Bool, (u = fun _ => true) ↔ u 0 = true := fun u =>
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [heqF, heqT]
  have hmul : ∀ y : Fin 1 → Bool,
      (complexPrep θ θ₁ θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ => false) =
        if y 0 then Complex.exp (Complex.I * (θ₂ : ℂ)) * (Real.sin (θ / 2) : ℂ)
        else Complex.exp (Complex.I * (θ₁ : ℂ)) * (Real.cos (θ / 2) : ℂ) := by
    intro y
    rw [complexPrep, mul_assoc (Gate.not * gateP θ₁ * Gate.not)]
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single y (fun z _ hz => by rw [hXPX]; simp [hz.symm]) (by simp)]
    rw [hXPX]
    simp only [↓reduceIte]
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single y (fun z _ hz => by rw [gateP_apply]; simp [hz.symm]) (by simp)]
    rw [gateP_apply]
    simp only [↓reduceIte, gateRY_apply]
    cases hy : y 0 <;> simp
  exact ⟨by simpa using hmul (fun _ => false), by simpa using hmul (fun _ => true)⟩

/-- **Repaired Complex-Weighted 1-Qubit LCU (`main.tex:1007-1019`)**:
For complex square-root amplitudes `z₁ = a + i b`, `z₂ = c + i d` with `a, b, c, d > 0`
(encoding complex weights `c₁ = z₁²`, `c₂ = z₂²`), using the repaired angles
`θ = 2 arccos(√((a² + b²) / (a² + b² + c² + d²)))`,
`θ₁ = arccos(a / √(a² + b²))`, `θ₂ = arccos(c / √(c² + d²))`, the complex LCU circuit
`(UNPREP ⊗ I) SELECT (PREP ⊗ I)` has exact top-left block `(‖c₁‖ + ‖c₂‖)⁻¹ • (c₁ U₀ + c₂ U₁)`. -/
theorem complexLCU_topLeftBlock {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (U₀ U₁ : Gate 1) :
    let z₁ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    let z₂ : ℂ := (c : ℂ) + Complex.I * (d : ℂ)
    let c₁ : ℂ := z₁ ^ 2
    let c₂ : ℂ := z₂ ^ 2
    let r₁sq : ℝ := a ^ 2 + b ^ 2
    let r₂sq : ℝ := c ^ 2 + d ^ 2
    let θ : ℝ := 2 * Real.arccos (Real.sqrt (r₁sq / (r₁sq + r₂sq)))
    let θ₁ : ℝ := Real.arccos (a / Real.sqrt r₁sq)
    let θ₂ : ℝ := Real.arccos (c / Real.sqrt r₂sq)
    topLeftBlock (oneQubitLCU (complexPrep θ θ₁ θ₂) (complexUnprep θ θ₁ θ₂) U₀ U₁) =
      (((‖c₁‖ + ‖c₂‖ : ℝ) : ℂ)⁻¹) • (c₁ • U₀.1 + c₂ • U₁.1) := by
  intro z₁ z₂ c₁ c₂ r₁sq r₂sq θ θ₁ θ₂
  have hunprep : complexUnprep θ θ₁ θ₂ =
      ⟨(complexPrep θ θ₁ θ₂).1ᵀ, transpose_mem_unitaryGroup (complexPrep θ θ₁ θ₂).2⟩ :=
    Subtype.ext (complexUnprep_eq_transpose θ θ₁ θ₂)
  rw [hunprep, oneQubitLCU_topLeftBlock]
  have hr₁ : 0 < r₁sq := by positivity
  have hr₂ : 0 < r₂sq := by positivity
  have hsum : 0 < r₁sq + r₂sq := by linarith
  have hnorm₁ : ‖c₁‖ = r₁sq := by
    simp only [c₁, norm_pow, z₁, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add, r₁sq]
    ring
  have hnorm₂ : ‖c₂‖ = r₂sq := by
    simp only [c₂, norm_pow, z₂, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add, r₂sq]
    ring
  have hunit_phase : ∀ (u v : ℝ), 0 < u → 0 < v →
      Complex.exp (Complex.I * (Real.arccos (u / Real.sqrt (u ^ 2 + v ^ 2)) : ℂ)) =
        ((u : ℂ) + Complex.I * (v : ℂ)) / ((Real.sqrt (u ^ 2 + v ^ 2) : ℝ) : ℂ) := by
    intro u v hu hv
    have huv : 0 < u ^ 2 + v ^ 2 := by positivity
    have hsq : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr huv
    have hle1 : u / Real.sqrt (u ^ 2 + v ^ 2) ≤ 1 := by
      rw [div_le_one hsq]
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.le).symm
        _ ≤ Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hge : -1 ≤ u / Real.sqrt (u ^ 2 + v ^ 2) := by
      linarith [div_pos hu hsq]
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos hge hle1, Real.sin_arccos]
    have hsin : Real.sqrt (1 - (u / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2) =
        v / Real.sqrt (u ^ 2 + v ^ 2) := by
      have : 1 - (u / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 = (v / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt huv.le]
        field_simp [huv.ne']
        ring
      rw [this, Real.sqrt_sq (div_pos hv hsq).le]
    rw [hsin]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hsq.ne']
  have hdiv_le : r₁sq / (r₁sq + r₂sq) ≤ 1 := (div_le_one hsum).mpr (by linarith)
  have hsqrt_le : Real.sqrt (r₁sq / (r₁sq + r₂sq)) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv_le
  have hhalf : θ / 2 = Real.arccos (Real.sqrt (r₁sq / (r₁sq + r₂sq))) := by simp only [θ]; ring
  have hcos : Real.cos (θ / 2) = Real.sqrt (r₁sq / (r₁sq + r₂sq)) := by
    rw [hhalf, Real.cos_arccos (by linarith [Real.sqrt_nonneg (r₁sq / (r₁sq + r₂sq))]) hsqrt_le]
  have hsin : Real.sin (θ / 2) = Real.sqrt (r₂sq / (r₁sq + r₂sq)) := by
    rw [hhalf, Real.sin_arccos, Real.sq_sqrt (div_pos hr₁ hsum).le]
    congr 1
    field_simp [hsum.ne']
    ring
  obtain ⟨hcol0, hcol1⟩ := complexPrep_col_zero θ θ₁ θ₂
  have hp0 : (complexPrep θ θ₁ θ₂).1 (fun _ => false) (fun _ => false) ^ 2 =
      c₁ / ((r₁sq + r₂sq : ℝ) : ℂ) := by
    rw [hcol0, mul_pow, hunit_phase a b ha hb, hcos, div_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt hr₁.le, Real.sq_sqrt (div_pos hr₁ hsum).le]
    have hr1c : (r₁sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hsumc : ((r₁sq + r₂sq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum.ne'
    push_cast
    simp only [c₁, z₁, r₁sq] at hr1c hsumc ⊢
    field_simp [hr1c, hsumc]
  have hp1 : (complexPrep θ θ₁ θ₂).1 (fun _ => true) (fun _ => false) ^ 2 =
      c₂ / ((r₁sq + r₂sq : ℝ) : ℂ) := by
    rw [hcol1, mul_pow, hunit_phase c d hc hd, hsin, div_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt hr₂.le, Real.sq_sqrt (div_pos hr₂ hsum).le]
    have hr2c : (r₂sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
    have hsumc : ((r₁sq + r₂sq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum.ne'
    push_cast
    simp only [c₂, z₂, r₂sq] at hr2c hsumc ⊢
    field_simp [hr2c, hsumc]
  rw [hp0, hp1, hnorm₁, hnorm₂, smul_add, smul_smul, smul_smul]
  congr 1 <;> (congr 1; ring)

/-- **Formalization Note 3 (Counterexample to the Complex-Weighted LCU Angle Formulas,
`main.tex:1010-1015`)**:
On the paper's benchmark `c₁ = 1 + i, c₂ = 2 + 2i` (`main.tex:1008`, with `z₁ = a + i b`,
`z₂ = c + i d`, `z₁² = c₁`, `z₂² = c₂`, `a, b, c, d > 0`, so `a² + b² = √2` and `c² + d² = 2√2`),
the printed formula `θ_paper = 2 arccos(((a² + b²) / (a² + b² + c² + d²))^(1/4))` produces
`‖(topLeftBlock)|_{U₀=1, U₁=0}‖ = 1 / √3 ≠ 1 / 3 = ‖c₁‖ / (‖c₁‖ + ‖c₂‖)`. -/
theorem complexLCU_paper_angle_counterexample :
    let a : ℝ := Real.sqrt ((Real.sqrt 2 + 1) / 2)
    let b : ℝ := Real.sqrt ((Real.sqrt 2 - 1) / 2)
    let c : ℝ := Real.sqrt 2 * a
    let d : ℝ := Real.sqrt 2 * b
    let c₁ : ℂ := ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2
    let c₂ : ℂ := ((c : ℂ) + Complex.I * (d : ℂ)) ^ 2
    let θ_paper : ℝ :=
      2 * Real.arccos (((a ^ 2 + b ^ 2) / (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) ^ ((1 : ℝ) / 4))
    let θ₁_paper : ℝ := 2 * Real.arccos (Real.sqrt (a / Real.sqrt (a ^ 2 + b ^ 2)))
    let θ₂_paper : ℝ := 2 * Real.arccos (Real.sqrt (c / Real.sqrt (c ^ 2 + d ^ 2)))
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ c₁ = 1 + Complex.I ∧ c₂ = 2 + 2 * Complex.I) ∧
    topLeftBlock
        (oneQubitLCU (complexPrep θ_paper θ₁_paper θ₂_paper)
          (complexUnprep θ_paper θ₁_paper θ₂_paper) 1 Cslib.Quantum.Gate.pauliZ) ≠
      (((‖c₁‖ + ‖c₂‖ : ℝ) : ℂ)⁻¹) •
        (c₁ • (1 : Matrix (BitString 1) (BitString 1) ℂ) +
          c₂ • (Cslib.Quantum.Gate.pauliZ : Matrix (BitString 1) (BitString 1) ℂ)) := by
  intro a b c d c₁ c₂ θ_paper θ₁_paper θ₂_paper
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr (by norm_num)) ha_pos
  have hd_pos : 0 < d := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hb_pos
  have ha2 : a ^ 2 = (Real.sqrt 2 + 1) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (Real.sqrt 2 - 1) / 2 := Real.sq_sqrt (by linarith)
  have hab : a * b = 1 / 2 := by
    have hprod : (a * b) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hnn : 0 ≤ a * b := (mul_pos ha_pos hb_pos).le
    nlinarith
  have hc1_eq : c₁ = 1 + Complex.I := by
    simp only [c₁]
    have hreal : ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2 =
        ((a ^ 2 - b ^ 2 : ℝ) : ℂ) + ((2 * (a * b) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hreal, ha2, hb2, hab]
    push_cast
    ring
  have hc2_eq : c₂ = 2 + 2 * Complex.I := by
    have hz : ((c : ℂ) + Complex.I * (d : ℂ)) =
        ((Real.sqrt 2 : ℝ) : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) := by
      simp only [c, d]; push_cast; ring
    simp only [c₂, hz, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    change (2 : ℂ) * c₁ = _
    rw [hc1_eq]
    ring
  refine ⟨⟨ha_pos, hb_pos, hc_pos, hd_pos, hc1_eq, hc2_eq⟩, ?_⟩
  intro heq
  have hunprep : complexUnprep θ_paper θ₁_paper θ₂_paper =
      ⟨(complexPrep θ_paper θ₁_paper θ₂_paper).1ᵀ,
        transpose_mem_unitaryGroup (complexPrep θ_paper θ₁_paper θ₂_paper).2⟩ :=
    Subtype.ext (complexUnprep_eq_transpose θ_paper θ₁_paper θ₂_paper)
  rw [hunprep, oneQubitLCU_topLeftBlock] at heq
  -- Compare the sum of diagonal entries `(0, 0)` and `(1, 1)` (which kills `pauliZ` and isolates
  -- `2 * (PREP_{0,0})^2` vs `2 * c₁ / (‖c₁‖ + ‖c₂‖)`):
  have h00 := congrFun (congrFun heq (fun _ => false)) (fun _ => false)
  have h11 := congrFun (congrFun heq (fun _ => true)) (fun _ => true)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Submonoid.coe_one, Matrix.one_apply,
    Cslib.Quantum.Gate.pauliZ_apply, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg] at h00 h11
  have havg : (complexPrep θ_paper θ₁_paper θ₂_paper).1 (fun _ => false) (fun _ => false) ^ 2 =
      (((‖c₁‖ + ‖c₂‖ : ℝ) : ℂ)⁻¹) * c₁ := by
    linear_combination (1 / 2 : ℂ) * h00 + (1 / 2 : ℂ) * h11
  have hnorm_eq := congrArg norm havg
  obtain ⟨hcol0, _⟩ := complexPrep_col_zero θ_paper θ₁_paper θ₂_paper
  rw [hcol0, norm_pow, norm_mul] at hnorm_eq
  have hexp_norm : ‖Complex.exp (Complex.I * (θ₁_paper : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg c₁) (norm_nonneg c₂))]
    at hnorm_eq
  have hratio : (a ^ 2 + b ^ 2) / (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 1 / 3 := by
    have hab_sum : a ^ 2 + b ^ 2 = Real.sqrt 2 := by rw [ha2, hb2]; ring
    have hcd_sum : c ^ 2 + d ^ 2 = 2 * Real.sqrt 2 := by
      simp only [c, d, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hden : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 3 * Real.sqrt 2 := by linarith
    rw [hden, hab_sum]
    field_simp [hne]
  have hpow_le : ((1 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hcos : Real.cos (θ_paper / 2) = (1 / 3 : ℝ) ^ ((1 : ℝ) / 4) := by
    have hhalf : θ_paper / 2 = Real.arccos ((1 / 3 : ℝ) ^ ((1 : ℝ) / 4)) := by
      simp only [θ_paper, hratio]; ring
    have hpow_nn : 0 ≤ ((1 / 3 : ℝ) ^ ((1 : ℝ) / 4)) := Real.rpow_nonneg (by norm_num) _
    rw [hhalf, Real.cos_arccos (by linarith) hpow_le]
  have hLHS_norm : Real.cos (θ_paper / 2) ^ 2 = (1 / 3 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hcos, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hRHS_norm : (‖c₁‖ + ‖c₂‖)⁻¹ * ‖c₁‖ = 1 / 3 := by
    have hc2_norm : ‖c₂‖ = 2 * ‖c₁‖ := by
      rw [hc1_eq, hc2_eq]
      have : (2 : ℂ) + 2 * Complex.I = (2 : ℂ) * (1 + Complex.I) := by ring
      rw [this, norm_mul]
      norm_num
    have hc1_pos : 0 < ‖c₁‖ := by
      rw [hc1_eq, norm_pos_iff]
      intro h
      have := congrArg Complex.re h
      norm_num at this
    rw [hc2_norm]
    field_simp [hc1_pos.ne']
    ring
  rw [hLHS_norm, hRHS_norm] at hnorm_eq
  have hsq_eq := congrArg (fun x : ℝ => x ^ 2) hnorm_eq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hsq_eq
  norm_num at hsq_eq

/-! ### Unconditional Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

/-- **Unconditional Joint Non-Vacuity Witness for `qlt_main_theorem`**:
On a concrete non-degenerate intended-domain 6-qubit instance (`d = 2, d' = 2, n = 2`, `N = 4`
arithmetic-progression Laplace variables `s_m = (1 + m) + i (1 + m)` for `m ∈ {0, 1, 2, 3}`,
`L = H ⪰ 0`, non-constant complex weights `c, cHat`), every hypothesis of `qlt_main_theorem` is
jointly satisfied, yielding an exact block encoding, positive gate count `18`, and width `6`. -/
theorem qlt_joint_nonvacuity :
    ∃ (c : BitString 2 → ℂ) (cHat : BitString 2 → ℂ)
      (Uc : Matrix.unitaryGroup (BitString 2) ℂ)
      (UcHat : Matrix.unitaryGroup (BitString 2) ℂ),
      IsCoeffPrep c Uc ∧ IsCoeffPrep cHat UcHat ∧
        (apDiagMatrix (n := 2) 1 1).PosSemidef ∧
        (selectCircuit 2 2 2 2 1 (1 / 2) 1 1 1 1).length = 18 ∧
        IsBlockEncoding (l1Norm c * l1Norm cHat) 0
          (lcuUnitary Uc UcHat
            ⟨(Circuit.matrix (selectCircuit 2 2 2 2 1 (1 / 2) 1 1 1 1) :
                Matrix (BitString (2 + 2 + 2)) (BitString (2 + 2 + 2)) ℂ).submatrix
              (regEquiv 2 2 2) (regEquiv 2 2 2),
              Matrix.submatrix_equiv_mem_unitary.mpr
                (Circuit.matrix (selectCircuit 2 2 2 2 1 (1 / 2) 1 1 1 1)).2⟩)
          (discretizedLapLchs c cHat 2 1 (1 / 2)
            (apDiagMatrix (n := 2) 1 1) (apDiagMatrix (n := 2) 1 1)) := by
  let c : BitString 2 → ℂ := fun j =>
    ((Cslib.BitString.equivFin 2 j : ℕ) + 1 : ℂ) + Complex.I
  let cHat : BitString 2 → ℂ := fun l =>
    ((Cslib.BitString.equivFin 2 l : ℕ) + 1 : ℂ)
  have hc_pos : 0 < l1Norm c := by
    rw [l1Norm]
    have hmem : (0 : BitString 2) ∈ (Finset.univ : Finset (BitString 2)) := Finset.mem_univ _
    have h0 : 0 < ‖c 0‖ := by
      rw [norm_pos_iff]
      intro h
      have := congrArg Complex.im h
      simp [c] at this
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun _ _ => norm_nonneg _) hmem)
  have hcHat_pos : 0 < l1Norm cHat := by
    rw [l1Norm]
    have hmem : (0 : BitString 2) ∈ (Finset.univ : Finset (BitString 2)) := Finset.mem_univ _
    have h0 : 0 < ‖cHat 0‖ := by
      rw [norm_pos_iff]
      intro h
      have := congrArg Complex.re h
      simp only [cHat, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) ((Cslib.BitString.equivFin 2) 0 : ℕ)]
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun _ _ => norm_nonneg _) hmem)
  obtain ⟨Uc, hUc⟩ := exists_coeffPrep hc_pos
  obtain ⟨UcHat, hUcHat⟩ := exists_coeffPrep hcHat_pos
  have hmain := qlt_main_theorem (d := 2) (d' := 2) (n := 2) 2 1 (1 / 2) 1 1 1 1 hUc hUcHat
  refine ⟨c, cHat, Uc, UcHat, hUc, hUcHat,
    apDiagMatrix_posSemidef (a₀ := 1) (δ := 1) (by norm_num) (by norm_num), ?_, hmain.1⟩
  rw [hmain.2.2.1]

end Papers.arxiv_2512_17980

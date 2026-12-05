module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Skaras, Paul Ginsparg, "Process
   Tomography for Clifford Unitaries", arXiv:2505.08069, https://arxiv.org/abs/2505.08069, DOI:
   https://doi.org/10.1103/zjfb-3jzb. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08069.Symplectic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Insensitive Unitary Distance, Uniqueness in the Clifford Hierarchy, and Transposed Stability

Formalization of Section IV preliminaries, eq. (`eqn:DUU`), Lemma 5 (`lemma:LowUniqueness`), and
Lemma 7 (`lemma:UPU`) of *Process Tomography for Clifford Unitaries* (`arXiv:2505.08069`, Timothy
Skaras and Paul Ginsparg).

## Main results

* `Papers.arxiv_2505_08069.unitaryDist_sq_eq_one_sub` and `unitaryDist_eq_sqrt`: eq.
  (`eqn:DUU`), `D(U₁, U₂) = √(1 - (1 / d²) |Tr[U₁ U₂†]|²)`.
* `Papers.arxiv_2505_08069.unitaryDist_triangle`, `unitaryDist_mul_left`,
  `unitaryDist_mul_right`, `unitaryDist_transpose`, `unitaryDist_eq_zero_iff_upToGlobalPhase`:
  pseudometric, unitary invariance, and global-phase characterization of `D`.
* `Papers.arxiv_2505_08069.unique_closest_cliffordHierarchy`: **Lemma 5** (`lemma:LowUniqueness`,
  lines 584–587), showing that if `C ∈ 𝒞_n^{(k)}` satisfies `D(U, C) < ε^{(k)}`, then `C` is the
  unique closest element of `𝒞_n^{(k)}` to `U` up to global phase.
* `Papers.arxiv_2505_08069.unitaryDist_conj_transpose_le`: **Lemma 7** (`lemma:UPU`, lines
  642–664), showing that `D(U, V) ≤ ε` implies `D(U P Uᵀ, V P Vᵀ) ≤ 2 ε` for all `P ∈ 𝒫_n`.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.BitString
open scoped BigOperators Kronecker Matrix.Norms.Frobenius

/-! ### Frobenius norm expansion and eq. (`eqn:DUU`) -/

private theorem frobenius_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  simp

private theorem complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem complex_norm_sub_sq (x y : ℂ) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * star y).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem sum_norm_sq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    ∑ i : ι, ∑ j : ι, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 = (Fintype.card ι : ℝ) := by
  have hrow (i : ι) : ∑ j : ι, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
    have hU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have hii := congrArg Complex.re (congrFun (congrFun hU i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re] at hii
    rw [Complex.re_sum] at hii
    simpa only [complex_mul_star_re] using hii
  simp [hrow]

private theorem trace_mul_conjTranspose_eq_sum {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    (A * Bᴴ).trace = ∑ i : ι, ∑ j : ι, A i j * star (B i j) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Nonnegativity of `D(U₁, U₂)`. -/
theorem unitaryDist_nonneg {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    0 ≤ unitaryDist U₁ U₂ := by
  rw [unitaryDist_eq]
  positivity

/-- Squared trace identity corresponding to eq. (`eqn:DUU`) (Section IV, line 573):
`D(U₁, U₂)² = 1 - (1 / (2^n)²) |Tr[U₁ U₂†]|²`. -/
theorem unitaryDist_sq_eq_one_sub {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₂ ^ 2 =
      1 - (1 / ((2 ^ n : ℝ) ^ 2)) *
        ‖((U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ).trace‖ ^ 2 := by
  set M₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U₁.1
  set M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U₂.1
  set d : ℝ := (2 ^ n : ℝ)
  have hd_pos : 0 < d := by positivity
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = d := by simp [d]
  have hfrob :
      ‖M₁ ⊗ₖ M₁.map star - M₂ ⊗ₖ M₂.map star‖ ^ 2 =
        2 * d ^ 2 - 2 * ‖(M₁ * M₂ᴴ).trace‖ ^ 2 := by
    rw [frobenius_norm_sq]
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      complex_norm_sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum1 :
        ∑ p : (Fin n → Bool) × (Fin n → Bool), ∑ q : (Fin n → Bool) × (Fin n → Bool),
            ‖M₁ p.1 q.1 * star (M₁ p.2 q.2)‖ ^ 2 = d ^ 2 := by
      simp_rw [norm_mul, norm_star, mul_pow, Fintype.sum_prod_type]
      have hfac :
          (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ c : Fin n → Bool, ∑ e : Fin n → Bool,
              ‖M₁ a c‖ ^ 2 * ‖M₁ b e‖ ^ 2) =
            (∑ a : Fin n → Bool, ∑ c : Fin n → Bool, ‖M₁ a c‖ ^ 2) *
              (∑ b : Fin n → Bool, ∑ e : Fin n → Bool, ‖M₁ b e‖ ^ 2) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
      rw [hfac, sum_norm_sq_unitary U₁, hcard, sq]
    have hsum2 :
        ∑ p : (Fin n → Bool) × (Fin n → Bool), ∑ q : (Fin n → Bool) × (Fin n → Bool),
            ‖M₂ p.1 q.1 * star (M₂ p.2 q.2)‖ ^ 2 = d ^ 2 := by
      simp_rw [norm_mul, norm_star, mul_pow, Fintype.sum_prod_type]
      have hfac :
          (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ c : Fin n → Bool, ∑ e : Fin n → Bool,
              ‖M₂ a c‖ ^ 2 * ‖M₂ b e‖ ^ 2) =
            (∑ a : Fin n → Bool, ∑ c : Fin n → Bool, ‖M₂ a c‖ ^ 2) *
              (∑ b : Fin n → Bool, ∑ e : Fin n → Bool, ‖M₂ b e‖ ^ 2) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
      rw [hfac, sum_norm_sq_unitary U₂, hcard, sq]
    have hcross :
        ∑ p : (Fin n → Bool) × (Fin n → Bool), ∑ q : (Fin n → Bool) × (Fin n → Bool),
            (M₁ p.1 q.1 * star (M₁ p.2 q.2) * star (M₂ p.1 q.1 * star (M₂ p.2 q.2))).re =
          ‖(M₁ * M₂ᴴ).trace‖ ^ 2 := by
      have hinner :
          (∑ p : (Fin n → Bool) × (Fin n → Bool), ∑ q : (Fin n → Bool) × (Fin n → Bool),
              M₁ p.1 q.1 * star (M₁ p.2 q.2) * star (M₂ p.1 q.1 * star (M₂ p.2 q.2))) =
            (M₁ * M₂ᴴ).trace * star (M₁ * M₂ᴴ).trace := by
        rw [trace_mul_conjTranspose_eq_sum]
        simp only [star_sum, star_mul', star_star, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        ring
      have hre_inner :
          ∑ p : (Fin n → Bool) × (Fin n → Bool),
              (∑ q : (Fin n → Bool) × (Fin n → Bool),
                M₁ p.1 q.1 * star (M₁ p.2 q.2) * star (M₂ p.1 q.1 * star (M₂ p.2 q.2))).re =
            (∑ p : (Fin n → Bool) × (Fin n → Bool), ∑ q : (Fin n → Bool) × (Fin n → Bool),
              M₁ p.1 q.1 * star (M₁ p.2 q.2) * star (M₂ p.1 q.1 * star (M₂ p.2 q.2))).re :=
        (Complex.re_sum _ _).symm
      calc ∑ p : (Fin n → Bool) × (Fin n → Bool), ∑ q : (Fin n → Bool) × (Fin n → Bool),
              (M₁ p.1 q.1 * star (M₁ p.2 q.2) * star (M₂ p.1 q.1 * star (M₂ p.2 q.2))).re
          = ∑ p : (Fin n → Bool) × (Fin n → Bool),
              (∑ q : (Fin n → Bool) × (Fin n → Bool),
                M₁ p.1 q.1 * star (M₁ p.2 q.2) * star (M₂ p.1 q.1 * star (M₂ p.2 q.2))).re := by
            refine Finset.sum_congr rfl fun p _ ↦ (Complex.re_sum _ _).symm
        _ = ((M₁ * M₂ᴴ).trace * star (M₁ * M₂ᴴ).trace).re := by rw [hre_inner, hinner]
        _ = ‖(M₁ * M₂ᴴ).trace‖ ^ 2 := complex_mul_star_re _
    rw [hsum1, hsum2, hcross]
    ring
  rw [unitaryDist_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  change (2 * d ^ 2)⁻¹ * ‖M₁ ⊗ₖ M₁.map star - M₂ ⊗ₖ M₂.map star‖ ^ 2 = _
  rw [hfrob]
  have hd2 : d ≠ 0 := hd_pos.ne'
  field_simp [hd2]

/-- **Eq. (`eqn:DUU`) (Section IV, line 573)**:
`D(U₁, U₂) = √(1 - (1 / (2^n)²) |Tr[U₁ U₂†]|²)`. -/
theorem unitaryDist_eq_sqrt {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₂ =
      Real.sqrt (1 - (1 / ((2 ^ n : ℝ) ^ 2)) *
        ‖((U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ).trace‖ ^ 2) := by
  rw [← unitaryDist_sq_eq_one_sub, Real.sqrt_sq (unitaryDist_nonneg U₁ U₂)]

/-- Conjugate-transpose variant of eq. (`eqn:DUU`):
`D(U₁, U₂)² = 1 - (1 / (2^n)²) |Tr[U₁† U₂]|²`. -/
theorem unitaryDist_sq_eq_one_sub_conjTranspose_mul {n : ℕ}
    (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₂ ^ 2 =
      1 - (1 / ((2 ^ n : ℝ) ^ 2)) *
        ‖((U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
            (U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace‖ ^ 2 := by
  rw [unitaryDist_sq_eq_one_sub]
  have htr : ‖(U₁.1ᴴ * U₂.1).trace‖ = ‖(U₁.1 * U₂.1ᴴ).trace‖ := by
    have h1 : (U₁.1ᴴ * U₂.1).trace = star (U₂.1ᴴ * U₁.1).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [h1, norm_star, Matrix.trace_mul_comm]
  rw [htr]

/-! ### Pseudometric properties, unitary invariance, and global-phase characterization -/

theorem unitaryDist_le_one {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₂ ≤ 1 := by
  have hsq : unitaryDist U₁ U₂ ^ 2 ≤ 1 ^ 2 := by
    rw [unitaryDist_sq_eq_one_sub, one_pow]
    have hnonneg : 0 ≤ (1 / ((2 ^ n : ℝ) ^ 2)) * ‖(U₁.1 * U₂.1ᴴ).trace‖ ^ 2 := by positivity
    linarith
  nlinarith [unitaryDist_nonneg U₁ U₂]

@[simp] theorem unitaryDist_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U U = 0 := by
  simp [unitaryDist_eq]

theorem unitaryDist_comm {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₂ = unitaryDist U₂ U₁ := by
  rw [unitaryDist_eq, unitaryDist_eq, norm_sub_rev]

theorem unitaryDist_triangle {n : ℕ} (U₁ U₂ U₃ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₃ ≤ unitaryDist U₁ U₂ + unitaryDist U₂ U₃ := by
  simp only [unitaryDist_eq, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem unitaryDist_mul_left {n : ℕ} (W U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist (W * U₁) (W * U₂) = unitaryDist U₁ U₂ := by
  rw [← sq_eq_sq₀ (unitaryDist_nonneg _ _) (unitaryDist_nonneg _ _),
    unitaryDist_sq_eq_one_sub, unitaryDist_sq_eq_one_sub]
  have htr : ((W * U₁).1 * (W * U₂).1ᴴ).trace = (U₁.1 * U₂.1ᴴ).trace := by
    have hW : W.1ᴴ * W.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp W.2
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc (W.1 * U₁.1 * (U₂.1ᴴ * W.1ᴴ)).trace
        = (W.1 * (U₁.1 * U₂.1ᴴ) * W.1ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (W.1ᴴ * (W.1 * (U₁.1 * U₂.1ᴴ))).trace := Matrix.trace_mul_comm _ _
      _ = ((W.1ᴴ * W.1) * (U₁.1 * U₂.1ᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (U₁.1 * U₂.1ᴴ).trace := by rw [hW, Matrix.one_mul]
  rw [htr]

theorem unitaryDist_mul_right {n : ℕ} (U₁ U₂ W : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist (U₁ * W) (U₂ * W) = unitaryDist U₁ U₂ := by
  rw [← sq_eq_sq₀ (unitaryDist_nonneg _ _) (unitaryDist_nonneg _ _),
    unitaryDist_sq_eq_one_sub, unitaryDist_sq_eq_one_sub]
  have htr : ((U₁ * W).1 * (U₂ * W).1ᴴ).trace = (U₁.1 * U₂.1ᴴ).trace := by
    have hW : W.1 * W.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.2
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc (U₁.1 * W.1 * (W.1ᴴ * U₂.1ᴴ)).trace
        = (U₁.1 * (W.1 * W.1ᴴ) * U₂.1ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U₁.1 * U₂.1ᴴ).trace := by rw [hW, Matrix.mul_one]
  rw [htr]

theorem unitaryDist_inv {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁⁻¹ U₂⁻¹ = unitaryDist U₁ U₂ := by
  rw [← sq_eq_sq₀ (unitaryDist_nonneg _ _) (unitaryDist_nonneg _ _),
    unitaryDist_sq_eq_one_sub, unitaryDist_sq_eq_one_sub_conjTranspose_mul]
  have hinv1 : (U₁⁻¹).1 = U₁.1ᴴ := Matrix.star_eq_conjTranspose U₁.1
  have hinv2 : (U₂⁻¹).1 = U₂.1ᴴ := Matrix.star_eq_conjTranspose U₂.1
  rw [hinv1, hinv2, Matrix.conjTranspose_conjTranspose]

theorem unitaryDist_conj {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist (unitaryConj U₁) (unitaryConj U₂) = unitaryDist U₁ U₂ := by
  rw [← sq_eq_sq₀ (unitaryDist_nonneg _ _) (unitaryDist_nonneg _ _),
    unitaryDist_sq_eq_one_sub, unitaryDist_sq_eq_one_sub]
  have htr : ((unitaryConj U₁).1 * (unitaryConj U₂).1ᴴ).trace =
      star (U₁.1 * U₂.1ᴴ).trace := by
    simp only [coe_unitaryConj, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.map_apply, star_sum, star_mul', star_star]
  rw [htr, norm_star]

theorem unitaryDist_transpose {n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist (unitaryTranspose U₁) (unitaryTranspose U₂) = unitaryDist U₁ U₂ := by
  rw [← sq_eq_sq₀ (unitaryDist_nonneg _ _) (unitaryDist_nonneg _ _),
    unitaryDist_sq_eq_one_sub, unitaryDist_sq_eq_one_sub]
  have htr : ((unitaryTranspose U₁).1 * (unitaryTranspose U₂).1ᴴ).trace =
      (U₁.1 * U₂.1ᴴ).trace := by
    rw [coe_unitaryTranspose, coe_unitaryTranspose]
    have hct : (U₂.1ᵀ)ᴴ = (U₂.1ᴴ)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hct, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
  rw [htr]

/-- `D(U₁, U₂) = 0` if and only if `U₁` and `U₂` agree up to a global phase
(Section IV, lines 577–579). -/
theorem unitaryDist_eq_zero_iff_upToGlobalPhase {n : ℕ}
    (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryDist U₁ U₂ = 0 ↔ UpToGlobalPhase U₁ U₂ := by
  constructor
  · intro h0
    set W : Matrix.unitaryGroup (Fin n → Bool) ℂ := U₂⁻¹ * U₁
    have hW0 : unitaryDist W 1 = 0 := by
      calc unitaryDist W 1 = unitaryDist (U₂⁻¹ * U₁) (U₂⁻¹ * U₂) := by rw [inv_mul_cancel]
        _ = unitaryDist U₁ U₂ := unitaryDist_mul_left U₂⁻¹ U₁ U₂
        _ = 0 := h0
    rw [unitaryDist_eq] at hW0
    have hcpos : (Real.sqrt (2 * ((2 ^ n : ℝ) ^ 2)))⁻¹ ≠ 0 := by positivity
    have hnorm0 :
        ‖W.1 ⊗ₖ W.1.map star -
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).map star‖ = 0 := by
      simpa only [Submonoid.coe_one] using (mul_eq_zero.mp hW0).resolve_left hcpos
    have hkron :
        W.1 ⊗ₖ W.1.map star =
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).map star :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hentry (a b c d : Fin n → Bool) :
        W.1 a c * star (W.1 b d) =
          (if a = c then (1 : ℂ) else 0) * (if b = d then (1 : ℂ) else 0) := by
      have h := congrFun (congrFun hkron (a, b)) (c, d)
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite] using h
    have h00 : W.1 0 0 * star (W.1 0 0) = 1 := by
      simpa using hentry 0 0 0 0
    have hnorm_c : ‖W.1 0 0‖ = 1 := by
      have hsq : ‖W.1 0 0‖ ^ 2 = 1 := by
        rw [← complex_mul_star_re, h00, Complex.one_re]
      nlinarith [norm_nonneg (W.1 0 0)]
    have hW_eq : W.1 = (W.1 0 0) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      ext a c
      by_cases hac : a = c
      · subst hac
        have ha0 : W.1 a a * star (W.1 0 0) = 1 := by
          simpa using hentry a 0 a 0
        have hstar_ne : star (W.1 0 0) ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at h00
          exact zero_ne_one h00
        have hdiag : W.1 a a = W.1 0 0 :=
          mul_right_cancel₀ hstar_ne (ha0.trans h00.symm)
        simp [hdiag]
      · have hoff : W.1 a c * star (W.1 a c) = 0 := by
          simpa [hac] using hentry a a c c
        have hsq : ‖W.1 a c‖ ^ 2 = 0 := by
          rw [← complex_mul_star_re, hoff, Complex.zero_re]
        have hzero : W.1 a c = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        simp [hac, hzero]
    refine (upToGlobalPhase_iff_exists_norm_one U₁ U₂).mpr ⟨W.1 0 0, hnorm_c, ?_⟩
    have hU1 : U₁ = U₂ * W := by simp [W]
    conv_lhs => rw [hU1, Submonoid.coe_mul, hW_eq, Matrix.mul_smul, Matrix.mul_one]
  · intro hphase
    obtain ⟨c, hcnorm, hc⟩ := (upToGlobalPhase_iff_exists_norm_one U₁ U₂).mp hphase
    have hsq : unitaryDist U₁ U₂ ^ 2 = 0 := by
      rw [unitaryDist_sq_eq_one_sub, hc, Matrix.smul_mul]
      have hU2 : U₂.1 * U₂.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U₂.2
      rw [hU2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul, norm_mul, hcnorm, one_mul, Nat.cast_pow, Nat.cast_ofNat,
        Complex.norm_pow, Complex.norm_ofNat]
      field_simp
      ring
    exact sq_eq_zero_iff.mp hsq

theorem unitaryDist_congr_left {n : ℕ} {U₁ V₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (h : UpToGlobalPhase U₁ V₁) : unitaryDist U₁ U₂ = unitaryDist V₁ U₂ := by
  have h0 : unitaryDist U₁ V₁ = 0 := (unitaryDist_eq_zero_iff_upToGlobalPhase U₁ V₁).mpr h
  have h0' : unitaryDist V₁ U₁ = 0 := by rw [unitaryDist_comm]; exact h0
  linarith [unitaryDist_triangle U₁ V₁ U₂, unitaryDist_triangle V₁ U₁ U₂]

theorem unitaryDist_congr_right {n : ℕ} {U₁ U₂ V₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (h : UpToGlobalPhase U₂ V₂) : unitaryDist U₁ U₂ = unitaryDist U₁ V₂ := by
  rw [unitaryDist_comm U₁ U₂, unitaryDist_congr_left h, unitaryDist_comm]

/-! ### Conjugation stability and Lemma 7 (`lemma:UPU`, Section IV, lines 642–664) -/

/-- Conjugation stability under `U ↦ U P U†`: `D(U, V) ≤ ε → D(U P U†, V P V†) ≤ 2 ε`. -/
theorem unitaryDist_conj_le {n : ℕ} {U V P : Matrix.unitaryGroup (Fin n → Bool) ℂ} {ε : ℝ}
    (hUV : unitaryDist U V ≤ ε) :
    unitaryDist (U * P * U⁻¹) (V * P * V⁻¹) ≤ 2 * ε := by
  set W := U * V⁻¹
  set Q := V * P * V⁻¹
  have hWQ : W * Q * W⁻¹ = U * P * U⁻¹ := by
    simp only [W, Q]
    group
  have hW1 : unitaryDist W 1 = unitaryDist U V := by
    calc unitaryDist W 1 = unitaryDist (U * V⁻¹) (V * V⁻¹) := by rw [mul_inv_cancel]
      _ = unitaryDist U V := unitaryDist_mul_right U V V⁻¹
  calc unitaryDist (U * P * U⁻¹) (V * P * V⁻¹)
      = unitaryDist (W * Q * W⁻¹) Q := by rw [hWQ]
    _ ≤ unitaryDist (W * Q * W⁻¹) (Q * W⁻¹) + unitaryDist (Q * W⁻¹) Q :=
        unitaryDist_triangle _ _ _
    _ = unitaryDist (W * Q) Q + unitaryDist (Q * W⁻¹) (Q * 1) := by
        rw [unitaryDist_mul_right, mul_one]
    _ = unitaryDist (W * Q) (1 * Q) + unitaryDist W⁻¹ 1 := by
        rw [one_mul, unitaryDist_mul_left]
    _ = unitaryDist W 1 + unitaryDist W 1 := by
        rw [unitaryDist_mul_right, ← inv_one (G := Matrix.unitaryGroup (Fin n → Bool) ℂ),
          unitaryDist_inv, inv_one]
    _ = 2 * unitaryDist U V := by rw [hW1]; ring
    _ ≤ 2 * ε := by linarith

/-- General unitary version of Lemma 7: for any `n`-qubit unitary `Q`,
`D(U, V) ≤ ε → D(U Q Uᵀ, V Q Vᵀ) ≤ 2 ε`. -/
theorem unitaryDist_mul_transpose_le {n : ℕ} {U V Q : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    {ε : ℝ} (hUV : unitaryDist U V ≤ ε) :
    unitaryDist (U * Q * unitaryTranspose U) (V * Q * unitaryTranspose V) ≤ 2 * ε := by
  set W := U * V⁻¹
  set R := V * Q * unitaryTranspose V
  have hT1 : unitaryTranspose (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) = 1 := by
    apply Subtype.ext
    simp
  have hWQ : W * R * unitaryTranspose W = U * Q * unitaryTranspose U := by
    have hTV : unitaryTranspose V * unitaryTranspose V⁻¹ = 1 := by
      rw [← unitaryTranspose_mul, inv_mul_cancel, hT1]
    simp only [W, R, unitaryTranspose_mul]
    calc U * V⁻¹ * (V * Q * unitaryTranspose V) * (unitaryTranspose V⁻¹ * unitaryTranspose U)
        = (U * (V⁻¹ * V) * Q) * ((unitaryTranspose V * unitaryTranspose V⁻¹) *
            unitaryTranspose U) := by group
      _ = U * Q * unitaryTranspose U := by rw [inv_mul_cancel, hTV, mul_one, one_mul]
  have hW1 : unitaryDist W 1 = unitaryDist U V := by
    calc unitaryDist W 1 = unitaryDist (U * V⁻¹) (V * V⁻¹) := by rw [mul_inv_cancel]
      _ = unitaryDist U V := unitaryDist_mul_right U V V⁻¹
  calc unitaryDist (U * Q * unitaryTranspose U) (V * Q * unitaryTranspose V)
      = unitaryDist (W * R * unitaryTranspose W) R := by rw [hWQ]
    _ ≤ unitaryDist (W * R * unitaryTranspose W) (R * unitaryTranspose W) +
          unitaryDist (R * unitaryTranspose W) R := unitaryDist_triangle _ _ _
    _ = unitaryDist (W * R) R + unitaryDist (R * unitaryTranspose W) (R * 1) := by
        rw [unitaryDist_mul_right, mul_one]
    _ = unitaryDist (W * R) (1 * R) + unitaryDist (unitaryTranspose W) 1 := by
        rw [one_mul, unitaryDist_mul_left]
    _ = unitaryDist W 1 + unitaryDist W 1 := by
        have hT : unitaryDist (unitaryTranspose W) 1 = unitaryDist W 1 := by
          simpa only [hT1] using unitaryDist_transpose W 1
        rw [unitaryDist_mul_right, hT]
    _ = 2 * unitaryDist U V := by rw [hW1]; ring
    _ ≤ 2 * ε := by linarith

/-- **Lemma 7 (`lemma:UPU`, Section IV, lines 642–664)**:
If `D(U, V) ≤ ε`, then for all `P ∈ 𝒫_n`, `D(U P Uᵀ, V P Vᵀ) ≤ 2 ε`. -/
theorem unitaryDist_conj_transpose_le {n : ℕ} {U V : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    {ε : ℝ} (hUV : unitaryDist U V ≤ ε) (P : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (_hP : P ∈ pauliGroup n) :
    unitaryDist (U * P * unitaryTranspose U) (V * P * unitaryTranspose V) ≤ 2 * ε :=
  unitaryDist_mul_transpose_le hUV

/-! ### Lemma 5 (`lemma:LowUniqueness`, Section IV, lines 584–587) -/

/-- If `W ∈ U(2^n)` conjugates every Pauli operator to a scalar multiple of itself, then `W` is
itself a Pauli operator up to global phase. -/
private theorem exists_pauli_upToGlobalPhase_of_conj_self {n : ℕ}
    (W : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hW : ∀ P ∈ pauliGroup n, UpToGlobalPhase (W * P * W⁻¹) P) :
    ∃ a b : Fin n → Bool, UpToGlobalPhase W (pauliOpUnitary a b) := by
  have hsign : ∀ (P : Matrix.unitaryGroup (Fin n → Bool) ℂ),
      P ∈ pauliGroup n → P.1 * P.1 = 1 →
      ∃ s : Bool, (W * P * W⁻¹).1 = (signVal s : ℂ) • P.1 := by
    intro P hP hP2
    obtain ⟨c, _, hc⟩ := (upToGlobalPhase_iff_exists_norm_one _ _).mp (hW P hP)
    have hsq : c ^ 2 = 1 := by
      have h1 : ((W * P * W⁻¹) * (W * P * W⁻¹)).1 = 1 := by
        have hgrp : (W * P * W⁻¹) * (W * P * W⁻¹) = W * (P * P) * W⁻¹ := by group
        have hP2' : P * P = 1 := Subtype.ext hP2
        rw [hgrp, hP2', mul_one, mul_inv_cancel, Submonoid.coe_one]
      have h2 : ((W * P * W⁻¹) * (W * P * W⁻¹)).1 =
          c ^ 2 • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        rw [Submonoid.coe_mul, hc, Matrix.smul_mul, Matrix.mul_smul, hP2, smul_smul, sq]
      have h3 := congrFun (congrFun (h2.symm.trans h1) 0) 0
      simpa using h3
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact ⟨false, by simpa [signVal] using hc⟩
    · exact ⟨true, by simpa [signVal] using hc⟩
  have hZ_ex (j : Fin n) : ∃ s : Bool,
      (W * pauliZSingleUnitary j * W⁻¹).1 = (signVal s : ℂ) • pauliZSingle j := by
    have hP2 : (pauliZSingleUnitary j).1 * (pauliZSingleUnitary j).1 = 1 := by
      rw [coe_pauliZSingleUnitary, pauliZSingle_eq_pauliOp, pauliOp_mul_self]
    obtain ⟨s, hs⟩ := hsign (pauliZSingleUnitary j) (pauliZSingleUnitary_mem_pauliGroup j) hP2
    exact ⟨s, by simpa only [coe_pauliZSingleUnitary] using hs⟩
  have hX_ex (j : Fin n) : ∃ s : Bool,
      (W * pauliXSingleUnitary j * W⁻¹).1 = (signVal s : ℂ) • pauliXSingle j := by
    have hP2 : (pauliXSingleUnitary j).1 * (pauliXSingleUnitary j).1 = 1 := by
      rw [coe_pauliXSingleUnitary, pauliXSingle_eq_pauliOp, pauliOp_mul_self]
    obtain ⟨s, hs⟩ := hsign (pauliXSingleUnitary j) (pauliXSingleUnitary_mem_pauliGroup j) hP2
    exact ⟨s, by simpa only [coe_pauliXSingleUnitary] using hs⟩
  choose b hb using hZ_ex
  choose a ha using hX_ex
  refine ⟨a, b, ?_⟩
  set M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliOp a b * W.1
  have hW_inv : (W⁻¹).1 * W.1 = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have hMZ (j : Fin n) : M * pauliZSingle j = pauliZSingle j * M := by
    have hWj : W.1 * pauliZSingle j = (signVal (b j) : ℂ) • (pauliZSingle j * W.1) := by
      have h := congrArg (· * W.1) (hb j)
      simp only [Submonoid.coe_mul, coe_pauliZSingleUnitary, Matrix.mul_assoc, hW_inv,
        Matrix.mul_one, Matrix.smul_mul] at h
      exact h
    have hPZ : pauliOp a b * pauliZSingle j =
        (signVal (b j) : ℂ) • (pauliZSingle j * pauliOp a b) := by
      have hc := pauliOp_commute_sign a b (Pi.single j true) 0
      have hdot : a ⬝ᵥ (0 : Fin n → Bool) + b ⬝ᵥ Pi.single j true = b j := by
        rw [dotProduct_zero, zero_add, dotProduct,
          Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
        simp only [Pi.single_eq_same]
        cases b j <;> decide
      rw [hdot, ← pauliZSingle_eq_pauliOp] at hc
      exact hc
    calc M * pauliZSingle j
        = pauliOp a b * (W.1 * pauliZSingle j) := by simp [M, Matrix.mul_assoc]
      _ = (signVal (b j) : ℂ) • ((pauliOp a b * pauliZSingle j) * W.1) := by
          rw [hWj, Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((signVal (b j) : ℂ) * (signVal (b j) : ℂ)) • (pauliZSingle j * M) := by
          rw [hPZ, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = pauliZSingle j * M := by
          have hsq : (signVal (b j) : ℂ) * (signVal (b j) : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self (b j)
          rw [hsq, one_smul]
  have hMX (j : Fin n) : M * pauliXSingle j = pauliXSingle j * M := by
    have hWj : W.1 * pauliXSingle j = (signVal (a j) : ℂ) • (pauliXSingle j * W.1) := by
      have h := congrArg (· * W.1) (ha j)
      simp only [Submonoid.coe_mul, coe_pauliXSingleUnitary, Matrix.mul_assoc, hW_inv,
        Matrix.mul_one, Matrix.smul_mul] at h
      exact h
    have hPX : pauliOp a b * pauliXSingle j =
        (signVal (a j) : ℂ) • (pauliXSingle j * pauliOp a b) := by
      have hc := pauliOp_commute_sign a b 0 (Pi.single j true)
      have hdot : a ⬝ᵥ Pi.single j true + b ⬝ᵥ (0 : Fin n → Bool) = a j := by
        rw [dotProduct_zero, add_zero, dotProduct,
          Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
        simp only [Pi.single_eq_same]
        cases a j <;> decide
      rw [hdot, ← pauliXSingle_eq_pauliOp] at hc
      exact hc
    calc M * pauliXSingle j
        = pauliOp a b * (W.1 * pauliXSingle j) := by simp [M, Matrix.mul_assoc]
      _ = (signVal (a j) : ℂ) • ((pauliOp a b * pauliXSingle j) * W.1) := by
          rw [hWj, Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((signVal (a j) : ℂ) * (signVal (a j) : ℂ)) • (pauliXSingle j * M) := by
          rw [hPX, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = pauliXSingle j * M := by
          have hsq : (signVal (a j) : ℂ) * (signVal (a j) : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self (a j)
          rw [hsq, one_smul]
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_pauliZX hMZ hMX
  have hW_eq : W.1 = c • pauliOp a b := by
    have hmul := congrArg (pauliOp a b * ·) hc
    simp only [M, ← Matrix.mul_assoc, pauliOp_mul_self, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at hmul
    exact hmul
  have hcnorm : ‖c‖ = 1 := by
    have hU : W.1 * W.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.2
    rw [hW_eq, Matrix.conjTranspose_smul, pauliOp_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      pauliOp_mul_self, smul_smul] at hU
    have h00 := congrArg Complex.re (congrFun (congrFun hU 0) 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      complex_mul_star_re, Complex.one_re] at h00
    nlinarith [norm_nonneg c]
  exact (upToGlobalPhase_iff_exists_norm_one _ _).mpr
    ⟨c, hcnorm, by simpa only [coe_pauliOpUnitary] using hW_eq⟩

/-- Core uniqueness induction for Lemma 5 (`lemma:LowUniqueness`):
if `C, C' ∈ 𝒞_n^{(k)}` with `k ≥ 1`, `D(U, C) < ε^{(k)}`, and `D(U, C') ≤ ε^{(k)}`, then
`UpToGlobalPhase C C'`. -/
theorem upToGlobalPhase_of_unitaryDist_le_epsLevel {n : ℕ} :
    ∀ {k : ℕ}, 1 ≤ k →
      ∀ {U C C' : Matrix.unitaryGroup (Fin n → Bool) ℂ},
        C ∈ cliffordHierarchy n k → C' ∈ cliffordHierarchy n k →
        unitaryDist U C < epsLevel k → unitaryDist U C' ≤ epsLevel k →
        UpToGlobalPhase C C' := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero =>
    intro U C C' hC hC' hUC hUC'
    rw [cliffordHierarchy_one] at hC hC'
    obtain ⟨k₁, a₁, b₁, hC_eq⟩ := (mem_pauliGroup_iff C).mp hC
    obtain ⟨k₂, a₂, b₂, hC'_eq⟩ := (mem_pauliGroup_iff C').mp hC'
    have hphase1 : UpToGlobalPhase C (pauliOpUnitary a₁ b₁) :=
      (upToGlobalPhase_iff_exists_norm_one _ _).mpr
        ⟨Complex.I ^ (k₁ : ℕ), by rw [norm_pow, Complex.norm_I, one_pow],
          by simpa only [coe_pauliOpUnitary] using hC_eq⟩
    have hphase2 : UpToGlobalPhase C' (pauliOpUnitary a₂ b₂) :=
      (upToGlobalPhase_iff_exists_norm_one _ _).mpr
        ⟨Complex.I ^ (k₂ : ℕ), by rw [norm_pow, Complex.norm_I, one_pow],
          by simpa only [coe_pauliOpUnitary] using hC'_eq⟩
    by_contra hne
    have hab_ne : (a₁, b₁) ≠ (a₂, b₂) := by
      intro hab
      rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      exact hne (upToGlobalPhase_trans hphase1 (upToGlobalPhase_symm hphase2))
    have hparseval := sum_norm_trace_unitary_mul_pauliOp_sq U
    have hterm (a b : Fin n → Bool) :
        ‖(U.1 * pauliOp a b).trace‖ ^ 2 =
          ((2 ^ n : ℝ) ^ 2) * (1 - unitaryDist U (pauliOpUnitary a b) ^ 2) := by
      rw [unitaryDist_sq_eq_one_sub, coe_pauliOpUnitary, pauliOp_conjTranspose]
      have hd : (2 ^ n : ℝ) ≠ 0 := by positivity
      field_simp [hd]
      ring
    have hsum_pair :
        ‖(U.1 * pauliOp a₁ b₁).trace‖ ^ 2 +
          ‖(U.1 * pauliOp a₂ b₂).trace‖ ^ 2 ≤
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          ‖(U.1 * pauliOp p.1 p.2).trace‖ ^ 2 := by
      have hsub : ({(a₁, b₁), (a₂, b₂)} : Finset ((Fin n → Bool) × (Fin n → Bool))) ⊆
          Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p : (Fin n → Bool) × (Fin n → Bool) ↦ ‖(U.1 * pauliOp p.1 p.2).trace‖ ^ 2)
        hsub (fun _ _ _ ↦ sq_nonneg _)
      simpa [Finset.sum_pair hab_ne] using hle
    have hsum_eq :
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          ‖(U.1 * pauliOp p.1 p.2).trace‖ ^ 2 = (2 ^ n : ℝ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact hparseval
    rw [hsum_eq, hterm a₁ b₁, hterm a₂ b₂] at hsum_pair
    have hdist1 : unitaryDist U (pauliOpUnitary a₁ b₁) < epsLevel 1 := by
      rwa [← unitaryDist_congr_right hphase1]
    have hdist2 : unitaryDist U (pauliOpUnitary a₂ b₂) ≤ epsLevel 1 := by
      rwa [← unitaryDist_congr_right hphase2]
    have hsq1 : unitaryDist U (pauliOpUnitary a₁ b₁) ^ 2 < 1 / 2 := by
      rw [← epsLevel_one_sq]
      nlinarith [unitaryDist_nonneg U (pauliOpUnitary a₁ b₁), epsLevel_pos 1]
    have hsq2 : unitaryDist U (pauliOpUnitary a₂ b₂) ^ 2 ≤ 1 / 2 := by
      rw [← epsLevel_one_sq]
      nlinarith [unitaryDist_nonneg U (pauliOpUnitary a₂ b₂), epsLevel_pos 1]
    have hd2_pos : 0 < (2 ^ n : ℝ) ^ 2 := by positivity
    nlinarith
  | succ m ih =>
    intro U C C' hC hC' hUC hUC'
    have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hconj_eq : ∀ P ∈ pauliGroup n, UpToGlobalPhase (C * P * C⁻¹) (C' * P * C'⁻¹) := by
      intro P hP
      have hCP : C * P * C⁻¹ ∈ cliffordHierarchy n (m + 1) :=
        (mem_cliffordHierarchy_succ_iff hk C).mp hC P hP
      have hC'P : C' * P * C'⁻¹ ∈ cliffordHierarchy n (m + 1) :=
        (mem_cliffordHierarchy_succ_iff hk C').mp hC' P hP
      have h1 : unitaryDist (U * P * U⁻¹) (C * P * C⁻¹) < epsLevel (m + 1) := by
        have hle := unitaryDist_conj_le (P := P) (le_refl (unitaryDist U C))
        rw [epsLevel_succ] at hUC
        linarith
      have h2 : unitaryDist (U * P * U⁻¹) (C' * P * C'⁻¹) ≤ epsLevel (m + 1) := by
        have hle := unitaryDist_conj_le (P := P) hUC'
        rw [epsLevel_succ] at hle
        linarith
      exact ih hCP hC'P h1 h2
    set W := C'⁻¹ * C
    have hW_conj : ∀ P ∈ pauliGroup n, UpToGlobalPhase (W * P * W⁻¹) P := by
      intro P hP
      obtain ⟨c, hcnorm, hc⟩ := (upToGlobalPhase_iff_exists_norm_one _ _).mp (hconj_eq P hP)
      refine (upToGlobalPhase_iff_exists_norm_one _ _).mpr ⟨c, hcnorm, ?_⟩
      have hgrp : W * P * W⁻¹ = C'⁻¹ * (C * P * C⁻¹) * C' := by
        simp only [W]
        group
      rw [hgrp, Submonoid.coe_mul, Submonoid.coe_mul, hc, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hsimp : C'⁻¹ * (C' * P * C'⁻¹) * C' = P := by group
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hsimp
    obtain ⟨a, b, hWab⟩ := exists_pauli_upToGlobalPhase_of_conj_self W hW_conj
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hP1 : pauliOpUnitary (0 : Fin n → Bool) 0 = 1 := by
        apply Subtype.ext
        simp
      rw [hP1] at hWab
      obtain ⟨c, hcnorm, hc⟩ := (upToGlobalPhase_iff_exists_norm_one W 1).mp hWab
      refine (upToGlobalPhase_iff_exists_norm_one C C').mpr ⟨c, hcnorm, ?_⟩
      have hCeq : C = C' * W := by simp [W]
      rw [hCeq, Submonoid.coe_mul, hc, Submonoid.coe_one, Matrix.mul_smul, Matrix.mul_one]
    · exfalso
      have hdist_W1 : unitaryDist W 1 = 1 := by
        rw [unitaryDist_congr_left hWab]
        have hsq : unitaryDist (pauliOpUnitary a b) 1 ^ 2 = 1 := by
          rw [unitaryDist_sq_eq_one_sub, coe_pauliOpUnitary, Submonoid.coe_one,
            Matrix.conjTranspose_one, Matrix.mul_one, trace_pauliOp, ite_eq_right hab, norm_zero,
            zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
        nlinarith [unitaryDist_nonneg (pauliOpUnitary a b) 1]
      have hdist_CC' : unitaryDist C C' = 1 := by
        calc unitaryDist C C'
            = unitaryDist (C'⁻¹ * C) (C'⁻¹ * C') := (unitaryDist_mul_left C'⁻¹ C C').symm
          _ = unitaryDist W 1 := by rw [inv_mul_cancel]
          _ = 1 := hdist_W1
      have htri : unitaryDist C C' ≤ unitaryDist U C + unitaryDist U C' := by
        rw [unitaryDist_comm U C]
        exact unitaryDist_triangle C U C'
      have heps_lt : epsLevel (m + 1) < 1 := by
        rw [epsLevel_eq]
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (m + 1) := by
                exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le m))
        have hsqrt : Real.sqrt 2 < 2 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        rw [div_lt_one (by positivity)]
        linarith
      rw [epsLevel_succ] at hUC hUC'
      linarith

/-- **Lemma 5 (`lemma:LowUniqueness`, Section IV, lines 584–587)**:
Let `U ∈ U(2^n)` and `C ∈ 𝒞_n^{(k)}` (`k ≥ 1`) satisfy `D(U, C) < ε^{(k)} = √2 / 2^k`.
Then `C` is the unique closest element of `𝒞_n^{(k)}` to `U` up to global phase:
for every `C' ∈ 𝒞_n^{(k)}`, `D(U, C) ≤ D(U, C')`, with strict inequality `D(U, C) < D(U, C')`
whenever `¬ UpToGlobalPhase C' C`. -/
theorem unique_closest_cliffordHierarchy {n k : ℕ} (hk : 1 ≤ k)
    (U C : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hC : C ∈ cliffordHierarchy n k) (hUC : unitaryDist U C < epsLevel k) :
    (∀ C' ∈ cliffordHierarchy n k, unitaryDist U C ≤ unitaryDist U C') ∧
    (∀ C' ∈ cliffordHierarchy n k, ¬ UpToGlobalPhase C' C →
      unitaryDist U C < unitaryDist U C') := by
  have hstrict : ∀ C' ∈ cliffordHierarchy n k, ¬ UpToGlobalPhase C' C →
      unitaryDist U C < unitaryDist U C' := by
    intro C' hC' hne
    by_contra hle
    push Not at hle
    have hUC' : unitaryDist U C' ≤ epsLevel k := le_trans hle hUC.le
    have hphase := upToGlobalPhase_of_unitaryDist_le_epsLevel hk hC hC' hUC hUC'
    exact hne (upToGlobalPhase_symm hphase)
  refine ⟨fun C' hC' ↦ ?_, hstrict⟩
  by_cases hphase : UpToGlobalPhase C' C
  · rw [unitaryDist_congr_right hphase]
  · exact (hstrict C' hC' hphase).le

end Papers.arxiv_2505_08069

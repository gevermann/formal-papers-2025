module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleanor Jones and Yuji Nakatsukasa, "SubApSnap: Solving parameter-dependent linear systems with a
snapshot and subsampling", arXiv:2510.04825v1 (submitted 2025-10-06, announced 2025-10-07),
https://arxiv.org/abs/2510.04825v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
public import Papers.arxiv_2510_04825.Defs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Benchmark Model Reduction and Kernel Ridge Regression Systems

Formalization of the Model Order Reduction (MOR) transfer-function systems (Section 6.2) and Kernel
Ridge Regression (KRR) models (Section 6.3) of Jones and Nakatsukasa (`arXiv:2510.04825`,
published `2025-10-06`):

1. **Transfer functions and internal-delay MOR system (Section 6.2, `eq:transfer_func` &
   `\label{sec:largedelayMOR}`, `main.tex:1136–1273`)**:
   transfer function `H(p) = cᵀ (p E - A)⁻¹ b`, precomputed readout `cᵀ X c_hat` with forward
   residual-error estimate, and the delay pencil `M(p) = p I - A₀ - e^{τ p} A₁` (`τ > 0`,
   `κ > 2`): operator norm bound `‖T‖₂ ≤ 2` for `delayShiftMatrix`, uniform coercivity
   `2(κ - 2)/τ * ‖v‖² ≤ Re ⟪M(i ω) v, v⟫`, invertibility on the imaginary axis `i ℝ`, uniform
   resolvent norm bound `‖M(i ω)⁻¹‖₂ ≤ τ / (2(κ - 2))`, Lipschitz continuity on `i ℝ`, and
   instantiation at the benchmark parameters `τ = 0.1, κ = 2.1, n = 10^7`.
2. **Kernel ridge regression (Section 6.3, `eq:KRReqn`–`eq:K`, `main.tex:1279–1345`)**:
   RBF kernel matrix `K(σ)_{ij} = exp(-‖t_i - t_j‖² / (2 σ²))` and regularized system
   `K(σ) + λ I`: strict positive definiteness and invertibility for all `λ > 0`
   (`krrMatrix`), `1`-Lipschitz continuity in `λ`, and row-subset kernel assembly
   `S (K(σ) + λ I)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_04825`:

- `transferFunc`, `transferFunc_sub_precomp_norm_le`, `delayShiftMatrix`, `delayA1`, `delayA0`,
  `delayPencil`, `isSymm_delayShiftMatrix`, `l2_opNorm_delayShiftMatrix_le_two`,
  `delayPencil_re_inner_lower`, `isUnit_delayPencil_of_re_eq_zero`,
  `l2_opNorm_inv_delayPencil_le`, `delayPencil_lipschitz_on_imag`, `delayPencil_benchmark_1e7`.
- `krrKernelMatrix`, `krrMatrix`, `posDef_krrMatrix`, `isUnit_krrMatrix`,
  `l2_opNorm_sub_krrMatrix_lam_le`, `rowSelectionMatrix_mul_krrMatrix`.

## Source correspondence

- `main.tex` (`arXiv:2510.04825`, published `2025-10-06`):
  - Section 6.2 & eq. `\label{eq:transfer_func}` (lines 1136–1154): `transferFunc`,
    `transferFunc_sub_precomp_norm_le`.
  - Section 6.2.2 (`\label{sec:largedelayMOR}`, lines 1228–1236): `delayShiftMatrix`, `delayA1`,
    `delayA0`, `delayPencil`, `isUnit_delayPencil_of_re_eq_zero`, `l2_opNorm_inv_delayPencil_le`,
    `delayPencil_lipschitz_on_imag`, `delayPencil_benchmark_1e7`.
  - Section 6.3, eqs. `\label{eq:KRReqn}`–`\label{eq:K}` (lines 1279–1345): `krrKernelMatrix`,
    `krrMatrix`, `posDef_krrMatrix`, `l2_opNorm_sub_krrMatrix_lam_le`,
    `rowSelectionMatrix_mul_krrMatrix`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_04825

/-! ### 1. Transfer Functions and Internal-Delay MOR System (Section 6.2) -/

section DelayMOR

/-- Transfer function `H(p) = cᵀ (p E - A)⁻¹ b`. -/
noncomputable def transferFunc {n : Type*} [Fintype n] [DecidableEq n]
    (A E : Matrix n n ℂ) (b c : n → ℂ) (p : ℂ) : ℂ :=
  dotProduct c ((p • E - A)⁻¹ *ᵥ b)

/-- Definitional unfolding of `transferFunc`. -/
theorem transferFunc_def {n : Type*} [Fintype n] [DecidableEq n]
    (A E : Matrix n n ℂ) (b c : n → ℂ) (p : ℂ) :
    transferFunc A E b c p = dotProduct c ((p • E - A)⁻¹ *ᵥ b) := by rfl

/-- Precomputed transfer-function readout error bound:
`|H(p) - (cᵀ X) ⬝ᵥ c_hat| ≤ ‖c‖₂ * ‖(p E - A)⁻¹‖₂ * ‖(p E - A) (X c_hat) - b‖₂`
whenever `IsUnit (p E - A)`. -/
theorem transferFunc_sub_precomp_norm_le {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] (A E : Matrix n n ℂ) (X : Matrix n r ℂ)
    (b c : n → ℂ) (p : ℂ) (hunit : IsUnit (p • E - A)) (cHat : EuclideanSpace ℂ r) :
    ‖transferFunc A E b c p - dotProduct (Xᵀ *ᵥ c) cHat.ofLp‖ ≤
      ‖WithLp.toLp 2 c‖ * ‖(p • E - A)⁻¹‖ *
        ‖(p • E - A).toEuclideanLin (X.toEuclideanLin cHat) - WithLp.toLp 2 b‖ := by
  let M : Matrix n n ℂ := p • E - A
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hcx : dotProduct (Xᵀ *ᵥ c) cHat.ofLp = dotProduct c (X *ᵥ cHat.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hres : M⁻¹ *ᵥ b - X *ᵥ cHat.ofLp = -(M⁻¹ *ᵥ (M *ᵥ (X *ᵥ cHat.ofLp) - b)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
      Matrix.one_mulVec, neg_sub]
  rw [transferFunc_def, hcx, ← dotProduct_sub, hres, dotProduct_neg]
  let cVec : EuclideanSpace ℂ n := WithLp.toLp 2 c
  let rVec : EuclideanSpace ℂ n := M.toEuclideanLin (X.toEuclideanLin cHat) - WithLp.toLp 2 b
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 (star c)
  have hinner : dotProduct c (M⁻¹ *ᵥ (M *ᵥ (X *ᵥ cHat.ofLp) - b)) =
      ⟪w, M⁻¹.toEuclideanLin rVec⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp [w, rVec, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, mul_comm]
  rw [norm_neg, hinner]
  have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ n) _ _ _ w (M⁻¹.toEuclideanLin rVec)
  have hc_norm : ‖w‖ = ‖cVec‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [w, cVec, EuclideanSpace.norm_sq_eq]
  have hr_norm : ‖M⁻¹.toEuclideanLin rVec‖ ≤ ‖M⁻¹‖ * ‖rVec‖ := M⁻¹.l2_opNorm_mulVec rVec
  calc ‖⟪w, M⁻¹.toEuclideanLin rVec⟫_ℂ‖
      ≤ ‖w‖ * ‖M⁻¹.toEuclideanLin rVec‖ := hcs
    _ ≤ ‖cVec‖ * (‖M⁻¹‖ * ‖rVec‖) := by
        rw [hc_norm]; exact mul_le_mul_of_nonneg_left hr_norm (norm_nonneg _)
    _ = ‖cVec‖ * ‖M⁻¹‖ * ‖rVec‖ := by ring

/-- Tridiagonal stencil matrix `T` of the internal-delay MOR system, with `T_{ij} = 1` if
`|i - j| = 1` or `i = j ∈ {0, n - 1}`, and `0` otherwise. -/
def delayShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨ (i = j ∧ (i.1 = 0 ∨ i.1 + 1 = n)) then 1 else 0

/-- Definitional unfolding of `delayShiftMatrix`. -/
theorem delayShiftMatrix_def (n : ℕ) :
    delayShiftMatrix n = Matrix.of fun i j ↦
      if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨ (i = j ∧ (i.1 = 0 ∨ i.1 + 1 = n)) then 1 else 0 := by
  rfl

/-- Entry formula for `delayShiftMatrix`. -/
@[simp, grind =]
theorem delayShiftMatrix_apply (n : ℕ) (i j : Fin n) :
    delayShiftMatrix n i j =
      if (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨ (i = j ∧ (i.1 = 0 ∨ i.1 + 1 = n)) then 1 else 0 := by
  rfl

/-- Matrix `A₁ = (1 / τ) • (T - κ I)` of the delay MOR system. -/
noncomputable def delayA1 (n : ℕ) (τ κ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / τ) • (delayShiftMatrix n - κ • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `delayA1`. -/
theorem delayA1_def (n : ℕ) (τ κ : ℝ) :
    delayA1 n τ κ = (1 / τ) • (delayShiftMatrix n - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Matrix `A₀ = 3 A₁` of the delay MOR system. -/
noncomputable def delayA0 (n : ℕ) (τ κ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  3 • delayA1 n τ κ

/-- Definitional unfolding of `delayA0`. -/
theorem delayA0_def (n : ℕ) (τ κ : ℝ) : delayA0 n τ κ = 3 • delayA1 n τ κ := by rfl

/-- Complex parameter-dependent matrix `M(p) = p I - A₀ - e^{τ p} A₁` of the delay MOR
system. -/
noncomputable def delayPencil (n : ℕ) (τ κ : ℝ) (p : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  p • (1 : Matrix (Fin n) (Fin n) ℂ) -
    (delayA0 n τ κ).map Complex.ofReal -
    Complex.exp (τ * p) • (delayA1 n τ κ).map Complex.ofReal

/-- Definitional unfolding of `delayPencil`. -/
theorem delayPencil_def (n : ℕ) (τ κ : ℝ) (p : ℂ) :
    delayPencil n τ κ p = p • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (delayA0 n τ κ).map Complex.ofReal -
      Complex.exp (τ * p) • (delayA1 n τ κ).map Complex.ofReal := by rfl

/-- `delayShiftMatrix n` is real symmetric. -/
theorem isSymm_delayShiftMatrix (n : ℕ) : (delayShiftMatrix n).IsSymm := by
  have hiff (i j : Fin n) :
      ((j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∨ (j = i ∧ (j.1 = 0 ∨ j.1 + 1 = n))) ↔
        ((i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨ (i = j ∧ (i.1 = 0 ∨ i.1 + 1 = n))) := by
    refine ⟨?_, ?_⟩ <;> rintro ((h | h) | ⟨rfl, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨rfl, h⟩
  ext i j
  simp only [Matrix.transpose_apply, delayShiftMatrix_apply, hiff]

/-- Spectral norm bound `‖(delayShiftMatrix n).map Complex.ofReal‖₂ ≤ 2`. -/
theorem l2_opNorm_delayShiftMatrix_le_two (n : ℕ) :
    ‖(delayShiftMatrix n).map Complex.ofReal‖ ≤ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
  change ‖((delayShiftMatrix n).map Complex.ofReal).toEuclideanLin v‖ ≤ 2 * ‖v‖
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn0' : n = 0 := Nat.lt_one_iff.mp hn0
    subst hn0'
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]
  · have h1 : (delayShiftMatrix 1).map Complex.ofReal = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [delayShiftMatrix]
    rw [h1]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    linarith [norm_nonneg v]
  · let σ₁ : Fin n → Fin n := fun i ↦ if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else i
    let σ₂ : Fin n → Fin n := fun i ↦ if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i
    have hrow : ∀ i : Fin n,
        ((delayShiftMatrix n).map Complex.ofReal *ᵥ v.ofLp) i = v.ofLp (σ₁ i) + v.ofLp (σ₂ i) := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      have hterm (j : Fin n) :
          (delayShiftMatrix n).map Complex.ofReal i j * v.ofLp j =
            (if j = σ₁ i then v.ofLp (σ₁ i) else 0) +
              (if j = σ₂ i then v.ofLp (σ₂ i) else 0) := by
        have hne : σ₁ i ≠ σ₂ i := by
          intro h
          have hv := congrArg Fin.val h
          by_cases h1 : i.1 + 1 < n <;> by_cases h2 : 0 < i.1
          · simp only [σ₁, σ₂, h1, h2, ↓reduceDIte] at hv; omega
          · simp only [σ₁, σ₂, h1, h2, ↓reduceDIte] at hv; omega
          · simp only [σ₁, σ₂, h1, h2, ↓reduceDIte] at hv; omega
          · simp only [σ₁, σ₂, h1, h2, ↓reduceDIte] at hv; omega
        by_cases hj1 : j = σ₁ i
        · subst hj1
          have hmem : (i.1 + 1 = (σ₁ i).1 ∨ (σ₁ i).1 + 1 = i.1) ∨
              (i = σ₁ i ∧ (i.1 = 0 ∨ i.1 + 1 = n)) := by
            dsimp [σ₁]
            split_ifs with hlt
            · left; left; rfl
            · right; refine ⟨rfl, Or.inr (by omega)⟩
          simp [delayShiftMatrix, hmem, hne]
        · by_cases hj2 : j = σ₂ i
          · subst hj2
            have hmem : (i.1 + 1 = (σ₂ i).1 ∨ (σ₂ i).1 + 1 = i.1) ∨
                (i = σ₂ i ∧ (i.1 = 0 ∨ i.1 + 1 = n)) := by
              dsimp [σ₂]
              split_ifs with hgt
              · left; right; dsimp; omega
              · right; refine ⟨rfl, Or.inl (by omega)⟩
            simp [delayShiftMatrix, hmem, hj1]
          · have hnot : ¬ ((i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨
                (i = j ∧ (i.1 = 0 ∨ i.1 + 1 = n))) := by
              rintro ((h | h) | ⟨rfl, h | h⟩)
              · apply hj1; dsimp [σ₁]; split_ifs with hlt
                · exact Fin.ext h.symm
                · exfalso; exact hlt (h ▸ j.isLt)
              · apply hj2; dsimp [σ₂]; split_ifs with hgt
                · exact Fin.ext (by dsimp; omega)
                · exfalso; omega
              · apply hj2; dsimp [σ₂]; split_ifs with hgt
                · exfalso; omega
                · rfl
              · apply hj1; dsimp [σ₁]; split_ifs with hlt
                · exfalso; omega
                · rfl
            simp [delayShiftMatrix, hnot, hj1, hj2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let f : Fin (m + 1) → ℝ := fun k ↦ ‖v.ofLp k‖ ^ 2
    have hsum1 : ∑ i : Fin (m + 1), f (σ₁ i) = (∑ i, f i) - f 0 + f (Fin.last m) := by
      rw [Fin.sum_univ_castSucc (fun i ↦ f (σ₁ i)), Fin.sum_univ_succ f]
      have hcast (j : Fin m) : σ₁ j.castSucc = j.succ := by
        dsimp [σ₁]; split_ifs with hlt
        · rfl
        · exfalso; exact hlt (Nat.succ_lt_succ j.isLt)
      have hlast : σ₁ (Fin.last m) = Fin.last m := by
        dsimp [σ₁]; split_ifs with hlt
        · exfalso; simp at hlt
        · rfl
      simp_rw [hcast, hlast]
      ring
    have hsum2 : ∑ i : Fin (m + 1), f (σ₂ i) = (∑ i, f i) + f 0 - f (Fin.last m) := by
      rw [Fin.sum_univ_succ (fun i ↦ f (σ₂ i)), Fin.sum_univ_castSucc f]
      have h0 : σ₂ 0 = 0 := by simp [σ₂]
      have hsucc (j : Fin m) : σ₂ j.succ = j.castSucc := by
        simp [σ₂, Fin.ext_iff]
      simp_rw [h0, hsucc]
      ring
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg v))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hpt (i : Fin (m + 1)) :
        ‖((delayShiftMatrix (m + 1)).map Complex.ofReal *ᵥ v.ofLp) i‖ ^ 2 ≤
          2 * (f (σ₁ i) + f (σ₂ i)) := by
      rw [hrow i]
      have hle : ‖v.ofLp (σ₁ i) + v.ofLp (σ₂ i)‖ ≤ ‖v.ofLp (σ₁ i)‖ + ‖v.ofLp (σ₂ i)‖ :=
        norm_add_le _ _
      have hsq : ‖v.ofLp (σ₁ i) + v.ofLp (σ₂ i)‖ ^ 2 ≤
          (‖v.ofLp (σ₁ i)‖ + ‖v.ofLp (σ₂ i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have halg : (‖v.ofLp (σ₁ i)‖ + ‖v.ofLp (σ₂ i)‖) ^ 2 ≤ 2 * (f (σ₁ i) + f (σ₂ i)) := by
        dsimp [f]; nlinarith [sq_nonneg (‖v.ofLp (σ₁ i)‖ - ‖v.ofLp (σ₂ i)‖)]
      exact hsq.trans halg
    calc ∑ i : Fin (m + 1),
          ‖(((delayShiftMatrix (m + 1)).map Complex.ofReal).toEuclideanLin v).ofLp i‖ ^ 2
        = ∑ i : Fin (m + 1),
            ‖((delayShiftMatrix (m + 1)).map Complex.ofReal *ᵥ v.ofLp) i‖ ^ 2 := rfl
      _ ≤ ∑ i : Fin (m + 1), 2 * (f (σ₁ i) + f (σ₂ i)) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * ((∑ i, f (σ₁ i)) + ∑ i, f (σ₂ i)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 ^ 2 * ∑ i : Fin (m + 1), ‖v.ofLp i‖ ^ 2 := by rw [hsum1, hsum2]; dsimp [f]; ring

/-- **Coercivity of the delay pencil on the imaginary axis `i ℝ`**: for any `τ > 0`, `κ > 2`,
purely imaginary `p : ℂ` (`p.re = 0`), and `v : EuclideanSpace ℂ (Fin n)`,
`((2 * (κ - 2)) / τ) * ‖v‖² ≤ Re ⟪M(p) v, v⟫_ℂ`. -/
theorem delayPencil_re_inner_lower (n : ℕ) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 2 < κ) {p : ℂ}
    (hp : p.re = 0) (v : EuclideanSpace ℂ (Fin n)) :
    (2 * (κ - 2) / τ) * ‖v‖ ^ 2 ≤
      RCLike.re ⟪(delayPencil n τ κ p).toEuclideanLin v, v⟫_ℂ := by
  let T : Matrix (Fin n) (Fin n) ℂ := (delayShiftMatrix n).map Complex.ofReal
  have hT_herm : T.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have hsym := (isSymm_delayShiftMatrix n).apply i j
    simp only [T, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal hsym
  have hT_norm : ‖T‖ ≤ 2 := l2_opNorm_delayShiftMatrix_le_two n
  have hT_inner_real :
      ⟪T.toEuclideanLin v, v⟫_ℂ = ((RCLike.re ⟪T.toEuclideanLin v, v⟫_ℂ : ℝ) : ℂ) := by
    have hself : starRingEnd ℂ ⟪T.toEuclideanLin v, v⟫_ℂ = ⟪T.toEuclideanLin v, v⟫_ℂ := by
      rw [inner_conj_symm]
      nth_rw 1 [← hT_herm.eq]
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    exact (Complex.conj_eq_iff_re.mp hself).symm
  have hT_abs : |RCLike.re ⟪T.toEuclideanLin v, v⟫_ℂ| ≤ 2 * ‖v‖ ^ 2 := by
    calc |RCLike.re ⟪T.toEuclideanLin v, v⟫_ℂ|
        = ‖⟪T.toEuclideanLin v, v⟫_ℂ‖ := by
            conv_rhs => rw [hT_inner_real, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖T.toEuclideanLin v‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.l2_opNorm_mulVec v) (norm_nonneg v)
      _ ≤ (2 * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg v))
            (norm_nonneg v)
      _ = 2 * ‖v‖ ^ 2 := by ring
  let t : ℝ := RCLike.re ⟪T.toEuclideanLin v, v⟫_ℂ
  have ht_le : t ≤ 2 * ‖v‖ ^ 2 := (abs_le.mp hT_abs).2
  have hA1_eq : (delayA1 n τ κ).map Complex.ofReal =
      ((1 / τ : ℝ) : ℂ) • (T - (κ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [delayA1, T, hij, -delayShiftMatrix_apply]
  have hA0_eq : (delayA0 n τ κ).map Complex.ofReal =
      (3 : ℂ) • (delayA1 n τ κ).map Complex.ofReal := by
    ext i j
    simp only [delayA0, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul]
    push_cast
    rfl
  have hlin_sub (M N : Matrix (Fin n) (Fin n) ℂ) :
      (M - N).toEuclideanLin v = M.toEuclideanLin v - N.toEuclideanLin v :=
    WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply])
  have hlin_smul (a : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
      (a • M).toEuclideanLin v = a • M.toEuclideanLin v :=
    WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply])
  have hlin_one : (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v = v :=
    WithLp.ofLp_injective 2 (by simp)
  have hA1_inner : ⟪((delayA1 n τ κ).map Complex.ofReal).toEuclideanLin v, v⟫_ℂ =
      (((t - κ * ‖v‖ ^ 2) / τ : ℝ) : ℂ) := by
    rw [hA1_eq, hlin_smul, hlin_sub, hlin_smul, inner_smul_left, inner_sub_left, inner_smul_left,
      hlin_one, inner_self_eq_norm_sq_to_K, hT_inner_real]
    simp only [Complex.conj_ofReal]
    dsimp [t]
    push_cast
    ring
  have hexp_norm : ‖Complex.exp (τ * p)‖ = 1 := by
    have hre : (τ * p).re = 0 := by simp [hp]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hexp_re_le : |(Complex.exp (τ * p)).re| ≤ 1 := by
    calc |(Complex.exp (τ * p)).re| ≤ ‖Complex.exp (τ * p)‖ := Complex.abs_re_le_norm _
      _ = 1 := hexp_norm
  have hexp_re_ge : -1 ≤ (Complex.exp (τ * p)).re := (abs_le.mp hexp_re_le).1
  have hM_re : RCLike.re ⟪(delayPencil n τ κ p).toEuclideanLin v, v⟫_ℂ =
      (3 + (Complex.exp (τ * p)).re) * ((κ * ‖v‖ ^ 2 - t) / τ) := by
    rw [delayPencil, hlin_sub, hlin_sub, hlin_smul, hlin_smul, hA0_eq, hlin_smul,
      hlin_one, inner_sub_left, inner_sub_left,
      inner_smul_left, inner_smul_left, inner_smul_left, hA1_inner, inner_self_eq_norm_sq_to_K]
    change (((starRingEnd ℂ) p * ((‖v‖ : ℂ) ^ 2) -
        (starRingEnd ℂ) (3 : ℂ) * (((t - κ * ‖v‖ ^ 2) / τ : ℝ) : ℂ) -
        (starRingEnd ℂ) (Complex.exp (τ * p)) * (((t - κ * ‖v‖ ^ 2) / τ : ℝ) : ℂ))).re =
      (3 + (Complex.exp (τ * p)).re) * ((κ * ‖v‖ ^ 2 - t) / τ)
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.conj_ofNat, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      sq, Complex.mul_im, hp, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  have hdiff_nn : 0 ≤ (κ * ‖v‖ ^ 2 - t) / τ := by
    have h1 : 2 * ‖v‖ ^ 2 ≤ κ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hκ.le (sq_nonneg _)
    exact div_nonneg (by linarith) hτ.le
  rw [hM_re]
  calc (2 * (κ - 2) / τ) * ‖v‖ ^ 2
      = 2 * ((κ * ‖v‖ ^ 2 - 2 * ‖v‖ ^ 2) / τ) := by ring
    _ ≤ 2 * ((κ * ‖v‖ ^ 2 - t) / τ) := by
        gcongr
    _ ≤ (3 + (Complex.exp (τ * p)).re) * ((κ * ‖v‖ ^ 2 - t) / τ) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hdiff_nn

/-- **Invertibility (`IsUnit`) of the delay pencil on `i ℝ`**: for every `n`, `τ > 0`, `κ > 2`,
and purely imaginary `p : ℂ` (`p.re = 0`), `delayPencil n τ κ p` is nonsingular. -/
theorem isUnit_delayPencil_of_re_eq_zero (n : ℕ) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 2 < κ) {p : ℂ}
    (hp : p.re = 0) : IsUnit (delayPencil n τ κ p) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : (delayPencil n τ κ p).toEuclideanLin (WithLp.toLp 2 (x - y)) = 0 :=
    WithLp.ofLp_injective 2 <| by
      change (delayPencil n τ κ p) *ᵥ (x - y) = 0
      rw [Matrix.mulVec_sub, hxy, sub_self]
  have hcoerc := delayPencil_re_inner_lower n hτ hκ hp (WithLp.toLp 2 (x - y))
  rw [hsub, inner_zero_left, map_zero] at hcoerc
  have hc_pos : 0 < 2 * (κ - 2) / τ := by positivity
  have hsq0 : ‖WithLp.toLp 2 (x - y)‖ ^ 2 = 0 :=
    le_antisymm (le_of_not_gt fun hpos ↦ hcoerc.not_gt (mul_pos hc_pos hpos)) (sq_nonneg _)
  have hnorm0 : ‖WithLp.toLp 2 (x - y)‖ = 0 := sq_eq_zero_iff.mp hsq0
  have hvec0 := congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0)
  exact sub_eq_zero.mp hvec0

/-- **Uniform resolvent norm bound on `i ℝ`**: for `τ > 0`, `κ > 2`, and `p.re = 0`,
`‖(delayPencil n τ κ p)⁻¹‖₂ ≤ τ / (2 * (κ - 2))`. -/
theorem l2_opNorm_inv_delayPencil_le (n : ℕ) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 2 < κ) {p : ℂ}
    (hp : p.re = 0) :
    ‖(delayPencil n τ κ p)⁻¹‖ ≤ τ / (2 * (κ - 2)) := by
  have hdet : IsUnit (delayPencil n τ κ p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_delayPencil_of_re_eq_zero n hτ hκ hp)
  have hc_pos : 0 < 2 * (κ - 2) / τ := by positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
  let x : EuclideanSpace ℂ (Fin n) := (delayPencil n τ κ p)⁻¹.toEuclideanLin b
  change ‖x‖ ≤ τ / (2 * (κ - 2)) * ‖b‖
  have hMx : (delayPencil n τ κ p).toEuclideanLin x = b := WithLp.ofLp_injective 2 <| by
    change (delayPencil n τ κ p) *ᵥ ((delayPencil n τ κ p)⁻¹ *ᵥ b.ofLp) = b.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hcoerc := delayPencil_re_inner_lower n hτ hκ hp x
  rw [hMx] at hcoerc
  have hcs : RCLike.re ⟪b, x⟫_ℂ ≤ ‖b‖ * ‖x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm b x)
  have hprod : (2 * (κ - 2) / τ) * ‖x‖ ≤ ‖b‖ := by
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0, mul_zero]; exact norm_nonneg _
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      nlinarith
  calc ‖x‖ = (τ / (2 * (κ - 2))) * ((2 * (κ - 2) / τ) * ‖x‖) := by
        field_simp [hτ.ne', (show κ - 2 ≠ 0 by linarith)]
    _ ≤ (τ / (2 * (κ - 2))) * ‖b‖ := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Lipschitz continuity of the delay pencil on `i ℝ`**: for `τ ≥ 0` and purely imaginary
`p, q : ℂ` (`p.re = 0, q.re = 0`),
`‖delayPencil n τ κ p - delayPencil n τ κ q‖₂ ≤
  (1 + τ * ‖(delayA1 n τ κ).map Complex.ofReal‖₂) * dist p q`. -/
theorem delayPencil_lipschitz_on_imag (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (κ : ℝ) {p q : ℂ}
    (hp : p.re = 0) (hq : q.re = 0) :
    ‖delayPencil n τ κ p - delayPencil n τ κ q‖ ≤
      (1 + τ * ‖(delayA1 n τ κ).map Complex.ofReal‖) * dist p q := by
  have hdiff : delayPencil n τ κ p - delayPencil n τ κ q =
      (p - q) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (Complex.exp (τ * p) - Complex.exp (τ * q)) • (delayA1 n τ κ).map Complex.ofReal := by
    simp only [delayPencil]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hp_eq : p = Complex.I * (p.im : ℂ) := by
    apply Complex.ext <;> simp [hp]
  have hq_eq : q = Complex.I * (q.im : ℂ) := by
    apply Complex.ext <;> simp [hq]
  have hexp_lip : ‖Complex.exp (τ * p) - Complex.exp (τ * q)‖ ≤ τ * dist p q := by
    have hfac : Complex.exp (τ * p) - Complex.exp (τ * q) =
        Complex.exp (Complex.I * (τ * q.im : ℝ)) *
          (Complex.exp (Complex.I * (τ * (p.im - q.im) : ℝ)) - 1) := by
      have hp' : (τ : ℂ) * p = Complex.I * ((τ * p.im : ℝ) : ℂ) := by
        nth_rw 1 [hp_eq]
        push_cast
        ring
      have hq' : (τ : ℂ) * q = Complex.I * ((τ * q.im : ℝ) : ℂ) := by
        nth_rw 1 [hq_eq]
        push_cast
        ring
      have hsum : Complex.I * ((τ * q.im : ℝ) : ℂ) + Complex.I * ((τ * (p.im - q.im) : ℝ) : ℂ) =
          Complex.I * ((τ * p.im : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hp', hq', mul_sub_one, ← Complex.exp_add, hsum]
    have hdist_im : |p.im - q.im| = dist p q := by
      have hre : (p - q).re = 0 := by simp [hp, hq]
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, hre]
      simp [← sq, Real.sqrt_sq_eq_abs]
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    calc 2 * |Real.sin (τ * (p.im - q.im) / 2)|
        ≤ 2 * |τ * (p.im - q.im) / 2| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) zero_le_two
      _ = |τ * (p.im - q.im)| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
      _ = τ * |p.im - q.im| := by rw [abs_mul, abs_of_nonneg hτ]
      _ = τ * dist p q := by rw [hdist_im]
  rw [hdiff]
  calc ‖(p - q) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (Complex.exp (τ * p) - Complex.exp (τ * q)) • (delayA1 n τ κ).map Complex.ofReal‖
      ≤ ‖(p - q) • (1 : Matrix (Fin n) (Fin n) ℂ)‖ +
        ‖(Complex.exp (τ * p) - Complex.exp (τ * q)) • (delayA1 n τ κ).map Complex.ofReal‖ :=
          norm_sub_le _ _
    _ = ‖p - q‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ +
        ‖Complex.exp (τ * p) - Complex.exp (τ * q)‖ * ‖(delayA1 n τ κ).map Complex.ofReal‖ := by
          rw [norm_smul, norm_smul]
    _ ≤ dist p q * 1 + (τ * dist p q) * ‖(delayA1 n τ κ).map Complex.ofReal‖ := by
          gcongr
          · rw [Complex.dist_eq]
          · exact Matrix.l2_opNorm_one_le
    _ = (1 + τ * ‖(delayA1 n τ κ).map Complex.ofReal‖) * dist p q := by ring

/-- Benchmark `n = 10^7, τ = 0.1, κ = 2.1` delay-system instantiation, giving `IsUnit` and
uniform resolvent bound `‖M(iω)⁻¹‖₂ ≤ 1/2`. -/
theorem delayPencil_benchmark_1e7 {ω : ℝ} :
    IsUnit (delayPencil 10000000 (1 / 10) (21 / 10) (ω * Complex.I)) ∧
      ‖(delayPencil 10000000 (1 / 10) (21 / 10) (ω * Complex.I))⁻¹‖ ≤ (1 / 2 : ℝ) := by
  have hp : (ω * Complex.I).re = 0 := by simp
  refine ⟨isUnit_delayPencil_of_re_eq_zero 10000000 (by norm_num) (by norm_num) hp, ?_⟩
  have hle := l2_opNorm_inv_delayPencil_le 10000000 (τ := 1 / 10) (κ := 21 / 10)
    (by norm_num) (by norm_num) hp
  exact hle.trans (by norm_num)

end DelayMOR

/-! ### 2. Kernel Ridge Regression (Section 6.3) -/

section KernelRidgeRegression

/-- RBF kernel matrix `K(σ)_{ij} = exp(-‖t_i - t_j‖² / (2 σ²))`. -/
noncomputable def krrKernelMatrix {n : Type*} (t : n → ℝ) (σ : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ Real.exp (-((1 / (2 * σ ^ 2)) * ‖t i - t j‖ ^ 2))

/-- Definitional unfolding of `krrKernelMatrix`. -/
theorem krrKernelMatrix_def {n : Type*} (t : n → ℝ) (σ : ℝ) :
    krrKernelMatrix t σ = Matrix.of fun i j ↦ Real.exp (-((1 / (2 * σ ^ 2)) * ‖t i - t j‖ ^ 2)) :=
  by rfl

/-- Regularized Kernel Ridge Regression system matrix `K(σ) + λ I`. -/
noncomputable def krrMatrix {n : Type*} [DecidableEq n] (t : n → ℝ) (σ lam : ℝ) : Matrix n n ℝ :=
  krrKernelMatrix t σ + lam • (1 : Matrix n n ℝ)

/-- Definitional unfolding of `krrMatrix`. -/
theorem krrMatrix_def {n : Type*} [DecidableEq n] (t : n → ℝ) (σ lam : ℝ) :
    krrMatrix t σ lam = krrKernelMatrix t σ + lam • (1 : Matrix n n ℝ) := by rfl

/-- **Strict positive definiteness of KRR matrix `K(σ) + λ I`**: for every training node family
`t : n → ℝ`, length scale `σ : ℝ`, and regularization parameter `lam > 0`, `krrMatrix t σ lam` is
symmetric positive definite. -/
theorem posDef_krrMatrix {n : Type*} [DecidableEq n] (t : n → ℝ) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : (krrMatrix t σ lam).PosDef := by
  rw [krrMatrix_def, krrKernelMatrix_def]
  exact Matrix.posDef_rexp_neg_mul_sq_norm_add_smul_one t (by positivity) hlam

/-- Nonsingularity (`IsUnit`) of `krrMatrix t σ lam` for any finite index type `n` and `lam > 0`. -/
theorem isUnit_krrMatrix {n : Type*} [Fintype n] [DecidableEq n] (t : n → ℝ) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : IsUnit (krrMatrix t σ lam) :=
  (posDef_krrMatrix t σ hlam).isUnit

/-- `1`-Lipschitz dependence of `krrMatrix t σ lam` in the ridge regularization parameter
`lam`. -/
theorem l2_opNorm_sub_krrMatrix_lam_le {n : Type*} [Fintype n] [DecidableEq n] (t : n → ℝ)
    (σ lam₁ lam₂ : ℝ) :
    ‖krrMatrix t σ lam₁ - krrMatrix t σ lam₂‖ ≤ |lam₁ - lam₂| := by
  have hdiff : krrMatrix t σ lam₁ - krrMatrix t σ lam₂ =
      (lam₁ - lam₂) • (1 : Matrix n n ℝ) := by
    simp only [krrMatrix_def]
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hij]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc |lam₁ - lam₂| * ‖(1 : Matrix n n ℝ)‖ ≤ |lam₁ - lam₂| * 1 :=
        mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg _)
    _ = |lam₁ - lam₂| := mul_one _

/-- Row-submatrix KRR assembly: `S * (K(σ) + λ I)` evaluates only the `s` rows `idx i` of the
kernel matrix `K(σ)`. -/
theorem rowSelectionMatrix_mul_krrMatrix {s n : Type*} [Fintype n] [DecidableEq n]
    (idx : s → n) (t : n → ℝ) (σ lam : ℝ) :
    rowSelectionMatrix (𝕜 := ℝ) idx * krrMatrix t σ lam =
      (krrKernelMatrix t σ).submatrix idx id + lam • rowSelectionMatrix (𝕜 := ℝ) idx := by
  rw [krrMatrix_def, Matrix.mul_add, rowSelectionMatrix_mul, Matrix.mul_smul, Matrix.mul_one]

end KernelRidgeRegression

end Papers.arxiv_2510_04825

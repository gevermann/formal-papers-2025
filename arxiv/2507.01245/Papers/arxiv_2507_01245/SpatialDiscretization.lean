module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wisdom Kwame Attipoe, Andreas Kleefeld,
   Emmanuel Asante-Asamani, "A fourth-order exponential time differencing scheme with real and
   distinct poles rational approximation for solving non-linear reaction-diffusion systems",
   arXiv:2507.01245 (v1), https://arxiv.org/abs/2507.01245v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2507_01245.SpatialStencils

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Spatial Discretization for the ETDRK4RDP Reaction-Diffusion Scheme

Formalization of Section 2 and the multi-species diffusion matrix from
Section 1 (`\label{eqn1.1}`–`\label{eqn1.2}`) of Attipoe, Kleefeld, and Asante-Asamani
(`arXiv:2507.01245v1`).

The uniform 1D grid, fourth-order finite-difference stencils, ghost-node derivations, polynomial
exactness, and 1D analytic Taylor truncation bounds are imported from
`Papers.arxiv_2507_01245.SpatialStencils`.

## Main declarations

* 1D & 2D operators: `dirichletDiffMatrix1D`, `dirichletDiffMatrix1D_mulVec`,
  `dotProduct_dirichletDiffMatrix1D_mulVec_pos`, `isUnit_dirichletDiffMatrix1D`,
  `isUnit_one_add_smul_dirichletDiffMatrix1D`, `neumannDiffMatrix1D`,
  `neumannDiffMatrix1D_mulVec`, `neumannDiffMatrix1D_mulVec_const`,
  `not_isUnit_neumannDiffMatrix1D`, `neumannWeightVec`, `neumannWeightMatrix`,
  `neumannWeightMatrix_mul_neumannDiffMatrix1D`,
  `dotProduct_neumannWeight_mul_neumannDiffMatrix1D_nonneg`,
  `isUnit_one_add_smul_neumannDiffMatrix1D`, `laplacian2D`, `commute_laplacian2D_parts`,
  `exp_smul_laplacian2D`, `isUnit_laplacian2D_dirichlet`,
  `isUnit_one_add_smul_laplacian2D_dirichlet`, `isUnit_one_add_smul_laplacian2D_neumann`,
  `laplacian2D_dirichlet_mulVec`, `laplacian2D_neumann_mulVec`,
  `laplacian2D_interior_taylor_bound`, `laplacian2D_interior_taylor_bound_witness`,
  `speciesDiffusionMatrix`, `isUnit_one_add_smul_speciesDiffusionMatrix`,
  `isUnit_one_add_smul_speciesDiffusionMatrix_dirichlet2D`,
  `isUnit_one_add_smul_speciesDiffusionMatrix_neumann2D`.

## Source correspondence & errata

Corresponds to `ETDRK4RDP_Scheme_Paper.tex`
(`arXiv:2507.01245v1`), Section 2 (`\label{eqn1.411}`–`\label{eqn2.2221}`) and Section 1
(`\label{eqn1.1}`–`\label{eqn1.2}`).
Eliminating `w_{m+2} = w_m` yields `fdNeumannRightInnerSecondDeriv`, repairing the printed
`-30 w_m = 16 w_{m=1} - w_{m+2}`. Neumann boundary stencils need `f'(a)=f'''(a)=f^{(5)}(a)=0`
for `O(h^4)` accuracy (`fdNeumannLeftBdySecondDeriv_*_counterexample`).
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_01245

/-! ### 4. 1D Fourth-Order Discrete Diffusion Matrices, Coercivity, and Invertibility -/

private lemma sum_fin_ite_val {N : ℕ} (k : ℕ) (f : Fin N → ℝ) :
    (∑ j : Fin N, if j.1 = k then f j else 0) = if hk : k < N then f ⟨k, hk⟩ else 0 := by
  by_cases hk : k < N
  · have h : ∀ j : Fin N, (if j.1 = k then f j else 0) = if j = ⟨k, hk⟩ then f j else 0 :=
      fun j ↦ by simp only [Fin.ext_iff]
    simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dite_eq_left hk]
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd (h ▸ j.isLt) hk
private lemma sum_pentadiag_row {N : ℕ} (i : Fin N) (a b c : ℝ) (f : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = i.1 then a else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then b
        else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then c else 0) * f j) =
      (if h2 : 2 ≤ i.1 then c * f ⟨i.1 - 2, by omega⟩ else 0) +
      (if h1 : 1 ≤ i.1 then b * f ⟨i.1 - 1, by omega⟩ else 0) + a * f i +
      (if hp1 : i.1 + 1 < N then b * f ⟨i.1 + 1, hp1⟩ else 0) +
      (if hp2 : i.1 + 2 < N then c * f ⟨i.1 + 2, hp2⟩ else 0) := by
  have hsub : ∀ d : ℕ, ∀ w : ℝ, (∑ j : Fin N, if j.1 + d = i.1 then w * f j else 0) =
      if hd : d ≤ i.1 then w * f ⟨i.1 - d, by omega⟩ else 0 := fun d w ↦ by
    by_cases hd : d ≤ i.1
    · have hi : i.1 - d < N := by omega
      have h : ∀ j : Fin N, (if j.1 + d = i.1 then w * f j else 0) =
          if j.1 = i.1 - d then w * f j else 0 := fun j ↦ by split_ifs <;> first | rfl | omega
      simp_rw [h, sum_fin_ite_val, dite_eq_left hi, dite_eq_left hd]
    · rw [dite_eq_right hd]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hd (by omega)
  have hpt : ∀ j : Fin N, (if j.1 = i.1 then a else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then b
        else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then c else 0) * f j =
      (if j.1 + 2 = i.1 then c * f j else 0) + (if j.1 + 1 = i.1 then b * f j else 0) +
      (if j.1 = i.1 then a * f j else 0) + (if j.1 = i.1 + 1 then b * f j else 0) +
      (if j.1 = i.1 + 2 then c * f j else 0) := fun j ↦ by
    split_ifs <;> try omega
    all_goals ring
  simp_rw [hpt, Finset.sum_add_distrib, hsub 2 c, hsub 1 b, sum_fin_ite_val, dite_eq_left i.isLt]
private lemma sum_fin_four {N : ℕ} (k₀ k₁ k₂ k₃ : ℕ) (hk₀ : k₀ < N) (hk₁ : k₁ < N)
    (hk₂ : k₂ < N) (hk₃ : k₃ < N) (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h03 : k₀ ≠ k₃)
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (c₀ c₁ c₂ c₃ : ℝ) (f : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = k₀ then c₀ else if j.1 = k₁ then c₁
        else if j.1 = k₂ then c₂ else if j.1 = k₃ then c₃ else 0) * f j) =
      c₀ * f ⟨k₀, hk₀⟩ + c₁ * f ⟨k₁, hk₁⟩ + c₂ * f ⟨k₂, hk₂⟩ + c₃ * f ⟨k₃, hk₃⟩ := by
  have hpt : ∀ j : Fin N, (if j.1 = k₀ then c₀ else if j.1 = k₁ then c₁
      else if j.1 = k₂ then c₂ else if j.1 = k₃ then c₃ else 0) * f j =
      (if j.1 = k₀ then c₀ * f j else 0) + (if j.1 = k₁ then c₁ * f j else 0) +
      (if j.1 = k₂ then c₂ * f j else 0) + (if j.1 = k₃ then c₃ * f j else 0) := fun j ↦ by
    split_ifs <;> try omega
    all_goals ring
  simp_rw [hpt, Finset.sum_add_distrib, sum_fin_ite_val, dite_eq_left hk₀, dite_eq_left hk₁,
    dite_eq_left hk₂, dite_eq_left hk₃]
private lemma isUnit_of_mulVec_ker_bot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : ∀ v : ι → ℝ, M *ᵥ v = 0 → v = 0) : IsUnit M :=
  Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ sub_eq_zero.mp
    (hM (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
private lemma isUnit_of_weighted_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W M : Matrix ι ι ℝ) (hW : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (W *ᵥ v))
    (hWM : ∀ v : ι → ℝ, 0 ≤ dotProduct v ((W * M) *ᵥ v)) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + c • M) :=
  isUnit_of_mulVec_ker_bot (1 + c • M) fun v hv ↦ by
    by_contra hv0
    have hdot : dotProduct v ((W * (1 + c • M)) *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, dotProduct_zero]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
    linarith [hW v hv0, mul_nonneg hc (hWM v)]
private lemma dotProduct_diagonal_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (Matrix.diagonal w *ᵥ v) := by
  rw [dotProduct]; simp_rw [Matrix.mulVec_diagonal,
    show ∀ i, v i * (w i * v i) = w i * v i ^ 2 from fun _ ↦ by ring]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (sq_pos_iff.mpr hi₀)⟩
private lemma isUnit_one_add_smul_of_dotProduct_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : ∀ {v : ι → ℝ}, v ≠ 0 → 0 < dotProduct v (M *ᵥ v))
    {c : ℝ} (hc : 0 ≤ c) : IsUnit (1 + c • M) :=
  isUnit_of_weighted_coercive 1 M
    (fun _ hv ↦ by
      rw [← Matrix.diagonal_one]; exact dotProduct_diagonal_pos (fun _ ↦ zero_lt_one) hv)
    (fun v ↦ by
      rw [Matrix.one_mul]
      exact if hv : v = 0 then by subst hv; simp else (hM hv).le) hc

/-- Fourth-order 1D discrete Dirichlet diffusion matrix `-B_D` on `m` interior nodes. -/
noncomputable def dirichletDiffMatrix1D (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / (12 * h ^ 2)) • Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 then 20 else if j.1 = 1 then -6 else if j.1 = 2 then -4
      else if j.1 = 3 then 1 else 0
    else if i.1 + 1 = m then if j.1 + 3 = i.1 then 1 else if j.1 + 2 = i.1 then -4
      else if j.1 + 1 = i.1 then -6 else if j.1 = i.1 then 20 else 0
    else if j.1 = i.1 then 30 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -16
      else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then 1 else 0
theorem dirichletDiffMatrix1D_def (m : ℕ) (h : ℝ) : dirichletDiffMatrix1D m h =
    (1 / (12 * h ^ 2)) • Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 0 then 20 else if j.1 = 1 then -6 else if j.1 = 2 then -4
        else if j.1 = 3 then 1 else 0
      else if i.1 + 1 = m then if j.1 + 3 = i.1 then 1 else if j.1 + 2 = i.1 then -4
        else if j.1 + 1 = i.1 then -6 else if j.1 = i.1 then 20 else 0
      else if j.1 = i.1 then 30 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -16
        else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then 1 else 0 := rfl
@[simp, grind =] theorem dirichletDiffMatrix1D_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    dirichletDiffMatrix1D m h i j = (1 / (12 * h ^ 2)) *
      (if i.1 = 0 then if j.1 = 0 then 20 else if j.1 = 1 then -6 else if j.1 = 2 then -4
        else if j.1 = 3 then 1 else 0
      else if i.1 + 1 = m then if j.1 + 3 = i.1 then 1 else if j.1 + 2 = i.1 then -4
        else if j.1 + 1 = i.1 then -6 else if j.1 = i.1 then 20 else 0
      else if j.1 = i.1 then 30 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -16
        else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then 1 else 0) := rfl
private lemma dirichletDiffMatrix1D_mulVec_eval {m : ℕ} (hm : 3 ≤ m) (h : ℝ) (v : Fin m → ℝ)
    (i : Fin m) : (dirichletDiffMatrix1D m h *ᵥ v) i = (1 / (12 * h ^ 2)) *
      (if h0 : i.1 = 0 then 20 * v ⟨0, by omega⟩ - 6 * v ⟨1, by omega⟩ - 4 * v ⟨2, by omega⟩ +
          (if h3 : 3 < m then v ⟨3, h3⟩ else 0)
      else if hm1 : i.1 + 1 = m then (if h3 : 3 ≤ i.1 then v ⟨i.1 - 3, by omega⟩ else 0) -
          4 * v ⟨i.1 - 2, by omega⟩ - 6 * v ⟨i.1 - 1, by omega⟩ + 20 * v i
      else (if h2 : 2 ≤ i.1 then v ⟨i.1 - 2, by omega⟩ else 0) - 16 * v ⟨i.1 - 1, by omega⟩ +
          30 * v i - 16 * v ⟨i.1 + 1, by omega⟩ +
          (if hp2 : i.1 + 2 < m then v ⟨i.1 + 2, hp2⟩ else 0)) := by
  simp only [Matrix.mulVec, dotProduct, dirichletDiffMatrix1D_apply, mul_assoc, ← Finset.mul_sum]
  congr 1; by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte, ↓reduceDIte]; by_cases h3 : 3 < m
    · rw [sum_fin_four 0 1 2 3 (by omega) (by omega) (by omega) h3 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) 20 (-6) (-4) 1 v]; simp [h3]; ring
    · have hm3 : m = 3 := by omega
      subst hm3; simp [Fin.sum_univ_three]; ring
  · by_cases him : i.1 + 1 = m
    · simp only [hi0, him, ↓reduceIte, ↓reduceDIte]; by_cases h3 : 3 ≤ i.1
      · have hrew : ∀ j : Fin m, (if j.1 + 3 = i.1 then (1 : ℝ) else if j.1 + 2 = i.1 then -4
            else if j.1 + 1 = i.1 then -6 else if j.1 = i.1 then 20 else 0) =
            (if j.1 = i.1 - 3 then 1 else if j.1 = i.1 - 2 then -4
            else if j.1 = i.1 - 1 then -6 else if j.1 = i.1 then 20 else 0) := fun j ↦ by
          split_ifs <;> first | rfl | omega
        simp_rw [hrew]; rw [sum_fin_four (i.1 - 3) (i.1 - 2) (i.1 - 1) i.1 (by omega) (by omega)
          (by omega) i.isLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          1 (-4) (-6) 20 v]; simp [h3]; ring
      · have hm3 : m = 3 := by omega
        subst hm3; have hi2 : i = 2 := Fin.ext (by omega)
        subst hi2; simp [Fin.sum_univ_three]; ring
    · simp only [hi0, him, ↓reduceIte, ↓reduceDIte]; rw [sum_pentadiag_row i 30 (-16) 1 v]
      simp [show 1 ≤ i.1 by omega, show i.1 + 1 < m by omega]; split_ifs <;> ring
theorem dirichletDiffMatrix1D_mulVec {m : ℕ} (hm : 3 ≤ m) (h : ℝ) (w : ℤ → ℝ)
    (hw0 : w 0 = 0) (hwm : w ((m : ℤ) + 1) = 0) (v : Fin m → ℝ)
    (hv : ∀ i : Fin m, v i = w ((i.1 : ℤ) + 1)) (i : Fin m) :
    (dirichletDiffMatrix1D m h *ᵥ v) i =
      if i.1 = 0 then -fdDirichletLeftSecondDeriv h w
      else if i.1 + 1 = m then -fdDirichletRightSecondDeriv h w m
      else -fdInteriorSecondDeriv h w ((i.1 : ℤ) + 1) := by
  have hv' : ∀ (r : ℕ) (hr : r < m), v ⟨r, hr⟩ = w ((r : ℤ) + 1) := fun r hr ↦ hv ⟨r, hr⟩
  have hi_lt : i.1 < m := i.isLt; rw [dirichletDiffMatrix1D_mulVec_eval hm h v i]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte, ↓reduceDIte, fdDirichletLeftSecondDeriv_def]
    have h4 : (if h3 : 3 < m then v ⟨3, h3⟩ else 0) = w 4 := by
      split_ifs with h3
      · rw [hv' 3 h3]; norm_num
      · rw [show m = 3 by omega] at hwm; simpa using hwm.symm
    rw [h4, hv' 0 (by omega), hv' 1 (by omega), hv' 2 (by omega), hw0]; norm_num; ring
  · by_cases him : i.1 + 1 = m
    · simp only [hi0, him, ↓reduceIte, ↓reduceDIte, fdDirichletRightSecondDeriv_def]
      have hm3 : (if h3 : 3 ≤ i.1 then v ⟨i.1 - 3, by omega⟩ else 0) = w ((m : ℤ) - 3) := by
        split_ifs with h3
        · rw [hv', show ((i.1 - 3 : ℕ) : ℤ) + 1 = (m : ℤ) - 3 by omega]
        · rw [show (m : ℤ) - 3 = 0 by omega, hw0]
      rw [hm3, hv' (i.1 - 2) (by omega), hv' (i.1 - 1) (by omega), hv i, hwm,
        show ((i.1 - 2 : ℕ) : ℤ) + 1 = (m : ℤ) - 2 by omega,
        show ((i.1 - 1 : ℕ) : ℤ) + 1 = (m : ℤ) - 1 by omega,
        show (i.1 : ℤ) + 1 = (m : ℤ) by omega]; ring
    · simp only [hi0, him, ↓reduceIte, ↓reduceDIte, fdInteriorSecondDeriv_def]
      have hm2 : (if h2 : 2 ≤ i.1 then v ⟨i.1 - 2, by omega⟩ else 0) = w ((i.1 : ℤ) + 1 - 2) := by
        split_ifs with h2
        · rw [hv', show ((i.1 - 2 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 1 - 2 by omega]
        · rw [show (i.1 : ℤ) + 1 - 2 = 0 by omega, hw0]
      have hp2 : (if hp2 : i.1 + 2 < m then v ⟨i.1 + 2, hp2⟩ else 0) = w ((i.1 : ℤ) + 1 + 2) := by
        split_ifs with hp2
        · rw [hv', show ((i.1 + 2 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 1 + 2 by omega]
        · rw [show (i.1 : ℤ) + 1 + 2 = (m : ℤ) + 1 by omega, hwm]
      rw [hm2, hp2, hv' (i.1 - 1) (by omega), hv i, hv' (i.1 + 1) (by omega),
        show ((i.1 - 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 1 - 1 by omega,
        show ((i.1 + 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 1 + 1 by omega]; ring
private lemma neumannLaplacian1D_mulVec_eval {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) (i : Fin N) :
    (Matrix.neumannLaplacian1D N *ᵥ v) i =
      if h0 : i.1 = 0 then v ⟨0, by omega⟩ - v ⟨1, by omega⟩
      else if hN1 : i.1 + 1 = N then v i - v ⟨i.1 - 1, by omega⟩
      else -v ⟨i.1 - 1, by omega⟩ + 2 * v i - v ⟨i.1 + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  have hrow : ∀ j : Fin N, Matrix.neumannLaplacian1D N i j =
      if j.1 = i.1 then (if i.1 = 0 ∨ i.1 + 1 = N then 1 else 2)
      else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -1
      else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then 0 else 0 := fun j ↦ by
    rw [Matrix.neumannLaplacian1D_apply]
    have hN1 : ¬(N ≤ 1) := by omega
    split_ifs <;> first | rfl | omega
  simp_rw [hrow]; rw [sum_pentadiag_row i (if i.1 = 0 ∨ i.1 + 1 = N then 1 else 2) (-1) 0 v]
  simp only [zero_mul, dite_eq_ite, ite_self, add_zero, zero_add]
  by_cases h0 : i.1 = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    simp only [hi0, ↓reduceDIte, show ¬(1 ≤ 0) by decide, show 0 + 1 < N by omega,
      true_or, ↓reduceIte]; ring
  · by_cases hN1 : i.1 + 1 = N
    · simp only [h0, hN1, ↓reduceDIte, show 1 ≤ i.1 by omega, show ¬(N < N) by omega,
        or_true, ↓reduceIte]; ring
    · simp only [h0, hN1, ↓reduceDIte, show 1 ≤ i.1 by omega, show i.1 + 1 < N by omega,
        or_self, ↓reduceIte]; ring
private lemma dirichletDiffMatrix1D_ge_four_decomp {m : ℕ} (hm : 4 ≤ m) {h : ℝ} (hh : h ≠ 0)
    (v : Fin m → ℝ) :
    12 * h ^ 2 * dotProduct v (dirichletDiffMatrix1D m h *ᵥ v) =
      12 * dotProduct v (Matrix.neumannLaplacian1D m *ᵥ v) +
        dotProduct (Matrix.neumannLaplacian1D m *ᵥ v) (Matrix.neumannLaplacian1D m *ᵥ v) +
        (6 * v ⟨0, by omega⟩ ^ 2 + 8 * v ⟨0, by omega⟩ * v ⟨1, by omega⟩ -
          5 * v ⟨0, by omega⟩ * v ⟨2, by omega⟩ + v ⟨0, by omega⟩ * v ⟨3, by omega⟩) +
        (6 * v ⟨m - 1, by omega⟩ ^ 2 + 8 * v ⟨m - 1, by omega⟩ * v ⟨m - 2, by omega⟩ -
          5 * v ⟨m - 1, by omega⟩ * v ⟨m - 3, by omega⟩ +
          v ⟨m - 1, by omega⟩ * v ⟨m - 4, by omega⟩) := by
  let L := Matrix.neumannLaplacian1D m
  let g : ℕ → ℝ := fun k ↦ if hk : k < m then v ⟨k, hk⟩ else 0
  have hg : ∀ (k : ℕ) (hk : k < m), v ⟨k, hk⟩ = g k := fun k hk ↦ by simp [g, hk]
  have hLsq : dotProduct (L *ᵥ v) (L *ᵥ v) = dotProduct v ((L * L) *ᵥ v) := by
    calc (L *ᵥ v) ⬝ᵥ (L *ᵥ v) = (v ᵥ* Lᵀ) ⬝ᵥ (L *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = (v ᵥ* L) ⬝ᵥ (L *ᵥ v) := by rw [(Matrix.isSymm_neumannLaplacian1D m).eq]
      _ = v ⬝ᵥ (L *ᵥ (L *ᵥ v)) := (Matrix.dotProduct_mulVec v L (L *ᵥ v)).symm
      _ = v ⬝ᵥ ((L * L) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
  rw [hLsq]
  have hL' : ∀ (k : ℕ) (hk : k < m), (L *ᵥ v) ⟨k, hk⟩ =
      if k = 0 then g 0 - g 1 else if k + 1 = m then g k - g (k - 1)
      else -g (k - 1) + 2 * g k - g (k + 1) := fun k hk ↦ by
    rw [neumannLaplacian1D_mulVec_eval (by omega : 2 ≤ m) v ⟨k, hk⟩]
    by_cases h0 : k = 0
    · simp [h0, hg]
    · by_cases h1 : k + 1 = m <;> simp [h0, h1, hg]
  have hdiff_row : ∀ i : Fin m,
      12 * h ^ 2 * (dirichletDiffMatrix1D m h *ᵥ v) i - (((12 : ℝ) • L + L * L) *ᵥ v) i =
      if i.1 = 0 then 6 * g 0 + 9 * g 1 - 5 * g 2 + g 3 else if i.1 = 1 then -g 0
      else if i.1 + 1 = m then 6 * g (m - 1) + 9 * g (m - 2) - 5 * g (m - 3) + g (m - 4)
      else if i.1 + 2 = m then -g (m - 1) else 0 := fun i ↦ by
    obtain ⟨iv, hlt⟩ := i
    rw [dirichletDiffMatrix1D_mulVec_eval (by omega : 3 ≤ m) h v ⟨iv, hlt⟩, ← mul_assoc,
      show 12 * h ^ 2 * (1 / (12 * h ^ 2)) = 1 by field_simp [hh], one_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, neumannLaplacian1D_mulVec_eval (by omega : 2 ≤ m) (L *ᵥ v) ⟨iv, hlt⟩]
    by_cases hi0 : iv = 0
    · subst hi0; simp only [↓reduceIte, ↓reduceDIte, show (3 : ℕ) < m by omega, hg,
        hL' 0 (by omega), hL' 1 (by omega), show ¬(1 = 0) by decide, show ¬(1 + 1 = m) by omega]
      ring
    · by_cases hi1 : iv = 1
      · subst hi1; simp only [↓reduceIte, ↓reduceDIte, show ¬(1 = 0) by decide,
          show ¬(1 + 1 = m) by omega, show ¬(2 ≤ 1) by omega, show 1 + 2 < m by omega, hg,
          hL' 0 (by omega), hL' 1 (by omega), hL' 2 (by omega), show ¬(2 = 0) by decide,
          show ¬(2 + 1 = m) by omega]; ring
      · by_cases him1 : iv + 1 = m
        · have hiv : iv = m - 1 := by omega
          subst hiv; simp only [↓reduceIte, ↓reduceDIte, show ¬(m - 1 = 0) by omega,
            show ¬(m - 1 = 1) by omega, show m - 1 + 1 = m by omega, show 3 ≤ m - 1 by omega, hg,
            hL' (m - 1) (by omega), hL' (m - 2) (by omega), show ¬(m - 2 = 0) by omega,
            show ¬(m - 1 = m) by omega, show m - 1 - 1 = m - 2 by omega,
            show m - 1 - 2 = m - 3 by omega, show m - 1 - 3 = m - 4 by omega,
            show m - 2 - 1 = m - 3 by omega, show m - 2 + 1 = m - 1 by omega]; ring
        · by_cases him2 : iv + 2 = m
          · have hiv : iv = m - 2 := by omega
            subst hiv; simp only [↓reduceIte, ↓reduceDIte, show ¬(m - 2 = 0) by omega,
              show ¬(m - 2 = 1) by omega, show ¬(m - 1 = m) by omega,
              show m - 2 + 2 = m by omega, show 2 ≤ m - 2 by omega, show ¬(m < m) by omega, hg,
              hL' (m - 2) (by omega), hL' (m - 3) (by omega), hL' (m - 1) (by omega),
              show ¬(m - 3 = 0) by omega, show ¬(m - 2 = m) by omega,
              show ¬(m - 1 = 0) by omega, show m - 1 + 1 = m by omega,
              show m - 2 - 1 = m - 3 by omega, show m - 2 + 1 = m - 1 by omega,
              show m - 1 - 1 = m - 2 by omega, show m - 2 - 2 = m - 4 by omega,
              show m - 3 - 1 = m - 4 by omega, show m - 3 + 1 = m - 2 by omega]; ring
          · have hi2 : 2 ≤ iv := by omega
            have hp2 : iv + 2 < m := by omega
            simp only [hi0, hi1, him1, him2, ↓reduceIte, ↓reduceDIte, hi2, hp2, hg, hL' iv hlt,
              hL' (iv - 1) (by omega), hL' (iv + 1) (by omega), show ¬(iv - 1 = 0) by omega,
              show ¬(iv + 1 = 0) by omega, show iv - 1 + 1 = iv by omega,
              show iv + 1 - 1 = iv by omega, show iv - 1 - 1 = iv - 2 by omega,
              show iv + 1 + 1 = iv + 2 by omega, show ¬(iv = m) by omega]; ring
  have hsub_eq : 12 * h ^ 2 * dotProduct v (dirichletDiffMatrix1D m h *ᵥ v) -
      (12 * dotProduct v (L *ᵥ v) + dotProduct v ((L * L) *ᵥ v)) =
      ∑ i : Fin m, v i * (12 * h ^ 2 * (dirichletDiffMatrix1D m h *ᵥ v) i -
        (((12 : ℝ) • L + L * L) *ᵥ v) i) := by
    simp only [dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]; simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrew : ∀ i : Fin m, v i * (if i.1 = 0 then 6 * g 0 + 9 * g 1 - 5 * g 2 + g 3
        else if i.1 = 1 then -g 0
        else if i.1 + 1 = m then 6 * g (m - 1) + 9 * g (m - 2) - 5 * g (m - 3) + g (m - 4)
        else if i.1 + 2 = m then -g (m - 1) else 0) =
      (if i.1 = 0 then 6 * g 0 + 9 * g 1 - 5 * g 2 + g 3 else if i.1 = 1 then -g 0
        else if i.1 = m - 1 then 6 * g (m - 1) + 9 * g (m - 2) - 5 * g (m - 3) + g (m - 4)
        else if i.1 = m - 2 then -g (m - 1) else 0) * v i := fun i ↦ by
    split_ifs <;> first | omega | ring
  have hsum : (∑ i : Fin m, v i * (12 * h ^ 2 * (dirichletDiffMatrix1D m h *ᵥ v) i -
      (((12 : ℝ) • L + L * L) *ᵥ v) i)) =
      (6 * g 0 ^ 2 + 8 * g 0 * g 1 - 5 * g 0 * g 2 + g 0 * g 3) +
      (6 * g (m - 1) ^ 2 + 8 * g (m - 1) * g (m - 2) - 5 * g (m - 1) * g (m - 3) +
        g (m - 1) * g (m - 4)) := by
    simp_rw [hdiff_row, hrew]
    rw [sum_fin_four 0 1 (m - 1) (m - 2) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (6 * g 0 + 9 * g 1 - 5 * g 2 + g 3) (-g 0)
      (6 * g (m - 1) + 9 * g (m - 2) - 5 * g (m - 3) + g (m - 4)) (-g (m - 1)) v,
      hg 0 (by omega), hg 1 (by omega), hg (m - 1) (by omega), hg (m - 2) (by omega)]; ring
  rw [← sub_eq_zero]
  have hcomb : 12 * h ^ 2 * dotProduct v (dirichletDiffMatrix1D m h *ᵥ v) -
      (12 * dotProduct v (L *ᵥ v) + dotProduct v ((L * L) *ᵥ v) +
        (6 * g 0 ^ 2 + 8 * g 0 * g 1 - 5 * g 0 * g 2 + g 0 * g 3) +
        (6 * g (m - 1) ^ 2 + 8 * g (m - 1) * g (m - 2) - 5 * g (m - 1) * g (m - 3) +
          g (m - 1) * g (m - 4))) = 0 := by
    calc _ = (12 * h ^ 2 * dotProduct v (dirichletDiffMatrix1D m h *ᵥ v) -
            (12 * dotProduct v (L *ᵥ v) + dotProduct v ((L * L) *ᵥ v))) -
            ((6 * g 0 ^ 2 + 8 * g 0 * g 1 - 5 * g 0 * g 2 + g 0 * g 3) +
              (6 * g (m - 1) ^ 2 + 8 * g (m - 1) * g (m - 2) - 5 * g (m - 1) * g (m - 3) +
                g (m - 1) * g (m - 4))) := by ring
      _ = 0 := by rw [hsub_eq, hsum]; ring
  have hLdef : L = Matrix.neumannLaplacian1D m := rfl
  have hg0 : g 0 = v ⟨0, by omega⟩ := (hg 0 (by omega)).symm
  have hg1 : g 1 = v ⟨1, by omega⟩ := (hg 1 (by omega)).symm
  have hg2 : g 2 = v ⟨2, by omega⟩ := (hg 2 (by omega)).symm
  have hg3 : g 3 = v ⟨3, by omega⟩ := (hg 3 (by omega)).symm
  have hgm1 : g (m - 1) = v ⟨m - 1, by omega⟩ := (hg (m - 1) (by omega)).symm
  have hgm2 : g (m - 2) = v ⟨m - 2, by omega⟩ := (hg (m - 2) (by omega)).symm
  have hgm3 : g (m - 3) = v ⟨m - 3, by omega⟩ := (hg (m - 3) (by omega)).symm
  have hgm4 : g (m - 4) = v ⟨m - 4, by omega⟩ := (hg (m - 4) (by omega)).symm
  rw [hg0, hg1, hg2, hg3, hgm1, hgm2, hgm3, hgm4, hLdef] at hcomb; exact hcomb

/-- **Coercivity of `dirichletDiffMatrix1D`**: for all `m ≥ 3`, `h ≠ 0`, and `v ≠ 0`,
`0 < dotProduct v (dirichletDiffMatrix1D m h *ᵥ v)`. -/
theorem dotProduct_dirichletDiffMatrix1D_mulVec_pos {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < dotProduct v (dirichletDiffMatrix1D m h *ᵥ v) := by
  have h12pos : 0 < 12 * h ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr hh)
  suffices hpos : 0 < 12 * h ^ 2 * dotProduct v (dirichletDiffMatrix1D m h *ᵥ v) from
    pos_of_mul_pos_right hpos h12pos.le
  rcases eq_or_lt_of_le hm with rfl | hm4
  · have hq : 12 * h ^ 2 * dotProduct v (dirichletDiffMatrix1D 3 h *ᵥ v) = 12 * (v 0 - v 2) ^ 2 +
        8 * (v 0 + v 2 - (11 / 8 : ℝ) * v 1) ^ 2 + (119 / 8 : ℝ) * v 1 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, dirichletDiffMatrix1D_mulVec_eval hm h v]
      norm_num [Fin.ext_iff]; field_simp [hh]; ring
    rw [hq]; by_contra hle; push Not at hle
    have hs1 : 0 ≤ (v 0 - v 2) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (v 0 + v 2 - (11 / 8 : ℝ) * v 1) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ v 1 ^ 2 := sq_nonneg _
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv02 : v 0 - v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv0p2 : v 0 + v 2 = 0 := by
      have hsq : (v 0 + v 2 - (11 / 8 : ℝ) * v 1) ^ 2 = 0 := by linarith
      rw [hv1, mul_zero, sub_zero] at hsq; exact sq_eq_zero_iff.mp hsq
    have hv0 : v 0 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  · have hdecomp := dirichletDiffMatrix1D_ge_four_decomp hm4 hh v
    let d : Fin (m - 1) → ℝ := fun k ↦ v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩
    have hL1 : dotProduct v (Matrix.neumannLaplacian1D m *ᵥ v) = ∑ k : Fin (m - 1), d k ^ 2 :=
      Matrix.dotProduct_neumannLaplacian1D_mulVec m v
    have hL2 : d ⟨0, by omega⟩ ^ 2 + d ⟨m - 2, by omega⟩ ^ 2 ≤
        dotProduct (Matrix.neumannLaplacian1D m *ᵥ v) (Matrix.neumannLaplacian1D m *ᵥ v) := by
      have h0 : (Matrix.neumannLaplacian1D m *ᵥ v) ⟨0, by omega⟩ = -d ⟨0, by omega⟩ := by
        rw [neumannLaplacian1D_mulVec_eval (by omega : 2 ≤ m)]; simp [d]
      have hm1 : (Matrix.neumannLaplacian1D m *ᵥ v) ⟨m - 1, by omega⟩ = d ⟨m - 2, by omega⟩ := by
        rw [neumannLaplacian1D_mulVec_eval (by omega : 2 ≤ m)]
        simp [show ¬(m - 1 = 0) by omega, show m - 1 + 1 = m by omega, d,
          show m - 1 - 1 = m - 2 by omega, show m - 2 + 1 = m - 1 by omega]
      have hle : ∑ k ∈ ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)),
            ((Matrix.neumannLaplacian1D m *ᵥ v) k) ^ 2 ≤
          ∑ k : Fin m, ((Matrix.neumannLaplacian1D m *ᵥ v) k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair (by simp [Fin.ext_iff]; omega), h0, hm1, neg_sq] at hle
      simpa only [dotProduct, ← sq] using hle
    have hborrow : 4 * d ⟨1, by omega⟩ ^ 2 + d ⟨2, by omega⟩ ^ 2 +
        4 * d ⟨m - 3, by omega⟩ ^ 2 + d ⟨m - 4, by omega⟩ ^ 2 ≤
        10 * ∑ k : Fin (m - 1), d k ^ 2 := by
      have hs : ∀ j : Fin (m - 1), d j ^ 2 ≤ ∑ k : Fin (m - 1), d k ^ 2 := fun j ↦
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      linarith [hs ⟨1, by omega⟩, hs ⟨2, by omega⟩, hs ⟨m - 3, by omega⟩, hs ⟨m - 4, by omega⟩]
    have hleft_sos : (19 / 4 : ℝ) * v ⟨0, by omega⟩ ^ 2 +
          (d ⟨0, by omega⟩ + 2 * v ⟨0, by omega⟩) ^ 2 +
          (2 * d ⟨1, by omega⟩ - v ⟨0, by omega⟩) ^ 2 +
          (d ⟨2, by omega⟩ + v ⟨0, by omega⟩ / 2) ^ 2 =
        d ⟨0, by omega⟩ ^ 2 + 4 * d ⟨1, by omega⟩ ^ 2 + d ⟨2, by omega⟩ ^ 2 +
          (6 * v ⟨0, by omega⟩ ^ 2 + 8 * v ⟨0, by omega⟩ * v ⟨1, by omega⟩ -
            5 * v ⟨0, by omega⟩ * v ⟨2, by omega⟩ + v ⟨0, by omega⟩ * v ⟨3, by omega⟩) := by
      simp only [d]; ring
    have hright_sos : (19 / 4 : ℝ) * v ⟨m - 1, by omega⟩ ^ 2 +
          (d ⟨m - 2, by omega⟩ - 2 * v ⟨m - 1, by omega⟩) ^ 2 +
          (2 * d ⟨m - 3, by omega⟩ + v ⟨m - 1, by omega⟩) ^ 2 +
          (d ⟨m - 4, by omega⟩ - v ⟨m - 1, by omega⟩ / 2) ^ 2 =
        d ⟨m - 2, by omega⟩ ^ 2 + 4 * d ⟨m - 3, by omega⟩ ^ 2 + d ⟨m - 4, by omega⟩ ^ 2 +
          (6 * v ⟨m - 1, by omega⟩ ^ 2 + 8 * v ⟨m - 1, by omega⟩ * v ⟨m - 2, by omega⟩ -
            5 * v ⟨m - 1, by omega⟩ * v ⟨m - 3, by omega⟩ +
            v ⟨m - 1, by omega⟩ * v ⟨m - 4, by omega⟩) := by
      simp only [d, show m - 2 + 1 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega,
        show m - 4 + 1 = m - 3 by omega]; ring
    have hlower : 2 * ∑ k : Fin (m - 1), d k ^ 2 + (19 / 4 : ℝ) * v ⟨0, by omega⟩ ^ 2 ≤
        12 * h ^ 2 * dotProduct v (dirichletDiffMatrix1D m h *ᵥ v) := by
      linarith [sq_nonneg (d ⟨0, by omega⟩ + 2 * v ⟨0, by omega⟩),
        sq_nonneg (2 * d ⟨1, by omega⟩ - v ⟨0, by omega⟩),
        sq_nonneg (d ⟨2, by omega⟩ + v ⟨0, by omega⟩ / 2),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 4) (sq_nonneg (v ⟨m - 1, by omega⟩)),
        sq_nonneg (d ⟨m - 2, by omega⟩ - 2 * v ⟨m - 1, by omega⟩),
        sq_nonneg (2 * d ⟨m - 3, by omega⟩ + v ⟨m - 1, by omega⟩),
        sq_nonneg (d ⟨m - 4, by omega⟩ - v ⟨m - 1, by omega⟩ / 2)]
    by_contra hle; push Not at hle
    have hsum_nn : 0 ≤ ∑ k : Fin (m - 1), d k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0nn : 0 ≤ v ⟨0, by omega⟩ ^ 2 := sq_nonneg _
    have hsum0 : ∑ k : Fin (m - 1), d k ^ 2 = 0 := by linarith
    have hv0sq : v ⟨0, by omega⟩ ^ 2 = 0 := by linarith
    have hv0 : v ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp hv0sq
    have hd0 : ∀ k : Fin (m - 1), v ⟨k.1 + 1, by omega⟩ = v ⟨k.1, by omega⟩ := fun k ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)))
    have hall : ∀ r : ℕ, (hr : r < m) → v ⟨r, hr⟩ = 0 := fun r ↦ by
      induction r with
      | zero => intro _; exact hv0
      | succ r ih => intro hr; exact (hd0 ⟨r, by omega⟩).trans (ih (by omega))
    exact hv (funext fun ⟨r, hr⟩ ↦ hall r hr)
theorem isUnit_dirichletDiffMatrix1D {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (dirichletDiffMatrix1D m h) :=
  isUnit_of_mulVec_ker_bot (dirichletDiffMatrix1D m h) fun v hv ↦ by
    by_contra hv0
    have hpos := dotProduct_dirichletDiffMatrix1D_mulVec_pos hm hh hv0
    rw [hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
theorem isUnit_one_add_smul_dirichletDiffMatrix1D {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) : IsUnit (1 + c • dirichletDiffMatrix1D m h) :=
  isUnit_one_add_smul_of_dotProduct_pos _ (dotProduct_dirichletDiffMatrix1D_mulVec_pos hm hh) hc

/-- Fourth-order 1D discrete homogeneous Neumann diffusion matrix `-B_N` on `m + 2` nodes. -/
noncomputable def neumannDiffMatrix1D (m : ℕ) (h : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  (1 / (12 * h ^ 2)) • Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 then 30 else if j.1 = 1 then -32 else if j.1 = 2 then 2 else 0
    else if i.1 = m + 1 then
      if j.1 + 2 = i.1 then 2 else if j.1 + 1 = i.1 then -32 else if j.1 = i.1 then 30 else 0
    else if i.1 = 1 then if j.1 = 0 then -16 else if j.1 = 1 then 31 else if j.1 = 2 then -16
      else if j.1 = 3 then 1 else 0
    else if i.1 = m then if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -16
      else if j.1 = i.1 then 31 else if j.1 = i.1 + 1 then -16 else 0
    else if j.1 = i.1 then 30 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -16
      else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then 1 else 0
theorem neumannDiffMatrix1D_def (m : ℕ) (h : ℝ) : neumannDiffMatrix1D m h =
    (1 / (12 * h ^ 2)) • Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 0 then 30 else if j.1 = 1 then -32 else if j.1 = 2 then 2 else 0
      else if i.1 = m + 1 then
        if j.1 + 2 = i.1 then 2 else if j.1 + 1 = i.1 then -32 else if j.1 = i.1 then 30 else 0
      else if i.1 = 1 then if j.1 = 0 then -16 else if j.1 = 1 then 31 else if j.1 = 2 then -16
        else if j.1 = 3 then 1 else 0
      else if i.1 = m then if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -16
        else if j.1 = i.1 then 31 else if j.1 = i.1 + 1 then -16 else 0
      else if j.1 = i.1 then 30 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -16
        else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then 1 else 0 := rfl
@[simp, grind =] theorem neumannDiffMatrix1D_apply (m : ℕ) (h : ℝ) (i j : Fin (m + 2)) :
    neumannDiffMatrix1D m h i j = (1 / (12 * h ^ 2)) *
      (if i.1 = 0 then if j.1 = 0 then 30 else if j.1 = 1 then -32 else if j.1 = 2 then 2 else 0
      else if i.1 = m + 1 then
        if j.1 + 2 = i.1 then 2 else if j.1 + 1 = i.1 then -32 else if j.1 = i.1 then 30 else 0
      else if i.1 = 1 then if j.1 = 0 then -16 else if j.1 = 1 then 31 else if j.1 = 2 then -16
        else if j.1 = 3 then 1 else 0
      else if i.1 = m then if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -16
        else if j.1 = i.1 then 31 else if j.1 = i.1 + 1 then -16 else 0
      else if j.1 = i.1 then 30 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -16
        else if j.1 + 2 = i.1 ∨ i.1 + 2 = j.1 then 1 else 0) := rfl
theorem neumannDiffMatrix1D_mulVec {m : ℕ} (hm : 3 ≤ m) (h : ℝ) (w : ℤ → ℝ)
    (v : Fin (m + 2) → ℝ) (hv : ∀ i : Fin (m + 2), v i = w (i.1 : ℤ)) (i : Fin (m + 2)) :
    (neumannDiffMatrix1D m h *ᵥ v) i =
      if i.1 = 0 then -fdNeumannLeftBdySecondDeriv h w
      else if i.1 = 1 then -fdNeumannLeftInnerSecondDeriv h w
      else if i.1 = m then -fdNeumannRightInnerSecondDeriv h w m
      else if i.1 = m + 1 then -fdNeumannRightBdySecondDeriv h w m
      else -fdInteriorSecondDeriv h w (i.1 : ℤ) := by
  have hv' : ∀ (r : ℕ) (hr : r < m + 2), v ⟨r, hr⟩ = w (r : ℤ) := fun r hr ↦ hv ⟨r, hr⟩
  have hi_lt : i.1 < m + 2 := i.isLt
  simp only [Matrix.mulVec, dotProduct, neumannDiffMatrix1D_apply, mul_assoc, ← Finset.mul_sum]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte, fdNeumannLeftBdySecondDeriv_def]
    have hrew : ∀ j : Fin (m + 2),
        (if j.1 = 0 then (30 : ℝ) else if j.1 = 1 then -32 else if j.1 = 2 then 2 else 0) =
        (if j.1 = 0 then 30 else if j.1 = 1 then -32 else if j.1 = 2 then 2
        else if j.1 = 3 then 0 else 0) := fun j ↦ by split_ifs <;> rfl
    simp_rw [hrew]; rw [sum_fin_four 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) 30 (-32) 2 0 v,
      hv' 0 (by omega), hv' 1 (by omega), hv' 2 (by omega)]; norm_num; ring
  · by_cases hi1 : i.1 = 1
    · simp only [hi1, ↓reduceIte, show ¬(1 = 0) by decide, show ¬(1 = m + 1) by omega,
        fdNeumannLeftInnerSecondDeriv_def]
      rw [sum_fin_four 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (-16) 31 (-16) 1 v,
        hv' 0 (by omega), hv' 1 (by omega), hv' 2 (by omega), hv' 3 (by omega)]; norm_num; ring
    · by_cases him : i.1 = m
      · simp only [him, ↓reduceIte, show ¬(m = 0) by omega, show ¬(m = 1) by omega,
          show ¬(m = m + 1) by omega, fdNeumannRightInnerSecondDeriv_def]
        have hrew : ∀ j : Fin (m + 2), (if j.1 + 2 = m then (1 : ℝ) else if j.1 + 1 = m then -16
            else if j.1 = m then 31 else if j.1 = m + 1 then -16 else 0) =
            (if j.1 = m - 2 then 1 else if j.1 = m - 1 then -16 else if j.1 = m then 31
            else if j.1 = m + 1 then -16 else 0) := fun j ↦ by split_ifs <;> first | rfl | omega
        simp_rw [hrew]; rw [sum_fin_four (m - 2) (m - 1) m (m + 1) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          1 (-16) 31 (-16) v, hv' (m - 2) (by omega), hv' (m - 1) (by omega),
          hv' m (by omega), hv' (m + 1) (by omega), show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 by omega,
          show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
          show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]; ring
      · by_cases him1 : i.1 = m + 1
        · simp only [him1, ↓reduceIte, show ¬(m + 1 = 0) by omega, show ¬(m + 1 = 1) by omega,
            show ¬(m + 1 = m) by omega, fdNeumannRightBdySecondDeriv_def]
          have hrew : ∀ j : Fin (m + 2), (if j.1 + 2 = m + 1 then (2 : ℝ)
              else if j.1 + 1 = m + 1 then -32 else if j.1 = m + 1 then 30 else 0) =
              (if j.1 = m - 1 then 2 else if j.1 = m then -32 else if j.1 = m + 1 then 30
              else if j.1 = 0 then 0 else 0) := fun j ↦ by split_ifs <;> first | rfl | omega
          simp_rw [hrew]; rw [sum_fin_four (m - 1) m (m + 1) 0 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            2 (-32) 30 0 v, hv' (m - 1) (by omega), hv' m (by omega), hv' (m + 1) (by omega),
            show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
            show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]; ring
        · simp only [hi0, hi1, him, him1, ↓reduceIte, fdInteriorSecondDeriv_def]
          rw [sum_pentadiag_row i 30 (-16) 1 v]
          simp [show 2 ≤ i.1 by omega, show 1 ≤ i.1 by omega, show i.1 + 1 < m + 2 by omega,
            show i.1 + 2 < m + 2 by omega, hv' (i.1 - 2) (by omega), hv' (i.1 - 1) (by omega),
            hv i, hv' (i.1 + 1) (by omega), hv' (i.1 + 2) (by omega),
            show ((i.1 - 2 : ℕ) : ℤ) = (i.1 : ℤ) - 2 by omega,
            show ((i.1 - 1 : ℕ) : ℤ) = (i.1 : ℤ) - 1 by omega,
            show ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 by omega,
            show ((i.1 + 2 : ℕ) : ℤ) = (i.1 : ℤ) + 2 by omega]; ring
theorem neumannDiffMatrix1D_mulVec_const {m : ℕ} (hm : 3 ≤ m) (h c : ℝ) :
    neumannDiffMatrix1D m h *ᵥ (fun _ ↦ c) = 0 := by
  ext i; rw [neumannDiffMatrix1D_mulVec hm h (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ rfl) i,
    fdNeumannLeftBdySecondDeriv_def, fdNeumannLeftInnerSecondDeriv_def,
    fdNeumannRightInnerSecondDeriv_def, fdNeumannRightBdySecondDeriv_def, fdInteriorSecondDeriv_def]
  simp only [Pi.zero_apply]; split_ifs <;> ring
theorem not_isUnit_neumannDiffMatrix1D {m : ℕ} (hm : 3 ≤ m) (h : ℝ) :
    ¬ IsUnit (neumannDiffMatrix1D m h) := fun hu ↦ by
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
  have h10 : (fun _ : Fin (m + 2) ↦ (1 : ℝ)) = 0 :=
    hinj ((neumannDiffMatrix1D_mulVec_const hm h 1).trans (Matrix.mulVec_zero _).symm)
  exact one_ne_zero (congrFun h10 0)

/-- Trapezoidal quadrature weight vector for `neumannDiffMatrix1D`: `1 / 2` at boundary nodes. -/
noncomputable def neumannWeightVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then 1 / 2 else 1
theorem neumannWeightVec_def (n : ℕ) :
    neumannWeightVec n = fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then 1 / 2 else 1 := rfl
@[simp, grind =] theorem neumannWeightVec_apply (n : ℕ) (i : Fin n) :
    neumannWeightVec n i = if i.1 = 0 ∨ i.1 + 1 = n then 1 / 2 else 1 := rfl
theorem neumannWeightVec_pos (n : ℕ) (i : Fin n) : 0 < neumannWeightVec n i := by
  rw [neumannWeightVec_apply]; split_ifs <;> norm_num
/-- Diagonal weight matrix `W = diagonal (neumannWeightVec n)`. -/
noncomputable def neumannWeightMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (neumannWeightVec n)
theorem neumannWeightMatrix_def (n : ℕ) :
    neumannWeightMatrix n = Matrix.diagonal (neumannWeightVec n) := rfl
@[simp, grind =] theorem neumannWeightMatrix_apply (n : ℕ) (i j : Fin n) :
    neumannWeightMatrix n i j = if i = j then neumannWeightVec n i else 0 := by
  rw [neumannWeightMatrix_def, Matrix.diagonal_apply]

/-- **Exact symmetric factorization of the weighted fourth-order Neumann matrix**:
`W * (12 h²) • B_N = (12 : ℝ) • L_{m+2} + L_{m+2} * W⁻¹ * L_{m+2}`. -/
theorem neumannWeightMatrix_mul_neumannDiffMatrix1D {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0) :
    neumannWeightMatrix (m + 2) * ((12 * h ^ 2) • neumannDiffMatrix1D m h) =
      (12 : ℝ) • Matrix.neumannLaplacian1D (m + 2) +
        Matrix.neumannLaplacian1D (m + 2) *
          Matrix.diagonal (fun i ↦ (neumannWeightVec (m + 2) i)⁻¹) *
          Matrix.neumannLaplacian1D (m + 2) := by
  let L := Matrix.neumannLaplacian1D (m + 2)
  let w := neumannWeightVec (m + 2)
  have hMV : ∀ v : Fin (m + 2) → ℝ,
      (neumannWeightMatrix (m + 2) * ((12 * h ^ 2) • neumannDiffMatrix1D m h)) *ᵥ v =
      ((12 : ℝ) • L + L * Matrix.diagonal (fun k ↦ (w k)⁻¹) * L) *ᵥ v := fun v ↦ by
    let g : ℕ → ℝ := fun k ↦ if hk : k < m + 2 then v ⟨k, hk⟩ else 0
    have hg : ∀ (k : ℕ) (hk : k < m + 2), v ⟨k, hk⟩ = g k := fun k hk ↦ by simp [g, hk]
    let wi : ℤ → ℝ := fun k ↦ if 0 ≤ k then g k.toNat else 0
    have hwi : ∀ i : Fin (m + 2), v i = wi (i.1 : ℤ) := fun i ↦ by
      simp only [wi, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]; exact hg i.1 i.isLt
    have hwi' : ∀ k : ℕ, wi (k : ℤ) = g k := fun k ↦ by simp [wi]
    let z : Fin (m + 2) → ℝ := fun k ↦ (w k)⁻¹ * (L *ᵥ v) k
    have hz_eq : Matrix.diagonal (fun k ↦ (w k)⁻¹) *ᵥ (L *ᵥ v) = z := by
      ext k; simp [z, Matrix.mulVec_diagonal]
    have hLv : ∀ (k : ℕ) (hk : k < m + 2), (L *ᵥ v) ⟨k, hk⟩ =
        if k = 0 then g 0 - g 1 else if k = m + 1 then g (m + 1) - g m
        else -g (k - 1) + 2 * g k - g (k + 1) := fun k hk ↦ by
      rw [show (L *ᵥ v) ⟨k, hk⟩ = (Matrix.neumannLaplacian1D (m + 2) *ᵥ v) ⟨k, hk⟩ from rfl,
        neumannLaplacian1D_mulVec_eval (by omega : 2 ≤ m + 2) v ⟨k, hk⟩]
      by_cases h0 : k = 0
      · simp [h0, hg]
      · by_cases hm1 : k = m + 1 <;> simp [h0, hm1, hg]
    have hLz : ∀ (k : ℕ) (hk : k < m + 2), z ⟨k, hk⟩ =
        if k = 0 then 2 * (g 0 - g 1) else if k = m + 1 then 2 * (g (m + 1) - g m)
        else -g (k - 1) + 2 * g k - g (k + 1) := fun k hk ↦ by
      dsimp [z]; rw [hLv k hk]
      by_cases h0 : k = 0
      · simp [h0, w]
      · by_cases hm1 : k = m + 1 <;> simp [h0, hm1, w]
    ext i; obtain ⟨iv, hlt⟩ := i
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, neumannWeightMatrix_def,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      neumannDiffMatrix1D_mulVec hm h wi v hwi ⟨iv, hlt⟩, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz_eq,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change w ⟨iv, hlt⟩ * ((12 * h ^ 2) * _) = (12 : ℝ) * (L *ᵥ v) ⟨iv, hlt⟩ + (L *ᵥ z) ⟨iv, hlt⟩
    rw [hLv iv hlt, neumannLaplacian1D_mulVec_eval (by omega : 2 ≤ m + 2) z ⟨iv, hlt⟩]
    have hmul : ∀ x : ℝ, (12 * h ^ 2) * -(1 / (12 * h ^ 2) * x) = -x := fun x ↦ by field_simp [hh]
    by_cases hi0 : iv = 0
    · subst hi0; rw [ite_eq_left rfl, fdNeumannLeftBdySecondDeriv_def, hmul]
      simp only [↓reduceIte, ↓reduceDIte, show w ⟨0, by omega⟩ = 1 / 2 by simp [w],
        show wi 0 = g 0 from hwi' 0, show wi 1 = g 1 from hwi' 1, show wi 2 = g 2 from hwi' 2,
        hLz 0 (by omega), hLz 1 (by omega), show ¬(1 = 0) by decide, show ¬(1 = m + 1) by omega]
      norm_num; ring
    · by_cases hi1 : iv = 1
      · subst hi1; rw [ite_eq_right hi0, ite_eq_left rfl, fdNeumannLeftInnerSecondDeriv_def, hmul]
        simp only [↓reduceIte, ↓reduceDIte, show ¬(1 = 0) by decide, show ¬(1 = m + 1) by omega,
          show ¬(1 + 1 = m + 2) by omega, show w ⟨1, by omega⟩ = 1 by simp [w]; omega,
          show wi 0 = g 0 from hwi' 0, show wi 1 = g 1 from hwi' 1, show wi 2 = g 2 from hwi' 2,
          show wi 3 = g 3 from hwi' 3, hLz 0 (by omega), hLz 1 (by omega), hLz 2 (by omega),
          show ¬(2 = 0) by decide, show ¬(2 = m + 1) by omega]; norm_num; ring
      · by_cases him : iv = m
        · rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left him,
            fdNeumannRightInnerSecondDeriv_def, hmul]
          simp only [him, ↓reduceIte, ↓reduceDIte, show ¬(m = 0) by omega,
            show ¬(m = m + 1) by omega, show ¬(m + 1 = m + 2) by omega,
            show w ⟨m, by omega⟩ = 1 by simp [w]; omega, show ((m : ℤ) - 2) = ↑(m - 2) by omega,
            show ((m : ℤ) - 1) = ↑(m - 1) by omega, show ((m : ℤ) + 1) = ↑(m + 1) by omega, hwi',
            hLz (m - 1) (by omega), hLz m (by omega), hLz (m + 1) (by omega),
            show ¬(m - 1 = 0) by omega, show ¬(m - 1 = m + 1) by omega,
            show ¬(m + 1 = 0) by omega, show m - 1 - 1 = m - 2 by omega,
            show m - 1 + 1 = m by omega]; ring
        · by_cases him1 : iv = m + 1
          · rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right him, ite_eq_left him1,
              fdNeumannRightBdySecondDeriv_def, hmul]
            simp only [him1, ↓reduceIte, ↓reduceDIte, show ¬(m + 1 = 0) by omega,
              show w ⟨m + 1, by omega⟩ = 1 / 2 by simp [w],
              show ((m : ℤ) - 1) = ↑(m - 1) by omega, show ((m : ℤ) + 1) = ↑(m + 1) by omega,
              hwi', hLz (m + 1) (by omega), show m + 1 - 1 = m by omega, hLz m (by omega),
              show ¬(m = 0) by omega, show ¬(m = m + 1) by omega]; ring
          · have hi2 : 2 ≤ iv := by omega
            have him_lt : iv < m := by omega
            rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right him, ite_eq_right him1,
              fdInteriorSecondDeriv_def, hmul]
            simp only [hi0, him1, ↓reduceIte, ↓reduceDIte, show ¬(iv + 1 = m + 2) by omega,
              show w ⟨iv, hlt⟩ = 1 by simp [w]; omega, show ((iv : ℤ) - 2) = ↑(iv - 2) by omega,
              show ((iv : ℤ) - 1) = ↑(iv - 1) by omega, show ((iv : ℤ) + 1) = ↑(iv + 1) by omega,
              show ((iv : ℤ) + 2) = ↑(iv + 2) by omega, hwi', hLz iv hlt, hLz (iv - 1) (by omega),
              hLz (iv + 1) (by omega), show ¬(iv - 1 = 0) by omega,
              show ¬(iv - 1 = m + 1) by omega, show ¬(iv + 1 = 0) by omega,
              show ¬(iv + 1 = m + 1) by omega, show iv - 1 - 1 = iv - 2 by omega,
              show iv - 1 + 1 = iv by omega, show iv + 1 - 1 = iv by omega,
              show iv + 1 + 1 = iv + 2 by omega]; ring
  ext i j
  have h := congrFun (hMV (fun k ↦ if k = j then 1 else 0)) i
  simpa only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using h
theorem dotProduct_neumannWeight_mul_neumannDiffMatrix1D_nonneg {m : ℕ} (hm : 3 ≤ m)
    {h : ℝ} (hh : h ≠ 0) (v : Fin (m + 2) → ℝ) :
    0 ≤ dotProduct v ((neumannWeightMatrix (m + 2) * neumannDiffMatrix1D m h) *ᵥ v) := by
  have h12pos : 0 < 12 * h ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr hh)
  suffices hnn : 0 ≤ dotProduct v
      ((neumannWeightMatrix (m + 2) * ((12 * h ^ 2) • neumannDiffMatrix1D m h)) *ᵥ v) by
    rw [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hnn
    exact nonneg_of_mul_nonneg_right hnn h12pos
  rw [neumannWeightMatrix_mul_neumannDiffMatrix1D hm hh, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  let L := Matrix.neumannLaplacian1D (m + 2)
  have h1 : 0 ≤ (12 : ℝ) * dotProduct v (L *ᵥ v) := mul_nonneg (by norm_num)
    ((Matrix.posSemidef_neumannLaplacian1D (m + 2)).dotProduct_mulVec_nonneg v)
  have h2 : 0 ≤ dotProduct v
      ((L * Matrix.diagonal (fun i ↦ (neumannWeightVec (m + 2) i)⁻¹) * L) *ᵥ v) := by
    have hpsd := (Matrix.PosSemidef.diagonal fun i ↦
      inv_nonneg.mpr (neumannWeightVec_pos (m + 2) i).le).conjTranspose_mul_mul_same L
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.isSymm_neumannLaplacian1D (m + 2)).eq] at hpsd
    exact hpsd.dotProduct_mulVec_nonneg v
  exact add_nonneg h1 h2
theorem isUnit_one_add_smul_neumannDiffMatrix1D {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) : IsUnit (1 + c • neumannDiffMatrix1D m h) :=
  isUnit_of_weighted_coercive (neumannWeightMatrix (m + 2)) (neumannDiffMatrix1D m h)
    (fun _ hv ↦ by
      rw [neumannWeightMatrix_def]; exact dotProduct_diagonal_pos (neumannWeightVec_pos _) hv)
    (dotProduct_neumannWeight_mul_neumannDiffMatrix1D_nonneg hm hh) hc

/-! ### 5. 2D Kronecker-Sum System Matrix and Multi-Species Extension -/

/-- Two-dimensional discrete Laplacian `A = B ⊗ I + I ⊗ B` (`Matrix.kroneckerSum B B`). -/
def laplacian2D {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ := Matrix.kroneckerSum B B
theorem laplacian2D_def {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    laplacian2D B = Matrix.kroneckerSum B B := rfl
@[simp, grind =] theorem laplacian2D_apply {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p × Fin p) : laplacian2D B i j =
      (if i.2 = j.2 then B i.1 j.1 else 0) + (if i.1 = j.1 then B i.2 j.2 else 0) :=
  Matrix.kroneckerSum_apply B B i j
theorem commute_laplacian2D_parts {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    Commute (B ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ B) :=
  Matrix.commute_kronecker_one_one_kronecker B B
theorem exp_smul_laplacian2D {p : ℕ} (t : ℝ) (B : Matrix (Fin p) (Fin p) ℝ) :
    NormedSpace.exp (t • laplacian2D B) = NormedSpace.exp (t • B) ⊗ₖ NormedSpace.exp (t • B) := by
  rw [laplacian2D_def, Matrix.exp_smul_kroneckerSum]
private lemma dotProduct_weighted_laplacian2D_mulVec {p : ℕ} (w : Fin p → ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin p × Fin p → ℝ) :
    dotProduct v (((M ⊗ₖ Matrix.diagonal w) + (Matrix.diagonal w ⊗ₖ M)) *ᵥ v) =
      (∑ j : Fin p, w j * dotProduct (fun i ↦ v (i, j)) (M *ᵥ fun i ↦ v (i, j))) +
      (∑ i : Fin p, w i * dotProduct (fun j ↦ v (i, j)) (M *ᵥ fun j ↦ v (i, j))) := by
  have h1 : (M ⊗ₖ Matrix.diagonal w) *ᵥ v =
      fun ij ↦ w ij.2 * (M *ᵥ fun i ↦ v (i, ij.2)) ij.1 := by
    ext ⟨i, j⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (Matrix.diagonal w ⊗ₖ M) *ᵥ v =
      fun ij ↦ w ij.1 * (M *ᵥ fun j ↦ v (ij.1, j)) ij.2 := by
    ext ⟨i, j⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
  simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]; congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private lemma dotProduct_laplacian2D_dirichlet_pos {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {v : Fin m × Fin m → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (laplacian2D (dirichletDiffMatrix1D m h) *ᵥ v) := by
  let B := dirichletDiffMatrix1D m h
  rw [laplacian2D_def, Matrix.kroneckerSum_def, ← Matrix.diagonal_one,
    dotProduct_weighted_laplacian2D_mulVec]; simp only [one_mul]
  have h1_nn : ∀ j : Fin m, 0 ≤ dotProduct (fun i ↦ v (i, j)) (B *ᵥ fun i ↦ v (i, j)) := fun j ↦ by
    by_cases hj : (fun i ↦ v (i, j)) = 0
    · simp [hj]
    · exact (dotProduct_dirichletDiffMatrix1D_mulVec_pos hm hh hj).le
  have h2_nn : ∀ i : Fin m, 0 ≤ dotProduct (fun j ↦ v (i, j)) (B *ᵥ fun j ↦ v (i, j)) := fun i ↦ by
    by_cases hi : (fun j ↦ v (i, j)) = 0
    · simp [hi]
    · exact (dotProduct_dirichletDiffMatrix1D_mulVec_pos hm hh hi).le
  obtain ⟨ij₀, hij₀⟩ := Function.ne_iff.mp hv
  exact add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun j _ ↦ h1_nn j) ⟨ij₀.2, Finset.mem_univ _,
      dotProduct_dirichletDiffMatrix1D_mulVec_pos hm hh (fun h0 ↦ hij₀ (congrFun h0 ij₀.1))⟩)
    (Finset.sum_nonneg fun i _ ↦ h2_nn i)
theorem isUnit_laplacian2D_dirichlet {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (laplacian2D (dirichletDiffMatrix1D m h)) :=
  isUnit_of_mulVec_ker_bot (laplacian2D (dirichletDiffMatrix1D m h)) fun v hv ↦ by
    by_contra hv0; have hpos := dotProduct_laplacian2D_dirichlet_pos hm hh hv0
    rw [hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
theorem isUnit_one_add_smul_laplacian2D_dirichlet {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) : IsUnit (1 + c • laplacian2D (dirichletDiffMatrix1D m h)) :=
  isUnit_one_add_smul_of_dotProduct_pos _ (dotProduct_laplacian2D_dirichlet_pos hm hh) hc
private lemma dotProduct_neumannWeight2D_pos (m : ℕ) {v : Fin (m + 2) × Fin (m + 2) → ℝ}
    (hv : v ≠ 0) :
    0 < dotProduct v ((neumannWeightMatrix (m + 2) ⊗ₖ neumannWeightMatrix (m + 2)) *ᵥ v) := by
  have hW2 : neumannWeightMatrix (m + 2) ⊗ₖ neumannWeightMatrix (m + 2) =
      Matrix.diagonal (fun ij : Fin (m + 2) × Fin (m + 2) ↦
        neumannWeightVec (m + 2) ij.1 * neumannWeightVec (m + 2) ij.2) := by
    rw [neumannWeightMatrix_def, Matrix.diagonal_kronecker_diagonal]
  rw [hW2, dotProduct]
  simp_rw [Matrix.mulVec_diagonal,
    show ∀ ij : Fin (m + 2) × Fin (m + 2),
      v ij * (neumannWeightVec (m + 2) ij.1 * neumannWeightVec (m + 2) ij.2 * v ij) =
      (neumannWeightVec (m + 2) ij.1 * neumannWeightVec (m + 2) ij.2) * v ij ^ 2 from
      fun _ ↦ by ring]
  obtain ⟨ij₀, hij₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos'
    (fun ij _ ↦ mul_nonneg
      (mul_pos (neumannWeightVec_pos _ ij.1) (neumannWeightVec_pos _ ij.2)).le (sq_nonneg _))
    ⟨ij₀, Finset.mem_univ ij₀, mul_pos
      (mul_pos (neumannWeightVec_pos _ ij₀.1) (neumannWeightVec_pos _ ij₀.2))
      (sq_pos_iff.mpr hij₀)⟩
theorem isUnit_one_add_smul_laplacian2D_neumann {m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) : IsUnit (1 + c • laplacian2D (neumannDiffMatrix1D m h)) := by
  let w := neumannWeightVec (m + 2); let W := neumannWeightMatrix (m + 2)
  let B := neumannDiffMatrix1D m h
  refine isUnit_of_weighted_coercive (W ⊗ₖ W) (laplacian2D B)
    (fun _ hv ↦ dotProduct_neumannWeight2D_pos m hv) ?_ hc
  intro v
  have hmul : (W ⊗ₖ W) * laplacian2D B = (W * B) ⊗ₖ W + W ⊗ₖ (W * B) := by
    rw [laplacian2D_def, Matrix.kroneckerSum_def, Matrix.mul_add]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hmul, show W = Matrix.diagonal w from neumannWeightMatrix_def (m + 2),
    dotProduct_weighted_laplacian2D_mulVec]
  exact add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (neumannWeightVec_pos _ j).le
      (dotProduct_neumannWeight_mul_neumannDiffMatrix1D_nonneg hm hh _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (neumannWeightVec_pos _ i).le
      (dotProduct_neumannWeight_mul_neumannDiffMatrix1D_nonneg hm hh _))
private lemma laplacian2D_mulVec_apply {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p × Fin p → ℝ) (i j : Fin p) :
    (laplacian2D B *ᵥ v) (i, j) = (B *ᵥ fun k ↦ v (k, j)) i + (B *ᵥ fun l ↦ v (i, l)) j := by
  simp only [Matrix.mulVec, dotProduct, laplacian2D_apply, Fintype.sum_prod_type, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
theorem laplacian2D_dirichlet_mulVec {m : ℕ} (hm : 3 ≤ m) (h : ℝ) (w : ℤ → ℤ → ℝ)
    (hwx0 : ∀ j : Fin m, w 0 ((j.1 : ℤ) + 1) = 0)
    (hwxm : ∀ j : Fin m, w ((m : ℤ) + 1) ((j.1 : ℤ) + 1) = 0)
    (hwy0 : ∀ i : Fin m, w ((i.1 : ℤ) + 1) 0 = 0)
    (hwym : ∀ i : Fin m, w ((i.1 : ℤ) + 1) ((m : ℤ) + 1) = 0) (v : Fin m × Fin m → ℝ)
    (hv : ∀ p : Fin m × Fin m, v p = w ((p.1.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1)) (i j : Fin m) :
    (laplacian2D (dirichletDiffMatrix1D m h) *ᵥ v) (i, j) =
      (if i.1 = 0 then -fdDirichletLeftSecondDeriv h (fun p ↦ w p ((j.1 : ℤ) + 1))
       else if i.1 + 1 = m then -fdDirichletRightSecondDeriv h (fun p ↦ w p ((j.1 : ℤ) + 1)) m
       else -fdInteriorSecondDeriv h (fun p ↦ w p ((j.1 : ℤ) + 1)) ((i.1 : ℤ) + 1)) +
      (if j.1 = 0 then -fdDirichletLeftSecondDeriv h (fun q ↦ w ((i.1 : ℤ) + 1) q)
       else if j.1 + 1 = m then -fdDirichletRightSecondDeriv h (fun q ↦ w ((i.1 : ℤ) + 1) q) m
       else -fdInteriorSecondDeriv h (fun q ↦ w ((i.1 : ℤ) + 1) q) ((j.1 : ℤ) + 1)) := by
  rw [laplacian2D_mulVec_apply,
    dirichletDiffMatrix1D_mulVec hm h (fun p ↦ w p ((j.1 : ℤ) + 1)) (hwx0 j) (hwxm j)
      (fun k ↦ v (k, j)) (fun k ↦ hv (k, j)) i,
    dirichletDiffMatrix1D_mulVec hm h (fun q ↦ w ((i.1 : ℤ) + 1) q) (hwy0 i) (hwym i)
      (fun l ↦ v (i, l)) (fun l ↦ hv (i, l)) j]
theorem laplacian2D_neumann_mulVec {m : ℕ} (hm : 3 ≤ m) (h : ℝ) (w : ℤ → ℤ → ℝ)
    (v : Fin (m + 2) × Fin (m + 2) → ℝ)
    (hv : ∀ p : Fin (m + 2) × Fin (m + 2), v p = w (p.1.1 : ℤ) (p.2.1 : ℤ))
    (i j : Fin (m + 2)) :
    (laplacian2D (neumannDiffMatrix1D m h) *ᵥ v) (i, j) =
      (if i.1 = 0 then -fdNeumannLeftBdySecondDeriv h (fun p ↦ w p (j.1 : ℤ))
       else if i.1 = 1 then -fdNeumannLeftInnerSecondDeriv h (fun p ↦ w p (j.1 : ℤ))
       else if i.1 = m then -fdNeumannRightInnerSecondDeriv h (fun p ↦ w p (j.1 : ℤ)) m
       else if i.1 = m + 1 then -fdNeumannRightBdySecondDeriv h (fun p ↦ w p (j.1 : ℤ)) m
       else -fdInteriorSecondDeriv h (fun p ↦ w p (j.1 : ℤ)) (i.1 : ℤ)) +
      (if j.1 = 0 then -fdNeumannLeftBdySecondDeriv h (fun q ↦ w (i.1 : ℤ) q)
       else if j.1 = 1 then -fdNeumannLeftInnerSecondDeriv h (fun q ↦ w (i.1 : ℤ) q)
       else if j.1 = m then -fdNeumannRightInnerSecondDeriv h (fun q ↦ w (i.1 : ℤ) q) m
       else if j.1 = m + 1 then -fdNeumannRightBdySecondDeriv h (fun q ↦ w (i.1 : ℤ) q) m
       else -fdInteriorSecondDeriv h (fun q ↦ w (i.1 : ℤ) q) (j.1 : ℤ)) := by
  rw [laplacian2D_mulVec_apply,
    neumannDiffMatrix1D_mulVec hm h (fun p ↦ w p (j.1 : ℤ)) (fun k ↦ v (k, j))
      (fun k ↦ hv (k, j)) i,
    neumannDiffMatrix1D_mulVec hm h (fun q ↦ w (i.1 : ℤ) q) (fun l ↦ v (i, l))
      (fun l ↦ hv (i, l)) j]
private lemma fdInterior_gridNode_eq {m : ℕ} (a b h : ℝ) (hab : meshStep a b m = h)
    (f : ℝ → ℝ) (k : Fin m) :
    fdInteriorSecondDeriv h (fun p ↦ f (gridNode a b m p)) ((k.1 : ℤ) + 1) =
      fdInteriorSecondDeriv h (fun r ↦ f (gridNode a b m ((k.1 : ℤ) + 1) + (r : ℝ) * h)) 0 := by
  have harg : ∀ r : ℤ, gridNode a b m (((k.1 : ℤ) + 1) + r) =
      gridNode a b m ((k.1 : ℤ) + 1) + (r : ℝ) * h := fun r ↦ by
    simp only [gridNode_def, hab, Int.cast_add]; ring
  rw [fdInteriorSecondDeriv_def, fdInteriorSecondDeriv_def]
  simp only [zero_sub, zero_add, show (k.1 : ℤ) + 1 - 2 = (k.1 : ℤ) + 1 + (-2) by ring,
    show (k.1 : ℤ) + 1 - 1 = (k.1 : ℤ) + 1 + (-1) by ring, Int.cast_zero, zero_mul, add_zero, harg]
theorem laplacian2D_interior_taylor_bound {m : ℕ} {a_x b_x a_y b_y h Mx My : ℝ}
    (hh : 0 < h) (hhx : meshStep a_x b_x m = h) (hhy : meshStep a_y b_y m = h) {u : ℝ → ℝ → ℝ}
    (hbdy_x0 : ∀ y ∈ Set.Icc a_y b_y, u a_x y = 0) (hbdy_xm : ∀ y ∈ Set.Icc a_y b_y, u b_x y = 0)
    (hbdy_y0 : ∀ x ∈ Set.Icc a_x b_x, u x a_y = 0) (hbdy_ym : ∀ x ∈ Set.Icc a_x b_x, u x b_y = 0)
    {v : Fin m × Fin m → ℝ}
    (hv : ∀ p : Fin m × Fin m,
      v p = u (gridNode a_x b_x m ((p.1.1 : ℤ) + 1)) (gridNode a_y b_y m ((p.2.1 : ℤ) + 1)))
    {i j : Fin m} (hi_lo : 2 ≤ i.1) (hi_hi : i.1 + 3 ≤ m) (hj_lo : 2 ≤ j.1) (hj_hi : j.1 + 3 ≤ m)
    (hux : ContDiff ℝ 6 (fun ξ ↦ u ξ (gridNode a_y b_y m ((j.1 : ℤ) + 1))))
    (huy : ContDiff ℝ 6 (fun η ↦ u (gridNode a_x b_x m ((i.1 : ℤ) + 1)) η))
    (hMx : ∀ ξ ∈ Set.Icc a_x b_x,
      |iteratedDeriv 6 (fun ξ' ↦ u ξ' (gridNode a_y b_y m ((j.1 : ℤ) + 1))) ξ| ≤ Mx)
    (hMy : ∀ η ∈ Set.Icc a_y b_y,
      |iteratedDeriv 6 (fun η' ↦ u (gridNode a_x b_x m ((i.1 : ℤ) + 1)) η') η| ≤ My) :
    |(laplacian2D (dirichletDiffMatrix1D m h) *ᵥ v) (i, j) +
        (iteratedDeriv 2 (fun ξ ↦ u ξ (gridNode a_y b_y m ((j.1 : ℤ) + 1)))
          (gridNode a_x b_x m ((i.1 : ℤ) + 1)) +
        iteratedDeriv 2 (fun η ↦ u (gridNode a_x b_x m ((i.1 : ℤ) + 1)) η)
          (gridNode a_y b_y m ((j.1 : ℤ) + 1)))| ≤ (1 / 54) * (Mx + My) * h ^ 4 := by
  let w : ℤ → ℤ → ℝ := fun p q ↦ u (gridNode a_x b_x m p) (gridNode a_y b_y m q)
  have hsub : ∀ (a b : ℝ) (hab : meshStep a b m = h) (r₀ r₁ : ℝ),
      0 ≤ r₀ → r₁ ≤ (m : ℝ) + 1 → Set.Icc (a + r₀ * h) (a + r₁ * h) ⊆ Set.Icc a b :=
    fun a b hab r₀ r₁ hr0 hr1 t ht ↦ by
      have hlast := gridNode_last a b m; simp only [gridNode_def, hab, Int.cast_add,
        Int.cast_natCast, Int.cast_one] at hlast
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hgrid : ∀ (a b : ℝ) (hab : meshStep a b m = h) (k : Fin m),
      gridNode a b m ((k.1 : ℤ) + 1) ∈ Set.Icc a b := fun a b hab k ↦ by
    simp only [gridNode_def, hab, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact hsub a b hab _ _ (by positivity) (by exact_mod_cast Nat.add_le_add_right k.isLt.le 1)
      ⟨le_rfl, le_rfl⟩
  rw [laplacian2D_dirichlet_mulVec (by omega) h w
    (fun l ↦ by dsimp [w]; rw [gridNode_zero]; exact hbdy_x0 _ (hgrid a_y b_y hhy l))
    (fun l ↦ by dsimp [w]; rw [gridNode_last]; exact hbdy_xm _ (hgrid a_y b_y hhy l))
    (fun k ↦ by dsimp [w]; rw [gridNode_zero]; exact hbdy_y0 _ (hgrid a_x b_x hhx k))
    (fun k ↦ by dsimp [w]; rw [gridNode_last]; exact hbdy_ym _ (hgrid a_x b_x hhx k)) v hv i j]
  simp only [show i.1 ≠ 0 by omega, show i.1 + 1 ≠ m by omega, show j.1 ≠ 0 by omega,
    show j.1 + 1 ≠ m by omega, ↓reduceIte]
  rw [fdInterior_gridNode_eq a_x b_x h hhx (fun ξ ↦ u ξ _) i,
    fdInterior_gridNode_eq a_y b_y h hhy (fun η ↦ u _ η) j,
    show ∀ a b c d : ℝ, -a + -b + (c + d) = -((a - c) + (b - d)) from fun _ _ _ _ ↦ by ring,
    abs_neg]
  have hi1 : (2 : ℝ) ≤ i.1 := by exact_mod_cast hi_lo
  have hi2 : (i.1 : ℝ) + 3 ≤ m := by exact_mod_cast hi_hi
  have hj1 : (2 : ℝ) ≤ j.1 := by exact_mod_cast hj_lo
  have hj2 : (j.1 : ℝ) + 3 ≤ m := by exact_mod_cast hj_hi
  have bx := fdInteriorSecondDeriv_taylor_bound hux (x := gridNode a_x b_x m ((i.1 : ℤ) + 1))
    (h := h) (M := Mx) hh.ne' fun t ht ↦ hMx t (by
    rw [abs_of_pos hh, gridNode_def, hhx] at ht; push_cast at ht
    exact hsub a_x b_x hhx ((i.1 : ℝ) - 1) ((i.1 : ℝ) + 3) (by linarith) (by linarith)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have by_ := fdInteriorSecondDeriv_taylor_bound huy (x := gridNode a_y b_y m ((j.1 : ℤ) + 1))
    (h := h) (M := My) hh.ne' fun t ht ↦ hMy t (by
    rw [abs_of_pos hh, gridNode_def, hhy] at ht; push_cast at ht
    exact hsub a_y b_y hhy ((j.1 : ℝ) - 1) ((j.1 : ℝ) + 3) (by linarith) (by linarith)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact (abs_add_le _ _).trans ((add_le_add bx by_).trans (le_of_eq (by ring)))

/-- Unconditional non-degenerate joint-hypothesis witness for `laplacian2D_interior_taylor_bound`
on the unit square `[0, 1] × [0, 1]` with `m = 5`, `h = 1 / 6`, `u x y = x * (1 - x) * y * (1 - y)`,
`i = ⟨2, _⟩`, `j = ⟨2, _⟩`, and `Mx = My = 0`. -/
theorem laplacian2D_interior_taylor_bound_witness :
    let u : ℝ → ℝ → ℝ := fun x y ↦ x * (1 - x) * y * (1 - y)
    let v : Fin 5 × Fin 5 → ℝ := fun p ↦
      u (gridNode 0 1 5 ((p.1.1 : ℤ) + 1)) (gridNode 0 1 5 ((p.2.1 : ℤ) + 1))
    let i : Fin 5 := ⟨2, by decide⟩
    let j : Fin 5 := ⟨2, by decide⟩
    u 2 2 ≠ 0 ∧ v (i, j) ≠ 0 ∧
      |(laplacian2D (dirichletDiffMatrix1D 5 (1 / 6)) *ᵥ v) (i, j) +
          (iteratedDeriv 2 (fun ξ ↦ u ξ (gridNode 0 1 5 ((j.1 : ℤ) + 1)))
            (gridNode 0 1 5 ((i.1 : ℤ) + 1)) +
          iteratedDeriv 2 (fun η ↦ u (gridNode 0 1 5 ((i.1 : ℤ) + 1)) η)
            (gridNode 0 1 5 ((j.1 : ℤ) + 1)))| ≤ (1 / 54) * (0 + 0) * (1 / 6 : ℝ) ^ 4 := by
  intro u v i j
  have hquad_cd : ∀ c : ℝ, ContDiff ℝ 6 (fun t : ℝ ↦ t * (1 - t) * c) := fun c ↦
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul contDiff_const
  have hquad_d6 : ∀ c t : ℝ, iteratedDeriv 6 (fun s : ℝ ↦ s * (1 - s) * c) t = 0 := fun c t ↦ by
    have hd1 : iteratedDeriv 1 (fun s : ℝ ↦ s * (1 - s) * c) = fun s ↦ c * (1 - 2 * s) := by
      ext s; rw [iteratedDeriv_one]
      have hda : HasDerivAt (fun s : ℝ ↦ s * (1 - s) * c) ((1 * (1 - s) + s * (0 - 1)) * c) s :=
        ((hasDerivAt_id s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))).mul_const c
      rw [hda.deriv]; ring
    have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ s * (1 - s) * c) = fun _ ↦ -2 * c := by
      ext s; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hd1]
      have hda : HasDerivAt (fun s : ℝ ↦ c * (1 - 2 * s)) (c * (0 - 2 * 1)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)).const_mul c
      rw [hda.deriv]; ring
    have hd3 : iteratedDeriv 3 (fun s : ℝ ↦ s * (1 - s) * c) = fun _ ↦ 0 := by
      ext s; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]
    have hd4 : iteratedDeriv 4 (fun s : ℝ ↦ s * (1 - s) * c) = fun _ ↦ 0 := by
      ext s; rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3, deriv_const]
    have hd5 : iteratedDeriv 5 (fun s : ℝ ↦ s * (1 - s) * c) = fun _ ↦ 0 := by
      ext s; rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ, hd4, deriv_const]
    rw [show (6 : ℕ) = 5 + 1 from rfl, iteratedDeriv_succ, hd5, deriv_const]
  have hux_eq : (fun ξ ↦ u ξ (gridNode 0 1 5 ((j.1 : ℤ) + 1))) =
      fun ξ ↦ ξ * (1 - ξ) * (gridNode 0 1 5 ((j.1 : ℤ) + 1) * (1 - gridNode 0 1 5 ((j.1 : ℤ) +
        1))) :=
    funext fun ξ ↦ by dsimp [u]; ring
  have huy_eq : (fun η ↦ u (gridNode 0 1 5 ((i.1 : ℤ) + 1)) η) =
      fun η ↦ η * (1 - η) * (gridNode 0 1 5 ((i.1 : ℤ) + 1) * (1 - gridNode 0 1 5 ((i.1 : ℤ) +
        1))) :=
    funext fun η ↦ by dsimp [u]; ring
  refine ⟨by norm_num [u], by norm_num [v, u, i, j, gridNode_def, meshStep_def], ?_⟩
  refine laplacian2D_interior_taylor_bound (m := 5) (a_x := 0) (b_x := 1) (a_y := 0) (b_y := 1)
    (h := 1 / 6) (Mx := 0) (My := 0) (by norm_num)
    (by norm_num [meshStep_def]) (by norm_num [meshStep_def])
    (fun y _ ↦ by simp [u]) (fun y _ ↦ by simp [u])
    (fun x _ ↦ by simp [u]) (fun x _ ↦ by simp [u])
    (fun _ ↦ rfl) (by decide) (by decide) (by decide) (by decide)
    (hux_eq ▸ hquad_cd _) (huy_eq ▸ hquad_cd _)
    (fun ξ _ ↦ by rw [hux_eq, hquad_d6, abs_zero])
    (fun η _ ↦ by rw [huy_eq, hquad_d6, abs_zero])

/-- Multi-species spatial diffusion matrix `D ⊗ A = Matrix.diagonal d ⊗ₖ A`. -/
def speciesDiffusionMatrix {s : ℕ} {ι : Type*} (d : Fin s → ℝ)
    (A : Matrix ι ι ℝ) : Matrix (Fin s × ι) (Fin s × ι) ℝ := Matrix.diagonal d ⊗ₖ A
theorem speciesDiffusionMatrix_def {s : ℕ} {ι : Type*} (d : Fin s → ℝ)
    (A : Matrix ι ι ℝ) : speciesDiffusionMatrix d A = Matrix.diagonal d ⊗ₖ A := rfl
@[simp, grind =] theorem speciesDiffusionMatrix_apply {s : ℕ} {ι : Type*}
    (d : Fin s → ℝ) (A : Matrix ι ι ℝ) (i j : Fin s × ι) :
    speciesDiffusionMatrix d A i j = if i.1 = j.1 then d i.1 * A i.2 j.2 else 0 := by
  rw [speciesDiffusionMatrix_def, Matrix.kronecker_apply, Matrix.diagonal_apply, ite_mul, zero_mul]
private lemma speciesDiffusionMatrix_mulVec_apply {s : ℕ} {ι : Type*} [Fintype ι]
    (d : Fin s → ℝ) (A : Matrix ι ι ℝ) (v : Fin s × ι → ℝ) (i : Fin s) (j : ι) :
    (speciesDiffusionMatrix d A *ᵥ v) (i, j) = d i * (A *ᵥ fun k ↦ v (i, k)) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hpt : ∀ k : Fin s, (∑ l : ι, speciesDiffusionMatrix d A (i, j) (k, l) * v (k, l)) =
      if k = i then d i * ∑ l : ι, A j l * v (i, l) else 0 := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, speciesDiffusionMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    · simp [hki, Ne.symm hki]
  simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
theorem isUnit_one_add_smul_speciesDiffusionMatrix {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : Fin s → ℝ} {A : Matrix ι ι ℝ} {c : ℝ}
    (hinv : ∀ i : Fin s, IsUnit (1 + (c * d i) • A)) :
    IsUnit (1 + c • speciesDiffusionMatrix d A) :=
  isUnit_of_mulVec_ker_bot (1 + c • speciesDiffusionMatrix d A) fun v hv ↦ by
    have hblock : ∀ i : Fin s, (1 + (c * d i) • A) *ᵥ (fun k ↦ v (i, k)) = 0 := fun i ↦ by
      ext j; have hij := congrFun hv (i, j)
      rw [Pi.zero_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, speciesDiffusionMatrix_mulVec_apply] at hij
      rw [Pi.zero_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; linarith
    ext ⟨i, j⟩; rw [Pi.zero_apply]
    exact congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr (hinv i))
      ((hblock i).trans (Matrix.mulVec_zero _).symm)) j
theorem isUnit_one_add_smul_speciesDiffusionMatrix_dirichlet2D {s m : ℕ} (hm : 3 ≤ m) {h : ℝ}
    (hh : h ≠ 0) {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + c • speciesDiffusionMatrix d (laplacian2D (dirichletDiffMatrix1D m h))) :=
  isUnit_one_add_smul_speciesDiffusionMatrix fun i ↦
    isUnit_one_add_smul_laplacian2D_dirichlet hm hh (mul_nonneg hc (hd i).le)
theorem isUnit_one_add_smul_speciesDiffusionMatrix_neumann2D {s m : ℕ} (hm : 3 ≤ m) {h : ℝ}
    (hh : h ≠ 0) {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + c • speciesDiffusionMatrix d (laplacian2D (neumannDiffMatrix1D m h))) :=
  isUnit_one_add_smul_speciesDiffusionMatrix fun i ↦
    isUnit_one_add_smul_laplacian2D_neumann hm hh (mul_nonneg hc (hd i).le)

/-- Invertibility of `speciesDiffusionMatrix d A` whenever `d i ≠ 0` and `IsUnit A`. -/
theorem isUnit_speciesDiffusionMatrix {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : Fin s → ℝ} (hd : ∀ i : Fin s, d i ≠ 0) {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    IsUnit (speciesDiffusionMatrix d A) :=
  isUnit_of_mulVec_ker_bot (speciesDiffusionMatrix d A) fun v hv ↦ by
    have hblock : ∀ i : Fin s, A *ᵥ (fun k ↦ v (i, k)) = 0 := fun i ↦ by
      ext j; have hij := congrFun hv (i, j)
      rw [Pi.zero_apply, speciesDiffusionMatrix_mulVec_apply] at hij
      exact (mul_eq_zero.mp hij).resolve_left (hd i)
    ext ⟨i, j⟩; rw [Pi.zero_apply]
    exact congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr hA)
      ((hblock i).trans (Matrix.mulVec_zero _).symm)) j

end Papers.arxiv_2507_01245

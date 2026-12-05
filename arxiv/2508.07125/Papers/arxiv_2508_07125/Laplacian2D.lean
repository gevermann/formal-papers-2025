module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Discrete Dirichlet Laplacian Spectrum and Inverse Normalization

Formalizes Appendix C (`sec:BE_inv_laplacian`, `eq:Laplacian_eigenvalues`, `main.tex:552-565`)
of `arXiv:2508.07125`: exact eigen-decomposition of the `n × n` 2D discrete Dirichlet Laplacian
and verification that its rescaled eigenvalues
`λ_{k_x, k_y} = -(2 sin²(π / (2(n+1))))⁻¹ (sin²(k_x π / (2(n+1))) + sin²(k_y π / (2(n+1))))`
yield `‖Δ⁻¹‖ = 1`.

## Main definitions

* `Papers.arxiv_2508_07125.laplacian1D`, `laplacian2D`: 1D and 2D discrete Dirichlet Laplacians
  on `Fin n` and `Fin n × Fin n`.
* `Papers.arxiv_2508_07125.rescaledLaplacian2D`: the rescaled 2D discrete Laplacian
  `-(8 sin²(π / (2(n+1))))⁻¹ • laplacian2D n` (`main.tex:559-562`).
* `Papers.arxiv_2508_07125.laplacian2DEigVal`: the formula `eq:Laplacian_eigenvalues`
  (`main.tex:560`).
* `Papers.arxiv_2508_07125.dstUnitary2D`: the orthogonal (unitary) Discrete Sine Transform
  eigenbasis matrix `V` satisfying
  `rescaledLaplacian2D n = V * diagonal (laplacian2DEigVal n) * Vᴴ`.

## Main results

* `Papers.arxiv_2508_07125.rescaledLaplacian2D_diagonalization`: exact unitary diagonalization
  `rescaledLaplacian2D n = V * D * Vᴴ` with `D = diagonal (laplacian2DEigVal n)`
  (`eq:Laplacian_eigenvalues`, `main.tex:555, 560`).
* `Papers.arxiv_2508_07125.rescaledLaplacian2D_inv_l2_opNorm`: `‖(rescaledLaplacian2D n)⁻¹‖ = 1`
  for all `n ≥ 1` (`main.tex:562`).
-/

public section

namespace Papers.arxiv_2508_07125

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1. 1D Discrete Dirichlet Laplacian and Sine Modes -/

/-- 1D discrete Dirichlet Laplacian on `Fin n` (diagonal `2`, sub/super-diagonal `-1`). -/
def laplacian1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

theorem laplacian1D_isHermitian (n : ℕ) : (laplacian1D n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, laplacian1D, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte, or_comm]

/-- 1D Dirichlet eigenvalue `4 sin²((k + 1) π / (2 (n + 1)))` for mode `k : Fin n`. -/
noncomputable def laplacian1DEigVal (n : ℕ) (k : Fin n) : ℝ :=
  4 * Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2

/-- Unnormalized 1D discrete sine mode `x ↦ sin((k + 1)(x + 1) π / (n + 1))`. -/
noncomputable def sineMode1D (n : ℕ) (k : Fin n) (x : Fin n) : ℝ :=
  Real.sin (((k.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ))

private lemma laplacian1D_mulVec_sineMode (n : ℕ) (k x : Fin n) :
    (laplacian1D n *ᵥ sineMode1D n k) x = laplacian1DEigVal n k * sineMode1D n k x := by
  set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ)
  have hsin_zero : Real.sin (0 * θ) = 0 := by simp
  have hsin_end : Real.sin (((n + 1 : ℕ) : ℝ) * θ) = 0 := by
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    have heq : ((n + 1 : ℕ) : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi := by
      simp only [θ, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [heq]
    exact Real.sin_nat_mul_pi (k.val + 1)
  -- Express `(laplacian1D n *ᵥ v) x` cleanly via the at-most-3 stencil entries `{x, x-1, x+1}`.
  let sL : Finset (Fin n) := if h : 0 < x.val then {⟨x.val - 1, by omega⟩} else ∅
  let sR : Finset (Fin n) := if h : x.val + 1 < n then {⟨x.val + 1, h⟩} else ∅
  have hsub : ∀ j : Fin n, j ∉ insert x (sL ∪ sR) →
      laplacian1D n x j * sineMode1D n k j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_union, sL, sR] at hj
    push Not at hj
    have hne : x ≠ j := Ne.symm hj.1
    have hnotadj : ¬(x.val + 1 = j.val ∨ j.val + 1 = x.val) := by
      rintro (h1 | h2)
      · have hlt : x.val + 1 < n := by omega
        have hj2 := hj.2.2
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton] at hj2
        exact hj2 (Fin.ext h1.symm)
      · have hpos : 0 < x.val := by omega
        have hj1 := hj.2.1
        simp only [hpos, ↓reduceDIte, Finset.mem_singleton] at hj1
        exact hj1 (Fin.ext (by dsimp only; omega))
    simp [laplacian1D, hne, hnotadj]
  have hx_not : x ∉ sL ∪ sR := by
    simp only [Finset.mem_union, sL, sR]
    rintro (h | h)
    · split_ifs at h with hpos
      · rw [Finset.mem_singleton] at h
        have := congrArg Fin.val h; dsimp only at this; omega
      · simp at h
    · split_ifs at h with hlt
      · rw [Finset.mem_singleton] at h
        have := congrArg Fin.val h; dsimp only at this; omega
      · simp at h
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    simp only [sL] at hjL; simp only [sR] at hjR
    split_ifs at hjL with h1
    · split_ifs at hjR with h2
      · rw [Finset.mem_singleton] at hjL hjR
        have := congrArg Fin.val (hjL.symm.trans hjR); dsimp only at this; omega
      · simp at hjR
    · simp at hjL
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ (insert x (sL ∪ sR))) (fun j _ hj ↦ hsub j hj),
    Finset.sum_insert hx_not, Finset.sum_union hdisj]
  have hdiag : laplacian1D n x x * sineMode1D n k x =
      2 * Real.sin (((x.val + 1 : ℕ) : ℝ) * θ) := by
    simp only [laplacian1D, Matrix.of_apply, ↓reduceIte, sineMode1D, θ]
    congr 2; ring
  have hleft : ∑ j ∈ sL, laplacian1D n x j * sineMode1D n k j =
      -Real.sin ((x.val : ℝ) * θ) := by
    simp only [sL]
    split_ifs with hpos
    · rw [Finset.sum_singleton]
      have hne : x ≠ ⟨x.val - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hadj : x.val + 1 = x.val - 1 ∨ (x.val - 1) + 1 = x.val := Or.inr (by omega)
      simp only [laplacian1D, Matrix.of_apply, hne, hadj, ↓reduceIte, neg_one_mul, sineMode1D, θ]
      have hcast : (((x.val - 1) + 1 : ℕ) : ℝ) = (x.val : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hpos
      rw [hcast]
      congr 2; ring
    · have hx0 : x.val = 0 := by omega
      simp [hx0]
  have hright : ∑ j ∈ sR, laplacian1D n x j * sineMode1D n k j =
      -Real.sin (((x.val + 2 : ℕ) : ℝ) * θ) := by
    simp only [sR]
    split_ifs with hlt
    · rw [Finset.sum_singleton]
      have hne : x ≠ ⟨x.val + 1, hlt⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [laplacian1D, Matrix.of_apply, hne, ↓reduceIte, true_or, neg_one_mul, sineMode1D, θ]
      congr 2; ring
    · have hxn : x.val + 2 = n + 1 := by omega
      rw [hxn, hsin_end, neg_zero, Finset.sum_empty]
  rw [hdiag, hleft, hright]
  -- Trigonometric identity: `2 sin(a) - sin(a - θ) - sin(a + θ) = 4 sin²(θ/2) sin(a)`.
  have ha1 : (x.val : ℝ) * θ = ((x.val + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  have ha2 : ((x.val + 2 : ℕ) : ℝ) * θ = ((x.val + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have hhalf : ((k.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ)) = θ / 2 := by
    simp only [θ]
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [ha1, ha2, Real.sin_sub, Real.sin_add]
  have hgoal_rhs : laplacian1DEigVal n k * sineMode1D n k x =
      4 * Real.sin (θ / 2) ^ 2 * Real.sin (((x.val + 1 : ℕ) : ℝ) * θ) := by
    simp only [laplacian1DEigVal, sineMode1D, hhalf, θ]
    congr 2; ring
  rw [hgoal_rhs]
  have hident : 2 * Real.sin (((x.val + 1 : ℕ) : ℝ) * θ) +
      (-(Real.sin (((x.val + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.cos (((x.val + 1 : ℕ) : ℝ) * θ) * Real.sin θ) +
       -(Real.sin (((x.val + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((x.val + 1 : ℕ) : ℝ) * θ) * Real.sin θ)) =
      2 * (1 - Real.cos θ) * Real.sin (((x.val + 1 : ℕ) : ℝ) * θ) := by ring
  rw [hident, hcos]
  ring

private lemma laplacian1DEigVal_strictMono (n : ℕ) : StrictMono (laplacian1DEigVal n) := by
  intro k₁ k₂ hk
  unfold laplacian1DEigVal
  have hden : 0 < 2 * (n + 1 : ℝ) := by positivity
  have ha1_pos : 0 < ((k₁.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ)) := by
    have hpi := Real.pi_pos
    positivity
  have ha1_lt : ((k₁.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ)) <
      ((k₂.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ)) := by
    apply div_lt_div_of_pos_right _ hden
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast Nat.succ_lt_succ hk
  have ha2_lt : ((k₂.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ)) < Real.pi / 2 := by
    have hlt : ((k₂.val + 1 : ℕ) : ℝ) < (n + 1 : ℝ) := by
      have := k₂.isLt
      exact_mod_cast (show k₂.val + 1 < n + 1 by omega)
    rw [div_lt_div_iff₀ hden (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin1_pos : 0 < Real.sin (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi ha1_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (((k₁.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) <
      Real.sin (((k₂.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt ha2_lt) ha1_lt
  nlinarith

private lemma sineMode1D_norm_pos (n : ℕ) (k : Fin n) :
    0 < ‖WithLp.toLp 2 (sineMode1D n k)‖ := by
  rw [norm_pos_iff]
  intro h0
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h0
  change sineMode1D n k ⟨0, hn⟩ = 0 at hval
  simp only [sineMode1D, zero_add, Nat.cast_one, mul_one] at hval
  have harg_pos : 0 < ((k.val + 1 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ) := by
    have := Real.pi_pos; positivity
  have harg_lt : ((k.val + 1 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have hlt : ((k.val + 1 : ℕ) : ℝ) < (n + 1 : ℝ) := by
      have := k.isLt; exact_mod_cast (show k.val + 1 < n + 1 by omega)
    nlinarith [Real.pi_pos]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt) hval

/-- Normalized 1D discrete sine eigenvector `e_k`. -/
noncomputable def dstVec1D (n : ℕ) (k : Fin n) (x : Fin n) : ℝ :=
  ‖WithLp.toLp 2 (sineMode1D n k)‖⁻¹ * sineMode1D n k x

private lemma dstVec1D_dotProduct (n : ℕ) (k₁ k₂ : Fin n) :
    dstVec1D n k₁ ⬝ᵥ dstVec1D n k₂ = if k₁ = k₂ then 1 else 0 := by
  by_cases h : k₁ = k₂
  · subst h
    simp only [↓reduceIte, dotProduct, dstVec1D]
    have hpos := sineMode1D_norm_pos n k₁
    have hsq : ∑ x : Fin n, sineMode1D n k₁ x ^ 2 = ‖WithLp.toLp 2 (sineMode1D n k₁)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Real.norm_eq_abs]
    calc
      ∑ x : Fin n, (‖WithLp.toLp 2 (sineMode1D n k₁)‖⁻¹ * sineMode1D n k₁ x) *
          (‖WithLp.toLp 2 (sineMode1D n k₁)‖⁻¹ * sineMode1D n k₁ x)
        = (‖WithLp.toLp 2 (sineMode1D n k₁)‖⁻¹) ^ 2 * ∑ x : Fin n, sineMode1D n k₁ x ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 1 := by rw [hsq]; field_simp
  · simp only [h, ↓reduceIte]
    have hne_eig : laplacian1DEigVal n k₁ ≠ laplacian1DEigVal n k₂ :=
      (laplacian1DEigVal_strictMono n).injective.ne h
    have hsymm : (laplacian1D n)ᵀ = laplacian1D n := by
      have := (laplacian1D_isHermitian n).eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have h1 : laplacian1DEigVal n k₁ * (sineMode1D n k₁ ⬝ᵥ sineMode1D n k₂) =
        laplacian1DEigVal n k₂ * (sineMode1D n k₁ ⬝ᵥ sineMode1D n k₂) := by
      calc
        laplacian1DEigVal n k₁ * (sineMode1D n k₁ ⬝ᵥ sineMode1D n k₂)
          = (laplacian1DEigVal n k₁ • sineMode1D n k₁) ⬝ᵥ sineMode1D n k₂ := by
            rw [smul_dotProduct, smul_eq_mul]
        _ = (laplacian1D n *ᵥ sineMode1D n k₁) ⬝ᵥ sineMode1D n k₂ := by
            congr 1; funext x; exact (laplacian1D_mulVec_sineMode n k₁ x).symm
        _ = sineMode1D n k₁ ⬝ᵥ ((laplacian1D n)ᵀ *ᵥ sineMode1D n k₂) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = sineMode1D n k₁ ⬝ᵥ (laplacian1D n *ᵥ sineMode1D n k₂) := by rw [hsymm]
        _ = sineMode1D n k₁ ⬝ᵥ (laplacian1DEigVal n k₂ • sineMode1D n k₂) := by
            congr 1; funext x; exact laplacian1D_mulVec_sineMode n k₂ x
        _ = laplacian1DEigVal n k₂ * (sineMode1D n k₁ ⬝ᵥ sineMode1D n k₂) := by
            rw [dotProduct_smul, smul_eq_mul]
    have hdot0 : sineMode1D n k₁ ⬝ᵥ sineMode1D n k₂ = 0 := by
      have : (laplacian1DEigVal n k₁ - laplacian1DEigVal n k₂) *
          (sineMode1D n k₁ ⬝ᵥ sineMode1D n k₂) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne_eig)
    have hfact : dstVec1D n k₁ ⬝ᵥ dstVec1D n k₂ =
        (‖WithLp.toLp 2 (sineMode1D n k₁)‖⁻¹ * ‖WithLp.toLp 2 (sineMode1D n k₂)‖⁻¹) *
        (sineMode1D n k₁ ⬝ᵥ sineMode1D n k₂) := by
      simp only [dotProduct, dstVec1D, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfact, hdot0, mul_zero]

/-- Orthogonal matrix `V₁` of normalized 1D discrete sine eigenvectors. -/
noncomputable def dstUnitary1D (n : ℕ) : Matrix.unitaryGroup (Fin n) ℝ :=
  ⟨Matrix.of fun x k ↦ dstVec1D n k x, by
    have hmul : (Matrix.of fun x k ↦ dstVec1D n k x)ᴴ *
        (Matrix.of fun x k ↦ dstVec1D n k x) = 1 := by
      ext k₁ k₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        Matrix.one_apply]
      simpa [dotProduct] using dstVec1D_dotProduct n k₁ k₂
    exact (Matrix.mem_unitaryGroup_iff').mpr hmul⟩

/-! ### 2. 2D Discrete Dirichlet Laplacian and Rescaled Eigenvalues (`eq:Laplacian_eigenvalues`) -/

/-- 2D discrete Dirichlet Laplacian on an `n × n` grid (diagonal `4`, 4-neighbors `-1`). -/
def laplacian2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦
    (if p.2 = q.2 then laplacian1D n p.1 q.1 else 0) +
    (if p.1 = q.1 then laplacian1D n p.2 q.2 else 0)

/-- Rescaled 2D discrete Dirichlet Laplacian matching `eq:Laplacian_eigenvalues`
(`main.tex:559-562`), scaled so that `‖Δ⁻¹‖ = 1`. -/
noncomputable def rescaledLaplacian2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (-(8 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹) • laplacian2D n

/-- Exact eigenvalue formula `eq:Laplacian_eigenvalues` (`main.tex:560`) indexed by
`(k_x, k_y) ∈ Fin n × Fin n` (representing wavenumbers `k_x + 1, k_y + 1 ∈ {1, ..., n}`):
`λ_{k_x, k_y} = -(2 sin²(π / (2(n+1))))⁻¹ · (sin²((k_x+1)π/(2(n+1))) + sin²((k_y+1)π/(2(n+1))))`. -/
noncomputable def laplacian2DEigVal (n : ℕ) (k : Fin n × Fin n) : ℝ :=
  -(2 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹ *
    (Real.sin (((k.1.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2 +
     Real.sin (((k.2.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2)

/-- Orthogonal (unitary) 2D Discrete Sine Transform matrix `V = V₁ ⊗ V₁` diagonalizing
`laplacian2D n` and `rescaledLaplacian2D n`. -/
noncomputable def dstUnitary2D (n : ℕ) : Matrix.unitaryGroup (Fin n × Fin n) ℝ :=
  ⟨Matrix.of fun p k ↦ dstVec1D n k.1 p.1 * dstVec1D n k.2 p.2, by
    have hmul : (Matrix.of fun p k : Fin n × Fin n ↦ dstVec1D n k.1 p.1 * dstVec1D n k.2 p.2)ᴴ *
        (Matrix.of fun p k : Fin n × Fin n ↦ dstVec1D n k.1 p.1 * dstVec1D n k.2 p.2) = 1 := by
      ext ⟨kx₁, ky₁⟩ ⟨kx₂, ky₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        Matrix.one_apply, Fintype.sum_prod_type]
      have hfact :
          (∑ x : Fin n, ∑ y : Fin n,
            dstVec1D n kx₁ x * dstVec1D n ky₁ y * (dstVec1D n kx₂ x * dstVec1D n ky₂ y)) =
          (dstVec1D n kx₁ ⬝ᵥ dstVec1D n kx₂) * (dstVec1D n ky₁ ⬝ᵥ dstVec1D n ky₂) := by
        simp only [dotProduct, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hfact, dstVec1D_dotProduct, dstVec1D_dotProduct]
      by_cases hx : kx₁ = kx₂ <;> by_cases hy : ky₁ = ky₂ <;> simp [hx, hy]
    exact (Matrix.mem_unitaryGroup_iff').mpr hmul⟩

private lemma laplacian2D_mul_dstUnitary2D (n : ℕ) :
    laplacian2D n * (dstUnitary2D n : Matrix _ _ ℝ) =
      (dstUnitary2D n : Matrix _ _ ℝ) *
        Matrix.diagonal (fun k : Fin n × Fin n ↦
          laplacian1DEigVal n k.1 + laplacian1DEigVal n k.2) := by
  ext ⟨x, y⟩ ⟨kx, ky⟩
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, dstUnitary2D, Matrix.of_apply, laplacian2D,
    Fintype.sum_prod_type]
  have h1 : ∀ a b : Fin n,
      ((if y = b then laplacian1D n x a else 0) + (if x = a then laplacian1D n y b else 0)) *
        (dstVec1D n kx a * dstVec1D n ky b) =
      (if y = b then laplacian1D n x a * dstVec1D n kx a * dstVec1D n ky y else 0) +
      (if x = a then dstVec1D n kx x * (laplacian1D n y b * dstVec1D n ky b) else 0) := by
    intro a b
    by_cases hy : y = b
    · subst hy
      by_cases hx : x = a
      · subst hx; simp only [↓reduceIte]; ring
      · simp only [↓reduceIte, hx, add_zero]; ring
    · by_cases hx : x = a
      · subst hx; simp only [hy, ↓reduceIte, zero_add]; ring
      · simp only [hy, hx, ↓reduceIte, add_zero, zero_mul]
  simp_rw [h1, Finset.sum_add_distrib]
  have hsum1 :
      (∑ a : Fin n, ∑ b : Fin n,
        if y = b then laplacian1D n x a * dstVec1D n kx a * dstVec1D n ky y else 0) =
      (laplacian1D n *ᵥ dstVec1D n kx) x * dstVec1D n ky y := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
  have hsum2 :
      (∑ a : Fin n, ∑ b : Fin n,
        if x = a then dstVec1D n kx x * (laplacian1D n y b * dstVec1D n ky b) else 0) =
      dstVec1D n kx x * (laplacian1D n *ᵥ dstVec1D n ky) y := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
  have heig1 : (laplacian1D n *ᵥ dstVec1D n kx) x = laplacian1DEigVal n kx * dstVec1D n kx x := by
    have hscale : dstVec1D n kx = ‖WithLp.toLp 2 (sineMode1D n kx)‖⁻¹ • sineMode1D n kx := rfl
    rw [hscale, Matrix.mulVec_smul, Pi.smul_apply, laplacian1D_mulVec_sineMode, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul]
    ring
  have heig2 : (laplacian1D n *ᵥ dstVec1D n ky) y = laplacian1DEigVal n ky * dstVec1D n ky y := by
    have hscale : dstVec1D n ky = ‖WithLp.toLp 2 (sineMode1D n ky)‖⁻¹ • sineMode1D n ky := rfl
    rw [hscale, Matrix.mulVec_smul, Pi.smul_apply, laplacian1D_mulVec_sineMode, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum1, hsum2, heig1, heig2]
  ring

/-- **Appendix C Diagonalization Theorem (`eq:Laplacian_eigenvalues`, `main.tex:555-562`)**:
`rescaledLaplacian2D n = V * D * Vᴴ`, where `V = dstUnitary2D n` is orthogonal (unitary) and
`D = diagonal (laplacian2DEigVal n)` has diagonal entries given by `eq:Laplacian_eigenvalues`. -/
theorem rescaledLaplacian2D_diagonalization (n : ℕ) :
    rescaledLaplacian2D n =
      (dstUnitary2D n : Matrix _ _ ℝ) * Matrix.diagonal (laplacian2DEigVal n) *
        (dstUnitary2D n : Matrix _ _ ℝ)ᴴ := by
  have hdiag :
      (-(8 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹) •
        Matrix.diagonal (fun k : Fin n × Fin n ↦
          laplacian1DEigVal n k.1 + laplacian1DEigVal n k.2) =
      Matrix.diagonal (laplacian2DEigVal n) := by
    ext k₁ k₂
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · simp only [laplacian1DEigVal, laplacian2DEigVal]
      ring
    · simp
  have hVVstar : (dstUnitary2D n).1 * (dstUnitary2D n).1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (dstUnitary2D n).2
  calc
    rescaledLaplacian2D n
      = (-(8 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹) • (laplacian2D n * 1) := by
        rw [Matrix.mul_one]; rfl
    _ = (-(8 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹) •
          (laplacian2D n * (dstUnitary2D n : Matrix _ _ ℝ) * (dstUnitary2D n : Matrix _ _ ℝ)ᴴ) := by
        rw [← hVVstar, Matrix.mul_assoc]
    _ = (-(8 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹) •
          ((dstUnitary2D n : Matrix _ _ ℝ) *
            Matrix.diagonal (fun k : Fin n × Fin n ↦
              laplacian1DEigVal n k.1 + laplacian1DEigVal n k.2) *
            (dstUnitary2D n : Matrix _ _ ℝ)ᴴ) := by
        rw [laplacian2D_mul_dstUnitary2D]
    _ = (dstUnitary2D n : Matrix _ _ ℝ) *
          ((-(8 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹) •
            Matrix.diagonal (fun k : Fin n × Fin n ↦
              laplacian1DEigVal n k.1 + laplacian1DEigVal n k.2)) *
          (dstUnitary2D n : Matrix _ _ ℝ)ᴴ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    _ = (dstUnitary2D n : Matrix _ _ ℝ) * Matrix.diagonal (laplacian2DEigVal n) *
          (dstUnitary2D n : Matrix _ _ ℝ)ᴴ := by
        rw [hdiag]

/-- Every rescaled 2D Laplacian eigenvalue satisfies `λ_{k_x, k_y} ≤ -1`, with equality at
`(k_x, k_y) = (0, 0)` (wavenumbers `(1, 1)`). -/
theorem laplacian2DEigVal_le_neg_one (n : ℕ) (k : Fin n × Fin n) :
    laplacian2DEigVal n k ≤ -1 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.1.isLt
  have hsin0_pos : 0 < Real.sin (Real.pi / (2 * (n + 1 : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n + 1 : ℝ))]
      nlinarith [Real.pi_pos]
  have hden_pos : 0 < 2 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2 := by positivity
  have hmono : ∀ j : Fin n,
      Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2 ≤
        Real.sin (((j.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2 := by
    intro j
    have h0 : (⟨0, hn⟩ : Fin n) ≤ j := Nat.zero_le j.val
    have hle := (laplacian1DEigVal_strictMono n).monotone h0
    simp only [laplacian1DEigVal, zero_add, Nat.cast_one, one_mul] at hle
    linarith
  have hsum : 2 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2 ≤
      Real.sin (((k.1.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2 +
      Real.sin (((k.2.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2 := by
    linarith [hmono k.1, hmono k.2]
  unfold laplacian2DEigVal
  have hmul : 1 ≤ (2 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2)⁻¹ *
      (Real.sin (((k.1.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2 +
       Real.sin (((k.2.val + 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))) ^ 2) := by
    rwa [inv_mul_eq_div, one_le_div hden_pos]
  linarith

theorem laplacian2DEigVal_zero {n : ℕ} (hn : 0 < n) :
    laplacian2DEigVal n (⟨0, hn⟩, ⟨0, hn⟩) = -1 := by
  have hsin0_pos : 0 < Real.sin (Real.pi / (2 * (n + 1 : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n + 1 : ℝ))]
      nlinarith [Real.pi_pos]
  have hden_ne : 2 * Real.sin (Real.pi / (2 * (n + 1 : ℝ))) ^ 2 ≠ 0 := by positivity
  unfold laplacian2DEigVal
  simp only [zero_add, Nat.cast_one, one_mul]
  rw [← two_mul, neg_mul, inv_mul_cancel₀ hden_ne]

/-- **Appendix C Normalization Theorem (`main.tex:562`)**: for every `n ≥ 1`, the rescaled 2D
discrete Dirichlet Laplacian `rescaledLaplacian2D n` is invertible and satisfies `‖Δ⁻¹‖ = 1`. -/
theorem rescaledLaplacian2D_inv_l2_opNorm {n : ℕ} (hn : 0 < n) :
    IsUnit (rescaledLaplacian2D n) ∧ ‖(rescaledLaplacian2D n)⁻¹‖ = 1 := by
  set V : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := (dstUnitary2D n).1
  set D : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := Matrix.diagonal (laplacian2DEigVal n)
  set Dinv : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    Matrix.diagonal (fun k ↦ (laplacian2DEigVal n k)⁻¹)
  have hVstarV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (dstUnitary2D n).2
  have hVVstar : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (dstUnitary2D n).2
  have hne : ∀ k : Fin n × Fin n, laplacian2DEigVal n k ≠ 0 := fun k ↦ by
    have := laplacian2DEigVal_le_neg_one n k; linarith
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with k
    exact mul_inv_cancel₀ (hne k)
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with k
    exact inv_mul_cancel₀ (hne k)
  have hΔ : rescaledLaplacian2D n = V * D * Vᴴ := rescaledLaplacian2D_diagonalization n
  have hmulR : rescaledLaplacian2D n * (V * Dinv * Vᴴ) = 1 := by
    calc
      rescaledLaplacian2D n * (V * Dinv * Vᴴ) = V * D * (Vᴴ * V) * Dinv * Vᴴ := by
        rw [hΔ]; simp only [Matrix.mul_assoc]
      _ = V * (D * Dinv) * Vᴴ := by rw [hVstarV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hVVstar]
  have hmulL : (V * Dinv * Vᴴ) * rescaledLaplacian2D n = 1 := by
    calc
      (V * Dinv * Vᴴ) * rescaledLaplacian2D n = V * Dinv * (Vᴴ * V) * D * Vᴴ := by
        rw [hΔ]; simp only [Matrix.mul_assoc]
      _ = V * (Dinv * D) * Vᴴ := by rw [hVstarV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hVVstar]
  have hunit : IsUnit (rescaledLaplacian2D n) :=
    ⟨⟨rescaledLaplacian2D n, V * Dinv * Vᴴ, hmulR, hmulL⟩, rfl⟩
  have hdet : IsUnit (rescaledLaplacian2D n).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv_eq : (rescaledLaplacian2D n)⁻¹ = V * Dinv * Vᴴ := by
    calc
      (rescaledLaplacian2D n)⁻¹ = (rescaledLaplacian2D n)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (rescaledLaplacian2D n)⁻¹ * (rescaledLaplacian2D n * (V * Dinv * Vᴴ)) := by rw [hmulR]
      _ = ((rescaledLaplacian2D n)⁻¹ * rescaledLaplacian2D n) * (V * Dinv * Vᴴ) :=
        (Matrix.mul_assoc _ _ _).symm
      _ = V * Dinv * Vᴴ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hDinv_eq : Dinv = Vᴴ * (rescaledLaplacian2D n)⁻¹ * V :=
    (calc
      Vᴴ * (rescaledLaplacian2D n)⁻¹ * V = (Vᴴ * V) * Dinv * (Vᴴ * V) := by
        rw [hinv_eq]; simp only [Matrix.mul_assoc]
      _ = Dinv := by rw [hVstarV, Matrix.one_mul, Matrix.mul_one]).symm
  have hV_le : ‖V‖ ≤ 1 := by
    have hm : ‖Vᴴ * V‖ = ‖V‖ * ‖V‖ := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [hVstarV] at hm
    have h1 : ‖V‖ * ‖V‖ ≤ 1 := by rw [← hm]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg V]
  have hVstar_le : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hnorm_eq : ‖(rescaledLaplacian2D n)⁻¹‖ = ‖Dinv‖ := by
    apply le_antisymm
    · calc
        ‖(rescaledLaplacian2D n)⁻¹‖ = ‖V * Dinv * Vᴴ‖ := by rw [hinv_eq]
        _ ≤ ‖V * Dinv‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖V‖ * ‖Dinv‖) * ‖Vᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * ‖Dinv‖) * 1 := by gcongr
        _ = ‖Dinv‖ := by ring
    · calc
        ‖Dinv‖ = ‖Vᴴ * (rescaledLaplacian2D n)⁻¹ * V‖ := by rw [hDinv_eq]
        _ ≤ ‖Vᴴ * (rescaledLaplacian2D n)⁻¹‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Vᴴ‖ * ‖(rescaledLaplacian2D n)⁻¹‖) * ‖V‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * ‖(rescaledLaplacian2D n)⁻¹‖) * 1 := by gcongr
        _ = ‖(rescaledLaplacian2D n)⁻¹‖ := by ring
  refine ⟨hunit, ?_⟩
  rw [hnorm_eq, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have hk := laplacian2DEigVal_le_neg_one n k
    rw [Real.norm_eq_abs, abs_inv, abs_of_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (by linarith)
  · have h0 := norm_le_pi_norm (fun k ↦ (laplacian2DEigVal n k)⁻¹) (⟨0, hn⟩, ⟨0, hn⟩)
    rw [laplacian2DEigVal_zero hn] at h0
    simpa using h0

end Papers.arxiv_2508_07125

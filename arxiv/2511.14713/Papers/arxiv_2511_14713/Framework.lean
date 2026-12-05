module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Werner, Ning Wan, Agnieszka Miedlar,
   "nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods",
   arXiv:2511.14713, https://arxiv.org/abs/2511.14713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange

/-!
# General Nonlinear Krylov (`nlKrylov`) Subspace Framework

Formalizes the truncation window notation, the linear `GCR(k)` baseline, the nonlinear `nlGCR(k)`
method, and the unified `nlKrylov(k)` algorithmic framework with inner subroutine $\mathcal{SR}_j$,
establishing windowed Modified Gram--Schmidt orthonormality and exact-arithmetic reduction to
linear `GCR(k)` on affine systems.

## Main declarations

- `Papers.arxiv_2511_14713.truncStart`, `Papers.arxiv_2511_14713.windowWidth`,
  `Papers.arxiv_2511_14713.windowMatrix`, `Papers.arxiv_2511_14713.toEuclideanLin_coord`,
  `Papers.arxiv_2511_14713.toEuclideanLin_mul_apply`: sliding truncation window
  $j_k = \max\{j - k + 1, 0\}$, width $n_j = j - j_k + 1$, basis matrices
  $P_j, V_j \in \mathbb{R}^{n \times n_j}$, and Euclidean coordinate evaluation helpers.
- `Papers.arxiv_2511_14713.mgsWindow`, `Papers.arxiv_2511_14713.normalizeDirection`,
  `Papers.arxiv_2511_14713.IsOrthonormalWindow`: truncated Modified Gram--Schmidt
  orthogonalization and column-orthonormality invariant $V_j^T V_j = I_{n_j}$.
- `Papers.arxiv_2511_14713.InnerSubroutine`, `Papers.arxiv_2511_14713.NlKrylovState`,
  `Papers.arxiv_2511_14713.nlKrylovInit`, `Papers.arxiv_2511_14713.nlKrylovStep`,
  `Papers.arxiv_2511_14713.nlKrylovRun`, `Papers.arxiv_2511_14713.nlGCRRun`,
  `Papers.arxiv_2511_14713.linearGCRRun`: general `nlKrylov(k)` template, `nlGCR(k)`
  specialization, and linear `GCR(k)` baseline.
- `Papers.arxiv_2511_14713.jacobianErrorMatrix`,
  `Papers.arxiv_2511_14713.nlGCRRun_eq_linearGCRRun_of_affine`: Jacobian model error matrix
  $W_j = J_f(x_j) P_j - V_j$ and exact-arithmetic linear equivalence.

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

- `\label{eq:defV}`: `truncStart`, `windowWidth`, `windowMatrix`.
- `\label{alg:GCR}`: `linearGCRInit`, `linearGCRStep`, `linearGCRRun`.
- `\label{alg:nlGCR}`: `nlGCRSubroutine`, `nlGCRRun`.
- `\label{alg:nlKrylovSR}`: `InnerSubroutine`, `NlKrylovState`, `nlKrylovInit`, `nlKrylovStep`,
  `nlKrylovRun`.
- `\label{eq:gcrPalphap}`, `\label{feat:1}`: `nlKrylovRun_orthonormalWindow`,
  `nlGCRRun_eq_linearGCRRun_of_affine`.
- `\label{eq:errormatrix}`: `jacobianErrorMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open scoped InnerProductSpace Matrix

section Window

/-- Starting history index $j_k = \max\{j - k + 1, 0\}$ of the $k$-truncated Krylov window at
outer iteration $j$ (in 0-indexed arithmetic). -/
def truncStart (j k : ℕ) : ℕ := (j + 1) - k

/-- Definitional expansion of `truncStart`. -/
theorem truncStart_def (j k : ℕ) : truncStart j k = (j + 1) - k := rfl

/-- When $k = 0$, the truncation window is empty (`truncStart j 0 = j + 1`). -/
@[simp, grind =] theorem truncStart_zero (j : ℕ) : truncStart j 0 = j + 1 := by
  simp [truncStart_def]

/-- When $j < k$, no history vectors are dropped (`truncStart j k = 0`). -/
theorem truncStart_of_lt {j k : ℕ} (h : j < k) : truncStart j k = 0 :=
  Nat.sub_eq_zero_of_le h

/-- `truncStart j k` never exceeds `j + 1`. -/
theorem truncStart_le_succ (j k : ℕ) : truncStart j k ≤ j + 1 := Nat.sub_le (j + 1) k

/-- `truncStart` is monotone in the outer step index `j`. -/
theorem truncStart_mono_left {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (k : ℕ) :
    truncStart j₁ k ≤ truncStart j₂ k :=
  Nat.sub_le_sub_right (Nat.add_le_add_right h 1) k

/-- Number of active columns $n_j = j - j_k + 1$ in the truncated window at outer step $j$. -/
def windowWidth (j k : ℕ) : ℕ := (j + 1) - truncStart j k

/-- Definitional expansion of `windowWidth`. -/
theorem windowWidth_def (j k : ℕ) : windowWidth j k = (j + 1) - truncStart j k := rfl

/-- When $k = 0$, the window width is $0$. -/
@[simp, grind =] theorem windowWidth_zero (j : ℕ) : windowWidth j 0 = 0 := by
  simp [windowWidth_def]

/-- Closed-form identity $n_j = \min\{j + 1, k\}$. -/
theorem windowWidth_eq_min (j k : ℕ) : windowWidth j k = min (j + 1) k := by
  rw [windowWidth_def, truncStart_def]; omega

/-- For $k \ge 1$, `windowWidth j k` is strictly positive. -/
theorem windowWidth_pos {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : 0 < windowWidth j k := by
  rw [windowWidth_eq_min]; omega

/-- Every column index $c < n_j$ maps to a history index `truncStart j k + c ≤ j`. -/
theorem truncStart_add_lt_succ {j k c : ℕ} (hc : c < windowWidth j k) :
    truncStart j k + c < j + 1 := by
  rw [windowWidth_def] at hc; omega

/-- Windowed basis matrix $U_j = [u_{j_k}, \dots, u_j] \in \mathbb{R}^{n \times n_j}$ formed from
a history sequence `hist : ℕ → EuclideanSpace ℝ (Fin n)`. -/
def windowMatrix {n : ℕ} (hist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ) :
    Matrix (Fin n) (Fin (windowWidth j k)) ℝ :=
  Matrix.of fun r c ↦ hist (truncStart j k + c.1) r

/-- Entrywise evaluation of `windowMatrix`. -/
@[simp, grind =] theorem windowMatrix_apply {n : ℕ}
    (hist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ) (r : Fin n)
    (c : Fin (windowWidth j k)) :
    windowMatrix hist j k r c = hist (truncStart j k + c.1) r := rfl

/-- Coordinatewise evaluation of `Matrix.toEuclideanLin` on `EuclideanSpace ℝ (Fin m)`. -/
theorem toEuclideanLin_coord {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : Fin n) :
    M.toEuclideanLin y r = ∑ c : Fin m, M r c * y c := rfl

/-- Action of `windowMatrix hist j k` as a linear combination of the window vectors. -/
theorem toEuclideanLin_windowMatrix_apply {n : ℕ}
    (hist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (y : EuclideanSpace ℝ (Fin (windowWidth j k))) :
    (windowMatrix hist j k).toEuclideanLin y =
      ∑ c : Fin (windowWidth j k), y c • hist (truncStart j k + c.1) := by
  ext r
  rw [toEuclideanLin_coord]
  simp [Finset.sum_apply, mul_comm]

/-- Action of `(windowMatrix hist j k)ᵀ` as the vector of inner products with window columns. -/
theorem toEuclideanLin_transpose_windowMatrix_apply {n : ℕ}
    (hist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (c : Fin (windowWidth j k)) :
    (windowMatrix hist j k)ᵀ.toEuclideanLin v c = ⟪hist (truncStart j k + c.1), v⟫_ℝ := by
  rw [toEuclideanLin_coord]
  simp [PiLp.inner_apply, mul_comm]

/-- Combined action $P_j (V_j^T r) = \sum_{c} \langle v_{j_k + c}, r \rangle p_{j_k + c}$. -/
theorem toEuclideanLin_windowMatrix_transpose_apply {n : ℕ}
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (r : EuclideanSpace ℝ (Fin n)) :
    (windowMatrix pHist j k).toEuclideanLin ((windowMatrix vHist j k)ᵀ.toEuclideanLin r) =
      ∑ c : Fin (windowWidth j k),
        ⟪vHist (truncStart j k + c.1), r⟫_ℝ • pHist (truncStart j k + c.1) := by
  rw [toEuclideanLin_windowMatrix_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toEuclideanLin_transpose_windowMatrix_apply]

end Window

section ModifiedGramSchmidt

variable {n : ℕ}

/-- Single Modified Gram--Schmidt step orthogonalizing `(p, v)` against `(pHist idx, vHist idx)`. -/
noncomputable def mgsStep (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (idx : ℕ)
    (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let β := ⟪pv.2, vHist idx⟫_ℝ
  (pv.1 - β • pHist idx, pv.2 - β • vHist idx)

/-- Definitional expansion of `mgsStep`. -/
theorem mgsStep_def (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (idx : ℕ)
    (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    mgsStep pHist vHist idx pv =
      (pv.1 - ⟪pv.2, vHist idx⟫_ℝ • pHist idx, pv.2 - ⟪pv.2, vHist idx⟫_ℝ • vHist idx) := rfl

/-- Windowed Modified Gram--Schmidt sweep over $i = j_k, \dots, j$. -/
noncomputable def mgsWindow (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (pHat₀ vHat₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (List.finRange (windowWidth j k)).foldl
    (fun pv c ↦ mgsStep pHist vHist (truncStart j k + c.1) pv) (pHat₀, vHat₀)

/-- Definitional expansion of `mgsWindow`. -/
theorem mgsWindow_def (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (pHat₀ vHat₀ : EuclideanSpace ℝ (Fin n)) :
    mgsWindow pHist vHist j k pHat₀ vHat₀ =
      (List.finRange (windowWidth j k)).foldl
        (fun pv c ↦ mgsStep pHist vHist (truncStart j k + c.1) pv) (pHat₀, vHat₀) := rfl

/-- Normalize a direction pair $(\widehat{p}, \widehat{v})$ by $\|\widehat{v}\|^{-1}$. -/
noncomputable def normalizeDirection (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (‖pv.2‖⁻¹ • pv.1, ‖pv.2‖⁻¹ • pv.2)

/-- Definitional expansion of `normalizeDirection`. -/
theorem normalizeDirection_def (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    normalizeDirection pv = (‖pv.2‖⁻¹ • pv.1, ‖pv.2‖⁻¹ • pv.2) := rfl

/-- If `pv.2 ≠ 0`, then `(normalizeDirection pv).2` has unit Euclidean norm. -/
theorem norm_normalizeDirection_snd {pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hv : pv.2 ≠ 0) : ‖(normalizeDirection pv).2‖ = 1 := by
  rw [normalizeDirection_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

/-- Orthonormality of a history sequence on the active window $[j_k, j]$. -/
def IsOrthonormalWindow (vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ) : Prop :=
  (∀ i ∈ Finset.Icc (truncStart j k) j, ‖vHist i‖ = 1) ∧
    (∀ i₁ ∈ Finset.Icc (truncStart j k) j, ∀ i₂ ∈ Finset.Icc (truncStart j k) j,
      i₁ ≠ i₂ → ⟪vHist i₁, vHist i₂⟫_ℝ = 0)

/-- Orthonormality on $[j_k, j]$ implies $V_j^T V_j = I_{n_j}$. -/
theorem IsOrthonormalWindow.transpose_mul_self
    {vHist : ℕ → EuclideanSpace ℝ (Fin n)} {j k : ℕ}
    (horth : IsOrthonormalWindow vHist j k) :
    (windowMatrix vHist j k)ᵀ * windowMatrix vHist j k = 1 := by
  ext c₁ c₂
  have hc₁ : truncStart j k + c₁.1 ∈ Finset.Icc (truncStart j k) j := by
    have hlt := truncStart_add_lt_succ c₁.2
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
  have hc₂ : truncStart j k + c₂.1 ∈ Finset.Icc (truncStart j k) j := by
    have hlt := truncStart_add_lt_succ c₂.2
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
  have hdot :
      ((windowMatrix vHist j k)ᵀ * windowMatrix vHist j k) c₁ c₂ =
        ⟪vHist (truncStart j k + c₁.1), vHist (truncStart j k + c₂.1)⟫_ℝ := by
    simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hdot]
  by_cases h : c₁ = c₂
  · subst h
    rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, horth.1 _ hc₁, one_pow]
  · have hne : truncStart j k + c₁.1 ≠ truncStart j k + c₂.1 := by
      intro heq; exact h (Fin.ext (Nat.add_left_cancel heq))
    rw [Matrix.one_apply_ne h, horth.2 _ hc₁ _ hc₂ hne]

private lemma mgsStep_linear_rel (A : Matrix (Fin n) (Fin n) ℝ)
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (idx : ℕ)
    (hidx : vHist idx = A.toEuclideanLin (pHist idx))
    {pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hpv : pv.2 = A.toEuclideanLin pv.1) :
    (mgsStep pHist vHist idx pv).2 = A.toEuclideanLin (mgsStep pHist vHist idx pv).1 := by
  simp [mgsStep_def, map_sub, map_smul, hpv, hidx]

/-- Modified Gram--Schmidt preserves the linear relation $v = A p$. -/
theorem mgsWindow_linear_rel (A : Matrix (Fin n) (Fin n) ℝ)
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (hhist : ∀ i ∈ Finset.Icc (truncStart j k) j, vHist i = A.toEuclideanLin (pHist i))
    {pHat₀ vHat₀ : EuclideanSpace ℝ (Fin n)}
    (hpv₀ : vHat₀ = A.toEuclideanLin pHat₀) :
    (mgsWindow pHist vHist j k pHat₀ vHat₀).2 =
      A.toEuclideanLin (mgsWindow pHist vHist j k pHat₀ vHat₀).1 := by
  rw [mgsWindow_def]
  have hmem : ∀ c : Fin (windowWidth j k),
      truncStart j k + c.1 ∈ Finset.Icc (truncStart j k) j := by
    intro c
    have hlt := truncStart_add_lt_succ c.2
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
  have hfold : ∀ (l : List (Fin (windowWidth j k)))
      (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      pv.2 = A.toEuclideanLin pv.1 →
      (l.foldl (fun acc c ↦ mgsStep pHist vHist (truncStart j k + c.1) acc) pv).2 =
        A.toEuclideanLin
          (l.foldl (fun acc c ↦ mgsStep pHist vHist (truncStart j k + c.1) acc) pv).1 := by
    intro l
    induction l with
    | nil => intro pv hpv; exact hpv
    | cons c cs ih =>
      intro pv hpv
      simp only [List.foldl_cons]
      exact ih _ (mgsStep_linear_rel A pHist vHist _ (hhist _ (hmem c)) hpv)
  exact hfold (List.finRange (windowWidth j k)) (pHat₀, vHat₀) hpv₀

private lemma mgsStep_inner_self {pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ}
    (hunit : ‖vHist idx‖ = 1)
    (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ⟪(mgsStep pHist vHist idx pv).2, vHist idx⟫_ℝ = 0 := by
  simp only [mgsStep_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_self_eq_norm_sq, hunit, one_pow, mul_one, sub_self]

private lemma mgsStep_inner_other {pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)}
    {idx other : ℕ} (horth : ⟪vHist idx, vHist other⟫_ℝ = 0)
    {pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hpv : ⟪pv.2, vHist other⟫_ℝ = 0) :
    ⟪(mgsStep pHist vHist idx pv).2, vHist other⟫_ℝ = 0 := by
  simp only [mgsStep_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [hpv, horth, mul_zero, sub_zero]

/-- Windowed Modified Gram--Schmidt produces a vector $\widehat{v}$ orthogonal to all
$v_{j_k}, \dots, v_j$ whenever those vectors are orthonormal. -/
theorem mgsWindow_inner_eq_zero {pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)} {j k : ℕ}
    (horth : IsOrthonormalWindow vHist j k)
    (pHat₀ vHat₀ : EuclideanSpace ℝ (Fin n))
    {i : ℕ} (hi : i ∈ Finset.Icc (truncStart j k) j) :
    ⟪(mgsWindow pHist vHist j k pHat₀ vHat₀).2, vHist i⟫_ℝ = 0 := by
  rw [mgsWindow_def]
  have hmem : ∀ c : Fin (windowWidth j k),
      truncStart j k + c.1 ∈ Finset.Icc (truncStart j k) j := by
    intro c
    have hlt := truncStart_add_lt_succ c.2
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
  have hfold : ∀ (l : List (Fin (windowWidth j k)))
      (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ((∃ c ∈ l, truncStart j k + c.1 = i) ∨ ⟪pv.2, vHist i⟫_ℝ = 0) →
      ⟪(l.foldl (fun acc d ↦ mgsStep pHist vHist (truncStart j k + d.1) acc) pv).2,
        vHist i⟫_ℝ = 0 := by
    intro l
    induction l with
    | nil =>
      intro pv h
      rcases h with ⟨_, hc, _⟩ | h0
      · cases hc
      · exact h0
    | cons d ds ih =>
      intro pv h
      simp only [List.foldl_cons]
      refine ih _ ?_
      by_cases hdi : truncStart j k + d.1 = i
      · right
        rw [← hdi]
        exact mgsStep_inner_self (horth.1 _ (hmem d)) pv
      · rcases h with ⟨c, hc, hci⟩ | h0
        · rcases List.mem_cons.mp hc with rfl | hds
          · exact absurd hci hdi
          · left; exact ⟨c, hds, hci⟩
        · right
          exact mgsStep_inner_other (horth.2 _ (hmem d) _ hi hdi) h0
  obtain ⟨hi_lo, hi_hi⟩ := Finset.mem_Icc.mp hi
  have hc_lt : i - truncStart j k < windowWidth j k := by
    rw [windowWidth_def]; omega
  let c₀ : Fin (windowWidth j k) := ⟨i - truncStart j k, hc_lt⟩
  have hc₀_eq : truncStart j k + c₀.1 = i := Nat.add_sub_of_le hi_lo
  exact hfold (List.finRange (windowWidth j k)) (pHat₀, vHat₀)
    (Or.inl ⟨c₀, List.mem_finRange c₀, hc₀_eq⟩)

end ModifiedGramSchmidt

section Algorithms

variable {n : ℕ}

/-- Inner solver subroutine $\mathcal{SR}_j(r_j, J_f(x_j))$ in `nlKrylov(k)` (`alg:nlKrylovSR`). -/
abbrev InnerSubroutine (n : ℕ) :=
  ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n)

/-- State of an `nlKrylov(k)` iteration at outer step `step = j`. -/
structure NlKrylovState (n : ℕ) where
  /-- Outer iteration index $j$. -/
  step : ℕ
  /-- Current iterate $x_j \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual $r_j \in \mathbb{R}^n$. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- History of search directions $p_0, \dots, p_j$. -/
  pHist : ℕ → EuclideanSpace ℝ (Fin n)
  /-- History of mapped directions $v_0, \dots, v_j$. -/
  vHist : ℕ → EuclideanSpace ℝ (Fin n)

/-- Initialization ($j = 0$) of `nlKrylov(k)` (`alg:nlKrylovSR`, lines 1–3). -/
noncomputable def nlKrylovInit (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (x₀ : EuclideanSpace ℝ (Fin n)) : NlKrylovState n :=
  let r₀ := -f x₀
  let pHat := sr 0 r₀ (Jf x₀)
  let vHat := (Jf x₀).toEuclideanLin pHat
  let pv := normalizeDirection (pHat, vHat)
  { step := 0
    x := x₀
    r := r₀
    pHist := fun _ ↦ pv.1
    vHist := fun _ ↦ pv.2 }

/-- Single outer step $j \mapsto j + 1$ of `nlKrylov(k)` (`alg:nlKrylovSR`, lines 5–12). -/
noncomputable def nlKrylovStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (st : NlKrylovState n) : NlKrylovState n :=
  let j := st.step
  let Vj := windowMatrix st.vHist j k
  let Pj := windowMatrix st.pHist j k
  let yj := Vjᵀ.toEuclideanLin st.r
  let xNext := st.x + Pj.toEuclideanLin yj
  let rNext := -f xNext
  let pHat₀ := sr (j + 1) rNext (Jf xNext)
  let vHat₀ := (Jf xNext).toEuclideanLin pHat₀
  let pv := normalizeDirection (mgsWindow st.pHist st.vHist j k pHat₀ vHat₀)
  { step := j + 1
    x := xNext
    r := rNext
    pHist := Function.update st.pHist (j + 1) pv.1
    vHist := Function.update st.vHist (j + 1) pv.2 }

/-- Sequence of `nlKrylov(k)` states $\{s_j\}_{j \ge 0}$ generated from $x_0$. -/
noncomputable def nlKrylovRun (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → NlKrylovState n
  | 0 => nlKrylovInit f Jf sr x₀
  | j + 1 => nlKrylovStep f Jf sr k (nlKrylovRun f Jf sr k x₀ j)

/-- Definitional base case of `nlKrylovRun`. -/
@[simp, grind =] theorem nlKrylovRun_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nlKrylovRun f Jf sr k x₀ 0 = nlKrylovInit f Jf sr x₀ := rfl

/-- Definitional step equation of `nlKrylovRun`. -/
@[simp, grind =] theorem nlKrylovRun_succ
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    nlKrylovRun f Jf sr k x₀ (j + 1) =
      nlKrylovStep f Jf sr k (nlKrylovRun f Jf sr k x₀ j) := rfl

/-- Step counter invariant `(nlKrylovRun f Jf sr k x₀ j).step = j`. -/
@[simp, grind =] theorem nlKrylovRun_step
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlKrylovRun f Jf sr k x₀ j).step = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [nlKrylovStep, ih]

/-- Residual invariant `(nlKrylovRun f Jf sr k x₀ j).r = -f (nlKrylovRun f Jf sr k x₀ j).x`. -/
@[simp, grind =] theorem nlKrylovRun_r
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlKrylovRun f Jf sr k x₀ j).r = -f (nlKrylovRun f Jf sr k x₀ j).x := by
  induction j with
  | zero => rfl
  | succ j _ => rfl

/-- History stability: for $i \le j$, `pHist` and `vHist` at index $i$ are unchanged
after step $j$. -/
theorem nlKrylovRun_hist_eq_of_le
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    {i j : ℕ} (hij : i ≤ j) :
    (nlKrylovRun f Jf sr k x₀ j).pHist i = (nlKrylovRun f Jf sr k x₀ i).pHist i ∧
    (nlKrylovRun f Jf sr k x₀ j).vHist i = (nlKrylovRun f Jf sr k x₀ i).vHist i := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hij
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    rcases Nat.of_le_succ hij with hle | rfl
    · have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hle)
      simp only [nlKrylovRun_succ, nlKrylovStep, nlKrylovRun_step, Function.update_of_ne hne]
      exact ih hle
    · exact ⟨rfl, rfl⟩

/-- Trivial subroutine $\mathcal{SR}_j(r, J) = r$ defining `nlGCR(k)` (`alg:nlGCR`). -/
def nlGCRSubroutine : InnerSubroutine n := fun _ r _ ↦ r

/-- `nlGCR(k)` iteration sequence (`alg:nlGCR`), recovered as `nlKrylov` with `nlGCRSubroutine`. -/
noncomputable def nlGCRRun (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → NlKrylovState n :=
  nlKrylovRun f Jf nlGCRSubroutine k x₀

/-- Linear `GCR(k)` initialization (`alg:GCR`, lines 1–3) for $A x = b$. -/
noncomputable def linearGCRInit (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n)) :
    NlKrylovState n :=
  let r₀ := b - A.toEuclideanLin x₀
  let pv := normalizeDirection (r₀, A.toEuclideanLin r₀)
  { step := 0
    x := x₀
    r := r₀
    pHist := fun _ ↦ pv.1
    vHist := fun _ ↦ pv.2 }

/-- Linear `GCR(k)` step (`alg:GCR`, lines 5–12) updating along the newest direction $(p_j, v_j)$
with $\alpha_j = \langle v_j, r_j \rangle$. -/
noncomputable def linearGCRStep (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (st : NlKrylovState n) :
    NlKrylovState n :=
  let j := st.step
  let pj := st.pHist j
  let vj := st.vHist j
  let αj := ⟪vj, st.r⟫_ℝ
  let xNext := st.x + αj • pj
  let rNext := st.r - αj • vj
  let pv := normalizeDirection (mgsWindow st.pHist st.vHist j k rNext (A.toEuclideanLin rNext))
  { step := j + 1
    x := xNext
    r := rNext
    pHist := Function.update st.pHist (j + 1) pv.1
    vHist := Function.update st.vHist (j + 1) pv.2 }

/-- Linear `GCR(k)` state sequence (`alg:GCR`) for $A x = b$. -/
noncomputable def linearGCRRun (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → NlKrylovState n
  | 0 => linearGCRInit A b x₀
  | j + 1 => linearGCRStep A k (linearGCRRun A b k x₀ j)

/-- Jacobian model error matrix $W_j = J_f(x_j) P_j - V_j \in \mathbb{R}^{n \times n_j}$
(`eq:errormatrix`). -/
def jacobianErrorMatrix (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ) :
    Matrix (Fin n) (Fin (windowWidth j k)) ℝ :=
  Jf x * windowMatrix pHist j k - windowMatrix vHist j k

/-- Definitional expansion of `jacobianErrorMatrix`. -/
theorem jacobianErrorMatrix_def (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ) :
    jacobianErrorMatrix Jf x pHist vHist j k =
      Jf x * windowMatrix pHist j k - windowMatrix vHist j k := rfl

end Algorithms

section Invariants

variable {n : ℕ}

private lemma nlKrylovStep_vHist_of_step_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (st : NlKrylovState n) {j : ℕ} (hs : st.step = j) :
    (nlKrylovStep f Jf sr k st).vHist =
      let xNext := st.x + (windowMatrix st.pHist j k).toEuclideanLin
        ((windowMatrix st.vHist j k)ᵀ.toEuclideanLin st.r)
      let rNext := -f xNext
      let pHat := sr (j + 1) rNext (Jf xNext)
      let vHat := (Jf xNext).toEuclideanLin pHat
      Function.update st.vHist (j + 1)
        (normalizeDirection (mgsWindow st.pHist st.vHist j k pHat vHat)).2 := by
  cases hs; rfl

/-- Whenever the unnormalized MGS directions $\widehat{v}_m$ are nonzero up to step $j$, the
windowed basis $V_j$ of `nlKrylov(k)` has orthonormal columns (`IsOrthonormalWindow`,
so $V_j^T V_j = I_{n_j}$). -/
theorem nlKrylovRun_orthonormalWindow
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (hnz0 : (Jf x₀).toEuclideanLin (sr 0 (-f x₀) (Jf x₀)) ≠ 0)
    (hnz : ∀ m < j,
      let st := nlKrylovRun f Jf sr k x₀ m
      let xNext := st.x + (windowMatrix st.pHist m k).toEuclideanLin
        ((windowMatrix st.vHist m k)ᵀ.toEuclideanLin st.r)
      let rNext := -f xNext
      let pHat := sr (m + 1) rNext (Jf xNext)
      let vHat := (Jf xNext).toEuclideanLin pHat
      (mgsWindow st.pHist st.vHist m k pHat vHat).2 ≠ 0) :
    IsOrthonormalWindow (nlKrylovRun f Jf sr k x₀ j).vHist j k := by
  induction j with
  | zero =>
    refine ⟨fun i _ ↦ ?_, fun i₁ hi₁ i₂ hi₂ hne ↦ ?_⟩
    · exact norm_normalizeDirection_snd hnz0
    · have h₁ : i₁ = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Icc.mp hi₁).2
      have h₂ : i₂ = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Icc.mp hi₂).2
      exact absurd (h₁.trans h₂.symm) hne
  | succ j ih =>
    have ihj := ih fun m hm ↦ hnz m (Nat.lt_succ_of_lt hm)
    have hnzj := hnz j (Nat.lt_succ_self j)
    dsimp only at hnzj
    set st := nlKrylovRun f Jf sr k x₀ j
    set xNext := st.x + (windowMatrix st.pHist j k).toEuclideanLin
      ((windowMatrix st.vHist j k)ᵀ.toEuclideanLin st.r)
    set rNext := -f xNext
    set pHat := sr (j + 1) rNext (Jf xNext)
    set vHat := (Jf xNext).toEuclideanLin pHat
    set mgs := mgsWindow st.pHist st.vHist j k pHat vHat
    have hv_upd : (nlKrylovRun f Jf sr k x₀ (j + 1)).vHist =
        Function.update st.vHist (j + 1) (normalizeDirection mgs).2 :=
      nlKrylovStep_vHist_of_step_eq f Jf sr k st (nlKrylovRun_step f Jf sr k x₀ j)
    have hsub : Finset.Icc (truncStart (j + 1) k) j ⊆ Finset.Icc (truncStart j k) j := by
      intro i hi
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨(truncStart_mono_left (Nat.le_succ j) k).trans hlo, hhi⟩
    have horth_next : ∀ i ∈ Finset.Icc (truncStart j k) j,
        ⟪(normalizeDirection mgs).2, st.vHist i⟫_ℝ = 0 := by
      intro i hi
      rw [normalizeDirection_def, inner_smul_left, RCLike.conj_to_real,
        mgsWindow_inner_eq_zero ihj pHat vHat hi, mul_zero]
    rw [hv_upd]
    refine ⟨fun i hi ↦ ?_, fun i₁ hi₁ i₂ hi₂ hne ↦ ?_⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
      by_cases hij : i = j + 1
      · subst hij
        rw [Function.update_self]
        exact norm_normalizeDirection_snd hnzj
      · rw [Function.update_of_ne hij]
        exact ihj.1 i (hsub (Finset.mem_Icc.mpr ⟨hlo, by omega⟩))
    · obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Icc.mp hi₁
      obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Icc.mp hi₂
      by_cases h₁ : i₁ = j + 1
      · subst h₁
        have h₂ : i₂ ≠ j + 1 := Ne.symm hne
        rw [Function.update_self, Function.update_of_ne h₂]
        exact horth_next i₂ (hsub (Finset.mem_Icc.mpr ⟨hlo₂, by omega⟩))
      · rw [Function.update_of_ne h₁]
        by_cases h₂ : i₂ = j + 1
        · subst h₂
          rw [Function.update_self, real_inner_comm]
          exact horth_next i₁ (hsub (Finset.mem_Icc.mpr ⟨hlo₁, by omega⟩))
        · rw [Function.update_of_ne h₂]
          exact ihj.2 i₁ (hsub (Finset.mem_Icc.mpr ⟨hlo₁, by omega⟩))
            i₂ (hsub (Finset.mem_Icc.mpr ⟨hlo₂, by omega⟩)) hne

/-- On an affine system $f(x) = A x - b$ with constant Jacobian $J_f(x) = A$, every step of
`nlKrylov(k)` maintains $v_i = A p_i$ across the active window, so the Jacobian model error
matrix vanishes identically: $W_j = A P_j - V_j = 0$. -/
theorem nlKrylovRun_jacobianErrorMatrix_eq_zero_of_affine
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let st := nlKrylovRun (fun x ↦ A.toEuclideanLin x - b) (fun _ ↦ A) sr k x₀ j
    jacobianErrorMatrix (fun _ ↦ A) st.x st.pHist st.vHist j k = 0 := by
  have hrel : ∀ m : ℕ, ∀ i ≤ m,
      (nlKrylovRun (fun x ↦ A.toEuclideanLin x - b) (fun _ ↦ A) sr k x₀ m).vHist i =
        A.toEuclideanLin
          ((nlKrylovRun (fun x ↦ A.toEuclideanLin x - b) (fun _ ↦ A) sr k x₀ m).pHist i) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      simp [nlKrylovInit, normalizeDirection_def, map_smul]
    | succ m ih =>
      intro i hi
      rcases Nat.of_le_succ hi with hle | rfl
      · have hne : i ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hle)
        simp only [nlKrylovRun_succ, nlKrylovStep, nlKrylovRun_step, Function.update_of_ne hne]
        exact ih i hle
      · simp only [nlKrylovRun_succ, nlKrylovStep, nlKrylovRun_step, Function.update_self,
          normalizeDirection_def, map_smul]
        congr 1
        refine mgsWindow_linear_rel A _ _ m k (fun idx hidx ↦ ?_) rfl
        exact ih idx (Finset.mem_Icc.mp hidx).2
  ext r c
  have hc : truncStart j k + c.1 ≤ j := by
    have hlt := truncStart_add_lt_succ c.2
    omega
  have hcol := hrel j (truncStart j k + c.1) hc
  have hcol_r := congrFun (congrArg WithLp.ofLp hcol) r
  simpa [jacobianErrorMatrix_def, Matrix.mul_apply, toEuclideanLin_coord,
    sub_eq_zero] using hcol_r.symm

/-- Matrix product compatibility with `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {n m l : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext r
  simp only [toEuclideanLin_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- When `r` is orthogonal to all earlier window columns $v_{j_k}, \dots, v_{m-1}$, the
windowed projection $P_m V_m^T r$ collapses to $\langle v_m, r \rangle p_m$. -/
theorem toEuclideanLin_windowMatrix_last {n : ℕ}
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (m k : ℕ) (hk : 1 ≤ k)
    (r : EuclideanSpace ℝ (Fin n))
    (hrorth : ∀ i ∈ Finset.Icc (truncStart m k) m, i < m → ⟪vHist i, r⟫_ℝ = 0) :
    (windowMatrix pHist m k).toEuclideanLin ((windowMatrix vHist m k)ᵀ.toEuclideanLin r) =
      ⟪vHist m, r⟫_ℝ • pHist m := by
  rw [toEuclideanLin_windowMatrix_transpose_apply]
  have hw_pos := windowWidth_pos hk m
  have hlast : truncStart m k + (windowWidth m k - 1) = m := by
    rw [windowWidth_def, truncStart_def]; omega
  generalize windowWidth m k = W at hw_pos hlast
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw_pos)
  change truncStart m k + w = m at hlast
  rw [Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin w,
      ⟪vHist (truncStart m k + i.castSucc.1), r⟫_ℝ • pHist (truncStart m k + i.castSucc.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_lt : truncStart m k + i.1 < m := by omega
    have hi_mem : truncStart m k + i.1 ∈ Finset.Icc (truncStart m k) m :=
      Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.le_of_lt hi_lt⟩
    simp only [Fin.val_castSucc]
    rw [hrorth _ hi_mem hi_lt, zero_smul]
  rw [hzero, zero_add]
  simp only [Fin.val_last, hlast]

/-- Step counter invariant `(linearGCRRun A b k x₀ j).step = j`. -/
@[simp, grind =] theorem linearGCRRun_step {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (linearGCRRun A b k x₀ j).step = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [linearGCRRun, linearGCRStep, ih]

/-- Exact-arithmetic equivalence (`feat:1`, `eq:gcrPalphap`): for $k \ge 1$ and an affine system
$f(x) = A x - b$ with $J_f(x) = A$, `nlGCR(k)` and linear `GCR(k)` generate identical iterates,
residuals, and direction histories ($P_j y_j = \langle v_j, r_j \rangle p_j$ and
$r_{j+1} = r_j - \langle v_j, r_j \rangle v_j$). -/
theorem nlGCRRun_eq_linearGCRRun_of_affine
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (hnz0 : A.toEuclideanLin (b - A.toEuclideanLin x₀) ≠ 0)
    (hnz : ∀ m < j,
      let st := linearGCRRun A b k x₀ m
      let rNext := st.r - ⟪st.vHist m, st.r⟫_ℝ • st.vHist m
      (mgsWindow st.pHist st.vHist m k rNext (A.toEuclideanLin rNext)).2 ≠ 0) :
    nlGCRRun (fun x ↦ A.toEuclideanLin x - b) (fun _ ↦ A) k x₀ j =
      linearGCRRun A b k x₀ j := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ A.toEuclideanLin x - b
  let Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ A
  have hr₀ : -f x₀ = b - A.toEuclideanLin x₀ := by simp [f, neg_sub]
  have hmain : ∀ m ≤ j,
      nlGCRRun f Jf k x₀ m = linearGCRRun A b k x₀ m ∧
      (∀ i ∈ Finset.Icc (truncStart m k) m,
        i < m → ⟪(linearGCRRun A b k x₀ m).vHist i, (linearGCRRun A b k x₀ m).r⟫_ℝ = 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · intro _
        refine ⟨?_, fun i hi hlt ↦ by obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hi; omega⟩
        dsimp only [nlGCRRun, nlKrylovRun_zero, nlKrylovInit, linearGCRRun, linearGCRInit,
          nlGCRSubroutine]
        simp only [hr₀, Jf]
      · intro hmj
        obtain ⟨ih_st, ih_rorth⟩ := ih m (Nat.lt_succ_self m) (Nat.le_of_succ_le hmj)
        have ih_st' : nlKrylovRun f Jf nlGCRSubroutine k x₀ m = linearGCRRun A b k x₀ m := ih_st
        have horth_m : IsOrthonormalWindow (linearGCRRun A b k x₀ m).vHist m k := by
          rw [← ih_st']
          refine nlKrylovRun_orthonormalWindow f Jf nlGCRSubroutine k x₀ m ?_ fun l hl ↦ ?_
          · simpa [nlGCRSubroutine, hr₀, Jf] using hnz0
          · have hl_lt_succ : l < m + 1 := Nat.lt_succ_of_lt hl
            have hl_le_j : l ≤ j := Nat.le_of_lt (hl_lt_succ.trans_le hmj)
            obtain ⟨ihl_st, ihl_rorth⟩ := ih l hl_lt_succ hl_le_j
            have ihl_st' : nlKrylovRun f Jf nlGCRSubroutine k x₀ l = linearGCRRun A b k x₀ l :=
              ihl_st
            have hstep_l :
                -f ((linearGCRRun A b k x₀ l).x +
                  (windowMatrix (linearGCRRun A b k x₀ l).pHist l k).toEuclideanLin
                    ((windowMatrix (linearGCRRun A b k x₀ l).vHist l k)ᵀ.toEuclideanLin
                      (linearGCRRun A b k x₀ l).r)) =
                (linearGCRRun A b k x₀ l).r -
                  ⟪(linearGCRRun A b k x₀ l).vHist l, (linearGCRRun A b k x₀ l).r⟫_ℝ •
                    (linearGCRRun A b k x₀ l).vHist l := by
              set stl := linearGCRRun A b k x₀ l
              have hW :=
                nlKrylovRun_jacobianErrorMatrix_eq_zero_of_affine A b nlGCRSubroutine k x₀ l
              dsimp only at hW
              rw [ihl_st'] at hW
              have hAP : A.toEuclideanLin ((windowMatrix stl.pHist l k).toEuclideanLin
                  ((windowMatrix stl.vHist l k)ᵀ.toEuclideanLin stl.r)) =
                  (windowMatrix stl.vHist l k).toEuclideanLin
                    ((windowMatrix stl.vHist l k)ᵀ.toEuclideanLin stl.r) := by
                have hmul : A * windowMatrix stl.pHist l k = windowMatrix stl.vHist l k :=
                  sub_eq_zero.mp hW
                rw [← toEuclideanLin_mul_apply, hmul]
              have hsum :=
                toEuclideanLin_windowMatrix_last stl.vHist stl.vHist l k hk stl.r ihl_rorth
              have hrl : stl.r = -(A.toEuclideanLin stl.x - b) := by
                rw [← ihl_st']; exact nlKrylovRun_r f Jf nlGCRSubroutine k x₀ l
              dsimp only [f]
              rw [map_add, hAP, hsum]
              rw [show -(A.toEuclideanLin stl.x + ⟪stl.vHist l, stl.r⟫_ℝ • stl.vHist l - b) =
                  -(A.toEuclideanLin stl.x - b) - ⟪stl.vHist l, stl.r⟫_ℝ • stl.vHist l by abel,
                ← hrl]
            dsimp only
            rw [ihl_st', hstep_l]
            simpa [nlGCRSubroutine, Jf] using hnz l (Nat.lt_of_lt_of_le hl (Nat.le_of_succ_le hmj))
        set stm := linearGCRRun A b k x₀ m
        have hW_m := nlKrylovRun_jacobianErrorMatrix_eq_zero_of_affine A b nlGCRSubroutine k x₀ m
        dsimp only at hW_m
        rw [ih_st'] at hW_m
        have hAP_m : A.toEuclideanLin ((windowMatrix stm.pHist m k).toEuclideanLin
            ((windowMatrix stm.vHist m k)ᵀ.toEuclideanLin stm.r)) =
            (windowMatrix stm.vHist m k).toEuclideanLin
              ((windowMatrix stm.vHist m k)ᵀ.toEuclideanLin stm.r) := by
          have hmul : A * windowMatrix stm.pHist m k = windowMatrix stm.vHist m k :=
            sub_eq_zero.mp hW_m
          rw [← toEuclideanLin_mul_apply, hmul]
        have hPy := toEuclideanLin_windowMatrix_last stm.pHist stm.vHist m k hk stm.r ih_rorth
        have hVy := toEuclideanLin_windowMatrix_last stm.vHist stm.vHist m k hk stm.r ih_rorth
        have hrm : stm.r = -f stm.x := by
          rw [← ih_st']; exact nlKrylovRun_r f Jf nlGCRSubroutine k x₀ m
        have hstep_num : stm.step = m := linearGCRRun_step A b k x₀ m
        have hr_eq : -f (stm.x + ⟪stm.vHist m, stm.r⟫_ℝ • stm.pHist m) =
            stm.r - ⟪stm.vHist m, stm.r⟫_ℝ • stm.vHist m := by
          have hlin : -(A.toEuclideanLin (stm.x + ⟪stm.vHist m, stm.r⟫_ℝ • stm.pHist m) - b) =
              -(A.toEuclideanLin stm.x - b) -
                A.toEuclideanLin ((windowMatrix stm.pHist m k).toEuclideanLin
                  ((windowMatrix stm.vHist m k)ᵀ.toEuclideanLin stm.r)) := by
            rw [hPy, map_add]; abel
          rw [show f (stm.x + ⟪stm.vHist m, stm.r⟫_ℝ • stm.pHist m) =
              A.toEuclideanLin (stm.x + ⟪stm.vHist m, stm.r⟫_ℝ • stm.pHist m) - b from rfl,
            hlin, ← hrm, hAP_m, hVy]
        have hx_eq : stm.x + (windowMatrix stm.pHist stm.step k).toEuclideanLin
            ((windowMatrix stm.vHist stm.step k)ᵀ.toEuclideanLin stm.r) =
            stm.x + ⟪stm.vHist stm.step, stm.r⟫_ℝ • stm.pHist stm.step := by
          generalize stm.step = s at hstep_num
          cases hstep_num
          rw [hPy]
        have hstep_eq : nlGCRRun f Jf k x₀ (m + 1) = linearGCRRun A b k x₀ (m + 1) := by
          dsimp only [nlGCRRun, nlKrylovRun_succ, linearGCRRun]
          rw [ih_st']
          dsimp only [nlKrylovStep, nlGCRSubroutine, linearGCRStep]
          rw [NlKrylovState.mk.injEq]
          refine ⟨rfl, hx_eq, ?_, ?_, ?_⟩
          · rw [hx_eq]
            generalize stm.step = s at hstep_num
            cases hstep_num
            exact hr_eq
          · congr 1
            rw [hx_eq]
            generalize stm.step = s at hstep_num
            cases hstep_num
            dsimp only [Jf]
            rw [hr_eq]
          · congr 1
            rw [hx_eq]
            generalize stm.step = s at hstep_num
            cases hstep_num
            dsimp only [Jf]
            rw [hr_eq]
        refine ⟨hstep_eq, fun i hi hilt ↦ ?_⟩
        obtain ⟨hlo, _⟩ := Finset.mem_Icc.mp hi
        have hi_le_m : i ≤ m := Nat.le_of_lt_succ hilt
        have hi_mem_m : i ∈ Finset.Icc (truncStart m k) m :=
          Finset.mem_Icc.mpr ⟨(truncStart_mono_left (Nat.le_succ m) k).trans hlo, hi_le_m⟩
        have hne_succ : i ≠ m + 1 := Nat.ne_of_lt hilt
        have hvr_step : (linearGCRRun A b k x₀ (m + 1)).vHist i = stm.vHist i ∧
            (linearGCRRun A b k x₀ (m + 1)).r =
              stm.r - ⟪stm.vHist m, stm.r⟫_ℝ • stm.vHist m := by
          dsimp only [linearGCRRun, linearGCRStep]
          change Function.update stm.vHist (stm.step + 1) _ i = stm.vHist i ∧
            stm.r - ⟪stm.vHist stm.step, stm.r⟫_ℝ • stm.vHist stm.step =
              stm.r - ⟪stm.vHist m, stm.r⟫_ℝ • stm.vHist m
          rw [hstep_num, Function.update_of_ne hne_succ]
          exact ⟨rfl, rfl⟩
        rw [hvr_step.1, hvr_step.2, inner_sub_right, inner_smul_right]
        by_cases him : i = m
        · subst him
          rw [real_inner_self_eq_norm_sq, horth_m.1 i hi_mem_m, one_pow, mul_one, sub_self]
        · have hm_mem : m ∈ Finset.Icc (truncStart m k) m :=
            Finset.mem_Icc.mpr ⟨by rw [truncStart_def]; omega, le_rfl⟩
          rw [ih_rorth i hi_mem_m (Nat.lt_of_le_of_ne hi_le_m him),
            horth_m.2 i hi_mem_m m hm_mem him, mul_zero, sub_zero]
  exact (hmain j le_rfl).1

end Invariants

end Papers.arxiv_2511_14713

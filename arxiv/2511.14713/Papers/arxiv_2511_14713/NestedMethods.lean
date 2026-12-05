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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2511_14713.Framework

import Mathlib.Tactic.Ring

/-!
# Nested Nonlinear Krylov Methods: `nlGMRESR`, `nlGCRO`, and `nlLGMRESO`

Formalizes the three nested Krylov specializations of the `nlKrylov(k)` framework under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `nlGMRESR(m, k)`: inner $m$-step GMRES solver on $J_f(x_{j+1}) \widehat{p} = r_{j+1}$;
- `nlGCRO(m, k)`: deflated operator $A^{\perp V} = (I - V V^T) A$, deflated residual
  $\widetilde{r} = (I - V V^T) r$, inner deflated GMRES solve, and low-rank recovery of
  $(p_{j+1}, v_{j+1})$;
- `AGMRES(m, k)` and `nlLGMRESO(m, k)`: augmented Krylov subspace
  $\mathcal{K}_{m_s}(A, r_0) \oplus \mathcal{R}(P)$, minimal-residual augmented GMRES iterate,
  block-augmented Arnoldi relation in the linear case, and outer-orthogonalized `nlLGMRESO(m, k)`;
- Table 1 per-step function-evaluation and inner-product operation counts and comparative
  identities.

## Main declarations

- `Papers.arxiv_2511_14713.nlGMRESRSubroutine`, `Papers.arxiv_2511_14713.nlGMRESRRun`,
  `Papers.arxiv_2511_14713.nlGMRESRSubroutine_mem_krylovSubspace`,
  `Papers.arxiv_2511_14713.nlGMRESRRun_orthonormalWindow`.
- `Papers.arxiv_2511_14713.deflatedMatrix`, `Papers.arxiv_2511_14713.deflatedResidual`,
  `Papers.arxiv_2511_14713.deflatedResidual_eq_self_of_orth`,
  `Papers.arxiv_2511_14713.deflatedMatrix_orth_of_orthonormal`,
  `Papers.arxiv_2511_14713.nlGCROSubroutine`, `Papers.arxiv_2511_14713.nlGCRORun`,
  `Papers.arxiv_2511_14713.nlGCRORun_orthonormalWindow`,
  `Papers.arxiv_2511_14713.gcro_lowRank_v_recovery`,
  `Papers.arxiv_2511_14713.gcro_lowRank_p_recovery`.
- `Papers.arxiv_2511_14713.augmentedSubspace`, `Papers.arxiv_2511_14713.agmresIterate`,
  `Papers.arxiv_2511_14713.agmresIterate_sub_mem_augmentedSubspace`,
  `Papers.arxiv_2511_14713.agmresIterate_isLeast_norm_residual`,
  `Papers.arxiv_2511_14713.augmented_arnoldi_of_linear`,
  `Papers.arxiv_2511_14713.nlLGMRESOSubroutine`, `Papers.arxiv_2511_14713.nlLGMRESORun`,
  `Papers.arxiv_2511_14713.nlLGMRESORun_orthonormalWindow`.
- `Papers.arxiv_2511_14713.nlGCRFevals`, `Papers.arxiv_2511_14713.nlGMRESRFevals`,
  `Papers.arxiv_2511_14713.nlGCROFevals`, `Papers.arxiv_2511_14713.nlLGMRESFevals`,
  `Papers.arxiv_2511_14713.nlGCRInnerProds`, `Papers.arxiv_2511_14713.nlGMRESRInnerProds`,
  `Papers.arxiv_2511_14713.nlGCROInnerProds`, `Papers.arxiv_2511_14713.nlLGMRESInnerProds`.

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

- `\label{alg:nlGMRESR}`, `\eqref{eq:SRgmresr}`: `nlGMRESRSubroutine`, `nlGMRESRRun`,
  `nlGMRESRSubroutine_mem_krylovSubspace`, `nlGMRESRRun_orthonormalWindow`.
- `\label{alg:nlGCRO}`, `\eqref{eq:gcrosolve}`, `\eqref{eq:SRgcro}`: `deflatedMatrix`,
  `deflatedResidual`, `deflatedResidual_eq_self_of_orth`, `deflatedMatrix_orth_of_orthonormal`,
  `nlGCROSubroutine`, `nlGCRORun`, `nlGCRORun_orthonormalWindow`.
- `\eqref{eq:gcrov}`, `\eqref{eq:gcrop}`: `gcro_lowRank_v_recovery`, `gcro_lowRank_p_recovery`.
- `\label{alg:AGMRES}`, `\eqref{eq:augment}`, `\eqref{eq:SRlgmres}`:
  `augmentedSubspace`, `agmresIterate`, `agmresIterate_sub_mem_augmentedSubspace`,
  `agmresIterate_isLeast_norm_residual`, `augmented_arnoldi_of_linear`,
  `nlLGMRESOSubroutine`, `nlLGMRESORun`, `nlLGMRESORun_orthonormalWindow`.
- `\label{tab:nlkrylov_update}`: `nlGCRFevals`, `nlGMRESRFevals`, `nlGCROFevals`,
  `nlLGMRESFevals`, `nlGCRInnerProds`, `nlGMRESRInnerProds`, `nlGCROInnerProds`,
  `nlLGMRESInnerProds`, `nlGCROFevals_eq`, `nlLGMRESFevals_eq_add`, `nlGCROInnerProds_eq_add`,
  `nlLGMRESInnerProds_eq_nlGMRESR`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open scoped InnerProductSpace Matrix

private lemma inv_toEuclideanLin_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin n)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

private lemma nlKrylovStep_congr_sr {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr₁ sr₂ : InnerSubroutine n) (k : ℕ) (st : NlKrylovState n)
    (hsr : sr₁ (st.step + 1) = sr₂ (st.step + 1)) :
    nlKrylovStep f Jf sr₁ k st = nlKrylovStep f Jf sr₂ k st := by
  have h1 : nlKrylovStep f Jf sr₁ k st = nlKrylovStep f Jf (fun _ ↦ sr₁ (st.step + 1)) k st := rfl
  have h2 : nlKrylovStep f Jf sr₂ k st = nlKrylovStep f Jf (fun _ ↦ sr₂ (st.step + 1)) k st := rfl
  rw [h1, h2, hsr]

section NlGMRESR

variable {n : ℕ}

/-- Inner GMRES($m$) solver subroutine $\mathcal{SR}_{j+1}(r, J) = \texttt{GMRES}(J, r, m)$
defining `nlGMRESR(m, k)` (`eq:SRgmresr`, `alg:nlGMRESR`). -/
noncomputable def nlGMRESRSubroutine (m : ℕ) : InnerSubroutine n :=
  fun _ r J ↦ J.gmresIterate r 0 m

/-- Definitional expansion of `nlGMRESRSubroutine`. -/
theorem nlGMRESRSubroutine_def (m : ℕ) :
    nlGMRESRSubroutine (n := n) m = fun _ r J ↦ J.gmresIterate r 0 m := rfl

/-- Evaluation of `nlGMRESRSubroutine` at index `idx`, residual `r`, and Jacobian `J`. -/
@[simp, grind =] theorem nlGMRESRSubroutine_apply (m idx : ℕ) (r : EuclideanSpace ℝ (Fin n))
    (J : Matrix (Fin n) (Fin n) ℝ) :
    nlGMRESRSubroutine m idx r J = J.gmresIterate r 0 m := rfl

/-- For $m = 0$ inner GMRES steps, `nlGMRESRSubroutine 0` returns the zero vector. -/
theorem nlGMRESRSubroutine_zero (idx : ℕ) (r : EuclideanSpace ℝ (Fin n))
    (J : Matrix (Fin n) (Fin n) ℝ) :
    nlGMRESRSubroutine 0 idx r J = 0 := by
  simp [nlGMRESRSubroutine_apply]

/-- When $J$ is nonsingular, the `nlGMRESR(m, k)` inner direction lies in the $m$-dimensional
Krylov subspace $\mathcal{K}_m(J, r)$ (Table 1). -/
theorem nlGMRESRSubroutine_mem_krylovSubspace (m idx : ℕ) (r : EuclideanSpace ℝ (Fin n))
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsUnit J) :
    nlGMRESRSubroutine m idx r J ∈ Module.End.krylovSubspace J.toEuclideanLin r m := by
  have h := Matrix.gmresIterate_sub_mem_krylovSubspace hJ r 0 m
  simpa [nlGMRESRSubroutine_apply] using h

/-- `nlGMRESR(m, k)` outer iteration sequence (`alg:nlGMRESR`), obtained as `nlKrylov(k)`
equipped with `nlGMRESRSubroutine m`. -/
noncomputable def nlGMRESRRun (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → NlKrylovState n :=
  nlKrylovRun f Jf (nlGMRESRSubroutine m) k x₀

/-- Definitional expansion of `nlGMRESRRun`. -/
theorem nlGMRESRRun_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nlGMRESRRun f Jf m k x₀ = nlKrylovRun f Jf (nlGMRESRSubroutine m) k x₀ := rfl

/-- Initial state ($j = 0$) of `nlGMRESR(m, k)`. -/
@[simp, grind =] theorem nlGMRESRRun_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nlGMRESRRun f Jf m k x₀ 0 = nlKrylovInit f Jf (nlGMRESRSubroutine m) x₀ := rfl

/-- Step recurrence $j \mapsto j + 1$ of `nlGMRESR(m, k)`. -/
@[simp, grind =] theorem nlGMRESRRun_succ
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    nlGMRESRRun f Jf m k x₀ (j + 1) =
      nlKrylovStep f Jf (nlGMRESRSubroutine m) k (nlGMRESRRun f Jf m k x₀ j) := rfl

/-- Step counter invariant `(nlGMRESRRun f Jf m k x₀ j).step = j`. -/
@[simp, grind =] theorem nlGMRESRRun_step
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlGMRESRRun f Jf m k x₀ j).step = j :=
  nlKrylovRun_step f Jf (nlGMRESRSubroutine m) k x₀ j

/-- Residual invariant `(nlGMRESRRun f Jf m k x₀ j).r = -f (nlGMRESRRun f Jf m k x₀ j).x`. -/
@[simp, grind =] theorem nlGMRESRRun_r
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlGMRESRRun f Jf m k x₀ j).r = -f (nlGMRESRRun f Jf m k x₀ j).x :=
  nlKrylovRun_r f Jf (nlGMRESRSubroutine m) k x₀ j

/-- Windowed Modified Gram--Schmidt orthonormality (`IsOrthonormalWindow`) for `nlGMRESR(m, k)`. -/
theorem nlGMRESRRun_orthonormalWindow
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (hnz0 : (Jf x₀).toEuclideanLin (nlGMRESRSubroutine m 0 (-f x₀) (Jf x₀)) ≠ 0)
    (hnz : ∀ l < j,
      let st := nlGMRESRRun f Jf m k x₀ l
      let xNext := st.x + (windowMatrix st.pHist l k).toEuclideanLin
        ((windowMatrix st.vHist l k)ᵀ.toEuclideanLin st.r)
      let rNext := -f xNext
      let pHat := nlGMRESRSubroutine m (l + 1) rNext (Jf xNext)
      let vHat := (Jf xNext).toEuclideanLin pHat
      (mgsWindow st.pHist st.vHist l k pHat vHat).2 ≠ 0) :
    IsOrthonormalWindow (nlGMRESRRun f Jf m k x₀ j).vHist j k :=
  nlKrylovRun_orthonormalWindow f Jf (nlGMRESRSubroutine m) k x₀ j hnz0 hnz

/-- Matrix orthonormality $V_j^T V_j = I_{n_j}$ for `nlGMRESR(m, k)`. -/
theorem nlGMRESRRun_windowMatrix_transpose_mul_self
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (hnz0 : (Jf x₀).toEuclideanLin (nlGMRESRSubroutine m 0 (-f x₀) (Jf x₀)) ≠ 0)
    (hnz : ∀ l < j,
      let st := nlGMRESRRun f Jf m k x₀ l
      let xNext := st.x + (windowMatrix st.pHist l k).toEuclideanLin
        ((windowMatrix st.vHist l k)ᵀ.toEuclideanLin st.r)
      let rNext := -f xNext
      let pHat := nlGMRESRSubroutine m (l + 1) rNext (Jf xNext)
      let vHat := (Jf xNext).toEuclideanLin pHat
      (mgsWindow st.pHist st.vHist l k pHat vHat).2 ≠ 0) :
    (windowMatrix (nlGMRESRRun f Jf m k x₀ j).vHist j k)ᵀ *
      windowMatrix (nlGMRESRRun f Jf m k x₀ j).vHist j k = 1 :=
  (nlGMRESRRun_orthonormalWindow f Jf m k x₀ j hnz0 hnz).transpose_mul_self

end NlGMRESR

section NlGCRO

/-- Deflated operator $A^{\perp V} = (I - V V^T) A$ (`eq:gcrosolve`). -/
def deflatedMatrix {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - V * Vᵀ) * A

/-- Definitional expansion of `deflatedMatrix`. -/
theorem deflatedMatrix_def {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    deflatedMatrix V A = (1 - V * Vᵀ) * A := rfl

/-- Deflating against an empty ($s = 0$) basis leaves $A$ unchanged. -/
@[simp, grind =] theorem deflatedMatrix_zero_cols {n : ℕ} (V : Matrix (Fin n) (Fin 0) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    deflatedMatrix V A = A := by
  rw [deflatedMatrix_def]
  have h0 : V * Vᵀ = 0 := by ext i j; simp
  rw [h0, sub_zero, one_mul]

/-- Deflated residual $\widetilde{r} = (I - V V^T) r$ (`eq:gcrosolve`). -/
noncomputable def deflatedResidual {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 - V * Vᵀ).toEuclideanLin r

/-- Definitional expansion of `deflatedResidual`. -/
theorem deflatedResidual_def {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    deflatedResidual V r = (1 - V * Vᵀ).toEuclideanLin r := rfl

/-- Explicit orthogonal projection decomposition $\widetilde{r} = r - V (V^T r)$. -/
theorem deflatedResidual_eq_sub {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    deflatedResidual V r = r - V.toEuclideanLin (Vᵀ.toEuclideanLin r) := by
  simp [deflatedResidual_def, map_sub]

/-- Deflating against an empty ($s = 0$) basis leaves $r$ unchanged. -/
@[simp, grind =] theorem deflatedResidual_zero_cols {n : ℕ} (V : Matrix (Fin n) (Fin 0) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    deflatedResidual V r = r := by
  rw [deflatedResidual_eq_sub]
  have h0 : Vᵀ.toEuclideanLin r = 0 := by ext i; exact Fin.elim0 i
  rw [h0, map_zero, sub_zero]

/-- When $r \perp \mathcal{R}(V)$ (so $V^T r = 0$), $\widetilde{r} = r$ (`eq:gcrosolve`). -/
theorem deflatedResidual_eq_self_of_orth {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    {r : EuclideanSpace ℝ (Fin n)} (horth : Vᵀ.toEuclideanLin r = 0) :
    deflatedResidual V r = r := by
  rw [deflatedResidual_eq_sub, horth, map_zero, sub_zero]

/-- Whenever $V^T V = I_s$, the range of $A^{\perp V} = (I - V V^T) A$ is orthogonal to
$\mathcal{R}(V)$ (`eq:gcrosolve`). -/
theorem deflatedMatrix_orth_of_orthonormal {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (horth : Vᵀ * V = 1) (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Vᵀ.toEuclideanLin ((deflatedMatrix V A).toEuclideanLin x) = 0 := by
  rw [← toEuclideanLin_mul_apply, deflatedMatrix_def]
  have hmat : Vᵀ * ((1 - V * Vᵀ) * A) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, horth,
      Matrix.one_mul, sub_self, Matrix.zero_mul]
  rw [hmat]
  ext i
  simp

/-- Whenever $V^T V = I_s$, the deflated residual $\widetilde{r} = (I - V V^T) r$ is orthogonal
to $\mathcal{R}(V)$. -/
theorem deflatedResidual_orth_of_orthonormal {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (horth : Vᵀ * V = 1) (r : EuclideanSpace ℝ (Fin n)) :
    Vᵀ.toEuclideanLin (deflatedResidual V r) = 0 := by
  rw [deflatedResidual_def, ← toEuclideanLin_mul_apply]
  have hmat : Vᵀ * (1 - V * Vᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, horth, Matrix.one_mul, sub_self]
  rw [hmat]
  ext i
  simp

/-- Inner deflated GMRES($m$) solver subroutine
$\mathcal{SR}_{j+1}(r_{j+1}, J_f(x_{j+1})) =
\texttt{GMRES}(J_f(x_{j+1})^{\perp V_j}, \widetilde{r}_{j+1}, m)$
for `nlGCRO(m, k)` (`eq:SRgcro`, `alg:nlGCRO`). -/
noncomputable def nlGCROSubroutine {n : ℕ} (m k : ℕ) (st : NlKrylovState n) :
    InnerSubroutine n :=
  let Vj := windowMatrix st.vHist st.step k
  fun _ r J ↦ (deflatedMatrix Vj J).gmresIterate (deflatedResidual Vj r) 0 m

/-- Definitional expansion of `nlGCROSubroutine`. -/
theorem nlGCROSubroutine_def {n : ℕ} (m k : ℕ) (st : NlKrylovState n) :
    nlGCROSubroutine m k st =
      let Vj := windowMatrix st.vHist st.step k
      fun _ r J ↦ (deflatedMatrix Vj J).gmresIterate (deflatedResidual Vj r) 0 m := rfl

/-- Evaluation of `nlGCROSubroutine`. -/
@[simp, grind =] theorem nlGCROSubroutine_apply {n : ℕ} (m k : ℕ) (st : NlKrylovState n)
    (idx : ℕ) (r : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ) :
    nlGCROSubroutine m k st idx r J =
      let Vj := windowMatrix st.vHist st.step k
      (deflatedMatrix Vj J).gmresIterate (deflatedResidual Vj r) 0 m := rfl

/-- When $J^{\perp V_j}$ is nonsingular, `nlGCROSubroutine` produces a direction in
$\mathcal{K}_m(J^{\perp V_j}, \widetilde{r})$ (`eq:SRgcro`, Table 1). -/
theorem nlGCROSubroutine_mem_krylovSubspace {n : ℕ} (m k : ℕ) (st : NlKrylovState n)
    (idx : ℕ) (r : EuclideanSpace ℝ (Fin n)) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsUnit (deflatedMatrix (windowMatrix st.vHist st.step k) J)) :
    nlGCROSubroutine m k st idx r J ∈
      Module.End.krylovSubspace
        (deflatedMatrix (windowMatrix st.vHist st.step k) J).toEuclideanLin
        (deflatedResidual (windowMatrix st.vHist st.step k) r) m := by
  have h := Matrix.gmresIterate_sub_mem_krylovSubspace hJ
    (deflatedResidual (windowMatrix st.vHist st.step k) r) 0 m
  simpa [nlGCROSubroutine_apply] using h

/-- `nlGCRO(m, k)` outer iteration sequence (`alg:nlGCRO`), using $m$-step GMRES at $j = 0$ and
deflated inner GMRES `nlGCROSubroutine m k st_j` at each outer step $j \mapsto j + 1$. -/
noncomputable def nlGCRORun {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → NlKrylovState n
  | 0 => nlKrylovInit f Jf (nlGMRESRSubroutine m) x₀
  | j + 1 =>
    let st := nlGCRORun f Jf m k x₀ j
    nlKrylovStep f Jf (nlGCROSubroutine m k st) k st

/-- Initial state ($j = 0$) of `nlGCRO(m, k)`. -/
@[simp, grind =] theorem nlGCRORun_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nlGCRORun f Jf m k x₀ 0 = nlKrylovInit f Jf (nlGMRESRSubroutine m) x₀ := rfl

/-- Step recurrence $j \mapsto j + 1$ of `nlGCRO(m, k)`. -/
@[simp, grind =] theorem nlGCRORun_succ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    nlGCRORun f Jf m k x₀ (j + 1) =
      let st := nlGCRORun f Jf m k x₀ j
      nlKrylovStep f Jf (nlGCROSubroutine m k st) k st := rfl

/-- Step-indexed `InnerSubroutine` realized by `nlGCRO(m, k)` inside `nlKrylov(k)`. -/
noncomputable def nlGCROEffectiveSubroutine {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : InnerSubroutine n :=
  fun idx r J ↦ match idx with
  | 0 => nlGMRESRSubroutine m 0 r J
  | j + 1 => nlGCROSubroutine m k (nlGCRORun f Jf m k x₀ j) (j + 1) r J

/-- `nlGCRO(m, k)` is an exact specialization of `nlKrylovRun` (`alg:nlKrylovSR`, `alg:nlGCRO`). -/
theorem nlGCRORun_eq_nlKrylovRun {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    nlGCRORun f Jf m k x₀ j =
      nlKrylovRun f Jf (nlGCROEffectiveSubroutine f Jf m k x₀) k x₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [nlGCRORun_succ, nlKrylovRun_succ]
    rw [ih]
    refine nlKrylovStep_congr_sr f Jf _ _ k _ ?_
    rw [nlKrylovRun_step, ← ih]
    rfl

/-- Step counter invariant `(nlGCRORun f Jf m k x₀ j).step = j`. -/
@[simp, grind =] theorem nlGCRORun_step {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlGCRORun f Jf m k x₀ j).step = j := by
  rw [nlGCRORun_eq_nlKrylovRun]
  exact nlKrylovRun_step _ _ _ _ _ _

/-- Residual invariant `(nlGCRORun f Jf m k x₀ j).r = -f (nlGCRORun f Jf m k x₀ j).x`. -/
@[simp, grind =] theorem nlGCRORun_r {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlGCRORun f Jf m k x₀ j).r = -f (nlGCRORun f Jf m k x₀ j).x := by
  rw [nlGCRORun_eq_nlKrylovRun]
  exact nlKrylovRun_r _ _ _ _ _ _

/-- Windowed Modified Gram--Schmidt orthonormality (`IsOrthonormalWindow`) for `nlGCRO(m, k)`. -/
theorem nlGCRORun_orthonormalWindow {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (hnz0 : (Jf x₀).toEuclideanLin (nlGMRESRSubroutine m 0 (-f x₀) (Jf x₀)) ≠ 0)
    (hnz : ∀ l < j,
      let st := nlGCRORun f Jf m k x₀ l
      let xNext := st.x + (windowMatrix st.pHist l k).toEuclideanLin
        ((windowMatrix st.vHist l k)ᵀ.toEuclideanLin st.r)
      let rNext := -f xNext
      let pHat := nlGCROSubroutine m k st (l + 1) rNext (Jf xNext)
      let vHat := (Jf xNext).toEuclideanLin pHat
      (mgsWindow st.pHist st.vHist l k pHat vHat).2 ≠ 0) :
    IsOrthonormalWindow (nlGCRORun f Jf m k x₀ j).vHist j k := by
  rw [nlGCRORun_eq_nlKrylovRun]
  refine nlKrylovRun_orthonormalWindow f Jf (nlGCROEffectiveSubroutine f Jf m k x₀) k x₀ j
    hnz0 fun l hl ↦ ?_
  have hst := nlGCRORun_eq_nlKrylovRun f Jf m k x₀ l
  have h := hnz l hl
  dsimp only at h ⊢
  rw [← hst]
  exact h

/-- Low-rank recovery of the unnormalized direction $\widehat{v} = A^{\perp V} Q \gamma =
Q_{\mathrm{next}} (\underline{H} \gamma)$ from the deflated Arnoldi relation
$A^{\perp V} Q = Q_{\mathrm{next}} \underline{H}$ (`eq:gcrov`). -/
theorem gcro_lowRank_v_recovery {n s m : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin m) ℝ)
    (Q_next : Matrix (Fin n) (Fin (m + 1)) ℝ) (H_bar : Matrix (Fin (m + 1)) (Fin m) ℝ)
    (harnoldi : deflatedMatrix V A * Q = Q_next * H_bar)
    (γ : EuclideanSpace ℝ (Fin m)) :
    (deflatedMatrix V A).toEuclideanLin (Q.toEuclideanLin γ) =
      Q_next.toEuclideanLin (H_bar.toEuclideanLin γ) := by
  rw [← toEuclideanLin_mul_apply, harnoldi, toEuclideanLin_mul_apply]

/-- Low-rank recovery of the search direction
$A^{-1} A^{\perp V} Q \gamma = (Q - P (V^T A Q)) \gamma$ when $A$ is nonsingular and
$A P = V$ (`eq:gcrop`). -/
theorem gcro_lowRank_p_recovery {n s m : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (P : Matrix (Fin n) (Fin s) ℝ)
    (hAP : A * P = V) (Q : Matrix (Fin n) (Fin m) ℝ)
    (γ : EuclideanSpace ℝ (Fin m)) :
    A⁻¹.toEuclideanLin ((deflatedMatrix V A).toEuclideanLin (Q.toEuclideanLin γ)) =
      (Q - P * (Vᵀ * A * Q)).toEuclideanLin γ := by
  have hmat : A * (Q - P * (Vᵀ * A * Q)) = deflatedMatrix V A * Q := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc, deflatedMatrix_def, Matrix.sub_mul,
      Matrix.one_mul]
    rw [← Matrix.mul_assoc A P, hAP]
  have hvec : (deflatedMatrix V A).toEuclideanLin (Q.toEuclideanLin γ) =
      A.toEuclideanLin ((Q - P * (Vᵀ * A * Q)).toEuclideanLin γ) := by
    rw [← toEuclideanLin_mul_apply, ← hmat, toEuclideanLin_mul_apply]
  rw [hvec]
  exact (inv_toEuclideanLin_apply hA _).1

end NlGCRO

section AGMRESAndNlLGMRESO

/-- Augmented Krylov subspace $\mathcal{K}_{m_s}(A, r_0) \oplus \mathcal{R}(P)$ used by
`AGMRES(m, k)` and `nlLGMRESO(m, k)` (`sec:addalg`, `tab:nlkrylov_update`). -/
noncomputable def augmentedSubspace {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin s) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Module.End.krylovSubspace A.toEuclideanLin r₀ m_s ⊔ LinearMap.range P.toEuclideanLin

/-- Definitional expansion of `augmentedSubspace`. -/
theorem augmentedSubspace_def {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin s) ℝ) :
    augmentedSubspace A r₀ m_s P =
      Module.End.krylovSubspace A.toEuclideanLin r₀ m_s ⊔ LinearMap.range P.toEuclideanLin := rfl

/-- When the augmentation matrix has $s = 0$ columns, `augmentedSubspace` reduces to the
standard Krylov subspace $\mathcal{K}_{m_s}(A, r_0)$. -/
@[simp, grind =] theorem augmentedSubspace_zero_cols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin 0) ℝ) :
    augmentedSubspace A r₀ m_s P = Module.End.krylovSubspace A.toEuclideanLin r₀ m_s := by
  have hrange : LinearMap.range P.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y = 0 := by ext i; exact Fin.elim0 i
    simp [hy]
  rw [augmentedSubspace_def, hrange, sup_bot_eq]

/-- The Krylov subspace $\mathcal{K}_{m_s}(A, r_0)$ embeds into `augmentedSubspace`. -/
theorem krylovSubspace_le_augmentedSubspace {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin s) ℝ) :
    Module.End.krylovSubspace A.toEuclideanLin r₀ m_s ≤ augmentedSubspace A r₀ m_s P :=
  le_sup_left

/-- The augmentation range $\mathcal{R}(P)$ embeds into `augmentedSubspace`. -/
theorem range_le_augmentedSubspace {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin s) ℝ) :
    LinearMap.range P.toEuclideanLin ≤ augmentedSubspace A r₀ m_s P :=
  le_sup_right

/-- Approximate solution produced by `AGMRES(m, k)` (`alg:AGMRES`) minimizing $\|b - A x\|_2$
over the augmented affine subspace $x_0 + (\mathcal{K}_{m_s}(A, r_0) \oplus \mathcal{R}(P))$. -/
noncomputable def agmresIterate {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin s) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let r₀ := b - A.toEuclideanLin x₀
  x₀ + A⁻¹.toEuclideanLin
    (((augmentedSubspace A r₀ m_s P).map A.toEuclideanLin).starProjection r₀)

/-- Definitional expansion of `agmresIterate`. -/
theorem agmresIterate_def {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin s) ℝ) :
    agmresIterate A b x₀ m_s P =
      x₀ + A⁻¹.toEuclideanLin
        (((augmentedSubspace A (b - A.toEuclideanLin x₀) m_s P).map
          A.toEuclideanLin).starProjection (b - A.toEuclideanLin x₀)) := rfl

/-- When $s = 0$, `agmresIterate` reduces to the standard GMRES iterate
`A.gmresIterate b x₀ m_s`. -/
@[simp, grind =] theorem agmresIterate_zero_cols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin 0) ℝ) :
    agmresIterate A b x₀ m_s P = A.gmresIterate b x₀ m_s := by
  rw [agmresIterate_def, Matrix.gmresIterate_def, augmentedSubspace_zero_cols]

/-- When `IsUnit A`, the `AGMRES` correction `agmresIterate A b x₀ m_s P - x₀` lies in
$\mathcal{K}_{m_s}(A, b - A x_0) \oplus \mathcal{R}(P)$ (`alg:AGMRES`, Table 1). -/
theorem agmresIterate_sub_mem_augmentedSubspace {n s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b x₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ)
    (P : Matrix (Fin n) (Fin s) ℝ) :
    agmresIterate A b x₀ m_s P - x₀ ∈
      augmentedSubspace A (b - A.toEuclideanLin x₀) m_s P := by
  let r₀ := b - A.toEuclideanLin x₀
  let W := (augmentedSubspace A r₀ m_s P).map A.toEuclideanLin
  rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem W r₀) with ⟨u, hu, hu_eq⟩
  have heq : agmresIterate A b x₀ m_s P - x₀ = u := by
    rw [agmresIterate_def, add_sub_cancel_left]
    change A⁻¹.toEuclideanLin (W.starProjection r₀) = u
    rw [← hu_eq, (inv_toEuclideanLin_apply hA u).1]
  exact heq ▸ hu

/-- Minimal-residual optimality of `agmresIterate` (`alg:AGMRES`): when `IsUnit A`,
`agmresIterate A b x₀ m_s P` minimizes $\|b - A x\|_2$ over all
$x \in x_0 + (\mathcal{K}_{m_s}(A, b - A x_0) \oplus \mathcal{R}(P))$. -/
theorem agmresIterate_isLeast_norm_residual {n s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b x₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ)
    (P : Matrix (Fin n) (Fin s) ℝ) :
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
      x - x₀ ∈ augmentedSubspace A r₀ m_s P ∧ t = ‖b - A.toEuclideanLin x‖}
      ‖b - A.toEuclideanLin (agmresIterate A b x₀ m_s P)‖ := by
  intro r₀
  let W := (augmentedSubspace A r₀ m_s P).map A.toEuclideanLin
  have hres_agmres : b - A.toEuclideanLin (agmresIterate A b x₀ m_s P) =
      r₀ - W.starProjection r₀ := by
    rw [agmresIterate_def, map_add, (inv_toEuclideanLin_apply hA (W.starProjection r₀)).2]
    simp only [r₀]
    abel
  refine ⟨⟨agmresIterate A b x₀ m_s P,
    agmresIterate_sub_mem_augmentedSubspace hA b x₀ m_s P, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have horth : ⟪r₀ - W.starProjection r₀,
      W.starProjection r₀ - A.toEuclideanLin (x - x₀)⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero r₀ _
      (Submodule.sub_mem W (Submodule.starProjection_apply_mem W r₀) (Submodule.mem_map_of_mem hx))
  have hpyth : ‖r₀ - A.toEuclideanLin (x - x₀)‖ ^ 2 =
      ‖r₀ - W.starProjection r₀‖ ^ 2 + ‖W.starProjection r₀ - A.toEuclideanLin (x - x₀)‖ ^ 2 := by
    rw [show r₀ - A.toEuclideanLin (x - x₀) =
        (r₀ - W.starProjection r₀) + (W.starProjection r₀ - A.toEuclideanLin (x - x₀)) by abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  rw [hres_agmres, show b - A.toEuclideanLin x = r₀ - A.toEuclideanLin (x - x₀) by
      rw [map_sub]; simp only [r₀]; abel,
    ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (r₀ - A.toEuclideanLin (x - x₀)))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Augmented GMRES achieves a residual norm no larger than unaugmented $m_s$-step GMRES. -/
theorem norm_sub_agmresIterate_le_norm_sub_gmresIterate {n s : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (m_s : ℕ) (P : Matrix (Fin n) (Fin s) ℝ) :
    ‖b - A.toEuclideanLin (agmresIterate A b x₀ m_s P)‖ ≤
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ m_s)‖ :=
  (agmresIterate_isLeast_norm_residual hA b x₀ m_s P).2
    ⟨A.gmresIterate b x₀ m_s,
      krylovSubspace_le_augmentedSubspace A _ m_s P
        (Matrix.gmresIterate_sub_mem_krylovSubspace hA b x₀ m_s), rfl⟩

/-- Block-augmented Arnoldi relation (`eq:augment`, `sec:addalg`): when
$A Q = Q_{\mathrm{next}} \underline{H}$ and $V = A P$,
$[A Q, A P] = [Q_{\mathrm{next}}, V] \mathrm{diag}(\underline{H}, I_s)$. -/
theorem augmented_arnoldi_of_linear {n s m_s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin m_s) ℝ) (Q_next : Matrix (Fin n) (Fin (m_s + 1)) ℝ)
    (H_bar : Matrix (Fin (m_s + 1)) (Fin m_s) ℝ)
    (P V : Matrix (Fin n) (Fin s) ℝ)
    (hAQ : A * Q = Q_next * H_bar) (hAP : V = A * P) :
    Matrix.fromCols (A * Q) (A * P) =
      Matrix.fromCols Q_next V * Matrix.fromBlocks H_bar 0 0 (1 : Matrix (Fin s) (Fin s) ℝ) := by
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_one,
    add_zero, zero_add, hAQ, hAP]

/-- Inner `AGMRES(m, k)` solver subroutine
$\mathcal{SR}_{j+1}(r_{j+1}, J_f(x_{j+1})) = \texttt{AGMRES}(J_f(x_{j+1}), r_{j+1}, m, k, P_j)$
for `nlLGMRESO(m, k)` (`eq:SRlgmres`, `alg:nlLGMRESO`, `alg:AGMRES`), running
$m_j = m + k - n_j$ Krylov steps augmented by $P_j$. -/
noncomputable def nlLGMRESOSubroutine {n : ℕ} (m k : ℕ) (st : NlKrylovState n) :
    InnerSubroutine n :=
  let Pj := windowMatrix st.pHist st.step k
  let mj := m + k - windowWidth st.step k
  fun _ r J ↦ agmresIterate J r 0 mj Pj

/-- Definitional expansion of `nlLGMRESOSubroutine`. -/
theorem nlLGMRESOSubroutine_def {n : ℕ} (m k : ℕ) (st : NlKrylovState n) :
    nlLGMRESOSubroutine m k st =
      let Pj := windowMatrix st.pHist st.step k
      let mj := m + k - windowWidth st.step k
      fun _ r J ↦ agmresIterate J r 0 mj Pj := rfl

/-- Evaluation of `nlLGMRESOSubroutine`. -/
@[simp, grind =] theorem nlLGMRESOSubroutine_apply {n : ℕ} (m k : ℕ) (st : NlKrylovState n)
    (idx : ℕ) (r : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ) :
    nlLGMRESOSubroutine m k st idx r J =
      agmresIterate J r 0 (m + k - windowWidth st.step k) (windowMatrix st.pHist st.step k) :=
  rfl

/-- When $J$ is nonsingular, `nlLGMRESOSubroutine` produces a direction in the augmented
subspace $\mathcal{K}_{m_j}(J, r) \oplus \mathcal{R}(P_j)$ (`eq:SRlgmres`, Table 1). -/
theorem nlLGMRESOSubroutine_mem_augmentedSubspace {n : ℕ} (m k : ℕ) (st : NlKrylovState n)
    (idx : ℕ) (r : EuclideanSpace ℝ (Fin n)) {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsUnit J) :
    nlLGMRESOSubroutine m k st idx r J ∈
      augmentedSubspace J r (m + k - windowWidth st.step k) (windowMatrix st.pHist st.step k) := by
  have h := agmresIterate_sub_mem_augmentedSubspace hJ r 0
    (m + k - windowWidth st.step k) (windowMatrix st.pHist st.step k)
  simpa [nlLGMRESOSubroutine_apply] using h

/-- `nlLGMRESO(m, k)` outer iteration sequence (`alg:nlLGMRESO`), initialized with $(m + k)$-step
GMRES at $j = 0$ and updating via `nlLGMRESOSubroutine m k st_j` followed by windowed MGS
orthogonalization at each outer step $j \mapsto j + 1$. -/
noncomputable def nlLGMRESORun {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → NlKrylovState n
  | 0 => nlKrylovInit f Jf (nlGMRESRSubroutine (m + k)) x₀
  | j + 1 =>
    let st := nlLGMRESORun f Jf m k x₀ j
    nlKrylovStep f Jf (nlLGMRESOSubroutine m k st) k st

/-- Initial state ($j = 0$) of `nlLGMRESO(m, k)`. -/
@[simp, grind =] theorem nlLGMRESORun_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nlLGMRESORun f Jf m k x₀ 0 = nlKrylovInit f Jf (nlGMRESRSubroutine (m + k)) x₀ := rfl

/-- Step recurrence $j \mapsto j + 1$ of `nlLGMRESO(m, k)`. -/
@[simp, grind =] theorem nlLGMRESORun_succ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    nlLGMRESORun f Jf m k x₀ (j + 1) =
      let st := nlLGMRESORun f Jf m k x₀ j
      nlKrylovStep f Jf (nlLGMRESOSubroutine m k st) k st := rfl

/-- Step-indexed `InnerSubroutine` realized by `nlLGMRESO(m, k)` inside `nlKrylov(k)`. -/
noncomputable def nlLGMRESOEffectiveSubroutine {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : InnerSubroutine n :=
  fun idx r J ↦ match idx with
  | 0 => nlGMRESRSubroutine (m + k) 0 r J
  | j + 1 => nlLGMRESOSubroutine m k (nlLGMRESORun f Jf m k x₀ j) (j + 1) r J

/-- `nlLGMRESO(m, k)` is an exact specialization of `nlKrylovRun` (`alg:nlLGMRESO`). -/
theorem nlLGMRESORun_eq_nlKrylovRun {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    nlLGMRESORun f Jf m k x₀ j =
      nlKrylovRun f Jf (nlLGMRESOEffectiveSubroutine f Jf m k x₀) k x₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [nlLGMRESORun_succ, nlKrylovRun_succ]
    rw [ih]
    refine nlKrylovStep_congr_sr f Jf _ _ k _ ?_
    rw [nlKrylovRun_step, ← ih]
    rfl

/-- Step counter invariant `(nlLGMRESORun f Jf m k x₀ j).step = j`. -/
@[simp, grind =] theorem nlLGMRESORun_step {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlLGMRESORun f Jf m k x₀ j).step = j := by
  rw [nlLGMRESORun_eq_nlKrylovRun]
  exact nlKrylovRun_step _ _ _ _ _ _

/-- Residual invariant `(nlLGMRESORun f Jf m k x₀ j).r = -f (nlLGMRESORun f Jf m k x₀ j).x`. -/
@[simp, grind =] theorem nlLGMRESORun_r {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlLGMRESORun f Jf m k x₀ j).r = -f (nlLGMRESORun f Jf m k x₀ j).x := by
  rw [nlLGMRESORun_eq_nlKrylovRun]
  exact nlKrylovRun_r _ _ _ _ _ _

/-- Windowed Modified Gram--Schmidt orthonormality (`IsOrthonormalWindow`) for
`nlLGMRESO(m, k)`. -/
theorem nlLGMRESORun_orthonormalWindow {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (m k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (hnz0 : (Jf x₀).toEuclideanLin (nlGMRESRSubroutine (m + k) 0 (-f x₀) (Jf x₀)) ≠ 0)
    (hnz : ∀ l < j,
      let st := nlLGMRESORun f Jf m k x₀ l
      let xNext := st.x + (windowMatrix st.pHist l k).toEuclideanLin
        ((windowMatrix st.vHist l k)ᵀ.toEuclideanLin st.r)
      let rNext := -f xNext
      let pHat := nlLGMRESOSubroutine m k st (l + 1) rNext (Jf xNext)
      let vHat := (Jf xNext).toEuclideanLin pHat
      (mgsWindow st.pHist st.vHist l k pHat vHat).2 ≠ 0) :
    IsOrthonormalWindow (nlLGMRESORun f Jf m k x₀ j).vHist j k := by
  rw [nlLGMRESORun_eq_nlKrylovRun]
  refine nlKrylovRun_orthonormalWindow f Jf (nlLGMRESOEffectiveSubroutine f Jf m k x₀) k x₀ j
    hnz0 fun l hl ↦ ?_
  have hst := nlLGMRESORun_eq_nlKrylovRun f Jf m k x₀ l
  have h := hnz l hl
  dsimp only at h ⊢
  rw [← hst]
  exact h

end AGMRESAndNlLGMRESO

section OperationCounts

/-- Number of function evaluations per outer step for `nlGCR(k)` (`tab:nlkrylov_update`). -/
def nlGCRFevals : ℕ := 1

/-- Definitional expansion of `nlGCRFevals`. -/
theorem nlGCRFevals_def : nlGCRFevals = 1 := rfl

/-- Number of additional function evaluations in $\mathcal{SR}_j$ per outer step for
`nlGMRESR(m, k)` (`tab:nlkrylov_update`). -/
def nlGMRESRFevals (m : ℕ) : ℕ := m - 1

/-- Definitional expansion of `nlGMRESRFevals`. -/
theorem nlGMRESRFevals_def (m : ℕ) : nlGMRESRFevals m = m - 1 := rfl

/-- Number of additional function evaluations in $\mathcal{SR}_j$ per outer step for
`nlGCRO(m, k)` (`tab:nlkrylov_update`). -/
def nlGCROFevals (m : ℕ) : ℕ := m - 1

/-- Definitional expansion of `nlGCROFevals`. -/
theorem nlGCROFevals_def (m : ℕ) : nlGCROFevals m = m - 1 := rfl

/-- Number of additional function evaluations in $\mathcal{SR}_j$ per outer step for
`nlLGMRES(m, k)` (`tab:nlkrylov_update`). -/
def nlLGMRESFevals (m k : ℕ) : ℕ := m + k - 1

/-- Definitional expansion of `nlLGMRESFevals`. -/
theorem nlLGMRESFevals_def (m k : ℕ) : nlLGMRESFevals m k = m + k - 1 := rfl

/-- Number of inner products in $\mathcal{SR}_j$ per outer step for `nlGCR(k)`
(`tab:nlkrylov_update`). -/
def nlGCRInnerProds : ℕ := 0

/-- Definitional expansion of `nlGCRInnerProds`. -/
theorem nlGCRInnerProds_def : nlGCRInnerProds = 0 := rfl

/-- Number of inner products in $\mathcal{SR}_j$ per outer step for `nlGMRESR(m, k)`
(`tab:nlkrylov_update`). -/
def nlGMRESRInnerProds (m : ℕ) : ℕ := m * (m + 1) / 2 + 1

/-- Definitional expansion of `nlGMRESRInnerProds`. -/
theorem nlGMRESRInnerProds_def (m : ℕ) : nlGMRESRInnerProds m = m * (m + 1) / 2 + 1 := rfl

/-- Number of inner products in $\mathcal{SR}_j$ per outer step for `nlGCRO(m, k)` in the
steady-state regime $n_j = k$ (`tab:nlkrylov_update`). -/
def nlGCROInnerProds (m k : ℕ) : ℕ := (m + 1) * (m + 2 * k) / 2 + 1

/-- Definitional expansion of `nlGCROInnerProds`. -/
theorem nlGCROInnerProds_def (m k : ℕ) :
    nlGCROInnerProds m k = (m + 1) * (m + 2 * k) / 2 + 1 := rfl

/-- Number of inner products in $\mathcal{SR}_j$ per outer step for `nlLGMRES(m, k)`
(`tab:nlkrylov_update`). -/
def nlLGMRESInnerProds (m k : ℕ) : ℕ := (m + k) * (m + k + 1) / 2 + 1

/-- Definitional expansion of `nlLGMRESInnerProds`. -/
theorem nlLGMRESInnerProds_def (m k : ℕ) :
    nlLGMRESInnerProds m k = (m + k) * (m + k + 1) / 2 + 1 := rfl

/-- `nlGCRO(m, k)` and `nlGMRESR(m, k)` require the exact same number of function evaluations
in $\mathcal{SR}_j$ (Section 3.3, `tab:nlkrylov_update`). -/
theorem nlGCROFevals_eq (m : ℕ) : nlGCROFevals m = nlGMRESRFevals m := rfl

/-- For $m \ge 1$, `nlLGMRES(m, k)` requires $k$ additional function evaluations compared to
`nlGMRESR(m, k)` due to the explicit augmentation by $P_j$ (Section 3.3,
`tab:nlkrylov_update`). -/
theorem nlLGMRESFevals_eq_add {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    nlLGMRESFevals m k = nlGMRESRFevals m + k := by
  rw [nlLGMRESFevals_def, nlGMRESRFevals_def]
  omega

/-- In `nlGCRO(m, k)`, orthogonalizing $\widetilde{r}_{j+1}$ and the $m$ Arnoldi vectors
against the $k$ columns of $V_j$ adds $k(m + 1)$ inner products to the $m(m + 1)/2 + 1$
inner products of `nlGMRESR(m, k)` (Section 3.3, `tab:nlkrylov_update`). -/
theorem nlGCROInnerProds_eq_add (m k : ℕ) :
    nlGCROInnerProds m k = nlGMRESRInnerProds m + k * (m + 1) := by
  rw [nlGCROInnerProds_def, nlGMRESRInnerProds_def]
  have hmul : (m + 1) * (m + 2 * k) = m * (m + 1) + k * (m + 1) * 2 := by ring
  rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

/-- Because `nlLGMRES(m, k)` builds a subspace of dimension $m + k$, its inner-product count
matches `nlGMRESR(m + k, k)` (Section 3.3, `tab:nlkrylov_update`). -/
theorem nlLGMRESInnerProds_eq_nlGMRESR (m k : ℕ) :
    nlLGMRESInnerProds m k = nlGMRESRInnerProds (m + k) := rfl

end OperationCounts

end Papers.arxiv_2511_14713

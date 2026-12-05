module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18603.SemiDiscreteDarboux
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Semi-Discrete Darboux Determinant Formula (Section 6, Theorem 8)

This module formalizes the semi-discrete Darboux determinant formula (`\label{sdfunc,sddarb}`,
lines 826–848, Theorem 8, forward and converse directions, plus non-vacuity instantiation) of
Sergey V. Smirnov, *"Darboux formulae for linear hyperbolic equations in discrete case"*
(`arXiv:2506.18603v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18603.semiDiscreteDarbouxMatrix`,
  `Papers.arxiv_2506_18603.semiDiscreteDarbouxSol`,
  `Papers.arxiv_2506_18603.semiDiscreteDarbouxSol_eq_expansion`,
  `Papers.arxiv_2506_18603.semiDiscreteDarbouxExpansion_eq_semiDiscreteDarbouxSol`:
  semi-discrete Darboux determinant formula (`\ref{sddarb}`) and cofactor/Cramer equivalence.
* `Papers.arxiv_2506_18603.sdWronskianDet`, `Papers.arxiv_2506_18603.sdMixedSeedDet`,
  `Papers.arxiv_2506_18603.sdTerminalOp`: mixed Wronskian-Casoratian seed determinants and
  terminal factorized operator `L_r`.
* `Papers.arxiv_2506_18603.theorem8_forward`, `Papers.arxiv_2506_18603.theorem8_converse`,
  `Papers.arxiv_2506_18603.theorem8_converse_nonvacuity_example`: Theorem 8 (forward and converse)
  and concrete non-vacuity witness.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2506_18603

private lemma isSmooth_a {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth) :
    IsSemiDiscreteSmooth L.a := (L.isSmooth_iff.mp hL).1

private lemma isSmooth_b {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth) (n : ℤ) :
    IsSmoothReal (L.b n) := (isSemiDiscreteSmooth_iff _).mp (L.isSmooth_iff.mp hL).2.1 n

private lemma isSmoothReal_const (c : ℝ) : IsSmoothReal (fun _ : ℝ ↦ c) :=
  (isSmoothReal_iff _).mpr contDiff_const

private lemma isSmoothReal_mul {f g : ℝ → ℝ} (hf : IsSmoothReal f) (hg : IsSmoothReal g) :
    IsSmoothReal (f * g) :=
  (isSmoothReal_iff _).mpr (((isSmoothReal_iff _).mp hf).mul ((isSmoothReal_iff _).mp hg))

private lemma isSmoothReal_div {f g : ℝ → ℝ} (hf : IsSmoothReal f) (hg : IsSmoothReal g)
    (hg0 : ∀ x, g x ≠ 0) : IsSmoothReal (fun x ↦ f x / g x) :=
  (isSmoothReal_iff _).mpr (((isSmoothReal_iff _).mp hf).div ((isSmoothReal_iff _).mp hg) hg0)

private lemma isSmoothReal_inv {f : ℝ → ℝ} (hf : IsSmoothReal f) (hf0 : ∀ x, f x ≠ 0) :
    IsSmoothReal (fun x ↦ (f x)⁻¹) :=
  (isSmoothReal_iff _).mpr (((isSmoothReal_iff _).mp hf).inv hf0)

private lemma isSmoothReal_neg {f : ℝ → ℝ} (hf : IsSmoothReal f) : IsSmoothReal (-f) :=
  (isSmoothReal_iff _).mpr ((isSmoothReal_iff _).mp hf).neg

private lemma isSemiDiscreteSmooth_mk {ψ : ℤ → ℝ → ℝ} (h : ∀ n, IsSmoothReal (ψ n)) :
    IsSemiDiscreteSmooth ψ := (isSemiDiscreteSmooth_iff _).mpr h

private lemma isSemiDiscreteSmooth_at {ψ : ℤ → ℝ → ℝ} (h : IsSemiDiscreteSmooth ψ) (n : ℤ) :
    IsSmoothReal (ψ n) := (isSemiDiscreteSmooth_iff _).mp h n

private lemma isSemiDiscreteSmooth_const (c : ℝ) :
    IsSemiDiscreteSmooth (fun (_ : ℤ) (_ : ℝ) ↦ c) :=
  isSemiDiscreteSmooth_mk fun _ ↦ isSmoothReal_const c

private lemma isSemiDiscreteSmooth_mul {f g : ℤ → ℝ → ℝ} (hf : IsSemiDiscreteSmooth f)
    (hg : IsSemiDiscreteSmooth g) : IsSemiDiscreteSmooth (fun n x ↦ f n x * g n x) :=
  isSemiDiscreteSmooth_mk fun n ↦ isSmoothReal_mul (isSemiDiscreteSmooth_at hf n)
    (isSemiDiscreteSmooth_at hg n)

private lemma isSemiDiscreteSmooth_div {f g : ℤ → ℝ → ℝ} (hf : IsSemiDiscreteSmooth f)
    (hg : IsSemiDiscreteSmooth g) (hg0 : ∀ n x, g n x ≠ 0) :
    IsSemiDiscreteSmooth (fun n x ↦ f n x / g n x) :=
  isSemiDiscreteSmooth_mk fun n ↦ isSmoothReal_div (isSemiDiscreteSmooth_at hf n)
    (isSemiDiscreteSmooth_at hg n) (hg0 n)

/-! ### 5. Semi-Discrete Darboux Determinant Formula & Theorem 8 -/

/-- Row vector of length `r + s + 2` generated by `(X, N)` at `(n, x)`:
`[X(x), X'(x), ..., X^{(s)}(x), N_n, N_{n+1}, ..., N_{n+r}]`. -/
noncomputable def semiDiscreteDarbouxRow (r s : ℕ) (X : ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (j : Fin (r + s + 2)) : ℝ :=
  if j.val < s + 1 then deriv^[j.val] X x else N (n + ((j.val - (s + 1) : ℕ) : ℤ))

/-- Column index in `Fin (r + s + 2)` for `X^{(j)}(x)` (`j : Fin (s + 1)`). -/
def sdColX (r s : ℕ) (j : Fin (s + 1)) : Fin (r + s + 2) := ⟨j.val, by omega⟩

/-- Column index in `Fin (r + s + 2)` for `N_{n + i}` (`i : Fin (r + 1)`). -/
def sdColN (r s : ℕ) (i : Fin (r + 1)) : Fin (r + s + 2) := ⟨s + 1 + i.val, by omega⟩

@[simp, grind =] theorem semiDiscreteDarbouxRow_sdColX (r s : ℕ) (X : ℝ → ℝ) (N : ℤ → ℝ)
    (n : ℤ) (x : ℝ) (j : Fin (s + 1)) :
    semiDiscreteDarbouxRow r s X N n x (sdColX r s j) = deriv^[j.val] X x := by
  simp [semiDiscreteDarbouxRow, sdColX, j.isLt]

@[simp, grind =] theorem semiDiscreteDarbouxRow_sdColN (r s : ℕ) (X : ℝ → ℝ) (N : ℤ → ℝ)
    (n : ℤ) (x : ℝ) (i : Fin (r + 1)) :
    semiDiscreteDarbouxRow r s X N n x (sdColN r s i) = N (n + (i.val : ℤ)) := by
  have hnot : ¬ (s + 1 + i.val < s + 1) := by omega
  simp [semiDiscreteDarbouxRow, sdColN, hnot]

private lemma sum_fin_split_sdCol {r s : ℕ} (F : Fin (r + s + 2) → ℝ) :
    (∑ k : Fin (r + s + 2), F k) =
      (∑ j : Fin (s + 1), F (sdColX r s j)) + (∑ i : Fin (r + 1), F (sdColN r s i)) := by
  let g : ℕ → ℝ := fun m ↦ if h : m < r + s + 2 then F ⟨m, h⟩ else 0
  have hL : (∑ k : Fin (r + s + 2), F k) = ∑ m ∈ Finset.range (r + s + 2), g m := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt]
  rw [hL, show r + s + 2 = (s + 1) + (r + 1) by omega, Finset.sum_range_add,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [g, show j.val < r + s + 2 by omega, sdColX]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp [g, show s + 1 + i.val < r + s + 2 by omega, sdColN]

/-- The `(r + s + 2) × (r + s + 2)` semi-discrete Darboux matrix. -/
noncomputable def semiDiscreteDarbouxMatrix (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (X : ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    Matrix (Fin (r + s + 2)) (Fin (r + s + 2)) ℝ :=
  Fin.cases (semiDiscreteDarbouxRow r s X N n x)
    (fun i ↦ semiDiscreteDarbouxRow r s (ξ i) (ν i) n x)

/-- Row `0` of `semiDiscreteDarbouxMatrix`. -/
@[simp, grind =] theorem semiDiscreteDarbouxMatrix_zero (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (X : ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (j : Fin (r + s + 2)) :
    semiDiscreteDarbouxMatrix r s ξ ν X N n x 0 j = semiDiscreteDarbouxRow r s X N n x j := by
  delta semiDiscreteDarbouxMatrix; rfl

/-- Row `i.succ` of `semiDiscreteDarbouxMatrix`. -/
@[simp, grind =] theorem semiDiscreteDarbouxMatrix_succ (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (X : ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (i : Fin (r + s + 1)) (j : Fin (r + s + 2)) :
    semiDiscreteDarbouxMatrix r s ξ ν X N n x i.succ j =
      semiDiscreteDarbouxRow r s (ξ i) (ν i) n x j := by
  delta semiDiscreteDarbouxMatrix; rfl

/-- Semi-discrete Darboux determinant formula. -/
noncomputable def semiDiscreteDarbouxSol (r s : ℕ) (ω : ℤ → ℝ → ℝ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (X : ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  ω n x * (semiDiscreteDarbouxMatrix r s ξ ν X N n x).det

/-- Definitional unfolding of `semiDiscreteDarbouxSol`. -/
@[simp, grind =] theorem semiDiscreteDarbouxSol_apply (r s : ℕ) (ω : ℤ → ℝ → ℝ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (X : ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxSol r s ω ξ ν X N n x =
      ω n x * (semiDiscreteDarbouxMatrix r s ξ ν X N n x).det := by
  delta semiDiscreteDarbouxSol; rfl

/-- `semiDiscreteDarbouxSol` vanishes identically whenever `(X, N) = (ξ i, ν i)`. -/
theorem semiDiscreteDarbouxSol_eq_zero_of_eq_seed (r s : ℕ) (ω : ℤ → ℝ → ℝ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (i : Fin (r + s + 1)) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxSol r s ω ξ ν (ξ i) (ν i) n x = 0 := by
  have hrow : semiDiscreteDarbouxMatrix r s ξ ν (ξ i) (ν i) n x 0 =
      semiDiscreteDarbouxMatrix r s ξ ν (ξ i) (ν i) n x i.succ := by
    ext j; rw [semiDiscreteDarbouxMatrix_zero, semiDiscreteDarbouxMatrix_succ]
  rw [semiDiscreteDarbouxSol_apply, Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm hrow,
    mul_zero]

/-- Explicit `N`-shift coefficient `A_{i,n}(x)` from row-`0` cofactor expansion. -/
noncomputable def sdDarbouxCoeffA (r s : ℕ) (ω : ℤ → ℝ → ℝ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (i : Fin (r + 1)) (n : ℤ) (x : ℝ) : ℝ :=
  ω n x * (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n x).adjugate (sdColN r s i) 0

/-- Explicit `X`-derivative coefficient `B_{j,n}(x)` from row-`0` cofactor expansion. -/
noncomputable def sdDarbouxCoeffB (r s : ℕ) (ω : ℤ → ℝ → ℝ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (j : Fin (s + 1)) (n : ℤ) (x : ℝ) : ℝ :=
  ω n x * (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n x).adjugate (sdColX r s j) 0

private lemma semiDiscreteDarbouxMatrix_adjugate_zero_eq (r s : ℕ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (X₁ : ℝ → ℝ) (N₁ : ℤ → ℝ) (X₂ : ℝ → ℝ) (N₂ : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (k : Fin (r + s + 2)) :
    (semiDiscreteDarbouxMatrix r s ξ ν X₁ N₁ n x).adjugate k 0 =
      (semiDiscreteDarbouxMatrix r s ξ ν X₂ N₂ n x).adjugate k 0 :=
  adjugate_apply_zero_indep_of_row_zero (semiDiscreteDarbouxMatrix r s ξ ν X₁ N₁ n x)
    (semiDiscreteDarbouxMatrix r s ξ ν X₂ N₂ n x)
    (fun i j ↦ by simp only [semiDiscreteDarbouxMatrix_succ]) k

/-- Cofactor expansion of `semiDiscreteDarbouxSol` along row `0`. -/
theorem semiDiscreteDarbouxSol_eq_expansion (r s : ℕ) (ω : ℤ → ℝ → ℝ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (X : ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxSol r s ω ξ ν X N n x =
      semiDiscreteDarbouxExpansion (sdDarbouxCoeffA r s ω ξ ν)
        (sdDarbouxCoeffB r s ω ξ ν) N X n x := by
  rw [semiDiscreteDarbouxSol_apply, det_eq_sum_row_zero_mul_adjugate, Finset.mul_sum,
    sum_fin_split_sdCol, semiDiscreteDarbouxExpansion_apply, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [semiDiscreteDarbouxMatrix_adjugate_zero_eq r s ξ ν X N 0 0 n x (sdColN r s i)]
    simp only [semiDiscreteDarbouxMatrix_zero, semiDiscreteDarbouxRow_sdColN, sdDarbouxCoeffA]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [semiDiscreteDarbouxMatrix_adjugate_zero_eq r s ξ ν X N 0 0 n x (sdColX r s j)]
    simp only [semiDiscreteDarbouxMatrix_zero, semiDiscreteDarbouxRow_sdColX, sdDarbouxCoeffB]; ring

/-- Combined coefficient vector `(B_0, ..., B_s, A_0, ..., A_r)` in `ℝ^{r + s + 2}`. -/
def sdDarbouxCoeffVec {r s : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ)
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (k : Fin (r + s + 2)) : ℝ :=
  if h : k.val < s + 1 then B ⟨k.val, h⟩ n x else A ⟨k.val - (s + 1), by omega⟩ n x

private lemma sum_sdDarbouxRow_mul_coeffVec {r s : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ)
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (f : ℝ → ℝ) (g : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    (∑ k : Fin (r + s + 2),
        semiDiscreteDarbouxRow r s f g n x k * sdDarbouxCoeffVec A B n x k) =
      semiDiscreteDarbouxExpansion A B g f n x := by
  rw [sum_fin_split_sdCol, semiDiscreteDarbouxExpansion_apply, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [semiDiscreteDarbouxRow_sdColN]
    have hnot : ¬ (s + 1 + i.val < s + 1) := by omega
    simp [sdDarbouxCoeffVec, sdColN, hnot, mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [semiDiscreteDarbouxRow_sdColX]
    simp [sdDarbouxCoeffVec, sdColX, j.isLt, mul_comm]

/-- Projective Cramer reconstruction of `semiDiscreteDarbouxSol` from
`semiDiscreteDarbouxExpansion`. -/
theorem semiDiscreteDarbouxExpansion_eq_semiDiscreteDarbouxSol {r s : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hseeds : ∀ i : Fin (r + s + 1), semiDiscreteDarbouxExpansion A B (ν i) (ξ i) n x = 0)
    {k : Fin (r + s + 2)}
    (hadj : (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n x).adjugate k 0 ≠ 0) :
    semiDiscreteDarbouxExpansion A B N X n x =
      semiDiscreteDarbouxSol r s
        (fun n' x' ↦ sdDarbouxCoeffVec A B n' x' k /
          (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n' x').adjugate k 0)
        ξ ν X N n x := by
  let M := semiDiscreteDarbouxMatrix r s ξ ν X N n x
  let v := sdDarbouxCoeffVec A B n x
  have hrow0 : (M *ᵥ v) 0 = semiDiscreteDarbouxExpansion A B N X n x :=
    sum_sdDarbouxRow_mul_coeffVec A B X N n x
  have htail : ∀ i : Fin (r + s + 1), (M *ᵥ v) i.succ = 0 := fun i ↦ by
    change (∑ j, semiDiscreteDarbouxRow r s (ξ i) (ν i) n x j * sdDarbouxCoeffVec A B n x j) = 0
    rw [sum_sdDarbouxRow_mul_coeffVec, hseeds i]
  have hadj_eq : M.adjugate k 0 = (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n x).adjugate k 0 :=
    semiDiscreteDarbouxMatrix_adjugate_zero_eq r s ξ ν X N 0 0 n x k
  rw [← hrow0, eval_zero_eq_div_mul_det_of_tail_eq_zero M v htail (hadj_eq ▸ hadj), hadj_eq,
    semiDiscreteDarbouxSol_apply]

/-- Wronskian matrix `W(ξ)(x) = (ξ_i^{(j)}(x))_{i,j < m}`. -/
noncomputable def sdWronskian (m : ℕ) (ξ : Fin m → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ deriv^[j.val] (ξ i) x

/-- Wronskian determinant `\det W(ξ)(x)`. -/
noncomputable def sdWronskianDet (m : ℕ) (ξ : Fin m → ℝ → ℝ) (x : ℝ) : ℝ :=
  (sdWronskian m ξ x).det

/-- Definitional unfolding of `sdWronskianDet`. -/
@[simp, grind =] theorem sdWronskianDet_apply (m : ℕ) (ξ : Fin m → ℝ → ℝ) (x : ℝ) :
    sdWronskianDet m ξ x = (sdWronskian m ξ x).det := by
  delta sdWronskianDet; rfl

/-- Mixed `(r + s + 1) × (r + s + 1)` seed minor with columns
`[ξ_i(x), ..., ξ_i^{(s)}(x), ν_{i,n}, ..., ν_{i,n+r-1}]`. -/
noncomputable def sdMixedSeedMatrix (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (n : ℤ) (x : ℝ) :
    Matrix (Fin (r + s + 1)) (Fin (r + s + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.val < s + 1 then deriv^[j.val] (ξ i) x else ν i (n + ((j.val - (s + 1) : ℕ) : ℤ))

/-- Determinant of `sdMixedSeedMatrix`. -/
noncomputable def sdMixedSeedDet (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  (sdMixedSeedMatrix r s ξ ν n x).det

/-- Definitional unfolding of `sdMixedSeedDet`. -/
@[simp, grind =] theorem sdMixedSeedDet_apply (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (n : ℤ) (x : ℝ) :
    sdMixedSeedDet r s ξ ν n x = (sdMixedSeedMatrix r s ξ ν n x).det := by
  delta sdMixedSeedDet; rfl

private lemma adjugate_sdColN_last (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (n : ℤ) (x : ℝ) :
    (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n x).adjugate (Fin.last (r + s + 1)) 0 =
      (-1 : ℝ) ^ (r + s + 1) * sdMixedSeedDet r s ξ ν n x := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero,
    Finset.sum_eq_single (Fin.last (r + s + 1))
      (fun j _ hj ↦ by simp [Matrix.updateRow_self, hj])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [Fin.val_last, Matrix.updateRow_self, Pi.single_eq_same, mul_one]
  congr 1; rw [sdMixedSeedDet_apply]; congr 1; ext i j
  simp [semiDiscreteDarbouxMatrix_succ, semiDiscreteDarbouxRow, sdMixedSeedMatrix]

private lemma sdMixedSeedDet_ne_zero_of_cascade_vanish (r s : ℕ)
    (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ)
    (hW : ∀ x, sdWronskianDet (r + s + 1) ξ x ≠ 0)
    (hcasc : ∀ k : ℕ, 1 ≤ k → k ≤ r →
      ∃ (Ak : Fin (r - k + 1) → ℤ → ℝ → ℝ) (Bk : Fin (s + k + 1) → ℤ → ℝ → ℝ),
        (∀ n x, Bk (Fin.last (s + k)) n x ≠ 0) ∧
        (∀ i n x, semiDiscreteDarbouxExpansion Ak Bk (ν i) (ξ i) n x = 0))
    (n : ℤ) (x : ℝ) : sdMixedSeedDet r s ξ ν n x ≠ 0 := by
  intro hdet
  rw [sdMixedSeedDet_apply] at hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hX_low : ∀ j : Fin (s + 1), ∑ i, v i * deriv^[j.val] (ξ i) x = 0 := fun j ↦ by
    have hj := congrFun hv ⟨j.val, by omega⟩
    have hlt : (⟨j.val, by omega⟩ : Fin (r + s + 1)).val < s + 1 := j.isLt
    simp only [Matrix.vecMul, dotProduct, sdMixedSeedMatrix, Matrix.of_apply, hlt, ↓reduceIte,
      Pi.zero_apply] at hj
    exact hj
  have hN_low : ∀ m : Fin r, ∑ i, v i * ν i (n + (m.val : ℤ)) = 0 := fun m ↦ by
    have hnot : ¬ (s + 1 + m.val < s + 1) := by omega
    have hm := congrFun hv ⟨s + 1 + m.val, by omega⟩
    simp only [Matrix.vecMul, dotProduct, sdMixedSeedMatrix, Matrix.of_apply, hnot, ↓reduceIte,
      Nat.add_sub_cancel_left, Pi.zero_apply] at hm
    exact hm
  have hX_high : ∀ k : ℕ, 1 ≤ k → k ≤ r → ∑ i, v i * deriv^[s + k] (ξ i) x = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkr
      obtain ⟨Ak, Bk, hBtop, hvan⟩ := hcasc k hk1 hkr
      have hcomb : ∑ i, v i * semiDiscreteDarbouxExpansion Ak Bk (ν i) (ξ i) n x = 0 := by
        simp_rw [hvan, mul_zero, Finset.sum_const_zero]
      simp_rw [semiDiscreteDarbouxExpansion_apply, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum] at hcomb
      have hNsum : (∑ i, ∑ m : Fin (r - k + 1), v i * (Ak m n x * ν i (n + (m.val : ℤ)))) = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ ↦ ?_
        have heq : (∑ i, v i * (Ak m n x * ν i (n + (m.val : ℤ)))) =
            Ak m n x * ∑ i, v i * ν i (n + (m.val : ℤ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [heq, hN_low ⟨m.val, by omega⟩, mul_zero]
      rw [hNsum, zero_add, Finset.sum_comm, Fin.sum_univ_castSucc] at hcomb
      have hBprev : (∑ j : Fin (s + k),
          ∑ i, v i * (Bk j.castSucc n x * deriv^[j.castSucc.val] (ξ i) x)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have heq : (∑ i, v i * (Bk j.castSucc n x * deriv^[j.castSucc.val] (ξ i) x)) =
            Bk j.castSucc n x * ∑ i, v i * deriv^[j.val] (ξ i) x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_castSucc]; ring
        rw [heq]; by_cases hj : j.val < s + 1
        · rw [hX_low ⟨j.val, hj⟩, mul_zero]
        · have heqidx : s + (j.val - s) = j.val := by omega
          rw [← heqidx, ih (j.val - s) (by omega) (by omega) (by omega), mul_zero]
      rw [hBprev, zero_add] at hcomb
      have hlast : (∑ i, v i *
          (Bk (Fin.last (s + k)) n x * deriv^[(Fin.last (s + k)).val] (ξ i) x)) =
          Bk (Fin.last (s + k)) n x * ∑ i, v i * deriv^[s + k] (ξ i) x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_last]; ring
      rw [hlast] at hcomb; exact (mul_eq_zero.mp hcomb).resolve_left (hBtop n x)
  have hvW : v ᵥ* sdWronskian (r + s + 1) ξ x = 0 := funext fun j ↦ by
    change ∑ i, v i * deriv^[j.val] (ξ i) x = 0
    by_cases hj : j.val < s + 1
    · exact hX_low ⟨j.val, hj⟩
    · have heq : s + (j.val - s) = j.val := by omega
      rw [← heq]; exact hX_high (j.val - s) (by omega) (by omega)
  have hmul : (v ᵥ* sdWronskian (r + s + 1) ξ x) ᵥ* (sdWronskian (r + s + 1) ξ x).adjugate =
      sdWronskianDet (r + s + 1) ξ x • v := by
    rw [sdWronskianDet_apply, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
      Matrix.vecMul_one]
  rw [hvW, Matrix.zero_vecMul] at hmul
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  exact hi ((smul_eq_zero.mp (congrFun hmul i).symm).resolve_left (hW x))

private lemma det_fin_cast_eq {m n : ℕ} (h : m = n) (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (hMN : ∀ i j, M i j = N (finCast h i) (finCast h j)) :
    M.det = N.det := by
  subst h; congr 1; ext i j; simpa only [finCast_apply, Fin.eta] using hMN i j

/-- Normalized Cramer `X`-derivative coefficients `B_{j,n}(x)` of the terminal operator `L_r`. -/
noncomputable def sdTerminalCoeffB (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (j : Fin (r + s + 1)) (n : ℤ) (x : ℝ) : ℝ :=
  let ξ' : Fin (0 + (r + s) + 1) → ℝ → ℝ := fun i ↦ ξ (finCast (by omega) i)
  let ν' : Fin (0 + (r + s) + 1) → ℤ → ℝ := fun i ↦ ν (finCast (by omega) i)
  (semiDiscreteDarbouxMatrix 0 (r + s) ξ' ν' 0 0 n x).adjugate (sdColX 0 (r + s) j) 0 /
    ((-1 : ℝ) ^ (r + s + 1) * sdWronskianDet (r + s + 1) ξ x)

/-- Terminal semi-discrete operator `L_r = (T_n + a_{r,n}(x)) ∂_x` (`h_r = 0`) reconstructed from
seed functions `(ξ, ν)`. -/
noncomputable def sdTerminalOp (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) : SemiDiscreteHyperbolicOp where
  a n x := -(sdTerminalCoeffB r s ξ ν (Fin.last (r + s)) (n + 1) x /
    sdTerminalCoeffB r s ξ ν (Fin.last (r + s)) n x)
  b _ _ := 0
  c _ _ := 0

private lemma sdTerminalOp_sol_all (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (hξ : ∀ i, IsSmoothReal (ξ i))
    (hW : ∀ x, sdWronskianDet (r + s + 1) ξ x ≠ 0)
    (hBtop : ∀ n x, sdTerminalCoeffB r s ξ ν (Fin.last (r + s)) n x ≠ 0)
    (hB0S : ∀ j, IsSemiDiscreteSmooth (sdTerminalCoeffB r s ξ ν j))
    (hseeds : ∀ i n x,
      semiDiscreteDarbouxExpansion (fun (_ : Fin 1) _ _ ↦ (1 : ℝ)) (sdTerminalCoeffB r s ξ ν)
        (ν i) (ξ i) n x = 0)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (hX : IsSmoothReal X) :
    (sdTerminalOp r s ξ ν).IsSolution
      (semiDiscreteDarbouxExpansion (fun (_ : Fin 1) _ _ ↦ 1)
        (sdTerminalCoeffB r s ξ ν) N X) := by
  let Lr := sdTerminalOp r s ξ ν
  let A0 : Fin 1 → ℤ → ℝ → ℝ := fun _ _ _ ↦ 1
  let B0 := sdTerminalCoeffB r s ξ ν
  let C := sdFwdCoeffX Lr B0
  have hCtop : ∀ n x, Lr.backwardDarbouxOp (C (Fin.last (r + s + 1))) n x = 0 := fun n x ↦ by
    have hcl : ∀ m, C (Fin.last (r + s + 1)) m x = B0 (Fin.last (r + s)) m x := fun m ↦ by
      dsimp only [C]; rw [sdFwdCoeffX_apply, sdShiftCoeff_last]
    rw [Lr.backwardDarbouxOp_apply, hcl (n + 1), hcl n]
    simp only [Lr, sdTerminalOp]; field_simp [hBtop n x]; ring
  have hC_seed : ∀ i n x, semiDiscreteDarbouxExpansionX C (ξ i) n x = 0 := fun i n x ↦ by
    have hs : semiDiscreteDarbouxExpansionX B0 (ξ i) n = fun _ ↦ -ν i n := funext fun x' ↦ by
      have h0 := hseeds i n x'; rw [semiDiscreteDarbouxExpansion_apply, Fin.sum_univ_one] at h0
      simp only [Fin.val_zero, Int.ofNat_zero, add_zero, one_mul] at h0
      rw [semiDiscreteDarbouxExpansionX_apply]; linarith
    rw [← forwardDarbouxOp_sdExpansionX Lr B0 (ξ i) n x (fun j ↦ sd_diff (hB0S j) n x)
      (fun j ↦ sm_diff (isSmoothReal_iterDeriv (hξ i) j.val) x),
      Lr.forwardDarbouxOp_apply, hs, deriv_const]
    simp only [Lr, sdTerminalOp, zero_mul, add_zero]
  have hbwd_C : ∀ (j : Fin (r + s + 1)) (n : ℤ) (x : ℝ),
      Lr.backwardDarbouxOp (C j.castSucc) n x = 0 := fun j n x ↦ by
    let u : Fin (r + s + 1) → ℝ := fun m ↦ Lr.backwardDarbouxOp (C m.castSucc) n x
    have hu : sdWronskian (r + s + 1) ξ x *ᵥ u = 0 := funext fun i ↦ by
      have h0 := congrArg (fun φ ↦ Lr.backwardDarbouxOp φ n x)
        (funext₂ (hC_seed i) : semiDiscreteDarbouxExpansionX C (ξ i) = 0)
      rw [backwardDarbouxOp_sdExpansionX_succ Lr C (ξ i) n x (hCtop n x)] at h0
      have hb0 : Lr.backwardDarbouxOp (0 : ℤ → ℝ → ℝ) n x = 0 := by simp
      rw [hb0, semiDiscreteDarbouxExpansionX_apply] at h0
      simpa only [Matrix.mulVec, dotProduct, sdWronskian, Matrix.of_apply, mul_comm, u,
        Pi.zero_apply] using h0
    have hmul := congrArg (fun w ↦ (sdWronskian (r + s + 1) ξ x).adjugate *ᵥ w) hu
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp (congrFun hmul j)).resolve_left (hW x)
  have hsolN : Lr.IsSolution (semiDiscreteDarbouxExpansionN A0 N) :=
    (Lr.isSolution_iff _).mpr fun n x ↦ by
      have heq : ∀ m, semiDiscreteDarbouxExpansionN A0 N m = fun _ ↦ N m :=
        fun m ↦ funext fun _ ↦ by simp [semiDiscreteDarbouxExpansionN_apply, A0]
      rw [Lr.eval_apply, heq (n + 1), heq n, deriv_const, deriv_const]; simp [Lr, sdTerminalOp]
  have hsolX : Lr.IsSolution (semiDiscreteDarbouxExpansionX B0 X) :=
    (Lr.isSolution_iff _).mpr fun n x ↦ by
      have hfwd : Lr.forwardDarbouxOp (semiDiscreteDarbouxExpansionX B0 X) =
          semiDiscreteDarbouxExpansionX C X := funext₂ fun n' x' ↦
        forwardDarbouxOp_sdExpansionX Lr B0 X n' x' (fun j ↦ sd_diff (hB0S j) n' x')
          (fun j ↦ sm_diff (isSmoothReal_iterDeriv hX j.val) x')
      have hev : Lr.eval (semiDiscreteDarbouxExpansionX B0 X) n x =
          Lr.backwardDarbouxOp (Lr.forwardDarbouxOp (semiDiscreteDarbouxExpansionX B0 X)) n x := by
        rw [Lr.eval_apply, Lr.backwardDarbouxOp_apply, Lr.forwardDarbouxOp_apply,
          Lr.forwardDarbouxOp_apply]
        simp only [Lr, sdTerminalOp]; ring
      rw [hev, hfwd, backwardDarbouxOp_sdExpansionX_succ Lr C X n x (hCtop n x),
        semiDiscreteDarbouxExpansionX_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hbwd_C j n x, zero_mul]
  rw [show semiDiscreteDarbouxExpansion A0 B0 N X =
      semiDiscreteDarbouxExpansionN A0 N + semiDiscreteDarbouxExpansionX B0 X from
    funext₂ (semiDiscreteDarbouxExpansion_eq_add A0 B0 N X)]
  exact isSolution_add (isSemiDiscreteSmooth_sdExpansionN (fun _ ↦ isSemiDiscreteSmooth_const 1) N)
    (isSemiDiscreteSmooth_sdExpansionX hB0S hX) hsolN hsolX

private lemma sdTerminalOp_props (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (hξ : ∀ i, IsSmoothReal (ξ i))
    (hW : ∀ x, sdWronskianDet (r + s + 1) ξ x ≠ 0)
    (hBtop : ∀ n x, sdTerminalCoeffB r s ξ ν (Fin.last (r + s)) n x ≠ 0) :
    let Lr := sdTerminalOp r s ξ ν
    let A0 : Fin 1 → ℤ → ℝ → ℝ := fun _ _ _ ↦ 1
    let B0 := sdTerminalCoeffB r s ξ ν
    Lr.IsSmooth ∧ Lr.IsNonDegenerate ∧ (∀ n x, Lr.hInv n x = 0) ∧
    (∀ j, IsSemiDiscreteSmooth (B0 j)) ∧
    (∀ i n x, semiDiscreteDarbouxExpansion A0 B0 (ν i) (ξ i) n x = 0) ∧
    (∀ φ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth φ →
      (Lr.IsSolution φ ↔
        ∃ N X, IsSmoothReal X ∧ φ = semiDiscreteDarbouxExpansion A0 B0 N X)) := by
  let Lr := sdTerminalOp r s ξ ν
  let A0 : Fin 1 → ℤ → ℝ → ℝ := fun _ _ _ ↦ 1
  let B0 := sdTerminalCoeffB r s ξ ν
  let ξ' : Fin (0 + (r + s) + 1) → ℝ → ℝ := fun i ↦ ξ (finCast (by omega) i)
  let ν' : Fin (0 + (r + s) + 1) → ℤ → ℝ := fun i ↦ ν (finCast (by omega) i)
  have hWS : IsSmoothReal (sdWronskianDet (r + s + 1) ξ) :=
    isSmoothReal_det fun i j ↦ isSmoothReal_iterDeriv (hξ i) j.val
  have hiter0 : ∀ (m : ℕ), deriv^[m] (0 : ℝ → ℝ) = 0 := fun m ↦
    Function.iterate_fixed (by ext; simp) m
  have hB0S : ∀ j, IsSemiDiscreteSmooth (B0 j) := fun j ↦
    isSemiDiscreteSmooth_mk fun n ↦
      isSmoothReal_div (isSmoothReal_adjugate (fun p q ↦ Fin.cases
        (isSmoothReal_eq (isSmoothReal_const 0) fun x ↦ by
          rw [semiDiscreteDarbouxMatrix_zero]
          dsimp only [semiDiscreteDarbouxRow]
          split_ifs
          · exact congrFun (hiter0 q.val) x
          · rfl)
        (fun i ↦ by
          by_cases hq : q.val < r + s + 1
          · exact isSmoothReal_eq (isSmoothReal_iterDeriv (hξ (finCast (by omega) i)) q.val)
              fun x ↦ by
                rw [semiDiscreteDarbouxMatrix_succ]
                simp only [semiDiscreteDarbouxRow, finCast_apply, hq, ↓reduceIte]
          · exact isSmoothReal_eq
              (isSmoothReal_const (ν' i (n + ((q.val - (r + s + 1) : ℕ) : ℤ))))
              fun x ↦ by
                rw [semiDiscreteDarbouxMatrix_succ]
                simp only [semiDiscreteDarbouxRow, ν', finCast_apply, hq, ↓reduceIte]) p)
        (sdColX 0 (r + s) j) 0) (isSmoothReal_mul (isSmoothReal_const _) hWS)
      fun x ↦ mul_ne_zero (pow_ne_zero _ (by norm_num)) (hW x)
  have hLrS : Lr.IsSmooth := (Lr.isSmooth_iff).mpr
    ⟨isSemiDiscreteSmooth_mk fun n ↦ isSmoothReal_neg (isSmoothReal_div
      (isSemiDiscreteSmooth_at (hB0S (Fin.last (r + s))) (n + 1))
      (isSemiDiscreteSmooth_at (hB0S (Fin.last (r + s))) n) (hBtop n)),
     isSemiDiscreteSmooth_const 0, isSemiDiscreteSmooth_const 0⟩
  have hLr_nd : Lr.IsNonDegenerate := (Lr.isNonDegenerate_iff).mpr fun n x ↦
    neg_ne_zero.mpr (div_ne_zero (hBtop (n + 1) x) (hBtop n x))
  have hh0 : ∀ n x, Lr.hInv n x = 0 := fun n x ↦ by
    rw [Lr.hInv_apply]; dsimp only [Lr, sdTerminalOp]; simp
  have hadjN : ∀ n x, (semiDiscreteDarbouxMatrix 0 (r + s) ξ' ν' 0 0 n x).adjugate
      (sdColN 0 (r + s) 0) 0 = (-1 : ℝ) ^ (r + s + 1) * sdWronskianDet (r + s + 1) ξ x :=
    fun n x ↦ by
      have h := adjugate_sdColN_last 0 (r + s) ξ' ν' n x
      have hcol : sdColN 0 (r + s) 0 = Fin.last (0 + (r + s) + 1) := by
        ext; simp [sdColN, Fin.last]
      have hpow : (-1 : ℝ) ^ (0 + (r + s) + 1) = (-1 : ℝ) ^ (r + s + 1) := by
        rw [Nat.zero_add]
      have hdet : sdMixedSeedDet 0 (r + s) ξ' ν' n x = sdWronskianDet (r + s + 1) ξ x := by
        rw [sdMixedSeedDet_apply, sdWronskianDet_apply]
        refine det_fin_cast_eq (by omega) _ _ fun p q ↦ ?_
        have hqlt : q.val < r + s + 1 := by omega
        simp only [sdMixedSeedMatrix, sdWronskian, Matrix.of_apply, finCast_apply, hqlt,
          ↓reduceIte, ξ']
      rw [← hcol, hpow, hdet] at h; exact h
  let ωr : ℤ → ℝ → ℝ := fun _ x ↦ (-1 : ℝ) ^ (r + s + 1) / sdWronskianDet (r + s + 1) ξ x
  have hexp_det : ∀ N X n x, semiDiscreteDarbouxExpansion A0 B0 N X n x =
      semiDiscreteDarbouxSol 0 (r + s) ωr ξ' ν' X N n x := fun N X n x ↦ by
    rw [semiDiscreteDarbouxSol_eq_expansion, semiDiscreteDarbouxExpansion_apply,
      semiDiscreteDarbouxExpansion_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    congr 1
    · simp only [Fin.val_zero, Int.ofNat_zero, add_zero, A0, one_mul]
      dsimp only [sdDarbouxCoeffA, ωr]
      rw [hadjN n x]
      have h1 : (-1 : ℝ) ^ (r + s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 := hW x
      have hsq : ((-1 : ℝ) ^ (r + s + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      field_simp [h1, h2]; rw [hsq, mul_one]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [sdDarbouxCoeffB, B0, sdTerminalCoeffB, ωr, ξ', ν']
      have h1 : (-1 : ℝ) ^ (r + s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 := hW x
      have hsq : ((-1 : ℝ) ^ (r + s + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      field_simp [h1, h2]; rw [hsq]; ring
  have hseeds : ∀ i n x, semiDiscreteDarbouxExpansion A0 B0 (ν i) (ξ i) n x = 0 := fun i n x ↦ by
    rw [hexp_det]
    let i' : Fin (0 + (r + s) + 1) := finCast (by omega) i
    have hξi : ξ' i' = ξ i := by simp only [ξ', i', finCast_apply, Fin.eta]
    have hνi : ν' i' = ν i := by simp only [ν', i', finCast_apply, Fin.eta]
    rw [← hξi, ← hνi]
    exact semiDiscreteDarbouxSol_eq_zero_of_eq_seed 0 (r + s) ωr ξ' ν' i' n x
  refine ⟨hLrS, hLr_nd, hh0, hB0S, hseeds, fun φ hφS ↦ ⟨fun hφsol ↦ ?_, ?_⟩⟩
  · let C := sdFwdCoeffX Lr B0
    have hCtop : ∀ x, C (Fin.last (r + s + 1)) 0 x ≠ 0 := fun x ↦ by
      dsimp only [C]; rw [sdFwdCoeffX_apply, sdShiftCoeff_last]; exact hBtop 0 x
    obtain ⟨X, hXS, hXode⟩ := sdNthOrderODE_solve_inhomog_aux (r + s) (fun m x ↦ C m 0 x)
      (fun m ↦ isSemiDiscreteSmooth_at (isSemiDiscreteSmooth_sdFwdCoeffX hLrS hB0S m) 0) hCtop
      (fun x ↦ deriv (φ 0) x) (isSmoothReal_iterDeriv (isSemiDiscreteSmooth_at hφS 0) 1)
    let ψX := semiDiscreteDarbouxExpansionX B0 X
    have hψXS := isSemiDiscreteSmooth_sdExpansionX hB0S hXS
    have hd_eq : ∀ n x, deriv (ψX n) x = deriv (φ n) x := fun n x ↦ by
      have hrec_ψ : ∀ n', deriv (ψX (n' + 1)) x = -Lr.a n' x * deriv (ψX n') x := fun n' ↦ by
        have hsolX := sol_at (sdTerminalOp_sol_all r s ξ ν hξ hW hBtop hB0S hseeds 0 X hXS) n' x
        rw [show semiDiscreteDarbouxExpansion A0 B0 0 X =
            semiDiscreteDarbouxExpansionX B0 X from
          funext₂ (semiDiscreteDarbouxExpansion_zero_left A0 B0 X)] at hsolX
        rw [Lr.eval_apply] at hsolX
        have hb0 : Lr.b n' x = 0 := rfl
        have hc0 : Lr.c n' x = 0 := rfl
        rw [hb0, hc0, zero_mul, zero_mul, add_zero, add_zero] at hsolX
        change deriv (ψX (n' + 1)) x + Lr.a n' x * deriv (ψX n') x = 0 at hsolX
        linarith
      have hrec_φ : ∀ n', deriv (φ (n' + 1)) x = -Lr.a n' x * deriv (φ n') x := fun n' ↦ by
        have hev := sol_at hφsol n' x
        rw [Lr.eval_apply] at hev
        have hb0 : Lr.b n' x = 0 := rfl
        have hc0 : Lr.c n' x = 0 := rfl
        rw [hb0, hc0, zero_mul, zero_mul, add_zero, add_zero] at hev
        linarith
      have hr0 : ∀ n', -Lr.a n' x ≠ 0 := fun n' ↦ neg_ne_zero.mpr (nd_at hLr_nd n' x)
      rw [eq_solveRec1D_of_add_one (u := fun n' ↦ deriv (ψX n') x) hr0 hrec_ψ n,
        eq_solveRec1D_of_add_one (u := fun n' ↦ deriv (φ n') x) hr0 hrec_φ n]
      congr 1; have h0 := forwardDarbouxOp_sdExpansionX Lr B0 X 0 x (fun j ↦ sd_diff (hB0S j) 0 x)
        (fun j ↦ sm_diff (isSmoothReal_iterDeriv hXS j.val) x)
      have hb0 : Lr.b (0 - 1) x = 0 := rfl
      rw [Lr.forwardDarbouxOp_apply, hb0, zero_mul, add_zero,
        semiDiscreteDarbouxExpansionX_apply] at h0
      change deriv (ψX 0) x = ∑ i, C i 0 x * deriv^[i.val] X x at h0
      rw [h0]; exact hXode x
    refine ⟨fun n ↦ φ n 0 - ψX n 0, X, hXS, ?_⟩; ext n x
    have hc := is_const_of_deriv_eq_zero
      (fun t ↦ (sd_diff hφS n t).sub (sd_diff hψXS n t))
      (fun t ↦ by
        have hd := ((sd_diff hφS n t).hasDerivAt.sub (sd_diff hψXS n t).hasDerivAt).deriv
        change deriv (fun x' ↦ φ n x' - ψX n x') t = 0
        rw [show (fun x' ↦ φ n x' - ψX n x') = φ n - ψX n from rfl, hd, hd_eq n t, sub_self]) x 0
    change φ n x - ψX n x = φ n 0 - ψX n 0 at hc
    rw [semiDiscreteDarbouxExpansion_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, Int.ofNat_zero, add_zero]
    rw [one_mul, ← semiDiscreteDarbouxExpansionX_apply]
    change φ n x = (φ n 0 - ψX n 0) + ψX n x; linarith
  · rintro ⟨N, X, hX, rfl⟩; exact sdTerminalOp_sol_all r s ξ ν hξ hW hBtop hB0S hseeds N X hX

private lemma laplaceSeriesPos_gaugeTransform (L : SemiDiscreteHyperbolicOp) (r : ℕ)
    (ω : ℤ → ℝ → ℝ) (hL : L.IsSmooth) (hnd : L.IsNonDegenerate)
    (hh : ∀ j < r, ∀ n x, (L.laplaceSeriesPos j).hInv n x ≠ 0)
    (hωS : IsSemiDiscreteSmooth ω) (hω0 : ∀ n x, ω n x ≠ 0) :
    (L.gaugeTransform ω).laplaceSeriesPos r = (L.laplaceSeriesPos r).gaugeTransform ω := by
  induction r generalizing L with
  | zero => rw [(L.gaugeTransform ω).laplaceSeriesPos_zero, L.laplaceSeriesPos_zero]
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hh0' : ∀ n x, L.hInv n x ≠ 0 := fun n x ↦ by
      simpa [L.laplaceSeriesPos_zero] using hh0 n x
    rw [laplaceSeriesPos_shift, laplaceSeriesPos_shift,
      L.gaugeTransform_laplaceForward ω hω0 (hT_nz hnd hh0') (fun n x ↦ sd_diff hωS n x)
        (fun n x ↦ sd_diff (isSmooth_a hL) n x)
        (fun n x ↦ sd_diff (isSemiDiscreteSmooth_hTilde hL) n x)]
    exact ih L.laplaceForward (sd_laplaceForward_isSmooth hL hnd hh0')
      (SemiDiscreteHyperbolicOp.laplaceForward_isNonDegenerate hnd) fun j hj n x ↦ by
        rw [← laplaceSeriesPos_shift]; exact hh (j + 1) (by omega) n x

private lemma laplaceSeriesNeg_gaugeTransform (L : SemiDiscreteHyperbolicOp) (s : ℕ)
    (ω : ℤ → ℝ → ℝ) (hL : L.IsSmooth) (hnd : L.IsNonDegenerate)
    (hk : ∀ i < s, ∀ n x, (L.laplaceSeriesNeg i).kInv n x ≠ 0)
    (hωS : IsSemiDiscreteSmooth ω) (hω0 : ∀ n x, ω n x ≠ 0) :
    (L.gaugeTransform ω).laplaceSeriesNeg s =
      (L.laplaceSeriesNeg s).gaugeTransform (fun n x ↦ ω (n + (s : ℤ)) x) := by
  induction s generalizing L ω with
  | zero =>
    rw [(L.gaugeTransform ω).laplaceSeriesNeg_zero, L.laplaceSeriesNeg_zero]
    congr 1; ext n x; simp
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hk0' : ∀ n x, L.kInv n x ≠ 0 := fun n x ↦ by
      simpa [L.laplaceSeriesNeg_zero] using hk0 n x
    rw [laplaceSeriesNeg_shift, laplaceSeriesNeg_shift,
      L.gaugeTransform_laplaceBackward ω hω0 (fun n x ↦ sd_diff hωS n x)
        (fun n x ↦ sd_diff (isSmooth_a hL) n x),
      ih L.laplaceBackward (fun n x ↦ ω (n + 1) x) (sd_laplaceBackward_isSmooth hL hnd hk0')
        (SemiDiscreteHyperbolicOp.laplaceBackward_isNonDegenerate hnd hk0')
        (fun i hi n x ↦ by rw [← laplaceSeriesNeg_shift]; exact hk (i + 1) (by omega) n x)
        (isSemiDiscreteSmooth_mk fun n ↦ isSemiDiscreteSmooth_at hωS (n + 1))
        (fun n x ↦ hω0 (n + 1) x)]
    congr 1; ext n x; push_cast; ring_nf

private lemma laplaceSeriesPos_laplaceSeriesNeg_gauge (Lr : SemiDiscreteHyperbolicOp) :
    ∀ r : ℕ, Lr.IsSmooth → Lr.IsNonDegenerate →
      (∀ i < r, ∀ n x, (Lr.laplaceSeriesNeg i).kInv n x ≠ 0) →
      ∃ γ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth γ ∧ (∀ n x, γ n x ≠ 0) ∧
        (Lr.laplaceSeriesNeg r).laplaceSeriesPos r = Lr.gaugeTransform γ ∧
        (∀ j < r, ∀ n x, ((Lr.laplaceSeriesNeg r).laplaceSeriesPos j).hInv n x ≠ 0)
  | 0, _, _, _ => ⟨fun _ _ ↦ 1, isSemiDiscreteSmooth_const 1, fun _ _ ↦ one_ne_zero,
      by rw [Lr.laplaceSeriesNeg_zero, Lr.laplaceSeriesPos_zero]
         ext n x <;> simp [SemiDiscreteHyperbolicOp.gaugeTransform_a,
           SemiDiscreteHyperbolicOp.gaugeTransform_b, SemiDiscreteHyperbolicOp.gaugeTransform_c],
      fun j hj ↦ by omega⟩
  | r + 1, hLrS, hLrnd, hk => by
    have hk0 := hk 0 (Nat.zero_lt_succ r)
    have hk0' : ∀ n x, Lr.kInv n x ≠ 0 := fun n x ↦ by
      simpa [Lr.laplaceSeriesNeg_zero] using hk0 n x
    have hkT0 := kT_nz hLrnd hk0'
    have hLbS := sd_laplaceBackward_isSmooth hLrS hLrnd hk0'
    have hLbnd := SemiDiscreteHyperbolicOp.laplaceBackward_isNonDegenerate hLrnd hk0'
    obtain ⟨γ₁, hγ₁S, hγ₁0, hgauge₁, hh₁⟩ := laplaceSeriesPos_laplaceSeriesNeg_gauge
      Lr.laplaceBackward r hLbS hLbnd fun i hi n x ↦ by
        rw [← laplaceSeriesNeg_shift]; exact hk (i + 1) (by omega) n x
    let Lbase := Lr.laplaceSeriesNeg (r + 1)
    have hLbase_eq : Lbase = Lr.laplaceBackward.laplaceSeriesNeg r := laplaceSeriesNeg_shift Lr r
    have hhr : ∀ n x, (Lbase.laplaceSeriesPos r).hInv n x ≠ 0 := fun n x ↦ by
      rw [hLbase_eq, hgauge₁, Lr.laplaceBackward.gaugeTransform_hInv γ₁ n x
        (nd_at hLbnd n x) (hγ₁0 n x) (hγ₁0 (n + 1) x),
        Lr.laplaceBackward_hInv (nd_at hLrnd n x) (hkT0 n x) (hkT0 (n + 1) x)]
      exact hk0' n x
    let γ : ℤ → ℝ → ℝ := fun n x ↦ (Lr.kTilde n x)⁻¹ * γ₁ n x
    refine ⟨γ, isSemiDiscreteSmooth_mk fun n ↦
      isSmoothReal_mul (isSmoothReal_inv (isSemiDiscreteSmooth_at (isSemiDiscreteSmooth_kTilde hLrS)
        n) (hkT0 n)) (isSemiDiscreteSmooth_at hγ₁S n),
      fun n x ↦ mul_ne_zero (inv_ne_zero (hkT0 n x)) (hγ₁0 n x), ?_, fun j hj n x ↦ ?_⟩
    · rw [laplaceSeriesNeg_shift,
        (Lr.laplaceBackward.laplaceSeriesNeg r).laplaceSeriesPos_succ r, hgauge₁,
        Lr.laplaceBackward.gaugeTransform_laplaceForward γ₁ hγ₁0
          (fun n x ↦ by rw [Lr.laplaceBackward_hTilde]; exact hkT0 (n + 1) x)
          (fun n x ↦ sd_diff hγ₁S n x) (fun n x ↦ sd_diff (isSmooth_a hLbS) n x)
          (fun n x ↦ sd_diff (isSemiDiscreteSmooth_hTilde hLbS) n x),
        Lr.laplaceForward_laplaceBackward hkT0 (fun n x ↦ sd_diff (isSmooth_a hLrS) n x)
          (fun n x ↦ sd_diff (isSemiDiscreteSmooth_kTilde hLrS) n x),
        sd_gaugeTransform_gaugeTransform Lr (fun n x ↦ inv_ne_zero (hkT0 n x)) hγ₁0
          (fun n x ↦ sd_diff (isSemiDiscreteSmooth_mk fun m ↦
            isSmoothReal_inv (isSemiDiscreteSmooth_at (isSemiDiscreteSmooth_kTilde hLrS) m)
              (hkT0 m)) n x)
          (fun n x ↦ sd_diff hγ₁S n x)]
    · by_cases hjr : j < r
      · rw [laplaceSeriesNeg_shift]; exact hh₁ j hjr n x
      · have hj_eq : j = r := by omega
        subst hj_eq; exact hhr n x

private lemma sdEvalCoeffN_cast_eq {L : SemiDiscreteHyperbolicOp} {a b : ℕ} (h : a = b)
    (A : Fin (b + 1) → ℤ → ℝ → ℝ) (idx : Fin (a + 2)) (n' : ℤ) (x' : ℝ) :
    sdEvalCoeffN L (fun i : Fin (a + 1) ↦ A (finCast (by omega : a + 1 = b + 1) i)) idx n' x' =
      sdEvalCoeffN L A (finCast (by omega : a + 2 = b + 2) idx) n' x' := by
  subst h
  have hf1 : (fun i : Fin (a + 1) ↦ A (finCast (by omega : a + 1 = a + 1) i)) = A := by
    ext i p q; simp [finCast_apply]
  have hf2 : finCast (by omega : a + 2 = a + 2) idx = idx := by ext; simp [finCast_apply]
  rw [hf1, hf2]

private lemma sdForwardCascade_expansions (L₀ : SemiDiscreteHyperbolicOp) (r s : ℕ)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate)
    (hh_nz : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (A₀ : Fin (r + 1) → ℤ → ℝ → ℝ) (B₀ : Fin (s + 1) → ℤ → ℝ → ℝ)
    (hA₀S : ∀ i, IsSemiDiscreteSmooth (A₀ i)) (hB₀S : ∀ j, IsSemiDiscreteSmooth (B₀ j))
    (hA₀0 : ∀ n x, A₀ 0 n x ≠ 0) (hA₀r : ∀ n x, A₀ (Fin.last r) n x ≠ 0)
    (hB₀s : ∀ n x, B₀ (Fin.last s) n x ≠ 0)
    (hsol₀ : ∀ N, L₀.IsSolution (semiDiscreteDarbouxExpansionN A₀ N)) :
    ∀ k ≤ r,
      ∃ (Ak : Fin (r - k + 1) → ℤ → ℝ → ℝ) (Bk : Fin (s + k + 1) → ℤ → ℝ → ℝ),
        (∀ i, IsSemiDiscreteSmooth (Ak i)) ∧ (∀ j, IsSemiDiscreteSmooth (Bk j)) ∧
        (∀ n x, Ak 0 n x ≠ 0) ∧ (∀ n x, Ak (Fin.last (r - k)) n x ≠ 0) ∧
        (∀ n x, Bk (Fin.last (s + k)) n x ≠ 0) ∧
        (∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
          semiDiscreteCascadePos L₀ k (semiDiscreteDarbouxExpansion A₀ B₀ N X) =
            semiDiscreteDarbouxExpansion Ak Bk N X)
  | 0, _ => ⟨A₀, B₀, hA₀S, hB₀S, hA₀0, hA₀r, hB₀s, fun _ _ _ ↦ semiDiscreteCascadePos_zero _ _⟩
  | k + 1, hkr => by
    obtain ⟨Ak, Bk, hAkS, hBkS, hAk0, hAkr, hBks, hceq⟩ :=
      sdForwardCascade_expansions L₀ r s hL₀ hnd hh_nz A₀ B₀ hA₀S hB₀S hA₀0 hA₀r hB₀s hsol₀ k
        (by omega)
    let Lk := L₀.laplaceSeriesPos k
    have hLkS := sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd k fun j hj ↦ hh_nz j (by omega)
    have hLknd := SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd k
    have hhTk := hT_nz hLknd (hh_nz k (by omega))
    have hsolAk : ∀ N : ℤ → ℝ, Lk.IsSolution (semiDiscreteDarbouxExpansionN Ak N) := fun N ↦ by
      have hrew : semiDiscreteDarbouxExpansionN Ak N =
          semiDiscreteCascadePos L₀ k (semiDiscreteDarbouxExpansion A₀ B₀ N 0) := by
        rw [hceq N 0 (isSmoothReal_const 0)]
        ext n x; exact (semiDiscreteDarbouxExpansion_zero_right Ak Bk N n x).symm
      rw [hrew]
      exact SemiDiscreteHyperbolicOp.IsSolution.semiDiscreteCascadePos
        ((funext₂ fun n x ↦ (semiDiscreteDarbouxExpansion_zero_right A₀ B₀ N n x).symm :
          semiDiscreteDarbouxExpansionN A₀ N = semiDiscreteDarbouxExpansion A₀ B₀ N 0) ▸ hsol₀ N)
        (fun j hj n x ↦ mul_ne_zero
          (nd_at (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd j) n x)
          (hh_nz j (by omega) n x))
        (fun j hj n x ↦ sd_diff (isSmooth_a (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd j
          fun i hi ↦ hh_nz i (by omega))) n x)
        (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_hTilde
          (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd j fun i hi ↦ hh_nz i (by omega))) n x)
        (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadePos L₀ hL₀ hnd j
          (fun i hi ↦ hh_nz i (by omega)) _
          (isSemiDiscreteSmooth_sdExpansion hA₀S hB₀S N (isSmoothReal_const 0))) n x)
        (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadePos L₀ hL₀ hnd (j + 1)
          (fun i hi ↦ hh_nz i (by omega)) _
          (isSemiDiscreteSmooth_sdExpansion hA₀S hB₀S N (isSmoothReal_const 0))) n x)
    have hev := evalCoeffN_eq_zero hAkS hsolAk
    have htop := forwardDarbouxOp_sdLast_eq_zero hev
    have hm : r - (k + 1) + 2 = r - k + 1 := by omega
    let Ak_cast : Fin (r - (k + 1) + 2) → ℤ → ℝ → ℝ := fun idx ↦ Ak (finCast hm idx)
    have hAk_cast_last : Ak_cast (Fin.last (r - (k + 1) + 1)) = Ak (Fin.last (r - k)) := by
      dsimp only [Ak_cast]
      have hcl : (finCast hm (Fin.last (r - (k + 1) + 1)) : Fin (r - k + 1)) =
          Fin.last (r - k) := by ext; simp [finCast_apply, Fin.last]; omega
      rw [hcl]
    have hev_cast : ∀ idx : Fin (r - (k + 1) + 3), ∀ n' x',
        sdEvalCoeffN Lk Ak_cast idx n' x' = 0 := fun idx n' x' ↦ by
      rw [show Ak_cast = fun i ↦ Ak (finCast (by omega : r - (k + 1) + 2 = r - k + 1) i) from rfl,
        sdEvalCoeffN_cast_eq (by omega : r - (k + 1) + 1 = r - k)]
      exact hev _ n' x'
    let Ak' : Fin (r - (k + 1) + 1) → ℤ → ℝ → ℝ :=
      fun i ↦ Lk.forwardDarbouxOp (Ak_cast i.castSucc)
    let Bk' : Fin (s + (k + 1) + 1) → ℤ → ℝ → ℝ :=
      fun j ↦ sdFwdCoeffX Lk Bk (finCast (by omega : s + (k + 1) + 1 = s + k + 2) j)
    refine ⟨Ak', Bk', fun i ↦ isSemiDiscreteSmooth_forwardDarbouxOp hLkS (hAkS _),
      fun j ↦ isSemiDiscreteSmooth_sdFwdCoeffX hLkS hBkS _, fun n x ↦ ?_, fun n x ↦ ?_,
      fun n x ↦ ?_, fun N X hX ↦ ?_⟩
    · have h0 := hev_cast 0 n x; rw [sdEvalCoeffN_apply, sdShiftCoeff_zero] at h0
      have hmul : Lk.a n x * Ak' 0 n x = -Lk.hTilde n x * Ak_cast 0 n x := by
        dsimp only [Ak']
        simp only [Fin.castSucc_zero, Lk.forwardDarbouxOp_apply, Lk.hTilde_apply]; linarith
      have hAkc0 : Ak_cast 0 n x ≠ 0 := by
        have hcz : (finCast hm (0 : Fin (r - (k + 1) + 2)) : Fin (r - k + 1)) = 0 := by
          ext; simp [finCast_apply]
        dsimp only [Ak_cast]; rw [hcz]; exact hAk0 n x
      exact (mul_ne_zero_iff.mp (hmul ▸ mul_ne_zero (neg_ne_zero.mpr (hhTk n x)) hAkc0)).2
    · have hpen := forwardDarbouxOp_sdPenult_eq (r := r - (k + 1)) hev_cast n x
      dsimp only [Ak']; rw [hpen, hAk_cast_last]
      exact mul_ne_zero (neg_ne_zero.mpr (hhTk (n - 1) x)) (hAkr (n - 1) x)
    · dsimp only [Bk']
      have hcl : (finCast (by omega : s + (k + 1) + 1 = s + k + 2)
          (Fin.last (s + (k + 1))) : Fin (s + k + 2)) =
          Fin.last (s + k + 1) := by ext; simp [finCast_apply, Fin.last]; omega
      rw [hcl, sdFwdCoeffX_apply, sdShiftCoeff_last]; exact hBks n x
    · rw [semiDiscreteCascadePos_succ, hceq N X hX]; ext n x
      have hex := forwardDarbouxOp_sdExpansion_succ (r := r - (k + 1)) (s := s + k) Lk
        Ak_cast Bk N X n x
        (fun i ↦ sd_diff (hAkS _) n x) (fun j ↦ sd_diff (hBkS j) n x)
        (fun j ↦ sm_diff (isSmoothReal_iterDeriv hX j.val) x)
        (by rw [hAk_cast_last]; exact htop n x)
      have hrewL : semiDiscreteDarbouxExpansion Ak_cast Bk N X =
          semiDiscreteDarbouxExpansion Ak Bk N X := by
        ext n' x'; simp only [semiDiscreteDarbouxExpansion_apply, Ak_cast]; congr 1
        have hterm : ∀ i : Fin (r - (k + 1) + 2),
            Ak (finCast hm i) n' x' * N (n' + (i.val : ℤ)) =
              Ak (finCast hm i) n' x' * N (n' + ((finCast hm i).val : ℤ)) :=
          fun i ↦ by simp only [finCast_apply]
        simp_rw [hterm]
        exact sum_fin_cast_eq hm fun i ↦ Ak i n' x' * N (n' + (i.val : ℤ))
      rw [hrewL] at hex; rw [hex]
      simp only [semiDiscreteDarbouxExpansion_apply, Ak', Bk']; congr 1
      have hterm2 : ∀ j : Fin (s + (k + 1) + 1),
          sdFwdCoeffX Lk Bk (finCast (by omega : s + (k + 1) + 1 = s + k + 2) j) n x *
              deriv^[j.val] X x =
            sdFwdCoeffX Lk Bk (finCast (by omega : s + (k + 1) + 1 = s + k + 2) j) n x *
              deriv^[(finCast (by omega : s + (k + 1) + 1 = s + k + 2) j).val] X x :=
        fun j ↦ by simp only [finCast_apply]
      simp_rw [hterm2]
      exact (sum_fin_cast_eq (by omega : s + (k + 1) + 1 = s + k + 2)
        fun j ↦ sdFwdCoeffX Lk Bk j n x * deriv^[j.val] X x).symm

/-- **Theorem 8 (forward direction)**: if `L₀` is smooth
and non-degenerate with finite Laplace series `h_r = 0` (`h_j ≠ 0` for `j < r`) and `k_{-s} = 0`
(`k_{-i} ≠ 0` for `i < s`), then there exist smooth seed families `ξ_1(x), ..., ξ_{r+s+1}(x)` and
`ν_{1,n}, ..., ν_{r+s+1,n}` with nonvanishing Wronskian and mixed seed determinants, and a smooth
nowhere-zero weight `ω_n(x)`, such that `semiDiscreteDarbouxSol r s ω ξ ν X N` solves `L₀ ψ = 0`
and represents every smooth solution of `L₀ ψ = 0`. -/
theorem theorem8_forward (r s : ℕ) (L₀ : SemiDiscreteHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hnd : L₀.IsNonDegenerate)
    (hh_nz : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hh_term : ∀ n x, (L₀.laplaceSeriesPos r).hInv n x = 0)
    (hk_nz : ∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0)
    (hk_term : ∀ n x, (L₀.laplaceSeriesNeg s).kInv n x = 0) :
    ∃ (ξ : Fin (r + s + 1) → ℝ → ℝ) (ν : Fin (r + s + 1) → ℤ → ℝ) (ω : ℤ → ℝ → ℝ),
      (∀ i, IsSmoothReal (ξ i)) ∧ IsSemiDiscreteSmooth ω ∧ (∀ n x, ω n x ≠ 0) ∧
      (∀ x, sdWronskianDet (r + s + 1) ξ x ≠ 0) ∧
      (∀ n x, sdMixedSeedDet r s ξ ν n x ≠ 0) ∧
      (∀ ψ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth ψ →
        (L₀.IsSolution ψ ↔
          ∃ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X ∧
            ψ = semiDiscreteDarbouxSol r s ω ξ ν X N)) := by
  obtain ⟨A₀, B₀, hA₀S, hB₀S, hA₀0, hA₀r, hB₀s, hgen₀⟩ :=
    theorem7_forward r s L₀ hL₀ hnd hh_nz hh_term hk_nz hk_term
  have hcasc_exists := sdForwardCascade_expansions L₀ r s hL₀ hnd hh_nz A₀ B₀ hA₀S hB₀S hA₀0 hA₀r
    hB₀s fun N ↦ (funext₂ fun n x ↦ (semiDiscreteDarbouxExpansion_zero_right A₀ B₀ N n x).symm :
      semiDiscreteDarbouxExpansionN A₀ N = semiDiscreteDarbouxExpansion A₀ B₀ N 0) ▸
      (hgen₀ _ (isSemiDiscreteSmooth_sdExpansion hA₀S hB₀S N (isSmoothReal_const 0))).mpr
        ⟨N, 0, isSmoothReal_const 0, rfl⟩
  obtain ⟨Ar_raw, Br_raw, hArS_raw, hBrS_raw, hAr0, _, hBrs_raw, hcreq⟩ := hcasc_exists r le_rfl
  let Lr := L₀.laplaceSeriesPos r
  have hLrS := sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd r hh_nz
  have hLrnd := SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd r
  let Ar : Fin 1 → ℤ → ℝ → ℝ := fun _ ↦ Ar_raw 0
  let Br : Fin (r + s + 1) → ℤ → ℝ → ℝ := fun j ↦ Br_raw (finCast (by omega) j)
  have hBrs : ∀ n x, Br (Fin.last (r + s)) n x ≠ 0 := fun n x ↦ by
    dsimp only [Br]
    have hcl : (finCast (by omega : r + s + 1 = s + r + 1) (Fin.last (r + s)) :
        Fin (s + r + 1)) = Fin.last (s + r) := by ext; simp [finCast_apply, Fin.last]; omega
    rw [hcl]; exact hBrs_raw n x
  have hcr_eq : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
      semiDiscreteCascadePos L₀ r (semiDiscreteDarbouxExpansion A₀ B₀ N X) =
        semiDiscreteDarbouxExpansion Ar Br N X := fun N X hX ↦ by
    rw [hcreq N X hX]; ext n x; simp only [semiDiscreteDarbouxExpansion_apply, Ar, Br]; congr 1
    · have h0eq : ∀ i : Fin 1, Ar_raw 0 n x * N (n + (i.val : ℤ)) =
          Ar_raw (finCast (by omega : 1 = r - r + 1) i) n x *
            N (n + ((finCast (by omega : 1 = r - r + 1) i).val : ℤ)) := fun i ↦ by
        have hiz : finCast (by omega : 1 = r - r + 1) i = 0 := by ext; simp [finCast_apply]
        rw [hiz]; simp
      simp_rw [h0eq]
      exact (sum_fin_cast_eq (by omega : 1 = r - r + 1)
        fun i ↦ Ar_raw i n x * N (n + (i.val : ℤ))).symm
    · have hterm : ∀ j : Fin (r + s + 1),
          Br_raw (finCast (by omega : r + s + 1 = s + r + 1) j) n x * deriv^[j.val] X x =
            Br_raw (finCast (by omega : r + s + 1 = s + r + 1) j) n x *
              deriv^[(finCast (by omega : r + s + 1 = s + r + 1) j).val] X x :=
        fun j ↦ by simp only [finCast_apply]
      simp_rw [hterm]
      exact (sum_fin_cast_eq (by omega : r + s + 1 = s + r + 1)
        fun j ↦ Br_raw j n x * deriv^[j.val] X x).symm
  let C := sdFwdCoeffX Lr Br
  have hCtop : ∀ x, C (Fin.last (r + s + 1)) 0 x ≠ 0 := fun x ↦ by
    dsimp only [C]; rw [sdFwdCoeffX_apply, sdShiftCoeff_last]; exact hBrs 0 x
  obtain ⟨ξ, hξS, hξode, hW⟩ := sdNthOrderODE_fundamentalSystem (r + s) (fun m x ↦ C m 0 x)
    (fun m ↦ isSemiDiscreteSmooth_at
      (isSemiDiscreteSmooth_sdFwdCoeffX hLrS (fun j ↦ hBrS_raw _) m) 0) hCtop
  let ν : Fin (r + s + 1) → ℤ → ℝ :=
    fun i n ↦ -semiDiscreteDarbouxExpansionX Br (ξ i) n 0 / Ar 0 n 0
  have hdenPos : ∀ j < r, ∀ n x,
      (L₀.laplaceSeriesPos j).a n x * (L₀.laplaceSeriesPos j).hInv n x ≠ 0 :=
    fun j hj n x ↦ mul_ne_zero
      (nd_at (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd j) n x)
      (hh_nz j hj n x)
  have hdaPos : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).a n) x :=
    fun j hj n x ↦ sd_diff (isSmooth_a (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd j
      fun i hi ↦ hh_nz i (by omega))) n x
  have hdhPos : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).hTilde n) x :=
    fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_hTilde
      (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd j fun i hi ↦ hh_nz i (by omega))) n x
  have hLr_sol : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
      Lr.IsSolution (semiDiscreteDarbouxExpansion Ar Br N X) := fun N X hX ↦ by
    rw [← hcr_eq N X hX]
    exact SemiDiscreteHyperbolicOp.IsSolution.semiDiscreteCascadePos
      ((hgen₀ _ (isSemiDiscreteSmooth_sdExpansion hA₀S hB₀S N hX)).mpr ⟨N, X, hX, rfl⟩)
      hdenPos hdaPos hdhPos
      (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadePos L₀ hL₀ hnd j
        (fun i hi ↦ hh_nz i (by omega)) _ (isSemiDiscreteSmooth_sdExpansion hA₀S hB₀S N hX)) n x)
      (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadePos L₀ hL₀ hnd (j + 1)
        (fun i hi ↦ hh_nz i (by omega)) _ (isSemiDiscreteSmooth_sdExpansion hA₀S hB₀S N hX)) n x)
  have hAr_fwd : ∀ n x, Lr.forwardDarbouxOp (Ar 0) n x = 0 := fun n x ↦
    forwardDarbouxOp_sdLast_eq_zero (r := 0) (evalCoeffN_eq_zero (fun _ ↦ hArS_raw 0) fun N ↦
      (funext₂ fun n' x' ↦ (semiDiscreteDarbouxExpansion_zero_right Ar Br N n' x').symm :
        semiDiscreteDarbouxExpansionN Ar N = semiDiscreteDarbouxExpansion Ar Br N 0) ▸
        hLr_sol N 0 (isSmoothReal_const 0)) n x
  have hseed0 : ∀ i, semiDiscreteDarbouxExpansion A₀ B₀ (ν i) (ξ i) = 0 := fun i ↦ by
    let φi := semiDiscreteDarbouxExpansion Ar Br (ν i) (ξ i)
    have hArS : ∀ m : Fin 1, IsSemiDiscreteSmooth (Ar m) := fun _ ↦ hArS_raw 0
    have hBrS : ∀ j : Fin (r + s + 1), IsSemiDiscreteSmooth (Br j) := fun j ↦ hBrS_raw _
    have hφiS : IsSemiDiscreteSmooth φi :=
      isSemiDiscreteSmooth_sdExpansion hArS hBrS (ν i) (hξS i)
    have hφi_sol := hLr_sol (ν i) (ξ i) (hξS i)
    have hD0 : ∀ x, Lr.forwardDarbouxOp φi 0 x = 0 := fun x ↦ by
      have hsplit : φi = semiDiscreteDarbouxExpansionN Ar (ν i) +
          semiDiscreteDarbouxExpansionX Br (ξ i) :=
        funext₂ (semiDiscreteDarbouxExpansion_eq_add Ar Br (ν i) (ξ i))
      rw [hsplit, Lr.forwardDarbouxOp_apply, Pi.add_apply, Pi.add_apply,
        deriv_add (sd_diff (isSemiDiscreteSmooth_sdExpansionN hArS (ν i)) 0 x)
          (sd_diff (isSemiDiscreteSmooth_sdExpansionX hBrS (hξS i)) 0 x),
        show deriv (semiDiscreteDarbouxExpansionN Ar (ν i) 0) x +
          deriv (semiDiscreteDarbouxExpansionX Br (ξ i) 0) x +
          Lr.b (0 - 1) x * (semiDiscreteDarbouxExpansionN Ar (ν i) 0 x +
            semiDiscreteDarbouxExpansionX Br (ξ i) 0 x) =
          Lr.forwardDarbouxOp (semiDiscreteDarbouxExpansionN Ar (ν i)) 0 x +
            Lr.forwardDarbouxOp (semiDiscreteDarbouxExpansionX Br (ξ i)) 0 x by
          simp only [Lr.forwardDarbouxOp_apply]; ring,
        forwardDarbouxOp_sdExpansionN Lr Ar (ν i) 0 x (fun j ↦ sd_diff (hArS j) 0 x),
        semiDiscreteDarbouxExpansionN_apply, Fin.sum_univ_one, hAr_fwd 0 x, zero_mul, zero_add,
        forwardDarbouxOp_sdExpansionX Lr Br (ξ i) 0 x (fun j ↦ sd_diff (hBrS j) 0 x)
          (fun j ↦ sm_diff (isSmoothReal_iterDeriv (hξS i) j.val) x),
        semiDiscreteDarbouxExpansionX_apply]
      exact hξode i x
    have hDn : ∀ n x, Lr.forwardDarbouxOp φi n x = 0 := fun n x ↦ by
      have hr0 : ∀ n', -Lr.a n' x ≠ 0 := fun n' ↦ neg_ne_zero.mpr (nd_at hLrnd n' x)
      have hrec : ∀ n',
          Lr.forwardDarbouxOp φi (n' + 1) x = -Lr.a n' x * Lr.forwardDarbouxOp φi n' x :=
        fun n' ↦ by
          have hev := sol_at hφi_sol n' x
          rw [Lr.eval_eq_opT_forwardDarbouxOp_add_hInv _ n' x (nd_at hLrnd n' x), Lr.opT_apply,
            hh_term n' x, mul_zero, zero_mul, add_zero] at hev; linarith
      rw [eq_solveRec1D_of_add_one (u := fun n' ↦ Lr.forwardDarbouxOp φi n' x) hr0 hrec n,
        hD0 x, solveRec1D_eq_mul_one, zero_mul]
    have hφi_zero : φi = 0 := funext₂ fun n x ↦ by
      rw [eq_sdFactorH_mul_of_forwardDarbouxOp_eq_zero hLrS hφiS hDn n x]
      have hx0 : φi n 0 = 0 := by
        dsimp only [φi, ν]; rw [semiDiscreteDarbouxExpansion_apply, Fin.sum_univ_one]
        simp only [Fin.val_zero, Int.ofNat_zero, add_zero, ← semiDiscreteDarbouxExpansionX_apply]
        have hAr0' : Ar 0 n 0 ≠ 0 := hAr0 n 0
        field_simp [hAr0']; ring
      rw [hx0, mul_zero]; rfl
    let ψi := semiDiscreteDarbouxExpansion A₀ B₀ (ν i) (ξ i)
    have hψiS := isSemiDiscreteSmooth_sdExpansion hA₀S hB₀S (ν i) (hξS i)
    have hinv := semiDiscreteCascadeInvPos_semiDiscreteCascadePos
      ((hgen₀ ψi hψiS).mpr ⟨ν i, ξ i, hξS i, rfl⟩) hdenPos hdaPos hdhPos
      (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadePos L₀ hL₀ hnd j
        (fun m hm ↦ hh_nz m (by omega)) ψi hψiS) n x)
      (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadePos L₀ hL₀ hnd (j + 1)
        (fun m hm ↦ hh_nz m (by omega)) ψi hψiS) n x)
    dsimp only [ψi] at hinv
    rw [(hcr_eq (ν i) (ξ i) (hξS i)).trans hφi_zero] at hinv
    have hinv0 : ∀ m (φ : ℤ → ℝ → ℝ), φ = 0 → semiDiscreteCascadeInvPos L₀ m φ = 0 := fun m ↦ by
      induction m with
      | zero => intro φ hφ; rw [semiDiscreteCascadeInvPos_zero]; exact hφ
      | succ m ihm =>
        intro φ hφ; rw [semiDiscreteCascadeInvPos_succ]; apply ihm
        ext n x
        rw [SemiDiscreteHyperbolicOp.forwardDarbouxInvOp_apply, hφ,
          SemiDiscreteHyperbolicOp.backwardDarbouxOp_apply]
        simp
    exact hinv.symm.trans (hinv0 r _ rfl)
  have hMdet : ∀ n x, sdMixedSeedDet r s ξ ν n x ≠ 0 :=
    sdMixedSeedDet_ne_zero_of_cascade_vanish r s ξ ν hW fun k hk1 hkr ↦ by
      obtain ⟨Ak, Bk, _, _, _, _, hBks, hceq⟩ := hcasc_exists k hkr
      refine ⟨Ak, Bk, hBks, fun i n x ↦ ?_⟩
      have h0 := congrFun (congrFun (hceq (ν i) (ξ i) (hξS i)) n) x
      rw [hseed0 i, semiDiscreteCascadePos_zero_fun] at h0; exact h0.symm
  let ω : ℤ → ℝ → ℝ := fun n x ↦
    A₀ (Fin.last r) n x / ((-1 : ℝ) ^ (r + s + 1) * sdMixedSeedDet r s ξ ν n x)
  have hMS : IsSemiDiscreteSmooth (sdMixedSeedDet r s ξ ν) := isSemiDiscreteSmooth_mk fun n ↦
    isSmoothReal_det fun i j ↦ by
      dsimp only [sdMixedSeedMatrix, Matrix.of_apply]
      split_ifs
      · exact isSmoothReal_iterDeriv (hξS i) j.val
      · exact isSmoothReal_const _
  have hden_ω : ∀ n x, (-1 : ℝ) ^ (r + s + 1) * sdMixedSeedDet r s ξ ν n x ≠ 0 := fun n x ↦
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (hMdet n x)
  have hωS : IsSemiDiscreteSmooth ω := isSemiDiscreteSmooth_div (hA₀S (Fin.last r))
    (isSemiDiscreteSmooth_mul (isSemiDiscreteSmooth_const _) hMS) hden_ω
  have hω_fun : (fun n' x' ↦ sdDarbouxCoeffVec A₀ B₀ n' x' (Fin.last (r + s + 1)) /
      (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n' x').adjugate (Fin.last (r + s + 1)) 0) = ω :=
    funext₂ fun n' x' ↦ by
      have hnot : ¬ ((Fin.last (r + s + 1)).val < s + 1) := by simp [Fin.last]
      have hidx : (⟨(Fin.last (r + s + 1)).val - (s + 1), by omega⟩ : Fin (r + 1)) =
          Fin.last r := by ext; simp [Fin.last]
      simp only [sdDarbouxCoeffVec, hnot, ↓reduceDIte, hidx, adjugate_sdColN_last, ω]
  refine ⟨ξ, ν, ω, hξS, hωS, fun n x ↦ div_ne_zero (hA₀r n x) (hden_ω n x), hW, hMdet,
    fun ψ hψS ↦ ?_⟩
  rw [hgen₀ ψ hψS]
  refine ⟨fun ⟨N, X, hX, hψ⟩ ↦ ⟨N, X, hX, ?_⟩, fun ⟨N, X, hX, hψ⟩ ↦ ⟨N, X, hX, ?_⟩⟩ <;>
    (ext n x; have hcram := semiDiscreteDarbouxExpansion_eq_semiDiscreteDarbouxSol A₀ B₀ ξ ν N X n x
      (fun i ↦ congrFun (congrFun (hseed0 i) n) x)
      (k := Fin.last (r + s + 1)) (by rw [adjugate_sdColN_last]; exact hden_ω n x)
     rw [hω_fun] at hcram; rw [hψ, hcram])

private lemma sdEvalCoeffX_cast {L : SemiDiscreteHyperbolicOp} {m n : ℕ} (h : m + 1 = n + 1)
    (B : Fin (n + 1) → ℤ → ℝ → ℝ) (k : Fin (m + 2)) (p : ℤ) (x : ℝ) :
    sdEvalCoeffX L (fun idx ↦ B (finCast h idx)) k p x =
      sdEvalCoeffX L B (finCast (by omega : m + 2 = n + 2) k) p x := by
  have h' : m = n := by omega
  subst h'
  have h1 : h = rfl := rfl
  rw [h1]
  have hf1 : (fun idx : Fin (m + 1) ↦ B (finCast rfl idx)) = B := by
    ext idx n' x'; simp [finCast_apply]
  have hf2 : finCast (by omega : m + 2 = m + 2) k = k := by ext; simp [finCast_apply]
  rw [hf1, hf2]

private lemma sdBackwardCascade_expansions (Lr : SemiDiscreteHyperbolicOp) (r s : ℕ)
    (hLrS : Lr.IsSmooth) (hLrnd : Lr.IsNonDegenerate)
    (hkr : ∀ i < r, ∀ n x, (Lr.laplaceSeriesNeg i).kInv n x ≠ 0)
    (A0 : Fin 1 → ℤ → ℝ → ℝ) (B0 : Fin (r + s + 1) → ℤ → ℝ → ℝ)
    (hA0S : ∀ i, IsSemiDiscreteSmooth (A0 i))
    (hB0S : ∀ j, IsSemiDiscreteSmooth (B0 j))
    (hA00 : ∀ n x, A0 0 n x ≠ 0) (hBtop : ∀ n x, B0 (Fin.last (r + s)) n x ≠ 0)
    (hgen_Lr : ∀ φ, IsSemiDiscreteSmooth φ →
      (Lr.IsSolution φ ↔ ∃ N X, IsSmoothReal X ∧ φ = semiDiscreteDarbouxExpansion A0 B0 N X)) :
    ∀ k ≤ r,
      ∃ (Ck : Fin (k + 1) → ℤ → ℝ → ℝ) (Dk : Fin (r + s - k + 1) → ℤ → ℝ → ℝ),
        (∀ i, IsSemiDiscreteSmooth (Ck i)) ∧ (∀ j, IsSemiDiscreteSmooth (Dk j)) ∧
        (∀ n x, Ck 0 n x ≠ 0) ∧ (∀ n x, Ck (Fin.last k) n x ≠ 0) ∧
        (∀ n x, Dk (Fin.last (r + s - k)) n x ≠ 0) ∧
        (∀ φ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth φ →
          ((Lr.laplaceSeriesNeg k).IsSolution φ ↔
            ∃ N X, IsSmoothReal X ∧ φ = semiDiscreteDarbouxExpansion Ck Dk N X)) ∧
        (∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
          semiDiscreteCascadeNeg Lr k (semiDiscreteDarbouxExpansion A0 B0 N X) =
            semiDiscreteDarbouxExpansion Ck Dk N X)
  | 0, _ => ⟨A0, B0, hA0S, hB0S, hA00, hA00, hBtop,
      fun φ hφ ↦ by rw [Lr.laplaceSeriesNeg_zero]; exact hgen_Lr φ hφ,
      fun _ _ _ ↦ semiDiscreteCascadeNeg_zero _ _⟩
  | k + 1, hkr_le => by
    obtain ⟨Ck, Dk, hCkS, hDkS, hCk0, hCkk, hDks, hgenk, hceq⟩ :=
      sdBackwardCascade_expansions Lr r s hLrS hLrnd hkr A0 B0 hA0S hB0S hA00 hBtop hgen_Lr k
        (by omega)
    let Lk := Lr.laplaceSeriesNeg k
    have hLkS := sd_laplaceSeriesNeg_isSmooth Lr hLrS hLrnd k fun i hi ↦ hkr i (by omega)
    have hLknd := laplaceSeriesNeg_isNonDegenerate hLrnd hkr k (by omega)
    have hkk := hkr k (by omega)
    have hkTk := kT_nz hLknd hkk
    have hev := evalCoeffX_eq_zero hDkS fun X hX ↦
      (funext₂ fun n x ↦ (semiDiscreteDarbouxExpansion_zero_left Ck Dk X n x).symm :
        semiDiscreteDarbouxExpansionX Dk X = semiDiscreteDarbouxExpansion Ck Dk 0 X) ▸
      (hgenk _ (isSemiDiscreteSmooth_sdExpansion hCkS hDkS 0 hX)).mpr ⟨0, X, hX, rfl⟩
    have htop := backwardDarbouxOp_sdLast_eq_zero hev
    have hm : r + s - (k + 1) + 2 = r + s - k + 1 := by omega
    let Ck' := sdBwdCoeffN Lk Ck
    let Dk_cast : Fin (r + s - (k + 1) + 2) → ℤ → ℝ → ℝ := fun j ↦ Dk (finCast hm j)
    let Dk' : Fin (r + s - (k + 1) + 1) → ℤ → ℝ → ℝ :=
      fun j ↦ Lk.backwardDarbouxOp (Dk_cast j.castSucc)
    have hDk_cast_last : Dk_cast (Fin.last (r + s - (k + 1) + 1)) =
        Dk (Fin.last (r + s - k)) := by
      dsimp only [Dk_cast]
      have hcl : (finCast hm (Fin.last (r + s - (k + 1) + 1)) : Fin (r + s - k + 1)) =
          Fin.last (r + s - k) := by ext; simp [finCast_apply, Fin.last]; omega
      rw [hcl]
    have hev_cast : ∀ m : Fin (r + s - (k + 1) + 3), ∀ n' x',
        sdEvalCoeffX Lk Dk_cast m n' x' = 0 := fun m n' x' ↦ by
      rw [show Dk_cast = fun j ↦ Dk (finCast hm j) from rfl, sdEvalCoeffX_cast hm Dk m n' x']
      exact hev _ n' x'
    have hcast_eq : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ),
        semiDiscreteDarbouxExpansion Ck Dk_cast N X =
          semiDiscreteDarbouxExpansion Ck Dk N X := fun N X ↦ by
      ext n' x'; simp only [semiDiscreteDarbouxExpansion_apply, Dk_cast]; congr 1
      have hterm : ∀ j : Fin (r + s - (k + 1) + 2),
          Dk (finCast hm j) n' x' * deriv^[j.val] X x' =
            Dk (finCast hm j) n' x' * deriv^[(finCast hm j).val] X x' :=
        fun j ↦ by simp only [finCast_apply]
      simp_rw [hterm]
      exact sum_fin_cast_eq hm fun j ↦ Dk j n' x' * deriv^[j.val] X x'
    refine ⟨Ck', Dk', isSemiDiscreteSmooth_sdBwdCoeffN hLkS hCkS,
      fun j ↦ isSemiDiscreteSmooth_backwardDarbouxOp hLkS (hDkS _), fun n x ↦ ?_,
      fun n x ↦ ?_, fun n x ↦ ?_, fun φ hφ ↦ ?_, fun N X hX ↦ ?_⟩
    · dsimp only [Ck']; rw [sdBwdCoeffN_apply, sdShiftCoeff_zero]
      exact mul_ne_zero (nd_at hLknd n x) (hCk0 n x)
    · dsimp only [Ck']; rw [sdBwdCoeffN_apply, sdShiftCoeff_last]; exact hCkk (n + 1) x
    · have hpen := backwardDarbouxOp_sdPenult_eq hLkS (s := r + s - (k + 1))
        (fun idx ↦ hDkS _) hev_cast n x
      dsimp only [Dk', Dk_cast] at hpen ⊢
      rw [hpen]
      have hcl : (finCast hm (Fin.last (r + s - (k + 1) + 1)) : Fin (r + s - k + 1)) =
          Fin.last (r + s - k) := by ext; simp [finCast_apply, Fin.last]; omega
      rw [hcl]
      exact mul_ne_zero (neg_ne_zero.mpr (hkTk n x)) (hDks n x)
    · have hden : ∀ n x, Lk.a n x * Lk.kInv n x ≠ 0 := fun n x ↦
        mul_ne_zero (nd_at hLknd n x) (hkk n x)
      have hda : ∀ n x, DifferentiableAt ℝ (Lk.a n) x := fun n x ↦ sd_diff (isSmooth_a hLkS) n x
      rw [Lr.laplaceSeriesNeg_succ k]; constructor
      · intro hφsol
        have hinvS := isSemiDiscreteSmooth_backwardDarbouxInvOp hLkS hLknd hkk hφ
        obtain ⟨N, X, hX, hNM⟩ := (hgenk _ hinvS).mp
          (hφsol.backwardDarbouxInvOp hden hda fun n x ↦ sd_diff hinvS n x)
        refine ⟨N, X, hX, ?_⟩; ext n x
        rw [← Lk.backwardDarbouxOp_backwardDarbouxInvOp φ n x (hden n x) (hden (n + 1) x)
          (sol_at hφsol n x), hNM, ← hcast_eq N X]
        exact backwardDarbouxOp_sdExpansion_succ (r := k) (s := r + s - (k + 1)) Lk Ck
          Dk_cast N X n x (by rw [hDk_cast_last]; exact htop n x)
      · rintro ⟨N, X, hX, rfl⟩
        have hrew : semiDiscreteDarbouxExpansion Ck' Dk' N X =
            Lk.backwardDarbouxOp (semiDiscreteDarbouxExpansion Ck Dk N X) := by
          rw [← hcast_eq N X]
          exact funext₂ fun n x ↦ (backwardDarbouxOp_sdExpansion_succ (r := k)
            (s := r + s - (k + 1)) Lk Ck Dk_cast N X n x
            (by rw [hDk_cast_last]; exact htop n x)).symm
        have hexS := isSemiDiscreteSmooth_sdExpansion hCkS hDkS N hX
        rw [hrew]; exact ((hgenk _ hexS).mpr ⟨N, X, hX, rfl⟩).backwardDarbouxOp hkTk hda
          (fun n x ↦ sd_diff hexS n x)
    · rw [semiDiscreteCascadeNeg_succ, hceq N X hX, ← hcast_eq N X]; ext n x
      exact backwardDarbouxOp_sdExpansion_succ (r := k) (s := r + s - (k + 1)) Lk Ck
        Dk_cast N X n x (by rw [hDk_cast_last]; exact htop n x)

/-- **Theorem 8 (converse direction)**: given smooth linearly
independent seed functions `ξ_1(x), ..., ξ_{r+s+1}(x)` (`\det W(ξ) ≠ 0`), discrete seeds
`ν_{1,n}, ..., ν_{r+s+1,n}` with nonvanishing terminal coefficient and nonvanishing intermediate
Laplace invariants along the `r + s` backward Laplace steps from `L_r = sdTerminalOp r s ξ ν`,
and any smooth nowhere-zero weight `ω_n(x)`, there exists a smooth non-degenerate semi-discrete
hyperbolic operator `L₀` whose Laplace series terminates at `r` and `-s` and whose general smooth
solution is given by `semiDiscreteDarbouxSol r s ω ξ ν X N`. -/
theorem theorem8_converse (r s : ℕ) (ξ : Fin (r + s + 1) → ℝ → ℝ)
    (ν : Fin (r + s + 1) → ℤ → ℝ) (ω : ℤ → ℝ → ℝ) (hξ : ∀ i, IsSmoothReal (ξ i))
    (hωS : IsSemiDiscreteSmooth ω) (hω0 : ∀ n x, ω n x ≠ 0)
    (hW : ∀ x, sdWronskianDet (r + s + 1) ξ x ≠ 0)
    (hBtop : ∀ n x, sdTerminalCoeffB r s ξ ν (Fin.last (r + s)) n x ≠ 0)
    (hk : ∀ i < r + s, ∀ n x, ((sdTerminalOp r s ξ ν).laplaceSeriesNeg i).kInv n x ≠ 0) :
    ∃ L₀ : SemiDiscreteHyperbolicOp,
      L₀.IsSmooth ∧ L₀.IsNonDegenerate ∧
      (∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0) ∧
      (∀ n x, (L₀.laplaceSeriesPos r).hInv n x = 0) ∧
      (∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0) ∧
      (∀ n x, (L₀.laplaceSeriesNeg s).kInv n x = 0) ∧
      (∀ ψ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth ψ →
        (L₀.IsSolution ψ ↔
          ∃ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X ∧
            ψ = semiDiscreteDarbouxSol r s ω ξ ν X N)) := by
  let Lr := sdTerminalOp r s ξ ν
  let A0 : Fin 1 → ℤ → ℝ → ℝ := fun _ _ _ ↦ 1
  let B0 := sdTerminalCoeffB r s ξ ν
  obtain ⟨hLrS, hLr_nd, hh0_Lr, hB0S, hseeds0, hgen_Lr⟩ := sdTerminalOp_props r s ξ ν hξ hW hBtop
  have hkr : ∀ i < r, ∀ n x, (Lr.laplaceSeriesNeg i).kInv n x ≠ 0 := fun i hi ↦ hk i (by omega)
  have hcasc_neg := sdBackwardCascade_expansions Lr r s hLrS hLr_nd hkr A0 B0
    (fun _ ↦ isSemiDiscreteSmooth_const 1) hB0S (fun _ _ ↦ one_ne_zero) hBtop hgen_Lr
  obtain ⟨Cr, Dr_raw, hCrS, hDrS_raw, _, hCrr, hDrs_raw, hgen_base, hceq_r⟩ := hcasc_neg r le_rfl
  let Lbase := Lr.laplaceSeriesNeg r
  have hLbaseS := sd_laplaceSeriesNeg_isSmooth Lr hLrS hLr_nd r hkr
  have hLbasend := laplaceSeriesNeg_isNonDegenerate hLr_nd hkr r le_rfl
  let Dr : Fin (s + 1) → ℤ → ℝ → ℝ := fun j ↦ Dr_raw (finCast (by omega) j)
  have hDrs : ∀ n x, Dr (Fin.last s) n x ≠ 0 := fun n x ↦ by
    dsimp only [Dr]
    have hcl : (finCast (by omega : s + 1 = r + s - r + 1) (Fin.last s) :
        Fin (r + s - r + 1)) = Fin.last (r + s - r) := by ext; simp [finCast_apply, Fin.last]
    rw [hcl]; exact hDrs_raw n x
  have hceq_base : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
      semiDiscreteCascadeNeg Lr r (semiDiscreteDarbouxExpansion A0 B0 N X) =
        semiDiscreteDarbouxExpansion Cr Dr N X := fun N X hX ↦ by
    rw [hceq_r N X hX]; ext n x; simp only [semiDiscreteDarbouxExpansion_apply, Dr]; congr 1
    have hterm : ∀ j : Fin (s + 1),
        Dr_raw (finCast (by omega : s + 1 = r + s - r + 1) j) n x * deriv^[j.val] X x =
          Dr_raw (finCast (by omega : s + 1 = r + s - r + 1) j) n x *
            deriv^[(finCast (by omega : s + 1 = r + s - r + 1) j).val] X x :=
      fun j ↦ by simp only [finCast_apply]
    simp_rw [hterm]
    exact (sum_fin_cast_eq (by omega : s + 1 = r + s - r + 1)
      fun j ↦ Dr_raw j n x * deriv^[j.val] X x).symm
  have hMdet : ∀ n x, sdMixedSeedDet r s ξ ν n x ≠ 0 :=
    sdMixedSeedDet_ne_zero_of_cascade_vanish r s ξ ν hW fun m hm1 hmr ↦ by
      obtain ⟨Ck, Dk, _, _, _, _, hDks, _, hceq_k⟩ := hcasc_neg (r - m) (by omega)
      refine ⟨Ck, fun j ↦ Dk (finCast (by omega : s + m + 1 = r + s - (r - m) + 1) j),
        fun n x ↦ ?_, fun i n x ↦ ?_⟩
      · have hcl : (finCast (by omega : s + m + 1 = r + s - (r - m) + 1)
            (Fin.last (s + m)) : Fin (r + s - (r - m) + 1)) =
            Fin.last (r + s - (r - m)) := by ext; simp [finCast_apply, Fin.last]; omega
        dsimp only; rw [hcl]; exact hDks n x
      · have h0 := congrFun (congrFun (hceq_k (ν i) (ξ i) (hξ i)) n) x
        have hvan0 : semiDiscreteDarbouxExpansion A0 B0 (ν i) (ξ i) = 0 := funext₂ (hseeds0 i)
        rw [hvan0, semiDiscreteCascadeNeg_zero_fun] at h0
        have hrew : semiDiscreteDarbouxExpansion Ck
              (fun idx : Fin (s + m + 1) ↦
                Dk (finCast (by omega : s + m + 1 = r + s - (r - m) + 1) idx))
              (ν i) (ξ i) n x =
            semiDiscreteDarbouxExpansion Ck Dk (ν i) (ξ i) n x := by
          simp only [semiDiscreteDarbouxExpansion_apply]; congr 1
          have hterm : ∀ j : Fin (s + m + 1),
              Dk (finCast (by omega : s + m + 1 = r + s - (r - m) + 1) j) n x *
                deriv^[j.val] (ξ i) x =
              Dk (finCast (by omega : s + m + 1 = r + s - (r - m) + 1) j) n x *
                deriv^[(finCast (by omega : s + m + 1 = r + s - (r - m) + 1) j).val] (ξ i) x :=
            fun j ↦ by simp only [finCast_apply]
          simp_rw [hterm]
          exact sum_fin_cast_eq (by omega : s + m + 1 = r + s - (r - m) + 1)
            fun j ↦ Dk j n x * deriv^[j.val] (ξ i) x
        rw [hrew, ← h0]; rfl
  have hden_ω₀ : ∀ n x, (-1 : ℝ) ^ (r + s + 1) * sdMixedSeedDet r s ξ ν n x ≠ 0 := fun n x ↦
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (hMdet n x)
  let ω₀ : ℤ → ℝ → ℝ := fun n x ↦
    Cr (Fin.last r) n x / ((-1 : ℝ) ^ (r + s + 1) * sdMixedSeedDet r s ξ ν n x)
  have hMS : IsSemiDiscreteSmooth (sdMixedSeedDet r s ξ ν) := isSemiDiscreteSmooth_mk fun n ↦
    isSmoothReal_det fun i j ↦ by
      dsimp only [sdMixedSeedMatrix, Matrix.of_apply]
      split_ifs
      · exact isSmoothReal_iterDeriv (hξ i) j.val
      · exact isSmoothReal_const _
  have hω₀S : IsSemiDiscreteSmooth ω₀ := isSemiDiscreteSmooth_div (hCrS (Fin.last r))
    (isSemiDiscreteSmooth_mul (isSemiDiscreteSmooth_const _) hMS) hden_ω₀
  have hω₀0 : ∀ n x, ω₀ n x ≠ 0 := fun n x ↦ div_ne_zero (hCrr n x) (hden_ω₀ n x)
  have hω₀_fun : (fun n' x' ↦ sdDarbouxCoeffVec Cr Dr n' x' (Fin.last (r + s + 1)) /
      (semiDiscreteDarbouxMatrix r s ξ ν 0 0 n' x').adjugate (Fin.last (r + s + 1)) 0) = ω₀ :=
    funext₂ fun n' x' ↦ by
      have hnot : ¬ ((Fin.last (r + s + 1)).val < s + 1) := by simp [Fin.last]
      have hidx : (⟨(Fin.last (r + s + 1)).val - (s + 1), by omega⟩ : Fin (r + 1)) =
          Fin.last r := by ext; simp [Fin.last]
      simp only [sdDarbouxCoeffVec, hnot, ↓reduceDIte, hidx, adjugate_sdColN_last, ω₀]
  have hexp_base_sol : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
      semiDiscreteDarbouxExpansion Cr Dr N X = semiDiscreteDarbouxSol r s ω₀ ξ ν X N :=
    fun N X hX ↦ by
      ext n x
      have hcram := semiDiscreteDarbouxExpansion_eq_semiDiscreteDarbouxSol Cr Dr ξ ν N X n x
        (fun i ↦ by
          have h0 := congrFun (congrFun (hceq_base (ν i) (ξ i) (hξ i)) n) x
          have hvan0 : semiDiscreteDarbouxExpansion A0 B0 (ν i) (ξ i) = 0 := funext₂ (hseeds0 i)
          rw [hvan0, semiDiscreteCascadeNeg_zero_fun] at h0; exact h0.symm)
        (k := Fin.last (r + s + 1)) (by rw [adjugate_sdColN_last]; exact hden_ω₀ n x)
      rw [hω₀_fun] at hcram; exact hcram
  obtain ⟨γ, hγS, hγ0, hgauge_r, hh_base_nz⟩ :=
    laplaceSeriesPos_laplaceSeriesNeg_gauge Lr r hLrS hLr_nd hkr
  have hk_base_nz : ∀ i < s, ∀ n x, (Lbase.laplaceSeriesNeg i).kInv n x ≠ 0 := fun i hi n x ↦ by
    dsimp only [Lbase]; rw [laplaceSeriesNeg_add_idx]; exact hk (r + i) (by omega) n x
  have hDr_eq : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ),
      semiDiscreteDarbouxExpansion Cr Dr N X = semiDiscreteDarbouxExpansion Cr Dr_raw N X :=
    fun N X ↦ by
      ext n' x'; simp only [semiDiscreteDarbouxExpansion_apply, Dr]; congr 1
      have hterm : ∀ j : Fin (s + 1),
          Dr_raw (finCast (by omega : s + 1 = r + s - r + 1) j) n' x' * deriv^[j.val] X x' =
            Dr_raw (finCast (by omega : s + 1 = r + s - r + 1) j) n' x' *
              deriv^[(finCast (by omega : s + 1 = r + s - r + 1) j).val] X x' :=
        fun j ↦ by simp only [finCast_apply]
      simp_rw [hterm]
      exact sum_fin_cast_eq (by omega : s + 1 = r + s - r + 1)
        fun j ↦ Dr_raw j n' x' * deriv^[j.val] X x'
  have hk_base_term : ∀ n x, (Lbase.laplaceSeriesNeg s).kInv n x = 0 :=
    (theorem7_converse_exact r s Lbase hLbaseS hLbasend Cr Dr hCrS (fun j ↦ hDrS_raw _) hCrr hDrs
      hh_base_nz hk_base_nz
      (fun N X hX ↦ (hgen_base _
        (isSemiDiscreteSmooth_sdExpansion hCrS (fun j ↦ hDrS_raw _) N hX)).mpr
        ⟨N, X, hX, hDr_eq N X⟩)).2
  let g : ℤ → ℝ → ℝ := fun n x ↦ ω₀ n x / ω n x
  have hgS : IsSemiDiscreteSmooth g := isSemiDiscreteSmooth_div hω₀S hωS hω0
  have hg0 : ∀ n x, g n x ≠ 0 := fun n x ↦ div_ne_zero (hω₀0 n x) (hω0 n x)
  let L₀ := Lbase.gaugeTransform g
  refine ⟨L₀, gaugeTransform_isSmooth hLbaseS hgS hg0,
    SemiDiscreteHyperbolicOp.gaugeTransform_isNonDegenerate hLbasend hg0,
    fun j hj n x ↦ ?_, fun n x ↦ ?_, fun i hi n x ↦ ?_, fun n x ↦ ?_, fun ψ hψS ↦ ?_⟩
  · dsimp only [L₀]
    rw [laplaceSeriesPos_gaugeTransform Lbase j g hLbaseS hLbasend
        (fun m hm ↦ hh_base_nz m (by omega)) hgS hg0,
      (Lbase.laplaceSeriesPos j).gaugeTransform_hInv g n x
        (nd_at (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hLbasend j) n x)
        (hg0 n x) (hg0 (n + 1) x)]
    exact hh_base_nz j hj n x
  · dsimp only [L₀]
    rw [laplaceSeriesPos_gaugeTransform Lbase r g hLbaseS hLbasend hh_base_nz hgS hg0,
      (Lbase.laplaceSeriesPos r).gaugeTransform_hInv g n x
        (nd_at (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hLbasend r) n x)
        (hg0 n x) (hg0 (n + 1) x),
      hgauge_r, Lr.gaugeTransform_hInv γ n x (nd_at hLr_nd n x) (hγ0 n x) (hγ0 (n + 1) x),
      hh0_Lr n x]
  · dsimp only [L₀]
    rw [laplaceSeriesNeg_gaugeTransform Lbase i g hLbaseS hLbasend
        (fun m hm ↦ hk_base_nz m (by omega)) hgS hg0,
      (Lbase.laplaceSeriesNeg i).gaugeTransform_kInv (fun n' x' ↦ g (n' + (i : ℤ)) x') n x
        (nd_at (laplaceSeriesNeg_isNonDegenerate hLbasend hk_base_nz i (Nat.le_of_lt hi)) n x)
        (hg0 (n + (i : ℤ)) x) (hg0 (n + 1 + (i : ℤ)) x)
        (sd_diff (isSmooth_a (sd_laplaceSeriesNeg_isSmooth Lbase hLbaseS hLbasend i
          fun m hm ↦ hk_base_nz m (by omega))) n x)
        (sd_diff hgS (n + (i : ℤ)) x) (sd_diff hgS (n + 1 + (i : ℤ)) x)]
    exact hk_base_nz i hi n x
  · dsimp only [L₀]
    rw [laplaceSeriesNeg_gaugeTransform Lbase s g hLbaseS hLbasend hk_base_nz hgS hg0,
      (Lbase.laplaceSeriesNeg s).gaugeTransform_kInv (fun n' x' ↦ g (n' + (s : ℤ)) x') n x
        (nd_at (laplaceSeriesNeg_isNonDegenerate hLbasend hk_base_nz s le_rfl) n x)
        (hg0 (n + (s : ℤ)) x) (hg0 (n + 1 + (s : ℤ)) x)
        (sd_diff (isSmooth_a (sd_laplaceSeriesNeg_isSmooth Lbase hLbaseS hLbasend s
          hk_base_nz)) n x)
        (sd_diff hgS (n + (s : ℤ)) x) (sd_diff hgS (n + 1 + (s : ℤ)) x),
      hk_base_term n x]
  · rw [Lbase.gaugeTransform_isSolution_iff g ψ hg0 (fun n x ↦ sd_diff hgS n x)
        (fun n x ↦ sd_diff hψS n x),
      hgen_base _ (isSemiDiscreteSmooth_mul hgS hψS)]
    refine ⟨fun ⟨N, X, hX, heq⟩ ↦ ⟨N, X, hX, ?_⟩, fun ⟨N, X, hX, hψ⟩ ↦ ⟨N, X, hX, ?_⟩⟩
    · ext n x; have h0 := congrFun (congrFun heq n) x
      rw [← hDr_eq N X, hexp_base_sol N X hX] at h0
      simp only [semiDiscreteDarbouxSol_apply, g, ω₀] at h0 ⊢
      have h1 := hω0 n x; have h3 := hCrr n x; have h4 := hMdet n x
      field_simp [h1, h3, h4] at h0; linarith
    · rw [hψ, ← hDr_eq N X, hexp_base_sol N X hX]; ext n x
      simp only [semiDiscreteDarbouxSol_apply, g, ω₀]
      have h1 := hω0 n x; have h3 := hCrr n x; have h4 := hMdet n x
      field_simp [h1, h3, h4]

/-- **Intended-domain non-vacuity witness** for `theorem8_converse` at `(r, s) = (1, 0)`:
with `ξ_1(x) = e^x`, `ξ_2(x) = e^{2x}`, `ν_{1,n} = 2^n`, `ν_{2,n} = -3^n`, and `ω_n(x) = 1`, all
determinant and Laplace-invariant nonvanishing hypotheses hold globally and produce a genuine
non-degenerate operator `L₀` with `h_0 ≠ 0`, `h_1 = 0`, `k_0 = 0`, and general solution given by the
`3 × 3` semi-discrete Darboux determinant formula. -/
theorem theorem8_converse_nonvacuity_example :
    ∃ L₀ : SemiDiscreteHyperbolicOp,
      L₀.IsSmooth ∧ L₀.IsNonDegenerate ∧
      (∀ n x, L₀.hInv n x ≠ 0) ∧
      (∀ n x, (L₀.laplaceSeriesPos 1).hInv n x = 0) ∧
      (∀ n x, L₀.kInv n x = 0) ∧
      (∀ ψ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth ψ →
        (L₀.IsSolution ψ ↔
          ∃ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X ∧
            ψ = semiDiscreteDarbouxSol 1 0 (fun _ _ ↦ 1)
              (Fin.cases (fun x ↦ Real.exp x) (fun _ x ↦ Real.exp (2 * x)))
              (Fin.cases (fun n ↦ (2 : ℝ) ^ n) (fun _ n ↦ -((3 : ℝ) ^ n))) X N)) := by
  let ξ : Fin 2 → ℝ → ℝ := Fin.cases (fun x ↦ Real.exp x) (fun _ x ↦ Real.exp (2 * x))
  let ν : Fin 2 → ℤ → ℝ := Fin.cases (fun n ↦ (2 : ℝ) ^ n) (fun _ n ↦ -((3 : ℝ) ^ n))
  let ω : ℤ → ℝ → ℝ := fun _ _ ↦ 1
  have hξ : ∀ i, IsSmoothReal (ξ i) := fun i ↦ (isSmoothReal_iff _).mpr (Fin.cases Real.contDiff_exp
    (fun _ ↦ Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) i)
  have hd0 : ∀ x, deriv (ξ 0) x = Real.exp x := fun x ↦ by
    change deriv Real.exp x = Real.exp x; rw [Real.deriv_exp]
  have hd1 : ∀ x, deriv (ξ 1) x = 2 * Real.exp (2 * x) := fun x ↦ by
    change deriv (fun t ↦ Real.exp (2 * t)) x = 2 * Real.exp (2 * x)
    simp [mul_comm]
  have hW : ∀ x, sdWronskianDet 2 ξ x ≠ 0 := fun x ↦ by
    rw [sdWronskianDet_apply, Matrix.det_fin_two]
    simp only [sdWronskian, Matrix.of_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero,
      Function.iterate_one, id_eq, hd0, hd1]
    have hpos : 0 < Real.exp x * (2 * Real.exp (2 * x)) - Real.exp x * Real.exp (2 * x) := by
      rw [show Real.exp x * (2 * Real.exp (2 * x)) - Real.exp x * Real.exp (2 * x) =
        Real.exp x * Real.exp (2 * x) by ring]; positivity
    exact ne_of_gt hpos
  let P : ℤ → ℝ → ℝ := fun n x ↦ (3 : ℝ) ^ n * Real.exp x + (2 : ℝ) ^ n * Real.exp (2 * x)
  have hPpos : ∀ n x, 0 < P n x := fun n x ↦ by dsimp only [P]; positivity
  have hBtop_eq : ∀ n x, sdTerminalCoeffB 1 0 ξ ν (Fin.last 1) n x =
      P n x / sdWronskianDet 2 ξ x :=
    fun n x ↦ by
      rw [sdTerminalCoeffB]; congr 1
      · have hcol : sdColX 0 1 (Fin.last 1) = (1 : Fin 3) := by ext; simp [sdColX, Fin.last]
        rw [hcol, Matrix.adjugate_apply]
        let M := (semiDiscreteDarbouxMatrix 0 (1 + 0)
          (fun i ↦ ξ (finCast (by omega) i)) (fun i ↦ ν (finCast (by omega) i)) 0 0 n x)
          |>.updateRow 0 (Pi.single 1 (1 : ℝ))
        change M.det = P n x
        rw [Matrix.det_fin_three]
        have h00 : M 0 0 = 0 := by simp [M]
        have h01 : M 0 1 = 1 := by simp [M]
        have h02 : M 0 2 = 0 := by simp [M]
        have hm1 : ∀ k : Fin 3, M 1 k =
            semiDiscreteDarbouxRow 0 1 (ξ 0) (ν 0) n x k := fun k ↦ by
          dsimp only [M]
          rw [show (1 : Fin 3) = Fin.succ 0 from rfl, Matrix.updateRow_ne (Fin.succ_ne_zero 0),
            semiDiscreteDarbouxMatrix_succ]
          simp [finCast_apply]
        have hm2 : ∀ k : Fin 3, M 2 k =
            semiDiscreteDarbouxRow 0 1 (ξ 1) (ν 1) n x k := fun k ↦ by
          dsimp only [M]
          rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Matrix.updateRow_ne (Fin.succ_ne_zero 1),
            semiDiscreteDarbouxMatrix_succ]
          simp [finCast_apply]
        have h10 : M 1 0 = Real.exp x := by simp [hm1 0, semiDiscreteDarbouxRow]; rfl
        have h12 : M 1 2 = (2 : ℝ) ^ n := by simp [hm1 2, semiDiscreteDarbouxRow]; rfl
        have h20 : M 2 0 = Real.exp (2 * x) := by simp [hm2 0, semiDiscreteDarbouxRow]; rfl
        have h22 : M 2 2 = -((3 : ℝ) ^ n) := by simp [hm2 2, semiDiscreteDarbouxRow]; rfl
        rw [h00, h01, h02, h10, h12, h20, h22]; simp only [P]; ring
      · norm_num
  have hBtop : ∀ n x, sdTerminalCoeffB 1 0 ξ ν (Fin.last 1) n x ≠ 0 := fun n x ↦ by
    rw [hBtop_eq n x]; exact div_ne_zero (ne_of_gt (hPpos n x)) (hW x)
  let L₁ := sdTerminalOp 1 0 ξ ν
  have ha_eq : ∀ n x, L₁.a n x = -(P (n + 1) x / P n x) := fun n x ↦ by
    dsimp only [L₁, sdTerminalOp]; rw [hBtop_eq (n + 1) x, hBtop_eq n x]
    have h1 := hW x; have h2 := ne_of_gt (hPpos n x); field_simp [h1, h2]
  have hdP : ∀ m x, HasDerivAt (P m)
      ((3 : ℝ) ^ m * Real.exp x + (2 : ℝ) ^ m * (2 * Real.exp (2 * x))) x := fun m x ↦ by
    dsimp only [P]
    refine ((Real.hasDerivAt_exp x).const_mul ((3 : ℝ) ^ m)).add
      ((((((hasDerivAt_id x).const_mul (2 : ℝ)).exp).const_mul ((2 : ℝ) ^ m))).congr_deriv ?_)
    simp only [id_eq, mul_one]; ring
  have hk : ∀ i < 1 + 0, ∀ n x, ((sdTerminalOp 1 0 ξ ν).laplaceSeriesNeg i).kInv n x ≠ 0 := by
    intro i hi n x; have hi0 : i = 0 := by omega
    subst hi0; rw [L₁.laplaceSeriesNeg_zero, L₁.kInv_apply]
    have hda : deriv (L₁.a n) x =
        ((3 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp x * Real.exp (2 * x)) / (P n x) ^ 2 := by
      have hder := (((hdP (n + 1) x).div (hdP n x) (ne_of_gt (hPpos n x))).neg).deriv
      change deriv (fun x' ↦ -(P (n + 1) x' / P n x')) x = _ at hder
      rw [show L₁.a n = fun x' ↦ -(P (n + 1) x' / P n x') from funext (ha_eq n), hder]
      have h3 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      dsimp only [P]; rw [h3, h2]; ring
    rw [hda, ha_eq n x, show L₁.b n x = 0 from rfl, show L₁.c n x = 0 from rfl]
    have hsimp : (0 : ℝ) / -(P (n + 1) x / P n x) -
        ((3 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp x * Real.exp (2 * x)) / (P n x) ^ 2 /
          -(P (n + 1) x / P n x) - 0 =
        ((3 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp x * Real.exp (2 * x)) / (P n x * P (n + 1) x) := by
      have hp0 := ne_of_gt (hPpos n x); have hp1 := ne_of_gt (hPpos (n + 1) x)
      field_simp [hp0, hp1]; ring
    rw [hsimp]; have := hPpos n x; have := hPpos (n + 1) x
    exact ne_of_gt (by positivity)
  obtain ⟨L₀, hL₀S, hnd, hh0, hh1, _, hk0, hgen⟩ :=
    theorem8_converse 1 0 ξ ν ω hξ (isSemiDiscreteSmooth_const 1) (fun _ _ ↦ one_ne_zero)
      hW hBtop hk
  exact ⟨L₀, hL₀S, hnd, fun n x ↦ by simpa [L₀.laplaceSeriesPos_zero] using hh0 0 (by omega) n x,
    hh1, fun n x ↦ by simpa [L₀.laplaceSeriesNeg_zero] using hk0 n x, hgen⟩

end Papers.arxiv_2506_18603
end

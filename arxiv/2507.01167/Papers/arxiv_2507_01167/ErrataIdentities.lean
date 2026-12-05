/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.Defs
import PaperLib.Analysis.Asymptotics.Tauberian.InghamKernel
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kernel Normalization and Vectorized HAC Derivative Discrepancies

Formal counterexamples and repaired identities on canonical carriers for the kernel normalization
and HAC derivative discrepancies in `arXiv:2507.01167v1`
(`AR_CUE_Uniform_July_01_2025_Final.tex`), proved under standard
Lean axioms:

1. **Kernel normalization at zero (`Defn`, L334 vs Section 5, L1232)**:
   `admissibleKernel_hacLongRunVar_eq_zero` proves that any kernel in `IsAdmissibleKernel`
   (`k(0) = 0`) vanishing outside `(-1, 1)` forces `hacLongRunVar`, `cueCriterion`, and
   `subsetARStat` to vanish identically at unit bandwidth `a_n = 1`, whereas
   `truncatedKernel_isStandardHACKernel` verifies that `k(x) = max (1 - |x|) 0` belongs to the
   repaired class `IsStandardHACKernel` (`k(0) = 1`).
2. **Vectorized HAC derivative vs single-sided cross-derivative (`eq:Lambda_hat`, L618 vs
   `eq:Def_A_hat`, L756, `L1835`, and Appendix B.5, L2118–2135)**:
   `lambdaHat_derivative_mismatch` constructs a smooth `d = 2, d_γ = 1` moment function where
   `∂ vec(Ω̂_n) / ∂ γ' = lambdaHatOne + lambdaHatTwo ≠ lambdaHatTwo`, and
   `kronRowContract_lambdaHatOne_add_two_eq` proves the repaired contraction identity.

## Main declarations

* `admissibleKernel_hacLongRunVar_eq_zero`: degeneracy of `IsAdmissibleKernel` (`k(0) = 0`) at
  unit bandwidth `a_n = 1`.
* `truncatedKernel`, `truncatedKernel_isStandardHACKernel`: Bartlett tent kernel `max (1 - |x|) 0`
  and proof of `IsStandardHACKernel`.
* `dOmegaTilde`, `lambdaHat_derivative_mismatch`, `kronRowContract_lambdaHatOne_add_two_eq`:
  exact Fréchet derivative of `vec(Ω̂_n)` and symmetric Kronecker contraction identity.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 2, `Defn` (L331–338) & Section 5 (L1232): `admissibleKernel_hacLongRunVar_eq_zero`,
    `truncatedKernel`, `truncatedKernel_isStandardHACKernel`.
  * Section 3, `eq:Lambda_hat` (L618), `eq:Def_A_hat` (L756), Appendix B.5 (L2118–2135):
    `dOmegaTilde`, `lambdaHat_derivative_mismatch`, `kronRowContract_lambdaHatOne_add_two_eq`.

-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

/-! ### 1. Kernel Normalization Discrepancy (`Defn`, L334 vs `k(0) = 1`) -/

section Erratum1

private lemma one_le_abs_nat_sub {t s : ℕ} (hne : t ≠ s) : 1 ≤ |(t : ℝ) - (s : ℝ)| := by
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · have hle : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_nonpos (by linarith)]; linarith
  · exact absurd rfl hne
  · have hle : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Every kernel in `IsAdmissibleKernel` (`k(0) = 0`) vanishing outside `(-1, 1)` forces the HAC
long-run covariance matrix, the CUE criterion, and (on any nonempty nuisance slice) the subset AR
statistic to vanish identically at unit bandwidth `a_n = 1`. -/
theorem admissibleKernel_hacLongRunVar_eq_zero {Ω : Type*} {d d_β d_γ : ℕ}
    {Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))} {k : ℝ → ℝ}
    (hk : IsAdmissibleKernel k) (hsupp : ∀ x : ℝ, 1 ≤ |x| → k x = 0)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    hacLongRunVar k (fun _ ↦ 1) g n β γ ω = 0 ∧
      cueCriterion k (fun _ ↦ 1) g n β γ ω = 0 ∧
      ({γ' : Fin d_γ → ℝ | (β, γ') ∈ Θ}.Nonempty →
        subsetARStat Θ k (fun _ ↦ 1) g n β ω = 0) := by
  have hweight : ∀ t s : ℕ, k ((t : ℝ) - (s : ℝ)) = 0 := fun t s ↦ by
    rcases eq_or_ne t s with rfl | hne
    · simp [isAdmissibleKernel_zero hk]
    · exact hsupp _ (one_le_abs_nat_sub hne)
  have hhac : ∀ γ' : Fin d_γ → ℝ, hacLongRunVar k (fun _ ↦ 1) g n β γ' ω = 0 := fun γ' ↦ by
    ext i j; simp [hacLongRunVar_apply, hweight]
  have hcue : ∀ γ' : Fin d_γ → ℝ, cueCriterion k (fun _ ↦ 1) g n β γ' ω = 0 := fun γ' ↦ by
    simp [cueCriterion_def, hhac γ']
  refine ⟨hhac γ, hcue γ, fun ⟨γ₀, hγ₀⟩ ↦ ?_⟩
  rw [subsetARStat_def]
  have himg : ((fun γ' : Fin d_γ → ℝ ↦ cueCriterion k (fun _ ↦ 1) g n β γ' ω) ''
      {γ' | (β, γ') ∈ Θ}) = {(0 : ℝ)} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff, hcue]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨γ₀, hγ₀, hy.symm⟩⟩
  rw [himg, csInf_singleton]

/-- Standard Bartlett / truncated tent kernel `k(x) = max (1 - |x|) 0` on `ℝ`. -/
def truncatedKernel (x : ℝ) : ℝ :=
  max (1 - |x|) 0

/-- Defining equation of `truncatedKernel`. -/
theorem truncatedKernel_def (x : ℝ) : truncatedKernel x = max (1 - |x|) 0 := rfl

/-- Evaluation formula for `truncatedKernel`. -/
@[simp]
theorem truncatedKernel_apply (x : ℝ) : truncatedKernel x = max (1 - |x|) 0 := rfl

/-- The Bartlett tent kernel `k(x) = max (1 - |x|) 0` belongs to the repaired `k(0) = 1` class
`IsStandardHACKernel` with Fourier transform equal to the non-negative Fejér kernel. -/
theorem truncatedKernel_isStandardHACKernel : IsStandardHACKernel truncatedKernel := by
  have hsupp_out : ∀ x : ℝ, 1 ≤ |x| → truncatedKernel x = 0 :=
    fun x hx ↦ max_eq_right (by linarith)
  have hcomp : HasCompactSupport truncatedKernel :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
      fun x hx ↦ by
        by_contra hxIcc; rw [Function.mem_support] at hx; apply hx (hsupp_out x ?_)
        rw [Set.mem_Icc, not_and_or] at hxIcc
        rcases hxIcc with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
  refine ⟨fun x ↦ ⟨le_trans (by norm_num) (le_max_right _ _),
      max_le (by linarith [abs_nonneg x]) zero_le_one⟩,
    by simp [truncatedKernel], fun x ↦ by simp [truncatedKernel, abs_neg],
    ((continuous_const.sub continuous_abs).max continuous_const).integrable_of_hasCompactSupport
      hcomp, fun ξ ↦ ?_⟩
  have hIoc : (∫ x in Set.Ioc (-1 : ℝ) 1,
      ((1 - |x| : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) =
      ∫ x in Set.Ioc (-1 : ℝ) 1,
        (truncatedKernel x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      have habs : |x| ≤ 1 := abs_le.mpr ⟨le_of_lt hx.1, hx.2⟩
      rw [truncatedKernel_apply, max_eq_left (by linarith)]; ring_nf
  have hall : (∫ x : ℝ, (truncatedKernel x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) =
      ∫ x in Set.Ioc (-1 : ℝ) 1,
        (truncatedKernel x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) := by
    symm; refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx1 : 1 ≤ |x| := by
      rw [Set.mem_Ioc, not_and_or] at hx
      rcases hx with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith [not_lt.mp hle]
      · rw [abs_of_nonneg (by linarith [not_le.mp hgt])]; linarith [not_le.mp hgt]
    rw [hsupp_out x hx1]; simp
  have hint_eq : (∫ x : ℝ, (truncatedKernel x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) =
      ((Asymptotics.fejerKernel ξ : ℝ) : ℂ) := by
    rw [Asymptotics.fejerKernel_eq_intervalIntegral,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hIoc, ← hall]
  rw [hint_eq, Complex.ofReal_re]; exact Asymptotics.fejerKernel_nonneg ξ

end Erratum1

/-! ### 2. Vectorized HAC Derivative vs Single-Sided Cross-Derivative (`eq:Lambda_hat`) -/

section Erratum2

/-- Single-sided directional HAC cross-derivative matrix
`n^{-1} \sum_{t, s} k((t - s)/a_n) g_{n,s}^\gamma(\beta_{n,0}, \gamma)_{\cdot, j}
g_{n,t}(\beta_{n,0}, \gamma)'`. -/
def dOmegaTilde {Ω : Type*} {d d_β d_γ : ℕ} (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) (j : Fin d_γ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i q ↦
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s (β₀ n) γ ω i j * g n t (β₀ n) γ ω q

/-- Defining equation of `dOmegaTilde`. -/
theorem dOmegaTilde_def {Ω : Type*} {d d_β d_γ : ℕ} (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) (j : Fin d_γ) :
    dOmegaTilde k a g gJac β₀ n γ ω j =
      Matrix.of fun i q ↦
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s (β₀ n) γ ω i j * g n t (β₀ n) γ ω q := rfl

/-- Entrywise evaluation of `dOmegaTilde`. -/
@[simp]
theorem dOmegaTilde_apply {Ω : Type*} {d d_β d_γ : ℕ} (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) (j : Fin d_γ) (i q : Fin d) :
    dOmegaTilde k a g gJac β₀ n γ ω j i q =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s (β₀ n) γ ω i j * g n t (β₀ n) γ ω q := rfl

/-- Concrete `d = 2, d_β = 1, d_γ = 1` moment function `g(β, γ) = ![2, γ_0]` showing that the full
vectorized derivative `∂ vec(Ω̂_n) / ∂ γ' = lambdaHatOne + lambdaHatTwo` does not equal the
single-sided matrix `lambdaHatTwo` at entry `(0, 1), 0` (`2 ≠ 0`). -/
theorem lambdaHat_derivative_mismatch {Ω : Type*} {k : ℝ → ℝ} {a : ℕ → ℝ}
    (hk0 : k 0 = 1) (β₀ : ℕ → Fin 1 → ℝ) (γ : Fin 1 → ℝ) (ω : Ω) :
    let g : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Ω → Fin 2 → ℝ :=
      fun _ _ _ γ' _ ↦ ![(2 : ℝ), γ' 0]
    let gJac : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Ω → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ _ _ _ _ ↦ Matrix.of ![![(0 : ℝ)], ![1]]
    (∀ n t ω' β γ' i j,
      fderiv ℝ (fun γ'' ↦ g n t β γ'' ω' i) γ' (Pi.single j 1) = gJac n t β γ' ω' i j) ∧
      (∀ pq : Fin 2 × Fin 2, ∀ j : Fin 1,
        fderiv ℝ (fun γ' ↦ hacLongRunVar k a g 1 (β₀ 1) γ' ω pq.2 pq.1) γ (Pi.single j 1) =
          (lambdaHatOne k a g gJac β₀ 1 γ ω + lambdaHatTwo k a g gJac β₀ 1 γ ω) pq j) ∧
      (lambdaHatOne k a g gJac β₀ 1 γ ω + lambdaHatTwo k a g gJac β₀ 1 γ ω) (0, 1) 0 = 2 ∧
      lambdaHatTwo k a g gJac β₀ 1 γ ω (0, 1) 0 = 0 ∧
      (lambdaHatOne k a g gJac β₀ 1 γ ω + lambdaHatTwo k a g gJac β₀ 1 γ ω) (0, 1) 0 ≠
        lambdaHatTwo k a g gJac β₀ 1 γ ω (0, 1) 0 := by
  intro g gJac
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  have hgJac : ∀ n t ω' β γ' i j,
      fderiv ℝ (fun γ'' ↦ g n t β γ'' ω' i) γ' (Pi.single j 1) = gJac n t β γ' ω' i j := by
    intro n t ω' β γ' i j; fin_cases j; fin_cases i
    · change fderiv ℝ (fun _ : Fin 1 → ℝ ↦ (2 : ℝ)) γ' (Pi.single 0 1) = 0; simp
    · change fderiv ℝ proj0 γ' (Pi.single 0 1) = 1; rw [proj0.fderiv]; simp [proj0]
  have hvec : ∀ pq : Fin 2 × Fin 2, ∀ j : Fin 1,
      fderiv ℝ (fun γ' ↦ hacLongRunVar k a g 1 (β₀ 1) γ' ω pq.2 pq.1) γ (Pi.single j 1) =
        (lambdaHatOne k a g gJac β₀ 1 γ ω + lambdaHatTwo k a g gJac β₀ 1 γ ω) pq j := by
    intro ⟨p, q⟩ j; rw [Matrix.add_apply]
    have hfun : (fun γ' : Fin 1 → ℝ ↦ hacLongRunVar k a g 1 (β₀ 1) γ' ω q p) =
        fun γ' ↦ g 1 1 (β₀ 1) γ' ω q * g 1 1 (β₀ 1) γ' ω p := by
      ext γ'; simp [hacLongRunVar_apply, hk0]
    have hd : ∀ r : Fin 2, DifferentiableAt ℝ (fun γ' : Fin 1 → ℝ ↦ g 1 1 (β₀ 1) γ' ω r) γ :=
      fun r ↦ by fin_cases r <;> [exact differentiableAt_const 2; exact proj0.differentiableAt]
    rw [hfun, fderiv_fun_mul (hd q) (hd p)]
    simp only [add_apply, smul_apply, smul_eq_mul, hgJac, lambdaHatOne_def, lambdaHatTwo_def,
      Matrix.of_apply, Finset.Icc_self, Finset.sum_singleton, sub_self, zero_div, hk0,
      Nat.cast_one, inv_one, one_mul]; ring
  have hsum : (lambdaHatOne k a g gJac β₀ 1 γ ω + lambdaHatTwo k a g gJac β₀ 1 γ ω) (0, 1) 0 =
      2 := by simp [lambdaHatOne_def, lambdaHatTwo_def, g, gJac, hk0]
  have htwo : lambdaHatTwo k a g gJac β₀ 1 γ ω (0, 1) 0 = 0 := by
    simp [lambdaHatTwo_def, g, gJac, hk0]
  exact ⟨hgJac, hvec, hsum, htwo, by rw [hsum, htwo]; norm_num⟩

/-- Exact contraction identity for even kernels: `hacLongRunVar` is symmetric, the matrix-level
Kronecker contraction `kronRowContract u (lambdaHatOne + lambdaHatTwo)` equals columnwise
`(dΩ̃_{n,j} + dΩ̃_{n,j}ᵀ) u`, and its quadratic inner product with `u` equals
`2 (u ⬝ᵥ dΩ̃_{n,j} u) = 2 (u ⬝ᵥ kronRowContract u lambdaHatTwo_{\cdot, j})`. -/
theorem kronRowContract_lambdaHatOne_add_two_eq {Ω : Type*} {d d_β d_γ : ℕ}
    {k : ℝ → ℝ} (hk_even : ∀ x : ℝ, k x = k (-x)) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) (u : Fin d → ℝ) :
    (hacLongRunVar k a g n (β₀ n) γ ω).IsSymm ∧
      (∀ i : Fin d, ∀ j : Fin d_γ,
        kronRowContract u
          (lambdaHatOne k a g gJac β₀ n γ ω + lambdaHatTwo k a g gJac β₀ n γ ω) i j =
          ((dOmegaTilde k a g gJac β₀ n γ ω j +
            (dOmegaTilde k a g gJac β₀ n γ ω j)ᵀ) *ᵥ u) i) ∧
      ∀ j : Fin d_γ,
        (u ⬝ᵥ fun i ↦ kronRowContract u
          (lambdaHatOne k a g gJac β₀ n γ ω + lambdaHatTwo k a g gJac β₀ n γ ω) i j) =
          2 * (u ⬝ᵥ (dOmegaTilde k a g gJac β₀ n γ ω j *ᵥ u)) ∧
          (u ⬝ᵥ (dOmegaTilde k a g gJac β₀ n γ ω j *ᵥ u)) =
            u ⬝ᵥ fun i ↦ kronRowContract u (lambdaHatTwo k a g gJac β₀ n γ ω) i j := by
  have hker_swap : ∀ t s : ℕ, k (((t : ℝ) - (s : ℝ)) / a n) = k (((s : ℝ) - (t : ℝ)) / a n) :=
    fun t s ↦ by
      rw [show ((t : ℝ) - (s : ℝ)) / a n = -(((s : ℝ) - (t : ℝ)) / a n) by ring, ← hk_even]
  have hsymm : (hacLongRunVar k a g n (β₀ n) γ ω).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, hacLongRunVar_apply]; rw [Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [hker_swap s t]; ring
  have htwo_col : ∀ i : Fin d, ∀ j : Fin d_γ,
      kronRowContract u (lambdaHatTwo k a g gJac β₀ n γ ω) i j =
        (dOmegaTilde k a g gJac β₀ n γ ω j *ᵥ u) i := fun i j ↦ by
    simp only [kronRowContract_apply, lambdaHatTwo_def, Matrix.of_apply, Matrix.mulVec,
      dotProduct, dOmegaTilde_apply]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hone_col : ∀ i : Fin d, ∀ j : Fin d_γ,
      kronRowContract u (lambdaHatOne k a g gJac β₀ n γ ω) i j =
        ((dOmegaTilde k a g gJac β₀ n γ ω j)ᵀ *ᵥ u) i := fun i j ↦ by
    simp only [kronRowContract_apply, lambdaHatOne_def, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, dOmegaTilde_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsum : (∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) * g n s (β₀ n) γ ω i * gJac n t (β₀ n) γ ω q j) =
        ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s (β₀ n) γ ω q j * g n t (β₀ n) γ ω i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        rw [hker_swap s t]; ring
    rw [hsum]; ring
  have hmat : ∀ i : Fin d, ∀ j : Fin d_γ,
      kronRowContract u
        (lambdaHatOne k a g gJac β₀ n γ ω + lambdaHatTwo k a g gJac β₀ n γ ω) i j =
        ((dOmegaTilde k a g gJac β₀ n γ ω j +
          (dOmegaTilde k a g gJac β₀ n γ ω j)ᵀ) *ᵥ u) i := fun i j ↦ by
    have hsplit : kronRowContract u
        (lambdaHatOne k a g gJac β₀ n γ ω + lambdaHatTwo k a g gJac β₀ n γ ω) i j =
        kronRowContract u (lambdaHatOne k a g gJac β₀ n γ ω) i j +
          kronRowContract u (lambdaHatTwo k a g gJac β₀ n γ ω) i j := by
      simp only [kronRowContract_apply]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.add_apply, mul_add]
    rw [hsplit, hone_col, htwo_col, Matrix.add_mulVec, Pi.add_apply, add_comm]
  refine ⟨hsymm, hmat, fun j ↦ ?_⟩
  rw [show (fun i ↦ kronRowContract u
      (lambdaHatOne k a g gJac β₀ n γ ω + lambdaHatTwo k a g gJac β₀ n γ ω) i j) =
      (dOmegaTilde k a g gJac β₀ n γ ω j + (dOmegaTilde k a g gJac β₀ n γ ω j)ᵀ) *ᵥ u from
      funext fun i ↦ hmat i j,
    show (fun i ↦ kronRowContract u (lambdaHatTwo k a g gJac β₀ n γ ω) i j) =
      dOmegaTilde k a g gJac β₀ n γ ω j *ᵥ u from funext fun i ↦ htwo_col i j,
    Matrix.add_mulVec, dotProduct_add]
  have htr : u ⬝ᵥ ((dOmegaTilde k a g gJac β₀ n γ ω j)ᵀ *ᵥ u) =
      u ⬝ᵥ (dOmegaTilde k a g gJac β₀ n γ ω j *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  exact ⟨by linarith, rfl⟩

end Erratum2

end Papers.arxiv_2507_01167

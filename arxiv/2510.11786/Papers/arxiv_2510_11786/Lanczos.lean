module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Krylov Polynomials and
   Quantum Query Complexity", arXiv:2510.11786, https://arxiv.org/abs/2510.11786. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11786.SpectralMeasure
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Krylov Subspaces, Lanczos Algorithm, and Favard Polynomials

This module formalizes the first part of Section 2 of Kiran Adhikari, *Krylov Polynomials and
Quantum Query Complexity* (`arXiv:2510.11786`), covering:

* Krylov subspaces `𝒦_m(H, |ψ₀⟩) = span{|ψ₀⟩, H|ψ₀⟩, ..., H^{m-1}|ψ₀⟩}` (`main.tex:176`) and
  their closed span `𝒦(H, |ψ₀⟩)` (`main.tex:210`),
* the Lanczos recursion producing orthonormal Krylov vectors `|K_n⟩`, Lanczos coefficients
  `(a_n, b_n)`, and the three-term recurrence
  `H |K_n⟩ = a_n |K_n⟩ + b_{n+1} |K_{n+1}⟩ + b_n |K_{n-1}⟩`
  (`main.tex:214-228`),
* equivalence with Gram–Schmidt orthogonalization of `{H^n |ψ₀⟩}` (`main.tex:205-210`),
* Favard orthogonal polynomials `{P_n}` (`main.tex:317-340`) and their orthonormality with
  respect to `μ_{H, ψ₀}`.

## Main definitions

* `Papers.arxiv_2510_11786.krylovSubspace`, `krylovSpan`, `krylovClosure`
* `Papers.arxiv_2510_11786.krylovVec`, `lanczosA`, `lanczosB`, `lanczosResidual`
* `Papers.arxiv_2510_11786.favardPoly`, `favardPolyC`, `favardResidualPoly`

## Main results

* `Papers.arxiv_2510_11786.lanczos_recurrence`: exact three-term Lanczos recurrence.
* `Papers.arxiv_2510_11786.inner_krylovVec_eq_ite`: orthonormality of active Krylov vectors.
* `Papers.arxiv_2510_11786.span_krylovVec_eq_krylovSubspace`: span equivalence with `{H^k ψ₀}`.
* `Papers.arxiv_2510_11786.krylovVec_eq_gramSchmidtNormed`: equivalence with Gram–Schmidt.
* `Papers.arxiv_2510_11786.aeval_favardPolyC_apply`: `|K_n⟩ = P_n(H) |ψ₀⟩` (`main.tex:336`).
* `Papers.arxiv_2510_11786.favardPoly_orthonormal`: `∫ P_j P_k ∂μ = δ_{jk}` (`main.tex:327`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Polynomial TauCeti
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2510_11786

section KrylovSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The `m`-step Krylov subspace `𝒦_m(H, |ψ₀⟩) = span{|ψ₀⟩, H|ψ₀⟩, ..., H^{m-1}|ψ₀⟩}`
(`main.tex:176`). -/
def krylovSubspace (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun k : Fin m ↦ (H ^ (k : ℕ)) ψ₀)

/-- The algebraic Krylov span `span{H^k |ψ₀⟩ : k ∈ ℕ}`. -/
def krylovSpan (H : E →L[ℂ] E) (ψ₀ : E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun k : ℕ ↦ (H ^ k) ψ₀)

/-- The closed Krylov subspace `𝒦(H, |ψ₀⟩) = closure(span{H^k |ψ₀⟩ : k ∈ ℕ})`
(`main.tex:210`). -/
def krylovClosure (H : E →L[ℂ] E) (ψ₀ : E) : Submodule ℂ E :=
  (krylovSpan H ψ₀).topologicalClosure

/-- `krylovSubspace H ψ₀ m` is finite-dimensional. -/
instance finiteDimensional_krylovSubspace (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) :
    FiniteDimensional ℂ (krylovSubspace H ψ₀ m) := by
  unfold krylovSubspace
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- `krylovClosure H ψ₀` is complete as a closed subspace of `E`. -/
instance completeSpace_krylovClosure [CompleteSpace E] (H : E →L[ℂ] E) (ψ₀ : E) :
    CompleteSpace (krylovClosure H ψ₀) :=
  (krylovSpan H ψ₀).isClosed_topologicalClosure.completeSpace_coe

/-- `krylovSubspace H ψ₀ m` is monotone in `m`. -/
theorem krylovSubspace_mono (H : E →L[ℂ] E) (ψ₀ : E) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    krylovSubspace H ψ₀ m₁ ≤ krylovSubspace H ψ₀ m₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩, rfl⟩

/-- `krylovSubspace H ψ₀ m` is contained in `krylovSpan H ψ₀`. -/
theorem krylovSubspace_le_krylovSpan (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) :
    krylovSubspace H ψ₀ m ≤ krylovSpan H ψ₀ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k.1, rfl⟩

/-- `krylovSpan H ψ₀` is contained in `krylovClosure H ψ₀`. -/
theorem krylovSpan_le_krylovClosure (H : E →L[ℂ] E) (ψ₀ : E) :
    krylovSpan H ψ₀ ≤ krylovClosure H ψ₀ :=
  Submodule.le_topologicalClosure _

/-- A submodule contains `krylovSpan H ψ₀` iff it contains every iterate `H^k ψ₀`. -/
theorem krylovSpan_le_iff (H : E →L[ℂ] E) (ψ₀ : E) {S : Submodule ℂ E} :
    krylovSpan H ψ₀ ≤ S ↔ ∀ k : ℕ, (H ^ k) ψ₀ ∈ S := by
  unfold krylovSpan
  rw [Submodule.span_le]
  constructor
  · intro h k
    exact h ⟨k, rfl⟩
  · rintro h _ ⟨k, rfl⟩
    exact h k

/-- Every closed submodule containing `krylovSpan H ψ₀` contains `krylovClosure H ψ₀`. -/
theorem krylovClosure_le_of_isClosed (H : E →L[ℂ] E) (ψ₀ : E) {S : Submodule ℂ E}
    (hS : IsClosed (S : Set E)) (hle : krylovSpan H ψ₀ ≤ S) :
    krylovClosure H ψ₀ ≤ S := by
  unfold krylovClosure
  exact Submodule.topologicalClosure_minimal (krylovSpan H ψ₀) hle hS

/-- `Polynomial.aeval H p ψ₀` lies in `krylovSubspace H ψ₀ (d + 1)` whenever `p.natDegree ≤ d`. -/
theorem aeval_apply_mem_krylovSubspace (H : E →L[ℂ] E) (ψ₀ : E) {p : ℂ[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) :
    Polynomial.aeval H p ψ₀ ∈ krylovSubspace H ψ₀ (d + 1) := by
  rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_self _)]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    FunLike.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hk_lt : k < d + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp)
  have hmem : (H ^ k) ψ₀ ∈ krylovSubspace H ψ₀ (d + 1) :=
    Submodule.subset_span ⟨⟨k, hk_lt⟩, rfl⟩
  simpa [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_apply',
    smul_apply] using Submodule.smul_mem _ (p.coeff k) hmem

/-- Every element of `krylovSubspace H ψ₀ (d + 1)` has the form `p(H) ψ₀` with `p.natDegree ≤ d`. -/
theorem mem_krylovSubspace_iff_exists_poly (H : E →L[ℂ] E) (ψ₀ : E) (d : ℕ) (v : E) :
    v ∈ krylovSubspace H ψ₀ (d + 1) ↔
      ∃ p : ℂ[X], p.natDegree ≤ d ∧ Polynomial.aeval H p ψ₀ = v := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      refine ⟨Polynomial.X ^ (k : ℕ), ?_, by simp⟩
      rw [Polynomial.natDegree_X_pow]
      exact Nat.lt_succ_iff.mp k.2
    · exact ⟨0, by simp, by simp⟩
    · rintro x y _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp hq), by simp⟩
    · rintro c x _ ⟨p, hp, rfl⟩
      exact ⟨Polynomial.C c * p, (Polynomial.natDegree_C_mul_le c p).trans hp, by
        simp [Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨p, hp, rfl⟩
    exact aeval_apply_mem_krylovSubspace H ψ₀ hp

/-- `krylovSpan H ψ₀` is invariant under `H`. -/
theorem apply_mem_krylovSpan {H : E →L[ℂ] E} {ψ₀ x : E} (hx : x ∈ krylovSpan H ψ₀) :
    H x ∈ krylovSpan H ψ₀ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    have hpow : H ((H ^ k) ψ₀) = (H ^ (k + 1)) ψ₀ := by
      rw [pow_succ']; rfl
    rw [hpow]
    exact Submodule.subset_span ⟨k + 1, rfl⟩
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

/-- `krylovClosure H ψ₀` is invariant under `H`. -/
theorem apply_mem_krylovClosure {H : E →L[ℂ] E} {ψ₀ x : E} (hx : x ∈ krylovClosure H ψ₀) :
    H x ∈ krylovClosure H ψ₀ := by
  have hsub : (krylovSpan H ψ₀ : Set E) ⊆ H ⁻¹' (krylovClosure H ψ₀ : Set E) := fun y hy ↦
    krylovSpan_le_krylovClosure H ψ₀ (apply_mem_krylovSpan hy)
  have hcl : IsClosed (H ⁻¹' (krylovClosure H ψ₀ : Set E)) :=
    (krylovSpan H ψ₀).isClosed_topologicalClosure.preimage H.continuous
  exact hcl.closure_subset_iff.mpr hsub hx

/-- `krylovClosure H ψ₀` is invariant under `borelOp H hH f` for every bounded Borel `f`. -/
theorem borelOp_apply_mem_krylovClosure [CompleteSpace E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (f : BoundedBorelFunction ℝ) (ψ₀ : E) :
    borelOp H hH f ψ₀ ∈ krylovClosure H ψ₀ := by
  let _ : IsStarNormal H := hH.isStarNormal
  have _ : (krylovClosure H ψ₀).HasOrthogonalProjection := inferInstance
  -- Since `krylovClosure H ψ₀` is `H`-invariant and `H` is self-adjoint, its orthogonal
  -- projection `P` commutes with `H`, hence with all `borelOp H hH f`.
  let P : E →L[ℂ] E := (krylovClosure H ψ₀).starProjection
  have hcommH : Commute P H := by
    ext x
    have hsym : (H : E →ₗ[ℂ] E).IsSymmetric := hH.isSymmetric
    have hP_mem : ∀ y, P y ∈ krylovClosure H ψ₀ := fun y ↦
      Submodule.starProjection_apply_mem (krylovClosure H ψ₀) y
    have hHP : H (P x) ∈ krylovClosure H ψ₀ := apply_mem_krylovClosure (hP_mem x)
    have h1 : P (H (P x)) = H (P x) :=
      Submodule.starProjection_eq_self_iff.mpr hHP
    -- Also `P (H (x - P x)) = 0` since `x - P x ∈ (krylovClosure H ψ₀)ᗮ` and `H` preserves
    -- `(krylovClosure H ψ₀)ᗮ`.
    have horth : x - P x ∈ (krylovClosure H ψ₀)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have hHorth : H (x - P x) ∈ (krylovClosure H ψ₀)ᗮ := by
      rw [Submodule.mem_orthogonal] at horth ⊢
      intro u hu
      change ⟪u, (H : E →ₗ[ℂ] E) (x - P x)⟫_ℂ = 0
      rw [← hsym u (x - P x)]
      exact horth (H u) (apply_mem_krylovClosure hu)
    have h2 : P (H (x - P x)) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (krylovClosure H ψ₀)).mpr hHorth
    have hdecomp : H x = H (P x) + H (x - P x) := by
      rw [← map_add, add_sub_cancel]
    change P (H x) = H (P x)
    rw [hdecomp, map_add, h1, h2, add_zero]
  have hcommB : Commute P (borelOp H hH f) :=
    commute_borelOp_of_commute hH hcommH f
  have hPψ : P ψ₀ = ψ₀ :=
    Submodule.starProjection_eq_self_iff.mpr
      (krylovSpan_le_krylovClosure H ψ₀ (Submodule.subset_span ⟨0, by simp⟩))
  have hfix : P (borelOp H hH f ψ₀) = borelOp H hH f ψ₀ := by
    calc P (borelOp H hH f ψ₀)
        = (P * borelOp H hH f) ψ₀ := rfl
      _ = (borelOp H hH f * P) ψ₀ := by rw [hcommB.eq]
      _ = borelOp H hH f (P ψ₀) := rfl
      _ = borelOp H hH f ψ₀ := by rw [hPψ]
  exact Submodule.starProjection_eq_self_iff.mp hfix

end KrylovSubspace

section LanczosAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Recursive Lanczos state `(K_n, K_{n-1}, b_n)` starting from `(ψ₀, 0, 0)`
(`main.tex:214-223`). -/
private def lanczosState (H : E →L[ℂ] E) (ψ₀ : E) : ℕ → E × E × ℝ
  | 0 => (ψ₀, 0, 0)
  | n + 1 =>
    let st := lanczosState H ψ₀ n
    let K := st.1
    let Kprev := st.2.1
    let b := st.2.2
    let a : ℝ := RCLike.re ⟪K, H K⟫_ℂ
    let A : E := H K - (a : ℂ) • K - (b : ℂ) • Kprev
    let bNext : ℝ := ‖A‖
    let KNext : E := if bNext = 0 then 0 else ((bNext⁻¹ : ℝ) : ℂ) • A
    (KNext, K, bNext)

/-- The `n`-th Krylov basis vector `|K_n⟩` produced by the Lanczos algorithm (`main.tex:214-219`),
equal to `0` once the Krylov space terminates. -/
def krylovVec (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : E :=
  (lanczosState H ψ₀ n).1

/-- The previous Krylov vector `|K_{n-1}⟩` (with `0` at `n = 0`). -/
def lanczosPrev (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : E :=
  (lanczosState H ψ₀ n).2.1

/-- The off-diagonal Lanczos coefficient `b_n = ‖A_n‖ ≥ 0` with `b_0 = 0` (`main.tex:222`). -/
def lanczosB (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : ℝ :=
  (lanczosState H ψ₀ n).2.2

/-- The diagonal Lanczos coefficient `a_n = Re ⟪K_n, H K_n⟫` (`main.tex:221`). -/
def lanczosA (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : ℝ :=
  RCLike.re ⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ

/-- The unnormalized Lanczos residual `|A_{n+1}⟩ = (H - a_n) |K_n⟩ - b_n |K_{n-1}⟩`
(`main.tex:216`). -/
def lanczosResidual (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : E :=
  H (krylovVec H ψ₀ n) - (lanczosA H ψ₀ n : ℂ) • krylovVec H ψ₀ n -
    (lanczosB H ψ₀ n : ℂ) • lanczosPrev H ψ₀ n

/-- Evaluation of `lanczosA` as `Re ⟪K_n, H K_n⟫`. -/
theorem lanczosA_eq_re_inner (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    lanczosA H ψ₀ n = RCLike.re ⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ := by
  unfold lanczosA; rfl

/-- Evaluation of `lanczosResidual` in terms of `krylovVec`, `lanczosA`, `lanczosB`, and
`lanczosPrev`. -/
theorem lanczosResidual_eq (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    lanczosResidual H ψ₀ n =
      H (krylovVec H ψ₀ n) - (lanczosA H ψ₀ n : ℂ) • krylovVec H ψ₀ n -
        (lanczosB H ψ₀ n : ℂ) • lanczosPrev H ψ₀ n := by
  unfold lanczosResidual; rfl

@[simp]
theorem krylovVec_zero (H : E →L[ℂ] E) (ψ₀ : E) : krylovVec H ψ₀ 0 = ψ₀ := by
  unfold krylovVec lanczosState; rfl

@[simp]
theorem lanczosPrev_zero (H : E →L[ℂ] E) (ψ₀ : E) : lanczosPrev H ψ₀ 0 = 0 := by
  unfold lanczosPrev lanczosState; rfl

@[simp]
theorem lanczosPrev_succ (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    lanczosPrev H ψ₀ (n + 1) = krylovVec H ψ₀ n := by
  simp only [lanczosPrev, krylovVec, lanczosState]

@[simp]
theorem lanczosB_zero (H : E →L[ℂ] E) (ψ₀ : E) : lanczosB H ψ₀ 0 = 0 := by
  unfold lanczosB lanczosState; rfl

theorem lanczosB_succ (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    lanczosB H ψ₀ (n + 1) = ‖lanczosResidual H ψ₀ n‖ := by
  simp only [lanczosB, lanczosResidual, lanczosA, lanczosPrev, krylovVec, lanczosState]

theorem lanczosB_nonneg (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : 0 ≤ lanczosB H ψ₀ n := by
  cases n with
  | zero => simp
  | succ k => rw [lanczosB_succ]; exact norm_nonneg _

theorem krylovVec_succ (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    krylovVec H ψ₀ (n + 1) =
      if lanczosB H ψ₀ (n + 1) = 0 then 0
      else (((lanczosB H ψ₀ (n + 1))⁻¹ : ℝ) : ℂ) • lanczosResidual H ψ₀ n := by
  simp only [krylovVec, lanczosB, lanczosResidual, lanczosA, lanczosPrev, lanczosState]
  rfl

/-- `b_{n+1} |K_{n+1}⟩ = |A_{n+1}⟩` for every `n : ℕ`. -/
theorem lanczosB_smul_krylovVec_succ (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    (lanczosB H ψ₀ (n + 1) : ℂ) • krylovVec H ψ₀ (n + 1) = lanczosResidual H ψ₀ n := by
  rw [krylovVec_succ]
  split_ifs with hb
  · have hA : lanczosResidual H ψ₀ n = 0 := norm_eq_zero.mp (by simpa [lanczosB_succ] using hb)
    simp [hb, hA]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hb]
    simp

/-- Exact three-term Lanczos recurrence (`main.tex:227`):
`H |K_n⟩ = a_n |K_n⟩ + b_{n+1} |K_{n+1}⟩ + b_n |K_{n-1}⟩` for every `n : ℕ`. -/
theorem lanczos_recurrence (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    H (krylovVec H ψ₀ n) =
      (lanczosA H ψ₀ n : ℂ) • krylovVec H ψ₀ n +
      (lanczosB H ψ₀ (n + 1) : ℂ) • krylovVec H ψ₀ (n + 1) +
      (lanczosB H ψ₀ n : ℂ) • lanczosPrev H ψ₀ n := by
  have h := lanczosB_smul_krylovVec_succ H ψ₀ n
  unfold lanczosResidual at h
  rw [h]
  abel

/-- Every nonzero Krylov vector has norm `1` (assuming `‖ψ₀‖ = 1`). -/
theorem norm_krylovVec_of_ne_zero (H : E →L[ℂ] E) {ψ₀ : E} (hψ : ‖ψ₀‖ = 1)
    {n : ℕ} (hn : krylovVec H ψ₀ n ≠ 0) : ‖krylovVec H ψ₀ n‖ = 1 := by
  cases n with
  | zero => simpa using hψ
  | succ k =>
    rw [krylovVec_succ] at hn ⊢
    split_ifs at hn ⊢ with hb
    · exact False.elim (hn rfl)
    · rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (lanczosB_nonneg H ψ₀ (k + 1)))]
      change (lanczosB H ψ₀ (k + 1))⁻¹ * lanczosB H ψ₀ (k + 1) = 1
      exact inv_mul_cancel₀ hb

/-- `K_n = 0` implies `b_n = 0`. -/
theorem lanczosB_eq_zero_of_krylovVec_eq_zero (H : E →L[ℂ] E) (ψ₀ : E)
    {n : ℕ} (hn : krylovVec H ψ₀ n = 0) : lanczosB H ψ₀ n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    by_contra hb
    have hnorm : ‖krylovVec H ψ₀ (k + 1)‖ = 1 := by
      rw [krylovVec_succ]
      simp only [hb, ↓reduceIte, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (lanczosB_nonneg H ψ₀ (k + 1)))]
      change (lanczosB H ψ₀ (k + 1))⁻¹ * lanczosB H ψ₀ (k + 1) = 1
      exact inv_mul_cancel₀ hb
    rw [hn, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- `K_{n+1} = 0` iff `b_{n+1} = 0`. -/
theorem krylovVec_succ_eq_zero_iff (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    krylovVec H ψ₀ (n + 1) = 0 ↔ lanczosB H ψ₀ (n + 1) = 0 :=
  ⟨lanczosB_eq_zero_of_krylovVec_eq_zero H ψ₀, fun hb ↦ by rw [krylovVec_succ]; simp [hb]⟩

/-- Once `K_n = 0`, all subsequent Krylov vectors and Lanczos coefficients vanish. -/
theorem krylovVec_eq_zero_of_le (H : E →L[ℂ] E) (ψ₀ : E) {n k : ℕ}
    (hn : krylovVec H ψ₀ n = 0) (hle : n ≤ k) : krylovVec H ψ₀ k = 0 := by
  induction k, hle using Nat.le_induction with
  | base => exact hn
  | succ m _ ih =>
    have hb : lanczosB H ψ₀ m = 0 := lanczosB_eq_zero_of_krylovVec_eq_zero H ψ₀ ih
    have ha : lanczosA H ψ₀ m = 0 := by simp [lanczosA, ih]
    have hres : lanczosResidual H ψ₀ m = 0 := by simp [lanczosResidual, ih, ha, hb]
    have hbNext : lanczosB H ψ₀ (m + 1) = 0 := by rw [lanczosB_succ, hres, norm_zero]
    rw [krylovVec_succ]; simp [hbNext]

/-- Self-adjointness ensures `⟪K_n, H K_n⟫ = (a_n : ℂ)`. -/
theorem inner_krylovVec_H_self [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (ψ₀ : E) (n : ℕ) :
    ⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ = (lanczosA H ψ₀ n : ℂ) := by
  have him : (⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ).im = 0 := by
    have hsym : ⟪H (krylovVec H ψ₀ n), krylovVec H ψ₀ n⟫_ℂ =
        ⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ :=
      hH.isSymmetric (krylovVec H ψ₀ n) (krylovVec H ψ₀ n)
    have hconj : star ⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ =
        ⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm, hsym]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl him

/-- Orthogonality of Krylov vectors produced by the Lanczos algorithm for self-adjoint `H`
(`main.tex:205-219`): `⟪K_i, K_j⟫ = 0` for all `i ≠ j`. -/
theorem inner_krylovVec_eq_zero_of_ne [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    ⟪krylovVec H ψ₀ i, krylovVec H ψ₀ j⟫_ℂ = 0 := by
  -- Prove by strong induction on `n` that `∀ a < b, b ≤ n → ⟪K_a, K_b⟫ = 0`.
  suffices h : ∀ n a b, a < b → b ≤ n → ⟪krylovVec H ψ₀ a, krylovVec H ψ₀ b⟫_ℂ = 0 by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h j i j hlt le_rfl
    · rw [← inner_conj_symm, h i j i hgt le_rfl, map_zero]
  intro n
  induction n with
  | zero =>
    intro a b hab hb0
    omega
  | succ n ih =>
    intro a b hab hbn
    rcases eq_or_lt_of_le hbn with rfl | hlt
    · -- Need `⟪K_a, K_{n+1}⟫ = 0` for `a ≤ n`.
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp hab
      rw [krylovVec_succ]
      split_ifs with hb
      · simp
      · rw [inner_smul_right]
        suffices hres : ⟪krylovVec H ψ₀ a, lanczosResidual H ψ₀ n⟫_ℂ = 0 by
          rw [hres, mul_zero]
        unfold lanczosResidual
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
        by_cases hKn : krylovVec H ψ₀ n = 0
        · have hbn0 : lanczosB H ψ₀ n = 0 := lanczosB_eq_zero_of_krylovVec_eq_zero H ψ₀ hKn
          simp [hKn, hbn0]
        · have hKn_norm : ‖krylovVec H ψ₀ n‖ = 1 := norm_krylovVec_of_ne_zero H hψ hKn
          have hKn_inner : ⟪krylovVec H ψ₀ n, krylovVec H ψ₀ n⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hKn_norm]; simp
          by_cases han : a = n
          · subst han
            rw [inner_krylovVec_H_self hH, hKn_inner, mul_one, sub_self, zero_sub]
            cases a with
            | zero => simp
            | succ k =>
              have hprev : ⟪krylovVec H ψ₀ (k + 1), krylovVec H ψ₀ k⟫_ℂ = 0 := by
                rw [← inner_conj_symm, ih k (k + 1) (Nat.lt_succ_self k) le_rfl, map_zero]
              simp [hprev]
          · have ha_lt : a < n := lt_of_le_of_ne ha_le han
            have ha_n : ⟪krylovVec H ψ₀ a, krylovVec H ψ₀ n⟫_ℂ = 0 := ih a n ha_lt le_rfl
            have hsym : ⟪H (krylovVec H ψ₀ a), krylovVec H ψ₀ n⟫_ℂ =
                ⟪krylovVec H ψ₀ a, H (krylovVec H ψ₀ n)⟫_ℂ :=
              hH.isSymmetric (krylovVec H ψ₀ a) (krylovVec H ψ₀ n)
            rw [ha_n, mul_zero, sub_zero, ← hsym, lanczos_recurrence H ψ₀ a]
            rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
            have hprev_a_n : ⟪lanczosPrev H ψ₀ a, krylovVec H ψ₀ n⟫_ℂ = 0 := by
              cases a with
              | zero => simp
              | succ k => exact ih k n (Nat.lt_trans (Nat.lt_succ_self k) ha_lt) le_rfl
            rw [ha_n, hprev_a_n, mul_zero, mul_zero, zero_add, add_zero]
            by_cases ha1 : a + 1 = n
            · subst ha1
              have hKa_ne : krylovVec H ψ₀ a ≠ 0 := fun h0 ↦
                hKn (krylovVec_eq_zero_of_le H ψ₀ h0 (Nat.le_succ a))
              have hKa_norm : ‖krylovVec H ψ₀ a‖ = 1 := norm_krylovVec_of_ne_zero H hψ hKa_ne
              simp [lanczosPrev_succ, hKn_norm, hKa_norm]
            · have ha1_lt : a + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt ha_lt) ha1
              have h1 : ⟪krylovVec H ψ₀ (a + 1), krylovVec H ψ₀ n⟫_ℂ = 0 :=
                ih (a + 1) n ha1_lt le_rfl
              have h2 : ⟪krylovVec H ψ₀ a, lanczosPrev H ψ₀ n⟫_ℂ = 0 := by
                cases n with
                | zero => omega
                | succ m =>
                  simp only [lanczosPrev_succ]
                  exact ih a m (Nat.lt_of_succ_lt_succ ha1_lt) (Nat.le_succ m)
              rw [h1, h2]
              simp
    · exact ih a b hab (Nat.lt_succ_iff.mp hlt)

/-- Full inner-product formula for active Krylov vectors: `⟪K_i, K_j⟫ = δ_{ij}`. -/
theorem inner_krylovVec_eq_ite [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {i j : ℕ} (hi : krylovVec H ψ₀ i ≠ 0) :
    ⟪krylovVec H ψ₀ i, krylovVec H ψ₀ j⟫_ℂ = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    rw [inner_self_eq_norm_sq_to_K, norm_krylovVec_of_ne_zero H hψ hi]
    simp
  · exact inner_krylovVec_eq_zero_of_ne hH hψ hij

/-- Boundedness of diagonal Lanczos coefficients: `|a_n| ≤ ‖H‖`. -/
theorem abs_lanczosA_le_norm (H : E →L[ℂ] E) {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (n : ℕ) :
    |lanczosA H ψ₀ n| ≤ ‖H‖ := by
  by_cases hK : krylovVec H ψ₀ n = 0
  · simp [lanczosA, hK, norm_nonneg]
  · have hnorm := norm_krylovVec_of_ne_zero H hψ hK
    unfold lanczosA
    calc |RCLike.re ⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ|
        ≤ ‖⟪krylovVec H ψ₀ n, H (krylovVec H ψ₀ n)⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖krylovVec H ψ₀ n‖ * ‖H (krylovVec H ψ₀ n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖krylovVec H ψ₀ n‖ * (‖H‖ * ‖krylovVec H ψ₀ n‖) := by
          gcongr; exact H.le_opNorm _
      _ = ‖H‖ := by rw [hnorm]; ring

/-- Boundedness of off-diagonal Lanczos coefficients: `b_n ≤ ‖H‖`. -/
theorem lanczosB_le_norm [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (n : ℕ) : lanczosB H ψ₀ n ≤ ‖H‖ := by
  cases n with
  | zero => simp [norm_nonneg]
  | succ k =>
    by_cases hK : krylovVec H ψ₀ (k + 1) = 0
    · rw [lanczosB_eq_zero_of_krylovVec_eq_zero H ψ₀ hK]; exact norm_nonneg _
    · have hKk : krylovVec H ψ₀ k ≠ 0 := fun h0 ↦
        hK (krylovVec_eq_zero_of_le H ψ₀ h0 (Nat.le_succ k))
      have hinner : ⟪krylovVec H ψ₀ (k + 1), H (krylovVec H ψ₀ k)⟫_ℂ =
          (lanczosB H ψ₀ (k + 1) : ℂ) := by
        rw [lanczos_recurrence H ψ₀ k, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
        have h1 : ⟪krylovVec H ψ₀ (k + 1), krylovVec H ψ₀ k⟫_ℂ = 0 :=
          inner_krylovVec_eq_zero_of_ne hH hψ (Nat.succ_ne_self k)
        have h2 : ⟪krylovVec H ψ₀ (k + 1), lanczosPrev H ψ₀ k⟫_ℂ = 0 := by
          cases k with
          | zero => simp
          | succ m => exact inner_krylovVec_eq_zero_of_ne hH hψ (by omega)
        have h3 : ⟪krylovVec H ψ₀ (k + 1), krylovVec H ψ₀ (k + 1)⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, norm_krylovVec_of_ne_zero H hψ hK]; simp
        rw [h1, h2, h3]
        simp
      have hnorm : lanczosB H ψ₀ (k + 1) = ‖⟪krylovVec H ψ₀ (k + 1), H (krylovVec H ψ₀ k)⟫_ℂ‖ := by
        rw [hinner, Complex.norm_real, Real.norm_of_nonneg (lanczosB_nonneg H ψ₀ (k + 1))]
      rw [hnorm]
      calc ‖⟪krylovVec H ψ₀ (k + 1), H (krylovVec H ψ₀ k)⟫_ℂ‖
          ≤ ‖krylovVec H ψ₀ (k + 1)‖ * ‖H (krylovVec H ψ₀ k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖krylovVec H ψ₀ (k + 1)‖ * (‖H‖ * ‖krylovVec H ψ₀ k‖) := by
            gcongr; exact H.le_opNorm _
        _ = ‖H‖ := by
            rw [norm_krylovVec_of_ne_zero H hψ hK, norm_krylovVec_of_ne_zero H hψ hKk]
            ring

end LanczosAlgorithm

section FavardPolynomials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Recursive pair `(P_n, P_{n-1})` of real Favard orthogonal polynomials (`main.tex:321`). -/
private def favardPolyPair (H : E →L[ℂ] E) (ψ₀ : E) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | n + 1 =>
    let pair := favardPolyPair H ψ₀ n
    let P := pair.1
    let Pprev := pair.2
    let Q := (Polynomial.X - Polynomial.C (lanczosA H ψ₀ n)) * P -
      Polynomial.C (lanczosB H ψ₀ n) * Pprev
    let Pnext :=
      if lanczosB H ψ₀ (n + 1) = 0 then 0
      else Polynomial.C ((lanczosB H ψ₀ (n + 1))⁻¹) * Q
    (Pnext, P)

/-- The `n`-th real Favard polynomial `P_n(λ)` (`main.tex:321`). -/
def favardPoly (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : ℝ[X] :=
  (favardPolyPair H ψ₀ n).1

/-- The previous Favard polynomial `P_{n-1}(λ)` (`0` at `n = 0`). -/
def favardPolyPrev (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : ℝ[X] :=
  (favardPolyPair H ψ₀ n).2

/-- The unnormalized Favard residual polynomial `(λ - a_n) P_n(λ) - b_n P_{n-1}(λ)`.
At finite Krylov termination `m = n + 1`, this polynomial vanishes on `ψ₀` under `H`. -/
def favardResidualPoly (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : ℝ[X] :=
  (Polynomial.X - Polynomial.C (lanczosA H ψ₀ n)) * favardPoly H ψ₀ n -
    Polynomial.C (lanczosB H ψ₀ n) * favardPolyPrev H ψ₀ n

/-- Complexified `n`-th Favard polynomial `P_n ∈ ℂ[X]`. -/
def favardPolyC (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) : ℂ[X] :=
  (favardPoly H ψ₀ n).map (algebraMap ℝ ℂ)

@[simp]
theorem favardPoly_zero (H : E →L[ℂ] E) (ψ₀ : E) : favardPoly H ψ₀ 0 = 1 := by
  simp only [favardPoly, favardPolyPair]

@[simp]
theorem favardPolyPrev_zero (H : E →L[ℂ] E) (ψ₀ : E) : favardPolyPrev H ψ₀ 0 = 0 := by
  simp only [favardPolyPrev, favardPolyPair]

@[simp]
theorem favardPolyPrev_succ (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    favardPolyPrev H ψ₀ (n + 1) = favardPoly H ψ₀ n := by
  simp only [favardPolyPrev, favardPoly, favardPolyPair]

theorem favardPoly_succ (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    favardPoly H ψ₀ (n + 1) =
      if lanczosB H ψ₀ (n + 1) = 0 then 0
      else Polynomial.C ((lanczosB H ψ₀ (n + 1))⁻¹) * favardResidualPoly H ψ₀ n := by
  simp only [favardPoly, favardResidualPoly, favardPolyPrev, favardPolyPair]

/-- Three-term Favard polynomial recurrence (`main.tex:321`):
`X * P_n = b_{n+1} P_{n+1} + a_n P_n + b_n P_{n-1}` whenever `b_{n+1} ≠ 0`. -/
theorem favardPoly_recurrence (H : E →L[ℂ] E) (ψ₀ : E) {n : ℕ}
    (hb : lanczosB H ψ₀ (n + 1) ≠ 0) :
    Polynomial.X * favardPoly H ψ₀ n =
      Polynomial.C (lanczosB H ψ₀ (n + 1)) * favardPoly H ψ₀ (n + 1) +
      Polynomial.C (lanczosA H ψ₀ n) * favardPoly H ψ₀ n +
      Polynomial.C (lanczosB H ψ₀ n) * favardPolyPrev H ψ₀ n := by
  rw [favardPoly_succ]
  simp only [hb, ↓reduceIte]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  unfold favardResidualPoly
  ring

/-- Operator form of the Favard recurrence (`main.tex:334`):
`H P_n(H) = b_{n+1} P_{n+1}(H) + a_n P_n(H) + b_n P_{n-1}(H)` whenever `b_{n+1} ≠ 0`. -/
theorem aeval_favardPolyC_recurrence (H : E →L[ℂ] E) (ψ₀ : E) {n : ℕ}
    (hb : lanczosB H ψ₀ (n + 1) ≠ 0) :
    H * Polynomial.aeval H (favardPolyC H ψ₀ n) =
      (lanczosB H ψ₀ (n + 1) : ℂ) • Polynomial.aeval H (favardPolyC H ψ₀ (n + 1)) +
      (lanczosA H ψ₀ n : ℂ) • Polynomial.aeval H (favardPolyC H ψ₀ n) +
      (lanczosB H ψ₀ n : ℂ) • Polynomial.aeval H ((favardPolyPrev H ψ₀ n).map (algebraMap ℝ ℂ))
        := by
  have hrec := congrArg (fun p : ℝ[X] ↦ Polynomial.aeval H (p.map (algebraMap ℝ ℂ)))
    (favardPoly_recurrence H ψ₀ hb)
  simpa [favardPolyC, Algebra.algebraMap_eq_smul_one] using hrec

/-- Joint degree bound for `(P_n, P_{n-1})`. -/
private theorem natDegree_favardPoly_pair_le (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    (favardPoly H ψ₀ n).natDegree ≤ n ∧ (favardPolyPrev H ψ₀ n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, ih.1.trans (Nat.le_succ n)⟩
    rw [favardPoly_succ]
    split_ifs with hb
    · simp
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      unfold favardResidualPoly
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (Polynomial.X - Polynomial.C (lanczosA H ψ₀ n)).natDegree ≤ 1 :=
          (Polynomial.natDegree_X_sub_C (lanczosA H ψ₀ n)).le
        omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (ih.2.trans (Nat.le_succ n))

/-- Degree bound for every Favard polynomial: `(favardPoly H ψ₀ n).natDegree ≤ n`. -/
theorem natDegree_favardPoly_le (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    (favardPoly H ψ₀ n).natDegree ≤ n :=
  (natDegree_favardPoly_pair_le H ψ₀ n).1

/-- Degree bound for complexified Favard polynomials. -/
theorem natDegree_favardPolyC_le (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    (favardPolyC H ψ₀ n).natDegree ≤ n :=
  Polynomial.natDegree_map_le.trans (natDegree_favardPoly_le H ψ₀ n)

/-- Every active Favard polynomial has exact degree `n` and positive leading coefficient. -/
theorem favardPoly_degree_and_leadingCoeff (H : E →L[ℂ] E) (ψ₀ : E)
    {n : ℕ} (hn : krylovVec H ψ₀ n ≠ 0) :
    (favardPoly H ψ₀ n).natDegree = n ∧ 0 < (favardPoly H ψ₀ n).leadingCoeff := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hb : lanczosB H ψ₀ (k + 1) ≠ 0 := by
      intro h0
      exact hn ((krylovVec_succ_eq_zero_iff H ψ₀ k).mpr h0)
    have hb_pos : 0 < lanczosB H ψ₀ (k + 1) :=
      lt_of_le_of_ne (lanczosB_nonneg H ψ₀ (k + 1)) (Ne.symm hb)
    have hk_ne : krylovVec H ψ₀ k ≠ 0 := fun h0 ↦
      hn (krylovVec_eq_zero_of_le H ψ₀ h0 (Nat.le_succ k))
    obtain ⟨hdeg_k, hlc_k⟩ := ih hk_ne
    have hP_ne : favardPoly H ψ₀ k ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.leadingCoeff_zero] at hlc_k; exact lt_irrefl 0 hlc_k
    have hXsub_deg : (Polynomial.X - Polynomial.C (lanczosA H ψ₀ k)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    have hXsub_monic : (Polynomial.X - Polynomial.C (lanczosA H ψ₀ k)).Monic :=
      Polynomial.monic_X_sub_C _
    have hmul_deg : ((Polynomial.X - Polynomial.C (lanczosA H ψ₀ k)) *
        favardPoly H ψ₀ k).natDegree = k + 1 := by
      rw [Polynomial.natDegree_mul hXsub_monic.ne_zero hP_ne, hXsub_deg, hdeg_k]
      ring
    have hmul_lc : ((Polynomial.X - Polynomial.C (lanczosA H ψ₀ k)) *
        favardPoly H ψ₀ k).leadingCoeff = (favardPoly H ψ₀ k).leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, hXsub_monic.leadingCoeff, one_mul]
    have hprev_deg : (Polynomial.C (lanczosB H ψ₀ k) * favardPolyPrev H ψ₀ k).natDegree < k + 1 :=
      lt_of_le_of_lt
        ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_favardPoly_pair_le H ψ₀ k).2)
        (Nat.lt_succ_self k)
    have hQ_deg : (favardResidualPoly H ψ₀ k).natDegree = k + 1 := by
      unfold favardResidualPoly
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hmul_deg]
    have hQ_lc : (favardResidualPoly H ψ₀ k).leadingCoeff = (favardPoly H ψ₀ k).leadingCoeff := by
      unfold favardResidualPoly
      rw [Polynomial.leadingCoeff_sub_of_degree_lt]
      · exact hmul_lc
      · exact Polynomial.degree_lt_degree (by omega)
    rw [favardPoly_succ]
    simp only [hb, ↓reduceIte]
    have hinv_ne : (lanczosB H ψ₀ (k + 1))⁻¹ ≠ 0 := inv_ne_zero hb
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_C_mul hinv_ne, hQ_deg]
    · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQ_lc]
      exact mul_pos (inv_pos.mpr hb_pos) hlc_k

/-- Active Favard residual polynomial has exact degree `n + 1` and positive leading coefficient. -/
theorem favardResidualPoly_degree_and_leadingCoeff (H : E →L[ℂ] E) (ψ₀ : E)
    {n : ℕ} (hn : krylovVec H ψ₀ n ≠ 0) :
    (favardResidualPoly H ψ₀ n).natDegree = n + 1 ∧
      0 < (favardResidualPoly H ψ₀ n).leadingCoeff := by
  obtain ⟨hdeg_n, hlc_n⟩ := favardPoly_degree_and_leadingCoeff H ψ₀ hn
  have hP_ne : favardPoly H ψ₀ n ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.leadingCoeff_zero] at hlc_n; exact lt_irrefl 0 hlc_n
  have hXsub_deg : (Polynomial.X - Polynomial.C (lanczosA H ψ₀ n)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C _
  have hXsub_monic : (Polynomial.X - Polynomial.C (lanczosA H ψ₀ n)).Monic :=
    Polynomial.monic_X_sub_C _
  have hmul_deg : ((Polynomial.X - Polynomial.C (lanczosA H ψ₀ n)) *
      favardPoly H ψ₀ n).natDegree = n + 1 := by
    rw [Polynomial.natDegree_mul hXsub_monic.ne_zero hP_ne, hXsub_deg, hdeg_n]
    ring
  have hmul_lc : ((Polynomial.X - Polynomial.C (lanczosA H ψ₀ n)) *
      favardPoly H ψ₀ n).leadingCoeff = (favardPoly H ψ₀ n).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, hXsub_monic.leadingCoeff, one_mul]
  have hprev_deg : (Polynomial.C (lanczosB H ψ₀ n) * favardPolyPrev H ψ₀ n).natDegree < n + 1 :=
    lt_of_le_of_lt
      ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_favardPoly_pair_le H ψ₀ n).2)
      (Nat.lt_succ_self n)
  unfold favardResidualPoly
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hmul_deg]
  · rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree (by omega)), hmul_lc]
    exact hlc_n

/-- Joint evaluation of `(P_n(H) ψ₀, P_{n-1}(H) ψ₀) = (K_n, K_{n-1})`. -/
private theorem aeval_favardPolyC_pair_apply (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    Polynomial.aeval H (favardPolyC H ψ₀ n) ψ₀ = krylovVec H ψ₀ n ∧
      Polynomial.aeval H ((favardPolyPrev H ψ₀ n).map (algebraMap ℝ ℂ)) ψ₀ =
        lanczosPrev H ψ₀ n := by
  induction n with
  | zero => simp [favardPolyC]
  | succ n ih =>
    refine ⟨?_, ih.1⟩
    have hQ : Polynomial.aeval H ((favardResidualPoly H ψ₀ n).map (algebraMap ℝ ℂ)) ψ₀ =
        lanczosResidual H ψ₀ n := by
      unfold favardResidualPoly lanczosResidual
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Complex.real_smul, sub_mul, smul_mul_assoc, one_mul, mul_one]
      change H (Polynomial.aeval H (favardPolyC H ψ₀ n) ψ₀) -
          (lanczosA H ψ₀ n : ℂ) • Polynomial.aeval H (favardPolyC H ψ₀ n) ψ₀ -
          (lanczosB H ψ₀ n : ℂ) •
            Polynomial.aeval H ((favardPolyPrev H ψ₀ n).map (algebraMap ℝ ℂ)) ψ₀ = _
      rw [ih.1, ih.2]
    rw [favardPolyC, favardPoly_succ, krylovVec_succ]
    split_ifs with hb
    · simp
    · simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Complex.real_smul, smul_mul_assoc, one_mul, mul_one]
      change (((lanczosB H ψ₀ (n + 1))⁻¹ : ℝ) : ℂ) •
          Polynomial.aeval H ((favardResidualPoly H ψ₀ n).map (algebraMap ℝ ℂ)) ψ₀ = _
      rw [hQ]

/-- Krylov–Favard correspondence (`main.tex:336,507`): `P_n(H) |ψ₀⟩ = |K_n⟩` for all `n : ℕ`. -/
theorem aeval_favardPolyC_apply (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    Polynomial.aeval H (favardPolyC H ψ₀ n) ψ₀ = krylovVec H ψ₀ n :=
  (aeval_favardPolyC_pair_apply H ψ₀ n).1

/-- Residual polynomial evaluation: `Q_{n+1}(H) |ψ₀⟩ = |A_{n+1}⟩`. -/
theorem aeval_favardResidualPoly_apply (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    Polynomial.aeval H ((favardResidualPoly H ψ₀ n).map (algebraMap ℝ ℂ)) ψ₀ =
      lanczosResidual H ψ₀ n := by
  have ih := aeval_favardPolyC_pair_apply H ψ₀ n
  unfold favardResidualPoly lanczosResidual
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, sub_mul, smul_mul_assoc, one_mul, mul_one]
  change H (Polynomial.aeval H (favardPolyC H ψ₀ n) ψ₀) -
      (lanczosA H ψ₀ n : ℂ) • Polynomial.aeval H (favardPolyC H ψ₀ n) ψ₀ -
      (lanczosB H ψ₀ n : ℂ) •
        Polynomial.aeval H ((favardPolyPrev H ψ₀ n).map (algebraMap ℝ ℂ)) ψ₀ = _
  rw [ih.1, ih.2]

/-- Evaluation of complexified Favard polynomial at a real point `x : ℝ`. -/
theorem eval_favardPolyC_ofReal (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) (x : ℝ) :
    (favardPolyC H ψ₀ n).eval (x : ℂ) = (((favardPoly H ψ₀ n).eval x : ℝ) : ℂ) := by
  unfold favardPolyC
  simpa using Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := favardPoly H ψ₀ n) x

/-- Orthonormality of Favard polynomials in `L²(μ_{H, ψ₀})` (`main.tex:326-327`, with `h_n = 1`):
`∫ P_j(λ) P_k(λ) ∂μ = δ_{jk}` for all active `j, k`. -/
theorem favardPoly_orthonormal [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {j k : ℕ} (hj : krylovVec H ψ₀ j ≠ 0) :
    ∫ x : ℝ, (favardPoly H ψ₀ j).eval x * (favardPoly H ψ₀ k).eval x
      ∂(spectralMeasure H hH ψ₀) = if j = k then 1 else 0 := by
  have hC := inner_aeval_apply H hH (favardPolyC H ψ₀ j) (favardPolyC H ψ₀ k) ψ₀
  rw [aeval_favardPolyC_apply, aeval_favardPolyC_apply, inner_krylovVec_eq_ite hH hψ hj] at hC
  have hint : ∫ x : ℝ, star ((favardPolyC H ψ₀ j).eval (x : ℂ)) *
        (favardPolyC H ψ₀ k).eval (x : ℂ) ∂(spectralMeasure H hH ψ₀) =
      (((∫ x : ℝ, (favardPoly H ψ₀ j).eval x * (favardPoly H ψ₀ k).eval x
        ∂(spectralMeasure H hH ψ₀)) : ℝ) : ℂ) := by
    have hfun : (fun x : ℝ ↦ star ((favardPolyC H ψ₀ j).eval (x : ℂ)) *
          (favardPolyC H ψ₀ k).eval (x : ℂ)) =
        fun x : ℝ ↦ (((favardPoly H ψ₀ j).eval x * (favardPoly H ψ₀ k).eval x : ℝ) : ℂ) := by
      ext x
      rw [eval_favardPolyC_ofReal, eval_favardPolyC_ofReal]
      simp
    rw [hfun]
    simpa using integral_ofReal (𝕜 := ℂ)
      (f := fun x : ℝ ↦ (favardPoly H ψ₀ j).eval x * (favardPoly H ψ₀ k).eval x)
      (μ := spectralMeasure H hH ψ₀)
  rw [hint] at hC
  have hcast : ((if j = k then (1 : ℝ) else 0 : ℝ) : ℂ) = if j = k then 1 else 0 := by
    split_ifs <;> simp
  exact Complex.ofReal_injective (hC.symm.trans hcast.symm)

/-- Span equivalence (`main.tex:205-210`): for every `m`, the first `m` Lanczos vectors span the
exact `m`-step Krylov subspace `𝒦_m(H, |ψ₀⟩)`. -/
theorem span_krylovVec_eq_krylovSubspace (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) :
    Submodule.span ℂ (Set.range fun k : Fin m ↦ krylovVec H ψ₀ k) =
      krylovSubspace H ψ₀ m := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← aeval_favardPolyC_apply]
    have hdeg := natDegree_favardPolyC_le H ψ₀ k.1
    exact krylovSubspace_mono H ψ₀ (Nat.succ_le_of_lt k.2)
      (aeval_apply_mem_krylovSubspace H ψ₀ hdeg)
  · rw [krylovSubspace, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    -- Prove by induction on `n` that `∀ j ≤ n, j < m → H^j ψ₀ ∈ span {K_0, ..., K_{m-1}}`.
    suffices h : ∀ n : ℕ, n < m →
        (H ^ n) ψ₀ ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ krylovVec H ψ₀ i) from
      h k.1 k.2
    intro n
    induction n with
    | zero =>
      intro h0
      exact Submodule.subset_span ⟨⟨0, h0⟩, by simp⟩
    | succ r _ih =>
      intro hr1
      -- Show `H` maps `span {K_0, ..., K_r}` into `span {K_0, ..., K_{r+1}} ⊆ span {K_0, ...,
      -- K_{m-1}}`.
      have hHpow : (H ^ (r + 1)) ψ₀ = H ((H ^ r) ψ₀) := by rw [pow_succ']; rfl
      rw [hHpow]
      -- First note `(H ^ r) ψ₀ ∈ span {K_0, ..., K_r}` by stronger induction.
      suffices hstrong : ∀ j : ℕ, j < m →
          (H ^ j) ψ₀ ∈ Submodule.span ℂ (Set.range fun i : Fin (j + 1) ↦ krylovVec H ψ₀ i) by
        have hmem := hstrong r (Nat.lt_of_succ_lt hr1)
        refine Submodule.span_induction (p := fun v _ ↦
          H v ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ krylovVec H ψ₀ i)) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨i, rfl⟩
          rw [lanczos_recurrence H ψ₀ i.1]
          have hi_m : i.1 < m := Nat.lt_of_lt_of_le i.2 hr1.le
          have hi1_m : i.1 + 1 < m := Nat.lt_of_le_of_lt i.2 hr1
          have hm1 : krylovVec H ψ₀ i.1 ∈
              Submodule.span ℂ (Set.range fun j : Fin m ↦ krylovVec H ψ₀ j) :=
            Submodule.subset_span ⟨⟨i.1, hi_m⟩, rfl⟩
          have hm2 : krylovVec H ψ₀ (i.1 + 1) ∈
              Submodule.span ℂ (Set.range fun j : Fin m ↦ krylovVec H ψ₀ j) :=
            Submodule.subset_span ⟨⟨i.1 + 1, hi1_m⟩, rfl⟩
          have hm3 : lanczosPrev H ψ₀ i.1 ∈
              Submodule.span ℂ (Set.range fun j : Fin m ↦ krylovVec H ψ₀ j) := by
            cases hi0 : i.1 with
            | zero => simp
            | succ p =>
              exact Submodule.subset_span ⟨⟨p, by omega⟩, rfl⟩
          exact Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.smul_mem _ _ hm1) (Submodule.smul_mem _ _ hm2))
            (Submodule.smul_mem _ _ hm3)
        · simp
        · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
        · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
      intro j
      induction j with
      | zero =>
        intro _
        exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, by simp⟩
      | succ s ihs =>
        intro hs1
        have hmem := ihs (Nat.lt_of_succ_lt hs1)
        have hpow' : (H ^ (s + 1)) ψ₀ = H ((H ^ s) ψ₀) := by rw [pow_succ']; rfl
        rw [hpow']
        refine Submodule.span_induction (p := fun v _ ↦
          H v ∈ Submodule.span ℂ (Set.range fun i : Fin (s +
            2) ↦ krylovVec H ψ₀ i)) ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨i, rfl⟩
          rw [lanczos_recurrence H ψ₀ i.1]
          have hm1 : krylovVec H ψ₀ i.1 ∈
              Submodule.span ℂ (Set.range fun j : Fin (s + 2) ↦ krylovVec H ψ₀ j) :=
            Submodule.subset_span ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, rfl⟩
          have hm2 : krylovVec H ψ₀ (i.1 + 1) ∈
              Submodule.span ℂ (Set.range fun j : Fin (s + 2) ↦ krylovVec H ψ₀ j) :=
            Submodule.subset_span ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, rfl⟩
          have hm3 : lanczosPrev H ψ₀ i.1 ∈
              Submodule.span ℂ (Set.range fun j : Fin (s + 2) ↦ krylovVec H ψ₀ j) := by
            cases hi0 : i.1 with
            | zero => simp
            | succ p =>
              exact Submodule.subset_span ⟨⟨p, by omega⟩, rfl⟩
          exact Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.smul_mem _ _ hm1) (Submodule.smul_mem _ _ hm2))
            (Submodule.smul_mem _ _ hm3)
        · simp
        · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
        · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- Gram–Schmidt equivalence (`main.tex:205-209`): active Lanczos vectors agree with
`InnerProductSpace.gramSchmidtNormed` applied to `{H^n ψ₀}`. -/
theorem krylovVec_eq_gramSchmidtNormed [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {n : ℕ} (hn : krylovVec H ψ₀ n ≠ 0) :
    krylovVec H ψ₀ n =
      InnerProductSpace.gramSchmidtNormed ℂ (fun k : ℕ ↦ (H ^ k) ψ₀) n := by
  let f : ℕ → E := fun k ↦ (H ^ k) ψ₀
  -- Express `H^n ψ₀ = c_n • K_n + u` with `c_n > 0` and `u ∈ span {K_0, ..., K_{n-1}} = span {f 0,
  -- ..., f (n-1)}`.
  obtain ⟨hdeg, hlc⟩ := favardPoly_degree_and_leadingCoeff H ψ₀ hn
  have hKn_eq : krylovVec H ψ₀ n =
      ((favardPoly H ψ₀ n).leadingCoeff : ℂ) • f n +
        Polynomial.aeval H ((favardPoly H ψ₀ n -
          Polynomial.monomial n (favardPoly H ψ₀ n).leadingCoeff).map (algebraMap ℝ ℂ)) ψ₀ := by
    rw [← aeval_favardPolyC_apply]
    have hsplit : favardPoly H ψ₀ n =
        Polynomial.monomial n (favardPoly H ψ₀ n).leadingCoeff +
          (favardPoly H ψ₀ n - Polynomial.monomial n (favardPoly H ψ₀ n).leadingCoeff) := by
      ring
    conv_lhs => unfold favardPolyC; rw [hsplit]
    simp [f, Algebra.algebraMap_eq_smul_one]
  set rPoly : ℝ[X] := favardPoly H ψ₀ n - Polynomial.monomial n (favardPoly H ψ₀ n).leadingCoeff
  have hrange : f '' Set.Iio n = Set.range (fun k : Fin n ↦ (H ^ (k : ℕ)) ψ₀) := by
    ext v
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range, f]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩, fun ⟨y, h⟩ ↦ ⟨y.1, y.2, h⟩⟩
  have hr_mem : Polynomial.aeval H (rPoly.map (algebraMap ℝ ℂ)) ψ₀ ∈
      Submodule.span ℂ (f '' Set.Iio n) := by
    rw [hrange]
    cases n with
    | zero =>
      have hr0 : rPoly = 0 := by
        unfold rPoly
        simp
      simp [hr0]
    | succ k =>
      have hr_deg : rPoly.natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro i hi
        unfold rPoly
        rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
        by_cases hik : k + 1 = i
        · subst hik
          have hcoeff : (favardPoly H ψ₀ (k + 1)).coeff (k + 1) =
              (favardPoly H ψ₀ (k + 1)).leadingCoeff := by
            simpa [hdeg] using Polynomial.coeff_natDegree (p := favardPoly H ψ₀ (k + 1))
          rw [hcoeff]
          simp
        · have hgt : (favardPoly H ψ₀ (k + 1)).natDegree < i := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp [hik]
      exact aeval_apply_mem_krylovSubspace H ψ₀ (Polynomial.natDegree_map_le.trans hr_deg)
  -- Since `K_n` is orthogonal to `span {f 0, ..., f (n-1)}`, `gramSchmidt ℂ f n` is a positive
  -- scalar multiple of `K_n`.
  have hKn_orth : krylovVec H ψ₀ n ∈ (Submodule.span ℂ (f '' Set.Iio n))ᗮ := by
    rw [hrange]
    change krylovVec H ψ₀ n ∈ (krylovSubspace H ψ₀ n)ᗮ
    rw [← span_krylovVec_eq_krylovSubspace H ψ₀ n, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      exact inner_krylovVec_eq_zero_of_ne hH hψ (Nat.ne_of_lt k.2)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  set c : ℝ := (favardPoly H ψ₀ n).leadingCoeff
  have hc_pos : 0 < c := hlc
  have hf_eq : f n = ((c⁻¹ : ℝ) : ℂ) • krylovVec H ψ₀ n +
      (-((c⁻¹ : ℝ) : ℂ)) • Polynomial.aeval H (rPoly.map (algebraMap ℝ ℂ)) ψ₀ := by
    have h1 : (c : ℂ) • f n = krylovVec H ψ₀ n -
        Polynomial.aeval H (rPoly.map (algebraMap ℝ ℂ)) ψ₀ := eq_sub_of_add_eq hKn_eq.symm
    calc f n = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • f n) := by
          rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne']; simp
      _ = ((c⁻¹ : ℝ) : ℂ) • (krylovVec H ψ₀ n -
            Polynomial.aeval H (rPoly.map (algebraMap ℝ ℂ)) ψ₀) := by rw [h1]
      _ = ((c⁻¹ : ℝ) : ℂ) • krylovVec H ψ₀ n +
            (-((c⁻¹ : ℝ) : ℂ)) • Polynomial.aeval H (rPoly.map (algebraMap ℝ ℂ)) ψ₀ := by
          rw [smul_sub, sub_eq_add_neg, neg_smul]
  -- `gramSchmidt ℂ f n` is the orthogonal projection of `f n` onto `(span (f '' Iio n))ᗮ`,
  -- which equals `c⁻¹ • K_n`.
  have hgs_sub : f n - InnerProductSpace.gramSchmidt ℂ f n ∈ Submodule.span ℂ (f '' Set.Iio n) := by
    have h := InnerProductSpace.gramSchmidt_def' ℂ f n
    have hsub : f n - InnerProductSpace.gramSchmidt ℂ f n =
        ∑ i ∈ Finset.Iio n,
          (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i).starProjection (f n) :=
      (eq_sub_of_add_eq' h.symm).symm
    rw [hsub]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hi_mem : InnerProductSpace.gramSchmidt ℂ f i ∈ Submodule.span ℂ (f '' Set.Iio n) := by
      have hmem := InnerProductSpace.gramSchmidt_mem_span ℂ f (le_refl i)
      refine Submodule.span_mono ?_ hmem
      exact Set.image_mono fun j hj ↦ lt_of_le_of_lt hj (Finset.mem_Iio.mp hi)
    have hle : (ℂ ∙ InnerProductSpace.gramSchmidt ℂ f i) ≤ Submodule.span ℂ (f '' Set.Iio n) :=
      Submodule.span_singleton_le_iff_mem _ _ |>.mpr hi_mem
    exact hle (Submodule.starProjection_apply_mem _ _)
  have hgs_orth : InnerProductSpace.gramSchmidt ℂ f n ∈ (Submodule.span ℂ (f '' Set.Iio n))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, hi, rfl⟩
      rw [← inner_conj_symm, InnerProductSpace.gramSchmidt_inv_triangular ℂ f hi, map_zero]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
  have hdiff_in : InnerProductSpace.gramSchmidt ℂ f n - ((c⁻¹ : ℝ) : ℂ) • krylovVec H ψ₀ n ∈
      Submodule.span ℂ (f '' Set.Iio n) := by
    have heq : InnerProductSpace.gramSchmidt ℂ f n - ((c⁻¹ : ℝ) : ℂ) • krylovVec H ψ₀ n =
        (-(f n - InnerProductSpace.gramSchmidt ℂ f n)) +
          (-((c⁻¹ : ℝ) : ℂ)) • Polynomial.aeval H (rPoly.map (algebraMap ℝ ℂ)) ψ₀ := by
      rw [hf_eq]; abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.neg_mem _ hgs_sub) (Submodule.smul_mem _ _ hr_mem)
  have hdiff_orth : InnerProductSpace.gramSchmidt ℂ f n - ((c⁻¹ : ℝ) : ℂ) • krylovVec H ψ₀ n ∈
      (Submodule.span ℂ (f '' Set.Iio n))ᗮ :=
    Submodule.sub_mem _ hgs_orth (Submodule.smul_mem _ _ hKn_orth)
  have hgs_eq : InnerProductSpace.gramSchmidt ℂ f n = ((c⁻¹ : ℝ) : ℂ) • krylovVec H ψ₀ n := by
    have hzero := Submodule.inner_right_of_mem_orthogonal hdiff_in hdiff_orth
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  unfold InnerProductSpace.gramSchmidtNormed
  rw [hgs_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
    norm_krylovVec_of_ne_zero H hψ hn, mul_one, smul_smul]
  simp [hc_pos.ne']

end FavardPolynomials

end Papers.arxiv_2510_11786

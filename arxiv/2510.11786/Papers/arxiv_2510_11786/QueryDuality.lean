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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2510_11786.Operational
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Lagrange

/-!
# Favard Expansion, QSVT Block-Encoding Lower Bound, and Krylov–Favard Query Duality

This module formalizes the core results of Section 2 (lines 342–365) and Section 4 (lines 454–591)
of Kiran Adhikari, *Krylov Polynomials and Quantum Query Complexity* (`arXiv:2510.11786`), covering:

* Favard expansion `f(H) |ψ₀⟩ = ∑_{n=0}^∞ c_n |K_n⟩` with `c_n = ∫ f(λ) P_n(λ) ∂μ`
  (`main.tex:346,515,537-539`),
* degree-`d` Favard truncation `p_d = ∑_{n=0}^d c_n P_n`, exact Parseval tail identity
  `‖(f(H) - p_d(H)) ψ₀‖² = ‖f - p_d‖_{L²(μ)}² = ∑_{n > d} |c_n|²` (`main.tex:553-555`),
  and Pythagorean `L²(μ)` optimality & uniqueness (`main.tex:360-365,495`),
* an explicit unitary block-encoding `W_H` on `E ⊕₂ E` for Hermitian contractions `‖H‖ ≤ 1`
  (`main.tex:465-466`) and the circuit-level QSVT degree theorem & query lower bound
  (`qsvtCircuit_exists_poly`, `qsvtCircuit_query_lower_bound`, `main.tex:489-490`),
* **Theorem (Krylov–Favard Query Duality)** (`krylovFavardQueryDuality`, `main.tex:504-572`):
  `q_min(ε) = n_μ(f, ε) = min{d : ‖(f(H) - p_d(H)) ψ₀‖ ≤ ε} = min{d : ∑_{n > d} |c_n|² ≤ ε²}`,
* **Algorithm 1** specification (`algorithm1_correctness`, `main.tex:574-587`),
* finite-Krylov-dimension atomic spectral measure representation `μ = ∑_{j=0}^{m-1} w_j δ_{λ_j}`
  with `m` distinct eigenvalues and strictly positive weights, and minimal interpolation degree
  characterization `n_μ(f, 0) ≤ m - 1` with equality iff `c_{m-1} ≠ 0` (`main.tex:589`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Polynomial TauCeti
open scoped InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2510_11786

section FavardExpansionAndOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The `n`-th Favard expansion coefficient `c_n = ∫ f(λ) P_n(λ) ∂μ_{H, ψ₀}`
(`main.tex:347,516`). -/
def favardCoeff (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (n : ℕ) : ℂ :=
  ∫ x : ℝ, f x * (((favardPoly H ψ₀ n).eval x : ℝ) : ℂ) ∂(spectralMeasure H hH ψ₀)

/-- `c_n = ⟪K_n, f(H) ψ₀⟫` for every `n : ℕ`. -/
theorem favardCoeff_eq_inner (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (n : ℕ) :
    favardCoeff H hH ψ₀ f n = ⟪krylovVec H ψ₀ n, borelOp H hH f ψ₀⟫_ℂ := by
  rw [← aeval_favardPolyC_apply H ψ₀ n, inner_aeval_borelOp_apply H hH _ f ψ₀]
  unfold favardCoeff
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [eval_favardPolyC_ofReal, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- `c_n = 0` for indices beyond the Krylov dimension (`K_n = 0`). -/
theorem favardCoeff_eq_zero_of_krylovVec_eq_zero (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) {n : ℕ} (hn : krylovVec H ψ₀ n = 0) :
    favardCoeff H hH ψ₀ f n = 0 := by
  rw [favardCoeff_eq_inner, hn, inner_zero_left]

/-- The degree-`d` Favard polynomial truncation `p_d(λ) = ∑_{n=0}^d c_n P_n(λ)`
(`main.tex:354`). -/
def favardTruncation (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (d : ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range (d + 1),
    Polynomial.C (favardCoeff H hH ψ₀ f n) * favardPolyC H ψ₀ n

/-- `p_d` has degree at most `d`. -/
theorem natDegree_favardTruncation_le (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (d : ℕ) :
    (favardTruncation H hH ψ₀ f d).natDegree ≤ d := by
  unfold favardTruncation
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  exact ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_favardPolyC_le H ψ₀ n)).trans hnd

/-- Action of the degree-`d` Favard truncation on `|ψ₀⟩` (`main.tex:518,545`):
`p_d(H) |ψ₀⟩ = ∑_{n=0}^d c_n |K_n⟩`. -/
theorem aeval_favardTruncation_apply (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (d : ℕ) :
    Polynomial.aeval H (favardTruncation H hH ψ₀ f d) ψ₀ =
      ∑ n ∈ Finset.range (d + 1), favardCoeff H hH ψ₀ f n • krylovVec H ψ₀ n := by
  unfold favardTruncation
  simp only [map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, FunLike.coe_sum, Finset.sum_apply, smul_apply, aeval_favardPolyC_apply]

/-- Norm-convergent Favard expansion (`main.tex:515,537-539`):
`f(H) |ψ₀⟩ = ∑_{n=0}^∞ c_n |K_n⟩`. -/
theorem hasSum_favardExpansion_vec {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) :
    HasSum (fun n : ℕ ↦ favardCoeff H hH ψ₀ f n • krylovVec H ψ₀ n) (borelOp H hH f ψ₀) := by
  let v : krylovClosure H ψ₀ := ⟨borelOp H hH f ψ₀, borelOp_apply_mem_krylovClosure H hH f ψ₀⟩
  let b := krylovHilbertBasis hH hψ
  have hsum_sub : HasSum (fun i : KrylovIdx H ψ₀ ↦ b.repr v i • b i) v := b.hasSum_repr v
  have hsum_E : HasSum (fun i : KrylovIdx H ψ₀ ↦
      (krylovClosure H ψ₀).subtypeL (b.repr v i • b i)) (borelOp H hH f ψ₀) :=
    hsum_sub.map (krylovClosure H ψ₀).subtypeL (krylovClosure H ψ₀).subtypeL.continuous
  have hterm : ∀ i : KrylovIdx H ψ₀,
      (krylovClosure H ψ₀).subtypeL (b.repr v i • b i) =
        favardCoeff H hH ψ₀ f i.1 • krylovVec H ψ₀ i.1 := by
    intro i
    rw [map_smul, b.repr_apply_apply]
    change ⟪((b i : krylovClosure H ψ₀) : E), (v : E)⟫_ℂ •
        ((b i : krylovClosure H ψ₀) : E) = _
    dsimp only [b, v]
    rw [krylovHilbertBasis_apply, favardCoeff_eq_inner]
  have hsum_idx : HasSum (fun i : KrylovIdx H ψ₀ ↦
      favardCoeff H hH ψ₀ f i.1 • krylovVec H ψ₀ i.1) (borelOp H hH f ψ₀) :=
    hsum_E.congr_fun fun i ↦ (hterm i).symm
  -- Extend from `KrylovIdx H ψ₀` to `ℕ` by zero outside active indices.
  refine (hasSum_subtype_iff_of_support_subset (s := { n : ℕ | (n : ℕ∞) < krylovDim H ψ₀ }) ?_).mp
    hsum_idx
  intro n hn
  simp only [Function.mem_support, ne_eq] at hn
  by_contra hnot
  have h0 : krylovVec H ψ₀ n = 0 := by
    by_contra hne
    exact hnot ((lt_krylovDim_iff H ψ₀ n).mpr hne)
  exact hn (by simp [h0])

/-- Parseval identity for Favard coefficients:
`∑_{n=0}^∞ |c_n|² = ‖f(H) |ψ₀⟩‖²`. -/
theorem hasSum_norm_sq_favardCoeff {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) :
    HasSum (fun n : ℕ ↦ ‖favardCoeff H hH ψ₀ f n‖ ^ 2) (‖borelOp H hH f ψ₀‖ ^ 2) := by
  let v : krylovClosure H ψ₀ := ⟨borelOp H hH f ψ₀, borelOp_apply_mem_krylovClosure H hH f ψ₀⟩
  let b := krylovHilbertBasis hH hψ
  have hnorm_eq : ‖b.repr v‖ ^ 2 = ‖borelOp H hH f ψ₀‖ ^ 2 := by
    rw [b.repr.norm_map v]
    rfl
  have hlp : HasSum (fun i : KrylovIdx H ψ₀ ↦ ‖b.repr v i‖ ^ 2) (‖b.repr v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr v)
    simpa [ENNReal.toReal_ofNat] using h
  rw [hnorm_eq] at hlp
  have hlp' : HasSum (fun i : KrylovIdx H ψ₀ ↦ ‖favardCoeff H hH ψ₀ f i.1‖ ^ 2)
      (‖borelOp H hH f ψ₀‖ ^ 2) := by
    refine hlp.congr_fun fun i ↦ ?_
    rw [b.repr_apply_apply]
    change _ = ‖⟪((b i : krylovClosure H ψ₀) : E), (v : E)⟫_ℂ‖ ^ 2
    dsimp only [b, v]
    rw [krylovHilbertBasis_apply, favardCoeff_eq_inner]
  refine (hasSum_subtype_iff_of_support_subset (s := { n : ℕ | (n : ℕ∞) < krylovDim H ψ₀ }) ?_).mp
    hlp'
  intro n hn
  simp only [Function.mem_support, ne_eq] at hn
  by_contra hnot
  have h0 : krylovVec H ψ₀ n = 0 := by
    by_contra hne
    exact hnot ((lt_krylovDim_iff H ψ₀ n).mpr hne)
  exact hn (by simp [favardCoeff_eq_zero_of_krylovVec_eq_zero H hH ψ₀ f h0])

/-- Norm squared of the degree-`d` Favard truncation equals `∑_{n ≤ d} |c_n|²`. -/
theorem norm_sq_aeval_favardTruncation {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) (d : ℕ) :
    ‖Polynomial.aeval H (favardTruncation H hH ψ₀ f d) ψ₀‖ ^ 2 =
      ∑ n ∈ Finset.range (d + 1), ‖favardCoeff H hH ψ₀ f n‖ ^ 2 := by
  rw [aeval_favardTruncation_apply]
  have hinner : ⟪∑ n ∈ Finset.range (d + 1), favardCoeff H hH ψ₀ f n • krylovVec H ψ₀ n,
      ∑ k ∈ Finset.range (d + 1), favardCoeff H hH ψ₀ f k • krylovVec H ψ₀ k⟫_ℂ =
      ∑ n ∈ Finset.range (d + 1), (‖favardCoeff H hH ψ₀ f n‖ ^ 2 : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_sum]
    by_cases hKn : krylovVec H ψ₀ n = 0
    · simp [hKn, favardCoeff_eq_zero_of_krylovVec_eq_zero H hH ψ₀ f hKn]
    · rw [Finset.sum_eq_single n]
      · rw [inner_smul_left, inner_smul_right, inner_krylovVec_eq_ite hH hψ hKn]
        simp [Complex.conj_mul']
      · intro k _ hkn
        simp [inner_smul_left, inner_smul_right, inner_krylovVec_eq_ite hH hψ hKn, hkn.symm]
      · intro hn'; exact False.elim (hn' (by assumption))
  have h1 : (‖∑ n ∈ Finset.range (d + 1), favardCoeff H hH ψ₀ f n • krylovVec H ψ₀ n‖ ^ 2 : ℂ) =
      ⟪∑ n ∈ Finset.range (d + 1), favardCoeff H hH ψ₀ f n • krylovVec H ψ₀ n,
        ∑ n ∈ Finset.range (d + 1), favardCoeff H hH ψ₀ f n • krylovVec H ψ₀ n⟫_ℂ := by
    simp
  apply Complex.ofReal_injective
  push_cast
  rw [h1, hinner]

/-- Residual orthogonality (`main.tex:357`): `f(H) ψ₀ - p_d(H) ψ₀` is orthogonal to every
`q(H) ψ₀` with `deg q ≤ d`. -/
theorem inner_aeval_favard_residual_eq_zero {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {d : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ d) :
    ⟪Polynomial.aeval H q ψ₀,
      (borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f d)) ψ₀⟫_ℂ = 0 := by
  have hmem : Polynomial.aeval H q ψ₀ ∈
      Submodule.span ℂ (Set.range fun j : Fin (d + 1) ↦ krylovVec H ψ₀ j) := by
    rw [span_krylovVec_eq_krylovSubspace]
    exact aeval_apply_mem_krylovSubspace H ψ₀ hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨j, rfl⟩
    rw [sub_apply, inner_sub_right, ← favardCoeff_eq_inner,
      aeval_favardTruncation_apply, inner_sum]
    by_cases hKj : krylovVec H ψ₀ j.1 = 0
    · simp [hKj, favardCoeff_eq_zero_of_krylovVec_eq_zero H hH ψ₀ f hKj]
    · rw [Finset.sum_eq_single j.1]
      · rw [inner_smul_right, inner_krylovVec_eq_ite hH hψ hKj]
        simp
      · intro k _ hkj
        simp [inner_smul_right, inner_krylovVec_eq_ite hH hψ hKj, hkj.symm]
      · intro hj'; exact False.elim (hj' (Finset.mem_range.mpr j.2))
  · simp
  · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
  · intro c u _ hu; rw [inner_smul_left, hu, mul_zero]

/-- Pythagorean optimality identity (`main.tex:360-364`):
`‖(f(H) - q(H)) ψ₀‖² = ‖(f(H) - p_d(H)) ψ₀‖² + ‖(p_d(H) - q(H)) ψ₀‖²` for all `deg q ≤ d`. -/
theorem norm_sq_sub_aeval_pythagoras {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {d : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ d) :
    ‖(borelOp H hH f - Polynomial.aeval H q) ψ₀‖ ^ 2 =
      ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f d)) ψ₀‖ ^ 2 +
      ‖(Polynomial.aeval H (favardTruncation H hH ψ₀ f d) - Polynomial.aeval H q) ψ₀‖ ^ 2 := by
  set p := favardTruncation H hH ψ₀ f d
  have hdeg_sub : (p - q).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le p q).trans (max_le (natDegree_favardTruncation_le H hH ψ₀ f d) hq)
  have horth : ⟪Polynomial.aeval H (p - q) ψ₀, (borelOp H hH f - Polynomial.aeval H p) ψ₀⟫_ℂ = 0 :=
    inner_aeval_favard_residual_eq_zero hH hψ f hdeg_sub
  have hsplit : (borelOp H hH f - Polynomial.aeval H q) ψ₀ =
      (borelOp H hH f - Polynomial.aeval H p) ψ₀ + Polynomial.aeval H (p - q) ψ₀ := by
    simp only [map_sub, sub_apply]
    abel
  have hnorm_eq : ‖(borelOp H hH f - Polynomial.aeval H q) ψ₀‖ ^ 2 =
      ‖(borelOp H hH f - Polynomial.aeval H p) ψ₀‖ ^ 2 + ‖Polynomial.aeval H (p - q) ψ₀‖ ^ 2 := by
    rw [hsplit]
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)]
    rw [← inner_conj_symm, horth, map_zero]
  simpa [map_sub] using hnorm_eq

/-- `L²(μ)` Pythagorean optimality (`main.tex:360-365`):
`‖f - q‖_{L²(μ)}² = ‖f - p_d‖_{L²(μ)}² + ‖p_d - q‖_{L²(μ)}² ≥ ‖f - p_d‖_{L²(μ)}²`. -/
theorem integral_norm_sq_sub_pythagoras {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {d : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ d) :
    ∫ x : ℝ, ‖f x - q.eval (x : ℂ)‖ ^ 2 ∂(spectralMeasure H hH ψ₀) =
      (∫ x : ℝ, ‖f x - (favardTruncation H hH ψ₀ f d).eval (x : ℂ)‖ ^ 2
        ∂(spectralMeasure H hH ψ₀)) +
      (∫ x : ℝ, ‖(favardTruncation H hH ψ₀ f d).eval (x : ℂ) - q.eval (x : ℂ)‖ ^ 2
        ∂(spectralMeasure H hH ψ₀)) := by
  rw [← norm_sq_borelOp_sub_aeval H hH f q ψ₀,
    ← norm_sq_borelOp_sub_aeval H hH f (favardTruncation H hH ψ₀ f d) ψ₀,
    norm_sq_sub_aeval_pythagoras hH hψ f hq]
  congr 1
  have hsub := norm_sq_aeval_apply H hH (favardTruncation H hH ψ₀ f d - q) ψ₀
  simpa [map_sub, Polynomial.eval_sub] using hsub

/-- Best degree-`d` polynomial approximation inequality (`main.tex:362,495`):
`‖f - p_d‖_{L²(μ)}² ≤ ‖f - q‖_{L²(μ)}²` for all `deg q ≤ d`. -/
theorem favardTruncation_optimal_sq {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {d : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ d) :
    ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f d)) ψ₀‖ ^ 2 ≤
      ‖(borelOp H hH f - Polynomial.aeval H q) ψ₀‖ ^ 2 := by
  rw [norm_sq_sub_aeval_pythagoras hH hψ f hq]
  linarith [sq_nonneg ‖(Polynomial.aeval H (favardTruncation H hH ψ₀ f d) -
    Polynomial.aeval H q) ψ₀‖]

/-- Best degree-`d` polynomial approximation inequality in norm (`main.tex:495`). -/
theorem favardTruncation_optimal {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {d : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ d) :
    ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f d)) ψ₀‖ ≤
      ‖(borelOp H hH f - Polynomial.aeval H q) ψ₀‖ := by
  have h := favardTruncation_optimal_sq hH hψ f hq
  nlinarith [norm_nonneg ((borelOp H hH f -
    Polynomial.aeval H (favardTruncation H hH ψ₀ f d)) ψ₀),
    norm_nonneg ((borelOp H hH f - Polynomial.aeval H q) ψ₀)]

/-- Uniqueness of the best degree-`d` approximation in `L²(μ)` (`main.tex:365`):
if `deg q ≤ d` achieves the same error as `p_d`, then `q(H) ψ₀ = p_d(H) ψ₀` and `q = p_d`
`μ`-almost everywhere. -/
theorem favardTruncation_unique_ae {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {d : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ d)
    (heq : ‖(borelOp H hH f - Polynomial.aeval H q) ψ₀‖ =
      ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f d)) ψ₀‖) :
    Polynomial.aeval H q ψ₀ = Polynomial.aeval H (favardTruncation H hH ψ₀ f d) ψ₀ ∧
      (fun x : ℝ ↦ q.eval (x : ℂ)) =ᵐ[spectralMeasure H hH ψ₀]
        (fun x : ℝ ↦ (favardTruncation H hH ψ₀ f d).eval (x : ℂ)) := by
  have hpyth := norm_sq_sub_aeval_pythagoras hH hψ f hq
  rw [heq] at hpyth
  have hdiff0 : ‖(Polynomial.aeval H (favardTruncation H hH ψ₀ f d) - Polynomial.aeval H q) ψ₀‖ =
    0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hvec : Polynomial.aeval H q ψ₀ = Polynomial.aeval H (favardTruncation H hH ψ₀ f d) ψ₀ :=
    (sub_eq_zero.mp (norm_eq_zero.mp hdiff0)).symm
  refine ⟨hvec, ?_⟩
  have hint0 : ∫ x : ℝ, ‖(favardTruncation H hH ψ₀ f d - q).eval (x : ℂ)‖ ^ 2
      ∂(spectralMeasure H hH ψ₀) = 0 := by
    rw [← norm_sq_aeval_apply H hH _ ψ₀, map_sub, sub_apply, hvec, sub_self,
      norm_zero, zero_pow two_ne_zero]
  have hint_int : Integrable (fun x : ℝ ↦ ‖(favardTruncation H hH ψ₀ f d - q).eval (x : ℂ)‖ ^ 2)
      (spectralMeasure H hH ψ₀) := by
    set g := specCutSymbol H hH (fun x : ℝ ↦ ((‖(favardTruncation H hH ψ₀ f d -
      q).eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        (((favardTruncation H hH ψ₀ f d -
          q).continuous.comp Complex.continuous_ofReal).norm.pow 2)).continuousOn
    obtain ⟨M, -, hM⟩ := g.exists_bound
    refine Integrable.of_bound
      (((favardTruncation H hH ψ₀ f d -
        q).continuous.comp Complex.continuous_ofReal).norm.pow 2).aestronglyMeasurable
      M ?_
    filter_upwards [ae_mem_spectrum_spectralMeasure H hH ψ₀] with x hx
    have hMx := hM x
    rw [specCutSymbol_apply_of_mem _ _ _ _ hx, Complex.norm_real] at hMx
    exact hMx
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_int).mp hint0
  filter_upwards [hae] with x hx
  have h0 : ‖(favardTruncation H hH ψ₀ f d).eval (x : ℂ) - q.eval (x : ℂ)‖ = 0 := by
    simpa [Polynomial.eval_sub] using sq_eq_zero_iff.mp hx
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Exact tail-energy formula (`main.tex:553-555`):
`‖(f(H) - p_d(H)) ψ₀‖² = ∑'_{n > d} |c_n|²`. -/
theorem norm_sq_favardResidual_eq_tsum {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) (d : ℕ) :
    ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f d)) ψ₀‖ ^ 2 =
      ∑' n : { n : ℕ // d < n }, ‖favardCoeff H hH ψ₀ f n.1‖ ^ 2 := by
  have hpyth0 := norm_sq_sub_aeval_pythagoras hH hψ f (d := d) (q := 0) (by simp)
  simp only [map_zero, sub_zero] at hpyth0
  rw [norm_sq_aeval_favardTruncation hH hψ f d] at hpyth0
  have hsum := hasSum_norm_sq_favardCoeff hH hψ f
  have hsplit : ∑' n : ℕ, ‖favardCoeff H hH ψ₀ f n‖ ^ 2 =
      (∑ n ∈ Finset.range (d + 1), ‖favardCoeff H hH ψ₀ f n‖ ^ 2) +
        ∑' n : { n : ℕ // d < n }, ‖favardCoeff H hH ψ₀ f n.1‖ ^ 2 := by
    let s : Finset ℕ := Finset.range (d + 1)
    have hcomp := hsum.summable.sum_add_tsum_compl (s := s)
    have htsum_eq : (∑' n : ↥(s : Set ℕ)ᶜ, ‖favardCoeff H hH ψ₀ f n.1‖ ^ 2) =
        ∑' n : { n : ℕ // d < n }, ‖favardCoeff H hH ψ₀ f n.1‖ ^ 2 := by
      let e : ↥(s : Set ℕ)ᶜ ≃ { n : ℕ // d < n } :=
        Equiv.subtypeEquivRight fun n ↦ by
          simp only [s, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
          omega
      exact e.tsum_eq fun n ↦ ‖favardCoeff H hH ψ₀ f n.1‖ ^ 2
    rw [← htsum_eq]
    exact hcomp.symm
  rw [hsum.tsum_eq] at hsplit
  linarith

end FavardExpansionAndOptimality

section QSVTBlockEncoding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Off-diagonal Hermitian square-root block `S = √(1 - H²)` for a Hermitian contraction
`‖H‖ ≤ 1` (`main.tex:465-466`). -/
def blockOffDiag (H : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) H

/-- Every real spectral value of a Hermitian contraction satisfies `r² ≤ 1`. -/
private theorem sq_le_one_of_mem_spectrum_real {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (hnorm : ‖H‖ ≤ 1) {r : ℝ} (hr : r ∈ spectrum ℝ H) : r ^ 2 ≤ 1 := by
  have hrC : (r : ℂ) ∈ spectrum ℂ H := hH.spectrumRestricts.algebraMap_image ▸ ⟨r, hr, rfl⟩
  have hmem := spectrum.subset_closedBall_norm_mul H hrC
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hmem
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have habs : |r| ≤ 1 := hmem.trans (by nlinarith [norm_nonneg H])
  nlinarith [sq_abs r, abs_nonneg r]

/-- `S = √(1 - H²)` is self-adjoint. -/
theorem blockOffDiag_isSelfAdjoint (H : E →L[ℂ] E) :
    IsSelfAdjoint (blockOffDiag H) := by
  unfold blockOffDiag
  exact cfc_predicate (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) H

/-- `S = √(1 - H²)` commutes with `H`. -/
theorem commute_H_blockOffDiag {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) :
    Commute H (blockOffDiag H) := by
  unfold blockOffDiag
  conv_lhs => rw [← cfc_id ℝ H]
  exact cfc_commute_cfc (R := ℝ) id (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) H

/-- Fundamental identity `H² + S² = 1` for a Hermitian contraction `‖H‖ ≤ 1`. -/
theorem sq_add_blockOffDiag_sq {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hnorm : ‖H‖ ≤ 1) :
    H ^ 2 + blockOffDiag H ^ 2 = 1 := by
  unfold blockOffDiag
  have hcontS : ContinuousOn (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) (spectrum ℝ H) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  have hS2 : cfc (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) H ^ 2 =
      cfc (fun r : ℝ ↦ 1 - r ^ 2) H := by
    rw [← cfc_pow (f := fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) 2 H hcontS]
    refine cfc_congr fun r hr ↦ ?_
    exact Real.sq_sqrt (by linarith [sq_le_one_of_mem_spectrum_real hH hnorm hr])
  rw [hS2, ← cfc_pow_id (R := ℝ) H 2, ← cfc_add (R := ℝ) (a := H)
    (f := fun r : ℝ ↦ r ^ 2) (g := fun r : ℝ ↦ 1 - r ^ 2)
    ((continuous_pow 2).continuousOn)
    (continuousOn_const.sub (continuous_pow 2).continuousOn)]
  have h1 : Set.EqOn (fun r : ℝ ↦ r ^ 2 + (1 - r ^ 2)) (fun _ ↦ (1 : ℝ)) (spectrum ℝ H) :=
    fun r _ ↦ by ring
  rw [cfc_congr h1, cfc_const_one ℝ H]

/-- Unitary block-encoding operator `W_H = [[H, iS], [iS, H]]` on `E ⊕₂ E = WithLp 2 (E × E)`
(`main.tex:465-466`). -/
def blockEncoding (H : E →L[ℂ] E) : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
  let S := blockOffDiag H
  let p1 : WithLp 2 (E × E) →L[ℂ] E := (ContinuousLinearMap.fst ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap
  let p2 : WithLp 2 (E × E) →L[ℂ] E := (ContinuousLinearMap.snd ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap
  let e : (E × E) →L[ℂ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap
  e.comp ((H.comp p1 + Complex.I • (S.comp p2)).prod (Complex.I • (S.comp p1) + H.comp p2))

@[simp]
theorem blockEncoding_apply (H : E →L[ℂ] E) (u v : E) :
    blockEncoding H (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (H u + Complex.I • blockOffDiag H v, Complex.I • blockOffDiag H u + H v) := by
  unfold blockEncoding; rfl

/-- Adjoint of `blockEncoding H` is `[[H, -iS], [-iS, H]]`, hence `W_H` is unitary when
`IsSelfAdjoint H` and `‖H‖ ≤ 1`. -/
theorem blockEncoding_isUnitary {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hnorm : ‖H‖ ≤ 1) :
    (blockEncoding H).adjoint * blockEncoding H = 1 ∧
      blockEncoding H * (blockEncoding H).adjoint = 1 := by
  let S := blockOffDiag H
  have hS : IsSelfAdjoint S := blockOffDiag_isSelfAdjoint H
  have hcomm : Commute H S := commute_H_blockOffDiag hH
  have hsq : H ^ 2 + S ^ 2 = 1 := sq_add_blockOffDiag_sq hH hnorm
  -- Construct explicit inverse `W_inv = [[H, -iS], [-iS, H]]` and show `W† = W_inv`.
  let p1 : WithLp 2 (E × E) →L[ℂ] E := (ContinuousLinearMap.fst ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap
  let p2 : WithLp 2 (E × E) →L[ℂ] E := (ContinuousLinearMap.snd ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap
  let e : (E × E) →L[ℂ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap
  let Winv : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
    e.comp ((H.comp p1 - Complex.I • (S.comp p2)).prod (-Complex.I • (S.comp p1) + H.comp p2))
  have hadj : (blockEncoding H).adjoint = Winv := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    change ⟪WithLp.toLp 2 (H x1 - Complex.I • S x2, (-Complex.I) • S x1 + H x2),
        WithLp.toLp 2 (y1, y2)⟫_ℂ =
      ⟪WithLp.toLp 2 (x1, x2),
        WithLp.toLp 2 (H y1 + Complex.I • S y2, Complex.I • S y1 + H y2)⟫_ℂ
    have hHsym : ∀ a b, ⟪H a, b⟫_ℂ = ⟪a, H b⟫_ℂ := hH.isSymmetric
    have hSsym : ∀ a b, ⟪S a, b⟫_ℂ = ⟪a, S b⟫_ℂ := hS.isSymmetric
    simp only [WithLp.prod_inner_apply, inner_sub_left, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_I, map_neg]
    rw [hHsym x1 y1, hHsym x2 y2, hSsym x2 y1, hSsym x1 y2]
    ring
  rw [hadj]
  have hHS : ∀ u : E, H (S u) = S (H u) := fun u ↦ congrArg (fun T ↦ T u) hcomm.eq
  have h1 : ∀ u : E, H (H u) + S (S u) = u := fun u ↦ by
    have := congrArg (fun T ↦ T u) hsq
    simpa [pow_two] using this
  constructor
  · ext x
    rcases x with ⟨u, v⟩
    change WithLp.toLp 2 (H (H u + Complex.I • S v) - Complex.I • S (Complex.I • S u + H v),
        (-Complex.I) • S (H u + Complex.I • S v) + H (Complex.I • S u + H v)) =
      WithLp.toLp 2 (u, v)
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [map_add, map_smul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, hHS]
      have : H (H u) + Complex.I • S (H v) - (-S (S u) + Complex.I • S (H v)) =
          H (H u) + S (S u) := by abel
      rw [this, h1 u]
    · simp only [map_add, map_smul, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
        one_smul, neg_smul, hHS]
      have : -(Complex.I • S (H u)) + S (S v) + (Complex.I • S (H u) + H (H v)) =
          H (H v) + S (S v) := by abel
      rw [this, h1 v]
  · ext x
    rcases x with ⟨u, v⟩
    change WithLp.toLp 2 (H (H u - Complex.I • S v) + Complex.I • S ((-Complex.I) • S u + H v),
        Complex.I • S (H u - Complex.I • S v) + H ((-Complex.I) • S u + H v)) =
      WithLp.toLp 2 (u, v)
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp only [map_sub, map_add, map_smul, smul_add, smul_smul, mul_neg, Complex.I_mul_I,
        neg_neg, one_smul, hHS]
      have : H (H u) - Complex.I • S (H v) + (S (S u) + Complex.I • S (H v)) =
          H (H u) + S (S u) := by abel
      rw [this, h1 u]
    · simp only [map_sub, map_add, map_neg, map_smul, smul_sub, smul_smul,
        Complex.I_mul_I, one_smul, sub_neg_eq_add, neg_smul, hHS]
      have : Complex.I • S (H u) + S (S v) + (-(Complex.I • S (H u)) + H (H v)) =
          H (H v) + S (S v) := by abel
      rw [this, h1 v]

/-- Ancilla Z-rotation phase gate `e^{iφ Z} = diag(e^{iφ}, e^{-iφ})` on `E ⊕₂ E`. -/
def ancillaPhase (φ : ℝ) :
    WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
  let p1 : WithLp 2 (E × E) →L[ℂ] E := (ContinuousLinearMap.fst ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap
  let p2 : WithLp 2 (E × E) →L[ℂ] E := (ContinuousLinearMap.snd ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap
  let e : (E × E) →L[ℂ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap
  e.comp ((Complex.exp (Complex.I * (φ : ℂ)) • p1).prod
    (Complex.exp (-Complex.I * (φ : ℂ)) • p2))

omit [CompleteSpace E] in
@[simp]
theorem ancillaPhase_apply (φ : ℝ) (u v : E) :
    ancillaPhase (E := E) φ (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (Complex.exp (Complex.I * (φ : ℂ)) • u,
        Complex.exp (-Complex.I * (φ : ℂ)) • v) := by
  unfold ancillaPhase; rfl

/-- `q`-query QSVT alternating phase-modulation circuit:
`U_{φ} = e^{iφ_0 Z} W_H e^{iφ_1 Z} W_H ⋯ W_H e^{iφ_q Z}` making `q` queries to `W_H`. -/
def qsvtCircuit (H : E →L[ℂ] E) : (q : ℕ) → (Fin (q + 1) → ℝ) →
    (WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))
  | 0, φ => ancillaPhase (E := E) (φ 0)
  | q + 1, φ =>
      ancillaPhase (E := E) (φ 0) * blockEncoding H * qsvtCircuit H q (fun i ↦ φ i.succ)

/-- Circuit-level QSVT polynomial degree theorem (`main.tex:179,465-466,499`):
any `q`-query QSVT circuit acting on `|0⟩ ⊗ |x⟩` produces `(P(H) x, i S Q(H) x)` for polynomials
`P, Q ∈ ℂ[X]` with `deg P ≤ q` (and `deg Q ≤ q - 1`, with `Q = 0` at `q = 0`). -/
theorem qsvtCircuit_exists_poly {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hnorm : ‖H‖ ≤ 1)
    (q : ℕ) (φ : Fin (q + 1) → ℝ) :
    ∃ P Q : ℂ[X], P.natDegree ≤ q ∧ (q = 0 → Q = 0) ∧ Q.natDegree ≤ q - 1 ∧
      ∀ x : E, qsvtCircuit H q φ (WithLp.toLp 2 (x, 0)) =
        WithLp.toLp 2 (Polynomial.aeval H P x,
          Complex.I • blockOffDiag H (Polynomial.aeval H Q x)) := by
  have hcomm : Commute H (blockOffDiag H) := commute_H_blockOffDiag hH
  have hSsq : blockOffDiag H ^ 2 = 1 - H ^ 2 := by
    have := sq_add_blockOffDiag_sq hH hnorm
    exact eq_sub_of_add_eq' this
  have hS_comm_poly : ∀ R : ℂ[X], ∀ x : E,
      H (blockOffDiag H (Polynomial.aeval H R x)) =
        blockOffDiag H (H (Polynomial.aeval H R x)) := fun R x ↦
    congrArg (fun T ↦ T (Polynomial.aeval H R x)) hcomm.eq
  induction q with
  | zero =>
    refine ⟨Polynomial.C (Complex.exp (Complex.I * (φ 0 : ℂ))), 0, by simp, fun _ ↦ rfl,
      by simp, fun x ↦ ?_⟩
    simp [qsvtCircuit, Algebra.algebraMap_eq_smul_one]
  | succ q ih =>
    obtain ⟨P, Q, hPdeg, hQ0, hQdeg, hact⟩ := ih (fun i ↦ φ i.succ)
    let ePos : ℂ := Complex.exp (Complex.I * (φ 0 : ℂ))
    let eNeg : ℂ := Complex.exp (-Complex.I * (φ 0 : ℂ))
    let P' : ℂ[X] := Polynomial.C ePos * (Polynomial.X * P - (1 - Polynomial.X ^ 2) * Q)
    let Q' : ℂ[X] := Polynomial.C eNeg * (P + Polynomial.X * Q)
    have hP'_deg : P'.natDegree ≤ q + 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
      · by_cases hq0 : q = 0
        · simp [hQ0 hq0]
        · refine Polynomial.natDegree_mul_le.trans ?_
          have h1 : (1 - (Polynomial.X : ℂ[X]) ^ 2).natDegree ≤ 2 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          omega
    have hQ'_deg : Q'.natDegree ≤ q := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hPdeg ?_)
      by_cases hq0 : q = 0
      · simp [hQ0 hq0]
      · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
    refine ⟨P', Q', hP'_deg, fun h ↦ False.elim (Nat.succ_ne_zero q h), by simpa using hQ'_deg,
      fun x ↦ ?_⟩
    simp only [qsvtCircuit, mul_apply_eq_comp, hact x, blockEncoding_apply, ancillaPhase_apply]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · -- First coordinate: `ePos • (H (P(H) x) + i S (i S Q(H) x)) = P'(H) x`.
      have hS2_apply : blockOffDiag H (blockOffDiag H (Polynomial.aeval H Q x)) =
          ((1 : E →L[ℂ] E) - H ^ 2) (Polynomial.aeval H Q x) := by
        have := congrArg (fun T ↦ T (Polynomial.aeval H Q x)) hSsq
        simpa [pow_two] using this
      simp only [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, hS2_apply, P',
        map_mul, map_sub, map_one, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, smul_apply,
        one_apply_eq_self, ePos]
      module
    · -- Second coordinate: `eNeg • (i S P(H) x + H (i S Q(H) x)) = i S Q'(H) x`.
      simp only [map_smul, hS_comm_poly Q x, Q', map_mul, map_add, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, add_apply,
        smul_apply, one_apply_eq_self, smul_add, smul_smul, eNeg]
      rw [mul_comm Complex.I eNeg]

end QSVTBlockEncoding

section QueryDualityTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- State-aware degree functional `n_μ(f, ε)` (`main.tex:473`):
the minimal polynomial degree `n` achieving `∫ |f(λ) - p(λ)|² ∂μ ≤ ε²` (in `ℕ∞`). -/
def stateAwareDegree (μ : Measure ℝ) (f : ℝ → ℂ) (ε : ℝ) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧
    (∫ x : ℝ, ‖f x - p.eval (x : ℂ)‖ ^ 2 ∂μ) ≤ ε ^ 2 }

/-- Characterization of `stateAwareDegree` via any equivalent polynomial error functional `E_p`. -/
theorem stateAwareDegree_eq_sInf_of_eq (μ : Measure ℝ) (f : ℝ → ℂ) (ε : ℝ)
    (err : ℂ[X] → ℝ) (herr : ∀ p : ℂ[X], err p = ∫ x : ℝ, ‖f x - p.eval (x : ℂ)‖ ^ 2 ∂μ) :
    stateAwareDegree μ f ε =
      sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧ err p ≤ ε ^ 2 } := by
  unfold stateAwareDegree
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, herr]

/-- Polynomial query complexity `q_min(ε)` (`main.tex:179,468,490`): the minimal query count `q`
for which a state in the `(q + 1)`-step Krylov space `𝒦_{q+1}(H, |ψ₀⟩) = {p(H)|ψ₀⟩ : deg p ≤ q}`
approximates `f(H)|ψ₀⟩` within error `ε`. -/
def polyQueryComplexity (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (ε : ℝ) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧ ∃ φ ∈ krylovSubspace H ψ₀ (n + 1),
    ‖borelOp H hH f ψ₀ - φ‖ ≤ ε }

/-- Minimal Favard truncation degree achieving error `≤ ε` (`main.tex:520-524,569`). -/
def favardTruncationDegree (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (ε : ℝ) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧
    ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀‖ ≤ ε }

/-- Minimal tail-energy degree achieving `∑_{k > d} |c_k|² ≤ ε²` (`main.tex:570`). -/
def favardTailDegree (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ₀ : E)
    (f : BoundedBorelFunction ℝ) (ε : ℝ) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧
    (∑' k : { k : ℕ // n < k }, ‖favardCoeff H hH ψ₀ f k.1‖ ^ 2) ≤ ε ^ 2 }

/-- Circuit-level QSVT lower bound (`main.tex:489-490`):
any rescaled `q`-query QSVT block-encoding circuit preparing `f(H)|ψ₀⟩` within error `ε ≥ 0`
requires at least `stateAwareDegree (spectralMeasure H hH ψ₀) f ε` queries. -/
theorem qsvtCircuit_query_lower_bound {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hnorm : ‖H‖ ≤ 1)
    (ψ₀ : E) (f : BoundedBorelFunction ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {q : ℕ} (φ : Fin (q + 1) → ℝ) (α : ℂ)
    (herr : ‖borelOp H hH f ψ₀ -
      α • (qsvtCircuit H q φ (WithLp.toLp 2 (ψ₀, 0))).ofLp.1‖ ≤ ε) :
    stateAwareDegree (spectralMeasure H hH ψ₀) f ε ≤ (q : ℕ∞) := by
  obtain ⟨P, _, hPdeg, _, _, hact⟩ := qsvtCircuit_exists_poly hH hnorm q φ
  have htop : α • (qsvtCircuit H q φ (WithLp.toLp 2 (ψ₀, 0))).ofLp.1 =
      Polynomial.aeval H (Polynomial.C α * P) ψ₀ := by
    rw [hact ψ₀]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [htop] at herr
  refine csInf_le (OrderBot.bddBelow _) ⟨q, rfl, Polynomial.C α * P,
    (Polynomial.natDegree_C_mul_le α P).trans hPdeg, ?_⟩
  rw [← norm_sq_borelOp_sub_aeval H hH f (Polynomial.C α * P) ψ₀, sub_apply]
  have hnonneg : 0 ≤ ‖borelOp H hH f ψ₀ - Polynomial.aeval H (Polynomial.C α * P) ψ₀‖ :=
    norm_nonneg _
  nlinarith

/-- **Theorem (Krylov–Favard Query Duality)** (`main.tex:504-572`):
For a bounded self-adjoint operator `H`, unit initial state `|ψ₀⟩`, bounded Borel function `f`,
and tolerance `ε ≥ 0`:
1. `f(H) |ψ₀⟩ = ∑_{n=0}^∞ c_n |K_n⟩`,
2. `q_min(ε) = n_μ(f, ε)` (polynomial query complexity equals the `L²(μ)` degree functional),
3. `n_μ(f, ε) = favardTruncationDegree` (attained by the Favard truncation `p_d`),
4. `n_μ(f, ε) = favardTailDegree` (equals `min { d : ∑_{n > d} |c_n|² ≤ ε² }`). -/
theorem krylovFavardQueryDuality {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    HasSum (fun n : ℕ ↦ favardCoeff H hH ψ₀ f n • krylovVec H ψ₀ n) (borelOp H hH f ψ₀) ∧
    polyQueryComplexity H hH ψ₀ f ε = stateAwareDegree (spectralMeasure H hH ψ₀) f ε ∧
    stateAwareDegree (spectralMeasure H hH ψ₀) f ε = favardTruncationDegree H hH ψ₀ f ε ∧
    stateAwareDegree (spectralMeasure H hH ψ₀) f ε = favardTailDegree H hH ψ₀ f ε := by
  refine ⟨hasSum_favardExpansion_vec hH hψ f, ?_, ?_, ?_⟩
  · -- `polyQueryComplexity = stateAwareDegree`
    unfold polyQueryComplexity stateAwareDegree
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl, φ, hφ, herr⟩
      obtain ⟨p, hpdeg, rfl⟩ := (mem_krylovSubspace_iff_exists_poly H ψ₀ n φ).mp hφ
      refine ⟨n, rfl, p, hpdeg, ?_⟩
      rw [← norm_sq_borelOp_sub_aeval H hH f p ψ₀, sub_apply]
      have hnn := norm_nonneg (borelOp H hH f ψ₀ - Polynomial.aeval H p ψ₀)
      nlinarith
    · rintro ⟨n, rfl, p, hpdeg, hint⟩
      refine ⟨n, rfl, Polynomial.aeval H p ψ₀, aeval_apply_mem_krylovSubspace H ψ₀ hpdeg, ?_⟩
      rw [← norm_sq_borelOp_sub_aeval H hH f p ψ₀, sub_apply] at hint
      have hnn := norm_nonneg (borelOp H hH f ψ₀ - Polynomial.aeval H p ψ₀)
      nlinarith
  · -- `stateAwareDegree = favardTruncationDegree`
    unfold stateAwareDegree favardTruncationDegree
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl, p, hpdeg, hint⟩
      refine ⟨n, rfl, ?_⟩
      rw [← norm_sq_borelOp_sub_aeval H hH f p ψ₀] at hint
      have hopt := favardTruncation_optimal_sq hH hψ f hpdeg
      have hnn := norm_nonneg ((borelOp H hH f -
        Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀)
      nlinarith
    · rintro ⟨n, rfl, herr⟩
      refine ⟨n, rfl, favardTruncation H hH ψ₀ f n, natDegree_favardTruncation_le H hH ψ₀ f n, ?_⟩
      rw [← norm_sq_borelOp_sub_aeval H hH f _ ψ₀]
      have hnn := norm_nonneg ((borelOp H hH f -
        Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀)
      nlinarith
  · -- `stateAwareDegree = favardTailDegree`
    have h1 : stateAwareDegree (spectralMeasure H hH ψ₀) f ε =
        favardTruncationDegree H hH ψ₀ f ε := by
      unfold stateAwareDegree favardTruncationDegree
      congr 1
      ext d
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, rfl, p, hpdeg, hint⟩
        refine ⟨n, rfl, ?_⟩
        rw [← norm_sq_borelOp_sub_aeval H hH f p ψ₀] at hint
        have hopt := favardTruncation_optimal_sq hH hψ f hpdeg
        have hnn := norm_nonneg ((borelOp H hH f -
          Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀)
        nlinarith
      · rintro ⟨n, rfl, herr⟩
        refine ⟨n, rfl, favardTruncation H hH ψ₀ f n,
          natDegree_favardTruncation_le H hH ψ₀ f n, ?_⟩
        rw [← norm_sq_borelOp_sub_aeval H hH f _ ψ₀]
        have hnn := norm_nonneg ((borelOp H hH f -
          Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀)
        nlinarith
    rw [h1]
    unfold favardTruncationDegree favardTailDegree
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl, herr⟩
      refine ⟨n, rfl, ?_⟩
      rw [← norm_sq_favardResidual_eq_tsum hH hψ f n]
      have hnn := norm_nonneg ((borelOp H hH f -
        Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀)
      nlinarith
    · rintro ⟨n, rfl, htail⟩
      refine ⟨n, rfl, ?_⟩
      rw [← norm_sq_favardResidual_eq_tsum hH hψ f n] at htail
      have hnn := norm_nonneg ((borelOp H hH f -
        Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀)
      nlinarith

/-- For any strictly positive tolerance `ε > 0`, `stateAwareDegree (spectralMeasure H hH ψ₀) f ε`
is finite. -/
theorem stateAwareDegree_lt_top_of_pos {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {ε : ℝ} (hε : 0 < ε) :
    stateAwareDegree (spectralMeasure H hH ψ₀) f ε < ⊤ := by
  have hdual := krylovFavardQueryDuality hH hψ f hε.le
  rw [hdual.2.2.1]
  have hsum := hasSum_favardExpansion_vec hH hψ f
  have htend := hsum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  have hN' : ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f N)) ψ₀‖ ≤ ε := by
    have hlt := hN (N + 1) (Nat.le_succ N)
    rw [dist_comm, dist_eq_norm, ← aeval_favardTruncation_apply H hH ψ₀ f N] at hlt
    exact hlt.le
  have hle : favardTruncationDegree H hH ψ₀ f ε ≤ (N : ℕ∞) :=
    csInf_le (OrderBot.bddBelow _) ⟨N, rfl, hN'⟩
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top N)

/-- **Algorithm 1 correctness** (`main.tex:574-587`):
for any `ε > 0`, setting `d = (stateAwareDegree μ f ε).toNat` and
`p_d = favardTruncation H hH ψ₀ f d` produces a polynomial of degree `≤ d` satisfying
`‖(f(H) - p_d(H)) ψ₀‖ ≤ ε`, and no polynomial of degree `< d` achieves error `≤ ε`. -/
theorem algorithm1_correctness {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (f : BoundedBorelFunction ℝ) {ε : ℝ} (hε : 0 < ε) :
    let d := (stateAwareDegree (spectralMeasure H hH ψ₀) f ε).toNat
    let p := favardTruncation H hH ψ₀ f d
    (d : ℕ∞) = stateAwareDegree (spectralMeasure H hH ψ₀) f ε ∧
    p.natDegree ≤ d ∧
    ‖(borelOp H hH f - Polynomial.aeval H p) ψ₀‖ ≤ ε ∧
    ∀ q : ℂ[X], q.natDegree < d → ε < ‖(borelOp H hH f - Polynomial.aeval H q) ψ₀‖ := by
  have hlt := stateAwareDegree_lt_top_of_pos hH hψ f hε
  have hdual := krylovFavardQueryDuality hH hψ f hε.le
  set d := (stateAwareDegree (spectralMeasure H hH ψ₀) f ε).toNat
  have hd_coe : (d : ℕ∞) = stateAwareDegree (spectralMeasure H hH ψ₀) f ε :=
    ENat.natCast_toNat hlt.ne
  have hne : ({ x : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = x ∧
      ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀‖ ≤
        ε }).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have htop : favardTruncationDegree H hH ψ₀ f ε = ⊤ := by
      unfold favardTruncationDegree; rw [hempty, sInf_empty]
    rw [hdual.2.2.1, htop] at hlt
    exact lt_irrefl _ hlt
  have hmem' : favardTruncationDegree H hH ψ₀ f ε ∈
      { x : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = x ∧
        ‖(borelOp H hH f - Polynomial.aeval H (favardTruncation H hH ψ₀ f n)) ψ₀‖ ≤ ε } :=
    csInf_mem hne
  rcases hmem' with ⟨n', hn', herr'⟩
  have hn'_eq : n' = d := Nat.cast_injective (hn'.trans (hdual.2.2.1.symm.trans hd_coe.symm))
  subst hn'_eq
  refine ⟨hd_coe, natDegree_favardTruncation_le H hH ψ₀ f d, herr', ?_⟩
  intro q hq
  by_contra hle
  push Not at hle
  have hdeg_le : stateAwareDegree (spectralMeasure H hH ψ₀) f ε ≤ (q.natDegree : ℕ∞) := by
    rw [← hdual.2.1]
    exact csInf_le (OrderBot.bddBelow _) ⟨q.natDegree, rfl, Polynomial.aeval H q ψ₀,
      aeval_apply_mem_krylovSubspace H ψ₀ le_rfl, hle⟩
  rw [← hd_coe] at hdeg_le
  exact not_lt_of_ge (Nat.cast_le.mp hdeg_le) hq

end QueryDualityTheorem

section FiniteKrylovInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Any eigenvector of an unreduced finite Krylov Jacobi matrix (`b_1, ..., b_{m-1} > 0`) has
nonzero `0`-th coordinate. -/
theorem krylovMatrix_eigenvector_zero_ne_zero {H : E →L[ℂ] E} {ψ₀ : E} {m : ℕ}
    (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m)
    {v : Fin m → ℂ} {μ : ℂ} (hv_ne : v ≠ 0) (heig : krylovMatrix H ψ₀ m *ᵥ v = μ • v) :
    v ⟨0, hm0⟩ ≠ 0 := by
  intro hv0
  -- Prove by induction on `k < m` that `v ⟨k, _⟩ = 0`, contradicting `v ≠ 0`.
  have hall : ∀ k : ℕ, (hk : k < m) → v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact hv0
      | succ r =>
        -- Look at row `r` of `krylovMatrix H ψ₀ m *ᵥ v = μ • v`.
        have hr : r < m := Nat.lt_of_succ_lt hk
        have hrow := congrFun heig ⟨r, hr⟩
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
        -- Evaluate the tridiagonal sum on row `r`: only `j = r - 1, r, r + 1` survive.
        have hsum : ∑ j : Fin m, krylovMatrix H ψ₀ m ⟨r, hr⟩ j * v j =
            (lanczosB H ψ₀ (r + 1) : ℂ) * v ⟨r + 1, hk⟩ := by
          rw [Finset.sum_eq_single ⟨r + 1, hk⟩]
          · rw [krylovMatrix_eq_tridiagonalJacobi, tridiagonalJacobi_apply]
            simp
          · intro j _ hjne
            by_cases hlt : j.1 < r + 1
            · rw [ih j.1 hlt j.2, mul_zero]
            · have hjgt : r + 1 < j.1 := lt_of_le_of_ne (not_lt.mp hlt)
                (fun h ↦ hjne (Fin.ext h.symm))
              have hM0 : krylovMatrix H ψ₀ m ⟨r, hr⟩ j = 0 := by
                rw [krylovMatrix_eq_tridiagonalJacobi, tridiagonalJacobi_apply]
                have h1 : ¬ r = j.1 := by omega
                have h2 : ¬ r + 1 = j.1 := by omega
                have h3 : ¬ j.1 + 1 = r := by omega
                simp [h1, h2, h3]
              rw [hM0, zero_mul]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        rw [hsum, ih r (Nat.lt_succ_self r) hr, mul_zero] at hrow
        have hb_pos : 0 < lanczosB H ψ₀ (r + 1) :=
          lanczosB_pos_of_lt_krylovDim H ψ₀ (Nat.succ_pos r) (hm ▸ Nat.cast_lt.mpr hk)
        have hb_ne : (lanczosB H ψ₀ (r + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
        exact (mul_eq_zero.mp hrow).resolve_left hb_ne
  apply hv_ne
  ext i
  exact hall i.1 i.2

omit [CompleteSpace E] in
/-- All `m` eigenvalues of the finite Krylov matrix `krylovMatrix H ψ₀ m` are pairwise distinct
(`main.tex:589`). -/
theorem krylovMatrix_eigenvalues_injective {H : E →L[ℂ] E} {ψ₀ : E} {m : ℕ}
    (hm : krylovDim H ψ₀ = m) :
    Function.Injective (krylovMatrix_isHermitian H ψ₀ m).eigenvalues := by
  intro i j hij
  by_contra hne
  have hm0 : 0 < m := Fin.pos i
  let hJ := krylovMatrix_isHermitian H ψ₀ m
  let vi : Fin m → ℂ := ⇑(hJ.eigenvectorBasis i)
  let vj : Fin m → ℂ := ⇑(hJ.eigenvectorBasis j)
  have hvi_eig : krylovMatrix H ψ₀ m *ᵥ vi = (hJ.eigenvalues i : ℂ) • vi := by
    simpa [vi, Complex.real_smul] using hJ.mulVec_eigenvectorBasis i
  have hvj_eig : krylovMatrix H ψ₀ m *ᵥ vj = (hJ.eigenvalues i : ℂ) • vj := by
    rw [hij]
    simpa [vj, Complex.real_smul] using hJ.mulVec_eigenvectorBasis j
  have hvj_ne : vj ≠ 0 := by
    intro h0
    have hnorm := hJ.eigenvectorBasis.orthonormal.1 j
    have h0' : hJ.eigenvectorBasis j = 0 := WithLp.ofLp_injective 2 (by simpa [vj] using h0)
    rw [h0', norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hvj0 : vj ⟨0, hm0⟩ ≠ 0 :=
    krylovMatrix_eigenvector_zero_ne_zero hm hm0 hvj_ne hvj_eig
  let w : Fin m → ℂ := vj ⟨0, hm0⟩ • vi - vi ⟨0, hm0⟩ • vj
  have hw_eig : krylovMatrix H ψ₀ m *ᵥ w = (hJ.eigenvalues i : ℂ) • w := by
    dsimp [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hvi_eig, hvj_eig]
    ext k
    simp [smul_eq_mul]
    ring
  have hw0 : w ⟨0, hm0⟩ = 0 := by
    simp [w, smul_eq_mul, mul_comm]
  have hw_zero : w = 0 := by
    by_contra hw_ne
    exact krylovMatrix_eigenvector_zero_ne_zero hm hm0 hw_ne hw_eig hw0
  -- Take inner product of `w = 0` with `hJ.eigenvectorBasis i` to get `vj 0 = 0`, contradiction!
  have hdot : ⟪hJ.eigenvectorBasis i,
      vj ⟨0, hm0⟩ • hJ.eigenvectorBasis i - vi ⟨0, hm0⟩ • hJ.eigenvectorBasis j⟫_ℂ = 0 := by
    have hvec0 : vj ⟨0, hm0⟩ • hJ.eigenvectorBasis i - vi ⟨0, hm0⟩ • hJ.eigenvectorBasis j = 0 := by
      ext k
      have hk := congrFun hw_zero k
      simpa [w, vi, vj] using hk
    rw [hvec0, inner_zero_right]
  simp only [inner_sub_right, inner_smul_right,
    orthonormal_iff_ite.mp hJ.eigenvectorBasis.orthonormal, ↓reduceIte, hne, mul_one, mul_zero,
    sub_zero] at hdot
  exact hvj0 hdot

/-- Discrete `m`-atom spectral measure representation (`main.tex:589`):
when `krylovDim H ψ₀ = m`, `μ_{H, ψ₀} = ∑_{j : Fin m} w_j δ_{λ_j}` with `w_j = |v_j(0)|² > 0`. -/
theorem spectralMeasure_eq_sum_dirac {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m) :
    let hJ := krylovMatrix_isHermitian H ψ₀ m
    spectralMeasure H hH ψ₀ =
      ∑ j : Fin m, ENNReal.ofReal (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2) •
        Measure.dirac (hJ.eigenvalues j) := by
  let hJ := krylovMatrix_isHermitian H ψ₀ m
  let ν : Measure ℝ :=
    ∑ j : Fin m, ENNReal.ofReal (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2) •
      Measure.dirac (hJ.eigenvalues j)
  have hsum_apply : ∀ (s : Finset (Fin m)) (t : Set ℝ),
      (∑ j ∈ s, ENNReal.ofReal (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2) •
        Measure.dirac (hJ.eigenvalues j)) t =
        ∑ j ∈ s, ENNReal.ofReal (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2) *
          Measure.dirac (hJ.eigenvalues j) t := fun s t ↦ by
    simp
  have _ : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (∑ j ∈ Finset.univ, ENNReal.ofReal (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2) •
      Measure.dirac (hJ.eigenvalues j)) Set.univ < ⊤
    rw [hsum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top
  dsimp only
  symm
  refine eq_spectralMeasure_of_moments H hH ψ₀ ν ?_ ?_
  · -- Support of `ν` lies in `spectrum ℝ H`.
    have hspec_J : ∀ j : Fin m, hJ.eigenvalues j ∈ spectrum ℝ H := by
      intro j
      have hj_mat : hJ.eigenvalues j ∈ spectrum ℝ (krylovMatrix H ψ₀ m) :=
        hJ.eigenvalues_mem_spectrum_real j
      have hJ_eq : (krylovCompression hH hψ hm.ge :
          EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) =
          Matrix.toEuclideanLin (krylovMatrix H ψ₀ m) := by
        ext v i
        change (krylovCompression hH hψ hm.ge v) i =
          (Matrix.toEuclideanLin (krylovMatrix H ψ₀ m) v) i
        rw [krylovCompression_apply_coord hH hψ hm.ge]
        rfl
      have hspec_eq : spectrum ℝ (krylovCompression hH hψ hm.ge) =
          spectrum ℝ (krylovMatrix H ψ₀ m) := by
        have hspecC : spectrum ℂ (krylovCompression hH hψ hm.ge) =
            spectrum ℂ (krylovMatrix H ψ₀ m) := by
          have h1 : spectrum ℂ (krylovCompression hH hψ hm.ge) =
              spectrum ℂ (krylovCompression hH hψ hm.ge :
                EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) := by
            ext z
            simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
            constructor <;> intro h hunit
            · exact h (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hunit)
            · exact h (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hunit)
          rw [h1, hJ_eq]
          exact Matrix.spectrum_toLpLin (𝕜 := ℂ) (A := krylovMatrix H ψ₀ m) 2
        ext r
        have hJ_iff : r ∈ spectrum ℝ (krylovCompression hH hψ hm.ge) ↔
            (r : ℂ) ∈ spectrum ℂ (krylovCompression hH hψ hm.ge) := by
          simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
        have hM_iff : r ∈ spectrum ℝ (krylovMatrix H ψ₀ m) ↔
            (r : ℂ) ∈ spectrum ℂ (krylovMatrix H ψ₀ m) := by
          simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
        rw [hJ_iff, hM_iff, hspecC]
      exact spectrum_real_krylovCompression_subset hH hψ hm (hspec_eq.symm ▸ hj_mat)
    have hcl : IsClosed (spectrum ℝ H) :=
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) H).isClosed
    change (∑ j ∈ Finset.univ, ENNReal.ofReal (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2) •
      Measure.dirac (hJ.eigenvalues j)) (spectrum ℝ H)ᶜ = 0
    rw [hsum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : hJ.eigenvalues j ∉ (spectrum ℝ H)ᶜ := fun h ↦ h (hspec_J j)
    rw [Measure.dirac_apply' _ hcl.measurableSet.compl, Set.indicator_of_notMem hnot, mul_zero]
  · -- Match all moments `∫ x^k ∂ν = M_k`.
    intro k
    have hint_ν : ∫ x : ℝ, (x : ℂ) ^ k ∂ν =
        ∑ j : Fin m, (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2 : ℂ) * (hJ.eigenvalues j : ℂ) ^ k := by
      simp only [ν]
      rw [integral_finsetSum_measure (fun j _ ↦
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]
      simp [Complex.real_smul]
    rw [hint_ν]
    -- Compute `moment H ψ₀ k = ⟪e₀, J^k e₀⟫ = ∑_j |⟪v_j, e₀⟫|² λ_j^k`.
    have hmom_J : moment H ψ₀ k =
        ⟪stdBasisVec m ⟨0, hm0⟩, (krylovCompression hH hψ hm.ge ^ k) (stdBasisVec m ⟨0,
          hm0⟩)⟫_ℂ := by
      rw [moment_eq_inner]
      have hpow := congrArg (fun T ↦ T (stdBasisVec m ⟨0, hm0⟩)) (intertwine_pow hH hψ hm k)
      simp only [ContinuousLinearMap.comp_apply, krylovIsometryCLM_zero hH hψ hm.ge hm0] at hpow
      have h0 : ψ₀ = krylovIsometryCLM hH hψ hm.ge (stdBasisVec m ⟨0, hm0⟩) :=
        (krylovIsometryCLM_zero hH hψ hm.ge hm0).symm
      rw [hpow]
      refine (congrArg (fun v ↦ ⟪v, _⟫_ℂ) h0).trans ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        krylovIsometryCLM_adjoint_comp_self, ContinuousLinearMap.id_apply]
    rw [hmom_J]
    -- Expand `e₀ = ∑_j ⟪v_j, e₀⟫ v_j` in the eigenvector orthonormal basis `hJ.eigenvectorBasis`.
    have hJ_eig : ∀ j : Fin m,
        krylovCompression hH hψ hm.ge (hJ.eigenvectorBasis j) =
          (hJ.eigenvalues j : ℂ) • hJ.eigenvectorBasis j := by
      intro j
      ext i
      rw [krylovCompression_apply_coord hH hψ hm.ge]
      have hmul := congrFun (hJ.mulVec_eigenvectorBasis j) i
      simpa [Complex.real_smul] using hmul
    have hJ_pow_eig : ∀ (n : ℕ) (j : Fin m),
        (krylovCompression hH hψ hm.ge ^ n) (hJ.eigenvectorBasis j) =
          ((hJ.eigenvalues j : ℂ) ^ n) • hJ.eigenvectorBasis j := by
      intro n j
      induction n with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hJ_eig j, smul_smul]
        ring_nf
    have he0_exp : stdBasisVec m ⟨0, hm0⟩ =
        ∑ j : Fin m, ⟪hJ.eigenvectorBasis j, stdBasisVec m ⟨0, hm0⟩⟫_ℂ • hJ.eigenvectorBasis j :=
      (hJ.eigenvectorBasis.sum_repr' (stdBasisVec m ⟨0, hm0⟩)).symm
    have hRHS : (krylovCompression hH hψ hm.ge ^ k) (stdBasisVec m ⟨0, hm0⟩) =
        ∑ j : Fin m, (⟪hJ.eigenvectorBasis j, stdBasisVec m ⟨0, hm0⟩⟫_ℂ *
          (hJ.eigenvalues j : ℂ) ^ k) • hJ.eigenvectorBasis j := by
      conv_lhs => rw [he0_exp]
      simp only [map_sum, map_smul, hJ_pow_eig, smul_smul]
    rw [hRHS, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]
    have hcoord : ⟪stdBasisVec m ⟨0, hm0⟩, hJ.eigenvectorBasis j⟫_ℂ =
        (hJ.eigenvectorBasis j) ⟨0, hm0⟩ :=
      inner_stdBasisVec_left m ⟨0, hm0⟩ (hJ.eigenvectorBasis j)
    have hcoord' : ⟪hJ.eigenvectorBasis j, stdBasisVec m ⟨0, hm0⟩⟫_ℂ =
        star ((hJ.eigenvectorBasis j) ⟨0, hm0⟩) := by
      rw [← hcoord, Complex.star_def, inner_conj_symm]
    rw [hcoord, hcoord']
    have hsq : star ((hJ.eigenvectorBasis j) ⟨0, hm0⟩) * (hJ.eigenvectorBasis j) ⟨0, hm0⟩ =
        (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2 : ℂ) := by
      simpa using Complex.conj_mul' ((hJ.eigenvectorBasis j) ⟨0, hm0⟩)
    linear_combination (hJ.eigenvalues j : ℂ) ^ k * hsq.symm

/-- Minimal interpolation degree of `f` on a finite node family `nodes : Fin m → ℝ`
(`main.tex:589`). -/
def minInterpDegree {m : ℕ} (nodes : Fin m → ℝ) (f : ℝ → ℂ) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧
    ∀ j : Fin m, p.eval (nodes j : ℂ) = f (nodes j) }

/-- Finite-Krylov exact interpolation theorem (`main.tex:589`):
when `krylovDim H ψ₀ = m` (`0 < m`):
1. `n_μ(f, 0)` equals the minimal interpolation degree of `f` on the `m` distinct eigenvalues
   of `J`,
2. `n_μ(f, 0) ≤ m - 1` unconditionally,
3. `n_μ(f, 0) = m - 1` iff `m = 1` or the top Favard coefficient `c_{m-1} ≠ 0` (generic `f`). -/
theorem finiteKrylov_interpolation {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m)
    (f : BoundedBorelFunction ℝ) :
    let hJ := krylovMatrix_isHermitian H ψ₀ m
    stateAwareDegree (spectralMeasure H hH ψ₀) f 0 = minInterpDegree hJ.eigenvalues f ∧
    stateAwareDegree (spectralMeasure H hH ψ₀) f 0 ≤ ((m - 1 : ℕ) : ℕ∞) ∧
    (stateAwareDegree (spectralMeasure H hH ψ₀) f 0 = ((m - 1 : ℕ) : ℕ∞) ↔
      m = 1 ∨ favardCoeff H hH ψ₀ f (m - 1) ≠ 0) := by
  let hJ := krylovMatrix_isHermitian H ψ₀ m
  have hμ := spectralMeasure_eq_sum_dirac hH hψ hm hm0
  have hw_pos : ∀ j : Fin m, 0 < ‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2 := by
    intro j
    have hv_ne : (⇑(hJ.eigenvectorBasis j) : Fin m → ℂ) ≠ 0 := by
      intro h0
      have hnorm := hJ.eigenvectorBasis.orthonormal.1 j
      have h0' : hJ.eigenvectorBasis j = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
      rw [h0', norm_zero] at hnorm
      exact zero_ne_one hnorm
    have h0ne := krylovMatrix_eigenvector_zero_ne_zero hm hm0 (μ := (hJ.eigenvalues j : ℂ)) hv_ne
      (by simpa [Complex.real_smul] using hJ.mulVec_eigenvectorBasis j)
    positivity
  -- Integral of `‖f - p‖²` against `μ` vanishes iff `p(λ_j) = f(λ_j)` for all `j : Fin m`.
  have hint_iff : ∀ p : ℂ[X],
      (∫ x : ℝ, ‖f x - p.eval (x : ℂ)‖ ^ 2 ∂(spectralMeasure H hH ψ₀)) ≤ (0 : ℝ) ^ 2 ↔
        ∀ j : Fin m, p.eval (hJ.eigenvalues j : ℂ) = f (hJ.eigenvalues j) := by
    intro p
    rw [hμ, zero_pow two_ne_zero]
    have hsum : ∫ x : ℝ, ‖f x - p.eval (x : ℂ)‖ ^ 2
        ∂(∑ j : Fin m, ENNReal.ofReal (‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2) •
          Measure.dirac (hJ.eigenvalues j)) =
        ∑ j : Fin m, ‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2 *
          ‖f (hJ.eigenvalues j) - p.eval (hJ.eigenvalues j : ℂ)‖ ^ 2 := by
      rw [integral_finsetSum_measure (fun j _ ↦
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rw [hsum]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ ‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2 *
          ‖f (hJ.eigenvalues j) - p.eval (hJ.eigenvalues j : ℂ)‖ ^ 2 :=
      fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    constructor
    · intro hle j
      have h0 : ∑ i : Fin m, ‖(hJ.eigenvectorBasis i) ⟨0, hm0⟩‖ ^ 2 *
          ‖f (hJ.eigenvalues i) - p.eval (hJ.eigenvalues i : ℂ)‖ ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg hnn)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j (Finset.mem_univ j)
      have hsq0 : ‖f (hJ.eigenvalues j) - p.eval (hJ.eigenvalues j : ℂ)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hj0).resolve_left (hw_pos j).ne'
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
    · intro hinterp
      have h0 : ∑ j : Fin m, ‖(hJ.eigenvectorBasis j) ⟨0, hm0⟩‖ ^ 2 *
          ‖f (hJ.eigenvalues j) - p.eval (hJ.eigenvalues j : ℂ)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hinterp j, sub_self, norm_zero, zero_pow two_ne_zero,
          mul_zero]
      exact h0.le
  have h1 : stateAwareDegree (spectralMeasure H hH ψ₀) f 0 = minInterpDegree hJ.eigenvalues f := by
    unfold stateAwareDegree minInterpDegree
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨n, rfl, p, hpdeg, h⟩
    · exact ⟨n, rfl, p, hpdeg, (hint_iff p).mp h⟩
    · exact ⟨n, rfl, p, hpdeg, (hint_iff p).mpr h⟩
  -- For `d = m - 1`, all tail coefficients `k > m - 1` (`k ≥ m`) vanish!
  have hdual := krylovFavardQueryDuality hH hψ f le_rfl
  have hKm0 : krylovVec H ψ₀ m = 0 := ((krylovDim_eq_nat_iff H ψ₀ m).mp hm).2
  have htail_zero : ∀ k : ℕ, m - 1 < k → favardCoeff H hH ψ₀ f k = 0 := fun k hk ↦
    favardCoeff_eq_zero_of_krylovVec_eq_zero H hH ψ₀ f
      (krylovVec_eq_zero_of_le H ψ₀ hKm0 (by omega))
  have hts_zero : ∑' k : { k : ℕ // m - 1 < k }, ‖favardCoeff H hH ψ₀ f k.1‖ ^ 2 = 0 := by
    have h0 : ∀ k : { k : ℕ // m - 1 < k }, ‖favardCoeff H hH ψ₀ f k.1‖ ^ 2 = 0 := fun k ↦ by
      rw [htail_zero k.1 k.2, norm_zero, zero_pow two_ne_zero]
    simp [h0]
  have h2 : stateAwareDegree (spectralMeasure H hH ψ₀) f 0 ≤ ((m - 1 : ℕ) : ℕ∞) := by
    rw [hdual.2.2.2]
    refine csInf_le (OrderBot.bddBelow _) ⟨m - 1, rfl, ?_⟩
    rw [hts_zero]; norm_num
  refine ⟨h1, h2, ?_⟩
  -- Equality `stateAwareDegree = m - 1` iff `m = 1 ∨ c_{m-1} ≠ 0`.
  constructor
  · intro heq
    cases m with
    | zero => omega
    | succ r =>
      cases r with
      | zero => exact Or.inl rfl
      | succ s =>
        right
        intro hc0
        have hle_s : stateAwareDegree (spectralMeasure H hH ψ₀) f 0 ≤ (s : ℕ∞) := by
          rw [hdual.2.2.2]
          refine csInf_le (OrderBot.bddBelow _) ⟨s, rfl, ?_⟩
          have hts : ∑' k : { k : ℕ // s < k }, ‖favardCoeff H hH ψ₀ f k.1‖ ^ 2 = 0 := by
            have h0 : ∀ k : { k : ℕ // s < k }, ‖favardCoeff H hH ψ₀ f k.1‖ ^ 2 = 0 := by
              rintro ⟨k, hk⟩
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
              · simp [show favardCoeff H hH ψ₀ f (s + 1) = 0 by simpa using hc0]
              · simp [htail_zero k (by omega)]
            simp [h0]
          rw [hts]; norm_num
        rw [heq] at hle_s
        have : s + 1 ≤ s := Nat.cast_le.mp hle_s
        omega
  · rintro (rfl | hc_ne)
    · exact le_antisymm h2 bot_le
    · apply le_antisymm h2
      rw [hdual.2.2.2]
      refine le_csInf ⟨((m - 1 : ℕ) : ℕ∞), m - 1, rfl, by rw [hts_zero]; norm_num⟩ ?_
      rintro _ ⟨n, rfl, htail⟩
      by_contra hlt
      push Not at hlt
      have hn_lt : n < m - 1 := Nat.cast_lt.mp hlt
      have hsumm : Summable (fun k : { k : ℕ // n < k } ↦ ‖favardCoeff H hH ψ₀ f k.1‖ ^ 2) :=
        (hasSum_norm_sq_favardCoeff hH hψ f).summable.comp_injective Subtype.val_injective
      have hpos : 0 < ∑' k : { k : ℕ // n < k }, ‖favardCoeff H hH ψ₀ f k.1‖ ^ 2 := by
        have hterm_le := hsumm.le_tsum ⟨m - 1, hn_lt⟩ (fun _ _ ↦ sq_nonneg _)
        have hterm_pos : 0 < ‖favardCoeff H hH ψ₀ f (m - 1)‖ ^ 2 := by positivity
        linarith
      linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

end FiniteKrylovInterpolation

end Papers.arxiv_2510_11786

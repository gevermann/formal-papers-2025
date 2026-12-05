module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.ApproxCompression
public import Papers.arxiv_2512_15467.SelfAdjointApprox

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Iterative Refinement and Finite-Dimensional Compressions of Self-Adjoint Operator Functions

Iterative Lipschitz refinement and exact continuous finite-dimensional isometric compressions for
self-adjoint operator families on `[0, 1]` from Vladimir Müller and Yuri Tomilov, *On regularity of
compressions and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».selfAdjoint_refinement_erratum_counterexample`: refutation on
  `ℓ²(ℕ, ℂ)` and `EuclideanSpace ℂ (Fin 2)` of the literal norm formula for `θ` in the unlabeled
  self-adjoint refinement proposition.
- `Papers.«arxiv-2512.15467».saP4TildeModulus`, `Papers.«arxiv-2512.15467».saP4LipBound`,
  `Papers.«arxiv-2512.15467».saP4CompModulus`,
  `Papers.«arxiv-2512.15467».selfAdjoint_approx_finiteDim_compression_refine_of_modulus`,
  `Papers.«arxiv-2512.15467».selfAdjoint_approx_finiteDim_compression_refine`: sharp repaired
  self-adjoint Lipschitz refinement proposition with explicit spectral margin `0 < ε < θ`.
- `Papers.«arxiv-2512.15467».saT5LipSeq`, `Papers.«arxiv-2512.15467».saT5CompModSeq`,
  `Papers.«arxiv-2512.15467».saT5Modulus`,
  `Papers.«arxiv-2512.15467».isModulusOfContinuity_saT5Modulus`,
  `Papers.«arxiv-2512.15467».selfAdjoint_finiteDim_approx_seq`,
  `Papers.«arxiv-2512.15467».selfAdjoint_finiteDim_continuous_compression_of_modulus`,
  `Papers.«arxiv-2512.15467».selfAdjoint_finiteDim_continuous_compression`: exact continuous
  finite-dimensional isometric compression for self-adjoint operator families.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 7 (`lines 1993–2021`): `selfAdjoint_refinement_erratum_counterexample`,
    `saP4TildeModulus`, `saP4LipBound`, `saP4CompModulus`,
    `selfAdjoint_approx_finiteDim_compression_refine_of_modulus`,
    `selfAdjoint_approx_finiteDim_compression_refine`.
  - Section 7 (`lines 1973–1976`, `2021–2022`, `2145–2146`): `saT5LipSeq`, `saT5CompModSeq`,
    `saT5Modulus`, `isModulusOfContinuity_saT5Modulus`, `selfAdjoint_finiteDim_approx_seq`,
    `selfAdjoint_finiteDim_continuous_compression_of_modulus`,
    `selfAdjoint_finiteDim_continuous_compression`.

## Formalization notes

- In `continuous_parameter22.tex` (`arXiv:2512.15467`, Section 7,
  `lines 1993–2021`), the unlabeled self-adjoint refinement proposition sets
  `θ = min_{t ∈ [0, 1]} min {‖b - D(t)‖, ‖D(t) - a‖}` under `[a, b] ⊆ Int_ℝ conv σ_e(A(t))` and
  `σ(D(t)) ⊆ [a, b]` without requiring `ε < θ` or an exterior margin `[a - θ, b + θ]` inside
  `Int_ℝ conv σ_e(A(t))`. Because operator norms measure the largest distance of `σ(D(t))` from
  `{a, b}` rather than the margin by which `Int_ℝ conv σ_e(A(t))` extends past `σ(D(t))`,
  `selfAdjoint_refinement_erratum_counterexample` exhibits a constant diagonal self-adjoint `A` on
  `ℓ²(ℕ, ℂ)` and `D = diag(-100, 1)` on `ℂ²` (`a = -100`, `b = 1`, `θ = 101`, `ε = 1 < θ`) for
  which no continuous `Ṽ` satisfies `‖Ṽ*(t) A(t) Ṽ(t) - D(t)‖ ≤ 1 / 2` and
  `‖Ṽ(t) - V(t)‖ ≤ √(2 ε / θ)`. Requiring `0 < ε < θ` with
  `[a - θ, b + θ] ⊆ Int_ℝ conv σ_e(A(t))` and `σ(D(t)) ⊆ [a, b]` matches Section 4 (`\label{P4}`)
  and yields `selfAdjoint_approx_finiteDim_compression_refine`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace Papers.arxiv_2512_15467

section SpectralPerturbationHelpers

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (by linarith [norm_add_le a b])

private lemma isSelfAdjoint_compression_clm {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (V : X →L[ℂ] H) : IsSelfAdjoint (A.compression V) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_compression, ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]

private lemma isSelfAdjoint_real_smul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (r : ℝ) {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) : IsSelfAdjoint ((r : ℂ) • T) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hT.star_eq]

private lemma nonneg_smul_one_sub_of_norm_le {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    {E : Z →L[ℂ] Z} (hE : IsSelfAdjoint E) {c : ℝ} (hc : ‖E‖ ≤ c) :
    0 ≤ c • (1 : Z →L[ℂ] Z) - E := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_real_smul c (.one (R := Z →L[ℂ] Z))).sub hE, fun x ↦ ?_⟩
  change 0 ≤ (⟪(c • (1 : Z →L[ℂ] Z) - E) x, x⟫_ℂ).re
  have hre : (⟪E x, x⟫_ℂ).re ≤ ‖E‖ * ‖x‖ ^ 2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (E x) x).trans
      ((mul_le_mul_of_nonneg_right (E.le_opNorm x) (norm_nonneg x)).trans_eq (by ring))))
  rw [sub_apply, inner_sub_left, smul_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, show c • x = (c : ℂ) • x from rfl, inner_smul_left,
    Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  nlinarith [sq_nonneg ‖x‖]

/-- Perturbing a self-adjoint operator `D` with `spectrum ℝ D ⊆ [a, b]` by a self-adjoint operator
`S` satisfying `‖S - D‖ ≤ c` keeps `spectrum ℝ S` inside `[a - c, b + c]`. -/
theorem spectrum_real_subset_Icc_of_norm_sub_le {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    {D S : Z →L[ℂ] Z} (hD : IsSelfAdjoint D) (hS : IsSelfAdjoint S)
    {a b c : ℝ} (hspec : spectrum ℝ D ⊆ Set.Icc a b) (hnorm : ‖S - D‖ ≤ c) :
    spectrum ℝ S ⊆ Set.Icc (a - c) (b + c) := by
  obtain ⟨hhi, hlo⟩ := (ContinuousLinearMap.spectrum_real_subset_Icc_iff_nonneg hD a b).mp hspec
  rw [ContinuousLinearMap.spectrum_real_subset_Icc_iff_nonneg hS (a - c) (b + c)]
  have h1 := nonneg_smul_one_sub_of_norm_le (hS.sub hD) hnorm
  have hnorm' : ‖D - S‖ ≤ c := by rw [norm_sub_rev]; exact hnorm
  have h2 := nonneg_smul_one_sub_of_norm_le (hD.sub hS) hnorm'
  exact ⟨by rw [show (b + c) • (1 : Z →L[ℂ] Z) - S = (b • 1 - D) + (c • 1 - (S - D)) by module]
            exact add_nonneg hhi h1,
    by rw [show S - (a - c) • (1 : Z →L[ℂ] Z) = (D - a • 1) + (c • 1 - (D - S)) by module]
       exact add_nonneg hlo h2⟩

/-- For a continuous self-adjoint family `A(t)`, finite-dimensional `F ≤ H`, closed
finite-codimension `L ≤ H`, and `η > 0`, produces a closed finite-codimension `M ≤ L ⊓ Fᗮ` with
uniform cross-pairing bound `η * ‖z‖ * ‖m‖` between `F` and `M`. -/
theorem exists_near_orthogonal_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    (F : Submodule ℂ H) [FiniteDimensional ℂ F]
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    {η : ℝ} (hη : 0 < η) :
    ∃ M : Submodule ℂ H, M ≤ L ⊓ Fᗮ ∧ IsClosed (M : Set H) ∧ FiniteDimensional ℂ (H ⧸ M) ∧
      (∀ t, ∀ z ∈ F, ∀ m ∈ M, ‖⟪m, A t z⟫_ℂ‖ ≤ η * ‖z‖ * ‖m‖) ∧
      (∀ t, ∀ z ∈ F, ∀ m ∈ M, ‖⟪z, A t m⟫_ℂ‖ ≤ η * ‖z‖ * ‖m‖) := by
  have : ProperSpace F := FiniteDimensional.proper_rclike ℂ F
  have : FiniteDimensional ℂ (H ⧸ Fᗮ) := finiteDimensional_quotient_orthogonal_subspace F
  have : FiniteDimensional ℂ (H ⧸ (L ⊓ Fᗮ)) := finiteDimensional_quotient_inf
  have hK : IsCompact ((fun p : Set.Icc (0 : ℝ) 1 × F ↦ A p.1 (p.2 : H)) ''
      (Set.univ ×ˢ Metric.closedBall (0 : F) 1)) :=
    (isCompact_univ.prod (isCompact_closedBall (0 : F) 1)).image
      ((A.continuous.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd))
  obtain ⟨M, hM_le, hM_cl, hM_codim, hM_ortho⟩ :=
    comp_near_orthogonal (M := L ⊓ Fᗮ) hK (hL.inter F.isClosed_orthogonal) hη
  have h1 : ∀ t, ∀ z ∈ F, ∀ m ∈ M, ‖⟪m, A t z⟫_ℂ‖ ≤ η * ‖z‖ * ‖m‖ := fun t z hz m hm ↦ by
    by_cases hzm : z = 0 ∨ m = 0
    · rcases hzm with rfl | rfl <;> simp
    · push Not at hzm
      have hz_pos := norm_pos_iff.mpr hzm.1; have hm_pos := norm_pos_iff.mpr hzm.2
      let z₁ : F := ⟨(‖z‖ : ℂ)⁻¹ • z, F.smul_mem _ hz⟩
      have hz₁_ball : z₁ ∈ Metric.closedBall (0 : F) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖(‖z‖ : ℂ)⁻¹ • z‖ ≤ 1; simp [norm_smul, inv_mul_cancel₀ hz_pos.ne']
      let f : H := (‖m‖ : ℂ)⁻¹ • m
      have hbd := hM_ortho f (M.smul_mem _ hm) (by simp [f, norm_smul, inv_mul_cancel₀ hm_pos.ne'])
        (A t (z₁ : H)) ⟨(t, z₁), ⟨trivial, hz₁_ball⟩, rfl⟩
      rw [norm_inner_symm] at hbd
      have hscale : ⟪m, A t z⟫_ℂ = ((‖m‖ * ‖z‖ : ℝ) : ℂ) * ⟪f, A t (z₁ : H)⟫_ℂ := by
        have hmz : m = (‖m‖ : ℂ) • f := by
          simp [f, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm_pos.ne')]
        have hzz : z = (‖z‖ : ℂ) • (z₁ : H) := by
          simp [z₁, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
        conv_lhs => rw [hmz, hzz]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hbd (mul_nonneg hm_pos.le hz_pos.le)]
  refine ⟨M, hM_le, hM_cl, hM_codim, h1, fun t z hz m hm ↦ ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_left, (hA t).adjoint_eq, norm_inner_symm]
  exact h1 t z hz m hm

end SpectralPerturbationHelpers

section ErratumCounterexample

private noncomputable def erratumDiagReal (n : ℕ) : ℝ :=
  if n % 3 = 0 then -101 else if n % 3 = 1 then 0 else 101 / 100

private noncomputable def erratumDiagSeq : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun n ↦ (erratumDiagReal n : ℂ), memℓp_infty ⟨101, by
    rintro _ ⟨n, rfl⟩; dsimp [erratumDiagReal]; split_ifs <;> norm_num⟩⟩

private noncomputable def erratumOpA : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) erratumDiagSeq

private def erratumProj2Seq : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun n ↦ if n % 3 = 2 then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp; split_ifs <;> norm_num⟩⟩

private noncomputable def erratumProj2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) erratumProj2Seq

private lemma isSelfAdjoint_erratumOpA : IsSelfAdjoint erratumOpA := by
  rw [erratumOpA, lp.isSelfAdjoint_diagonalCLM_iff]; intro n; simp [erratumDiagSeq]

private lemma orthonormal_lp_single_nat :
    Orthonormal ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
  rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_apply]; split_ifs with h
  · subst h; simp
  · simp

private lemma icc_subset_interior_convexHull_erratumOpA :
    Set.Icc (-100 : ℝ) 1 ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum erratumOpA)) := by
  have hmem (r : ℝ) (idx : ℕ → ℕ) (hinj : Function.Injective idx)
      (hv : ∀ k, erratumDiagReal (idx k) = r) :
      r ∈ ContinuousLinearMap.realEssentialSpectrum erratumOpA := by
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.mem_essentialSpectrum_iff_exists_orthonormal_tendsto
        isSelfAdjoint_erratumOpA]
    refine ⟨fun k ↦ lp.single 2 (idx k) (1 : ℂ), orthonormal_lp_single_nat.comp idx hinj, ?_⟩
    have h0 (k : ℕ) : erratumOpA (lp.single 2 (idx k) (1 : ℂ)) -
        (r : ℂ) • lp.single 2 (idx k) (1 : ℂ) = 0 := by
      rw [erratumOpA, lp.diagonalCLM_single, show erratumDiagSeq (idx k) = (r : ℂ) by
        change (erratumDiagReal (idx k) : ℂ) = (r : ℂ); rw [hv k], mul_one,
        ← lp.single_smul, smul_eq_mul, mul_one, sub_self]
    simp_rw [h0, norm_zero]; exact tendsto_const_nhds
  have hL := hmem (-101) (fun k ↦ 3 * k) (fun i j (h : 3 * i = 3 * j) ↦ by omega)
    (fun k ↦ by simp [erratumDiagReal])
  have hR := hmem (101 / 100) (fun k ↦ 3 * k + 2) (fun i j (h : 3 * i + 2 = 3 * j + 2) ↦ by omega)
    (fun k ↦ by
      have h0 : (3 * k + 2) % 3 = 2 := by omega
      simp [erratumDiagReal, h0])
  have hint : Set.Ioo (-101 : ℝ) (101 / 100) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum erratumOpA)) := by
    rw [← interior_Icc]; refine interior_mono ?_
    rw [← segment_eq_Icc (by norm_num : (-101 : ℝ) ≤ 101 / 100)]
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hL) (subset_convexHull ℝ _ hR)
  exact fun r hr ↦ hint ⟨by linarith [hr.1], by linarith [hr.2]⟩

private noncomputable def diagFin2 (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (d₀ : ℂ) • ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) +
    (d₁ : ℂ) • ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))

private lemma diagFin2_apply_zero (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (diagFin2 d₀ d₁ x).ofLp 0 = (d₀ : ℂ) * x.ofLp 0 := by simp [diagFin2]

private lemma diagFin2_apply_one (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (diagFin2 d₀ d₁ x).ofLp 1 = (d₁ : ℂ) * x.ofLp 1 := by simp [diagFin2]

private lemma norm_euclidean_single_one (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℂ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℂ))]

private lemma isSelfAdjoint_diagFin2 (d₀ d₁ : ℝ) : IsSelfAdjoint (diagFin2 d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  change ∀ x y, ⟪diagFin2 d₀ d₁ x, y⟫_ℂ = ⟪x, diagFin2 d₀ d₁ y⟫_ℂ; intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    diagFin2_apply_zero, diagFin2_apply_one, diagFin2_apply_zero, diagFin2_apply_one]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

private lemma nonneg_diagFin2 {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) : 0 ≤ diagFin2 d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_diagFin2 d₀ d₁, fun x ↦ ?_⟩
  change 0 ≤ (⟪diagFin2 d₀ d₁ x, x⟫_ℂ).re
  rw [PiLp.inner_apply, Fin.sum_univ_two, diagFin2_apply_zero, diagFin2_apply_one]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.add_re]
  have hre (d : ℝ) (z : ℂ) : (z * (d * conj z)).re = d * ‖z‖ ^ 2 := by
    rw [show z * ((d : ℂ) * conj z) = (d : ℂ) * (z * conj z) by ring, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre d₀ (x.ofLp 0), hre d₁ (x.ofLp 1)]; positivity

private lemma norm_diagFin2 (d₀ d₁ : ℝ) : ‖diagFin2 d₀ d₁‖ = max |d₀| |d₁| := by
  let M := max |d₀| |d₁|
  have hM : 0 ≤ M := (abs_nonneg d₀).trans (le_max_left _ _)
  refine le_antisymm ((diagFin2 d₀ d₁).opNorm_le_bound hM fun x ↦ ?_) (max_le ?_ ?_)
  · have hsq : ‖diagFin2 d₀ d₁ x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, diagFin2_apply_zero, diagFin2_apply_one]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hb0 : |d₀| ^ 2 ≤ M ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hM]; exact le_max_left _ _)
      have hb1 : |d₁| ^ 2 ≤ M ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hM]; exact le_max_right _ _)
      nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
    dsimp only [M] at hsq hM ⊢
    nlinarith [norm_nonneg (diagFin2 d₀ d₁ x), mul_nonneg hM (norm_nonneg x)]
  · have hle := (diagFin2 d₀ d₁).le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    rw [norm_euclidean_single_one 0, mul_one] at hle
    have hsq : ‖diagFin2 d₀ d₁ (EuclideanSpace.single 0 1)‖ ^ 2 = |d₀| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, diagFin2_apply_zero, diagFin2_apply_one]
      simp
    nlinarith [norm_nonneg (diagFin2 d₀ d₁ (EuclideanSpace.single 0 1)), abs_nonneg d₀]
  · have hle := (diagFin2 d₀ d₁).le_opNorm (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
    rw [norm_euclidean_single_one 1, mul_one] at hle
    have hsq : ‖diagFin2 d₀ d₁ (EuclideanSpace.single 1 1)‖ ^ 2 = |d₁| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, diagFin2_apply_zero, diagFin2_apply_one]
      simp
    nlinarith [norm_nonneg (diagFin2 d₀ d₁ (EuclideanSpace.single 1 1)), abs_nonneg d₁]

private lemma diagFin2_sub_smul_one (d₀ d₁ c : ℝ) :
    diagFin2 d₀ d₁ - c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      diagFin2 (d₀ - c) (d₁ - c) ∧
    c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - diagFin2 d₀ d₁ =
      diagFin2 (c - d₀) (c - d₁) := by
  constructor <;> (ext x i; fin_cases i <;> simp [diagFin2, Complex.real_smul, sub_mul])

private noncomputable def erratumVec0 : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((Real.sqrt (100 / 101) : ℝ) : ℂ) • lp.single 2 0 (1 : ℂ) +
    ((Real.sqrt (1 / 101) : ℝ) : ℂ) • lp.single 2 1 (1 : ℂ)

private noncomputable def erratumOpV0 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight erratumVec0 +
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight (lp.single 2 4 (1 : ℂ))

private lemma erratumOpV0_isometry_and_err :
    Isometry erratumOpV0 ∧ ‖erratumOpA.compression erratumOpV0 - diagFin2 (-100) 1‖ ≤ 1 := by
  let eH (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
  have he := orthonormal_lp_single_nat
  have hv₀_norm : ‖erratumVec0‖ ^ 2 = 1 := by
    have ho : ⟪((Real.sqrt (100 / 101) : ℝ) : ℂ) • eH 0,
        ((Real.sqrt (1 / 101) : ℝ) : ℂ) • eH 1⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, he.2 (by decide : 0 ≠ 1), mul_zero, mul_zero]
    change ‖((Real.sqrt (100 / 101) : ℝ) : ℂ) • eH 0 +
      ((Real.sqrt (1 / 101) : ℝ) : ℂ) • eH 1‖ ^ 2 = 1
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq, norm_smul,
      norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      he.1 0, he.1 1, mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; norm_num
  have hv₀₁ : ⟪erratumVec0, eH 4⟫_ℂ = 0 := by
    change ⟪((Real.sqrt (100 / 101) : ℝ) : ℂ) • eH 0 +
      ((Real.sqrt (1 / 101) : ℝ) : ℂ) • eH 1, eH 4⟫_ℂ = 0
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      he.2 (by decide : 0 ≠ 4), he.2 (by decide : 1 ≠ 4)]; simp
  have hiso : Isometry erratumOpV0 := by
    refine AddMonoidHomClass.isometry_of_norm erratumOpV0 fun x ↦ ?_
    have ho : ⟪(x.ofLp 0) • erratumVec0, (x.ofLp 1) • eH 4⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hv₀₁, mul_zero, mul_zero]
    have hsq : ‖erratumOpV0 x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖(x.ofLp 0) • erratumVec0 + (x.ofLp 1) • eH 4‖ ^ 2 = ‖x‖ ^ 2
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq, norm_smul,
        norm_smul, mul_pow, mul_pow, hv₀_norm, he.1 4, one_pow, mul_one, mul_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (erratumOpV0 x), norm_nonneg x]
  have hAv₀ : erratumOpA erratumVec0 = ((-101 * Real.sqrt (100 / 101) : ℝ) : ℂ) • eH 0 := by
    ext n; simp only [erratumOpA, erratumVec0, eH, lp.diagonalCLM_apply, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [erratumDiagSeq, erratumDiagReal]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [erratumDiagSeq, erratumDiagReal]
      · simp [Pi.single_eq_of_ne hn0, Pi.single_eq_of_ne hn1]
  have hAv₁ : erratumOpA (eH 4) = 0 := by
    ext n; simp only [erratumOpA, eH, lp.diagonalCLM_apply, lp.single_apply, lp.coeFn_zero,
      Pi.zero_apply]
    rcases eq_or_ne n 4 with rfl | hn4
    · simp [erratumDiagSeq, erratumDiagReal]
    · simp [Pi.single_eq_of_ne hn4]
  have hv0Av0 : ⟪erratumVec0, erratumOpA erratumVec0⟫_ℂ = -100 := by
    rw [hAv₀]
    change ⟪((Real.sqrt (100 / 101) : ℝ) : ℂ) • eH 0 + ((Real.sqrt (1 / 101) : ℝ) : ℂ) • eH 1,
      ((-101 * Real.sqrt (100 / 101) : ℝ) : ℂ) • eH 0⟫_ℂ = -100
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      he.2 (by decide : 1 ≠ 0), inner_self_eq_norm_sq_to_K, he.1 0]
    simp only [one_pow, RCLike.ofReal_one, mul_zero, add_zero, mul_one, Complex.conj_ofReal]
    have hsqR : Real.sqrt (100 / 101) * Real.sqrt (100 / 101) = 100 / 101 :=
      Real.mul_self_sqrt (by norm_num)
    have hsq : (Real.sqrt (100 / 101) : ℂ) * (Real.sqrt (100 / 101) : ℂ) = 100 / 101 := by
      simpa using congrArg (Complex.ofReal) hsqR
    push_cast; linear_combination -101 * hsq
  have hv1Av0 : ⟪eH 4, erratumOpA erratumVec0⟫_ℂ = 0 := by
    rw [hAv₀, inner_smul_right, he.2 (by decide : 4 ≠ 0), mul_zero]
  refine ⟨hiso, opNorm_le_of_unit_inner_le _ zero_le_one fun x y hx hy ↦ ?_⟩
  rw [sub_apply, inner_sub_right, ContinuousLinearMap.inner_compression_apply]
  have h1 : ⟪erratumOpV0 y, erratumOpA (erratumOpV0 x)⟫_ℂ =
      (-100 : ℂ) * conj (y.ofLp 0) * x.ofLp 0 := by
    change ⟪(y.ofLp 0) • erratumVec0 + (y.ofLp 1) • eH 4,
      erratumOpA ((x.ofLp 0) • erratumVec0 + (x.ofLp 1) • eH 4)⟫_ℂ = _
    rw [map_add, map_smul, map_smul, hAv₁, smul_zero, add_zero, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hv0Av0, hv1Av0]; ring
  have h2 : ⟪y, diagFin2 (-100) 1 x⟫_ℂ = (-100 : ℂ) * conj (y.ofLp 0) * x.ofLp 0 +
      conj (y.ofLp 1) * x.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, diagFin2_apply_zero, diagFin2_apply_one]; simp; ring
  rw [h1, h2, show (-100 : ℂ) * conj (y.ofLp 0) * x.ofLp 0 -
      ((-100 : ℂ) * conj (y.ofLp 0) * x.ofLp 0 + conj (y.ofLp 1) * x.ofLp 1) =
      -(conj (y.ofLp 1) * x.ofLp 1) by ring, norm_neg, norm_mul, RCLike.norm_conj]
  have hc1 (w : EuclideanSpace ℂ (Fin 2)) (hw : ‖w‖ = 1) : ‖w.ofLp 1‖ ≤ 1 := by
    have hsq := EuclideanSpace.norm_sq_eq w; rw [hw, one_pow, Fin.sum_univ_two] at hsq
    change 1 = ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 at hsq
    nlinarith [sq_nonneg ‖w.ofLp 0‖, norm_nonneg (w.ofLp 1)]
  nlinarith [hc1 x hx, hc1 y hy, norm_nonneg (x.ofLp 1), norm_nonneg (y.ofLp 1)]

private lemma erratum_no_refinement :
    ¬ ∃ V_tilde : C(Set.Icc (0 : ℝ) 1,
        EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ t, ‖erratumOpA.compression (V_tilde t) - diagFin2 (-100) 1‖ ≤ 1 / 2) ∧
      (∀ t, ‖V_tilde t - erratumOpV0‖ ≤ Real.sqrt (2 * 1 / 101)) := by
  rintro ⟨V_tilde, herr, hdist⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he₁_norm : ‖e₁‖ = 1 := norm_euclidean_single_one 1
  let u := V_tilde t₀ e₁; let v₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 4 (1 : ℂ)
  have hv_eq : erratumOpV0 e₁ = v₁ := by
    change (e₁.ofLp 0) • erratumVec0 + (e₁.ofLp 1) • v₁ = v₁; simp [e₁]
  have hu_dist : ‖u - v₁‖ ≤ Real.sqrt (2 * 1 / 101) := by
    calc ‖u - v₁‖ = ‖(V_tilde t₀ - erratumOpV0) e₁‖ := by rw [sub_apply, hv_eq]
      _ ≤ ‖V_tilde t₀ - erratumOpV0‖ * ‖e₁‖ := (V_tilde t₀ - erratumOpV0).le_opNorm e₁
      _ ≤ Real.sqrt (2 * 1 / 101) := by rw [he₁_norm, mul_one]; exact hdist t₀
  have hu_sq : ‖u - v₁‖ ^ 2 ≤ 2 / 101 := by
    have hsq := mul_self_le_mul_self (norm_nonneg _) hu_dist
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity), mul_one] at hsq
  have hP2_pos : (((101 / 100 : ℝ) : ℂ) • erratumProj2 - erratumOpA).IsPositive := by
    have heq : ((101 / 100 : ℝ) : ℂ) • erratumProj2 - erratumOpA =
        lp.diagonalCLM (p := 2) (((101 / 100 : ℝ) : ℂ) • erratumProj2Seq - erratumDiagSeq) := by
      ext x n
      simp only [sub_apply, smul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        erratumProj2, erratumOpA, lp.diagonalCLM_apply, smul_eq_mul]
      ring
    rw [heq, lp.isPositive_diagonalCLM_iff]; intro n
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.nonneg_iff]
    dsimp [erratumProj2Seq, erratumDiagSeq, erratumDiagReal]; split_ifs <;> norm_num
    omega
  have hP2_v1 : erratumProj2 v₁ = 0 := by
    dsimp [erratumProj2, v₁]; rw [lp.diagonalCLM_single, show erratumProj2Seq 4 = 0 by
      change (if 4 % 3 = 2 then (1 : ℂ) else 0) = 0; norm_num, zero_mul, lp.single_zero]
  have hP2_norm : ‖erratumProj2‖ ≤ 1 := by
    rw [erratumProj2, lp.norm_diagonalCLM]; refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    change ‖(if n % 3 = 2 then (1 : ℂ) else 0)‖ ≤ 1; split_ifs <;> norm_num
  have hP2_re : (⟪u, erratumProj2 u⟫_ℂ).re ≤ 2 / 101 := by
    have hnorm_P2u : ‖erratumProj2 u‖ ≤ ‖u - v₁‖ := by
      rw [show erratumProj2 u = erratumProj2 (u - v₁) by rw [map_sub, hP2_v1, sub_zero]]
      exact (erratumProj2.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hP2_norm (norm_nonneg _)).trans_eq (one_mul _))
    have hIdem : erratumProj2 (erratumProj2 u) = erratumProj2 u := by
      ext n; simp only [erratumProj2, lp.diagonalCLM_apply]
      change (if n % 3 = 2 then (1 : ℂ) else 0) *
        ((if n % 3 = 2 then (1 : ℂ) else 0) * u n) = (if n % 3 = 2 then (1 : ℂ) else 0) * u n
      split_ifs <;> ring
    have hSA : IsSelfAdjoint erratumProj2 := by
      rw [erratumProj2, lp.isSelfAdjoint_diagonalCLM_iff]; intro n
      dsimp [erratumProj2Seq]; split_ifs <;> simp
    have hinner_eq : ⟪u, erratumProj2 u⟫_ℂ = ((‖erratumProj2 u‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← hIdem]
      rw [← ContinuousLinearMap.adjoint_inner_left, hSA.adjoint_eq, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    rw [hinner_eq, Complex.ofReal_re]
    exact (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)])).trans hu_sq
  have hAu_re : (⟪u, erratumOpA u⟫_ℂ).re ≤ 2 / 100 := by
    have hpos := hP2_pos.re_inner_nonneg_right u
    change 0 ≤ (⟪u, (((101 / 100 : ℝ) : ℂ) • erratumProj2 - erratumOpA) u⟫_ℂ).re at hpos
    rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos; linarith
  have hinner_err : ‖⟪e₁, (erratumOpA.compression (V_tilde t₀) - diagFin2 (-100) 1) e₁⟫_ℂ‖ ≤
      1 / 2 := by
    have hle := (erratumOpA.compression (V_tilde t₀) - diagFin2 (-100) 1).le_opNorm e₁
    rw [he₁_norm, mul_one] at hle
    exact (norm_inner_le_norm _ _).trans (by rw [he₁_norm, one_mul]; exact hle.trans (herr t₀))
  have hDe1 : ⟪e₁, diagFin2 (-100) 1 e₁⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, diagFin2_apply_zero, diagFin2_apply_one]; simp [e₁]
  have hre_ge : 98 / 100 ≤
      ‖⟪e₁, (erratumOpA.compression (V_tilde t₀) - diagFin2 (-100) 1) e₁⟫_ℂ‖ := by
    rw [sub_apply, inner_sub_right, ContinuousLinearMap.inner_compression_apply, hDe1]
    exact (show (98 / 100 : ℝ) ≤ |(⟪u, erratumOpA u⟫_ℂ - 1).re| by
      rw [Complex.sub_re, Complex.one_re, abs_of_nonpos (by linarith)]; linarith).trans
      (Complex.abs_re_le_norm _)
  linarith

/-- Concrete infinite-dimensional counterexample on `ℓ²(ℕ, ℂ)` and `EuclideanSpace ℂ (Fin 2)` to
the literal parameter `θ = min_{t ∈ [0, 1]} min {‖b • 1 - D(t)‖, ‖D(t) - a • 1‖}` in the
self-adjoint iterative refinement proposition. -/
theorem selfAdjoint_refinement_erratum_counterexample :
    ∃ (A : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) (a b θ : ℝ)
      (D : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (ε l ε' : ℝ) (L : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (V : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)),
      (∀ t, IsSelfAdjoint (A t)) ∧ a < b ∧
      (∀ t, Set.Icc a b ⊆
        interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) ∧
      (∀ t, IsSelfAdjoint (D t)) ∧ (∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b) ∧ 0 < θ ∧
      (∀ t, min ‖b • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - D t‖
        ‖D t - a • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = θ) ∧
      sInf (Set.range fun t ↦
        min ‖b • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - D t‖
          ‖D t - a • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) = θ ∧
      0 < ε ∧ ε < θ ∧ 0 < l ∧ 0 < ε' ∧ IsClosed (L : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ L) ∧
      (∀ t, Isometry (V t)) ∧ FiniteDimensional ℂ (closedSpanOpRange V) ∧ closedSpanOpRange V ≤ L ∧
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1) l ∧
      (∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) ∧
      ¬ ∃ V_tilde : C(Set.Icc (0 : ℝ) 1,
          EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ t, ‖(A t).compression (V_tilde t) - D t‖ ≤ ε') ∧
        (∀ t, ‖V_tilde t - V t‖ ≤ Real.sqrt (2 * ε / θ)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2; let X := EuclideanSpace ℂ (Fin 2)
  let D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) := ContinuousMap.const _ (diagFin2 (-100) 1)
  let V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) := ContinuousMap.const _ erratumOpV0
  have hD_spec : spectrum ℝ (diagFin2 (-100) 1) ⊆ Set.Icc (-100 : ℝ) 1 := by
    rw [ContinuousLinearMap.spectrum_real_subset_Icc_iff_nonneg (isSelfAdjoint_diagFin2 _ _) _ _,
      (diagFin2_sub_smul_one (-100) 1 1).2, (diagFin2_sub_smul_one (-100) 1 (-100)).1]
    exact ⟨nonneg_diagFin2 (by norm_num) (by norm_num),
      nonneg_diagFin2 (by norm_num) (by norm_num)⟩
  have htheta (t : Set.Icc (0 : ℝ) 1) :
      min ‖(1 : ℝ) • (1 : X →L[ℂ] X) - D t‖ ‖D t - (-100 : ℝ) • (1 : X →L[ℂ] X)‖ = 101 := by
    dsimp [D]; rw [(diagFin2_sub_smul_one (-100) 1 1).2, (diagFin2_sub_smul_one (-100) 1 (-100)).1,
      norm_diagFin2, norm_diagFin2]; norm_num
  have hsInf : sInf (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
      min ‖(1 : ℝ) • (1 : X →L[ℂ] X) - D t‖ ‖D t - (-100 : ℝ) • (1 : X →L[ℂ] X)‖) = 101 := by
    rw [show (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
        min ‖(1 : ℝ) • (1 : X →L[ℂ] X) - D t‖ ‖D t - (-100 : ℝ) • (1 : X →L[ℂ] X)‖) = {101} by
      ext r; simp only [Set.mem_range, htheta, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨⟨0, le_rfl, zero_le_one⟩, hr.symm⟩⟩,
      csInf_singleton]
  have hZ_fin : FiniteDimensional ℂ (closedSpanOpRange V) := by
    let F : Submodule ℂ H := Submodule.span ℂ ({erratumVec0, lp.single 2 4 (1 : ℂ)} : Set H)
    have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (by simp)
    refine finiteDimensional_closedSpanOpRange_of_le V (F := F) ?_
    rw [closedSpanOpRange_le_iff V F.isClosed_of_finiteDimensional]; intro t x
    exact F.add_mem (F.smul_mem _ (Submodule.subset_span (by simp)))
      (F.smul_mem _ (Submodule.subset_span (by simp)))
  have hLip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1) 1 :=
    ⟨zero_le_one, fun s hs t ht ↦ by
      rw [Set.IccExtend_of_mem (zero_le_one' ℝ) V ht, Set.IccExtend_of_mem (zero_le_one' ℝ) V hs]
      dsimp [V]; rw [sub_self, norm_zero]; positivity⟩
  exact ⟨ContinuousMap.const _ erratumOpA, -100, 1, 101, D, 1, 1, 1 / 2, ⊤, V,
    fun _ ↦ isSelfAdjoint_erratumOpA, by norm_num,
    fun _ ↦ icc_subset_interior_convexHull_erratumOpA,
    fun _ ↦ isSelfAdjoint_diagFin2 _ _, fun _ ↦ hD_spec, by norm_num, htheta, hsInf,
    by norm_num, by norm_num, by norm_num, by norm_num,
    isClosed_univ, inferInstance, fun _ ↦ erratumOpV0_isometry_and_err.1, hZ_fin, le_top, hLip,
    fun _ ↦ erratumOpV0_isometry_and_err.2, erratum_no_refinement⟩

end ErratumCounterexample

section RepairedRefinement

/-- Auxiliary modulus of continuity of the rescaled target
`D̃(t) = (θ / ε) • D(t) + ((ε - θ) / ε) • (V*(t) A(t) V(t))`. -/
noncomputable def saP4TildeModulus (θ ε : ℝ) (δ_comp δ_D : ℝ → ℝ) (s : ℝ) : ℝ :=
  |θ / ε| * δ_D s + |(θ - ε) / ε| * δ_comp s

/-- Pointwise evaluation of `saP4TildeModulus`. -/
@[simp, grind =]
theorem saP4TildeModulus_apply (θ ε : ℝ) (δ_comp δ_D : ℝ → ℝ) (s : ℝ) :
    saP4TildeModulus θ ε δ_comp δ_D s = |θ / ε| * δ_D s + |(θ - ε) / ε| * δ_comp s := rfl

/-- `saP4TildeModulus` preserves moduli of continuity. -/
theorem isModulusOfContinuity_saP4TildeModulus (θ ε : ℝ) {δ_comp δ_D : ℝ → ℝ}
    (hcomp : IsModulusOfContinuity δ_comp) (hD : IsModulusOfContinuity δ_D) :
    IsModulusOfContinuity (saP4TildeModulus θ ε δ_comp δ_D) := by
  refine ⟨fun s hs ↦ add_nonneg (mul_nonneg (abs_nonneg _) (hD.nonneg hs))
      (mul_nonneg (abs_nonneg _) (hcomp.nonneg hs)),
    fun _ hs₁ _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left (hD.mono hs₁ h) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hcomp.mono hs₁ h) (abs_nonneg _)),
    by simp [hD.map_zero, hcomp.map_zero], ?_⟩
  change Filter.Tendsto (fun s ↦ |θ / ε| * δ_D s + |(θ - ε) / ε| * δ_comp s)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  simpa using (hD.tendsto_zero.const_mul |θ / ε|).add (hcomp.tendsto_zero.const_mul |(θ - ε) / ε|)

/-- Explicit Lipschitz bound for the refined self-adjoint compression `Ṽ`. -/
noncomputable def saP4LipBound (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) : ℝ :=
  max l 0 + saL2LipBound (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D)

/-- Unfolding lemma for `saP4LipBound`. -/
theorem saP4LipBound_def (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) :
    saP4LipBound θ ε ε' l δ_comp δ_A δ_D =
      max l 0 + saL2LipBound (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D) := rfl

/-- `saP4LipBound` is strictly positive for all real parameters. -/
theorem saP4LipBound_pos (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) :
    0 < saP4LipBound θ ε ε' l δ_comp δ_A δ_D :=
  add_pos_of_nonneg_of_pos (le_max_right l 0) (saL2LipBound_pos _ _ _)

/-- Explicit `‖A‖`-free modulus of continuity of `t ↦ (A t).compression (Ṽ t)`. -/
noncomputable def saP4CompModulus (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) (s : ℝ) : ℝ :=
  (max (ε' / 2) 0 * saP4LipBound θ ε ε' l δ_comp δ_A δ_D) * s +
    δ_A s + δ_comp s + saL2CompModulus (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D) s

/-- Pointwise evaluation of `saP4CompModulus`. -/
@[simp, grind =]
theorem saP4CompModulus_apply (θ ε ε' l : ℝ) (δ_comp δ_A δ_D : ℝ → ℝ) (s : ℝ) :
    saP4CompModulus θ ε ε' l δ_comp δ_A δ_D s =
      (max (ε' / 2) 0 * saP4LipBound θ ε ε' l δ_comp δ_A δ_D) * s +
        δ_A s + δ_comp s + saL2CompModulus (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D) s := rfl

/-- `saP4CompModulus` preserves moduli of continuity. -/
theorem isModulusOfContinuity_saP4CompModulus (θ ε ε' l : ℝ) {δ_comp δ_A δ_D : ℝ → ℝ}
    (hcomp : IsModulusOfContinuity δ_comp) (hA : IsModulusOfContinuity δ_A)
    (hD : IsModulusOfContinuity δ_D) :
    IsModulusOfContinuity (saP4CompModulus θ ε ε' l δ_comp δ_A δ_D) := by
  let C : ℝ := max (ε' / 2) 0 * saP4LipBound θ ε ε' l δ_comp δ_A δ_D
  have hC : 0 ≤ C := mul_nonneg (le_max_right _ _) (saP4LipBound_pos _ _ _ _ _ _ _).le
  have hL : IsModulusOfContinuity (fun s ↦ C * s) := isModulusOfContinuity_mul_left hC
  have hR := isModulusOfContinuity_saL2CompModulus (ε' / 2) hA
    (isModulusOfContinuity_saP4TildeModulus θ ε hcomp hD)
  refine ⟨fun s hs ↦ by
      simp only [saP4CompModulus_apply]
      linarith [hL.nonneg hs, hA.nonneg hs, hcomp.nonneg hs, hR.nonneg hs],
    fun s₁ hs₁ s₂ _ h ↦ by
      simp only [saP4CompModulus_apply]
      linarith [hL.mono hs₁ h, hA.mono hs₁ h, hcomp.mono hs₁ h, hR.mono hs₁ h],
    by simp [hA.map_zero, hcomp.map_zero, hR.map_zero], ?_⟩
  change Filter.Tendsto (fun s ↦ C * s + δ_A s + δ_comp s +
      saL2CompModulus (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D) s)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  simpa using ((hL.tendsto_zero.add hA.tendsto_zero).add hcomp.tendsto_zero).add hR.tendsto_zero

private lemma norm_sub_le_of_lipBound_Icc {E : Type*} [SeminormedAddCommGroup E]
    {V : C(Set.Icc (0 : ℝ) 1, E)} {l : ℝ}
    (hlip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1) l)
    (t s : Set.Icc (0 : ℝ) 1) : ‖V t - V s‖ ≤ max l 0 * dist t s := by
  have hb := hlip.2 s.1 s.2 t.1 t.2
  rw [Set.IccExtend_of_mem (zero_le_one' ℝ) V t.2,
    Set.IccExtend_of_mem (zero_le_one' ℝ) V s.2] at hb
  have hd : |t.1 - s.1| = dist t s := rfl; rw [hd] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left l 0) dist_nonneg)

private lemma unit_inner_le_opNorm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T : X →L[ℂ] X) {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖⟪y, T x⟫_ℂ‖ ≤ ‖T‖ := by
  have h := T.le_opNorm x; rw [hx, mul_one] at h
  exact (norm_inner_le_norm y (T x)).trans (by rw [hy, one_mul]; exact h)

private lemma ortho_linComb_isometry_and_dist {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {V R : X →L[ℂ] H} (hV : Isometry V) (hR : Isometry R)
    (horth : ∀ x, ⟪V x, R x⟫_ℂ = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Isometry (((Real.sqrt (1 - r) : ℝ) : ℂ) • V + ((Real.sqrt r : ℝ) : ℂ) • R) ∧
      ‖(((Real.sqrt (1 - r) : ℝ) : ℂ) • V + ((Real.sqrt r : ℝ) : ℂ) • R) - V‖ ≤
        Real.sqrt (2 * r) := by
  let c₁ := Real.sqrt (1 - r); let c₂ := Real.sqrt r
  have hc₁_sq : c₁ ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr1)
  have hc₂_sq : c₂ ^ 2 = r := Real.sq_sqrt hr0
  refine ⟨AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_,
    (((c₁ : ℂ) • V + (c₂ : ℂ) • R) - V).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_⟩
  · have ho : ⟪(c₁ : ℂ) • V x, (c₂ : ℂ) • R x⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, horth x, mul_zero, mul_zero]
    have hsq : ‖((c₁ : ℂ) • V + (c₂ : ℂ) • R) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [add_apply, smul_apply, smul_apply, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq, norm_smul,
        norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hV.norm_map_of_map_zero (map_zero _) x,
        hR.norm_map_of_map_zero (map_zero _) x, mul_pow, mul_pow, hc₁_sq, hc₂_sq]; ring
    nlinarith [norm_nonneg (((c₁ : ℂ) • V + (c₂ : ℂ) • R) x), norm_nonneg x]
  · have ho : ⟪((c₁ - 1 : ℝ) : ℂ) • V x, (c₂ : ℂ) • R x⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, horth x, mul_zero, mul_zero]
    have hrew : (((c₁ : ℂ) • V + (c₂ : ℂ) • R) - V) x =
        ((c₁ - 1 : ℝ) : ℂ) • V x + (c₂ : ℂ) • R x := by
      rw [sub_apply, add_apply, smul_apply, smul_apply]; push_cast; module
    have h1r_le : 1 - r ≤ c₁ := by
      have : (1 - r) ^ 2 ≤ c₁ ^ 2 := by rw [hc₁_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 - r)]
    have hcoef : (c₁ - 1) ^ 2 + c₂ ^ 2 ≤ 2 * r := by nlinarith [hc₁_sq, hc₂_sq]
    have hsq : ‖(((c₁ : ℂ) • V + (c₂ : ℂ) • R) - V) x‖ ^ 2 ≤ (Real.sqrt (2 * r) * ‖x‖) ^ 2 := by
      rw [hrew, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← sq, ← sq,
        norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, hV.norm_map_of_map_zero (map_zero _) x,
        hR.norm_map_of_map_zero (map_zero _) x, mul_pow, mul_pow, sq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (mul_nonneg zero_le_two hr0)]
      nlinarith [sq_nonneg ‖x‖]
    nlinarith [norm_nonneg ((((c₁ : ℂ) • V + (c₂ : ℂ) • R) - V) x),
      mul_nonneg (Real.sqrt_nonneg (2 * r)) (norm_nonneg x)]

private lemma compression_linComb_inner {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (B : H →L[ℂ] H) (V R : X →L[ℂ] H) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y : X) :
    ⟪y, B.compression (((Real.sqrt (1 - r) : ℝ) : ℂ) • V + ((Real.sqrt r : ℝ) : ℂ) • R) x⟫_ℂ =
      ((1 - r : ℝ) : ℂ) * ⟪y, B.compression V x⟫_ℂ + (r : ℂ) * ⟪y, B.compression R x⟫_ℂ +
        ((Real.sqrt (1 - r) * Real.sqrt r : ℝ) : ℂ) * ⟪V y, B (R x)⟫_ℂ +
        ((Real.sqrt (1 - r) * Real.sqrt r : ℝ) : ℂ) * ⟪R y, B (V x)⟫_ℂ := by
  let c₁ := Real.sqrt (1 - r); let c₂ := Real.sqrt r
  rw [ContinuousLinearMap.inner_compression_apply]
  simp only [add_apply, smul_apply, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ContinuousLinearMap.inner_compression_apply, mul_add]
  have h1 : (c₁ : ℂ) * ((c₁ : ℂ) * ⟪V y, B (V x)⟫_ℂ) = ((1 - r : ℝ) : ℂ) * ⟪V y, B (V x)⟫_ℂ := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hr1)]
  have h2 : (c₂ : ℂ) * ((c₂ : ℂ) * ⟪R y, B (R x)⟫_ℂ) = (r : ℂ) * ⟪R y, B (R x)⟫_ℂ := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hr0]
  rw [h1, h2]; push_cast; ring

private lemma saP4_cross_diff_le {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} {V R : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)}
    (hV_iso : ∀ t, Isometry (V t)) (hR_iso : ∀ t, Isometry (R t))
    {M : Submodule ℂ H} (hR_in_M : ∀ t x, R t x ∈ M)
    {η l lR : ℝ} (hη : 0 ≤ η) (hlR : 0 ≤ lR)
    (hM_ortho : ∀ t, ∀ z ∈ closedSpanOpRange V, ∀ m ∈ M, ‖⟪m, A t z⟫_ℂ‖ ≤ η * ‖z‖ * ‖m‖)
    (hV_lip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1) l)
    (hR_lip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) R) (Set.Icc 0 1) lR)
    {δ_A : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A)
    (t s : Set.Icc (0 : ℝ) 1) {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪R t y, A t (V t x)⟫_ℂ - ⟪R s y, A s (V s x)⟫_ℂ‖ ≤
      η * (max l 0 + lR) * dist t s + δ_A (dist t s) := by
  have heq : ⟪R t y, A t (V t x)⟫_ℂ - ⟪R s y, A s (V s x)⟫_ℂ =
      ⟪(R t - R s) y, A t (V t x)⟫_ℂ + ⟪R s y, (A t - A s) (V t x)⟫_ℂ +
        ⟪R s y, A s ((V t - V s) x)⟫_ℂ := by
    simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]; ring
  rw [heq]
  have hVx : ‖V t x‖ = 1 := by rw [(hV_iso t).norm_map_of_map_zero (map_zero _), hx]
  have hRy : ‖R s y‖ = 1 := by rw [(hR_iso s).norm_map_of_map_zero (map_zero _), hy]
  have hp1 : ‖⟪(R t - R s) y, A t (V t x)⟫_ℂ‖ ≤ η * lR * dist t s := by
    have h1 := hM_ortho t (V t x) (apply_mem_closedSpanOpRange V t x) ((R t - R s) y)
      (M.sub_mem (hR_in_M t y) (hR_in_M s y))
    rw [hVx, mul_one] at h1
    have hb := norm_sub_le_of_lipBound_Icc hR_lip t s; rw [max_eq_left hlR] at hb
    have h2 : ‖(R t - R s) y‖ ≤ lR * dist t s :=
      ((R t - R s).le_opNorm y).trans (by rw [hy, mul_one]; exact hb)
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hη)
  have hp2 : ‖⟪R s y, (A t - A s) (V t x)⟫_ℂ‖ ≤ δ_A (dist t s) := by
    have hb := (A t - A s).le_opNorm (V t x); rw [hVx, mul_one, ← dist_eq_norm] at hb
    exact (norm_inner_le_norm _ _).trans (by rw [hRy, one_mul]; exact hb.trans (hδA.dist_le t s))
  have hp3 : ‖⟪R s y, A s ((V t - V s) x)⟫_ℂ‖ ≤ η * max l 0 * dist t s := by
    have h1 := hM_ortho s ((V t - V s) x)
      ((closedSpanOpRange V).sub_mem (apply_mem_closedSpanOpRange V t x)
        (apply_mem_closedSpanOpRange V s x)) (R s y) (hR_in_M s y)
    rw [hRy, mul_one] at h1
    have h2 : ‖(V t - V s) x‖ ≤ max l 0 * dist t s :=
      ((V t - V s).le_opNorm x).trans
        (by rw [hx, mul_one]; exact norm_sub_le_of_lipBound_Icc hV_lip t s)
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hη)
  linarith [norm_add3_le ⟪(R t - R s) y, A t (V t x)⟫_ℂ ⟪R s y, (A t - A s) (V t x)⟫_ℂ
    ⟪R s y, A s ((V t - V s) x)⟫_ℂ]

/-- Modulus-tracked self-adjoint iterative refinement proposition with `‖A‖`-free compression
modulus `saP4CompModulus`. -/
theorem selfAdjoint_approx_finiteDim_compression_refine_of_modulus
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    {ε l ε' : ℝ} (hε : 0 < ε) (hεθ : ε < θ) (hε' : 0 < ε')
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    (V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)) (hV_iso : ∀ t, Isometry (V t))
    (hZ_fin : FiniteDimensional ℂ (closedSpanOpRange V)) (hZ_le : closedSpanOpRange V ≤ L)
    (hV_lip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1) l)
    (hV_err : ∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε)
    {δ_comp δ_A δ_D : ℝ → ℝ}
    (hδ_comp : HasModulusOfContinuity (fun t ↦ (A t).compression (V t)) δ_comp)
    (hδA : HasModulusOfContinuity A δ_A) (hδD : HasModulusOfContinuity D δ_D) :
    ∃ V_tilde : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V_tilde t)) ∧ FiniteDimensional ℂ (closedSpanOpRange V_tilde) ∧
      closedSpanOpRange V_tilde ≤ L ∧ (∀ t, ‖(A t).compression (V_tilde t) - D t‖ ≤ ε') ∧
      (∀ t, ‖V_tilde t - V t‖ ≤ Real.sqrt (2 * ε / θ)) ∧
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V_tilde) (Set.Icc 0 1)
        (saP4LipBound θ ε ε' l δ_comp δ_A δ_D) ∧
      HasModulusOfContinuity (fun t ↦ (A t).compression (V_tilde t))
        (saP4CompModulus θ ε ε' l δ_comp δ_A δ_D) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  obtain ⟨M, hM_le, hM_cl, hM_codim, hM_ortho1, hM_ortho2⟩ :=
    exists_near_orthogonal_selfAdjoint hA (closedSpanOpRange V) L hL (half_pos hε')
  let r : ℝ := ε / θ
  have hr_pos : 0 < r := div_pos hε hθ; have hr_lt : r < 1 := (div_lt_one hθ).mpr hεθ
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  let compC : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) :=
    ⟨fun t ↦ (A t).compression (V t), hδ_comp.continuous⟩
  let D_tilde : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) :=
    ((θ / ε : ℝ) : ℂ) • D + (((ε - θ) / ε : ℝ) : ℂ) • compC
  have hD_tilde_sa (t) : IsSelfAdjoint (D_tilde t) :=
    (isSelfAdjoint_real_smul (θ / ε) (hD_sa t)).add
      (isSelfAdjoint_real_smul ((ε - θ) / ε) (isSelfAdjoint_compression_clm (hA t) (V t)))
  have hD_tilde_spec (t) :
      spectrum ℝ (D_tilde t) ⊆ Set.Icc (a - (1 - r) * θ) (b + (1 - r) * θ) := by
    refine spectrum_real_subset_Icc_of_norm_sub_le (hD_sa t) (hD_tilde_sa t) (hD_spec t) ?_
    have hdiff : D_tilde t - D t = (((θ - ε) / ε : ℝ) : ℂ) • (D t - (A t).compression (V t)) := by
      change ((θ / ε : ℝ) : ℂ) • D t + (((ε - θ) / ε : ℝ) : ℂ) • (A t).compression (V t) - D t = _
      have hc1 : θ / ε - 1 = (θ - ε) / ε := by field_simp [hε.ne']
      rw [show (ε - θ) / ε = -((θ - ε) / ε) by ring, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg,
        show ((θ / ε : ℝ) : ℂ) • D t - (((θ - ε) / ε : ℝ) : ℂ) • (A t).compression (V t) - D t =
          ((θ / ε - 1 : ℝ) : ℂ) • D t - (((θ - ε) / ε : ℝ) : ℂ) • (A t).compression (V t) by
          push_cast; module, hc1, smul_sub]
    rw [hdiff, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hεθ.le) hε.le), norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (hV_err t)
      (div_nonneg (sub_nonneg.mpr hεθ.le) hε.le)).trans_eq (by dsimp [r]; field_simp [hε.ne'])
  have hδ_D_tilde : HasModulusOfContinuity D_tilde (saP4TildeModulus θ ε δ_comp δ_D) := by
    refine ⟨isModulusOfContinuity_saP4TildeModulus θ ε hδ_comp.1 hδD.1, fun t s ↦ ?_⟩
    rw [dist_eq_norm, saP4TildeModulus_apply]
    have hsub : D_tilde t - D_tilde s = ((θ / ε : ℝ) : ℂ) • (D t - D s) +
        (((ε - θ) / ε : ℝ) : ℂ) • (compC t - compC s) := by dsimp [D_tilde]; module
    rw [hsub]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hδD.dist_le t s) (abs_nonneg _)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        show |(ε - θ) / ε| = |(θ - ε) / ε| by rw [← abs_neg]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left (by simpa [compC, dist_eq_norm] using hδ_comp.dist_le t s)
        (abs_nonneg _)
  obtain ⟨R, hR_iso, hZR_fin, hZR_le, hR_err, hR_lip, hR_comp⟩ :=
    selfAdjoint_approx_finiteDim_compression_lip_of_modulus hA (by nlinarith)
      (fun t x hx ↦ hIcc t ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩) D_tilde hD_tilde_sa
      hD_tilde_spec hδA hδ_D_tilde M hM_cl (half_pos hε')
  let c₁ : ℝ := Real.sqrt (1 - r); let c₂ : ℝ := Real.sqrt r
  let V_tilde : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) := (c₁ : ℂ) • V + (c₂ : ℂ) • R
  have hc₁_le : c₁ ≤ 1 := by
    have : c₁ ^ 2 ≤ 1 ^ 2 := by rw [Real.sq_sqrt h1r_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg (1 - r)]
  have hc₂_le : c₂ ≤ 1 := by
    have : c₂ ^ 2 ≤ 1 ^ 2 := by rw [Real.sq_sqrt hr_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg r]
  have h2c₁c₂ : 2 * (c₁ * c₂) ≤ 1 := by
    nlinarith [sq_nonneg (c₁ - c₂), Real.sq_sqrt h1r_pos.le, Real.sq_sqrt hr_pos.le]
  have hR_in_M (t) (x) : R t x ∈ M := hZR_le (apply_mem_closedSpanOpRange R t x)
  have hiso_dist (t) : Isometry (V_tilde t) ∧ ‖V_tilde t - V t‖ ≤ Real.sqrt (2 * ε / θ) := by
    simpa [V_tilde, c₁, c₂, show 2 * r = 2 * ε / θ by dsimp [r]; ring] using
      ortho_linComb_isometry_and_dist (hV_iso t) (hR_iso t)
        (fun x ↦ (hM_le (hR_in_M t x)).2 (V t x) (apply_mem_closedSpanOpRange V t x))
        hr_pos.le hr_lt.le
  have hZ_tilde_fin : FiniteDimensional ℂ (closedSpanOpRange V_tilde) := by
    let F_all : Submodule ℂ H := closedSpanOpRange V ⊔ closedSpanOpRange R
    have : FiniteDimensional ℂ F_all := Submodule.finiteDimensional_sup _ _
    refine finiteDimensional_closedSpanOpRange_of_le V_tilde (F := F_all) ?_
    rw [closedSpanOpRange_le_iff V_tilde F_all.isClosed_of_finiteDimensional]; intro t x
    exact F_all.add_mem
      (F_all.smul_mem _ (Submodule.mem_sup_left (apply_mem_closedSpanOpRange V t x)))
      (F_all.smul_mem _ (Submodule.mem_sup_right (apply_mem_closedSpanOpRange R t x)))
  have hZ_tilde_le : closedSpanOpRange V_tilde ≤ L := by
    rw [closedSpanOpRange_le_iff V_tilde hL]; intro t x
    exact L.add_mem (L.smul_mem _ (hZ_le (apply_mem_closedSpanOpRange V t x)))
      (L.smul_mem _ (hM_le (hR_in_M t x)).1)
  have hV_tilde_err (t) : ‖(A t).compression (V_tilde t) - D t‖ ≤ ε' := by
    refine opNorm_le_of_unit_inner_le _ hε'.le fun x y hx hy ↦ ?_
    rw [sub_apply, inner_sub_right]
    change ‖⟪y, (A t).compression ((c₁ : ℂ) • V t + (c₂ : ℂ) • R t) x⟫_ℂ - ⟪y, D t x⟫_ℂ‖ ≤ ε'
    rw [compression_linComb_inner (A t) (V t) (R t) hr_pos.le hr_lt.le x y]
    have hcomb : ((1 - r : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ +
        (r : ℂ) * ⟪y, D_tilde t x⟫_ℂ = ⟪y, D t x⟫_ℂ := by
      change ((1 - r : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ + (r : ℂ) * ⟪y,
        (((θ / ε : ℝ) : ℂ) • D t + (((ε - θ) / ε : ℝ) : ℂ) • (A t).compression (V t)) x⟫_ℂ = _
      simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
      have hr1 : r * (θ / ε) = 1 := by dsimp [r]; field_simp [hε.ne', hθ.ne']
      have hr2 : (1 - r) + r * ((ε - θ) / ε) = 0 := by dsimp [r]; field_simp [hε.ne', hθ.ne']; ring
      calc ((1 - r : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ +
            (r : ℂ) * (((θ / ε : ℝ) : ℂ) * ⟪y, D t x⟫_ℂ +
              (((ε - θ) / ε : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ)
          = ((r * (θ / ε) : ℝ) : ℂ) * ⟪y, D t x⟫_ℂ +
              (((1 - r) + r * ((ε - θ) / ε) : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ := by
              push_cast; ring
        _ = ⟪y, D t x⟫_ℂ := by rw [hr1, hr2]; simp
    have herr_id : ((1 - r : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ +
        (r : ℂ) * ⟪y, (A t).compression (R t) x⟫_ℂ +
        ((c₁ * c₂ : ℝ) : ℂ) * ⟪V t y, A t (R t x)⟫_ℂ +
        ((c₁ * c₂ : ℝ) : ℂ) * ⟪R t y, A t (V t x)⟫_ℂ - ⟪y, D t x⟫_ℂ =
      (r : ℂ) * ⟪y, ((A t).compression (R t) - D_tilde t) x⟫_ℂ +
        ((c₁ * c₂ : ℝ) : ℂ) * ⟪V t y, A t (R t x)⟫_ℂ +
        ((c₁ * c₂ : ℝ) : ℂ) * ⟪R t y, A t (V t x)⟫_ℂ := by
      rw [← hcomb, sub_apply, inner_sub_right]; ring
    rw [herr_id]
    have hb1 : ‖(r : ℂ) * ⟪y, ((A t).compression (R t) - D_tilde t) x⟫_ℂ‖ ≤ r * (ε' / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact mul_le_mul_of_nonneg_left
        ((unit_inner_le_opNorm _ hx hy).trans (hR_err t)) hr_pos.le
    have hVx : ‖V t x‖ = 1 := by rw [(hV_iso t).norm_map_of_map_zero (map_zero _), hx]
    have hVy : ‖V t y‖ = 1 := by rw [(hV_iso t).norm_map_of_map_zero (map_zero _), hy]
    have hRx : ‖R t x‖ = 1 := by rw [(hR_iso t).norm_map_of_map_zero (map_zero _), hx]
    have hRy : ‖R t y‖ = 1 := by rw [(hR_iso t).norm_map_of_map_zero (map_zero _), hy]
    have hb2 : ‖((c₁ * c₂ : ℝ) : ℂ) * ⟪V t y, A t (R t x)⟫_ℂ‖ ≤ (c₁ * c₂) * (ε' / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h := hM_ortho2 t (V t y) (apply_mem_closedSpanOpRange V t y) (R t x) (hR_in_M t x)
      rw [hVy, hRx, mul_one, mul_one] at h; exact mul_le_mul_of_nonneg_left h (by positivity)
    have hb3 : ‖((c₁ * c₂ : ℝ) : ℂ) * ⟪R t y, A t (V t x)⟫_ℂ‖ ≤ (c₁ * c₂) * (ε' / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h := hM_ortho1 t (V t x) (apply_mem_closedSpanOpRange V t x) (R t y) (hR_in_M t y)
      rw [hVx, hRy, mul_one, mul_one] at h; exact mul_le_mul_of_nonneg_left h (by positivity)
    have htri := norm_add3_le ((r : ℂ) * ⟪y, ((A t).compression (R t) - D_tilde t) x⟫_ℂ)
      (((c₁ * c₂ : ℝ) : ℂ) * ⟪V t y, A t (R t x)⟫_ℂ)
      (((c₁ * c₂ : ℝ) : ℂ) * ⟪R t y, A t (V t x)⟫_ℂ)
    have hsum_le : r + 2 * (c₁ * c₂) ≤ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hsum_le (half_pos hε').le]
  have hV_tilde_lip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V_tilde) (Set.Icc 0 1)
      (saP4LipBound θ ε ε' l δ_comp δ_A δ_D) := by
    refine ⟨(saP4LipBound_pos θ ε ε' l δ_comp δ_A δ_D).le, fun s hs t ht ↦ ?_⟩
    rw [Set.IccExtend_of_mem (zero_le_one' ℝ) V_tilde ht,
      Set.IccExtend_of_mem (zero_le_one' ℝ) V_tilde hs]
    let ts : Set.Icc (0 : ℝ) 1 := ⟨t, ht⟩; let ss : Set.Icc (0 : ℝ) 1 := ⟨s, hs⟩
    have hsub : V_tilde ts - V_tilde ss = (c₁ : ℂ) • (V ts - V ss) + (c₂ : ℂ) • (R ts - R ss) := by
      dsimp [V_tilde]; module
    have hbV : c₁ * ‖V ts - V ss‖ ≤ max l 0 * |t - s| := by
      have h := norm_sub_le_of_lipBound_Icc hV_lip ts ss
      have hd : dist ts ss = |t - s| := rfl; rw [hd] at h
      nlinarith [norm_nonneg (V ts - V ss), Real.sqrt_nonneg (1 - r),
        mul_nonneg (le_max_right l 0) (abs_nonneg (t - s))]
    have hbR : c₂ * ‖R ts - R ss‖ ≤
        saL2LipBound (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D) * |t - s| := by
      have h := norm_sub_le_of_lipBound_Icc hR_lip ts ss
      rw [max_eq_left (saL2LipBound_pos _ _ _).le] at h
      have hd : dist ts ss = |t - s| := rfl; rw [hd] at h
      nlinarith [norm_nonneg (R ts - R ss), Real.sqrt_nonneg r,
        mul_nonneg (saL2LipBound_pos (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D)).le
          (abs_nonneg (t - s))]
    rw [hsub]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      saP4LipBound_def]
    dsimp only [c₁, c₂] at hbV hbR; linarith
  have hcomp_mod : HasModulusOfContinuity (fun t ↦ (A t).compression (V_tilde t))
      (saP4CompModulus θ ε ε' l δ_comp δ_A δ_D) := by
    have hmod_ok := isModulusOfContinuity_saP4CompModulus θ ε ε' l hδ_comp.1 hδA.1 hδD.1
    refine ⟨hmod_ok, fun t s ↦ ?_⟩
    rw [dist_eq_norm]
    refine opNorm_le_of_unit_inner_le _ (hmod_ok.nonneg dist_nonneg) fun x y hx hy ↦ ?_
    rw [sub_apply, inner_sub_right]
    change ‖⟪y, (A t).compression ((c₁ : ℂ) • V t + (c₂ : ℂ) • R t) x⟫_ℂ -
      ⟪y, (A s).compression ((c₁ : ℂ) • V s + (c₂ : ℂ) • R s) x⟫_ℂ‖ ≤ _
    rw [compression_linComb_inner (A t) (V t) (R t) hr_pos.le hr_lt.le x y,
      compression_linComb_inner (A s) (V s) (R s) hr_pos.le hr_lt.le x y]
    let d1 := ((1 - r : ℝ) : ℂ) * ⟪y, ((A t).compression (V t) - (A s).compression (V s)) x⟫_ℂ
    let d2 := (r : ℂ) * ⟪y, ((A t).compression (R t) - (A s).compression (R s)) x⟫_ℂ
    let d3 := ((c₁ * c₂ : ℝ) : ℂ) * ((⟪V t y, A t (R t x)⟫_ℂ - ⟪V s y, A s (R s x)⟫_ℂ) +
      (⟪R t y, A t (V t x)⟫_ℂ - ⟪R s y, A s (V s x)⟫_ℂ))
    have hsplit : (((1 - r : ℝ) : ℂ) * ⟪y, (A t).compression (V t) x⟫_ℂ +
          (r : ℂ) * ⟪y, (A t).compression (R t) x⟫_ℂ +
          ((c₁ * c₂ : ℝ) : ℂ) * ⟪V t y, A t (R t x)⟫_ℂ +
          ((c₁ * c₂ : ℝ) : ℂ) * ⟪R t y, A t (V t x)⟫_ℂ) -
        (((1 - r : ℝ) : ℂ) * ⟪y, (A s).compression (V s) x⟫_ℂ +
          (r : ℂ) * ⟪y, (A s).compression (R s) x⟫_ℂ +
          ((c₁ * c₂ : ℝ) : ℂ) * ⟪V s y, A s (R s x)⟫_ℂ +
          ((c₁ * c₂ : ℝ) : ℂ) * ⟪R s y, A s (V s x)⟫_ℂ) = d1 + d2 + d3 := by
      dsimp only [d1, d2, d3, c₁, c₂]; simp only [sub_apply, inner_sub_right]; ring
    rw [hsplit]
    have hb1 : ‖d1‖ ≤ δ_comp (dist t s) := by
      dsimp only [d1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le]
      have h1 : ‖⟪y, ((A t).compression (V t) - (A s).compression (V s)) x⟫_ℂ‖ ≤
          δ_comp (dist t s) :=
        (unit_inner_le_opNorm ((A t).compression (V t) - (A s).compression (V s))
          hx hy).trans (by rw [← dist_eq_norm]; exact hδ_comp.dist_le t s)
      nlinarith [hδ_comp.1.nonneg (dist_nonneg (x := t) (y := s))]
    have hb2 : ‖d2‖ ≤
        saL2CompModulus (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D) (dist t s) := by
      dsimp only [d2]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have h1 : ‖⟪y, ((A t).compression (R t) - (A s).compression (R s)) x⟫_ℂ‖ ≤
          saL2CompModulus (ε' / 2) δ_A (saP4TildeModulus θ ε δ_comp δ_D) (dist t s) :=
        (unit_inner_le_opNorm ((A t).compression (R t) - (A s).compression (R s))
          hx hy).trans (by rw [← dist_eq_norm]; exact hR_comp.dist_le t s)
      nlinarith [hR_comp.1.nonneg (dist_nonneg (x := t) (y := s))]
    have hcr (u₁ u₂ : X) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
        ‖⟪R t u₂, A t (V t u₁)⟫_ℂ - ⟪R s u₂, A s (V s u₁)⟫_ℂ‖ ≤
          (ε' / 2) * saP4LipBound θ ε ε' l δ_comp δ_A δ_D * dist t s + δ_A (dist t s) := by
      rw [saP4LipBound_def]
      exact saP4_cross_diff_le hV_iso hR_iso hR_in_M (half_pos hε').le
        (saL2LipBound_pos _ _ _).le hM_ortho1 hV_lip hR_lip hδA t s hu₁ hu₂
    have hb3 : ‖d3‖ ≤
        (ε' / 2) * saP4LipBound θ ε ε' l δ_comp δ_A δ_D * dist t s + δ_A (dist t s) := by
      dsimp only [d3]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hc1' : ‖⟪V t y, A t (R t x)⟫_ℂ - ⟪V s y, A s (R s x)⟫_ℂ‖ ≤
          (ε' / 2) * saP4LipBound θ ε ε' l δ_comp δ_A δ_D * dist t s + δ_A (dist t s) := by
        have ha (u : Set.Icc (0 : ℝ) 1) : ⟪V u y, A u (R u x)⟫_ℂ = conj ⟪R u x, A u (V u y)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left (A u), (hA u).adjoint_eq, inner_conj_symm]
        rw [ha t, ha s, ← map_sub, RCLike.norm_conj]; exact hcr y x hy hx
      have hsum := (norm_add_le _ _).trans (add_le_add hc1' (hcr x y hx hy))
      have hB_nn : 0 ≤ (ε' / 2) * saP4LipBound θ ε ε' l δ_comp δ_A δ_D * dist t s +
          δ_A (dist t s) :=
        add_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (saP4LipBound_pos _ _ _ _ _ _ _).le) dist_nonneg) (hδA.1.nonneg dist_nonneg)
      nlinarith [mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (Real.sqrt_nonneg (1 - r)) (Real.sqrt_nonneg r))]
    rw [saP4CompModulus_apply, max_eq_left (half_pos hε').le]
    linarith [norm_add3_le d1 d2 d3]
  exact ⟨V_tilde, fun t ↦ (hiso_dist t).1, hZ_tilde_fin, hZ_tilde_le, hV_tilde_err,
    fun t ↦ (hiso_dist t).2, hV_tilde_lip, hcomp_mod⟩

/-- Sharp repaired self-adjoint iterative refinement proposition. -/
theorem selfAdjoint_approx_finiteDim_compression_refine
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    {ε l ε' : ℝ} (hε : 0 < ε) (hεθ : ε < θ) (hε' : 0 < ε')
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    (V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)) (hV_iso : ∀ t, Isometry (V t))
    (hZ_fin : FiniteDimensional ℂ (closedSpanOpRange V)) (hZ_le : closedSpanOpRange V ≤ L)
    (hV_lip : HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1) l)
    (hV_err : ∀ t, ‖(A t).compression (V t) - D t‖ ≤ ε) :
    ∃ (l_tilde : ℝ) (V_tilde : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H)),
      0 < l_tilde ∧ (∀ t, Isometry (V_tilde t)) ∧
      FiniteDimensional ℂ (closedSpanOpRange V_tilde) ∧ closedSpanOpRange V_tilde ≤ L ∧
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V_tilde) (Set.Icc 0 1) l_tilde ∧
      (∀ t, ‖(A t).compression (V_tilde t) - D t‖ ≤ ε') ∧
      (∀ t, ‖V_tilde t - V t‖ ≤ Real.sqrt (2 * ε / θ)) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  let compC : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X) :=
    ⟨fun t ↦ (A t).compression (V t), by
      simp_rw [ContinuousLinearMap.compression_def]
      exact (ContinuousLinearMap.adjoint.continuous.comp V.continuous).clm_comp
        (A.continuous.clm_comp V.continuous)⟩
  obtain ⟨V_tilde, hIso, hFin, hLe, hErr, hDist, hLip, -⟩ :=
    selfAdjoint_approx_finiteDim_compression_refine_of_modulus hA hab hθ hIcc D hD_sa hD_spec
      hε hεθ hε' L hL V hV_iso hZ_fin hZ_le hV_lip hV_err
      (hasModulusOfContinuity_modulusOfContinuity compC)
      (hasModulusOfContinuity_modulusOfContinuity A)
      (hasModulusOfContinuity_modulusOfContinuity D)
  exact ⟨_, V_tilde, saP4LipBound_pos _ _ _ _ _ _ _, hIso, hFin, hLe, hLip, hErr, hDist⟩

end RepairedRefinement

section FiniteDimContinuousCompression

/-- Iterated Lipschitz bound sequence `l_n > 0` depending solely on `(θ, δ_A, δ_D)`. -/
noncomputable def saT5LipSeq (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℝ × (ℝ → ℝ))
    (saL2LipBound (θ / 2) δ_A δ_D, saL2CompModulus (θ / 2) δ_A δ_D)
    (fun m p ↦ (saP4LipBound θ (θ / (2 : ℝ) ^ (m + 1)) (θ / (2 : ℝ) ^ (m + 2)) p.1 p.2 δ_A δ_D,
      saP4CompModulus θ (θ / (2 : ℝ) ^ (m + 1)) (θ / (2 : ℝ) ^ (m + 2)) p.1 p.2 δ_A δ_D)) n).1

/-- Iterated `‖A‖`-free compression modulus sequence depending solely on `(θ, δ_A, δ_D)`. -/
noncomputable def saT5CompModSeq (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (Nat.rec (motive := fun _ ↦ ℝ × (ℝ → ℝ))
    (saL2LipBound (θ / 2) δ_A δ_D, saL2CompModulus (θ / 2) δ_A δ_D)
    (fun m p ↦ (saP4LipBound θ (θ / (2 : ℝ) ^ (m + 1)) (θ / (2 : ℝ) ^ (m + 2)) p.1 p.2 δ_A δ_D,
      saP4CompModulus θ (θ / (2 : ℝ) ^ (m + 1)) (θ / (2 : ℝ) ^ (m + 2)) p.1 p.2 δ_A δ_D)) n).2

/-- `saT5LipSeq θ δ_A δ_D n` is strictly positive for every `n : ℕ`. -/
theorem saT5LipSeq_pos (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (n : ℕ) : 0 < saT5LipSeq θ δ_A δ_D n := by
  cases n with
  | zero => exact saL2LipBound_pos _ _ _
  | succ m => exact saP4LipBound_pos _ _ _ _ _ _ _

/-- Every stage `saT5CompModSeq θ δ_A δ_D n` is a modulus of continuity whenever `δ_A` and `δ_D`
are moduli of continuity. -/
theorem isModulusOfContinuity_saT5CompModSeq (θ : ℝ) {δ_A δ_D : ℝ → ℝ}
    (hA : IsModulusOfContinuity δ_A) (hD : IsModulusOfContinuity δ_D) (n : ℕ) :
    IsModulusOfContinuity (saT5CompModSeq θ δ_A δ_D n) := by
  induction n with
  | zero => exact isModulusOfContinuity_saL2CompModulus (θ / 2) hA hD
  | succ m ih => exact isModulusOfContinuity_saP4CompModulus _ _ _ _ ih hA hD

/-- Explicit modulus of continuity depending solely on `(θ, δ_A, δ_D)` for the exact continuous
finite-dimensional self-adjoint compression `V`. -/
noncomputable def saT5Modulus (θ : ℝ) (δ_A δ_D : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else ⨅ n : ℕ, (2 * ((1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2)) +
    saT5LipSeq θ δ_A δ_D n * s)

/-- `saT5Modulus θ δ_A δ_D s = 0` for `s ≤ 0`. -/
theorem saT5Modulus_of_nonpos (θ : ℝ) (δ_A δ_D : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    saT5Modulus θ δ_A δ_D s = 0 := by simp [saT5Modulus, hs]

/-- Formula for `saT5Modulus θ δ_A δ_D s` when `0 < s`. -/
theorem saT5Modulus_of_pos (θ : ℝ) (δ_A δ_D : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    saT5Modulus θ δ_A δ_D s =
      ⨅ n : ℕ, (2 * ((1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2)) +
        saT5LipSeq θ δ_A δ_D n * s) := by simp [saT5Modulus, not_le.mpr hs]

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  refine (div_lt_one (by positivity)).mpr ?_
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma saT5Branch_bddBelow (θ : ℝ) (δ_A δ_D : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    BddBelow (Set.range fun n : ℕ ↦
      2 * ((1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2)) + saT5LipSeq θ δ_A δ_D n * s) := by
  refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩
  have := sub_pos.mpr inv_sqrt_two_lt_one; have := (saT5LipSeq_pos θ δ_A δ_D n).le; positivity

/-- `saT5Modulus θ δ_A δ_D` is a modulus of continuity for all `(θ, δ_A, δ_D)`. -/
theorem isModulusOfContinuity_saT5Modulus (θ : ℝ) (δ_A δ_D : ℝ → ℝ) :
    IsModulusOfContinuity (saT5Modulus θ δ_A δ_D) := by
  have hden : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr inv_sqrt_two_lt_one
  have hpos_br {s : ℝ} (hs : 0 < s) : 0 ≤ saT5Modulus θ δ_A δ_D s := by
    rw [saT5Modulus_of_pos θ δ_A δ_D hs]
    exact le_ciInf fun n ↦ by have := (saT5LipSeq_pos θ δ_A δ_D n).le; positivity
  refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ _ hle ↦ ?_, saT5Modulus_of_nonpos θ δ_A δ_D le_rfl, ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [saT5Modulus]
    · exact hpos_br hs_pos
  · rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
    · rw [saT5Modulus_of_nonpos θ δ_A δ_D le_rfl]
      rcases eq_or_lt_of_le hle with rfl | hs₂_pos
      · simp [saT5Modulus]
      · exact hpos_br hs₂_pos
    · rw [saT5Modulus_of_pos θ δ_A δ_D hs₁_pos,
        saT5Modulus_of_pos θ δ_A δ_D (hs₁_pos.trans_le hle)]
      refine le_ciInf fun n ↦ (ciInf_le (saT5Branch_bddBelow θ δ_A δ_D hs₁_pos.le) n).trans ?_
      exact add_le_add_right (mul_le_mul_of_nonneg_left hle (saT5LipSeq_pos θ δ_A δ_D n).le) _
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ 2 * ((1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2)))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        inv_sqrt_two_lt_one).div_const (1 - 1 / Real.sqrt 2)).const_mul 2
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp htend (η / 2) (half_pos hη)
    have htail : 2 * ((1 / Real.sqrt 2) ^ n₀ / (1 - 1 / Real.sqrt 2)) < η / 2 := by
      have h := hn₀ n₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h
    let L₀ := saT5LipSeq θ δ_A δ_D n₀
    have hL₀ : 0 < L₀ := saT5LipSeq_pos θ δ_A δ_D n₀
    refine ⟨(η / 2) / L₀, div_pos (half_pos hη) hL₀, fun s (hs0 : 0 < s) hs_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hs_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos_br hs0), saT5Modulus_of_pos θ δ_A δ_D hs0]
    have hle := ciInf_le (saT5Branch_bddBelow θ δ_A δ_D hs0.le) n₀
    have hmul : L₀ * s < η / 2 := by
      have h := mul_lt_mul_of_pos_left hs_lt hL₀; rwa [mul_div_cancel₀ _ hL₀.ne'] at h
    linarith

private lemma sqrt_two_div_pow_eq (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    Real.sqrt (2 * (θ / (2 : ℝ) ^ (n + 1)) / θ) = (1 / Real.sqrt 2) ^ n := by
  have h1 : 2 * (θ / (2 : ℝ) ^ (n + 1)) / θ = ((1 / Real.sqrt 2) ^ n) ^ 2 := by
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    rw [← pow_right_comm, hsq, one_div, inv_pow, pow_succ]; field_simp [hθ.ne']
  rw [h1, Real.sqrt_sq (by positivity)]

/-- Reusable geometric refinement sequence of finite-dimensional isometric compressions inside a
closed finite-codimension subspace `L ≤ H`. -/
theorem selfAdjoint_finiteDim_approx_seq
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    {δ_A δ_D : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A) (hδD : HasModulusOfContinuity D δ_D)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V_seq : ℕ → C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ n t, Isometry (V_seq n t)) ∧ (∀ n, FiniteDimensional ℂ (closedSpanOpRange (V_seq n))) ∧
      (∀ n, closedSpanOpRange (V_seq n) ≤ L) ∧
      (∀ n t, ‖(A t).compression (V_seq n t) - D t‖ ≤ θ / (2 : ℝ) ^ (n + 1)) ∧
      (∀ n, HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) (V_seq n)) (Set.Icc 0 1)
        (saT5LipSeq θ δ_A δ_D n)) ∧
      (∀ n, HasModulusOfContinuity (fun t ↦ (A t).compression (V_seq n t))
        (saT5CompModSeq θ δ_A δ_D n)) ∧
      (∀ n t, ‖V_seq (n + 1) t - V_seq n t‖ ≤ (1 / Real.sqrt 2) ^ n) := by
  let State (n : ℕ) :=
    { V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) //
      (∀ t, Isometry (V t)) ∧ FiniteDimensional ℂ (closedSpanOpRange V) ∧
      closedSpanOpRange V ≤ L ∧
      (∀ t, ‖(A t).compression (V t) - D t‖ ≤ θ / (2 : ℝ) ^ (n + 1)) ∧
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) V) (Set.Icc 0 1) (saT5LipSeq θ δ_A δ_D n) ∧
      HasModulusOfContinuity (fun t ↦ (A t).compression (V t)) (saT5CompModSeq θ δ_A δ_D n) }
  have hbase : State 0 := by
    let hex := selfAdjoint_approx_finiteDim_compression_lip_of_modulus hA
      (show a - θ / 2 < b + θ / 2 by linarith)
      (fun t x hx ↦ hIcc t ⟨by linarith [hx.1], by linarith [hx.2]⟩) D hD_sa
      (fun t x hx ↦ ⟨by linarith [(hD_spec t hx).1], by linarith [(hD_spec t hx).2]⟩)
      hδA hδD L hL (half_pos hθ)
    let hs := Classical.choose_spec hex
    exact ⟨Classical.choose hex, hs.1, hs.2.1, hs.2.2.1, by simpa using hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  let step (n : ℕ) (st : State n) :
      { st' : State (n + 1) // ∀ t, ‖st'.1 t - st.1 t‖ ≤ (1 / Real.sqrt 2) ^ n } := by
    have hε : 0 < θ / (2 : ℝ) ^ (n + 1) := by positivity
    have hεθ : θ / (2 : ℝ) ^ (n + 1) < θ := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        simpa using pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (show 1 ≤ n + 1 by omega)
      linarith [div_le_div_of_nonneg_left hθ.le zero_lt_two h2]
    let hex := selfAdjoint_approx_finiteDim_compression_refine_of_modulus hA hab hθ hIcc D hD_sa
      hD_spec hε hεθ (by positivity : 0 < θ / (2 : ℝ) ^ (n + 2)) L hL st.1 st.2.1 st.2.2.1
      st.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.2 hδA hδD
    let hs := Classical.choose_spec hex
    exact ⟨⟨Classical.choose hex, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩,
      fun t ↦ by simpa [sqrt_two_div_pow_eq θ hθ n] using hs.2.2.2.2.1 t⟩
  let stSeq : ∀ n : ℕ, State n := fun n ↦ Nat.rec hbase (fun m prev ↦ (step m prev).1) n
  exact ⟨fun n ↦ (stSeq n).1, fun n ↦ (stSeq n).2.1, fun n ↦ (stSeq n).2.2.1,
    fun n ↦ (stSeq n).2.2.2.1, fun n ↦ (stSeq n).2.2.2.2.1, fun n ↦ (stSeq n).2.2.2.2.2.1,
    fun n ↦ (stSeq n).2.2.2.2.2.2, fun n ↦ (step n (stSeq n)).2⟩

/-- Modulus-parameterized exact continuous finite-dimensional isometric compression for
self-adjoint operator families, with modulus of continuity `saT5Modulus θ δ_A δ_D`. -/
theorem selfAdjoint_finiteDim_continuous_compression_of_modulus
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    {δ_A δ_D : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A) (hδD : HasModulusOfContinuity D δ_D)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧ closedSpanOpRange V ≤ L ∧
      HasModulusOfContinuity V (saT5Modulus θ δ_A δ_D) ∧
      (∀ t, (A t).compression (V t) = D t) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  obtain ⟨V_seq, hIso, -, hLe, hErr, hLip, -, hStep⟩ :=
    selfAdjoint_finiteDim_approx_seq hA hab hθ hIcc D hD_sa hD_spec hδA hδD L hL
  have hdist_step (n : ℕ) : dist (V_seq n) (V_seq (n + 1)) ≤ 1 * (1 / Real.sqrt 2) ^ n := by
    rw [one_mul, dist_comm, dist_eq_norm]
    exact (ContinuousMap.norm_le _ (by positivity)).mpr (hStep n)
  obtain ⟨V, hV_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / Real.sqrt 2) 1 inv_sqrt_two_lt_one hdist_step)
  have htail (n : ℕ) : dist (V_seq n) V ≤ (1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2) := by
    simpa only [one_mul] using
      dist_le_of_le_geometric_of_tendsto (1 / Real.sqrt 2) 1 inv_sqrt_two_lt_one hdist_step hV_lim n
  have hpt_lim (t) : Filter.Tendsto (fun n ↦ V_seq n t) Filter.atTop (nhds (V t)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun _ ↦ ContinuousMap.dist_apply_le_dist t) (tendsto_iff_dist_tendsto_zero.mp hV_lim)
  have hV_iso (t) : Isometry (V t) := by
    refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
    have h1 : Filter.Tendsto (fun n ↦ ‖V_seq n t x‖) Filter.atTop (nhds ‖V t x‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (((ContinuousLinearMap.apply ℂ H x).continuous.tendsto (V t)).comp (hpt_lim t))
    rw [show (fun n ↦ ‖V_seq n t x‖) = fun _ ↦ ‖x‖ from
      funext fun n ↦ (hIso n t).norm_map_of_map_zero (map_zero _) x] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hZ_le : closedSpanOpRange V ≤ L := by
    rw [closedSpanOpRange_le_iff V hL]; intro t x
    exact hL.mem_of_tendsto (((ContinuousLinearMap.apply ℂ H x).continuous.tendsto (V t)).comp
      (hpt_lim t)) (Filter.Eventually.of_forall fun n ↦
        hLe n (apply_mem_closedSpanOpRange (V_seq n) t x))
  have hV_mod : HasModulusOfContinuity V (saT5Modulus θ δ_A δ_D) := by
    refine ⟨isModulusOfContinuity_saT5Modulus θ δ_A δ_D, fun t₁ t₂ ↦ ?_⟩
    rcases eq_or_lt_of_le (dist_nonneg (x := t₁) (y := t₂)) with hd0 | hd_pos
    · simp [dist_eq_zero.mp hd0.symm, saT5Modulus]
    · rw [saT5Modulus_of_pos θ δ_A δ_D hd_pos]; refine le_ciInf fun n ↦ ?_
      have hd1 : dist (V t₁) (V_seq n t₁) ≤ (1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2) := by
        rw [dist_comm]; exact (ContinuousMap.dist_apply_le_dist t₁).trans (htail n)
      have hd2 : dist (V_seq n t₂) (V t₂) ≤ (1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2) :=
        (ContinuousMap.dist_apply_le_dist t₂).trans (htail n)
      have hmid : dist (V_seq n t₁) (V_seq n t₂) ≤ saT5LipSeq θ δ_A δ_D n * dist t₁ t₂ := by
        rw [dist_eq_norm]
        have hb := norm_sub_le_of_lipBound_Icc (hLip n) t₁ t₂
        rwa [max_eq_left (saT5LipSeq_pos θ δ_A δ_D n).le] at hb
      linarith [dist_triangle (V t₁) (V_seq n t₁) (V t₂),
        dist_triangle (V_seq n t₁) (V_seq n t₂) (V t₂)]
  have hV_comp (t) : (A t).compression (V t) = D t := by
    apply sub_eq_zero.mp; rw [← norm_le_zero_iff]
    have hbd (n : ℕ) : ‖(A t).compression (V t) - D t‖ ≤
        2 * ‖A t‖ * dist (V_seq n) V + θ * (1 / 2 : ℝ) ^ (n + 1) := by
      have htri : ‖(A t).compression (V t) - D t‖ ≤
          ‖(A t).compression (V t) - (A t).compression (V_seq n t)‖ +
            ‖(A t).compression (V_seq n t) - D t‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub ((A t).compression (V t))
          ((A t).compression (V_seq n t)) (D t)
      have hc1 : ‖(A t).compression (V t) - (A t).compression (V_seq n t)‖ ≤
          2 * ‖A t‖ * dist (V_seq n) V :=
        (opNorm_compression_sub_compression_le_of_isometry (A t) (hV_iso t) (hIso n t)).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev, ← dist_eq_norm]; exact
            ContinuousMap.dist_apply_le_dist t) (by positivity))
      have hc2 : ‖(A t).compression (V_seq n t) - D t‖ ≤ θ * (1 / 2 : ℝ) ^ (n + 1) := by
        simpa [one_div, div_eq_mul_inv, inv_pow] using hErr n t
      linarith
    have hrhs_tend : Filter.Tendsto
        (fun n : ℕ ↦ 2 * ‖A t‖ * dist (V_seq n) V + θ * (1 / 2 : ℝ) ^ (n + 1))
        Filter.atTop (nhds 0) := by
      have ht1 := tendsto_iff_dist_tendsto_zero.mp hV_lim
      have ht2 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using (ht1.const_mul (2 * ‖A t‖)).add (ht2.const_mul θ)
    exact ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall hbd)
  exact ⟨V, hV_iso, hZ_le, hV_mod, hV_comp⟩

/-- Exact continuous finite-dimensional isometric compression for self-adjoint operator families
with modulus of continuity `saT5Modulus θ A.modulusOfContinuity D.modulusOfContinuity`. -/
theorem selfAdjoint_finiteDim_continuous_compression
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    (hIcc : ∀ t, Set.Icc (a - θ) (b + θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X)) (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a b)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧ closedSpanOpRange V ≤ L ∧
      HasModulusOfContinuity V (saT5Modulus θ A.modulusOfContinuity D.modulusOfContinuity) ∧
      (∀ t, (A t).compression (V t) = D t) :=
  selfAdjoint_finiteDim_continuous_compression_of_modulus hA hab hθ hIcc D hD_sa hD_spec
    (hasModulusOfContinuity_modulusOfContinuity A)
    (hasModulusOfContinuity_modulusOfContinuity D) L hL

end FiniteDimContinuousCompression

end Papers.arxiv_2512_15467

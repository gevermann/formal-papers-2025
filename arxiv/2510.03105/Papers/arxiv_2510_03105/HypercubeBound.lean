module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Ghasemi, Murray Marshall, "Lower
   Bound for a Polynomial on a product of hyperellipsoids using geometric programming",
   arXiv:2510.03105, https://arxiv.org/abs/2510.03105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03105.HypercubeLemma

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hypercube Lower Bound Theorem and Partition Monotonicity

Formalization of Theorem 4.1, the strict-inequality example, and Remark 4.3 of
`arXiv:2510.03105` (Section 4):

* **Hypercube geometric-programming comparison (Theorem 4.1)**:
  `hypercubeG` (`g_j(x) = 1 - (x_j / N_j)^d`), `hypercube_case_part1`
  (`s(f,\mathbf{g}) \ge f_{\mathrm{tr},\mathbf{N}}`), `hypercube_case_part2` (equality
  when `f_{d,i} \le 0` for all `i`), and `hypercube_case_part2_of_totalDegree_lt` (equality
  when `\deg f < d`).
* **Strict-inequality example**: `example_hypercube_strict_gt` (`f = x_1^2 - x_1`, `d = 2`,
  `N_1 = 1`, where `f_{\mathrm{tr},\mathbf{N}} = -1 < -1/4 = s(f,\mathbf{g}) =
  f_{\mathrm{gp}}`).
* **Partition and rescaling monotonicity (Remark 4.3)**: `remark43_part1`, `remark43_part2`,
  and `remark43_part3`.

## Main declarations

* `Papers.arxiv_2510_03105.hypercubeG`,
  `Papers.arxiv_2510_03105.scalePoly`,
  `Papers.arxiv_2510_03105.hypercube_case_part1`,
  `Papers.arxiv_2510_03105.hypercube_case_part2`,
  `Papers.arxiv_2510_03105.hypercube_case_part2_of_totalDegree_lt`,
  `Papers.arxiv_2510_03105.example_hypercube_strict_gt`,
  `Papers.arxiv_2510_03105.remark43_part1`,
  `Papers.arxiv_2510_03105.remark43_part2`,
  `Papers.arxiv_2510_03105.remark43_part3`.

## Source correspondence

Corresponds to `new_short_version3.tex` (`arXiv:2510.03105`,
Section 4, lines 361–463 and 493–526, Theorem 4.1 and Remark 4.3).
-/

@[expose] public section

namespace Papers.arxiv_2510_03105

open MvPolynomial

section HypercubeTheoremAndRemarks

variable {n : ℕ}

/-- The hypercube constraint tuple `g_j(x) = 1 - (x_j / N_j)^d` for `j = 1, \dots, n`. -/
noncomputable def hypercubeG (d : ℕ) (N : Fin n → ℝ) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ hyperellipsoidG d N {i}

/-- Definitional formula for `hypercubeG`. -/
theorem hypercubeG_def (d : ℕ) (N : Fin n → ℝ) (i : Fin n) :
    hypercubeG d N i = hyperellipsoidG d N {i} := rfl

/-- Explicit polynomial formula `hypercubeG d N i = 1 - C ((N i)⁻¹ ^ d) * X i ^ d`. -/
theorem hypercubeG_eq (d : ℕ) (N : Fin n → ℝ) (i : Fin n) :
    hypercubeG d N i = 1 - C ((N i)⁻¹ ^ d) * X i ^ d := by
  simp [hypercubeG_def, hyperellipsoidG_def]

/-- Coordinate rescaling algebra endomorphism `x_i \mapsto N_i x_i` on `MvPolynomial (Fin n) ℝ`. -/
noncomputable def scalePoly (N : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i ↦ C (N i) * X i)

private lemma prod_X_pow_eq_monomial (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ α i) = monomial α 1 := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℝ) ^ α i) =
        monomial (∑ i ∈ s, Finsupp.single i (α i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
        Finset.sum_insert hi]
  rw [hprod Finset.univ, Finsupp.univ_sum_single]

private lemma scalePoly_monomial (N : Fin n → ℝ) (α : Fin n →₀ ℕ) (c : ℝ) :
    scalePoly N (monomial α c) = monomial α (c * ∏ i : Fin n, N i ^ α i) := by
  rw [scalePoly, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hterm : ∀ i : Fin n, (C (N i) * (X i : MvPolynomial (Fin n) ℝ)) ^ α i =
      C (N i ^ α i) * X i ^ α i := fun i ↦ by
    rw [mul_pow, ← map_pow]
  rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_mul_distrib, ← map_prod,
    prod_X_pow_eq_monomial, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

@[simp] private lemma coeff_scalePoly (N : Fin n → ℝ)
    (f : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    (scalePoly N f).coeff α = f.coeff α * ∏ i : Fin n, N i ^ α i := by
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum]
  have hterm : ∀ β ∈ f.support, (scalePoly N (monomial β (f.coeff β))).coeff α =
      if β = α then f.coeff α * ∏ i : Fin n, N i ^ α i else 0 := by
    intro β _
    rw [scalePoly_monomial, coeff_monomial]
    split_ifs with hβα
    · rw [hβα]
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]

private lemma scalePoly_C (N : Fin n → ℝ) (r : ℝ) :
    scalePoly N (C r) = C r := by
  rw [scalePoly, aeval_C, algebraMap_eq]

@[simp] private lemma scalePoly_X (N : Fin n → ℝ) (i : Fin n) :
    scalePoly N (X i) = C (N i) * X i :=
  aeval_X _ i

private lemma eval_zero_scalePoly (N : Fin n → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    eval 0 (scalePoly N f) = eval 0 f := by
  rw [eval_zero, constantCoeff_eq, coeff_scalePoly, ← constantCoeff_eq]
  simp

private lemma diagCoeff_scalePoly (N : Fin n → ℝ)
    (f : MvPolynomial (Fin n) ℝ) (d : ℕ) (i : Fin n) :
    diagCoeff (scalePoly N f) d i = diagCoeff f d i * N i ^ d := by
  rw [diagCoeff_def, diagCoeff_def, coeff_scalePoly]
  congr 1
  have hterm : ∀ j : Fin n, N j ^ (pureDegIndex d i) j = if j = i then N i ^ d else 1 := by
    intro j
    rw [pureDegIndex_apply]
    split_ifs with hij hij' hij'
    · rw [hij]
    · exact absurd hij.symm hij'
    · exact absurd hij'.symm hij
    · exact pow_zero _
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j]
  simp

private lemma scalePoly_comp_inv {N : Fin n → ℝ} (hN : ∀ i : Fin n, N i ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) :
    scalePoly (fun i ↦ (N i)⁻¹) (scalePoly N f) = f := by
  ext α
  rw [coeff_scalePoly, coeff_scalePoly, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : ∏ i : Fin n, N i ^ α i * (N i)⁻¹ ^ α i = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [← mul_pow, mul_inv_cancel₀ (hN i), one_pow]
  rw [hprod, mul_one]

private lemma totalDegree_scalePoly {N : Fin n → ℝ} (hN : ∀ i : Fin n, N i ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) :
    (scalePoly N f).totalDegree = f.totalDegree := by
  have hsupp : (scalePoly N f).support = f.support := by
    ext α
    rw [mem_support_iff, mem_support_iff, coeff_scalePoly]
    have hprod_ne : (∏ i : Fin n, N i ^ α i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hN i)
    exact mul_ne_zero_iff_right hprod_ne
  simp only [totalDegree, hsupp]

private lemma isSquare_scalePoly_iff {N : Fin n → ℝ} (hN : ∀ i : Fin n, N i ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    IsSquare (C ((scalePoly N f).coeff α) * monomial α 1 : MvPolynomial (Fin n) ℝ) ↔
      IsSquare (C (f.coeff α) * monomial α 1 : MvPolynomial (Fin n) ℝ) := by
  have hmap : scalePoly N (C (f.coeff α) * monomial α 1) =
      C ((scalePoly N f).coeff α) * monomial α 1 := by
    rw [C_mul_monomial, mul_one, scalePoly_monomial, coeff_scalePoly, C_mul_monomial, mul_one]
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · refine ⟨scalePoly (fun i ↦ (N i)⁻¹) h, ?_⟩
    rw [← map_mul, ← hh, ← hmap, scalePoly_comp_inv hN]
  · refine ⟨scalePoly N h, ?_⟩
    rw [← map_mul, ← hh, hmap]

private lemma deltaSet_scalePoly {d : ℕ} {N : Fin n → ℝ} (hN : ∀ i : Fin n, N i ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) :
    deltaSet d (scalePoly N f) = deltaSet d f := by
  have hprod_ne : ∀ α : Fin n →₀ ℕ, (∏ i : Fin n, N i ^ α i) ≠ 0 := fun α ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hN i)
  ext α
  rw [mem_deltaSet_iff, mem_deltaSet_iff, mem_omegaSet_iff, mem_omegaSet_iff,
    isSquare_scalePoly_iff hN f α, coeff_scalePoly, mul_ne_zero_iff_right (hprod_ne α)]

private lemma deltaLtSet_scalePoly {d : ℕ} {N : Fin n → ℝ} (hN : ∀ i : Fin n, N i ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) :
    deltaLtSet d (scalePoly N f) = deltaLtSet d f := by
  ext α
  simp [deltaLtSet_def, deltaSet_scalePoly hN]

private lemma deltaEqSet_scalePoly {d : ℕ} {N : Fin n → ℝ} (hN : ∀ i : Fin n, N i ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) :
    deltaEqSet d (scalePoly N f) = deltaEqSet d f := by
  ext α
  simp [deltaEqSet_def, deltaSet_scalePoly hN]

private lemma deltaPrimeSet_scalePoly {N : Fin n → ℝ} (hN : ∀ i : Fin n, N i ≠ 0)
    (f : MvPolynomial (Fin n) ℝ) :
    deltaPrimeSet (scalePoly N f) = deltaPrimeSet f := by
  ext α
  rw [mem_deltaPrimeSet_iff, mem_deltaPrimeSet_iff, isSquare_scalePoly_iff hN f α]

private lemma gpLowerBound_scalePoly {d : ℕ}
    {N : Fin n → ℝ} (hN : ∀ i : Fin n, 0 < N i) (G : MvPolynomial (Fin n) ℝ) :
    gpLowerBound d (scalePoly N G) = gpLowerBound d G := by
  have hN_ne : ∀ i : Fin n, N i ≠ 0 := fun i ↦ (hN i).ne'
  let mapZ : ((Fin n →₀ ℕ) → Fin n → ℝ) → ((Fin n →₀ ℕ) → Fin n → ℝ) :=
    fun z α i ↦ z α i * N i ^ d
  let invZ : ((Fin n →₀ ℕ) → Fin n → ℝ) → ((Fin n →₀ ℕ) → Fin n → ℝ) :=
    fun z' α i ↦ z' α i * (N i)⁻¹ ^ d
  have hmap_inv : ∀ z', mapZ (invZ z') = z' := fun z' ↦ by
    ext α i
    dsimp [mapZ, invZ]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (hN_ne i), one_pow, mul_one]
  have hfeas_fwd : ∀ z, GPFeasible d G z → GPFeasible d (scalePoly N G) (mapZ z) := by
    intro z ⟨h1, h2, h3, h4⟩
    rw [gpFeasible_iff, deltaSet_scalePoly hN_ne, deltaEqSet_scalePoly hN_ne]
    refine ⟨fun α hα i ↦ mul_nonneg (h1 α hα i) (pow_nonneg (hN i).le d),
      fun α hα i ↦ ?_, fun i ↦ ?_, fun α hα ↦ ?_⟩
    · dsimp [mapZ]
      rw [mul_eq_zero, or_iff_left (pow_pos (hN i) d).ne']
      exact h2 α hα i
    · rw [diagCoeff_scalePoly]
      calc ∑ α ∈ deltaSet d G, z α i * N i ^ d
          = (∑ α ∈ deltaSet d G, z α i) * N i ^ d := by rw [← Finset.sum_mul]
        _ ≤ diagCoeff G d i * N i ^ d :=
            mul_le_mul_of_nonneg_right (h3 i) (pow_nonneg (hN i).le d)
    · rw [coeff_scalePoly]
      have hterm : ∀ i : Fin n, (z α i * N i ^ d / (α i : ℝ)) ^ α i =
          (z α i / (α i : ℝ)) ^ α i * (N i ^ α i) ^ d := by
        intro i
        rw [mul_div_right_comm, mul_pow, ← pow_mul, ← pow_mul, mul_comm d (α i)]
      rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_mul_distrib,
        Finset.prod_pow, h4 α hα, ← mul_pow, div_mul_eq_mul_div]
  have hfeas_bwd : ∀ z', GPFeasible d (scalePoly N G) z' → GPFeasible d G (invZ z') := by
    intro z' hz'
    have hinvN : ∀ i : Fin n, 0 < (N i)⁻¹ := fun i ↦ inv_pos.mpr (hN i)
    have h1 : GPFeasible d (scalePoly (fun i ↦ (N i)⁻¹) (scalePoly N G)) (invZ z') := by
      rw [gpFeasible_iff, deltaSet_scalePoly (fun i ↦ (hinvN i).ne'),
        deltaEqSet_scalePoly (fun i ↦ (hinvN i).ne')]
      rw [gpFeasible_iff] at hz'
      refine ⟨fun α hα i ↦ mul_nonneg (hz'.1 α hα i) (pow_nonneg (hinvN i).le d),
        fun α hα i ↦ ?_, fun i ↦ ?_, fun α hα ↦ ?_⟩
      · dsimp [invZ]
        rw [mul_eq_zero, or_iff_left (pow_pos (hinvN i) d).ne']
        exact hz'.2.1 α hα i
      · rw [diagCoeff_scalePoly]
        calc ∑ α ∈ deltaSet d (scalePoly N G), z' α i * (N i)⁻¹ ^ d
            = (∑ α ∈ deltaSet d (scalePoly N G), z' α i) * (N i)⁻¹ ^ d := by
                rw [← Finset.sum_mul]
          _ ≤ diagCoeff (scalePoly N G) d i * (N i)⁻¹ ^ d :=
              mul_le_mul_of_nonneg_right (hz'.2.2.1 i) (pow_nonneg (hinvN i).le d)
      · rw [coeff_scalePoly]
        have hterm : ∀ i : Fin n, (z' α i * (N i)⁻¹ ^ d / (α i : ℝ)) ^ α i =
            (z' α i / (α i : ℝ)) ^ α i * ((N i)⁻¹ ^ α i) ^ d := by
          intro i
          rw [mul_div_right_comm, mul_pow, ← pow_mul, ← pow_mul, mul_comm d (α i)]
        rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_mul_distrib,
          Finset.prod_pow, hz'.2.2.2 α hα, ← mul_pow, div_mul_eq_mul_div]
    rwa [scalePoly_comp_inv hN_ne] at h1
  have hobj_eq : ∀ z, gpObjective d (scalePoly N G) (mapZ z) = gpObjective d G z := by
    intro z
    rw [gpObjective_def, gpObjective_def, deltaLtSet_scalePoly hN_ne]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [gpSummand_def, gpSummand_def, coeff_scalePoly]
    have hprod_eq : ((G.coeff α * ∏ i : Fin n, N i ^ α i) / (d : ℝ)) ^ d *
        ∏ i : Fin n, ((α i : ℝ) ^ α i / (z α i * N i ^ d) ^ α i) =
        (G.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, ((α i : ℝ) ^ α i / z α i ^ α i) := by
      have hterm : ∀ i : Fin n, (α i : ℝ) ^ α i / (z α i * N i ^ d) ^ α i =
          ((α i : ℝ) ^ α i / z α i ^ α i) * ((N i ^ α i) ^ d)⁻¹ := by
        intro i
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d (α i), div_mul_eq_div_div]
        ring
      rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, Finset.prod_pow, mul_div_right_comm, mul_pow, mul_assoc]
      have hNd_ne : (∏ i : Fin n, N i ^ α i) ^ d ≠ 0 :=
        pow_ne_zero d (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hN_ne i))
      rw [mul_left_comm ((∏ i : Fin n, N i ^ α i) ^ d), mul_inv_cancel₀ hNd_ne, mul_one]
    rw [hprod_eq]
  have himg_eq : ((fun z' ↦ (gpObjective d (scalePoly N G) z' : EReal)) ''
      {z' | GPFeasible d (scalePoly N G) z'}) =
      ((fun z ↦ (gpObjective d G z : EReal)) '' {z | GPFeasible d G z}) := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨z', hz', rfl⟩
      refine ⟨invZ z', hfeas_bwd z' hz', ?_⟩
      dsimp only
      rw [← hobj_eq (invZ z'), hmap_inv]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mapZ z, hfeas_fwd z hz, by dsimp only; rw [hobj_eq z]⟩
  have hrho_eq : gpRho d (scalePoly N G) = gpRho d G := by
    rw [gpRho_def, gpRho_def, himg_eq]
  rw [gpLowerBound_def, gpLowerBound_def, eval_zero_scalePoly, hrho_eq]

private lemma sBound_hypercubeG_scalePoly (d : ℕ)
    (f : MvPolynomial (Fin n) ℝ) {N : Fin n → ℝ} (hN : ∀ i : Fin n, 0 < N i) :
    sBound d (scalePoly N f) (hypercubeG d (fun _ ↦ 1)) = sBound d f (hypercubeG d N) := by
  have hN_ne : ∀ i : Fin n, N i ≠ 0 := fun i ↦ (hN i).ne'
  have hscale_g : ∀ i : Fin n,
      scalePoly N (hypercubeG d N i) = hypercubeG d (fun _ ↦ 1) i := by
    intro i
    rw [hypercubeG_eq, hypercubeG_eq, map_sub, map_one, map_mul, scalePoly_C,
      map_pow (scalePoly N) (X i) d, scalePoly_X, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      ← mul_pow, inv_mul_cancel₀ (hN_ne i), one_pow, map_one, one_mul, inv_one, one_pow,
      map_one, one_mul]
  have hscale_lag : ∀ lam : Fin n → ℝ,
      scalePoly N (gpLagrangian f (hypercubeG d N) lam) =
        gpLagrangian (scalePoly N f) (hypercubeG d (fun _ ↦ 1)) lam := by
    intro lam
    rw [gpLagrangian_def, gpLagrangian_def, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, scalePoly_C, hscale_g i]
  rw [sBound_def, sBound_def]
  congr 1
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨lam, hlam, ?_⟩
    dsimp only
    rw [← hscale_lag lam, gpLowerBound_scalePoly hN]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨lam, hlam, ?_⟩
    dsimp only
    rw [← gpLowerBound_scalePoly hN (gpLagrangian f (hypercubeG d N) lam), hscale_lag lam]

private lemma hypercube_case_part1_one {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree ≤ d) :
    ((trivialBound f (fun _ ↦ 1) : ℝ) : EReal) ≤ sBound d f (hypercubeG d (fun _ ↦ 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let z : (Fin n →₀ ℕ) → Fin n → ℝ := fun α i ↦ (α i : ℝ) * |f.coeff α| / (d : ℝ)
  let lam : Fin n → ℝ := fun i ↦ max 0 ((∑ α ∈ deltaSet d f, z α i) - diagCoeff f d i)
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ le_max_left _ _
  let I₁ : Fin n → Finset (Fin n) := fun i ↦ {i}
  have hI₁_disj : Pairwise (fun i₁ i₂ : Fin n ↦ Disjoint (I₁ i₁) (I₁ i₂)) := by
    intro i₁ i₂ hne
    simp [I₁, hne]
  have hI₁_cov : Finset.univ.biUnion I₁ = Finset.univ := by
    ext i
    simp [I₁]
  have hz_feas : GPFeasible d (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) z := by
    have hiff := gpFeasible_gpLagrangian_ellipsoid_iff hd f (fun _ ↦ 1) I₁ hI₁_disj hI₁_cov lam z
    have hg_eq : (fun j ↦ hyperellipsoidG d (fun _ ↦ 1) (I₁ j)) =
        hypercubeG d (fun _ ↦ 1) := rfl
    rw [hg_eq] at hiff
    rw [hiff]
    refine ⟨fun α _ i ↦ ?_, fun α hα i ↦ ?_, fun j i hi ↦ ?_, fun α hα ↦ ?_⟩
    · dsimp [z]
      positivity
    · have hfα_ne : f.coeff α ≠ 0 := coeff_ne_zero_of_mem_deltaSet hα
      have hfα_pos : 0 < |f.coeff α| := abs_pos.mpr hfα_ne
      dsimp [z]
      rw [div_eq_zero_iff, or_iff_left hd_pos.ne', mul_eq_zero, or_iff_left hfα_pos.ne',
        Nat.cast_eq_zero]
    · rw [Finset.mem_singleton] at hi
      subst hi
      simp only [one_pow, div_one, lam]
      linarith [le_max_right (0 : ℝ) ((∑ α ∈ deltaSet d f, z α i) - diagCoeff f d i)]
    · have hnorm_d : ∑ i : Fin n, α i = d := by
        rw [← multiIndexNorm_eq_sum]
        exact (mem_deltaEqSet_iff.mp hα).2
      have hterm : ∀ i : Fin n,
          (z α i / (α i : ℝ)) ^ α i = (|f.coeff α| / (d : ℝ)) ^ α i := by
        intro i
        by_cases hαi : α i = 0
        · simp [hαi]
        · have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
          dsimp [z]
          congr 1
          field_simp [hαi_pos.ne']
      rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_pow_eq_pow_sum, hnorm_d,
        div_pow, div_pow, Even.pow_abs hd_even]
  have hd1 : 1 ≤ d := by omega
  have hr_lam_le_obj : gpRho d (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) ≤
      (gpObjective d f z : EReal) := by
    rw [gpRho_def]
    have hobj_eq : gpObjective d (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) z =
        gpObjective d f z :=
      gpObjective_gpLagrangian_ellipsoid d f (fun _ ↦ 1) I₁ lam z
    rw [← hobj_eq]
    exact sInf_le (Set.mem_image_of_mem _ hz_feas)
  have heval0G : eval 0 (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) =
      eval 0 f - ∑ i : Fin n, lam i := by
    simp only [eval_gpLagrangian, hypercubeG_def, eval_zero_hyperellipsoidG hd1, mul_one]
  have hobj_z : gpObjective d f z =
      ∑ α ∈ deltaLtSet d f, ((d - multiIndexNorm α : ℕ) : ℝ) * (|f.coeff α| / (d : ℝ)) := by
    rw [gpObjective_def]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hfα_ne : f.coeff α ≠ 0 := coeff_ne_zero_of_mem_deltaSet (mem_deltaLtSet_iff.mp hα).1
    have hfα_pos : 0 < |f.coeff α| := abs_pos.mpr hfα_ne
    have hlt : multiIndexNorm α < d := (mem_deltaLtSet_iff.mp hα).2
    let k : ℕ := d - multiIndexNorm α
    have hk_pos : 0 < k := by omega
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hterm : ∀ i : Fin n, (α i : ℝ) ^ α i / z α i ^ α i =
        ((d : ℝ) / |f.coeff α|) ^ α i := by
      intro i
      by_cases hαi : α i = 0
      · simp [hαi]
      · have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
        dsimp [z]
        rw [div_pow, div_pow, mul_pow]
        field_simp [hαi_pos.ne', hfα_pos.ne', hd_pos.ne']
    have hsum_α : ∑ i : Fin n, α i = multiIndexNorm α := (multiIndexNorm_eq_sum α).symm
    have hpow_abs : (f.coeff α / (d : ℝ)) ^ d = (|f.coeff α| / (d : ℝ)) ^ d := by
      rw [div_pow, div_pow, Even.pow_abs hd_even]
    have hbase : (f.coeff α / (d : ℝ)) ^ d * ∏ i : Fin n, (α i : ℝ) ^ α i / z α i ^ α i =
        (|f.coeff α| / (d : ℝ)) ^ k := by
      rw [hpow_abs, Finset.prod_congr rfl (fun i _ ↦ hterm i),
        Finset.prod_pow_eq_pow_sum, hsum_α]
      have hd_split : d = multiIndexNorm α + k := by omega
      have hinv : ((d : ℝ) / |f.coeff α|) ^ multiIndexNorm α =
          ((|f.coeff α| / (d : ℝ)) ^ multiIndexNorm α)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv, hd_split, pow_add]
      have hne0 : (|f.coeff α| / ((multiIndexNorm α + k : ℕ) : ℝ)) ^ multiIndexNorm α ≠ 0 := by
        have hpos_sum : (0 : ℝ) < ((multiIndexNorm α + k : ℕ) : ℝ) := by positivity
        exact pow_ne_zero _ (div_pos hfα_pos hpos_sum).ne'
      field_simp [hne0]
    rw [gpSummand_def]
    change (k : ℝ) * ((f.coeff α / (d : ℝ)) ^ d *
      ∏ i : Fin n, (α i : ℝ) ^ α i / z α i ^ α i) ^ (1 / (k : ℝ)) =
      (k : ℝ) * (|f.coeff α| / (d : ℝ))
    rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hfα_pos hd_pos).le,
      mul_one_div_cancel hk_rpos.ne', Real.rpow_one]
  have hsum_lam : ∑ i : Fin n, lam i ≤
      (∑ α ∈ deltaSet d f, (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ))) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ diagCoeff f d i < 0), |diagCoeff f d i| := by
    let Sneg : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ diagCoeff f d i < 0)
    have hterm_le : ∀ i : Fin n, lam i ≤ (∑ α ∈ deltaSet d f, z α i) +
        if diagCoeff f d i < 0 then |diagCoeff f d i| else 0 := by
      intro i
      have hsum_nn : 0 ≤ ∑ α ∈ deltaSet d f, z α i :=
        Finset.sum_nonneg fun α _ ↦ by dsimp [z]; positivity
      change max 0 ((∑ α ∈ deltaSet d f, z α i) - diagCoeff f d i) ≤
        (∑ α ∈ deltaSet d f, z α i) +
          if diagCoeff f d i < 0 then |diagCoeff f d i| else 0
      split_ifs with hneg
      · rw [abs_of_neg hneg, sub_eq_add_neg, max_eq_right (by linarith)]
      · rw [add_zero]
        have hnn : 0 ≤ diagCoeff f d i := not_lt.mp hneg
        exact max_le hsum_nn (by linarith)
    have hsum_ite : ∑ i : Fin n, (if diagCoeff f d i < 0 then |diagCoeff f d i| else 0) =
        ∑ i ∈ Sneg, |diagCoeff f d i| := by
      rw [← Finset.sum_filter]
    have hswap : (∑ i : Fin n, ∑ α ∈ deltaSet d f, z α i) =
        ∑ α ∈ deltaSet d f, (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hsum_α_real : (∑ i : Fin n, (α i : ℝ)) = (multiIndexNorm α : ℝ) := by
        exact_mod_cast (multiIndexNorm_eq_sum α).symm
      calc ∑ i : Fin n, z α i
          = ∑ i : Fin n, (α i : ℝ) * (|f.coeff α| / (d : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ by dsimp [z]; ring
        _ = (∑ i : Fin n, (α i : ℝ)) * (|f.coeff α| / (d : ℝ)) := by rw [← Finset.sum_mul]
        _ = (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) := by rw [hsum_α_real]
    calc ∑ i : Fin n, lam i
        ≤ ∑ i : Fin n, ((∑ α ∈ deltaSet d f, z α i) +
            if diagCoeff f d i < 0 then |diagCoeff f d i| else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (∑ i : Fin n, ∑ α ∈ deltaSet d f, z α i) +
            ∑ i : Fin n, (if diagCoeff f d i < 0 then |diagCoeff f d i| else 0) :=
          Finset.sum_add_distrib
      _ = (∑ α ∈ deltaSet d f, (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ))) +
            ∑ i ∈ Sneg, |diagCoeff f d i| := by rw [hswap, hsum_ite]
  have htr_le_real : trivialBound f (fun _ ↦ 1) ≤
      eval 0 f - ∑ i : Fin n, lam i - gpObjective d f z := by
    rw [trivialBound_eq_deltaSet_sub_neg_diag hd hd_even hf (fun _ ↦ 1)]
    simp only [one_pow, mul_one, Finset.prod_const_one]
    have hsplit_norm :
        ∑ α ∈ deltaSet d f, (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) =
        (∑ α ∈ deltaLtSet d f, (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ))) +
        (∑ α ∈ deltaEqSet d f, (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ))) :=
      sum_deltaSet_eq_add d f (fun α ↦ (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)))
    have hsum_delta_eq :
        (∑ α ∈ deltaSet d f, (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ))) +
          gpObjective d f z =
        ∑ α ∈ deltaSet d f, |f.coeff α| := by
      rw [hsplit_norm, hobj_z, add_assoc, add_comm (∑ α ∈ deltaEqSet d f, _), ← add_assoc,
        ← Finset.sum_add_distrib]
      have hlt_term : ∀ α ∈ deltaLtSet d f,
          (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) +
            ((d - multiIndexNorm α : ℕ) : ℝ) * (|f.coeff α| / (d : ℝ)) = |f.coeff α| := by
        intro α hα
        have hlt : multiIndexNorm α < d := (mem_deltaLtSet_iff.mp hα).2
        have hdk : (multiIndexNorm α : ℝ) + ((d - multiIndexNorm α : ℕ) : ℝ) = (d : ℝ) := by
          exact_mod_cast (by omega : multiIndexNorm α + (d - multiIndexNorm α) = d)
        calc (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) +
              ((d - multiIndexNorm α : ℕ) : ℝ) * (|f.coeff α| / (d : ℝ))
            = ((multiIndexNorm α : ℝ) + ((d - multiIndexNorm α : ℕ) : ℝ)) *
                (|f.coeff α| / (d : ℝ)) := by ring
          _ = (d : ℝ) * (|f.coeff α| / (d : ℝ)) := by rw [hdk]
          _ = |f.coeff α| := mul_div_cancel₀ _ hd_pos.ne'
      have heq_term : ∀ α ∈ deltaEqSet d f,
          (multiIndexNorm α : ℝ) * (|f.coeff α| / (d : ℝ)) = |f.coeff α| := by
        intro α hα
        have heq : multiIndexNorm α = d := (mem_deltaEqSet_iff.mp hα).2
        rw [heq, mul_div_cancel₀ _ hd_pos.ne']
      rw [Finset.sum_congr rfl hlt_term, Finset.sum_congr rfl heq_term,
        ← sum_deltaSet_eq_add d f (fun α ↦ |f.coeff α|)]
    linarith
  obtain ⟨z_min, _, hrho_min⟩ :=
    exists_isMinOn_gpFeasible hd hd_even
      (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) ⟨z, hz_feas⟩
  have hrho_le_real : gpObjective d (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) z_min ≤
      gpObjective d f z := by
    rw [hrho_min, EReal.coe_le_coe_iff] at hr_lam_le_obj
    exact hr_lam_le_obj
  have htr_le_gp : ((trivialBound f (fun _ ↦ 1) : ℝ) : EReal) ≤
      gpLowerBound d (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) := by
    rw [gpLowerBound_def, heval0G, hrho_min, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  exact htr_le_gp.trans (le_sSup (Set.mem_image_of_mem _ hlam_nn))

/-- Hypercube lower-bound comparison: for any even integer `d \ge 2`, polynomial
`f` with `f.totalDegree \le d`, and positive hypercube half-widths `N_i > 0`,
`s(f,\mathbf{g}) \ge f_{\mathrm{tr},\mathbf{N}}`. -/
theorem hypercube_case_part1 {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree ≤ d)
    (N : Fin n → ℝ) (hN : ∀ i : Fin n, 0 < N i) :
    ((trivialBound f N : ℝ) : EReal) ≤ sBound d f (hypercubeG d N) := by
  have hN_ne : ∀ i : Fin n, N i ≠ 0 := fun i ↦ (hN i).ne'
  have htr_eq : trivialBound (scalePoly N f) (fun _ ↦ 1) = trivialBound f N := by
    rw [trivialBound_def, trivialBound_def, eval_zero_scalePoly, deltaPrimeSet_scalePoly hN_ne]
    simp only [one_pow, Finset.prod_const_one, mul_one]
    have hsum : ∑ α ∈ deltaPrimeSet f, |(scalePoly N f).coeff α| =
        ∑ α ∈ deltaPrimeSet f, |f.coeff α| * ∏ i : Fin n, N i ^ α i := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [coeff_scalePoly, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
          pow_nonneg (hN i).le (α i))]
    rw [hsum]
  have hdeg : (scalePoly N f).totalDegree ≤ d := by
    rw [totalDegree_scalePoly hN_ne]
    exact hf
  rw [← htr_eq, ← sBound_hypercubeG_scalePoly d f hN]
  exact hypercube_case_part1_one hd hd_even (scalePoly N f) hdeg

private lemma hypercube_case_part2_one {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree ≤ d)
    (hdiag : ∀ i : Fin n, diagCoeff f d i ≤ 0) :
    sBound d f (hypercubeG d (fun _ ↦ 1)) = ((trivialBound f (fun _ ↦ 1) : ℝ) : EReal) := by
  refine le_antisymm ?_ (hypercube_case_part1_one hd hd_even f hf)
  rw [sBound_def]
  refine sSup_le ?_
  rintro a ⟨lam, hlam, rfl⟩
  dsimp only
  by_cases hne : {z | GPFeasible d (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) z}.Nonempty
  · obtain ⟨z, hz, hrho_min⟩ :=
      exists_isMinOn_gpFeasible hd hd_even (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) hne
    let I₁ : Fin n → Finset (Fin n) := fun i ↦ {i}
    have hI₁_disj : Pairwise (fun i₁ i₂ : Fin n ↦ Disjoint (I₁ i₁) (I₁ i₂)) := by
      intro i₁ i₂ hne
      simp [I₁, hne]
    have hI₁_cov : Finset.univ.biUnion I₁ = Finset.univ := by
      ext i
      simp [I₁]
    have hiff := gpFeasible_gpLagrangian_ellipsoid_iff hd f (fun _ ↦ 1) I₁ hI₁_disj hI₁_cov lam z
    have hg_eq : (fun j ↦ hyperellipsoidG d (fun _ ↦ 1) (I₁ j)) =
        hypercubeG d (fun _ ↦ 1) := rfl
    rw [hg_eq] at hiff
    obtain ⟨hz_nn, hz_zero, hz_ineq, hz_eq⟩ := hiff.mp hz
    have hlam_ge : ∀ i : Fin n, (∑ α ∈ deltaSet d f, z α i) + |diagCoeff f d i| ≤ lam i := by
      intro i
      have hi := hz_ineq i i (Finset.mem_singleton_self i)
      simp only [one_pow, div_one] at hi
      rw [abs_of_nonpos (hdiag i)]
      linarith
    have hlt_bound : ∀ α ∈ deltaLtSet d f,
        |f.coeff α| ≤ (∑ i : Fin n, z α i) + gpSummand d f z α := by
      intro α hα
      have hα_delta : α ∈ deltaSet d f := (mem_deltaLtSet_iff.mp hα).1
      rw [gpSummand_def]
      exact lemma42_part1_of_zero_iff hd_even α (mem_deltaLtSet_iff.mp hα).2 f
        (coeff_ne_zero_of_mem_deltaSet hα_delta) (z α) (hz_nn α hα_delta) (hz_zero α hα_delta)
    have heq_bound : ∀ α ∈ deltaEqSet d f, |f.coeff α| ≤ ∑ i : Fin n, z α i := by
      intro α hα
      have hα_delta : α ∈ deltaSet d f := (mem_deltaEqSet_iff.mp hα).1
      have hd_pos : 0 < d := by omega
      have heq_abs : (|f.coeff α| / (d : ℝ)) ^ d *
          ∏ i : Fin n, (α i : ℝ) ^ α i / z α i ^ α i = 1 := by
        have h1 := hz_eq α hα
        have hprod_pos : 0 < ∏ i : Fin n, (z α i / (α i : ℝ)) ^ α i := by
          refine Finset.prod_pos fun i _ ↦ ?_
          by_cases hαi : α i = 0
          · simp [hαi]
          · have hzi_pos : 0 < z α i :=
              lt_of_le_of_ne (hz_nn α hα_delta i) (fun h ↦ hαi ((hz_zero α hα_delta i).mp h.symm))
            have hαi_pos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hαi)
            positivity
        have hinv : (∏ i : Fin n, (α i : ℝ) ^ α i / z α i ^ α i) =
            (∏ i : Fin n, (z α i / (α i : ℝ)) ^ α i)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [div_pow, inv_div]
        rw [div_pow, Even.pow_abs hd_even, ← div_pow, hinv, ← h1,
          mul_inv_cancel₀ hprod_pos.ne']
      exact lemma42_part2_of_zero_iff hd_pos α (mem_deltaEqSet_iff.mp hα).2 f
        (coeff_ne_zero_of_mem_deltaSet hα_delta) (z α) (hz_nn α hα_delta)
        (hz_zero α hα_delta) heq_abs
    have hdiag_sum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ diagCoeff f d i < 0), |diagCoeff f d i| =
        ∑ i : Fin n, |diagCoeff f d i| := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ diagCoeff f d i < 0) (fun i ↦ |diagCoeff f d i|)]
      have hzero_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ diagCoeff f d i < 0),
          |diagCoeff f d i| = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_filter, not_lt] at hi
        have h0 : diagCoeff f d i = 0 := le_antisymm (hdiag i) hi.2
        rw [h0, abs_zero]
      rw [hzero_tail, add_zero]
    have hsum_lam_obj :
        (∑ α ∈ deltaSet d f, |f.coeff α|) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ diagCoeff f d i < 0), |diagCoeff f d i|) ≤
        (∑ i : Fin n, lam i) + gpObjective d f z := by
      have hswap : (∑ i : Fin n, ∑ α ∈ deltaSet d f, z α i) =
          ∑ α ∈ deltaSet d f, ∑ i : Fin n, z α i := Finset.sum_comm
      have hsplit_z : ∑ α ∈ deltaSet d f, ∑ i : Fin n, z α i =
          (∑ α ∈ deltaLtSet d f, ∑ i : Fin n, z α i) +
          (∑ α ∈ deltaEqSet d f, ∑ i : Fin n, z α i) :=
        sum_deltaSet_eq_add d f (fun α ↦ ∑ i : Fin n, z α i)
      have hsplit_abs : ∑ α ∈ deltaSet d f, |f.coeff α| =
          (∑ α ∈ deltaLtSet d f, |f.coeff α|) + (∑ α ∈ deltaEqSet d f, |f.coeff α|) :=
        sum_deltaSet_eq_add d f (fun α ↦ |f.coeff α|)
      have hlam_sum : (∑ α ∈ deltaSet d f, ∑ i : Fin n, z α i) + ∑ i : Fin n, |diagCoeff f d i| ≤
          ∑ i : Fin n, lam i := by
        rw [← hswap, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hlam_ge i
      rw [hdiag_sum_eq, hsplit_abs]
      rw [hsplit_z] at hlam_sum
      have hlt_sum : ∑ α ∈ deltaLtSet d f, |f.coeff α| ≤
          (∑ α ∈ deltaLtSet d f, ∑ i : Fin n, z α i) + gpObjective d f z := by
        rw [gpObjective_def, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hlt_bound
      have heq_sum : ∑ α ∈ deltaEqSet d f, |f.coeff α| ≤
          ∑ α ∈ deltaEqSet d f, ∑ i : Fin n, z α i :=
        Finset.sum_le_sum heq_bound
      linarith
    have htr_ge : eval 0 f - ∑ i : Fin n, lam i - gpObjective d f z ≤
        trivialBound f (fun _ ↦ 1) := by
      rw [trivialBound_eq_deltaSet_sub_neg_diag hd hd_even hf (fun _ ↦ 1)]
      simp only [one_pow, mul_one, Finset.prod_const_one]
      linarith
    have hd1 : 1 ≤ d := by omega
    have heval0G : eval 0 (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) =
        eval 0 f - ∑ i : Fin n, lam i := by
      simp only [eval_gpLagrangian, hypercubeG_def, eval_zero_hyperellipsoidG hd1, mul_one]
    have hobj_eq : gpObjective d (gpLagrangian f (hypercubeG d (fun _ ↦ 1)) lam) z =
        gpObjective d f z :=
      gpObjective_gpLagrangian_ellipsoid d f (fun _ ↦ 1) I₁ lam z
    rw [hobj_eq] at hrho_min
    rw [gpLowerBound_def, heval0G, hrho_min, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact htr_ge
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [(gpLowerBound_eq_bot_iff hd_even _).mpr hne]
    exact bot_le

/-- Hypercube lower-bound equality: for even `d \ge 2`, `f.totalDegree \le d`, `N_i > 0`, and
`f_{d,i} \le 0` for all `i = 1, \dots, n`, we have
`s(f,\mathbf{g}) = f_{\mathrm{tr},\mathbf{N}}`. -/
theorem hypercube_case_part2 {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree ≤ d)
    (N : Fin n → ℝ) (hN : ∀ i : Fin n, 0 < N i)
    (hdiag : ∀ i : Fin n, diagCoeff f d i ≤ 0) :
    sBound d f (hypercubeG d N) = ((trivialBound f N : ℝ) : EReal) := by
  have hN_ne : ∀ i : Fin n, N i ≠ 0 := fun i ↦ (hN i).ne'
  have htr_eq : trivialBound (scalePoly N f) (fun _ ↦ 1) = trivialBound f N := by
    rw [trivialBound_def, trivialBound_def, eval_zero_scalePoly, deltaPrimeSet_scalePoly hN_ne]
    simp only [one_pow, Finset.prod_const_one, mul_one]
    have hsum : ∑ α ∈ deltaPrimeSet f, |(scalePoly N f).coeff α| =
        ∑ α ∈ deltaPrimeSet f, |f.coeff α| * ∏ i : Fin n, N i ^ α i := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [coeff_scalePoly, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
          pow_nonneg (hN i).le (α i))]
    rw [hsum]
  have hdeg : (scalePoly N f).totalDegree ≤ d := by
    rw [totalDegree_scalePoly hN_ne]
    exact hf
  have hdiag_scale : ∀ i : Fin n, diagCoeff (scalePoly N f) d i ≤ 0 := fun i ↦ by
    rw [diagCoeff_scalePoly]
    exact mul_nonpos_of_nonpos_of_nonneg (hdiag i) (pow_nonneg (hN i).le d)
  rw [← htr_eq, ← sBound_hypercubeG_scalePoly d f hN]
  exact hypercube_case_part2_one hd hd_even (scalePoly N f) hdeg hdiag_scale

/-- Strict-degree equality on a hypercube: for even `d \ge 2`, `N_i > 0`, and
`\deg f < d`, we have `s(f,\mathbf{g}) = f_{\mathrm{tr},\mathbf{N}}`. -/
theorem hypercube_case_part2_of_totalDegree_lt {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree < d)
    (N : Fin n → ℝ) (hN : ∀ i : Fin n, 0 < N i) :
    sBound d f (hypercubeG d N) = ((trivialBound f N : ℝ) : EReal) := by
  refine hypercube_case_part2 hd hd_even f hf.le N hN fun i ↦ ?_
  have h0 : diagCoeff f d i = 0 := by
    by_contra hne0
    have hmem : pureDegIndex d i ∈ f.support := mem_support_iff.mpr hne0
    have hle := mem_support_multiIndexNorm_le hmem
    rw [multiIndexNorm_pureDegIndex] at hle
    omega
  rw [h0]

/-- Strict-inequality example on the interval `[-1, 1]`: for `n = 1`, `f = x_1^2 - x_1`,
`d = 2`, and `N_1 = 1`, we have `f_{\mathrm{tr},\mathbf{N}} = -1` while
`s(f,\mathbf{g}) = f_{\mathrm{gp}} = -1/4`. -/
theorem example_hypercube_strict_gt :
    let f : MvPolynomial (Fin 1) ℝ := X 0 ^ 2 - X 0
    let N : Fin 1 → ℝ := fun _ ↦ 1
    trivialBound f N = -1 ∧
    gpLowerBound 2 f = ((-1 / 4 : ℝ) : EReal) ∧
    sBound 2 f (hypercubeG 2 N) = ((-1 / 4 : ℝ) : EReal) ∧
    ((trivialBound f N : ℝ) : EReal) < sBound 2 f (hypercubeG 2 N) := by
  intro f N
  have hd_even : Even 2 := ⟨1, rfl⟩
  let α : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have hf_eq : f = monomial (Finsupp.single 0 2) 1 + monomial α (-1) := by
    dsimp only [f, α]
    rw [sub_eq_add_neg, X_pow_eq_monomial]
    nth_rw 1 [← pow_one (X 0)]
    rw [X_pow_eq_monomial, ← map_neg]
  have hne_idx : Finsupp.single (0 : Fin 1) 2 ≠ α := fun h ↦ by
    have := DFunLike.congr_fun h 0
    simp [α] at this
  have hcoeff_α : f.coeff α = -1 := by
    simp [hf_eq, hne_idx]
  have hnorm_α : multiIndexNorm α = 1 := by simp [α]
  have hnsq_α : ¬ IsSquare (C (f.coeff α) * monomial α 1 : MvPolynomial (Fin 1) ℝ) := by
    rintro ⟨h, hh⟩
    have hev := congrArg (eval (fun _ : Fin 1 ↦ (1 : ℝ))) hh
    rw [map_mul, map_mul, eval_C, eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one, hcoeff_α] at hev
    simp only [one_pow, mul_one] at hev
    have hsq_nn : 0 ≤ eval (fun _ : Fin 1 ↦ (1 : ℝ)) h * eval (fun _ : Fin 1 ↦ (1 : ℝ)) h :=
      mul_self_nonneg _
    linarith
  have hα_prime : α ∈ deltaPrimeSet f :=
    mem_deltaPrimeSet_iff.mpr ⟨by omega, hnsq_α⟩
  have hprime_eq : deltaPrimeSet f = {α} := by
    ext β
    rw [Finset.mem_singleton]
    refine ⟨fun hβ ↦ ?_, fun h ↦ h ▸ hα_prime⟩
    obtain ⟨_, hnsqβ⟩ := mem_deltaPrimeSet_iff.mp hβ
    have hsupp : β ∈ f.support := by
      rw [mem_support_iff]
      intro h0
      apply hnsqβ
      rw [h0, map_zero, zero_mul]
      exact ⟨0, by simp⟩
    have hsub : f.support ⊆ {Finsupp.single 0 2, α} := by
      rw [hf_eq]
      exact support_add.trans (Finset.union_subset
        (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp)))
        (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))))
    have hmem := hsub hsupp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exfalso
      apply hnsqβ
      have hc2 : f.coeff (Finsupp.single 0 2) = 1 := by
        simp [hf_eq, hne_idx.symm]
      rw [hc2, map_one, one_mul]
      exact ⟨X 0, by rw [← sq, X_pow_eq_monomial]⟩
    · rfl
  have heval0 : eval 0 f = 0 := by simp [f]
  have htr : trivialBound f N = -1 := by
    rw [trivialBound_def, heval0, hprime_eq, Finset.sum_singleton, hcoeff_α]
    norm_num [N]
  have hdelta_eq : deltaSet 2 f = {α} := by
    ext β
    rw [Finset.mem_singleton, mem_deltaSet_iff, mem_omegaSet_iff]
    refine ⟨fun ⟨⟨hc, _, h0, hpure⟩, hnsq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hsupp : β ∈ f.support := mem_support_iff.mpr hc
      have hsub : f.support ⊆ {Finsupp.single 0 2, α} := by
        rw [hf_eq]
        exact support_add.trans (Finset.union_subset
          (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp)))
          (support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))))
      have hmem := hsub hsupp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl (hpure 0)
      · rfl
    · rw [h]
      refine ⟨⟨by rw [hcoeff_α]; norm_num, by rw [hnorm_α]; decide, fun h0 ↦ by
        have := DFunLike.congr_fun h0 0
        simp [α] at this, fun i hi ↦ ?_⟩, hnsq_α⟩
      fin_cases i
      exact hne_idx hi.symm
  have hdeg_f : f.totalDegree ≤ 2 := by
    dsimp [f]
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simp)
    · have hneg_eq : -(X 0 : MvPolynomial (Fin 1) ℝ) = C (-1) * X 0 := by simp
      rw [hneg_eq]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, ← pow_one (X 0), X_pow_eq_monomial]
      rw [totalDegree_monomial _ (one_ne_zero : (1 : ℝ) ≠ 0)]
      change multiIndexNorm (Finsupp.single (0 : Fin 1) 1) ≤ 2
      simp
  have hdeg_g : ∀ i : Fin 1, (hypercubeG 2 N i).totalDegree ≤ 2 := fun i ↦
    totalDegree_hyperellipsoidG_le 2 N {i}
  let x_min : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hx_mem : x_min ∈ MvPolynomial.basicClosedSet (Set.range (hypercubeG 2 N)) := by
    rw [mem_basicClosedSet_range_iff]
    intro i
    fin_cases i
    simp [hypercubeG_eq, N, x_min]
    norm_num
  have heval_min : eval x_min f = -1 / 4 := by
    simp [f, x_min]
    norm_num
  have hs_le : sBound 2 f (hypercubeG 2 N) ≤ ((-1 / 4 : ℝ) : EReal) := by
    have h1 := sBound_le_polyInf (by decide) hd_even hdeg_f hdeg_g
    have h2 : polyInf f (hypercubeG 2 N) ≤ (eval x_min f : EReal) := by
      rw [polyInf_def]
      exact sInf_le (Set.mem_image_of_mem _ hx_mem)
    rw [heval_min] at h2
    exact h1.trans h2
  have hgp_le_s : gpLowerBound 2 f ≤ sBound 2 f (hypercubeG 2 N) := by
    rw [sBound_def]
    have hmem : gpLowerBound 2 (gpLagrangian f (hypercubeG 2 N) 0) ∈
        (fun lam : Fin 1 → ℝ ↦ gpLowerBound 2 (gpLagrangian f (hypercubeG 2 N) lam)) ''
          {lam : Fin 1 → ℝ | ∀ j, 0 ≤ lam j} :=
      ⟨0, fun _ ↦ le_rfl, rfl⟩
    have hlag0 : gpLagrangian f (hypercubeG 2 N) 0 = f := by
      simp [gpLagrangian_def]
    rw [hlag0] at hmem
    exact le_sSup hmem
  let z_feas : (Fin 1 →₀ ℕ) → Fin 1 → ℝ := fun _ _ ↦ 1
  have hz_feas : GPFeasible 2 f z_feas := by
    rw [gpFeasible_iff]
    refine ⟨fun _ _ _ ↦ by norm_num [z_feas], fun β hβ i ↦ ?_, fun i ↦ ?_, fun β hβ ↦ ?_⟩
    · rw [hdelta_eq, Finset.mem_singleton] at hβ
      fin_cases i
      subst hβ
      simp [z_feas, α]
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      rw [hdelta_eq, Finset.sum_singleton]
      have hdiag : diagCoeff f 2 0 = 1 := by
        simp [hf_eq, hne_idx.symm]
      rw [hdiag]
    · rw [mem_deltaEqSet_iff, hdelta_eq, Finset.mem_singleton] at hβ
      rcases hβ with ⟨rfl, h2⟩
      exact absurd h2 (by rw [hnorm_α]; decide)
  have hobj_feas : gpObjective 2 f z_feas = 1 / 4 := by
    have hlt_eq : deltaLtSet 2 f = {α} := by
      ext β
      rw [mem_deltaLtSet_iff, hdelta_eq, Finset.mem_singleton]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, hnorm_α]; decide⟩⟩
    rw [gpObjective_def, hlt_eq, Finset.sum_singleton, gpSummand_def, hnorm_α, hcoeff_α]
    simp [z_feas, α]
    norm_num
  have hgp_ge : ((-1 / 4 : ℝ) : EReal) ≤ gpLowerBound 2 f := by
    obtain ⟨z_min, _, hrho_min⟩ := exists_isMinOn_gpFeasible (by decide) hd_even f ⟨z_feas, hz_feas⟩
    have hrho_le : gpRho 2 f ≤ (gpObjective 2 f z_feas : EReal) := by
      rw [gpRho_def]
      exact sInf_le (Set.mem_image_of_mem _ hz_feas)
    rw [hrho_min, hobj_feas, EReal.coe_le_coe_iff] at hrho_le
    rw [gpLowerBound_def, heval0, hrho_min, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  have hgp_eq : gpLowerBound 2 f = ((-1 / 4 : ℝ) : EReal) :=
    le_antisymm (hgp_le_s.trans hs_le) hgp_ge
  have hs_eq : sBound 2 f (hypercubeG 2 N) = ((-1 / 4 : ℝ) : EReal) :=
    le_antisymm hs_le (hgp_ge.trans hgp_le_s)
  refine ⟨htr, hgp_eq, hs_eq, ?_⟩
  rw [htr, hs_eq, EReal.coe_lt_coe_iff]
  norm_num

/-- Partition refinement monotonicity: for even `d \ge 2`, any polynomial `f`, `0 < N_i`, and
disjoint covers `I_1, \dots, I_\ell` and `J_1, \dots, J_m` of `Finset.univ` with `I` finer than
`J`, we have `s(f,\mathbf{g}) \le s(f,\mathbf{h})`. -/
theorem remark43_part1 {l m d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ)
    (N : Fin n → ℝ) (hN : ∀ i : Fin n, 0 < N i)
    (I : Fin l → Finset (Fin n)) (J : Fin m → Finset (Fin n))
    (hI_disj : Pairwise (fun p₁ p₂ : Fin l ↦ Disjoint (I p₁) (I p₂)))
    (hI_cov : Finset.univ.biUnion I = Finset.univ)
    (hJ_disj : Pairwise (fun q₁ q₂ : Fin m ↦ Disjoint (J q₁) (J q₂)))
    (hJ_cov : Finset.univ.biUnion J = Finset.univ)
    (hfiner : ∀ p : Fin l, ∃ q : Fin m, I p ⊆ J q) :
    sBound d f (fun p ↦ hyperellipsoidG d N (I p)) ≤
      sBound d f (fun q ↦ hyperellipsoidG d N (J q)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  let g : Fin l → MvPolynomial (Fin n) ℝ := fun p ↦ hyperellipsoidG d N (I p)
  let h : Fin m → MvPolynomial (Fin n) ℝ := fun q ↦ hyperellipsoidG d N (J q)
  let φ : Fin l → Fin m := fun p ↦ Classical.choose (hfiner p)
  have hφ : ∀ p : Fin l, I p ⊆ J (φ p) := fun p ↦ Classical.choose_spec (hfiner p)
  rw [sBound_def, sBound_def]
  refine sSup_le ?_
  rintro a ⟨lam, hlam, rfl⟩
  dsimp only
  let μ : Fin m → ℝ := fun q ↦ ∑ p ∈ Finset.univ.filter (fun p ↦ φ p = q), lam p
  have hμ_nn : ∀ q : Fin m, 0 ≤ μ q := fun q ↦
    Finset.sum_nonneg fun p _ ↦ hlam p
  have hsum_μ : ∑ q : Fin m, μ q = ∑ p : Fin l, lam p :=
    Finset.sum_fiberwise Finset.univ φ lam
  have hgp_le : gpLowerBound d (gpLagrangian f g lam) ≤ gpLowerBound d (gpLagrangian f h μ) := by
    by_cases hne : {z | GPFeasible d (gpLagrangian f g lam) z}.Nonempty
    · obtain ⟨z, hz⟩ := hne
      have hz' := (gpFeasible_gpLagrangian_ellipsoid_iff hd f N I hI_disj hI_cov lam z).mp hz
      have hz_h : GPFeasible d (gpLagrangian f h μ) z := by
        rw [gpFeasible_gpLagrangian_ellipsoid_iff hd f N J hJ_disj hJ_cov μ z]
        refine ⟨hz'.1, hz'.2.1, fun q i hi ↦ ?_, hz'.2.2.2⟩
        have hi_mem : i ∈ Finset.univ.biUnion I := hI_cov ▸ Finset.mem_univ i
        rw [Finset.mem_biUnion] at hi_mem
        obtain ⟨p, _, hip⟩ := hi_mem
        have hiJ : i ∈ J (φ p) := hφ p hip
        have hq_eq : φ p = q := by
          by_contra hne_q
          exact Finset.disjoint_left.mp (hJ_disj hne_q) hiJ hi
        have hlam_le_μ : lam p ≤ μ q := by
          dsimp [μ]
          exact Finset.single_le_sum (fun p' _ ↦ hlam p')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hq_eq⟩)
        have hNd_pos : 0 < N i ^ d := pow_pos (hN i) d
        have hdiv_le : lam p / N i ^ d ≤ μ q / N i ^ d :=
          div_le_div_of_nonneg_right hlam_le_μ hNd_pos.le
        exact (hz'.2.2.1 p i hip).trans (add_le_add_right hdiv_le _)
      obtain ⟨zG, hzG, hrhoG⟩ := exists_isMinOn_gpFeasible hd hd_even (gpLagrangian f g lam) ⟨z, hz⟩
      obtain ⟨zH, hzH, hrhoH⟩ :=
        exists_isMinOn_gpFeasible hd hd_even (gpLagrangian f h μ) ⟨z, hz_h⟩
      have hzG_h : GPFeasible d (gpLagrangian f h μ) zG := by
        have hz'' := (gpFeasible_gpLagrangian_ellipsoid_iff hd f N I hI_disj hI_cov lam zG).mp hzG
        rw [gpFeasible_gpLagrangian_ellipsoid_iff hd f N J hJ_disj hJ_cov μ zG]
        refine ⟨hz''.1, hz''.2.1, fun q i hi ↦ ?_, hz''.2.2.2⟩
        have hi_mem : i ∈ Finset.univ.biUnion I := hI_cov ▸ Finset.mem_univ i
        rw [Finset.mem_biUnion] at hi_mem
        obtain ⟨p, _, hip⟩ := hi_mem
        have hiJ : i ∈ J (φ p) := hφ p hip
        have hq_eq : φ p = q := by
          by_contra hne_q
          exact Finset.disjoint_left.mp (hJ_disj hne_q) hiJ hi
        have hlam_le_μ : lam p ≤ μ q := by
          dsimp [μ]
          exact Finset.single_le_sum (fun p' _ ↦ hlam p')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hq_eq⟩)
        have hNd_pos : 0 < N i ^ d := pow_pos (hN i) d
        exact (hz''.2.2.1 p i hip).trans
          (add_le_add_right (div_le_div_of_nonneg_right hlam_le_μ hNd_pos.le) _)
      have hrho_le : gpObjective d (gpLagrangian f h μ) zH ≤
          gpObjective d (gpLagrangian f g lam) zG := by
        have hle : gpRho d (gpLagrangian f h μ) ≤
            (gpObjective d (gpLagrangian f h μ) zG : EReal) := by
          rw [gpRho_def]
          exact sInf_le (Set.mem_image_of_mem _ hzG_h)
        rw [hrhoH, EReal.coe_le_coe_iff] at hle
        have hobjG : gpObjective d (gpLagrangian f g lam) zG = gpObjective d f zG :=
          gpObjective_gpLagrangian_ellipsoid d f N I lam zG
        have hobjH : gpObjective d (gpLagrangian f h μ) zG = gpObjective d f zG :=
          gpObjective_gpLagrangian_ellipsoid d f N J μ zG
        rw [hobjH] at hle
        rw [hobjG]
        exact hle
      have hev0G : eval 0 (gpLagrangian f g lam) = eval 0 f - ∑ p, lam p := by
        simp only [eval_gpLagrangian, g, eval_zero_hyperellipsoidG hd1, mul_one]
      have hev0H : eval 0 (gpLagrangian f h μ) = eval 0 f - ∑ q, μ q := by
        simp only [eval_gpLagrangian, h, eval_zero_hyperellipsoidG hd1, mul_one]
      rw [gpLowerBound_def, gpLowerBound_def, hev0G, hev0H, hrhoG, hrhoH,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, hsum_μ]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [(gpLowerBound_eq_bot_iff hd_even _).mpr hne]
      exact bot_le
  exact hgp_le.trans (le_sSup (Set.mem_image_of_mem _ hμ_nn))

/-- Rescaling comparison for `1 \le n`: comparing the single hyperellipsoid
`h_1(x) = 1 - \sum_{i=1}^n (x_i / N_i)^d` with the `n`-tuple
`i_j(x) = \frac{1}{n} - (x_j / N_j)^d` (`j = 1, \dots, n`) satisfies
`s(f,\mathbf{h}) \le s(f,\mathbf{i})`. -/
theorem remark43_part2 (hn : 1 ≤ n) (d : ℕ) (f : MvPolynomial (Fin n) ℝ) (N : Fin n → ℝ) :
    let h_single : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ ↦ hyperellipsoidG d N Finset.univ
    let i_scaled : Fin n → MvPolynomial (Fin n) ℝ :=
      fun j ↦ C (1 / (n : ℝ)) - C ((N j)⁻¹ ^ d) * X j ^ d
    sBound d f h_single ≤ sBound d f i_scaled := by
  intro h_single i_scaled
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [sBound_def, sBound_def]
  refine sSup_le ?_
  rintro a ⟨lam, hlam, rfl⟩
  dsimp only
  let μ : Fin n → ℝ := fun _ ↦ lam 0
  have hμ_nn : ∀ j : Fin n, 0 ≤ μ j := fun _ ↦ hlam 0
  have hsum_i : ∑ j : Fin n, i_scaled j = 1 - ∑ j : Fin n, C ((N j)⁻¹ ^ d) * X j ^ d := by
    simp only [i_scaled, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← map_natCast C n, ← map_mul, mul_one_div_cancel hn_pos.ne', map_one,
      Finset.sum_neg_distrib]
  have hlag_eq : gpLagrangian f h_single lam = gpLagrangian f i_scaled μ := by
    rw [gpLagrangian_def, gpLagrangian_def]
    congr 1
    have hμ_sum : ∑ j : Fin n, C (μ j) * i_scaled j = C (lam 0) * ∑ j : Fin n, i_scaled j := by
      simp only [μ, ← Finset.mul_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h_single,
      hyperellipsoidG_def, hμ_sum, hsum_i]
  rw [hlag_eq]
  exact le_sSup (Set.mem_image_of_mem _ hμ_nn)

/-- Combined partition and rescaling chain: for `1 \le n`, even `d \ge 2`, `f.totalDegree \le d`,
`0 < N_i`, and any disjoint cover `I_1, \dots, I_m` of `Finset.univ`, one has
`s(f,\mathbf{g}) \le s(f,\mathbf{h}) \le s(f,\mathbf{i})`, together with the hypercube bounds
`f_{\mathrm{tr},\mathbf{N}} \le s(f,\mathrm{hypercubeG}\,d\,\mathbf{N})` and
`f_{\mathrm{tr},\mathbf{N}/n^{1/d}} \le s(f,\mathbf{i})`, with equality when
`f_{d,i} \le 0` for all `i = 1, \dots, n`. -/
theorem remark43_part3 {m d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d)
    (f : MvPolynomial (Fin n) ℝ) (hf : f.totalDegree ≤ d)
    (N : Fin n → ℝ) (hN : ∀ i : Fin n, 0 < N i)
    (I : Fin m → Finset (Fin n))
    (hI_disj : Pairwise (fun j₁ j₂ : Fin m ↦ Disjoint (I j₁) (I j₂)))
    (hI_cov : Finset.univ.biUnion I = Finset.univ) :
    let g : Fin m → MvPolynomial (Fin n) ℝ := fun j ↦ hyperellipsoidG d N (I j)
    let h_single : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ ↦ hyperellipsoidG d N Finset.univ
    let i_scaled : Fin n → MvPolynomial (Fin n) ℝ :=
      fun j ↦ C (1 / (n : ℝ)) - C ((N j)⁻¹ ^ d) * X j ^ d
    let N_scaled : Fin n → ℝ := fun j ↦ N j / (n : ℝ) ^ (1 / (d : ℝ))
    sBound d f g ≤ sBound d f h_single ∧
    sBound d f h_single ≤ sBound d f i_scaled ∧
    ((trivialBound f N : ℝ) : EReal) ≤ sBound d f (hypercubeG d N) ∧
    ((∀ i : Fin n, diagCoeff f d i ≤ 0) →
      sBound d f (hypercubeG d N) = ((trivialBound f N : ℝ) : EReal)) ∧
    ((trivialBound f N_scaled : ℝ) : EReal) ≤ sBound d f i_scaled ∧
    ((∀ i : Fin n, diagCoeff f d i ≤ 0) →
      sBound d f i_scaled = ((trivialBound f N_scaled : ℝ) : EReal)) := by
  intro g h_single i_scaled N_scaled
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hN_scaled_pos : ∀ j : Fin n, 0 < N_scaled j := fun j ↦
    div_pos (hN j) (Real.rpow_pos_of_pos hn_pos _)
  have hs_scaled_eq : sBound d f i_scaled = sBound d f (hypercubeG d N_scaled) := by
    have hi_term : ∀ j : Fin n, (N_scaled j)⁻¹ ^ d = (n : ℝ) * (N j)⁻¹ ^ d := by
      intro j
      have hrpow_d : ((n : ℝ) ^ (1 / (d : ℝ))) ^ d = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_pos.ne',
          Real.rpow_one]
      dsimp [N_scaled]
      rw [inv_div, div_pow, hrpow_d, inv_pow, div_eq_mul_inv, mul_comm]
    have hlag_eq : ∀ μ : Fin n → ℝ,
        gpLagrangian f i_scaled μ =
          gpLagrangian f (hypercubeG d N_scaled) (fun j ↦ μ j / (n : ℝ)) := by
      intro μ
      rw [gpLagrangian_def, gpLagrangian_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [i_scaled]
      rw [hypercubeG_eq, hi_term j]
      have hc1 : μ j * (1 / (n : ℝ)) = μ j / (n : ℝ) := by ring
      have hc2 : (μ j / (n : ℝ)) * ((n : ℝ) * (N j)⁻¹ ^ d) = μ j * (N j)⁻¹ ^ d := by
        rw [← mul_assoc, div_mul_cancel₀ _ hn_pos.ne']
      calc C (μ j) * (C (1 / (n : ℝ)) - C ((N j)⁻¹ ^ d) * X j ^ d)
          = C (μ j * (1 / (n : ℝ))) - C (μ j * (N j)⁻¹ ^ d) * X j ^ d := by
            rw [mul_sub, ← map_mul, ← mul_assoc, ← map_mul]
        _ = C (μ j / (n : ℝ)) - C ((μ j / (n : ℝ)) * ((n : ℝ) * (N j)⁻¹ ^ d)) * X j ^ d := by
            rw [hc1, hc2]
        _ = C (μ j / (n : ℝ)) * (1 - C ((n : ℝ) * (N j)⁻¹ ^ d) * X j ^ d) := by
            rw [mul_sub, mul_one, map_mul (C : ℝ →+* MvPolynomial (Fin n) ℝ), mul_assoc]
    rw [sBound_def, sBound_def]
    congr 1
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨μ, hμ, rfl⟩
      refine ⟨fun j ↦ μ j / (n : ℝ), fun j ↦ div_nonneg (hμ j) hn_pos.le, ?_⟩
      dsimp only
      rw [hlag_eq μ]
    · rintro ⟨lam, hlam, rfl⟩
      refine ⟨fun j ↦ lam j * (n : ℝ), fun j ↦ mul_nonneg (hlam j) hn_pos.le, ?_⟩
      have hdiv : (fun j ↦ lam j * (n : ℝ) / (n : ℝ)) = lam := by
        ext j
        exact mul_div_cancel_right₀ (lam j) hn_pos.ne'
      dsimp only
      rw [hlag_eq (fun j ↦ lam j * (n : ℝ)), hdiv]
  refine ⟨?_, remark43_part2 hn d f N,
    hypercube_case_part1 hd hd_even f hf N hN,
    fun hdiag ↦ hypercube_case_part2 hd hd_even f hf N hN hdiag,
    ?_, fun hdiag ↦ ?_⟩
  · refine remark43_part1 hd hd_even f N hN I (fun _ ↦ Finset.univ) hI_disj hI_cov ?_ ?_ ?_
    · intro q₁ q₂ hne
      exact absurd (Subsingleton.elim q₁ q₂) hne
    · simp
    · intro p
      exact ⟨0, Finset.subset_univ (I p)⟩
  · rw [hs_scaled_eq]
    exact hypercube_case_part1 hd hd_even f hf N_scaled hN_scaled_pos
  · rw [hs_scaled_eq]
    exact hypercube_case_part2 hd hd_even f hf N_scaled hN_scaled_pos hdiag

end HypercubeTheoremAndRemarks

end Papers.arxiv_2510_03105

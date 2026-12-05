module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.Prelim

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dirichlet Form Comparison for Davies Generators

This module formalizes the commutator decomposition (`prop:commutator decomposition`, together with
the Case-1 counterexample for the $\rho^{1/2}\phi\rho^{1/2}$ exponent typo), the trace inequality
(`prop:crucial trace inequality`), the Hermitianization construction (`eq:hermitianization of f`),
and the Dirichlet form comparison theorem (`thm:comparison of dirichlet forms`) for
`arXiv:2510.07267v1` inside `namespace Papers.arxiv_2510_07267`.

## Main declarations

- `Papers.arxiv_2510_07267.prop_commutator_decomposition`: commutator KMS-norm expansion with
  $\tilde{\phi} = \rho^{1/4}\phi\rho^{1/4}$.
- `Papers.arxiv_2510_07267.commutator_decomposition_half_pow_counterexample`: `Fin 2` Pauli
  counterexample showing the literal statement with $\rho^{1/2}\phi\rho^{1/2}$ fails (`4 ≠ 2`).
- `Papers.arxiv_2510_07267.prop_crucial_trace_inequality`: singular-value trace inequality
  $\mathrm{Re}\,\mathrm{tr}(A f B^\dag f^\dag + B f^\dag A^\dag f) \le
  \mathrm{Re}\,\mathrm{tr}(A g A^\dag g + B h B^\dag h)$.
- `Papers.arxiv_2510_07267.hermitianizationG`, `Papers.arxiv_2510_07267.hermitianizationH`:
  Hermitianized $V_0$ observables $g = e^{\beta\omega/4}(f f^\dag)^{1/2}$ and
  $h = e^{-\beta\omega/4}(f^\dag f)^{1/2}$.
- `Papers.arxiv_2510_07267.thm_comparison_of_dirichlet_forms`:
  $\mathcal{E}_{\mathcal{L}}(g) + \mathcal{E}_{\mathcal{L}}(h) \le 2\mathcal{E}_{\mathcal{L}}(f)$
  for $f \in V_\omega$.

## Source correspondence

Corresponds to `general_comparison_theorem.tex` lines 5--154
(`eq:hermitianization of f`, `thm:comparison of dirichlet forms`, `prop:commutator decomposition`,
and `prop:crucial trace inequality`).

## Formalization Notes

1. `prop:commutator decomposition` (`general_comparison_theorem.tex:20`) writes
   $\tilde{\phi} := \rho^{1/2}\phi\rho^{1/2}$ in the proposition statement, whereas the proof and
   downstream application (`thm:comparison of dirichlet forms`) use
   $\tilde{\phi} := \rho^{1/4}\phi\rho^{1/4}$. Formalized with $\rho^{1/4}\phi\rho^{1/4}$ in
   `prop_commutator_decomposition`, paired with the counterexample
   `commutator_decomposition_half_pow_counterexample` for $\rho^{1/2}\phi\rho^{1/2}$.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_07267

section CommutatorDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma bohrProj_mul_gibbsPow {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β m ω : ℝ)
    (S : Matrix ι ι ℂ) :
    bohrProj H ω S * gibbsPow H β m =
      (Real.exp (β * m * ω) : ℂ) • (gibbsPow H β m * bohrProj H ω S) := by
  rw [gibbsPow_mul_eq_smul_mul_gibbsPow hH β m ω (bohrProj_mem_subspaceV H ω S), smul_smul,
    ← Complex.ofReal_mul, ← Real.exp_add]
  have h0 : β * m * ω + -β * m * ω = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]

/-- Complex KMS-inner-product trace expansion for `[bohrProj H ωtilde S, φ]` in terms of
$\tilde{\phi} = \rho^{1/4} \phi \rho^{1/4}$ (`prop:commutator decomposition`). -/
lemma kmsInner_commutator_bohrProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β ωtilde : ℝ)
    (S φ : Matrix ι ι ℂ) :
    let Sω := bohrProj H ωtilde S
    let φtilde := gibbsPow H β (1 / 4) * φ * gibbsPow H β (1 / 4)
    kmsInner H β (Sω * φ - φ * Sω) (Sω * φ - φ * Sω) =
      (Real.exp (-β * ωtilde / 2) : ℂ) * (Sω * φtilde * φtildeᴴ * Sωᴴ).trace +
        (Real.exp (β * ωtilde / 2) : ℂ) * (Sωᴴ * φtildeᴴ * φtilde * Sω).trace -
        (Sω * φtilde * Sωᴴ * φtildeᴴ).trace -
        (Sω * φtildeᴴ * Sωᴴ * φtilde).trace := by
  intro Sω φtilde
  let ρ4 := gibbsPow H β (1 / 4)
  have hSω : Sω ∈ subspaceV H ωtilde := bohrProj_mem_subspaceV H ωtilde S
  have hleft : ρ4 * Sω = (Real.exp (-β * ωtilde / 4) : ℂ) • (Sω * ρ4) := by
    have h := gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 4) ωtilde hSω
    have hexp : -β * (1 / 4) * ωtilde = -β * ωtilde / 4 := by ring
    rwa [hexp] at h
  have hright : Sω * ρ4 = (Real.exp (β * ωtilde / 4) : ℂ) • (ρ4 * Sω) := by
    have h := bohrProj_mul_gibbsPow hH β (1 / 4) ωtilde S
    have hexp : β * (1 / 4) * ωtilde = β * ωtilde / 4 := by ring
    rwa [hexp] at h
  let c₁ : ℝ := Real.exp (-β * ωtilde / 4)
  let c₂ : ℝ := Real.exp (β * ωtilde / 4)
  let X : Matrix ι ι ℂ := Sω * φtilde
  let Y : Matrix ι ι ℂ := φtilde * Sω
  have hsand : ρ4 * (Sω * φ - φ * Sω) * ρ4 = (c₁ : ℂ) • X - (c₂ : ℂ) • Y := by
    have ht1 : ρ4 * Sω * (φ * ρ4) = (c₁ : ℂ) • X := by
      rw [hleft, Matrix.smul_mul]; simp only [c₁, X, φtilde, ρ4, Matrix.mul_assoc]
    have ht2 : ρ4 * φ * (Sω * ρ4) = (c₂ : ℂ) • Y := by
      rw [hright, Matrix.mul_smul]; simp only [c₂, Y, φtilde, ρ4, Matrix.mul_assoc]
    calc ρ4 * (Sω * φ - φ * Sω) * ρ4
        = ρ4 * Sω * (φ * ρ4) - ρ4 * φ * (Sω * ρ4) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (c₁ : ℂ) • X - (c₂ : ℂ) • Y := by rw [ht1, ht2]
  have hsandH : (ρ4 * (Sω * φ - φ * Sω) * ρ4)ᴴ = (c₁ : ℂ) • Xᴴ - (c₂ : ℂ) • Yᴴ := by
    rw [hsand, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hc11 : (c₁ : ℂ) * (c₁ : ℂ) = (Real.exp (-β * ωtilde / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hc22 : (c₂ : ℂ) * (c₂ : ℂ) = (Real.exp (β * ωtilde / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hc12 : (c₁ : ℂ) * (c₂ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -β * ωtilde / 4 + β * ωtilde / 4 = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one]
  have ht1 : (X * Xᴴ).trace = (Sω * φtilde * φtildeᴴ * Sωᴴ).trace := by
    simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have ht2 : (Y * Yᴴ).trace = (Sωᴴ * φtildeᴴ * φtilde * Sω).trace := by
    rw [Matrix.trace_mul_comm Y Yᴴ]
    simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have ht3 : (X * Yᴴ).trace = (Sω * φtilde * Sωᴴ * φtildeᴴ).trace := by
    simp only [X, Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have ht4 : (Y * Xᴴ).trace = (Sω * φtildeᴴ * Sωᴴ * φtilde).trace := by
    simp only [Y, X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm φtilde]
    simp only [Matrix.mul_assoc]
  rw [kmsInner_eq_trace_quarter hH β, hsand]
  conv_lhs => arg 1; arg 2; rw [← hsand, hsandH]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [ht1, ht2, ht3, ht4]
  have h1 : (c₁ : ℂ) * ((c₁ : ℂ) * (Sω * φtilde * φtildeᴴ * Sωᴴ).trace -
      (c₂ : ℂ) * (Sω * φtildeᴴ * Sωᴴ * φtilde).trace) -
      (c₂ : ℂ) * ((c₁ : ℂ) * (Sω * φtilde * Sωᴴ * φtildeᴴ).trace -
      (c₂ : ℂ) * (Sωᴴ * φtildeᴴ * φtilde * Sω).trace) =
      ((c₁ : ℂ) * (c₁ : ℂ)) * (Sω * φtilde * φtildeᴴ * Sωᴴ).trace +
        ((c₂ : ℂ) * (c₂ : ℂ)) * (Sωᴴ * φtildeᴴ * φtilde * Sω).trace -
        ((c₁ : ℂ) * (c₂ : ℂ)) * (Sω * φtilde * Sωᴴ * φtildeᴴ).trace -
        ((c₁ : ℂ) * (c₂ : ℂ)) * (Sω * φtildeᴴ * Sωᴴ * φtilde).trace := by ring
  rw [h1, hc11, hc22, hc12]
  simp only [one_mul, φtilde]

/-- Commutator KMS-norm expansion (`prop:commutator decomposition`, Case-1 erratum repair using
$\tilde{\phi} := \rho^{1/4} \phi \rho^{1/4}$). -/
theorem prop_commutator_decomposition {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β ωtilde : ℝ)
    (S φ : Matrix ι ι ℂ) :
    let Sω := bohrProj H ωtilde S
    let φtilde := gibbsPow H β (1 / 4) * φ * gibbsPow H β (1 / 4)
    kmsNormSq H β (Sω * φ - φ * Sω) =
      Real.exp (-β * ωtilde / 2) * (Sω * φtilde * φtildeᴴ * Sωᴴ).trace.re +
        Real.exp (β * ωtilde / 2) * (Sωᴴ * φtildeᴴ * φtilde * Sω).trace.re -
        (Sω * φtilde * Sωᴴ * φtildeᴴ).trace.re -
        (Sω * φtildeᴴ * Sωᴴ * φtilde).trace.re := by
  dsimp only
  rw [kmsNormSq_def, kmsInner_commutator_bohrProj hH β ωtilde S φ]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Counterexample on `Fin 2` ($n = 1$ qubit, $H = 0$, $\beta = 0$, $\tilde{\omega} = 0$,
$S = X$, $\phi = Z$) showing that the literal statement of `prop:commutator decomposition` with
$\tilde{\phi}_{\mathrm{bad}} = \rho^{1/2}\phi\rho^{1/2}$ fails (`4 ≠ 2`). -/
theorem commutator_decomposition_half_pow_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 0
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
    let φ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1
    let Sω := bohrProj H 0 S
    let φ_bad := gibbsPow H 0 (1 / 2) * φ * gibbsPow H 0 (1 / 2)
    let rhs := Real.exp (-0 * 0 / 2) * (Sω * φ_bad * φ_badᴴ * Sωᴴ).trace.re +
      Real.exp (0 * 0 / 2) * (Sωᴴ * φ_badᴴ * φ_bad * Sω).trace.re -
      (Sω * φ_bad * Sωᴴ * φ_badᴴ).trace.re -
      (Sω * φ_badᴴ * Sωᴴ * φ_bad).trace.re
    H.IsHermitian ∧ kmsNormSq H 0 (Sω * φ - φ * Sω) = 4 ∧ rhs = 2 ∧
      kmsNormSq H 0 (Sω * φ - φ * Sω) ≠ rhs := by
  intro H S φ Sω φ_bad rhs
  have hH : H.IsHermitian := Matrix.isHermitian_zero
  have hSω : Sω = S := by
    have hS0 : S ∈ subspaceV H 0 :=
      (mem_subspaceV_zero_iff_commute hH S).mpr (by simp [H, Commute, SemiconjBy])
    exact bohrProj_subspaceV hS0
  have hZ : gibbsPartition H 0 = 2 := by
    rw [gibbsPartition_def, smul_zero, neg_zero, NormedSpace.exp_zero, Matrix.trace_one]
    norm_num
  have hpow : ∀ m : ℝ,
      gibbsPow H 0 m = (((2 : ℝ) ^ (-m) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun m ↦ by
      rw [gibbsPow_def, hZ, mul_zero, zero_smul, neg_zero, NormedSpace.exp_zero, Complex.coe_smul]
  have hpow2_sq : (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num [Real.rpow_neg_one]
  have hφ_bad : φ_bad = (1 / 2 : ℂ) • φ := by
    simp only [φ_bad, hpow (1 / 2), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, hpow2_sq]
  have hS_herm : Sᴴ = S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hφ_herm : φᴴ = φ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ]
  have hSS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  have hφφ : φ * φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, Matrix.mul_apply]
  have hSφSφ : S * φ * S * φ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, φ, Matrix.mul_apply]
  have hLHS : kmsNormSq H 0 (Sω * φ - φ * Sω) = 4 := by
    rw [kmsNormSq_def, kmsInner_def, hSω, hpow (1 / 2)]
    have hcomm : (S * φ - φ * S) * (S * φ - φ * S)ᴴ = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hsubH : (S * φ - φ * S)ᴴ = φ * S - S * φ := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hS_herm, hφ_herm]
      rw [hsubH]
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, φ, Matrix.mul_apply] <;> norm_num
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [hpow2_sq, hcomm, smul_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    norm_num
  have hRHS : rhs = 2 := by
    have hstar2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    simp only [rhs, hSω, hφ_bad, hS_herm, hφ_herm, neg_zero, mul_zero, zero_div, Real.exp_zero,
      one_mul, Matrix.conjTranspose_smul, Complex.star_def, map_div₀, map_one, hstar2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have h1 : (S * (φ * (φ * S))).trace = 2 := by
      rw [← Matrix.mul_assoc φ φ S, hφφ, Matrix.one_mul, hSS, Matrix.trace_one]; norm_num
    have h2 : (S * (φ * (S * φ))).trace = -2 := by
      rw [← Matrix.mul_assoc S φ (S * φ), ← Matrix.mul_assoc (S * φ) S φ, hSφSφ,
        Matrix.trace_neg, Matrix.trace_one]
      norm_num
    have h1' : (S * φ * φ * S).trace = 2 := by simpa only [Matrix.mul_assoc] using h1
    have h2' : (S * φ * S * φ).trace = -2 := by simpa only [Matrix.mul_assoc] using h2
    rw [h1', h2']
    norm_num
  refine ⟨hH, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; norm_num

end CommutatorDecomposition

section CrucialTraceInequality

variable {ι : Type*} [Fintype ι]

private lemma cfc_sqrt_eq_cfc_real_sqrt [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A = cfc Real.sqrt A := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hsq : cfc Real.sqrt A * cfc Real.sqrt A = A := by
    rw [← cfc_mul Real.sqrt Real.sqrt A Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    rw [cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 hx),
      show (fun x : ℝ ↦ x) = id from rfl, cfc_id ℝ A hA.isHermitian.isSelfAdjoint]
  exact CFC.sqrt_unique hsq (cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x)

private lemma toEuclideanLin_mul_apply [DecidableEq ι] (X Y : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (X * Y) x = Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y x) := by
  simp

private lemma trace_eq_sum_inner_basisFun [DecidableEq ι] (X : Matrix ι ι ℂ) :
    X.trace = ∑ k : ι, ⟪EuclideanSpace.basisFun ι ℂ k,
      Matrix.toEuclideanLin X (EuclideanSpace.basisFun ι ℂ k)⟫_ℂ := by
  change ∑ k : ι, X k k = _
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.inner_apply]
  have h1 : ∀ a : ι,
      ⟪(EuclideanSpace.basisFun ι ℂ k) a,
        (Matrix.toEuclideanLin X (EuclideanSpace.basisFun ι ℂ k)) a⟫_ℂ =
        if a = k then X k k else 0 := fun a ↦ by
    by_cases hak : a = k
    · subst hak
      simp [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    · simp [EuclideanSpace.basisFun_apply, hak]
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma trace_mul_rankSum_mul_rankSum [DecidableEq ι]
    (s : Finset ι) (σ : ι → ℝ)
    (u₁ u₂ v₁ v₂ : ι → EuclideanSpace ℂ ι)
    (A B P Q : Matrix ι ι ℂ)
    (hP : ∀ x, Matrix.toEuclideanLin P x = ∑ i ∈ s, ((σ i : ℂ) * ⟪v₁ i, x⟫_ℂ) • u₁ i)
    (hQ : ∀ x, Matrix.toEuclideanLin Q x = ∑ j ∈ s, ((σ j : ℂ) * ⟪v₂ j, x⟫_ℂ) • u₂ j) :
    (A * P * B * Q).trace = ∑ i ∈ s, ∑ j ∈ s,
      (σ i * σ j : ℂ) * ⟪v₂ j, Matrix.toEuclideanLin A (u₁ i)⟫_ℂ *
        ⟪v₁ i, Matrix.toEuclideanLin B (u₂ j)⟫_ℂ := by
  let e := EuclideanSpace.basisFun ι ℂ
  rw [trace_eq_sum_inner_basisFun]
  have hterm : ∀ k : ι,
      ⟪e k, Matrix.toEuclideanLin (A * P * B * Q) (e k)⟫_ℂ =
        ∑ i ∈ s, ∑ j ∈ s, (σ i * σ j : ℂ) * ⟪v₂ j, e k⟫_ℂ *
          ⟪e k, Matrix.toEuclideanLin A (u₁ i)⟫_ℂ *
          ⟪v₁ i, Matrix.toEuclideanLin B (u₂ j)⟫_ℂ := fun k ↦ by
    rw [toEuclideanLin_mul_apply (A * P * B) Q, toEuclideanLin_mul_apply (A * P) B,
      toEuclideanLin_mul_apply A P, hQ (e k)]
    simp only [map_sum, map_smul, hP, inner_sum, inner_smul_right, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsumk : (∑ k : ι, (σ i * σ j : ℂ) * ⟪v₂ j, e k⟫_ℂ *
      ⟪e k, Matrix.toEuclideanLin A (u₁ i)⟫_ℂ * ⟪v₁ i, Matrix.toEuclideanLin B (u₂ j)⟫_ℂ) =
      ((σ i * σ j : ℂ) * ⟪v₁ i, Matrix.toEuclideanLin B (u₂ j)⟫_ℂ) *
        ∑ k : ι, ⟪v₂ j, e k⟫_ℂ * ⟪e k, Matrix.toEuclideanLin A (u₁ i)⟫_ℂ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsumk, e.sum_inner_mul_inner]; ring

private lemma crucial_trace_inequality_of_sq {A B f g h : Matrix ι ι ℂ}
    (hg_psd : g.PosSemidef) (hg_sq : g * g = f * fᴴ)
    (hh_psd : h.PosSemidef) (hh_sq : h * h = fᴴ * f) :
    (A * f * Bᴴ * fᴴ).trace.re + (B * fᴴ * Aᴴ * f).trace.re ≤
      (A * g * Aᴴ * g).trace.re + (B * h * Bᴴ * h).trace.re := by
  classical
  have hffH_psd : (f * fᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self fᴴ
  have hfHf_psd : (fᴴ * f).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self f
  have hg_herm : g.IsHermitian := hg_psd.isHermitian
  let u : ι → EuclideanSpace ℂ ι := fun i ↦ hg_herm.eigenvectorBasis i
  let σ : ι → ℝ := fun i ↦ hg_herm.eigenvalues i
  have hσ_nonneg : ∀ i, 0 ≤ σ i := hg_psd.eigenvalues_nonneg
  have hu_orth : Orthonormal ℂ u := hg_herm.eigenvectorBasis.orthonormal
  have hgu : ∀ i, Matrix.toEuclideanLin g (u i) = (σ i : ℂ) • u i := fun i ↦ by
    ext a
    have hmul := congrFun (hg_herm.mulVec_eigenvectorBasis i) a
    simpa [u, σ, Matrix.toLpLin_apply, Complex.real_smul] using hmul
  have hffH_u : ∀ i, Matrix.toEuclideanLin (f * fᴴ) (u i) = ((σ i ^ 2 : ℝ) : ℂ) • u i :=
    fun i ↦ by
      rw [← hg_sq, toEuclideanLin_mul_apply, hgu i, map_smul, hgu i, smul_smul]
      push_cast; ring_nf
  have hfH_inner : ∀ i j, ⟪Matrix.toEuclideanLin fᴴ (u i), Matrix.toEuclideanLin fᴴ (u j)⟫_ℂ =
      ((σ i ^ 2 : ℝ) : ℂ) * ⟪u i, u j⟫_ℂ := fun i j ↦ by
    have hadj : ⟪Matrix.toEuclideanLin fᴴ (u i), Matrix.toEuclideanLin fᴴ (u j)⟫_ℂ =
        ⟪u i, Matrix.toEuclideanLin (f * fᴴ) (u j)⟫_ℂ := by
      rw [← Matrix.toEuclideanCLM_apply fᴴ, ← ContinuousLinearMap.adjoint_inner_right,
        Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_conjTranspose,
        Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply]
    rw [hadj, hffH_u j, inner_smul_right]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [orthonormal_iff_ite.mp hu_orth i j]
      simp [hij]
  let I_pos : Finset ι := Finset.univ.filter fun i ↦ 0 < σ i
  let v : ι → EuclideanSpace ℂ ι := fun i ↦ ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin fᴴ (u i)
  have hfH_u_eq : ∀ i, Matrix.toEuclideanLin fᴴ (u i) = (σ i : ℂ) • v i := fun i ↦ by
    by_cases hi : σ i = 0
    · have hn : ‖Matrix.toEuclideanLin fᴴ (u i)‖ ^ 2 = 0 := by
        have hself := congrArg (RCLike.re (K := ℂ)) (hfH_inner i i)
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hself
        simpa [hi] using hself
      have hz : Matrix.toEuclideanLin fᴴ (u i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      simp [hz, hi]
    · simp only [v, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hi), one_smul]
  have hv_inner : ∀ i ∈ I_pos, ∀ j ∈ I_pos, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
    intro i hi j hj
    have hsi : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2.ne'
    simp only [v, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      hfH_inner i j, orthonormal_iff_ite.mp hu_orth i j]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, mul_one]; push_cast; field_simp [hsi]
    · simp [hij]
  have hg_cfc : g = cfc Real.sqrt (f * fᴴ) := by
    rw [← cfc_sqrt_eq_cfc_real_sqrt hffH_psd]
    exact (CFC.sqrt_unique hg_sq (Matrix.nonneg_iff_posSemidef.mpr hg_psd)).symm
  have hh_cfc : h = cfc Real.sqrt (fᴴ * f) := by
    rw [← cfc_sqrt_eq_cfc_real_sqrt hfHf_psd]
    exact (CFC.sqrt_unique hh_sq (Matrix.nonneg_iff_posSemidef.mpr hh_psd)).symm
  have h_mul_fH : h * fᴴ = fᴴ * g := by
    rw [hh_cfc, hg_cfc]
    exact hfHf_psd.isHermitian.cfc_mul_eq_mul_cfc hffH_psd.isHermitian (Matrix.mul_assoc fᴴ f fᴴ)
      Real.sqrt
  have hhv : ∀ i ∈ I_pos, Matrix.toEuclideanLin h (v i) = (σ i : ℂ) • v i := fun i hi ↦ by
    have h1 : Matrix.toEuclideanLin h (Matrix.toEuclideanLin fᴴ (u i)) =
        Matrix.toEuclideanLin fᴴ (Matrix.toEuclideanLin g (u i)) := by
      rw [← toEuclideanLin_mul_apply, h_mul_fH, toEuclideanLin_mul_apply]
    calc Matrix.toEuclideanLin h (v i)
        = ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin h (Matrix.toEuclideanLin fᴴ (u i)) := by
          simp [v, map_smul]
      _ = ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin fᴴ (Matrix.toEuclideanLin g (u i)) := by
          rw [h1]
      _ = ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin fᴴ ((σ i : ℂ) • u i) := by rw [hgu i]
      _ = (σ i : ℂ) • (((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin fᴴ (u i)) := by
          rw [map_smul, smul_comm]
  have hg_exp : ∀ x, Matrix.toEuclideanLin g x =
      ∑ i ∈ I_pos, ((σ i : ℂ) * ⟪u i, x⟫_ℂ) • u i := fun x ↦ by
    conv_lhs => rw [← hg_herm.eigenvectorBasis.sum_repr' x]
    change Matrix.toEuclideanLin g (∑ i : ι, ⟪u i, x⟫_ℂ • u i) = _
    simp only [map_sum, map_smul, hgu, smul_smul]
    rw [← Finset.sum_subset (Finset.subset_univ I_pos)]
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    · intro i _ hi
      have h0 : σ i = 0 := le_antisymm (not_lt.mp (by simpa [I_pos] using hi)) (hσ_nonneg i)
      simp [h0]
  have hfH_exp : ∀ x, Matrix.toEuclideanLin fᴴ x =
      ∑ i ∈ I_pos, ((σ i : ℂ) * ⟪u i, x⟫_ℂ) • v i := fun x ↦ by
    conv_lhs => rw [← hg_herm.eigenvectorBasis.sum_repr' x]
    change Matrix.toEuclideanLin fᴴ (∑ i : ι, ⟪u i, x⟫_ℂ • u i) = _
    simp only [map_sum, map_smul, hfH_u_eq, smul_smul]
    rw [← Finset.sum_subset (Finset.subset_univ I_pos)]
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    · intro i _ hi
      have h0 : σ i = 0 := le_antisymm (not_lt.mp (by simpa [I_pos] using hi)) (hσ_nonneg i)
      simp [h0]
  have hf_exp : ∀ x, Matrix.toEuclideanLin f x =
      ∑ i ∈ I_pos, ((σ i : ℂ) * ⟪v i, x⟫_ℂ) • u i := fun x ↦ by
    have hadj : ∀ i, ⟪u i, Matrix.toEuclideanLin f x⟫_ℂ = (σ i : ℂ) * ⟪v i, x⟫_ℂ := fun i ↦ by
      rw [← Matrix.toEuclideanCLM_apply f, ← ContinuousLinearMap.adjoint_inner_left,
        Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply, hfH_u_eq i,
        inner_smul_left, Complex.conj_ofReal]
    conv_lhs => rw [← hg_herm.eigenvectorBasis.sum_repr' (Matrix.toEuclideanLin f x)]
    change (∑ i : ι, ⟪u i, Matrix.toEuclideanLin f x⟫_ℂ • u i) = _
    simp_rw [hadj]
    rw [← Finset.sum_subset (Finset.subset_univ I_pos)]
    intro i _ hi
    have h0 : σ i = 0 := le_antisymm (not_lt.mp (by simpa [I_pos] using hi)) (hσ_nonneg i)
    simp [h0]
  have hh_exp : ∀ x, Matrix.toEuclideanLin h x =
      ∑ i ∈ I_pos, ((σ i : ℂ) * ⟪v i, x⟫_ℂ) • v i := fun x ↦ by
    let p : EuclideanSpace ℂ ι := ∑ i ∈ I_pos, ⟪v i, x⟫_ℂ • v i
    have h_ortho : ∀ j ∈ I_pos, ⟪v j, x - p⟫_ℂ = 0 := fun j hj ↦ by
      rw [inner_sub_right, inner_sum]
      have hsum : (∑ i ∈ I_pos, ⟪v j, ⟪v i, x⟫_ℂ • v i⟫_ℂ) = ⟪v j, x⟫_ℂ := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, hv_inner j hj j hj]
          simp only [↓reduceIte, mul_one]
        · intro i hi hij
          rw [inner_smul_right, hv_inner j hj i hi]
          simp [hij.symm]
        · intro hnot; exact absurd hj hnot
      rw [hsum, sub_self]
    have hf_xp : Matrix.toEuclideanLin f (x - p) = 0 := by
      rw [hf_exp]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [h_ortho i hi, mul_zero, zero_smul]
    have hfHf_xp : Matrix.toEuclideanLin (fᴴ * f) (x - p) = ((0 : ℝ) : ℂ) • (x - p) := by
      rw [toEuclideanLin_mul_apply, hf_xp, map_zero, Complex.ofReal_zero, zero_smul]
    have hh_xp : Matrix.toEuclideanLin h (x - p) = 0 := by
      rw [hh_cfc, hfHf_psd.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt hfHf_xp]
      change ((Real.sqrt 0 : ℝ) : ℂ) • (x - p) = 0
      rw [Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    have hdecomp : x = p + (x - p) := by abel
    calc Matrix.toEuclideanLin h x
        = Matrix.toEuclideanLin h p + Matrix.toEuclideanLin h (x - p) := by
          conv_lhs => rw [hdecomp]; rw [map_add]
      _ = ∑ i ∈ I_pos, ⟪v i, x⟫_ℂ • Matrix.toEuclideanLin h (v i) := by
          rw [hh_xp, add_zero]; simp [p, map_sum, map_smul]
      _ = ∑ i ∈ I_pos, ((σ i : ℂ) * ⟪v i, x⟫_ℂ) • v i := by
          refine Finset.sum_congr rfl fun i hi ↦ by rw [hhv i hi, smul_smul, mul_comm]
  have hadjA : ∀ i j, ⟪u i, Matrix.toEuclideanLin Aᴴ (u j)⟫_ℂ =
      star ⟪u j, Matrix.toEuclideanLin A (u i)⟫_ℂ := fun i j ↦ by
    rw [← Matrix.toEuclideanCLM_apply Aᴴ, ← Matrix.adjoint_toEuclideanCLM A,
      ContinuousLinearMap.adjoint_inner_right, Matrix.toEuclideanCLM_apply, ← inner_conj_symm]
    rfl
  have hadjB : ∀ i j, ⟪v i, Matrix.toEuclideanLin Bᴴ (v j)⟫_ℂ =
      star ⟪v j, Matrix.toEuclideanLin B (v i)⟫_ℂ := fun i j ↦ by
    rw [← Matrix.toEuclideanCLM_apply Bᴴ, ← Matrix.adjoint_toEuclideanCLM B,
      ContinuousLinearMap.adjoint_inner_right, Matrix.toEuclideanCLM_apply, ← inner_conj_symm]
    rfl
  let a : ι → ι → ℂ := fun j i ↦ ⟪u j, Matrix.toEuclideanLin A (u i)⟫_ℂ
  let b : ι → ι → ℂ := fun j i ↦ ⟪v j, Matrix.toEuclideanLin B (v i)⟫_ℂ
  have ht_g := trace_mul_rankSum_mul_rankSum I_pos σ u u u u A Aᴴ g g hg_exp hg_exp
  have ht_h := trace_mul_rankSum_mul_rankSum I_pos σ v v v v B Bᴴ h h hh_exp hh_exp
  have ht_f := trace_mul_rankSum_mul_rankSum I_pos σ u v v u A Bᴴ f fᴴ hf_exp hfH_exp
  have ht_fH := trace_mul_rankSum_mul_rankSum I_pos σ v u u v B Aᴴ fᴴ f hfH_exp hf_exp
  have hdiff : ((A * g * Aᴴ * g).trace + (B * h * Bᴴ * h).trace -
      (A * f * Bᴴ * fᴴ).trace - (B * fᴴ * Aᴴ * f).trace).re =
      ∑ i ∈ I_pos, ∑ j ∈ I_pos, σ i * σ j * ‖a j i - b j i‖ ^ 2 := by
    rw [ht_g, ht_h, ht_f, ht_fH]
    simp_rw [hadjA, hadjB]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsum : (∑ i ∈ I_pos, (∑ j ∈ I_pos, (σ i * σ j : ℂ) * a j i * star (a j i) +
        ∑ j ∈ I_pos, (σ i * σ j : ℂ) * b j i * star (b j i) -
        ∑ j ∈ I_pos, (σ i * σ j : ℂ) * a j i * star (b j i) -
        ∑ j ∈ I_pos, (σ i * σ j : ℂ) * b j i * star (a j i))) =
        ∑ i ∈ I_pos, ∑ j ∈ I_pos,
          ((σ i * σ j * ‖a j i - b j i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnsq : (a j i - b j i) * star (a j i - b j i) = ((‖a j i - b j i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (σ i * σ j : ℂ) * a j i * star (a j i) + (σ i * σ j : ℂ) * b j i * star (b j i) -
            (σ i * σ j : ℂ) * a j i * star (b j i) - (σ i * σ j : ℂ) * b j i * star (a j i)
          = (σ i * σ j : ℂ) * ((a j i - b j i) * star (a j i - b j i)) := by
            simp only [star_sub]; ring
        _ = (σ i * σ j : ℂ) * ((‖a j i - b j i‖ ^ 2 : ℝ) : ℂ) := by rw [hnsq]
        _ = ((σ i * σ j * ‖a j i - b j i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp only [Complex.re_sum, Complex.ofReal_re]
  have hnonneg : 0 ≤ ∑ i ∈ I_pos, ∑ j ∈ I_pos, σ i * σ j * ‖a j i - b j i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hσ_nonneg i) (hσ_nonneg j)) (sq_nonneg _)
  simp only [Complex.sub_re, Complex.add_re] at hdiff
  linarith

section

local instance instNonUnitalCFCMatrix :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℂ) IsSelfAdjoint := by
  classical
  infer_instance

private lemma cfc_sqrt_isHermitian (A : Matrix ι ι ℂ) : (CFC.sqrt A).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

/-- Crucial trace inequality (`prop:crucial trace inequality`,
`general_comparison_theorem.tex:44-74`): for arbitrary matrices `A B f` and $g = (f f^\dag)^{1/2}$,
$h = (f^\dag f)^{1/2}$,
$\mathrm{Re}\,\mathrm{tr}(A f B^\dag f^\dag + B f^\dag A^\dag f) \le
\mathrm{Re}\,\mathrm{tr}(A g A^\dag g + B h B^\dag h)$. -/
theorem prop_crucial_trace_inequality (A B f : Matrix ι ι ℂ) :
    let g := CFC.sqrt (f * fᴴ)
    let h := CFC.sqrt (fᴴ * f)
    (A * f * Bᴴ * fᴴ).trace.re + (B * fᴴ * Aᴴ * f).trace.re ≤
      (A * g * Aᴴ * g).trace.re + (B * h * Bᴴ * h).trace.re := by
  classical
  have hffH_nn : (0 : Matrix ι ι ℂ) ≤ f * fᴴ :=
    Matrix.nonneg_iff_posSemidef.mpr (by simpa using Matrix.posSemidef_conjTranspose_mul_self fᴴ)
  have hfHf_nn : (0 : Matrix ι ι ℂ) ≤ fᴴ * f :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self f)
  exact crucial_trace_inequality_of_sq
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (f * fᴴ)))
    (CFC.sqrt_mul_sqrt_self (f * fᴴ) hffH_nn)
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (fᴴ * f)))
    (CFC.sqrt_mul_sqrt_self (fᴴ * f) hfHf_nn)

end

end CrucialTraceInequality

section DirichletComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First Hermitianized observable $g := e^{\beta\omega/4} (f f^\dag)^{1/2}$
(`eq:hermitianization of f`). -/
def hermitianizationG (β ω : ℝ) (f : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Real.exp (β * ω / 4) : ℂ) • CFC.sqrt (f * fᴴ)

/-- Definitional expansion of `hermitianizationG`. -/
lemma hermitianizationG_def (β ω : ℝ) (f : Matrix ι ι ℂ) :
    hermitianizationG β ω f = (Real.exp (β * ω / 4) : ℂ) • CFC.sqrt (f * fᴴ) := by
  rfl

/-- Second Hermitianized observable $h := e^{-\beta\omega/4} (f^\dag f)^{1/2}$
(`eq:hermitianization of f`). -/
def hermitianizationH (β ω : ℝ) (f : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Real.exp (-β * ω / 4) : ℂ) • CFC.sqrt (fᴴ * f)

/-- Definitional expansion of `hermitianizationH`. -/
lemma hermitianizationH_def (β ω : ℝ) (f : Matrix ι ι ℂ) :
    hermitianizationH β ω f = (Real.exp (-β * ω / 4) : ℂ) • CFC.sqrt (fᴴ * f) := by
  rfl

/-- `hermitianizationG β ω f` is Hermitian. -/
lemma hermitianizationG_isHermitian (β ω : ℝ) (f : Matrix ι ι ℂ) :
    (hermitianizationG β ω f).IsHermitian := by
  rw [hermitianizationG_def, Complex.coe_smul]
  exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (f * fᴴ))).isHermitian).smul
    (IsSelfAdjoint.all (Real.exp (β * ω / 4)))

/-- `hermitianizationH β ω f` is Hermitian. -/
lemma hermitianizationH_isHermitian (β ω : ℝ) (f : Matrix ι ι ℂ) :
    (hermitianizationH β ω f).IsHermitian := by
  rw [hermitianizationH_def, Complex.coe_smul]
  exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (fᴴ * f))).isHermitian).smul
    (IsSelfAdjoint.all (Real.exp (-β * ω / 4)))

/-- `hermitianizationG β ω f` is positive semidefinite. -/
lemma hermitianizationG_posSemidef (β ω : ℝ) (f : Matrix ι ι ℂ) :
    (hermitianizationG β ω f).PosSemidef := by
  rw [hermitianizationG_def, Complex.coe_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (f * fᴴ))).smul (Real.exp_nonneg _)

/-- `hermitianizationH β ω f` is positive semidefinite. -/
lemma hermitianizationH_posSemidef (β ω : ℝ) (f : Matrix ι ι ℂ) :
    (hermitianizationH β ω f).PosSemidef := by
  rw [hermitianizationH_def, Complex.coe_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (fᴴ * f))).smul (Real.exp_nonneg _)

/-- `hermitianizationG` of an observable in $V_\omega$ lies in $V_0$. -/
lemma hermitianizationG_mem_subspaceV_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β ω : ℝ) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    hermitianizationG β ω f ∈ subspaceV H 0 := by
  rw [mem_subspaceV_zero_iff_commute hH, hermitianizationG_def]
  have hffH_psd : (f * fᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self fᴴ
  have hffH0 : f * fᴴ ∈ subspaceV H 0 := by
    simpa [add_neg_cancel] using mem_subspaceV_mul hf (conjTranspose_mem_subspaceV hf)
  have hcomm : (f * fᴴ) * H = H * (f * fᴴ) :=
    ((mem_subspaceV_zero_iff_commute hH _).mp hffH0).eq
  have hsqrt : CFC.sqrt (f * fᴴ) * H = H * CFC.sqrt (f * fᴴ) := by
    rw [cfc_sqrt_eq_cfc_real_sqrt hffH_psd]
    exact hffH_psd.isHermitian.cfc_mul_eq_mul_cfc hffH_psd.isHermitian hcomm Real.sqrt
  exact Commute.smul_left (by rw [Commute, SemiconjBy, hsqrt]) _

/-- `hermitianizationH` of an observable in $V_\omega$ lies in $V_0$. -/
lemma hermitianizationH_mem_subspaceV_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β ω : ℝ) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    hermitianizationH β ω f ∈ subspaceV H 0 := by
  rw [mem_subspaceV_zero_iff_commute hH, hermitianizationH_def]
  have hfHf_psd : (fᴴ * f).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self f
  have hfHf0 : fᴴ * f ∈ subspaceV H 0 := by
    simpa [neg_add_cancel] using mem_subspaceV_mul (conjTranspose_mem_subspaceV hf) hf
  have hcomm : (fᴴ * f) * H = H * (fᴴ * f) :=
    ((mem_subspaceV_zero_iff_commute hH _).mp hfHf0).eq
  have hsqrt : CFC.sqrt (fᴴ * f) * H = H * CFC.sqrt (fᴴ * f) := by
    rw [cfc_sqrt_eq_cfc_real_sqrt hfHf_psd]
    exact hfHf_psd.isHermitian.cfc_mul_eq_mul_cfc hfHf_psd.isHermitian hcomm Real.sqrt
  exact Commute.smul_left (by rw [Commute, SemiconjBy, hsqrt]) _

private lemma gibbsPow_sandwich_hermitianizationG {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β ω : ℝ) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    let ρ4 := gibbsPow H β (1 / 4)
    let gt := ρ4 * hermitianizationG β ω f * ρ4
    let ft := ρ4 * f * ρ4
    gt.PosSemidef ∧ gt * gt = ft * ftᴴ := by
  intro ρ4 gt ft
  have hρ4H : ρ4ᴴ = ρ4 := (gibbsPow_isHermitian hH β (1 / 4)).eq
  have hg_psd := hermitianizationG_posSemidef β ω f
  have hgt_psd : gt.PosSemidef := by
    have h := hg_psd.mul_mul_conjTranspose_same ρ4
    rwa [hρ4H] at h
  have hg0 := hermitianizationG_mem_subspaceV_zero hH β ω hf
  have hρ4g : ρ4 * hermitianizationG β ω f = hermitianizationG β ω f * ρ4 := by
    simpa [ρ4] using gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 4) 0 hg0
  have hffH_nn : (0 : Matrix ι ι ℂ) ≤ f * fᴴ :=
    Matrix.nonneg_iff_posSemidef.mpr (by simpa using Matrix.posSemidef_conjTranspose_mul_self fᴴ)
  have hg_sq : hermitianizationG β ω f * hermitianizationG β ω f =
      (Real.exp (β * ω / 2) : ℂ) • (f * fᴴ) := by
    rw [hermitianizationG_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      CFC.sqrt_mul_sqrt_self (f * fᴴ) hffH_nn, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hρ2_f : f * gibbsPow H β (1 / 2) =
      (Real.exp (β * ω / 2) : ℂ) • (gibbsPow H β (1 / 2) * f) := by
    rw [gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) ω hf, smul_smul,
      ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : β * ω / 2 + -β * (1 / 2) * ω = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hffH0 : f * fᴴ ∈ subspaceV H 0 := by
    simpa [add_neg_cancel] using mem_subspaceV_mul hf (conjTranspose_mem_subspaceV hf)
  have h12g : gibbsPow H β (1 / 2) * hermitianizationG β ω f =
      hermitianizationG β ω f * gibbsPow H β (1 / 2) := by
    simpa using gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) 0 hg0
  have h12ff : (f * fᴴ) * gibbsPow H β (1 / 2) = gibbsPow H β (1 / 2) * (f * fᴴ) := by
    simpa using (gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) 0 hffH0).symm
  have hgt_sq : gt * gt = ft * ftᴴ := by
    calc gt * gt
        = ρ4 * (hermitianizationG β ω f * (ρ4 * ρ4) * hermitianizationG β ω f) * ρ4 := by
          simp only [gt, Matrix.mul_assoc]
      _ = ρ4 * (hermitianizationG β ω f * gibbsPow H β (1 / 2) *
            hermitianizationG β ω f) * ρ4 := by
          rw [gibbsPow_quarter_sq hH β]
      _ = ρ4 * ((hermitianizationG β ω f * hermitianizationG β ω f) *
            gibbsPow H β (1 / 2)) * ρ4 := by
          rw [Matrix.mul_assoc (hermitianizationG β ω f), h12g]; simp only [Matrix.mul_assoc]
      _ = (Real.exp (β * ω / 2) : ℂ) • (ρ4 * ((f * fᴴ) * gibbsPow H β (1 / 2)) * ρ4) := by
          rw [hg_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (Real.exp (β * ω / 2) : ℂ) • (ρ4 * ((gibbsPow H β (1 / 2) * f) * fᴴ) * ρ4) := by
          rw [h12ff, Matrix.mul_assoc (gibbsPow H β (1 / 2)) f fᴴ]
      _ = ρ4 * (f * gibbsPow H β (1 / 2)) * fᴴ * ρ4 := by
          rw [hρ2_f, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = ft * ftᴴ := by
          simp only [ft, Matrix.conjTranspose_mul, hρ4H, Matrix.mul_assoc,
            ← gibbsPow_quarter_sq hH β]
          rfl
  exact ⟨hgt_psd, hgt_sq⟩

private lemma gibbsPow_sandwich_hermitianizationH {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β ω : ℝ) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    let ρ4 := gibbsPow H β (1 / 4)
    let ht := ρ4 * hermitianizationH β ω f * ρ4
    let ft := ρ4 * f * ρ4
    ht.PosSemidef ∧ ht * ht = ftᴴ * ft := by
  intro ρ4 ht ft
  have hρ4H : ρ4ᴴ = ρ4 := (gibbsPow_isHermitian hH β (1 / 4)).eq
  have hh_psd := hermitianizationH_posSemidef β ω f
  have hht_psd : ht.PosSemidef := by
    have h := hh_psd.mul_mul_conjTranspose_same ρ4
    rwa [hρ4H] at h
  have hh0 := hermitianizationH_mem_subspaceV_zero hH β ω hf
  have hfHf_nn : (0 : Matrix ι ι ℂ) ≤ fᴴ * f :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self f)
  have hh_sq : hermitianizationH β ω f * hermitianizationH β ω f =
      (Real.exp (-β * ω / 2) : ℂ) • (fᴴ * f) := by
    rw [hermitianizationH_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      CFC.sqrt_mul_sqrt_self (fᴴ * f) hfHf_nn, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hρ2_f : gibbsPow H β (1 / 2) * f =
      (Real.exp (-β * ω / 2) : ℂ) • (f * gibbsPow H β (1 / 2)) := by
    have h := gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) ω hf
    have hexp : -β * (1 / 2) * ω = -β * ω / 2 := by ring
    rwa [hexp] at h
  have h12h : gibbsPow H β (1 / 2) * hermitianizationH β ω f =
      hermitianizationH β ω f * gibbsPow H β (1 / 2) := by
    simpa using gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) 0 hh0
  have hht_sq : ht * ht = ftᴴ * ft := by
    calc ht * ht
        = ρ4 * (hermitianizationH β ω f * (ρ4 * ρ4) * hermitianizationH β ω f) * ρ4 := by
          simp only [ht, Matrix.mul_assoc]
      _ = ρ4 * (hermitianizationH β ω f * gibbsPow H β (1 / 2) *
            hermitianizationH β ω f) * ρ4 := by
          rw [gibbsPow_quarter_sq hH β]
      _ = ρ4 * ((hermitianizationH β ω f * hermitianizationH β ω f) *
            gibbsPow H β (1 / 2)) * ρ4 := by
          rw [Matrix.mul_assoc (hermitianizationH β ω f), h12h]; simp only [Matrix.mul_assoc]
      _ = (Real.exp (-β * ω / 2) : ℂ) • (ρ4 * ((fᴴ * f) * gibbsPow H β (1 / 2)) * ρ4) := by
          rw [hh_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (Real.exp (-β * ω / 2) : ℂ) • (ρ4 * (fᴴ * (f * gibbsPow H β (1 / 2))) * ρ4) := by
          rw [Matrix.mul_assoc fᴴ f (gibbsPow H β (1 / 2))]
      _ = ρ4 * fᴴ * (gibbsPow H β (1 / 2) * f) * ρ4 := by
          rw [hρ2_f, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = ftᴴ * ft := by
          simp only [ft, Matrix.conjTranspose_mul, hρ4H, Matrix.mul_assoc,
            ← gibbsPow_quarter_sq hH β]
          rfl
  exact ⟨hht_psd, hht_sq⟩

private lemma commutator_pair_ineq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β ω ωtilde : ℝ)
    (S : Matrix ι ι ℂ) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    let Sω := bohrProj H ωtilde S
    let g := hermitianizationG β ω f
    let h := hermitianizationH β ω f
    kmsNormSq H β (Sω * g - g * Sω) + kmsNormSq H β (Sωᴴ * g - g * Sωᴴ) +
      (kmsNormSq H β (Sω * h - h * Sω) + kmsNormSq H β (Sωᴴ * h - h * Sωᴴ)) ≤
      2 * (kmsNormSq H β (Sω * f - f * Sω) + kmsNormSq H β (Sωᴴ * f - f * Sωᴴ)) := by
  intro Sω g h
  let ρ4 := gibbsPow H β (1 / 4)
  let ft := ρ4 * f * ρ4
  let gt := ρ4 * g * ρ4
  let ht := ρ4 * h * ρ4
  have hρ4H : ρ4ᴴ = ρ4 := (gibbsPow_isHermitian hH β (1 / 4)).eq
  have hgH : gᴴ = g := (hermitianizationG_isHermitian β ω f).eq
  have hhH : hᴴ = h := (hermitianizationH_isHermitian β ω f).eq
  have hgt_herm : gtᴴ = gt := by
    simp only [gt, Matrix.conjTranspose_mul, hρ4H, hgH, Matrix.mul_assoc]
  have hht_herm : htᴴ = ht := by
    simp only [ht, Matrix.conjTranspose_mul, hρ4H, hhH, Matrix.mul_assoc]
  obtain ⟨hgt_psd, hgt_sq⟩ := gibbsPow_sandwich_hermitianizationG hH β ω hf
  obtain ⟨hht_psd, hht_sq⟩ := gibbsPow_sandwich_hermitianizationH hH β ω hf
  have hSωH : Sωᴴ = bohrProj H (-ωtilde) Sᴴ := bohrProj_conjTranspose H ωtilde S
  have hf1 := prop_commutator_decomposition hH β ωtilde S f
  have hf2 := prop_commutator_decomposition hH β (-ωtilde) Sᴴ f
  have hg1 := prop_commutator_decomposition hH β ωtilde S g
  have hg2 := prop_commutator_decomposition hH β (-ωtilde) Sᴴ g
  have hh1 := prop_commutator_decomposition hH β ωtilde S h
  have hh2 := prop_commutator_decomposition hH β (-ωtilde) Sᴴ h
  dsimp only at hf1 hf2 hg1 hg2 hh1 hh2
  rw [← hSωH, Matrix.conjTranspose_conjTranspose] at hf2 hg2 hh2
  have hneg : -β * -ωtilde / 2 = β * ωtilde / 2 := by ring
  have hpos : β * -ωtilde / 2 = -β * ωtilde / 2 := by ring
  rw [hneg, hpos] at hf2 hg2 hh2
  have hc1 : (Sωᴴ * ft * Sω * ftᴴ).trace = (Sω * ftᴴ * Sωᴴ * ft).trace := by
    rw [show Sωᴴ * ft * Sω * ftᴴ = (Sωᴴ * ft) * (Sω * ftᴴ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hc2 : (Sωᴴ * ftᴴ * Sω * ft).trace = (Sω * ft * Sωᴴ * ftᴴ).trace := by
    rw [show Sωᴴ * ftᴴ * Sω * ft = (Sωᴴ * ftᴴ) * (Sω * ft) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hc_g : (Sωᴴ * gt * Sω * gt).trace = (Sω * gt * Sωᴴ * gt).trace := by
    rw [show Sωᴴ * gt * Sω * gt = (Sωᴴ * gt) * (Sω * gt) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hc_h : (Sωᴴ * ht * Sω * ht).trace = (Sω * ht * Sωᴴ * ht).trace := by
    rw [show Sωᴴ * ht * Sω * ht = (Sωᴴ * ht) * (Sω * ht) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hSω_eq : bohrProj H ωtilde S = Sω := rfl
  have hft_eq : gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4) = ft := rfl
  have hgt_eq : gibbsPow H β (1 / 4) * g * gibbsPow H β (1 / 4) = gt := rfl
  have hht_eq : gibbsPow H β (1 / 4) * h * gibbsPow H β (1 / 4) = ht := rfl
  rw [hft_eq, hgt_eq] at hgt_sq
  rw [hft_eq, hht_eq] at hht_sq
  have hineq := crucial_trace_inequality_of_sq (A := Sω) (B := Sω) (f := ft)
    hgt_psd hgt_sq hht_psd hht_sq
  change kmsNormSq H β (Sω * g - g * Sω) + kmsNormSq H β (Sωᴴ * g - g * Sωᴴ) +
      (kmsNormSq H β (Sω * h - h * Sω) + kmsNormSq H β (Sωᴴ * h - h * Sωᴴ)) ≤
      2 * (kmsNormSq H β (Sω * f - f * Sω) + kmsNormSq H β (Sωᴴ * f - f * Sωᴴ))
  rw [hf1, hf2, hg1, hg2, hh1, hh2]
  simp only [hSω_eq, hft_eq, hgt_eq, hht_eq]
  have hmg1 : Sω * gt * gt * Sωᴴ = Sω * ft * ftᴴ * Sωᴴ := by
    rw [Matrix.mul_assoc Sω gt, hgt_sq]; simp only [Matrix.mul_assoc]
  have hmg2 : Sωᴴ * gt * gt * Sω = Sωᴴ * ft * ftᴴ * Sω := by
    rw [Matrix.mul_assoc Sωᴴ gt, hgt_sq]; simp only [Matrix.mul_assoc]
  have hmh1 : Sω * ht * ht * Sωᴴ = Sω * ftᴴ * ft * Sωᴴ := by
    rw [Matrix.mul_assoc Sω ht, hht_sq]; simp only [Matrix.mul_assoc]
  have hmh2 : Sωᴴ * ht * ht * Sω = Sωᴴ * ftᴴ * ft * Sω := by
    rw [Matrix.mul_assoc Sωᴴ ht, hht_sq]; simp only [Matrix.mul_assoc]
  rw [hgt_herm, hht_herm, hmg1, hmg2, hmh1, hmh2, hc1, hc2, hc_g, hc_h]
  linarith

/-- Comparison of Dirichlet forms (`thm:comparison of dirichlet forms`,
`general_comparison_theorem.tex:9-16, 76-154`): for any $f \in V_\omega$ and its
Hermitianizations $g, h \in V_0$,
$\mathcal{E}_{\mathcal{L}}(g) + \mathcal{E}_{\mathcal{L}}(h) \le 2\mathcal{E}_{\mathcal{L}}(f)$. -/
theorem thm_comparison_of_dirichlet_forms {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) {ω : ℝ}
    {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    dirichletForm H β G S_set (hermitianizationG β ω f) +
      dirichletForm H β G S_set (hermitianizationH β ω f) ≤
      2 * dirichletForm H β G S_set f := by
  have hH := hSetup.isHermitian
  have hDB := hSetup.detailedBalance
  have hSA := (hasJumpSelfAdjoint_iff S_set).mp hSetup.jumpSelfAdjoint
  let g := hermitianizationG β ω f
  let h := hermitianizationH β ω f
  have hsym : ∀ φ : Matrix ι ι ℂ,
      (∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
        kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * φ - φ * (bohrProj H ωtilde S)ᴴ)) =
      ∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
        kmsNormSq H β (bohrProj H ωtilde S * φ - φ * bohrProj H ωtilde S) := fun φ ↦ by
    refine Finset.sum_bijective Matrix.conjTranspose (Function.Involutive.bijective
      Matrix.conjTranspose_conjTranspose) (fun S ↦ ⟨fun hS ↦ hSA S hS,
        fun hS ↦ by simpa using hSA Sᴴ hS⟩) fun S _ ↦ ?_
    refine Finset.sum_equiv (Equiv.neg ℝ) (fun ωt ↦ (neg_mem_bohrFreqs_iff H ωt).symm) fun ωt _ ↦
      ?_
    simp only [Equiv.neg_apply, symmRate_neg hDB ωt, ← bohrProj_conjTranspose]
  have hpair_eq : ∀ φ : Matrix ι ι ℂ,
      4 * dirichletForm H β G S_set φ = ∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H,
        symmRate G β ωtilde *
          (kmsNormSq H β (bohrProj H ωtilde S * φ - φ * bohrProj H ωtilde S) +
            kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * φ - φ * (bohrProj H ωtilde S)ᴴ)) :=
    fun φ ↦ by
      rw [dirichletForm_eq_sum_commutator_kmsNormSq hSetup φ]
      have h1 : 4 * ((1 / 2 : ℝ) * ∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H,
          symmRate G β ωtilde *
            kmsNormSq H β (bohrProj H ωtilde S * φ - φ * bohrProj H ωtilde S)) =
          (∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
            kmsNormSq H β (bohrProj H ωtilde S * φ - φ * bohrProj H ωtilde S)) +
          (∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
            kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * φ - φ * (bohrProj H ωtilde S)ᴴ)) := by
        rw [hsym φ]; ring
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ωtilde _ ↦ by ring
  have hsum_le :
      ∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
        ((kmsNormSq H β (bohrProj H ωtilde S * g - g * bohrProj H ωtilde S) +
            kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * g - g * (bohrProj H ωtilde S)ᴴ)) +
          (kmsNormSq H β (bohrProj H ωtilde S * h - h * bohrProj H ωtilde S) +
            kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * h - h * (bohrProj H ωtilde S)ᴴ))) ≤
      ∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
        (2 * (kmsNormSq H β (bohrProj H ωtilde S * f - f * bohrProj H ωtilde S) +
          kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * f - f * (bohrProj H ωtilde S)ᴴ))) := by
    refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun ωtilde _ ↦ ?_
    have hrate : 0 ≤ symmRate G β ωtilde := by
      rw [symmRate_def]
      exact mul_nonneg ((hasNonnegRates_iff G).mp hSetup.nonnegRates ωtilde) (Real.exp_nonneg _)
    exact mul_le_mul_of_nonneg_left (commutator_pair_ineq hH β ω ωtilde S hf) hrate
  have hg_eq := hpair_eq g
  have hh_eq := hpair_eq h
  have hf_eq := hpair_eq f
  have hLHS : 4 * (dirichletForm H β G S_set g + dirichletForm H β G S_set h) =
      ∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
        ((kmsNormSq H β (bohrProj H ωtilde S * g - g * bohrProj H ωtilde S) +
            kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * g - g * (bohrProj H ωtilde S)ᴴ)) +
          (kmsNormSq H β (bohrProj H ωtilde S * h - h * bohrProj H ωtilde S) +
            kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * h - h * (bohrProj H ωtilde S)ᴴ))) := by
    rw [mul_add, hg_eq, hh_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ωtilde _ ↦ by ring
  have hRHS : 4 * (2 * dirichletForm H β G S_set f) =
      ∑ S ∈ S_set, ∑ ωtilde ∈ bohrFreqs H, symmRate G β ωtilde *
        (2 * (kmsNormSq H β (bohrProj H ωtilde S * f - f * bohrProj H ωtilde S) +
          kmsNormSq H β ((bohrProj H ωtilde S)ᴴ * f - f * (bohrProj H ωtilde S)ᴴ))) := by
    rw [show 4 * (2 * dirichletForm H β G S_set f) = 2 * (4 * dirichletForm H β G S_set f) by ring,
      hf_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωtilde _ ↦ by ring
  linarith [hsum_le]

end DirichletComparison

end Papers.arxiv_2510_07267

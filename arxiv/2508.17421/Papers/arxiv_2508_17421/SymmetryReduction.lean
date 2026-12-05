module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_17421.EvolutionPDE

/-!
# Ermakov Symmetry Reduction and Integrated Second-Order ODE Equivalence

Formalization of the similarity reduction Eq. (3), exponent determination
`(m, n, μ) = (-1/3, 1/3, -2)`, reduced third-order ODE, and integrated
second-order ODE from Section 2 (`lines 203–213`) of Colin Rogers and
Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction: nonlinear
superposition principle and reciprocal transformation applications* (`arXiv:2508.17421v2`,
`OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_similarityAnsatz_iff`: exact PDE–Eq. (3)
  equivalence for `u(x, t) = (t + a)^m Ψ(x / (t + a)^n)`.
* `Papers.arxiv_2508_17421.symmetryExponents_iff`,
  `Papers.arxiv_2508_17421.ermakovSimilarityVar`,
  `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz`,
  `Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn`,
  `Papers.arxiv_2508_17421.IsReducedThirdOrderODESol`,
  `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz_iff`:
  exponents `(-1/3, 1/3, -2)`, reduced third-order ODE `\label{ecc}`, and PDE–ODE equivalence.
* `Papers.arxiv_2508_17421.IsZetaReducedSolOn`, `Papers.arxiv_2508_17421.IsZetaReducedSol`,
  `Papers.arxiv_2508_17421.IsZetaReducedSolOn.isReducedThirdOrderODESolOn`,
  `Papers.arxiv_2508_17421.exists_zeta_isZetaReducedSolOn_of_ordConnected`,
  `Papers.arxiv_2508_17421.isReducedThirdOrderODESolOn_iff_exists_isZetaReducedSolOn`:
  integrated second-order reduction `\label{zeta}` and bidirectional ODE equivalence.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter Set
open scoped Topology

/-! ### 1. General Similarity Reduction (Eq. (3)) and Exponent Determination -/

private lemma partialXXX_similarityAnsatz_of_isSpatiallyC3At {m n a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hc3 : IsSpatiallyC3At (similarityAnsatz m n a Ψ) x t) :
    partialXXX (similarityAnsatz m n a Ψ) x t =
      (t + a) ^ (m - 3 * n) * deriv (deriv (deriv Ψ)) (similarityVar n a x t) := by
  obtain ⟨_, _, hd2⟩ := (isSpatiallyC3At_similarityAnsatz_iff ht).mp hc3
  have hvar : HasDerivAt (fun y ↦ similarityVar n a y t) (1 / (t + a) ^ n) x := by
    simpa only [similarityVar_apply, id_eq] using (hasDerivAt_id x).div_const ((t + a) ^ n)
  have hd := (hd2.hasDerivAt.comp x hvar).const_mul ((t + a) ^ m * (((t + a) ^ n)⁻¹) ^ 2)
  rw [partialXXX_apply, deriv2_spatial_similarityAnsatz]
  refine hd.deriv.trans ?_
  have hrpow : (t + a) ^ m * (((t + a) ^ n)⁻¹) ^ 2 * (1 / (t + a) ^ n) =
      (t + a) ^ (m - 3 * n) := by
    rw [← Real.rpow_neg ht.le, ← Real.rpow_natCast ((t + a) ^ (-n)) 2, ← Real.rpow_mul ht.le,
      one_div, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; norm_num; ring
  linear_combination deriv (deriv (deriv Ψ)) (similarityVar n a x t) * hrpow

private lemma pde_operator_similarityAnsatz_of_isSpatiallyC3At {lam a mu m n x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hc3 : IsSpatiallyC3At (similarityAnsatz m n a Ψ) x t) :
    partialT (similarityAnsatz m n a Ψ) x t + partialXXX (similarityAnsatz m n a Ψ) x t +
        lam * (t + a) ^ mu * (similarityAnsatz m n a Ψ x t) ^ (-4 : ℤ) *
          partialX (similarityAnsatz m n a Ψ) x t =
      (t + a) ^ (m - 1) *
        (m * Ψ (similarityVar n a x t) -
          n * similarityVar n a x t * deriv Ψ (similarityVar n a x t) +
          (t + a) ^ (-3 * n + 1) * deriv (deriv (deriv Ψ)) (similarityVar n a x t) +
          lam * (t + a) ^ (mu - 4 * m - n + 1) * (Ψ (similarityVar n a x t)) ^ (-4 : ℤ) *
            deriv Ψ (similarityVar n a x t)) := by
  obtain ⟨hd0, _, _⟩ := (isSpatiallyC3At_similarityAnsatz_iff ht).mp hc3
  rw [partialT_similarityAnsatz ht hd0, partialXXX_similarityAnsatz_of_isSpatiallyC3At ht hc3,
    partialX_similarityAnsatz ht hd0, similarityAnsatz_apply, mul_zpow]
  have hm4 : ((t + a) ^ m) ^ (-4 : ℤ) = (t + a) ^ (-4 * m) := by
    rw [← Real.rpow_intCast ((t + a) ^ m) (-4), ← Real.rpow_mul ht.le]; congr 1; norm_num; ring
  have hexp3 : (t + a) ^ (m - 1) * (t + a) ^ (-3 * n + 1) = (t + a) ^ (m - 3 * n) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hexpnl : (t + a) ^ mu * (t + a) ^ (-4 * m) * (t + a) ^ (m - n) =
      (t + a) ^ (m - 1) * (t + a) ^ (mu - 4 * m - n + 1) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  rw [hm4, ← hexp3]
  linear_combination
    lam * (Ψ (similarityVar n a x t)) ^ (-4 : ℤ) * deriv Ψ (similarityVar n a x t) * hexpnl

/-- **Exact PDE-to-Eq.(3) equivalence for `Papers.arxiv_2508_17421.similarityAnsatz`.**
On `{(x, t) | 0 < t + a ∧ similarityVar n a x t ∈ I}`, `similarityAnsatz m n a Ψ` solves the
temporally modulated third-order evolution equation if and only if for every `ξ ∈ I`, `Ψ(ξ) ≠ 0`,
`Ψ` is thrice differentiable at `ξ`, and Eq. (3)
`m Ψ(ξ) - n ξ Ψ'(ξ) + (t + a)^{-3n + 1} Ψ'''(ξ) + λ (t + a)^{μ - 4m - n + 1} Ψ(ξ)^{-4} Ψ'(ξ) = 0`
holds for every `t` with `0 < t + a`. -/
theorem isModulatedThirdOrderPDESolOn_similarityAnsatz_iff {lam a mu m n : ℝ} {Ψ : ℝ → ℝ}
    {I : Set ℝ} :
    IsModulatedThirdOrderPDESolOn lam a mu (similarityAnsatz m n a Ψ)
        {p : ℝ × ℝ | 0 < p.2 + a ∧ similarityVar n a p.1 p.2 ∈ I} ↔
      ∀ ξ ∈ I, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) ξ ∧
        ∀ t : ℝ, 0 < t + a →
          m * Ψ ξ - n * ξ * deriv Ψ ξ +
            (t + a) ^ (-3 * n + 1) * deriv (deriv (deriv Ψ)) ξ +
            lam * (t + a) ^ (mu - 4 * m - n + 1) * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0 := by
  rw [isModulatedThirdOrderPDESolOn_iff]
  constructor
  · intro hpde ξ hξ
    have ht₀ : 0 < (1 - a) + a := by linarith
    have hvar₀ : similarityVar n a ξ (1 - a) = ξ := by
      rw [similarityVar_apply, sub_add_cancel, Real.one_rpow, div_one]
    obtain ⟨_, hne_u₀, _, hc3₀, _⟩ := hpde (ξ, 1 - a) ⟨ht₀, by rwa [hvar₀]⟩
    have hne : Ψ ξ ≠ 0 := by
      rw [similarityAnsatz_apply, hvar₀, sub_add_cancel, Real.one_rpow, one_mul] at hne_u₀
      exact hne_u₀
    obtain ⟨hd0, hd1, hd2⟩ := (isSpatiallyC3At_similarityAnsatz_iff ht₀).mp hc3₀
    rw [hvar₀] at hd0 hd1 hd2
    refine ⟨hne, hd0, hd1, hd2, fun t ht ↦ ?_⟩
    have hvar : similarityVar n a (ξ * (t + a) ^ n) t = ξ := by
      rw [similarityVar_apply, mul_div_cancel_right₀ ξ (Real.rpow_pos_of_pos ht n).ne']
    obtain ⟨_, _, _, hc3, heq⟩ := hpde (ξ * (t + a) ^ n, t) ⟨ht, by rwa [hvar]⟩
    rw [pde_operator_similarityAnsatz_of_isSpatiallyC3At ht hc3, hvar] at heq
    exact (mul_eq_zero.mp heq).resolve_left (Real.rpow_pos_of_pos ht (m - 1)).ne'
  · rintro hΨ ⟨x, t⟩ ⟨ht, hξ⟩
    obtain ⟨hne, hd0, hd1, hd2, heq⟩ := hΨ (similarityVar n a x t) hξ
    have hc3 : IsSpatiallyC3At (similarityAnsatz m n a Ψ) x t :=
      (isSpatiallyC3At_similarityAnsatz_iff ht).mpr ⟨hd0, hd1, hd2⟩
    refine ⟨ht, ?_, differentiableAt_time_similarityAnsatz ht hd0, hc3, ?_⟩
    · rw [similarityAnsatz_apply]
      exact mul_ne_zero (Real.rpow_pos_of_pos ht m).ne' hne
    · rw [pde_operator_similarityAnsatz_of_isSpatiallyC3At ht hc3, heq t ht, mul_zero]

/-- Second-derivative rescaling identity `(d^2/dz^2) F(c z) = c^2 F''(c z)`. -/
theorem deriv2_comp_mul_const (F : ℝ → ℝ) (c z : ℝ) :
    deriv (deriv (fun w ↦ F (c * w))) z = c ^ 2 * deriv (deriv F) (c * z) := by
  have h1 : deriv (fun w ↦ F (c * w)) = fun w ↦ c * deriv F (c * w) :=
    funext fun w ↦ by simpa [smul_eq_mul] using deriv_comp_mul_left c F w
  rw [h1, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]; ring

/-- Algebraic characterization of the autonomous integrable similarity exponents:
`-3 n + 1 = 0 ∧ μ - 4 m - n + 1 = 0 ∧ m + n = 0 ↔ m = -1 / 3 ∧ n = 1 / 3 ∧ μ = -2`. -/
theorem symmetryExponents_iff {m n mu : ℝ} :
    -3 * n + 1 = 0 ∧ mu - 4 * m - n + 1 = 0 ∧ m + n = 0 ↔
      m = -1 / 3 ∧ n = 1 / 3 ∧ mu = -2 := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩; norm_num

/-- At `(m, n) = (-1 / 3, 1 / 3)`, `(-1 / 3) Ψ(ξ) - (1 / 3) ξ Ψ'(ξ) = -(1 / 3) (ξ Ψ(ξ))'` whenever
`Ψ` is differentiable at `ξ`. -/
theorem ermakovLinearTerm_eq_neg_third_deriv_mul {Ψ : ℝ → ℝ} {ξ : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ ξ) :
    (-1 / 3 : ℝ) * Ψ ξ - (1 / 3 : ℝ) * ξ * deriv Ψ ξ =
      -(1 / 3 : ℝ) * deriv (fun η ↦ η * Ψ η) ξ := by
  have hd : HasDerivAt (fun η ↦ η * Ψ η) (1 * Ψ ξ + ξ * deriv Ψ ξ) ξ :=
    (hasDerivAt_id ξ).mul hΨ.hasDerivAt
  rw [hd.deriv]; ring

/-! ### 2. Canonical Ermakov Similarity Ansatz and Reduced Third-Order ODE -/

/-- Canonical Ermakov similarity variable `ξ(x, t) = x / (t + a)^{1 / 3}`. -/
noncomputable def ermakovSimilarityVar (a x t : ℝ) : ℝ := similarityVar (1 / 3) a x t

/-- Definitional unfolding of `Papers.arxiv_2508_17421.ermakovSimilarityVar`. -/
theorem ermakovSimilarityVar_def (a : ℝ) :
    ermakovSimilarityVar a = similarityVar (1 / 3) a := by rfl

@[simp, grind =] theorem ermakovSimilarityVar_apply (a x t : ℝ) :
    ermakovSimilarityVar a x t = x / (t + a) ^ (1 / 3 : ℝ) := by
  rw [ermakovSimilarityVar_def, similarityVar_apply]

/-- Evaluates `Papers.arxiv_2508_17421.ermakovSimilarityVar` along `x = γ (t + a)^{1 / 3}` for
`0 < t + a`. -/
@[grind =] theorem ermakovSimilarityVar_mul_rpow {a γ t : ℝ} (ht : 0 < t + a) :
    ermakovSimilarityVar a (γ * (t + a) ^ (1 / 3 : ℝ)) t = γ := by
  rw [ermakovSimilarityVar_apply,
    mul_div_cancel_right₀ γ (Real.rpow_pos_of_pos ht (1 / 3 : ℝ)).ne']

/-- Canonical Ermakov similarity ansatz `u(x, t) = (t + a)^{-1 / 3} Ψ(x / (t + a)^{1 / 3})`. -/
noncomputable def ermakovSimilarityAnsatz (a : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  similarityAnsatz (-1 / 3) (1 / 3) a Ψ x t

/-- Definitional unfolding of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz`. -/
theorem ermakovSimilarityAnsatz_def (a : ℝ) (Ψ : ℝ → ℝ) :
    ermakovSimilarityAnsatz a Ψ = similarityAnsatz (-1 / 3) (1 / 3) a Ψ := by rfl

@[simp, grind =] theorem ermakovSimilarityAnsatz_apply (a : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) :
    ermakovSimilarityAnsatz a Ψ x t =
      (t + a) ^ (-1 / 3 : ℝ) * Ψ (ermakovSimilarityVar a x t) := by
  rw [ermakovSimilarityAnsatz_def, similarityAnsatz_apply, ermakovSimilarityVar_def]

/-- Temporal differentiability of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` when
`0 < t + a`. -/
theorem differentiableAt_time_ermakovSimilarityAnsatz {a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (ermakovSimilarityVar a x t)) :
    DifferentiableAt ℝ (fun τ ↦ ermakovSimilarityAnsatz a Ψ x τ) t := by
  rw [ermakovSimilarityAnsatz_def]
  rw [ermakovSimilarityVar_def] at hΨ
  exact differentiableAt_time_similarityAnsatz ht hΨ

/-- Spatial `C^2` regularity equivalence for `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz`
when `0 < t + a`. -/
theorem isSpatiallyC2At_ermakovSimilarityAnsatz_iff {a x t : ℝ} {Ψ : ℝ → ℝ} (ht : 0 < t + a) :
    IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) x t ↔
      DifferentiableAt ℝ Ψ (ermakovSimilarityVar a x t) ∧
        DifferentiableAt ℝ (deriv Ψ) (ermakovSimilarityVar a x t) := by
  rw [ermakovSimilarityAnsatz_def, ermakovSimilarityVar_def]
  exact isSpatiallyC2At_similarityAnsatz_iff ht

/-- Spatial `C^3` regularity equivalence for `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz`
when `0 < t + a`. -/
theorem isSpatiallyC3At_ermakovSimilarityAnsatz_iff {a x t : ℝ} {Ψ : ℝ → ℝ} (ht : 0 < t + a) :
    IsSpatiallyC3At (ermakovSimilarityAnsatz a Ψ) x t ↔
      DifferentiableAt ℝ Ψ (ermakovSimilarityVar a x t) ∧
        DifferentiableAt ℝ (deriv Ψ) (ermakovSimilarityVar a x t) ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) (ermakovSimilarityVar a x t) := by
  rw [ermakovSimilarityAnsatz_def, ermakovSimilarityVar_def]
  exact isSpatiallyC3At_similarityAnsatz_iff ht

/-- Temporal partial derivative of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` when
`0 < t + a`. -/
theorem partialT_ermakovSimilarityAnsatz {a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (ermakovSimilarityVar a x t)) :
    partialT (ermakovSimilarityAnsatz a Ψ) x t =
      -(1 / 3 : ℝ) * (t + a) ^ (-4 / 3 : ℝ) *
        deriv (fun η ↦ η * Ψ η) (ermakovSimilarityVar a x t) := by
  rw [ermakovSimilarityAnsatz_def,
    partialT_similarityAnsatz ht (by rwa [← ermakovSimilarityVar_def]),
    ← ermakovSimilarityVar_def, show (-1 / 3 : ℝ) - 1 = -4 / 3 by norm_num,
    ermakovLinearTerm_eq_neg_third_deriv_mul hΨ]
  ring

/-- First spatial partial derivative of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` when
`0 < t + a`. -/
theorem partialX_ermakovSimilarityAnsatz {a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (ermakovSimilarityVar a x t)) :
    partialX (ermakovSimilarityAnsatz a Ψ) x t =
      (t + a) ^ (-2 / 3 : ℝ) * deriv Ψ (ermakovSimilarityVar a x t) := by
  rw [ermakovSimilarityAnsatz_def,
    partialX_similarityAnsatz ht (by rwa [← ermakovSimilarityVar_def]),
    ← ermakovSimilarityVar_def, show (-1 / 3 : ℝ) - 1 / 3 = -2 / 3 by norm_num]

/-- Second spatial partial derivative of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` when
`0 < t + a` and `ermakovSimilarityAnsatz a Ψ` is spatially `C^2` at `(x, t)`. -/
theorem partialXX_ermakovSimilarityAnsatz {a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hc2 : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) x t) :
    partialXX (ermakovSimilarityAnsatz a Ψ) x t =
      (t + a)⁻¹ * deriv (deriv Ψ) (ermakovSimilarityVar a x t) := by
  obtain ⟨_, hd1⟩ := (isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht).mp hc2
  have hvar : HasDerivAt (fun y ↦ ermakovSimilarityVar a y t) (1 / (t + a) ^ (1 / 3 : ℝ)) x := by
    simpa only [ermakovSimilarityVar_apply, id_eq] using
      (hasDerivAt_id x).div_const ((t + a) ^ (1 / 3 : ℝ))
  have hd := (hd1.hasDerivAt.comp x hvar).const_mul
    ((t + a) ^ (-1 / 3 : ℝ) * ((t + a) ^ (1 / 3 : ℝ))⁻¹)
  rw [partialXX_apply, ermakovSimilarityAnsatz_def, deriv_spatial_similarityAnsatz,
    ← ermakovSimilarityVar_def]
  refine hd.deriv.trans ?_
  have hrpow : (t + a) ^ (-1 / 3 : ℝ) * ((t + a) ^ (1 / 3 : ℝ))⁻¹ *
      (1 / (t + a) ^ (1 / 3 : ℝ)) = (t + a)⁻¹ := by
    rw [one_div ((t + a) ^ (1 / 3 : ℝ)), ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
      ← Real.rpow_add ht, show (-1 / 3 : ℝ) + -(1 / 3) + -(1 / 3) = -1 by norm_num,
      Real.rpow_neg_one]
  linear_combination deriv (deriv Ψ) (ermakovSimilarityVar a x t) * hrpow

/-- Third spatial partial derivative of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` when
`0 < t + a` and `ermakovSimilarityAnsatz a Ψ` is spatially `C^3` at `(x, t)`. -/
theorem partialXXX_ermakovSimilarityAnsatz {a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hc3 : IsSpatiallyC3At (ermakovSimilarityAnsatz a Ψ) x t) :
    partialXXX (ermakovSimilarityAnsatz a Ψ) x t =
      (t + a) ^ (-4 / 3 : ℝ) * deriv (deriv (deriv Ψ)) (ermakovSimilarityVar a x t) := by
  rw [ermakovSimilarityAnsatz_def] at hc3 ⊢
  rw [ermakovSimilarityVar_def]
  simpa only [show (-1 / 3 : ℝ) - 3 * (1 / 3 : ℝ) = -4 / 3 by norm_num] using
    partialXXX_similarityAnsatz_of_isSpatiallyC3At ht hc3

/-- Boundary-flux reduction identity for `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` at
`μ = -2`:
`u_{xx}(x, t) - (λ / 3) (t + a)^{-2} u(x, t)^{-3} = (t + a)⁻¹ (Ψ''(ξ) - (λ / 3) Ψ(ξ)^{-3})`. -/
theorem spatialFlux_ermakovSimilarityAnsatz {lam a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hc2 : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) x t) :
    partialXX (ermakovSimilarityAnsatz a Ψ) x t -
        (lam / 3) * (t + a) ^ (-2 : ℝ) * (ermakovSimilarityAnsatz a Ψ x t) ^ (-3 : ℤ) =
      (t + a)⁻¹ *
        (deriv (deriv Ψ) (ermakovSimilarityVar a x t) -
          (lam / 3) * (Ψ (ermakovSimilarityVar a x t)) ^ (-3 : ℤ)) := by
  rw [partialXX_ermakovSimilarityAnsatz ht hc2, ermakovSimilarityAnsatz_apply, mul_zpow]
  have hrpow : ((t + a) ^ (-1 / 3 : ℝ)) ^ (-3 : ℤ) = t + a := by
    rw [← Real.rpow_intCast ((t + a) ^ (-1 / 3 : ℝ)) (-3), ← Real.rpow_mul ht.le,
      show (-1 / 3 : ℝ) * ((-3 : ℤ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have ht2 : (t + a) ^ (-2 : ℝ) * (t + a) = (t + a)⁻¹ := by
    nth_rw 2 [← Real.rpow_one (t + a)]
    rw [← Real.rpow_add ht, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  rw [hrpow]
  linear_combination -(lam / 3) * (Ψ (ermakovSimilarityVar a x t)) ^ (-3 : ℤ) * ht2

/-- Solution predicate on `I ⊆ ℝ` for `Ψ'''(ξ) - (1 / 3) (ξ Ψ(ξ))' + λ Ψ(ξ)^{-4} Ψ'(ξ) = 0`. -/
def IsReducedThirdOrderODESolOn (lam : ℝ) (Ψ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ξ ∈ I, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
    DifferentiableAt ℝ (deriv (deriv Ψ)) ξ ∧
    deriv (deriv (deriv Ψ)) ξ - (1 / 3) * deriv (fun η ↦ η * Ψ η) ξ +
      lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn`. -/
theorem isReducedThirdOrderODESolOn_def (lam : ℝ) (Ψ : ℝ → ℝ) (I : Set ℝ) :
    IsReducedThirdOrderODESolOn lam Ψ I =
      (∀ ξ ∈ I, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) ξ ∧
        deriv (deriv (deriv Ψ)) ξ - (1 / 3) * deriv (fun η ↦ η * Ψ η) ξ +
          lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0) := by rfl

@[grind =] theorem isReducedThirdOrderODESolOn_iff {lam : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} :
    IsReducedThirdOrderODESolOn lam Ψ I ↔
      ∀ ξ ∈ I, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) ξ ∧
        deriv (deriv (deriv Ψ)) ξ - (1 / 3) * deriv (fun η ↦ η * Ψ η) ξ +
          lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0 := by rfl

/-- Global solution predicate on `ℝ` for `Ψ'''(ξ) - (1 / 3) (ξ Ψ(ξ))' + λ Ψ(ξ)^{-4} Ψ'(ξ) = 0`. -/
def IsReducedThirdOrderODESol (lam : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
    DifferentiableAt ℝ (deriv (deriv Ψ)) ξ ∧
    deriv (deriv (deriv Ψ)) ξ - (1 / 3) * deriv (fun η ↦ η * Ψ η) ξ +
      lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsReducedThirdOrderODESol`. -/
theorem isReducedThirdOrderODESol_def (lam : ℝ) (Ψ : ℝ → ℝ) :
    IsReducedThirdOrderODESol lam Ψ =
      (∀ ξ : ℝ, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) ξ ∧
        deriv (deriv (deriv Ψ)) ξ - (1 / 3) * deriv (fun η ↦ η * Ψ η) ξ +
          lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0) := by rfl

@[grind =] theorem isReducedThirdOrderODESol_iff {lam : ℝ} {Ψ : ℝ → ℝ} :
    IsReducedThirdOrderODESol lam Ψ ↔
      ∀ ξ : ℝ, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) ξ ∧
        deriv (deriv (deriv Ψ)) ξ - (1 / 3) * deriv (fun η ↦ η * Ψ η) ξ +
          lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ = 0 := by rfl

/-- Solving the reduced third-order ODE on `Set.univ` is equivalent to solving it globally. -/
theorem isReducedThirdOrderODESolOn_univ {lam : ℝ} {Ψ : ℝ → ℝ} :
    IsReducedThirdOrderODESolOn lam Ψ Set.univ ↔ IsReducedThirdOrderODESol lam Ψ := by
  simp [isReducedThirdOrderODESolOn_iff, isReducedThirdOrderODESol_iff]

/-- Restriction of a global reduced third-order ODE solution to any `I ⊆ ℝ`. -/
theorem IsReducedThirdOrderODESol.isReducedThirdOrderODESolOn {lam : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedThirdOrderODESol lam Ψ) (I : Set ℝ) : IsReducedThirdOrderODESolOn lam Ψ I :=
  fun ξ _ ↦ (isReducedThirdOrderODESol_iff.mp h) ξ

/-- Subset monotonicity of `Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn`. -/
theorem IsReducedThirdOrderODESolOn.mono {lam : ℝ} {Ψ : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (h : IsReducedThirdOrderODESolOn lam Ψ I₂) (hsub : I₁ ⊆ I₂) :
    IsReducedThirdOrderODESolOn lam Ψ I₁ := fun ξ hξ ↦ h ξ (hsub hξ)

/-- **Exact PDE–ODE symmetry reduction equivalence.** `ermakovSimilarityAnsatz a Ψ` solves the
temporally modulated third-order PDE with `μ = -2` on
`{(x, t) | 0 < t + a ∧ ermakovSimilarityVar a x t ∈ I}` if and only if `Ψ` solves the reduced
third-order ODE on `I`. -/
theorem isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz_iff {lam a : ℝ} {Ψ : ℝ → ℝ}
    {I : Set ℝ} :
    IsModulatedThirdOrderPDESolOn lam a (-2) (ermakovSimilarityAnsatz a Ψ)
        {p : ℝ × ℝ | 0 < p.2 + a ∧ ermakovSimilarityVar a p.1 p.2 ∈ I} ↔
      IsReducedThirdOrderODESolOn lam Ψ I := by
  rw [ermakovSimilarityAnsatz_def, ermakovSimilarityVar_def,
    isModulatedThirdOrderPDESolOn_similarityAnsatz_iff, isReducedThirdOrderODESolOn_iff]
  refine forall₂_congr fun ξ _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hd0 ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [show (-3 : ℝ) * (1 / 3) + 1 = 0 by norm_num,
    show (-2 : ℝ) - 4 * (-1 / 3) - 1 / 3 + 1 = 0 by norm_num, Real.rpow_zero, one_mul, mul_one,
    ermakovLinearTerm_eq_neg_third_deriv_mul hd0]
  exact ⟨fun h ↦ by linear_combination h (1 - a) (by linarith),
    fun h _ _ ↦ by linear_combination h⟩

/-- Any solution `Ψ` of `Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn lam Ψ I` lifts via
`Papers.arxiv_2508_17421.ermakovSimilarityAnsatz a Ψ` to
`Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn lam a (-2)` on any `D` mapped into `I`
with `0 < t + a`. -/
theorem IsReducedThirdOrderODESolOn.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz
    {lam a : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (hΨ : IsReducedThirdOrderODESolOn lam Ψ I)
    (hD : ∀ p ∈ D, 0 < p.2 + a ∧ ermakovSimilarityVar a p.1 p.2 ∈ I) :
    IsModulatedThirdOrderPDESolOn lam a (-2) (ermakovSimilarityAnsatz a Ψ) D :=
  (isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz_iff.mpr hΨ).mono hD

/-- Positive-time variant of the PDE–ODE equivalence on
`{(x, t) | 0 < t ∧ ermakovSimilarityVar a x t ∈ I}` when `0 ≤ a`. -/
theorem isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz_pos_time_iff {lam a : ℝ}
    {Ψ : ℝ → ℝ} {I : Set ℝ} (ha : 0 ≤ a) :
    IsModulatedThirdOrderPDESolOn lam a (-2) (ermakovSimilarityAnsatz a Ψ)
        {p : ℝ × ℝ | 0 < p.2 ∧ ermakovSimilarityVar a p.1 p.2 ∈ I} ↔
      IsReducedThirdOrderODESolOn lam Ψ I := by
  refine ⟨fun hpde ξ hξ ↦ ?_, fun hode ↦
    hode.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz fun p hp ↦
      ⟨by linarith [hp.1], hp.2⟩⟩
  rw [isModulatedThirdOrderPDESolOn_iff] at hpde
  have ht : 0 < (1 : ℝ) + a := by linarith
  let x : ℝ := ξ * (1 + a) ^ (1 / 3 : ℝ)
  have hvar : ermakovSimilarityVar a x 1 = ξ := ermakovSimilarityVar_mul_rpow ht
  obtain ⟨_, hne_u, _, hc3, heq⟩ := hpde (x, 1) ⟨zero_lt_one, by rwa [hvar]⟩
  have hne : Ψ ξ ≠ 0 := by
    rw [ermakovSimilarityAnsatz_apply, hvar] at hne_u
    exact right_ne_zero_of_mul hne_u
  obtain ⟨hd0, hd1, hd2⟩ := (isSpatiallyC3At_ermakovSimilarityAnsatz_iff ht).mp hc3
  rw [hvar] at hd0 hd1 hd2
  rw [ermakovSimilarityAnsatz_def] at hc3 heq
  rw [pde_operator_similarityAnsatz_of_isSpatiallyC3At ht hc3, ← ermakovSimilarityVar_def,
    hvar] at heq
  have hode := (mul_eq_zero.mp heq).resolve_left (Real.rpow_pos_of_pos ht (-1 / 3 - 1)).ne'
  simp only [show (-3 : ℝ) * (1 / 3) + 1 = 0 by norm_num,
    show (-2 : ℝ) - 4 * (-1 / 3) - 1 / 3 + 1 = 0 by norm_num, Real.rpow_zero, one_mul, mul_one,
    ermakovLinearTerm_eq_neg_third_deriv_mul hd0] at hode
  exact ⟨hne, hd0, hd1, hd2, by linear_combination hode⟩

/-! ### 3. Integrated Second-Order Symmetry Reduction (`ζ ∈ ℝ`) -/

/-- Solution predicate on `I ⊆ ℝ` for `Ψ''(ξ) - (1 / 3) ξ Ψ(ξ) - (λ / 3) Ψ(ξ)^{-3} = ζ`. -/
def IsZetaReducedSolOn (lam zeta : ℝ) (Ψ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ξ ∈ I, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
    deriv (deriv Ψ) ξ - (1 / 3) * ξ * Ψ ξ - (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) = zeta

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsZetaReducedSolOn`. -/
theorem isZetaReducedSolOn_def (lam zeta : ℝ) (Ψ : ℝ → ℝ) (I : Set ℝ) :
    IsZetaReducedSolOn lam zeta Ψ I =
      (∀ ξ ∈ I, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        deriv (deriv Ψ) ξ - (1 / 3) * ξ * Ψ ξ - (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) = zeta) := by rfl

@[grind =] theorem isZetaReducedSolOn_iff {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} :
    IsZetaReducedSolOn lam zeta Ψ I ↔
      ∀ ξ ∈ I, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        deriv (deriv Ψ) ξ - (1 / 3) * ξ * Ψ ξ - (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) = zeta := by rfl

/-- Global solution predicate on `ℝ` for `Ψ''(ξ) - (1 / 3) ξ Ψ(ξ) - (λ / 3) Ψ(ξ)^{-3} = ζ`. -/
def IsZetaReducedSol (lam zeta : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
    deriv (deriv Ψ) ξ - (1 / 3) * ξ * Ψ ξ - (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) = zeta

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsZetaReducedSol`. -/
theorem isZetaReducedSol_def (lam zeta : ℝ) (Ψ : ℝ → ℝ) :
    IsZetaReducedSol lam zeta Ψ =
      (∀ ξ : ℝ, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        deriv (deriv Ψ) ξ - (1 / 3) * ξ * Ψ ξ - (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) = zeta) := by rfl

@[grind =] theorem isZetaReducedSol_iff {lam zeta : ℝ} {Ψ : ℝ → ℝ} :
    IsZetaReducedSol lam zeta Ψ ↔
      ∀ ξ : ℝ, Ψ ξ ≠ 0 ∧ DifferentiableAt ℝ Ψ ξ ∧ DifferentiableAt ℝ (deriv Ψ) ξ ∧
        deriv (deriv Ψ) ξ - (1 / 3) * ξ * Ψ ξ - (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) = zeta := by rfl

/-- Solving the `ζ`-reduced second-order ODE on `Set.univ` is equivalent to solving it globally. -/
theorem isZetaReducedSolOn_univ {lam zeta : ℝ} {Ψ : ℝ → ℝ} :
    IsZetaReducedSolOn lam zeta Ψ Set.univ ↔ IsZetaReducedSol lam zeta Ψ := by
  simp [isZetaReducedSolOn_iff, isZetaReducedSol_iff]

/-- Restriction of a global `ζ`-reduced solution to any `I ⊆ ℝ`. -/
theorem IsZetaReducedSol.isZetaReducedSolOn {lam zeta : ℝ} {Ψ : ℝ → ℝ}
    (h : IsZetaReducedSol lam zeta Ψ) (I : Set ℝ) : IsZetaReducedSolOn lam zeta Ψ I :=
  fun ξ _ ↦ (isZetaReducedSol_iff.mp h) ξ

/-- Subset monotonicity of `Papers.arxiv_2508_17421.IsZetaReducedSolOn`. -/
theorem IsZetaReducedSolOn.mono {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (h : IsZetaReducedSolOn lam zeta Ψ I₂) (hsub : I₁ ⊆ I₂) :
    IsZetaReducedSolOn lam zeta Ψ I₁ := fun ξ hξ ↦ h ξ (hsub hξ)

/-- Pointwise expression for `deriv (deriv Ψ) ξ` from
`Papers.arxiv_2508_17421.IsZetaReducedSolOn`. -/
theorem IsZetaReducedSolOn.deriv_deriv_eq {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (h : IsZetaReducedSolOn lam zeta Ψ I) {ξ : ℝ} (hξ : ξ ∈ I) :
    deriv (deriv Ψ) ξ = (1 / 3) * ξ * Ψ ξ + (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) + zeta := by
  linarith [(h ξ hξ).2.2.2]

/-- Pointwise expression for `deriv (deriv Ψ) ξ` from
`Papers.arxiv_2508_17421.IsZetaReducedSol`. -/
theorem IsZetaReducedSol.deriv_deriv_eq {lam zeta : ℝ} {Ψ : ℝ → ℝ}
    (h : IsZetaReducedSol lam zeta Ψ) (ξ : ℝ) :
    deriv (deriv Ψ) ξ = (1 / 3) * ξ * Ψ ξ + (lam / 3) * (Ψ ξ) ^ (-3 : ℤ) + zeta := by
  linarith [(h ξ).2.2.2]

/-- **Forward differentiation of the `ζ`-reduced ODE on open sets.** On any open `I ⊆ ℝ`, a
solution of `Papers.arxiv_2508_17421.IsZetaReducedSolOn lam zeta Ψ I` automatically has
differentiable second derivative and solves
`Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn lam Ψ I`. -/
theorem IsZetaReducedSolOn.isReducedThirdOrderODESolOn {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (h : IsZetaReducedSolOn lam zeta Ψ I) (hI : IsOpen I) :
    IsReducedThirdOrderODESolOn lam Ψ I := by
  intro ξ hξ
  obtain ⟨hne, hd0, hd1, _⟩ := h ξ hξ
  have hev : deriv (deriv Ψ) =ᶠ[𝓝 ξ]
      fun η ↦ (1 / 3) * (η * Ψ η) + (lam / 3) * (Ψ η) ^ (-3 : ℤ) + zeta := by
    filter_upwards [hI.mem_nhds hξ] with η hη; rw [h.deriv_deriv_eq hη]; ring
  have hmul : HasDerivAt (fun η ↦ η * Ψ η) (deriv (fun η ↦ η * Ψ η) ξ) ξ :=
    ((hasDerivAt_id ξ).mul hd0.hasDerivAt).differentiableAt.hasDerivAt
  have hp1 := hmul.const_mul (1 / 3 : ℝ)
  have hp2 := (hasDerivAt_comp_zpow_neg_three hd0 hne).const_mul (lam / 3)
  have hrhs : HasDerivAt (fun η ↦ (1 / 3) * (η * Ψ η) + (lam / 3) * (Ψ η) ^ (-3 : ℤ) + zeta)
      ((1 / 3) * deriv (fun η ↦ η * Ψ η) ξ - lam * (Ψ ξ) ^ (-4 : ℤ) * deriv Ψ ξ) ξ :=
    ((hp1.add hp2).add_const zeta).congr_deriv (by ring)
  have hd2 := hrhs.congr_of_eventuallyEq hev
  exact ⟨hne, hd0, hd1, hd2.differentiableAt, by rw [hd2.deriv]; ring⟩

/-- **Global forward differentiation of the `ζ`-reduced ODE.** -/
theorem IsZetaReducedSol.isReducedThirdOrderODESol {lam zeta : ℝ} {Ψ : ℝ → ℝ}
    (h : IsZetaReducedSol lam zeta Ψ) : IsReducedThirdOrderODESol lam Ψ :=
  isReducedThirdOrderODESolOn_univ.mp
    ((h.isZetaReducedSolOn Set.univ).isReducedThirdOrderODESolOn isOpen_univ)

/-- Lifts a local `ζ`-reduced ODE solution on open `I` to the modulated PDE (`μ = -2`). -/
theorem IsZetaReducedSolOn.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz
    {lam zeta a : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (h : IsZetaReducedSolOn lam zeta Ψ I) (hI : IsOpen I)
    (hD : ∀ p ∈ D, 0 < p.2 + a ∧ ermakovSimilarityVar a p.1 p.2 ∈ I) :
    IsModulatedThirdOrderPDESolOn lam a (-2) (ermakovSimilarityAnsatz a Ψ) D :=
  (h.isReducedThirdOrderODESolOn hI).isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz hD

/-- Lifts a global `ζ`-reduced ODE solution to the temporally modulated PDE (`μ = -2`) on
`{(x, t) | 0 < t + a}`. -/
theorem IsZetaReducedSol.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz
    {lam zeta a : ℝ} {Ψ : ℝ → ℝ} (h : IsZetaReducedSol lam zeta Ψ) :
    IsModulatedThirdOrderPDESolOn lam a (-2) (ermakovSimilarityAnsatz a Ψ)
      {p : ℝ × ℝ | 0 < p.2 + a} :=
  (h.isReducedThirdOrderODESol.isReducedThirdOrderODESolOn Set.univ)
    |>.isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz fun _ hp ↦ ⟨hp, mem_univ _⟩

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : ∀ w ∈ Icc α β, HasDerivAt f 0 w) : f α = f β := by
  have hcont : ContinuousOn f (Icc α β) := fun w hw ↦ (hf w hw).continuousAt.continuousWithinAt
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hαβ hcont
    fun w hw ↦ hf w (Ioo_subset_Icc_self hw)
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hαβ.ne')]

private lemma eq_of_hasDerivAt_zero_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : ∀ w ∈ I, HasDerivAt f 0 w) {ξ ξ₀ : ℝ} (hξ : ξ ∈ I) (hξ₀ : ξ₀ ∈ I) :
    f ξ = f ξ₀ := by
  rcases lt_trichotomy ξ ξ₀ with hlt | rfl | hgt
  · exact eq_of_hasDerivAt_zero_Icc hlt fun w hw ↦ hf w (hI.out hξ hξ₀ hw)
  · rfl
  · exact (eq_of_hasDerivAt_zero_Icc hgt fun w hw ↦ hf w (hI.out hξ₀ hξ hw)).symm

/-- **Converse integration on order-connected sets.** Every solution of
`Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn lam Ψ I` on an order-connected set `I ⊆ ℝ`
satisfies `Papers.arxiv_2508_17421.IsZetaReducedSolOn lam zeta Ψ I` for some `zeta : ℝ`. -/
theorem exists_zeta_isZetaReducedSolOn_of_ordConnected {lam : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (h : IsReducedThirdOrderODESolOn lam Ψ I) :
    ∃ zeta : ℝ, IsZetaReducedSolOn lam zeta Ψ I := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨ξ₀, hξ₀⟩
  · exact ⟨0, fun _ hmem ↦ False.elim hmem⟩
  · let F : ℝ → ℝ := fun η ↦ deriv (deriv Ψ) η - (1 / 3) * η * Ψ η - (lam / 3) * (Ψ η) ^ (-3 : ℤ)
    have hF_deriv : ∀ η ∈ I, HasDerivAt F 0 η := by
      intro η hη
      obtain ⟨hne, hd0, _, hd2, hode⟩ := h η hη
      have hmul : HasDerivAt (fun τ ↦ τ * Ψ τ) (1 * Ψ η + η * deriv Ψ η) η :=
        (hasDerivAt_id η).mul hd0.hasDerivAt
      have hp1 : HasDerivAt (fun τ ↦ (1 / 3) * τ * Ψ τ)
          ((1 / 3) * deriv (fun τ ↦ τ * Ψ τ) η) η :=
        ((hmul.const_mul (1 / 3 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ by dsimp only; ring)).congr_deriv (by rw [hmul.deriv])
      have hp2 := (hasDerivAt_comp_zpow_neg_three hd0 hne).const_mul (lam / 3)
      exact ((hd2.hasDerivAt.sub hp1).sub hp2).congr_deriv (by linear_combination hode)
    exact ⟨F ξ₀, fun ξ hξ ↦ ⟨(h ξ hξ).1, (h ξ hξ).2.1, (h ξ hξ).2.2.1,
      eq_of_hasDerivAt_zero_ordConnected hI hF_deriv hξ hξ₀⟩⟩

/-- **Converse integration on convex sets.** Every solution of
`Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn lam Ψ I` on a convex set `I ⊆ ℝ` satisfies
`Papers.arxiv_2508_17421.IsZetaReducedSolOn lam zeta Ψ I` for some `zeta : ℝ`. -/
theorem exists_zeta_isZetaReducedSolOn_of_convex {lam : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h : IsReducedThirdOrderODESolOn lam Ψ I) :
    ∃ zeta : ℝ, IsZetaReducedSolOn lam zeta Ψ I :=
  exists_zeta_isZetaReducedSolOn_of_ordConnected hI.ordConnected h

/-- **Converse integration on open intervals `(α, β)`.** -/
theorem exists_zeta_isZetaReducedSolOn_Ioo {lam α β : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedThirdOrderODESolOn lam Ψ (Set.Ioo α β)) :
    ∃ zeta : ℝ, IsZetaReducedSolOn lam zeta Ψ (Set.Ioo α β) :=
  exists_zeta_isZetaReducedSolOn_of_convex (convex_Ioo α β) h

/-- **Global converse integration on `ℝ`.** -/
theorem exists_zeta_isZetaReducedSol_of_isReducedThirdOrderODESol {lam : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedThirdOrderODESol lam Ψ) :
    ∃ zeta : ℝ, IsZetaReducedSol lam zeta Ψ := by
  obtain ⟨zeta, hzeta⟩ := exists_zeta_isZetaReducedSolOn_of_convex convex_univ
    (h.isReducedThirdOrderODESolOn Set.univ)
  exact ⟨zeta, isZetaReducedSolOn_univ.mp hzeta⟩

/-- **Equivalence between the third-order and `ζ`-reduced second-order ODEs** on open convex `I`. -/
theorem isReducedThirdOrderODESolOn_iff_exists_isZetaReducedSolOn {lam : ℝ} {Ψ : ℝ → ℝ}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) :
    IsReducedThirdOrderODESolOn lam Ψ I ↔ ∃ zeta : ℝ, IsZetaReducedSolOn lam zeta Ψ I :=
  ⟨exists_zeta_isZetaReducedSolOn_of_convex hI_conv,
    fun ⟨_, hz⟩ ↦ hz.isReducedThirdOrderODESolOn hI_open⟩

/-- **Global equivalence between the third-order and `ζ`-reduced second-order ODEs** on `ℝ`. -/
theorem isReducedThirdOrderODESol_iff_exists_isZetaReducedSol {lam : ℝ} {Ψ : ℝ → ℝ} :
    IsReducedThirdOrderODESol lam Ψ ↔ ∃ zeta : ℝ, IsZetaReducedSol lam zeta Ψ :=
  ⟨exists_zeta_isZetaReducedSol_of_isReducedThirdOrderODESol,
    fun ⟨_, hz⟩ ↦ hz.isReducedThirdOrderODESol⟩

end Papers.arxiv_2508_17421

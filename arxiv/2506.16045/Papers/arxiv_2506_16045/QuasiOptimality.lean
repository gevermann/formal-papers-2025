module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linwan Feng, David Shirokoff, Wooyoung
   Choi, "Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi
   Equations", arXiv:2506.16045v1, https://arxiv.org/abs/2506.16045v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2506_16045.Defs

/-!
# Quasi-Optimality of the Preconditioned Condition-Number Bound

This module formalizes the convex linear-matrix-inequality optimization analysis and
quasi-optimality guarantees for constant-coefficient Riesz preconditioners of the two-dimensional
Serre-Green-Naghdi elliptic operator in `arXiv:2506.16045v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_16045.mem_feasibleSetS_iff_reduced`,
  `Papers.arxiv_2506_16045.convex_feasibleSetS`,
  `Papers.arxiv_2506_16045.feasibleSetS_nonempty`,
  `Papers.arxiv_2506_16045.one_le_gammaStarP`: reduced $2 \times 2$ characterization, convexity,
  nonemptiness, and lower bounds on `feasibleSetS` and `gammaStarP`.
* `Papers.arxiv_2506_16045.mem_feasibleSetS_iff_of_flat`,
  `Papers.arxiv_2506_16045.gammaStarP_eq_kappaUb_of_flat`,
  `Papers.arxiv_2506_16045.mem_feasibleSetS_kappaUb_iff_of_flat`: flat-bathymetry polyhedral
  reduction, exact optimality of `kappaUb`, and characterization of all optimal `(σ, α)` pairs.
* `Papers.arxiv_2506_16045.outer_polyhedral_of_mem_feasibleSetS`,
  `Papers.arxiv_2506_16045.mem_feasibleSetS_of_inner_polyhedral`,
  `Papers.arxiv_2506_16045.polyhedral_bounds_feasibleSetS`: outer and inner polyhedral bounds
  on `feasibleSetS` and inner-polyhedral optimality of `(sigmaStar, alphaStar, kappaUb)`.
* `Papers.arxiv_2506_16045.outerGammaBound`,
  `Papers.arxiv_2506_16045.quasiOptimality_kappaUb`: outer condition-number lower bound `Γ` and
  global constant-factor quasi-optimality `(4 + √13) / (4 - √13)` of `kappaUb`.
* `Papers.arxiv_2506_16045.altLowerFactor`, `Papers.arxiv_2506_16045.altUpperFactor`,
  `Papers.arxiv_2506_16045.sigmaAlt`, `Papers.arxiv_2506_16045.alphaAlt`,
  `Papers.arxiv_2506_16045.gammaAlt`, `Papers.arxiv_2506_16045.gammaAlt_le_mul_gammaStarP`,
  `Papers.arxiv_2506_16045.alt_ratio_lt_spectral_ratio`: alternative diagonal scaling yielding
  the sharpened quasi-optimality factor `(2 + √3)² < (4 + √13) / (4 - √13)`.

## Source correspondence

* Appendix B, Problem `(P)` and `(Def:S)` (`MainBody.tex:1210–1262`): `convex_feasibleSetS`,
  `mem_feasibleSetS_iff_reduced`, `feasibleSetS_nonempty`, `one_le_of_mem_feasibleSetS`,
  `bddBelow_image_gamma_feasibleSetS`, `one_le_gammaStarP`.
* Appendix B, Case 1 and `(Eq:CompWiseFlatBottom)` (`MainBody.tex:1265–1286`):
  `mem_feasibleSetS_iff_ae_flat`, `mem_feasibleSetS_iff_of_flat`, `gammaStarP_eq_kappaUb_of_flat`,
  `gammaStarP_eq_ratio_cubed_of_flat`, `gammaStarP_eq_max_ratio_of_flat`,
  `mem_feasibleSetS_kappaUb_iff_of_flat`.
* Appendix B, Proposition B.2 (`Prop:PolyhedralApprx`, `MainBody.tex:1295–1393`):
  `ae_diag_bounds_of_mem_feasibleSetS`, `outer_polyhedral_of_mem_feasibleSetS`,
  `mem_feasibleSetS_of_ae_suffCondition`, `mem_feasibleSetS_of_inner_polyhedral`,
  `polyhedral_bounds_feasibleSetS`, `sigmaStar_inner_polyhedral`,
  `kappaUb_le_of_inner_polyhedral`.
* Appendix B, Theorem B.1 (`Thm:Quasiopt`, `Def:BigGamma`, `MainBody.tex:1226–1231, 1395–1416`):
  `outerGammaBound`, `outerGammaBound_le_gammaStarP`, `sigmaStar_le_lambdaPlus_mul_essSup`,
  `kappaUb_le_mul_outerGammaBound`, `gammaStarP_le_kappaUb`, `quasiOptimality_kappaUb`.
* Appendix B, Remark 10 (`Rmk:OptCoeff`) and `(Def:CoefMatIneq)` (`MainBody.tex:1418–1436`):
  `altLowerFactor`, `altUpperFactor`, `numberMatrix_alt_loewner_lower`,
  `numberMatrix_alt_loewner_upper`, `sgnReducedMatrix_alt_loewner_lower`,
  `sgnReducedMatrix_alt_loewner_upper`, `mem_feasibleSetS_of_alt_inner_polyhedral`, `sigmaAlt`,
  `alphaAlt`, `gammaAlt`, `mem_feasibleSetS_sigmaAlt`, `gammaAlt_le_mul_gammaStarP`,
  `alt_ratio_lt_spectral_ratio`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16045

open MeasureTheory
open scoped ENNReal Matrix ComplexOrder

section MatrixHelpers

private theorem precondBlockMatrix_comb (a b σ₁ α₁ σ₂ α₂ : ℝ) :
    precondBlockMatrix (a * σ₁ + b * σ₂) (a * α₁ + b * α₂) =
      a • precondBlockMatrix σ₁ α₁ + b • precondBlockMatrix σ₂ α₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem posSemidef_diagonal_two_sub {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) :
    (Matrix.diagonal ![a₁, b₁] - Matrix.diagonal ![a₂, b₂]).PosSemidef := by
  have heq : Matrix.diagonal ![a₁, b₁] - Matrix.diagonal ![a₂, b₂] =
      Matrix.diagonal ![a₁ - a₂, b₁ - b₂] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [sub_nonneg, ha, hb]

private theorem posSemidef_smul_diagonal_two_sub {γ a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ γ * a₁) (hb : b₂ ≤ γ * b₁) :
    (γ • Matrix.diagonal ![a₁, b₁] - Matrix.diagonal ![a₂, b₂]).PosSemidef := by
  have heq : γ • Matrix.diagonal ![a₁, b₁] - Matrix.diagonal ![a₂, b₂] =
      Matrix.diagonal ![γ * a₁ - a₂, γ * b₁ - b₂] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [sub_nonneg, ha, hb]

end MatrixHelpers

section FeasibleSetProperties

variable {X : Type*} [MeasurableSpace X] {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
  {μ : Measure X}

/-! ## Reduced Characterization, Convexity, and Lower Bounds on the Feasible Set -/

/-- Reduced $2 \times 2$ characterization of `feasibleSetS` obtained via pointwise Householder
alignment of the bathymetry gradient. -/
theorem mem_feasibleSetS_iff_reduced {p : ℝ × ℝ × ℝ} :
    p ∈ feasibleSetS η gradH μ ↔
      ∀ᵐ x ∂μ, η x ≤ p.1 ∧ p.1 ≤ p.2.2 * η x ∧
        (Matrix.diagonal ![p.1, p.2.1] - sgnReducedMatrix (η x) ‖gradH x‖).PosSemidef ∧
        (p.2.2 • sgnReducedMatrix (η x) ‖gradH x‖ -
          Matrix.diagonal ![p.1, p.2.1]).PosSemidef := by
  simp only [mem_feasibleSetS_iff, posSemidef_precondBlockMatrix_sub_sgnBlockMatrix_iff,
    posSemidef_smul_sgnBlockMatrix_sub_precondBlockMatrix_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ by tauto)

/-- Convexity of the linear-matrix-inequality feasible set `feasibleSetS η gradH μ`. -/
theorem convex_feasibleSetS (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : Convex ℝ (feasibleSetS η gradH μ) := by
  intro p hp q hq a b ha hb hab
  rw [mem_feasibleSetS_iff] at hp hq ⊢
  refine (hp.and hq).mono fun x ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩ ↦ ?_
  set M := sgnBlockMatrix (η x) (gradH x)
  have hcomb1 : precondBlockMatrix (a • p + b • q).1 (a • p + b • q).2.1 - M =
      a • (precondBlockMatrix p.1 p.2.1 - M) + b • (precondBlockMatrix q.1 q.2.1 - M) := by
    change precondBlockMatrix (a * p.1 + b * q.1) (a * p.2.1 + b * q.2.1) - M = _
    nth_rw 1 [← one_smul ℝ M]
    rw [precondBlockMatrix_comb, ← hab, add_smul, smul_sub, smul_sub]; abel
  have hcomb2 : (a • p + b • q).2.2 • M -
      precondBlockMatrix (a • p + b • q).1 (a • p + b • q).2.1 =
      a • (p.2.2 • M - precondBlockMatrix p.1 p.2.1) +
        b • (q.2.2 • M - precondBlockMatrix q.1 q.2.1) := by
    change (a * p.2.2 + b * q.2.2) • M -
      precondBlockMatrix (a * p.1 + b * q.1) (a * p.2.1 + b * q.2.1) = _
    rw [add_smul, mul_smul, mul_smul, precondBlockMatrix_comb, smul_sub, smul_sub]; abel
  exact ⟨hcomb1 ▸ (hp1.smul ha).add (hq1.smul hb), hcomb2 ▸ (hp2.smul ha).add (hq2.smul hb)⟩

/-- Nonemptiness of `feasibleSetS η gradH μ` for essentially bounded `η` and `gradH` with
strictly positive `etaMin`. -/
theorem feasibleSetS_nonempty [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : (feasibleSetS η gradH μ).Nonempty :=
  ⟨(sigmaStar η gradH μ, alphaStar η gradH μ, kappaUb η gradH μ),
    mem_feasibleSetS_sigmaStar hη hgrad hmin⟩

/-- Almost-everywhere diagonal inequalities satisfied by any feasible triple in `feasibleSetS`. -/
theorem ae_diag_bounds_of_mem_feasibleSetS {σ α γ : ℝ}
    (hp : (σ, α, γ) ∈ feasibleSetS η gradH μ) :
    ∀ᵐ x ∂μ, (η x ≤ σ ∧ σ ≤ γ * η x) ∧
      (η x + η x * ‖gradH x‖ ^ 2 ≤ σ ∧ σ ≤ γ * (η x + η x * ‖gradH x‖ ^ 2)) ∧
      ((1 / 3) * η x ^ 3 ≤ α ∧ α ≤ γ * ((1 / 3) * η x ^ 3)) := by
  refine (mem_feasibleSetS_iff_reduced.mp hp).mono fun x ⟨hη1, hη2, hpsd1, hpsd2⟩ ↦ ?_
  have hd10 := hpsd1.diag_nonneg (i := 0)
  have hd11 := hpsd1.diag_nonneg (i := 1)
  have hd20 := hpsd2.diag_nonneg (i := 0)
  have hd21 := hpsd2.diag_nonneg (i := 1)
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, sgnReducedMatrix_00,
    sgnReducedMatrix_11, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.isValue,
    ↓reduceIte] at hd10 hd11 hd20 hd21
  exact ⟨⟨hη1, hη2⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every feasible triple `(σ, α, γ) ∈ feasibleSetS η gradH μ` satisfies `0 < σ`, `0 < α`, and
`1 ≤ γ` when `0 < etaMin η μ` and `μ ≠ 0`. -/
theorem one_le_of_mem_feasibleSetS [NeZero μ] (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ)
    {σ α γ : ℝ} (hp : (σ, α, γ) ∈ feasibleSetS η gradH μ) :
    0 < σ ∧ 0 < α ∧ 1 ≤ γ := by
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  obtain ⟨x, hpos, ⟨hη1, hη2⟩, -, ⟨hα1, -⟩⟩ :=
    ((ae_eta_pos hη hmin).and (ae_diag_bounds_of_mem_feasibleSetS hp)).exists
  exact ⟨hpos.trans_le hη1, (mul_pos (by positivity) (pow_pos hpos 3)).trans_le hα1, by nlinarith⟩

/-- The projection of `feasibleSetS η gradH μ` onto the condition-number factor `γ` is bounded
below. -/
theorem bddBelow_image_gamma_feasibleSetS [NeZero μ] (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ) :
    BddBelow ((fun p : ℝ × ℝ × ℝ ↦ p.2.2) '' feasibleSetS η gradH μ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨σ, α, γ⟩, hp, rfl⟩
  exact (one_le_of_mem_feasibleSetS hη hmin hp).2.2

/-- The optimal condition-number factor `gammaStarP` bounds every feasible `γ` from below. -/
theorem gammaStarP_le_of_mem_feasibleSetS [NeZero μ] (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ)
    {σ α γ : ℝ} (hp : (σ, α, γ) ∈ feasibleSetS η gradH μ) :
    gammaStarP η gradH μ ≤ γ := by
  rw [gammaStarP_def]
  exact csInf_le (bddBelow_image_gamma_feasibleSetS hη hmin) ⟨(σ, α, γ), hp, rfl⟩

/-- The optimal condition-number factor `gammaStarP η gradH μ` is at least `1`. -/
theorem one_le_gammaStarP [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : 1 ≤ gammaStarP η gradH μ := by
  rw [gammaStarP_def]
  refine le_csInf ((feasibleSetS_nonempty hη hgrad hmin).image _) ?_
  rintro _ ⟨⟨σ, α, γ⟩, hp, rfl⟩
  exact (one_le_of_mem_feasibleSetS hη hmin hp).2.2

/-! ## Polyhedral Outer and Inner Bounds on the Feasible Set -/

/-- Outer polyhedral bound on `feasibleSetS`: every feasible triple `(σ, α, γ)` satisfies the
essential-extrema linear inequalities for `σ` and `α`. -/
theorem outer_polyhedral_of_mem_feasibleSetS [NeZero μ] (hη : MemLp η ∞ μ)
    (hmin : 0 < etaMin η μ) {σ α γ : ℝ} (hp : (σ, α, γ) ∈ feasibleSetS η gradH μ) :
    essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ ≤ σ ∧
      σ ≤ γ * etaMin η μ ∧
      (1 / 3) * etaMax η μ ^ 3 ≤ α ∧
      α ≤ γ * ((1 / 3) * etaMin η μ ^ 3) := by
  have hγ : 0 < γ := zero_lt_one.trans_le (one_le_of_mem_feasibleSetS hη hmin hp).2.2
  have hdiag := ae_diag_bounds_of_mem_feasibleSetS hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hae : ∀ᵐ x ∂μ, η x + 1 * η x * ‖gradH x‖ ^ 2 ≤ σ :=
      hdiag.mono fun x ⟨_, ⟨h1, _⟩, _⟩ ↦ by simpa only [one_mul] using h1
    simpa only [one_mul] using essSup_eta_add_mul_grad_sq_le_of_ae_le zero_le_one hη hmin hae
  · exact (inv_mul_le_iff₀ hγ).mp (le_etaMin_of_ae_le hη
      (hdiag.mono fun _ ⟨⟨_, h2⟩, _, _⟩ ↦ (inv_mul_le_iff₀ hγ).mpr h2))
  · linarith [etaMax_pow_three_le_of_ae_le hη hmin
      (hdiag.mono fun _ ⟨_, _, ⟨h1, _⟩⟩ ↦ by linarith : ∀ᵐ x ∂μ, η x ^ 3 ≤ 3 * α)]
  · have hae : ∀ᵐ x ∂μ, (3 * α) / γ ≤ η x ^ 3 :=
      hdiag.mono fun _ ⟨_, _, ⟨_, h2⟩⟩ ↦ (div_le_iff₀' hγ).mpr (by linarith)
    linarith [(div_le_iff₀' hγ).mp (le_etaMin_pow_three_of_ae_le hη hmin hae)]

private theorem mem_feasibleSetS_of_general_diag {c₁ c₂ d₁ d₂ σ α γ : ℝ} (hγ : 0 ≤ γ)
    (hη_nonneg : ∀ᵐ x ∂μ, 0 ≤ η x)
    (hlow : ∀ {s g : ℝ}, 0 ≤ s →
      (sgnReducedMatrix s g - Matrix.diagonal ![s + c₁ * s * g ^ 2, d₁ * s ^ 3]).PosSemidef)
    (hup : ∀ {s g : ℝ}, 0 ≤ s →
      (Matrix.diagonal ![s + c₂ * s * g ^ 2, d₂ * s ^ 3] - sgnReducedMatrix s g).PosSemidef)
    (hsuff : ∀ᵐ x ∂μ, (η x ≤ σ ∧ σ ≤ γ * η x) ∧
      (η x + c₂ * η x * ‖gradH x‖ ^ 2 ≤ σ ∧ σ ≤ γ * (η x + c₁ * η x * ‖gradH x‖ ^ 2)) ∧
      (d₂ * η x ^ 3 ≤ α ∧ α ≤ γ * (d₁ * η x ^ 3))) :
    (σ, α, γ) ∈ feasibleSetS η gradH μ := by
  rw [mem_feasibleSetS_iff_reduced]
  refine (hη_nonneg.and hsuff).mono fun x ⟨hpos, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ ↦ ⟨h1, h2, ?_, ?_⟩
  · have hsum : Matrix.diagonal ![σ, α] - sgnReducedMatrix (η x) ‖gradH x‖ =
        (Matrix.diagonal ![σ, α] -
          Matrix.diagonal ![η x + c₂ * η x * ‖gradH x‖ ^ 2, d₂ * η x ^ 3]) +
        (Matrix.diagonal ![η x + c₂ * η x * ‖gradH x‖ ^ 2, d₂ * η x ^ 3] -
          sgnReducedMatrix (η x) ‖gradH x‖) := by abel
    exact hsum ▸ (posSemidef_diagonal_two_sub h3 h5).add (hup hpos)
  · have hsum : γ • sgnReducedMatrix (η x) ‖gradH x‖ - Matrix.diagonal ![σ, α] =
        γ • (sgnReducedMatrix (η x) ‖gradH x‖ -
          Matrix.diagonal ![η x + c₁ * η x * ‖gradH x‖ ^ 2, d₁ * η x ^ 3]) +
        (γ • Matrix.diagonal ![η x + c₁ * η x * ‖gradH x‖ ^ 2, d₁ * η x ^ 3] -
          Matrix.diagonal ![σ, α]) := by rw [smul_sub]; abel
    exact hsum ▸ ((hlow hpos).smul hγ).add (posSemidef_smul_diagonal_two_sub h4 h6)

private theorem mem_feasibleSetS_of_general_inner_polyhedral [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) {c₁ c₂ d₁ d₂ σ α γ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hlow : ∀ {s g : ℝ}, 0 ≤ s →
      (sgnReducedMatrix s g - Matrix.diagonal ![s + c₁ * s * g ^ 2, d₁ * s ^ 3]).PosSemidef)
    (hup : ∀ {s g : ℝ}, 0 ≤ s →
      (Matrix.diagonal ![s + c₂ * s * g ^ 2, d₂ * s ^ 3] - sgnReducedMatrix s g).PosSemidef)
    (hσ_low : essSup (fun x ↦ η x + c₂ * η x * ‖gradH x‖ ^ 2) μ ≤ σ)
    (hσ_up : σ ≤ γ * etaMin η μ) (hα_low : d₂ * etaMax η μ ^ 3 ≤ α)
    (hα_up : α ≤ γ * (d₁ * etaMin η μ ^ 3)) :
    (σ, α, γ) ∈ feasibleSetS η gradH μ := by
  have hα_pos : 0 < α := (mul_pos hd₂ (pow_pos (etaMax_pos hη hmin) 3)).trans_le hα_low
  have hden_pos : 0 < d₁ * etaMin η μ ^ 3 := mul_pos hd₁ (pow_pos hmin 3)
  have hγ_pos : 0 < γ := by nlinarith [hα_pos, hα_up]
  refine mem_feasibleSetS_of_general_diag hγ_pos.le ((ae_eta_pos hη hmin).mono fun _ hx ↦ hx.le)
    hlow hup ?_
  refine ((ae_eta_pos hη hmin).and ((etaMin_le_ae hη).and
      ((ae_pow_three_le_etaMax_pow_three hη hmin).and
        ((etaMin_pow_three_le_ae_pow_three hη hmin).and
          (ae_eta_add_mul_grad_sq_le_essSup hc₂.le hη hgrad hmin))))).mono ?_
  rintro x ⟨hpos, hmin_x, hpow_max, hpow_min, hgrad_x⟩
  have hσ_x_low : η x + c₂ * η x * ‖gradH x‖ ^ 2 ≤ σ := hgrad_x.trans hσ_low
  have hσ_x_up : σ ≤ γ * η x := hσ_up.trans (mul_le_mul_of_nonneg_left hmin_x hγ_pos.le)
  have hnonneg_c₁ : 0 ≤ c₁ * η x * ‖gradH x‖ ^ 2 :=
    mul_nonneg (mul_nonneg hc₁.le hpos.le) (sq_nonneg _)
  refine ⟨⟨?_, hσ_x_up⟩, ⟨hσ_x_low, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [mul_nonneg (mul_nonneg hc₂.le hpos.le) (sq_nonneg ‖gradH x‖)]
  · exact hσ_x_up.trans (mul_le_mul_of_nonneg_left (by linarith) hγ_pos.le)
  · exact (mul_le_mul_of_nonneg_left hpow_max hd₂.le).trans hα_low
  · exact hα_up.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_min hd₁.le) hγ_pos.le)

/-- Pointwise sufficient diagonal conditions ensuring membership in `feasibleSetS` via the
spectral bounds `lambdaMinus` and `lambdaPlus`. -/
theorem mem_feasibleSetS_of_ae_suffCondition {σ α γ : ℝ} (hγ : 0 ≤ γ)
    (hη_nonneg : ∀ᵐ x ∂μ, 0 ≤ η x)
    (hsuff : ∀ᵐ x ∂μ, (η x ≤ σ ∧ σ ≤ γ * η x) ∧
      (η x + lambdaPlus * η x * ‖gradH x‖ ^ 2 ≤ σ ∧
        σ ≤ γ * (η x + lambdaMinus * η x * ‖gradH x‖ ^ 2)) ∧
      (lambdaPlus * η x ^ 3 ≤ α ∧ α ≤ γ * lambdaMinus * η x ^ 3)) :
    (σ, α, γ) ∈ feasibleSetS η gradH μ :=
  mem_feasibleSetS_of_general_diag hγ hη_nonneg
    (fun h ↦ sgnReducedMatrix_loewner_lower h _) (fun h ↦ sgnReducedMatrix_loewner_upper h _)
    (hsuff.mono fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by linarith⟩)

/-- Inner polyhedral bound on `feasibleSetS`: any triple `(σ, α, γ)` satisfying the spectral
essential-extrema linear inequalities belongs to `feasibleSetS η gradH μ`. -/
theorem mem_feasibleSetS_of_inner_polyhedral [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) {σ α γ : ℝ}
    (hσ_low : essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ ≤ σ)
    (hσ_up : σ ≤ γ * etaMin η μ) (hα_low : lambdaPlus * etaMax η μ ^ 3 ≤ α)
    (hα_up : α ≤ γ * lambdaMinus * etaMin η μ ^ 3) :
    (σ, α, γ) ∈ feasibleSetS η gradH μ :=
  mem_feasibleSetS_of_general_inner_polyhedral hη hgrad hmin lambdaMinus_pos lambdaPlus_pos
    lambdaMinus_pos lambdaPlus_pos (fun h ↦ sgnReducedMatrix_loewner_lower h _)
    (fun h ↦ sgnReducedMatrix_loewner_upper h _) hσ_low hσ_up hα_low (by linarith)

/-- Combined outer and inner polyhedral approximation of `feasibleSetS η gradH μ`. -/
theorem polyhedral_bounds_feasibleSetS [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) (σ α γ : ℝ) :
    ((σ, α, γ) ∈ feasibleSetS η gradH μ →
      essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ ≤ σ ∧
        σ ≤ γ * etaMin η μ ∧
        (1 / 3) * etaMax η μ ^ 3 ≤ α ∧
        α ≤ γ * ((1 / 3) * etaMin η μ ^ 3)) ∧
    (essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ ≤ σ ∧
      σ ≤ γ * etaMin η μ ∧
      lambdaPlus * etaMax η μ ^ 3 ≤ α ∧
      α ≤ γ * lambdaMinus * etaMin η μ ^ 3 →
      (σ, α, γ) ∈ feasibleSetS η gradH μ) :=
  ⟨outer_polyhedral_of_mem_feasibleSetS hη hmin, fun ⟨h1, h2, h3, h4⟩ ↦
    mem_feasibleSetS_of_inner_polyhedral hη hgrad hmin h1 h2 h3 h4⟩

/-- For variable bathymetry `gradHMax gradH μ ≠ 0`, `(sigmaStar, alphaStar, kappaUb)` satisfies
the inner polyhedral constraints with equality on the lower bounds for `σ` and `α`. -/
theorem sigmaStar_inner_polyhedral (hmin : 0 < etaMin η μ) (hvar : gradHMax gradH μ ≠ 0) :
    essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ ≤ sigmaStar η gradH μ ∧
      sigmaStar η gradH μ ≤ kappaUb η gradH μ * etaMin η μ ∧
      lambdaPlus * etaMax η μ ^ 3 ≤ alphaStar η gradH μ ∧
      alphaStar η gradH μ ≤ kappaUb η gradH μ * lambdaMinus * etaMin η μ ^ 3 := by
  have hsig : sigmaStar η gradH μ =
      essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ := by simp [sigmaStar_def, hvar]
  have halp : alphaStar η gradH μ = lambdaPlus * etaMax η μ ^ 3 := by simp [alphaStar_def, hvar]
  have hkap : kappaUb η gradH μ = max (sigmaStar η gradH μ / etaMin η μ)
      ((lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3) := by simp [kappaUb_def, hvar]
  refine ⟨hsig.symm.le, hkap ▸ (div_le_iff₀ hmin).mp (le_max_left _ _), halp.symm.le, ?_⟩
  rw [halp, hkap, mul_assoc, ← div_le_iff₀ (mul_pos lambdaMinus_pos (pow_pos hmin 3)),
    div_pow, ← mul_div_mul_comm]
  exact le_max_right _ _

/-- For variable bathymetry `gradHMax gradH μ ≠ 0`, `kappaUb η gradH μ` minimizes `γ` over all
triples `(σ, α, γ)` in the inner polyhedral region. -/
theorem kappaUb_le_of_inner_polyhedral (hmin : 0 < etaMin η μ) (hvar : gradHMax gradH μ ≠ 0)
    {σ α γ : ℝ} (hσ_low : essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ ≤ σ)
    (hσ_up : σ ≤ γ * etaMin η μ) (hα_low : lambdaPlus * etaMax η μ ^ 3 ≤ α)
    (hα_up : α ≤ γ * lambdaMinus * etaMin η μ ^ 3) :
    kappaUb η gradH μ ≤ γ := by
  have hsig : sigmaStar η gradH μ =
      essSup (fun x ↦ η x + lambdaPlus * η x * ‖gradH x‖ ^ 2) μ := by simp [sigmaStar_def, hvar]
  rw [show kappaUb η gradH μ = max (sigmaStar η gradH μ / etaMin η μ)
    ((lambdaPlus / lambdaMinus) * (etaMax η μ / etaMin η μ) ^ 3) by simp [kappaUb_def, hvar]]
  refine max_le ((div_le_iff₀ hmin).mpr ((hsig.trans_le hσ_low).trans hσ_up)) ?_
  rw [div_pow, ← mul_div_mul_comm]
  exact (div_le_iff₀ (mul_pos lambdaMinus_pos (pow_pos hmin 3))).mpr (hα_low.trans (by linarith))

/-! ## Exact Optimality for Flat Bathymetry -/

/-- Almost-everywhere diagonal characterization of `feasibleSetS` when `gradHMax gradH μ = 0`. -/
theorem mem_feasibleSetS_iff_ae_flat [NeZero μ] (hgrad : MemLp gradH ∞ μ)
    (hflat : gradHMax gradH μ = 0) {σ α γ : ℝ} :
    (σ, α, γ) ∈ feasibleSetS η gradH μ ↔
      ∀ᵐ x ∂μ, η x ≤ σ ∧ σ ≤ γ * η x ∧
        (1 / 3) * η x ^ 3 ≤ α ∧ α ≤ γ * ((1 / 3) * η x ^ 3) := by
  refine ⟨fun hp ↦ (ae_diag_bounds_of_mem_feasibleSetS hp).mono
    fun _ ⟨⟨h1, h2⟩, _, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩, fun hae ↦ ?_⟩
  rw [mem_feasibleSetS_iff]
  refine (((gradHMax_eq_zero_iff hgrad).mp hflat).and hae).mono fun x ⟨hxg, h1, h2, h3, h4⟩ ↦ ?_
  simp only [Pi.zero_apply] at hxg
  rw [hxg, sgnBlockMatrix_zero_right, sub_precondBlockMatrix, posSemidef_precondBlockMatrix_iff,
    smul_precondBlockMatrix, sub_precondBlockMatrix, posSemidef_precondBlockMatrix_iff]
  exact ⟨⟨sub_nonneg.mpr h1, sub_nonneg.mpr h3⟩, ⟨sub_nonneg.mpr h2, sub_nonneg.mpr h4⟩⟩

/-- Polyhedral characterization of `feasibleSetS` in terms of `etaMax` and `etaMin` for flat
bathymetry `gradHMax gradH μ = 0`. -/
theorem mem_feasibleSetS_iff_of_flat [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) (hflat : gradHMax gradH μ = 0) {σ α γ : ℝ} :
    (σ, α, γ) ∈ feasibleSetS η gradH μ ↔
      etaMax η μ ≤ σ ∧ σ ≤ γ * etaMin η μ ∧
        (1 / 3) * etaMax η μ ^ 3 ≤ α ∧ α ≤ γ * ((1 / 3) * etaMin η μ ^ 3) := by
  constructor
  · intro hp
    obtain ⟨_, h2, h3, h4⟩ := outer_polyhedral_of_mem_feasibleSetS hη hmin hp
    exact ⟨etaMax_le_of_ae_le hη ((ae_diag_bounds_of_mem_feasibleSetS hp).mono fun _ h ↦ h.1.1),
      h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hα_pos : 0 < α := (mul_pos (by positivity) (pow_pos (etaMax_pos hη hmin) 3)).trans_le h3
    have hden_pos : 0 < (1 / 3 : ℝ) * etaMin η μ ^ 3 := mul_pos (by positivity) (pow_pos hmin 3)
    have hγ_pos : 0 < γ := by nlinarith [hα_pos, h4]
    rw [mem_feasibleSetS_iff_ae_flat hgrad hflat]
    refine ((ae_le_etaMax hη).and ((etaMin_le_ae hη).and
        ((ae_pow_three_le_etaMax_pow_three hη hmin).and
          (etaMin_pow_three_le_ae_pow_three hη hmin)))).mono ?_
    rintro x ⟨hmax_x, hmin_x, hpow_max, hpow_min⟩
    exact ⟨hmax_x.trans h1, h2.trans (mul_le_mul_of_nonneg_left hmin_x hγ_pos.le),
      by linarith, h4.trans (mul_le_mul_of_nonneg_left (by linarith) hγ_pos.le)⟩

/-- Cubic depth-ratio lower bound `(etaMax / etaMin)³ ≤ γ` for every feasible triple in
`feasibleSetS`. -/
theorem ratio_cubed_le_of_mem_feasibleSetS [NeZero μ] (hη : MemLp η ∞ μ) (hmin : 0 < etaMin η μ)
    {σ α γ : ℝ} (hp : (σ, α, γ) ∈ feasibleSetS η gradH μ) :
    (etaMax η μ / etaMin η μ) ^ 3 ≤ γ := by
  obtain ⟨-, -, h3, h4⟩ := outer_polyhedral_of_mem_feasibleSetS hη hmin hp
  have hden_pos : 0 < (1 / 3 : ℝ) * etaMin η μ ^ 3 := mul_pos (by positivity) (pow_pos hmin 3)
  have hfrac : (etaMax η μ / etaMin η μ) ^ 3 =
      ((1 / 3 : ℝ) * etaMax η μ ^ 3) / ((1 / 3 : ℝ) * etaMin η μ ^ 3) := by
    rw [div_pow]; field_simp
  exact hfrac ▸ (div_le_iff₀ hden_pos).mpr (h3.trans (by linarith))

/-- For flat bathymetry `gradHMax gradH μ = 0`, the optimal factor `gammaStarP` equals
`kappaUb`. -/
theorem gammaStarP_eq_kappaUb_of_flat [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) (hflat : gradHMax gradH μ = 0) :
    gammaStarP η gradH μ = kappaUb η gradH μ := by
  refine le_antisymm
    (gammaStarP_le_of_mem_feasibleSetS hη hmin (mem_feasibleSetS_sigmaStar hη hgrad hmin)) ?_
  rw [show kappaUb η gradH μ = (etaMax η μ / etaMin η μ) ^ 3 by simp [kappaUb_def, hflat],
    gammaStarP_def]
  refine le_csInf ((feasibleSetS_nonempty hη hgrad hmin).image _) ?_
  rintro _ ⟨⟨σ, α, γ⟩, hp, rfl⟩
  exact ratio_cubed_le_of_mem_feasibleSetS hη hmin hp

/-- For flat bathymetry `gradHMax gradH μ = 0`, `gammaStarP` equals `(etaMax / etaMin)³`. -/
theorem gammaStarP_eq_ratio_cubed_of_flat [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) (hflat : gradHMax gradH μ = 0) :
    gammaStarP η gradH μ = (etaMax η μ / etaMin η μ) ^ 3 := by
  rw [gammaStarP_eq_kappaUb_of_flat hη hgrad hmin hflat]; simp [kappaUb_def, hflat]

/-- For flat bathymetry `gradHMax gradH μ = 0`, `gammaStarP` equals the maximum of the linear and
cubic depth ratios. -/
theorem gammaStarP_eq_max_ratio_of_flat [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) (hflat : gradHMax gradH μ = 0) :
    gammaStarP η gradH μ = max (etaMax η μ / etaMin η μ) ((etaMax η μ / etaMin η μ) ^ 3) := by
  rw [gammaStarP_eq_ratio_cubed_of_flat hη hgrad hmin hflat]
  have hr : 1 ≤ etaMax η μ / etaMin η μ := (one_le_div hmin).mpr (etaMin_le_etaMax hη)
  exact (max_eq_right (by nlinarith [sq_nonneg (etaMax η μ / etaMin η μ - 1)])).symm

/-- Characterization of all optimal preconditioner pairs `(σ, α)` achieving `γ = kappaUb` for
flat bathymetry: `α = alphaStar` is unique, while `σ` ranges over `[etaMax, kappaUb * etaMin]`. -/
theorem mem_feasibleSetS_kappaUb_iff_of_flat [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) (hflat : gradHMax gradH μ = 0)
    {σ α : ℝ} :
    (σ, α, kappaUb η gradH μ) ∈ feasibleSetS η gradH μ ↔
      α = alphaStar η gradH μ ∧
        σ ∈ Set.Icc (etaMax η μ) (kappaUb η gradH μ * etaMin η μ) := by
  rw [mem_feasibleSetS_iff_of_flat hη hgrad hmin hflat]
  have halp : alphaStar η gradH μ = (1 / 3) * etaMax η μ ^ 3 := by simp [alphaStar_def, hflat]
  have hkap : kappaUb η gradH μ = (etaMax η μ / etaMin η μ) ^ 3 := by simp [kappaUb_def, hflat]
  have hprod : kappaUb η gradH μ * ((1 / 3) * etaMin η μ ^ 3) = (1 / 3) * etaMax η μ ^ 3 := by
    rw [hkap, div_pow]; have hne : etaMin η μ ^ 3 ≠ 0 := pow_ne_zero 3 hmin.ne'; field_simp
  rw [halp, hprod, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨le_antisymm h4 h3, h1, h2⟩,
    fun ⟨hα, h1, h2⟩ ↦ ⟨h1, h2, hα.ge, hα.le⟩⟩

/-! ## Constant-Factor Quasi-Optimality of `kappaUb` -/

/-- Outer polyhedral condition-number lower bound `Γ` combining the unweighted quadratic
bathymetry-gradient supremum and cubic depth ratio. -/
noncomputable def outerGammaBound (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ :=
  max (essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ / etaMin η μ)
    ((etaMax η μ / etaMin η μ) ^ 3)
/-- Unfolding equation for `outerGammaBound`. -/
theorem outerGammaBound_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) :
    outerGammaBound η gradH μ =
      max (essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ / etaMin η μ)
        ((etaMax η μ / etaMin η μ) ^ 3) := by rfl

/-- Every feasible condition-number factor `γ` in `feasibleSetS` is bounded below by
`outerGammaBound`. -/
theorem outerGammaBound_le_of_mem_feasibleSetS [NeZero μ] (hη : MemLp η ∞ μ)
    (hmin : 0 < etaMin η μ) {σ α γ : ℝ} (hp : (σ, α, γ) ∈ feasibleSetS η gradH μ) :
    outerGammaBound η gradH μ ≤ γ := by
  rw [outerGammaBound_def]
  obtain ⟨h1, h2, -, -⟩ := outer_polyhedral_of_mem_feasibleSetS hη hmin hp
  exact max_le ((div_le_iff₀ hmin).mpr (h1.trans h2))
    (ratio_cubed_le_of_mem_feasibleSetS hη hmin hp)

/-- The optimal condition-number factor `gammaStarP` is bounded below by `outerGammaBound`. -/
theorem outerGammaBound_le_gammaStarP [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : outerGammaBound η gradH μ ≤ gammaStarP η gradH μ := by
  rw [gammaStarP_def]
  refine le_csInf ((feasibleSetS_nonempty hη hgrad hmin).image _) ?_
  rintro _ ⟨⟨σ, α, γ⟩, hp, rfl⟩
  exact outerGammaBound_le_of_mem_feasibleSetS hη hmin hp

private theorem etaMax_le_essSup_eta_add_grad_sq [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    etaMax η μ ≤ essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ := by
  have hae := ae_eta_add_mul_grad_sq_le_essSup zero_le_one hη hgrad hmin
  refine etaMax_le_of_ae_le hη (((ae_eta_pos hη hmin).and hae).mono fun x ⟨hpos, hx⟩ ↦ ?_)
  have hx' : η x + η x * ‖gradH x‖ ^ 2 ≤ essSup (fun y ↦ η y + η y * ‖gradH y‖ ^ 2) μ := by
    simpa only [one_mul] using hx
  linarith [mul_nonneg hpos.le (sq_nonneg ‖gradH x‖)]

private theorem essSup_eta_add_mul_grad_sq_le_mul [NeZero μ] {c : ℝ} (hc : 1 ≤ c)
    (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    essSup (fun x ↦ η x + c * η x * ‖gradH x‖ ^ 2) μ ≤
      c * essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ := by
  have hc_nonneg : 0 ≤ c := zero_le_one.trans hc
  refine essSup_eta_add_mul_grad_sq_le_of_ae_le hc_nonneg hη hmin ?_
  refine ((ae_eta_pos hη hmin).and
    (ae_eta_add_mul_grad_sq_le_essSup zero_le_one hη hgrad hmin)).mono fun x ⟨hpos, hx⟩ ↦ ?_
  have hx' : η x + η x * ‖gradH x‖ ^ 2 ≤ essSup (fun y ↦ η y + η y * ‖gradH y‖ ^ 2) μ := by
    simpa only [one_mul] using hx
  exact (show η x + c * η x * ‖gradH x‖ ^ 2 ≤ c * (η x + η x * ‖gradH x‖ ^ 2) by
    nlinarith [hpos.le]).trans (mul_le_mul_of_nonneg_left hx' hc_nonneg)

/-- Upper bound on `sigmaStar` in terms of `lambdaPlus` times the unweighted quadratic
bathymetry-gradient essential supremum. -/
theorem sigmaStar_le_lambdaPlus_mul_essSup [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) :
    sigmaStar η gradH μ ≤
      lambdaPlus * essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ := by
  have hS₁_pos : 0 < essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ :=
    (etaMax_pos hη hmin).trans_le (etaMax_le_essSup_eta_add_grad_sq hη hgrad hmin)
  rw [sigmaStar_def]; split_ifs
  · exact (etaMax_le_essSup_eta_add_grad_sq hη hgrad hmin).trans
      (le_mul_of_one_le_left hS₁_pos.le one_lt_lambdaPlus.le)
  · exact essSup_eta_add_mul_grad_sq_le_mul one_lt_lambdaPlus.le hη hgrad hmin

/-- The analytical bound `kappaUb` is at most `(lambdaPlus / lambdaMinus)` times
`outerGammaBound`. -/
theorem kappaUb_le_mul_outerGammaBound [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    kappaUb η gradH μ ≤ (lambdaPlus / lambdaMinus) * outerGammaBound η gradH μ := by
  have hratio_ge : 1 ≤ lambdaPlus / lambdaMinus := one_lt_lambdaPlus_div_lambdaMinus.le
  have hratio_nonneg : 0 ≤ lambdaPlus / lambdaMinus := zero_le_one.trans hratio_ge
  rw [kappaUb_def, outerGammaBound_def]; split_ifs
  · have hcube_nonneg : 0 ≤ (etaMax η μ / etaMin η μ) ^ 3 :=
      pow_nonneg (div_nonneg (etaMax_pos hη hmin).le hmin.le) 3
    exact (le_mul_of_one_le_left hcube_nonneg hratio_ge).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hratio_nonneg)
  · refine max_le ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hratio_nonneg)
    set S₁ := essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ
    have hS₁_nonneg : 0 ≤ S₁ :=
      (etaMax_pos hη hmin).le.trans (etaMax_le_essSup_eta_add_grad_sq hη hgrad hmin)
    have hsig_div : sigmaStar η gradH μ ≤ (lambdaPlus / lambdaMinus) * S₁ := by
      rw [mul_comm, ← mul_div_assoc, mul_comm]
      exact (sigmaStar_le_lambdaPlus_mul_essSup hη hgrad hmin).trans
        (le_div_self (mul_nonneg lambdaPlus_pos.le hS₁_nonneg) lambdaMinus_pos
          lambdaMinus_lt_one.le)
    exact (div_le_div_of_nonneg_right hsig_div hmin.le).trans
      ((mul_div_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hratio_nonneg))

/-- Feasibility lower bound `gammaStarP η gradH μ ≤ kappaUb η gradH μ`. -/
theorem gammaStarP_le_kappaUb [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : gammaStarP η gradH μ ≤ kappaUb η gradH μ :=
  gammaStarP_le_of_mem_feasibleSetS hη hmin (mem_feasibleSetS_sigmaStar hη hgrad hmin)

/-- Global constant-factor quasi-optimality of the analytical condition-number bound `kappaUb`
relative to the optimal constant-coefficient preconditioner bound `gammaStarP`. -/
theorem quasiOptimality_kappaUb [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    gammaStarP η gradH μ ≤ kappaUb η gradH μ ∧
      kappaUb η gradH μ ≤
        ((4 + Real.sqrt 13) / (4 - Real.sqrt 13)) * gammaStarP η gradH μ := by
  refine ⟨gammaStarP_le_kappaUb hη hgrad hmin, ?_⟩
  have hratio_nonneg : 0 ≤ lambdaPlus / lambdaMinus :=
    zero_le_one.trans one_lt_lambdaPlus_div_lambdaMinus.le
  calc kappaUb η gradH μ
      ≤ (lambdaPlus / lambdaMinus) * outerGammaBound η gradH μ :=
        kappaUb_le_mul_outerGammaBound hη hgrad hmin
    _ ≤ (lambdaPlus / lambdaMinus) * gammaStarP η gradH μ :=
        mul_le_mul_of_nonneg_left (outerGammaBound_le_gammaStarP hη hgrad hmin) hratio_nonneg
    _ = ((4 + Real.sqrt 13) / (4 - Real.sqrt 13)) * gammaStarP η gradH μ := by
        rw [lambdaPlus_div_lambdaMinus]

end FeasibleSetProperties

section AltScaling

/-! ## Alternative Diagonal Congruence Scaling -/

/-- Lower scaling factor `1 / (2 * (2 + √3))` bounding `numberMatrix` from below relative to
`diag(1, 1/3)`. -/
noncomputable def altLowerFactor : ℝ := 1 / (2 * (2 + Real.sqrt 3))
/-- Unfolding equation for `altLowerFactor`. -/
theorem altLowerFactor_def : altLowerFactor = 1 / (2 * (2 + Real.sqrt 3)) := by rfl

/-- Upper scaling factor `(1 / 2) * (2 + √3)` bounding `numberMatrix` from above relative to
`diag(1, 1/3)`. -/
noncomputable def altUpperFactor : ℝ := (1 / 2) * (2 + Real.sqrt 3)
/-- Unfolding equation for `altUpperFactor`. -/
theorem altUpperFactor_def : altUpperFactor = (1 / 2) * (2 + Real.sqrt 3) := by rfl

/-- Strict positivity of `altLowerFactor`. -/
theorem altLowerFactor_pos : 0 < altLowerFactor := by rw [altLowerFactor_def]; positivity

/-- The lower scaling factor `altLowerFactor` is strictly less than `1`. -/
theorem altLowerFactor_lt_one : altLowerFactor < 1 := by
  rw [altLowerFactor_def]
  exact div_lt_one (by positivity) |>.mpr (by linarith [Real.sqrt_nonneg 3])

/-- The upper scaling factor `altUpperFactor` is strictly greater than `1`. -/
theorem one_lt_altUpperFactor : 1 < altUpperFactor := by
  rw [altUpperFactor_def]
  have hsqrt : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  linarith

/-- Strict positivity of `altUpperFactor`. -/
theorem altUpperFactor_pos : 0 < altUpperFactor := zero_lt_one.trans one_lt_altUpperFactor

/-- Exact radical identity `altUpperFactor / altLowerFactor = (2 + √3)²`. -/
theorem altUpperFactor_div_altLowerFactor :
    altUpperFactor / altLowerFactor = (2 + Real.sqrt 3) ^ 2 := by
  rw [altUpperFactor_def, altLowerFactor_def]
  have hne : 2 + Real.sqrt 3 ≠ 0 := by positivity
  field_simp

private theorem altLowerFactor_char_eq :
    (1 - altLowerFactor) * ((1 / 3) * (1 - altLowerFactor)) = (1 / 2 : ℝ) ^ 2 := by
  have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by positivity)]
  have hsub : altLowerFactor = (2 - Real.sqrt 3) / 2 := by
    rw [altLowerFactor_def, div_eq_div_iff (show 2 * (2 + Real.sqrt 3) ≠ 0 by positivity)
      two_ne_zero]
    linear_combination -2 * hprod
  rw [hsub]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by positivity)]

private theorem altUpperFactor_char_eq :
    (altUpperFactor - 1) * ((1 / 3) * altUpperFactor - 1 / 3) = (1 / 2 : ℝ) ^ 2 := by
  rw [altUpperFactor_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by positivity)]

private theorem posSemidef_two_of_det_zero {a b c : ℝ} (ha : 0 < a) (hdet : a * c = b ^ 2) :
    (Matrix.of ![![a, b], ![b, c]]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x ↦ ?_
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, star_trivial, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have hsq : a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1)) =
      (a * x 0 + b * x 1) ^ 2 := by linear_combination x 1 ^ 2 * hdet
  by_contra hlt
  linarith [mul_neg_of_pos_of_neg ha (lt_of_not_ge hlt), sq_nonneg (a * x 0 + b * x 1)]

/-- Alternative lower Loewner bound `altLowerFactor • diag(1, 1/3) ≤ numberMatrix`. -/
theorem numberMatrix_alt_loewner_lower :
    (numberMatrix - altLowerFactor • Matrix.diagonal ![1, 1 / 3]).PosSemidef := by
  convert posSemidef_two_of_det_zero (sub_pos.mpr altLowerFactor_lt_one) altLowerFactor_char_eq
    using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Alternative upper Loewner bound `numberMatrix ≤ altUpperFactor • diag(1, 1/3)`. -/
theorem numberMatrix_alt_loewner_upper :
    (altUpperFactor • Matrix.diagonal ![1, 1 / 3] - numberMatrix).PosSemidef := by
  have hdet : (altUpperFactor - 1) * ((1 / 3) * altUpperFactor - 1 / 3) = (-(1 / 2 : ℝ)) ^ 2 := by
    linear_combination altUpperFactor_char_eq
  convert posSemidef_two_of_det_zero (sub_pos.mpr one_lt_altUpperFactor) hdet using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Pointwise lower diagonal Loewner bound on `sgnReducedMatrix` induced by `altLowerFactor`. -/
theorem sgnReducedMatrix_alt_loewner_lower {ηVal : ℝ} (hη : 0 ≤ ηVal) (gradNorm : ℝ) :
    (sgnReducedMatrix ηVal gradNorm -
      Matrix.diagonal ![ηVal + altLowerFactor * ηVal * gradNorm ^ 2,
        altLowerFactor * (1 / 3) * ηVal ^ 3]).PosSemidef := by
  convert (numberMatrix_alt_loewner_lower.conjTranspose_mul_mul_same
    (Matrix.diagonal ![gradNorm, ηVal])).smul hη using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Pointwise upper diagonal Loewner bound on `sgnReducedMatrix` induced by `altUpperFactor`. -/
theorem sgnReducedMatrix_alt_loewner_upper {ηVal : ℝ} (hη : 0 ≤ ηVal) (gradNorm : ℝ) :
    (Matrix.diagonal ![ηVal + altUpperFactor * ηVal * gradNorm ^ 2,
        altUpperFactor * (1 / 3) * ηVal ^ 3] -
      sgnReducedMatrix ηVal gradNorm).PosSemidef := by
  convert (numberMatrix_alt_loewner_upper.conjTranspose_mul_mul_same
    (Matrix.diagonal ![gradNorm, ηVal])).smul hη using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Strict improvement `(2 + √3)² < (4 + √13) / (4 - √13)` of the alternative quasi-optimality
factor over the spectral eigenvalue ratio. -/
theorem alt_ratio_lt_spectral_ratio :
    (2 + Real.sqrt 3) ^ 2 < (4 + Real.sqrt 13) / (4 - Real.sqrt 13) := by
  have h3 : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have h13 : 7 / 2 < Real.sqrt 13 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have h13_lt4 : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hden : (4 - Real.sqrt 13) * (4 + Real.sqrt 13) = 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by positivity)]
  have hfrac : (4 + Real.sqrt 13) / (4 - Real.sqrt 13) = (4 + Real.sqrt 13) ^ 2 / 3 := by
    rw [div_eq_div_iff (show 4 - Real.sqrt 13 ≠ 0 by linarith) (by norm_num : (3 : ℝ) ≠ 0)]
    linear_combination -(4 + Real.sqrt 13) * hden
  rw [hfrac]; nlinarith [Real.sqrt_nonneg 3, h3, h13]

variable {X : Type*} [MeasurableSpace X] {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
  {μ : Measure X}

/-- Inner polyhedral sufficient condition on `feasibleSetS` associated with the alternative
scaling constants `altLowerFactor` and `altUpperFactor`. -/
theorem mem_feasibleSetS_of_alt_inner_polyhedral [NeZero μ] (hη : MemLp η ∞ μ)
    (hgrad : MemLp gradH ∞ μ) (hmin : 0 < etaMin η μ) {σ α γ : ℝ}
    (hσ_low : essSup (fun x ↦ η x + altUpperFactor * η x * ‖gradH x‖ ^ 2) μ ≤ σ)
    (hσ_up : σ ≤ γ * etaMin η μ) (hα_low : altUpperFactor * (1 / 3) * etaMax η μ ^ 3 ≤ α)
    (hα_up : α ≤ γ * altLowerFactor * (1 / 3) * etaMin η μ ^ 3) :
    (σ, α, γ) ∈ feasibleSetS η gradH μ :=
  mem_feasibleSetS_of_general_inner_polyhedral hη hgrad hmin altLowerFactor_pos altUpperFactor_pos
    (mul_pos altLowerFactor_pos (by positivity)) (mul_pos altUpperFactor_pos (by positivity))
    (fun h ↦ sgnReducedMatrix_alt_loewner_lower h _)
    (fun h ↦ sgnReducedMatrix_alt_loewner_upper h _) hσ_low hσ_up hα_low (by linarith)

/-- Alternative preconditioner mass coefficient induced by `altUpperFactor`. -/
noncomputable def sigmaAlt (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ :=
  essSup (fun x ↦ η x + altUpperFactor * η x * ‖gradH x‖ ^ 2) μ
/-- Unfolding equation for `sigmaAlt`. -/
theorem sigmaAlt_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    sigmaAlt η gradH μ = essSup (fun x ↦ η x + altUpperFactor * η x * ‖gradH x‖ ^ 2) μ := by rfl

/-- Alternative preconditioner div-grad coefficient induced by `altUpperFactor`. -/
noncomputable def alphaAlt (η : X → ℝ) (μ : Measure X) : ℝ :=
  altUpperFactor * (1 / 3) * etaMax η μ ^ 3
/-- Unfolding equation for `alphaAlt`. -/
theorem alphaAlt_def (η : X → ℝ) (μ : Measure X) :
    alphaAlt η μ = altUpperFactor * (1 / 3) * etaMax η μ ^ 3 := by rfl

/-- Alternative analytical condition-number upper bound induced by `altLowerFactor` and
`altUpperFactor`. -/
noncomputable def gammaAlt (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (μ : Measure X) : ℝ :=
  max (sigmaAlt η gradH μ / etaMin η μ) ((2 + Real.sqrt 3) ^ 2 * (etaMax η μ / etaMin η μ) ^ 3)
/-- Unfolding equation for `gammaAlt`. -/
theorem gammaAlt_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (μ : Measure X) :
    gammaAlt η gradH μ =
      max (sigmaAlt η gradH μ / etaMin η μ)
        ((2 + Real.sqrt 3) ^ 2 * (etaMax η μ / etaMin η μ) ^ 3) := by rfl

/-- Feasibility of the alternative preconditioner triple `(sigmaAlt, alphaAlt, gammaAlt)` in
`feasibleSetS`. -/
theorem mem_feasibleSetS_sigmaAlt [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    (sigmaAlt η gradH μ, alphaAlt η μ, gammaAlt η gradH μ) ∈ feasibleSetS η gradH μ := by
  refine mem_feasibleSetS_of_alt_inner_polyhedral hη hgrad hmin (by rw [sigmaAlt_def]) ?_
    (by rw [alphaAlt_def]) ?_
  · rw [gammaAlt_def]; exact (div_le_iff₀ hmin).mp (le_max_left _ _)
  · rw [alphaAlt_def, gammaAlt_def]
    have hden_pos : 0 < altLowerFactor * (1 / 3) * etaMin η μ ^ 3 :=
      mul_pos (mul_pos altLowerFactor_pos (by positivity)) (pow_pos hmin 3)
    have hfrac : (altUpperFactor * (1 / 3) * etaMax η μ ^ 3) /
        (altLowerFactor * (1 / 3) * etaMin η μ ^ 3) =
        (2 + Real.sqrt 3) ^ 2 * (etaMax η μ / etaMin η μ) ^ 3 := by
      rw [← altUpperFactor_div_altLowerFactor, div_pow]
      have h1 : altLowerFactor ≠ 0 := altLowerFactor_pos.ne'
      have h2 : etaMin η μ ^ 3 ≠ 0 := pow_ne_zero 3 hmin.ne'
      field_simp
    have hle := (div_le_iff₀ hden_pos).mp
      (hfrac.trans_le (le_max_right (sigmaAlt η gradH μ / etaMin η μ) _))
    linarith

/-- Feasibility lower bound `gammaStarP η gradH μ ≤ gammaAlt η gradH μ`. -/
theorem gammaStarP_le_gammaAlt [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) : gammaStarP η gradH μ ≤ gammaAlt η gradH μ :=
  gammaStarP_le_of_mem_feasibleSetS hη hmin (mem_feasibleSetS_sigmaAlt hη hgrad hmin)

/-- The alternative condition-number bound `gammaAlt` is at most `(2 + √3)²` times
`outerGammaBound`. -/
theorem gammaAlt_le_mul_outerGammaBound [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    gammaAlt η gradH μ ≤ (2 + Real.sqrt 3) ^ 2 * outerGammaBound η gradH μ := by
  have hfac_nonneg : 0 ≤ (2 + Real.sqrt 3) ^ 2 := sq_nonneg _
  rw [gammaAlt_def, outerGammaBound_def]
  refine max_le ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hfac_nonneg)
  set S₁ := essSup (fun x ↦ η x + η x * ‖gradH x‖ ^ 2) μ
  have hS₁_nonneg : 0 ≤ S₁ :=
    (etaMax_pos hη hmin).le.trans (etaMax_le_essSup_eta_add_grad_sq hη hgrad hmin)
  have hsig : sigmaAlt η gradH μ ≤ altUpperFactor * S₁ := by
    rw [sigmaAlt_def]
    exact essSup_eta_add_mul_grad_sq_le_mul one_lt_altUpperFactor.le hη hgrad hmin
  have halt_le_sq : altUpperFactor ≤ (2 + Real.sqrt 3) ^ 2 := by
    rw [altUpperFactor_def]; nlinarith [Real.sqrt_nonneg 3]
  have hsig_sq : sigmaAlt η gradH μ ≤ (2 + Real.sqrt 3) ^ 2 * S₁ :=
    hsig.trans (mul_le_mul_of_nonneg_right halt_le_sq hS₁_nonneg)
  calc sigmaAlt η gradH μ / etaMin η μ
      ≤ ((2 + Real.sqrt 3) ^ 2 * S₁) / etaMin η μ := div_le_div_of_nonneg_right hsig_sq hmin.le
    _ = (2 + Real.sqrt 3) ^ 2 * (S₁ / etaMin η μ) := mul_div_assoc _ _ _
    _ ≤ (2 + Real.sqrt 3) ^ 2 * max (S₁ / etaMin η μ) ((etaMax η μ / etaMin η μ) ^ 3) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hfac_nonneg

/-- Improved constant-factor quasi-optimality `gammaAlt ≤ (2 + √3)² * gammaStarP` for the
alternative preconditioner scaling. -/
theorem gammaAlt_le_mul_gammaStarP [NeZero μ] (hη : MemLp η ∞ μ) (hgrad : MemLp gradH ∞ μ)
    (hmin : 0 < etaMin η μ) :
    gammaAlt η gradH μ ≤ (2 + Real.sqrt 3) ^ 2 * gammaStarP η gradH μ :=
  (gammaAlt_le_mul_outerGammaBound hη hgrad hmin).trans
    (mul_le_mul_of_nonneg_left (outerGammaBound_le_gammaStarP hη hgrad hmin) (sq_nonneg _))

end AltScaling

end Papers.arxiv_2506_16045

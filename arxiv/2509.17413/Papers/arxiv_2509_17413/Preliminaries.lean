module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Distributionally Robust
   Safety Verification of Neural Networks via Worst-Case CVaR", arXiv:2509.17413 (v1),
   https://arxiv.org/abs/2509.17413. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17413.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Worst-Case CVaR, Moment Ambiguity SDP, and QC Helpers

Section II and Section III.A results from Masako Kishida, *"Distributionally Robust Safety
Verification of Neural Networks via Worst-Case CVaR"*, `arXiv:2509.17413v1`:
`augmentedMomentMatrix_eq`, `wcCvar_monotone`, `wcCvar_mono_of_ae_le_of_lt_one`,
`wcCvar_quadForm_le_sdp`, `wcCvar_quadForm_eq_sdp`, `measureReal_pos_le_of_wcCvar_nonpos`,
`measureReal_augQuadForm_pos_le_of_satisfiesRiskAwareQC`, `augQuadForm_eq_quadForm`,
`fromBlocks_mulVec_augVec`, `dotProduct_transpose_mul_mul_mulVec`,
`satisfiesRiskAwareQC_of_sdp`, `satisfiesRiskAwareQC_iff_sdp`, `reindexActQC`,
`satisfiesActivationQC_reindex`, `measurable_outputQuadForm`, and
`satisfiesOutputRiskAwareQC_of_pointwise_le_augQuadForm_of_lt_one`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2509_17413

/-! ### Section II: Augmented Moment Matrix, WC-CVaR Monotonicity, and Quadratic SDP -/

/-- Block formula for the augmented second-order moment matrix `Ω(μ, Cov)` (`\eqref{eq:omega}`). -/
theorem augmentedMomentMatrix_eq {ι : Type*} (μ : EuclideanSpace ℝ ι) (Cov : Matrix ι ι ℝ) :
    augmentedMomentMatrix μ Cov =
      Matrix.fromBlocks (Cov + Matrix.vecMulVec μ.ofLp μ.ofLp)
        (Matrix.replicateCol Unit μ.ofLp) (Matrix.replicateRow Unit μ.ofLp) 1 :=
  ProbabilityTheory.augmentedMomentMatrix_def μ Cov

/-- Monotonicity of `WC-CVaR` under almost-everywhere loss domination (`Proposition II.1`). -/
theorem wcCvar_monotone {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (Measure Ω)}
    (hℱ : ℱ.Nonempty) (hprob : ∀ P ∈ ℱ, IsProbabilityMeasure P) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) {L₁ L₂ : Ω → ℝ} (hle : ∀ P ∈ ℱ, L₁ ≤ᵐ[P] L₂)
    (hL₁ : ∀ P ∈ ℱ, Integrable L₁ P) (hL₂ : ∀ P ∈ ℱ, Integrable L₂ P)
    (hbdd₂ : ∀ β : ℝ, BddAbove ((fun P : Measure Ω ↦ ∫ ω, max (L₂ ω - β) 0 ∂P) '' ℱ)) :
    wcCvar ℱ ε L₁ ≤ wcCvar ℱ ε L₂ :=
  ProbabilityTheory.wcCvar_mono_of_ae_le hℱ hprob hε₀ hε₁ hle hL₁ hL₂ hbdd₂

/-- Strengthened monotonicity of `WC-CVaR` for `ε ∈ (0, 1)` when `L₁ ≤ᵐ[P] L₂` across `ℱ`,
requiring only `AEStronglyMeasurable L₁ P` (without integrability of `L₁` from below). -/
theorem wcCvar_mono_of_ae_le_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (Measure Ω)}
    (hℱ : ℱ.Nonempty) (hprob : ∀ P ∈ ℱ, IsProbabilityMeasure P) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) {L₁ L₂ : Ω → ℝ} (hL₁_meas : ∀ P ∈ ℱ, AEStronglyMeasurable L₁ P)
    (hle : ∀ P ∈ ℱ, L₁ ≤ᵐ[P] L₂) (hL₂ : ∀ P ∈ ℱ, Integrable L₂ P)
    (hbdd₂ : ∀ β : ℝ, BddAbove ((fun P : Measure Ω ↦ ∫ ω, max (L₂ ω - β) 0 ∂P) '' ℱ)) :
    wcCvar ℱ ε L₁ ≤ wcCvar ℱ ε L₂ := by
  have hint₁ (P : Measure Ω) (hP : P ∈ ℱ) (β : ℝ) : Integrable (fun ω ↦ max (L₁ ω - β) 0) P := by
    have := hprob P hP
    refine ((hL₂ P hP).sub (integrable_const β)).sup (integrable_const 0) |>.mono'
      (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
        (hL₁_meas P hP)) ?_
    filter_upwards [hle P hP] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max_right 0 (sub_le_sub_right hω β)
  have hint_mono (P : Measure Ω) (hP : P ∈ ℱ) (β : ℝ) :
      ∫ ω, max (L₁ ω - β) 0 ∂P ≤ ∫ ω, max (L₂ ω - β) 0 ∂P := by
    have := hprob P hP
    refine integral_mono_ae (hint₁ P hP β)
      (((hL₂ P hP).sub (integrable_const β)).sup (integrable_const 0)) ?_
    filter_upwards [hle P hP] with ω hω; exact max_le_max_right 0 (sub_le_sub_right hω β)
  have hbdd₁ : ∀ β : ℝ, BddAbove ((fun P : Measure Ω ↦ ∫ ω, max (L₁ ω - β) 0 ∂P) '' ℱ) :=
    fun β ↦ let ⟨M, hM⟩ := hbdd₂ β
      ⟨M, by rintro _ ⟨P, hP, rfl⟩; exact (hint_mono P hP β).trans (hM ⟨P, hP, rfl⟩)⟩
  have hbddBelow₁ : BddBelow (Set.range fun β : ℝ ↦
      β + ε⁻¹ * sSup ((fun P : Measure Ω ↦ ∫ ω, max (L₁ ω - β) 0 ∂P) '' ℱ)) := by
    obtain ⟨P₀, hP₀⟩ := hℱ; have := hprob P₀ hP₀
    let L₁' : Ω → ℝ := (hL₁_meas P₀ hP₀).mk L₁
    let E : ℕ → Set Ω := fun n ↦ {ω | -(n : ℝ) ≤ L₁' ω}
    have hE_mono : Monotone E := fun m n hmn ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq] at hω ⊢; linarith [Nat.cast_le (α := ℝ).mpr hmn]
    have hE_union : (⋃ n : ℕ, E n) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (-L₁' ω)
      exact ⟨n, by simp only [E, Set.mem_ofPred_eq]; linarith⟩
    have htend : Tendsto (fun n : ℕ ↦ P₀ (E n)) atTop (𝓝 (1 : ℝ≥0∞)) := by
      have h : Tendsto (fun n : ℕ ↦ P₀ (E n)) atTop (𝓝 (P₀ (⋃ n : ℕ, E n))) :=
        MeasureTheory.tendsto_measure_iUnion_atTop hE_mono
      rwa [hE_union, measure_univ] at h
    obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds
      (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hε₁ :
        ENNReal.ofReal ε < (1 : ℝ≥0∞)))).exists
    have hε_real : ε ≤ P₀.real (E N) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P₀ (E N))).mp (le_of_lt hN)
    refine ⟨-(N : ℝ), ?_⟩; rintro _ ⟨β, rfl⟩
    let c : ℝ := max (-(N : ℝ) - β) 0
    have hae : (fun ω ↦ max (L₁' ω - β) 0) =ᵐ[P₀] fun ω ↦ max (L₁ ω - β) 0 := by
      filter_upwards [(hL₁_meas P₀ hP₀).ae_eq_mk] with ω hω; rw [hω]
    have hint₁' : Integrable (fun ω ↦ max (L₁' ω - β) 0) P₀ := (hint₁ P₀ hP₀ β).congr hae.symm
    have hset_le : c * P₀.real (E N) ≤ ∫ ω in E N, max (L₁' ω - β) 0 ∂P₀ := by
      rw [← show ∫ _ in E N, c ∂P₀ = c * P₀.real (E N) by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrable_const c).integrableOn hint₁'.integrableOn
        (measurableSet_le measurable_const (hL₁_meas P₀ hP₀).stronglyMeasurable_mk.measurable)
        fun ω hω ↦ max_le_max_right 0 (sub_le_sub_right hω β)
    have hint_ge : c * P₀.real (E N) ≤ ∫ ω, max (L₁ ω - β) 0 ∂P₀ := by
      rw [← integral_congr_ae hae]
      exact hset_le.trans
        (setIntegral_le_integral hint₁' (Eventually.of_forall fun _ ↦ le_max_right _ _))
    have hsup_ge : ε * c ≤ sSup ((fun P : Measure Ω ↦ ∫ ω, max (L₁ ω - β) 0 ∂P) '' ℱ) := by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hε_real (le_max_right _ _)).trans
        (hint_ge.trans (le_csSup (hbdd₁ β) ⟨P₀, hP₀, rfl⟩))
    linarith [le_max_left (-(N : ℝ) - β) 0, (inv_mul_cancel_left₀ hε₀.ne' c).symm.trans_le
      (mul_le_mul_of_nonneg_left hsup_ge (inv_nonneg.mpr hε₀.le))]
  change ProbabilityTheory.wcCvar ℱ ε L₁ ≤ ProbabilityTheory.wcCvar ℱ ε L₂
  rw [ProbabilityTheory.wcCvar_def, ProbabilityTheory.wcCvar_def]
  refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
  refine (csInf_le hbddBelow₁ ⟨β, rfl⟩).trans ?_; dsimp only
  refine add_le_add_right (mul_le_mul_of_nonneg_left (csSup_le (hℱ.image _) ?_)
    (inv_nonneg.mpr hε₀.le)) β
  rintro _ ⟨P, hP, rfl⟩; exact (hint_mono P hP β).trans (le_csSup (hbdd₂ β) ⟨P, hP, rfl⟩)

/-- Weak duality for quadratic `WC-CVaR` (`Proposition II.2`). -/
theorem wcCvar_quadForm_le_sdp {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {Cov : Matrix ι ι ℝ} (hCov : Cov.PosSemidef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (A : Matrix ι ι ℝ) (θ : ι → ℝ) (ρ β : ℝ)
    {N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hN : N.PosSemidef)
    (hNM : (N - Matrix.fromBlocks A (Matrix.replicateCol Unit θ) (Matrix.replicateRow Unit θ)
      ((ρ - β) • (1 : Matrix Unit Unit ℝ))).PosSemidef) :
    wcCvar (momentAmbiguitySet μ Cov) ε
      (fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ) ≤
      β + ε⁻¹ * (augmentedMomentMatrix μ Cov * N).trace :=
  ProbabilityTheory.wcCvar_quadForm_le_sdp hCov hε₀ hε₁ A θ ρ β hN hNM

/-- Slater strong duality for quadratic `WC-CVaR` (`Proposition II.2`). -/
theorem wcCvar_quadForm_eq_sdp {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {A : Matrix ι ι ℝ} (hA : A.IsSymm) (θ : ι → ℝ) (ρ : ℝ) :
    wcCvar (momentAmbiguitySet μ Cov) ε
      (fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ) =
      sInf {v : ℝ | ∃ (β : ℝ) (N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ), N.PosSemidef ∧
        (N - Matrix.fromBlocks A (Matrix.replicateCol Unit θ) (Matrix.replicateRow Unit θ)
          ((ρ - β) • (1 : Matrix Unit Unit ℝ))).PosSemidef ∧
        v = β + ε⁻¹ * (augmentedMomentMatrix μ Cov * N).trace} :=
  ProbabilityTheory.wcCvar_quadForm_eq_sdp hCov hε₀ hε₁ hA θ ρ

/-! ### Section III.A: Augmented Quadratic Forms, Congruence Lifting, and Risk-Aware QC SDP -/

/-- Block-matrix expansion of the homogeneous augmented quadratic form `[xᵀ  1] H [xᵀ  1]ᵀ`. -/
theorem augQuadForm_eq_quadForm {ι : Type*} [Fintype ι]
    (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (x : ι → ℝ) :
    augQuadForm H x =
      x ⬝ᵥ H.toBlocks₁₁ *ᵥ x +
        2 * ((fun i ↦ (H (Sum.inl i) (Sum.inr ()) + H (Sum.inr ()) (Sum.inl i)) / 2) ⬝ᵥ x) +
        H (Sum.inr ()) (Sum.inr ()) := by
  simp only [augQuadForm_def, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    augVec_inl, augVec_inr, Matrix.toBlocks₁₁, Matrix.of_apply, mul_one, one_mul, Finset.mul_sum]
  have h1 : (∑ i : ι, x i * ((∑ j : ι, H (Sum.inl i) (Sum.inl j) * x j) +
      H (Sum.inl i) (Sum.inr ()))) = (∑ i : ι, x i * ∑ j : ι, H (Sum.inl i) (Sum.inl j) * x j) +
      ∑ i : ι, x i * H (Sum.inl i) (Sum.inr ()) := by simp only [mul_add, Finset.sum_add_distrib]
  have h2 : (∑ i : ι, 2 * ((H (Sum.inl i) (Sum.inr ()) + H (Sum.inr ()) (Sum.inl i)) / 2 * x i)) =
      (∑ i : ι, x i * H (Sum.inl i) (Sum.inr ())) + ∑ i : ι, H (Sum.inr ()) (Sum.inl i) * x i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]; simp only [Finset.mul_sum]; abel

/-- Action of an upper-triangular block affine matrix `[[A, b], [0, 1]]` on `[zᵀ  1]ᵀ`. -/
theorem fromBlocks_mulVec_augVec {α β : Type*} [Fintype β]
    (A : Matrix α β ℝ) (b : Matrix α Unit ℝ) (z : β → ℝ) :
    Matrix.fromBlocks A b 0 (1 : Matrix Unit Unit ℝ) *ᵥ augVec z =
      augVec (A *ᵥ z + fun i ↦ b i ()) := by
  ext (i | ⟨⟩) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Congruence quadratic-form identity `zᵀ (Lᵀ H L) z = (L z)ᵀ H (L z)`. -/
theorem dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (L : Matrix m n ℝ) (H : Matrix m m ℝ) (z : n → ℝ) :
    z ⬝ᵥ (Lᵀ * H * L) *ᵥ z = (L *ᵥ z) ⬝ᵥ H *ᵥ (L *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma augQuadForm_symm_eq {ι : Type*} [Fintype ι]
    {H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hH : H.IsSymm) (x : ι → ℝ) :
    augQuadForm H x = x ⬝ᵥ H.toBlocks₁₁ *ᵥ x +
      2 * ((fun i ↦ H (Sum.inl i) (Sum.inr ())) ⬝ᵥ x) + H (Sum.inr ()) (Sum.inr ()) := by
  have hθ : (fun i ↦ (H (Sum.inl i) (Sum.inr ()) + H (Sum.inr ()) (Sum.inl i)) / 2) =
      fun i ↦ H (Sum.inl i) (Sum.inr ()) := by ext i; rw [hH.apply (Sum.inl i) (Sum.inr ())]; ring
  rw [augQuadForm_eq_quadForm, hθ]

private lemma fromBlocks_quadParams_eq_sub {ι : Type*}
    {H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hH : H.IsSymm) (β : ℝ) :
    Matrix.fromBlocks H.toBlocks₁₁
        (Matrix.replicateCol Unit fun i ↦ H (Sum.inl i) (Sum.inr ()))
        (Matrix.replicateRow Unit fun i ↦ H (Sum.inl i) (Sum.inr ()))
        ((H (Sum.inr ()) (Sum.inr ()) - β) • (1 : Matrix Unit Unit ℝ)) =
      H - Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ)) := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.toBlocks₁₁, (hH.apply _ _).symm]

/-- Weak-duality SDP sufficiency for a risk-aware quadratic constraint (`Definition III.1`,
`\eqref{eq:QC}`, `Proposition II.2`). -/
theorem satisfiesRiskAwareQC_of_sdp {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {Cov : Matrix ι ι ℝ} (hCov : Cov.PosSemidef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (β : ℝ)
    {N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hN : N.PosSemidef)
    (hNH : (N - (H - Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ)))).PosSemidef)
    (hle : β + ε⁻¹ * (augmentedMomentMatrix μ Cov * N).trace ≤ 0) :
    SatisfiesRiskAwareQC (momentAmbiguitySet μ Cov) ε H := by
  have hH : H.IsSymm := by
    have hD : (Matrix.fromBlocks (0 : Matrix ι ι ℝ) 0 0 (β • (1 : Matrix Unit Unit ℝ))).IsSymm := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
    have hsub : (H - Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ))).IsSymm := by
      rw [show H - Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ)) =
        N - (N - (H - Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ)))) by abel]
      exact hN.isHermitian.isSymm.sub hNH.isHermitian.isSymm
    rw [show H = (H - Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ))) +
      Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ)) by abel]
    exact hsub.add hD
  rw [satisfiesRiskAwareQC_iff]; refine ⟨hH, ?_⟩
  rw [show (fun x : EuclideanSpace ℝ ι ↦ augQuadForm H x.ofLp) =
    fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ H.toBlocks₁₁ *ᵥ x.ofLp +
      2 * ((fun i ↦ H (Sum.inl i) (Sum.inr ())) ⬝ᵥ x.ofLp) + H (Sum.inr ()) (Sum.inr ()) from
    funext fun x ↦ augQuadForm_symm_eq hH x.ofLp]
  exact (wcCvar_quadForm_le_sdp hCov hε₀ hε₁ H.toBlocks₁₁
    (fun i ↦ H (Sum.inl i) (Sum.inr ())) (H (Sum.inr ()) (Sum.inr ())) β hN
    (fromBlocks_quadParams_eq_sub hH β ▸ hNH)).trans hle

private lemma continuous_finsetSum {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma isClosed_posSemidef {n : Type*} [Finite n] :
    IsClosed {M : Matrix n n ℝ | M.PosSemidef} := by
  have := Fintype.ofFinite n
  have hEq : {M : Matrix n n ℝ | M.PosSemidef} =
      (⋂ i : n, ⋂ j : n, {M : Matrix n n ℝ | M j i = M i j}) ∩
        (⋂ x : n → ℝ, {M : Matrix n n ℝ | 0 ≤ star x ⬝ᵥ M *ᵥ x}) := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm,
      Matrix.IsSymm, ← Matrix.ext_iff, Matrix.transpose_apply, eq_comm]
  rw [hEq]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
    ((continuous_apply i).comp (continuous_apply j) : Continuous fun M : Matrix n n ℝ ↦ M j i)
    ((continuous_apply j).comp (continuous_apply i) :
      Continuous fun M : Matrix n n ℝ ↦ M i j)).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  simp only [star_trivial, dotProduct, mulVec]
  exact continuous_finsetSum Finset.univ (fun i (M : Matrix n n ℝ) ↦ x i * ∑ j, M i j * x j)
    fun i _ ↦ continuous_const.mul (continuous_finsetSum Finset.univ
      (fun j (M : Matrix n n ℝ) ↦ M i j * x j) fun j _ ↦
      ((continuous_apply j).comp (continuous_apply i) :
        Continuous fun M : Matrix n n ℝ ↦ M i j).mul continuous_const)

private lemma abs_entry_le_trace_of_posSemidef {n : Type*} [Fintype n]
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (a b : n) : |N a b| ≤ N.trace := by
  classical
  have hquad (s : ℝ) : (fun i : n ↦ (if i = a then 1 else 0) + s * (if i = b then 1 else 0)) ⬝ᵥ
      N *ᵥ (fun i : n ↦ (if i = a then 1 else 0) + s * (if i = b then 1 else 0)) =
      N a a + 2 * s * N a b + s ^ 2 * N b b := by
    simp only [dotProduct, mulVec, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
      one_mul, mul_one, zero_mul, mul_zero, eq_comm (a := _), Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hN.isHermitian.isSymm.apply a b]; ring
  have hpos := hN.dotProduct_mulVec_nonneg
    (fun i ↦ (if i = a then 1 else 0) + (1 : ℝ) * (if i = b then 1 else 0))
  have hneg := hN.dotProduct_mulVec_nonneg
    (fun i ↦ (if i = a then 1 else 0) + (-1 : ℝ) * (if i = b then 1 else 0))
  rw [star_trivial, hquad] at hpos hneg
  have ha : N a a ≤ N.trace :=
    Finset.single_le_sum (fun c _ ↦ hN.diag_nonneg (i := c)) (Finset.mem_univ a)
  have hb : N b b ≤ N.trace :=
    Finset.single_le_sum (fun c _ ↦ hN.diag_nonneg (i := c)) (Finset.mem_univ b)
  rw [abs_le]; constructor <;> linarith

private lemma trace_le_mul_trace_mul_of_posDef {n : Type*} [Fintype n] [Nonempty n]
    {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : Matrix n n ℝ}, N.PosSemidef → N.trace ≤ C * (Ω * N).trace := by
  classical
  have hcont : Continuous fun x : EuclideanSpace ℝ n ↦ x.ofLp ⬝ᵥ Ω *ᵥ x.ofLp := by
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum Finset.univ
      (fun i (x : EuclideanSpace ℝ n) ↦ x i * ∑ j, Ω i j * x j) fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (continuous_finsetSum Finset.univ
        (fun j (x : EuclideanSpace ℝ n) ↦ Ω i j * x j)
        fun j _ ↦ continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  let c : ℝ := x₀.ofLp ⬝ᵥ Ω *ᵥ x₀.ofLp
  have hx₀_ne : x₀.ofLp ≠ 0 := fun h0 ↦ by
    have hnorm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀_mem
    have hx₀_zero : x₀ = 0 := by ext i; exact congrFun h0 i
    rw [hx₀_zero, norm_zero] at hnorm; norm_num at hnorm
  have hc_pos : 0 < c := by simpa only [c, star_trivial] using hΩ.dotProduct_mulVec_pos hx₀_ne
  have hΩ_sub : (Ω - c • (1 : Matrix n n ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [Matrix.isHermitian_iff_isSymm]
          exact hΩ.isHermitian.isSymm.sub (Matrix.IsSymm.smul Matrix.isSymm_one c)) fun z ↦ ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    by_cases hz : z = 0
    · simp [hz]
    · let u : EuclideanSpace ℝ n := WithLp.toLp 2 z
      have hu_ne : ‖u‖ ≠ 0 :=
        norm_ne_zero_iff.mpr fun h0 ↦ hz (by ext i; exact congrArg (fun v ↦ v i) h0)
      have hmin : c ≤ (‖u‖⁻¹ • u).ofLp ⬝ᵥ Ω *ᵥ (‖u‖⁻¹ • u).ofLp := hx₀_min
        (by rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hu_ne])
      have hnorm_sq : ‖u‖ ^ 2 = z ⬝ᵥ z := by
        rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, sq]
      have hz_pos : 0 < z ⬝ᵥ z := hnorm_sq ▸ sq_pos_of_ne_zero hu_ne
      have hscale : (‖u‖⁻¹ • u).ofLp ⬝ᵥ Ω *ᵥ (‖u‖⁻¹ • u).ofLp = (‖u‖ ^ 2)⁻¹ * (z ⬝ᵥ Ω *ᵥ z) := by
        simp only [WithLp.ofLp_smul, smul_eq_mul, mulVec_smul, dotProduct_smul, smul_dotProduct,
          u]; ring
      rw [hscale, hnorm_sq, inv_mul_eq_div, le_div_iff₀ hz_pos] at hmin; linarith
  refine ⟨c⁻¹, inv_nonneg.mpr hc_pos.le, fun {N} hN ↦ ?_⟩
  have htr : 0 ≤ ((Ω - c • (1 : Matrix n n ℝ)) * N).trace := hΩ_sub.trace_mul_nonneg hN
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul] at htr
  calc N.trace = c⁻¹ * (c * N.trace) := (inv_mul_cancel_left₀ hc_pos.ne' N.trace).symm
    _ ≤ c⁻¹ * (Ω * N).trace := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc_pos.le)

/-- Slater strong-duality characterization of a risk-aware quadratic constraint (`Definition III.1`,
`\eqref{eq:QC}`, `Proposition II.2`): when `Cov ≻ 0` and `0 < ε < 1`, `𝒫(μ, Cov)` satisfies the
risk-aware QC defined by `H` iff there exist `β ∈ ℝ` and `N ⪰ 0` with `N - (H - diag(0, β)) ⪰ 0`
and `β + ε⁻¹ Tr(Ω(μ, Cov) N) ≤ 0`. -/
theorem satisfiesRiskAwareQC_iff_sdp {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    SatisfiesRiskAwareQC (momentAmbiguitySet μ Cov) ε H ↔
      ∃ (β : ℝ) (N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ), N.PosSemidef ∧
        (N - (H - Matrix.fromBlocks 0 0 0 (β • (1 : Matrix Unit Unit ℝ)))).PosSemidef ∧
        β + ε⁻¹ * (augmentedMomentMatrix μ Cov * N).trace ≤ 0 := by
  classical
  refine ⟨fun hQC ↦ ?_, fun ⟨β, N, hN, hNH, hle⟩ ↦
    satisfiesRiskAwareQC_of_sdp hCov.posSemidef hε₀ hε₁.le H β hN hNH hle⟩
  obtain ⟨hH, hwc⟩ := satisfiesRiskAwareQC_iff.mp hQC
  let Ω := augmentedMomentMatrix μ Cov
  have hΩ_pd : Ω.PosDef := (ProbabilityTheory.posDef_augmentedMomentMatrix_iff μ Cov).mpr hCov
  let E22 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := Matrix.fromBlocks 0 0 0 (1 : Matrix Unit Unit ℝ)
  have hE22_smul (r : ℝ) :
      Matrix.fromBlocks (0 : Matrix ι ι ℝ) 0 0 (r • (1 : Matrix Unit Unit ℝ)) = r • E22 := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [E22]
  simp_rw [hE22_smul]
  let t₀ : ℝ := ∑ a : ι ⊕ Unit, ∑ b : ι ⊕ Unit, |H a b|
  let N₀ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := t₀ • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ)
  have hN₀_psd : N₀.PosSemidef := Matrix.PosSemidef.one.smul
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hN₀H_psd : (N₀ - (H - (0 : ℝ) • E22)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [Matrix.isHermitian_iff_isSymm]
          simpa using (Matrix.IsSymm.smul Matrix.isSymm_one t₀).sub hH) fun z ↦ ?_
    have hsub : N₀ - (H - (0 : ℝ) • E22) = t₀ • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) - H := by
      simp [N₀]
    rw [star_trivial, hsub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hdiag : (∑ a, ∑ b, |H a b| * (z a * z a)) ≤ t₀ * (z ⬝ᵥ z) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun c ↦ ∑ b, |H c b|)
        (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
        (mul_self_nonneg _)
    have hswap : (∑ a, ∑ b, |H a b| * (z a * z a)) = ∑ a, ∑ b, |H a b| * (z b * z b) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ by rw [hH.apply b a]
    have hterm : ∀ a b, 0 ≤ |H a b| * (z a * z a + z b * z b) - 2 * (z a * (H a b * z b)) := by
      intro a b
      have h1 : 0 ≤ |H a b| - H a b := sub_nonneg.mpr (le_abs_self _)
      have h2 : 0 ≤ |H a b| + H a b := by linarith [neg_le_abs (H a b)]
      have hpos : 0 ≤
          (|H a b| - H a b) * (z a + z b) ^ 2 + (|H a b| + H a b) * (z a - z b) ^ 2 := by
        positivity
      linarith [show (|H a b| - H a b) * (z a + z b) ^ 2 + (|H a b| + H a b) * (z a - z b) ^ 2 =
        2 * (|H a b| * (z a * z a + z b * z b) - 2 * (z a * (H a b * z b))) by ring]
    have hsum : 0 ≤ ∑ a, ∑ b, (|H a b| * (z a * z a + z b * z b) - 2 * (z a * (H a b * z b))) :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm a b
    have hsplit : (∑ a, ∑ b, (|H a b| * (z a * z a + z b * z b) - 2 * (z a * (H a b * z b)))) =
        (∑ a, ∑ b, |H a b| * (z a * z a)) + (∑ a, ∑ b, |H a b| * (z b * z b)) -
          2 * (z ⬝ᵥ H *ᵥ z) := by
      simp only [dotProduct, mulVec, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
    linarith
  obtain ⟨C, hC_nn, hC_tr⟩ := trace_le_mul_trace_mul_of_posDef hΩ_pd
  let v₀ : ℝ := 0 + ε⁻¹ * (Ω * N₀).trace
  let B_tr : ℝ := max ((v₀ - (Ω * H).trace) / (ε⁻¹ - 1)) 0
  let B_N : ℝ := C * B_tr
  let B_β : ℝ := max |v₀| (|(Ω * H).trace| + B_tr)
  let BoxN : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-B_N) B_N
  let K : Set (ℝ × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :=
    {p | p.1 ∈ Set.Icc (-B_β) B_β ∧ p.2 ∈ BoxN ∧ p.2.PosSemidef ∧
      (p.2 - (H - p.1 • E22)).PosSemidef}
  have hE22_tr : (Ω * E22).trace = 1 := by
    have h22 : Ω (Sum.inr ()) (Sum.inr ()) = 1 := by
      simp [Ω, ProbabilityTheory.augmentedMomentMatrix_def]
    simp [E22, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.mul_apply, h22]
  have hsublevel_mem : ∀ (β : ℝ) (N : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ), N.PosSemidef →
      (N - (H - β • E22)).PosSemidef → β + ε⁻¹ * (Ω * N).trace ≤ v₀ → (β, N) ∈ K := by
    intro β N hN hNH hv
    have htr_nn : 0 ≤ (Ω * N).trace := hΩ_pd.posSemidef.trace_mul_nonneg hN
    have hdiff_nn : 0 ≤ (Ω * (N - (H - β • E22))).trace := hΩ_pd.posSemidef.trace_mul_nonneg hNH
    have hdiff_eq : (Ω * (N - (H - β • E22))).trace = (Ω * N).trace - (Ω * H).trace + β := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hE22_tr]; ring
    have hβ_ge : (Ω * H).trace - (Ω * N).trace ≤ β := by linarith
    have htr_le : (Ω * N).trace ≤ B_tr := ((le_div_iff₀'
      (sub_pos.mpr ((one_lt_inv₀ hε₀).mpr hε₁))).mpr (by linarith)).trans (le_max_left _ _)
    have hN_le : N ∈ BoxN :=
      fun a _ b _ ↦ abs_le.mp ((abs_entry_le_trace_of_posSemidef hN a b).trans
      ((hC_tr hN).trans (mul_le_mul_of_nonneg_left htr_le hC_nn)))
    have hβ_le : β ∈ Set.Icc (-B_β) B_β := by
      have hup : β ≤ v₀ := by have := mul_nonneg (inv_nonneg.mpr hε₀.le) htr_nn; linarith
      refine ⟨?_, hup.trans ((le_abs_self v₀).trans (le_max_left _ _))⟩
      linarith [le_max_right |v₀| (|(Ω * H).trace| + B_tr), neg_le_abs (Ω * H).trace]
    exact ⟨hβ_le, hN_le, hN, hNH⟩
  have hK_compact : IsCompact K := by
    have hBox : IsCompact ((Set.Icc (-B_β) B_β) ×ˢ BoxN) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hBoxN_closed : IsClosed BoxN :=
      isClosed_set_pi fun _ _ ↦ isClosed_set_pi fun _ _ ↦ isClosed_Icc
    have hcont_sub : Continuous fun p : ℝ × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ ↦
        p.2 - (H - p.1 • E22) :=
      continuous_snd.sub (continuous_const.sub (continuous_fst.smul continuous_const))
    exact hBox.of_isClosed_subset ((isClosed_Icc (a := -B_β) (b := B_β).preimage
      continuous_fst).inter ((hBoxN_closed.preimage continuous_snd).inter
      ((isClosed_posSemidef.preimage continuous_snd).inter (isClosed_posSemidef.preimage
      hcont_sub)))) fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hcont_obj : Continuous fun p : ℝ × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ ↦
      p.1 + ε⁻¹ * (Ω * p.2).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_fst.add (continuous_const.mul (continuous_finsetSum Finset.univ
      (fun a (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) ↦ ∑ b, Ω a b * M b a)
      (fun a _ ↦ continuous_finsetSum Finset.univ
        (fun b (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) ↦ Ω a b * M b a)
        fun b _ ↦ continuous_const.mul ((continuous_apply a).comp (continuous_apply b))) |>.comp
      continuous_snd))
  obtain ⟨⟨β, N⟩, ⟨_, _, hN_psd, hNH_psd⟩, hmin⟩ := hK_compact.exists_isMinOn
    ⟨(0, N₀), hsublevel_mem 0 N₀ hN₀_psd hN₀H_psd le_rfl⟩ hcont_obj.continuousOn
  let θ : ι → ℝ := fun i ↦ H (Sum.inl i) (Sum.inr ())
  let ρ : ℝ := H (Sum.inr ()) (Sum.inr ())
  have hH11_symm : H.toBlocks₁₁.IsSymm :=
    funext fun i ↦ funext fun j ↦ hH.apply (Sum.inl i) (Sum.inl j)
  rw [show (fun x : EuclideanSpace ℝ ι ↦ augQuadForm H x.ofLp) =
      fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ H.toBlocks₁₁ *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ from
      funext fun x ↦ augQuadForm_symm_eq hH x.ofLp,
    ProbabilityTheory.wcCvar_quadForm_eq_sdp hCov hε₀ hε₁ hH11_symm θ ρ] at hwc
  let DualSet : Set ℝ :=
    {v : ℝ | ∃ (β' : ℝ) (N' : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ), N'.PosSemidef ∧
      (N' - Matrix.fromBlocks H.toBlocks₁₁ (Matrix.replicateCol Unit θ)
        (Matrix.replicateRow Unit θ) ((ρ - β') • (1 : Matrix Unit Unit ℝ))).PosSemidef ∧
      v = β' + ε⁻¹ * (Ω * N').trace}
  have hmem_dual : β + ε⁻¹ * (Ω * N).trace ∈ DualSet :=
    ⟨β, N, hN_psd, by rw [fromBlocks_quadParams_eq_sub hH β, hE22_smul]; exact hNH_psd, rfl⟩
  have hlb_dual : ∀ v' ∈ DualSet, β + ε⁻¹ * (Ω * N).trace ≤ v' := by
    rintro v' ⟨β', N', hN', hNH', rfl⟩
    rw [fromBlocks_quadParams_eq_sub hH β', hE22_smul] at hNH'
    by_cases hv : β' + ε⁻¹ * (Ω * N').trace ≤ v₀
    · exact hmin (hsublevel_mem β' N' hN' hNH' hv)
    · have hv0 : β + ε⁻¹ * (Ω * N).trace ≤ v₀ := hmin (hsublevel_mem 0 N₀ hN₀_psd hN₀H_psd le_rfl)
      linarith
  exact ⟨β, N, hN_psd, hNH_psd, (le_csInf ⟨_, hmem_dual⟩ hlb_dual).trans hwc⟩

/-! ### Equivalence Reindexing for Activation Quadratic Constraints -/

/-- Transport an activation QC matrix along an index equivalence `e : α ≃ β`. -/
def reindexActQC {α β : Type*} (e : α ≃ β)
    (Q : Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ) :
    Matrix ((β ⊕ β) ⊕ Unit) ((β ⊕ β) ⊕ Unit) ℝ :=
  Matrix.reindex (Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit))
    (Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)) Q

theorem reindexActQC_def {α β : Type*} (e : α ≃ β)
    (Q : Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ) :
    reindexActQC e Q =
      Matrix.reindex (Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit))
        (Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)) Q := by
  unfold reindexActQC; rfl

/-- Reindexing preserves symmetry of activation QC matrices. -/
theorem isSymm_reindexActQC {α β : Type*} (e : α ≃ β)
    {Q : Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ} (hQ : Q.IsSymm) :
    (reindexActQC e Q).IsSymm := by
  ext p q; simp only [reindexActQC_def, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]; exact hQ.apply _ _

/-- Reindexing an activation QC matrix transports its quadratic form along `z ↦ z ∘ e`. -/
theorem quadForm_reindexActQC {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (Q : Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ) (φ : ℝ → ℝ) (z : β → ℝ) :
    actAugVec φ z ⬝ᵥ reindexActQC e Q *ᵥ actAugVec φ z =
      actAugVec φ (z ∘ e) ⬝ᵥ Q *ᵥ actAugVec φ (z ∘ e) := by
  set eAug : (α ⊕ α) ⊕ Unit ≃ (β ⊕ β) ⊕ Unit :=
    Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)
  have hvec : (fun p : (β ⊕ β) ⊕ Unit ↦ actAugVec φ (z ∘ e) (eAug.symm p)) = actAugVec φ z := by
    ext ((i | i) | ⟨⟩) <;> simp [eAug]
  rw [← hvec]
  change (∑ p, actAugVec φ (z ∘ e) (eAug.symm p) *
      ∑ q, (reindexActQC e Q) p q * actAugVec φ (z ∘ e) (eAug.symm q)) =
    ∑ p, actAugVec φ (z ∘ e) p * ∑ r, Q p r * actAugVec φ (z ∘ e) r
  have hEntry (p q : (β ⊕ β) ⊕ Unit) : (reindexActQC e Q) p q = Q (eAug.symm p) (eAug.symm q) := by
    rw [reindexActQC_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp_rw [hEntry, fun p ↦ Equiv.sum_comp eAug.symm
    (fun r ↦ Q (eAug.symm p) r * actAugVec φ (z ∘ e) r)]
  exact Equiv.sum_comp eAug.symm
    (fun p ↦ actAugVec φ (z ∘ e) p * ∑ r, Q p r * actAugVec φ (z ∘ e) r)

/-- Transporting an activation QC set along `e : α ≃ β` preserves `SatisfiesActivationQC φ 𝒬`. -/
theorem satisfiesActivationQC_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {φ : ℝ → ℝ} {𝒬 : Set (Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ)}
    (h𝒬 : SatisfiesActivationQC φ 𝒬) :
    SatisfiesActivationQC φ (reindexActQC e '' 𝒬) := by
  rw [satisfiesActivationQC_iff]; rintro _ ⟨Q, hQ, rfl⟩
  rcases (satisfiesActivationQC_iff.mp h𝒬) Q hQ with ⟨hSymm, hQuad⟩
  refine ⟨isSymm_reindexActQC e hSymm, fun z ↦ ?_⟩
  rw [quadForm_reindexActQC]; exact hQuad (z ∘ e)

/-! ### Tail Probability Bounds and Shared Output Risk-Aware QC Transfer -/

/-- Tail-probability guarantee implied by nonpositive `WC-CVaR` (`\eqref{eq:QC2}`):
if `wcCvar ℱ ε L ≤ 0` with `0 < ε ≤ 1`, then `P.real {ω | 0 < L ω} ≤ ε` for every `P ∈ ℱ`. -/
theorem measureReal_pos_le_of_wcCvar_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Set (Measure Ω)} (hprob : ∀ Q ∈ ℱ, IsProbabilityMeasure Q)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {L : Ω → ℝ}
    (hL_meas : ∀ Q ∈ ℱ, AEStronglyMeasurable L Q)
    (hL_pos : ∀ Q ∈ ℱ, Integrable (fun ω ↦ max (L ω) 0) Q)
    (hbdd : ∀ β : ℝ, BddAbove ((fun Q : Measure Ω ↦ ∫ ω, max (L ω - β) 0 ∂Q) '' ℱ))
    (hwc : wcCvar ℱ ε L ≤ 0) :
    ∀ P ∈ ℱ, P.real {ω | 0 < L ω} ≤ ε := by
  intro P hP; have := hprob P hP
  rcases eq_or_lt_of_le hε₁ with rfl | _
  · exact measureReal_le_one
  by_contra hle
  have hgt : ε < P.real {ω | 0 < L ω} := lt_of_not_ge hle
  let L' : Ω → ℝ := (hL_meas P hP).mk L
  have hae : L =ᵐ[P] L' := (hL_meas P hP).ae_eq_mk
  have heq_set : P {ω | 0 < L ω} = P {ω | 0 < L' ω} :=
    measure_congr (hae.mono fun ω hω ↦ by simp [hω])
  let S : ℕ → Set Ω := fun n ↦ {ω | 1 / (n + 1 : ℝ) ≤ L' ω}
  have hS_meas (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const (hL_meas P hP).stronglyMeasurable_mk.measurable
  have hS_mono : Monotone S := fun m n hmn ω hω ↦
    (one_div_le_one_div_of_le (α := ℝ) (by positivity) (by gcongr)).trans hω
  have hS_union : (⋃ n : ℕ, S n) = {ω | 0 < L' ω} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    exact ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn,
      fun hω ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hω; ⟨n, hn.le⟩⟩
  have hENN_lt : ENNReal.ofReal ε < P {ω | 0 < L' ω} :=
    (ENNReal.ofReal_lt_iff_lt_toReal hε₀.le (measure_ne_top P _)).mpr
      (by simpa [Measure.real, heq_set] using hgt)
  have htend : Tendsto (fun n : ℕ ↦ P (S n)) atTop (𝓝 (P {ω | 0 < L' ω})) :=
    hS_union ▸ MeasureTheory.tendsto_measure_iUnion_atTop hS_mono
  obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hENN_lt)).exists
  have hr_gt : ε < P.real (S n) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hε₀.le (measure_ne_top P _)).mp hn
  let δ : ℝ := 1 / (n + 1 : ℝ); have hδ : 0 < δ := by positivity
  let r : ℝ := P.real (S n)
  have hint_sub (β : ℝ) : Integrable (fun ω ↦ max (L ω - β) 0) P := by
    refine ((hL_pos P hP).add (integrable_const (max (-β) 0))).mono'
      (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
        (hL_meas P hP)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    dsimp only [Pi.add_apply]
    exact max_le (by linarith [le_max_left (L ω) 0, le_max_left (-β) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  let c : ℝ := min (δ / 2) (ε⁻¹ * ((r + ε) * δ / 2))
  have hrε : 0 < r + ε := by linarith
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hwc_ge : c ≤ wcCvar ℱ ε L := by
    change c ≤ ProbabilityTheory.wcCvar ℱ ε L; rw [ProbabilityTheory.wcCvar_def]
    refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
    have hsup_ge_P : ∫ ω, max (L ω - β) 0 ∂P ≤
        sSup ((fun Q : Measure Ω ↦ ∫ ω, max (L ω - β) 0 ∂Q) '' ℱ) :=
      le_csSup (hbdd β) ⟨P, hP, rfl⟩
    by_cases hβ : β ≤ δ / 2
    · have hae_sub : (fun ω ↦ max (L' ω - β) 0) =ᵐ[P] fun ω ↦ max (L ω - β) 0 :=
        hae.mono fun ω hω ↦ by dsimp only; rw [hω]
      have hint_sub' := (hint_sub β).congr hae_sub.symm
      have hset_le : (δ - β) * r ≤ ∫ ω in S n, max (L' ω - β) 0 ∂P := by
        rw [← show ∫ _ in S n, (δ - β) ∂P = (δ - β) * r by
          rw [setIntegral_const, smul_eq_mul, mul_comm]]
        exact setIntegral_mono_on (integrable_const _).integrableOn hint_sub'.integrableOn
          (hS_meas n) fun ω hω ↦ le_max_of_le_left (sub_le_sub_right hω β)
      have hint_ge : (δ - β) * r ≤ ∫ ω, max (L ω - β) 0 ∂P :=
        (integral_congr_ae hae_sub).symm ▸ hset_le.trans
          (setIntegral_le_integral hint_sub' (Eventually.of_forall fun _ ↦ le_max_right _ _))
      have hdiff : (r + ε) * δ / 2 ≤ ε * β + (δ - β) * r := by
        have := mul_le_mul_of_nonneg_left hβ (sub_nonneg.mpr hr_gt.le); linarith
      calc c ≤ ε⁻¹ * ((r + ε) * δ / 2) := min_le_right _ _
        _ ≤ ε⁻¹ * (ε * β + (δ - β) * r) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hε₀.le)
        _ = β + ε⁻¹ * ((δ - β) * r) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul]
        _ ≤ β + ε⁻¹ * sSup ((fun Q : Measure Ω ↦ ∫ ω, max (L ω - β) 0 ∂Q) '' ℱ) := by
          have := hint_ge.trans hsup_ge_P; gcongr
    · have hβ_gt : δ / 2 < β := lt_of_not_ge hβ
      have hsup_nonneg : 0 ≤ sSup ((fun Q : Measure Ω ↦ ∫ ω, max (L ω - β) 0 ∂Q) '' ℱ) :=
        (integral_nonneg fun _ ↦ le_max_right _ _).trans hsup_ge_P
      have := mul_nonneg (inv_nonneg.mpr hε₀.le) hsup_nonneg
      exact (min_le_left _ _).trans (by linarith)
  linarith

/-- Specialization of `measureReal_pos_le_of_wcCvar_nonpos` to a risk-aware quadratic constraint
on the moment ambiguity set `momentAmbiguitySet μ Cov` (`Definition III.1`, `\eqref{eq:QC2}`). -/
theorem measureReal_augQuadForm_pos_le_of_satisfiesRiskAwareQC {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} {Cov : Matrix ι ι ℝ}
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) {H : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hQC : SatisfiesRiskAwareQC (momentAmbiguitySet μ Cov) ε H)
    {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ momentAmbiguitySet μ Cov) :
    P.real {x : EuclideanSpace ℝ ι | 0 < augQuadForm H x.ofLp} ≤ ε := by
  let A := H.toBlocks₁₁
  let θ : ι → ℝ := fun i ↦ (H (Sum.inl i) (Sum.inr ()) + H (Sum.inr ()) (Sum.inl i)) / 2
  let ρ := H (Sum.inr ()) (Sum.inr ())
  have hEq (x : EuclideanSpace ℝ ι) : augQuadForm H x.ofLp =
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp + 2 * (θ ⬝ᵥ x.ofLp) + ρ := augQuadForm_eq_quadForm H x.ofLp
  have hInt (Q : Measure (EuclideanSpace ℝ ι)) (hQ : Q ∈ momentAmbiguitySet μ Cov) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ augQuadForm H x.ofLp) Q := by
    simp_rw [hEq]; exact ProbabilityTheory.integrable_quadForm_of_mem_momentAmbiguitySet hQ A θ ρ
  have hPos (Q : Measure (EuclideanSpace ℝ ι)) (hQ : Q ∈ momentAmbiguitySet μ Cov) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ max (augQuadForm H x.ofLp) 0) Q := by
    have := hQ.1; exact (hInt Q hQ).sup (integrable_const 0)
  have hBdd (β : ℝ) : BddAbove ((fun Q : Measure (EuclideanSpace ℝ ι) ↦
      ∫ x, max (augQuadForm H x.ofLp - β) 0 ∂Q) '' momentAmbiguitySet μ Cov) := by
    simp_rw [hEq]
    exact ProbabilityTheory.bddAbove_integral_posPart_quadForm_momentAmbiguitySet μ Cov A θ ρ β
  exact measureReal_pos_le_of_wcCvar_nonpos (ℱ := momentAmbiguitySet μ Cov)
    (fun _ hQ ↦ hQ.1) hε₀ hε₁
    (fun Q hQ ↦ (hInt Q hQ).aestronglyMeasurable) hPos hBdd
    (satisfiesRiskAwareQC_iff.mp hQC).2 P hP

/-- Measurability of `[xᵀ  f(x)ᵀ  1] S [xᵀ  f(x)ᵀ  1]ᵀ` on `EuclideanSpace ℝ α` for any
measurable map `f : (α → ℝ) → (β → ℝ)`. -/
theorem measurable_outputQuadForm {α β : Type*} [Fintype α] [Fintype β]
    {f : (α → ℝ) → (β → ℝ)} (hf : Measurable f)
    (S : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℝ) :
    Measurable (fun x : EuclideanSpace ℝ α ↦
      outputAugVec x.ofLp (f x.ofLp) ⬝ᵥ S *ᵥ outputAugVec x.ofLp (f x.ofLp)) := by
  have hOfLp : Measurable (fun x : EuclideanSpace ℝ α ↦ x.ofLp) := by
    rw [measurable_pi_iff]; intro i
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hOut : Measurable (fun x : EuclideanSpace ℝ α ↦ outputAugVec x.ofLp (f x.ofLp)) := by
    rw [measurable_pi_iff]
    rintro ((i | j) | ⟨⟩)
    · simp only [outputAugVec_inl_inl]; exact (measurable_pi_apply i).comp hOfLp
    · simp only [outputAugVec_inl_inr]; exact (measurable_pi_apply j).comp (hf.comp hOfLp)
    · simp only [outputAugVec_inr]; exact measurable_const
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_
  exact (hOut.eval (a := a)).mul (measurable_const.mul (hOut.eval (a := b)))

/-- Pointwise quadratic-form domination `[xᵀ  f(x)ᵀ  1] S [xᵀ  f(x)ᵀ  1]ᵀ ≤ [xᵀ  1] (-P) [xᵀ  1]ᵀ`
implies `SatisfiesOutputRiskAwareQC` for `0 < ε < 1` without growth assumptions on `f`. -/
theorem satisfiesOutputRiskAwareQC_of_pointwise_le_augQuadForm_of_lt_one
    {α β : Type*} [Fintype α] [Fintype β]
    {μ : EuclideanSpace ℝ α} {Cov : Matrix α α ℝ} (hCov : Cov.PosSemidef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {ℋ : Set (Matrix (α ⊕ Unit) (α ⊕ Unit) ℝ)}
    {P : Matrix (α ⊕ Unit) (α ⊕ Unit) ℝ} (hP : -P ∈ ℋ)
    (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ)
    {f : (α → ℝ) → (β → ℝ)} (hf_meas : Measurable f)
    {S : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℝ} (hS : S.IsSymm)
    (hpt : ∀ x : α → ℝ,
      outputAugVec x (f x) ⬝ᵥ S *ᵥ outputAugVec x (f x) ≤ augQuadForm (-P) x) :
    SatisfiesOutputRiskAwareQC (momentAmbiguitySet μ Cov) ε f S := by
  rw [satisfiesOutputRiskAwareQC_iff]; refine ⟨hS, ?_⟩
  let A₂ := (-P).toBlocks₁₁
  let θ₂ : α → ℝ := fun i ↦ ((-P) (Sum.inl i) (Sum.inr ()) + (-P) (Sum.inr ()) (Sum.inl i)) / 2
  let ρ₂ := (-P) (Sum.inr ()) (Sum.inr ())
  have hEq : (fun x : EuclideanSpace ℝ α ↦ augQuadForm (-P) x.ofLp) =
      fun x : EuclideanSpace ℝ α ↦ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp + 2 * (θ₂ ⬝ᵥ x.ofLp) + ρ₂ := by
    ext x; exact augQuadForm_eq_quadForm (-P) x.ofLp
  have hmono := wcCvar_mono_of_ae_le_of_lt_one
    (ProbabilityTheory.nonempty_momentAmbiguitySet hCov) (fun _ hM ↦ hM.1) hε₀ hε₁
    (fun _ _ ↦ (measurable_outputQuadForm hf_meas S).aestronglyMeasurable)
    (fun _ _ ↦ Filter.Eventually.of_forall fun x ↦ (hpt x.ofLp).trans_eq (congrFun hEq x))
    (fun _ hM ↦ ProbabilityTheory.integrable_quadForm_of_mem_momentAmbiguitySet hM A₂ θ₂ ρ₂)
    (ProbabilityTheory.bddAbove_integral_posPart_quadForm_momentAmbiguitySet μ Cov A₂ θ₂ ρ₂)
  have hInP := (satisfiesRiskAwareQC_iff.mp ((satisfiesRiskAwareQCSet_iff.mp hIn) (-P) hP)).2
  rw [hEq] at hInP
  exact hmono.trans hInP

end Papers.arxiv_2509_17413

end

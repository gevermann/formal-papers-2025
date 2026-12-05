module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Spectral Barron spaces
   arising from quantum harmonic analysis", arXiv:2509.14676, https://arxiv.org/abs/2509.14676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14676.Defs
public import Papers.arxiv_2509_14676.Embeddings
public import Papers.arxiv_2509_14676.Peetre
public import Papers.arxiv_2509_14676.SobolevResolvent

/-!
# Operator-Valued Schrödinger-Type Equations in Spectral Barron Spaces

Formalization of Section 4 of Yaogan Mensah, "Spectral Barron spaces
arising from quantum harmonic analysis" (`arXiv:2509.14676`), on the canonical
`PaperLib.Analysis.Fourier.QuantumHarmonic` stack, together with a non-degenerate
clock-and-shift Weyl intended-domain witness verifying joint satisfiability across Sections 3–4.

## Main declarations

- `Papers.arxiv_2509_14676.barronLaplacianTwo`: the quantum Laplacian
  `Δ : 𝔟²_γ(H) →L[ℂ] 𝔟⁰_γ(H)`.
- `Papers.arxiv_2509_14676.schrodingerTransformer`: the isometric isomorphism
  `𝔔_{γ,1} = ℑ - Δ : 𝔟²_γ(H) ≃ₗᵢ[ℂ] 𝔟⁰_γ(H)`.
- `Papers.arxiv_2509_14676.barronOpenUnitBall`: the open unit ball
  `𝔘₀ = {V ∈ 𝔟⁰_γ(H) : ‖V‖ < 1}`.
- `Papers.arxiv_2509_14676.schrodingerOperator`: the Schrödinger-type operator
  `ℑ - Δ + V : 𝔟²_γ(H) →L[ℂ] 𝔟⁰_γ(H)`.
- `Papers.arxiv_2509_14676.schrodingerFixedPtMap`: the contraction map
  `𝔈(S) = 𝔔_{γ,1}⁻¹(-V S + T)` on `𝔟⁰_γ(H)`.
- `Papers.arxiv_2509_14676.schrodinger_existsUnique_solution`: Theorem 4.1 establishing unique
  solvability of `(ℑ - Δ + V) S = T` in `𝔟²_γ(H)` and the norm bound
  `‖S_*‖_{𝔟²} ≤ (1 - ‖V‖_{𝔟⁰})⁻¹ ‖T‖_{𝔟⁰}` for every `V ∈ 𝔘₀` and `T ∈ 𝔟⁰_γ(H)`.
- `Papers.arxiv_2509_14676.clockShiftSchrodinger_joint_witness`: non-degenerate clock-shift Weyl
  witness jointly inhabiting Theorems 3.2–3.6, 3.8–3.10, and 4.1.

## Source correspondence

- Section 4 (`qBarron_spaces.tex:386-399`):
  `barronLaplacianTwo`, `schrodingerTransformer`, `barronOpenUnitBall`, `schrodingerOperator`,
  `IsSchrodingerSolution`.
- Section 4, Theorem 4.1 (`qBarron_spaces.tex:400-439`): `schrodingerFixedPtMap`,
  `isContractionMap_schrodingerFixedPtMap`, `schrodinger_existsUnique_solution`,
  `schrodingerSolution`, `norm_schrodingerSolution_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_14676

open Filter MeasureTheory Set Topology
open scoped QuantumHarmonic

/-! ### 1. Order-Two Quantum Laplacian and Isometric Transformer `𝔔_{γ,1}` -/

section OrderTwoOperators

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ)

/-- Isometric re-indexing equivalence `𝔟^s_γ(H) ≃ₗᵢ[ℂ] 𝔟^t_γ(H)` whenever `s = t`. -/
def spectralBarronCastEquiv {s t : ℝ} (hst : s = t) :
    SpectralBarronSpace hm hirr hsq γ hγ s ≃ₗᵢ[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ t where
  toLinearEquiv :=
    { toFun := spectralBarronInclusionCLM hm hirr hsq γ hγ t s hst.ge
      invFun := spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst.le
      left_inv := fun _ ↦ SpectralBarronSpace.ext (by simp)
      right_inv := fun _ ↦ SpectralBarronSpace.ext (by simp)
      map_add' := map_add _
      map_smul' := map_smul _ }
  norm_map' := fun T ↦ by
    change ‖spectralBarronInclusionCLM hm hirr hsq γ hγ t s hst.ge T‖ = ‖T‖
    refine le_antisymm
      (norm_spectralBarronInclusionCLM_apply_le hm hirr hsq γ hγ t s hst.ge T) ?_
    have hback := norm_spectralBarronInclusionCLM_apply_le hm hirr hsq γ hγ s t hst.le
      (spectralBarronInclusionCLM hm hirr hsq γ hγ t s hst.ge T)
    simpa only [show spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst.le
        (spectralBarronInclusionCLM hm hirr hsq γ hγ t s hst.ge T) = T from
      SpectralBarronSpace.ext (by simp)] using hback

@[simp, grind =]
theorem toContinuousLinearMap_spectralBarronCastEquiv {s t : ℝ} (hst : s = t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (spectralBarronCastEquiv hm hirr hsq γ hγ hst T).toContinuousLinearMap =
      T.toContinuousLinearMap := by
  change (spectralBarronInclusionCLM hm hirr hsq γ hγ t s hst.ge T).toContinuousLinearMap =
    T.toContinuousLinearMap
  simp

@[simp, grind =]
theorem fourierSymbol_spectralBarronCastEquiv {s t : ℝ} (hst : s = t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (spectralBarronCastEquiv hm hirr hsq γ hγ hst T).fourierSymbol =
      T.fourierSymbol :=
  SpectralBarronSpace.fourierSymbol_of_invQuantumFourierL1 _ <| by
    rw [toContinuousLinearMap_spectralBarronCastEquiv]
    exact T.invQuantumFourierL1_fourierSymbol

/-- The quantum Laplacian `Δ : 𝔟²_γ(H) →L[ℂ] 𝔟⁰_γ(H)` defined by
`Δ S = ℱ_U⁻¹[-γ(ξ)² ℱ_U(S)]`. -/
def barronLaplacianTwo :
    SpectralBarronSpace hm hirr hsq γ hγ 2 →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ 0 :=
  (quantumLaplacian hm hirr hsq γ hγ 0 le_rfl).comp
    (spectralBarronCastEquiv hm hirr hsq γ hγ
      (by norm_num : (2 : ℝ) = 0 + 2)).toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem barronLaplacianTwo_apply (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    barronLaplacianTwo hm hirr hsq γ hγ S =
      quantumLaplacian hm hirr hsq γ hγ 0 le_rfl
        (spectralBarronCastEquiv hm hirr hsq γ hγ
          (by norm_num : (2 : ℝ) = 0 + 2) S) := by
  simp only [barronLaplacianTwo, ContinuousLinearMap.comp_apply]
  rfl

theorem barronLaplacianTwo_def :
    (barronLaplacianTwo hm hirr hsq γ hγ :
      SpectralBarronSpace hm hirr hsq γ hγ 2 →
        SpectralBarronSpace hm hirr hsq γ hγ 0) =
      fun S ↦ quantumLaplacian hm hirr hsq γ hγ 0 le_rfl
        (spectralBarronCastEquiv hm hirr hsq γ hγ
          (by norm_num : (2 : ℝ) = 0 + 2) S) :=
  funext (barronLaplacianTwo_apply hm hirr hsq γ hγ)

theorem fourierSymbol_barronLaplacianTwo_ae
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    ((barronLaplacianTwo hm hirr hsq γ hγ S).fourierSymbol : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        (-(γ ξ ^ 2 : ℝ) : ℂ) * (S.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  rw [barronLaplacianTwo_apply]
  refine (fourierSymbol_quantumLaplacian_ae hm hirr hsq γ hγ 0 le_rfl
    (spectralBarronCastEquiv hm hirr hsq γ hγ
      (by norm_num : (2 : ℝ) = 0 + 2) S)).mono fun ξ hξ ↦ ?_
  simpa only [fourierSymbol_spectralBarronCastEquiv] using hξ

theorem norm_barronLaplacianTwo_apply_le (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    ‖barronLaplacianTwo hm hirr hsq γ hγ S‖ ≤ ‖S‖ := by
  rw [barronLaplacianTwo_apply]
  exact (norm_quantumLaplacian_apply_le hm hirr hsq γ hγ 0 le_rfl _).trans_eq
    ((spectralBarronCastEquiv hm hirr hsq γ hγ (by norm_num : (2 : ℝ) = 0 + 2)).norm_map S)

/-- The transformer `𝔔_{γ,1} : 𝔟²_γ(H) ≃ₗᵢ[ℂ] 𝔟⁰_γ(H)` mapping `S` to
`ℱ_U⁻¹[(1 + γ(ξ)²) ℱ_U(S)]`. -/
def schrodingerTransformer :
    SpectralBarronSpace hm hirr hsq γ hγ 2 ≃ₗᵢ[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ 0 :=
  (spectralBarronCastEquiv hm hirr hsq γ hγ (by norm_num : (2 : ℝ) = 2 * 1)).trans
    (barronTransformer hm hirr hsq γ hγ 1 zero_le_one)

theorem schrodingerTransformer_def :
    (schrodingerTransformer hm hirr hsq γ hγ :
      SpectralBarronSpace hm hirr hsq γ hγ 2 →
        SpectralBarronSpace hm hirr hsq γ hγ 0) =
      fun S ↦ barronTransformer hm hirr hsq γ hγ 1 zero_le_one
        (spectralBarronCastEquiv hm hirr hsq γ hγ
          (by norm_num : (2 : ℝ) = 2 * 1) S) := by rfl

@[simp, grind =]
theorem schrodingerTransformer_apply (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    schrodingerTransformer hm hirr hsq γ hγ S =
      barronTransformer hm hirr hsq γ hγ 1 zero_le_one
        (spectralBarronCastEquiv hm hirr hsq γ hγ
          (by norm_num : (2 : ℝ) = 2 * 1) S) := by rfl

theorem norm_schrodingerTransformer (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    ‖schrodingerTransformer hm hirr hsq γ hγ S‖ = ‖S‖ :=
  (schrodingerTransformer hm hirr hsq γ hγ).norm_map S

theorem fourierSymbol_schrodingerTransformer_ae
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    ((schrodingerTransformer hm hirr hsq γ hγ S).fourierSymbol : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        ((1 + γ ξ ^ 2 : ℝ) : ℂ) * (S.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  rw [schrodingerTransformer_apply]
  refine (fourierSymbol_barronTransformer hm hirr hsq γ hγ 1 zero_le_one
    (spectralBarronCastEquiv hm hirr hsq γ hγ
      (by norm_num : (2 : ℝ) = 2 * 1) S)).mono fun ξ hξ ↦ ?_
  simpa only [Real.rpow_one, fourierSymbol_spectralBarronCastEquiv] using hξ

/-- Identity `𝔔_{γ,1} S = ℑ S - Δ S` inside `𝔟⁰_γ(H)` for every `S ∈ 𝔟²_γ(H)`. -/
theorem schrodingerTransformer_eq_sub_laplacian
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    schrodingerTransformer hm hirr hsq γ hγ S =
      spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S -
        barronLaplacianTwo hm hirr hsq γ hγ S := by
  apply SpectralBarronSpace.fourierSymbol_injective
  rw [map_sub, fourierSymbol_spectralBarronInclusionCLM, Lp.ext_iff]
  filter_upwards [fourierSymbol_schrodingerTransformer_ae hm hirr hsq γ hγ S,
    Lp.coeFn_sub S.fourierSymbol (barronLaplacianTwo hm hirr hsq γ hγ S).fourierSymbol,
    fourierSymbol_barronLaplacianTwo_ae hm hirr hsq γ hγ S] with ξ h1 h2 h3
  simp only [Pi.sub_apply] at h2
  rw [h1, h2, h3]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  ring

theorem schrodingerTransformer_symm_eq
    (W : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    (schrodingerTransformer hm hirr hsq γ hγ).symm W =
      spectralBarronCastEquiv hm hirr hsq γ hγ (by norm_num : (0 : ℝ) + 2 = 2)
        ((shiftedBarronTransformer hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one).symm W) := by
  apply (schrodingerTransformer hm hirr hsq γ hγ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply SpectralBarronSpace.fourierSymbol_injective
  rw [Lp.ext_iff]
  filter_upwards [fourierSymbol_schrodingerTransformer_ae hm hirr hsq γ hγ _,
    fourierSymbol_shiftedBarronTransformer_symm
      hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one W] with ξ h1 h2
  rw [h1, fourierSymbol_spectralBarronCastEquiv, h2, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity : 1 + γ ξ ^ 2 ≠ 0), Complex.ofReal_one, one_mul]

theorem inclusion_schrodingerTransformer_symm
    (W : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num)
        ((schrodingerTransformer hm hirr hsq γ hγ).symm W) =
      shiftedBarronResolvent hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one W := by
  apply SpectralBarronSpace.toContinuousLinearMap_injective
  rw [toContinuousLinearMap_spectralBarronInclusionCLM, schrodingerTransformer_symm_eq,
    toContinuousLinearMap_spectralBarronCastEquiv, toContinuousLinearMap_shiftedBarronResolvent]

end OrderTwoOperators

/-! ### 2. Open Unit Ball `𝔘₀`, Schrödinger Operator `ℑ - Δ + V`, and Fixed-Point Map `𝔈` -/

section OpenUnitBall

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ)

/-- The open unit ball `𝔘₀ = {V ∈ 𝔟⁰_γ(H) : ‖V‖_{𝔟⁰} < 1}` (`qBarron_spaces.tex:397-398`)
in `𝔟⁰_γ(H)`. -/
def barronOpenUnitBall : Set (SpectralBarronSpace hm hirr hsq γ hγ 0) :=
  Metric.ball 0 1

theorem barronOpenUnitBall_def :
    barronOpenUnitBall hm hirr hsq γ hγ = Metric.ball 0 1 := by rfl

@[simp, grind =]
theorem mem_barronOpenUnitBall_iff (V : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    V ∈ barronOpenUnitBall hm hirr hsq γ hγ ↔ ‖V‖ < 1 :=
  mem_ball_zero_iff

theorem isOpen_barronOpenUnitBall :
    IsOpen (barronOpenUnitBall hm hirr hsq γ hγ) :=
  Metric.isOpen_ball

end OpenUnitBall

section SchrodingerEquation

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ)

/-- Continuous linear map `S ↦ V ∘L S` of left multiplication by `V ∈ 𝔟⁰_γ(H)` on `𝔟⁰_γ(H)`. -/
def barronZeroLeftMulCLM (V : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    SpectralBarronSpace hm hirr hsq γ hγ 0 →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ 0 :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ spectralBarronZeroMul hm hirr hsq γ hγ V S
      map_add' := fun S₁ S₂ ↦ SpectralBarronSpace.ext <| by
        simp only [toContinuousLinearMap_spectralBarronZeroMul,
          SpectralBarronSpace.toContinuousLinearMap_add, ContinuousLinearMap.comp_add]
      map_smul' := fun c S ↦ SpectralBarronSpace.ext <| by
        simp only [toContinuousLinearMap_spectralBarronZeroMul,
          SpectralBarronSpace.toContinuousLinearMap_smul, ContinuousLinearMap.comp_smul,
          RingHom.id_apply] }
    ‖V‖ fun S ↦ norm_spectralBarronZeroMul_le hm hirr hsq γ hγ V S

theorem barronZeroLeftMulCLM_def (V : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    (barronZeroLeftMulCLM hm hirr hsq γ hγ V :
      SpectralBarronSpace hm hirr hsq γ hγ 0 →
        SpectralBarronSpace hm hirr hsq γ hγ 0) =
      fun S ↦ spectralBarronZeroMul hm hirr hsq γ hγ V S := by rfl

@[simp, grind =]
theorem barronZeroLeftMulCLM_apply (V S : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    barronZeroLeftMulCLM hm hirr hsq γ hγ V S =
      spectralBarronZeroMul hm hirr hsq γ hγ V S := by rfl

/-- The Schrödinger-type operator `ℑ - Δ + V : 𝔟²_γ(H) →L[ℂ] 𝔟⁰_γ(H)` acting by
`S ↦ S - Δ S + V ∘L S` (`qBarron_spaces.tex:389-395`). -/
def schrodingerOperator (V : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    SpectralBarronSpace hm hirr hsq γ hγ 2 →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ 0 :=
  spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) -
    barronLaplacianTwo hm hirr hsq γ hγ +
    (barronZeroLeftMulCLM hm hirr hsq γ hγ V).comp
      (spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num))

theorem schrodingerOperator_def (V : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    (schrodingerOperator hm hirr hsq γ hγ V :
      SpectralBarronSpace hm hirr hsq γ hγ 2 →
        SpectralBarronSpace hm hirr hsq γ hγ 0) =
      fun S ↦ spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S -
        barronLaplacianTwo hm hirr hsq γ hγ S +
        spectralBarronZeroMul hm hirr hsq γ hγ V
          (spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S) := by rfl

@[simp, grind =]
theorem schrodingerOperator_apply (V : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    schrodingerOperator hm hirr hsq γ hγ V S =
      spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S -
        barronLaplacianTwo hm hirr hsq γ hγ S +
        spectralBarronZeroMul hm hirr hsq γ hγ V
          (spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S) := by rfl

theorem toContinuousLinearMap_schrodingerOperator
    (V : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    (schrodingerOperator hm hirr hsq γ hγ V S).toContinuousLinearMap =
      S.toContinuousLinearMap -
        (barronLaplacianTwo hm hirr hsq γ hγ S).toContinuousLinearMap +
        V.toContinuousLinearMap.comp S.toContinuousLinearMap := by
  simp only [schrodingerOperator_apply, SpectralBarronSpace.toContinuousLinearMap_add,
    SpectralBarronSpace.toContinuousLinearMap_sub, toContinuousLinearMap_spectralBarronInclusionCLM,
    toContinuousLinearMap_spectralBarronZeroMul]

/-- Equivalent form `schrodingerOperator V S = 𝔔_{γ,1} S + V S` in `𝔟⁰_γ(H)`. -/
theorem schrodingerOperator_eq_transformer_add
    (V : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    schrodingerOperator hm hirr hsq γ hγ V S =
      schrodingerTransformer hm hirr hsq γ hγ S +
        spectralBarronZeroMul hm hirr hsq γ hγ V
          (spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S) := by
  rw [schrodingerOperator_apply, schrodingerTransformer_eq_sub_laplacian]

/-- An operator `S ∈ 𝔟²_γ(H)` solves the Schrödinger-type equation `(ℑ - Δ + V) S = T` in
`𝔟⁰_γ(H)`. -/
def IsSchrodingerSolution (V T : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) : Prop :=
  schrodingerOperator hm hirr hsq γ hγ V S = T

theorem isSchrodingerSolution_def (V T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    IsSchrodingerSolution hm hirr hsq γ hγ V T =
      fun S ↦ schrodingerOperator hm hirr hsq γ hγ V S = T := by rfl

@[simp, grind =]
theorem isSchrodingerSolution_iff (V T : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    IsSchrodingerSolution hm hirr hsq γ hγ V T S ↔
      schrodingerOperator hm hirr hsq γ hγ V S = T := by rfl

theorem isSchrodingerSolution_iff_toContinuousLinearMap
    (V T : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    IsSchrodingerSolution hm hirr hsq γ hγ V T S ↔
      S.toContinuousLinearMap -
          (barronLaplacianTwo hm hirr hsq γ hγ S).toContinuousLinearMap +
          V.toContinuousLinearMap.comp S.toContinuousLinearMap =
        T.toContinuousLinearMap := by
  rw [isSchrodingerSolution_iff, ← SpectralBarronSpace.toContinuousLinearMap_inj,
    toContinuousLinearMap_schrodingerOperator]

theorem isSchrodingerSolution_iff_transformer
    (V T : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    IsSchrodingerSolution hm hirr hsq γ hγ V T S ↔
      schrodingerTransformer hm hirr hsq γ hγ S =
        -spectralBarronZeroMul hm hirr hsq γ hγ V
            (spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S) +
          T := by
  rw [isSchrodingerSolution_iff, schrodingerOperator_eq_transformer_add]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- The fixed-point self-map `𝔈 : 𝔟⁰_γ(H) → 𝔟⁰_γ(H)` defined by
`𝔈 S = 𝔔_{γ,1}⁻¹(-V S + T)` (`qBarron_spaces.tex:415-418`). -/
def schrodingerFixedPtMap (V T : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    SpectralBarronSpace hm hirr hsq γ hγ 0 :=
  shiftedBarronResolvent hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one
    (-spectralBarronZeroMul hm hirr hsq γ hγ V S + T)

theorem schrodingerFixedPtMap_def (V T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    schrodingerFixedPtMap hm hirr hsq γ hγ V T =
      fun S ↦ shiftedBarronResolvent hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one
        (-spectralBarronZeroMul hm hirr hsq γ hγ V S + T) := by rfl

@[simp, grind =]
theorem schrodingerFixedPtMap_apply (V T S : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    schrodingerFixedPtMap hm hirr hsq γ hγ V T S =
      shiftedBarronResolvent hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one
        (-spectralBarronZeroMul hm hirr hsq γ hγ V S + T) := by rfl

/-- Lipschitz bound `‖𝔈 X - 𝔈 Y‖ ≤ ‖V‖ * ‖X - Y‖` on `𝔟⁰_γ(H)`. -/
theorem norm_schrodingerFixedPtMap_sub_le (V T X Y : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    ‖schrodingerFixedPtMap hm hirr hsq γ hγ V T X -
        schrodingerFixedPtMap hm hirr hsq γ hγ V T Y‖ ≤
      ‖V‖ * ‖X - Y‖ := by
  have hsub :
      (-spectralBarronZeroMul hm hirr hsq γ hγ V X + T) -
          (-spectralBarronZeroMul hm hirr hsq γ hγ V Y + T) =
        -spectralBarronZeroMul hm hirr hsq γ hγ V (X - Y) := by
    rw [← barronZeroLeftMulCLM_apply, ← barronZeroLeftMulCLM_apply,
      ← barronZeroLeftMulCLM_apply, map_sub]
    abel
  rw [schrodingerFixedPtMap_apply, schrodingerFixedPtMap_apply, ← map_sub, hsub]
  refine (norm_shiftedBarronResolvent_apply_le hm hirr hsq γ hγ 0 le_rfl 1
    zero_lt_one _).trans ?_
  rw [div_one, one_mul, norm_neg]
  exact norm_spectralBarronZeroMul_le hm hirr hsq γ hγ V (X - Y)

/-- When `V ∈ 𝔘₀` (`‖V‖ < 1`), the fixed-point map `𝔈` is a contraction on `𝔟⁰_γ(H)`. -/
theorem isContractionMap_schrodingerFixedPtMap
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    IsContractionMap (schrodingerFixedPtMap hm hirr hsq γ hγ V T) := by
  rw [mem_barronOpenUnitBall_iff] at hV
  exact IsContractionMap.of_norm_sub_le_mul hV
    (norm_schrodingerFixedPtMap_sub_le hm hirr hsq γ hγ V T)

theorem isSchrodingerSolution_iff_inclusion_fixedPt
    (V T : SpectralBarronSpace hm hirr hsq γ hγ 0)
    (S : SpectralBarronSpace hm hirr hsq γ hγ 2) :
    IsSchrodingerSolution hm hirr hsq γ hγ V T S ↔
      S = (schrodingerTransformer hm hirr hsq γ hγ).symm
        (-spectralBarronZeroMul hm hirr hsq γ hγ V
            (spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S) +
          T) := by
  rw [isSchrodingerSolution_iff_transformer,
    (schrodingerTransformer hm hirr hsq γ hγ).eq_symm_apply]

private lemma norm_le_of_isSchrodingerSolution
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    {T : SpectralBarronSpace hm hirr hsq γ hγ 0}
    {S : SpectralBarronSpace hm hirr hsq γ hγ 2}
    (hS : IsSchrodingerSolution hm hirr hsq γ hγ V T S) :
    ‖S‖ ≤ (1 - ‖V‖)⁻¹ * ‖T‖ := by
  have hV_lt : ‖V‖ < 1 := (mem_barronOpenUnitBall_iff hm hirr hsq γ hγ V).mp hV
  have hone_sub_pos : 0 < 1 - ‖V‖ := sub_pos.mpr hV_lt
  let inclS : SpectralBarronSpace hm hirr hsq γ hγ 0 :=
    spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S
  let prodS : SpectralBarronSpace hm hirr hsq γ hγ 0 :=
    spectralBarronZeroMul hm hirr hsq γ hγ V inclS
  have hstep1 : ‖S‖ = ‖-prodS + T‖ := by
    rw [← norm_schrodingerTransformer hm hirr hsq γ hγ S,
      (isSchrodingerSolution_iff_transformer hm hirr hsq γ hγ V T S).mp hS]
  have htri : ‖-prodS + T‖ ≤ ‖prodS‖ + ‖T‖ := by
    simpa only [norm_neg] using norm_add_le (-prodS) T
  have hmul_bd : ‖prodS‖ ≤ ‖V‖ * ‖inclS‖ :=
    norm_spectralBarronZeroMul_le hm hirr hsq γ hγ V inclS
  have hincl_bd : ‖inclS‖ ≤ ‖S‖ :=
    norm_spectralBarronInclusionCLM_apply_le hm hirr hsq γ hγ 0 2 (by norm_num) S
  have hV_incl : ‖V‖ * ‖inclS‖ ≤ ‖V‖ * ‖S‖ :=
    mul_le_mul_of_nonneg_left hincl_bd (norm_nonneg V)
  have hmul : (1 - ‖V‖) * ‖S‖ ≤ ‖T‖ := by linarith
  exact (le_inv_mul_iff₀ hone_sub_pos).mpr hmul

/-- **Theorem 4.1 (`qBarron_spaces.tex:400-439`, unique solvability and a priori estimate)**:
for every `V ∈ 𝔘₀` and `T ∈ 𝔟⁰_γ(H)`, the equation `(ℑ - Δ + V) S = T` admits a unique solution
`S_* ∈ 𝔟²_γ(H)`, and this solution satisfies
`‖S_*‖_{𝔟²} ≤ (1 - ‖V‖_{𝔟⁰})⁻¹ * ‖T‖_{𝔟⁰}`. -/
theorem schrodinger_existsUnique_solution
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    (∃! S : SpectralBarronSpace hm hirr hsq γ hγ 2,
      IsSchrodingerSolution hm hirr hsq γ hγ V T S) ∧
    ∀ S : SpectralBarronSpace hm hirr hsq γ hγ 2,
      IsSchrodingerSolution hm hirr hsq γ hγ V T S →
      ‖S‖ ≤ (1 - ‖V‖)⁻¹ * ‖T‖ := by
  refine ⟨?_, fun S hS ↦ norm_le_of_isSchrodingerSolution hm hirr hsq γ hγ hV hS⟩
  have _ : Nonempty (SpectralBarronSpace hm hirr hsq γ hγ 0) := ⟨0⟩
  obtain ⟨S₀, hS₀_fix, hS₀_uniq⟩ := banach_contraction_principle_eq
    (isContractionMap_schrodingerFixedPtMap hm hirr hsq γ hγ hV T)
  let S_star : SpectralBarronSpace hm hirr hsq γ hγ 2 :=
    (schrodingerTransformer hm hirr hsq γ hγ).symm
      (-spectralBarronZeroMul hm hirr hsq γ hγ V S₀ + T)
  have hS_star_incl :
      spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S_star = S₀ := by
    change spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num)
        ((schrodingerTransformer hm hirr hsq γ hγ).symm _) = S₀
    rw [inclusion_schrodingerTransformer_symm]
    exact hS₀_fix.symm
  have hS_star_sol : IsSchrodingerSolution hm hirr hsq γ hγ V T S_star := by
    rw [isSchrodingerSolution_iff_inclusion_fixedPt, hS_star_incl]
  refine ⟨S_star, hS_star_sol, fun S' hS'_sol ↦ ?_⟩
  have hS'_eq := (isSchrodingerSolution_iff_inclusion_fixedPt
    hm hirr hsq γ hγ V T S').mp hS'_sol
  have hS'_incl :
      spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S' =
        schrodingerFixedPtMap hm hirr hsq γ hγ V T
          (spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S') := by
    conv_lhs => rw [hS'_eq]
    rw [inclusion_schrodingerTransformer_symm, schrodingerFixedPtMap_apply]
  have huniq0 :
      spectralBarronInclusionCLM hm hirr hsq γ hγ 0 2 (by norm_num) S' = S₀ :=
    hS₀_uniq _ hS'_incl
  exact spectralBarronInclusionCLM_injective hm hirr hsq γ hγ 0 2 (by norm_num)
    (huniq0.trans hS_star_incl.symm)

/-- The unique solution `S_* ∈ 𝔟²_γ(H)` to `(ℑ - Δ + V) S = T` for `V ∈ 𝔘₀` and
`T ∈ 𝔟⁰_γ(H)`. -/
def schrodingerSolution
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    SpectralBarronSpace hm hirr hsq γ hγ 2 :=
  (schrodinger_existsUnique_solution hm hirr hsq γ hγ hV T).1.choose

theorem isSchrodingerSolution_schrodingerSolution
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    IsSchrodingerSolution hm hirr hsq γ hγ V T
      (schrodingerSolution hm hirr hsq γ hγ hV T) :=
  (schrodinger_existsUnique_solution hm hirr hsq γ hγ hV T).1.choose_spec.1

theorem norm_schrodingerSolution_le
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    ‖schrodingerSolution hm hirr hsq γ hγ hV T‖ ≤ (1 - ‖V‖)⁻¹ * ‖T‖ :=
  (schrodinger_existsUnique_solution hm hirr hsq γ hγ hV T).2 _
    (isSchrodingerSolution_schrodingerSolution hm hirr hsq γ hγ hV T)

theorem eq_schrodingerSolution_of_isSchrodingerSolution
    {V : SpectralBarronSpace hm hirr hsq γ hγ 0}
    (hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ)
    {T : SpectralBarronSpace hm hirr hsq γ hγ 0}
    {S : SpectralBarronSpace hm hirr hsq γ hγ 2}
    (hS : IsSchrodingerSolution hm hirr hsq γ hγ V T S) :
    S = schrodingerSolution hm hirr hsq γ hγ hV T :=
  (schrodinger_existsUnique_solution hm hirr hsq γ hγ hV T).1.choose_spec.2 S hS

end SchrodingerEquation

/-! ### 3. Non-Degenerate Clock-and-Shift Weyl Intended-Domain Witness -/

section ClockShiftWitness

/-- A non-constant, strictly positive, inversion-symmetric, subadditive weight on
`PontryaginDual QuantumHarmonic.FiniteWeylPhase`, taking value `1` at `1` and `2` elsewhere. -/
def clockShiftSubadditiveWeight
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) : ℝ :=
  Set.indicator {1} (fun _ ↦ (-1 : ℝ)) ξ + 2

theorem clockShiftSubadditiveWeight_def :
    clockShiftSubadditiveWeight =
      fun ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦
        Set.indicator {1} (fun _ ↦ (-1 : ℝ)) ξ + 2 := by rfl

@[simp, grind =]
theorem clockShiftSubadditiveWeight_apply
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    clockShiftSubadditiveWeight ξ = Set.indicator {1} (fun _ ↦ (-1 : ℝ)) ξ + 2 := by rfl

/-- `clockShiftSubadditiveWeight` is a measurable strictly positive Barron weight. -/
theorem isBarronWeight_clockShiftSubadditiveWeight :
    IsBarronWeight clockShiftSubadditiveWeight := by
  refine ⟨?_, fun ξ ↦ ?_⟩
  · have hmeas : MeasurableSet ({1} : Set (PontryaginDual QuantumHarmonic.FiniteWeylPhase)) :=
      measurableSet_singleton_pontryaginDual_clockShift 1
    rw [clockShiftSubadditiveWeight_def]
    exact (measurable_const.indicator hmeas).add measurable_const
  · rw [clockShiftSubadditiveWeight_apply]
    by_cases h : ξ = 1
    · subst h; norm_num
    · rw [Set.indicator_of_notMem (by simp [h])]; norm_num

/-- `clockShiftSubadditiveWeight` is multiplicative-subadditive and inversion-symmetric
(`IsMulSubadditiveSymmetricWeight`). -/
theorem isMulSubadditiveSymmetricWeight_clockShiftSubadditiveWeight :
    IsMulSubadditiveSymmetricWeight clockShiftSubadditiveWeight := by
  refine ⟨fun ξ ↦ isBarronWeight_clockShiftSubadditiveWeight.pos ξ, fun ξ ↦ ?_, fun ξ η ↦ ?_⟩
  · by_cases h : ξ = 1
    · subst h; simp [clockShiftSubadditiveWeight_apply]
    · have hi : ξ⁻¹ ≠ 1 := by simp [h]
      simp only [clockShiftSubadditiveWeight_apply]
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hi),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h)]
  · have hbd1 : ∀ x : PontryaginDual QuantumHarmonic.FiniteWeylPhase,
        clockShiftSubadditiveWeight x ≤ 2 := fun x ↦ by
      rw [clockShiftSubadditiveWeight_apply]
      by_cases hx : x = 1
      · subst hx; norm_num
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]; norm_num
    have hbd2 : ∀ x : PontryaginDual QuantumHarmonic.FiniteWeylPhase,
        1 ≤ clockShiftSubadditiveWeight x := fun x ↦ by
      rw [clockShiftSubadditiveWeight_apply]
      by_cases hx : x = 1
      · subst hx; norm_num
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]; norm_num
    linarith [hbd1 (ξ * η), hbd2 ξ, hbd2 η]

/-- **Joint Intended-Domain Non-Vacuity Witness (Sections 3–4):** On the non-commutative
discrete clock-and-shift Weyl phase space `QuantumHarmonic.FiniteWeylPhase` (`(ZMod 3)^2` acting
on `EuclideanSpace ℂ (ZMod 3)` via `clockShiftOp`) with the non-constant subadditive weight
`clockShiftSubadditiveWeight`, nonzero potential `V = (1 / 2) • dualOp ξ₁ ∈ 𝔘₀` (`‖V‖ = 1 / 2`),
and nonzero source `T = dualOp ξ₂ ∈ 𝔟⁰` (`‖T‖ = 1`), the Schrödinger-type equation
`(ℑ - Δ + V) S = T` has a unique nonzero solution `S_* ∈ 𝔟²` with `‖S_*‖ ≤ 2`, jointly inhabiting
the composition algebra `spectralBarronComp` and the Sobolev-to-Barron embedding
`quantumSobolevToBarronCLM` on the same phase space. -/
theorem clockShiftSchrodinger_joint_witness :
    let hm := QuantumHarmonic.isHeisenbergMultiplier_clockShift
    let hirr := QuantumHarmonic.isTopIrreducible_clockShift
    let hsq := QuantumHarmonic.isSquareIntegrableProjRep_clockShift
    let γ := clockShiftSubadditiveWeight
    let hγ := isBarronWeight_clockShiftSubadditiveWeight
    let hγ_sub := isMulSubadditiveSymmetricWeight_clockShiftSubadditiveWeight.mul_le
    let ξ₁ := hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)))
    let ξ₂ := hm.symplecticEquiv (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)))
    let V : SpectralBarronSpace hm hirr hsq γ hγ 0 := (1 / 2 : ℂ) • clockShiftBarron ξ₁ γ hγ 0
    let T : SpectralBarronSpace hm hirr hsq γ hγ 0 := clockShiftBarron ξ₂ γ hγ 0
    V ≠ 0 ∧ T ≠ 0 ∧ ‖V‖ = 1 / 2 ∧ ‖T‖ = 1 ∧
      (∃ h_wt : MemLp
          (fun ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦
            (1 + γ ξ ^ 2) ^ (((2 : ℝ) - 3) / 2))
          2 (hm.plancherelMeasure hirr hsq),
        ∃ T_sob : QuantumSobolevSpace hm hirr hsq γ hγ 3,
          T_sob ≠ 0 ∧
            ‖quantumSobolevToBarronCLM hm hirr hsq γ hγ 2 3 (by norm_num) h_wt T_sob‖ ≤
              (∫ ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase,
                (1 + γ ξ ^ 2) ^ ((2 : ℝ) - 3)
                ∂(hm.plancherelMeasure hirr hsq)) ^ (1 / 2 : ℝ) * ‖T_sob‖) ∧
      ∃ hV : V ∈ barronOpenUnitBall hm hirr hsq γ hγ,
        let S_star := schrodingerSolution hm hirr hsq γ hγ hV T
        S_star ≠ 0 ∧
          IsSchrodingerSolution hm hirr hsq γ hγ V T S_star ∧
          ‖S_star‖ ≤ 2 ∧
          ‖spectralBarronComp hm hirr hsq γ hγ 2 (by norm_num) hγ_sub S_star S_star‖ ≤
            (2 : ℝ) ^ ((2 : ℝ) / 2) * ‖S_star‖ * ‖S_star‖ := by
  intro hm hirr hsq γ hγ hγ_sub ξ₁ ξ₂ V T
  have _ : IsFiniteMeasure clockShiftDualMeasure := isFiniteMeasure_clockShiftDualMeasure
  have hV_norm : ‖V‖ = 1 / 2 := by
    dsimp only [V]
    rw [norm_smul, norm_clockShiftBarron, zero_div, Real.rpow_zero, mul_one]
    norm_num
  have hT_norm : ‖T‖ = 1 := by
    dsimp only [T]
    rw [norm_clockShiftBarron, zero_div, Real.rpow_zero]
  have hV_ne : V ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hV_norm
    norm_num at hV_norm
  have hT_ne : T ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hT_norm
    norm_num at hT_norm
  have h_wt : MemLp
      (fun ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦
        (1 + γ ξ ^ 2) ^ (((2 : ℝ) - 3) / 2))
      2 (hm.plancherelMeasure hirr hsq) := by
    have hmeas : Measurable (fun ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦
        (1 + γ ξ ^ 2) ^ (((2 : ℝ) - 3) / 2)) :=
      ((hγ.measurable.pow_const 2).const_add 1).pow_const _
    refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (γ ξ)]) (by norm_num)
  have h_one_mem : MemLp (fun _ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦ (1 : ℂ)) 2
      (hm.plancherelMeasure hirr hsq) :=
    MemLp.of_bound continuous_const.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  let ψ_sob : Lp ℂ 2 (hm.plancherelMeasure hirr hsq) :=
    h_one_mem.toLp (fun _ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦ (1 : ℂ))
  have hψ_sob_ne : ψ_sob ≠ 0 := by
    intro h0
    have h1 : (ψ_sob : PontryaginDual QuantumHarmonic.FiniteWeylPhase → ℂ) =ᵐ[
        hm.plancherelMeasure hirr hsq] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 (hm.plancherelMeasure hirr hsq)
    have hae : (fun _ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦ (1 : ℂ)) =ᵐ[
        hm.plancherelMeasure hirr hsq] 0 :=
      h_one_mem.coeFn_toLp.symm.trans h1
    have hzero : clockShiftDualMeasure {(1 : PontryaginDual QuantumHarmonic.FiniteWeylPhase)} = 0 :=
      measure_mono_null (fun x _ ↦ by simp) hae
    have hpos := clockShiftDualMeasure_real_singleton_pos 1
    rw [Measure.real, hzero, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  let T_sob := (quantumSobolevEquivL2 hm hirr hsq γ hγ 3 (by norm_num)).symm ψ_sob
  have hT_sob_ne : T_sob ≠ 0 := fun h0 ↦ hψ_sob_ne <| by
    have h1 := congrArg (quantumSobolevEquivL2 hm hirr hsq γ hγ 3 (by norm_num)) h0
    simpa only [T_sob, LinearIsometryEquiv.apply_symm_apply, map_zero] using h1
  have hV_ball : V ∈ barronOpenUnitBall hm hirr hsq γ hγ := by
    rw [mem_barronOpenUnitBall_iff, hV_norm]
    norm_num
  refine ⟨hV_ne, hT_ne, hV_norm, hT_norm, ⟨h_wt, T_sob, hT_sob_ne,
    norm_quantumSobolevToBarronCLM_apply_le hm hirr hsq γ hγ 2 3 (by norm_num) h_wt T_sob⟩,
    hV_ball, ?_⟩
  intro S_star
  have hsol := isSchrodingerSolution_schrodingerSolution hm hirr hsq γ hγ hV_ball T
  have hS_ne : S_star ≠ 0 := by
    intro h0
    have hzero_sol : schrodingerOperator hm hirr hsq γ hγ V S_star = 0 := by
      rw [h0, map_zero]
    rw [isSchrodingerSolution_iff] at hsol
    exact hT_ne (hsol.symm.trans hzero_sol)
  have hbd := norm_schrodingerSolution_le hm hirr hsq γ hγ hV_ball T
  rw [hV_norm, hT_norm] at hbd
  norm_num at hbd
  exact ⟨hS_ne, hsol, hbd,
    norm_spectralBarronComp_le hm hirr hsq γ hγ 2 (by norm_num) hγ_sub S_star S_star⟩

end ClockShiftWitness

end Papers.arxiv_2509_14676

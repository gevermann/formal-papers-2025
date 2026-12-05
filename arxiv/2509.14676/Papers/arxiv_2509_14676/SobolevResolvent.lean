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

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Quantum Sobolev Spaces, Sobolev–Barron Embedding, Laplacian, and Resolvent

Formalization of Section 3 (Theorems 3.9 and 3.10) of Yaogan Mensah, "Spectral Barron spaces
arising from quantum harmonic analysis" (`arXiv:2509.14676`), on the canonical
`PaperLib.Analysis.Fourier.QuantumHarmonic` stack.

## Source correspondence

* Section 3, Quantum Sobolev space and Theorem 3.9 (`qBarron_spaces.tex:338-359`):
  `MemQuantumSobolev`, `QuantumSobolevSpace`, `quantumSobolevEquivL2`,
  `quantumSobolevSpace_completeSpace`, `memSpectralBarron_of_memQuantumSobolev`,
  `quantumSobolevToBarronCLM`, `norm_quantumSobolevToBarronCLM_apply_le`,
  `norm_quantumSobolevToBarronCLM_le`.
* Section 3, Quantum Laplacian, shifted transformer, and Theorem 3.10
  (`qBarron_spaces.tex:363-381`): `quantumLaplacian`, `shiftedBarronTransformer`,
  `shiftedBarronTransformer_eq_sub_laplacian`, `shiftedBarronResolvent`,
  `norm_shiftedBarronResolvent_apply_le`, `norm_shiftedBarronResolvent_le`.

## Formalization Notes

None for Theorems 3.9 and 3.10 (`qBarron_spaces.tex:338-381`).
-/

public section
noncomputable section

namespace Papers.arxiv_2509_14676

open Filter MeasureTheory Set Topology
open TauCeti (SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic

/-! ### 1. Quantum Sobolev Space `ℌ^s_γ` and Continuous Embedding (Theorem 3.9) -/

section QuantumSobolev

private lemma norm_Lp_two_eq_sqrt_integral {K : Type*} [MeasurableSpace K] {ν : Measure K}
    {𝕜 : Type*} [RCLike 𝕜] (ψ : Lp 𝕜 2 ν) :
    ‖ψ‖ = (∫ ξ : K, ‖(ψ : K → 𝕜) ξ‖ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  have hsq : ‖ψ‖ ^ 2 = ∫ ξ : K, ‖(ψ : K → 𝕜) ξ‖ ^ 2 ∂ν := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜) ψ, MeasureTheory.L2.inner_def]
    change (RCLike.reCLM (K := 𝕜)) (∫ a : K, ⟪(ψ : K → 𝕜) a, (ψ : K → 𝕜) a⟫_𝕜 ∂ν) = _
    rw [← (RCLike.reCLM (K := 𝕜)).integral_comp_comm (MeasureTheory.L2.integrable_inner ψ ψ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change RCLike.re ⟪(ψ : K → 𝕜) ξ, (ψ : K → 𝕜) ξ⟫_𝕜 = ‖(ψ : K → 𝕜) ξ‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [← hsq, ← Real.rpow_natCast ‖ψ‖ 2, ← Real.rpow_mul (norm_nonneg ψ)]
  norm_num

private lemma norm_invWeight_toLp {K : Type*} [MeasurableSpace K] {ν : Measure K}
    (γ : K → ℝ) {s t : ℝ} (h_wt : MemLp (fun ξ : K ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2 ν) :
    ‖h_wt.toLp (fun ξ : K ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2))‖ =
      (∫ ξ : K, (1 + γ ξ ^ 2) ^ (s - t) ∂ν) ^ (1 / 2 : ℝ) := by
  rw [norm_Lp_two_eq_sqrt_integral]
  congr 1
  refine integral_congr_ae (h_wt.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast ((1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma memLp_neg_weight_mul_L2 {K : Type*} [MeasurableSpace K] {ν : Measure K}
    (γ : K → ℝ) (hγ : IsBarronWeight γ) {s : ℝ} (hs : 0 ≤ s) (ψ : Lp ℂ 2 ν) :
    MemLp (fun ξ : K ↦ (barronSymbolWeight γ (-s) ξ : ℂ) * (ψ : K → ℂ) ξ) 2 ν := by
  refine (Lp.memLp ψ).of_le ((hγ.aestronglyMeasurable_barronSymbolWeight_complex (-s)).mul
    (Lp.aestronglyMeasurable ψ)) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ (-s) ξ)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (barronSymbolWeight_le_one_of_nonpos γ (neg_nonpos.mpr hs) ξ)

section MemQuantumSobolevDef

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (s : ℝ)

/-- An operator `T : H →L[ℂ] H` belongs to the quantum Sobolev space `ℌ^s_γ`
(`qBarron_spaces.tex:338-341`) if `T` is Hilbert–Schmidt (`T ∈ S²(H)`) and
`(1 + γ ξ ^ 2) ^ (s / 2) * ℱ_U(T)(ξ)` lies in `L²(PontryaginDual G, hm.plancherelMeasure ...)`.
-/
def MemQuantumSobolev (T : H →L[ℂ] H) : Prop :=
  ∃ T₂ : SchattenEnd ℂ H 2 one_le_two,
    T₂.toContinuousLinearMap = T ∧
      MemLp (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ s ξ : ℂ) *
        (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂ :
          PontryaginDual G → ℂ) ξ) 2 (hm.plancherelMeasure hirr hsq)

theorem memQuantumSobolev_def : MemQuantumSobolev hm hirr hsq γ s = fun T ↦
    ∃ T₂ : SchattenEnd ℂ H 2 one_le_two,
      T₂.toContinuousLinearMap = T ∧
        MemLp (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ s ξ : ℂ) *
          (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂ :
            PontryaginDual G → ℂ) ξ) 2 (hm.plancherelMeasure hirr hsq) := by
  rfl

@[simp, grind =]
theorem memQuantumSobolev_iff (T : H →L[ℂ] H) :
    MemQuantumSobolev hm hirr hsq γ s T ↔
      ∃ T₂ : SchattenEnd ℂ H 2 one_le_two,
        T₂.toContinuousLinearMap = T ∧
          MemLp (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ s ξ : ℂ) *
            (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂ :
              PontryaginDual G → ℂ) ξ) 2 (hm.plancherelMeasure hirr hsq) := by
  rfl

end MemQuantumSobolevDef

section MemQuantumSobolevOps

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  {hm : hU.IsHeisenbergMultiplier} {hirr : QuantumHarmonic.IsTopIrreducible U}
  {hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ}
  {γ : PontryaginDual G → ℝ} {s : ℝ}

theorem memQuantumSobolev_zero : MemQuantumSobolev hm hirr hsq γ s 0 := by
  refine ⟨0, rfl, MemLp.ae_eq ?_ (MemLp.zero (p := 2) (μ := hm.plancherelMeasure hirr hsq))⟩
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (hm.plancherelMeasure hirr hsq)] with ξ hξ
  simp only [hξ, Pi.zero_apply, mul_zero]

theorem MemQuantumSobolev.add {S T : H →L[ℂ] H}
    (hS : MemQuantumSobolev hm hirr hsq γ s S) (hT : MemQuantumSobolev hm hirr hsq γ s T) :
    MemQuantumSobolev hm hirr hsq γ s (S + T) := by
  rcases hS with ⟨S₂, rfl, hS_lp⟩
  rcases hT with ⟨T₂, rfl, hT_lp⟩
  refine ⟨S₂ + T₂, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add S₂ T₂,
    MemLp.ae_eq ?_ (hS_lp.add hT_lp)⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq S₂)
    (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂)] with ξ hξ
  simp only [Pi.add_apply] at hξ ⊢
  rw [hξ, mul_add]

theorem MemQuantumSobolev.neg {T : H →L[ℂ] H} (hT : MemQuantumSobolev hm hirr hsq γ s T) :
    MemQuantumSobolev hm hirr hsq γ s (-T) := by
  rcases hT with ⟨T₂, rfl, hT_lp⟩
  refine ⟨-T₂, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_neg T₂,
    MemLp.ae_eq ?_ hT_lp.neg⟩
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂)]
    with ξ hξ
  simp only [Pi.neg_apply] at hξ ⊢
  rw [hξ, mul_neg]

theorem MemQuantumSobolev.sub {S T : H →L[ℂ] H}
    (hS : MemQuantumSobolev hm hirr hsq γ s S) (hT : MemQuantumSobolev hm hirr hsq γ s T) :
    MemQuantumSobolev hm hirr hsq γ s (S - T) :=
  sub_eq_add_neg S T ▸ hS.add hT.neg

theorem MemQuantumSobolev.smul (c : ℂ) {T : H →L[ℂ] H}
    (hT : MemQuantumSobolev hm hirr hsq γ s T) : MemQuantumSobolev hm hirr hsq γ s (c • T) := by
  rcases hT with ⟨T₂, rfl, hT_lp⟩
  refine ⟨c • T₂, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul c T₂,
    MemLp.ae_eq ?_ (hT_lp.const_smul c)⟩
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂)]
    with ξ hξ
  simp only [Pi.smul_apply, smul_eq_mul] at hξ ⊢
  rw [hξ]
  ring

theorem MemQuantumSobolev.of_le {t : ℝ} (hst : s ≤ t) (hγ : IsBarronWeight γ) {T : H →L[ℂ] H}
    (hT : MemQuantumSobolev hm hirr hsq γ t T) : MemQuantumSobolev hm hirr hsq γ s T := by
  rcases hT with ⟨T₂, hT_eq, hT_lp⟩
  refine ⟨T₂, hT_eq, hT_lp.of_le ((hγ.aestronglyMeasurable_barronSymbolWeight_complex s).mul
    (Lp.aestronglyMeasurable _)) (Filter.Eventually.of_forall fun ξ ↦ ?_)⟩
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ),
    Real.norm_of_nonneg (barronSymbolWeight_nonneg γ t ξ)]
  exact mul_le_mul_of_nonneg_right (barronSymbolWeight_mono γ hst ξ) (norm_nonneg _)

end MemQuantumSobolevOps

/-- The quantum Sobolev space `ℌ^s_γ` (`qBarron_spaces.tex:338-341`) of Hilbert–Schmidt operators
`T` on `H` whose weighted quantum Fourier symbol `(1 + γ ξ ^ 2) ^ (s / 2) * ℱ_U(T)(ξ)` belongs
to `L²(PontryaginDual G, hm.plancherelMeasure hirr hsq)`. -/
@[ext]
structure QuantumSobolevSpace
    {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace.SeparableSpace H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
    (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
    (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ) (s : ℝ) where
  /-- Underlying bounded linear operator on `H`. -/
  toContinuousLinearMap : H →L[ℂ] H
  /-- Proof that `toContinuousLinearMap` belongs to the quantum Sobolev space `ℌ^s_γ`. -/
  mem_quantumSobolev : MemQuantumSobolev hm hirr hsq γ s toContinuousLinearMap

namespace QuantumSobolevSpace

section API

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  {hm : hU.IsHeisenbergMultiplier} {hirr : QuantumHarmonic.IsTopIrreducible U}
  {hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ}
  {γ : PontryaginDual G → ℝ} {hγ : IsBarronWeight γ} {s : ℝ}

theorem toContinuousLinearMap_inj {S T : QuantumSobolevSpace hm hirr hsq γ hγ s} :
    S.toContinuousLinearMap = T.toContinuousLinearMap ↔ S = T :=
  ⟨fun h ↦ QuantumSobolevSpace.ext h, fun h ↦ h ▸ rfl⟩

theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap :
      QuantumSobolevSpace hm hirr hsq γ hγ s → H →L[ℂ] H) :=
  fun _ _ h ↦ QuantumSobolevSpace.ext h

instance instAddCommGroupQuantumSobolevSpace :
    AddCommGroup (QuantumSobolevSpace hm hirr hsq γ hγ s) where
  zero := ⟨0, memQuantumSobolev_zero⟩
  add S T := ⟨S.toContinuousLinearMap + T.toContinuousLinearMap,
    S.mem_quantumSobolev.add T.mem_quantumSobolev⟩
  neg T := ⟨-T.toContinuousLinearMap, T.mem_quantumSobolev.neg⟩
  sub S T := ⟨S.toContinuousLinearMap - T.toContinuousLinearMap,
    S.mem_quantumSobolev.sub T.mem_quantumSobolev⟩
  nsmul n T := ⟨n • T.toContinuousLinearMap, by
    simpa only [← Nat.cast_smul_eq_nsmul ℂ n] using T.mem_quantumSobolev.smul (n : ℂ)⟩
  zsmul z T := ⟨z • T.toContinuousLinearMap, by
    simpa only [← Int.cast_smul_eq_zsmul ℂ z] using T.mem_quantumSobolev.smul (z : ℂ)⟩
  zero_add _ := QuantumSobolevSpace.ext (zero_add _)
  add_zero _ := QuantumSobolevSpace.ext (add_zero _)
  add_assoc _ _ _ := QuantumSobolevSpace.ext (add_assoc _ _ _)
  neg_add_cancel _ := QuantumSobolevSpace.ext (neg_add_cancel _)
  add_comm _ _ := QuantumSobolevSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := QuantumSobolevSpace.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := QuantumSobolevSpace.ext (zero_smul ℕ _)
  nsmul_succ _ _ := QuantumSobolevSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := QuantumSobolevSpace.ext (zero_smul ℤ _)
  zsmul_succ' n T := QuantumSobolevSpace.ext (by
    change (((n + 1 : ℕ) : ℤ) • T.toContinuousLinearMap) =
      (n : ℤ) • T.toContinuousLinearMap + T.toContinuousLinearMap
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n T := QuantumSobolevSpace.ext (by
    change (Int.negSucc n • T.toContinuousLinearMap) = -((n.succ : ℤ) • T.toContinuousLinearMap)
    rw [negSucc_zsmul, natCast_zsmul])

instance instModuleComplexQuantumSobolevSpace :
    Module ℂ (QuantumSobolevSpace hm hirr hsq γ hγ s) where
  smul c T := ⟨c • T.toContinuousLinearMap, T.mem_quantumSobolev.smul c⟩
  one_smul _ := QuantumSobolevSpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := QuantumSobolevSpace.ext (mul_smul _ _ _)
  smul_zero _ := QuantumSobolevSpace.ext (smul_zero _)
  smul_add _ _ _ := QuantumSobolevSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := QuantumSobolevSpace.ext (add_smul _ _ _)
  zero_smul _ := QuantumSobolevSpace.ext (zero_smul ℂ _)

@[simp, grind =]
theorem toContinuousLinearMap_zero :
    (0 : QuantumSobolevSpace hm hirr hsq γ hγ s).toContinuousLinearMap = 0 := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_add (S T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_neg (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_sub (S T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_smul (c : ℂ) (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := by rfl

/-- Hilbert–Schmidt carrier `SchattenEnd ℂ H 2 one_le_two` associated to `T ∈ ℌ^s_γ`. -/
def hilbertSchmidtCarrier :
    QuantumSobolevSpace hm hirr hsq γ hγ s →ₗ[ℂ] SchattenEnd ℂ H 2 one_le_two where
  toFun T := T.mem_quantumSobolev.choose
  map_add' S T := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
    rw [(S + T).mem_quantumSobolev.choose_spec.1,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      S.mem_quantumSobolev.choose_spec.1, T.mem_quantumSobolev.choose_spec.1,
      toContinuousLinearMap_add]
  map_smul' c T := TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
    rw [RingHom.id_apply, (c • T).mem_quantumSobolev.choose_spec.1,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      T.mem_quantumSobolev.choose_spec.1, toContinuousLinearMap_smul]

@[simp, grind =]
theorem toContinuousLinearMap_hilbertSchmidtCarrier
    (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    T.hilbertSchmidtCarrier.toContinuousLinearMap = T.toContinuousLinearMap :=
  T.mem_quantumSobolev.choose_spec.1

theorem hilbertSchmidtCarrier_injective :
    Function.Injective (hilbertSchmidtCarrier :
      QuantumSobolevSpace hm hirr hsq γ hγ s → SchattenEnd ℂ H 2 one_le_two) :=
  fun _ _ h ↦ QuantumSobolevSpace.ext <| by
    have hclm := congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap h
    simpa only [toContinuousLinearMap_hilbertSchmidtCarrier] using hclm

/-- The `L²(ν_U)` quantum Fourier symbol `ℱ_U(T)` of `T ∈ ℌ^s_γ`. -/
def fourierSymbolL2 :
    QuantumSobolevSpace hm hirr hsq γ hγ s →ₗ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) :=
  (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).toLinearMap.comp hilbertSchmidtCarrier

theorem fourierSymbolL2_def :
    (fourierSymbolL2 : QuantumSobolevSpace hm hirr hsq γ hγ s →
        Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) =
      fun T ↦ QuantumHarmonic.quantumFourierPlancherel hm hirr hsq
        T.hilbertSchmidtCarrier := by rfl

@[simp, grind =]
theorem fourierSymbolL2_apply (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    T.fourierSymbolL2 =
      QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T.hilbertSchmidtCarrier := by rfl

theorem fourierSymbolL2_injective :
    Function.Injective (fourierSymbolL2 :
      QuantumSobolevSpace hm hirr hsq γ hγ s → Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :=
  (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).injective.comp
    hilbertSchmidtCarrier_injective

theorem memLp_weighted_fourierSymbolL2 (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    MemLp (fun ξ : PontryaginDual G ↦
      (barronSymbolWeight γ s ξ : ℂ) * (T.fourierSymbolL2 : PontryaginDual G → ℂ) ξ)
      2 (hm.plancherelMeasure hirr hsq) := by
  rw [fourierSymbolL2_apply]
  exact T.mem_quantumSobolev.choose_spec.2

/-- The weighted `L²(ν_U)` symbol `(1 + γ ξ ^ 2) ^ (s / 2) * ℱ_U(T)(ξ)`. -/
def weightedFourierL2 :
    QuantumSobolevSpace hm hirr hsq γ hγ s →ₗ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toFun T := T.memLp_weighted_fourierSymbolL2.toLp _
  map_add' S T := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add S.fourierSymbolL2 T.fourierSymbolL2] with ξ hξ
    rw [map_add, Pi.add_apply]
    simp only [Pi.add_apply] at hξ
    rw [hξ, mul_add]
  map_smul' c T := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c T.fourierSymbolL2] with ξ hξ
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hξ ⊢
    rw [hξ]
    ring

theorem weightedFourierL2_ae (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    (T.weightedFourierL2 : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        (barronSymbolWeight γ s ξ : ℂ) * (T.fourierSymbolL2 : PontryaginDual G → ℂ) ξ :=
  T.memLp_weighted_fourierSymbolL2.coeFn_toLp

theorem weightedFourierL2_injective :
    Function.Injective (weightedFourierL2 :
      QuantumSobolevSpace hm hirr hsq γ hγ s → Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) := by
  intro S T hST
  have hsub : (S - T).weightedFourierL2 = 0 := by rw [map_sub, hST, sub_self]
  refine sub_eq_zero.mp (fourierSymbolL2_injective
    ((Lp.ext_iff.mpr ?_).trans (map_zero _).symm))
  filter_upwards [hsub ▸ Lp.coeFn_zero ℂ 2 (hm.plancherelMeasure hirr hsq),
    (S - T).weightedFourierL2_ae, Lp.coeFn_zero ℂ 2 (hm.plancherelMeasure hirr hsq)]
    with ξ h0 h1 h2
  rw [h2]
  exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_left
    (Complex.ofReal_ne_zero.mpr (barronSymbolWeight_ne_zero γ s ξ))

instance instNormedAddCommGroupQuantumSobolevSpace :
    NormedAddCommGroup (QuantumSobolevSpace hm hirr hsq γ hγ s) :=
  NormedAddCommGroup.induced _ (Lp ℂ 2 (hm.plancherelMeasure hirr hsq))
    weightedFourierL2 weightedFourierL2_injective

instance instNormedSpaceComplexQuantumSobolevSpace :
    NormedSpace ℂ (QuantumSobolevSpace hm hirr hsq γ hγ s) :=
  NormedSpace.induced ℂ _ (Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) weightedFourierL2

theorem norm_def (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    ‖T‖ = ‖T.weightedFourierL2‖ := by rfl

theorem norm_eq_norm_weightedFourierL2 (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    ‖T‖ = ‖T.weightedFourierL2‖ := by rfl

theorem norm_eq_sqrt_integral (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    ‖T‖ = (∫ ξ : PontryaginDual G,
      (1 + γ ξ ^ 2) ^ s * ‖(T.fourierSymbolL2 : PontryaginDual G → ℂ) ξ‖ ^ 2
      ∂(hm.plancherelMeasure hirr hsq)) ^ (1 / 2 : ℝ) := by
  rw [norm_eq_norm_weightedFourierL2, norm_Lp_two_eq_sqrt_integral]
  congr 1
  refine integral_congr_ae (T.weightedFourierL2_ae.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ),
    mul_pow, barronSymbolWeight_apply, ← Real.rpow_natCast ((1 + γ ξ ^ 2) ^ (s / 2)) 2,
    ← Real.rpow_mul (by positivity)]
  norm_num

end API
end QuantumSobolevSpace

section SobolevCompletenessAndEmbedding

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

private def sobolevOfL2 {s : ℝ} (hs : 0 ≤ s) (ψ : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
    QuantumSobolevSpace hm hirr hsq γ hγ s :=
  let fLp := (memLp_neg_weight_mul_L2 γ hγ hs ψ).toLp _
  let T₂ := (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).symm fLp
  ⟨T₂.toContinuousLinearMap, T₂, rfl, by
    refine MemLp.ae_eq ?_ (Lp.memLp ψ)
    have hq : QuantumHarmonic.quantumFourierPlancherel hm hirr hsq T₂ = fLp :=
      (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).apply_symm_apply fLp
    filter_upwards [(memLp_neg_weight_mul_L2 γ hγ hs ψ).coeFn_toLp] with ξ hξ
    rw [hq]
    change (ψ : PontryaginDual G → ℂ) ξ =
      (barronSymbolWeight γ s ξ : ℂ) * ((fLp : PontryaginDual G → ℂ) ξ)
    rw [hξ, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (barronSymbolWeight γ s ξ),
      barronSymbolWeight_neg_mul_pos, Complex.ofReal_one, one_mul]⟩

private lemma fourierSymbolL2_sobolevOfL2 {s : ℝ} (hs : 0 ≤ s)
    (ψ : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
    (sobolevOfL2 hm hirr hsq γ hγ hs ψ).fourierSymbolL2 =
      (memLp_neg_weight_mul_L2 γ hγ hs ψ).toLp _ := by
  rw [QuantumSobolevSpace.fourierSymbolL2_apply]
  have hT : (sobolevOfL2 hm hirr hsq γ hγ hs ψ).hilbertSchmidtCarrier =
      (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).symm
        ((memLp_neg_weight_mul_L2 γ hγ hs ψ).toLp _) :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
      rw [QuantumSobolevSpace.toContinuousLinearMap_hilbertSchmidtCarrier]
      rfl
  rw [hT, (QuantumHarmonic.quantumFourierPlancherel hm hirr hsq).apply_symm_apply]

/-- For `s ≥ 0`, `QuantumSobolevSpace hm hirr hsq γ hγ s` is linearly isometrically isomorphic to
`Lp ℂ 2 (hm.plancherelMeasure hirr hsq)` via `T ↦ weightedFourierL2 T`. -/
def quantumSobolevEquivL2 (s : ℝ) (hs : 0 ≤ s) :
    QuantumSobolevSpace hm hirr hsq γ hγ s ≃ₗᵢ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toLinearEquiv :=
    { toFun := QuantumSobolevSpace.weightedFourierL2
      invFun := sobolevOfL2 hm hirr hsq γ hγ hs
      left_inv := fun T ↦ QuantumSobolevSpace.fourierSymbolL2_injective <| by
        rw [fourierSymbolL2_sobolevOfL2, Lp.ext_iff]
        filter_upwards [(memLp_neg_weight_mul_L2 γ hγ hs T.weightedFourierL2).coeFn_toLp,
          T.weightedFourierL2_ae] with ξ hξ1 hξ2
        rw [hξ1, hξ2, ← mul_assoc, ← Complex.ofReal_mul, barronSymbolWeight_neg_mul_pos,
          Complex.ofReal_one, one_mul]
      right_inv := fun ψ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(sobolevOfL2 hm hirr hsq γ hγ hs ψ).weightedFourierL2_ae,
          (memLp_neg_weight_mul_L2 γ hγ hs ψ).coeFn_toLp] with ξ hξ1 hξ2
        rw [hξ1, fourierSymbolL2_sobolevOfL2, hξ2, ← mul_assoc, ← Complex.ofReal_mul,
          mul_comm (barronSymbolWeight γ s ξ), barronSymbolWeight_neg_mul_pos,
          Complex.ofReal_one, one_mul]
      map_add' := map_add _
      map_smul' := map_smul _ }
  norm_map' := fun _ ↦ rfl

theorem quantumSobolevEquivL2_def (s : ℝ) (hs : 0 ≤ s) :
    (quantumSobolevEquivL2 hm hirr hsq γ hγ s hs :
      QuantumSobolevSpace hm hirr hsq γ hγ s → Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) =
      ⇑QuantumSobolevSpace.weightedFourierL2 := by rfl

@[simp, grind =]
theorem quantumSobolevEquivL2_apply (s : ℝ) (hs : 0 ≤ s)
    (T : QuantumSobolevSpace hm hirr hsq γ hγ s) :
    quantumSobolevEquivL2 hm hirr hsq γ hγ s hs T = T.weightedFourierL2 := by rfl

theorem fourierSymbolL2_quantumSobolevEquivL2_symm_ae (s : ℝ) (hs : 0 ≤ s)
    (ψ : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
    (((quantumSobolevEquivL2 hm hirr hsq γ hγ s hs).symm ψ).fourierSymbolL2 :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        (barronSymbolWeight γ (-s) ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ := by
  change ((sobolevOfL2 hm hirr hsq γ hγ hs ψ).fourierSymbolL2 : PontryaginDual G → ℂ) =ᵐ[
    hm.plancherelMeasure hirr hsq] _
  rw [fourierSymbolL2_sobolevOfL2]
  exact (memLp_neg_weight_mul_L2 γ hγ hs ψ).coeFn_toLp

instance quantumSobolevSpace_zero_completeSpace :
    CompleteSpace (QuantumSobolevSpace hm hirr hsq γ hγ 0) :=
  (quantumSobolevEquivL2 hm hirr hsq γ hγ 0 le_rfl).toIsometryEquiv.completeSpace

/-- For every `s ≥ 0`, the quantum Sobolev space `ℌ^s_γ` is a complete normed space. -/
theorem quantumSobolevSpace_completeSpace (s : ℝ) (hs : 0 ≤ s) :
    CompleteSpace (QuantumSobolevSpace hm hirr hsq γ hγ s) :=
  (quantumSobolevEquivL2 hm hirr hsq γ hγ s hs).toIsometryEquiv.completeSpace

/-- **Theorem 3.9** (`qBarron_spaces.tex:345-349`, membership embedding): if `0 ≤ s` and
`(1 + γ(·)²) ^ ((s - t) / 2) ∈ L²(ν_U)`, then every `T ∈ ℌ^t_γ` belongs to `𝔟^s_γ(H)`
(generalizing `s < t` to arbitrary `s, t : ℝ` with `0 ≤ s`). -/
theorem memSpectralBarron_of_memQuantumSobolev [SecondCountableTopology G] {s t : ℝ} (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq))
    {T : H →L[ℂ] H} (hT : MemQuantumSobolev hm hirr hsq γ t T) :
    MemSpectralBarron hm hirr hsq γ s T := by
  rcases hT with ⟨T₂, rfl, hT_lp⟩
  rw [memSpectralBarron_iff_of_isHilbertSchmidt hm hirr hsq γ hs T₂]
  have hwtC : MemLp (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ (s - t) ξ : ℂ)) 2
      (hm.plancherelMeasure hirr hsq) :=
    MemLp.ae_eq (Filter.Eventually.of_forall fun ξ ↦ by simp [barronSymbolWeight_apply])
      h_wt.ofReal
  refine (hwtC.integrable_mul hT_lp).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← barronSymbolWeight_add, sub_add_cancel]

/-- **Theorem 3.9** (`qBarron_spaces.tex:345-359`, continuous Sobolev-to-Barron embedding): under
`0 ≤ s` and `h_wt : MemLp (fun ξ ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2 ν_U`, `ℌ^t_γ` embeds
continuously into `𝔟^s_γ(H)` with norm bound
`‖T‖_{𝔟^s} ≤ ‖(1 + γ(·)²)^((s - t)/2)‖_{L²} * ‖T‖_{ℌ^t}`. -/
def quantumSobolevToBarronCLM [SecondCountableTopology G] (s t : ℝ) (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq)) :
    QuantumSobolevSpace hm hirr hsq γ hγ t →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ s :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ⟨T.toContinuousLinearMap,
        memSpectralBarron_of_memQuantumSobolev hm hirr hsq γ hs h_wt T.mem_quantumSobolev⟩
      map_add' := fun _ _ ↦ SpectralBarronSpace.ext rfl
      map_smul' := fun _ _ ↦ SpectralBarronSpace.ext rfl }
    ‖h_wt.toLp _‖ fun T ↦ by
      let ν := hm.plancherelMeasure hirr hsq
      let S : SpectralBarronSpace hm hirr hsq γ hγ s :=
        ⟨T.toContinuousLinearMap,
          memSpectralBarron_of_memQuantumSobolev hm hirr hsq γ hs h_wt T.mem_quantumSobolev⟩
      have hae_sym : (S.fourierSymbol : PontryaginDual G → ℂ) =ᵐ[ν]
          (T.fourierSymbolL2 : PontryaginDual G → ℂ) :=
        S.fourierSymbol_ae_of_isHilbertSchmidt T.hilbertSchmidtCarrier
          (by rw [QuantumSobolevSpace.toContinuousLinearMap_hilbertSchmidtCarrier])
      let f : PontryaginDual G → ℝ := fun ξ ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)
      let g : PontryaginDual G → ℝ :=
        fun ξ ↦ barronSymbolWeight γ t ξ * ‖(T.fourierSymbolL2 : PontryaginDual G → ℂ) ξ‖
      have hg_mem : MemLp g (ENNReal.ofReal 2) ν := by
        simpa only [ENNReal.ofReal_ofNat] using
          MemLp.ae_eq (T.weightedFourierL2_ae.mono fun ξ hξ ↦ by
            dsimp only [g]
            rw [hξ, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (barronSymbolWeight_nonneg γ t ξ)])
            (Lp.memLp T.weightedFourierL2).norm
      have h_hold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun ξ ↦ (Real.rpow_nonneg (by positivity) _ : 0 ≤ f ξ))
        (Filter.Eventually.of_forall fun ξ ↦
          (mul_nonneg (barronSymbolWeight_nonneg γ t ξ) (norm_nonneg _) : 0 ≤ g ξ))
        (by simpa only [ENNReal.ofReal_ofNat] using h_wt) hg_mem
      have h_lhs : ‖S‖ = ∫ ξ : PontryaginDual G, f ξ * g ξ ∂ν := by
        rw [S.norm_eq_integral]
        refine integral_congr_ae (hae_sym.mono fun ξ hξ ↦ ?_)
        dsimp only [f, g]
        rw [hξ, ← barronSymbolWeight_apply γ (s - t) ξ, ← mul_assoc,
          ← barronSymbolWeight_add, sub_add_cancel]
      have h_f2 : (∫ ξ : PontryaginDual G, f ξ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = ‖h_wt.toLp _‖ := by
        rw [norm_invWeight_toLp γ h_wt]
        congr 2
        ext ξ
        dsimp only [f]
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      have h_g2 : (∫ ξ : PontryaginDual G, g ξ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = ‖T‖ := by
        rw [T.norm_eq_sqrt_integral]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [g]
        rw [Real.rpow_two, mul_pow, barronSymbolWeight_apply,
          ← Real.rpow_natCast ((1 + γ ξ ^ 2) ^ (t / 2)) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      change ‖S‖ ≤ ‖h_wt.toLp _‖ * ‖T‖
      rw [h_lhs, ← h_f2, ← h_g2]
      exact h_hold

theorem quantumSobolevToBarronCLM_def [SecondCountableTopology G] (s t : ℝ) (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq)) :
    (quantumSobolevToBarronCLM hm hirr hsq γ hγ s t hs h_wt :
      QuantumSobolevSpace hm hirr hsq γ hγ t →
        SpectralBarronSpace hm hirr hsq γ hγ s) =
      fun T ↦ ⟨T.toContinuousLinearMap,
        memSpectralBarron_of_memQuantumSobolev hm hirr hsq γ hs h_wt
          T.mem_quantumSobolev⟩ := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_quantumSobolevToBarronCLM [SecondCountableTopology G]
    (s t : ℝ) (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ hγ t) :
    (quantumSobolevToBarronCLM hm hirr hsq γ hγ s t hs h_wt T).toContinuousLinearMap =
      T.toContinuousLinearMap := by rfl

theorem quantumSobolevToBarronCLM_injective [SecondCountableTopology G] (s t : ℝ) (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq)) :
    Function.Injective (quantumSobolevToBarronCLM hm hirr hsq γ hγ s t hs h_wt) :=
  fun _ _ h ↦ QuantumSobolevSpace.ext <| by
    simpa only [toContinuousLinearMap_quantumSobolevToBarronCLM] using
      congrArg SpectralBarronSpace.toContinuousLinearMap h

theorem norm_quantumSobolevToBarronCLM_apply_le_norm_toLp [SecondCountableTopology G]
    (s t : ℝ) (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ hγ t) :
    ‖quantumSobolevToBarronCLM hm hirr hsq γ hγ s t hs h_wt T‖ ≤ ‖h_wt.toLp _‖ * ‖T‖ :=
  ((quantumSobolevToBarronCLM hm hirr hsq γ hγ s t hs h_wt).le_opNorm T).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (norm_nonneg T))

theorem norm_quantumSobolevToBarronCLM_apply_le [SecondCountableTopology G] (s t : ℝ) (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ hγ t) :
    ‖quantumSobolevToBarronCLM hm hirr hsq γ hγ s t hs h_wt T‖ ≤
      (∫ ξ : PontryaginDual G, (1 + γ ξ ^ 2) ^ (s - t)
        ∂(hm.plancherelMeasure hirr hsq)) ^ (1 / 2 : ℝ) * ‖T‖ := by
  rw [← norm_invWeight_toLp γ h_wt]
  exact norm_quantumSobolevToBarronCLM_apply_le_norm_toLp
    hm hirr hsq γ hγ s t hs h_wt T

theorem norm_quantumSobolevToBarronCLM_le [SecondCountableTopology G] (s t : ℝ) (hs : 0 ≤ s)
    (h_wt : MemLp (fun ξ : PontryaginDual G ↦ (1 + γ ξ ^ 2) ^ ((s - t) / 2)) 2
      (hm.plancherelMeasure hirr hsq)) :
    ‖quantumSobolevToBarronCLM hm hirr hsq γ hγ s t hs h_wt‖ ≤
      (∫ ξ : PontryaginDual G, (1 + γ ξ ^ 2) ^ (s - t)
        ∂(hm.plancherelMeasure hirr hsq)) ^ (1 / 2 : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (by positivity) _) _) fun T ↦
    norm_quantumSobolevToBarronCLM_apply_le hm hirr hsq γ hγ s t hs h_wt T

end SobolevCompletenessAndEmbedding
end QuantumSobolev

/-! ### 2. Quantum Laplacian, Shifted Transformer, and Resolvent Bound (Theorem 3.10) -/

section MultiplierWeightBounds

variable {K : Type*} (γ : K → ℝ)

/-- Pointwise symbol-weight bound
`barronSymbolWeight γ s ξ * |-(γ ξ ^ 2)| ≤ barronSymbolWeight γ (s + 2) ξ`
for the quantum Laplacian multiplier. -/
lemma laplacian_bound {s : ℝ} (ξ : K) :
    barronSymbolWeight γ s ξ * |-(γ ξ ^ 2)| ≤ 1 * barronSymbolWeight γ (s + 2) ξ := by
  rw [abs_neg, abs_of_nonneg (sq_nonneg _), one_mul, barronSymbolWeight_add,
    barronSymbolWeight_two]
  exact mul_le_mul_of_nonneg_left (by linarith) (barronSymbolWeight_nonneg γ s ξ)

/-- Pointwise symbol-weight bound for the shifted transformer multiplier `α + γ ξ ^ 2` (`α > 0`). -/
lemma shift_bound {s α : ℝ} (hα : 0 < α) (ξ : K) :
    barronSymbolWeight γ s ξ * |α + γ ξ ^ 2| ≤ max α 1 * barronSymbolWeight γ (s + 2) ξ := by
  rw [abs_of_pos (by positivity), barronSymbolWeight_add, barronSymbolWeight_two, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (barronSymbolWeight_nonneg γ s ξ)
  nlinarith [le_max_left α 1, le_max_right α 1, sq_nonneg (γ ξ)]

/-- Pointwise symbol-weight bound for the shifted resolvent multiplier `(α + γ ξ ^ 2)⁻¹` (`α > 0`).
-/
lemma inv_shift_bound {s α : ℝ} (hα : 0 < α) (ξ : K) :
    barronSymbolWeight γ (s + 2) ξ * |(α + γ ξ ^ 2)⁻¹| ≤
      max α⁻¹ 1 * barronSymbolWeight γ s ξ := by
  rw [abs_of_pos (inv_pos.mpr (by positivity)), barronSymbolWeight_add, barronSymbolWeight_two,
    mul_assoc, mul_comm (max α⁻¹ 1)]
  refine mul_le_mul_of_nonneg_left ?_ (barronSymbolWeight_nonneg γ s ξ)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < α + γ ξ ^ 2)]
  rcases le_or_gt 1 α with h1α | hα1
  · rw [max_eq_right (inv_le_one_of_one_le₀ h1α), one_mul]
    linarith
  · rw [max_eq_left ((one_le_inv₀ hα).mpr hα1.le)]
    calc 1 + γ ξ ^ 2 = α⁻¹ * (α * (1 + γ ξ ^ 2)) := by field_simp
      _ ≤ α⁻¹ * (α + γ ξ ^ 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (γ ξ)]) (inv_nonneg.mpr hα.le)

end MultiplierWeightBounds

section LaplacianAndResolvent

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

/-- Pointwise multiplier integrability criterion for Fourier symbols of spectral Barron operators
under `barronSymbolWeight γ t ξ * |mult ξ| ≤ C * barronSymbolWeight γ s ξ`. -/
lemma integrable_mul_fourierSymbol {s t : ℝ} (ht : 0 ≤ t) {mult : PontryaginDual G → ℝ}
    (hmult : Measurable mult) {C : ℝ}
    (hbd : ∀ ξ : PontryaginDual G,
      barronSymbolWeight γ t ξ * |mult ξ| ≤ C * barronSymbolWeight γ s ξ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    Integrable (fun ξ : PontryaginDual G ↦
      (mult ξ : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ)
      (hm.plancherelMeasure hirr hsq) := by
  refine (T.integrable_weighted_fourierSymbol.norm.const_mul C).mono'
    ((Complex.continuous_ofReal.measurable.comp hmult).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable T.fourierSymbol)) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)]
  have h1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_barronSymbolWeight γ ht ξ)).trans (hbd ξ)
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

private lemma integrable_weighted_mul_fourierSymbol {s t : ℝ} {mult : PontryaginDual G → ℝ} {C : ℝ}
    (hbd : ∀ ξ : PontryaginDual G,
      barronSymbolWeight γ t ξ * |mult ξ| ≤ C * barronSymbolWeight γ s ξ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s)
    (ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq))
    (hψ : (ψ : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦ (mult ξ : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ) :
    Integrable (fun ξ : PontryaginDual G ↦
      (barronSymbolWeight γ t ξ : ℂ) * (ψ : PontryaginDual G → ℂ) ξ)
      (hm.plancherelMeasure hirr hsq) := by
  refine (T.integrable_weighted_fourierSymbol.norm.const_mul C).mono'
    ((hγ.aestronglyMeasurable_barronSymbolWeight_complex t).mul (Lp.aestronglyMeasurable ψ)) ?_
  filter_upwards [hψ] with ξ hξ
  rw [hξ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (barronSymbolWeight_nonneg γ t ξ), Real.norm_eq_abs,
    Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

private def mulSymbolLp {s t : ℝ} (ht : 0 ≤ t) {mult : PontryaginDual G → ℝ}
    (hmult : Measurable mult) {C : ℝ}
    (hbd : ∀ ξ : PontryaginDual G,
      barronSymbolWeight γ t ξ * |mult ξ| ≤ C * barronSymbolWeight γ s ξ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    Lp ℂ 1 (hm.plancherelMeasure hirr hsq) :=
  (memLp_one_iff_integrable.mpr
    (integrable_mul_fourierSymbol hm hirr hsq γ hγ ht hmult hbd T)).toLp _

private lemma mulSymbolLp_ae {s t : ℝ} (ht : 0 ≤ t) {mult : PontryaginDual G → ℝ}
    (hmult : Measurable mult) {C : ℝ}
    (hbd : ∀ ξ : PontryaginDual G,
      barronSymbolWeight γ t ξ * |mult ξ| ≤ C * barronSymbolWeight γ s ξ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (mulSymbolLp hm hirr hsq γ hγ ht hmult hbd T : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦ (mult ξ : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ :=
  (memLp_one_iff_integrable.mpr
    (integrable_mul_fourierSymbol hm hirr hsq γ hγ ht hmult hbd T)).coeFn_toLp

private def symbolMulBarronCLM {s t : ℝ} (ht : 0 ≤ t) {mult : PontryaginDual G → ℝ}
    (hmult : Measurable mult) {C : ℝ}
    (hbd : ∀ ξ : PontryaginDual G,
      barronSymbolWeight γ t ξ * |mult ξ| ≤ C * barronSymbolWeight γ s ξ) :
    SpectralBarronSpace hm hirr hsq γ hγ s →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ t :=
  let mlp := mulSymbolLp hm hirr hsq γ hγ ht hmult hbd
  let mae := mulSymbolLp_ae hm hirr hsq γ hγ ht hmult hbd
  LinearMap.mkContinuous
    { toFun := fun T ↦ SpectralBarronSpace.mkOfWeightedSymbol hm hirr hsq γ hγ t
        (mlp T) (integrable_weighted_mul_fourierSymbol hm hirr hsq γ hγ hbd T _ (mae T))
      map_add' := fun S T ↦ SpectralBarronSpace.fourierSymbol_injective <| by
        simp only [SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol, map_add]
        rw [Lp.ext_iff]
        filter_upwards [mae (S + T), Lp.coeFn_add (mlp S) (mlp T), mae S, mae T,
          Lp.coeFn_add S.fourierSymbol T.fourierSymbol] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4, map_add, h5]
        ring
      map_smul' := fun c T ↦ SpectralBarronSpace.fourierSymbol_injective <| by
        simp only [RingHom.id_apply, SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol,
          map_smul]
        rw [Lp.ext_iff]
        filter_upwards [mae (c • T), Lp.coeFn_smul c (mlp T), mae T,
          Lp.coeFn_smul c T.fourierSymbol] with ξ h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul] at h2 h4
        rw [h1, h2, h3, map_smul, h4]
        ring }
    C fun T ↦ by
      rw [SpectralBarronSpace.norm_eq_integral, T.norm_eq_integral]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol, ← integral_const_mul]
      have hw := integrable_weighted_mul_fourierSymbol hm hirr hsq γ hγ hbd T _ (mae T)
      refine integral_mono_ae (hw.norm.congr (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (barronSymbolWeight_nonneg γ t ξ)]))
        ((integrable_weight_mul_norm_fourierSymbol T).const_mul _) ?_
      filter_upwards [mae T] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

private lemma fourierSymbol_symbolMulBarronCLM_ae {s t : ℝ} (ht : 0 ≤ t)
    {mult : PontryaginDual G → ℝ} (hmult : Measurable mult) {C : ℝ}
    (hbd : ∀ ξ : PontryaginDual G,
      barronSymbolWeight γ t ξ * |mult ξ| ≤ C * barronSymbolWeight γ s ξ)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ((symbolMulBarronCLM hm hirr hsq γ hγ ht hmult hbd T).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦ (mult ξ : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  dsimp only [symbolMulBarronCLM]
  change (SpectralBarronSpace.fourierSymbol
    (SpectralBarronSpace.mkOfWeightedSymbol hm hirr hsq γ hγ t _ _) :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq] _
  rw [SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol]
  exact mulSymbolLp_ae hm hirr hsq γ hγ ht hmult hbd T

/-- The quantum Laplacian `Δ T = ℱ_U⁻¹[-γ(ξ)² ℱ_U(T)]` (`qBarron_spaces.tex:363-364`) as a
bounded linear operator `𝔟^{s+2}_γ(H) →L[ℂ] 𝔟^s_γ(H)` of norm at most `1`. -/
def quantumLaplacian (s : ℝ) (hs : 0 ≤ s) :
    SpectralBarronSpace hm hirr hsq γ hγ (s + 2) →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ s :=
  symbolMulBarronCLM hm hirr hsq γ hγ hs (hγ.measurable.pow_const 2).neg
    (laplacian_bound γ)

theorem fourierSymbol_quantumLaplacian_ae (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (s + 2)) :
    ((quantumLaplacian hm hirr hsq γ hγ s hs T).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        (-(γ ξ ^ 2 : ℝ) : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  dsimp only [quantumLaplacian]
  exact (fourierSymbol_symbolMulBarronCLM_ae hm hirr hsq γ hγ hs
    (hγ.measurable.pow_const 2).neg (laplacian_bound γ) T).mono fun ξ hξ ↦ by
    simpa only [Pi.neg_apply, Complex.ofReal_neg] using hξ

theorem toContinuousLinearMap_quantumLaplacian (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (s + 2)) :
    (quantumLaplacian hm hirr hsq γ hγ s hs T).toContinuousLinearMap =
      QuantumHarmonic.invQuantumFourier hm hirr hsq
        (fun ξ : PontryaginDual G ↦
          (-(γ ξ ^ 2 : ℝ) : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ)
        ((integrable_mul_fourierSymbol hm hirr hsq γ hγ hs (hγ.measurable.pow_const 2).neg
          (laplacian_bound γ) T).congr (Filter.Eventually.of_forall fun ξ ↦ by
            simp only [Pi.neg_apply, Complex.ofReal_neg])) :=
  (quantumLaplacian hm hirr hsq γ hγ s hs T).invQuantumFourier_fourierSymbol.symm.trans <|
    QuantumHarmonic.invQuantumFourier_congr_ae hm hirr hsq _ _
      (fourierSymbol_quantumLaplacian_ae hm hirr hsq γ hγ s hs T)

theorem norm_quantumLaplacian_le (s : ℝ) (hs : 0 ≤ s) :
    ‖quantumLaplacian hm hirr hsq γ hγ s hs‖ ≤ 1 := by
  dsimp only [quantumLaplacian, symbolMulBarronCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_quantumLaplacian_apply_le (s : ℝ) (hs : 0 ≤ s)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (s + 2)) :
    ‖quantumLaplacian hm hirr hsq γ hγ s hs T‖ ≤ ‖T‖ :=
  ((quantumLaplacian hm hirr hsq γ hγ s hs).le_opNorm T).trans
    (mul_le_of_le_one_left (norm_nonneg T)
      (norm_quantumLaplacian_le hm hirr hsq γ hγ s hs))

/-- The shifted transformer `𝔔_{γ,α} = α ℑ - Δ : 𝔟^{s+2}_γ(H) ≃L[ℂ] 𝔟^s_γ(H)`
(`qBarron_spaces.tex:363-368`) mapping `T` to `ℱ_U⁻¹[(α + γ(ξ)²) ℱ_U(T)]` for `α > 0` and
`s ≥ 0`. -/
def shiftedBarronTransformer (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α) :
    SpectralBarronSpace hm hirr hsq γ hγ (s + 2) ≃L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ s :=
  let hm1 : Measurable (fun ξ : PontryaginDual G ↦ α + γ ξ ^ 2) :=
    measurable_const.add (hγ.measurable.pow_const 2)
  let hm2 : Measurable (fun ξ : PontryaginDual G ↦ (α + γ ξ ^ 2)⁻¹) := hm1.inv
  let fwd : SpectralBarronSpace hm hirr hsq γ hγ (s + 2) →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ s :=
    symbolMulBarronCLM hm hirr hsq γ hγ hs hm1 (shift_bound γ hα)
  let inv : SpectralBarronSpace hm hirr hsq γ hγ s →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ (s + 2) :=
    symbolMulBarronCLM hm hirr hsq γ hγ (by linarith) hm2 (inv_shift_bound γ hα)
  { toLinearEquiv :=
      { toFun := fwd, invFun := inv, map_add' := map_add fwd, map_smul' := map_smul fwd
        left_inv := fun T ↦ SpectralBarronSpace.fourierSymbol_injective <| Lp.ext_iff.mpr <| by
          filter_upwards [fourierSymbol_symbolMulBarronCLM_ae hm hirr hsq γ hγ
              (by linarith) hm2 (inv_shift_bound γ hα) (fwd T),
            fourierSymbol_symbolMulBarronCLM_ae hm hirr hsq γ hγ hs hm1
              (shift_bound γ hα) T] with ξ h1 h2
          rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (by positivity : α + γ ξ ^ 2 ≠ 0), Complex.ofReal_one, one_mul]
        right_inv := fun S ↦ SpectralBarronSpace.fourierSymbol_injective <| Lp.ext_iff.mpr <| by
          filter_upwards [fourierSymbol_symbolMulBarronCLM_ae hm hirr hsq γ hγ hs hm1
              (shift_bound γ hα) (inv S),
            fourierSymbol_symbolMulBarronCLM_ae hm hirr hsq γ hγ (by linarith) hm2
              (inv_shift_bound γ hα) S] with ξ h1 h2
          rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (by positivity : α + γ ξ ^ 2 ≠ 0), Complex.ofReal_one, one_mul] }
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

theorem fourierSymbol_shiftedBarronTransformer_ae (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (s + 2)) :
    ((shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα T).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        ((α + γ ξ ^ 2 : ℝ) : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  dsimp only [shiftedBarronTransformer]
  exact fourierSymbol_symbolMulBarronCLM_ae hm hirr hsq γ hγ hs
    (measurable_const.add (hγ.measurable.pow_const 2) :
      Measurable fun ξ : PontryaginDual G ↦ α + γ ξ ^ 2)
    (shift_bound γ hα) T

theorem fourierSymbol_shiftedBarronTransformer_symm (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (S : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (((shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα).symm S).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        (((α + γ ξ ^ 2)⁻¹ : ℝ) : ℂ) * (S.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  dsimp only [shiftedBarronTransformer]
  exact fourierSymbol_symbolMulBarronCLM_ae hm hirr hsq γ hγ (by linarith)
    ((measurable_const.add (hγ.measurable.pow_const 2)).inv :
      Measurable fun ξ : PontryaginDual G ↦ (α + γ ξ ^ 2)⁻¹)
    (inv_shift_bound γ (s := s) hα) S

theorem toContinuousLinearMap_shiftedBarronTransformer (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (s + 2)) :
    (shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα T).toContinuousLinearMap =
      QuantumHarmonic.invQuantumFourier hm hirr hsq
        (fun ξ : PontryaginDual G ↦
          ((α + γ ξ ^ 2 : ℝ) : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ)
        (integrable_mul_fourierSymbol hm hirr hsq γ hγ hs
          (measurable_const.add (hγ.measurable.pow_const 2)) (shift_bound γ hα) T) :=
  (SpectralBarronSpace.invQuantumFourier_fourierSymbol _).symm.trans <|
    QuantumHarmonic.invQuantumFourier_congr_ae hm hirr hsq _ _
      (fourierSymbol_shiftedBarronTransformer_ae hm hirr hsq γ hγ s hs α hα T)

theorem toContinuousLinearMap_shiftedBarronTransformer_symm (s : ℝ) (hs : 0 ≤ s)
    (α : ℝ) (hα : 0 < α) (S : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ((shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα).symm S).toContinuousLinearMap =
      QuantumHarmonic.invQuantumFourier hm hirr hsq
        (fun ξ : PontryaginDual G ↦
          (((α + γ ξ ^ 2)⁻¹ : ℝ) : ℂ) * (S.fourierSymbol : PontryaginDual G → ℂ) ξ)
        (integrable_mul_fourierSymbol hm hirr hsq γ hγ (by linarith : 0 ≤ s + 2)
          (measurable_const.add (hγ.measurable.pow_const 2)).inv
          (inv_shift_bound γ (s := s) hα) S) :=
  (SpectralBarronSpace.invQuantumFourier_fourierSymbol _).symm.trans <|
    QuantumHarmonic.invQuantumFourier_congr_ae hm hirr hsq _ _
      (fourierSymbol_shiftedBarronTransformer_symm hm hirr hsq γ hγ s hs α hα S)

theorem shiftedBarronTransformer_eq_sub_laplacian (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (T : SpectralBarronSpace hm hirr hsq γ hγ (s + 2)) :
    shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα T =
      (α : ℂ) • spectralBarronInclusionCLM hm hirr hsq γ hγ s (s + 2) (by linarith) T -
        quantumLaplacian hm hirr hsq γ hγ s hs T := by
  apply SpectralBarronSpace.fourierSymbol_injective
  rw [map_sub, map_smul, fourierSymbol_spectralBarronInclusionCLM, Lp.ext_iff]
  filter_upwards [fourierSymbol_shiftedBarronTransformer_ae hm hirr hsq γ hγ s hs α hα T,
    Lp.coeFn_sub ((α : ℂ) • T.fourierSymbol)
      (quantumLaplacian hm hirr hsq γ hγ s hs T).fourierSymbol,
    Lp.coeFn_smul (α : ℂ) T.fourierSymbol,
    fourierSymbol_quantumLaplacian_ae hm hirr hsq γ hγ s hs T] with ξ h1 h2 h3 h4
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
  rw [h1, h2, h3, h4]
  simp only [Complex.ofReal_add, Complex.ofReal_pow]
  ring

theorem shiftedBarronTransformer_def (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α) :
    (shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα :
      SpectralBarronSpace hm hirr hsq γ hγ (s + 2) →
        SpectralBarronSpace hm hirr hsq γ hγ s) =
      fun T ↦ (α : ℂ) • spectralBarronInclusionCLM hm hirr hsq γ hγ s (s + 2)
        (by linarith) T - quantumLaplacian hm hirr hsq γ hγ s hs T :=
  funext (shiftedBarronTransformer_eq_sub_laplacian hm hirr hsq γ hγ s hs α hα)

theorem shiftedBarronTransformer_zero_one_eq_barronTransformer
    (T₀ : SpectralBarronSpace hm hirr hsq γ hγ (0 + 2))
    (T₁ : SpectralBarronSpace hm hirr hsq γ hγ (2 * 1))
    (hT : T₀.toContinuousLinearMap = T₁.toContinuousLinearMap) :
    shiftedBarronTransformer hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one T₀ =
      barronTransformer hm hirr hsq γ hγ 1 zero_le_one T₁ := by
  apply SpectralBarronSpace.fourierSymbol_injective
  have hsym := T₀.fourierSymbol_of_invQuantumFourierL1
    (T₁.invQuantumFourierL1_fourierSymbol.trans hT.symm)
  rw [Lp.ext_iff]
  filter_upwards [fourierSymbol_shiftedBarronTransformer_ae
      hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one T₀,
    fourierSymbol_barronTransformer hm hirr hsq γ hγ 1 zero_le_one T₁] with ξ h1 h2
  rw [h1, h2, hsym, Real.rpow_one]

@[simp, grind =]
theorem toContinuousLinearMap_shiftedBarronTransformer_zero_one
    (T : SpectralBarronSpace hm hirr hsq γ hγ (0 + 2)) :
    (shiftedBarronTransformer hm hirr hsq γ hγ
        0 le_rfl 1 zero_lt_one T).toContinuousLinearMap =
      (barronTransformer hm hirr hsq γ hγ 1 zero_le_one
        ⟨T.toContinuousLinearMap, (by norm_num : (0 : ℝ) + 2 = 2 * 1) ▸
          T.mem_spectralBarron⟩).toContinuousLinearMap :=
  congrArg SpectralBarronSpace.toContinuousLinearMap
    (shiftedBarronTransformer_zero_one_eq_barronTransformer hm hirr hsq γ hγ T _ rfl)

theorem toContinuousLinearMap_shiftedBarronTransformer_zero_one_symm
    (S : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    ((shiftedBarronTransformer hm hirr hsq γ hγ
        0 le_rfl 1 zero_lt_one).symm S).toContinuousLinearMap =
      ((barronTransformer hm hirr hsq γ hγ 1 zero_le_one).symm
        S).toContinuousLinearMap := by
  rw [← SpectralBarronSpace.invQuantumFourierL1_fourierSymbol _,
    ← SpectralBarronSpace.invQuantumFourierL1_fourierSymbol _]
  congr 1
  rw [Lp.ext_iff]
  filter_upwards [fourierSymbol_shiftedBarronTransformer_symm
      hm hirr hsq γ hγ 0 le_rfl 1 zero_lt_one S,
    fourierSymbol_barronTransformer_symm hm hirr hsq γ hγ 1 zero_le_one S] with ξ h1 h2
  rw [h1, h2, Real.rpow_neg_one]

/-- The bounded inverse operator `𝔔_{γ,α}⁻¹ : 𝔟^s_γ(H) →L[ℂ] 𝔟^s_γ(H)` viewed as a self-map
of `𝔟^s_γ(H)` via the inclusion `𝔟^{s+2}_γ(H) ↪ 𝔟^s_γ(H)`. -/
def shiftedBarronResolvent (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α) :
    SpectralBarronSpace hm hirr hsq γ hγ s →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ s :=
  (spectralBarronInclusionCLM hm hirr hsq γ hγ s (s + 2) (by linarith)).comp
    (shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα).symm.toContinuousLinearMap

theorem shiftedBarronResolvent_def (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α) :
    (shiftedBarronResolvent hm hirr hsq γ hγ s hs α hα :
      SpectralBarronSpace hm hirr hsq γ hγ s →
        SpectralBarronSpace hm hirr hsq γ hγ s) =
      fun T ↦ spectralBarronInclusionCLM hm hirr hsq γ hγ s (s + 2) (by linarith)
        ((shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα).symm T) := by rfl

@[simp, grind =]
theorem shiftedBarronResolvent_apply (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    shiftedBarronResolvent hm hirr hsq γ hγ s hs α hα T =
      spectralBarronInclusionCLM hm hirr hsq γ hγ s (s + 2) (by linarith)
        ((shiftedBarronTransformer hm hirr hsq γ hγ s hs α hα).symm T) := by rfl

theorem toContinuousLinearMap_shiftedBarronResolvent (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (shiftedBarronResolvent hm hirr hsq γ hγ s hs α hα T).toContinuousLinearMap =
      ((shiftedBarronTransformer hm hirr hsq γ hγ s hs α
        hα).symm T).toContinuousLinearMap := by
  rw [shiftedBarronResolvent_apply, toContinuousLinearMap_spectralBarronInclusionCLM]

theorem fourierSymbol_shiftedBarronResolvent_ae (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ((shiftedBarronResolvent hm hirr hsq γ hγ s hs α hα T).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ : PontryaginDual G ↦
        (((α + γ ξ ^ 2)⁻¹ : ℝ) : ℂ) * (T.fourierSymbol : PontryaginDual G → ℂ) ξ := by
  rw [shiftedBarronResolvent_apply, fourierSymbol_spectralBarronInclusionCLM]
  exact fourierSymbol_shiftedBarronTransformer_symm hm hirr hsq γ hγ s hs α hα T

/-- **Theorem 3.10** (`qBarron_spaces.tex:369-381`): for `s ≥ 0` and `α > 0`,
`‖𝔔_{γ,α}⁻¹ T‖_{𝔟^s} ≤ (1 / α) * ‖T‖_{𝔟^s}`. -/
theorem norm_shiftedBarronResolvent_apply_le (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α)
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ‖shiftedBarronResolvent hm hirr hsq γ hγ s hs α hα T‖ ≤ (1 / α) * ‖T‖ := by
  let R := shiftedBarronResolvent hm hirr hsq γ hγ s hs α hα T
  rw [R.norm_eq_integral, T.norm_eq_integral, ← integral_const_mul]
  refine integral_mono_ae (integrable_weight_mul_norm_fourierSymbol R)
    ((integrable_weight_mul_norm_fourierSymbol T).const_mul _) ?_
  filter_upwards [fourierSymbol_shiftedBarronResolvent_ae
    hm hirr hsq γ hγ s hs α hα T] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
    one_div, ← mul_assoc, mul_comm (barronSymbolWeight γ s ξ) (α + γ ξ ^ 2)⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hα (by linarith [sq_nonneg (γ ξ)]))
    (mul_nonneg (barronSymbolWeight_nonneg γ s ξ) (norm_nonneg _))

theorem norm_shiftedBarronResolvent_le (s : ℝ) (hs : 0 ≤ s) (α : ℝ) (hα : 0 < α) :
    ‖shiftedBarronResolvent hm hirr hsq γ hγ s hs α hα‖ ≤ 1 / α :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_shiftedBarronResolvent_apply_le hm hirr hsq γ hγ s hs α hα)

end LaplacianAndResolvent

end Papers.arxiv_2509_14676

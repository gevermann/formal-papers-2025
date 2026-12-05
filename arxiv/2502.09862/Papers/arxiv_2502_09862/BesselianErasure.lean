module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Geetika Verma, Ram
   Narayan Mohapatra, "Robustness of infinite frames and Besselian structures",
   arXiv:2502.09862, https://arxiv.org/abs/2502.09862. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09862.Defs
public import Papers.arxiv_2502_09862.MRC
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Bridging Sets and Robustness of Besselian Frames

Formalization of Subsection 4.1 (Remark 4.7, Theorem 4.8, and Proposition 4.9) of
Mondal–Verma–Mohapatra, *Robustness of infinite frames and Besselian structures*
(`arXiv:2502.09862`), proved under standard Lean axioms.

## Main declarations

- **Bridging sets and Remark 4.7**: `bridgeMatrix`, `partialReconCLM`, `bridgingSupplementCLM`,
  `reducedErrorCLM`, `IsBridgeSet`, `reducedErrorCLM_comp_self_eq_zero`,
  `isUnit_partialReconCLM_add_bridgingSupplementCLM`, `exists_isBridgeSet_iff_satisfiesMRC`,
  `exists_isBridgeSet_dualFamily_iff_satisfiesMRC`.
- **Theorem 4.8 (1-erasure robustness of Besselian frames)**:
  `isErasureRobust_one_iff_exists_nonzero_memℓp_hasSum_zero` (proved for arbitrary Hilbert frames
  via Baire category in `ker Θ_F^*`), `besselianFrame_isErasureRobust_one_iff`,
  `besselianFrame_isErasureRobust_one_iff_ordered`.
- **Proposition 4.9 (projected orthonormal bases, repairs and counterexample)**:
  `isParsevalFrame_orthogonalProjection_hilbertBasis`,
  `orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`,
  `besselian_orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`,
  `counterexample_prop4_9_not_besselian`, `witness_besselian_erasureRobust_one`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp Matrix

namespace Papers.arxiv_2502_09862

/-! ### Bridging sets, bridge matrix, and Remark 4.7 -/

section BridgingSet

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- The bridge matrix `Ξ(F, G, Λ, δ)` (Subsection 4.1, eq. (4.3)) with entries
`Ξ(F, G, Λ, δ)_{j, ℓ} = ⟪g ℓ, f j⟫_𝕜` (matching the paper's `⟨f_{λ_j}, g_{δ_ℓ}⟩` under Lean's
conjugate-linear-in-first-argument inner product convention). -/
def bridgeMatrix (f g : ι → H) (Λ δ : Finset ι) : Matrix Λ δ 𝕜 :=
  Matrix.of fun j l ↦ ⟪g l.1, f j.1⟫_𝕜

variable (𝕜) in
/-- Definitional equation for `bridgeMatrix`. -/
theorem bridgeMatrix_def (f g : ι → H) (Λ δ : Finset ι) :
    bridgeMatrix 𝕜 f g Λ δ = Matrix.of fun j l ↦ ⟪g l.1, f j.1⟫_𝕜 := by rfl

/-- Entrywise evaluation of `bridgeMatrix`. -/
@[simp] theorem bridgeMatrix_apply (f g : ι → H) (Λ δ : Finset ι) (j : Λ) (l : δ) :
    bridgeMatrix 𝕜 f g Λ δ j l = ⟪g l.1, f j.1⟫_𝕜 := by rfl

variable (𝕜) in
/-- A finite subset `δ ⊂ Λᶜ` is a *bridge set* for a dual frame pair `(f, g)` and finite erasure
set `Λ` (Subsection 4.1, eq. (4.3)) if `δ` is disjoint from `Λ` and there exists a matrix
`C : Matrix δ Λ 𝕜` solving `Ξ(f, g, Λ, δ) * C = Ξ(f, g, Λ, Λ)`. -/
def IsBridgeSet (f g : ι → H) (Λ δ : Finset ι) : Prop :=
  Disjoint δ Λ ∧ ∃ C : Matrix δ Λ 𝕜, bridgeMatrix 𝕜 f g Λ δ * C = bridgeMatrix 𝕜 f g Λ Λ

variable (𝕜) in
/-- Definitional equation for `IsBridgeSet`. -/
theorem isBridgeSet_def (f g : ι → H) (Λ δ : Finset ι) :
    IsBridgeSet 𝕜 f g Λ δ =
      (Disjoint δ Λ ∧ ∃ C : Matrix δ Λ 𝕜, bridgeMatrix 𝕜 f g Λ δ * C = bridgeMatrix 𝕜 f g Λ Λ) :=
  by rfl

/-- Characterization of `IsBridgeSet`. -/
@[simp] theorem isBridgeSet_iff {f g : ι → H} {Λ δ : Finset ι} :
    IsBridgeSet 𝕜 f g Λ δ ↔
      Disjoint δ Λ ∧ ∃ C : Matrix δ Λ 𝕜, bridgeMatrix 𝕜 f g Λ δ * C = bridgeMatrix 𝕜 f g Λ Λ :=
  by rfl

/-- Matrix-equation formulation of bridging is equivalent to approximating each erased `g k`
(`k ∈ Λ`) by a finite linear combination `g' k ∈ span {g ℓ | ℓ ∈ δ}` matching all inner products
against `{f j | j ∈ Λ}`. -/
theorem isBridgeSet_iff_exists_span_approx {f g : ι → H} {Λ δ : Finset ι} :
    IsBridgeSet 𝕜 f g Λ δ ↔
      Disjoint δ Λ ∧ ∃ c : Λ → δ → 𝕜,
        ∀ j k : Λ, ⟪∑ l : δ, c k l • g l.1, f j.1⟫_𝕜 = ⟪g k.1, f j.1⟫_𝕜 := by
  rw [isBridgeSet_iff]
  constructor
  · rintro ⟨hdisj, C, hC⟩
    refine ⟨hdisj, fun k l ↦ starRingEnd 𝕜 (C l k), fun j k ↦ ?_⟩
    have hjk := congrFun (congrFun hC j) k
    simp only [Matrix.mul_apply, bridgeMatrix_apply] at hjk
    rw [sum_inner]
    calc ∑ l : δ, ⟪(starRingEnd 𝕜 (C l k)) • g l.1, f j.1⟫_𝕜
        = ∑ l : δ, ⟪g l.1, f j.1⟫_𝕜 * C l k := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [inner_smul_left, starRingEnd_self_apply, mul_comm]
      _ = ⟪g k.1, f j.1⟫_𝕜 := hjk
  · rintro ⟨hdisj, c, hc⟩
    refine ⟨hdisj, Matrix.of fun l k ↦ starRingEnd 𝕜 (c k l), ?_⟩
    ext j k
    rw [Matrix.mul_apply]
    simp only [bridgeMatrix_apply, Matrix.of_apply]
    have hjk := hc j k
    rw [sum_inner] at hjk
    calc ∑ l : δ, ⟪g l.1, f j.1⟫_𝕜 * starRingEnd 𝕜 (c k l)
        = ∑ l : δ, ⟪c k l • g l.1, f j.1⟫_𝕜 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [inner_smul_left, mul_comm]
      _ = ⟪g k.1, f j.1⟫_𝕜 := hjk

/-- Partial reconstruction operator `R_Λ x = ∑'_{i ∉ Λ} ⟪g i, x⟫ • f i` (Section 3, line 129). -/
def partialReconCLM [CompleteSpace H] {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg) (Λ : Finset ι) :
    H →L[𝕜] H :=
  (bessel_restrict hf.isBesselFamily (· ∉ Λ)).synthesisCLM.comp
    (bessel_restrict hg.isBesselFamily (· ∉ Λ)).analysisCLM

/-- Definitional equation for `partialReconCLM`. -/
theorem partialReconCLM_def [CompleteSpace H] {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg) (Λ : Finset ι) :
    partialReconCLM hf hg Λ =
      (bessel_restrict hf.isBesselFamily (· ∉ Λ)).synthesisCLM.comp
        (bessel_restrict hg.isBesselFamily (· ∉ Λ)).analysisCLM := by rfl

/-- Series evaluation of the partial reconstruction operator `R_Λ`. -/
theorem hasSum_partialReconCLM [CompleteSpace H] {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg) (Λ : Finset ι) (x : H) :
    HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪g i.1, x⟫_𝕜 • f i.1) (partialReconCLM hf hg Λ x) := by
  simpa [partialReconCLM_def, ContinuousLinearMap.comp_apply, IsBesselFamily.analysisCLM_apply]
    using (bessel_restrict hf.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
      ((bessel_restrict hg.isBesselFamily (· ∉ Λ)).analysisCLM x)

variable (𝕜) in
/-- Bridging supplement operator `B_Λ x = ∑_{k ∈ Λ} ⟪g' k, x⟫ • f k` (Subsection 4.1, line 322).
-/
def bridgingSupplementCLM (f : ι → H) (Λ : Finset ι) (g' : Λ → H) : H →L[𝕜] H :=
  ∑ k : Λ, (innerSL 𝕜 (g' k)).smulRight (f k.1)

variable (𝕜) in
/-- Definitional equation for `bridgingSupplementCLM`. -/
theorem bridgingSupplementCLM_def (f : ι → H) (Λ : Finset ι) (g' : Λ → H) :
    bridgingSupplementCLM 𝕜 f Λ g' = ∑ k : Λ, (innerSL 𝕜 (g' k)).smulRight (f k.1) := by rfl

/-- Evaluation formula for `bridgingSupplementCLM`. -/
@[simp] theorem bridgingSupplementCLM_apply (f : ι → H) (Λ : Finset ι) (g' : Λ → H) (x : H) :
    bridgingSupplementCLM 𝕜 f Λ g' x = ∑ k : Λ, ⟪g' k, x⟫_𝕜 • f k.1 := by
  rw [bridgingSupplementCLM_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Reduced error operator `Ẽ_Λ = I - R_Λ - B_Λ` (Subsection 4.1, line 322). -/
def reducedErrorCLM [CompleteSpace H] {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg) (Λ : Finset ι) (g' : Λ → H) :
    H →L[𝕜] H :=
  ContinuousLinearMap.id 𝕜 H - partialReconCLM hf hg Λ - bridgingSupplementCLM 𝕜 f Λ g'

/-- Definitional equation for `reducedErrorCLM`. -/
theorem reducedErrorCLM_def [CompleteSpace H] {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg) (Λ : Finset ι) (g' : Λ → H) :
    reducedErrorCLM hf hg Λ g' =
      ContinuousLinearMap.id 𝕜 H - partialReconCLM hf hg Λ - bridgingSupplementCLM 𝕜 f Λ g' :=
  by rfl

/-- For a dual frame pair `(f, g)`, the reduced error operator evaluates as
`Ẽ_Λ x = ∑_{k ∈ Λ} ⟪g k - g' k, x⟫ • f k`. -/
theorem reducedErrorCLM_apply [CompleteSpace H] {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg)
    (hdual : IsDualFrame 𝕜 f g) (Λ : Finset ι) (g' : Λ → H) (x : H) :
    reducedErrorCLM hf hg Λ g' x = ∑ k : Λ, ⟪g k.1 - g' k, x⟫_𝕜 • f k.1 := by
  classical
  have hcomp : hf.isBesselFamily.synthesisCLM.comp hg.isBesselFamily.analysisCLM =
      ContinuousLinearMap.id 𝕜 H :=
    (isDualFrame_iff_synthesisCLM_comp_analysisCLM hg hf).mp (isDualFrame_symm.mp hdual)
  have hsplit := synthesisCLM_comp_analysisCLM_split hf.isBesselFamily hg.isBesselFamily Λ
  rw [hcomp] at hsplit
  have hx := congrArg (fun L : H →L[𝕜] H ↦ L x) hsplit
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hx
  rw [synthesisCLM_comp_analysisCLM_restrict_finset_apply hf.isBesselFamily hg.isBesselFamily Λ x]
    at hx
  have hsub : x - partialReconCLM hf hg Λ x = ∑ k ∈ Λ, ⟪g k, x⟫_𝕜 • f k := by
    change x - (bessel_restrict hf.isBesselFamily (· ∉ Λ)).synthesisCLM
      ((bessel_restrict hg.isBesselFamily (· ∉ Λ)).analysisCLM x) = _
    exact (eq_sub_of_add_eq hx).symm
  rw [reducedErrorCLM_def, sub_apply, sub_apply, ContinuousLinearMap.id_apply, hsub,
    bridgingSupplementCLM_apply, ← Finset.sum_coe_sort Λ (fun k ↦ ⟪g k, x⟫_𝕜 • f k),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sub_left, sub_smul]

/-- When the bridge equations `⟪g' k, f j⟫ = ⟪g k, f j⟫` hold for all `j, k ∈ Λ`, the reduced
error operator is nilpotent of order 2: `Ẽ_Λ ∘ Ẽ_Λ = 0`. -/
theorem reducedErrorCLM_comp_self_eq_zero [CompleteSpace H] {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg)
    (hdual : IsDualFrame 𝕜 f g) (Λ : Finset ι) (g' : Λ → H)
    (hbridge : ∀ j k : Λ, ⟪g' k, f j.1⟫_𝕜 = ⟪g k.1, f j.1⟫_𝕜) :
    (reducedErrorCLM hf hg Λ g').comp (reducedErrorCLM hf hg Λ g') = 0 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  rw [reducedErrorCLM_apply hf hg hdual Λ g', reducedErrorCLM_apply hf hg hdual Λ g']
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : ⟪g k.1 - g' k, ∑ j : Λ, ⟪g j.1 - g' j, x⟫_𝕜 • f j.1⟫_𝕜 = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right]
    have hkj : ⟪g k.1 - g' k, f j.1⟫_𝕜 = 0 := by
      rw [inner_sub_left, hbridge j k, sub_self]
    rw [hkj, mul_zero]
  rw [h0, zero_smul]

/-- When the bridge equations hold, the bridged reconstruction operator `R_Λ + B_Λ` is invertible
with explicit inverse `I + Ẽ_Λ`. -/
theorem isUnit_partialReconCLM_add_bridgingSupplementCLM [CompleteSpace H] {f g : ι → H}
    {Af Bf Ag Bg : ℝ} (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg)
    (hdual : IsDualFrame 𝕜 f g) (Λ : Finset ι) (g' : Λ → H)
    (hbridge : ∀ j k : Λ, ⟪g' k, f j.1⟫_𝕜 = ⟪g k.1, f j.1⟫_𝕜) :
    IsUnit (partialReconCLM hf hg Λ + bridgingSupplementCLM 𝕜 f Λ g') := by
  let E : H →L[𝕜] H := reducedErrorCLM hf hg Λ g'
  have hE2 : ∀ x : H, E (E x) = 0 := fun x ↦ by
    have hcomp := reducedErrorCLM_comp_self_eq_zero hf hg hdual Λ g' hbridge
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : H →L[𝕜] H ↦ L x) hcomp
  have hRB : partialReconCLM hf hg Λ + bridgingSupplementCLM 𝕜 f Λ g' =
      ContinuousLinearMap.id 𝕜 H - E := by
    simp only [E, reducedErrorCLM_def]
    abel
  rw [hRB]
  refine ⟨⟨ContinuousLinearMap.id 𝕜 H - E, ContinuousLinearMap.id 𝕜 H + E, ?_, ?_⟩, rfl⟩
  · ext x
    change (ContinuousLinearMap.id 𝕜 H - E) ((ContinuousLinearMap.id 𝕜 H + E) x) = x
    simp [map_add, hE2 x]
  · ext x
    change (ContinuousLinearMap.id 𝕜 H + E) ((ContinuousLinearMap.id 𝕜 H - E) x) = x
    simp [map_sub, hE2 x]

/-- **Remark 4.7** (Larson–Scholze 2015, Subsection 4.1, line 346): for a dual frame pair `(f, g)`
and a finite erasure set `Λ`, there exists a finite bridge set `δ ⊂ Λᶜ` if and only if `Λ`
satisfies the Minimal Redundancy Condition for the analysis frame `g`. -/
theorem exists_isBridgeSet_iff_satisfiesMRC [CompleteSpace H] {f g : ι → H}
    (hdual : IsDualFrame 𝕜 f g) (Λ : Finset ι) :
    (∃ δ : Finset ι, IsBridgeSet 𝕜 f g Λ δ) ↔ SatisfiesMRC 𝕜 g Λ := by
  classical
  obtain ⟨Af, Bf, hf⟩ := isFrame_iff.mp (isDualFrame_iff.mp hdual).1
  obtain ⟨Ag, Bg, hg⟩ := isFrame_iff.mp (isDualFrame_iff.mp hdual).2.1
  constructor
  · rintro ⟨δ, hbr⟩
    obtain ⟨hdisj, c, hc⟩ := isBridgeSet_iff_exists_span_approx.mp hbr
    let g' : Λ → H := fun k ↦ ∑ l : δ, c k l • g l.1
    have hunit := isUnit_partialReconCLM_add_bridgingSupplementCLM hf hg hdual Λ g' hc
    rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
    intro x hx
    have hR0 : partialReconCLM hf hg Λ x = 0 := by
      have h1 := hasSum_partialReconCLM hf hg Λ x
      have h2 : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪g i.1, x⟫_𝕜 • f i.1) 0 := by
        have hzero : (fun i : {i : ι // i ∉ Λ} ↦ ⟪g i.1, x⟫_𝕜 • f i.1) = 0 := by
          ext i
          have hgi : ⟪g i.1, x⟫_𝕜 = 0 := hx (g i.1) ⟨i.1, i.2, rfl⟩
          simp [hgi]
        rw [hzero]
        exact hasSum_zero
      exact h1.unique h2
    have hB0 : bridgingSupplementCLM 𝕜 f Λ g' x = 0 := by
      rw [bridgingSupplementCLM_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hgk : ⟪g' k, x⟫_𝕜 = 0 := by
        simp only [g', sum_inner]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hl_not : l.1 ∉ Λ := Finset.disjoint_left.mp hdisj l.2
        have hgl : ⟪g l.1, x⟫_𝕜 = 0 := hx (g l.1) ⟨l.1, hl_not, rfl⟩
        rw [inner_smul_left, hgl, mul_zero]
      rw [hgk, zero_smul]
    have hRBx : (partialReconCLM hf hg Λ + bridgingSupplementCLM 𝕜 f Λ g') x = 0 := by
      rw [add_apply, hR0, hB0, add_zero]
    rcases hunit with ⟨u, hu⟩
    have hinv : (u.inv * u.val) x = x := by rw [u.inv_val]; rfl
    have hcomp : (u.inv * u.val) x = u.inv (u.val x) := rfl
    rw [hcomp, hu, hRBx, map_zero] at hinv
    exact hinv.symm
  · intro hMRC
    let T : H →L[𝕜] (Λ → 𝕜) := ContinuousLinearMap.pi fun j : Λ ↦ innerSL 𝕜 (f j.1)
    let W : Submodule 𝕜 H := Submodule.span 𝕜 (g '' ((Λ : Set ι)ᶜ))
    have hW_dense : Dense (W : Set H) := satisfiesMRC_iff.mp hMRC
    have hTW_closed : IsClosed (Submodule.map (T : H →ₗ[𝕜] (Λ → 𝕜)) W : Set (Λ → 𝕜)) :=
      Submodule.isClosed_of_finiteDimensional _
    have hT_mem : ∀ k : Λ, T (g k.1) ∈ Submodule.map (T : H →ₗ[𝕜] (Λ → 𝕜)) W := by
      intro k
      have hcl : T (g k.1) ∈ closure (T '' (W : Set H)) := by
        have h1 : g k.1 ∈ closure (W : Set H) := hW_dense (g k.1)
        exact image_closure_subset_closure_image T.continuous ⟨g k.1, h1, rfl⟩
      have hset : (T '' (W : Set H)) = (Submodule.map (T : H →ₗ[𝕜] (Λ → 𝕜)) W : Set (Λ → 𝕜)) :=
        rfl
      rw [hset, hTW_closed.closure_eq] at hcl
      exact hcl
    have hex_fin : ∀ k : Λ, ∃ δk : Finset ι, Disjoint δk Λ ∧ ∃ ck : ι → 𝕜,
        T (∑ l ∈ δk, ck l • g l) = T (g k.1) := by
      intro k
      obtain ⟨w, hwW, hTw⟩ := hT_mem k
      change w ∈ Submodule.span 𝕜 (g '' ((Λ : Set ι)ᶜ)) at hwW
      rw [Submodule.mem_span_image_iff_exists_fun] at hwW
      obtain ⟨s, hs, ck, hck⟩ := hwW
      have hdisj_s : Disjoint s Λ := by
        rw [Finset.disjoint_left]
        intro l hl
        exact hs hl
      let ck' : ι → 𝕜 := fun l ↦ if hl : l ∈ s then ck ⟨l, hl⟩ else 0
      have hsum_ck : (∑ l ∈ s, ck' l • g l) = w := by
        rw [← Finset.sum_coe_sort s (fun l ↦ ck' l • g l), ← hck]
        refine Finset.sum_congr rfl fun l _ ↦ by simp [ck', l.2]
      exact ⟨s, hdisj_s, ck', by rw [hsum_ck]; exact hTw⟩
    choose δk hδk_disj ck hck using hex_fin
    let δ : Finset ι := Finset.univ.biUnion δk
    have hδ_disj : Disjoint δ Λ := by
      rw [Finset.disjoint_biUnion_left]
      intro k _
      exact hδk_disj k
    refine ⟨δ, isBridgeSet_iff_exists_span_approx.mpr ⟨hδ_disj,
      fun k l ↦ if l.1 ∈ δk k then ck k l.1 else 0, fun j k ↦ ?_⟩⟩
    have hsum_eq : (∑ l : δ, (if l.1 ∈ δk k then ck k l.1 else 0) • g l.1) =
        ∑ l ∈ δk k, ck k l • g l := by
      rw [Finset.sum_coe_sort δ (fun l ↦ (if l ∈ δk k then ck k l else 0) • g l)]
      have hsub : δk k ⊆ δ := Finset.subset_biUnion_of_mem δk (Finset.mem_univ k)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun l hl ↦ by simp [hl]
      · intro l _ hl; simp [hl]
    rw [hsum_eq]
    have hTj : T (∑ l ∈ δk k, ck k l • g l) j = T (g k.1) j := congrFun (hck k) j
    have hTj' : ⟪f j.1, ∑ l ∈ δk k, ck k l • g l⟫_𝕜 = ⟪f j.1, g k.1⟫_𝕜 := by
      simpa only [T, ContinuousLinearMap.pi_apply, innerSL_apply_apply] using hTj
    have hconj := congrArg (starRingEnd 𝕜) hTj'
    simpa [inner_conj_symm] using hconj

/-- For a frame `f` and its canonical dual `S_F⁻¹ f`, a finite bridge set exists for an erasure
set `Λ` if and only if `Λ` satisfies MRC for `f`. -/
theorem exists_isBridgeSet_dualFamily_iff_satisfiesMRC [CompleteSpace H] {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (Λ : Finset ι) :
    (∃ δ : Finset ι, IsBridgeSet 𝕜 f hf.dualFamily Λ δ) ↔ SatisfiesMRC 𝕜 f Λ := by
  rw [exists_isBridgeSet_iff_satisfiesMRC (isDualFrame_dualFamily hf) Λ,
    ← satisfiesMRC_dualFamily_iff hf Λ]

end BridgingSet

/-! ### Theorem 4.8: Characterization of 1-erasure robustness via Baire category -/

section OneErasureRobustness

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private theorem continuous_lp_coord (m : ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x m) := by
  have heq : (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x m) =
      fun x ↦ ⟪lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m (1 : 𝕜), x⟫_𝕜 := by
    ext x
    simpa using (lp.inner_single_left (𝕜 := 𝕜) (G := fun _ : ℕ ↦ 𝕜) m (1 : 𝕜) x).symm
  rw [heq]
  exact (innerSL 𝕜 (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m (1 : 𝕜))).continuous

private theorem hasSum_smul_of_memℓp {f : ℕ → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    {a : ℕ → 𝕜} (ha : Memℓp a 2) :
    HasSum (fun i : ℕ ↦ a i • f i) (hf.isBesselFamily.synthesisCLM ⟨a, ha⟩) :=
  hf.isBesselFamily.hasSum_synthesisCLM ⟨a, ha⟩

private theorem exists_ker_nonzero_at {f : ℕ → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (hrob : IsErasureRobust 𝕜 f 1) (m : ℕ) :
    ∃ c : lp (fun _ : ℕ ↦ 𝕜) 2,
      hf.isBesselFamily.synthesisCLM c = 0 ∧ (c : ℕ → 𝕜) m ≠ 0 := by
  obtain ⟨Ac, Bc, hfc⟩ := isFrame_iff.mp ((isErasureRobust_iff.mp hrob).2 {m} (by simp))
  have hexp : HasSum (fun j : {j : ℕ // j ∉ ({m} : Finset ℕ)} ↦
      ⟪hfc.dualFamily j, f m⟫_𝕜 • f j.1) (f m) :=
    hfc.hasSum_inner_dualFamily_smul (f m)
  have hb_mem : Memℓp (fun j : {j : ℕ // j ∉ ({m} : Finset ℕ)} ↦
      ⟪hfc.dualFamily j, f m⟫_𝕜) 2 :=
    hfc.isHilbertFrame_dualFamily.isBesselFamily.memℓp (f m)
  let cFun : ℕ → 𝕜 := fun i ↦
    if hi : i ∈ ({m} : Finset ℕ) then 1 else -⟪hfc.dualFamily ⟨i, hi⟩, f m⟫_𝕜
  have hc_mem : Memℓp cFun 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
    have hsub : Summable (fun j : {j : ℕ // j ∉ ({m} : Finset ℕ)} ↦
        ‖⟪hfc.dualFamily j, f m⟫_𝕜‖ ^ (2 : ℝ)) := by
      have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hb_mem
      rwa [h2] at h
    have hcompl : Summable (fun j : {j : ℕ // j ∈ (({m} : Finset ℕ) : Set ℕ)ᶜ} ↦
        ‖cFun j.1‖ ^ (2 : ℝ)) :=
      hsub.congr fun j ↦ by
        have hnot : j.1 ∉ ({m} : Finset ℕ) := j.2
        simp only [cFun, hnot, ↓reduceDIte, norm_neg]
    have hfin : Summable (fun j : {j : ℕ // j ∈ (({m} : Finset ℕ) : Set ℕ)} ↦
        ‖cFun j.1‖ ^ (2 : ℝ)) :=
      (hasSum_fintype _).summable
    exact (HasSum.add_compl (f := fun i : ℕ ↦ ‖cFun i‖ ^ (2 : ℝ))
      (s := (({m} : Finset ℕ) : Set ℕ)) hfin.hasSum hcompl.hasSum).summable
  let c : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨cFun, hc_mem⟩
  have h1 : HasSum (fun j : {j : ℕ // j ∈ (({m} : Finset ℕ) : Set ℕ)} ↦
      cFun j.1 • f j.1) (f m) := by
    have hfin := hasSum_fintype
      (fun j : {j : ℕ // j ∈ (({m} : Finset ℕ) : Set ℕ)} ↦ cFun j.1 • f j.1)
    have hval : (∑ j : {j : ℕ // j ∈ (({m} : Finset ℕ) : Set ℕ)}, cFun j.1 • f j.1) = f m := by
      rw [Finset.sum_eq_single (⟨m, by simp⟩ : {j : ℕ // j ∈ (({m} : Finset ℕ) : Set ℕ)})]
      · simp [cFun]
      · intro j _ hj
        exact absurd (Subtype.ext (by simpa using j.2)) hj
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rwa [hval] at hfin
  have h2 : HasSum (fun j : {j : ℕ // j ∈ (({m} : Finset ℕ) : Set ℕ)ᶜ} ↦
      cFun j.1 • f j.1) (-f m) := by
    refine hexp.neg.congr_fun fun j ↦ ?_
    have hnot : j.1 ∉ ({m} : Finset ℕ) := j.2
    simp only [cFun, hnot, ↓reduceDIte, neg_smul]
  have hc_sum : HasSum (fun i : ℕ ↦ c i • f i) 0 := by
    have hadd := HasSum.add_compl (f := fun i : ℕ ↦ cFun i • f i)
      (s := (({m} : Finset ℕ) : Set ℕ)) h1 h2
    rw [add_neg_cancel] at hadd
    exact hadd
  refine ⟨c, (hf.isBesselFamily.hasSum_synthesisCLM c).unique hc_sum, ?_⟩
  change cFun m ≠ 0
  simp [cFun]

/-- **General 1-erasure robustness characterization** (proved for arbitrary Hilbert frames via the
Baire Category Theorem in `ker Θ_F^* ⊆ ℓ²(ℕ)`): a Hilbert frame `f : ℕ → H` is `1`-erasure robust
if and only if there exists an everywhere-nonzero `ℓ²` sequence `a` with `∑' i, a i • f i = 0`. -/
theorem isErasureRobust_one_iff_exists_nonzero_memℓp_hasSum_zero {f : ℕ → H} (hf : IsFrame 𝕜 f) :
    IsErasureRobust 𝕜 f 1 ↔
      ∃ a : ℕ → 𝕜, (∀ i : ℕ, a i ≠ 0) ∧ Memℓp a 2 ∧ HasSum (fun i : ℕ ↦ a i • f i) 0 := by
  obtain ⟨A, B, hfb⟩ := isFrame_iff.mp hf
  constructor
  · intro hrob
    let K : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
      LinearMap.ker (hfb.isBesselFamily.synthesisCLM : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] H)
    have hKclosed : IsClosed (K : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
      have heq : (K : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) =
          (hfb.isBesselFamily.synthesisCLM) ⁻¹' {0} := rfl
      rw [heq]
      exact isClosed_singleton.preimage hfb.isBesselFamily.synthesisCLM.continuous
    have : CompleteSpace K := hKclosed.completeSpace_coe
    let U : ℕ → Set K := fun m ↦ {a : K | (a.1 : ℕ → 𝕜) m ≠ 0}
    have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦
      isOpen_ne_fun ((continuous_lp_coord m).comp continuous_subtype_val) continuous_const
    have hU_dense : ∀ m : ℕ, Dense (U m) := fun m ↦ by
      obtain ⟨c, hc_ker, hcm⟩ := exists_ker_nonzero_at hfb hrob m
      let cK : K := ⟨c, hc_ker⟩
      rw [Metric.dense_iff]
      intro a r hr
      by_cases ham : (a.1 : ℕ → 𝕜) m ≠ 0
      · exact ⟨a, Metric.mem_ball_self hr, ham⟩
      · push Not at ham
        let t : ℝ := r / (2 * (‖cK‖ + 1))
        have ht_pos : 0 < t := div_pos hr (by positivity)
        have htc : t * ‖cK‖ < r := by
          have h1 : 0 < 2 * (‖cK‖ + 1) := by positivity
          rw [show t * ‖cK‖ = r * (‖cK‖ / (2 * (‖cK‖ + 1))) by simp [t]; ring]
          have hlt : ‖cK‖ / (2 * (‖cK‖ + 1)) < 1 := by
            rw [div_lt_one h1]
            linarith [norm_nonneg cK]
          nlinarith
        let b : K := a + (t : 𝕜) • cK
        refine ⟨b, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : b - a = (t : 𝕜) • cK := by simp [b]
          rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos]
          exact htc
        · change (b.1 : ℕ → 𝕜) m ≠ 0
          have hbm : (b.1 : ℕ → 𝕜) m = (t : 𝕜) * (c : ℕ → 𝕜) m := by
            change (a.1 : ℕ → 𝕜) m + (t : 𝕜) * (c : ℕ → 𝕜) m = _
            rw [ham, zero_add]
          rw [hbm]
          exact mul_ne_zero (RCLike.ofReal_ne_zero.mpr (ne_of_gt ht_pos)) hcm
    have hdense_inter : Dense (⋂ m : ℕ, U m) :=
      dense_iInter_of_isOpen_nat hU_open hU_dense
    obtain ⟨a, ha⟩ := hdense_inter.nonempty
    refine ⟨(a.1 : ℕ → 𝕜), fun m ↦ Set.mem_iInter.mp ha m, a.1.2, ?_⟩
    have hker : hfb.isBesselFamily.synthesisCLM a.1 = 0 := a.2
    simpa [hker] using hfb.isBesselFamily.hasSum_synthesisCLM a.1
  · rintro ⟨a, ha_ne, _, hsum⟩
    rw [isErasureRobust_iff_forall_satisfiesMRC]
    refine ⟨hf, fun Λ hΛ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hΛ
    rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
    intro x hx
    refine hfb.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    by_cases him : i = m
    · subst him
      have hinner : HasSum (fun j : ℕ ↦ a j * ⟪x, f j⟫_𝕜) 0 := by
        simpa [innerSL_apply_apply, inner_smul_right, inner_zero_right] using
          (innerSL 𝕜 x).hasSum hsum
      have hsingle : HasSum (fun j : ℕ ↦ a j * ⟪x, f j⟫_𝕜) (a i * ⟪x, f i⟫_𝕜) := by
        refine hasSum_single i fun j hji ↦ ?_
        have h0 : ⟪f j, x⟫_𝕜 = 0 := hx (f j) ⟨j, by simp [hji], rfl⟩
        have h0' : ⟪x, f j⟫_𝕜 = 0 := by rw [← inner_conj_symm, h0, map_zero]
        rw [h0', mul_zero]
      have hprod : a i * ⟪x, f i⟫_𝕜 = 0 := hsingle.unique hinner
      have hxf : ⟪x, f i⟫_𝕜 = 0 := (mul_eq_zero.mp hprod).resolve_left (ha_ne i)
      rw [← inner_conj_symm, hxf, map_zero]
    · exact hx (f i) ⟨i, by simp [him], rfl⟩

/-- **Theorem 4.8** (unconditional series form, Subsection 4.1, line 360): a Besselian frame `f`
is `1`-erasure robust iff there exists an everywhere-nonzero `ℓ²` sequence `a` with
`∑' i, a i • f i = 0`. -/
theorem besselianFrame_isErasureRobust_one_iff {f : ℕ → H} (hf : IsBesselianFrame 𝕜 f) :
    IsErasureRobust 𝕜 f 1 ↔
      ∃ a : ℕ → 𝕜, (∀ i : ℕ, a i ≠ 0) ∧ Memℓp a 2 ∧ HasSum (fun i : ℕ ↦ a i • f i) 0 :=
  isErasureRobust_one_iff_exists_nonzero_memℓp_hasSum_zero (isBesselianFrame_iff.mp hf).1

/-- **Theorem 4.8** (ordered partial-sum form, Subsection 4.1, line 360): a Besselian frame `f` is
`1`-erasure robust iff there exists an everywhere-nonzero sequence `a ∈ ℓ²(ℕ)` whose ordered
partial sums `∑_{i < N} a i • f i` converge to `0`. -/
theorem besselianFrame_isErasureRobust_one_iff_ordered {f : ℕ → H} (hf : IsBesselianFrame 𝕜 f) :
    IsErasureRobust 𝕜 f 1 ↔
      ∃ a : ℕ → 𝕜, (∀ i : ℕ, a i ≠ 0) ∧ Memℓp a 2 ∧
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • f i) atTop (𝓝 0) := by
  rw [besselianFrame_isErasureRobust_one_iff hf]
  obtain ⟨A, B, hfb⟩ := isFrame_iff.mp (isBesselianFrame_iff.mp hf).1
  constructor
  · rintro ⟨a, ha_ne, ha_mem, hsum⟩
    exact ⟨a, ha_ne, ha_mem, hsum.tendsto_sum_nat⟩
  · rintro ⟨a, ha_ne, ha_mem, htend⟩
    have hsum := hasSum_smul_of_memℓp hfb ha_mem
    have h0 : hfb.isBesselFamily.synthesisCLM ⟨a, ha_mem⟩ = 0 :=
      tendsto_nhds_unique hsum.tendsto_sum_nat htend
    rw [h0] at hsum
    exact ⟨a, ha_ne, ha_mem, hsum⟩

/-- For a Besselian frame `f`, the `Memℓp a 2` condition in Theorem 4.8 is automatic from ordered
convergence of `∑_{i < N} a i • f i` to `0`. -/
theorem besselianFrame_isErasureRobust_one_iff_ordered_convergence {f : ℕ → H}
    (hf : IsBesselianFrame 𝕜 f) :
    IsErasureRobust 𝕜 f 1 ↔
      ∃ a : ℕ → 𝕜, (∀ i : ℕ, a i ≠ 0) ∧
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • f i) atTop (𝓝 0) := by
  rw [besselianFrame_isErasureRobust_one_iff_ordered hf]
  constructor
  · rintro ⟨a, ha_ne, _, htend⟩
    exact ⟨a, ha_ne, htend⟩
  · rintro ⟨a, ha_ne, htend⟩
    exact ⟨a, ha_ne, (isBesselianFrame_iff.mp hf).2 a ⟨0, htend⟩, htend⟩

end OneErasureRobustness

/-! ### Proposition 4.9: Projected orthonormal bases, sharp repairs, and counterexample -/

section ProjectedBasis

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Projecting an orthonormal basis `e` onto a closed subspace `K` yields a Parseval frame for `K`.
-/
theorem isParsevalFrame_orthogonalProjection_hilbertBasis {ι : Type*}
    (e : HilbertBasis ι 𝕜 H) (K : Submodule 𝕜 H) [CompleteSpace K] :
    IsParsevalFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (e i)) := by
  rw [isParsevalFrame_iff, isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun y ↦ ?_⟩
  have hinner : (fun i : ι ↦ ‖⟪K.orthogonalProjectionOnto (e i), y⟫_𝕜‖ ^ 2) =
      fun i : ι ↦ ‖⟪e i, (y : H)⟫_𝕜‖ ^ 2 := by
    ext i
    congr 2
    change ⟪((K.orthogonalProjectionOnto (e i) : K) : H), (y : H)⟫_𝕜 = ⟪e i, (y : H)⟫_𝕜
    have horth : ⟪e i - (K.orthogonalProjectionOnto (e i) : H), (y : H)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' K _).mp (K.sub_starProjection_mem_orthogonal (e i)) (y : H) y.2
    rw [inner_sub_left, sub_eq_zero] at horth
    exact horth.symm
  rw [hinner]
  exact (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 (y : H)

/-- The range of `I - P_K` equals the orthogonal complement `Kᗮ`. -/
theorem range_id_sub_starProjection_eq_orthogonal (K : Submodule 𝕜 H) [CompleteSpace K] :
    LinearMap.range ((ContinuousLinearMap.id 𝕜 H - K.starProjection) : H →ₗ[𝕜] H) = Kᗮ := by
  ext x
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    change y - K.starProjection y ∈ Kᗮ
    exact K.sub_starProjection_mem_orthogonal y
  · intro hx
    refine ⟨x, ?_⟩
    change x - K.starProjection x = x
    rw [(Submodule.starProjection_apply_eq_zero_iff K).mpr hx, sub_zero]

/-- Equivalence between conditions (ii) and (iii) of Proposition 4.9 for any orthonormal basis `e`
and closed subspace `K`. -/
theorem exists_nonzero_memℓp_proj_hasSum_zero_iff_orthogonal (e : HilbertBasis ℕ 𝕜 H)
    (K : Submodule 𝕜 H) [CompleteSpace K] :
    (∃ a : ℕ → 𝕜, (∀ i : ℕ, a i ≠ 0) ∧ Memℓp a 2 ∧
      HasSum (fun i : ℕ ↦ a i • K.orthogonalProjectionOnto (e i)) 0) ↔
    (∃ f ∈ LinearMap.range ((ContinuousLinearMap.id 𝕜 H - K.starProjection) : H →ₗ[𝕜] H),
      ∀ i : ℕ, ⟪e i, f⟫_𝕜 ≠ 0) := by
  rw [range_id_sub_starProjection_eq_orthogonal]
  constructor
  · rintro ⟨a, ha_ne, ha_mem, hsum⟩
    let f : H := e.repr.symm ⟨a, ha_mem⟩
    have hf_repr : ∀ i : ℕ, ⟪e i, f⟫_𝕜 = a i := fun i ↦ by
      rw [← e.repr_apply_apply f i]
      change (e.repr (e.repr.symm ⟨a, ha_mem⟩) : ℕ → 𝕜) i = a i
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hf_sum : HasSum (fun i : ℕ ↦ a i • e i) f := by
      refine (e.hasSum_repr f).congr_fun fun i ↦ ?_
      rw [e.repr_apply_apply, hf_repr i]
    have hPf : K.orthogonalProjectionOnto f = 0 := by
      have h1 : HasSum (fun i : ℕ ↦ a i • K.orthogonalProjectionOnto (e i))
          (K.orthogonalProjectionOnto f) := by
        simpa [map_smul] using K.orthogonalProjectionOnto.hasSum hf_sum
      exact h1.unique hsum
    have hf_orth : f ∈ Kᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff K]
      change ((K.orthogonalProjectionOnto f : K) : H) = 0
      rw [hPf, Submodule.coe_zero]
    exact ⟨f, hf_orth, fun i ↦ by rw [hf_repr i]; exact ha_ne i⟩
  · rintro ⟨f, hf_orth, hf_ne⟩
    let a : ℕ → 𝕜 := fun i ↦ ⟪e i, f⟫_𝕜
    have ha_mem : Memℓp a 2 :=
      (isParsevalFrame_iff.mp e.isParsevalFrame).isBesselFamily.memℓp f
    have hf_sum : HasSum (fun i : ℕ ↦ a i • e i) f := by
      refine (e.hasSum_repr f).congr_fun fun i ↦ ?_
      rw [e.repr_apply_apply]
    have hPf : K.orthogonalProjectionOnto f = 0 := by
      apply Subtype.ext
      change K.starProjection f = 0
      exact (Submodule.starProjection_apply_eq_zero_iff K).mpr hf_orth
    have hsum : HasSum (fun i : ℕ ↦ a i • K.orthogonalProjectionOnto (e i)) 0 := by
      rw [← hPf]
      simpa [map_smul] using K.orthogonalProjectionOnto.hasSum hf_sum
    exact ⟨a, hf_ne, ha_mem, hsum⟩

/-- **Proposition 4.9 — Sharp Repair (a)** (dropping "Besselian" from (i), Subsection 4.1, line
406): for an orthonormal basis `e` and orthogonal projection onto a closed subspace `K`, the
projected Parseval frame `{P e_i}` is `1`-erasure robust iff (ii) there exists an everywhere-nonzero
`ℓ²` sequence `a` with `∑' i, a i • P e_i = 0`, iff (iii) there exists `f ∈ (I - P)H` with
`⟪e i, f⟫ ≠ 0` for all `i`. -/
theorem orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae
    (e : HilbertBasis ℕ 𝕜 H) (K : Submodule 𝕜 H) [CompleteSpace K] :
    List.TFAE
      [ IsErasureRobust 𝕜 (fun i ↦ K.orthogonalProjectionOnto (e i)) 1,
        ∃ a : ℕ → 𝕜, (∀ i : ℕ, a i ≠ 0) ∧ Memℓp a 2 ∧
          HasSum (fun i : ℕ ↦ a i • K.orthogonalProjectionOnto (e i)) 0,
        ∃ f ∈ LinearMap.range ((ContinuousLinearMap.id 𝕜 H - K.starProjection) : H →ₗ[𝕜] H),
          ∀ i : ℕ, ⟪e i, f⟫_𝕜 ≠ 0 ] := by
  have hframe : IsFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (e i)) :=
    isFrame_of_isHilbertFrame (isParsevalFrame_iff.mp
      (isParsevalFrame_orthogonalProjection_hilbertBasis e K))
  tfae_have 1 ↔ 2 := isErasureRobust_one_iff_exists_nonzero_memℓp_hasSum_zero hframe
  tfae_have 2 ↔ 3 := exists_nonzero_memℓp_proj_hasSum_zero_iff_orthogonal e K
  tfae_finish

/-- **Proposition 4.9 — Sharp Repair (b)** (under the standing hypothesis that `{P e_i}` is a
Besselian frame for `K`, Subsection 4.1, line 406): conditions (i), (ii), and (iii) are equivalent,
including ordered series convergence. -/
theorem besselian_orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae
    (e : HilbertBasis ℕ 𝕜 H) (K : Submodule 𝕜 H) [CompleteSpace K]
    (hbess : IsBesselianFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (e i))) :
    List.TFAE
      [ IsBesselianFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (e i)) ∧
          IsErasureRobust 𝕜 (fun i ↦ K.orthogonalProjectionOnto (e i)) 1,
        ∃ a : ℕ → 𝕜, (∀ i : ℕ, a i ≠ 0) ∧ Memℓp a 2 ∧
          Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • K.orthogonalProjectionOnto (e i))
            atTop (𝓝 0),
        ∃ f ∈ LinearMap.range ((ContinuousLinearMap.id 𝕜 H - K.starProjection) : H →ₗ[𝕜] H),
          ∀ i : ℕ, ⟪e i, f⟫_𝕜 ≠ 0 ] := by
  have h12_ord := besselianFrame_isErasureRobust_one_iff_ordered hbess
  have h12_sum := besselianFrame_isErasureRobust_one_iff hbess
  have h23 := exists_nonzero_memℓp_proj_hasSum_zero_iff_orthogonal e K
  tfae_have 1 ↔ 2 := by
    rw [and_iff_right hbess, h12_ord]
  tfae_have 2 ↔ 3 := by
    rw [← h12_ord, h12_sum, h23]
  tfae_finish

end ProjectedBasis

/-! ### Counterexample to literal Proposition 4.9 and positive Besselian witness -/

section CounterexampleAndWitness

private abbrev l2C := lp (fun _ : ℕ ↦ ℂ) 2

private def stdBasis : HilbertBasis ℕ ℂ l2C :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ l2C)

private theorem inner_stdBasis (n : ℕ) (x : l2C) : ⟪stdBasis n, x⟫_ℂ = x n := by
  rw [← stdBasis.repr_apply_apply x n]
  rfl

/-- Paired-block subspace `K = {x ∈ ℓ²(ℕ, ℂ) | ∀ k, x (2k) = x (2k+1)}`. -/
private def pairedSubspace : Submodule ℂ l2C where
  carrier := {x : l2C | ∀ k : ℕ, x (2 * k) = x (2 * k + 1)}
  add_mem' {x y} hx hy k := by simp [hx k, hy k]
  zero_mem' k := by simp
  smul_mem' c {x} hx k := by simp [hx k]

private theorem isClosed_pairedSubspace : IsClosed (pairedSubspace : Set l2C) := by
  have heq : (pairedSubspace : Set l2C) =
      ⋂ k : ℕ, {x : l2C | x (2 * k) = x (2 * k + 1)} := by
    ext x
    change (∀ k : ℕ, x (2 * k) = x (2 * k + 1)) ↔ _
    simp
  rw [heq]
  exact isClosed_iInter fun k ↦
    isClosed_eq (continuous_lp_coord (𝕜 := ℂ) (2 * k)) (continuous_lp_coord (𝕜 := ℂ) (2 * k + 1))

private theorem proj_paired_even_eq_odd (k : ℕ) :
    have : CompleteSpace pairedSubspace := isClosed_pairedSubspace.completeSpace_coe
    pairedSubspace.orthogonalProjectionOnto (stdBasis (2 * k)) =
      pairedSubspace.orthogonalProjectionOnto (stdBasis (2 * k + 1)) := by
  have : CompleteSpace pairedSubspace := isClosed_pairedSubspace.completeSpace_coe
  have hdiff : stdBasis (2 * k) - stdBasis (2 * k + 1) ∈ pairedSubspaceᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    rw [inner_sub_left, inner_stdBasis, inner_stdBasis, hx k, sub_self]
  have h0 : pairedSubspace.starProjection (stdBasis (2 * k) - stdBasis (2 * k + 1)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff pairedSubspace).mpr hdiff
  rw [map_sub, sub_eq_zero] at h0
  exact Subtype.ext h0

private theorem paired_mem_orth_of_alt {y : l2C} (hy : ∀ k : ℕ, y (2 * k) = -y (2 * k + 1)) :
    y ∈ pairedSubspaceᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ ↦ ⟪x n, y n⟫_ℂ) := (lp.hasSum_inner (𝕜 := ℂ) x y).summable
  have h2 : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range (2 * m), ⟪x n, y n⟫_ℂ)
      atTop (𝓝 (∑' n : ℕ, ⟪x n, y n⟫_ℂ)) :=
    hsum.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ 2 * m by omega) tendsto_id)
  have hzero_term : ∀ k : ℕ, ⟪x (2 * k), y (2 * k)⟫_ℂ + ⟪x (2 * k + 1), y (2 * k + 1)⟫_ℂ = 0 :=
    fun k ↦ by rw [hx k, hy k, inner_neg_right, neg_add_cancel]
  have hsum2 : ∀ m : ℕ, (∑ n ∈ Finset.range (2 * m), ⟪x n, y n⟫_ℂ) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, zero_add, hzero_term m]
  have h0 : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range (2 * m), ⟪x n, y n⟫_ℂ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun m ↦ (hsum2 m).symm
  exact tendsto_nhds_unique h2 h0

private theorem not_finiteDimensional_pairedSubspace : ¬ FiniteDimensional ℂ pairedSubspace := by
  intro hfin
  let u : ℕ → pairedSubspace := fun k ↦
    ⟨lp.single 2 (2 * k) (1 : ℂ) + lp.single 2 (2 * k + 1) (1 : ℂ), fun j ↦ by
      simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · have h1 : 2 * j ≠ 2 * k := by omega
        have h2 : 2 * j ≠ 2 * k + 1 := by omega
        have h3 : 2 * j + 1 ≠ 2 * k := by omega
        simp [h1, h2, h3]⟩
  have hlin : LinearIndependent ℂ u := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hc_amb : (∑ k ∈ s, c k • (u k : l2C)) = 0 := by
      simpa using congrArg Subtype.val hc
    have hval := congrArg (fun x : l2C ↦ ⟪stdBasis (2 * i), x⟫_ℂ) hc_amb
    rw [inner_zero_right, inner_sum, Finset.sum_eq_single i] at hval
    · rw [inner_smul_right, inner_stdBasis] at hval
      have hu : ((u i : l2C) : ℕ → ℂ) (2 * i) = 1 := by
        change (lp.single 2 (2 * i) (1 : ℂ) : ℕ → ℂ) (2 * i) +
          (lp.single 2 (2 * i + 1) (1 : ℂ) : ℕ → ℂ) (2 * i) = 1
        simp [lp.single_apply]
      rw [hu, mul_one] at hval
      exact hval
    · intro k _ hki
      rw [inner_smul_right, inner_stdBasis]
      have hu : ((u k : l2C) : ℕ → ℂ) (2 * i) = 0 := by
        change (lp.single 2 (2 * k) (1 : ℂ) : ℕ → ℂ) (2 * i) +
          (lp.single 2 (2 * k + 1) (1 : ℂ) : ℕ → ℂ) (2 * i) = 0
        have hne1 : 2 * i ≠ 2 * k := by omega
        have hne2 : 2 * i ≠ 2 * k + 1 := by omega
        simp [lp.single_apply, hne1, hne2]
      rw [hu, mul_zero]
    · intro hnot; exact absurd hi hnot
  let n : ℕ := Module.finrank ℂ pairedSubspace + 1
  have hlin_fin : LinearIndependent ℂ (fun j : Fin n ↦ u j.1) :=
    hlin.comp (fun j : Fin n ↦ j.1) Fin.val_injective
  have hle := hlin_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- **Counterexample to the literal Besselian claim in Proposition 4.9** (Subsection 4.1, line
406): on `ℓ²(ℕ, ℂ)` with its standard Hilbert basis `e`, the infinite-dimensional closed
paired-block subspace `K = {x | ∀ k, x (2k) = x (2k+1)}` satisfies conditions (iii) and (ii) and
`{P_K e_i}` is a `1`-erasure robust Parseval frame for `K`, yet `{P_K e_i}` is **not** a Besselian
frame (the alternating non-`ℓ²` sequence `a(2k) = (k+1)^{-1/2}`, `a(2k+1) = -(k+1)^{-1/2}` has
partial sums converging to `0`). -/
theorem counterexample_prop4_9_not_besselian :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    ∃ (K : Submodule ℂ H) (_ : CompleteSpace K),
      ¬ FiniteDimensional ℂ K ∧
      (∃ f ∈ LinearMap.range ((ContinuousLinearMap.id ℂ H - K.starProjection) : H →ₗ[ℂ] H),
        ∀ i : ℕ, ⟪e i, f⟫_ℂ ≠ 0) ∧
      (∃ a : ℕ → ℂ, (∀ i : ℕ, a i ≠ 0) ∧ Memℓp a 2 ∧
        HasSum (fun i : ℕ ↦ a i • K.orthogonalProjectionOnto (e i)) 0) ∧
      IsErasureRobust ℂ (fun i : ℕ ↦ K.orthogonalProjectionOnto (e i)) 1 ∧
      ¬ IsBesselianFrame ℂ (fun i : ℕ ↦ K.orthogonalProjectionOnto (e i)) := by
  have : CompleteSpace pairedSubspace := isClosed_pairedSubspace.completeSpace_coe
  let fFun : ℕ → ℂ := fun n ↦ if n % 2 = 0 then (2 : ℂ)⁻¹ ^ (n / 2) else -((2 : ℂ)⁻¹ ^ (n / 2))
  have hf_mem : Memℓp fFun 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
    have hdom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hdom.mul_left 2)
    have hnorm : ‖fFun n‖ = ((2 : ℝ)⁻¹) ^ (n / 2) := by
      by_cases hmod : n % 2 = 0
      · simp [fFun, hmod]
      · simp [fFun, hmod]
    rw [Real.rpow_two, hnorm, ← pow_mul]
    have hexp : n ≤ 2 * (n / 2) + 1 := by omega
    have hpow : ((2 : ℝ)⁻¹) ^ (2 * (n / 2)) ≤ 2 * ((2 : ℝ)⁻¹) ^ n := by
      have h1 : ((2 : ℝ)⁻¹) ^ (2 * (n / 2) + 1) ≤ ((2 : ℝ)⁻¹) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      rw [pow_succ] at h1
      linarith
    have hswap : (n / 2) * 2 = 2 * (n / 2) := mul_comm _ _
    rw [hswap]
    exact hpow
  let f : l2C := ⟨fFun, hf_mem⟩
  have hf_orth : f ∈ pairedSubspaceᗮ := paired_mem_orth_of_alt fun k ↦ by
    have h1 : (2 * k) % 2 = 0 := by omega
    have h3 : (2 * k) / 2 = k := by omega
    have h4 : (2 * k + 1) / 2 = k := by omega
    change fFun (2 * k) = -fFun (2 * k + 1)
    simp [fFun, h1, h3, h4]
  have hf_range :
      f ∈ LinearMap.range
        ((ContinuousLinearMap.id ℂ l2C - pairedSubspace.starProjection) : l2C →ₗ[ℂ] l2C) := by
    rw [range_id_sub_starProjection_eq_orthogonal]
    exact hf_orth
  have hf_ne : ∀ i : ℕ, ⟪stdBasis i, f⟫_ℂ ≠ 0 := fun i ↦ by
    rw [inner_stdBasis]
    change fFun i ≠ 0
    by_cases hmod : i % 2 = 0 <;> simp [fFun, hmod]
  have hcond3 :
      ∃ g ∈ LinearMap.range
        ((ContinuousLinearMap.id ℂ l2C - pairedSubspace.starProjection) : l2C →ₗ[ℂ] l2C),
        ∀ i : ℕ, ⟪stdBasis i, g⟫_ℂ ≠ 0 := ⟨f, hf_range, hf_ne⟩
  have htfae := orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae stdBasis pairedSubspace
  have hcond2 := (htfae.out 2 3).mpr hcond3
  have hcond1 := (htfae.out 1 3).mpr hcond3
  refine ⟨pairedSubspace, inferInstance, not_finiteDimensional_pairedSubspace,
    hcond3, hcond2, hcond1, ?_⟩
  intro hbess
  let a : ℕ → ℂ := fun n ↦
    if n % 2 = 0 then (((Real.sqrt ((n / 2 : ℕ) + 1))⁻¹ : ℝ) : ℂ)
    else -(((Real.sqrt ((n / 2 : ℕ) + 1))⁻¹ : ℝ) : ℂ)
  have hpartial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, a i • pairedSubspace.orthogonalProjectionOnto (stdBasis i)) =
        if N % 2 = 0 then 0
        else a (N - 1) • pairedSubspace.orthogonalProjectionOnto (stdBasis (N - 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hN : N % 2 = 0
      · have hN1 : (N + 1) % 2 ≠ 0 := by omega
        simp [hN, hN1]
      · obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
        have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
        have h2k_mod : (2 * k) % 2 = 0 := by omega
        have h2k_div : (2 * k) / 2 = k := by omega
        have h2k1_div : (2 * k + 1) / 2 = k := by omega
        have ha_neg : a (2 * k + 1) = -a (2 * k) := by
          simp [a, h2k_mod, h2k_div, h2k1_div]
        simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
        rw [ha_neg, ← proj_paired_even_eq_odd k, neg_smul, add_neg_cancel]
  have htend :
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
        a i • pairedSubspace.orthogonalProjectionOnto (stdBasis i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨2 * M + 2, fun N hN ↦ ?_⟩
    rw [dist_zero_right, hpartial N]
    by_cases hmod : N % 2 = 0
    · simpa [hmod] using hε
    · simp only [hmod, ↓reduceIte, norm_smul]
      have hproj_le : ‖pairedSubspace.orthogonalProjectionOnto (stdBasis (N - 1))‖ ≤ 1 := by
        have h1 : ‖pairedSubspace.orthogonalProjectionOnto (stdBasis (N - 1))‖ ≤
            ‖stdBasis (N - 1)‖ := by
          change ‖pairedSubspace.starProjection (stdBasis (N - 1))‖ ≤ _
          exact pairedSubspace.norm_starProjection_apply_le _
        simpa [stdBasis.orthonormal.1 (N - 1)] using h1
      have ha_norm : ‖a (N - 1)‖ = (Real.sqrt (((N - 1) / 2 : ℕ) + 1))⁻¹ := by
        have hmod1 : (N - 1) % 2 = 0 := by omega
        simp only [a, hmod1, ↓reduceIte, Complex.norm_real]
        exact Real.norm_of_nonneg (by positivity)
      have hge : (M : ℝ) < (((N - 1) / 2 : ℕ) : ℝ) + 1 := by
        have hnat : M ≤ (N - 1) / 2 := by omega
        exact_mod_cast (Nat.lt_succ_of_le hnat)
      have hsqrt_gt : 1 / ε < Real.sqrt (((N - 1) / 2 : ℕ) + 1) := by
        have hsq : (1 / ε) ^ 2 < (((N - 1) / 2 : ℕ) : ℝ) + 1 := by
          rw [one_div, inv_pow, ← one_div]
          exact hM.trans hge
        have hpos : 0 ≤ 1 / ε := by positivity
        rw [← Real.sqrt_sq hpos]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      have hinv_lt : (Real.sqrt (((N - 1) / 2 : ℕ) + 1))⁻¹ < ε := by
        have hpos : 0 < 1 / ε := by positivity
        have h1 : (Real.sqrt (((N - 1) / 2 : ℕ) + 1))⁻¹ < (1 / ε)⁻¹ :=
          inv_strictAnti₀ hpos hsqrt_gt
        simpa using h1
      calc ‖a (N - 1)‖ * ‖pairedSubspace.orthogonalProjectionOnto (stdBasis (N - 1))‖
          ≤ ‖a (N - 1)‖ * 1 := mul_le_mul_of_nonneg_left hproj_le (norm_nonneg _)
        _ = (Real.sqrt (((N - 1) / 2 : ℕ) + 1))⁻¹ := by rw [mul_one, ha_norm]
        _ < ε := hinv_lt
  have ha_mem : Memℓp a 2 := (isBesselianFrame_iff.mp hbess).2 a ⟨0, htend⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum : Summable (fun n : ℕ ↦ ‖a n‖ ^ (2 : ℝ)) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp ha_mem
    rwa [h2] at h
  have heven : Summable (fun k : ℕ ↦ ‖a (2 * k)‖ ^ (2 : ℝ)) :=
    hsum.comp_injective (fun _ _ h ↦ by omega)
  have hharm : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
    refine heven.congr fun k ↦ ?_
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [a, hmod, hdiv, ↓reduceIte, Real.rpow_two, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have hharm' : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm
  exact Real.not_summable_natCast_inv hharm'

/-- **Positive non-vacuity witness** for Theorem 4.8 and Proposition 4.9 Repair (b): on
`ℓ²(ℕ, ℂ)` with its standard Hilbert basis `e`, the hyperplane `K = (ℂ ∙ v)ᗮ` orthogonal to
`v k = 2⁻ᵏ` is infinite-dimensional and `{P_K e_i}` is a **Besselian** Parseval frame for `K`
that is robust to `1`-erasure. -/
theorem witness_besselian_erasureRobust_one :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    ∃ (K : Submodule ℂ H) (_ : CompleteSpace K),
      IsBesselianFrame ℂ (fun i : ℕ ↦ K.orthogonalProjectionOnto (e i)) ∧
      IsErasureRobust ℂ (fun i : ℕ ↦ K.orthogonalProjectionOnto (e i)) 1 := by
  have hv_mem : Memℓp (fun k : ℕ ↦ ((2 : ℂ)⁻¹) ^ k) 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
    have hgeom : Summable (fun k : ℕ ↦ ((4 : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.congr fun k ↦ ?_
    rw [Real.rpow_two, norm_pow]
    have hnorm : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hnorm, ← pow_mul, mul_comm, pow_mul]
    norm_num
  let v : l2C := ⟨fun k ↦ ((2 : ℂ)⁻¹) ^ k, hv_mem⟩
  let K : Submodule ℂ l2C := (Submodule.span ℂ ({v} : Set l2C))ᗮ
  have : CompleteSpace K := (Submodule.span ℂ ({v} : Set l2C)).isClosed_orthogonal.completeSpace_coe
  have hv_ne : ∀ i : ℕ, ⟪stdBasis i, v⟫_ℂ ≠ 0 := fun i ↦ by
    rw [inner_stdBasis]
    change ((2 : ℂ)⁻¹) ^ i ≠ 0
    simp
  have hv_orth_K : v ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    exact (Submodule.mem_orthogonal _ x).mp hx v (Submodule.subset_span rfl)
  have hK_range :
      v ∈ LinearMap.range ((ContinuousLinearMap.id ℂ l2C - K.starProjection) : l2C →ₗ[ℂ] l2C) := by
    rw [range_id_sub_starProjection_eq_orthogonal]
    exact hv_orth_K
  have hcond3 :
      ∃ g ∈ LinearMap.range ((ContinuousLinearMap.id ℂ l2C - K.starProjection) : l2C →ₗ[ℂ] l2C),
        ∀ i : ℕ, ⟪stdBasis i, g⟫_ℂ ≠ 0 := ⟨v, hK_range, hv_ne⟩
  have hrob : IsErasureRobust ℂ (fun i : ℕ ↦ K.orthogonalProjectionOnto (stdBasis i)) 1 :=
    ((orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae stdBasis K).out 1 3).mpr hcond3
  have hframe : IsFrame ℂ (fun i : ℕ ↦ K.orthogonalProjectionOnto (stdBasis i)) :=
    isFrame_of_isHilbertFrame (isParsevalFrame_iff.mp
      (isParsevalFrame_orthogonalProjection_hilbertBasis stdBasis K))
  have hv_norm_sq_ne : (‖v‖ ^ 2 : ℂ) ≠ 0 := by
    have hv0 : v ≠ 0 := fun h0 ↦ hv_ne 0 (by rw [h0, inner_zero_right])
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
  have hproj_eq : ∀ n : ℕ,
      (K.orthogonalProjectionOnto (stdBasis n) : l2C) =
        stdBasis n - (⟪v, stdBasis n⟫_ℂ / (‖v‖ ^ 2 : ℂ)) • v := fun n ↦ by
    let u : l2C := stdBasis n - (⟪v, stdBasis n⟫_ℂ / (‖v‖ ^ 2 : ℂ)) • v
    have hu_mem : u ∈ K := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [inner_smul_left]
      have hvu : ⟪v, u⟫_ℂ = 0 := by
        simp only [u, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
        change ⟪v, stdBasis n⟫_ℂ - ⟪v, stdBasis n⟫_ℂ / (‖v‖ ^ 2 : ℂ) * (‖v‖ ^ 2 : ℂ) = 0
        rw [div_mul_cancel₀ _ hv_norm_sq_ne, sub_self]
      rw [hvu, mul_zero]
    have hdiff_orth : stdBasis n - u ∈ Kᗮ := by
      have heq : stdBasis n - u = (⟪v, stdBasis n⟫_ℂ / (‖v‖ ^ 2 : ℂ)) • v := by simp [u]
      rw [heq]
      exact Submodule.smul_mem _ _ hv_orth_K
    have hsplit : stdBasis n = u + (stdBasis n - u) := (add_sub_cancel _ _).symm
    change K.starProjection (stdBasis n) = u
    calc K.starProjection (stdBasis n)
        = K.starProjection (u + (stdBasis n - u)) := by rw [← hsplit]
      _ = K.starProjection u + K.starProjection (stdBasis n - u) := map_add _ _ _
      _ = u + 0 := by
          rw [Submodule.starProjection_eq_self_iff.mpr hu_mem,
            (Submodule.starProjection_apply_eq_zero_iff K).mpr hdiff_orth]
      _ = u := add_zero u
  refine ⟨K, inferInstance, isBesselianFrame_iff.mpr ⟨hframe, ?_⟩, hrob⟩
  rintro a ⟨x, hx⟩
  have hx_amb :
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • (K.orthogonalProjectionOnto (stdBasis i) : l2C))
        atTop (𝓝 (x : l2C)) := by
    have hcont : Continuous (fun y : K ↦ (y : l2C)) := continuous_subtype_val
    have h := (hcont.tendsto x).comp hx
    refine h.congr fun N ↦ ?_
    change ((∑ i ∈ Finset.range N, a i • K.orthogonalProjectionOnto (stdBasis i) : K) : l2C) = _
    simp
  let cSeq : ℕ → ℂ := fun N ↦ ∑ i ∈ Finset.range N, a i * (⟪v, stdBasis i⟫_ℂ / (‖v‖ ^ 2 : ℂ))
  have hinner_partial : ∀ (k N : ℕ), k < N →
      ⟪stdBasis k, ∑ i ∈ Finset.range N, a i • (K.orthogonalProjectionOnto (stdBasis i) : l2C)⟫_ℂ =
        a k - cSeq N * ⟪stdBasis k, v⟫_ℂ := fun k N hkN ↦ by
    rw [inner_sum]
    have hterm : ∀ i : ℕ,
        ⟪stdBasis k, a i • (K.orthogonalProjectionOnto (stdBasis i) : l2C)⟫_ℂ =
          a i * ⟪stdBasis k, stdBasis i⟫_ℂ -
            (a i * (⟪v, stdBasis i⟫_ℂ / (‖v‖ ^ 2 : ℂ))) * ⟪stdBasis k, v⟫_ℂ := fun i ↦ by
      rw [inner_smul_right, hproj_eq i, inner_sub_right, inner_smul_right, mul_sub]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_eq_single k]
    · have hkk : ⟪stdBasis k, stdBasis k⟫_ℂ = 1 := by
        simpa using orthonormal_iff_ite.mp stdBasis.orthonormal k k
      rw [hkk, mul_one]
    · intro i _ hik
      rw [stdBasis.orthonormal.2 (Ne.symm hik), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hkN) hnot
  have hc_tend : Tendsto cSeq atTop (𝓝 (a 0 - ⟪stdBasis 0, (x : l2C)⟫_ℂ)) := by
    have h0_lim : Tendsto (fun N ↦ ⟪stdBasis 0,
        ∑ i ∈ Finset.range N, a i • (K.orthogonalProjectionOnto (stdBasis i) : l2C)⟫_ℂ)
        atTop (𝓝 ⟪stdBasis 0, (x : l2C)⟫_ℂ) :=
      ((innerSL ℂ (stdBasis 0)).continuous.tendsto (x : l2C)).comp hx_amb
    have hv0 : ⟪stdBasis 0, v⟫_ℂ = 1 := by
      rw [inner_stdBasis]
      change ((2 : ℂ)⁻¹) ^ 0 = 1
      simp
    have hev : ∀ᶠ N in atTop, cSeq N =
        a 0 - ⟪stdBasis 0,
          ∑ i ∈ Finset.range N, a i • (K.orthogonalProjectionOnto (stdBasis i) : l2C)⟫_ℂ := by
      refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
      have h := hinner_partial 0 N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
      rw [hv0, mul_one] at h
      linear_combination h
    exact (tendsto_const_nhds.sub h0_lim).congr' (hev.mono fun _ h ↦ h.symm)
  let c : ℂ := a 0 - ⟪stdBasis 0, (x : l2C)⟫_ℂ
  have ha_eq : a = fun k : ℕ ↦ ⟪stdBasis k, (x : l2C) + c • v⟫_ℂ := by
    ext k
    have hk_lim : Tendsto (fun N ↦ ⟪stdBasis k,
        ∑ i ∈ Finset.range N, a i • (K.orthogonalProjectionOnto (stdBasis i) : l2C)⟫_ℂ)
        atTop (𝓝 ⟪stdBasis k, (x : l2C)⟫_ℂ) :=
      ((innerSL ℂ (stdBasis k)).continuous.tendsto (x : l2C)).comp hx_amb
    have hk_lim2 : Tendsto (fun N ↦ a k - cSeq N * ⟪stdBasis k, v⟫_ℂ)
        atTop (𝓝 (a k - c * ⟪stdBasis k, v⟫_ℂ)) :=
      tendsto_const_nhds.sub (hc_tend.mul tendsto_const_nhds)
    have hev : ∀ᶠ N in atTop,
        ⟪stdBasis k, ∑ i ∈ Finset.range N,
          a i • (K.orthogonalProjectionOnto (stdBasis i) : l2C)⟫_ℂ =
        a k - cSeq N * ⟪stdBasis k, v⟫_ℂ :=
      Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ hinner_partial k N (Nat.lt_of_succ_le hN)⟩
    have heq : ⟪stdBasis k, (x : l2C)⟫_ℂ = a k - c * ⟪stdBasis k, v⟫_ℂ :=
      tendsto_nhds_unique (hk_lim.congr' hev) hk_lim2
    rw [inner_add_right, inner_smul_right]
    linear_combination -heq
  rw [ha_eq]
  exact (isParsevalFrame_iff.mp stdBasis.isParsevalFrame).isBesselFamily.memℓp ((x : l2C) + c • v)

end CounterexampleAndWitness

end Papers.arxiv_2502_09862

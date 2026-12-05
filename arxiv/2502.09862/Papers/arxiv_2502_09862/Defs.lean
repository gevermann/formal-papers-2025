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

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core Definitions and Operator Framework for Infinite Frame Robustness

Foundational definitions and operator-theoretic equivalences for the formalization of
Mondal–Verma–Mohapatra, *Robustness of infinite frames and Besselian structures*
(`arXiv:2502.09862`), built on canonical `Mathlib` and `PaperLib` carriers
(`InnerProductSpace.IsHilbertFrame`, `InnerProductSpace.IsBesselFamily`, `lp`, `HilbertBasis`).

## Main declarations

- Frame predicates: `IsFrame`, `IsDualFrame`, `IsExactFrame`, `SatisfiesMRC`, `IsErasureRobust`,
  `HasUniversalExpansionExcess`, `frameExcess`, `IsBesselianFrame`, `IsUncondBesselianFrame`.
- Restriction & splitting API: `bessel_restrict`, `frameCLM_restrict_finset_apply`,
  `frameCLM_restrict_add_compl`, `synthesisCLM_comp_analysisCLM_split`.
- Equivalences: `isFrame_iff_isUnit_frameCLM`, `satisfiesMRC_iff_isFrame_compl`,
  `satisfiesMRC_iff_isUnit_complFrameCLM`, `isExactFrame_bijective_synthesisCLM`,
  `isExactFrame_bijective_analysisCLM`, `isDualFrame_symm`, `dualFrame_sub_dualFamily_orth`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2502_09862

section CoreDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A family `f : ι → H` is a Hilbert frame for `H` if there exist frame bounds `0 < A ≤ B`
such that `InnerProductSpace.IsHilbertFrame 𝕜 f A B`. -/
def IsFrame (f : ι → H) : Prop :=
  ∃ A B : ℝ, IsHilbertFrame 𝕜 f A B

variable (𝕜) in
/-- Definitional equation for `IsFrame`. -/
theorem isFrame_def (f : ι → H) :
    IsFrame 𝕜 f = (∃ A B : ℝ, IsHilbertFrame 𝕜 f A B) := by rfl

/-- Characterization of `IsFrame`. -/
@[simp] theorem isFrame_iff {f : ι → H} :
    IsFrame 𝕜 f ↔ ∃ A B : ℝ, IsHilbertFrame 𝕜 f A B := by rfl

/-- An `(A, B)`-Hilbert frame is a frame. -/
theorem isFrame_of_isHilbertFrame {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    IsFrame 𝕜 f := isFrame_iff.mpr ⟨A, B, hf⟩

variable (𝕜) in
/-- Two frames `f, g : ι → H` form a dual frame pair if `x = ∑' i, ⟪f i, x⟫_𝕜 • g i` for all
`x : H` (Section 2, eq. (1)). Note Lean's `⟪f i, x⟫_𝕜` is linear in `x`, matching the paper's
`⟨x, f_i⟩`. -/
def IsDualFrame (f g : ι → H) : Prop :=
  IsFrame 𝕜 f ∧ IsFrame 𝕜 g ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) x

variable (𝕜) in
/-- Definitional equation for `IsDualFrame`. -/
theorem isDualFrame_def (f g : ι → H) :
    IsDualFrame 𝕜 f g =
      (IsFrame 𝕜 f ∧ IsFrame 𝕜 g ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) x) := by rfl

/-- Characterization of `IsDualFrame`. -/
@[simp] theorem isDualFrame_iff {f g : ι → H} :
    IsDualFrame 𝕜 f g ↔
      IsFrame 𝕜 f ∧ IsFrame 𝕜 g ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) x := by rfl

variable (𝕜) in
/-- A frame `f : ι → H` is *exact* (Section 4) if it becomes incomplete whenever any single
element is removed. -/
def IsExactFrame (f : ι → H) : Prop :=
  IsFrame 𝕜 f ∧ ∀ i : ι, ¬ Dense (Submodule.span 𝕜 (f '' {j : ι | j ≠ i}) : Set H)

variable (𝕜) in
/-- Definitional equation for `IsExactFrame`. -/
theorem isExactFrame_def (f : ι → H) :
    IsExactFrame 𝕜 f =
      (IsFrame 𝕜 f ∧ ∀ i : ι, ¬ Dense (Submodule.span 𝕜 (f '' {j : ι | j ≠ i}) : Set H)) := by rfl

/-- Characterization of `IsExactFrame`. -/
@[simp] theorem isExactFrame_iff {f : ι → H} :
    IsExactFrame 𝕜 f ↔
      IsFrame 𝕜 f ∧ ∀ i : ι, ¬ Dense (Submodule.span 𝕜 (f '' {j : ι | j ≠ i}) : Set H) := by rfl

variable (𝕜) in
/-- A family `f : ι → H` satisfies the *Minimal Redundancy Condition (MRC)* for a finite erasure
set `Λ : Finset ι` (Section 3) if `span {f i | i ∉ Λ}` is dense in `H`. -/
def SatisfiesMRC (f : ι → H) (Λ : Finset ι) : Prop :=
  Dense (Submodule.span 𝕜 (f '' ((Λ : Set ι)ᶜ)) : Set H)

variable (𝕜) in
/-- Definitional equation for `SatisfiesMRC`. -/
theorem satisfiesMRC_def (f : ι → H) (Λ : Finset ι) :
    SatisfiesMRC 𝕜 f Λ = Dense (Submodule.span 𝕜 (f '' ((Λ : Set ι)ᶜ)) : Set H) := by rfl

/-- Characterization of `SatisfiesMRC`. -/
@[simp] theorem satisfiesMRC_iff {f : ι → H} {Λ : Finset ι} :
    SatisfiesMRC 𝕜 f Λ ↔ Dense (Submodule.span 𝕜 (f '' ((Λ : Set ι)ᶜ)) : Set H) := by rfl

variable (𝕜) in
/-- A frame `f : ℕ → H` is *`m`-erasure robust* (Section 4) if removing any `m` elements leaves
a frame for `H`. -/
def IsErasureRobust (f : ℕ → H) (m : ℕ) : Prop :=
  IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m → IsFrame 𝕜 (fun i : {i : ℕ // i ∉ Λ} ↦ f i.1)

variable (𝕜) in
/-- Definitional equation for `IsErasureRobust`. -/
theorem isErasureRobust_def (f : ℕ → H) (m : ℕ) :
    IsErasureRobust 𝕜 f m =
      (IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m →
        IsFrame 𝕜 (fun i : {i : ℕ // i ∉ Λ} ↦ f i.1)) := by rfl

/-- Characterization of `IsErasureRobust`. -/
@[simp] theorem isErasureRobust_iff {f : ℕ → H} {m : ℕ} :
    IsErasureRobust 𝕜 f m ↔
      IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m →
        IsFrame 𝕜 (fun i : {i : ℕ // i ∉ Λ} ↦ f i.1) := by rfl

variable (𝕜) in
/-- Paper's first definition of excess `m` (Section 4, lines 281–284): for every `m`-element
subset `Λ ⊂ ℕ` and every `i ∈ Λ`, `f i` admits a convergent series expansion in `{f j | j ∉ Λ}`.
-/
def HasUniversalExpansionExcess (f : ℕ → H) (m : ℕ) : Prop :=
  IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m → ∀ i ∈ Λ,
    ∃ a : {j : ℕ // j ∉ Λ} → 𝕜, HasSum (fun j ↦ a j • f j.1) (f i)

variable (𝕜) in
/-- Definitional equation for `HasUniversalExpansionExcess`. -/
theorem hasUniversalExpansionExcess_def (f : ℕ → H) (m : ℕ) :
    HasUniversalExpansionExcess 𝕜 f m =
      (IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m → ∀ i ∈ Λ,
        ∃ a : {j : ℕ // j ∉ Λ} → 𝕜, HasSum (fun j ↦ a j • f j.1) (f i)) := by rfl

/-- Characterization of `HasUniversalExpansionExcess`. -/
@[simp] theorem hasUniversalExpansionExcess_iff {f : ℕ → H} {m : ℕ} :
    HasUniversalExpansionExcess 𝕜 f m ↔
      IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m → ∀ i ∈ Λ,
        ∃ a : {j : ℕ // j ∉ Λ} → 𝕜, HasSum (fun j ↦ a j • f j.1) (f i) := by rfl

variable (𝕜) in
/-- Standard Balan–Casazza–Heil–Landau excess of a frame `f : ℕ → H` (Section 4, line 287):
the supremum of `|α|` over index subsets `α ⊆ ℕ` whose removal preserves completeness. -/
def frameExcess (f : ℕ → H) : ℕ∞ :=
  ⨆ (α : Set ℕ) (_ : Dense (Submodule.span 𝕜 (f '' αᶜ) : Set H)), α.encard

variable (𝕜) in
/-- Definitional equation for `frameExcess`. -/
theorem frameExcess_def (f : ℕ → H) :
    frameExcess 𝕜 f =
      ⨆ (α : Set ℕ) (_ : Dense (Submodule.span 𝕜 (f '' αᶜ) : Set H)), α.encard := by rfl

variable (𝕜) in
/-- A frame `f : ℕ → H` is a *Besselian frame* (Holub 1994; Section 2 & Subsection 4.1) if
whenever the ordered series `∑_{i=0}^∞ a_i f_i` converges in `H`, the coefficient sequence lies
in `ℓ²(ℕ)`. -/
def IsBesselianFrame (f : ℕ → H) : Prop :=
  IsFrame 𝕜 f ∧ ∀ a : ℕ → 𝕜,
    (∃ x : H, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • f i) atTop (𝓝 x)) → Memℓp a 2

variable (𝕜) in
/-- Definitional equation for `IsBesselianFrame`. -/
theorem isBesselianFrame_def (f : ℕ → H) :
    IsBesselianFrame 𝕜 f =
      (IsFrame 𝕜 f ∧ ∀ a : ℕ → 𝕜,
        (∃ x : H, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • f i) atTop (𝓝 x)) →
          Memℓp a 2) := by rfl

/-- Characterization of `IsBesselianFrame`. -/
@[simp] theorem isBesselianFrame_iff {f : ℕ → H} :
    IsBesselianFrame 𝕜 f ↔
      IsFrame 𝕜 f ∧ ∀ a : ℕ → 𝕜,
        (∃ x : H, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • f i) atTop (𝓝 x)) →
          Memℓp a 2 := by rfl

variable (𝕜) in
/-- Unconditional variant of the Besselian property: whenever `∑' i, a i • f i` converges
unconditionally (`Summable`), the coefficient sequence lies in `ℓ²(ℕ)`. -/
def IsUncondBesselianFrame (f : ℕ → H) : Prop :=
  IsFrame 𝕜 f ∧ ∀ a : ℕ → 𝕜, Summable (fun i ↦ a i • f i) → Memℓp a 2

variable (𝕜) in
/-- Definitional equation for `IsUncondBesselianFrame`. -/
theorem isUncondBesselianFrame_def (f : ℕ → H) :
    IsUncondBesselianFrame 𝕜 f =
      (IsFrame 𝕜 f ∧ ∀ a : ℕ → 𝕜, Summable (fun i ↦ a i • f i) → Memℓp a 2) := by rfl

/-- Characterization of `IsUncondBesselianFrame`. -/
@[simp] theorem isUncondBesselianFrame_iff {f : ℕ → H} :
    IsUncondBesselianFrame 𝕜 f ↔
      IsFrame 𝕜 f ∧ ∀ a : ℕ → 𝕜, Summable (fun i ↦ a i • f i) → Memℓp a 2 := by rfl

/-- Every Besselian frame is unconditionally Besselian. -/
theorem IsBesselianFrame.isUncondBesselianFrame {f : ℕ → H} (hf : IsBesselianFrame 𝕜 f) :
    IsUncondBesselianFrame 𝕜 f :=
  ⟨hf.1, fun a ha ↦ hf.2 a ⟨∑' i, a i • f i, ha.hasSum.tendsto_sum_nat⟩⟩

end CoreDefs

/-! ### Restriction and splitting of Bessel families and frame operators -/

section Restriction

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Restricting a `B`-Bessel family to any predicate subtype preserves the `B`-Bessel bound. -/
theorem bessel_restrict {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (p : ι → Prop) :
    IsBesselFamily 𝕜 (fun i : Subtype p ↦ v i.1) B := by
  rw [isBesselFamily_iff]
  refine ⟨hv.nonneg, fun x ↦ ?_⟩
  have hsum : Summable (fun i : Subtype p ↦ ‖⟪v i.1, x⟫_𝕜‖ ^ 2) :=
    (hv.summable x).subtype p
  refine ⟨hsum, ?_⟩
  calc ∑' i : Subtype p, ‖⟪v i.1, x⟫_𝕜‖ ^ 2
      ≤ ∑' i : ι, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
        refine hsum.tsum_le_of_sum_le fun s ↦ ?_
        have hmap : ∑ i ∈ s, ‖⟪v i.1, x⟫_𝕜‖ ^ 2 =
            ∑ j ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        exact (hv.summable x).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    _ ≤ B * ‖x‖ ^ 2 := hv.tsum_le x

/-- Every finite family indexed by a `Fintype` is a Bessel family. -/
theorem bessel_of_fintype [Fintype ι] (v : ι → H) :
    IsBesselFamily 𝕜 v (∑ i : ι, ‖v i‖ ^ 2) := by
  rw [isBesselFamily_iff]
  refine ⟨Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _), fun x ↦
    ⟨(hasSum_fintype _).summable, ?_⟩⟩
  rw [tsum_fintype, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ‖⟪v i, x⟫_𝕜‖ ^ 2
      ≤ (‖v i‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (v i) x) 2
    _ = ‖v i‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2

/-- The frame operator of a `B`-Bessel family restricted to a finite set `Λ` evaluates as the
finite sum `∑ i ∈ Λ, ⟪v i, x⟫_𝕜 • v i`. -/
theorem frameCLM_restrict_finset_apply [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (Λ : Finset ι) (x : H) :
    (bessel_restrict hv (· ∈ Λ)).frameCLM x = ∑ i ∈ Λ, ⟪v i, x⟫_𝕜 • v i := by
  classical
  have hhas := (bessel_restrict hv (· ∈ Λ)).hasSum_synthesisCLM
    ((bessel_restrict hv (· ∈ Λ)).analysisCLM x)
  rw [← IsBesselFamily.frameCLM_apply] at hhas
  have hfin : HasSum (fun i : {i : ι // i ∈ Λ} ↦ ⟪v i.1, x⟫_𝕜 • v i.1)
      (∑ i ∈ Λ, ⟪v i, x⟫_𝕜 • v i) := by
    have h1 := hasSum_fintype (fun i : {i : ι // i ∈ Λ} ↦ ⟪v i.1, x⟫_𝕜 • v i.1)
    rwa [Finset.sum_coe_sort Λ (fun i ↦ ⟪v i, x⟫_𝕜 • v i)] at h1
  have hhas' : HasSum (fun i : {i : ι // i ∈ Λ} ↦ ⟪v i.1, x⟫_𝕜 • v i.1)
      ((bessel_restrict hv (· ∈ Λ)).frameCLM x) := by
    simpa [IsBesselFamily.analysisCLM_apply] using hhas
  exact hhas'.unique hfin

/-- The synthesis-analysis composition `Θ_u^* ∘ Θ_v` splits additively across a finite set `Λ`
and its complement `Λᶜ`. -/
theorem synthesisCLM_comp_analysisCLM_split [CompleteSpace H] {u v : ι → H} {Bu Bv : ℝ}
    (hu : IsBesselFamily 𝕜 u Bu) (hv : IsBesselFamily 𝕜 v Bv) (Λ : Finset ι) :
    (bessel_restrict hu (· ∈ Λ)).synthesisCLM.comp (bessel_restrict hv (· ∈ Λ)).analysisCLM +
      (bessel_restrict hu (· ∉ Λ)).synthesisCLM.comp (bessel_restrict hv (· ∉ Λ)).analysisCLM =
      hu.synthesisCLM.comp hv.analysisCLM := by
  classical
  ext x
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  have h1 : HasSum (fun i : {i : ι // i ∈ Λ} ↦ ⟪v i.1, x⟫_𝕜 • u i.1)
      ((bessel_restrict hu (· ∈ Λ)).synthesisCLM
        ((bessel_restrict hv (· ∈ Λ)).analysisCLM x)) := by
    simpa [IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hu (· ∈ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hv (· ∈ Λ)).analysisCLM x)
  have h2 : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪v i.1, x⟫_𝕜 • u i.1)
      ((bessel_restrict hu (· ∉ Λ)).synthesisCLM
        ((bessel_restrict hv (· ∉ Λ)).analysisCLM x)) := by
    simpa [IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hu (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hv (· ∉ Λ)).analysisCLM x)
  have htot : HasSum (fun i : ι ↦ ⟪v i, x⟫_𝕜 • u i)
      (hu.synthesisCLM (hv.analysisCLM x)) := by
    simpa [IsBesselFamily.analysisCLM_apply] using
      hu.hasSum_synthesisCLM (hv.analysisCLM x)
  have hadd : HasSum (fun i : ι ↦ ⟪v i, x⟫_𝕜 • u i)
      ((bessel_restrict hu (· ∈ Λ)).synthesisCLM
          ((bessel_restrict hv (· ∈ Λ)).analysisCLM x) +
        (bessel_restrict hu (· ∉ Λ)).synthesisCLM
          ((bessel_restrict hv (· ∉ Λ)).analysisCLM x)) :=
    h1.add_compl h2
  exact hadd.unique htot

/-- The frame operator splits additively across a finite set `Λ` and its complement `Λᶜ`. -/
theorem frameCLM_restrict_add_compl [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (Λ : Finset ι) :
    (bessel_restrict hv (· ∈ Λ)).frameCLM + (bessel_restrict hv (· ∉ Λ)).frameCLM =
      hv.frameCLM := by
  simpa [IsBesselFamily.frameCLM_def] using synthesisCLM_comp_analysisCLM_split hv hv Λ

/-- Synthesis-analysis composition for a finite restriction `Λ` evaluates as the finite sum
`∑ i ∈ Λ, ⟪v i, x⟫_𝕜 • u i`. -/
theorem synthesisCLM_comp_analysisCLM_restrict_finset_apply [CompleteSpace H]
    {u v : ι → H} {Bu Bv : ℝ} (hu : IsBesselFamily 𝕜 u Bu) (hv : IsBesselFamily 𝕜 v Bv)
    (Λ : Finset ι) (x : H) :
    (bessel_restrict hu (· ∈ Λ)).synthesisCLM ((bessel_restrict hv (· ∈ Λ)).analysisCLM x) =
      ∑ i ∈ Λ, ⟪v i, x⟫_𝕜 • u i := by
  classical
  have hhas : HasSum (fun i : {i : ι // i ∈ Λ} ↦ ⟪v i.1, x⟫_𝕜 • u i.1)
      ((bessel_restrict hu (· ∈ Λ)).synthesisCLM
        ((bessel_restrict hv (· ∈ Λ)).analysisCLM x)) := by
    simpa [IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hu (· ∈ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hv (· ∈ Λ)).analysisCLM x)
  have hfin : HasSum (fun i : {i : ι // i ∈ Λ} ↦ ⟪v i.1, x⟫_𝕜 • u i.1)
      (∑ i ∈ Λ, ⟪v i, x⟫_𝕜 • u i) := by
    have h1 := hasSum_fintype (fun i : {i : ι // i ∈ Λ} ↦ ⟪v i.1, x⟫_𝕜 • u i.1)
    rwa [Finset.sum_coe_sort Λ (fun i ↦ ⟪v i, x⟫_𝕜 • u i)] at h1
  exact hhas.unique hfin

/-- The sum of two Bessel families is Bessel. -/
theorem bessel_add {u v : ι → H} {Bu Bv : ℝ}
    (hu : IsBesselFamily 𝕜 u Bu) (hv : IsBesselFamily 𝕜 v Bv) :
    IsBesselFamily 𝕜 (fun i ↦ u i + v i) (2 * Bu + 2 * Bv) := by
  rw [isBesselFamily_iff]
  refine ⟨by linarith [hu.nonneg, hv.nonneg], fun x ↦ ?_⟩
  have hle : ∀ i, ‖⟪u i + v i, x⟫_𝕜‖ ^ 2 ≤
      2 * ‖⟪u i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
    rw [inner_add_left]
    have h1 : ‖⟪u i, x⟫_𝕜 + ⟪v i, x⟫_𝕜‖ ≤ ‖⟪u i, x⟫_𝕜‖ + ‖⟪v i, x⟫_𝕜‖ := norm_add_le _ _
    have h2 : ‖⟪u i, x⟫_𝕜 + ⟪v i, x⟫_𝕜‖ ^ 2 ≤ (‖⟪u i, x⟫_𝕜‖ + ‖⟪v i, x⟫_𝕜‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖⟪u i, x⟫_𝕜‖ - ‖⟪v i, x⟫_𝕜‖)]
  have hdom : Summable (fun i ↦ 2 * ‖⟪u i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2) :=
    ((hu.summable x).mul_left 2).add ((hv.summable x).mul_left 2)
  have hsum : Summable (fun i ↦ ‖⟪u i + v i, x⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom
  refine ⟨hsum, ?_⟩
  calc ∑' i, ‖⟪u i + v i, x⟫_𝕜‖ ^ 2
      ≤ ∑' i, (2 * ‖⟪u i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2) :=
        hsum.tsum_le_tsum hle hdom
    _ = 2 * (∑' i, ‖⟪u i, x⟫_𝕜‖ ^ 2) + 2 * (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) := by
        rw [Summable.tsum_add ((hu.summable x).mul_left 2) ((hv.summable x).mul_left 2),
          tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * (Bu * ‖x‖ ^ 2) + 2 * (Bv * ‖x‖ ^ 2) := by linarith [hu.tsum_le x, hv.tsum_le x]
    _ = (2 * Bu + 2 * Bv) * ‖x‖ ^ 2 := by ring

/-- Negation preserves Bessel families. -/
theorem bessel_neg {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    IsBesselFamily 𝕜 (fun i ↦ -v i) B := by
  rw [isBesselFamily_iff]
  refine ⟨hv.nonneg, fun x ↦ ?_⟩
  simpa [inner_neg_left, norm_neg] using isBesselFamily_iff.mp hv |>.2 x

/-- Difference of two Bessel families is Bessel. -/
private theorem bessel_sub {u v : ι → H} {Bu Bv : ℝ}
    (hu : IsBesselFamily 𝕜 u Bu) (hv : IsBesselFamily 𝕜 v Bv) :
    IsBesselFamily 𝕜 (fun i ↦ u i - v i) (2 * Bu + 2 * Bv) := by
  simpa [sub_eq_add_neg] using bessel_add hu (bessel_neg hv)

/-- Applying a bounded linear operator `T` to a Bessel family yields a Bessel family. -/
theorem bessel_comp_clm {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H] [CompleteSpace H'] {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (T : H →L[𝕜] H') : IsBesselFamily 𝕜 (fun i ↦ T (v i)) (B * ‖T‖ ^ 2) := by
  rw [isBesselFamily_iff]
  refine ⟨mul_nonneg hv.nonneg (sq_nonneg _), fun y ↦ ?_⟩
  have heq : (fun i ↦ ‖⟪T (v i), y⟫_𝕜‖ ^ 2) = fun i ↦ ‖⟪v i, T.adjoint y⟫_𝕜‖ ^ 2 := by
    ext i; rw [ContinuousLinearMap.adjoint_inner_right]
  rw [heq]
  refine ⟨hv.summable (T.adjoint y), ?_⟩
  calc ∑' i, ‖⟪v i, T.adjoint y⟫_𝕜‖ ^ 2
      ≤ B * ‖T.adjoint y‖ ^ 2 := hv.tsum_le (T.adjoint y)
    _ ≤ B * (‖T.adjoint‖ * ‖y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (T.adjoint.le_opNorm y) 2) hv.nonneg
    _ = B * ‖T‖ ^ 2 * ‖y‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

end Restriction

/-! ### Frame invertibility, finite-rank perturbations, and MRC characterization -/

section Equivalences

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A Bessel family `v` is a Hilbert frame if and only if its frame operator `hv.frameCLM` is
invertible (`IsUnit` in `H →L[𝕜] H`). -/
theorem isFrame_iff_isUnit_frameCLM {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    IsFrame 𝕜 v ↔ IsUnit hv.frameCLM := by
  constructor
  · rw [isFrame_iff]
    rintro ⟨A, B', hf⟩
    have heq : hv.frameCLM = hf.isBesselFamily.frameCLM := by
      ext x
      have h1 : HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) (hv.frameCLM x) := by
        simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
          hv.hasSum_synthesisCLM (hv.analysisCLM x)
      have h2 : HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) (hf.isBesselFamily.frameCLM x) := by
        simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
          hf.isBesselFamily.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM x)
      exact h1.unique h2
    rw [heq]
    refine ⟨⟨hf.frameEquiv.toContinuousLinearMap, hf.frameEquiv.symm.toContinuousLinearMap,
      ?_, ?_⟩, hf.coe_frameEquiv⟩
    · ext x; exact hf.frameEquiv.apply_symm_apply x
    · ext x; exact hf.frameEquiv.symm_apply_apply x
  · rintro ⟨u, hu⟩
    let Tinv : H →L[𝕜] H := u.inv
    have hleft : ∀ x : H, Tinv (hv.frameCLM x) = x := fun x ↦ by
      have h1 : (u.inv * u.val) x = x := by rw [u.inv_val]; rfl
      have h2 : u.val = hv.frameCLM := hu
      simpa [Tinv, h2, mul_apply_eq_comp] using h1
    let M : ℝ := max ‖Tinv‖ 1
    let C : ℝ := max B 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let A : ℝ := (M ^ 2 * C)⁻¹
    have hApos : 0 < A := inv_pos.mpr (mul_pos (sq_pos_of_pos hMpos) hCpos)
    rw [isFrame_iff]
    refine ⟨A, max A B, isHilbertFrame_iff.mpr ⟨hApos, le_max_left _ _, fun x ↦
      ⟨hv.summable x, ?_, ?_⟩⟩⟩
    · have hnorm_le : ‖x‖ ≤ M * ‖hv.frameCLM x‖ := by
        calc ‖x‖ = ‖Tinv (hv.frameCLM x)‖ := by rw [hleft x]
          _ ≤ ‖Tinv‖ * ‖hv.frameCLM x‖ := Tinv.le_opNorm _
          _ ≤ M * ‖hv.frameCLM x‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have hsq : ‖x‖ ^ 2 ≤ M ^ 2 * ‖hv.frameCLM x‖ ^ 2 := by
        calc ‖x‖ ^ 2 ≤ (M * ‖hv.frameCLM x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ = M ^ 2 * ‖hv.frameCLM x‖ ^ 2 := mul_pow _ _ 2
      have hpos_le : ‖hv.frameCLM x‖ ^ 2 ≤ C * RCLike.re ⟪hv.frameCLM x, x⟫_𝕜 := by
        refine hv.isPositive_frameCLM.norm_apply_sq_le_mul_re_inner (fun y ↦ ?_) x
        rw [hv.re_inner_frameCLM_self y]
        exact (hv.tsum_le y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have hmul : ‖x‖ ^ 2 ≤ (M ^ 2 * C) * (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) := by
        rw [← hv.re_inner_frameCLM_self x]
        calc ‖x‖ ^ 2 ≤ M ^ 2 * ‖hv.frameCLM x‖ ^ 2 := hsq
          _ ≤ M ^ 2 * (C * RCLike.re ⟪hv.frameCLM x, x⟫_𝕜) :=
              mul_le_mul_of_nonneg_left hpos_le (sq_nonneg _)
          _ = (M ^ 2 * C) * RCLike.re ⟪hv.frameCLM x, x⟫_𝕜 := by ring
      have hMC : 0 < M ^ 2 * C := mul_pos (sq_pos_of_pos hMpos) hCpos
      rw [show A * ‖x‖ ^ 2 = ‖x‖ ^ 2 / (M ^ 2 * C) by simp [A, div_eq_inv_mul]]
      exact (div_le_iff₀ hMC).mpr (by linarith)
    · exact (hv.tsum_le x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Finite-rank perturbation of the identity is invertible as soon as it is injective
(Riesz–Schauder for finite-rank operators). -/
private theorem isUnit_id_sub_of_finiteDimensional_range_of_injective (K : H →L[𝕜] H)
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (K : H →ₗ[𝕜] H)))
    (hinj : Function.Injective (ContinuousLinearMap.id 𝕜 H - K)) :
    IsUnit (ContinuousLinearMap.id 𝕜 H - K) := by
  let T : H →L[𝕜] H := ContinuousLinearMap.id 𝕜 H - K
  have hsurj : Function.Surjective T := by
    let W : Submodule 𝕜 H := LinearMap.range (K : H →ₗ[𝕜] H)
    have hmap : ∀ w ∈ W, T w ∈ W := by
      rintro w ⟨u, rfl⟩
      exact ⟨u - K u, by simp [T, map_sub]⟩
    let TW : W →ₗ[𝕜] W := (T : H →ₗ[𝕜] H).restrict hmap
    have hTWinj : Function.Injective TW := by
      intro w₁ w₂ hw
      apply Subtype.ext
      exact hinj (congrArg Subtype.val hw)
    have hTWsurj : Function.Surjective TW :=
      LinearMap.surjective_of_injective hTWinj
    intro y
    obtain ⟨⟨w, hw⟩, hEq⟩ := hTWsurj ⟨K y, ⟨y, rfl⟩⟩
    refine ⟨y + w, ?_⟩
    have hTw : w - K w = K y := congrArg Subtype.val hEq
    change (y + w) - K (y + w) = y
    rw [map_add]
    calc y + w - (K y + K w) = y + ((w - K w) - K y) := by abel
      _ = y := by rw [hTw, sub_self, add_zero]
  let e : H ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, ?_, ?_⟩, ?_⟩
  · ext x; exact e.apply_symm_apply x
  · ext x; exact e.symm_apply_apply x
  · ext x; rfl

/-- A subset of vectors in a Hilbert space has dense span iff its orthogonal complement is trivial.
-/
theorem dense_span_iff_forall_inner_eq_zero (s : Set H) :
    Dense (Submodule.span 𝕜 s : Set H) ↔ ∀ x : H, (∀ v ∈ s, ⟪v, x⟫_𝕜 = 0) → x = 0 := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h x hx
    have hspan : x ∈ (Submodule.span 𝕜 s)ᗮ :=
      (Submodule.mem_orthogonal (Submodule.span 𝕜 s) x).mpr fun y hy ↦
        Submodule.span_induction (p := fun z _ ↦ ⟪z, x⟫_𝕜 = 0)
          (fun v hv ↦ hx v hv) (inner_zero_left x)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hy
    have hcl : x ∈ (Submodule.span 𝕜 s).topologicalClosureᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hsub : (Submodule.span 𝕜 s : Set H) ⊆ {z : H | ⟪z, x⟫_𝕜 = 0} := fun z hz ↦
        (Submodule.mem_orthogonal (Submodule.span 𝕜 s) x).mp hspan z hz
      have hclosed : IsClosed {z : H | ⟪z, x⟫_𝕜 = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact closure_minimal hsub hclosed hy
    exact h x hcl
  · intro h x hx
    exact h x fun v hv ↦ (Submodule.mem_orthogonal _ x).mp hx v
      (Submodule.le_topologicalClosure _ (Submodule.subset_span hv))

/-- For a Hilbert frame `f` and a finite erasure set `Λ`, the Minimal Redundancy Condition
`SatisfiesMRC 𝕜 f Λ` holds if and only if the restricted frame operator on `Λᶜ` is invertible. -/
theorem satisfiesMRC_iff_isUnit_complFrameCLM {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (Λ : Finset ι) :
    SatisfiesMRC 𝕜 f Λ ↔ IsUnit (bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM := by
  let S : H →L[𝕜] H := hf.isBesselFamily.frameCLM
  let Sinv : H →L[𝕜] H := hf.frameEquiv.symm.toContinuousLinearMap
  let SΛ : H →L[𝕜] H := (bessel_restrict hf.isBesselFamily (· ∈ Λ)).frameCLM
  let Sc : H →L[𝕜] H := (bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM
  have hsplit : SΛ + Sc = S := frameCLM_restrict_add_compl hf.isBesselFamily Λ
  constructor
  · intro hMRC
    have hker : Function.Injective Sc := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hsum0 : ∑' i : {i : ι // i ∉ Λ}, ‖⟪f i.1, x⟫_𝕜‖ ^ 2 = 0 := by
        rw [← (bessel_restrict hf.isBesselFamily (· ∉ Λ)).re_inner_frameCLM_self x, hx,
          inner_zero_left, map_zero]
      have hall : ∀ i : {i : ι // i ∉ Λ}, ⟪f i.1, x⟫_𝕜 = 0 := by
        intro i
        have hle := Summable.le_tsum
          ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).summable x) i
          (fun j _ ↦ sq_nonneg _)
        rw [hsum0] at hle
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      refine (dense_span_iff_forall_inner_eq_zero _).mp (satisfiesMRC_iff.mp hMRC) x ?_
      rintro v ⟨i, hi, rfl⟩
      exact hall ⟨i, hi⟩
    let K : H →L[𝕜] H := Sinv.comp SΛ
    have hKeq : ContinuousLinearMap.id 𝕜 H - K = Sinv.comp Sc := by
      ext x
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, K, Sinv, ContinuousLinearEquiv.coe_coe]
      have hx : SΛ x + Sc x = S x := congrArg (fun L : H →L[𝕜] H ↦ L x) hsplit
      have h1 : hf.frameEquiv.symm (SΛ x + Sc x) = x := by
        rw [hx]; exact hf.frameEquiv_symm_frameCLM x
      rw [map_add] at h1
      exact (eq_sub_of_add_eq' h1).symm
    have hKfin : FiniteDimensional 𝕜 (LinearMap.range (K : H →ₗ[𝕜] H)) := by
      have hSΛsub : LinearMap.range (SΛ : H →ₗ[𝕜] H) ≤
          Submodule.span 𝕜 (f '' (Λ : Set ι)) := by
        rintro y ⟨x, rfl⟩
        change SΛ x ∈ Submodule.span 𝕜 (f '' (Λ : Set ι))
        rw [show SΛ x = ∑ i ∈ Λ, ⟪f i, x⟫_𝕜 • f i from
          frameCLM_restrict_finset_apply hf.isBesselFamily Λ x]
        exact Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      have hspan_fin : FiniteDimensional 𝕜 (Submodule.span 𝕜 (f '' (Λ : Set ι))) :=
        FiniteDimensional.span_of_finite 𝕜 (Λ.finite_toSet.image f)
      have hSΛfin : FiniteDimensional 𝕜 (LinearMap.range (SΛ : H →ₗ[𝕜] H)) :=
        Submodule.finiteDimensional_of_le hSΛsub
      have hKsub : LinearMap.range (K : H →ₗ[𝕜] H) =
          Submodule.map (Sinv : H →ₗ[𝕜] H) (LinearMap.range (SΛ : H →ₗ[𝕜] H)) := by
        ext y; simp [K, LinearMap.mem_range, Submodule.mem_map]
      rw [hKsub]
      exact Module.Finite.map _ _
    have hKinj : Function.Injective (ContinuousLinearMap.id 𝕜 H - K) := by
      rw [hKeq]
      exact hf.frameEquiv.symm.injective.comp hker
    have hunit_comp : IsUnit (Sinv.comp Sc) := by
      rw [← hKeq]
      exact isUnit_id_sub_of_finiteDimensional_range_of_injective K hKfin hKinj
    have hSunit : IsUnit S :=
      (isFrame_iff_isUnit_frameCLM hf.isBesselFamily).mp (isFrame_of_isHilbertFrame hf)
    have hSc_eq : Sc = S.comp (Sinv.comp Sc) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, Sinv, S, ContinuousLinearEquiv.coe_coe]
      exact (hf.frameCLM_frameEquiv_symm (Sc x)).symm
    change IsUnit Sc
    rw [hSc_eq]
    exact hSunit.mul hunit_comp
  · intro hunit
    obtain ⟨A', B', hfc⟩ := isFrame_iff.mp
      ((isFrame_iff_isUnit_frameCLM (bessel_restrict hf.isBesselFamily (· ∉ Λ))).mpr hunit)
    rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
    intro x hx
    exact hfc.eq_zero_of_forall_inner_eq_zero fun i ↦ hx (f i.1) ⟨i.1, i.2, rfl⟩

/-- For a Hilbert frame `f` and a finite erasure set `Λ`, `SatisfiesMRC 𝕜 f Λ` holds if and only
if the remaining family `{f i | i ∉ Λ}` is a frame for `H` (Section 3, line 129). -/
theorem satisfiesMRC_iff_isFrame_compl {f : ι → H} (hf : IsFrame 𝕜 f) (Λ : Finset ι) :
    SatisfiesMRC 𝕜 f Λ ↔ IsFrame 𝕜 (fun i : {i : ι // i ∉ Λ} ↦ f i.1) := by
  obtain ⟨A, B, hfb⟩ := isFrame_iff.mp hf
  rw [satisfiesMRC_iff_isUnit_complFrameCLM hfb Λ,
    ← isFrame_iff_isUnit_frameCLM (bessel_restrict hfb.isBesselFamily (· ∉ Λ))]

/-- `m`-erasure robustness is equivalent to satisfying MRC for every `m`-element erasure set. -/
theorem isErasureRobust_iff_forall_satisfiesMRC {f : ℕ → H} {m : ℕ} :
    IsErasureRobust 𝕜 f m ↔
      IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m → SatisfiesMRC 𝕜 f Λ := by
  rw [isErasureRobust_iff]
  constructor
  · rintro ⟨hf, hrob⟩
    exact ⟨hf, fun Λ hΛ ↦ (satisfiesMRC_iff_isFrame_compl hf Λ).mpr (hrob Λ hΛ)⟩
  · rintro ⟨hf, hMRC⟩
    exact ⟨hf, fun Λ hΛ ↦ (satisfiesMRC_iff_isFrame_compl hf Λ).mp (hMRC Λ hΛ)⟩

/-! ### Exact frames and bijectivity of analysis/synthesis operators -/

/-- For an exact frame `f`, the synthesis operator `Θ_f^* : ℓ²(ι) → H` is bijective. -/
theorem isExactFrame_bijective_synthesisCLM {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (hex : IsExactFrame 𝕜 f) :
    Function.Bijective hf.isBesselFamily.synthesisCLM := by
  have hsurj : Function.Surjective hf.isBesselFamily.synthesisCLM :=
    (hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM).mp ⟨A, B, hf⟩
  have hinj : Function.Injective hf.isBesselFamily.synthesisCLM := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext i
    have hnot := (isExactFrame_iff.mp hex).2 i
    rw [dense_span_iff_forall_inner_eq_zero] at hnot
    push Not at hnot
    obtain ⟨w, hw, hwne⟩ := hnot
    have hwi : ⟪f i, w⟫_𝕜 ≠ 0 := by
      intro h0
      apply hwne
      refine hf.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_
      by_cases hji : j = i
      · subst hji; exact h0
      · exact hw (f j) ⟨j, hji, rfl⟩
    have hsum : HasSum (fun j ↦ c j • f j) 0 := by
      simpa [hc] using hf.isBesselFamily.hasSum_synthesisCLM c
    have h0 : HasSum (fun j ↦ c j * ⟪w, f j⟫_𝕜) 0 := by
      have h := (innerSL 𝕜 w).hasSum hsum
      simpa [innerSL_apply_apply, inner_zero_right] using h
    have h1 : HasSum (fun j ↦ starRingEnd 𝕜 (c j * ⟪w, f j⟫_𝕜)) 0 := by
      have h := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.hasSum h0
      simpa [map_zero] using h
    have hinner' : HasSum (fun j ↦ (starRingEnd 𝕜) (c j) * ⟪f j, w⟫_𝕜) 0 := by
      refine h1.congr_fun fun j ↦ ?_
      rw [map_mul, inner_conj_symm]
    have hsingle : HasSum (fun j ↦ (starRingEnd 𝕜) (c j) * ⟪f j, w⟫_𝕜)
        ((starRingEnd 𝕜) (c i) * ⟪f i, w⟫_𝕜) := by
      refine hasSum_single i fun j hji ↦ ?_
      rw [hw (f j) ⟨j, hji, rfl⟩, mul_zero]
    have hprod : (starRingEnd 𝕜) (c i) * ⟪f i, w⟫_𝕜 = 0 := hsingle.unique hinner'
    have hconj : (starRingEnd 𝕜) (c i) = 0 := (mul_eq_zero.mp hprod).resolve_right hwi
    simpa using congrArg (starRingEnd 𝕜) hconj
  exact ⟨hinj, hsurj⟩

/-- For an exact frame `f`, the analysis operator `Θ_f : H → ℓ²(ι)` is bijective. -/
theorem isExactFrame_bijective_analysisCLM {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (hex : IsExactFrame 𝕜 f) :
    Function.Bijective hf.isBesselFamily.analysisCLM := by
  have hbij := isExactFrame_bijective_synthesisCLM hf hex
  let e : lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective
    hf.isBesselFamily.synthesisCLM
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hadj : hf.isBesselFamily.analysisCLM = e.toContinuousLinearMap.adjoint := by
    rw [← hf.isBesselFamily.adjoint_synthesisCLM]; rfl
  have hleft : e.symm.toContinuousLinearMap.adjoint.comp e.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id 𝕜 H := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
        ContinuousLinearMap.id 𝕜 H := by ext x; exact e.apply_symm_apply x
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  have hright : e.toContinuousLinearMap.adjoint.comp e.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
        ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := by
      ext c i; exact congrArg (fun v : lp (fun _ : ι ↦ 𝕜) 2 ↦ v i) (e.symm_apply_apply c)
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  rw [hadj]
  refine ⟨fun x y hxy ↦ ?_, fun c ↦ ⟨e.symm.toContinuousLinearMap.adjoint c, ?_⟩⟩
  · have := congrArg (e.symm.toContinuousLinearMap.adjoint) hxy
    simpa [← ContinuousLinearMap.comp_apply, hleft] using this
  · simp [← ContinuousLinearMap.comp_apply, hright]

/-! ### Dual frame characterization and symmetry -/

/-- Dual frames are characterized by `Θ_g^* ∘ Θ_f = id`. -/
theorem isDualFrame_iff_synthesisCLM_comp_analysisCLM {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg) :
    IsDualFrame 𝕜 f g ↔
      hg.isBesselFamily.synthesisCLM.comp hf.isBesselFamily.analysisCLM =
        ContinuousLinearMap.id 𝕜 H := by
  rw [isDualFrame_iff]
  constructor
  · rintro ⟨_, _, hrec⟩
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have hhas : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i)
        (hg.isBesselFamily.synthesisCLM (hf.isBesselFamily.analysisCLM x)) := by
      simpa [IsBesselFamily.analysisCLM_apply] using
        hg.isBesselFamily.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM x)
    exact hhas.unique (hrec x)
  · intro hid
    refine ⟨isFrame_of_isHilbertFrame hf, isFrame_of_isHilbertFrame hg, fun x ↦ ?_⟩
    have hhas : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i)
        (hg.isBesselFamily.synthesisCLM (hf.isBesselFamily.analysisCLM x)) := by
      simpa [IsBesselFamily.analysisCLM_apply] using
        hg.isBesselFamily.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM x)
    have hx : hg.isBesselFamily.synthesisCLM (hf.isBesselFamily.analysisCLM x) = x :=
      congrArg (fun L : H →L[𝕜] H ↦ L x) hid
    rwa [hx] at hhas

/-- The duality relation between frames is symmetric: `g` is a dual of `f` iff `f` is a dual of
`g` (Section 2, line 104). -/
theorem isDualFrame_symm {f g : ι → H} : IsDualFrame 𝕜 f g ↔ IsDualFrame 𝕜 g f := by
  suffices h : ∀ u v : ι → H, IsDualFrame 𝕜 u v → IsDualFrame 𝕜 v u from
    ⟨h f g, h g f⟩
  intro u v huv
  have h1 := isDualFrame_iff.mp huv
  obtain ⟨Au, Bu, hu⟩ := isFrame_iff.mp h1.1
  obtain ⟨Av, Bv, hv⟩ := isFrame_iff.mp h1.2.1
  have hcomp := (isDualFrame_iff_synthesisCLM_comp_analysisCLM hu hv).mp huv
  rw [isDualFrame_iff_synthesisCLM_comp_analysisCLM hv hu]
  have hadj := congrArg ContinuousLinearMap.adjoint hcomp
  rw [ContinuousLinearMap.adjoint_comp, hv.isBesselFamily.adjoint_synthesisCLM,
    ← hu.isBesselFamily.synthesisCLM_def, ContinuousLinearMap.adjoint_id] at hadj
  exact hadj

/-- The canonical dual family `S_F⁻¹ F` is a dual frame of `F`. -/
theorem isDualFrame_dualFamily {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    IsDualFrame 𝕜 f hf.dualFamily :=
  isDualFrame_iff.mpr ⟨isFrame_of_isHilbertFrame hf,
    isFrame_of_isHilbertFrame hf.isHilbertFrame_dualFamily, hf.hasSum_inner_smul_dualFamily⟩

/-- If `g` is a dual frame of `f`, then the difference `h i = g i - S_F⁻¹ f i` is a Bessel family
satisfying `Θ_h^* ∘ Θ_f = 0` and `Θ_f^* ∘ Θ_h = 0` (Section 2, line 104). -/
theorem dualFrame_sub_dualFamily_orth {f g : ι → H} {Af Bf Ag Bg : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg)
    (hdual : IsDualFrame 𝕜 f g) :
    ∃ Bh : ℝ, ∃ hh : IsBesselFamily 𝕜 (fun i ↦ g i - hf.dualFamily i) Bh,
      hh.synthesisCLM.comp hf.isBesselFamily.analysisCLM = 0 ∧
      hf.isBesselFamily.synthesisCLM.comp hh.analysisCLM = 0 := by
  let h : ι → H := fun i ↦ g i - hf.dualFamily i
  let hh : IsBesselFamily 𝕜 h (2 * Bg + 2 * Af⁻¹) :=
    bessel_sub hg.isBesselFamily hf.isHilbertFrame_dualFamily.isBesselFamily
  have hcomp : hh.synthesisCLM.comp hf.isBesselFamily.analysisCLM = 0 := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    have h1 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) x := (isDualFrame_iff.mp hdual).2.2 x
    have h2 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • hf.dualFamily i) x :=
      hf.hasSum_inner_smul_dualFamily x
    have h3 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • h i) (x - x) := by
      simpa [h, smul_sub] using h1.sub h2
    have h4 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • h i)
        (hh.synthesisCLM (hf.isBesselFamily.analysisCLM x)) := by
      simpa [IsBesselFamily.analysisCLM_apply] using
        hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM x)
    simpa [sub_self] using h4.unique h3
  have hcomp' : hf.isBesselFamily.synthesisCLM.comp hh.analysisCLM = 0 := by
    have hadj := congrArg ContinuousLinearMap.adjoint hcomp
    rw [ContinuousLinearMap.adjoint_comp, hh.adjoint_synthesisCLM,
      ← hf.isBesselFamily.synthesisCLM_def, map_zero] at hadj
    exact hadj
  exact ⟨2 * Bg + 2 * Af⁻¹, hh, hcomp, hcomp'⟩

end Equivalences

end Papers.arxiv_2502_09862

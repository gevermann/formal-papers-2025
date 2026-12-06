module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2506_14333.GroupOperators

/-!
# Compact Group Operators, Necessity, and Exact Norms (Corollary 2.8)

Formalization of the compact-group boundedness, necessity, and exact-norm parts of Corollary 2.8
(Corollary 8, `Bdd_Lq_Lp_arXiv.tex:292-312`) from A. R. Mirotin, *Boundedness of Hausdorff-type
operators with two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`), without
`[SigmaFinite μ]`.

On a compact group, every continuous automorphism has Haar modulus `1`, so weak agreement holds
without requiring `Measurable A`; the primary compact boundedness and exact-norm theorems assume
only joint measurability `Measurable (Function.uncurry fun u x ↦ A u x)` (dropping
`[SecondCountableTopology G]` and `hA`), while `_of_secondCountable` variants derive joint
measurability from `hA : Measurable A` under `[SecondCountableTopology G]`.

## Main declarations

* `Papers.arxiv_2506_14333.hausdorffOneVarNorm_const_one`,
  `Papers.arxiv_2506_14333.agreesWeaklyWith_compact_mul`,
  `Papers.arxiv_2506_14333.agreesWeaklyWith_compact_add`.
* `Papers.arxiv_2506_14333.ae_integrable_hausdorffCompactGroupOp`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffCompactGroupOp_le`,
  `Papers.arxiv_2506_14333.memLp_hausdorffCompactGroupOp`,
  `Papers.arxiv_2506_14333.hausdorffCompactGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffCompactGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffCompactGroupOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffCompactGroupOpCLM_le` (plus `_of_secondCountable` and
  additive `*CompactAddGroupOp*` counterparts).
* `Papers.arxiv_2506_14333.integrable_and_ofReal_integral_le_of_compactGroup_eLpNorm`,
  `Papers.arxiv_2506_14333.integrable_and_ofReal_integral_le_of_compactAddGroup_eLpNorm`,
  `Papers.arxiv_2506_14333.integrable_and_integral_le_of_compactGroupOp`,
  `Papers.arxiv_2506_14333.integrable_and_integral_le_of_compactAddGroupOp`,
  `Papers.arxiv_2506_14333.norm_hausdorffCompactGroupOpCLM_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffCompactAddGroupOpCLM_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffCompactGroupOpCLM_eq_of_secondCountable`,
  `Papers.arxiv_2506_14333.norm_hausdorffCompactAddGroupOpCLM_eq_of_secondCountable`,
  `Papers.arxiv_2506_14333.norm_hausdorffCompactAddGroupOpCLM_unitAddCircle_neg_eq`.

## Source correspondence

* Section 2, Corollary 2.8(i) (Corollary 8(i), `Bdd_Lq_Lp_arXiv.tex:292-295`): compact-group
  operators (`hausdorffCompactGroupOpCLM`, `hausdorffCompactAddGroupOpCLM`).
* Section 2, Corollary 2.8(ii) (Corollary 8(ii), `Bdd_Lq_Lp_arXiv.tex:297-312`): necessity and exact
  norm equality (`integrable_and_ofReal_integral_le_of_compactGroup_eLpNorm`,
  `integrable_and_ofReal_integral_le_of_compactAddGroup_eLpNorm`,
  `integrable_and_integral_le_of_compactGroupOp`,
  `integrable_and_integral_le_of_compactAddGroupOp`, `norm_hausdorffCompactGroupOpCLM_eq`,
  `norm_hausdorffCompactAddGroupOpCLM_eq`, and
  `norm_hausdorffCompactAddGroupOpCLM_unitAddCircle_neg_eq`).
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped Braconnier ENNReal NNReal

section CompactGroupOperators

/-- Under unit constant weight `m = 1`, `hausdorffOneVarNorm Φ μ (fun _ ↦ 1) p` equals
`eLpNorm Φ 1 μ` for every measurable kernel `Φ : Ω → ℂ` and exponent `p : ℝ≥0∞`. -/
theorem hausdorffOneVarNorm_const_one {Ω : Type*} [MeasurableSpace Ω]
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (μ : Measure Ω) (p : ℝ≥0∞) :
    hausdorffOneVarNorm Φ μ (fun _ ↦ 1) p = eLpNorm Φ 1 μ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [hausdorffOneVarNorm_top, eLpNorm_one_eq_lintegral_eNorm hΦ.aestronglyMeasurable]
  · rw [hausdorffOneVarNorm_of_ne_top _ _ _ hptop,
      eLpNorm_one_eq_lintegral_eNorm hΦ.aestronglyMeasurable]
    simp

/-- On a compact topological group `G`, any automorphism family `A : Ω → (G ≃ₜ* G)` agrees weakly
with any left Haar measure `ν` with constant weight `1`. -/
theorem agreesWeaklyWith_compact_mul {Ω G : Type*} [MeasurableSpace Ω] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure Ω} {ν : Measure G} [ν.IsHaarMeasure]
    (A : Ω → (G ≃ₜ* G)) :
    AgreesWeaklyWith (fun u x ↦ A u x) μ ν ν (fun _ ↦ 1) := by
  have _ : ν.Regular := regular_of_sigmaCompactSpace_of_isHaarMeasure ν
  rw [agreesWeaklyWith_iff]
  refine ⟨measurable_const, fun _ ↦ zero_lt_one, fun u E hE _ ↦ ?_⟩
  refine ⟨hE.preimage (A u).continuous.measurable, ?_⟩
  change ν (A u ⁻¹' E) ≤ ENNReal.ofReal (1 : ℝ)⁻¹ * ν E
  rw [measure_preimage_mulEquiv ν (A u) E, mulEquivHaarChar_eq_one_of_compactSpace]
  simp

/-- On a compact topological additive group `G`, any automorphism family `A : Ω → (G ≃ₜ+ G)` agrees
weakly with any left additive Haar measure `ν` with constant weight `1`. -/
theorem agreesWeaklyWith_compact_add {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure Ω} {ν : Measure G} [ν.IsAddHaarMeasure]
    (A : Ω → (G ≃ₜ+ G)) :
    AgreesWeaklyWith (fun u x ↦ A u x) μ ν ν (fun _ ↦ 1) := by
  have _ : ν.Regular := regular_of_sigmaCompactSpace_of_isAddHaarMeasure ν
  rw [agreesWeaklyWith_iff]
  refine ⟨measurable_const, fun _ ↦ zero_lt_one, fun u E hE _ ↦ ?_⟩
  refine ⟨hE.preimage (A u).continuous.measurable, ?_⟩
  change ν (A u ⁻¹' E) ≤ ENNReal.ofReal (1 : ℝ)⁻¹ * ν E
  rw [measure_preimage_addEquiv ν (A u) E, addEquivAddHaarChar_eq_one_of_compactSpace]
  simp

private lemma hausdorffOneVarNorm_const_one_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) (p : ℝ≥0∞) :
    hausdorffOneVarNorm Φ μ (fun _ ↦ 1) p < ⊤ :=
  (hausdorffOneVarNorm_const_one hΦ μ p).symm ▸
    (memLp_one_iff_integrable.mpr hΦ_int).eLpNorm_lt_top

section CompactMultiplicative

variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Ω} {ν : Measure G}
  [ν.IsHaarMeasure]

/-- Slice integrability for `hausdorffOneVarOp` on a compact group for `1 ≤ p ≤ ∞` with
`Φ ∈ L¹(μ)`, assuming joint measurability of `A` and without `[SigmaFinite μ]` or
`[SecondCountableTopology G]`. -/
theorem ae_integrable_hausdorffCompactGroupOp {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : G → ℂ} (hf : MemLp f p ν) :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u * f (A u x)) μ :=
  ae_integrable_hausdorffOneVarOp hp hΦ hA_joint (agreesWeaklyWith_compact_mul A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) hf

/-- `L^p(ν) → L^p(ν)` seminorm bound for `hausdorffOneVarOp` on a compact group for `1 ≤ p ≤ ∞`
with `Φ ∈ L¹(μ)`, without `[SigmaFinite μ]` or `[SecondCountableTopology G]`. -/
theorem eLpNorm_hausdorffCompactGroupOp_le {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : G → ℂ} (hf : MemLp f p ν) :
    eLpNorm (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f) p ν ≤ eLpNorm Φ 1 μ * eLpNorm f p ν := by
  have hle := eLpNorm_hausdorffOneVarOp_le hp hΦ hA_joint (agreesWeaklyWith_compact_mul A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) hf
  rwa [hausdorffOneVarNorm_const_one hΦ μ p] at hle

/-- `MemLp` preservation for `hausdorffOneVarOp` on a compact group for `1 ≤ p ≤ ∞` with
`Φ ∈ L¹(μ)`, without `[SigmaFinite μ]` or `[SecondCountableTopology G]`. -/
theorem memLp_hausdorffCompactGroupOp {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : G → ℂ} (hf : MemLp f p ν) :
    MemLp (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f) p ν :=
  (eLpNorm_hausdorffCompactGroupOp_le hp hΦ hΦ_int hA_joint hf).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hΦ_int).eLpNorm_lt_top hf.eLpNorm_lt_top)

/-- Bundled bounded `ℂ`-linear one-variable Hausdorff operator `Lp ℂ p ν →L[ℂ] Lp ℂ p ν` on a
compact group for `1 ≤ p ≤ ∞` with `Φ ∈ L¹(μ)`, without `[SigmaFinite μ]` or
`[SecondCountableTopology G]`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffCompactGroupOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) :
    Lp ℂ p ν →L[ℂ] Lp ℂ p ν :=
  hausdorffOneVarOpCLM hΦ hA_joint (agreesWeaklyWith_compact_mul A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p)

/-- Almost-everywhere representative of `hausdorffCompactGroupOpCLM`. -/
theorem coeFn_hausdorffCompactGroupOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) (f : Lp ℂ p ν) :
    hausdorffCompactGroupOpCLM hΦ hΦ_int hA_joint f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f :=
  coeFn_hausdorffOneVarOpCLM hΦ hA_joint (agreesWeaklyWith_compact_mul A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) f

/-- Almost-everywhere representative of `hausdorffCompactGroupOpCLM` evaluated against any `ν`-a.e.
equal function `g : G → ℂ`. -/
theorem coeFn_hausdorffCompactGroupOpCLM_of_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : Lp ℂ p ν} {g : G → ℂ}
    (hfg : (f : G → ℂ) =ᵐ[ν] g) :
    hausdorffCompactGroupOpCLM hΦ hΦ_int hA_joint f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ g :=
  coeFn_hausdorffOneVarOpCLM_of_ae_eq hΦ hA_joint (agreesWeaklyWith_compact_mul A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) hfg

/-- Operator norm bound `‖T‖ ≤ ‖Φ‖_{L¹(μ)}` for `hausdorffCompactGroupOpCLM`. -/
theorem norm_hausdorffCompactGroupOpCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) :
    ‖hausdorffCompactGroupOpCLM (p := p) (ν := ν) hΦ hΦ_int hA_joint‖ ≤ (eLpNorm Φ 1 μ).toReal :=
  (norm_hausdorffOneVarOpCLM_le (p := p) (ν := ν) (ν' := ν) hΦ hA_joint
    (agreesWeaklyWith_compact_mul A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p)).trans_eq
    (congrArg ENNReal.toReal (hausdorffOneVarNorm_const_one hΦ μ p))

section SecondCountable

variable [SecondCountableTopology G]

/-- Second-countable specialization of `hausdorffCompactGroupOpCLM` deriving joint measurability
from `hA : Measurable A`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffCompactGroupOpCLM_of_secondCountable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) :
    Lp ℂ p ν →L[ℂ] Lp ℂ p ν :=
  hausdorffCompactGroupOpCLM hΦ hΦ_int (measurable_uncurry_eval_of_measurable hA)

/-- Almost-everywhere representative of `hausdorffCompactGroupOpCLM_of_secondCountable`. -/
theorem coeFn_hausdorffCompactGroupOpCLM_of_secondCountable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (f : Lp ℂ p ν) :
    hausdorffCompactGroupOpCLM_of_secondCountable hΦ hΦ_int hA f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f :=
  coeFn_hausdorffCompactGroupOpCLM hΦ hΦ_int (measurable_uncurry_eval_of_measurable hA) f

/-- Operator norm bound for `hausdorffCompactGroupOpCLM_of_secondCountable`. -/
theorem norm_hausdorffCompactGroupOpCLM_le_of_secondCountable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) :
    ‖hausdorffCompactGroupOpCLM_of_secondCountable (p := p) (ν := ν) hΦ hΦ_int hA‖ ≤
      (eLpNorm Φ 1 μ).toReal :=
  norm_hausdorffCompactGroupOpCLM_le hΦ hΦ_int (measurable_uncurry_eval_of_measurable hA)

end SecondCountable

end CompactMultiplicative

section CompactAdditive

variable {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Ω}
  {ν : Measure G} [ν.IsAddHaarMeasure]

/-- Slice integrability for `hausdorffOneVarOp` on a compact additive group for `1 ≤ p ≤ ∞` with
`Φ ∈ L¹(μ)`, assuming joint measurability of `A` and without `[SigmaFinite μ]` or
`[SecondCountableTopology G]`. -/
theorem ae_integrable_hausdorffCompactAddGroupOp {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : G → ℂ} (hf : MemLp f p ν) :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u * f (A u x)) μ :=
  ae_integrable_hausdorffOneVarOp hp hΦ hA_joint (agreesWeaklyWith_compact_add A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) hf

/-- `L^p(ν) → L^p(ν)` seminorm bound for `hausdorffOneVarOp` on a compact additive group for
`1 ≤ p ≤ ∞` with `Φ ∈ L¹(μ)`, without `[SigmaFinite μ]` or `[SecondCountableTopology G]`. -/
theorem eLpNorm_hausdorffCompactAddGroupOp_le {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : G → ℂ} (hf : MemLp f p ν) :
    eLpNorm (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f) p ν ≤ eLpNorm Φ 1 μ * eLpNorm f p ν := by
  have hle := eLpNorm_hausdorffOneVarOp_le hp hΦ hA_joint (agreesWeaklyWith_compact_add A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) hf
  rwa [hausdorffOneVarNorm_const_one hΦ μ p] at hle

/-- `MemLp` preservation for `hausdorffOneVarOp` on a compact additive group for `1 ≤ p ≤ ∞` with
`Φ ∈ L¹(μ)`, without `[SigmaFinite μ]` or `[SecondCountableTopology G]`. -/
theorem memLp_hausdorffCompactAddGroupOp {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : G → ℂ} (hf : MemLp f p ν) :
    MemLp (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f) p ν :=
  (eLpNorm_hausdorffCompactAddGroupOp_le hp hΦ hΦ_int hA_joint hf).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hΦ_int).eLpNorm_lt_top hf.eLpNorm_lt_top)

/-- Bundled bounded `ℂ`-linear one-variable Hausdorff operator `Lp ℂ p ν →L[ℂ] Lp ℂ p ν` on a
compact additive group for `1 ≤ p ≤ ∞` with `Φ ∈ L¹(μ)`, without `[SigmaFinite μ]` or
`[SecondCountableTopology G]`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffCompactAddGroupOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) :
    Lp ℂ p ν →L[ℂ] Lp ℂ p ν :=
  hausdorffOneVarOpCLM hΦ hA_joint (agreesWeaklyWith_compact_add A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p)

/-- Almost-everywhere representative of `hausdorffCompactAddGroupOpCLM`. -/
theorem coeFn_hausdorffCompactAddGroupOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) (f : Lp ℂ p ν) :
    hausdorffCompactAddGroupOpCLM hΦ hΦ_int hA_joint f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f :=
  coeFn_hausdorffOneVarOpCLM hΦ hA_joint (agreesWeaklyWith_compact_add A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) f

/-- Almost-everywhere representative of `hausdorffCompactAddGroupOpCLM` evaluated against any
`ν`-a.e. equal function `g : G → ℂ`. -/
theorem coeFn_hausdorffCompactAddGroupOpCLM_of_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) {f : Lp ℂ p ν} {g : G → ℂ}
    (hfg : (f : G → ℂ) =ᵐ[ν] g) :
    hausdorffCompactAddGroupOpCLM hΦ hΦ_int hA_joint f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ g :=
  coeFn_hausdorffOneVarOpCLM_of_ae_eq hΦ hA_joint (agreesWeaklyWith_compact_add A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) hfg

/-- Operator norm bound `‖T‖ ≤ ‖Φ‖_{L¹(μ)}` for `hausdorffCompactAddGroupOpCLM`. -/
theorem norm_hausdorffCompactAddGroupOpCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) :
    ‖hausdorffCompactAddGroupOpCLM (p := p) (ν := ν) hΦ hΦ_int hA_joint‖ ≤
      (eLpNorm Φ 1 μ).toReal :=
  (norm_hausdorffOneVarOpCLM_le (p := p) (ν := ν) (ν' := ν) hΦ hA_joint
    (agreesWeaklyWith_compact_add A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p)).trans_eq
    (congrArg ENNReal.toReal (hausdorffOneVarNorm_const_one hΦ μ p))

section SecondCountable

variable [SecondCountableTopology G]

/-- Second-countable specialization of `hausdorffCompactAddGroupOpCLM` deriving joint measurability
from `hA : Measurable A`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffCompactAddGroupOpCLM_of_secondCountable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) :
    Lp ℂ p ν →L[ℂ] Lp ℂ p ν :=
  hausdorffCompactAddGroupOpCLM hΦ hΦ_int (measurable_uncurry_add_eval_of_measurable hA)

/-- Almost-everywhere representative of `hausdorffCompactAddGroupOpCLM_of_secondCountable`. -/
theorem coeFn_hausdorffCompactAddGroupOpCLM_of_secondCountable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (f : Lp ℂ p ν) :
    hausdorffCompactAddGroupOpCLM_of_secondCountable hΦ hΦ_int hA f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f :=
  coeFn_hausdorffCompactAddGroupOpCLM hΦ hΦ_int (measurable_uncurry_add_eval_of_measurable hA) f

/-- Operator norm bound for `hausdorffCompactAddGroupOpCLM_of_secondCountable`. -/
theorem norm_hausdorffCompactAddGroupOpCLM_le_of_secondCountable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) :
    ‖hausdorffCompactAddGroupOpCLM_of_secondCountable (p := p) (ν := ν) hΦ hΦ_int hA‖ ≤
      (eLpNorm Φ 1 μ).toReal :=
  norm_hausdorffCompactAddGroupOpCLM_le hΦ hΦ_int (measurable_uncurry_add_eval_of_measurable hA)

end SecondCountable

end CompactAdditive

end CompactGroupOperators

section CompactGroupNecessityAndNorm

private lemma lp_const_real_norm {G : Type*} [MeasurableSpace G] {ν : Measure G}
    [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : ℝ} (hc : 0 ≤ c) :
    ‖Lp.const p ν (c : ℂ)‖ = c := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Lp.norm_const p ν (c : ℂ) hp0, Complex.norm_real, Real.norm_of_nonneg hc, measureReal_def,
    measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]

private lemma eLpNorm_ofReal_one_toReal_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Φ : Ω → ℝ} (hΦ_int : Integrable Φ μ) (hΦ_nn : ∀ u, 0 ≤ Φ u) :
    (eLpNorm (fun u ↦ (Φ u : ℂ)) 1 μ).toReal = ∫ u, Φ u ∂μ := by
  have hΦc_int : Integrable (fun u ↦ (Φ u : ℂ)) μ := Complex.ofRealCLM.integrable_comp hΦ_int
  rw [eLpNorm_one_eq_lintegral_eNorm hΦc_int.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hΦc_int.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (hΦ_nn u)]

private lemma integrable_and_ofReal_integral_le_of_eLpNorm {Ω G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] {μ : Measure Ω} {ν : Measure G} [IsFiniteMeasure ν] [NeZero ν]
    {p C : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ u, 0 ≤ Φ u) (act : Ω → G → G) (hC : C < ⊤)
    (hbdd : ∀ f : G → ℂ, MemLp f p ν →
      eLpNorm (fun x ↦ ∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (act u x)‖ₑ ∂μ) p ν ≤
        C * eLpNorm f p ν) :
    Integrable Φ μ ∧ ENNReal.ofReal (∫ u, Φ u ∂μ) ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hν0 : ν ≠ 0 := NeZero.ne ν
  let v : ℝ≥0∞ := ν Set.univ ^ (1 / p.toReal)
  have hv0 : v ≠ 0 :=
    (ENNReal.rpow_pos (Measure.measure_univ_pos.mpr hν0) (measure_ne_top ν Set.univ)).ne'
  have hv_top : v ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top ν Set.univ)).ne
  let M : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (Φ u) ∂μ
  have hle := hbdd (fun _ ↦ (1 : ℂ)) (memLp_const (1 : ℂ))
  simp only [eNorm_one, mul_one] at hle
  change eLpNorm (fun _ : G ↦ M) p ν ≤ C * eLpNorm (fun _ : G ↦ (1 : ℂ)) p ν at hle
  rw [eLpNorm_const M hp0 hν0, eNorm_eq_self, eLpNorm_const (1 : ℂ) hp0 hν0, eNorm_one,
    one_mul] at hle
  have hMC : M ≤ C := by
    calc
      M = (M * v) * v⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hv0 hv_top, mul_one]
      _ ≤ (C * v) * v⁻¹ := by gcongr
      _ = C := by rw [mul_assoc, ENNReal.mul_inv_cancel hv0 hv_top, mul_one]
  have hΦ_int : Integrable Φ μ := ⟨hΦ_meas.aestronglyMeasurable, by
    change ∫⁻ u, ‖Φ u‖ₑ ∂μ < ⊤
    simp_rw [fun u ↦ Real.eNorm_eq_ofReal (hΦ_nn u)]
    exact hMC.trans_lt hC⟩
  exact ⟨hΦ_int, (ofReal_integral_eq_lintegral_ofReal hΦ_int (.of_forall hΦ_nn)).trans_le hMC⟩

/-- Necessity of `Φ ∈ L¹(μ)` and sharp lower bound `ENNReal.ofReal (∫ u, Φ u ∂μ) ≤ C` from an
`L^p(ν) → L^p(ν)` bound on the extended-nonnegative Hausdorff integral along an automorphism
family `A : Ω → (G ≃ₜ* G)` of a compact group `G` with Haar measure `ν` and `1 ≤ p ≤ ∞`. -/
theorem integrable_and_ofReal_integral_le_of_compactGroup_eLpNorm {Ω G : Type*}
    [MeasurableSpace Ω] [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {μ : Measure Ω} {ν : Measure G} [ν.IsHaarMeasure]
    {p C : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ u, 0 ≤ Φ u) {A : Ω → (G ≃ₜ* G)} (hC : C < ⊤)
    (hbdd : ∀ f : G → ℂ, MemLp f p ν →
      eLpNorm (fun x ↦ ∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (A u x)‖ₑ ∂μ) p ν ≤
        C * eLpNorm f p ν) :
    Integrable Φ μ ∧ ENNReal.ofReal (∫ u, Φ u ∂μ) ≤ C :=
  integrable_and_ofReal_integral_le_of_eLpNorm hp hΦ_meas hΦ_nn (fun u x ↦ A u x) hC hbdd

/-- Necessity of `Φ ∈ L¹(μ)` and sharp lower bound `ENNReal.ofReal (∫ u, Φ u ∂μ) ≤ C` from an
`L^p(ν) → L^p(ν)` bound on the extended-nonnegative Hausdorff integral along an additive
automorphism family `A : Ω → (G ≃ₜ+ G)` of a compact additive group `G` with additive Haar measure
`ν` and `1 ≤ p ≤ ∞`. -/
theorem integrable_and_ofReal_integral_le_of_compactAddGroup_eLpNorm {Ω G : Type*}
    [MeasurableSpace Ω] [AddGroup G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {μ : Measure Ω} {ν : Measure G} [ν.IsAddHaarMeasure]
    {p C : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ u, 0 ≤ Φ u) {A : Ω → (G ≃ₜ+ G)} (hC : C < ⊤)
    (hbdd : ∀ f : G → ℂ, MemLp f p ν →
      eLpNorm (fun x ↦ ∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (A u x)‖ₑ ∂μ) p ν ≤
        C * eLpNorm f p ν) :
    Integrable Φ μ ∧ ENNReal.ofReal (∫ u, Φ u ∂μ) ≤ C :=
  integrable_and_ofReal_integral_le_of_eLpNorm hp hΦ_meas hΦ_nn (fun u x ↦ A u x) hC hbdd

private lemma integrable_and_integral_le_of_const_one {Ω G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℝ} (hΦ_nn : ∀ u, 0 ≤ Φ u)
    (act : Ω → G → G) (T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν)
    (hT : ∀ᵐ x ∂ν,
      Integrable (fun u ↦ (Φ u : ℂ) * (Lp.const p ν (1 : ℂ)) (act u x)) μ ∧
      T (Lp.const p ν (1 : ℂ)) x =
        hausdorffOneVarOp (fun u ↦ (Φ u : ℂ)) act μ (Lp.const p ν (1 : ℂ)) x) :
    Integrable Φ μ ∧ ∫ u, Φ u ∂μ ≤ ‖T‖ := by
  let f₁ : Lp ℂ p ν := Lp.const p ν (1 : ℂ)
  have hf₁_eq : ∀ y : G, (f₁ : G → ℂ) y = 1 := fun y ↦ by
    change ((Lp.const p ν (1 : ℂ)).1 : G → ℂ) y = 1
    rw [Lp.const_val, AEEqFun.coeFn_const_eq]
  obtain ⟨x₀, hx₀_int, _⟩ := hT.exists
  have hΦc_int : Integrable (fun u ↦ (Φ u : ℂ)) μ := by simpa [f₁, hf₁_eq] using hx₀_int
  refine ⟨Complex.reCLM.integrable_comp hΦc_int, ?_⟩
  let c : ℝ := ∫ u, Φ u ∂μ
  have hT_ae : (T f₁ : G → ℂ) =ᵐ[ν] Lp.const p ν (c : ℂ) := by
    filter_upwards [hT, (Lp.coeFn_const p ν (c : ℂ)).symm] with x ⟨_, hx_eq⟩ hcx
    rw [hx_eq, hausdorffOneVarOp_apply]
    simp only [smul_eq_mul, f₁, hf₁_eq, mul_one, integral_complex_ofReal]
    change (c : ℂ) = _
    simp
  have hnorm_le : c ≤ ‖T‖ * ‖f₁‖ := by
    calc
      c = ‖Lp.const p ν (c : ℂ)‖ := (lp_const_real_norm (integral_nonneg hΦ_nn)).symm
      _ = ‖T f₁‖ := by rw [Lp.ext hT_ae]
      _ ≤ ‖T‖ * ‖f₁‖ := T.le_opNorm f₁
  have hf₁_norm : ‖f₁‖ = 1 := by
    simpa [f₁] using lp_const_real_norm (G := G) (ν := ν) (p := p) zero_le_one
  simpa [hf₁_norm] using hnorm_le

/-- Necessity of `Φ ∈ L¹(μ)` and operator-norm lower bound `∫ u, Φ u ∂μ ≤ ‖T‖` for any bounded
operator `T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν` acting `ν`-a.e. as `hausdorffOneVarOp` with slice-integrable
nonnegative kernel `Φ : Ω → ℝ` on a topological group with probability measure `ν` and
`1 ≤ p ≤ ∞`. -/
theorem integrable_and_integral_le_of_compactGroupOp {Ω G : Type*} [MeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℝ} (hΦ_nn : ∀ u, 0 ≤ Φ u)
    {A : Ω → (G ≃ₜ* G)} (T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν)
    (hT : ∀ f : Lp ℂ p ν, ∀ᵐ x ∂ν,
      Integrable (fun u ↦ (Φ u : ℂ) * f (A u x)) μ ∧
      T f x = hausdorffOneVarOp (fun u ↦ (Φ u : ℂ)) (fun u x ↦ A u x) μ f x) :
    Integrable Φ μ ∧ ∫ u, Φ u ∂μ ≤ ‖T‖ :=
  integrable_and_integral_le_of_const_one hΦ_nn (fun u x ↦ A u x) T (hT (Lp.const p ν (1 : ℂ)))

/-- Necessity of `Φ ∈ L¹(μ)` and operator-norm lower bound `∫ u, Φ u ∂μ ≤ ‖T‖` for any bounded
operator `T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν` acting `ν`-a.e. as `hausdorffOneVarOp` with slice-integrable
nonnegative kernel `Φ : Ω → ℝ` on an additive topological group with probability measure `ν` and
`1 ≤ p ≤ ∞`. -/
theorem integrable_and_integral_le_of_compactAddGroupOp {Ω G : Type*} [MeasurableSpace Ω]
    [AddGroup G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℝ} (hΦ_nn : ∀ u, 0 ≤ Φ u)
    {A : Ω → (G ≃ₜ+ G)} (T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν)
    (hT : ∀ f : Lp ℂ p ν, ∀ᵐ x ∂ν,
      Integrable (fun u ↦ (Φ u : ℂ) * f (A u x)) μ ∧
      T f x = hausdorffOneVarOp (fun u ↦ (Φ u : ℂ)) (fun u x ↦ A u x) μ f x) :
    Integrable Φ μ ∧ ∫ u, Φ u ∂μ ≤ ‖T‖ :=
  integrable_and_integral_le_of_const_one hΦ_nn (fun u x ↦ A u x) T (hT (Lp.const p ν (1 : ℂ)))

/-- Exact operator norm equality `‖T‖ = ∫ u, Φ u ∂μ` for `hausdorffCompactGroupOpCLM` with a
nonnegative kernel `Φ : Ω → ℝ` in `L¹(μ)` on a compact group with normalized Haar measure `ν` and
`1 ≤ p ≤ ∞`, without `[SecondCountableTopology G]`. -/
theorem norm_hausdorffCompactGroupOpCLM_eq {Ω G : Type*} [MeasurableSpace Ω] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure Ω} {ν : Measure G} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℝ} (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ μ)
    (hΦ_nn : ∀ u, 0 ≤ Φ u) {A : Ω → (G ≃ₜ* G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) :
    ‖hausdorffCompactGroupOpCLM (p := p) (ν := ν)
      (Complex.continuous_ofReal.measurable.comp hΦ_meas)
      (Complex.ofRealCLM.integrable_comp hΦ_int) hA_joint‖ = ∫ u, Φ u ∂μ := by
  let hΦc_meas : Measurable (fun u ↦ (Φ u : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hΦ_meas
  let hΦc_int : Integrable (fun u ↦ (Φ u : ℂ)) μ := Complex.ofRealCLM.integrable_comp hΦ_int
  let T := hausdorffCompactGroupOpCLM (p := p) (ν := ν) hΦc_meas hΦc_int hA_joint
  refine le_antisymm
    ((norm_hausdorffCompactGroupOpCLM_le hΦc_meas hΦc_int hA_joint).trans_eq
      (eLpNorm_ofReal_one_toReal_eq_integral hΦ_int hΦ_nn)) ?_
  exact (integrable_and_integral_le_of_compactGroupOp hΦ_nn T fun f ↦
    (ae_integrable_hausdorffCompactGroupOp (p := p) Fact.out hΦc_meas hΦc_int hA_joint
      (Lp.memLp f)).and (coeFn_hausdorffCompactGroupOpCLM hΦc_meas hΦc_int hA_joint f)).2

/-- Exact operator norm equality `‖T‖ = ∫ u, Φ u ∂μ` for `hausdorffCompactAddGroupOpCLM` with a
nonnegative kernel `Φ : Ω → ℝ` in `L¹(μ)` on a compact additive group with normalized Haar measure
`ν` and `1 ≤ p ≤ ∞`, without `[SecondCountableTopology G]`. -/
theorem norm_hausdorffCompactAddGroupOpCLM_eq {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure Ω} {ν : Measure G} [ν.IsAddHaarMeasure]
    [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ μ) (hΦ_nn : ∀ u, 0 ≤ Φ u)
    {A : Ω → (G ≃ₜ+ G)} (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) :
    ‖hausdorffCompactAddGroupOpCLM (p := p) (ν := ν)
      (Complex.continuous_ofReal.measurable.comp hΦ_meas)
      (Complex.ofRealCLM.integrable_comp hΦ_int) hA_joint‖ = ∫ u, Φ u ∂μ := by
  let hΦc_meas : Measurable (fun u ↦ (Φ u : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hΦ_meas
  let hΦc_int : Integrable (fun u ↦ (Φ u : ℂ)) μ := Complex.ofRealCLM.integrable_comp hΦ_int
  let T := hausdorffCompactAddGroupOpCLM (p := p) (ν := ν) hΦc_meas hΦc_int hA_joint
  refine le_antisymm
    ((norm_hausdorffCompactAddGroupOpCLM_le hΦc_meas hΦc_int hA_joint).trans_eq
      (eLpNorm_ofReal_one_toReal_eq_integral hΦ_int hΦ_nn)) ?_
  exact (integrable_and_integral_le_of_compactAddGroupOp hΦ_nn T fun f ↦
    (ae_integrable_hausdorffCompactAddGroupOp (p := p) Fact.out hΦc_meas hΦc_int hA_joint
      (Lp.memLp f)).and (coeFn_hausdorffCompactAddGroupOpCLM hΦc_meas hΦc_int hA_joint f)).2

/-- Second-countable specialization of `norm_hausdorffCompactGroupOpCLM_eq`. -/
theorem norm_hausdorffCompactGroupOpCLM_eq_of_secondCountable {Ω G : Type*} [MeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Ω} {ν : Measure G}
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ μ) (hΦ_nn : ∀ u, 0 ≤ Φ u)
    {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) :
    ‖hausdorffCompactGroupOpCLM_of_secondCountable (p := p) (ν := ν)
      (Complex.continuous_ofReal.measurable.comp hΦ_meas)
      (Complex.ofRealCLM.integrable_comp hΦ_int) hA‖ = ∫ u, Φ u ∂μ :=
  norm_hausdorffCompactGroupOpCLM_eq hΦ_meas hΦ_int hΦ_nn
    (measurable_uncurry_eval_of_measurable hA)

/-- Second-countable specialization of `norm_hausdorffCompactAddGroupOpCLM_eq`. -/
theorem norm_hausdorffCompactAddGroupOpCLM_eq_of_secondCountable {Ω G : Type*} [MeasurableSpace Ω]
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Ω} {ν : Measure G}
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable Φ μ) (hΦ_nn : ∀ u, 0 ≤ Φ u)
    {A : Ω → (G ≃ₜ+ G)} (hA : Measurable A) :
    ‖hausdorffCompactAddGroupOpCLM_of_secondCountable (p := p) (ν := ν)
      (Complex.continuous_ofReal.measurable.comp hΦ_meas)
      (Complex.ofRealCLM.integrable_comp hΦ_int) hA‖ = ∫ u, Φ u ∂μ :=
  norm_hausdorffCompactAddGroupOpCLM_eq hΦ_meas hΦ_int hΦ_nn
    (measurable_uncurry_add_eval_of_measurable hA)

private lemma twoPow_int_summable_and_tsum :
    Summable (fun k : ℤ ↦ (2 : ℝ)⁻¹ ^ k.natAbs) ∧
      ∑' k : ℤ, (2 : ℝ)⁻¹ ^ k.natAbs = 3 := by
  let f : ℤ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k.natAbs
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hnat_eq : ∀ n : ℕ, f n = (2 : ℝ)⁻¹ ^ n := fun n ↦ by simp [f]
  have hneg_eq : ∀ n : ℕ, f (-(n + 1)) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    dsimp [f]
    rw [← Nat.cast_add_one, Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
  have h1 : Summable (fun n : ℕ ↦ f n) := by simpa only [hnat_eq] using hgeom
  have h2 : Summable (fun n : ℕ ↦ f (-(n + 1))) := by
    simpa only [hneg_eq] using hgeom.mul_left (2 : ℝ)⁻¹
  refine ⟨Summable.of_nat_of_neg_add_one h1 h2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one h1 h2]
  simp only [hnat_eq, hneg_eq, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
  norm_num

/-- Concrete compact additive circle witness: on `AddCircle (1 : ℝ)` with normalized Haar
measure `volume`, the operator induced by `ContinuousAddEquiv.neg (AddCircle (1 : ℝ))` and
`Φ k = (2 : ℝ)⁻¹ ^ k.natAbs` over `(ℤ, Measure.count)` has exact `L^p → L^p` norm `3` for all
`1 ≤ p ≤ ∞`. -/
theorem norm_hausdorffCompactAddGroupOpCLM_unitAddCircle_neg_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let Φ : ℤ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k.natAbs
    let A : ℤ → (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) :=
      fun _ ↦ ContinuousAddEquiv.neg (AddCircle (1 : ℝ))
    Integrable (fun k ↦ (Φ k : ℂ)) Measure.count ∧
      ∀ (hΦ_meas : Measurable (fun k ↦ (Φ k : ℂ)))
        (hΦ_int : Integrable (fun k ↦ (Φ k : ℂ)) Measure.count)
        (hA_joint : Measurable (Function.uncurry fun k x ↦ A k x)),
        ‖hausdorffCompactAddGroupOpCLM (p := p) (ν := (volume : Measure (AddCircle (1 : ℝ))))
          hΦ_meas hΦ_int hA_joint‖ = 3 := by
  intro Φ A
  have hΦr_int : Integrable Φ Measure.count :=
    integrable_count_iff.mpr (by
      simpa [Φ, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ _)] using
        twoPow_int_summable_and_tsum.1)
  refine ⟨Complex.ofRealCLM.integrable_comp hΦr_int, fun hΦ_meas hΦ_int hA_joint ↦ ?_⟩
  have _ : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨UnitAddCircle.measure_univ⟩
  have heq := norm_hausdorffCompactAddGroupOpCLM_eq (p := p)
    (ν := (volume : Measure (AddCircle (1 : ℝ)))) (Measurable.of_discrete : Measurable Φ) hΦr_int
    (fun k ↦ by positivity) hA_joint
  rw [heq, integral_countable hΦr_int]
  simp_rw [show ∀ k : ℤ, (Measure.count : Measure ℤ).real {k} = 1 from fun _ ↦ by
    simp [measureReal_def], one_smul]
  exact twoPow_int_summable_and_tsum.2

end CompactGroupNecessityAndNorm

end Papers.arxiv_2506_14333

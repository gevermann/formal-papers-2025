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

public import PaperLib.MeasureTheory.Group.BraconnierModulus
public import Papers.arxiv_2506_14333.OneVarBoundedness

/-!
# Hausdorff-type Operators on `σ`-Compact Locally Compact Topological Groups

Formalization of Corollary 2.7 (Corollary 7, `Bdd_Lq_Lp_arXiv.tex:280-286`) from A. R. Mirotin,
*Boundedness of Hausdorff-type operators with two-variable kernels on Lebesgue spaces*
(`arXiv:2506.14333v1`).

Haar regularity on any `σ`-compact locally compact topological group is derived directly via
`MeasureTheory.regular_of_sigmaCompactSpace_of_isHaarMeasure` (and its additive counterpart),
without assuming `[ν.Regular]`. The primary boundedness theorems assume joint measurability
`Measurable (Function.uncurry fun u x ↦ A u x)` without `[SecondCountableTopology G]`, while
`_of_secondCountable` variants derive joint measurability automatically from `Measurable A` into
the Braconnier Borel space when `[SecondCountableTopology G]` holds.

## Main declarations

* `Papers.arxiv_2506_14333.agreesWeaklyWith_mulEquivHaarChar`,
  `Papers.arxiv_2506_14333.agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact`,
  `Papers.arxiv_2506_14333.agreesWeaklyWith_addEquivAddHaarChar`,
  `Papers.arxiv_2506_14333.agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact`: weak
  agreement of measurable automorphism families with Haar measure via the Haar modulus.
* `Papers.arxiv_2506_14333.ae_integrable_hausdorffGroupOp`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffGroupOp_le`,
  `Papers.arxiv_2506_14333.memLp_hausdorffGroupOp`,
  `Papers.arxiv_2506_14333.hausdorffGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffGroupOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffGroupOpCLM_le` (and `_of_secondCountable` companions):
  `L^q(ν) → L^p(ν)` boundedness on `σ`-compact locally compact multiplicative groups for
  `1 ≤ p ≤ q ≤ ∞`.
* `Papers.arxiv_2506_14333.ae_integrable_hausdorffAddGroupOp`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffAddGroupOp_le`,
  `Papers.arxiv_2506_14333.memLp_hausdorffAddGroupOp`,
  `Papers.arxiv_2506_14333.hausdorffAddGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffAddGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffAddGroupOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffAddGroupOpCLM_le` (and `_of_secondCountable`
  companions): additive counterparts.

## Source correspondence

* Section 2, Corollary 2.7 (Corollary 7, `Bdd_Lq_Lp_arXiv.tex:280-286`):
  `agreesWeaklyWith_mulEquivHaarChar`, `hausdorffGroupOpCLM`,
  `agreesWeaklyWith_addEquivAddHaarChar`, `hausdorffAddGroupOpCLM`, and their slice-integrability,
  `L^p`, `coeFn`, norm-bound, and `_of_secondCountable` theorems.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped Braconnier ENNReal NNReal

section GroupOperators

private lemma sigmaFinite_of_sigmaCompactSpace {G : Type*} [TopologicalSpace G]
    [SigmaCompactSpace G] [MeasurableSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν] :
    SigmaFinite ν :=
  ⟨⟨⟨compactCovering G, fun _ ↦ trivial,
    fun n ↦ (isCompact_compactCovering G n).measure_lt_top, iUnion_compactCovering G⟩⟩⟩

/-- Any measurable family `A : Ω → (G ≃ₜ* G)` into the Braconnier Borel space of a locally
compact topological group `G` agrees weakly with any regular left Haar measure `ν` via the modulus
`u ↦ (mulEquivHaarChar (A u) : ℝ)`. -/
theorem agreesWeaklyWith_mulEquivHaarChar {Ω G : Type*} [MeasurableSpace Ω] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure Ω} {ν : Measure G} [ν.IsHaarMeasure] [ν.Regular]
    {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) :
    AgreesWeaklyWith (fun u x ↦ A u x) μ ν ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) := by
  rw [agreesWeaklyWith_iff]
  refine ⟨NNReal.continuous_coe.measurable.comp hA.mulEquivHaarChar,
    fun u ↦ mulEquivHaarChar_pos (A u), fun u E hE _ ↦ ?_⟩
  refine ⟨hE.preimage (A u).continuous.measurable, ?_⟩
  change ν (A u ⁻¹' E) ≤ ENNReal.ofReal ((mulEquivHaarChar (A u) : ℝ)⁻¹) * ν E
  rw [measure_preimage_mulEquiv ν (A u) E, ENNReal.smul_def, smul_eq_mul,
    ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]

/-- On a `σ`-compact locally compact topological group `G`, any measurable family
`A : Ω → (G ≃ₜ* G)` agrees weakly with every left Haar measure `ν` (whose regularity is derived
from `[SigmaCompactSpace G]`). -/
theorem agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact {Ω G : Type*} [MeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Ω} {ν : Measure G}
    [ν.IsHaarMeasure] {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) :
    AgreesWeaklyWith (fun u x ↦ A u x) μ ν ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) :=
  have _ : ν.Regular := regular_of_sigmaCompactSpace_of_isHaarMeasure ν
  agreesWeaklyWith_mulEquivHaarChar hA

/-- Any measurable family `A : Ω → (G ≃ₜ+ G)` into the Braconnier Borel space of a locally
compact topological additive group `G` agrees weakly with any regular left additive Haar measure
`ν` via the modulus `u ↦ (addEquivAddHaarChar (A u) : ℝ)`. -/
theorem agreesWeaklyWith_addEquivAddHaarChar {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure Ω} {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular]
    {A : Ω → (G ≃ₜ+ G)} (hA : Measurable A) :
    AgreesWeaklyWith (fun u x ↦ A u x) μ ν ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) := by
  rw [agreesWeaklyWith_iff]
  refine ⟨NNReal.continuous_coe.measurable.comp hA.addEquivAddHaarChar,
    fun u ↦ addEquivAddHaarChar_pos (A u), fun u E hE _ ↦ ?_⟩
  refine ⟨hE.preimage (A u).continuous.measurable, ?_⟩
  change ν (A u ⁻¹' E) ≤ ENNReal.ofReal ((addEquivAddHaarChar (A u) : ℝ)⁻¹) * ν E
  rw [measure_preimage_addEquiv ν (A u) E, ENNReal.smul_def, smul_eq_mul,
    ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]

/-- On a `σ`-compact locally compact topological additive group `G`, any measurable family
`A : Ω → (G ≃ₜ+ G)` agrees weakly with every left additive Haar measure `ν` (whose regularity is
derived from `[SigmaCompactSpace G]`). -/
theorem agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact {Ω G : Type*} [MeasurableSpace Ω]
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Ω} {ν : Measure G}
    [ν.IsAddHaarMeasure] {A : Ω → (G ≃ₜ+ G)} (hA : Measurable A) :
    AgreesWeaklyWith (fun u x ↦ A u x) μ ν ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) :=
  have _ : ν.Regular := regular_of_sigmaCompactSpace_of_isAddHaarMeasure ν
  agreesWeaklyWith_addEquivAddHaarChar hA

section Multiplicative

variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure Ω} {ν : Measure G} [SigmaFinite μ] [ν.IsHaarMeasure]

section SigmaCompact

variable [SigmaCompactSpace G]

/-- Slice integrability for `hausdorffOp` along a measurable and jointly measurable family
`A : Ω → (G ≃ₜ* G)` on a `σ`-compact locally compact group for `1 ≤ p ≤ q ≤ ∞`. -/
theorem ae_integrable_hausdorffGroupOp {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * f (A u x)) μ :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  ae_integrable_hausdorffOp hp hpq hΦ hA_joint
    (agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact hA) hΦ_fin hf

/-- `L^q(ν) → L^p(ν)` seminorm bound for `hausdorffOp` along a measurable and jointly measurable
family `A : Ω → (G ≃ₜ* G)` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem eLpNorm_hausdorffGroupOp_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    eLpNorm (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν ≤
      hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q * eLpNorm f q ν :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  eLpNorm_hausdorffOp_le hp hpq hΦ hA_joint
    (agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact hA) hΦ_fin hf

/-- `MemLp` preservation for `hausdorffOp` along a measurable and jointly measurable family
`A : Ω → (G ≃ₜ* G)` from `L^q(ν)` to `L^p(ν)` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem memLp_hausdorffGroupOp {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    MemLp (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  memLp_hausdorffOp hp hpq hΦ hA_joint
    (agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact hA) hΦ_fin hf

/-- Bundled bounded `ℂ`-linear Hausdorff-type operator `Lp ℂ q ν →L[ℂ] Lp ℂ p ν` associated with
a jointly measurable kernel `Φ : Ω → G → ℂ` and measurable, jointly measurable automorphism family
`A : Ω → (G ≃ₜ* G)` for `1 ≤ p ≤ q ≤ ∞`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffGroupOpCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤) :
    Lp ℂ q ν →L[ℂ] Lp ℂ p ν :=
  let _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  hausdorffOpCLM hpq hΦ hA_joint (agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact hA) hΦ_fin

/-- Almost-everywhere representative of `hausdorffGroupOpCLM`. -/
theorem coeFn_hausdorffGroupOpCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    (f : Lp ℂ q ν) :
    hausdorffGroupOpCLM hpq hΦ hA hA_joint hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ f :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  coeFn_hausdorffOpCLM hpq hΦ hA_joint
    (agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact hA) hΦ_fin f

/-- Almost-everywhere representative of `hausdorffGroupOpCLM` evaluated against any `ν`-a.e. equal
function `g : G → ℂ`. -/
theorem coeFn_hausdorffGroupOpCLM_of_ae_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : Lp ℂ q ν} {g : G → ℂ} (hfg : (f : G → ℂ) =ᵐ[ν] g) :
    hausdorffGroupOpCLM hpq hΦ hA hA_joint hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ g :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  coeFn_hausdorffOpCLM_of_ae_eq hpq hΦ hA_joint
    (agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact hA) hΦ_fin hfg

/-- Operator norm bound for `hausdorffGroupOpCLM`. -/
theorem norm_hausdorffGroupOpCLM_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤) :
    ‖hausdorffGroupOpCLM hpq hΦ hA hA_joint hΦ_fin‖ ≤
      (hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q).toReal :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  norm_hausdorffOpCLM_le hpq hΦ hA_joint
    (agreesWeaklyWith_mulEquivHaarChar_of_sigmaCompact hA) hΦ_fin

end SigmaCompact

section SecondCountable

variable [SecondCountableTopology G]

/-- Second-countable specialization of `ae_integrable_hausdorffGroupOp` deriving joint
measurability from `hA : Measurable A`. -/
theorem ae_integrable_hausdorffGroupOp_of_secondCountable {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * f (A u x)) μ :=
  ae_integrable_hausdorffGroupOp hp hpq hΦ hA (measurable_uncurry_eval_of_measurable hA) hΦ_fin hf

/-- Second-countable specialization of `eLpNorm_hausdorffGroupOp_le`. -/
theorem eLpNorm_hausdorffGroupOp_le_of_secondCountable {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    eLpNorm (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν ≤
      hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q * eLpNorm f q ν :=
  eLpNorm_hausdorffGroupOp_le hp hpq hΦ hA (measurable_uncurry_eval_of_measurable hA) hΦ_fin hf

/-- Second-countable specialization of `memLp_hausdorffGroupOp`. -/
theorem memLp_hausdorffGroupOp_of_secondCountable {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    MemLp (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν :=
  memLp_hausdorffGroupOp hp hpq hΦ hA (measurable_uncurry_eval_of_measurable hA) hΦ_fin hf

/-- Second-countable specialization of `hausdorffGroupOpCLM`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffGroupOpCLM_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤) :
    Lp ℂ q ν →L[ℂ] Lp ℂ p ν :=
  hausdorffGroupOpCLM hpq hΦ hA (measurable_uncurry_eval_of_measurable hA) hΦ_fin

/-- Almost-everywhere representative of `hausdorffGroupOpCLM_of_secondCountable`. -/
theorem coeFn_hausdorffGroupOpCLM_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ* G)}
    (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    (f : Lp ℂ q ν) :
    hausdorffGroupOpCLM_of_secondCountable hpq hΦ hA hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ f :=
  coeFn_hausdorffGroupOpCLM hpq hΦ hA (measurable_uncurry_eval_of_measurable hA) hΦ_fin f

/-- Almost-everywhere representative of `hausdorffGroupOpCLM_of_secondCountable` against an a.e.
equal function. -/
theorem coeFn_hausdorffGroupOpCLM_of_ae_eq_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤)
    {f : Lp ℂ q ν} {g : G → ℂ} (hfg : (f : G → ℂ) =ᵐ[ν] g) :
    hausdorffGroupOpCLM_of_secondCountable hpq hΦ hA hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ g :=
  coeFn_hausdorffGroupOpCLM_of_ae_eq hpq hΦ hA (measurable_uncurry_eval_of_measurable hA)
    hΦ_fin hfg

/-- Operator norm bound for `hausdorffGroupOpCLM_of_secondCountable`. -/
theorem norm_hausdorffGroupOpCLM_le_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q < ⊤) :
    ‖hausdorffGroupOpCLM_of_secondCountable hpq hΦ hA hΦ_fin‖ ≤
      (hausdorffMixedNorm Φ μ ν (fun u ↦ (mulEquivHaarChar (A u) : ℝ)) p q).toReal :=
  norm_hausdorffGroupOpCLM_le hpq hΦ hA (measurable_uncurry_eval_of_measurable hA) hΦ_fin

end SecondCountable

end Multiplicative

section Additive

variable {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure Ω} {ν : Measure G} [SigmaFinite μ] [ν.IsAddHaarMeasure]

section SigmaCompact

variable [SigmaCompactSpace G]

/-- Slice integrability for `hausdorffOp` along a measurable and jointly measurable family
`A : Ω → (G ≃ₜ+ G)` on a `σ`-compact locally compact additive group for `1 ≤ p ≤ q ≤ ∞`. -/
theorem ae_integrable_hausdorffAddGroupOp {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * f (A u x)) μ :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  ae_integrable_hausdorffOp hp hpq hΦ hA_joint
    (agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact hA) hΦ_fin hf

/-- `L^q(ν) → L^p(ν)` seminorm bound for `hausdorffOp` along a measurable and jointly measurable
family `A : Ω → (G ≃ₜ+ G)` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem eLpNorm_hausdorffAddGroupOp_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    eLpNorm (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν ≤
      hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q * eLpNorm f q ν :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  eLpNorm_hausdorffOp_le hp hpq hΦ hA_joint
    (agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact hA) hΦ_fin hf

/-- `MemLp` preservation for `hausdorffOp` along a measurable and jointly measurable family
`A : Ω → (G ≃ₜ+ G)` from `L^q(ν)` to `L^p(ν)` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem memLp_hausdorffAddGroupOp {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    MemLp (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  memLp_hausdorffOp hp hpq hΦ hA_joint
    (agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact hA) hΦ_fin hf

/-- Bundled bounded `ℂ`-linear Hausdorff-type operator `Lp ℂ q ν →L[ℂ] Lp ℂ p ν` associated with
a jointly measurable kernel `Φ : Ω → G → ℂ` and measurable, jointly measurable additive automorphism
family `A : Ω → (G ≃ₜ+ G)` for `1 ≤ p ≤ q ≤ ∞`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffAddGroupOpCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤) :
    Lp ℂ q ν →L[ℂ] Lp ℂ p ν :=
  let _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  hausdorffOpCLM hpq hΦ hA_joint (agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact hA) hΦ_fin

/-- Almost-everywhere representative of `hausdorffAddGroupOpCLM`. -/
theorem coeFn_hausdorffAddGroupOpCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    (f : Lp ℂ q ν) :
    hausdorffAddGroupOpCLM hpq hΦ hA hA_joint hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ f :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  coeFn_hausdorffOpCLM hpq hΦ hA_joint
    (agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact hA) hΦ_fin f

/-- Almost-everywhere representative of `hausdorffAddGroupOpCLM` evaluated against any `ν`-a.e.
equal function `g : G → ℂ`. -/
theorem coeFn_hausdorffAddGroupOpCLM_of_ae_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : Lp ℂ q ν} {g : G → ℂ} (hfg : (f : G → ℂ) =ᵐ[ν] g) :
    hausdorffAddGroupOpCLM hpq hΦ hA hA_joint hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ g :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  coeFn_hausdorffOpCLM_of_ae_eq hpq hΦ hA_joint
    (agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact hA) hΦ_fin hfg

/-- Operator norm bound for `hausdorffAddGroupOpCLM`. -/
theorem norm_hausdorffAddGroupOpCLM_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A) (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x))
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤) :
    ‖hausdorffAddGroupOpCLM hpq hΦ hA hA_joint hΦ_fin‖ ≤
      (hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q).toReal :=
  have _ : SigmaFinite ν := sigmaFinite_of_sigmaCompactSpace ν
  norm_hausdorffOpCLM_le hpq hΦ hA_joint
    (agreesWeaklyWith_addEquivAddHaarChar_of_sigmaCompact hA) hΦ_fin

end SigmaCompact

section SecondCountable

variable [SecondCountableTopology G]

/-- Second-countable specialization of `ae_integrable_hausdorffAddGroupOp` deriving joint
measurability from `hA : Measurable A`. -/
theorem ae_integrable_hausdorffAddGroupOp_of_secondCountable {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u x * f (A u x)) μ :=
  ae_integrable_hausdorffAddGroupOp hp hpq hΦ hA (measurable_uncurry_add_eval_of_measurable hA)
    hΦ_fin hf

/-- Second-countable specialization of `eLpNorm_hausdorffAddGroupOp_le`. -/
theorem eLpNorm_hausdorffAddGroupOp_le_of_secondCountable {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    eLpNorm (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν ≤
      hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q * eLpNorm f q ν :=
  eLpNorm_hausdorffAddGroupOp_le hp hpq hΦ hA (measurable_uncurry_add_eval_of_measurable hA)
    hΦ_fin hf

/-- Second-countable specialization of `memLp_hausdorffAddGroupOp`. -/
theorem memLp_hausdorffAddGroupOp_of_secondCountable {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ)) {A : Ω → (G ≃ₜ+ G)}
    (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : G → ℂ} (hf : MemLp f q ν) :
    MemLp (hausdorffOp Φ (fun u x ↦ A u x) μ f) p ν :=
  memLp_hausdorffAddGroupOp hp hpq hΦ hA (measurable_uncurry_add_eval_of_measurable hA) hΦ_fin hf

/-- Second-countable specialization of `hausdorffAddGroupOpCLM`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffAddGroupOpCLM_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    {A : Ω → (G ≃ₜ+ G)} (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤) :
    Lp ℂ q ν →L[ℂ] Lp ℂ p ν :=
  hausdorffAddGroupOpCLM hpq hΦ hA (measurable_uncurry_add_eval_of_measurable hA) hΦ_fin

/-- Almost-everywhere representative of `hausdorffAddGroupOpCLM_of_secondCountable`. -/
theorem coeFn_hausdorffAddGroupOpCLM_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    {A : Ω → (G ≃ₜ+ G)} (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    (f : Lp ℂ q ν) :
    hausdorffAddGroupOpCLM_of_secondCountable hpq hΦ hA hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ f :=
  coeFn_hausdorffAddGroupOpCLM hpq hΦ hA (measurable_uncurry_add_eval_of_measurable hA) hΦ_fin f

/-- Almost-everywhere representative of `hausdorffAddGroupOpCLM_of_secondCountable` against an a.e.
equal function. -/
theorem coeFn_hausdorffAddGroupOpCLM_of_ae_eq_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    {A : Ω → (G ≃ₜ+ G)} (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤)
    {f : Lp ℂ q ν} {g : G → ℂ} (hfg : (f : G → ℂ) =ᵐ[ν] g) :
    hausdorffAddGroupOpCLM_of_secondCountable hpq hΦ hA hΦ_fin f =ᵐ[ν]
      hausdorffOp Φ (fun u x ↦ A u x) μ g :=
  coeFn_hausdorffAddGroupOpCLM_of_ae_eq hpq hΦ hA (measurable_uncurry_add_eval_of_measurable hA)
    hΦ_fin hfg

/-- Operator norm bound for `hausdorffAddGroupOpCLM_of_secondCountable`. -/
theorem norm_hausdorffAddGroupOpCLM_le_of_secondCountable {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) {Φ : Ω → G → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    {A : Ω → (G ≃ₜ+ G)} (hA : Measurable A)
    (hΦ_fin : hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q < ⊤) :
    ‖hausdorffAddGroupOpCLM_of_secondCountable hpq hΦ hA hΦ_fin‖ ≤
      (hausdorffMixedNorm Φ μ ν (fun u ↦ (addEquivAddHaarChar (A u) : ℝ)) p q).toReal :=
  norm_hausdorffAddGroupOpCLM_le hpq hΦ hA (measurable_uncurry_add_eval_of_measurable hA) hΦ_fin

end SecondCountable

end Additive

end GroupOperators

end Papers.arxiv_2506_14333

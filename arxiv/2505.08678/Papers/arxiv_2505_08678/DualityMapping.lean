module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Critical point
   localization and multiplicity results in Banach spaces via Nehari manifold technique",
   arXiv:2505.08678, https://arxiv.org/abs/2505.08678, DOI:
   https://doi.org/10.1007/s00030-025-01185-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.NormedSpace.Smoothness
public import PaperLib.Analysis.NormedSpace.KadecKlee

import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# The Duality Mapping Associated with a Normalization Function

This module formalizes Section 2.1 of Radu Precup and Andrei Stan, *"Critical point localization
and multiplicity results in Banach spaces via Nehari manifold technique"* (`arXiv:2505.08678`),
developing the set-valued and single-valued duality mappings induced by a normalization function
`φ : ℝ → ℝ` on a real normed space `X`, together with all properties `(a)–(f)` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

While the paper states the duality-mapping properties for a real Banach space, completeness of
`X` is not required in the proofs and is therefore omitted (and parts `(a)`, `(b)`, `(e)` require
only a real seminormed space); all results specialize immediately to real Banach spaces.

## Main declarations

* `Papers.«arxiv-2505.08678».IsNormalizationFn`: predicate for a continuous, strictly increasing
  normalization function `φ : ℝ → ℝ` on `[0, ∞)` with `φ 0 = 0` and `φ τ → ∞` as `τ → ∞`.
* `Papers.«arxiv-2505.08678».dualitySetPhi`: set-valued duality mapping `J_φ(x)` in
  `StrongDual ℝ X`.
* `Papers.«arxiv-2505.08678».isSmoothNorm_iff_forall_dualitySetPhi_subsingleton`: equivalence
  between smoothness of `X` and single-valuedness of `dualitySetPhi φ`.
* `Papers.«arxiv-2505.08678».dualityMapPhi`: canonical selector from `dualitySetPhi φ x`.
* `Papers.«arxiv-2505.08678».pdm_nonempty`, `pdm_isBounded`, `pdm_convex`, `pdm_isClosed`,
  `pdm_part_a`: part `(a)`.
* `Papers.«arxiv-2505.08678».pdm_monotone`, `pdm_monotone_nonneg`: part `(b)`, the monotonicity
  inequality.
* `Papers.«arxiv-2505.08678».pdm_strictMono`, `dualityMapPhi_strictMono`,
  `dualityMapPhi_injective`: part `(c)`, strict monotonicity for strictly convex `X`.
* `Papers.«arxiv-2505.08678».pdm_subsingleton`: part `(d)`, single-valuedness when
  `StrongDual ℝ X` is strictly convex.
* `Papers.«arxiv-2505.08678».pdm_surjective`, `pdm_continuous_toWeakDual`, `pdm_demicontinuous`,
  `pdm_demicontinuous_seq`: part `(e)`, surjectivity and norm-to-weak demicontinuity for reflexive
  spaces with single-valued `J_φ`.
* `Papers.«arxiv-2505.08678».pdm_bijective`, `dualityMapPhiEquiv`, `dualityInvPhi`,
  `pdm_inv_bounded`, `pdm_inv_continuous`, `pdm_inv_monotone`, `pdm_inv_strictMono`,
  `dualityInvPhiHomeomorph`: part `(f)`, bijectivity and boundedness, continuity, and monotonicity
  of `J_φ⁻¹` for reflexive, locally uniformly convex spaces with single-valued `J_φ`.
* `Papers.«arxiv-2505.08678».nonvacuity_dualityMapping`: joint non-vacuity witness on `(ℝ, id)`.

## Source correspondence

- Specification file: `main.tex` (Section 2.1).
- `\label{duality_mapping_definition}`: `IsNormalizationFn`, `dualitySetPhi`, `dualityMapPhi`.
- `\label{pdm}` (a)–(f) and `\label{r1}`: `pdm_part_a`, `pdm_monotone`, `pdm_strictMono`,
  `pdm_subsingleton`, `pdm_surjective`, `pdm_demicontinuous`, `pdm_bijective`, `dualityInvPhi`,
  `pdm_inv_bounded`, `pdm_inv_continuous`, `pdm_inv_monotone`.

-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2505_08678

/-! ### Normalization functions -/

/-- A function `φ : ℝ → ℝ` is a **normalization function** if on `[0, ∞)` it is continuous and
strictly increasing, satisfies `φ 0 = 0`, and tends to `+∞` as `τ → +∞`. -/
def IsNormalizationFn (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Ici 0) ∧ StrictMonoOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧
    Filter.Tendsto φ Filter.atTop Filter.atTop

/-- Defining characterization of `IsNormalizationFn`. -/
theorem isNormalizationFn_def (φ : ℝ → ℝ) :
    IsNormalizationFn φ ↔
      ContinuousOn φ (Set.Ici 0) ∧ StrictMonoOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧
        Filter.Tendsto φ Filter.atTop Filter.atTop := by
  rfl

namespace IsNormalizationFn

variable {φ : ℝ → ℝ}

/-- A normalization function is continuous on `[0, ∞)`. -/
theorem continuousOn (hφ : IsNormalizationFn φ) : ContinuousOn φ (Set.Ici 0) :=
  hφ.1

/-- A normalization function is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn (hφ : IsNormalizationFn φ) : StrictMonoOn φ (Set.Ici 0) :=
  hφ.2.1

/-- A normalization function vanishes at `0`. -/
theorem map_zero (hφ : IsNormalizationFn φ) : φ 0 = 0 :=
  hφ.2.2.1

/-- A normalization function tends to `+∞` at `+∞`. -/
theorem tendsto_atTop (hφ : IsNormalizationFn φ) : Filter.Tendsto φ Filter.atTop Filter.atTop :=
  hφ.2.2.2

/-- A normalization function is monotone on `[0, ∞)`. -/
theorem monotoneOn (hφ : IsNormalizationFn φ) : MonotoneOn φ (Set.Ici 0) :=
  hφ.strictMonoOn.monotoneOn

/-- A normalization function is injective on `[0, ∞)`. -/
theorem injOn (hφ : IsNormalizationFn φ) : Set.InjOn φ (Set.Ici 0) :=
  hφ.strictMonoOn.injOn

/-- A normalization function is nonnegative on `[0, ∞)`. -/
theorem nonneg (hφ : IsNormalizationFn φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t :=
  hφ.map_zero ▸ hφ.monotoneOn le_rfl ht ht

/-- A normalization function is strictly positive on `(0, ∞)`. -/
theorem pos (hφ : IsNormalizationFn φ) {t : ℝ} (ht : 0 < t) : 0 < φ t :=
  hφ.map_zero ▸ hφ.strictMonoOn le_rfl ht.le ht

/-- On `[0, ∞)`, a normalization function vanishes only at `0`. -/
theorem map_eq_zero_iff (hφ : IsNormalizationFn φ) {t : ℝ} (ht : 0 ≤ t) : φ t = 0 ↔ t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hφ.map_zero]
  · exact ⟨fun h ↦ ((hφ.pos ht_pos).ne' h).elim, fun h ↦ (ht_pos.ne' h).elim⟩

/-- Order-preservation equivalence on `[0, ∞)` for a normalization function. -/
theorem le_iff (hφ : IsNormalizationFn φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ s ≤ φ t ↔ s ≤ t :=
  hφ.strictMonoOn.le_iff_le hs ht

/-- Strict order-preservation equivalence on `[0, ∞)` for a normalization function. -/
theorem lt_iff (hφ : IsNormalizationFn φ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ s < φ t ↔ s < t :=
  hφ.strictMonoOn.lt_iff_lt hs ht

/-- A normalization function maps `[0, ∞)` surjectively onto `[0, ∞)`. -/
theorem surj_Ici (hφ : IsNormalizationFn φ) : Set.SurjOn φ (Set.Ici 0) (Set.Ici 0) := by
  have hsub := isPreconnected_Ici.intermediate_value_Ici (a := (0 : ℝ)) (l := Filter.atTop)
    le_rfl (le_principal_iff.mpr (eventually_ge_atTop 0)) hφ.continuousOn hφ.tendsto_atTop
  simpa [Set.SurjOn, hφ.map_zero] using hsub

/-- Every nonnegative real lies in the image of `[0, ∞)` under a normalization function. -/
theorem exists_eq_of_nonneg (hφ : IsNormalizationFn φ) {y : ℝ} (hy : 0 ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ φ t = y := by
  obtain ⟨t, ht, rfl⟩ := hφ.surj_Ici hy
  exact ⟨t, ht, rfl⟩

/-- Continuity of the inverse of a normalization function on `[0, ∞)`: convergence of `φ (t a)`
to `φ t₀` implies convergence of `t a` to `t₀`. -/
theorem tendsto_nhds_of_tendsto_map (hφ : IsNormalizationFn φ) {α : Type*} {l : Filter α}
    {t : α → ℝ} {t₀ : ℝ} (ht : ∀ᶠ a in l, 0 ≤ t a) (ht₀ : 0 ≤ t₀)
    (hlim : Filter.Tendsto (fun a ↦ φ (t a)) l (𝓝 (φ t₀))) :
    Filter.Tendsto t l (𝓝 t₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · have hev : ∀ᶠ a in l, φ (t a) < φ ε :=
      hlim.eventually (Iio_mem_nhds ((hφ.lt_iff le_rfl hε.le).mpr hε))
    filter_upwards [ht, hev] with a ha hfa
    simpa [Real.dist_eq, abs_of_nonneg ha] using (hφ.lt_iff ha hε.le).mp hfa
  · let δ : ℝ := min ε (t₀ / 2)
    have hδ_pos : 0 < δ := lt_min hε (half_pos ht₀_pos)
    have hlo_nonneg : 0 ≤ t₀ - δ := by linarith [min_le_right ε (t₀ / 2)]
    have hev : ∀ᶠ a in l, φ (t a) ∈ Set.Ioo (φ (t₀ - δ)) (φ (t₀ + δ)) :=
      hlim.eventually (Ioo_mem_nhds ((hφ.lt_iff hlo_nonneg ht₀).mpr (by linarith))
        ((hφ.lt_iff ht₀ (by linarith)).mpr (by linarith)))
    filter_upwards [ht, hev] with a ha hfa
    have h1 : t₀ - δ < t a := (hφ.lt_iff hlo_nonneg ha).mp hfa.1
    have h2 : t a < t₀ + δ := (hφ.lt_iff ha (by linarith)).mp hfa.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left ε (t₀ / 2)]

/-- The identity function `id : ℝ → ℝ` is a normalization function. -/
theorem id : IsNormalizationFn id :=
  ⟨continuousOn_id, strictMono_id.strictMonoOn _, rfl, tendsto_id⟩

/-- For any exponent `1 < p`, `t ↦ t ^ (p - 1)` is a normalization function. -/
theorem rpow_sub_one {p : ℝ} (hp : 1 < p) : IsNormalizationFn (fun t : ℝ ↦ t ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨?_, Real.strictMonoOn_rpow_Ici_of_exponent_pos hp1, Real.zero_rpow hp1.ne',
    tendsto_rpow_atTop hp1⟩
  exact (continuous_id.rpow_const fun _ ↦ Or.inr hp1.le).continuousOn

end IsNormalizationFn

/-! ### Set-valued duality mapping `dualitySetPhi` -/

private lemma eq_zero_of_norm_eq_zero {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {f : StrongDual ℝ X} (hf : ‖f‖ = 0) : f = 0 := by
  ext y
  exact norm_le_zero_iff.mp (by simpa [hf] using f.le_opNorm y)

section DualitySetPhi

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The set-valued **duality mapping** `J_φ(x)` corresponding to a normalization function `φ`,
consisting of all `f : StrongDual ℝ X` satisfying `f x = φ ‖x‖ * ‖x‖` and `‖f‖ = φ ‖x‖`. -/
def dualitySetPhi (φ : ℝ → ℝ) (x : X) : Set (StrongDual ℝ X) :=
  {f | f x = φ ‖x‖ * ‖x‖ ∧ ‖f‖ = φ ‖x‖}

/-- Defining set-comprehension formula for `dualitySetPhi`. -/
theorem dualitySetPhi_def (φ : ℝ → ℝ) (x : X) :
    dualitySetPhi φ x = {f | f x = φ ‖x‖ * ‖x‖ ∧ ‖f‖ = φ ‖x‖} := by
  rfl

@[simp]
theorem mem_dualitySetPhi_iff {φ : ℝ → ℝ} {x : X} {f : StrongDual ℝ X} :
    f ∈ dualitySetPhi φ x ↔ f x = φ ‖x‖ * ‖x‖ ∧ ‖f‖ = φ ‖x‖ := by
  rfl

/-- For a normalization function `φ`, the norm equality in `dualitySetPhi φ x` may be relaxed
to the inequality `‖f‖ ≤ φ ‖x‖`. -/
theorem mem_dualitySetPhi_iff_norm_le {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) {x : X}
    {f : StrongDual ℝ X} :
    f ∈ dualitySetPhi φ x ↔ f x = φ ‖x‖ * ‖x‖ ∧ ‖f‖ ≤ φ ‖x‖ := by
  rw [mem_dualitySetPhi_iff]
  refine ⟨fun ⟨hfx, hfn⟩ ↦ ⟨hfx, hfn.le⟩, fun ⟨hfx, hle⟩ ↦ ⟨hfx, le_antisymm hle ?_⟩⟩
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx, hφ.map_zero]
    exact norm_nonneg f
  · have hop : φ ‖x‖ * ‖x‖ ≤ ‖f‖ * ‖x‖ :=
      hfx.symm.trans_le ((le_abs_self _).trans (f.le_opNorm x))
    exact le_of_mul_le_mul_right hop hx

/-- If `φ 0 = 0`, then the duality set at `0` is `{0}`. -/
theorem dualitySetPhi_zero (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    dualitySetPhi φ (0 : X) = {0} := by
  ext f
  rw [mem_dualitySetPhi_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hfn⟩
    rw [norm_zero, hφ] at hfn
    exact eq_zero_of_norm_eq_zero hfn
  · rintro rfl
    simp [hφ]

/-- Membership in `dualitySetPhi φ (-x)` is negation of membership in `dualitySetPhi φ x`. -/
theorem mem_dualitySetPhi_neg_iff {φ : ℝ → ℝ} {x : X} {f : StrongDual ℝ X} :
    f ∈ dualitySetPhi φ (-x) ↔ -f ∈ dualitySetPhi φ x := by
  simp [mem_dualitySetPhi_iff]

/-- `dualitySetPhi φ (-x)` equals `-dualitySetPhi φ x`. -/
theorem dualitySetPhi_neg (φ : ℝ → ℝ) (x : X) :
    dualitySetPhi φ (-x) = -dualitySetPhi φ x := by
  ext f
  exact mem_dualitySetPhi_neg_iff

/-- When `φ = id`, `dualitySetPhi id x` coincides with `TauCeti.dualitySet ℝ x`. -/
theorem dualitySetPhi_eq_dualitySet (x : X) :
    dualitySetPhi id x = TauCeti.dualitySet ℝ x := by
  ext f
  simp [TauCeti.mem_dualitySet_iff, sq]

/-- At any vector `x`, single-valuedness of `dualitySetPhi φ x` is equivalent to single-valuedness
of `TauCeti.dualitySet ℝ x`. -/
theorem dualitySetPhi_subsingleton_iff_dualitySet_subsingleton {φ : ℝ → ℝ}
    (hφ : IsNormalizationFn φ) (x : X) :
    (dualitySetPhi φ x).Subsingleton ↔ (TauCeti.dualitySet ℝ x).Subsingleton := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · have hx0 : ‖x‖ = 0 := hx.symm
    have h1 : (dualitySetPhi φ x).Subsingleton := fun f₁ hf₁ f₂ hf₂ ↦ by
      have hn1 := (mem_dualitySetPhi_iff.mp hf₁).2.trans (by rw [hx0, hφ.map_zero])
      have hn2 := (mem_dualitySetPhi_iff.mp hf₂).2.trans (by rw [hx0, hφ.map_zero])
      rw [eq_zero_of_norm_eq_zero hn1, eq_zero_of_norm_eq_zero hn2]
    have h2 : (TauCeti.dualitySet ℝ x).Subsingleton := fun f₁ hf₁ f₂ hf₂ ↦ by
      rw [eq_zero_of_norm_eq_zero ((TauCeti.mem_dualitySet_iff.mp hf₁).2.trans hx0),
        eq_zero_of_norm_eq_zero ((TauCeti.mem_dualitySet_iff.mp hf₂).2.trans hx0)]
    exact iff_of_true h1 h2
  · have hφ_pos : 0 < φ ‖x‖ := hφ.pos hx
    have hmap : ∀ {f : StrongDual ℝ X}, f ∈ TauCeti.dualitySet ℝ x →
        (φ ‖x‖ / ‖x‖) • f ∈ dualitySetPhi φ x := by
      intro f hf
      obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      refine mem_dualitySetPhi_iff.mpr ⟨?_, ?_⟩
      · have hfx' : f x = ‖x‖ ^ 2 := by simpa using hfx
        simp only [smul_apply, smul_eq_mul, hfx', sq]
        field_simp [hx.ne']
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hφ_pos.le hx.le), hfn]
        exact div_mul_cancel₀ (φ ‖x‖) hx.ne'
    have hinv : ∀ {g : StrongDual ℝ X}, g ∈ dualitySetPhi φ x →
        (‖x‖ / φ ‖x‖) • g ∈ TauCeti.dualitySet ℝ x := by
      intro g hg
      obtain ⟨hgx, hgn⟩ := mem_dualitySetPhi_iff.mp hg
      refine TauCeti.mem_dualitySet_iff.mpr ⟨?_, ?_⟩
      · simp only [smul_apply, smul_eq_mul, hgx, sq, RCLike.ofReal_real_eq_id, _root_.id_eq]
        field_simp [hφ_pos.ne']
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx.le hφ_pos.le), hgn]
        exact div_mul_cancel₀ ‖x‖ hφ_pos.ne'
    constructor
    · intro hs f₁ hf₁ f₂ hf₂
      exact smul_right_injective (StrongDual ℝ X) (div_ne_zero hφ_pos.ne' hx.ne')
        (hs (hmap hf₁) (hmap hf₂))
    · intro hs g₁ hg₁ g₂ hg₂
      exact smul_right_injective (StrongDual ℝ X) (div_ne_zero hx.ne' hφ_pos.ne')
        (hs (hinv hg₁) (hinv hg₂))

/-- A real seminormed space has a smooth norm if and only if `dualitySetPhi φ x` is a
subsingleton for every `x : X`. -/
theorem isSmoothNorm_iff_forall_dualitySetPhi_subsingleton {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) :
    NormedSpace.IsSmoothNorm X ↔ ∀ x : X, (dualitySetPhi φ x).Subsingleton := by
  rw [NormedSpace.isSmoothNorm_iff]
  exact forall_congr' fun x ↦ (dualitySetPhi_subsingleton_iff_dualitySet_subsingleton hφ x).symm

end DualitySetPhi

/-! ### Part (a) of the duality-mapping proposition and `dualityMapPhi` -/

section PartA

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Part (a), nonemptiness**: for every `x : X`, `dualitySetPhi φ x` is nonempty. -/
theorem pdm_nonempty {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) (x : X) :
    (dualitySetPhi φ x).Nonempty := by
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' ℝ x
  have hgx' : g x = ‖x‖ := by simpa using hgx
  refine ⟨φ ‖x‖ • g, (mem_dualitySetPhi_iff_norm_le hφ).mpr ⟨?_, ?_⟩⟩
  · simp [hgx']
  · rw [norm_smul, Real.norm_of_nonneg (hφ.nonneg (norm_nonneg x))]
    exact mul_le_of_le_one_right (hφ.nonneg (norm_nonneg x)) hg_norm

/-- **Part (a), boundedness**: for every `x : X`, `dualitySetPhi φ x` is bounded. -/
theorem pdm_isBounded (φ : ℝ → ℝ) (x : X) : Bornology.IsBounded (dualitySetPhi φ x) := by
  refine (Metric.isBounded_closedBall (x := (0 : StrongDual ℝ X)) (r := φ ‖x‖)).subset ?_
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (mem_dualitySetPhi_iff.mp hf).2.le

/-- **Part (a), convexity**: for every `x : X`, `dualitySetPhi φ x` is convex. -/
theorem pdm_convex {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) (x : X) :
    Convex ℝ (dualitySetPhi φ x) := by
  intro f hf g hg a b ha hb hab
  obtain ⟨hfx, hfn⟩ := (mem_dualitySetPhi_iff_norm_le hφ).mp hf
  obtain ⟨hgx, hgn⟩ := (mem_dualitySetPhi_iff_norm_le hφ).mp hg
  refine (mem_dualitySetPhi_iff_norm_le hφ).mpr ⟨?_, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, hfx, hgx]
    calc
      a * (φ ‖x‖ * ‖x‖) + b * (φ ‖x‖ * ‖x‖) = (a + b) * (φ ‖x‖ * ‖x‖) := by ring
      _ = φ ‖x‖ * ‖x‖ := by rw [hab, one_mul]
  · calc
      ‖a • f + b • g‖ ≤ ‖a • f‖ + ‖b • g‖ := norm_add_le _ _
      _ = a * ‖f‖ + b * ‖g‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * φ ‖x‖ + b * φ ‖x‖ := by gcongr
      _ = φ ‖x‖ := by rw [← add_mul, hab, one_mul]

/-- **Part (a), closedness**: for every `x : X`, `dualitySetPhi φ x` is closed in
`StrongDual ℝ X`. -/
theorem pdm_isClosed (φ : ℝ → ℝ) (x : X) : IsClosed (dualitySetPhi φ x) := by
  have heq :
      dualitySetPhi φ x =
        ((fun f : StrongDual ℝ X ↦ f x) ⁻¹' {φ ‖x‖ * ‖x‖}) ∩
          ((fun f : StrongDual ℝ X ↦ ‖f‖) ⁻¹' {φ ‖x‖}) := by
    ext f
    simp [mem_dualitySetPhi_iff]
  rw [heq]
  exact (isClosed_singleton.preimage (ContinuousLinearMap.apply ℝ ℝ x).continuous).inter
    (isClosed_singleton.preimage continuous_norm)

/-- **Part (a)**: for each `x : X`, `dualitySetPhi φ x` is nonempty, bounded, convex, and
closed. -/
theorem pdm_part_a {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) (x : X) :
    (dualitySetPhi φ x).Nonempty ∧ Bornology.IsBounded (dualitySetPhi φ x) ∧
      Convex ℝ (dualitySetPhi φ x) ∧ IsClosed (dualitySetPhi φ x) :=
  ⟨pdm_nonempty hφ x, pdm_isBounded φ x, pdm_convex hφ x, pdm_isClosed φ x⟩

/-- Canonical single-valued selector `J_φ : X → StrongDual ℝ X` choosing an element of
`dualitySetPhi φ x`. When `dualitySetPhi φ x` is a subsingleton, this selector is uniquely
determined. -/
noncomputable def dualityMapPhi (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ) (x : X) :
    StrongDual ℝ X :=
  (pdm_nonempty hφ x).choose

/-- Defining choice identity for `dualityMapPhi`. -/
theorem dualityMapPhi_def (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ) (x : X) :
    dualityMapPhi φ hφ x = (pdm_nonempty hφ x).choose := by
  rfl

/-- `dualityMapPhi φ hφ x` belongs to `dualitySetPhi φ x`. -/
theorem dualityMapPhi_mem_dualitySetPhi {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) (x : X) :
    dualityMapPhi φ hφ x ∈ dualitySetPhi φ x :=
  (pdm_nonempty hφ x).choose_spec

@[simp]
theorem dualityMapPhi_apply_self {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) (x : X) :
    dualityMapPhi φ hφ x x = φ ‖x‖ * ‖x‖ :=
  (mem_dualitySetPhi_iff.mp (dualityMapPhi_mem_dualitySetPhi hφ x)).1

@[simp]
theorem norm_dualityMapPhi {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) (x : X) :
    ‖dualityMapPhi φ hφ x‖ = φ ‖x‖ :=
  (mem_dualitySetPhi_iff.mp (dualityMapPhi_mem_dualitySetPhi hφ x)).2

@[simp]
theorem dualityMapPhi_zero {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) :
    dualityMapPhi φ hφ (0 : X) = 0 :=
  eq_zero_of_norm_eq_zero (by rw [norm_dualityMapPhi, norm_zero, hφ.map_zero])

/-- Evaluation upper bound for `dualityMapPhi`. -/
theorem dualityMapPhi_apply_le {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) (x y : X) :
    dualityMapPhi φ hφ x y ≤ φ ‖x‖ * ‖y‖ := by
  calc
    dualityMapPhi φ hφ x y ≤ ‖dualityMapPhi φ hφ x y‖ := le_abs_self _
    _ ≤ ‖dualityMapPhi φ hφ x‖ * ‖y‖ := (dualityMapPhi φ hφ x).le_opNorm y
    _ = φ ‖x‖ * ‖y‖ := by rw [norm_dualityMapPhi]

/-- When `dualitySetPhi φ x` is a subsingleton, every element of `dualitySetPhi φ x` equals
`dualityMapPhi φ hφ x`. -/
theorem eq_dualityMapPhi_of_mem_dualitySetPhi {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) {x : X}
    (h_sv : (dualitySetPhi φ x).Subsingleton) {f : StrongDual ℝ X}
    (hf : f ∈ dualitySetPhi φ x) :
    f = dualityMapPhi φ hφ x :=
  h_sv hf (dualityMapPhi_mem_dualitySetPhi hφ x)

/-- When `dualitySetPhi φ x` is a subsingleton, membership in `dualitySetPhi φ x` is equality with
`dualityMapPhi φ hφ x`. -/
theorem mem_dualitySetPhi_iff_eq_dualityMapPhi {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) {x : X}
    (h_sv : (dualitySetPhi φ x).Subsingleton) {f : StrongDual ℝ X} :
    f ∈ dualitySetPhi φ x ↔ f = dualityMapPhi φ hφ x :=
  ⟨eq_dualityMapPhi_of_mem_dualitySetPhi hφ h_sv,
    fun h ↦ h ▸ dualityMapPhi_mem_dualitySetPhi hφ x⟩

/-- Oddness of `dualityMapPhi` when `dualitySetPhi φ (-x)` is a subsingleton. -/
theorem dualityMapPhi_neg_of_subsingleton {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) {x : X}
    (h_sv : (dualitySetPhi φ (-x)).Subsingleton) :
    dualityMapPhi φ hφ (-x) = -dualityMapPhi φ hφ x := by
  symm
  refine eq_dualityMapPhi_of_mem_dualitySetPhi hφ h_sv ?_
  rw [mem_dualitySetPhi_neg_iff, neg_neg]
  exact dualityMapPhi_mem_dualitySetPhi hφ x

@[simp]
theorem dualityMapPhi_neg {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) [NormedSpace.IsSmoothNorm X]
    (x : X) :
    dualityMapPhi φ hφ (-x) = -dualityMapPhi φ hφ x :=
  dualityMapPhi_neg_of_subsingleton hφ
    ((isSmoothNorm_iff_forall_dualitySetPhi_subsingleton hφ).mp ‹_› (-x))

/-- Relation between `dualityMapPhi` and `NormedSpace.dualityMap` on a smooth space without
division. -/
theorem norm_smul_dualityMapPhi_eq_smul_dualityMap {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    [NormedSpace.IsSmoothNorm X] (x : X) :
    ‖x‖ • dualityMapPhi φ hφ x = φ ‖x‖ • NormedSpace.dualityMap ℝ x := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx, hφ.map_zero, zero_smul, zero_smul]
  · have hmem : (φ ‖x‖ / ‖x‖) • NormedSpace.dualityMap ℝ x ∈ dualitySetPhi φ x := by
      refine mem_dualitySetPhi_iff.mpr ⟨?_, ?_⟩
      · have hself : NormedSpace.dualityMap ℝ x x = ‖x‖ ^ 2 := by simp
        simp only [smul_apply, smul_eq_mul, hself, sq]
        field_simp [hx.ne']
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hφ.nonneg hx.le) hx.le),
          NormedSpace.norm_dualityMap]
        exact div_mul_cancel₀ (φ ‖x‖) hx.ne'
    have heq := eq_dualityMapPhi_of_mem_dualitySetPhi hφ
      ((isSmoothNorm_iff_forall_dualitySetPhi_subsingleton hφ).mp ‹_› x) hmem
    rw [← heq, smul_smul, mul_div_cancel₀ _ hx.ne']

/-- On a smooth space, for any vector with `0 < ‖x‖`, `dualityMapPhi φ hφ x` is the positive
rescaling `(φ ‖x‖ / ‖x‖) • NormedSpace.dualityMap ℝ x`. -/
theorem dualityMapPhi_eq_smul_dualityMap {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    [NormedSpace.IsSmoothNorm X] {x : X} (hx : 0 < ‖x‖) :
    dualityMapPhi φ hφ x = (φ ‖x‖ / ‖x‖) • NormedSpace.dualityMap ℝ x := by
  refine smul_right_injective (StrongDual ℝ X) hx.ne' ?_
  dsimp only
  rw [norm_smul_dualityMapPhi_eq_smul_dualityMap, smul_smul, mul_div_cancel₀ _ hx.ne']

/-- For `φ = id` on a smooth space, `dualityMapPhi id` agrees with `NormedSpace.dualityMap ℝ`. -/
theorem dualityMapPhi_id_eq_dualityMap [NormedSpace.IsSmoothNorm X] (x : X) :
    dualityMapPhi id IsNormalizationFn.id x = NormedSpace.dualityMap ℝ x := by
  symm
  refine eq_dualityMapPhi_of_mem_dualitySetPhi IsNormalizationFn.id
    ((isSmoothNorm_iff_forall_dualitySetPhi_subsingleton IsNormalizationFn.id).mp ‹_› x) ?_
  rw [dualitySetPhi_eq_dualitySet]
  exact NormedSpace.dualityMap_mem_dualitySet ℝ x

end PartA

/-! ### Parts (b), (c), and (d) of the duality-mapping proposition -/

section PartsBCD

section PartB

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Part (b)**: the duality mapping `dualitySetPhi φ` is monotone, satisfying
`0 ≤ (φ ‖x‖ - φ ‖y‖) * (‖x‖ - ‖y‖) ≤ (xStar - yStar) (x - y)` for all
`xStar ∈ dualitySetPhi φ x` and `yStar ∈ dualitySetPhi φ y`. -/
theorem pdm_monotone {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) {x y : X}
    {xStar yStar : StrongDual ℝ X}
    (hxStar : xStar ∈ dualitySetPhi φ x) (hyStar : yStar ∈ dualitySetPhi φ y) :
    0 ≤ (φ ‖x‖ - φ ‖y‖) * (‖x‖ - ‖y‖) ∧
      (φ ‖x‖ - φ ‖y‖) * (‖x‖ - ‖y‖) ≤ (xStar - yStar) (x - y) := by
  obtain ⟨hxx, hxn⟩ := mem_dualitySetPhi_iff.mp hxStar
  obtain ⟨hyy, hyn⟩ := mem_dualitySetPhi_iff.mp hyStar
  have hxy : xStar y ≤ φ ‖x‖ * ‖y‖ :=
    (le_abs_self _).trans ((xStar.le_opNorm y).trans_eq (by rw [hxn]))
  have hyx : yStar x ≤ φ ‖y‖ * ‖x‖ :=
    (le_abs_self _).trans ((yStar.le_opNorm x).trans_eq (by rw [hyn]))
  have hexp : (xStar - yStar) (x - y) = φ ‖x‖ * ‖x‖ + φ ‖y‖ * ‖y‖ - xStar y - yStar x := by
    simp only [sub_apply, map_sub, hxx, hyy]
    ring
  have hprod :
      (φ ‖x‖ - φ ‖y‖) * (‖x‖ - ‖y‖) =
        φ ‖x‖ * ‖x‖ + φ ‖y‖ * ‖y‖ - φ ‖x‖ * ‖y‖ - φ ‖y‖ * ‖x‖ := by
    ring
  have h0 : 0 ≤ (φ ‖x‖ - φ ‖y‖) * (‖x‖ - ‖y‖) := by
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hφ.monotoneOn (norm_nonneg x) (norm_nonneg y) hle))
        (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (hφ.monotoneOn (norm_nonneg y) (norm_nonneg x) hle))
        (sub_nonneg.mpr hle)
  exact ⟨h0, by linarith⟩

/-- Nonnegativity consequence of part `(b)`: `0 ≤ (xStar - yStar) (x - y)`. -/
theorem pdm_monotone_nonneg {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) {x y : X}
    {xStar yStar : StrongDual ℝ X}
    (hxStar : xStar ∈ dualitySetPhi φ x) (hyStar : yStar ∈ dualitySetPhi φ y) :
    0 ≤ (xStar - yStar) (x - y) :=
  (pdm_monotone hφ hxStar hyStar).1.trans (pdm_monotone hφ hxStar hyStar).2

end PartB

section PartsCD

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Part (c)**: if `X` is strictly convex, then `dualitySetPhi φ` is strictly monotone, i.e.,
`0 < (xStar - yStar) (x - y)` whenever `x ≠ y`, `xStar ∈ dualitySetPhi φ x`, and
`yStar ∈ dualitySetPhi φ y`. Note that when `‖x‖ = ‖y‖` with `x ≠ y`, the intermediate product
`(φ ‖x‖ - φ ‖y‖) * (‖x‖ - ‖y‖)` is `0` while `(xStar - yStar) (x - y)` is strictly positive, so
the overall monotonicity inequality is always strict for `x ≠ y`. -/
theorem pdm_strictMono [StrictConvexSpace ℝ X] {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    {x y : X} (hxy : x ≠ y) {xStar yStar : StrongDual ℝ X}
    (hxStar : xStar ∈ dualitySetPhi φ x) (hyStar : yStar ∈ dualitySetPhi φ y) :
    0 < (xStar - yStar) (x - y) := by
  obtain ⟨h0, hle⟩ := pdm_monotone hφ hxStar hyStar
  by_contra hnotpos
  push Not at hnotpos
  have hprod_zero : (φ ‖x‖ - φ ‖y‖) * (‖x‖ - ‖y‖) = 0 := le_antisymm (hle.trans hnotpos) h0
  have hnorm_eq : ‖x‖ = ‖y‖ := by
    rcases mul_eq_zero.mp hprod_zero with h1 | h2
    · exact hφ.injOn (norm_nonneg x) (norm_nonneg y) (sub_eq_zero.mp h1)
    · exact sub_eq_zero.mp h2
  have hx_pos : 0 < ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · exfalso
      have hx_eq : x = 0 := norm_eq_zero.mp hx0.symm
      have hy_eq : y = 0 := norm_eq_zero.mp (hnorm_eq.symm.trans hx0.symm)
      exact hxy (hx_eq.trans hy_eq.symm)
    · exact hxpos
  have hφ_pos : 0 < φ ‖x‖ := hφ.pos hx_pos
  obtain ⟨hxx, hxn⟩ := mem_dualitySetPhi_iff.mp hxStar
  obtain ⟨hyy, hyn⟩ := mem_dualitySetPhi_iff.mp hyStar
  have hexp : (xStar - yStar) (x - y) = 2 * φ ‖x‖ * ‖x‖ - xStar y - yStar x := by
    simp only [sub_apply, map_sub, hxx, hyy, hnorm_eq]
    ring
  have hsum_apply : 4 * φ ‖x‖ * ‖x‖ ≤ (xStar + yStar) (x + y) := by
    have heq : (xStar + yStar) (x + y) = 2 * φ ‖x‖ * ‖x‖ + xStar y + yStar x := by
      simp only [add_apply, map_add, hxx, hyy, hnorm_eq]
      ring
    linarith
  have hop : (xStar + yStar) (x + y) ≤ 2 * φ ‖x‖ * ‖x + y‖ := by
    calc
      (xStar + yStar) (x + y) ≤ ‖(xStar + yStar) (x + y)‖ := le_abs_self _
      _ ≤ ‖xStar + yStar‖ * ‖x + y‖ := (xStar + yStar).le_opNorm (x + y)
      _ ≤ (‖xStar‖ + ‖yStar‖) * ‖x + y‖ := by gcongr; exact norm_add_le xStar yStar
      _ = 2 * φ ‖x‖ * ‖x + y‖ := by rw [hxn, hyn, hnorm_eq]; ring
  have h2le : 2 * ‖x‖ ≤ ‖x + y‖ := by
    have hmul : 2 * φ ‖x‖ * (2 * ‖x‖) ≤ 2 * φ ‖x‖ * ‖x + y‖ := by linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hadd_eq : ‖x + y‖ = ‖x‖ + ‖y‖ :=
    le_antisymm (norm_add_le x y) (by linarith [hnorm_eq])
  exact hxy (eq_of_norm_eq_of_norm_add_eq hnorm_eq hadd_eq)

/-- Strict monotonicity of the selector `dualityMapPhi` when `X` is strictly convex. -/
theorem dualityMapPhi_strictMono [StrictConvexSpace ℝ X] {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    {x y : X} (hxy : x ≠ y) :
    0 < (dualityMapPhi φ hφ x - dualityMapPhi φ hφ y) (x - y) :=
  pdm_strictMono hφ hxy (dualityMapPhi_mem_dualitySetPhi hφ x)
    (dualityMapPhi_mem_dualitySetPhi hφ y)

/-- Injectivity of `dualityMapPhi` when `X` is strictly convex. -/
theorem dualityMapPhi_injective [StrictConvexSpace ℝ X] {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ) :
    Function.Injective (dualityMapPhi φ (X := X) hφ) := by
  intro x y hxy
  by_contra hne
  have hpos := dualityMapPhi_strictMono hφ hne
  rw [hxy, sub_self, zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- **Part (d)**: if `StrongDual ℝ X` is strictly convex, then `dualitySetPhi φ x` is a
subsingleton for every `x : X`. -/
theorem pdm_subsingleton {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    [StrictConvexSpace ℝ (StrongDual ℝ X)] (x : X) :
    (dualitySetPhi φ x).Subsingleton := by
  intro f₁ hf₁ f₂ hf₂
  obtain ⟨hf₁x, hf₁n⟩ := mem_dualitySetPhi_iff.mp hf₁
  obtain ⟨hf₂x, hf₂n⟩ := mem_dualitySetPhi_iff.mp hf₂
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · have h1 : ‖f₁‖ = 0 := hf₁n.trans (by rw [← hx, hφ.map_zero])
    have h2 : ‖f₂‖ = 0 := hf₂n.trans (by rw [← hx, hφ.map_zero])
    rw [norm_eq_zero.mp h1, norm_eq_zero.mp h2]
  · apply eq_of_norm_eq_of_norm_add_eq (hf₁n.trans hf₂n.symm)
    have hupper : ‖f₁ + f₂‖ ≤ ‖f₁‖ + ‖f₂‖ := norm_add_le f₁ f₂
    have hlower : ‖f₁‖ + ‖f₂‖ ≤ ‖f₁ + f₂‖ := by
      have happ : (f₁ + f₂) x = 2 * φ ‖x‖ * ‖x‖ := by
        rw [add_apply, hf₁x, hf₂x]
        ring
      have hop : 2 * φ ‖x‖ * ‖x‖ ≤ ‖f₁ + f₂‖ * ‖x‖ :=
        happ.symm.trans_le ((le_abs_self _).trans ((f₁ + f₂).le_opNorm x))
      have hmul : 2 * φ ‖x‖ ≤ ‖f₁ + f₂‖ := le_of_mul_le_mul_right hop hx
      linarith [hf₁n, hf₂n]
    exact le_antisymm hupper hlower

end PartsCD

end PartsBCD

/-! ### Part (e): surjectivity and demicontinuity -/

section PartE

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Surjectivity onto `StrongDual ℝ X` at the set-valued level when `X` is reflexive. -/
theorem pdm_surjective_set {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (f : StrongDual ℝ X) :
    ∃ x : X, f ∈ dualitySetPhi φ x := by
  rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
  · refine ⟨0, ?_⟩
    rw [eq_zero_of_norm_eq_zero hf0.symm, dualitySetPhi_zero φ hφ.map_zero]
    rfl
  · let S : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' Metric.closedBall (0 : X) 1
    have hS_cpt : IsCompact S := TauCeti.isCompact_toWeakSpace_closedBall h_refl 0 1
    have hS_ne : S.Nonempty := ⟨toWeakSpace ℝ X 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    let g : WeakSpace ℝ X → ℝ := fun w ↦ f ((toWeakSpace ℝ X).symm w)
    have hg_cont : Continuous g := WeakBilin.eval_continuous (topDualPairing ℝ X).flip f
    obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hS_cpt.exists_isMaxOn hS_ne hg_cont.continuousOn
    obtain ⟨u, hu_ball, rfl⟩ := hw₀_mem
    have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball
    have hmax : ∀ v : X, ‖v‖ ≤ 1 → |f v| ≤ f u := by
      intro v hv
      have h1 : f v ≤ f u :=
        hw₀_max ⟨v, by simpa [Metric.mem_closedBall, dist_zero_right] using hv, rfl⟩
      have h2 : f (-v) ≤ f u :=
        hw₀_max ⟨-v, by simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hv, rfl⟩
      rw [map_neg] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hfu_nonneg : 0 ≤ f u := (abs_nonneg (f 0)).trans (hmax 0 (by simp))
    have hnorm_le : ‖f‖ ≤ f u := by
      refine ContinuousLinearMap.opNorm_le_bound f hfu_nonneg fun y ↦ ?_
      rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
      · have hfy := f.le_opNorm y
        rw [← hy, mul_zero] at hfy ⊢
        exact hfy
      · have hunit : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le), inv_mul_cancel₀ hy.ne']
        have habs := hmax (‖y‖⁻¹ • y) hunit
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hy.le)] at habs
        have hmul := mul_le_mul_of_nonneg_right habs hy.le
        rw [mul_right_comm, inv_mul_cancel₀ hy.ne', one_mul] at hmul
        simpa [Real.norm_eq_abs] using hmul
    have hfu_le : f u ≤ ‖f‖ :=
      (le_abs_self _).trans ((f.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg f) hu_le))
    have hfu_eq : f u = ‖f‖ := le_antisymm hfu_le hnorm_le
    have hu_norm : ‖u‖ = 1 := by
      refine le_antisymm hu_le ?_
      have hmul : ‖f‖ * 1 ≤ ‖f‖ * ‖u‖ :=
        (by rw [mul_one, hfu_eq] : ‖f‖ * 1 = f u).trans_le ((le_abs_self _).trans (f.le_opNorm u))
      exact le_of_mul_le_mul_left hmul hf_pos
    obtain ⟨t, ht_nonneg, hφt⟩ := hφ.exists_eq_of_nonneg (norm_nonneg f)
    have hnorm_tu : ‖t • u‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, hu_norm, mul_one]
    refine ⟨t • u, mem_dualitySetPhi_iff.mpr ⟨?_, ?_⟩⟩
    · rw [hnorm_tu, hφt, map_smul, smul_eq_mul, hfu_eq]
      ring
    · rw [hnorm_tu, hφt]

/-- **Part (e), surjectivity**: if `X` is reflexive and `dualitySetPhi φ` is single-valued, then
`dualityMapPhi φ hφ` is surjective onto `StrongDual ℝ X`. -/
theorem pdm_surjective {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) :
    Function.Surjective (dualityMapPhi φ (X := X) hφ) := by
  intro f
  obtain ⟨x, hx⟩ := pdm_surjective_set hφ h_refl f
  exact ⟨x, (eq_dualityMapPhi_of_mem_dualitySetPhi hφ (h_sv x) hx).symm⟩

/-- Norm-to-weak\* continuity of `dualityMapPhi` when `dualitySetPhi φ` is single-valued. -/
theorem pdm_continuous_toWeakDual {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) :
    Continuous (fun x : X ↦ StrongDual.toWeakDual (dualityMapPhi φ hφ x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let ψ : X → WeakDual ℝ X := fun y ↦ StrongDual.toWeakDual (dualityMapPhi φ hφ y)
  have hmem : ∀ᶠ y in 𝓝 x,
      ψ y ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) (φ (‖x‖ + 1)) := by
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ψ]
    change ‖dualityMapPhi φ hφ y‖ ≤ φ (‖x‖ + 1)
    rw [norm_dualityMapPhi]
    have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
      have hsub : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
      calc
        ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by linarith
    exact hφ.monotoneOn (norm_nonneg y) (add_nonneg (norm_nonneg x) zero_le_one) hy_norm
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X)
    (φ (‖x‖ + 1))).tendsto_nhds_of_unique_mapClusterPt hmem fun g _ hg ↦ ?_
  have hφ_cont : Continuous (fun y : X ↦ φ ‖y‖) :=
    hφ.continuousOn.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  have hgnorm : ‖WeakDual.toStrongDual g‖ ≤ φ ‖x‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ y in 𝓝 x,
        ψ y ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) (φ ‖x‖ + ε) := by
      filter_upwards [(hφ_cont.tendsto x).eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))]
        with y hy
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ψ]
      change ‖dualityMapPhi φ hφ y‖ ≤ φ ‖x‖ + ε
      rw [norm_dualityMapPhi]
      exact hy.le
    have hcl := (WeakDual.isClosed_closedBall (0 : StrongDual ℝ X)
      (φ ‖x‖ + ε)).mem_of_mapClusterPt hg hev
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl
  have hgeval : (WeakDual.toStrongDual g) x = φ ‖x‖ * ‖x‖ := by
    have hmap_eval : MapClusterPt (g x) (𝓝 x) (fun y : X ↦ ψ y x) :=
      hg.continuousAt_comp (WeakDual.eval_continuous x).continuousAt
    have htend : Filter.Tendsto (fun y : X ↦ ψ y x) (𝓝 x) (𝓝 (φ ‖x‖ * ‖x‖)) := by
      have hterm1 : Filter.Tendsto (fun y : X ↦ φ ‖y‖ * ‖y‖) (𝓝 x) (𝓝 (φ ‖x‖ * ‖x‖)) :=
        (hφ_cont.mul continuous_norm).tendsto x
      have hterm2 : Filter.Tendsto (fun y : X ↦ dualityMapPhi φ hφ y (x - y)) (𝓝 x) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun y : X ↦ φ ‖y‖ * ‖x - y‖) (fun y ↦ ?_) ?_
        · exact ((dualityMapPhi φ hφ y).le_opNorm (x - y)).trans_eq (by rw [norm_dualityMapPhi])
        · have h2 : Filter.Tendsto (fun y : X ↦ ‖x - y‖) (𝓝 x) (𝓝 0) := by
            simpa [sub_self] using ((continuous_const (y := x)).sub continuous_id).norm.tendsto x
          simpa using (hφ_cont.tendsto x).mul h2
      have hsum : Filter.Tendsto (fun y : X ↦ φ ‖y‖ * ‖y‖ + dualityMapPhi φ hφ y (x - y))
          (𝓝 x) (𝓝 (φ ‖x‖ * ‖x‖)) := by
        simpa using hterm1.add hterm2
      refine hsum.congr fun y ↦ ?_
      change φ ‖y‖ * ‖y‖ + dualityMapPhi φ hφ y (x - y) = dualityMapPhi φ hφ y x
      rw [map_sub, dualityMapPhi_apply_self]
      ring
    exact eq_of_nhds_neBot (h := hmap_eval.clusterPt.mono htend)
  have heq_strong : WeakDual.toStrongDual g = dualityMapPhi φ hφ x :=
    eq_dualityMapPhi_of_mem_dualitySetPhi hφ (h_sv x)
      ((mem_dualitySetPhi_iff_norm_le hφ).mpr ⟨hgeval, hgnorm⟩)
  exact WeakDual.toStrongDual.injective heq_strong

/-- **Part (e), demicontinuity**: if `X` is reflexive and `dualitySetPhi φ` is single-valued, then
`dualityMapPhi φ hφ` is continuous from the norm topology on `X` to the weak topology on
`StrongDual ℝ X`. -/
theorem pdm_demicontinuous {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) :
    Continuous (fun x : X ↦ toWeakSpace ℝ (StrongDual ℝ X) (dualityMapPhi φ hφ x)) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun Λ ↦ ?_
  obtain ⟨z, hz⟩ := h_refl Λ
  have hcont : Continuous (fun x : X ↦ (StrongDual.toWeakDual (dualityMapPhi φ hφ x)) z) :=
    (WeakDual.eval_continuous z).comp (pdm_continuous_toWeakDual hφ h_sv)
  refine hcont.congr fun x ↦ ?_
  change (StrongDual.toWeakDual (dualityMapPhi φ hφ x)) z = Λ (dualityMapPhi φ hφ x)
  rw [← hz]
  rfl

/-- Sequential demicontinuity form of part `(e)`: if `x_n → x` strongly in `X`, then
`dualityMapPhi φ hφ (x_n) ⇀ dualityMapPhi φ hφ x` weakly in `StrongDual ℝ X`. -/
theorem pdm_demicontinuous_seq {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) {u : ℕ → X} {x : X}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 x)) :
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (dualityMapPhi φ hφ (u n)))
      Filter.atTop (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) (dualityMapPhi φ hφ x))) :=
  ((pdm_demicontinuous hφ h_refl h_sv).tendsto x).comp hu

end PartE

/-! ### Part (f): bijectivity and properties of the inverse duality mapping -/

section PartF

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Part (f), bijectivity**: if `X` is reflexive and locally uniformly convex and
`dualitySetPhi φ` is single-valued, then `dualityMapPhi φ hφ` is bijective onto
`StrongDual ℝ X`. -/
theorem pdm_bijective {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) :
    Function.Bijective (dualityMapPhi φ (X := X) hφ) :=
  ⟨dualityMapPhi_injective hφ, pdm_surjective hφ h_refl h_sv⟩

/-- Bundled equivalence `X ≃ StrongDual ℝ X` induced by `dualityMapPhi` under part `(f)`. -/
noncomputable def dualityMapPhiEquiv (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) :
    X ≃ StrongDual ℝ X :=
  Equiv.ofBijective (dualityMapPhi φ hφ) (pdm_bijective hφ h_refl h_sv)

/-- Inverse duality mapping `J_φ⁻¹ : StrongDual ℝ X → X` under the hypotheses of part `(f)`. -/
noncomputable def dualityInvPhi (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) (f : StrongDual ℝ X) : X :=
  (dualityMapPhiEquiv φ hφ h_refl h_sv).symm f

section InvAPI

variable {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
  (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
  [NormedSpace.IsLocallyUniformlyConvex X]
  (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton)

@[simp]
theorem dualityMapPhiEquiv_apply (x : X) :
    dualityMapPhiEquiv φ hφ h_refl h_sv x = dualityMapPhi φ hφ x := by
  rfl

/-- Defining equivalence-inverse formula for `dualityInvPhi`. -/
theorem dualityInvPhi_def (f : StrongDual ℝ X) :
    dualityInvPhi φ hφ h_refl h_sv f = (dualityMapPhiEquiv φ hφ h_refl h_sv).symm f := by
  rfl

@[simp]
theorem dualityMapPhiEquiv_symm_apply (f : StrongDual ℝ X) :
    (dualityMapPhiEquiv φ hφ h_refl h_sv).symm f = dualityInvPhi φ hφ h_refl h_sv f := by
  rfl

@[simp]
theorem dualityMapPhi_dualityInvPhi (f : StrongDual ℝ X) :
    dualityMapPhi φ hφ (dualityInvPhi φ hφ h_refl h_sv f) = f :=
  (dualityMapPhiEquiv φ hφ h_refl h_sv).apply_symm_apply f

@[simp]
theorem dualityInvPhi_dualityMapPhi (x : X) :
    dualityInvPhi φ hφ h_refl h_sv (dualityMapPhi φ hφ x) = x :=
  (dualityMapPhiEquiv φ hφ h_refl h_sv).symm_apply_apply x

/-- Equivalence between `dualityMapPhi` and `dualityInvPhi` equations. -/
theorem dualityMapPhi_eq_iff_eq_dualityInvPhi {x : X} {f : StrongDual ℝ X} :
    dualityMapPhi φ hφ x = f ↔ x = dualityInvPhi φ hφ h_refl h_sv f :=
  (dualityMapPhiEquiv φ hφ h_refl h_sv).eq_symm_apply.symm

/-- Equivalence between `dualityInvPhi` and `dualityMapPhi` equations. -/
theorem dualityInvPhi_eq_iff_eq_dualityMapPhi {f : StrongDual ℝ X} {x : X} :
    dualityInvPhi φ hφ h_refl h_sv f = x ↔ f = dualityMapPhi φ hφ x :=
  (dualityMapPhiEquiv φ hφ h_refl h_sv).symm_apply_eq

@[simp]
theorem dualityInvPhi_zero : dualityInvPhi φ hφ h_refl h_sv 0 = 0 :=
  (dualityInvPhi_eq_iff_eq_dualityMapPhi hφ h_refl h_sv).mpr (dualityMapPhi_zero hφ).symm

@[simp]
theorem dualityInvPhi_neg (f : StrongDual ℝ X) :
    dualityInvPhi φ hφ h_refl h_sv (-f) = -dualityInvPhi φ hφ h_refl h_sv f := by
  rw [dualityInvPhi_eq_iff_eq_dualityMapPhi, dualityMapPhi_neg_of_subsingleton hφ (h_sv _),
    dualityMapPhi_dualityInvPhi]

/-- Norm identity `φ ‖dualityInvPhi ... f‖ = ‖f‖`. -/
theorem map_norm_dualityInvPhi (f : StrongDual ℝ X) :
    φ ‖dualityInvPhi φ hφ h_refl h_sv f‖ = ‖f‖ := by
  have h := norm_dualityMapPhi hφ (dualityInvPhi φ hφ h_refl h_sv f)
  rw [dualityMapPhi_dualityInvPhi] at h
  exact h.symm

/-- Pairing identity `f (dualityInvPhi ... f) = ‖f‖ * ‖dualityInvPhi ... f‖`. -/
theorem apply_dualityInvPhi (f : StrongDual ℝ X) :
    f (dualityInvPhi φ hφ h_refl h_sv f) = ‖f‖ * ‖dualityInvPhi φ hφ h_refl h_sv f‖ := by
  have h := dualityMapPhi_apply_self hφ (dualityInvPhi φ hφ h_refl h_sv f)
  rwa [dualityMapPhi_dualityInvPhi, map_norm_dualityInvPhi hφ h_refl h_sv] at h

/-- `dualityInvPhi` sends bounded sets in `StrongDual ℝ X` to bounded sets in `X`. -/
theorem pdm_inv_isBounded_image {s : Set (StrongDual ℝ X)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (dualityInvPhi φ hφ h_refl h_sv '' s) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ X)).mp hs
  obtain ⟨M, hM_nonneg, hφM⟩ := hφ.exists_eq_of_nonneg (le_max_left 0 r)
  refine (Metric.isBounded_closedBall (x := (0 : X)) (r := M)).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hf_norm : ‖f‖ ≤ max 0 r := by
    have hmem : f ∈ Metric.closedBall (0 : StrongDual ℝ X) r := hr hf
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_right 0 r)
  have hφ_le : φ ‖dualityInvPhi φ hφ h_refl h_sv f‖ ≤ φ M := by
    rw [map_norm_dualityInvPhi hφ h_refl h_sv, hφM]
    exact hf_norm
  exact (hφ.le_iff (norm_nonneg _) hM_nonneg).mp hφ_le

/-- **Part (f), boundedness**: `dualityInvPhi` maps closed balls in `StrongDual ℝ X` to bounded
subsets of `X`. -/
theorem pdm_inv_bounded (r : ℝ) :
    Bornology.IsBounded (dualityInvPhi φ hφ h_refl h_sv '' Metric.closedBall 0 r) :=
  pdm_inv_isBounded_image hφ h_refl h_sv Metric.isBounded_closedBall

/-- **Part (f), continuity**: `dualityInvPhi` is continuous from `StrongDual ℝ X` to `X`. -/
theorem pdm_inv_continuous :
    Continuous (dualityInvPhi φ (X := X) hφ h_refl h_sv) := by
  rw [continuous_iff_seqContinuous]
  intro f_n f hf_tend
  let Jinv := dualityInvPhi φ (X := X) hφ h_refl h_sv
  let x_n : ℕ → X := fun n ↦ Jinv (f_n n)
  let x : X := Jinv f
  have hnorm_tend : Filter.Tendsto (fun n ↦ ‖x_n n‖) Filter.atTop (𝓝 ‖x‖) := by
    refine hφ.tendsto_nhds_of_tendsto_map (Eventually.of_forall fun n ↦ norm_nonneg _)
      (norm_nonneg x) ?_
    simpa [x_n, x, Jinv, map_norm_dualityInvPhi] using hf_tend.norm
  rcases eq_or_ne x 0 with hx0 | hx0
  · have hx_eq : dualityInvPhi φ hφ h_refl h_sv f = 0 := hx0
    rw [hx_eq, tendsto_zero_iff_norm_tendsto_zero]
    simpa [x, x_n, Jinv, hx0] using hnorm_tend
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hφx_pos : 0 < φ ‖x‖ := hφ.pos hx_pos
    have hball_mem : ∀ᶠ n in Filter.atTop,
        toWeakSpace ℝ X (x_n n) ∈ toWeakSpace ℝ X '' Metric.closedBall (0 : X) (‖x‖ + 1) := by
      filter_upwards [hnorm_tend.eventually (Iio_mem_nhds (lt_add_one ‖x‖))] with n hn
      exact ⟨x_n n, by simpa [Metric.mem_closedBall, dist_zero_right] using hn.le, rfl⟩
    have hK : IsCompact (toWeakSpace ℝ X '' Metric.closedBall (0 : X) (‖x‖ + 1)) :=
      TauCeti.isCompact_toWeakSpace_closedBall h_refl 0 (‖x‖ + 1)
    have hweak_tend :
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (x_n n)) Filter.atTop
          (𝓝 (toWeakSpace ℝ X x)) := by
      refine hK.tendsto_nhds_of_unique_mapClusterPt hball_mem fun w _ hw ↦ ?_
      let y : X := (toWeakSpace ℝ X).symm w
      have hw_eq : w = toWeakSpace ℝ X y := (LinearEquiv.apply_symm_apply _ w).symm
      have hy_norm_le : ‖y‖ ≤ ‖x‖ := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hball_eps : ∀ᶠ n in Filter.atTop,
            toWeakSpace ℝ X (x_n n) ∈ toWeakSpace ℝ X '' Metric.closedBall (0 : X) (‖x‖ + ε) := by
          filter_upwards [hnorm_tend.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))]
            with n hn
          exact ⟨x_n n, by simpa [Metric.mem_closedBall, dist_zero_right] using hn.le, rfl⟩
        have hclosed_eps : IsClosed (toWeakSpace ℝ X '' Metric.closedBall (0 : X) (‖x‖ + ε)) :=
          (TauCeti.isCompact_toWeakSpace_closedBall h_refl 0 (‖x‖ + ε)).isClosed
        obtain ⟨y', hy', hy'w⟩ := hclosed_eps.mem_of_mapClusterPt hw hball_eps
        have hy'_eq : y' = y := (toWeakSpace ℝ X).injective (hy'w.trans hw_eq)
        rw [← hy'_eq]
        simpa [Metric.mem_closedBall, dist_zero_right] using hy'
      have hfy_eq : f y = φ ‖x‖ * ‖x‖ := by
        have heval_cluster : MapClusterPt (f y) Filter.atTop (fun n ↦ f (x_n n)) := by
          have hc : Continuous (fun v : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm v)) :=
            WeakBilin.eval_continuous (topDualPairing ℝ X).flip f
          simpa [y, Function.comp_def] using hw.continuousAt_comp hc.continuousAt
        have hfxn_tend : Filter.Tendsto (fun n ↦ f (x_n n)) Filter.atTop (𝓝 (φ ‖x‖ * ‖x‖)) := by
          have hdiff : Filter.Tendsto (fun n ↦ (f - f_n n) (x_n n)) Filter.atTop (𝓝 0) := by
            refine squeeze_zero_norm (a := fun n ↦ ‖f - f_n n‖ * ‖x_n n‖)
              (fun n ↦ (f - f_n n).le_opNorm _) ?_
            have hfn0 : Filter.Tendsto (fun n ↦ ‖f - f_n n‖) Filter.atTop (𝓝 0) := by
              simp_rw [norm_sub_rev f]
              rw [← tendsto_iff_norm_sub_tendsto_zero]
              exact hf_tend
            simpa using hfn0.mul hnorm_tend
          have hfnxn : Filter.Tendsto (fun n ↦ f_n n (x_n n)) Filter.atTop (𝓝 (φ ‖x‖ * ‖x‖)) := by
            have hφ_tend : Filter.Tendsto (fun n ↦ φ ‖x_n n‖) Filter.atTop (𝓝 (φ ‖x‖)) := by
              simpa [x_n, x, Jinv, map_norm_dualityInvPhi] using hf_tend.norm
            have heq : (fun n ↦ f_n n (x_n n)) = fun n ↦ φ ‖x_n n‖ * ‖x_n n‖ := by
              funext n
              rw [show f_n n (x_n n) = ‖f_n n‖ * ‖x_n n‖ from
                apply_dualityInvPhi hφ h_refl h_sv (f_n n),
                map_norm_dualityInvPhi hφ h_refl h_sv (f_n n)]
            rw [heq]
            exact hφ_tend.mul hnorm_tend
          simpa using (hdiff.add hfnxn).congr (fun n ↦ by simp)
        exact eq_of_nhds_neBot (h := heval_cluster.clusterPt.mono hfxn_tend)
      have hfnorm_eq : ‖f‖ = φ ‖x‖ := (map_norm_dualityInvPhi hφ h_refl h_sv f).symm
      have hy_ge : ‖x‖ ≤ ‖y‖ := by
        have hop : φ ‖x‖ * ‖x‖ ≤ φ ‖x‖ * ‖y‖ :=
          hfy_eq.symm.trans_le
            ((le_abs_self _).trans ((f.le_opNorm y).trans_eq (by rw [hfnorm_eq])))
        exact le_of_mul_le_mul_left hop hφx_pos
      have hy_norm_eq : ‖y‖ = ‖x‖ := le_antisymm hy_norm_le hy_ge
      have hfx_eq : f x = φ ‖x‖ * ‖x‖ := by
        rw [apply_dualityInvPhi hφ h_refl h_sv f, hfnorm_eq]
      have hadd_le : 2 * ‖x‖ ≤ ‖x + y‖ := by
        have hop : 2 * φ ‖x‖ * ‖x‖ ≤ φ ‖x‖ * ‖x + y‖ := by
          calc
            2 * φ ‖x‖ * ‖x‖ = f (x + y) := by rw [map_add, hfx_eq, hfy_eq]; ring
            _ ≤ ‖f (x + y)‖ := le_abs_self _
            _ ≤ ‖f‖ * ‖x + y‖ := f.le_opNorm (x + y)
            _ = φ ‖x‖ * ‖x + y‖ := by rw [hfnorm_eq]
        exact le_of_mul_le_mul_left (by linarith) hφx_pos
      have hyx : x = y :=
        eq_of_norm_eq_of_norm_add_eq hy_norm_eq.symm
          (le_antisymm (norm_add_le x y) (by linarith [hy_norm_eq]))
      rw [hw_eq, hyx]
    exact (NormedSpace.tendsto_iff_tendsto_weak_and_tendsto_norm).mpr ⟨hweak_tend, hnorm_tend⟩

/-- **Part (f), monotonicity**: `dualityInvPhi` is monotone. -/
theorem pdm_inv_monotone (f g : StrongDual ℝ X) :
    0 ≤ (f - g) (dualityInvPhi φ hφ h_refl h_sv f - dualityInvPhi φ hφ h_refl h_sv g) := by
  let x := dualityInvPhi φ hφ h_refl h_sv f
  let y := dualityInvPhi φ hφ h_refl h_sv g
  have hx : f ∈ dualitySetPhi φ x := by
    rw [← dualityMapPhi_dualityInvPhi hφ h_refl h_sv f]
    exact dualityMapPhi_mem_dualitySetPhi hφ x
  have hy : g ∈ dualitySetPhi φ y := by
    rw [← dualityMapPhi_dualityInvPhi hφ h_refl h_sv g]
    exact dualityMapPhi_mem_dualitySetPhi hφ y
  exact pdm_monotone_nonneg hφ hx hy

/-- **Part (f), strict monotonicity**: `dualityInvPhi` is strictly monotone for `f ≠ g`. -/
theorem pdm_inv_strictMono {f g : StrongDual ℝ X} (hfg : f ≠ g) :
    0 < (f - g) (dualityInvPhi φ hφ h_refl h_sv f - dualityInvPhi φ hφ h_refl h_sv g) := by
  let x := dualityInvPhi φ hφ h_refl h_sv f
  let y := dualityInvPhi φ hφ h_refl h_sv g
  have hxy : x ≠ y := (dualityMapPhiEquiv φ hφ h_refl h_sv).symm.injective.ne hfg
  have hx : f ∈ dualitySetPhi φ x := by
    rw [← dualityMapPhi_dualityInvPhi hφ h_refl h_sv f]
    exact dualityMapPhi_mem_dualitySetPhi hφ x
  have hy : g ∈ dualitySetPhi φ y := by
    rw [← dualityMapPhi_dualityInvPhi hφ h_refl h_sv g]
    exact dualityMapPhi_mem_dualitySetPhi hφ y
  exact pdm_strictMono hφ hxy hx hy

end InvAPI

section HomeomorphAPI

/-- Norm-to-norm continuity of `dualityMapPhi` when `StrongDual ℝ X` additionally satisfies the
Kadec–Klee property (for instance when `StrongDual ℝ X` is locally uniformly convex or uniformly
convex). -/
theorem dualityMapPhi_continuous_of_hasKadecKlee {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.HasKadecKlee ℝ (StrongDual ℝ X)]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) :
    Continuous (dualityMapPhi φ (X := X) hφ) := by
  rw [continuous_iff_seqContinuous]
  intro u x hu
  have hweak := pdm_demicontinuous_seq hφ h_refl h_sv hu
  have hφ_cont : Continuous (fun y : X ↦ φ ‖y‖) :=
    hφ.continuousOn.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  have hnorm : Filter.Tendsto (fun n ↦ ‖dualityMapPhi φ hφ (u n)‖) Filter.atTop
      (𝓝 ‖dualityMapPhi φ hφ x‖) := by
    simpa [Function.comp_def, norm_dualityMapPhi] using (hφ_cont.tendsto x).comp hu
  exact NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hweak hnorm

/-- Bundled homeomorphism `StrongDual ℝ X ≃ₜ X` induced by `dualityInvPhi` when
`StrongDual ℝ X` has the Kadec–Klee property in addition to the hypotheses of part `(f)`. -/
noncomputable def dualityInvPhiHomeomorph (φ : ℝ → ℝ) (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X] [NormedSpace.HasKadecKlee ℝ (StrongDual ℝ X)]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) :
    StrongDual ℝ X ≃ₜ X where
  toEquiv := (dualityMapPhiEquiv φ hφ h_refl h_sv).symm
  continuous_toFun := pdm_inv_continuous hφ h_refl h_sv
  continuous_invFun := dualityMapPhi_continuous_of_hasKadecKlee hφ h_refl h_sv

@[simp]
theorem dualityInvPhiHomeomorph_apply {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X] [NormedSpace.HasKadecKlee ℝ (StrongDual ℝ X)]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) (f : StrongDual ℝ X) :
    dualityInvPhiHomeomorph φ hφ h_refl h_sv f = dualityInvPhi φ hφ h_refl h_sv f := by
  rfl

@[simp]
theorem dualityInvPhiHomeomorph_symm_apply {φ : ℝ → ℝ} (hφ : IsNormalizationFn φ)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.IsLocallyUniformlyConvex X] [NormedSpace.HasKadecKlee ℝ (StrongDual ℝ X)]
    (h_sv : ∀ x : X, (dualitySetPhi φ x).Subsingleton) (x : X) :
    (dualityInvPhiHomeomorph φ hφ h_refl h_sv).symm x = dualityMapPhi φ hφ x := by
  rfl

end HomeomorphAPI

end PartF

/-! ### Joint non-vacuity witness -/

section NonVacuity

private lemma surjective_inclusionInDoubleDual_real :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) := by
  intro Λ
  refine ⟨Λ (ContinuousLinearMap.id ℝ ℝ), ?_⟩
  ext f
  have hf_eq : f = f 1 • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [smul_eq_mul, mul_comm]
  rw [NormedSpace.dual_def]
  conv_lhs => rw [hf_eq]
  conv_rhs => rw [hf_eq]
  simp [map_smul, smul_eq_mul]

private def strongDual_real_linearIsometryEquiv :
    StrongDual ℝ ℝ ≃ₗᵢ[ℝ] ℝ where
  toFun f := f 1
  invFun c := c • ContinuousLinearMap.id ℝ ℝ
  left_inv f := by
    ext
    simp [smul_eq_mul, mul_comm]
  right_inv c := by simp
  map_add' f g := rfl
  map_smul' c f := rfl
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs] using f.le_opNorm (1 : ℝ)
    · refine ContinuousLinearMap.opNorm_le_bound f (norm_nonneg (f 1)) fun y ↦ ?_
      have hfy : f y = y * f 1 := by simpa [smul_eq_mul] using f.map_smul y (1 : ℝ)
      rw [hfy, norm_mul, mul_comm]
      exact le_rfl

/-- Non-vacuity witness: `(ℝ, id)` jointly satisfies all hypotheses of parts `(a)–(f)`,
including completeness, reflexivity, strict convexity of `ℝ` and `StrongDual ℝ ℝ`, local uniform
convexity of `ℝ`, Kadec–Klee on `StrongDual ℝ ℝ`, and single-valuedness of `dualitySetPhi id`. -/
theorem nonvacuity_dualityMapping :
    IsNormalizationFn id ∧
      CompleteSpace ℝ ∧
      StrictConvexSpace ℝ ℝ ∧
      StrictConvexSpace ℝ (StrongDual ℝ ℝ) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      NormedSpace.IsLocallyUniformlyConvex ℝ ∧
      NormedSpace.HasKadecKlee ℝ (StrongDual ℝ ℝ) ∧
      (∀ x : ℝ, (dualitySetPhi id x).Subsingleton) ∧
      dualityMapPhi id IsNormalizationFn.id (2 : ℝ) (3 : ℝ) = 6 := by
  have : StrictConvexSpace ℝ (StrongDual ℝ ℝ) :=
    strongDual_real_linearIsometryEquiv.strictConvexSpace_iff.mpr inferInstance
  have : NormedSpace.IsLocallyUniformlyConvex (StrongDual ℝ ℝ) :=
    strongDual_real_linearIsometryEquiv.isLocallyUniformlyConvex_iff.mpr
      NormedSpace.isLocallyUniformlyConvex_real
  refine ⟨IsNormalizationFn.id, inferInstance, inferInstance, inferInstance,
    surjective_inclusionInDoubleDual_real, NormedSpace.isLocallyUniformlyConvex_real,
    inferInstance, pdm_subsingleton IsNormalizationFn.id, ?_⟩
  have h1 : dualityMapPhi id IsNormalizationFn.id (2 : ℝ) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    symm
    refine eq_dualityMapPhi_of_mem_dualitySetPhi IsNormalizationFn.id
      (pdm_subsingleton IsNormalizationFn.id 2) ?_
    rw [mem_dualitySetPhi_iff]
    refine ⟨?_, ?_⟩
    · simp [smul_eq_mul]
    · rw [norm_smul, ContinuousLinearMap.norm_id]
      norm_num
  rw [h1]
  simp [smul_eq_mul]
  norm_num

end NonVacuity

end Papers.arxiv_2505_08678

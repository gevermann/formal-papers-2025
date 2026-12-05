module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12285.Defs

/-!
# Set Regularity Hierarchy, Averaging Characterizations, and Composition Calculus

Set-regularity implications from convexity to prox-regularity and super-regularity at a distance,
inner-product and norm-squared characterizations of firmly nonexpansive set-valued operators,
relaxed rescaled characterizations of pointwise almost `α`-firmly nonexpansive operators, the
multi-operator chain rule for compositions of pointwise almost `α`-firmly nonexpansive mappings,
and quantitative almost nonexpansiveness and almost firm nonexpansiveness bounds for metric
projectors and reflectors of `ε`-super-regular sets (`main.tex`,
Section 2).

## Main declarations

- **Convexity, prox-regularity, and super-regularity**: `isProxRegularSet_of_convex`,
  `isEpsSuperRegularOn_zero_of_convex`, `isEpsSuperRegularOn_of_convex`,
  `isSuperRegularAt_of_convex`, `isSetFirmlyNonexpansiveOn_metricProjSet_of_convex`,
  `isSetNonexpansiveOn_metricReflSet_of_convex`.
- **Firm nonexpansiveness characterizations**: `isSetFirmlyNonexpansiveOn_iff_sq`,
  `isSetFirmlyNonexpansiveOn_iff_inner`.
- **Relaxed rescaled operator and `aα`-fne equivalences**: `relaxedRescaledOp`,
  `relaxedRescaledOp_def`, `mem_relaxedRescaledOp_iff`,
  `relaxedRescaledOp_one_half`,
  `relaxedRescaledOp_one_half_metricProjSet`,
  `isPointwiseAlmostAlphaFNEWith_iff_relaxedRescaledOp`,
  `IsPointwiseAlmostAlphaFNEWith.to_almostNonexpansive`,
  `IsPointwiseAlmostAlphaFNE.to_almostNonexpansive`.
- **Binary and finite-chain composition of `aα`-fne operators**:
  `IsPointwiseAlmostAlphaFNEWith.setComp`,
  `IsPointwiseAlmostAlphaFNEWith.setComp_max`,
  `chainComp_isPointwiseAlmostAlphaFNEWith`,
  `chainComp_isPointwiseAlmostAlphaFNEWith_one_half`.
- **Projectors and reflectors of `ε`-super-regular sets**: `projHatEps`,
  `projCheckEps`, `reflTildeEps`,
  `IsEpsSuperRegularOn.isPointwiseAlmostAlphaFNEWith_metricProjSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansiveWith_metricProjSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansiveWith_metricReflSet`,
  `IsEpsSuperRegularOn.metricProjSet_and_metricReflSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_and_alphaFNE_metricProjSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_metricReflSet`,
  `IsEpsSuperRegularOn.isSingleValuedOn_metricProjSet_and_metricReflSet`,
  `IsEpsSuperRegularOn.fiber_metricProjSet_and_metricReflSet`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`):
- Section 2 (`\label{s:notation}`, lines 375--382): `isProxRegularSet_of_convex`,
  `isEpsSuperRegularOn_zero_of_convex`, `isEpsSuperRegularOn_of_convex`,
  `isSuperRegularAt_of_convex`, `isSetFirmlyNonexpansiveOn_metricProjSet_of_convex`,
  `isSetNonexpansiveOn_metricReflSet_of_convex`.
- Remark `\label{r:single-valued}` (lines 412--432): `isSetFirmlyNonexpansiveOn_iff_sq`,
  `isSetFirmlyNonexpansiveOn_iff_inner`.
- Lemma `\label{lem:average char}` (lines 435--447): `relaxedRescaledOp`, `relaxedRescaledOp_def`,
  `mem_relaxedRescaledOp_iff`, `relaxedRescaledOp_one_half`,
  `relaxedRescaledOp_one_half_metricProjSet`,
  `isPointwiseAlmostAlphaFNEWith_iff_relaxedRescaledOp`,
  `IsPointwiseAlmostAlphaFNEWith.to_almostNonexpansive`,
  `IsPointwiseAlmostAlphaFNE.to_almostNonexpansive`.
- Lemma `\label{t:av-comp av}` (lines 451--478): `IsPointwiseAlmostAlphaFNEWith.setComp`,
  `IsPointwiseAlmostAlphaFNEWith.setComp_max`, `chainComp_isPointwiseAlmostAlphaFNEWith`,
  `chainComp_isPointwiseAlmostAlphaFNEWith_one_half`.
- Lemma `\label{lem:nonexp.refector.projector}` (lines 482--525): `projHatEps`, `projCheckEps`,
  `reflTildeEps`, `projHatEps_mem_Ico`, `projCheckEps_mem_Ico`, `reflTildeEps_mem_Ico`,
  `IsEpsSuperRegularOn.isPointwiseAlmostAlphaFNEWith_metricProjSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansiveWith_metricProjSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansiveWith_metricReflSet`,
  `IsEpsSuperRegularOn.metricProjSet_and_metricReflSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_and_alphaFNE_metricProjSet`,
  `IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_metricReflSet`,
  `IsEpsSuperRegularOn.isSingleValuedOn_metricProjSet_and_metricReflSet`,
  `IsEpsSuperRegularOn.fiber_metricProjSet_and_metricReflSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2502_12285

/-! ### Convexity, prox-regularity, and super-regularity at a distance -/

section ConvexSuperRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma real_inner_sub_le_zero_of_mem_metricProjSet {Ω : Set E} (hΩ : Convex ℝ Ω)
    {z p q : E} (hp : p ∈ NormedSpace.metricProjSet Ω z) (hq : q ∈ Ω) :
    ⟪z - p, q - p⟫_ℝ ≤ 0 := by
  obtain ⟨hpΩ, hdist⟩ := NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hp
  let : Nonempty Ω := ⟨p, hpΩ⟩
  have hmin : ‖z - p‖ = ⨅ w : Ω, ‖z - w‖ := by
    rw [hdist, Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
  exact (norm_eq_iInf_iff_real_inner_le_zero hΩ hpΩ).mp hmin q hq

/-- Every nonempty closed convex subset `Ω` of a complete real inner product space is prox-regular
with single-valued metric projector on `Set.univ`. -/
theorem isProxRegularSet_of_convex [CompleteSpace E] {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) : IsProxRegularSet Ω := by
  rw [isProxRegularSet_iff]
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ Ω, isSingleValuedOn_iff.mpr fun x _ ↦ ?_⟩
  rw [isSingleValuedAt_iff_nonempty_and_subsingleton]
  refine ⟨?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  · obtain ⟨v, hvΩ, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hΩ x
    let : Nonempty Ω := hne.to_subtype
    refine ⟨v, NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mpr ⟨hvΩ, ?_⟩⟩
    rw [hvmin, Metric.infDist_eq_iInf]; simp_rw [dist_eq_norm]
  · have h1 := real_inner_sub_le_zero_of_mem_metricProjSet hΩ hp₁
      (NormedSpace.mem_metricProjSet_iff.mp hp₂).1
    have h2 := real_inner_sub_le_zero_of_mem_metricProjSet hΩ hp₂
      (NormedSpace.mem_metricProjSet_iff.mp hp₁).1
    have hneg : ⟪x - p₁, p₁ - p₂⟫_ℝ = -⟪x - p₁, p₂ - p₁⟫_ℝ := by
      rw [show p₁ - p₂ = -(p₂ - p₁) by abel, inner_neg_right]
    have hsplit : ⟪p₁ - p₂, p₁ - p₂⟫_ℝ = ⟪(x - p₂) - (x - p₁), p₁ - p₂⟫_ℝ := by congr 1; abel
    have hsq : ‖p₁ - p₂‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, hsplit, inner_sub_left, hneg]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Every convex subset `Ω` of a real inner product space is `0`-super-regular at a distance
relative to any `Λ : Set E` at any reference point `x₀ : E` on `Set.univ`. -/
theorem isEpsSuperRegularOn_zero_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) (Λ : Set E)
    (x₀ : E) : IsEpsSuperRegularOn Ω Λ Set.univ x₀ 0 := by
  rw [isEpsSuperRegularOn_iff]
  refine ⟨isOpen_univ, mem_univ x₀, fun y' _ y hy x v _ _ hxP ↦ ?_⟩
  have hyΩ : y ∈ Ω := (NormedSpace.mem_metricProjSet_iff.mp hy).1
  have hxΩ : x ∈ Ω := (NormedSpace.mem_metricProjSet_iff.mp hxP).1
  have h1 : ⟪v, y - x⟫_ℝ ≤ 0 := by
    simpa only [add_sub_cancel_left] using real_inner_sub_le_zero_of_mem_metricProjSet hΩ hxP hyΩ
  have h2 : ⟪y' - y, x - y⟫_ℝ ≤ 0 := real_inner_sub_le_zero_of_mem_metricProjSet hΩ hy hxΩ
  have hsub : ⟪y' - y, y - x⟫_ℝ = -⟪y' - y, x - y⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right]
  rw [inner_sub_left, hsub]
  simp only [zero_mul]
  linarith

/-- Every convex subset `Ω` of a real inner product space is `εU`-super-regular at a distance
relative to `Λ` at `x₀ ∈ U` on any open neighborhood `U` for every `0 ≤ εU`. -/
theorem isEpsSuperRegularOn_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) (Λ : Set E)
    {U : Set E} {x₀ : E} {εU : ℝ} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hε : 0 ≤ εU) :
    IsEpsSuperRegularOn Ω Λ U x₀ εU := by
  simpa only [Set.univ_inter] using
    ((isEpsSuperRegularOn_zero_of_convex hΩ Λ x₀).inter_open hU hx₀).mono_eps hε

/-- Every convex subset `Ω` of a real inner product space is super-regular at a distance relative
to any `Λ : Set E` at any reference point `x₀ : E`. -/
theorem isSuperRegularAt_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) (Λ : Set E) (x₀ : E) :
    IsSuperRegularAt Ω Λ x₀ :=
  isSuperRegularAt_iff.mpr fun _ hε ↦
    isEpsSuperRegularAt_iff.mpr
      ⟨Set.univ, (isEpsSuperRegularOn_zero_of_convex hΩ Λ x₀).mono_eps hε.le⟩

end ConvexSuperRegularity

/-! ### Classical firm nonexpansiveness characterizations -/

section FirmNonexpansiveSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm-squared characterization of set-valued firm nonexpansiveness on `D`:
`IsSetFirmlyNonexpansiveOn D T` holds if and only if
`‖xPlus - yPlus‖ ^ 2 + ‖(xPlus - x) - (yPlus - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2` for all `x, y ∈ D`,
`xPlus ∈ T x`, and `yPlus ∈ T y`. -/
theorem isSetFirmlyNonexpansiveOn_iff_sq {D : Set E} {T : E → Set E} :
    IsSetFirmlyNonexpansiveOn D T ↔
      ∀ x ∈ D, ∀ y ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y,
        ‖xPlus - yPlus‖ ^ 2 + ‖(xPlus - x) - (yPlus - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [isSetFirmlyNonexpansiveOn_iff]
  simp_rw [← isPointwiseAlmostFirmlyNonexpansiveWith_iff,
    isPointwiseAlmostFirmlyNonexpansiveWith_iff_sq, add_zero, one_mul]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h y hy x hx ↦ h x hx y hy⟩

end FirmNonexpansiveSeminormed

section FirmNonexpansiveInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product characterization of set-valued firm nonexpansiveness on `D` in a real inner
product space: `IsSetFirmlyNonexpansiveOn D T` holds if and only if
`‖xPlus - yPlus‖ ^ 2 ≤ ⟪x - y, xPlus - yPlus⟫_ℝ` for all `x, y ∈ D`, `xPlus ∈ T x`, and
`yPlus ∈ T y`. -/
theorem isSetFirmlyNonexpansiveOn_iff_inner {D : Set E} {T : E → Set E} :
    IsSetFirmlyNonexpansiveOn D T ↔
      ∀ x ∈ D, ∀ y ∈ D, ∀ xPlus ∈ T x, ∀ yPlus ∈ T y,
        ‖xPlus - yPlus‖ ^ 2 ≤ ⟪x - y, xPlus - yPlus⟫_ℝ := by
  rw [isSetFirmlyNonexpansiveOn_iff_sq]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    forall₂_congr fun xPlus _ ↦ forall₂_congr fun yPlus _ ↦ ?_
  have hdiff : (xPlus - x) - (yPlus - y) = (xPlus - yPlus) - (x - y) := by abel
  have hexp : ‖(xPlus - yPlus) - (x - y)‖ ^ 2 =
      ‖xPlus - yPlus‖ ^ 2 - 2 * ⟪x - y, xPlus - yPlus⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hdiff, hexp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end FirmNonexpansiveInner

/-! ### Relaxed rescaled characterization of pointwise `aα`-fne operators -/

section RelaxedRescaledModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Relaxed rescaled operator $((1 - 1 / \alpha) \mathrm{Id} + (1 / \alpha) T)(x) =
\{(1 - 1 / \alpha) x + (1 / \alpha) w \mid w \in T(x)\}$. -/
def relaxedRescaledOp (α : ℝ) (T : E → Set E) (x : E) : Set E :=
  {z : E | ∃ w ∈ T x, z = (1 - 1 / α) • x + (1 / α) • w}

theorem relaxedRescaledOp_def (α : ℝ) (T : E → Set E) (x : E) :
    relaxedRescaledOp α T x = {z : E | ∃ w ∈ T x, z = (1 - 1 / α) • x + (1 / α) • w} := rfl

@[simp, grind =]
theorem mem_relaxedRescaledOp_iff {α : ℝ} {T : E → Set E} {x z : E} :
    z ∈ relaxedRescaledOp α T x ↔ ∃ w ∈ T x, z = (1 - 1 / α) • x + (1 / α) • w := Iff.rfl

/-- At `α = 1 / 2`, `relaxedRescaledOp (1 / 2) T x` is the reflected fiber `(2 T - Id)(x)`. -/
theorem relaxedRescaledOp_one_half (T : E → Set E) (x : E) :
    relaxedRescaledOp (1 / 2) T x = {z : E | ∃ w ∈ T x, z = (2 : ℝ) • w - x} := by
  ext z; simp only [mem_relaxedRescaledOp_iff, Set.mem_ofPred_eq]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [show (1 : ℝ) - 1 / (1 / 2) = -1 by norm_num, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
    neg_one_smul, neg_add_eq_sub]

end RelaxedRescaledModule

section RelaxedRescaledSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- At `α = 1 / 2`, the relaxed rescaled metric projector coincides with `metricReflSet`. -/
theorem relaxedRescaledOp_one_half_metricProjSet (C : Set E) (x : E) :
    relaxedRescaledOp (1 / 2) (NormedSpace.metricProjSet C) x = metricReflSet C x := by
  rw [relaxedRescaledOp_one_half]; ext z; simp only [Set.mem_ofPred_eq, mem_metricReflSet_iff]

end RelaxedRescaledSeminormed

section AlmostAlphaFNESeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Every operator that is pointwise almost `α`-firmly nonexpansive on `U` at `y` with `α ∈ (0, 1)`
and `-1 ≤ ε` is pointwise almost nonexpansive on `U` at `y` with violation `ε`. -/
theorem IsPointwiseAlmostAlphaFNEWith.to_almostNonexpansive {U : Set E} {y : E} {α ε : ℝ}
    {T : E → Set E} (h : IsPointwiseAlmostAlphaFNEWith U y α ε T) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hε : -1 ≤ ε) : IsPointwiseAlmostNonexpansiveWith U y ε T :=
  h.isPointwiseAlmostNonexpansiveWith hα.1 hα.2.le hε

/-- Existential form: every pointwise almost `α`-firmly nonexpansive operator on `U` at `y` is
pointwise almost nonexpansive on `U` at `y`. -/
theorem IsPointwiseAlmostAlphaFNE.to_almostNonexpansive {U : Set E} {y : E} {T : E → Set E}
    (h : IsPointwiseAlmostAlphaFNE U y T) : IsPointwiseAlmostNonexpansive U y T := by
  obtain ⟨α, hα, ε, hε, hT⟩ := isPointwiseAlmostAlphaFNE_iff.mp h
  exact isPointwiseAlmostNonexpansive_iff.mpr
    ⟨ε, hε, hT.to_almostNonexpansive hα (by linarith [hε.1])⟩

end AlmostAlphaFNESeminormed

section AlmostAlphaFNEInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_affine_comb_sq (s : ℝ) (a b : E) :
    ‖(1 - s) • a + s • b‖ ^ 2 =
      (1 - s) * ‖a‖ ^ 2 + s * ‖b‖ ^ 2 - s * (1 - s) * ‖b - a‖ ^ 2 := by
  have hcomb : (1 - s) • a + s • b = a + s • (b - a) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hexp : ‖a + s • (b - a)‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * (s * ⟪a, b - a⟫_ℝ) + s ^ 2 * ‖b - a‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hb : ‖b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b - a⟫_ℝ + ‖b - a‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel a b]
    exact norm_add_sq_real a (b - a)
  have hinner : 2 * ⟪a, b - a⟫_ℝ = ‖b‖ ^ 2 - ‖a‖ ^ 2 - ‖b - a‖ ^ 2 := by linarith
  rw [hcomb, hexp, show 2 * (s * ⟪a, b - a⟫_ℝ) = s * (2 * ⟪a, b - a⟫_ℝ) by ring, hinner]; ring

/-- Characterization of pointwise almost `α`-firmly nonexpansive operators via `relaxedRescaledOp`:
for `α ∈ (0, 1)` and `-α ≤ ε`, `T` is pointwise almost `α`-firmly nonexpansive on `U` at `y` with
violation `ε` if and only if `(1 - 1 / α) Id + (1 / α) T` is pointwise almost nonexpansive on `U`
at `y` with violation `ε / α`. -/
theorem isPointwiseAlmostAlphaFNEWith_iff_relaxedRescaledOp {U : Set E} {y : E} {α ε : ℝ}
    {T : E → Set E} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : -α ≤ ε) :
    IsPointwiseAlmostAlphaFNEWith U y α ε T ↔
      IsPointwiseAlmostNonexpansiveWith U y (ε / α) (relaxedRescaledOp α T) := by
  rw [isPointwiseAlmostAlphaFNEWith_iff, isPointwiseAlmostNonexpansiveWith_iff]
  have hα_pos : 0 < α := hα.1
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have h1εα : 0 ≤ 1 + ε / α := by linarith [(le_div_iff₀ hα_pos).mpr (by linarith : -1 * α ≤ ε)]
  have hkey (x xPlus yPlus : E) :
      ‖((1 - 1 / α) • x + (1 / α) • xPlus) - ((1 - 1 / α) • y + (1 / α) • yPlus)‖ ^ 2 =
        (1 - 1 / α) * ‖x - y‖ ^ 2 + (1 / α) * ‖xPlus - yPlus‖ ^ 2 +
          ((1 - α) / α ^ 2) * ‖(xPlus - x) - (yPlus - y)‖ ^ 2 := by
    have hsub1 : ((1 - 1 / α) • x + (1 / α) • xPlus) - ((1 - 1 / α) • y + (1 / α) • yPlus) =
        (1 - 1 / α) • (x - y) + (1 / α) • (xPlus - yPlus) := by simp only [smul_sub]; abel
    rw [hsub1, norm_affine_comb_sq, show (xPlus - yPlus) - (x - y) = (xPlus - x) - (yPlus - y) by
      abel, sub_eq_add_neg, ← neg_mul, show -(1 / α * (1 - 1 / α)) = (1 - α) / α ^ 2 by
      field_simp; ring]
  constructor
  · intro h x hx zPlus hzP wPlus hwP
    obtain ⟨xPlus, hxP, rfl⟩ := mem_relaxedRescaledOp_iff.mp hzP
    obtain ⟨yPlus, hyP, rfl⟩ := mem_relaxedRescaledOp_iff.mp hwP
    have hmul := mul_le_mul_of_nonneg_left (h x hx xPlus hxP yPlus hyP) (one_div_nonneg.mpr hα.1.le)
    have hsq : ‖((1 - 1 / α) • x + (1 / α) • xPlus) -
          ((1 - 1 / α) • y + (1 / α) • yPlus)‖ ^ 2 ≤ (√(1 + ε / α) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1εα, hkey]
      have h1 : 1 / α * ((1 + ε) * ‖x - y‖ ^ 2 - (1 - α) / α * ‖(xPlus - x) - (yPlus - y)‖ ^ 2) =
          ((1 + ε) / α) * ‖x - y‖ ^ 2 - (1 - α) / α ^ 2 * ‖(xPlus - x) - (yPlus - y)‖ ^ 2 := by
        field_simp
      have h2 : (1 - 1 / α) * ‖x - y‖ ^ 2 + ((1 + ε) / α) * ‖x - y‖ ^ 2 =
          (1 + ε / α) * ‖x - y‖ ^ 2 := by field_simp; ring
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by simpa only [sq] using hsq)
  · intro h x hx xPlus hxP yPlus hyP
    have hzP : (1 - 1 / α) • x + (1 / α) • xPlus ∈ relaxedRescaledOp α T x :=
      mem_relaxedRescaledOp_iff.mpr ⟨xPlus, hxP, rfl⟩
    have hwP : (1 - 1 / α) • y + (1 / α) • yPlus ∈ relaxedRescaledOp α T y :=
      mem_relaxedRescaledOp_iff.mpr ⟨yPlus, hyP, rfl⟩
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h x hx _ hzP _ hwP) 2
    rw [mul_pow, Real.sq_sqrt h1εα, hkey] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hα_pos.le
    have h1 : α * ((1 - 1 / α) * ‖x - y‖ ^ 2 + 1 / α * ‖xPlus - yPlus‖ ^ 2 +
        (1 - α) / α ^ 2 * ‖(xPlus - x) - (yPlus - y)‖ ^ 2) =
        (α - 1) * ‖x - y‖ ^ 2 + ‖xPlus - yPlus‖ ^ 2 +
          (1 - α) / α * ‖(xPlus - x) - (yPlus - y)‖ ^ 2 := by field_simp
    have h2 : α * ((1 + ε / α) * ‖x - y‖ ^ 2) = (α + ε) * ‖x - y‖ ^ 2 := by field_simp
    linarith

end AlmostAlphaFNEInner

/-! ### Chain rule for compositions of pointwise `aα`-fne operators -/

private lemma one_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma sum_fin_castSucc_sub_succ {G : Type*} [AddCommGroup G] :
    ∀ (m : ℕ) (f : Fin (m + 1) → G),
      (∑ j : Fin m, (f j.castSucc - f j.succ)) = f 0 - f (Fin.last m)
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_succ]
    have ih := sum_fin_castSucc_sub_succ m (fun k : Fin (m + 1) ↦ f k.succ)
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_last] at ih ⊢
    have heq : (∑ i : Fin m, (f i.succ.castSucc - f i.succ.succ)) =
        ∑ j : Fin m, (f j.castSucc.succ - f j.succ.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [heq, ih]; abel

private lemma trajectory_mem_sets {X : Type*} {m : ℕ} (hm : 0 < m) {T : Fin m → X → Set X}
    {U S : Fin m → Set X} {x y : X} {z w : Fin (m + 1) → X}
    (hx : x ∈ U ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    (hy : y ∈ S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    (hz_last : z (Fin.last m) = x) (hw_last : w (Fin.last m) = y)
    (hz_step : ∀ j : Fin m, z j.castSucc ∈ T j (z j.succ))
    (hw_step : ∀ j : Fin m, w j.castSucc ∈ T j (w j.succ))
    (hmap : ∀ j : Fin m, (h : j.val + 1 < m) →
      SetValuedMap.image (T ⟨j.val + 1, h⟩) (U ⟨j.val + 1, h⟩) ⊆ U j ∧
        SetValuedMap.image (T ⟨j.val + 1, h⟩) (S ⟨j.val + 1, h⟩) ⊆ S j) :
    ∀ j : Fin m, z j.succ ∈ U j ∧ w j.succ ∈ S j := by
  suffices h : ∀ d : ℕ, ∀ j : Fin m, m - 1 - j.val = d → z j.succ ∈ U j ∧ w j.succ ∈ S j from
    fun j ↦ h (m - 1 - j.val) j rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hj_val : j.val = m - 1 := by have := j.isLt; omega
    have hj_eq : j = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext hj_val
    have hsucc : j.succ = Fin.last m := Fin.ext (by simp [hj_val]; omega)
    rw [hsucc, hz_last, hw_last, hj_eq]; exact ⟨hx, hy⟩
  | succ d ih =>
    intro j hj
    have hlt : j.val + 1 < m := by omega
    let j' : Fin m := ⟨j.val + 1, hlt⟩
    obtain ⟨hz', hw'⟩ := ih j' (by dsimp [j']; omega)
    have hcs : j'.castSucc = j.succ := Fin.ext rfl
    exact ⟨(hmap j hlt).1 (SetValuedMap.mem_image_iff.mpr ⟨z j'.succ, hz', hcs ▸ hz_step j'⟩),
      (hmap j hlt).2 (SetValuedMap.mem_image_iff.mpr ⟨w j'.succ, hw', hcs ▸ hw_step j'⟩)⟩

section ChainComposition

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Binary composition of pointwise almost `α`-firmly nonexpansive operators with the sharp
harmonic averaging constant `(α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)` and violation
`(1 + ε₁) * (1 + ε₂) - 1`. -/
theorem IsPointwiseAlmostAlphaFNEWith.setComp {U₁ U₂ S₁ S₂ : Set E} {α₁ α₂ ε₁ ε₂ : ℝ}
    {T₁ T₂ : E → Set E} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hT₁ : ∀ y₁ ∈ S₁, IsPointwiseAlmostAlphaFNEWith U₁ y₁ α₁ ε₁ T₁)
    (hT₂ : ∀ y₂ ∈ S₂, IsPointwiseAlmostAlphaFNEWith U₂ y₂ α₂ ε₂ T₂)
    (hU : SetValuedMap.image T₂ U₂ ⊆ U₁) (hS : SetValuedMap.image T₂ S₂ ⊆ S₁) :
    ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 ≤ (1 + ε₁) * (1 + ε₂) - 1) ∧
      ∀ y ∈ S₂, IsPointwiseAlmostAlphaFNEWith U₂ y
        ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) ((1 + ε₁) * (1 + ε₂) - 1) (setComp T₁ T₂) := by
  have hnum_pos : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by
    have hsplit : α₁ + α₂ - 2 * α₁ * α₂ = α₁ * (1 - α₂) + α₂ * (1 - α₁) := by ring
    rw [hsplit]
    have hp1 : 0 < α₁ * (1 - α₂) := mul_pos hα₁.1 (sub_pos.mpr hα₂.2)
    have hp2 : 0 < α₂ * (1 - α₁) := mul_pos hα₂.1 (sub_pos.mpr hα₁.2)
    linarith
  have hden_gt : α₁ + α₂ - 2 * α₁ * α₂ < 1 - α₁ * α₂ := by
    have hdiff : (1 - α₁ * α₂) - (α₁ + α₂ - 2 * α₁ * α₂) = (1 - α₁) * (1 - α₂) := by ring
    have hp : 0 < (1 - α₁) * (1 - α₂) := mul_pos (sub_pos.mpr hα₁.2) (sub_pos.mpr hα₂.2)
    linarith
  have hden_pos : 0 < 1 - α₁ * α₂ := hnum_pos.trans hden_gt
  refine ⟨⟨⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩, by nlinarith⟩,
    fun y hy ↦ isPointwiseAlmostAlphaFNEWith_iff.mpr fun x hx xPlus hxP yPlus hyP ↦ ?_⟩
  obtain ⟨z₁, hz₁, hxPlus⟩ := mem_setComp_iff.mp hxP
  obtain ⟨w₁, hw₁, hyPlus⟩ := mem_setComp_iff.mp hyP
  have hz₁U : z₁ ∈ U₁ := hU (SetValuedMap.mem_image_iff.mpr ⟨x, hx, hz₁⟩)
  have hw₁S : w₁ ∈ S₁ := hS (SetValuedMap.mem_image_iff.mpr ⟨y, hy, hw₁⟩)
  have hstep2 := isPointwiseAlmostAlphaFNEWith_iff.mp (hT₂ y hy) x hx z₁ hz₁ w₁ hw₁
  have hstep1 :=
    isPointwiseAlmostAlphaFNEWith_iff.mp (hT₁ w₁ hw₁S) z₁ hz₁U xPlus hxPlus yPlus hyPlus
  set τ₁ : ℝ := (1 - α₁) / α₁
  set τ₂ : ℝ := (1 - α₂) / α₂
  set u₁ : E := (xPlus - z₁) - (yPlus - w₁)
  set u₂ : E := (z₁ - x) - (w₁ - y)
  have hτ₁ : 0 < τ₁ := div_pos (sub_pos.mpr hα₁.2) hα₁.1
  have hτ₂ : 0 < τ₂ := div_pos (sub_pos.mpr hα₂.2) hα₂.1
  have hτ_sum : 0 < τ₁ + τ₂ := add_pos hτ₁ hτ₂
  have hu_add : u₁ + u₂ = (xPlus - x) - (yPlus - y) := by dsimp [u₁, u₂]; abel
  have hnorm_le : ‖(xPlus - x) - (yPlus - y)‖ ^ 2 ≤ (‖u₁‖ + ‖u₂‖) ^ 2 := by
    rw [← hu_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u₁ u₂) 2
  have hcs : τ₁ * τ₂ / (τ₁ + τ₂) * (‖u₁‖ + ‖u₂‖) ^ 2 ≤ τ₁ * ‖u₁‖ ^ 2 + τ₂ * ‖u₂‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hτ_sum]
    have hsq : 0 ≤ (τ₁ * ‖u₁‖ - τ₂ * ‖u₂‖) ^ 2 := sq_nonneg _
    linarith [show (τ₁ * ‖u₁‖ ^ 2 + τ₂ * ‖u₂‖ ^ 2) * (τ₁ + τ₂) -
        τ₁ * τ₂ * (‖u₁‖ + ‖u₂‖) ^ 2 = (τ₁ * ‖u₁‖ - τ₂ * ‖u₂‖) ^ 2 by ring]
  have hcoef : (1 - (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) /
      ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) = τ₁ * τ₂ / (τ₁ + τ₂) := by
    have hα₁_ne : α₁ ≠ 0 := hα₁.1.ne'
    have hα₂_ne : α₂ ≠ 0 := hα₂.1.ne'
    have hnum_ne : α₁ + α₂ - 2 * α₁ * α₂ ≠ 0 := hnum_pos.ne'
    have hden_ne : 1 - α₁ * α₂ ≠ 0 := hden_pos.ne'
    have hts_ne : τ₁ + τ₂ ≠ 0 := hτ_sum.ne'
    dsimp [τ₁, τ₂]; field_simp; ring
  have hmul2 := mul_le_mul_of_nonneg_left hstep2 (by linarith : (0 : ℝ) ≤ 1 + ε₁)
  have hε_drop : τ₂ * ‖u₂‖ ^ 2 ≤ (1 + ε₁) * (τ₂ * ‖u₂‖ ^ 2) :=
    le_mul_of_one_le_left (mul_nonneg hτ₂.le (sq_nonneg ‖u₂‖)) (by linarith)
  have hnorm_mul := mul_le_mul_of_nonneg_left hnorm_le
    (div_nonneg (mul_nonneg hτ₁.le hτ₂.le) hτ_sum.le)
  have hexp2 : (1 + ε₁) * ((1 + ε₂) * ‖x - y‖ ^ 2 - τ₂ * ‖u₂‖ ^ 2) =
      ((1 + ε₁) * (1 + ε₂)) * ‖x - y‖ ^ 2 - (1 + ε₁) * (τ₂ * ‖u₂‖ ^ 2) := by ring
  rw [hcoef]; linarith

/-- Binary composition of pointwise almost `α`-firmly nonexpansive operators with the `max`-based
averaging constant `2 / (1 + 1 / max α₁ α₂)`. -/
theorem IsPointwiseAlmostAlphaFNEWith.setComp_max {U₁ U₂ S₁ S₂ : Set E} {α₁ α₂ ε₁ ε₂ : ℝ}
    {T₁ T₂ : E → Set E} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hT₁ : ∀ y₁ ∈ S₁, IsPointwiseAlmostAlphaFNEWith U₁ y₁ α₁ ε₁ T₁)
    (hT₂ : ∀ y₂ ∈ S₂, IsPointwiseAlmostAlphaFNEWith U₂ y₂ α₂ ε₂ T₂)
    (hU : SetValuedMap.image T₂ U₂ ⊆ U₁) (hS : SetValuedMap.image T₂ S₂ ⊆ S₁) :
    (2 / (1 + 1 / max α₁ α₂) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ (1 + ε₁) * (1 + ε₂) - 1) ∧
      ∀ y ∈ S₂, IsPointwiseAlmostAlphaFNEWith U₂ y
        (2 / (1 + 1 / max α₁ α₂)) ((1 + ε₁) * (1 + ε₂) - 1)
        (Papers.arxiv_2502_12285.setComp T₁ T₂) := by
  obtain ⟨⟨hα_mem, hε_mem⟩, hcomp⟩ :=
    IsPointwiseAlmostAlphaFNEWith.setComp hα₁ hα₂ hε₁ hε₂ hT₁ hT₂ hU hS
  set μ : ℝ := max α₁ α₂
  have hμ_pos : 0 < μ := hα₁.1.trans_le (le_max_left α₁ α₂)
  have h1μ : 1 < 1 / μ := one_lt_one_div hμ_pos (max_lt hα₁.2 hα₂.2)
  have hden_pos : 0 < 1 + 1 / μ := by linarith
  have hα_le : (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂) ≤ 2 / (1 + 1 / μ) := by
    have hden1 : 0 < 1 - α₁ * α₂ := by nlinarith [hα₁.1, hα₂.1, hα₁.2, hα₂.2]
    rw [div_le_div_iff₀ hden1 hden_pos, show 1 + 1 / μ = (μ + 1) / μ by field_simp,
      ← mul_div_assoc, div_le_iff₀ hμ_pos]
    linarith [mul_nonneg (sub_nonneg.mpr (le_max_left α₁ α₂)) (sub_nonneg.mpr hα₂.2.le),
      mul_nonneg (sub_nonneg.mpr (le_max_right α₁ α₂)) (sub_nonneg.mpr hα₁.2.le),
      show 2 * (1 - α₁ * α₂) * μ - (α₁ + α₂ - 2 * α₁ * α₂) * (μ + 1) =
        (μ - α₁) * (1 - α₂) + (μ - α₂) * (1 - α₁) by ring]
  refine ⟨⟨⟨by positivity, (div_lt_one hden_pos).mpr (by linarith)⟩, hε_mem⟩,
    fun y hy ↦ (hcomp y hy).mono_alpha hα_mem.1 hα_le⟩

/-- Chain rule for finite compositions `T_0 ∘ T_1 ∘ ⋯ ∘ T_{m-1}` of pointwise almost `α`-firmly
nonexpansive operators: under forward domain and reference-set inclusions, `chainComp m T` is
pointwise almost `α_T`-firmly nonexpansive on `U (m - 1)` at all `y ∈ S (m - 1)` with
`α_T = m / (m - 1 + 1 / max_j α_j)` and `ε_T = (∏_j (1 + ε_j)) - 1`. -/
theorem chainComp_isPointwiseAlmostAlphaFNEWith {m : ℕ} (hm : 0 < m)
    {T : Fin m → E → Set E} {U S : Fin m → Set E} {α ε : Fin m → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo (0 : ℝ) 1) (hε : ∀ j, 0 ≤ ε j)
    (hT : ∀ j, ∀ y ∈ S j, IsPointwiseAlmostAlphaFNEWith (U j) y (α j) (ε j) (T j))
    (hmap : ∀ j : Fin m, (h : j.val + 1 < m) →
      SetValuedMap.image (T ⟨j.val + 1, h⟩) (U ⟨j.val + 1, h⟩) ⊆ U j ∧
        SetValuedMap.image (T ⟨j.val + 1, h⟩) (S ⟨j.val + 1, h⟩) ⊆ S j) :
    ((m : ℝ) / ((m : ℝ) - 1 + 1 / Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ α) ∈
        Set.Ioo (0 : ℝ) 1 ∧
      0 ≤ (∏ j : Fin m, (1 + ε j)) - 1) ∧
      ∀ y ∈ S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩,
        IsPointwiseAlmostAlphaFNEWith (U ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) y
          ((m : ℝ) / ((m : ℝ) - 1 + 1 / Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ α))
          ((∏ j : Fin m, (1 + ε j)) - 1) (chainComp m T) := by
  set α_max : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ α
  have hα_max_pos : 0 < α_max :=
    (hα ⟨0, hm⟩).1.trans_le (Finset.le_sup' α (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  have hα_max_lt : α_max < 1 :=
    (Finset.sup'_lt_iff ⟨⟨0, hm⟩, Finset.mem_univ _⟩).mpr fun j _ ↦ (hα j).2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h1_div_gt : 1 < 1 / α_max := one_lt_one_div hα_max_pos hα_max_lt
  set den : ℝ := (m : ℝ) - 1 + 1 / α_max
  have hden_gt : (m : ℝ) < den := by dsimp [den]; linarith
  have hden_pos : 0 < den := hm_pos.trans hden_gt
  have hprod_ge : 1 ≤ ∏ j : Fin m, (1 + ε j) := one_le_prod_one_add Finset.univ fun j _ ↦ hε j
  refine ⟨⟨⟨div_pos hm_pos hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩, by linarith⟩,
    fun y hy ↦ isPointwiseAlmostAlphaFNEWith_iff.mpr fun x hx xPlus hxP yPlus hyP ↦ ?_⟩
  obtain ⟨z, hz_last, hz0, hz_step⟩ := mem_chainComp_iff.mp hxP
  obtain ⟨w, hw_last, hw0, hw_step⟩ := mem_chainComp_iff.mp hyP
  have hmem := trajectory_mem_sets hm hx hy hz_last hw_last hz_step hw_step hmap
  let P : Fin (m + 1) → ℝ := fun k ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k.val),
    (1 + ε i)
  have hP0 : P 0 = 1 := Finset.prod_eq_one fun i hi ↦ by simp at hi
  have hPlast : P (Fin.last m) = ∏ i : Fin m, (1 + ε i) := by dsimp [P]; congr 1; ext i; simp
  have hP_ge_one : ∀ k : Fin (m + 1), 1 ≤ P k := fun k ↦ one_le_prod_one_add _ fun i _ ↦ hε i
  have hP_succ : ∀ j : Fin m, P j.succ = P j.castSucc * (1 + ε j) := fun j ↦ by
    have hset : Finset.univ.filter (fun i : Fin m ↦ i.val < j.val + 1) =
        insert j (Finset.univ.filter (fun i : Fin m ↦ i.val < j.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hj_not : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val) := by simp
    change (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val + 1), (1 + ε i)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val), (1 + ε i)) * (1 + ε j)
    rw [hset, Finset.prod_insert hj_not, mul_comm]
  let a : Fin (m + 1) → E := fun k ↦ z k - w k
  let u : Fin m → E := fun j ↦ (z j.castSucc - z j.succ) - (w j.castSucc - w j.succ)
  let τ : Fin m → ℝ := fun j ↦ (1 - α j) / α j
  have hstep_weighted : ∀ j : Fin m,
      (P j.castSucc * ‖a j.castSucc‖ ^ 2 - P j.succ * ‖a j.succ‖ ^ 2) +
        P j.castSucc * τ j * ‖u j‖ ^ 2 ≤ 0 := fun j ↦ by
    obtain ⟨hzj, hwj⟩ := hmem j
    have hj := isPointwiseAlmostAlphaFNEWith_iff.mp (hT j (w j.succ) hwj)
      (z j.succ) hzj (z j.castSucc) (hz_step j) (w j.castSucc) (hw_step j)
    have hPj : 0 ≤ P j.castSucc := zero_le_one.trans (hP_ge_one j.castSucc)
    have hmul := mul_le_mul_of_nonneg_left hj hPj
    rw [hP_succ j]
    dsimp [a, u, τ]
    linarith
  have hsum_le : (∑ j : Fin m, ((P j.castSucc * ‖a j.castSucc‖ ^ 2 - P j.succ * ‖a j.succ‖ ^ 2) +
      P j.castSucc * τ j * ‖u j‖ ^ 2)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ hstep_weighted j
  rw [Finset.sum_add_distrib,
    sum_fin_castSucc_sub_succ m (fun k ↦ P k * ‖a k‖ ^ 2), hP0, hPlast] at hsum_le
  have ha0 : a 0 = xPlus - yPlus := by dsimp [a]; rw [hz0, hw0]
  have halast : a (Fin.last m) = x - y := by dsimp [a]; rw [hz_last, hw_last]
  rw [ha0, halast, one_mul] at hsum_le
  set τ_min : ℝ := (1 - α_max) / α_max
  have hτ_min_pos : 0 < τ_min := div_pos (sub_pos.mpr hα_max_lt) hα_max_pos
  have hτ_bound : ∀ j : Fin m, τ_min * ‖u j‖ ^ 2 ≤ P j.castSucc * τ j * ‖u j‖ ^ 2 := fun j ↦ by
    have hαj_le : α j ≤ α_max := Finset.le_sup' α (Finset.mem_univ j)
    have hτ_le : τ_min ≤ τ j :=
      (div_le_div_iff₀ hα_max_pos (hα j).1).mpr (by linarith)
    have hτj_nonneg : 0 ≤ τ j := hτ_min_pos.le.trans hτ_le
    have hPτ : τ_min ≤ P j.castSucc * τ j :=
      hτ_le.trans (le_mul_of_one_le_left hτj_nonneg (hP_ge_one j.castSucc))
    exact mul_le_mul_of_nonneg_right hPτ (sq_nonneg ‖u j‖)
  have hsum_τ : τ_min * (∑ j : Fin m, ‖u j‖ ^ 2) ≤
      ∑ j : Fin m, P j.castSucc * τ j * ‖u j‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hτ_bound j
  have hu_tel : (∑ j : Fin m, u j) = (xPlus - x) - (yPlus - y) := by
    have heq : ∀ j : Fin m, u j = a j.castSucc - a j.succ := fun j ↦ by dsimp [u, a]; abel
    simp_rw [heq]; rw [sum_fin_castSucc_sub_succ m a, ha0, halast]; abel
  have hcs_norm : ‖(xPlus - x) - (yPlus - y)‖ ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2 := by
    have htri : ‖(xPlus - x) - (yPlus - y)‖ ^ 2 ≤ (∑ j : Fin m, ‖u j‖) ^ 2 := by
      rw [← hu_tel]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ u) 2
    have hcs : (∑ j : Fin m, ‖u j‖ * (1 : ℝ)) ^ 2 ≤
        (∑ j : Fin m, ‖u j‖ ^ 2) * (∑ _ : Fin m, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u j‖) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    linarith
  have hcoef : (1 - (m : ℝ) / den) / ((m : ℝ) / den) = τ_min / (m : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hden_ne : den ≠ 0 := hden_pos.ne'
    have hα_max_ne : α_max ≠ 0 := hα_max_pos.ne'
    dsimp [den, τ_min]; field_simp; ring
  have hdiv_le : τ_min / (m : ℝ) * ‖(xPlus - x) - (yPlus - y)‖ ^ 2 ≤
      τ_min * ∑ j : Fin m, ‖u j‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
    linarith [mul_le_mul_of_nonneg_left hcs_norm hτ_min_pos.le]
  rw [hcoef]; linarith

/-- Specialization of `chainComp_isPointwiseAlmostAlphaFNEWith` when every factor has averaging
parameter `1 / 2`: the `m`-fold composite has averaging constant `m / (m + 1)`. -/
theorem chainComp_isPointwiseAlmostAlphaFNEWith_one_half {m : ℕ} (hm : 0 < m)
    {T : Fin m → E → Set E} {U S : Fin m → Set E} {ε : Fin m → ℝ}
    (hε : ∀ j, 0 ≤ ε j)
    (hT : ∀ j, ∀ y ∈ S j, IsPointwiseAlmostAlphaFNEWith (U j) y (1 / 2) (ε j) (T j))
    (hmap : ∀ j : Fin m, (h : j.val + 1 < m) →
      SetValuedMap.image (T ⟨j.val + 1, h⟩) (U ⟨j.val + 1, h⟩) ⊆ U j ∧
        SetValuedMap.image (T ⟨j.val + 1, h⟩) (S ⟨j.val + 1, h⟩) ⊆ S j) :
    ((m : ℝ) / ((m : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 ≤ (∏ j : Fin m, (1 + ε j)) - 1) ∧
      ∀ y ∈ S ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩,
        IsPointwiseAlmostAlphaFNEWith (U ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) y
          ((m : ℝ) / ((m : ℝ) + 1)) ((∏ j : Fin m, (1 + ε j)) - 1) (chainComp m T) := by
  have hα : ∀ _ : Fin m, (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by constructor <;> norm_num
  have hmain := chainComp_isPointwiseAlmostAlphaFNEWith hm hα hε hT hmap
  have hsup : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun _ : Fin m ↦ (1 / 2 : ℝ)) =
      1 / 2 := Finset.sup'_const _ _
  have hval : (m : ℝ) / ((m : ℝ) - 1 + 1 / (1 / 2 : ℝ)) = (m : ℝ) / ((m : ℝ) + 1) := by
    congr 1; ring
  simpa only [hsup, hval] using hmain

end ChainComposition

/-! ### Projectors and reflectors of `ε`-super-regular sets -/

section SuperRegularProjectorBounds

/-- Violation parameter $\hat{\varepsilon}(\varepsilon) = 4 \varepsilon / (1 - \varepsilon)^2$
for almost nonexpansiveness of the metric projector of an `ε`-super-regular set. -/
noncomputable def projHatEps (ε : ℝ) : ℝ := 4 * ε / (1 - ε) ^ 2
theorem projHatEps_def (ε : ℝ) : projHatEps ε = 4 * ε / (1 - ε) ^ 2 := rfl
@[simp, grind =] theorem projHatEps_apply (ε : ℝ) : projHatEps ε = 4 * ε / (1 - ε) ^ 2 := rfl
theorem projHatEps_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ projHatEps ε := by
  rw [projHatEps_apply]; positivity

/-- Violation parameter $\check{\varepsilon}(\varepsilon) =
4 \varepsilon (1 + \varepsilon) / (1 - \varepsilon)^2$ for almost firm nonexpansiveness of the
metric projector of an `ε`-super-regular set. -/
noncomputable def projCheckEps (ε : ℝ) : ℝ := 4 * ε * (1 + ε) / (1 - ε) ^ 2
theorem projCheckEps_def (ε : ℝ) : projCheckEps ε = 4 * ε * (1 + ε) / (1 - ε) ^ 2 := rfl

@[simp, grind =]
theorem projCheckEps_apply (ε : ℝ) : projCheckEps ε = 4 * ε * (1 + ε) / (1 - ε) ^ 2 := rfl

theorem projCheckEps_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ projCheckEps ε := by
  rw [projCheckEps_apply]; positivity

theorem projHatEps_le_projCheckEps {ε : ℝ} (hε : 0 ≤ ε) : projHatEps ε ≤ projCheckEps ε := by
  rw [projHatEps_apply, projCheckEps_apply]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- Violation parameter $\tilde{\varepsilon}(\varepsilon) =
8 \varepsilon (1 + \varepsilon) / (1 - \varepsilon)^2$ for almost nonexpansiveness of the metric
reflector of an `ε`-super-regular set. -/
noncomputable def reflTildeEps (ε : ℝ) : ℝ := 8 * ε * (1 + ε) / (1 - ε) ^ 2

theorem reflTildeEps_def (ε : ℝ) : reflTildeEps ε = 8 * ε * (1 + ε) / (1 - ε) ^ 2 := rfl

@[simp, grind =]
theorem reflTildeEps_apply (ε : ℝ) : reflTildeEps ε = 8 * ε * (1 + ε) / (1 - ε) ^ 2 := rfl

theorem reflTildeEps_eq_div_one_half (ε : ℝ) : reflTildeEps ε = projCheckEps ε / (1 / 2) := by
  rw [reflTildeEps_apply, projCheckEps_apply]; ring

theorem reflTildeEps_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ reflTildeEps ε := by
  rw [reflTildeEps_apply]; positivity

private lemma two_mul_sqrt3_div_three_sub_one_lt_one : 2 * √3 / 3 - 1 < 1 := by
  have hsq : (√3) ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : √3 < 3 := by nlinarith [Real.sqrt_nonneg 3]
  linarith

private lemma four_mul_sqrt2_div_seven_sub_lt_one : 4 * √2 / 7 - 5 / 7 < 1 := by
  have hsq : (√2) ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- For `ε ∈ [0, 2 * √3 / 3 - 1)`, `projCheckEps ε ∈ [0, 1)`. -/
theorem projCheckEps_mem_Ico {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (2 * √3 / 3 - 1)) :
    projCheckEps ε ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨projCheckEps_nonneg hε.1, ?_⟩
  have hden_pos : 0 < (1 - ε) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (hε.2.trans two_mul_sqrt3_div_three_sub_one_lt_one))
  rw [projCheckEps_apply, div_lt_one hden_pos]
  have hsq_lt : (ε + 1) ^ 2 < (2 * √3 / 3) ^ 2 :=
    pow_lt_pow_left₀ (by linarith [hε.2]) (by linarith [hε.1]) (by decide)
  have hrhs : (2 * √3 / 3) ^ 2 = 4 / 3 := by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  linarith [show (1 - ε) ^ 2 - 4 * ε * (1 + ε) = 4 - 3 * (ε + 1) ^ 2 by ring]

/-- For `ε ∈ [0, 2 * √3 / 3 - 1)`, `projHatEps ε ∈ [0, 1)`. -/
theorem projHatEps_mem_Ico {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (2 * √3 / 3 - 1)) :
    projHatEps ε ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨projHatEps_nonneg hε.1, (projHatEps_le_projCheckEps hε.1).trans_lt (projCheckEps_mem_Ico hε).2⟩

/-- For `ε ∈ [0, 4 * √2 / 7 - 5 / 7)`, `reflTildeEps ε ∈ [0, 1)`. -/
theorem reflTildeEps_mem_Ico {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (4 * √2 / 7 - 5 / 7)) :
    reflTildeEps ε ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨reflTildeEps_nonneg hε.1, ?_⟩
  have hden_pos : 0 < (1 - ε) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (hε.2.trans four_mul_sqrt2_div_seven_sub_lt_one))
  rw [reflTildeEps_apply, div_lt_one hden_pos]
  have hsq_lt : (7 * ε + 5) ^ 2 < (4 * √2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith [hε.2]) (by linarith [hε.1]) (by decide)
  have hrhs : (4 * √2) ^ 2 = 32 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith [show 7 * ((1 - ε) ^ 2 - 8 * ε * (1 + ε)) = 32 - (7 * ε + 5) ^ 2 by ring]

end SuperRegularProjectorBounds

section SuperRegularProjectorInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_bound_of_isEpsSuperRegularOn {Ω Λ U : Set E} {x₀ : E} {εU : ℝ}
    (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U)
    {y x xPlus yPlus : E} (hy : y ∈ Λ) (hx : x ∈ U)
    (hxPlus : xPlus ∈ NormedSpace.metricProjSet Ω x)
    (hyPlus : yPlus ∈ NormedSpace.metricProjSet Ω y) :
    ⟪xPlus - yPlus, (xPlus - x) - (yPlus - y)⟫_ℝ ≤
      εU * ‖xPlus - yPlus‖ * ‖(xPlus - x) - (yPlus - y)‖ := by
  have hyUΛ : y ∈ U ∩ Λ := ⟨hΛU hy, hy⟩
  have hv : x - xPlus ∈ proximalNormalCone Ω xPlus :=
    sub_mem_proximalNormalCone_of_mem_metricProjSet hxPlus
  have hadd : xPlus + (x - xPlus) = x := add_sub_cancel xPlus x
  have hineq := (isEpsSuperRegularOn_iff.mp hreg).2.2 y hyUΛ yPlus hyPlus xPlus (x - xPlus) hv
    (hadd.symm ▸ hx) (hadd.symm ▸ hxPlus)
  set a : E := xPlus - yPlus
  set b : E := (xPlus - x) - (yPlus - y)
  have hb_eq : (x - xPlus) - (y - yPlus) = -b := by dsimp [b]; abel
  have ha_eq : yPlus - xPlus = -a := by dsimp [a]; abel
  rw [hb_eq, ha_eq, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm, norm_neg,
    norm_neg] at hineq
  linarith

private lemma one_sub_mul_norm_sq_add_le {Ω Λ U : Set E} {x₀ : E} {εU : ℝ}
    (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U) (hε₀ : 0 ≤ εU)
    {y x xPlus yPlus : E} (hy : y ∈ Λ) (hx : x ∈ U)
    (hxPlus : xPlus ∈ NormedSpace.metricProjSet Ω x)
    (hyPlus : yPlus ∈ NormedSpace.metricProjSet Ω y) :
    (1 - εU) * (‖xPlus - yPlus‖ ^ 2 + ‖(xPlus - x) - (yPlus - y)‖ ^ 2) ≤ ‖x - y‖ ^ 2 := by
  have hab := inner_bound_of_isEpsSuperRegularOn hreg hΛU hy hx hxPlus hyPlus
  have hxy : x - y = (xPlus - yPlus) - ((xPlus - x) - (yPlus - y)) := by abel
  have hnorm_sq : ‖x - y‖ ^ 2 = ‖xPlus - yPlus‖ ^ 2 -
      2 * ⟪xPlus - yPlus, (xPlus - x) - (yPlus - y)⟫_ℝ + ‖(xPlus - x) - (yPlus - y)‖ ^ 2 := by
    rw [hxy, norm_sub_sq_real]
  nlinarith [hε₀, sq_nonneg (‖xPlus - yPlus‖ - ‖(xPlus - x) - (yPlus - y)‖)]

/-- If `Ω` is `εU`-super-regular at a distance relative to `Λ ⊆ U` on `U` with `εU ∈ [0, 1)`,
then `NormedSpace.metricProjSet Ω` is pointwise almost `(1 / 2)`-firmly nonexpansive on `U` at
every `y ∈ Λ` with violation `projCheckEps εU = 4 * εU * (1 + εU) / (1 - εU) ^ 2`. -/
theorem IsEpsSuperRegularOn.isPointwiseAlmostAlphaFNEWith_metricProjSet {Ω Λ U : Set E}
    {x₀ : E} {εU : ℝ} (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U)
    (hε : εU ∈ Set.Ico (0 : ℝ) 1) {y : E} (hy : y ∈ Λ) :
    IsPointwiseAlmostAlphaFNEWith U y (1 / 2) (projCheckEps εU)
      (NormedSpace.metricProjSet Ω) := by
  rw [← isPointwiseAlmostFirmlyNonexpansiveWith_iff,
    isPointwiseAlmostFirmlyNonexpansiveWith_iff_sq]
  intro x hx xPlus hxPlus yPlus hyPlus
  have h1εPos : 0 < 1 - εU := sub_pos.mpr hε.2
  have hmul := mul_le_mul_of_nonneg_left
    (one_sub_mul_norm_sq_add_le hreg hΛU hε.1 hy hx hxPlus hyPlus) h1εPos.le
  have hrhs_eq : 1 + projCheckEps εU = ((1 - εU) ^ 2 + 4 * εU * (1 + εU)) / (1 - εU) ^ 2 := by
    rw [projCheckEps_apply]; field_simp
  rw [hrhs_eq, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos h1εPos)]
  nlinarith [hε.1, sq_nonneg εU, sq_nonneg ‖x - y‖]

/-- If `Ω` is `εU`-super-regular at a distance relative to `Λ ⊆ U` on `U` with `εU ∈ [0, 1)`,
then `NormedSpace.metricProjSet Ω` is pointwise almost nonexpansive on `U` at every `y ∈ Λ` with
violation `projHatEps εU = 4 * εU / (1 - εU) ^ 2`. -/
theorem IsEpsSuperRegularOn.isPointwiseAlmostNonexpansiveWith_metricProjSet {Ω Λ U : Set E}
    {x₀ : E} {εU : ℝ} (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U)
    (hε : εU ∈ Set.Ico (0 : ℝ) 1) {y : E} (hy : y ∈ Λ) :
    IsPointwiseAlmostNonexpansiveWith U y (projHatEps εU) (NormedSpace.metricProjSet Ω) := by
  rw [isPointwiseAlmostNonexpansiveWith_iff]
  intro x hx xPlus hxPlus yPlus hyPlus
  have h1εPos : 0 < 1 - εU := sub_pos.mpr hε.2
  have hmul := mul_le_mul_of_nonneg_left
    (one_sub_mul_norm_sq_add_le hreg hΛU hε.1 hy hx hxPlus hyPlus) h1εPos.le
  have h1hat : 0 ≤ 1 + projHatEps εU := by linarith [projHatEps_nonneg hε.1]
  have hsq : ‖xPlus - yPlus‖ ^ 2 ≤ (√(1 + projHatEps εU) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1hat,
      show 1 + projHatEps εU = ((1 - εU) ^ 2 + 4 * εU) / (1 - εU) ^ 2 by
        rw [projHatEps_apply]; field_simp,
      div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos h1εPos)]
    nlinarith [hε.1, sq_nonneg εU, sq_nonneg ‖x - y‖, sq_nonneg ‖(xPlus - x) - (yPlus - y)‖]
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by simpa only [sq] using hsq)

/-- If `Ω` is `εU`-super-regular at a distance relative to `Λ ⊆ U` on `U` with `εU ∈ [0, 1)`,
then `metricReflSet Ω` is pointwise almost nonexpansive on `U` at every `y ∈ Λ` with violation
`reflTildeEps εU = 8 * εU * (1 + εU) / (1 - εU) ^ 2`. -/
theorem IsEpsSuperRegularOn.isPointwiseAlmostNonexpansiveWith_metricReflSet {Ω Λ U : Set E}
    {x₀ : E} {εU : ℝ} (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U)
    (hε : εU ∈ Set.Ico (0 : ℝ) 1) {y : E} (hy : y ∈ Λ) :
    IsPointwiseAlmostNonexpansiveWith U y (reflTildeEps εU) (metricReflSet Ω) := by
  have hfne := hreg.isPointwiseAlmostAlphaFNEWith_metricProjSet hΛU hε hy
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hres := (isPointwiseAlmostAlphaFNEWith_iff_relaxedRescaledOp hhalf
    (by linarith [projCheckEps_nonneg hε.1])).mp hfne
  rwa [funext (relaxedRescaledOp_one_half_metricProjSet Ω), ← reflTildeEps_eq_div_one_half] at hres

/-- Combined quantitative regularity of `NormedSpace.metricProjSet Ω` and `metricReflSet Ω` under
`IsEpsSuperRegularOn Ω Λ U x₀ εU` for `Λ ⊆ U` and `εU ∈ [0, 1)`. -/
theorem IsEpsSuperRegularOn.metricProjSet_and_metricReflSet {Ω Λ U : Set E} {x₀ : E} {εU : ℝ}
    (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U) (hε : εU ∈ Set.Ico (0 : ℝ) 1) :
    (∀ y ∈ Λ, IsPointwiseAlmostNonexpansiveWith U y (projHatEps εU)
      (NormedSpace.metricProjSet Ω)) ∧
    (∀ y ∈ Λ, IsPointwiseAlmostAlphaFNEWith U y (1 / 2) (projCheckEps εU)
      (NormedSpace.metricProjSet Ω)) ∧
    (∀ y ∈ Λ, IsPointwiseAlmostNonexpansiveWith U y (reflTildeEps εU) (metricReflSet Ω)) :=
  ⟨fun _ hy ↦ hreg.isPointwiseAlmostNonexpansiveWith_metricProjSet hΛU hε hy,
    fun _ hy ↦ hreg.isPointwiseAlmostAlphaFNEWith_metricProjSet hΛU hε hy,
    fun _ hy ↦ hreg.isPointwiseAlmostNonexpansiveWith_metricReflSet hΛU hε hy⟩

/-- For `εU ∈ [0, 2 * √3 / 3 - 1)`, `NormedSpace.metricProjSet Ω` is both pointwise almost
nonexpansive and pointwise almost `α`-firmly nonexpansive on `U` at every `y ∈ Λ`. -/
theorem IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_and_alphaFNE_metricProjSet
    {Ω Λ U : Set E} {x₀ : E} {εU : ℝ} (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U)
    (hε : εU ∈ Set.Ico (0 : ℝ) (2 * √3 / 3 - 1)) {y : E} (hy : y ∈ Λ) :
    IsPointwiseAlmostNonexpansive U y (NormedSpace.metricProjSet Ω) ∧
      IsPointwiseAlmostAlphaFNE U y (NormedSpace.metricProjSet Ω) := by
  have hε1 : εU ∈ Set.Ico (0 : ℝ) 1 := ⟨hε.1, hε.2.trans two_mul_sqrt3_div_three_sub_one_lt_one⟩
  refine ⟨isPointwiseAlmostNonexpansive_iff.mpr ⟨projHatEps εU, projHatEps_mem_Ico hε,
      hreg.isPointwiseAlmostNonexpansiveWith_metricProjSet hΛU hε1 hy⟩,
    isPointwiseAlmostAlphaFNE_iff.mpr ⟨1 / 2, by constructor <;> norm_num,
      projCheckEps εU, projCheckEps_mem_Ico hε,
      hreg.isPointwiseAlmostAlphaFNEWith_metricProjSet hΛU hε1 hy⟩⟩

/-- For `εU ∈ [0, 4 * √2 / 7 - 5 / 7)`, `metricReflSet Ω` is pointwise almost nonexpansive on `U`
at every `y ∈ Λ`. -/
theorem IsEpsSuperRegularOn.isPointwiseAlmostNonexpansive_metricReflSet {Ω Λ U : Set E}
    {x₀ : E} {εU : ℝ} (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU) (hΛU : Λ ⊆ U)
    (hε : εU ∈ Set.Ico (0 : ℝ) (4 * √2 / 7 - 5 / 7)) {y : E} (hy : y ∈ Λ) :
    IsPointwiseAlmostNonexpansive U y (metricReflSet Ω) := by
  have hε1 : εU ∈ Set.Ico (0 : ℝ) 1 := ⟨hε.1, hε.2.trans four_mul_sqrt2_div_seven_sub_lt_one⟩
  exact isPointwiseAlmostNonexpansive_iff.mpr ⟨reflTildeEps εU, reflTildeEps_mem_Ico hε,
    hreg.isPointwiseAlmostNonexpansiveWith_metricReflSet hΛU hε1 hy⟩

/-- In a proper real inner product space, for nonempty closed `Ω` satisfying
`IsEpsSuperRegularOn Ω Λ U x₀ εU` with `Λ ⊆ U` and `εU ∈ [0, 1)`, both
`NormedSpace.metricProjSet Ω` and `metricReflSet Ω` are single-valued on `Λ`. -/
theorem IsEpsSuperRegularOn.isSingleValuedOn_metricProjSet_and_metricReflSet [ProperSpace E]
    {Ω Λ U : Set E} {x₀ : E} {εU : ℝ} (hreg : IsEpsSuperRegularOn Ω Λ U x₀ εU)
    (hclosed : IsClosed Ω) (hne : Ω.Nonempty) (hΛU : Λ ⊆ U) (hε : εU ∈ Set.Ico (0 : ℝ) 1) :
    IsSingleValuedOn (NormedSpace.metricProjSet Ω) Λ ∧ IsSingleValuedOn (metricReflSet Ω) Λ := by
  refine ⟨isSingleValuedOn_iff.mpr fun y hy ↦
    (hreg.isPointwiseAlmostNonexpansiveWith_metricProjSet hΛU hε hy).isSingleValuedAt (hΛU hy)
      (metricProjSet_nonempty_of_isClosed hclosed hne y),
    isSingleValuedOn_iff.mpr fun y hy ↦
      (hreg.isPointwiseAlmostNonexpansiveWith_metricReflSet hΛU hε hy).isSingleValuedAt (hΛU hy)
        (metricReflSet_nonempty_of_isClosed hclosed hne y)⟩

/-- Fiber specialization to `Λ = P_Ω⁻¹(x₀) ∩ U` for `x₀ ∈ Ω`: `x₀` belongs to `P_Ω⁻¹(x₀) ∩ U`,
and the projector and reflector bounds hold on `U` at every `y ∈ P_Ω⁻¹(x₀) ∩ U`. -/
theorem IsEpsSuperRegularOn.fiber_metricProjSet_and_metricReflSet {Ω U : Set E} {x₀ : E}
    {εU : ℝ}
    (hreg : IsEpsSuperRegularOn Ω (SetValuedMap.inv (NormedSpace.metricProjSet Ω) x₀ ∩ U) U x₀ εU)
    (hx₀ : x₀ ∈ Ω) (hε : εU ∈ Set.Ico (0 : ℝ) 1) :
    x₀ ∈ SetValuedMap.inv (NormedSpace.metricProjSet Ω) x₀ ∩ U ∧
      (∀ y ∈ SetValuedMap.inv (NormedSpace.metricProjSet Ω) x₀ ∩ U,
        IsPointwiseAlmostNonexpansiveWith U y (projHatEps εU) (NormedSpace.metricProjSet Ω)) ∧
      (∀ y ∈ SetValuedMap.inv (NormedSpace.metricProjSet Ω) x₀ ∩ U,
        IsPointwiseAlmostAlphaFNEWith U y (1 / 2) (projCheckEps εU)
          (NormedSpace.metricProjSet Ω)) ∧
      (∀ y ∈ SetValuedMap.inv (NormedSpace.metricProjSet Ω) x₀ ∩ U,
        IsPointwiseAlmostNonexpansiveWith U y (reflTildeEps εU) (metricReflSet Ω)) :=
  ⟨⟨SetValuedMap.mem_inv_iff.mpr (NormedSpace.self_mem_metricProjSet hx₀),
      (isEpsSuperRegularOn_iff.mp hreg).2.1⟩,
    hreg.metricProjSet_and_metricReflSet Set.inter_subset_right hε⟩

/-- For any convex subset `Ω` of a real inner product space, `NormedSpace.metricProjSet Ω` is
firmly nonexpansive on `Set.univ`. -/
theorem isSetFirmlyNonexpansiveOn_metricProjSet_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) :
    IsSetFirmlyNonexpansiveOn Set.univ (NormedSpace.metricProjSet Ω) := by
  rw [isSetFirmlyNonexpansiveOn_iff]
  intro y hy
  have h := (isEpsSuperRegularOn_zero_of_convex hΩ Set.univ
    0).isPointwiseAlmostAlphaFNEWith_metricProjSet Subset.rfl ⟨le_rfl, zero_lt_one⟩ hy
  simpa only [projCheckEps_apply, mul_zero, zero_mul, zero_div] using h

/-- For any convex subset `Ω` of a real inner product space, `metricReflSet Ω` is nonexpansive on
`Set.univ`. -/
theorem isSetNonexpansiveOn_metricReflSet_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) :
    IsSetNonexpansiveOn Set.univ (metricReflSet Ω) := by
  rw [isSetNonexpansiveOn_iff]
  intro y hy
  have h := (isEpsSuperRegularOn_zero_of_convex hΩ Set.univ
    0).isPointwiseAlmostNonexpansiveWith_metricReflSet Subset.rfl ⟨le_rfl, zero_lt_one⟩ hy
  simpa only [reflTildeEps_apply, mul_zero, zero_mul, zero_div] using h

end SuperRegularProjectorInner

end Papers.arxiv_2502_12285

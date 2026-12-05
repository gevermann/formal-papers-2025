module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01044.Notation

/-!
# Squared Convex Minorant and Local-Equals-Global Optimality

This module formalizes the squared convex minorant analysis `F_β(x) = (\tilde{f}_β(x))^2` from
Section V (lines 289–291 and Remark V.1, line 323) of Vivek S. Borkar and Parthe Pandit,
*"Asymptotic convexity of wide and shallow neural networks"* (`arXiv:2507.01044v1`), under standard
Lean axioms:

* Case 1 (nonnegative convex minorant): `convexOn_squaredLoss_of_nonneg`,
  `mem_argminOn_squaredLoss_of_isLocalMinOn_of_nonneg`,
  `mem_argminOn_squaredLoss_iff_isLocalMinOn_of_nonneg`, `convex_argminOn_squaredLoss_of_nonneg`.
* Zero-level-set characterization: `mem_argminOn_squaredLoss_of_eq_zero`,
  `argminOn_squaredLoss_eq_zero_levelSet`, `exists_eq_zero_of_convexOn_of_le_zero_of_ge_zero`,
  `argminOn_squaredLoss_eq_zero_levelSet_of_sign_indefinite`.
* Case 2 (sign-indefinite convex minorant): local maxima of `squaredLoss fTilde` at global
  minimizers of `fTilde` on the nonpositive region
  (`isLocalMaxOn_squaredLoss_of_mem_argminOn_of_nonpos`), local-equals-global optimality at
  interior points for strictly convex minorants
  (`eq_zero_and_mem_argminOn_squaredLoss_of_strictConvexOn`,
  `mem_argminOn_squaredLoss_iff_isLocalMinOn_of_strictConvexOn`), at interior strict local minima
  (`eq_zero_and_mem_argminOn_squaredLoss_of_isStrictLocalMinOn`), and at interior local minima
  excluding global minima of `fTilde`
  (`eq_zero_and_mem_argminOn_squaredLoss_of_interior_isLocalMinOn_not_mem_argminOn`) **without**
  any sign assumption on `fTilde β₀`, as well as on the nonnegative branch
  (`eq_zero_and_mem_argminOn_squaredLoss_of_isLocalMinOn`).
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set

/-- The squared loss objective `F(β) = (f̃(β))^2` associated with a scalar function
`fTilde : E → ℝ`. -/
def squaredLoss {E : Type*} (fTilde : E → ℝ) (β : E) : ℝ :=
  (fTilde β) ^ 2

theorem squaredLoss_def {E : Type*} (fTilde : E → ℝ) (β : E) :
    squaredLoss fTilde β = (fTilde β) ^ 2 := by rfl

@[simp, grind =]
theorem squaredLoss_apply {E : Type*} (fTilde : E → ℝ) (β : E) :
    squaredLoss fTilde β = (fTilde β) ^ 2 := by rfl

theorem squaredLoss_nonneg {E : Type*} (fTilde : E → ℝ) (β : E) :
    0 ≤ squaredLoss fTilde β :=
  sq_nonneg (fTilde β)

theorem squaredLoss_eq_zero_iff {E : Type*} {fTilde : E → ℝ} {β : E} :
    squaredLoss fTilde β = 0 ↔ fTilde β = 0 :=
  sq_eq_zero_iff

/-- **Case 1 (Nonnegative Convex Minorant)**:
if `fTilde : E → ℝ` is convex and nonnegative on `D`, then `squaredLoss fTilde` is convex on `D`. -/
theorem convexOn_squaredLoss_of_nonneg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hnn : ∀ β ∈ D, 0 ≤ fTilde β) :
    ConvexOn ℝ D (squaredLoss fTilde) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [squaredLoss, smul_eq_mul]
  have hxy : fTilde (a • x + b • y) ≤ a * fTilde x + b * fTilde y := hf.2 hx hy ha hb hab
  have hnn_xy : 0 ≤ fTilde (a • x + b • y) := hnn _ (hf.1 hx hy ha hb hab)
  have hsq1 : (fTilde (a • x + b • y)) ^ 2 ≤ (a * fTilde x + b * fTilde y) ^ 2 :=
    pow_le_pow_left₀ hnn_xy hxy 2
  have hsq2 : (a * fTilde x + b * fTilde y) ^ 2 ≤ a * (fTilde x) ^ 2 + b * (fTilde y) ^ 2 := by
    have hid :
        a * (fTilde x) ^ 2 + b * (fTilde y) ^ 2 - (a * fTilde x + b * fTilde y) ^ 2 =
          (1 - (a + b)) * (a * (fTilde x) ^ 2 + b * (fTilde y) ^ 2) +
            a * b * (fTilde x - fTilde y) ^ 2 := by ring
    have h0 : 0 ≤ a * b * (fTilde x - fTilde y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [hab, sub_self, zero_mul, zero_add] at hid
    linarith
  exact hsq1.trans hsq2

theorem isMinOn_of_isLocalMinOn_convexOn {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {F : E → ℝ} (hF : ConvexOn ℝ D F) {β₀ : E} (hβ₀ : β₀ ∈ D)
    (hloc : IsLocalMinOn F D β₀) :
    IsMinOn F D β₀ := by
  intro β hβ
  let γ : ℝ → E := fun t ↦ (1 - t) • β₀ + t • β
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_tendsto : Tendsto γ (𝓝 0) (𝓝 β₀) := (by simp [γ] : γ 0 = β₀) ▸ hγ_cont.tendsto 0
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ D → F β₀ ≤ F (γ t) :=
    hγ_tendsto.eventually (eventually_nhdsWithin_iff.mp hloc)
  rcases Metric.eventually_nhds_iff.mp hev_t with ⟨δ, hδ, hδ_min⟩
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1t : 0 ≤ 1 - t := by linarith
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hle_loc : F β₀ ≤ F (γ t) := hδ_min ht_dist (hF.1 hβ₀ hβ h1t ht_pos.le hsum)
  have hle_conv : F (γ t) ≤ (1 - t) * F β₀ + t * F β := hF.2 hβ₀ hβ h1t ht_pos.le hsum
  exact le_of_mul_le_mul_left (by linarith : t * F β₀ ≤ t * F β) ht_pos

theorem mem_argminOn_of_isLocalMinOn_convexOn {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {F : E → ℝ} (hF : ConvexOn ℝ D F) {β₀ : E} (hβ₀ : β₀ ∈ D)
    (hloc : IsLocalMinOn F D β₀) :
    β₀ ∈ argminOn D F :=
  mem_argminOn_iff.mpr ⟨hβ₀, isMinOn_of_isLocalMinOn_convexOn hF hβ₀ hloc⟩

theorem mem_argminOn_squaredLoss_of_isLocalMinOn_of_nonneg {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hnn : ∀ β ∈ D, 0 ≤ fTilde β)
    {β₀ : E} (hβ₀ : β₀ ∈ D) (hloc : IsLocalMinOn (squaredLoss fTilde) D β₀) :
    β₀ ∈ argminOn D (squaredLoss fTilde) :=
  mem_argminOn_of_isLocalMinOn_convexOn (convexOn_squaredLoss_of_nonneg hf hnn) hβ₀ hloc

/-- For a nonnegative convex function `fTilde : E → ℝ` on `D`, global optimality on `D` and local
optimality on `D` of `squaredLoss fTilde` at `β₀ ∈ D` are equivalent. -/
theorem mem_argminOn_squaredLoss_iff_isLocalMinOn_of_nonneg {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hnn : ∀ β ∈ D, 0 ≤ fTilde β)
    {β₀ : E} (hβ₀ : β₀ ∈ D) :
    β₀ ∈ argminOn D (squaredLoss fTilde) ↔ IsLocalMinOn (squaredLoss fTilde) D β₀ :=
  ⟨fun hmin ↦ eventually_nhdsWithin_of_forall fun y hy ↦ (mem_argminOn_iff.mp hmin).2 y hy,
    mem_argminOn_squaredLoss_of_isLocalMinOn_of_nonneg hf hnn hβ₀⟩

theorem mem_argminOn_squaredLoss_of_eq_zero {E : Type*} {D : Set E} {fTilde : E → ℝ}
    {β₀ : E} (hβ₀ : β₀ ∈ D) (hz : fTilde β₀ = 0) :
    squaredLoss fTilde β₀ = 0 ∧ β₀ ∈ argminOn D (squaredLoss fTilde) := by
  have hsq0 : squaredLoss fTilde β₀ = 0 := by simp [squaredLoss, hz]
  refine ⟨hsq0, mem_argminOn_iff.mpr ⟨hβ₀, fun y _ ↦ ?_⟩⟩
  rw [hsq0]; exact squaredLoss_nonneg fTilde y

theorem argminOn_squaredLoss_eq_zero_levelSet {E : Type*} {D : Set E} {fTilde : E → ℝ}
    (hz : ∃ β₁ ∈ D, fTilde β₁ = 0) :
    argminOn D (squaredLoss fTilde) = {β ∈ D | fTilde β = 0} := by
  rcases hz with ⟨β₁, hβ₁, hβ₁0⟩
  ext β
  simp only [mem_argminOn_iff, mem_ofPred]
  constructor
  · rintro ⟨hβ, hmin⟩
    refine ⟨hβ, ?_⟩
    have hle : (fTilde β) ^ 2 ≤ 0 := by
      calc
        (fTilde β) ^ 2 ≤ (fTilde β₁) ^ 2 := hmin β₁ hβ₁
        _ = 0 := by simp [hβ₁0]
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  · rintro ⟨hβ, hβ0⟩
    exact mem_argminOn_iff.mp (mem_argminOn_squaredLoss_of_eq_zero hβ hβ0).2

/-- A continuous convex function `fTilde : E → ℝ` on a convex set `D` that attains both a
nonpositive value and a nonnegative value on `D` vanishes at some point of `D`. -/
theorem exists_eq_zero_of_convexOn_of_le_zero_of_ge_zero
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hcont : ContinuousOn fTilde D)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) (hge : ∃ β₂ ∈ D, 0 ≤ fTilde β₂) :
    ∃ β₀ ∈ D, fTilde β₀ = 0 := by
  rcases hle with ⟨β₁, hβ₁, hβ₁_le⟩
  rcases hge with ⟨β₂, hβ₂, hβ₂_ge⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • β₁ + t • β₂
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_mem : MapsTo γ (Icc (0 : ℝ) 1) D := fun t ht ↦
    hf.1 hβ₁ hβ₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h0 : (fTilde ∘ γ) 0 = fTilde β₁ := by simp [γ]
  have h1 : (fTilde ∘ γ) 1 = fTilde β₂ := by simp [γ]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one
    (hcont.comp hγ_cont.continuousOn hγ_mem) ⟨h0 ▸ hβ₁_le, h1 ▸ hβ₂_ge⟩
  exact ⟨γ t, hγ_mem ht, ht0⟩

/-- **Sign-Indefinite Zero-Level-Set Characterization**:
when `fTilde : E → ℝ` is continuous and convex on `D` and attains both a nonpositive value and a
nonnegative value on `D`, the global minimizers of `squaredLoss fTilde` on `D` are precisely the
zeros `{β ∈ D | fTilde β = 0}`. -/
theorem argminOn_squaredLoss_eq_zero_levelSet_of_sign_indefinite
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hcont : ContinuousOn fTilde D)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) (hge : ∃ β₂ ∈ D, 0 ≤ fTilde β₂) :
    argminOn D (squaredLoss fTilde) = {β ∈ D | fTilde β = 0} :=
  argminOn_squaredLoss_eq_zero_levelSet
    (exists_eq_zero_of_convexOn_of_le_zero_of_ge_zero hf hcont hle hge)

theorem convex_argminOn_squaredLoss_of_nonneg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hnn : ∀ β ∈ D, 0 ≤ fTilde β) :
    Convex ℝ (argminOn D (squaredLoss fTilde)) :=
  convex_argminOn_of_convexOn (convexOn_squaredLoss_of_nonneg hf hnn)

/-- **Case 2 (Sign-Indefinite Convex Minorant, Nonnegative Branch)**:
if `fTilde : E → ℝ` is convex on `D`, attains a nonpositive value on `D`, and `β₀ ∈ D` is a local
minimum of `squaredLoss fTilde` with `0 ≤ fTilde β₀` and `ContinuousWithinAt fTilde D β₀`, then
`fTilde β₀ = 0`, `squaredLoss fTilde β₀ = 0`, and `β₀ ∈ argminOn D (squaredLoss fTilde)`. -/
theorem eq_zero_and_mem_argminOn_squaredLoss_of_isLocalMinOn_of_continuousWithinAt
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) {β₀ : E} (hβ₀ : β₀ ∈ D)
    (hcont : ContinuousWithinAt fTilde D β₀)
    (hloc : IsLocalMinOn (squaredLoss fTilde) D β₀)
    (hnn : 0 ≤ fTilde β₀) :
    fTilde β₀ = 0 ∧ squaredLoss fTilde β₀ = 0 ∧ β₀ ∈ argminOn D (squaredLoss fTilde) := by
  have hz : fTilde β₀ = 0 := by
    by_contra hne
    have hpos : 0 < fTilde β₀ := lt_of_le_of_ne hnn (Ne.symm hne)
    rcases hle with ⟨β₁, hβ₁, hβ₁_le⟩
    let γ : ℝ → E := fun t ↦ (1 - t) • β₀ + t • β₁
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_tendsto : Tendsto γ (𝓝 0) (𝓝 β₀) := (by simp [γ] : γ 0 = β₀) ▸ hγ_cont.tendsto 0
    have hev_loc : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ D → squaredLoss fTilde β₀ ≤ squaredLoss fTilde (γ t) :=
      hγ_tendsto.eventually (eventually_nhdsWithin_iff.mp hloc)
    have hev_pos : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ D → 0 < fTilde (γ t) :=
      hγ_tendsto.eventually
        (eventually_nhdsWithin_iff.mp (hcont.eventually (eventually_gt_nhds hpos)))
    rcases Metric.eventually_nhds_iff.mp (hev_loc.and hev_pos) with ⟨δ, hδ, hδ_prop⟩
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have h1t : 0 ≤ 1 - t := by linarith
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hγt_mem : γ t ∈ D := hf.1 hβ₀ hβ₁ h1t ht_pos.le hsum
    have hsq_ge : (fTilde β₀) ^ 2 ≤ (fTilde (γ t)) ^ 2 := (hδ_prop ht_dist).1 hγt_mem
    have hγt_pos : 0 < fTilde (γ t) := (hδ_prop ht_dist).2 hγt_mem
    have hconv : fTilde (γ t) ≤ (1 - t) * fTilde β₀ + t * fTilde β₁ :=
      hf.2 hβ₀ hβ₁ h1t ht_pos.le hsum
    have hγt_lt : fTilde (γ t) < fTilde β₀ := by
      have : t * fTilde β₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hβ₁_le
      have : 0 < t * fTilde β₀ := mul_pos ht_pos hpos
      linarith
    exact (pow_lt_pow_left₀ hγt_lt hγt_pos.le two_ne_zero).not_ge hsq_ge
  exact ⟨hz, mem_argminOn_squaredLoss_of_eq_zero hβ₀ hz⟩

theorem eq_zero_and_mem_argminOn_squaredLoss_of_isLocalMinOn
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hcont : ContinuousOn fTilde D)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) {β₀ : E} (hβ₀ : β₀ ∈ D)
    (hloc : IsLocalMinOn (squaredLoss fTilde) D β₀)
    (hnn : 0 ≤ fTilde β₀) :
    fTilde β₀ = 0 ∧ squaredLoss fTilde β₀ = 0 ∧ β₀ ∈ argminOn D (squaredLoss fTilde) :=
  eq_zero_and_mem_argminOn_squaredLoss_of_isLocalMinOn_of_continuousWithinAt hf hle hβ₀
    (hcont β₀ hβ₀) hloc hnn

private lemma exists_ball_neg_and_sq_le
    {E : Type*} [NormedAddCommGroup E]
    {D : Set E} {fTilde : E → ℝ} (hcont : ContinuousOn fTilde D)
    {β₀ : E} (hβ₀ : β₀ ∈ interior D)
    (hloc : IsLocalMinOn (squaredLoss fTilde) D β₀) (hlt : fTilde β₀ < 0) :
    ∃ r > 0, ∀ z, dist z β₀ < r →
      z ∈ D ∧ fTilde z < 0 ∧ (fTilde β₀) ^ 2 ≤ (fTilde z) ^ 2 := by
  have hD_nhds : D ∈ 𝓝 β₀ := mem_interior_iff_mem_nhds.mp hβ₀
  have hcont_at : ContinuousAt fTilde β₀ := hcont.continuousAt hD_nhds
  have hneg_nhds : ∀ᶠ z in 𝓝 β₀, fTilde z < 0 := hcont_at.eventually (eventually_lt_nhds hlt)
  have hloc_nhds : ∀ᶠ z in 𝓝 β₀, squaredLoss fTilde β₀ ≤ squaredLoss fTilde z :=
    ((eventually_nhdsWithin_iff.mp hloc).and hD_nhds).mono fun _ h ↦ h.1 h.2
  exact Metric.eventually_nhds_iff.mp (Filter.Eventually.and hD_nhds (hneg_nhds.and hloc_nhds))

/-- **Case 2 (Interior Local Minimum of Strictly Convex Sign-Indefinite Minorant — No Sign
Hypothesis on `β₀`)**:
for a strictly convex continuous function `fTilde : E → ℝ` on `D` (in a nontrivial normed space)
attaining a nonpositive value on `D`, every interior local minimum `β₀ ∈ interior D` of
`squaredLoss fTilde` automatically satisfies `0 ≤ fTilde β₀`, hence `fTilde β₀ = 0` and
`β₀ ∈ argminOn D (squaredLoss fTilde)`. -/
theorem eq_zero_and_mem_argminOn_squaredLoss_of_strictConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {D : Set E} {fTilde : E → ℝ} (hf : StrictConvexOn ℝ D fTilde) (hcont : ContinuousOn fTilde D)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) {β₀ : E} (hβ₀ : β₀ ∈ interior D)
    (hloc : IsLocalMinOn (squaredLoss fTilde) D β₀) :
    fTilde β₀ = 0 ∧ squaredLoss fTilde β₀ = 0 ∧ β₀ ∈ argminOn D (squaredLoss fTilde) := by
  have hβ₀D : β₀ ∈ D := interior_subset hβ₀
  have hnn : 0 ≤ fTilde β₀ := by
    by_contra hlt
    push Not at hlt
    rcases exists_ball_neg_and_sq_le hcont hβ₀ hloc hlt with ⟨r, hr, H⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let v : E := (r / (2 * ‖v₀‖)) • v₀
    have hv_norm : ‖v‖ = r / 2 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hv₀_pos.ne']
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hv_norm; linarith
    have hp : β₀ + v ∈ D ∧ fTilde (β₀ + v) < 0 ∧ (fTilde β₀) ^ 2 ≤ (fTilde (β₀ + v)) ^ 2 :=
      H _ (by rw [dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith)
    have hm : β₀ - v ∈ D ∧ fTilde (β₀ - v) < 0 ∧ (fTilde β₀) ^ 2 ≤ (fTilde (β₀ - v)) ^ 2 :=
      H _ (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith)
    have hle_p : fTilde (β₀ + v) ≤ fTilde β₀ := by nlinarith [hp.2.1, hp.2.2, hlt]
    have hle_m : fTilde (β₀ - v) ≤ fTilde β₀ := by nlinarith [hm.2.1, hm.2.2, hlt]
    have hne_pm : β₀ + v ≠ β₀ - v := by
      intro heq
      have h2v : (2 : ℝ) • v = 0 := by
        have hsub : (β₀ + v) - (β₀ - v) = 0 := sub_eq_zero.mpr heq
        have hident : (β₀ + v) - (β₀ - v) = (2 : ℝ) • v := by module
        rwa [hident] at hsub
      exact hv_ne ((smul_eq_zero.mp h2v).resolve_left two_ne_zero)
    have hmid : (1 / 2 : ℝ) • (β₀ + v) + (1 / 2 : ℝ) • (β₀ - v) = β₀ := by module
    have hstrict := hf.2 hp.1 hm.1 hne_pm (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hmid] at hstrict
    simp only [smul_eq_mul] at hstrict
    linarith
  exact eq_zero_and_mem_argminOn_squaredLoss_of_isLocalMinOn hf.convexOn hcont hle hβ₀D hloc hnn

/-- For a strictly convex continuous function `fTilde : E → ℝ` on `D` (in a nontrivial normed space)
attaining a nonpositive value on `D`, global optimality on `D` and local optimality on `D` of
`squaredLoss fTilde` are equivalent at every interior point `β₀ ∈ interior D`. -/
theorem mem_argminOn_squaredLoss_iff_isLocalMinOn_of_strictConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {D : Set E} {fTilde : E → ℝ} (hf : StrictConvexOn ℝ D fTilde) (hcont : ContinuousOn fTilde D)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) {β₀ : E} (hβ₀ : β₀ ∈ interior D) :
    β₀ ∈ argminOn D (squaredLoss fTilde) ↔ IsLocalMinOn (squaredLoss fTilde) D β₀ :=
  ⟨fun hmin ↦ eventually_nhdsWithin_of_forall fun y hy ↦ (mem_argminOn_iff.mp hmin).2 y hy,
    fun hloc ↦ (eq_zero_and_mem_argminOn_squaredLoss_of_strictConvexOn hf hcont hle hβ₀ hloc).2.2⟩

/-- **Case 2 (Interior Strict Local Minimum of Convex Sign-Indefinite Minorant — No Sign
Hypothesis on `β₀`)**:
for any convex continuous function `fTilde : E → ℝ` on `D` (in a nontrivial normed space) attaining
a nonpositive value on `D`, every interior strict local minimum `β₀ ∈ interior D` of
`squaredLoss fTilde` satisfies `fTilde β₀ = 0` and `β₀ ∈ argminOn D (squaredLoss fTilde)`. -/
theorem eq_zero_and_mem_argminOn_squaredLoss_of_isStrictLocalMinOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hcont : ContinuousOn fTilde D)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) {β₀ : E} (hβ₀ : β₀ ∈ interior D)
    (hstrict_loc : ∀ᶠ z in 𝓝[D] β₀, z ≠ β₀ → squaredLoss fTilde β₀ < squaredLoss fTilde z) :
    fTilde β₀ = 0 ∧ squaredLoss fTilde β₀ = 0 ∧ β₀ ∈ argminOn D (squaredLoss fTilde) := by
  have hβ₀D : β₀ ∈ D := interior_subset hβ₀
  have hloc : IsLocalMinOn (squaredLoss fTilde) D β₀ :=
    hstrict_loc.mono fun z hz ↦ by
      by_cases h : z = β₀
      · subst h; exact le_rfl
      · exact (hz h).le
  have hnn : 0 ≤ fTilde β₀ := by
    by_contra hlt
    push Not at hlt
    have hD_nhds : D ∈ 𝓝 β₀ := mem_interior_iff_mem_nhds.mp hβ₀
    have hcont_at : ContinuousAt fTilde β₀ := hcont.continuousAt hD_nhds
    have hneg_nhds : ∀ᶠ z in 𝓝 β₀, fTilde z < 0 := hcont_at.eventually (eventually_lt_nhds hlt)
    have hloc_nhds : ∀ᶠ z in 𝓝 β₀, z ≠ β₀ → squaredLoss fTilde β₀ < squaredLoss fTilde z :=
      ((eventually_nhdsWithin_iff.mp hstrict_loc).and hD_nhds).mono fun _ h ↦ h.1 h.2
    have hall : ∀ᶠ z in 𝓝 β₀, z ∈ D ∧ fTilde z < 0 ∧
        (z ≠ β₀ → (fTilde β₀) ^ 2 < (fTilde z) ^ 2) :=
      Filter.Eventually.and hD_nhds (hneg_nhds.and hloc_nhds)
    rcases Metric.eventually_nhds_iff.mp hall with ⟨r, hr, H⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let v : E := (r / (2 * ‖v₀‖)) • v₀
    have hv_norm : ‖v‖ = r / 2 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hv₀_pos.ne']
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; linarith
    have hp := H
      (by rw [dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith : dist (β₀ + v) β₀ < r)
    have hm := H
      (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith :
        dist (β₀ - v) β₀ < r)
    have hp_sq : (fTilde β₀) ^ 2 < (fTilde (β₀ + v)) ^ 2 :=
      hp.2.2 (by intro heq; exact hv_ne (add_left_cancel (heq.trans (add_zero β₀).symm)))
    have hm_sq : (fTilde β₀) ^ 2 < (fTilde (β₀ - v)) ^ 2 :=
      hm.2.2 (by intro heq; exact hv_ne (sub_eq_zero.mp (by simpa using congrArg (β₀ - ·) heq)))
    have hlt_p : fTilde (β₀ + v) < fTilde β₀ := by nlinarith [hp.2.1, hp_sq, hlt]
    have hlt_m : fTilde (β₀ - v) < fTilde β₀ := by nlinarith [hm.2.1, hm_sq, hlt]
    have hmid : (1 / 2 : ℝ) • (β₀ + v) + (1 / 2 : ℝ) • (β₀ - v) = β₀ := by module
    have hconv := hf.2 hp.1 hm.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    linarith
  exact eq_zero_and_mem_argminOn_squaredLoss_of_isLocalMinOn hf hcont hle hβ₀D hloc hnn

/-- If `β₀` is a global minimizer of `fTilde` on `D` and `fTilde ≤ 0` eventually on `D` near `β₀`,
then `β₀` is a local maximizer of `squaredLoss fTilde` on `D`. -/
theorem isLocalMaxOn_squaredLoss_of_mem_argminOn_of_nonpos
    {E : Type*} [TopologicalSpace E] {D : Set E} {fTilde : E → ℝ} {β₀ : E}
    (hmin : β₀ ∈ argminOn D fTilde) (hnonpos : ∀ᶠ β in 𝓝[D] β₀, fTilde β ≤ 0) :
    IsLocalMaxOn (squaredLoss fTilde) D β₀ := by
  have hle : ∀ β ∈ D, fTilde β₀ ≤ fTilde β := (mem_argminOn_iff.mp hmin).2
  filter_upwards [self_mem_nhdsWithin, hnonpos] with β hβD hβle
  change (fTilde β) ^ 2 ≤ (fTilde β₀) ^ 2
  have hmin_le : fTilde β₀ ≤ fTilde β := hle β hβD
  nlinarith

/-- For any convex continuous function `fTilde : E → ℝ` on `D` attaining a nonpositive value on `D`,
every interior local minimum `β₀ ∈ interior D` of `squaredLoss fTilde` that is not a global minimum
of `fTilde` on `D` satisfies `fTilde β₀ = 0`, `squaredLoss fTilde β₀ = 0`, and
`β₀ ∈ argminOn D (squaredLoss fTilde)`. -/
theorem eq_zero_and_mem_argminOn_squaredLoss_of_interior_isLocalMinOn_not_mem_argminOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {fTilde : E → ℝ} (hf : ConvexOn ℝ D fTilde) (hcont : ContinuousOn fTilde D)
    (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) {β₀ : E} (hβ₀ : β₀ ∈ interior D)
    (hloc : IsLocalMinOn (squaredLoss fTilde) D β₀)
    (hnot : β₀ ∉ argminOn D fTilde) :
    fTilde β₀ = 0 ∧ squaredLoss fTilde β₀ = 0 ∧ β₀ ∈ argminOn D (squaredLoss fTilde) := by
  have hβ₀D : β₀ ∈ D := interior_subset hβ₀
  have hnn : 0 ≤ fTilde β₀ := by
    by_contra hlt
    push Not at hlt
    rcases exists_ball_neg_and_sq_le hcont hβ₀ hloc hlt with ⟨r, hr, H⟩
    have hconst : ∀ z, dist z β₀ < r → fTilde z = fTilde β₀ := by
      intro z hz
      let v : E := z - β₀
      have hv_lt : ‖v‖ < r := by simpa [v, dist_eq_norm] using hz
      have hp : z ∈ D ∧ fTilde z < 0 ∧ (fTilde β₀) ^ 2 ≤ (fTilde z) ^ 2 := H z hz
      have hm :
          β₀ - v ∈ D ∧ fTilde (β₀ - v) < 0 ∧ (fTilde β₀) ^ 2 ≤ (fTilde (β₀ - v)) ^ 2 :=
        H (β₀ - v) (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_lt)
      have hle_p : fTilde z ≤ fTilde β₀ := by nlinarith [hp.2.1, hp.2.2, hlt]
      have hle_m : fTilde (β₀ - v) ≤ fTilde β₀ := by nlinarith [hm.2.1, hm.2.2, hlt]
      have hmid : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (β₀ - v) = β₀ := by
        dsimp only [v]; module
      have hconv := hf.2 hp.1 hm.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hmid] at hconv
      simp only [smul_eq_mul] at hconv
      linarith
    apply hnot
    rw [mem_argminOn_iff]
    refine ⟨hβ₀D, fun y hy ↦ ?_⟩
    by_cases hy_eq : y = β₀
    · subst hy_eq; exact le_rfl
    · have hw_pos : 0 < ‖y - β₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_eq)
      let t : ℝ := r / (2 * ‖y - β₀‖)
      have ht_pos : 0 < t := by positivity
      let z : E := β₀ - t • (y - β₀)
      have hz_dist : dist z β₀ < r := by
        have hnorm : ‖t • (y - β₀)‖ = r / 2 := by
          dsimp only [t]
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp [hw_pos.ne']
        rw [dist_eq_norm]
        dsimp only [z]
        rw [sub_sub_cancel_left, norm_neg, hnorm]
        linarith
      have hzD : z ∈ D := (H z hz_dist).1
      have hz_eq : fTilde z = fTilde β₀ := hconst z hz_dist
      have h1t_pos : 0 < 1 + t := by linarith
      let a : ℝ := 1 / (1 + t)
      let b : ℝ := t / (1 + t)
      have ha_nonneg : 0 ≤ a := by positivity
      have hb_pos : 0 < b := by positivity
      have hab : a + b = 1 := by
        dsimp only [a, b]; field_simp [h1t_pos.ne']
      have hcomb : a • z + b • y = β₀ := by
        have h1 : (1 + t) • (a • z + b • y) = (1 + t) • β₀ := by
          rw [smul_add, smul_smul, smul_smul]
          have ha' : (1 + t) * a = 1 := by
            dsimp only [a]; field_simp [h1t_pos.ne']
          have hb' : (1 + t) * b = t := by
            dsimp only [b]; field_simp [h1t_pos.ne']
          rw [ha', hb', one_smul]
          dsimp only [z]
          module
        exact smul_right_injective E h1t_pos.ne' h1
      have hconv := hf.2 hzD hy ha_nonneg hb_pos.le hab
      rw [hcomb, hz_eq] at hconv
      simp only [smul_eq_mul] at hconv
      have hmul : b * fTilde β₀ ≤ b * fTilde y := by
        have : a + b = 1 := hab
        nlinarith
      exact le_of_mul_le_mul_left hmul hb_pos
  exact eq_zero_and_mem_argminOn_squaredLoss_of_isLocalMinOn hf hcont hle hβ₀D hloc hnn

end Papers.arxiv_2507_01044

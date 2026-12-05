module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Modulus
public import Papers.arxiv_2512_15467.Defs

/-!
# Moduli of Continuity and Equicontinuity on Compact Spaces

Modulus-of-continuity predicates, connection to the canonical `ContinuousMap.modulusOfContinuity`
carrier, equivalence between Mathlib's `Equicontinuous` and common moduli of continuity on compact
preconnected spaces, and finite-family modulus maxima for Vladimir Müller and Yuri Tomilov,
*On regularity of compressions and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».IsModulusOfContinuity`,
  `Papers.«arxiv-2512.15467».HasModulusOfContinuity`,
  `Papers.«arxiv-2512.15467».HasModulusOfContinuityOn`,
  `Papers.«arxiv-2512.15467».IsEquicontinuousWith`: modulus-of-continuity predicates and API.
- `Papers.«arxiv-2512.15467».isModulusOfContinuity_modulusOfContinuity`,
  `Papers.«arxiv-2512.15467».hasModulusOfContinuity_modulusOfContinuity`: every `γ : C(M, M')` on
  a compact pseudo-metric space admits `ContinuousMap.modulusOfContinuity γ` as a modulus of
  continuity.
- `Papers.«arxiv-2512.15467».equicontinuous_iff_exists_isEquicontinuousWith`: on a compact
  preconnected pseudo-metric space, `Equicontinuous F` is equivalent to the existence of a common
  modulus of continuity.
- `Papers.«arxiv-2512.15467».maxModulus`, `Papers.«arxiv-2512.15467».finsetMaxModulus`,
  `Papers.«arxiv-2512.15467».exists_common_modulus_of_finset_continuousMap`: pairwise and finite
  maxima of moduli of continuity.
- `Papers.«arxiv-2512.15467».not_isModulusOfContinuity_const_one`,
  `Papers.«arxiv-2512.15467».not_isModulusOfContinuity_unitStep`,
  `Papers.«arxiv-2512.15467».isEquicontinuousWith_basisRay_l2`,
  `Papers.«arxiv-2512.15467».not_isEquicontinuousWith_linear_euclideanFinTwo`: positive and
  negative non-vacuity witnesses.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 3 (`lines 581–590`): `IsModulusOfContinuity`, `HasModulusOfContinuity`,
    `HasModulusOfContinuityOn`, `IsEquicontinuousWith`,
    `isModulusOfContinuity_modulusOfContinuity`, `hasModulusOfContinuity_modulusOfContinuity`,
    `equicontinuous_iff_exists_isEquicontinuousWith`, `maxModulus`, `finsetMaxModulus`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2512_15467

section ModuliOfContinuity

/-- A function `δ : ℝ → ℝ` is a *modulus of continuity* if it is nonnegative and nondecreasing on
`[0, ∞)`, satisfies `δ 0 = 0`, and tends to `0` from the right at `0`. -/
def IsModulusOfContinuity (δ : ℝ → ℝ) : Prop :=
  (∀ s ≥ 0, 0 ≤ δ s) ∧ MonotoneOn δ (Set.Ici 0) ∧ δ 0 = 0 ∧
    Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Unfolding lemma for `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def (δ : ℝ → ℝ) :
    IsModulusOfContinuity δ ↔
      (∀ s ≥ 0, 0 ≤ δ s) ∧ MonotoneOn δ (Set.Ici 0) ∧ δ 0 = 0 ∧
        Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

/-- Nonnegativity on `[0, ∞)` for a modulus of continuity. -/
theorem IsModulusOfContinuity.nonneg {δ : ℝ → ℝ} (hδ : IsModulusOfContinuity δ) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ δ s :=
  hδ.1 s hs

/-- Monotonicity on `[0, ∞)` for a modulus of continuity. -/
theorem IsModulusOfContinuity.mono {δ : ℝ → ℝ} (hδ : IsModulusOfContinuity δ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) : δ s₁ ≤ δ s₂ :=
  hδ.2.1 hs₁ (hs₁.trans h) h

/-- A modulus of continuity vanishes at `0`. -/
theorem IsModulusOfContinuity.map_zero {δ : ℝ → ℝ} (hδ : IsModulusOfContinuity δ) : δ 0 = 0 :=
  hδ.2.2.1

/-- Right-hand limit `0` at `0` for a modulus of continuity. -/
theorem IsModulusOfContinuity.tendsto_zero {δ : ℝ → ℝ} (hδ : IsModulusOfContinuity δ) :
    Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  hδ.2.2.2

/-- Right continuity at `0` within `[0, ∞)` for a modulus of continuity. -/
theorem IsModulusOfContinuity.continuousWithinAt_zero {δ : ℝ → ℝ}
    (hδ : IsModulusOfContinuity δ) : ContinuousWithinAt δ (Set.Ici 0) 0 := by
  have hsplit : nhdsWithin (0 : ℝ) (Set.Ici 0) = pure 0 ⊔ nhdsWithin 0 (Set.Ioi 0) := by
    rw [show (Set.Ici (0 : ℝ)) = {0} ∪ Set.Ioi 0 by ext x; simp [le_iff_lt_or_eq, or_comm],
      nhdsWithin_union, nhdsWithin_singleton]
  rw [ContinuousWithinAt, hsplit, hδ.map_zero]
  refine Filter.tendsto_sup.mpr ⟨?_, hδ.tendsto_zero⟩
  simpa [hδ.map_zero] using (tendsto_pure_nhds δ 0)

/-- Epsilon-delta formulation of the right-limit `0` at `0` for a modulus of continuity. -/
theorem IsModulusOfContinuity.exists_pos_lt {δ : ℝ → ℝ} (hδ : IsModulusOfContinuity δ)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ s, 0 ≤ s → s < η → δ s < ε := by
  obtain ⟨η, hη, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hδ.tendsto_zero ε hε
  refine ⟨η, hη, fun s hs0 hsη ↦ ?_⟩
  rcases eq_or_lt_of_le hs0 with rfl | hspos
  · simpa [hδ.map_zero] using hε
  · have hdist := hball hspos (by simpa [Real.dist_eq, abs_of_pos hspos] using hsη)
    simpa [Real.dist_eq, abs_of_nonneg (hδ.nonneg hs0)] using hdist

/-- Composition with `abs` tends to `0` at `0` for a modulus of continuity. -/
theorem IsModulusOfContinuity.tendsto_abs_zero {δ : ℝ → ℝ} (hδ : IsModulusOfContinuity δ) :
    Filter.Tendsto (fun s ↦ δ |s|) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨η, hη, hlt⟩ := hδ.exists_pos_lt hε
  refine ⟨η, hη, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hs ⊢
  rw [abs_of_nonneg (hδ.nonneg (abs_nonneg s))]
  exact hlt |s| (abs_nonneg s) hs

/-- The constant zero function is a modulus of continuity. -/
theorem isModulusOfContinuity_zero : IsModulusOfContinuity (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, rfl, tendsto_const_nhds⟩

/-- The identity function is a modulus of continuity. -/
theorem isModulusOfContinuity_id : IsModulusOfContinuity id :=
  ⟨fun _ hs ↦ hs, fun _ _ _ _ h ↦ h, rfl, continuousWithinAt_id.tendsto⟩

/-- Scaling by a nonnegative constant `C` gives a modulus of continuity `r ↦ C * r`. -/
theorem isModulusOfContinuity_mul_left {C : ℝ} (hC : 0 ≤ C) :
    IsModulusOfContinuity (fun r : ℝ ↦ C * r) := by
  refine ⟨fun s hs ↦ mul_nonneg hC hs, fun s₁ _ s₂ _ h ↦ mul_le_mul_of_nonneg_left h hC,
    mul_zero C, ?_⟩
  have hcont : ContinuousWithinAt (fun r : ℝ ↦ C * r) (Set.Ioi 0) 0 :=
    (continuous_const_mul C).continuousWithinAt
  simpa [ContinuousWithinAt, mul_zero] using hcont.tendsto

section MetricModulus

variable {M M' : Type*} [PseudoMetricSpace M] [PseudoMetricSpace M']

/-- `HasModulusOfContinuity f δ` means `δ` is a modulus of continuity satisfying
`dist (f m) (f m') ≤ δ (dist m m')` for all `m, m' : M`. -/
def HasModulusOfContinuity (f : M → M') (δ : ℝ → ℝ) : Prop :=
  IsModulusOfContinuity δ ∧ ∀ m m' : M, dist (f m) (f m') ≤ δ (dist m m')

/-- Unfolding lemma for `HasModulusOfContinuity`. -/
theorem hasModulusOfContinuity_def (f : M → M') (δ : ℝ → ℝ) :
    HasModulusOfContinuity f δ ↔
      IsModulusOfContinuity δ ∧ ∀ m m' : M, dist (f m) (f m') ≤ δ (dist m m') :=
  Iff.rfl

/-- Extract `IsModulusOfContinuity δ` from `HasModulusOfContinuity f δ`. -/
theorem HasModulusOfContinuity.isModulusOfContinuity {f : M → M'} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuity f δ) : IsModulusOfContinuity δ :=
  h.1

/-- Distance bound from `HasModulusOfContinuity`. -/
theorem HasModulusOfContinuity.dist_le {f : M → M'} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuity f δ) (m m' : M) : dist (f m) (f m') ≤ δ (dist m m') :=
  h.2 m m'

/-- Replacing a modulus of continuity by a pointwise larger modulus preserves
`HasModulusOfContinuity`. -/
theorem HasModulusOfContinuity.of_le {f : M → M'} {δ₁ δ₂ : ℝ → ℝ}
    (h : HasModulusOfContinuity f δ₁) (hδ₂ : IsModulusOfContinuity δ₂)
    (hle : ∀ s ≥ 0, δ₁ s ≤ δ₂ s) : HasModulusOfContinuity f δ₂ :=
  ⟨hδ₂, fun m m' ↦ (h.2 m m').trans (hle _ dist_nonneg)⟩

/-- Any function admitting a modulus of continuity is uniformly continuous. -/
theorem HasModulusOfContinuity.uniformContinuous {f : M → M'} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuity f δ) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨η, hη, hlt⟩ := h.1.exists_pos_lt hε
  exact ⟨η, hη, fun {a b} hab ↦ (h.2 a b).trans_lt (hlt _ dist_nonneg hab)⟩

/-- Any function admitting a modulus of continuity is continuous. -/
theorem HasModulusOfContinuity.continuous {f : M → M'} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuity f δ) : Continuous f :=
  h.uniformContinuous.continuous

/-- On a compact pseudo-metric space `M`, the canonical `ContinuousMap.modulusOfContinuity` of
`γ : C(M, M')` is a modulus of continuity. -/
theorem isModulusOfContinuity_modulusOfContinuity [CompactSpace M] (γ : C(M, M')) :
    IsModulusOfContinuity γ.modulusOfContinuity :=
  ⟨fun s _ ↦ γ.modulusOfContinuity_nonneg s,
    γ.modulusOfContinuity_mono.monotoneOn _,
    γ.modulusOfContinuity_of_nonpos le_rfl,
    γ.tendsto_modulusOfContinuity_nhdsWithin_zero⟩

/-- On a compact pseudo-metric space `M`, every `γ : C(M, M')` admits its canonical
`ContinuousMap.modulusOfContinuity` as a modulus of continuity. -/
theorem hasModulusOfContinuity_modulusOfContinuity [CompactSpace M] (γ : C(M, M')) :
    HasModulusOfContinuity γ γ.modulusOfContinuity :=
  ⟨isModulusOfContinuity_modulusOfContinuity γ,
    fun _ _ ↦ γ.dist_le_modulusOfContinuity dist_nonneg le_rfl⟩

/-- `HasModulusOfContinuityOn f s δ` means `δ` is a modulus of continuity satisfying
`dist (f m) (f m') ≤ δ (dist m m')` for all `m, m' ∈ s`. -/
def HasModulusOfContinuityOn (f : M → M') (s : Set M) (δ : ℝ → ℝ) : Prop :=
  IsModulusOfContinuity δ ∧ ∀ m ∈ s, ∀ m' ∈ s, dist (f m) (f m') ≤ δ (dist m m')

/-- Unfolding lemma for `HasModulusOfContinuityOn`. -/
theorem hasModulusOfContinuityOn_def (f : M → M') (s : Set M) (δ : ℝ → ℝ) :
    HasModulusOfContinuityOn f s δ ↔
      IsModulusOfContinuity δ ∧ ∀ m ∈ s, ∀ m' ∈ s, dist (f m) (f m') ≤ δ (dist m m') :=
  Iff.rfl

/-- Extract `IsModulusOfContinuity δ` from `HasModulusOfContinuityOn f s δ`. -/
theorem HasModulusOfContinuityOn.isModulusOfContinuity {f : M → M'} {s : Set M} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuityOn f s δ) : IsModulusOfContinuity δ :=
  h.1

/-- Distance bound from `HasModulusOfContinuityOn`. -/
theorem HasModulusOfContinuityOn.dist_le {f : M → M'} {s : Set M} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuityOn f s δ) {m m' : M} (hm : m ∈ s) (hm' : m' ∈ s) :
    dist (f m) (f m') ≤ δ (dist m m') :=
  h.2 m hm m' hm'

/-- Restricting `HasModulusOfContinuityOn` to a subset. -/
theorem HasModulusOfContinuityOn.mono {f : M → M'} {s₁ s₂ : Set M} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuityOn f s₂ δ) (hs : s₁ ⊆ s₂) :
    HasModulusOfContinuityOn f s₁ δ :=
  ⟨h.1, fun m hm m' hm' ↦ h.2 m (hs hm) m' (hs hm')⟩

/-- Replacing a modulus by a larger modulus preserves `HasModulusOfContinuityOn`. -/
theorem HasModulusOfContinuityOn.of_le {f : M → M'} {s : Set M} {δ₁ δ₂ : ℝ → ℝ}
    (h : HasModulusOfContinuityOn f s δ₁) (hδ₂ : IsModulusOfContinuity δ₂)
    (hle : ∀ r ≥ 0, δ₁ r ≤ δ₂ r) : HasModulusOfContinuityOn f s δ₂ :=
  ⟨hδ₂, fun m hm m' hm' ↦ (h.2 m hm m' hm').trans (hle _ dist_nonneg)⟩

/-- Any function satisfying `HasModulusOfContinuityOn f s δ` is uniformly continuous on `s`. -/
theorem HasModulusOfContinuityOn.uniformContinuousOn {f : M → M'} {s : Set M} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuityOn f s δ) : UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨η, hη, hlt⟩ := h.1.exists_pos_lt hε
  exact ⟨η, hη, fun a ha b hb hab ↦ (h.2 a ha b hb).trans_lt (hlt _ dist_nonneg hab)⟩

/-- Any function satisfying `HasModulusOfContinuityOn f s δ` is continuous on `s`. -/
theorem HasModulusOfContinuityOn.continuousOn {f : M → M'} {s : Set M} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuityOn f s δ) : ContinuousOn f s :=
  h.uniformContinuousOn.continuousOn

/-- Global modulus of continuity implies modulus on any subset `s`. -/
theorem HasModulusOfContinuity.hasModulusOfContinuityOn {f : M → M'} {δ : ℝ → ℝ}
    (h : HasModulusOfContinuity f δ) (s : Set M) : HasModulusOfContinuityOn f s δ :=
  ⟨h.1, fun m _ m' _ ↦ h.2 m m'⟩

/-- `HasModulusOfContinuityOn` on `Set.univ` is equivalent to `HasModulusOfContinuity`. -/
@[simp, grind =]
theorem hasModulusOfContinuityOn_univ (f : M → M') (δ : ℝ → ℝ) :
    HasModulusOfContinuityOn f Set.univ δ ↔ HasModulusOfContinuity f δ := by
  simp [hasModulusOfContinuityOn_def, hasModulusOfContinuity_def]

/-- Restriction of `HasModulusOfContinuityOn` to the subtype `s`. -/
theorem hasModulusOfContinuityOn_iff_subtype (f : M → M') (s : Set M) (δ : ℝ → ℝ) :
    HasModulusOfContinuityOn f s δ ↔ HasModulusOfContinuity (fun x : s ↦ f x.1) δ := by
  constructor <;> rintro ⟨hδ, h⟩ <;> refine ⟨hδ, ?_⟩
  · exact fun a b ↦ h a.1 a.2 b.1 b.2
  · exact fun a ha b hb ↦ h ⟨a, ha⟩ ⟨b, hb⟩

/-- Any function satisfying `HasLipBoundOn f s C` admits `r ↦ C * r` as a modulus of continuity
on `s`. -/
theorem HasLipBoundOn.hasModulusOfContinuityOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {s : Set ℝ} {C : ℝ} (h : HasLipBoundOn f s C) :
    HasModulusOfContinuityOn f s (fun r ↦ C * r) := by
  refine ⟨isModulusOfContinuity_mul_left h.nonneg, fun t ht t' ht' ↦ ?_⟩
  simpa [dist_eq_norm, Real.dist_eq] using h.norm_sub_le ht' ht

/-- `IsEquicontinuousWith F δ` asserts that `δ` is a common modulus of continuity for every
member `F i` of the family `F : ι → M → M'`. -/
def IsEquicontinuousWith {ι : Type*} (F : ι → M → M') (δ : ℝ → ℝ) : Prop :=
  IsModulusOfContinuity δ ∧ ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ δ (dist m m')

/-- Unfolding lemma for `IsEquicontinuousWith`. -/
theorem isEquicontinuousWith_def {ι : Type*} (F : ι → M → M') (δ : ℝ → ℝ) :
    IsEquicontinuousWith F δ ↔
      IsModulusOfContinuity δ ∧ ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ δ (dist m m') :=
  Iff.rfl

/-- Characterization of `IsEquicontinuousWith` via `HasModulusOfContinuity`. -/
theorem isEquicontinuousWith_iff_forall {ι : Type*} (F : ι → M → M') (δ : ℝ → ℝ) :
    IsEquicontinuousWith F δ ↔
      IsModulusOfContinuity δ ∧ ∀ i : ι, HasModulusOfContinuity (F i) δ :=
  ⟨fun h ↦ ⟨h.1, fun i ↦ ⟨h.1, h.2 i⟩⟩, fun h ↦ ⟨h.1, fun i ↦ (h.2 i).2⟩⟩

/-- Extract `IsModulusOfContinuity δ` from `IsEquicontinuousWith F δ`. -/
theorem IsEquicontinuousWith.isModulusOfContinuity {ι : Type*} {F : ι → M → M'} {δ : ℝ → ℝ}
    (h : IsEquicontinuousWith F δ) : IsModulusOfContinuity δ :=
  h.1

/-- Every component of an `IsEquicontinuousWith F δ` family admits `δ` as modulus of continuity. -/
theorem IsEquicontinuousWith.hasModulusOfContinuity {ι : Type*} {F : ι → M → M'} {δ : ℝ → ℝ}
    (h : IsEquicontinuousWith F δ) (i : ι) : HasModulusOfContinuity (F i) δ :=
  ⟨h.1, h.2 i⟩

/-- Uniform distance bound for an `IsEquicontinuousWith` family. -/
theorem IsEquicontinuousWith.dist_le {ι : Type*} {F : ι → M → M'} {δ : ℝ → ℝ}
    (h : IsEquicontinuousWith F δ) (i : ι) (m m' : M) :
    dist (F i m) (F i m') ≤ δ (dist m m') :=
  h.2 i m m'

/-- Replacing `δ` by a larger modulus preserves `IsEquicontinuousWith`. -/
theorem IsEquicontinuousWith.of_le {ι : Type*} {F : ι → M → M'} {δ₁ δ₂ : ℝ → ℝ}
    (h : IsEquicontinuousWith F δ₁) (hδ₂ : IsModulusOfContinuity δ₂)
    (hle : ∀ s ≥ 0, δ₁ s ≤ δ₂ s) : IsEquicontinuousWith F δ₂ :=
  ⟨hδ₂, fun i m m' ↦ (h.2 i m m').trans (hle _ dist_nonneg)⟩

/-- Any family admitting a common modulus of continuity is uniformly equicontinuous. -/
theorem uniformEquicontinuous_of_isEquicontinuousWith {ι : Type*} {F : ι → M → M'} {δ : ℝ → ℝ}
    (h : IsEquicontinuousWith F δ) : UniformEquicontinuous F :=
  Metric.uniformEquicontinuous_of_continuity_modulus (fun s ↦ δ |s|) h.1.tendsto_abs_zero F
    fun x y i ↦ by simpa [abs_of_nonneg dist_nonneg] using h.2 i x y

/-- Any family admitting a common modulus of continuity is equicontinuous. -/
theorem equicontinuous_of_isEquicontinuousWith {ι : Type*} {F : ι → M → M'} {δ : ℝ → ℝ}
    (h : IsEquicontinuousWith F δ) : Equicontinuous F :=
  (uniformEquicontinuous_of_isEquicontinuousWith h).equicontinuous

private lemma isModulusOfContinuity_sSup_family {ι : Type*} [Nonempty ι] [Nonempty M]
    {F : ι → M → M'} (hU : UniformEquicontinuous F)
    (hbd : ∃ C : ℝ, ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ C) :
    IsEquicontinuousWith F (fun s ↦ sSup
      { r : ℝ | ∃ (i : ι) (m m' : M), dist m m' ≤ s ∧ r = dist (F i m) (F i m') }) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨C, hC⟩ := hbd
  let S : ℝ → Set ℝ := fun s ↦
    { r : ℝ | ∃ (i : ι) (m m' : M), dist m m' ≤ s ∧ r = dist (F i m) (F i m') }
  let δ : ℝ → ℝ := fun s ↦ sSup (S s)
  have hS_ne : ∀ {s : ℝ}, 0 ≤ s → (S s).Nonempty := fun {s} hs ↦
    ⟨0, i₀, m₀, m₀, by simpa using hs, by simp⟩
  have hS_bdd : ∀ s : ℝ, BddAbove (S s) := fun s ↦
    ⟨C, by rintro r ⟨i, m, m', -, rfl⟩; exact hC i m m'⟩
  have hδ_nonneg : ∀ s ≥ 0, 0 ≤ δ s := fun s _ ↦
    Real.sSup_nonneg (by rintro r ⟨_, _, _, -, rfl⟩; exact dist_nonneg)
  have hδ_mono : MonotoneOn δ (Set.Ici 0) := fun s₁ hs₁ s₂ _ hle ↦
    csSup_le_csSup (hS_bdd s₂) (hS_ne hs₁)
      (by rintro r ⟨i, m, m', hm, rfl⟩; exact ⟨i, m, m', hm.trans hle, rfl⟩)
  have hU_dist := Metric.uniformEquicontinuous_iff.mp hU
  have hδ_zero : δ 0 = 0 := by
    refine le_antisymm ?_ (hδ_nonneg 0 le_rfl)
    refine csSup_le (hS_ne le_rfl) ?_
    rintro r ⟨i, m, m', hm, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨η, hη, hstep⟩ := hU_dist ε hε
    exact ((hstep m m' (hm.trans_lt hη) i).le).trans (by linarith)
  have hδ_tendsto : Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hstep⟩ := hU_dist (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun s hs_pos hs_lt ↦ ?_⟩
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs_pos).le
    have hsη : s < η := by
      simpa [Real.dist_eq, abs_of_pos (Set.mem_Ioi.mp hs_pos)] using hs_lt
    have hle : δ s ≤ ε / 2 := csSup_le (hS_ne hs0) (by
      rintro r ⟨i, m, m', hm, rfl⟩
      exact (hstep m m' (hm.trans_lt hsη) i).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nonneg s hs0)]
    linarith
  exact ⟨⟨hδ_nonneg, hδ_mono, hδ_zero, hδ_tendsto⟩,
    fun i m m' ↦ le_csSup (hS_bdd (dist m m')) ⟨i, m, m', le_rfl, rfl⟩⟩

private lemma isEquicontinuousWith_of_uniformEquicontinuous_of_bounded_aux {ι : Type*}
    {F : ι → M → M'} (hU : UniformEquicontinuous F)
    (hbd : ∃ C : ℝ, ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ C) :
    ∃ δ : ℝ → ℝ, IsEquicontinuousWith F δ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ ↦ 0, isModulusOfContinuity_zero, fun i ↦ IsEmpty.elim hι i⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ ↦ 0, isModulusOfContinuity_zero, fun _ m ↦ IsEmpty.elim hM m⟩
  exact ⟨_, isModulusOfContinuity_sSup_family hU hbd⟩

/-- Every uniformly equicontinuous and uniformly bounded family of functions between pseudo-metric
spaces admits a common modulus of continuity. -/
theorem isEquicontinuousWith_of_uniformEquicontinuous_of_bounded {ι : Type*}
    {F : ι → M → M'} (hU : UniformEquicontinuous F)
    (hbd : ∃ C : ℝ, ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ C) :
    ∃ δ : ℝ → ℝ, IsEquicontinuousWith F δ :=
  isEquicontinuousWith_of_uniformEquicontinuous_of_bounded_aux hU hbd

/-- On a compact pseudo-metric space, every equicontinuous and uniformly bounded family admits a
common modulus of continuity. -/
theorem isEquicontinuousWith_of_equicontinuous_of_bounded {ι : Type*} [CompactSpace M]
    {F : ι → M → M'} (hF : Equicontinuous F)
    (hbd : ∃ C : ℝ, ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ C) :
    ∃ δ : ℝ → ℝ, IsEquicontinuousWith F δ :=
  isEquicontinuousWith_of_uniformEquicontinuous_of_bounded_aux
    (uniformEquicontinuous_iff_uniformContinuous.mpr
      (CompactSpace.uniformContinuous_of_continuous (equicontinuous_iff_continuous.mp hF))) hbd

private lemma exists_shorter_fin_chain_of_lt {t : Type*} (r : t → t → Prop) (x₀ x : t)
    {n₀ : ℕ} (c : Fin (n₀ + 1) → t) (hc0 : c 0 = x₀) (hclast : c (Fin.last n₀) = x)
    (hcstep : ∀ j : Fin n₀, r (c j.castSucc) (c j.succ))
    {i j : Fin (n₀ + 1)} (hlt : i.1 < j.1) (hij : c i = c j) :
    ∃ m < n₀, ∃ c' : Fin (m + 1) → t,
      c' 0 = x₀ ∧ c' (Fin.last m) = x ∧ ∀ k : Fin m, r (c' k.castSucc) (c' k.succ) := by
  let d : ℕ := j.1 - i.1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_le : d ≤ n₀ := Nat.le_trans (Nat.sub_le j.1 i.1) (Nat.lt_succ_iff.mp j.2)
  let m : ℕ := n₀ - d
  have hmd : m + d = n₀ := Nat.sub_add_cancel hd_le
  let c' : Fin (m + 1) → t := fun k ↦
    if hk : k.1 ≤ i.1 then c ⟨k.1, by omega⟩ else c ⟨k.1 + d, by omega⟩
  refine ⟨m, Nat.sub_lt_of_pos_le hd_pos hd_le, c', by simp [c', hc0], ?_, fun k ↦ ?_⟩
  · dsimp only [c', Fin.val_last]
    split_ifs with hm_le
    · have hji : j.1 = n₀ := by omega
      have him : i.1 = m := by omega
      have hj_last : j = Fin.last n₀ := Fin.ext hji
      have hi_eq : (⟨m, by omega⟩ : Fin (n₀ + 1)) = i := Fin.ext him.symm
      rw [hi_eq, hij, hj_last, hclast]
    · have hmlast : (⟨m + d, by omega⟩ : Fin (n₀ + 1)) = Fin.last n₀ := Fin.ext hmd
      rw [hmlast, hclast]
  · dsimp only [c', Fin.val_castSucc, Fin.val_succ]
    by_cases hk_lt : k.1 < i.1
    · have hk1 : k.1 ≤ i.1 := hk_lt.le
      have hk2 : k.1 + 1 ≤ i.1 := hk_lt
      simp only [hk1, hk2, ↓reduceDIte]
      exact hcstep ⟨k.1, by omega⟩
    · have hk1_not : ¬ (k.1 + 1 ≤ i.1) := by omega
      by_cases hk_eq : k.1 = i.1
      · have hjn : j.1 < n₀ := by dsimp [d, m] at *; omega
        have hc1 : (if hk : k.1 ≤ i.1 then c ⟨k.1, by omega⟩ else c ⟨k.1 + d, by omega⟩) =
            c (⟨j.1, hjn⟩ : Fin n₀).castSucc := by
          have hi_eq : (⟨k.1, by omega⟩ : Fin (n₀ + 1)) = i := Fin.ext hk_eq
          have hj_eq : (⟨j.1, hjn⟩ : Fin n₀).castSucc = j := Fin.ext rfl
          simpa [hk_eq.le, hi_eq, hj_eq] using hij
        have hc2 : (if hk : k.1 + 1 ≤ i.1 then c ⟨k.1 + 1, by omega⟩
            else c ⟨k.1 + 1 + d, by omega⟩) = c (⟨j.1, hjn⟩ : Fin n₀).succ := by
          simp only [hk1_not, ↓reduceDIte]
          congr 1; ext; dsimp [d]; omega
        rw [hc1, hc2]
        exact hcstep ⟨j.1, hjn⟩
      · have hk0_not : ¬ (k.1 ≤ i.1) := by omega
        simp only [hk0_not, hk1_not, ↓reduceDIte]
        have h1 : (⟨k.1 + d, by omega⟩ : Fin (n₀ + 1)) =
            (⟨k.1 + d, by omega⟩ : Fin n₀).castSucc := rfl
        have h2 : (⟨k.1 + 1 + d, by omega⟩ : Fin (n₀ + 1)) =
            (⟨k.1 + d, by omega⟩ : Fin n₀).succ := by ext; simp; omega
        rw [h1, h2]
        exact hcstep ⟨k.1 + d, by omega⟩

private lemma exists_fin_chain_le_card_of_minimal {t : Type*} [Fintype t]
    (r : t → t → Prop) (x₀ x : t)
    (hex : ∃ n : ℕ, ∃ c : Fin (n + 1) → t,
      c 0 = x₀ ∧ c (Fin.last n) = x ∧ ∀ j : Fin n, r (c j.castSucc) (c j.succ)) :
    ∃ n : ℕ, n + 1 ≤ Fintype.card t ∧ ∃ c : Fin (n + 1) → t,
      c 0 = x₀ ∧ c (Fin.last n) = x ∧ ∀ j : Fin n, r (c j.castSucc) (c j.succ) := by
  classical
  let n₀ : ℕ := Nat.find hex
  obtain ⟨c, hc0, hclast, hcstep⟩ := Nat.find_spec hex
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · obtain ⟨m, hm_lt, hmem⟩ :=
        exists_shorter_fin_chain_of_lt r x₀ x c hc0 hclast hcstep hlt hij
      exact Nat.find_min hex hm_lt hmem
    · obtain ⟨m, hm_lt, hmem⟩ :=
        exists_shorter_fin_chain_of_lt r x₀ x c hc0 hclast hcstep hgt hij.symm
      exact Nat.find_min hex hm_lt hmem
  have hcard : n₀ + 1 ≤ Fintype.card t := by
    rw [← Fintype.card_fin (n₀ + 1)]
    exact Fintype.card_le_of_injective c hinj
  exact ⟨n₀, hcard, c, hc0, hclast, hcstep⟩

private lemma bounded_of_uniformEquicontinuous_compact_preconnected {ι : Type*}
    [CompactSpace M] [PreconnectedSpace M] {F : ι → M → M'} (hU : UniformEquicontinuous F) :
    ∃ C : ℝ, ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ C := by
  classical
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · exact ⟨0, fun _ m ↦ IsEmpty.elim hM m⟩
  obtain ⟨η, hη, hstep⟩ := Metric.uniformEquicontinuous_iff.mp hU 1 zero_lt_one
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ Metric.ball x (η / 4))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith)⟩)
  obtain ⟨x₀, hx₀t, hx₀m₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ m₀))
  let r : t → t → Prop := fun a b ↦
    (Metric.ball (a : M) (η / 4) ∩ Metric.ball (b : M) (η / 4)).Nonempty
  have hr_dist : ∀ a b : t, r a b → dist (a : M) (b : M) < η := by
    rintro a b ⟨z, hza, hzb⟩
    calc dist (a : M) (b : M) ≤ dist (a : M) z + dist z (b : M) := dist_triangle _ _ _
      _ = dist z (a : M) + dist z (b : M) := by rw [dist_comm (a : M) z]
      _ < η / 4 + η / 4 := add_lt_add hza hzb
      _ < η := by linarith
  let R : t → Prop := fun x ↦ ∃ n : ℕ, ∃ c : Fin (n + 1) → t,
    c 0 = ⟨x₀, hx₀t⟩ ∧ c (Fin.last n) = x ∧ ∀ j : Fin n, r (c j.castSucc) (c j.succ)
  have hRx₀ : R ⟨x₀, hx₀t⟩ := ⟨0, fun _ ↦ ⟨x₀, hx₀t⟩, rfl, rfl, fun j ↦ Fin.elim0 j⟩
  let U : Set M := ⋃ x : t, if R x then Metric.ball (x : M) (η / 4) else ∅
  let V : Set M := ⋃ y : t, if R y then ∅ else Metric.ball (y : M) (η / 4)
  have hU_open : IsOpen U := isOpen_iUnion fun x ↦ by
    by_cases hx : R x <;> simp [hx, Metric.isOpen_ball]
  have hV_open : IsOpen V := isOpen_iUnion fun y ↦ by
    by_cases hy : R y <;> simp [hy, Metric.isOpen_ball]
  have hUV_cov : Set.univ ⊆ U ∪ V := fun m hm ↦ by
    obtain ⟨x, hxt, hxm⟩ := Set.mem_iUnion₂.mp (ht hm)
    by_cases hx : R ⟨x, hxt⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨x, hxt⟩, by simp [hx, hxm]⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hxt⟩, by simp [hx, hxm]⟩)
  have hUV_disj : U ∩ V = ∅ := by
    ext m
    simp only [U, V, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
      not_and, not_exists]
    rintro ⟨x, hxm⟩ y hym
    split_ifs at hxm with hx
    · split_ifs at hym with hy
      · exact False.elim hym
      · apply hy
        obtain ⟨n, c, hc0, hclast, hcstep⟩ := hx
        let c' : Fin (n + 2) → t := Fin.snoc c y
        refine ⟨n + 1, c', by simp [c', hc0], by simp [c'], fun j ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [c', Fin.snoc_castSucc, hclast, Fin.succ_last, Fin.snoc_last]
          exact ⟨m, hxm, hym⟩
        · simp only [c']
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hcstep j'
    · exact False.elim hxm
  have hm₀_U : m₀ ∈ U := Set.mem_iUnion.mpr ⟨⟨x₀, hx₀t⟩, by simp [hRx₀, hx₀m₀]⟩
  have hV_empty : V = ∅ := by
    by_contra hVne
    obtain ⟨m₁, hm₁⟩ := Set.nonempty_iff_ne_empty.mpr hVne
    obtain ⟨z, -, hzU, hzV⟩ := isPreconnected_univ U V hU_open hV_open hUV_cov
      ⟨m₀, trivial, hm₀_U⟩ ⟨m₁, trivial, hm₁⟩
    have hmem : z ∈ U ∩ V := ⟨hzU, hzV⟩
    rw [hUV_disj] at hmem
    exact hmem
  have hU_univ : ∀ m : M, m ∈ U := fun m ↦ by
    rcases hUV_cov (Set.mem_univ m) with hmU | hmV
    · exact hmU
    · rw [hV_empty] at hmV; exact False.elim hmV
  refine ⟨2 * (t.card + 2 : ℝ), fun i m m' ↦ ?_⟩
  have hm_bd : ∀ z : M, dist (F i m₀) (F i z) ≤ t.card + 2 := fun z ↦ by
    obtain ⟨x, hzx⟩ := Set.mem_iUnion.mp (hU_univ z)
    by_cases hx : R x
    · simp only [hx, ↓reduceIte] at hzx
      obtain ⟨n, hn_le, c, hc0, hclast, hcstep⟩ :=
        exists_fin_chain_le_card_of_minimal r ⟨x₀, hx₀t⟩ x hx
      have hchain : dist (F i (c 0 : M)) (F i (c (Fin.last n) : M)) ≤ n := by
        have hgen : ∀ k : ℕ, (hk : k ≤ n) →
            dist (F i (c 0 : M)) (F i (c ⟨k, Nat.lt_succ_of_le hk⟩ : M)) ≤ k := fun k ↦ by
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hk_le : k ≤ n := Nat.le_of_succ_le hk
            have h2 : dist (F i (c ⟨k, Nat.lt_succ_of_le hk_le⟩ : M))
                (F i (c ⟨k + 1, Nat.lt_succ_of_le hk⟩ : M)) < 1 :=
              hstep _ _ (hr_dist _ _ (hcstep ⟨k, hk⟩)) i
            calc dist (F i (c 0 : M)) (F i (c ⟨k + 1, Nat.lt_succ_of_le hk⟩ : M))
                ≤ dist (F i (c 0 : M)) (F i (c ⟨k, Nat.lt_succ_of_le hk_le⟩ : M)) +
                    dist (F i (c ⟨k, Nat.lt_succ_of_le hk_le⟩ : M))
                      (F i (c ⟨k + 1, Nat.lt_succ_of_le hk⟩ : M)) := dist_triangle _ _ _
              _ ≤ (k : ℝ) + 1 := add_le_add (ih hk_le) h2.le
              _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        simpa [Fin.last] using hgen n le_rfl
      rw [hc0, hclast] at hchain
      have hstart : dist (F i m₀) (F i x₀) < 1 :=
        hstep m₀ x₀ (by have := Metric.mem_ball.mp hx₀m₀; linarith) i
      have hend : dist (F i (x : M)) (F i z) < 1 :=
        hstep (x : M) z (by have := Metric.mem_ball.mp hzx; rw [dist_comm]; linarith) i
      have hn_card : (n : ℝ) ≤ t.card := by
        exact_mod_cast Nat.le_trans (Nat.le_succ n) (by simpa using hn_le)
      calc dist (F i m₀) (F i z)
          ≤ dist (F i m₀) (F i x₀) + dist (F i x₀) (F i (x : M)) + dist (F i (x : M)) (F i z) :=
            dist_triangle4 _ _ _ _
        _ ≤ 1 + (n : ℝ) + 1 := add_le_add (add_le_add hstart.le hchain) hend.le
        _ ≤ (t.card : ℝ) + 2 := by linarith
    · simp only [hx, ↓reduceIte] at hzx
      exact False.elim hzx
  calc dist (F i m) (F i m')
      ≤ dist (F i m) (F i m₀) + dist (F i m₀) (F i m') := dist_triangle _ _ _
    _ = dist (F i m₀) (F i m) + dist (F i m₀) (F i m') := by rw [dist_comm (F i m) (F i m₀)]
    _ ≤ (t.card + 2 : ℝ) + (t.card + 2 : ℝ) := add_le_add (hm_bd m) (hm_bd m')
    _ = 2 * (t.card + 2 : ℝ) := by ring

/-- On a compact preconnected pseudo-metric space, every equicontinuous family admits a common
modulus of continuity. -/
theorem isEquicontinuousWith_of_equicontinuous {ι : Type*} [CompactSpace M] [PreconnectedSpace M]
    {F : ι → M → M'} (hF : Equicontinuous F) : ∃ δ : ℝ → ℝ, IsEquicontinuousWith F δ := by
  have hU : UniformEquicontinuous F :=
    uniformEquicontinuous_iff_uniformContinuous.mpr
      (CompactSpace.uniformContinuous_of_continuous (equicontinuous_iff_continuous.mp hF))
  exact isEquicontinuousWith_of_uniformEquicontinuous_of_bounded_aux hU
    (bounded_of_uniformEquicontinuous_compact_preconnected hU)

/-- On a compact preconnected pseudo-metric space, `Equicontinuous F` is equivalent to admitting
a common modulus of continuity. -/
theorem equicontinuous_iff_exists_isEquicontinuousWith {ι : Type*} [CompactSpace M]
    [PreconnectedSpace M] (F : ι → M → M') :
    Equicontinuous F ↔ ∃ δ : ℝ → ℝ, IsEquicontinuousWith F δ :=
  ⟨isEquicontinuousWith_of_equicontinuous, fun ⟨_, h⟩ ↦ equicontinuous_of_isEquicontinuousWith h⟩

/-- On a compact pseudo-metric space, a uniformly bounded family is equicontinuous iff it admits
a common modulus of continuity. -/
theorem equicontinuous_iff_exists_isEquicontinuousWith_of_bounded {ι : Type*} [CompactSpace M]
    (F : ι → M → M') (hbd : ∃ C : ℝ, ∀ i : ι, ∀ m m' : M, dist (F i m) (F i m') ≤ C) :
    Equicontinuous F ↔ ∃ δ : ℝ → ℝ, IsEquicontinuousWith F δ :=
  ⟨fun hF ↦ isEquicontinuousWith_of_equicontinuous_of_bounded hF hbd,
    fun ⟨_, h⟩ ↦ equicontinuous_of_isEquicontinuousWith h⟩

end MetricModulus

section MaxModuli

/-- Pointwise maximum of two moduli of continuity `δ₁` and `δ₂`. -/
def maxModulus (δ₁ δ₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  max (δ₁ s) (δ₂ s)

/-- Unfolding lemma for `maxModulus`. -/
theorem maxModulus_def (δ₁ δ₂ : ℝ → ℝ) :
    maxModulus δ₁ δ₂ = fun s ↦ max (δ₁ s) (δ₂ s) :=
  rfl

/-- Evaluation of `maxModulus`. -/
@[simp, grind =]
theorem maxModulus_apply (δ₁ δ₂ : ℝ → ℝ) (s : ℝ) :
    maxModulus δ₁ δ₂ s = max (δ₁ s) (δ₂ s) :=
  rfl

/-- `maxModulus δ₁ δ₂` dominates `δ₁`. -/
theorem le_maxModulus_left (δ₁ δ₂ : ℝ → ℝ) (s : ℝ) : δ₁ s ≤ maxModulus δ₁ δ₂ s :=
  le_max_left _ _

/-- `maxModulus δ₁ δ₂` dominates `δ₂`. -/
theorem le_maxModulus_right (δ₁ δ₂ : ℝ → ℝ) (s : ℝ) : δ₂ s ≤ maxModulus δ₁ δ₂ s :=
  le_max_right _ _

/-- The pointwise maximum of two moduli of continuity is a modulus of continuity. -/
theorem IsModulusOfContinuity.max {δ₁ δ₂ : ℝ → ℝ}
    (h₁ : IsModulusOfContinuity δ₁) (h₂ : IsModulusOfContinuity δ₂) :
    IsModulusOfContinuity (maxModulus δ₁ δ₂) := by
  refine ⟨fun s hs ↦ le_trans (h₁.nonneg hs) (le_max_left _ _), ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ _ hle
    exact max_le_max (h₁.mono hs₁ hle) (h₂.mono hs₁ hle)
  · simp [maxModulus_apply, h₁.map_zero, h₂.map_zero]
  · simpa [maxModulus_def] using h₁.tendsto_zero.max h₂.tendsto_zero

/-- Pointwise maximum of a finite family of functions `δ : ι → ℝ → ℝ` over a `Finset ι`,
defaulting to `0` on the empty `Finset`. -/
def finsetMaxModulus {ι : Type*} (t : Finset ι) (δ : ι → ℝ → ℝ) (s : ℝ) : ℝ :=
  if h : t.Nonempty then t.sup' h (fun i ↦ δ i s) else 0

/-- Unfolding lemma for `finsetMaxModulus`. -/
theorem finsetMaxModulus_def {ι : Type*} (t : Finset ι) (δ : ι → ℝ → ℝ) (s : ℝ) :
    finsetMaxModulus t δ s = if h : t.Nonempty then t.sup' h (fun i ↦ δ i s) else 0 :=
  rfl

/-- On the empty `Finset`, `finsetMaxModulus` evaluates to `0`. -/
@[simp, grind =]
theorem finsetMaxModulus_empty {ι : Type*} (δ : ι → ℝ → ℝ) (s : ℝ) :
    finsetMaxModulus (∅ : Finset ι) δ s = 0 := by
  simp [finsetMaxModulus_def]

/-- On a nonempty `Finset`, `finsetMaxModulus` equals `Finset.sup'`. -/
theorem finsetMaxModulus_nonempty {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    (δ : ι → ℝ → ℝ) (s : ℝ) :
    finsetMaxModulus t δ s = t.sup' ht (fun i ↦ δ i s) := by
  simp [finsetMaxModulus_def, ht]

/-- `finsetMaxModulus t δ` dominates every component `δ i` for `i ∈ t`. -/
theorem le_finsetMaxModulus {ι : Type*} {t : Finset ι} (δ : ι → ℝ → ℝ) {i : ι} (hi : i ∈ t)
    (s : ℝ) : δ i s ≤ finsetMaxModulus t δ s := by
  have ht : t.Nonempty := ⟨i, hi⟩
  rw [finsetMaxModulus_nonempty ht]
  exact Finset.le_sup' (fun j ↦ δ j s) hi

/-- The pointwise maximum over a `Finset` of moduli of continuity is a modulus of continuity. -/
theorem isModulusOfContinuity_finsetMaxModulus {ι : Type*} (t : Finset ι) (δ : ι → ℝ → ℝ)
    (hδ : ∀ i ∈ t, IsModulusOfContinuity (δ i)) :
    IsModulusOfContinuity (finsetMaxModulus t δ) := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [show finsetMaxModulus (∅ : Finset ι) δ = fun _ ↦ 0 from funext (finsetMaxModulus_empty δ)]
    exact isModulusOfContinuity_zero
  | @insert a s has ih =>
    have ha : IsModulusOfContinuity (δ a) := hδ a (Finset.mem_insert_self a s)
    have hs : IsModulusOfContinuity (finsetMaxModulus s δ) :=
      ih fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi)
    by_cases hsne : s.Nonempty
    · have heq : finsetMaxModulus (insert a s) δ = maxModulus (δ a) (finsetMaxModulus s δ) := by
        ext r
        rw [finsetMaxModulus_nonempty (Finset.insert_nonempty a s), Finset.sup'_insert,
          maxModulus_apply, finsetMaxModulus_nonempty hsne]
      rw [heq]
      exact ha.max hs
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      have heq : finsetMaxModulus ({a} : Finset ι) δ = δ a := by
        ext r
        simp [finsetMaxModulus_nonempty (Finset.singleton_nonempty a)]
      simpa [heq] using ha

/-- If `i ∈ t` and `f` admits `δ i` as a modulus of continuity, where every `δ j` (`j ∈ t`) is a
modulus of continuity, then `f` admits `finsetMaxModulus t δ` as a modulus of continuity. -/
theorem hasModulusOfContinuity_finsetMaxModulus {ι M M' : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace M']
    {t : Finset ι} {δ : ι → ℝ → ℝ} (hδ : ∀ j ∈ t, IsModulusOfContinuity (δ j))
    {f : M → M'} {i : ι} (hi : i ∈ t) (hf : HasModulusOfContinuity f (δ i)) :
    HasModulusOfContinuity f (finsetMaxModulus t δ) :=
  hf.of_le (isModulusOfContinuity_finsetMaxModulus t δ hδ)
    fun s _ ↦ le_finsetMaxModulus δ hi s

/-- Any finite family of continuous maps `F : ι → C(M, M')` on a compact pseudo-metric space
admits `finsetMaxModulus t (fun i ↦ (F i).modulusOfContinuity)` as a common modulus of
continuity. -/
theorem exists_common_modulus_of_finset_continuousMap {ι M M' : Type*}
    [PseudoMetricSpace M] [CompactSpace M] [PseudoMetricSpace M']
    (t : Finset ι) (F : ι → C(M, M')) :
    let δ := finsetMaxModulus t (fun i ↦ (F i).modulusOfContinuity)
    IsModulusOfContinuity δ ∧ ∀ i ∈ t, HasModulusOfContinuity (F i) δ := by
  have hmod : ∀ i ∈ t, IsModulusOfContinuity (F i).modulusOfContinuity := fun i _ ↦
    isModulusOfContinuity_modulusOfContinuity (F i)
  exact ⟨isModulusOfContinuity_finsetMaxModulus t _ hmod, fun i hi ↦
    hasModulusOfContinuity_finsetMaxModulus hmod hi
      (hasModulusOfContinuity_modulusOfContinuity (F i))⟩

end MaxModuli

end ModuliOfContinuity

section ModulusWitnesses

/-- Negative witness on `ℝ`: the constant function `1` is not a modulus of continuity. -/
theorem not_isModulusOfContinuity_const_one : ¬ IsModulusOfContinuity (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ by linarith [h.map_zero]

/-- Negative witness on `ℝ`: a monotone nonnegative step function vanishing at `0` need not be a
modulus of continuity because its right-hand limit at `0` fails to be `0`. -/
theorem not_isModulusOfContinuity_unitStep :
    ¬ IsModulusOfContinuity (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else 1) := by
  intro h
  obtain ⟨η, hη, hlt⟩ := h.exists_pos_lt (ε := 1 / 2) (by norm_num)
  have h1 := hlt (min (η / 2) 1) (by positivity) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hpos : 0 < min (η / 2) 1 := by positivity
  simp [not_le.mpr hpos] at h1
  linarith

/-- Positive witness for `IsEquicontinuousWith` on `lp (fun _ : ℕ ↦ ℂ) 2`: the family of
coordinate rays `n ↦ (t ↦ (t : ℂ) • lp.single 2 n 1)` is equicontinuous with modulus `id`. -/
theorem isEquicontinuousWith_basisRay_l2 :
    IsEquicontinuousWith
      (fun (n : ℕ) (t : ℝ) ↦ (t : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) id := by
  refine ⟨isModulusOfContinuity_id, fun n t t' ↦ ?_⟩
  have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ = 1 := by
    simp [lp.norm_single]
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, hsingle, mul_one, id_eq, Real.dist_eq]

/-- Negative witness for `IsEquicontinuousWith` on `EuclideanSpace ℂ (Fin 2)`: the family
`n ↦ (t ↦ (((n : ℝ) * t : ℝ) : ℂ) • EuclideanSpace.single 0 1)` admits no common modulus of
continuity. -/
theorem not_isEquicontinuousWith_linear_euclideanFinTwo :
    ∀ δ : ℝ → ℝ, ¬ IsEquicontinuousWith
      (fun (n : ℕ) (t : ℝ) ↦
        (((n : ℝ) * t : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) δ := by
  intro δ hδ
  obtain ⟨η, hη, hlt⟩ := hδ.isModulusOfContinuity.exists_pos_lt (ε := 1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
  have hn_pos : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 2 / η).trans hn
  let t : ℝ := 1 / (n : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < η := by
    dsimp only [t]
    rw [div_lt_iff₀ hn_pos]
    have hmul := mul_lt_mul_of_pos_right hn hη
    rw [div_mul_cancel₀ _ hη.ne'] at hmul
    linarith
  have hdist := hδ.dist_le n 0 t
  have hsingle : ‖EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) (1 : ℂ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  rw [dist_eq_norm, mul_zero, Complex.ofReal_zero, zero_smul, zero_sub, norm_neg,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, hsingle, mul_one,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) ht_pos.le)] at hdist
  have hnt : (n : ℝ) * t = 1 := by dsimp only [t]; field_simp [hn_pos.ne']
  rw [hnt, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht_pos] at hdist
  have hlt' := hlt t ht_pos.le ht_lt
  linarith

end ModulusWitnesses

end Papers.arxiv_2512_15467

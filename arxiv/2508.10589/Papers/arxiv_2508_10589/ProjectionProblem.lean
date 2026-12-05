module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Gabriele Loli, Marco
   Veneroni, "On the computation of the infinity Wasserstein distance and the Wasserstein
   Projection Problem", arXiv:2508.10589v1, https://arxiv.org/abs/2508.10589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10589.DiscreteTransport

/-!
# The Wasserstein Projection Problem on Discrete Euclidean Spaces

This module formalizes Section 2.3 (The Wasserstein Projection Problem) of Auricchio, Loli, and
Veneroni (*On the computation of the infinity Wasserstein distance and the Wasserstein Projection
Problem*, arXiv:2508.10589v1).

## Main declarations

1. **Wasserstein projection predicate**:
   `IsWassersteinProjection`, `isWassersteinProjection_def`, `isWassersteinProjection_iff`,
   `isWassersteinProjection_ofReal_iff`, `isWassersteinProjection_top_iff`.
2. **Upper-bounded probability sets `K_f`**:
   `upperBoundedProbSet`, `upperBoundedProbSet_def`, `mem_upperBoundedProbSet_iff`,
   `isWeightVec_of_mem_upperBoundedProbSet`, `convex_upperBoundedProbSet`,
   `isClosed_upperBoundedProbSet`, `isCompact_upperBoundedProbSet`,
   `nonempty_upperBoundedProbSet_iff`.
3. **Existence of Wasserstein projections**:
   `exists_isWassersteinProjection_of_isCompact` (existence for all `p ∈ (0, ∞]` on any nonempty
   compact set of weight vectors) and `exists_isWassersteinProjection_upperBoundedProbSet`
   (existence on `K_f` for all `p ∈ [1, ∞]` whenever `IsPosMeasure f` and `1 ≤ posMeasureMass f`).
4. **Three-point non-uniqueness example on `{0, 1, 2}`**:
   `pt1D`, `threePointSet`, `threePointMu`, `threePointBound`, `threePointNu`,
   `threePointNu_mem_upperBoundedProbSet`, `discreteWassersteinPow_threePointMu`,
   `discreteWassersteinPow_threePointMu_threePointNu`,
   `discreteWasserstein_threePointMu_threePointNu`,
   `wassersteinEDist_threePointMu_threePointNu`, `discreteWassersteinInf_threePointMu_threePointNu`,
   `isWassersteinProjection_threePointNu`, `exists_distinct_isWassersteinProjection_threePoint`.

## Source correspondence

- `main.tex` (Section 2.3, lines 834–880):
  - Projection definition (Definition 1 / Eq. (10)), upper-bounded set `K_f` (Eq. (11)),
    closedness/compactness/existence of projections, and the 3-point non-uniqueness example on
    `X = {0, 1, 2}` with `μ = δ_1` and `f = (1 / 2) * (δ_0 + δ_1 + δ_2)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_10589

/-! ### 1. Definition of the Wasserstein Projection Problem -/

section ProjectionDef

variable {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}

/-- A probability vector `ν : ↥X → ℝ` is a **`p`-Wasserstein projection** of `μ` over `K` if
`ν` is a weight vector in `K` minimizing `W_p(μ, ·)` over all weight vectors in `K`. -/
def IsWassersteinProjection (p : ℝ≥0∞) (K : Set (↥X → ℝ)) (μ ν : ↥X → ℝ) : Prop :=
  MeasureTheory.IsWeightVec ν ∧ ν ∈ K ∧
    ∀ ρ ∈ K, MeasureTheory.IsWeightVec ρ →
      TauCeti.wassersteinEDist p (MeasureTheory.finiteProbMeasure Subtype.val μ)
          (MeasureTheory.finiteProbMeasure Subtype.val ν) ≤
        TauCeti.wassersteinEDist p (MeasureTheory.finiteProbMeasure Subtype.val μ)
          (MeasureTheory.finiteProbMeasure Subtype.val ρ)

/-- Definitional equation for `IsWassersteinProjection`. -/
theorem isWassersteinProjection_def (p : ℝ≥0∞) (K : Set (↥X → ℝ)) (μ ν : ↥X → ℝ) :
    IsWassersteinProjection p K μ ν =
      (MeasureTheory.IsWeightVec ν ∧ ν ∈ K ∧
        ∀ ρ ∈ K, MeasureTheory.IsWeightVec ρ →
          TauCeti.wassersteinEDist p (MeasureTheory.finiteProbMeasure Subtype.val μ)
              (MeasureTheory.finiteProbMeasure Subtype.val ν) ≤
            TauCeti.wassersteinEDist p (MeasureTheory.finiteProbMeasure Subtype.val μ)
              (MeasureTheory.finiteProbMeasure Subtype.val ρ)) := rfl

/-- Characterization of `IsWassersteinProjection`. -/
@[simp, grind =]
theorem isWassersteinProjection_iff (p : ℝ≥0∞) (K : Set (↥X → ℝ)) (μ ν : ↥X → ℝ) :
    IsWassersteinProjection p K μ ν ↔
      MeasureTheory.IsWeightVec ν ∧ ν ∈ K ∧
        ∀ ρ ∈ K, MeasureTheory.IsWeightVec ρ →
          TauCeti.wassersteinEDist p (MeasureTheory.finiteProbMeasure Subtype.val μ)
              (MeasureTheory.finiteProbMeasure Subtype.val ν) ≤
            TauCeti.wassersteinEDist p (MeasureTheory.finiteProbMeasure Subtype.val μ)
              (MeasureTheory.finiteProbMeasure Subtype.val ρ) := Iff.rfl

/-- Characterization of `IsWassersteinProjection (ENNReal.ofReal p)` (`0 < p`) via
`discreteWasserstein p`. -/
theorem isWassersteinProjection_ofReal_iff {p : ℝ} (hp : 0 < p) (K : Set (↥X → ℝ))
    {μ ν : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) :
    IsWassersteinProjection (ENNReal.ofReal p) K μ ν ↔
      MeasureTheory.IsWeightVec ν ∧ ν ∈ K ∧
        ∀ ρ ∈ K, MeasureTheory.IsWeightVec ρ →
          discreteWasserstein p Subtype.val Subtype.val μ ν ≤
            discreteWasserstein p Subtype.val Subtype.val μ ρ := by
  rw [isWassersteinProjection_iff]
  refine and_congr_right fun hν ↦ and_congr_right fun _ ↦ forall₃_congr fun ρ _ hρ ↦ ?_
  rw [wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp _ _ hμ hν,
    wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp _ _ hμ hρ,
    ENNReal.ofReal_le_ofReal_iff (discreteWasserstein_nonneg p _ _ μ ρ)]

/-- Characterization of `IsWassersteinProjection ∞` via `discreteWassersteinInf`. -/
theorem isWassersteinProjection_top_iff (K : Set (↥X → ℝ))
    {μ ν : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) :
    IsWassersteinProjection ∞ K μ ν ↔
      MeasureTheory.IsWeightVec ν ∧ ν ∈ K ∧
        ∀ ρ ∈ K, MeasureTheory.IsWeightVec ρ →
          discreteWassersteinInf Subtype.val Subtype.val μ ν ≤
            discreteWassersteinInf Subtype.val Subtype.val μ ρ := by
  rw [isWassersteinProjection_iff]
  refine and_congr_right fun hν ↦ and_congr_right fun _ ↦ forall₃_congr fun ρ _ hρ ↦ ?_
  rw [wassersteinEDist_top_finiteProbMeasure_eq_ofReal _ _ hμ hν,
    wassersteinEDist_top_finiteProbMeasure_eq_ofReal _ _ hμ hρ,
    ENNReal.ofReal_le_ofReal_iff (discreteWassersteinInf_nonneg _ _ μ ρ)]

end ProjectionDef

/-! ### 2. Upper-bounded probability sets K_f -/

section UpperBoundedSet

variable {ι : Type*} [Fintype ι]

/-- The set `K_f = {ρ ∈ \PP(X) | ∀ x, ρ x ≤ f x}` of weight vectors bounded by `f`. -/
def upperBoundedProbSet (f : ι → ℝ) : Set (ι → ℝ) :=
  {ρ | MeasureTheory.IsWeightVec ρ ∧ ∀ i, ρ i ≤ f i}

/-- Definitional equation for `upperBoundedProbSet`. -/
theorem upperBoundedProbSet_def (f : ι → ℝ) :
    upperBoundedProbSet f = {ρ | MeasureTheory.IsWeightVec ρ ∧ ∀ i, ρ i ≤ f i} := rfl

/-- Membership characterization for `upperBoundedProbSet`. -/
@[simp, grind =]
theorem mem_upperBoundedProbSet_iff (f ρ : ι → ℝ) :
    ρ ∈ upperBoundedProbSet f ↔ MeasureTheory.IsWeightVec ρ ∧ ∀ i, ρ i ≤ f i := Iff.rfl

/-- Every element of `upperBoundedProbSet f` is a weight vector. -/
theorem isWeightVec_of_mem_upperBoundedProbSet {f ρ : ι → ℝ} (hρ : ρ ∈ upperBoundedProbSet f) :
    MeasureTheory.IsWeightVec ρ := hρ.1

/-- `upperBoundedProbSet f` is convex. -/
theorem convex_upperBoundedProbSet (f : ι → ℝ) : Convex ℝ (upperBoundedProbSet f) := by
  rintro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hρ₁.1.nonneg i)) (mul_nonneg hb (hρ₂.1.nonneg i)),
    ?_⟩, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hρ₁.1.sum_eq_one, hρ₂.1.sum_eq_one, mul_one, hab]
  · calc
      a * ρ₁ i + b * ρ₂ i ≤ a * f i + b * f i := add_le_add
        (mul_le_mul_of_nonneg_left (hρ₁.2 i) ha) (mul_le_mul_of_nonneg_left (hρ₂.2 i) hb)
      _ = f i := by rw [← add_mul, hab, one_mul]

/-- `upperBoundedProbSet f` is closed in `ι → ℝ`. -/
theorem isClosed_upperBoundedProbSet (f : ι → ℝ) : IsClosed (upperBoundedProbSet f) := by
  have h1 : IsClosed {ρ : ι → ℝ | ∀ i, 0 ≤ ρ i} :=
    (show {ρ : ι → ℝ | ∀ i, 0 ≤ ρ i} = ⋂ i, {ρ | 0 ≤ ρ i} by ext; simp) ▸
      isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {ρ : ι → ℝ | ∑ i, ρ i = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  have h3 : IsClosed {ρ : ι → ℝ | ∀ i, ρ i ≤ f i} :=
    (show {ρ : ι → ℝ | ∀ i, ρ i ≤ f i} = ⋂ i, {ρ | ρ i ≤ f i} by ext; simp) ▸
      isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  rw [show upperBoundedProbSet f =
      {ρ | ∀ i, 0 ≤ ρ i} ∩ ({ρ | ∑ i, ρ i = 1} ∩ {ρ | ∀ i, ρ i ≤ f i}) by
    ext ρ; simp [upperBoundedProbSet_def, MeasureTheory.isWeightVec_iff, and_assoc]]
  exact h1.inter (h2.inter h3)

/-- `upperBoundedProbSet f` is compact in `ι → ℝ`. -/
theorem isCompact_upperBoundedProbSet (f : ι → ℝ) : IsCompact (upperBoundedProbSet f) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_upperBoundedProbSet f) fun _ hρ i _ ↦ ⟨hρ.1.nonneg i, hρ.1.le_one i⟩

/-- `upperBoundedProbSet f` is nonempty iff `f` is a positive measure of total mass at least
`1`. -/
theorem nonempty_upperBoundedProbSet_iff (f : ι → ℝ) :
    (upperBoundedProbSet f).Nonempty ↔ IsPosMeasure f ∧ 1 ≤ posMeasureMass f := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun i ↦ (hρ.1.nonneg i).trans (hρ.2 i), ?_⟩
    rw [posMeasureMass_def, ← hρ.1.sum_eq_one]
    exact Finset.sum_le_sum fun i _ ↦ hρ.2 i
  · rintro ⟨hf, hmass⟩
    let M : ℝ := posMeasureMass f
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hmass
    refine ⟨fun i ↦ f i / M, ⟨fun i ↦ div_nonneg (hf.nonneg i) hMpos.le, ?_⟩,
      fun i ↦ div_le_self (hf.nonneg i) hmass⟩
    rw [← Finset.sum_div, ← posMeasureMass_def]
    exact div_self hMpos.ne'

end UpperBoundedSet

/-! ### 3. Existence of Wasserstein projections -/

section Existence

variable {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}

/-- **Existence of a `W_p`-projection onto any nonempty compact subset of weight vectors** for
every `p ∈ (0, ∞]` (in particular every `p ∈ [1, ∞]`). -/
theorem exists_isWassersteinProjection_of_isCompact {p : ℝ≥0∞} (hp : p ≠ 0)
    {K : Set (↥X → ℝ)} (hne : K.Nonempty) (hc : IsCompact K)
    (hK : ∀ ρ ∈ K, MeasureTheory.IsWeightVec ρ)
    {μ : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) :
    ∃ ν : ↥X → ℝ, IsWassersteinProjection p K μ ν := by
  by_cases htop : p = ∞
  · subst htop; classical
    let V : Set ℝ := (fun ρ ↦ discreteWassersteinInf Subtype.val Subtype.val μ ρ) '' K
    have hVfin : V.Finite := by
      refine (Set.finite_range (fun z : ↥X × ↥X ↦ dist z.1.1 z.2.1)).subset ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteSupDist_eq
        Subtype.val Subtype.val (nonempty_setOf_isDiscreteCoupling hμ (hK ρ hρ))
      obtain ⟨i, j, _, hdist⟩ := exists_dist_eq_discreteSupDist Subtype.val Subtype.val
        (exists_pos_of_isDiscreteCoupling hμ hW)
      exact ⟨(i, j), hdist.symm.trans hWeq⟩
    obtain ⟨ρ₀, hρ₀⟩ := hne
    have hVne : hVfin.toFinset.Nonempty :=
      ⟨discreteWassersteinInf Subtype.val Subtype.val μ ρ₀, hVfin.mem_toFinset.2 ⟨ρ₀, hρ₀, rfl⟩⟩
    obtain ⟨ν, hνK, hνeq⟩ := hVfin.mem_toFinset.1 (Finset.min'_mem _ hVne)
    dsimp only at hνeq
    refine ⟨ν, (isWassersteinProjection_top_iff K hμ).2 ⟨hK ν hνK, hνK, fun ρ hρ _ ↦ ?_⟩⟩
    rw [hνeq]
    exact Finset.min'_le hVfin.toFinset _ (hVfin.mem_toFinset.2 ⟨ρ, hρ, rfl⟩)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp htop
    let Ω : Set ((↥X → ℝ) × (↥X → ↥X → ℝ)) :=
      {z | z.1 ∈ K ∧ MeasureTheory.IsDiscreteCoupling μ z.1 z.2}
    have hΩne : Ω.Nonempty := by
      obtain ⟨ρ₀, hρ₀⟩ := hne
      exact ⟨(ρ₀, fun i j ↦ μ i * ρ₀ j), hρ₀, MeasureTheory.isDiscreteCoupling_mul hμ (hK ρ₀ hρ₀)⟩
    have hΩcompact : IsCompact Ω := by
      have hbox : IsCompact (K ×ˢ Set.univ.pi fun _ : ↥X ↦ Set.univ.pi fun _ : ↥X ↦
          Set.Icc (0 : ℝ) 1) :=
        hc.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
      have hK1 : IsClosed {z : (↥X → ℝ) × (↥X → ↥X → ℝ) | z.1 ∈ K} :=
        hc.isClosed.preimage continuous_fst
      have h2 : IsClosed {z : (↥X → ℝ) × (↥X → ↥X → ℝ) | ∀ i j, 0 ≤ z.2 i j} :=
        (show {z : (↥X → ℝ) × (↥X → ↥X → ℝ) | ∀ i j, 0 ≤ z.2 i j} =
            ⋂ i, ⋂ j, {z | 0 ≤ z.2 i j} by ext; simp) ▸
          isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
            ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
      have h3 : IsClosed {z : (↥X → ℝ) × (↥X → ↥X → ℝ) | ∀ i, ∑ j, z.2 i j = μ i} :=
        (show {z : (↥X → ℝ) × (↥X → ↥X → ℝ) | ∀ i, ∑ j, z.2 i j = μ i} =
            ⋂ i, {z | ∑ j, z.2 i j = μ i} by ext; simp) ▸
          isClosed_iInter fun i ↦ isClosed_eq (continuous_finsetSum Finset.univ fun j _ ↦
            (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)) continuous_const
      have h4 : IsClosed {z : (↥X → ℝ) × (↥X → ↥X → ℝ) | ∀ j, ∑ i, z.2 i j = z.1 j} :=
        (show {z : (↥X → ℝ) × (↥X → ↥X → ℝ) | ∀ j, ∑ i, z.2 i j = z.1 j} =
            ⋂ j, {z | ∑ i, z.2 i j = z.1 j} by ext; simp) ▸
          isClosed_iInter fun j ↦ isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
            ((continuous_apply j).comp continuous_fst)
      have hclosed : IsClosed Ω := by
        rw [show Ω = {z | z.1 ∈ K} ∩ ({z | ∀ i j, 0 ≤ z.2 i j} ∩
            ({z | ∀ i, ∑ j, z.2 i j = μ i} ∩ {z | ∀ j, ∑ i, z.2 i j = z.1 j})) by
          ext z; simp [Ω, MeasureTheory.isDiscreteCoupling_iff]]
        exact hK1.inter (h2.inter (h3.inter h4))
      exact hbox.of_isClosed_subset hclosed fun z hz ↦
        ⟨hz.1, fun i _ j _ ↦ ⟨hz.2.nonneg i j, (hz.2.le_left i j).trans (hμ.le_one i)⟩⟩
    have hcont : Continuous fun z : (↥X → ℝ) × (↥X → ↥X → ℝ) ↦
        discreteTransportCostP p.toReal Subtype.val Subtype.val z.2 :=
      (continuous_discreteTransportCostP p.toReal Subtype.val Subtype.val).comp continuous_snd
    obtain ⟨⟨ν, W₀⟩, hmem, hmin⟩ := hΩcompact.exists_isMinOn hΩne hcont.continuousOn
    refine ⟨ν, ?_⟩
    rw [← ENNReal.ofReal_toReal htop, isWassersteinProjection_ofReal_iff hpr K hμ]
    refine ⟨hK ν hmem.1, hmem.1, fun ρ hρ _ ↦ ?_⟩
    obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteTransportCostP_eq
      p.toReal Subtype.val Subtype.val (nonempty_setOf_isDiscreteCoupling hμ (hK ρ hρ))
    calc
      discreteWasserstein p.toReal Subtype.val Subtype.val μ ν
          ≤ discreteTransportCostP p.toReal Subtype.val Subtype.val W₀ ^ (1 / p.toReal) :=
            discreteWasserstein_le_rpow_of_isDiscreteCoupling hpr _ _ hmem.2
      _ ≤ discreteTransportCostP p.toReal Subtype.val Subtype.val W ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (discreteTransportCostP_nonneg _ _ _ hmem.2.nonneg)
              (isMinOn_iff.1 hmin (ρ, W) ⟨hρ, hW⟩) (one_div_nonneg.2 hpr.le)
      _ = discreteWasserstein p.toReal Subtype.val Subtype.val μ ρ := by
            rw [hWeq, discreteWasserstein_def]

/-- **Existence of a `W_p`-projection onto `K_f = upperBoundedProbSet f`** for any
`p ∈ [1, ∞]`, any probability vector `μ`, and any positive measure `f` with `1 ≤ |f|_X`. -/
theorem exists_isWassersteinProjection_upperBoundedProbSet {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ f : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f) :
    ∃ ν : ↥X → ℝ, IsWassersteinProjection p (upperBoundedProbSet f) μ ν :=
  exists_isWassersteinProjection_of_isCompact (zero_lt_one.trans_le hp).ne'
    ((nonempty_upperBoundedProbSet_iff f).2 ⟨hf, hmass⟩)
    (isCompact_upperBoundedProbSet f) (fun _ hρ ↦ hρ.1) hμ

end Existence

/-! ### 4. Three-point non-uniqueness example -/

section ThreePointExample

/-- Embedding `r ↦ (r : ℝ)` into `EuclideanSpace ℝ (Fin 1)`. -/
def pt1D (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

/-- Evaluation of `pt1D r` at its sole coordinate `0`. -/
@[simp, grind =]
theorem pt1D_apply (r : ℝ) (i : Fin 1) : pt1D r i = r := rfl

/-- `pt1D` is injective. -/
theorem pt1D_injective : Function.Injective pt1D := fun _ _ h ↦ by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h

/-- Distance between `pt1D a` and `pt1D b` equals `|a - b|`. -/
@[simp, grind =]
theorem dist_pt1D (a b : ℝ) : dist (pt1D a) (pt1D b) = |a - b| := by
  rw [euclideanDist_eq_sqrt_sum]; simp [Real.sqrt_sq_eq_abs]

/-- The three-point support set `{0, 1, 2} ⊂ ℝ` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def threePointSet : Finset (EuclideanSpace ℝ (Fin 1)) := {pt1D 0, pt1D 1, pt1D 2}

/-- Membership of `pt1D 0` in `threePointSet`. -/
theorem pt1D_zero_mem : pt1D 0 ∈ threePointSet := by simp [threePointSet]

/-- Membership of `pt1D 1` in `threePointSet`. -/
theorem pt1D_one_mem : pt1D 1 ∈ threePointSet := by simp [threePointSet]

/-- Membership of `pt1D 2` in `threePointSet`. -/
theorem pt1D_two_mem : pt1D 2 ∈ threePointSet := by simp [threePointSet]

private lemma pt1D_zero_ne_one : pt1D 0 ≠ pt1D 1 :=
  fun h ↦ by have := pt1D_injective h; norm_num at this

private lemma pt1D_zero_ne_two : pt1D 0 ≠ pt1D 2 :=
  fun h ↦ by have := pt1D_injective h; norm_num at this

private lemma pt1D_one_ne_two : pt1D 1 ≠ pt1D 2 :=
  fun h ↦ by have := pt1D_injective h; norm_num at this

private def threePointEquiv : Fin 3 ≃ ↥threePointSet where
  toFun
    | 0 => ⟨pt1D 0, pt1D_zero_mem⟩
    | 1 => ⟨pt1D 1, pt1D_one_mem⟩
    | 2 => ⟨pt1D 2, pt1D_two_mem⟩
  invFun x := if x.1 = pt1D 0 then 0 else if x.1 = pt1D 1 then 1 else 2
  left_inv i := by
    fin_cases i <;> simp [pt1D_zero_ne_one.symm, pt1D_zero_ne_two.symm, pt1D_one_ne_two.symm]
  right_inv x := by
    rcases x with ⟨v, hv⟩
    simp only [threePointSet, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;>
      simp [pt1D_zero_ne_one.symm, pt1D_zero_ne_two.symm, pt1D_one_ne_two.symm]

private lemma sum_threePointSet (g : ↥threePointSet → ℝ) :
    ∑ x : ↥threePointSet, g x =
      g ⟨pt1D 0, pt1D_zero_mem⟩ + g ⟨pt1D 1, pt1D_one_mem⟩ + g ⟨pt1D 2, pt1D_two_mem⟩ := by
  rw [← Fintype.sum_equiv threePointEquiv _ g (fun _ ↦ rfl), Fin.sum_univ_three]
  simp [threePointEquiv, add_assoc]

/-- The source Dirac measure `μ = δ_1` on `threePointSet = {0, 1, 2}`. -/
def threePointMu (x : ↥threePointSet) : ℝ := if x.1 = pt1D 1 then 1 else 0

/-- Definitional equation for `threePointMu`. -/
theorem threePointMu_def (x : ↥threePointSet) :
    threePointMu x = if x.1 = pt1D 1 then 1 else 0 := rfl

/-- `threePointMu` is a probability weight vector. -/
theorem isWeightVec_threePointMu : MeasureTheory.IsWeightVec threePointMu := by
  refine ⟨fun x ↦ by rw [threePointMu_def]; split_ifs <;> norm_num, ?_⟩
  rw [sum_threePointSet]
  simp [threePointMu_def, pt1D_zero_ne_one, pt1D_one_ne_two.symm]

/-- The uniform upper bound `f = (1 / 2) * (δ_0 + δ_1 + δ_2)` on `threePointSet = {0, 1, 2}`. -/
def threePointBound (_ : ↥threePointSet) : ℝ := 1 / 2

/-- Definitional equation for `threePointBound`. -/
theorem threePointBound_def (x : ↥threePointSet) : threePointBound x = 1 / 2 := rfl

/-- `threePointBound` is a positive measure. -/
theorem isPosMeasure_threePointBound : IsPosMeasure threePointBound := fun _ ↦ by
  rw [threePointBound_def]; norm_num

/-- `threePointBound` has total mass `3 / 2 ≥ 1`. -/
theorem posMeasureMass_threePointBound : posMeasureMass threePointBound = 3 / 2 := by
  rw [posMeasureMass_def, sum_threePointSet]; simp [threePointBound_def]; norm_num

/-- The one-parameter family `ν_t = (1 / 2) * (t δ_0 + δ_1 + (1 - t) δ_2)` on `threePointSet`. -/
def threePointNu (t : ℝ) (x : ↥threePointSet) : ℝ :=
  if x.1 = pt1D 0 then t / 2 else if x.1 = pt1D 1 then 1 / 2 else (1 - t) / 2

/-- Definitional equation for `threePointNu`. -/
theorem threePointNu_def (t : ℝ) (x : ↥threePointSet) :
    threePointNu t x =
      if x.1 = pt1D 0 then t / 2 else if x.1 = pt1D 1 then 1 / 2 else (1 - t) / 2 := rfl

/-- For `t ∈ [0, 1]`, `threePointNu t` lies in `upperBoundedProbSet threePointBound`. -/
theorem threePointNu_mem_upperBoundedProbSet {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    threePointNu t ∈ upperBoundedProbSet threePointBound := by
  rcases ht with ⟨ht0, ht1⟩
  refine ⟨⟨fun x ↦ by rw [threePointNu_def]; split_ifs <;> linarith, ?_⟩,
    fun x ↦ by rw [threePointNu_def, threePointBound_def]; split_ifs <;> linarith⟩
  rw [sum_threePointSet]
  simp only [threePointNu_def, pt1D_zero_ne_one.symm, pt1D_zero_ne_two.symm,
    pt1D_one_ne_two.symm, ↓reduceIte]
  linarith

private lemma threePointMu_coupling_eq {ρ : ↥threePointSet → ℝ}
    {W : ↥threePointSet → ↥threePointSet → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling threePointMu ρ W) (y : ↥threePointSet) :
    W ⟨pt1D 0, pt1D_zero_mem⟩ y = 0 ∧ W ⟨pt1D 2, pt1D_two_mem⟩ y = 0 ∧
      W ⟨pt1D 1, pt1D_one_mem⟩ y = ρ y := by
  have h0 : W ⟨pt1D 0, pt1D_zero_mem⟩ y = 0 := by
    have hle := hW.le_left ⟨pt1D 0, pt1D_zero_mem⟩ y
    simp only [threePointMu_def, pt1D_zero_ne_one, ↓reduceIte] at hle
    exact le_antisymm hle (hW.nonneg _ _)
  have h2 : W ⟨pt1D 2, pt1D_two_mem⟩ y = 0 := by
    have hle := hW.le_left ⟨pt1D 2, pt1D_two_mem⟩ y
    simp only [threePointMu_def, pt1D_one_ne_two.symm, ↓reduceIte] at hle
    exact le_antisymm hle (hW.nonneg _ _)
  have h1 : W ⟨pt1D 1, pt1D_one_mem⟩ y = ρ y := by
    have hcol := hW.sum_fst y; rw [sum_threePointSet] at hcol; simpa [h0, h2] using hcol
  exact ⟨h0, h2, h1⟩

/-- For `0 < p` and any weight vector `ρ` on `threePointSet`,
`W_p(threePointMu, ρ)^p = ρ(0) + ρ(2) = 1 - ρ(1)`. -/
theorem discreteWassersteinPow_threePointMu {p : ℝ} (hp : 0 < p)
    {ρ : ↥threePointSet → ℝ} (hρ : MeasureTheory.IsWeightVec ρ) :
    discreteWassersteinPow p Subtype.val Subtype.val threePointMu ρ =
      ρ ⟨pt1D 0, pt1D_zero_mem⟩ + ρ ⟨pt1D 2, pt1D_two_mem⟩ := by
  obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteTransportCostP_eq
    p Subtype.val Subtype.val (nonempty_setOf_isDiscreteCoupling isWeightVec_threePointMu hρ)
  have h0 : ∀ y, W ⟨pt1D 0, pt1D_zero_mem⟩ y = 0 := fun y ↦ (threePointMu_coupling_eq hW y).1
  have h2 : ∀ y, W ⟨pt1D 2, pt1D_two_mem⟩ y = 0 := fun y ↦ (threePointMu_coupling_eq hW y).2.1
  have h1 : ∀ y, W ⟨pt1D 1, pt1D_one_mem⟩ y = ρ y := fun y ↦ (threePointMu_coupling_eq hW y).2.2
  rw [← hWeq, discreteTransportCostP_eq_sum, sum_threePointSet]
  simp only [sum_threePointSet, h0, h2, h1, mul_zero, add_zero, zero_add, dist_pt1D]
  norm_num [Real.zero_rpow hp.ne']

/-- For `0 < p` and `t ∈ [0, 1]`, `W_p(threePointMu, threePointNu t)^p = 1 / 2`. -/
theorem discreteWassersteinPow_threePointMu_threePointNu {p : ℝ} (hp : 0 < p)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    discreteWassersteinPow p Subtype.val Subtype.val threePointMu (threePointNu t) = 1 / 2 := by
  rw [discreteWassersteinPow_threePointMu hp (threePointNu_mem_upperBoundedProbSet ht).1]
  simp only [threePointNu_def, pt1D_zero_ne_two.symm, pt1D_one_ne_two.symm, ↓reduceIte]
  linarith

/-- For `0 < p` and `t ∈ [0, 1]`, `W_p(threePointMu, threePointNu t) = 2 ^ (-(1 / p))`. -/
theorem discreteWasserstein_threePointMu_threePointNu {p : ℝ} (hp : 0 < p)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    discreteWasserstein p Subtype.val Subtype.val threePointMu (threePointNu t) =
      (2 : ℝ) ^ (-(1 / p)) := by
  rw [discreteWasserstein_def, discreteWassersteinPow_threePointMu_threePointNu hp ht,
    one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

/-- Exact `TauCeti.wassersteinEDist` formula for `threePointMu` and `threePointNu t` at finite
exponents `0 < p`. -/
theorem wassersteinEDist_threePointMu_threePointNu {p : ℝ} (hp : 0 < p)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure Subtype.val threePointMu)
        (MeasureTheory.finiteProbMeasure Subtype.val (threePointNu t)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 / p))) := by
  rw [wassersteinEDist_finiteProbMeasure_eq_ofReal_discreteWasserstein hp Subtype.val Subtype.val
    isWeightVec_threePointMu (threePointNu_mem_upperBoundedProbSet ht).1,
    discreteWasserstein_threePointMu_threePointNu hp ht]

private lemma discreteSupDist_threePoint_ge_one {ρ : ↥threePointSet → ℝ}
    {W : ↥threePointSet → ↥threePointSet → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling threePointMu ρ W)
    (hbound : ρ ⟨pt1D 0, pt1D_zero_mem⟩ + ρ ⟨pt1D 2, pt1D_two_mem⟩ ≥ 1 / 2) :
    1 ≤ discreteSupDist Subtype.val Subtype.val W := by
  have h10 := (threePointMu_coupling_eq hW ⟨pt1D 0, pt1D_zero_mem⟩).2.2
  have h12 := (threePointMu_coupling_eq hW ⟨pt1D 2, pt1D_two_mem⟩).2.2
  by_cases hpos0 : 0 < W ⟨pt1D 1, pt1D_one_mem⟩ ⟨pt1D 0, pt1D_zero_mem⟩
  · have h := dist_le_discreteSupDist (x := Subtype.val) (y := Subtype.val) hpos0
    norm_num [dist_pt1D] at h; exact h
  · have hpos2 : 0 < W ⟨pt1D 1, pt1D_one_mem⟩ ⟨pt1D 2, pt1D_two_mem⟩ := by
      have hle0 := not_lt.1 hpos0
      have hnn0 := hW.nonneg ⟨pt1D 1, pt1D_one_mem⟩ ⟨pt1D 0, pt1D_zero_mem⟩
      linarith
    have h := dist_le_discreteSupDist (x := Subtype.val) (y := Subtype.val) hpos2
    norm_num [dist_pt1D] at h; exact h

/-- For `t ∈ [0, 1]`, `W_∞(threePointMu, threePointNu t) = 1`. -/
theorem discreteWassersteinInf_threePointMu_threePointNu
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    discreteWassersteinInf Subtype.val Subtype.val threePointMu (threePointNu t) = 1 := by
  have hnu := (threePointNu_mem_upperBoundedProbSet ht).1
  obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteSupDist_eq Subtype.val Subtype.val
    (nonempty_setOf_isDiscreteCoupling isWeightVec_threePointMu hnu)
  rw [← hWeq]
  refine le_antisymm ?_ (discreteSupDist_threePoint_ge_one hW (by
    simp only [threePointNu_def, ↓reduceIte, pt1D_zero_ne_two.symm, pt1D_one_ne_two.symm]
    linarith))
  obtain ⟨i, j, hij, heq⟩ := exists_dist_eq_discreteSupDist Subtype.val Subtype.val
    (exists_pos_of_isDiscreteCoupling isWeightVec_threePointMu hW)
  rw [heq]
  rcases (by simpa [threePointSet] using i.2 :
      i.1 = pt1D 0 ∨ i.1 = pt1D 1 ∨ i.1 = pt1D 2) with hi | hi | hi
  · rw [show i = ⟨pt1D 0, pt1D_zero_mem⟩ from Subtype.ext hi] at hij
    rw [(threePointMu_coupling_eq hW j).1] at hij; exact absurd hij (lt_irrefl 0)
  · rcases (by simpa [threePointSet] using j.2 :
        j.1 = pt1D 0 ∨ j.1 = pt1D 1 ∨ j.1 = pt1D 2) with hj | hj | hj <;>
      simp [hi, hj, dist_pt1D]; norm_num
  · rw [show i = ⟨pt1D 2, pt1D_two_mem⟩ from Subtype.ext hi] at hij
    rw [(threePointMu_coupling_eq hW j).2.1] at hij; exact absurd hij (lt_irrefl 0)

/-- **Every `threePointNu t` (`t ∈ [0, 1]`) is a `W_p`-projection of `threePointMu` onto
`upperBoundedProbSet threePointBound`** for all `p ∈ [1, ∞]` (in fact all `p ≠ 0`). -/
theorem isWassersteinProjection_threePointNu {p : ℝ≥0∞} (hp : p ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsWassersteinProjection p (upperBoundedProbSet threePointBound)
      threePointMu (threePointNu t) := by
  have hnu_mem := threePointNu_mem_upperBoundedProbSet ht
  by_cases htop : p = ∞
  · subst htop
    rw [isWassersteinProjection_top_iff _ isWeightVec_threePointMu]
    refine ⟨hnu_mem.1, hnu_mem, fun ρ hρ _ ↦ ?_⟩
    rw [discreteWassersteinInf_threePointMu_threePointNu ht]
    obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteSupDist_eq Subtype.val Subtype.val
      (nonempty_setOf_isDiscreteCoupling isWeightVec_threePointMu hρ.1)
    rw [← hWeq]
    have hsum1 : ρ ⟨pt1D 0, pt1D_zero_mem⟩ + ρ ⟨pt1D 1, pt1D_one_mem⟩ +
        ρ ⟨pt1D 2, pt1D_two_mem⟩ = 1 := by rw [← sum_threePointSet]; exact hρ.1.sum_eq_one
    have hbound1 : ρ ⟨pt1D 1, pt1D_one_mem⟩ ≤ 1 / 2 := hρ.2 ⟨pt1D 1, pt1D_one_mem⟩
    exact discreteSupDist_threePoint_ge_one hW (by linarith)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [← ENNReal.ofReal_toReal htop,
      isWassersteinProjection_ofReal_iff hpr _ isWeightVec_threePointMu]
    refine ⟨hnu_mem.1, hnu_mem, fun ρ hρ _ ↦ ?_⟩
    refine Real.rpow_le_rpow (discreteWassersteinPow_nonneg _ _ _ _ _) ?_ (one_div_nonneg.2 hpr.le)
    rw [discreteWassersteinPow_threePointMu_threePointNu hpr ht,
      discreteWassersteinPow_threePointMu hpr hρ.1]
    have hsum1 : ρ ⟨pt1D 0, pt1D_zero_mem⟩ + ρ ⟨pt1D 1, pt1D_one_mem⟩ +
        ρ ⟨pt1D 2, pt1D_two_mem⟩ = 1 := by rw [← sum_threePointSet]; exact hρ.1.sum_eq_one
    have hbound1 : ρ ⟨pt1D 1, pt1D_one_mem⟩ ≤ 1 / 2 := hρ.2 ⟨pt1D 1, pt1D_one_mem⟩
    linarith

/-- The family `t ↦ threePointNu t` is injective on `ℝ`. -/
theorem threePointNu_injective : Function.Injective threePointNu := by
  intro t₁ t₂ h
  have hev := congrFun h ⟨pt1D 0, pt1D_zero_mem⟩
  simp only [threePointNu_def, ↓reduceIte] at hev
  linarith

/-- In particular, `threePointNu 0 ≠ threePointNu 1`. -/
theorem threePointNu_zero_ne_one : threePointNu 0 ≠ threePointNu 1 :=
  fun h ↦ by have := threePointNu_injective h; norm_num at this

/-- **Non-uniqueness of the Wasserstein projection.** For every `p ∈ [1, ∞]` (in fact every
`p ≠ 0`), `threePointMu` admits two distinct `W_p`-projections onto
`upperBoundedProbSet threePointBound`. -/
theorem exists_distinct_isWassersteinProjection_threePoint {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ ν₁ ν₂ : ↥threePointSet → ℝ, ν₁ ≠ ν₂ ∧
      IsWassersteinProjection p (upperBoundedProbSet threePointBound) threePointMu ν₁ ∧
      IsWassersteinProjection p (upperBoundedProbSet threePointBound) threePointMu ν₂ :=
  ⟨threePointNu 0, threePointNu 1, threePointNu_zero_ne_one,
    isWassersteinProjection_threePointNu hp ⟨le_rfl, zero_le_one⟩,
    isWassersteinProjection_threePointNu hp ⟨zero_le_one, le_rfl⟩⟩

end ThreePointExample

end Papers.arxiv_2508_10589

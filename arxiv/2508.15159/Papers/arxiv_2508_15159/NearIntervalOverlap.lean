module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ramabadran, Johannes van Vliet,
   "Spectrality of Product Sets with a Perturbed Interval Factor", arXiv:2508.15159,
   https://arxiv.org/abs/2508.15159. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.TranslationalTiling.PackingTilingEquiv
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Near-Interval Overlap, 1D Tiling Rigidity, and Sharpness at L = 3/2

One-dimensional translational tiling and spectrality bridges to `EuclideanSpace ℝ (Fin 1)`,
together with the near-interval overlap lemma, tiling rigidity theorem, and optimal length
bound counterexample from Ramabadran and van Vliet (2025):

1. **1D ↔ `Fin 1` embeddings and bridges**: `finOne`, `finOneMeasEquiv`,
   `IsTranslationalTileByReal`, `IsTranslationalTileReal`, `IsSpectralSetReal`,
   `IsSpectrumOfReal`, Fourier transform identification (`fourierMeasure_restrict_image_finOne`),
   and Parseval / orthogonality characterizations.
2. **Overlap lemma (`lemma_2_1`)**: if $E \subseteq [0, 3/2 - \varepsilon]$ is measurable with
   measure $1$ and $0 \le t < 1$, then $m(E \cap (E + t)) > 0$.
3. **Lattice tiling rigidity (`thm_KL_a`, `thm_KL_a_byReal`)**: any $1$-level a.e. tiling of
   $\mathbb{R}$ by such $E$ along a set $\Lambda$ with $0 \in \Lambda$ forces
   $\Lambda = \mathbb{Z}$ (and discreteness of $\Lambda$ unconditionally).
4. **Sharpness counterexample (`sharpExampleSet`, `sharpExampleLambda`,
   `sharpExample_properties`)**: at $L = 3/2$, the set $[0, 1/2) \cup [1, 3/2]$ both tiles
   $\mathbb{R}$ by and has spectrum $\{0, 1/2\} + 2\mathbb{Z} \neq \mathbb{Z}$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_15159

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Real FourierTransform InnerProductSpace RealInnerProductSpace

/-! ### 1. 1D ↔ `Fin 1` Embeddings & Bridges -/

section FinOneBridges

/-- Canonical embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def finOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

/-- Definitional equality for `finOne`. -/
theorem finOne_def : finOne = fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by rfl

@[simp]
theorem finOne_apply (t : ℝ) (i : Fin 1) : finOne t i = t := by rfl

@[simp]
theorem finOne_zero : finOne 0 = 0 := by
  ext i; simp

theorem finOne_add (a b : ℝ) : finOne (a + b) = finOne a + finOne b := by
  ext i; simp

theorem finOne_neg (a : ℝ) : finOne (-a) = -finOne a := by
  ext i; simp

theorem finOne_sub (a b : ℝ) : finOne (a - b) = finOne a - finOne b := by
  ext i; simp

theorem finOne_injective : Function.Injective finOne :=
  fun _ _ h ↦ congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) h

@[simp]
theorem finOne_inj {a b : ℝ} : finOne a = finOne b ↔ a = b :=
  finOne_injective.eq_iff

@[simp]
theorem finOne_coord_zero (x : EuclideanSpace ℝ (Fin 1)) : finOne (x 0) = x := by
  ext i; fin_cases i; rfl

/-- Measurable equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- Definitional equality for `finOneMeasEquiv`. -/
theorem finOneMeasEquiv_def :
    finOneMeasEquiv =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
  rfl

@[simp]
theorem finOneMeasEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneMeasEquiv x = x 0 := by rfl

@[simp]
theorem finOneMeasEquiv_symm_apply (t : ℝ) : finOneMeasEquiv.symm t = finOne t := by
  ext i; fin_cases i; simp [finOneMeasEquiv]

theorem volume_preserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma image_finOne_eq_preimage (E : Set ℝ) : finOne '' E = finOneMeasEquiv ⁻¹' E := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x 0, hx, finOne_coord_zero x⟩⟩
  rintro ⟨t, ht, rfl⟩
  simpa using ht

theorem measurableSet_image_finOne_iff {E : Set ℝ} :
    MeasurableSet (finOne '' E) ↔ MeasurableSet E := by
  rw [image_finOne_eq_preimage]
  exact finOneMeasEquiv.measurableSet_preimage

theorem volume_image_finOne (E : Set ℝ) : volume (finOne '' E) = volume E := by
  rw [image_finOne_eq_preimage]
  have hmp := volume_preserving_finOneMeasEquiv
  refine le_antisymm ?_ ?_
  · calc volume (finOneMeasEquiv ⁻¹' E)
        ≤ volume (finOneMeasEquiv ⁻¹' toMeasurable volume E) :=
          measure_mono (Set.preimage_mono (subset_toMeasurable volume E))
      _ = volume (toMeasurable volume E) :=
          hmp.measure_preimage (measurableSet_toMeasurable volume E).nullMeasurableSet
      _ = volume E := measure_toMeasurable E
  · have hsub : E ⊆ finOneMeasEquiv.symm ⁻¹' toMeasurable volume (finOneMeasEquiv ⁻¹' E) :=
      fun x hx ↦ subset_toMeasurable volume (finOneMeasEquiv ⁻¹' E) (by simpa using hx)
    calc volume E
        ≤ volume (finOneMeasEquiv.symm ⁻¹' toMeasurable volume (finOneMeasEquiv ⁻¹' E)) :=
          measure_mono hsub
      _ = volume (toMeasurable volume (finOneMeasEquiv ⁻¹' E)) :=
          hmp.symm.measure_preimage (measurableSet_toMeasurable volume _).nullMeasurableSet
      _ = volume (finOneMeasEquiv ⁻¹' E) := measure_toMeasurable _

theorem image_finOne_vadd (t : ℝ) (E : Set ℝ) :
    finOne '' (t +ᵥ E) = finOne t +ᵥ (finOne '' E) := by
  have h1 : t +ᵥ E = (t + ·) '' E := by
    ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
  have h2 : finOne t +ᵥ (finOne '' E) = (finOne t + ·) '' (finOne '' E) := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
  rw [h1, h2, Set.image_image, Set.image_image]
  ext x
  simp [finOne_add]

private lemma finOne_preimage_image_eq {T : Set (EuclideanSpace ℝ (Fin 1))} :
    finOne '' (finOne ⁻¹' T) = T := by
  ext x
  refine ⟨by rintro ⟨t, ht, rfl⟩; exact ht, fun hx ↦ ⟨x 0, ?_, finOne_coord_zero x⟩⟩
  change finOne (x 0) ∈ T
  rwa [finOne_coord_zero]

private lemma image_finOne_sdiff (A B : Set ℝ) :
    finOne '' (A \ B) = (finOne '' A) \ (finOne '' B) :=
  Set.image_sdiff finOne_injective A B

private lemma image_finOne_biUnion {ι : Type*} (S : Set ι) (f : ι → Set ℝ) :
    finOne '' (⋃ i ∈ S, f i) = ⋃ i ∈ S, finOne '' (f i) := by
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨y, ⟨i, hi, hy⟩, hyx⟩ ↦ ⟨i, hi, y, hy, hyx⟩,
    fun ⟨i, hi, y, hy, hyx⟩ ↦ ⟨y, ⟨i, hi, hy⟩, hyx⟩⟩

/-- A measurable subset `E ⊆ ℝ` of positive finite Lebesgue measure translationally tiles `ℝ` by
`Λ ⊆ ℝ` if translates `{t + E : t ∈ Λ}` are pairwise a.e. disjoint and cover `ℝ` a.e. -/
def IsTranslationalTileByReal (E Λ : Set ℝ) : Prop :=
  MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧ Λ.Countable ∧
    (∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → volume ((t₁ +ᵥ E) ∩ (t₂ +ᵥ E)) = 0) ∧
    volume (Set.univ \ ⋃ t ∈ Λ, t +ᵥ E) = 0

/-- Definitional equality for `IsTranslationalTileByReal`. -/
theorem isTranslationalTileByReal_def (E Λ : Set ℝ) :
    IsTranslationalTileByReal E Λ = (MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
      Λ.Countable ∧ (∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → volume ((t₁ +ᵥ E) ∩ (t₂ +ᵥ E)) = 0) ∧
      volume (Set.univ \ ⋃ t ∈ Λ, t +ᵥ E) = 0) := by
  rfl

@[simp, grind =]
theorem isTranslationalTileByReal_iff {E Λ : Set ℝ} :
    IsTranslationalTileByReal E Λ ↔ MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
      Λ.Countable ∧ (∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → volume ((t₁ +ᵥ E) ∩ (t₂ +ᵥ E)) = 0) ∧
      volume (Set.univ \ ⋃ t ∈ Λ, t +ᵥ E) = 0 := by
  rfl

/-- A subset `E ⊆ ℝ` is a 1D translational tile if its `Fin 1` embedding is a translational tile
in `EuclideanSpace ℝ (Fin 1)`. -/
def IsTranslationalTileReal (E : Set ℝ) : Prop :=
  MeasureTheory.IsTranslationalTile (finOne '' E)

/-- Definitional equality for `IsTranslationalTileReal`. -/
theorem isTranslationalTileReal_def (E : Set ℝ) :
    IsTranslationalTileReal E = MeasureTheory.IsTranslationalTile (finOne '' E) := by rfl

@[simp, grind =]
theorem isTranslationalTileReal_iff {E : Set ℝ} :
    IsTranslationalTileReal E ↔ MeasureTheory.IsTranslationalTile (finOne '' E) := by rfl

theorem isTranslationalTileReal_iff_exists_by {E : Set ℝ} :
    IsTranslationalTileReal E ↔ ∃ Λ : Set ℝ, IsTranslationalTileByReal E Λ := by
  rw [isTranslationalTileReal_iff, MeasureTheory.isTranslationalTile_iff,
    measurableSet_image_finOne_iff, volume_image_finOne]
  constructor
  · rintro ⟨hmeas, hpos, hfin, T, hTc, hdisj, hcov⟩
    let Λ : Set ℝ := finOne ⁻¹' T
    have hT_eq : T = finOne '' Λ := finOne_preimage_image_eq.symm
    refine ⟨Λ, hmeas, hpos, hfin, hTc.preimage finOne_injective, ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ hne
      have hd := hdisj _ ht₁ _ ht₂ (fun heq ↦ hne (finOne_injective heq))
      rw [← volume_image_finOne ((t₁ +ᵥ E) ∩ (t₂ +ᵥ E)),
        Set.image_inter finOne_injective, image_finOne_vadd, image_finOne_vadd]
      exact hd
    · rw [← volume_image_finOne (Set.univ \ ⋃ t ∈ Λ, t +ᵥ E), image_finOne_sdiff,
        image_finOne_biUnion]
      have huniv : finOne '' (Set.univ : Set ℝ) = Set.univ := by
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x 0, trivial, finOne_coord_zero x⟩⟩
      have hbi : (⋃ t ∈ Λ, finOne t +ᵥ (finOne '' E)) = ⋃ s ∈ T, s +ᵥ (finOne '' E) := by
        rw [hT_eq, Set.biUnion_image]
      simp_rw [image_finOne_vadd]
      rw [huniv, hbi]
      exact hcov
  · rintro ⟨Λ, hmeas, hpos, hfin, hΛc, hdisj, hcov⟩
    refine ⟨hmeas, hpos, hfin, finOne '' Λ, hΛc.image finOne, ?_, ?_⟩
    · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
      rw [← image_finOne_vadd, ← image_finOne_vadd, ← Set.image_inter finOne_injective,
        volume_image_finOne]
      exact hdisj t₁ ht₁ t₂ ht₂ (fun heq ↦ hne (congrArg finOne heq))
    · have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = finOne '' Set.univ := by
        ext x; exact ⟨fun _ ↦ ⟨x 0, trivial, finOne_coord_zero x⟩, fun _ ↦ trivial⟩
      have hbi : (⋃ s ∈ finOne '' Λ, s +ᵥ (finOne '' E)) = finOne '' (⋃ t ∈ Λ, t +ᵥ E) := by
        rw [Set.biUnion_image, image_finOne_biUnion]
        exact Set.iUnion₂_congr fun t _ ↦ (image_finOne_vadd t E).symm
      rw [huniv, hbi, ← image_finOne_sdiff, volume_image_finOne]
      exact hcov

private lemma indicator_one_tsum_eq_one_iff {E Λ : Set ℝ} {ξ : ℝ} :
    (Summable (fun s : Λ ↦ E.indicator (1 : ℝ → ℝ) (ξ - s.1)) ∧
      (∑' s : Λ, E.indicator (1 : ℝ → ℝ) (ξ - s.1)) = 1) ↔
      ∃! s : Λ, ξ ∈ s.1 +ᵥ E := by
  constructor
  · rintro ⟨hsumm, hsum⟩
    have hex : ∃ s₀ : Λ, ξ ∈ s₀.1 +ᵥ E := by
      by_contra hnone
      push Not at hnone
      have hzero : (fun s : Λ ↦ E.indicator (1 : ℝ → ℝ) (ξ - s.1)) = fun _ ↦ 0 := by
        ext s
        have hnot : ξ - s.1 ∉ E := fun h ↦ hnone s <| by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using h
        simp [hnot]
      rw [hzero, tsum_zero] at hsum
      exact zero_ne_one hsum
    obtain ⟨s₀, hs₀⟩ := hex
    refine ⟨s₀, hs₀, fun s₁ hs₁ ↦ ?_⟩
    by_contra hne
    have hmem₀ : ξ - s₀.1 ∈ E := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hs₀
    have hmem₁ : ξ - s₁.1 ∈ E := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hs₁
    have hpair : ∑ s ∈ ({s₁, s₀} : Finset Λ), E.indicator (1 : ℝ → ℝ) (ξ - s.1) = 2 := by
      rw [Finset.sum_pair hne]
      simp [hmem₁, hmem₀]
      norm_num
    have hle : (2 : ℝ) ≤ ∑' s : Λ, E.indicator (1 : ℝ → ℝ) (ξ - s.1) := by
      rw [← hpair]
      exact hsumm.sum_le_tsum {s₁, s₀} fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    linarith
  · rintro ⟨s₀, hs₀, huniq⟩
    have hfun : (fun s : Λ ↦ E.indicator (1 : ℝ → ℝ) (ξ - s.1)) =
        fun s : Λ ↦ if s = s₀ then (1 : ℝ) else 0 := by
      ext s
      by_cases hs : s = s₀
      · subst hs
        have hmem : ξ - s.1 ∈ E := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hs₀
        simp [hmem]
      · have hnot : ξ - s.1 ∉ E := fun h ↦ hs <| huniq s <| by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using h
        simp [hs, hnot]
    rw [hfun]
    exact ⟨summable_of_ne_finset_zero (s := {s₀}) fun s hs ↦ by
      simp only [Finset.mem_singleton] at hs; simp [hs], tsum_ite_eq s₀ (fun _ ↦ (1 : ℝ))⟩

theorem isTranslationalTileByReal_iff_tilesAtLevelAEReal
    {E Λ : Set ℝ} (hmeas : MeasurableSet E) (hpos : 0 < volume E) (hfin : volume E < ⊤)
    (hΛ : Λ.Countable) :
    IsTranslationalTileByReal E Λ ↔ TilesAtLevelAEReal (E.indicator 1) Λ 1 := by
  rw [isTranslationalTileByReal_iff, tilesAtLevelAEReal_iff]
  simp only [hmeas, hpos, hfin, hΛ, true_and]
  simp_rw [indicator_one_tsum_eq_one_iff]
  constructor
  · rintro ⟨hdisj, hcov⟩
    rw [ae_iff]
    let Over := ⋃ t₁ ∈ Λ, ⋃ t₂ ∈ Λ, ⋃ (_ : t₁ ≠ t₂), (t₁ +ᵥ E) ∩ (t₂ +ᵥ E)
    have hOver : volume Over = 0 := (measure_biUnion_null_iff hΛ).mpr fun t₁ ht₁ ↦
      (measure_biUnion_null_iff hΛ).mpr fun t₂ ht₂ ↦
        measure_iUnion_null fun hne ↦ hdisj t₁ ht₁ t₂ ht₂ hne
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hcov hOver)
    by_cases hmem : x ∈ ⋃ t ∈ Λ, t +ᵥ E
    · right
      obtain ⟨t₁, ht₁, hxt₁⟩ := Set.mem_iUnion₂.mp hmem
      by_contra hnot
      apply hx
      refine ⟨⟨t₁, ht₁⟩, hxt₁, fun t₂ hxt₂ ↦ ?_⟩
      by_contra hne
      have hne' : t₂.1 ≠ t₁ := fun hv ↦ hne (Subtype.ext hv)
      exact hnot (Set.mem_iUnion₂.mpr ⟨t₂.1, t₂.2, Set.mem_iUnion₂.mpr ⟨t₁, ht₁,
        Set.mem_iUnion.mpr ⟨hne', hxt₂, hxt₁⟩⟩⟩)
    · exact Or.inl ⟨Set.mem_univ x, hmem⟩
  · intro hae
    have hbad : volume {x : ℝ | ¬ ∃! s : Λ, x ∈ s.1 +ᵥ E} = 0 := mem_ae_iff.mp hae
    refine ⟨fun t₁ ht₁ t₂ ht₂ hne ↦ ?_, ?_⟩
    · refine measure_mono_null (t := {x : ℝ | ¬ ∃! s : Λ, x ∈ s.1 +ᵥ E})
        (fun x ⟨hx₁, hx₂⟩ hu ↦ ?_) hbad
      have heq := hu.unique (y₁ := ⟨t₁, ht₁⟩) (y₂ := ⟨t₂, ht₂⟩) hx₁ hx₂
      exact hne (congrArg Subtype.val heq)
    · refine measure_mono_null (t := {x : ℝ | ¬ ∃! s : Λ, x ∈ s.1 +ᵥ E})
        (fun x ⟨_, hnot⟩ ⟨s, hs, _⟩ ↦ hnot (Set.mem_iUnion₂.mpr ⟨s.1, s.2, hs⟩)) hbad

private lemma integrable_indicator_one_real {E : Set ℝ} (hmeas : MeasurableSet E)
    (hfin : volume E < ⊤) : Integrable (E.indicator (1 : ℝ → ℝ)) volume :=
  (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).integrable_indicator hmeas

private lemma integral_indicator_one_real_pos {E : Set ℝ} (hmeas : MeasurableSet E)
    (hpos : 0 < volume E) (hfin : volume E < ⊤) :
    0 < ∫ x : ℝ, E.indicator (1 : ℝ → ℝ) x ∂volume := by
  simp only [integral_indicator hmeas, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

theorem isTranslationalTileByReal_of_tilesAtLevelAEReal
    {E Λ : Set ℝ} (hmeas : MeasurableSet E) (hpos : 0 < volume E) (hfin : volume E < ⊤)
    (htile : TilesAtLevelAEReal (E.indicator 1) Λ 1) :
    IsTranslationalTileByReal E Λ := by
  have hcnt : Λ.Countable := countable_of_isFunctionalPackingAEReal
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrable_indicator_one_real hmeas hfin)
    (integral_indicator_one_real_pos hmeas hpos hfin)
    htile.isFunctionalPackingAEReal
  exact (isTranslationalTileByReal_iff_tilesAtLevelAEReal hmeas hpos hfin hcnt).mpr htile

/-- A subset `E ⊆ ℝ` is a 1D spectral set if its `Fin 1` embedding is spectral in
`EuclideanSpace ℝ (Fin 1)`. -/
def IsSpectralSetReal (E : Set ℝ) : Prop :=
  MeasureTheory.IsSpectralSet (finOne '' E)

/-- Definitional equality for `IsSpectralSetReal`. -/
theorem isSpectralSetReal_def (E : Set ℝ) :
    IsSpectralSetReal E = MeasureTheory.IsSpectralSet (finOne '' E) := by rfl

@[simp, grind =]
theorem isSpectralSetReal_iff {E : Set ℝ} :
    IsSpectralSetReal E ↔ MeasureTheory.IsSpectralSet (finOne '' E) := by rfl

/-- `(E, Λ)` is a 1D spectral pair if `E ⊆ ℝ` is measurable with `0 < volume E < ∞` and
`finOne '' Λ` is a spectrum of the normalized Lebesgue measure on `finOne '' E`. -/
def IsSpectrumOfReal (E Λ : Set ℝ) : Prop :=
  MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
    MeasureTheory.IsSpectralPair ((volume (finOne '' E))⁻¹ • volume.restrict (finOne '' E))
      (finOne '' Λ)

/-- Definitional equality for `IsSpectrumOfReal`. -/
theorem isSpectrumOfReal_def (E Λ : Set ℝ) :
    IsSpectrumOfReal E Λ = (MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
      MeasureTheory.IsSpectralPair ((volume (finOne '' E))⁻¹ • volume.restrict (finOne '' E))
        (finOne '' Λ)) := by
  rfl

@[simp, grind =]
theorem isSpectrumOfReal_iff {E Λ : Set ℝ} :
    IsSpectrumOfReal E Λ ↔ MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
      MeasureTheory.IsSpectralPair ((volume (finOne '' E))⁻¹ • volume.restrict (finOne '' E))
        (finOne '' Λ) := by
  rfl

theorem isSpectralSetReal_iff_exists_spectrum {E : Set ℝ} :
    IsSpectralSetReal E ↔ ∃ Λ : Set ℝ, IsSpectrumOfReal E Λ := by
  rw [isSpectralSetReal_iff, MeasureTheory.isSpectralSet_iff, MeasureTheory.isSpectralMeasure_iff,
    measurableSet_image_finOne_iff, volume_image_finOne]
  constructor
  · rintro ⟨hmeas, hpos, hfin, T, hT⟩
    exact ⟨finOne ⁻¹' T, hmeas, hpos, hfin, by
      simpa only [volume_image_finOne, finOne_preimage_image_eq] using hT⟩
  · rintro ⟨Λ, hmeas, hpos, hfin, hΛ⟩
    exact ⟨hmeas, hpos, hfin, finOne '' Λ, by simpa only [volume_image_finOne] using hΛ⟩

private lemma inner_finOne (ξ t : ℝ) : ⟪finOne ξ, finOne t⟫_ℝ = ξ * t := by
  simp [PiLp.inner_apply, finOne_apply, mul_comm]

theorem fourierMeasure_restrict_image_finOne
    {E : Set ℝ} (hmeas : MeasurableSet E) (_hfin : volume E < ⊤) (ξ : ℝ) :
    MeasureTheory.fourierMeasure (volume.restrict (finOne '' E)) (finOne ξ) =
      𝓕 (E.indicator (fun _ ↦ (1 : ℂ))) ξ := by
  rw [MeasureTheory.fourierMeasure_def, image_finOne_eq_preimage]
  have hmp := volume_preserving_finOneMeasEquiv
  have hset : ∫ x in finOneMeasEquiv ⁻¹' E, MeasureTheory.expChar (finOne ξ) x ∂volume =
      ∫ t in E, MeasureTheory.expChar (finOne ξ) (finOne t) ∂volume := by
    have h := hmp.setIntegral_preimage_emb finOneMeasEquiv.measurableEmbedding
      (fun t : ℝ ↦ MeasureTheory.expChar (finOne ξ) (finOne t)) E
    rw [← h]
    refine setIntegral_congr_fun (finOneMeasEquiv.measurableSet_preimage.mpr hmeas) fun x _ ↦ ?_
    simp
  rw [hset]
  simp_rw [MeasureTheory.expChar_def, inner_finOne]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • E.indicator (fun _ ↦ (1 : ℂ)) t) =
      E.indicator (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * t))) := by
    ext t
    by_cases ht : t ∈ E
    · simp only [Set.indicator_of_mem ht, smul_eq_mul, mul_one]
      congr 1; push_cast; ring
    · simp [Set.indicator_of_notMem ht]
  rw [hind, integral_indicator hmeas]
  refine setIntegral_congr_fun hmeas fun t _ ↦ ?_
  push_cast; rfl

theorem isSpectrumOfReal_iff_spectralSum
    {E Λ : Set ℝ} (hmeas : MeasurableSet E) (hvol : volume E = 1) :
    IsSpectrumOfReal E Λ ↔
      ∀ ξ : ℝ, ∑' l : Λ, ‖𝓕 (E.indicator (fun _ ↦ (1 : ℂ))) (ξ + l.1)‖ ^ 2 = 1 := by
  have hpos : 0 < volume E := by rw [hvol]; exact zero_lt_one
  have hfin : volume E < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have hvol1 : volume (finOne '' E) = 1 := by rw [volume_image_finOne, hvol]
  rw [isSpectrumOfReal_iff]
  simp only [hmeas, hpos, hfin, true_and, hvol1, inv_one, one_smul]
  have : IsProbabilityMeasure (volume.restrict (finOne '' E)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol1]⟩
  rw [MeasureTheory.isSpectralPair_iff_spectralSum_eq_one]
  let e : Λ ≃ (finOne '' Λ) := Equiv.Set.image finOne Λ finOne_injective
  have hsum_eq : ∀ ξ : ℝ,
      MeasureTheory.spectralSum (volume.restrict (finOne '' E)) (finOne '' Λ) (finOne ξ) =
        ∑' l : Λ, ‖𝓕 (E.indicator (fun _ ↦ (1 : ℂ))) (ξ + l.1)‖ ^ 2 := fun ξ ↦ by
    rw [MeasureTheory.spectralSum_def, ← e.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    change ‖MeasureTheory.fourierMeasure (volume.restrict (finOne '' E))
      (finOne ξ + finOne l.1)‖ ^ 2 = _
    rw [← finOne_add, fourierMeasure_restrict_image_finOne hmeas hfin (ξ + l.1)]
  constructor
  · intro h ξ
    rw [← hsum_eq ξ]
    exact h (finOne ξ)
  · intro h η
    rw [← finOne_coord_zero η, hsum_eq (η 0)]
    exact h (η 0)

theorem fourier_indicator_eq_zero_of_distinct_mem_spectrum
    {E Λ : Set ℝ} (hspec : IsSpectrumOfReal E Λ)
    {l₁ l₂ : ℝ} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hne : l₁ ≠ l₂) :
    𝓕 (E.indicator (fun _ ↦ (1 : ℂ))) (l₂ - l₁) = 0 := by
  obtain ⟨hmeas, hpos, hfin, hpair⟩ := isSpectrumOfReal_iff.mp hspec
  have : IsProbabilityMeasure
      ((volume (finOne '' E))⁻¹ • volume.restrict (finOne '' E)) :=
    hpair.isProbabilityMeasure
  have horth := hpair.orthonormal
  have hzero := (MeasureTheory.orthonormal_expCharLp_iff _ (finOne '' Λ)).mp horth
    (finOne l₁) ⟨l₁, hl₁, rfl⟩ (finOne l₂) ⟨l₂, hl₂, rfl⟩
    (fun heq ↦ hne (finOne_injective heq))
  rw [MeasureTheory.fourierMeasure_smul, ← finOne_sub,
    fourierMeasure_restrict_image_finOne hmeas hfin (l₂ - l₁), volume_image_finOne] at hzero
  have hne0 : (((volume E)⁻¹.toReal : ℝ) : ℂ) ≠ 0 := by
    have hinv_pos : 0 < (volume E)⁻¹.toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfin.ne) (ENNReal.inv_ne_top.mpr hpos.ne')
    exact_mod_cast hinv_pos.ne'
  exact (mul_eq_zero.mp hzero).resolve_left hne0

end FinOneBridges

/-! ### 2. Near-Interval Overlap Lemma (Lemma 2.1) -/

section NearIntervalOverlap

/-- **Lemma 2.1 (`[KL02]`)**: if $E \subseteq [0, L]$ is measurable with measure $1$ and
$L = \frac{3}{2} - \varepsilon$ for some $\varepsilon > 0$, then $m(E \cap (E + t)) > 0$
for all $0 \le t < 1$. -/
theorem lemma_2_1 {E : Set ℝ} {L ε t : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < volume (E ∩ (t +ᵥ E)) := by
  by_contra hnot
  have hinter0 : volume (E ∩ (t +ᵥ E)) = 0 := le_antisymm (not_lt.mp hnot) zero_le
  have h1L : 1 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hle : volume E ≤ volume (Set.Icc 0 L) := measure_mono hsub
    rw [hvol, Real.volume_Icc, sub_zero] at hle
    exact not_lt_of_ge hle (ENNReal.ofReal_lt_one.mpr hlt)
  have hshift_vol : ∀ A : Set ℝ, volume (t +ᵥ A) = volume A := fun A ↦ measure_vadd volume t A
  have hvadd_Icc : t +ᵥ (E ∩ Set.Icc 0 (L - t)) = (t +ᵥ E) ∩ Set.Icc t L := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
      Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨hxE, hx0, hxL⟩ ↦ ⟨hxE, by linarith, by linarith⟩,
      fun ⟨hxE, hxt, hxL⟩ ↦ ⟨hxE, by linarith, by linarith⟩⟩
  have hpair_le :
      volume (E ∩ Set.Icc 0 (L - t)) + volume (E ∩ Set.Icc t L) ≤ ENNReal.ofReal (L - t) := by
    have h1 : volume (E ∩ Set.Icc 0 (L - t)) = volume ((t +ᵥ E) ∩ Set.Icc t L) := by
      rw [← hshift_vol (E ∩ Set.Icc 0 (L - t)), hvadd_Icc]
    have hm1 : MeasurableSet ((t +ᵥ E) ∩ Set.Icc t L) :=
      (hmeas.const_vadd t).inter measurableSet_Icc
    have hinter_sub : ((t +ᵥ E) ∩ Set.Icc t L) ∩ (E ∩ Set.Icc t L) ⊆ E ∩ (t +ᵥ E) :=
      fun x ⟨⟨hxt, _⟩, hxE, _⟩ ↦ ⟨hxE, hxt⟩
    have hinter_zero : volume (((t +ᵥ E) ∩ Set.Icc t L) ∩ (E ∩ Set.Icc t L)) = 0 :=
      measure_mono_null hinter_sub hinter0
    have hunion_sub : ((t +ᵥ E) ∩ Set.Icc t L) ∪ (E ∩ Set.Icc t L) ⊆ Set.Icc t L := by
      rintro x (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    rw [h1, ← measure_union_add_inter' hm1 (E ∩ Set.Icc t L), hinter_zero, add_zero]
    exact (measure_mono hunion_sub).trans (by rw [Real.volume_Icc])
  by_cases ht_half : t ≤ 1 / 2
  · have hunion_sub : E ∪ (t +ᵥ E) ⊆ Set.Icc 0 (L + t) := by
      rintro x (hx | hx)
      · have hxI := hsub hx; exact ⟨hxI.1, by linarith [hxI.2]⟩
      · have hxt : x - t ∈ E := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx
        have hxI := hsub hxt
        exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hsum : volume (E ∪ (t +ᵥ E)) + volume (E ∩ (t +ᵥ E)) =
        volume E + volume (t +ᵥ E) := measure_union_add_inter' hmeas (t +ᵥ E)
    rw [hinter0, add_zero, hvol, hshift_vol, hvol] at hsum
    have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (L + t) := by
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ = volume (E ∪ (t +ᵥ E)) := hsum.symm
        _ ≤ volume (Set.Icc 0 (L + t)) := measure_mono hunion_sub
        _ = ENNReal.ofReal (L + t) := by rw [Real.volume_Icc, sub_zero]
    have hlt2' : ENNReal.ofReal (L + t) < (2 : ℝ≥0∞) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
    exact not_lt_of_ge h2_le hlt2'
  · push Not at ht_half
    by_cases hcase : t ≤ L - t
    · have hsub2 : E ⊆ (E ∩ Set.Icc 0 (L - t)) ∪ (E ∩ Set.Icc t L) := fun x hx ↦ by
        have hxI := hsub hx
        by_cases hxle : x ≤ L - t
        · exact Or.inl ⟨hx, hxI.1, hxle⟩
        · exact Or.inr ⟨hx, by linarith, hxI.2⟩
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (L - t) := by
        calc (1 : ℝ≥0∞) = volume E := hvol.symm
          _ ≤ volume ((E ∩ Set.Icc 0 (L - t)) ∪ (E ∩ Set.Icc t L)) := measure_mono hsub2
          _ ≤ volume (E ∩ Set.Icc 0 (L - t)) + volume (E ∩ Set.Icc t L) := measure_union_le _ _
          _ ≤ ENNReal.ofReal (L - t) := hpair_le
      exact not_lt_of_ge h1_le (ENNReal.ofReal_lt_one.mpr (by linarith))
    · push Not at hcase
      have hsub3 : E ⊆
          (E ∩ Set.Icc 0 (L - t)) ∪ (E ∩ Set.Ioo (L - t) t) ∪ (E ∩ Set.Icc t L) :=
        fun x hx ↦ by
          have hxI := hsub hx
          by_cases hx1 : x ≤ L - t
          · exact Or.inl (Or.inl ⟨hx, hxI.1, hx1⟩)
          · by_cases hx2 : x < t
            · exact Or.inl (Or.inr ⟨hx, not_le.mp hx1, hx2⟩)
            · exact Or.inr ⟨hx, not_lt.mp hx2, hxI.2⟩
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
        calc (1 : ℝ≥0∞) = volume E := hvol.symm
          _ ≤ volume (((E ∩ Set.Icc 0 (L - t)) ∪ (E ∩ Set.Ioo (L - t) t)) ∪
              (E ∩ Set.Icc t L)) := measure_mono hsub3
          _ ≤ volume ((E ∩ Set.Icc 0 (L - t)) ∪ (E ∩ Set.Ioo (L - t) t)) +
              volume (E ∩ Set.Icc t L) := measure_union_le _ _
          _ ≤ (volume (E ∩ Set.Icc 0 (L - t)) + volume (E ∩ Set.Ioo (L - t) t)) +
              volume (E ∩ Set.Icc t L) := add_le_add (measure_union_le _ _) le_rfl
          _ = (volume (E ∩ Set.Icc 0 (L - t)) + volume (E ∩ Set.Icc t L)) +
              volume (E ∩ Set.Ioo (L - t) t) := by ac_rfl
          _ ≤ ENNReal.ofReal (L - t) + volume (Set.Ioo (L - t) t) :=
            add_le_add hpair_le (measure_mono Set.inter_subset_right)
          _ = ENNReal.ofReal (L - t) + ENNReal.ofReal (t - (L - t)) := by rw [Real.volume_Ioo]
          _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            ring_nf
      exact not_lt_of_ge h1_le (ENNReal.ofReal_lt_one.mpr ht1)

end NearIntervalOverlap

/-! ### 3. Theorem 1.2(a): Lattice Tiling Rigidity (`[KL02]`) -/

section LatticeTilingRigidity

private lemma vadd_inter_vadd_eq (a b : ℝ) (E : Set ℝ) :
    (a +ᵥ E) ∩ (b +ᵥ E) = a +ᵥ (E ∩ ((b - a) +ᵥ E)) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by convert h2 using 1; ring⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by convert h2 using 1; ring⟩⟩

private lemma separation_of_tilesAtLevelAEReal_nearInterval
    {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (htile : TilesAtLevelAEReal (E.indicator 1) Λ 1) :
    ∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := by
  have hpos : 0 < volume E := by rw [hvol]; exact zero_lt_one
  have hfin : volume E < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have hcnt : Λ.Countable := countable_of_isFunctionalPackingAEReal
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrable_indicator_one_real hmeas hfin)
    (integral_indicator_one_real_pos hmeas hpos hfin)
    htile.isFunctionalPackingAEReal
  have hdisj := (isFunctionalPackingAEReal_indicator_iff_pairwise_ae_disjoint hcnt).mp
    htile.isFunctionalPackingAEReal
  intro t₁ ht₁ t₂ ht₂ hne
  by_contra hlt
  push Not at hlt
  have hsub_ne : (⟨t₁, ht₁⟩ : Λ) ≠ ⟨t₂, ht₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
  rcases lt_or_gt_of_ne hne with h12 | h21
  · have hpos_ov := lemma_2_1 hL hε hmeas hsub hvol (sub_nonneg.mpr h12.le)
      (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr h12)] at hlt)
    have hv0 := hdisj hsub_ne
    dsimp only at hv0
    rw [vadd_inter_vadd_eq, measure_vadd] at hv0
    exact hpos_ov.ne' hv0
  · have hpos_ov := lemma_2_1 hL hε hmeas hsub hvol (sub_nonneg.mpr h21.le)
      (by rwa [abs_of_pos (sub_pos.mpr h21)] at hlt)
    have hv0 := hdisj hsub_ne.symm
    dsimp only at hv0
    rw [vadd_inter_vadd_eq, measure_vadd] at hv0
    exact hpos_ov.ne' hv0

private lemma discreteTopology_of_separated {Λ : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ t₁ ∈ Λ, ∀ t₂ ∈ Λ, t₁ ≠ t₂ → δ ≤ |t₁ - t₂|) :
    DiscreteTopology ↥Λ := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have heq : ({x} : Set ↥Λ) = Metric.ball x δ := by
    ext y
    refine ⟨by rintro rfl; simpa using hδ, fun hy ↦ ?_⟩
    by_contra hne
    have hle := hsep y.1 y.2 x.1 x.2 (fun hv ↦ hne (Subtype.ext hv))
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
    exact not_lt_of_ge hle hy
  rw [heq]
  exact Metric.isOpen_ball

/-- Discreteness of any `1`-level tiling set `Λ` for a measurable near-interval `E ⊆ [0, 3/2 - ε]`
of measure `1`. -/
theorem discreteTopology_of_tilesAtLevelAEReal_nearInterval
    {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (htile : TilesAtLevelAEReal (E.indicator 1) Λ 1) :
    DiscreteTopology ↥Λ :=
  discreteTopology_of_separated zero_lt_one
    (separation_of_tilesAtLevelAEReal_nearInterval hL hε hmeas hsub hvol htile)

/-- **Theorem 1.2(a) (`[KL02]`)**: if $E \subseteq [0, 3/2 - \varepsilon]$ is measurable with
measure $1$ and $E + \Lambda$ tiles $\mathbb{R}$ a.e. at level $1$ with $0 \in \Lambda$, then
$\Lambda = \mathbb{Z}$. -/
theorem thm_KL_a {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (h0 : (0 : ℝ) ∈ Λ) (htile : TilesAtLevelAEReal (E.indicator 1) Λ 1) :
    Λ = Set.range (Int.cast : ℤ → ℝ) := by
  have hsep := separation_of_tilesAtLevelAEReal_nearInterval hL hε hmeas hsub hvol htile
  have hpack_ico : IsFunctionalPackingReal ((Set.Ico (0 : ℝ) 1).indicator 1) Λ := by
    rw [isFunctionalPackingReal_iff]
    intro ξ
    by_cases hex : ∃ s₀ : Λ, ξ - s₀.1 ∈ Set.Ico (0 : ℝ) 1
    · obtain ⟨s₀, hs₀⟩ := hex
      have hfun : (fun s : Λ ↦ (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.1)) =
          fun s : Λ ↦ if s = s₀ then (1 : ℝ) else 0 := by
        ext s
        by_cases hs : s = s₀
        · subst hs; simp [hs₀]
        · have hnot : ξ - s.1 ∉ Set.Ico (0 : ℝ) 1 := by
            intro hs_mem
            have hle := hsep s.1 s.2 s₀.1 s₀.2 (fun hv ↦ hs (Subtype.ext hv))
            have hlt : |s.1 - s₀.1| < 1 :=
              abs_lt.mpr ⟨by linarith [hs_mem.2, hs₀.1], by linarith [hs_mem.1, hs₀.2]⟩
            linarith
          simp [hs, hnot]
      rw [hfun]
      exact ⟨summable_of_ne_finset_zero (s := {s₀}) fun s hs ↦ by
        simp only [Finset.mem_singleton] at hs; simp [hs], (tsum_ite_eq s₀ (fun _ ↦ (1 : ℝ))).le⟩
    · push Not at hex
      have hfun : (fun s : Λ ↦ (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ξ - s.1)) =
          fun _ ↦ 0 := by
        ext s; simp [Set.indicator_of_notMem (hex s)]
      rw [hfun]
      exact ⟨summable_zero, by simp⟩
  have hE_int : Integrable (E.indicator (1 : ℝ → ℝ)) volume :=
    integrable_indicator_one_real hmeas (by rw [hvol]; exact ENNReal.one_lt_top)
  have hE_one : ∫ x : ℝ, E.indicator (1 : ℝ → ℝ) x ∂volume = 1 := by
    simp only [integral_indicator hmeas, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, hvol, ENNReal.toReal_one]
  have hIco_int : Integrable ((Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) volume :=
    integrable_indicator_one_real measurableSet_Ico (by simp)
  have hIco_one : ∫ x : ℝ, (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x ∂volume = 1 := by
    simp [integral_indicator measurableSet_Ico]
  have htile_ico : TilesAtLevelAEReal ((Set.Ico (0 : ℝ) 1).indicator 1) Λ 1 :=
    (tilesAtLevelAEReal_iff_of_isFunctionalPackingAEReal hE_int hIco_int
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      hE_one hIco_one htile.isFunctionalPackingAEReal
      hpack_ico.isFunctionalPackingAEReal).mp htile
  exact eq_int_of_zero_mem_of_unitInterval_tiles h0 hsep htile_ico

/-- **Theorem 1.2(a) (`[KL02]`)** stated using `IsTranslationalTileByReal`. -/
theorem thm_KL_a_byReal {E Λ : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (h0 : (0 : ℝ) ∈ Λ) (htile : IsTranslationalTileByReal E Λ) :
    Λ = Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨hmeas, hpos, hfin, hΛ, _⟩ := isTranslationalTileByReal_iff.mp htile
  exact thm_KL_a hL hε hmeas hsub hvol h0
    ((isTranslationalTileByReal_iff_tilesAtLevelAEReal hmeas hpos hfin hΛ).mp htile)

end LatticeTilingRigidity

/-! ### 4. Optimal `L = 3/2` Sharpness Counterexample -/

section SharpExample

/-- Sharpness set $E = [0, \frac{1}{2}) \cup [1, \frac{3}{2}] \subseteq [0, \frac{3}{2}]$ of
measure $1$ at the critical endpoint $L = \frac{3}{2}$. -/
def sharpExampleSet : Set ℝ := Set.Ico 0 (1 / 2) ∪ Set.Icc 1 (3 / 2)

/-- Definitional equality for `sharpExampleSet`. -/
theorem sharpExampleSet_def :
    sharpExampleSet = Set.Ico 0 (1 / 2) ∪ Set.Icc 1 (3 / 2) := by rfl

@[simp, grind =]
theorem mem_sharpExampleSet_iff {x : ℝ} :
    x ∈ sharpExampleSet ↔ x ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ x ∈ Set.Icc (1 : ℝ) (3 / 2) := by rfl

/-- Non-lattice tiling and spectral set $\Lambda = \{0, \frac{1}{2}\} + 2\mathbb{Z}$ for
`sharpExampleSet`. -/
def sharpExampleLambda : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, x = 2 * (k : ℝ) ∨ x = 1 / 2 + 2 * (k : ℝ)}

/-- Definitional equality for `sharpExampleLambda`. -/
theorem sharpExampleLambda_def :
    sharpExampleLambda = {x : ℝ | ∃ k : ℤ, x = 2 * (k : ℝ) ∨ x = 1 / 2 + 2 * (k : ℝ)} := by rfl

@[simp, grind =]
theorem mem_sharpExampleLambda_iff {x : ℝ} :
    x ∈ sharpExampleLambda ↔ ∃ k : ℤ, x = 2 * (k : ℝ) ∨ x = 1 / 2 + 2 * (k : ℝ) := by rfl

private lemma sharpExampleSet_parts :
    MeasurableSet sharpExampleSet ∧ sharpExampleSet ⊆ Set.Icc 0 (3 / 2) ∧
      volume sharpExampleSet = 1 := by
  have hm : MeasurableSet sharpExampleSet := measurableSet_Ico.union measurableSet_Icc
  have hsub : sharpExampleSet ⊆ Set.Icc 0 (3 / 2) := by
    rintro x (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Icc (1 : ℝ) (3 / 2)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  have hvol : volume sharpExampleSet = 1 := by
    rw [sharpExampleSet_def, measure_union hdisj measurableSet_Icc, Real.volume_Ico,
      Real.volume_Icc]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hm, hsub, hvol⟩

private lemma two_mul_int_sep {j₀ j₁ : ℤ} (hne : j₀ ≠ j₁) :
    (2 : ℝ) ≤ |2 * (j₀ : ℝ) - 2 * (j₁ : ℝ)| := by
  have hk1 : (1 : ℝ) ≤ |(j₀ - j₁ : ℤ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  rw [show 2 * (j₀ : ℝ) - 2 * (j₁ : ℝ) = 2 * ((j₀ - j₁ : ℤ) : ℝ) by push_cast; ring,
    abs_mul, abs_of_pos (by norm_num), ← Int.cast_abs]
  linarith

private lemma sharpExampleLambda_sep :
    ∀ t₁ ∈ sharpExampleLambda, ∀ t₂ ∈ sharpExampleLambda, t₁ ≠ t₂ → 1 / 2 ≤ |t₁ - t₂| := by
  intro t₁ ht₁ t₂ ht₂ hne
  obtain ⟨k₁, rfl | rfl⟩ := ht₁ <;> obtain ⟨k₂, rfl | rfl⟩ := ht₂
  · have h2 := two_mul_int_sep (fun h : k₁ = k₂ ↦ hne (by rw [h]))
    linarith
  · have hodd : (4 * k₁ - 4 * k₂ - 1 : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |(4 * k₁ - 4 * k₂ - 1 : ℤ)| := by exact_mod_cast Int.one_le_abs hodd
    rw [show 2 * (k₁ : ℝ) - (1 / 2 + 2 * (k₂ : ℝ)) =
      (1 / 2 : ℝ) * ((4 * k₁ - 4 * k₂ - 1 : ℤ) : ℝ) by push_cast; ring,
      abs_mul, abs_of_pos (by norm_num), ← Int.cast_abs]
    linarith
  · have hodd : (4 * k₁ - 4 * k₂ + 1 : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |(4 * k₁ - 4 * k₂ + 1 : ℤ)| := by exact_mod_cast Int.one_le_abs hodd
    rw [show (1 / 2 + 2 * (k₁ : ℝ)) - 2 * (k₂ : ℝ) =
      (1 / 2 : ℝ) * ((4 * k₁ - 4 * k₂ + 1 : ℤ) : ℝ) by push_cast; ring,
      abs_mul, abs_of_pos (by norm_num), ← Int.cast_abs]
    linarith
  · have h2 := two_mul_int_sep (fun h : k₁ = k₂ ↦ hne (by rw [h]))
    rw [show (1 / 2 + 2 * (k₁ : ℝ)) - (1 / 2 + 2 * (k₂ : ℝ)) =
      2 * (k₁ : ℝ) - 2 * (k₂ : ℝ) by ring]
    linarith

private lemma sharpExample_pair_disjoint {ξ : ℝ} (hne_half : ∀ m : ℤ, ξ ≠ (m : ℝ) / 2)
    (j₀ j₁ : ℤ) :
    ¬ (ξ - 2 * (j₀ : ℝ) ∈ sharpExampleSet ∧ ξ - (1 / 2 + 2 * (j₁ : ℝ)) ∈ sharpExampleSet) := by
  rintro ⟨hmem₀, hmem₁⟩
  have hle : |2 * (j₀ : ℝ) - (1 / 2 + 2 * (j₁ : ℝ))| ≤ 3 / 2 := by
    rw [show 2 * (j₀ : ℝ) - (1 / 2 + 2 * (j₁ : ℝ)) =
      (ξ - (1 / 2 + 2 * (j₁ : ℝ))) - (ξ - 2 * (j₀ : ℝ)) by ring]
    have h0 := sharpExampleSet_parts.2.1 hmem₀
    have h1 := sharpExampleSet_parts.2.1 hmem₁
    exact abs_le.mpr ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩
  have hlo : -(3 / 2 : ℝ) ≤ 2 * (j₀ : ℝ) - (1 / 2 + 2 * (j₁ : ℝ)) := (abs_le.mp hle).1
  have hhi : 2 * (j₀ : ℝ) - (1 / 2 + 2 * (j₁ : ℝ)) ≤ 3 / 2 := (abs_le.mp hle).2
  have hj_lo : (-1 : ℤ) ≤ j₀ - j₁ := by
    by_contra hlt
    have : (j₀ : ℝ) - j₁ ≤ -2 := by exact_mod_cast (by omega : j₀ - j₁ ≤ -2)
    linarith
  have hj_hi : j₀ - j₁ ≤ 1 := by
    by_contra hgt
    have : (2 : ℝ) ≤ (j₀ : ℝ) - j₁ := by exact_mod_cast (by omega : 2 ≤ j₀ - j₁)
    linarith
  have hne_neg1 : j₀ - j₁ ≠ -1 := by
    intro heq
    have : (j₀ : ℝ) = (j₁ : ℝ) - 1 := by exact_mod_cast (by omega : j₀ = j₁ - 1)
    linarith
  have h4 : j₀ = j₁ ∨ j₀ = j₁ + 1 := by omega
  rcases h4 with rfl | rfl
  · rcases hmem₀ with ⟨_, hlt⟩ | ⟨hge, hle0⟩ <;> rcases hmem₁ with ⟨hge1, hlt1⟩ | ⟨hge2, _⟩
    · linarith
    · linarith
    · linarith
    · have : ξ ≠ ((4 * j₀ + 3 : ℤ) : ℝ) / 2 := hne_half _; push_cast at this
      exact absurd (by linarith) this
  · push_cast at hmem₀
    rcases hmem₀ with ⟨hge, _⟩ | ⟨hge, _⟩ <;> rcases hmem₁ with ⟨_, hlt1⟩ | ⟨_, hle1⟩
    · linarith
    · have : ξ ≠ ((4 * j₁ + 4 : ℤ) : ℝ) / 2 := hne_half _; push_cast at this
      exact absurd (by linarith) this
    · linarith
    · linarith

private lemma sharpExample_tiles_ae :
    TilesAtLevelAEReal (sharpExampleSet.indicator 1) sharpExampleLambda 1 := by
  rw [tilesAtLevelAEReal_iff]
  have hnull : volume (⋃ m : ℤ, ({(m : ℝ) / 2} : Set ℝ)) = 0 :=
    measure_iUnion_null fun _ ↦ Real.volume_singleton
  have hae : ∀ᵐ ξ ∂volume, ξ ∉ ⋃ m : ℤ, ({(m : ℝ) / 2} : Set ℝ) := by
    rw [ae_iff, show {ξ : ℝ | ¬ ξ ∉ ⋃ m : ℤ, ({(m : ℝ) / 2} : Set ℝ)} =
      ⋃ m : ℤ, ({(m : ℝ) / 2} : Set ℝ) by ext x; simp]
    exact hnull
  filter_upwards [hae] with ξ hξ
  rw [indicator_one_tsum_eq_one_iff]
  have hne_half : ∀ m : ℤ, ξ ≠ (m : ℝ) / 2 := fun m hm ↦
    hξ (Set.mem_iUnion.mpr ⟨m, Set.mem_singleton_iff.mpr hm⟩)
  let k : ℤ := ⌊ξ / 2⌋
  have hk_lo : (2 * k : ℝ) < ξ := by
    rcases eq_or_lt_of_le (Int.floor_le (ξ / 2)) with heq | hlt
    · exact False.elim (hne_half (4 * k) (by push_cast; linarith))
    · linarith
  have hk_hi : ξ < 2 * k + 2 := by linarith [Int.lt_floor_add_one (ξ / 2)]
  have huniq : ∀ s₀ : sharpExampleLambda, ξ ∈ s₀.1 +ᵥ sharpExampleSet →
      ∃! s : sharpExampleLambda, ξ ∈ s.1 +ᵥ sharpExampleSet := fun s₀ hs₀ ↦ by
    refine ⟨s₀, hs₀, fun s₁ hs₁ ↦ ?_⟩
    by_contra hne
    have hmem₀ : ξ - s₀.1 ∈ sharpExampleSet := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hs₀
    have hmem₁ : ξ - s₁.1 ∈ sharpExampleSet := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hs₁
    rcases s₀.2 with ⟨j₀, hs₀_eq | hs₀_eq⟩ <;> rcases s₁.2 with ⟨j₁, hs₁_eq | hs₁_eq⟩
    · rw [hs₀_eq] at hmem₀; rw [hs₁_eq] at hmem₁
      have hj : j₀ ≠ j₁ := fun h ↦ hne (Subtype.ext (by rw [hs₀_eq, hs₁_eq, h]))
      have h0 := sharpExampleSet_parts.2.1 hmem₀
      have h1 := sharpExampleSet_parts.2.1 hmem₁
      have hdiff : |2 * (j₀ : ℝ) - 2 * (j₁ : ℝ)| ≤ 3 / 2 := by
        rw [show 2 * (j₀ : ℝ) - 2 * (j₁ : ℝ) = (ξ - 2 * (j₁ : ℝ)) - (ξ - 2 * (j₀ : ℝ)) by ring]
        exact abs_le.mpr ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩
      linarith [two_mul_int_sep hj]
    · rw [hs₀_eq] at hmem₀; rw [hs₁_eq] at hmem₁
      exact sharpExample_pair_disjoint hne_half j₀ j₁ ⟨hmem₀, hmem₁⟩
    · rw [hs₀_eq] at hmem₀; rw [hs₁_eq] at hmem₁
      exact sharpExample_pair_disjoint hne_half j₁ j₀ ⟨hmem₁, hmem₀⟩
    · rw [hs₀_eq] at hmem₀; rw [hs₁_eq] at hmem₁
      have hj : j₀ ≠ j₁ := fun h ↦ hne (Subtype.ext (by rw [hs₀_eq, hs₁_eq, h]))
      have h0 := sharpExampleSet_parts.2.1 hmem₀
      have h1 := sharpExampleSet_parts.2.1 hmem₁
      have hdiff : |2 * (j₀ : ℝ) - 2 * (j₁ : ℝ)| ≤ 3 / 2 := by
        rw [show 2 * (j₀ : ℝ) - 2 * (j₁ : ℝ) =
          (ξ - (1 / 2 + 2 * (j₁ : ℝ))) - (ξ - (1 / 2 + 2 * (j₀ : ℝ))) by ring]
        exact abs_le.mpr ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩
      linarith [two_mul_int_sep hj]
  have hm0 : ξ ≠ ((4 * k + 1 : ℤ) : ℝ) / 2 := hne_half (4 * k + 1)
  have hm1 : ξ ≠ ((4 * k + 2 : ℤ) : ℝ) / 2 := hne_half (4 * k + 2)
  have hm2 : ξ ≠ ((4 * k + 3 : ℤ) : ℝ) / 2 := hne_half (4 * k + 3)
  push_cast at hm0 hm1 hm2
  by_cases h1 : ξ < 2 * k + 1 / 2
  · exact huniq ⟨2 * k, k, Or.inl rfl⟩ <| by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
        Or.inl ⟨by linarith, by linarith⟩
  · by_cases h2 : ξ < 2 * k + 1
    · exact huniq ⟨1 / 2 + 2 * k, k, Or.inr rfl⟩ <| by
        simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
          Or.inl ⟨by linarith, by linarith⟩
    · by_cases h3 : ξ ≤ 2 * k + 3 / 2
      · exact huniq ⟨2 * k, k, Or.inl rfl⟩ <| by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
            Or.inr ⟨by linarith, by linarith⟩
      · exact huniq ⟨1 / 2 + 2 * k, k, Or.inr rfl⟩ <| by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
            Or.inr ⟨by linarith, by linarith⟩

private noncomputable def halfUnitFourier (η : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(1 / 2), Complex.exp (-(2 * Real.pi * t * η : ℝ) * Complex.I)

private lemma fourier_sharpExampleSet_eq (η : ℝ) :
    𝓕 (sharpExampleSet.indicator (fun _ ↦ (1 : ℂ))) η =
      (1 + Complex.exp (-(2 * Real.pi * η : ℝ) * Complex.I)) * halfUnitFourier η := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * t * η : ℝ) * Complex.I)
  have hg_cont : Continuous g := by fun_prop
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Icc (1 : ℝ) (3 / 2)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  have hsplit : (fun t : ℝ ↦ g t * sharpExampleSet.indicator (fun _ ↦ (1 : ℂ)) t) =
      fun t : ℝ ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator g t +
        (Set.Icc (1 : ℝ) (3 / 2)).indicator g t := by
    ext t
    rw [sharpExampleSet_def, Set.indicator_union_of_disjoint hdisj]
    by_cases h1 : t ∈ Set.Ico (0 : ℝ) (1 / 2)
    · have h2 : t ∉ Set.Icc (1 : ℝ) (3 / 2) := Set.disjoint_left.mp hdisj h1
      simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, mul_one, add_zero]
    · by_cases h2 : t ∈ Set.Icc (1 : ℝ) (3 / 2)
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add, mul_one]
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, mul_zero]
  have hint1 : Integrable ((Set.Ico (0 : ℝ) (1 / 2)).indicator g) volume :=
    (hg_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator
      measurableSet_Ico
  have hint2 : Integrable ((Set.Icc (1 : ℝ) (3 / 2)).indicator g) volume :=
    hg_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq_fn : (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) •
        sharpExampleSet.indicator (fun _ ↦ (1 : ℂ)) t) =
      fun t : ℝ ↦ g t * sharpExampleSet.indicator (fun _ ↦ (1 : ℂ)) t := by
    ext t; simp [g, smul_eq_mul]
  rw [heq_fn, hsplit, integral_add hint1 hint2, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Icc, setIntegral_congr_set Ico_ae_eq_Ioc,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hshift : ∫ t in (1 : ℝ)..(3 / 2), g t =
      Complex.exp (-(2 * Real.pi * η : ℝ) * Complex.I) * halfUnitFourier η := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := g) (a := (0 : ℝ)) (b := 1 / 2) 1
    simp only [zero_add, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hcomp
    rw [← hcomp]
    have hfun : (fun t : ℝ ↦ g (t + 1)) =
        fun t ↦ Complex.exp (-(2 * Real.pi * η : ℝ) * Complex.I) * g t := by
      ext t
      dsimp only [g]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    rfl
  rw [hshift]
  change halfUnitFourier η + Complex.exp (-(2 * Real.pi * η : ℝ) * Complex.I) *
    halfUnitFourier η = _
  ring

private lemma halfUnitFourier_eq_half_unit (η : ℝ) :
    halfUnitFourier η =
      (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * (η / 2) * u : ℝ) * Complex.I) := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (-(2 * Real.pi * (η / 2) * u : ℝ) * Complex.I)
  have hmul := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := 1 / 2)
    (c := 2) (by norm_num)
  simp only [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hmul
  rw [show (fun x : ℝ ↦ f (2 * x)) =
      fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * x * η : ℝ) * Complex.I) by
    ext x; dsimp only [f]; congr 1; push_cast; ring] at hmul
  simpa only [halfUnitFourier, one_div] using hmul

private lemma tsum_norm_unitFourier_sq (α : ℝ) :
    Summable (fun k : ℤ ↦
      ‖∫ u in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * (α + k) * u : ℝ) * Complex.I)‖ ^ 2) ∧
      ∑' k : ℤ,
        ‖∫ u in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * (α + k) * u : ℝ) * Complex.I)‖ ^ 2 =
        1 := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * α * t : ℝ) * Complex.I)
  have hfn : ∀ t : ℝ, ‖f t‖ = 1 := fun t ↦ by
    dsimp only [f]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have htsum := tsum_sq_fourierCoeffOn (zero_lt_one' ℝ) (MemLp.of_bound
    (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun t ↦ (hfn t).le))
  rw [show ((1 : ℝ) - 0)⁻¹ • ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 = 1 by simp [hfn]] at htsum
  have hmatch : ∀ k : ℤ,
      fourierCoeffOn (zero_lt_one' ℝ) f k =
        ∫ u in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * (α + k) * u : ℝ) * Complex.I) :=
    fun k ↦ by
      rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [fourier_coe_apply, smul_eq_mul]; dsimp only [f]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcongr : (∑' k : ℤ,
      ‖∫ u in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * (α + k) * u : ℝ) * Complex.I)‖ ^ 2) =
      ∑' k : ℤ, ‖fourierCoeffOn (zero_lt_one' ℝ) f k‖ ^ 2 :=
    tsum_congr fun k ↦ congrArg (‖·‖ ^ 2) (hmatch k).symm
  have heq : (∑' k : ℤ,
      ‖∫ u in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * (α + k) * u : ℝ) * Complex.I)‖ ^ 2) =
      1 := hcongr.trans htsum
  refine ⟨?_, heq⟩
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at heq
  norm_num at heq

private lemma exp_neg_two_pi_add_two_int (ξ : ℝ) (k : ℤ) :
    Complex.exp (-(2 * Real.pi * (ξ + 2 * (k : ℝ)) : ℝ) * Complex.I) =
      Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I) := by
  rw [show (-(2 * Real.pi * (ξ + 2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I =
    (-(2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I + ((-2 * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_neg_two_pi_add_half_two_int (ξ : ℝ) (k : ℤ) :
    Complex.exp (-(2 * Real.pi * (ξ + (1 / 2 + 2 * (k : ℝ))) : ℝ) * Complex.I) =
      -Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I) := by
  rw [show (-(2 * Real.pi * (ξ + (1 / 2 + 2 * (k : ℝ))) : ℝ) : ℂ) * Complex.I =
    ((-(2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I) +
      ((-2 * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_sub,
    Complex.exp_pi_mul_I, div_neg, div_one]

private lemma sharpExample_spectrum : IsSpectrumOfReal sharpExampleSet sharpExampleLambda := by
  rw [isSpectrumOfReal_iff_spectralSum sharpExampleSet_parts.1 sharpExampleSet_parts.2.2]
  intro ξ
  let f : ℝ → ℝ := fun η ↦ ‖𝓕 (sharpExampleSet.indicator (fun _ ↦ (1 : ℂ))) η‖ ^ 2
  let eFun : ℤ ⊕ ℤ → sharpExampleLambda :=
    Sum.elim (fun k ↦ ⟨2 * (k : ℝ), k, Or.inl rfl⟩)
      (fun k ↦ ⟨1 / 2 + 2 * (k : ℝ), k, Or.inr rfl⟩)
  have he_bij : Bijective eFun := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · rcases x with k₁ | k₁ <;> rcases y with k₂ | k₂
      · have hval : 2 * (k₁ : ℝ) = 2 * (k₂ : ℝ) := congrArg Subtype.val hxy
        have hre : (k₁ : ℝ) = k₂ := by linarith
        have hk : k₁ = k₂ := Int.cast_injective hre
        simp [hk]
      · have hval : 2 * (k₁ : ℝ) = 1 / 2 + 2 * (k₂ : ℝ) := congrArg Subtype.val hxy
        have : (4 * k₁ : ℤ) = 1 + 4 * k₂ := by
          exact_mod_cast (by linarith : 4 * (k₁ : ℝ) = 1 + 4 * (k₂ : ℝ))
        omega
      · have hval : 1 / 2 + 2 * (k₁ : ℝ) = 2 * (k₂ : ℝ) := congrArg Subtype.val hxy
        have : (1 + 4 * k₁ : ℤ) = 4 * k₂ := by
          exact_mod_cast (by linarith : 1 + 4 * (k₁ : ℝ) = 4 * (k₂ : ℝ))
        omega
      · have hval : 1 / 2 + 2 * (k₁ : ℝ) = 1 / 2 + 2 * (k₂ : ℝ) := congrArg Subtype.val hxy
        have hre : (k₁ : ℝ) = k₂ := by linarith
        have hk : k₁ = k₂ := Int.cast_injective hre
        simp [hk]
    · rcases y.2 with ⟨k, hy | hy⟩
      · exact ⟨Sum.inl k, Subtype.ext hy.symm⟩
      · exact ⟨Sum.inr k, Subtype.ext hy.symm⟩
  let e : ℤ ⊕ ℤ ≃ sharpExampleLambda := Equiv.ofBijective eFun he_bij
  change ∑' l : sharpExampleLambda, f (ξ + l.1) = 1
  rw [← e.tsum_eq]
  let z : ℂ := Complex.exp (-(2 * Real.pi * ξ : ℝ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  let g₀ : ℤ → ℝ := fun k ↦ f (ξ + 2 * (k : ℝ))
  let g₁ : ℤ → ℝ := fun k ↦ f (ξ + (1 / 2 + 2 * (k : ℝ)))
  have hg₀_eq : ∀ k : ℤ, g₀ k = ((1 / 4 : ℝ) * ‖1 + z‖ ^ 2) *
      ‖∫ u in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * (ξ / 2 + k) * u : ℝ) * Complex.I)‖ ^ 2 := fun k ↦ by
    dsimp only [g₀, f]
    rw [fourier_sharpExampleSet_eq, exp_neg_two_pi_add_two_int, halfUnitFourier_eq_half_unit,
      norm_mul, norm_mul, mul_pow, mul_pow]
    have hn : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hn, show (ξ + 2 * (k : ℝ)) / 2 = ξ / 2 + k by ring]
    change (‖1 + z‖ ^ 2) * ((1 / 4 : ℝ) * _) = _
    ring
  have hg₁_eq : ∀ k : ℤ, g₁ k = ((1 / 4 : ℝ) * ‖1 - z‖ ^ 2) *
      ‖∫ u in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * ((ξ / 2 + 1 / 4) + k) * u : ℝ) * Complex.I)‖ ^ 2 :=
    fun k ↦ by
      dsimp only [g₁, f]
      rw [fourier_sharpExampleSet_eq, exp_neg_two_pi_add_half_two_int,
        halfUnitFourier_eq_half_unit, norm_mul, norm_mul, mul_pow, mul_pow]
      have hn : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
      rw [hn, show (ξ + (1 / 2 + 2 * (k : ℝ))) / 2 = (ξ / 2 + 1 / 4) + k by ring,
        ← sub_eq_add_neg]
      change (‖1 - z‖ ^ 2) * ((1 / 4 : ℝ) * _) = _
      ring
  obtain ⟨hs0, hts0⟩ := tsum_norm_unitFourier_sq (ξ / 2)
  obtain ⟨hs1, hts1⟩ := tsum_norm_unitFourier_sq (ξ / 2 + 1 / 4)
  have hsg₀ : Summable g₀ := by
    rw [show g₀ = fun k ↦ ((1 / 4 : ℝ) * ‖1 + z‖ ^ 2) * _ from funext hg₀_eq]
    exact hs0.mul_left _
  have hsg₁ : Summable g₁ := by
    rw [show g₁ = fun k ↦ ((1 / 4 : ℝ) * ‖1 - z‖ ^ 2) * _ from funext hg₁_eq]
    exact hs1.mul_left _
  have heq_comp : (fun s : ℤ ⊕ ℤ ↦ f (ξ + (e s).1)) = Sum.elim g₀ g₁ := by
    ext s; rcases s with k | k <;> rfl
  rw [heq_comp, Summable.tsum_sum hsg₀ hsg₁]
  have hval₀ : (∑' k : ℤ, g₀ k) = (1 / 4 : ℝ) * ‖1 + z‖ ^ 2 := by
    rw [show g₀ = fun k ↦ ((1 / 4 : ℝ) * ‖1 + z‖ ^ 2) * _ from funext hg₀_eq,
      tsum_mul_left, hts0, mul_one]
  have hval₁ : (∑' k : ℤ, g₁ k) = (1 / 4 : ℝ) * ‖1 - z‖ ^ 2 := by
    rw [show g₁ = fun k ↦ ((1 / 4 : ℝ) * ‖1 - z‖ ^ 2) * _ from funext hg₁_eq,
      tsum_mul_left, hts1, mul_one]
  change (∑' k : ℤ, g₀ k) + (∑' k : ℤ, g₁ k) = 1
  rw [hval₀, hval₁]
  have hpara : ‖(1 : ℂ) + z‖ ^ 2 + ‖(1 : ℂ) - z‖ ^ 2 = 2 * (‖(1 : ℂ)‖ ^ 2 + ‖z‖ ^ 2) := by
    simpa only [sq] using parallelogram_law_with_norm ℂ (1 : ℂ) z
  rw [← mul_add, hpara, norm_one, hz_norm]
  norm_num

/-- Sharpness properties at $L = 3/2$: `sharpExampleSet` has measure $1$, lies in $[0, 3/2]$,
and admits $\Lambda = \{0, 1/2\} + 2\mathbb{Z} \neq \mathbb{Z}$ (with $0 \in \Lambda$ and
$\Lambda$ discrete) as both a tiling set and a spectrum. -/
theorem sharpExample_properties :
    (MeasurableSet sharpExampleSet ∧ sharpExampleSet ⊆ Set.Icc 0 (3 / 2) ∧
      volume sharpExampleSet = 1) ∧
    ((0 : ℝ) ∈ sharpExampleLambda ∧ DiscreteTopology ↥sharpExampleLambda) ∧
    (IsTranslationalTileByReal sharpExampleSet sharpExampleLambda ∧
      TilesAtLevelAEReal (sharpExampleSet.indicator 1) sharpExampleLambda 1) ∧
    IsSpectrumOfReal sharpExampleSet sharpExampleLambda ∧
    sharpExampleLambda ≠ Set.range (Int.cast : ℤ → ℝ) := by
  have h0 : (0 : ℝ) ∈ sharpExampleLambda := ⟨0, Or.inl (by norm_num)⟩
  have hdisc : DiscreteTopology ↥sharpExampleLambda :=
    discreteTopology_of_separated (by norm_num) sharpExampleLambda_sep
  have htile_by : IsTranslationalTileByReal sharpExampleSet sharpExampleLambda :=
    isTranslationalTileByReal_of_tilesAtLevelAEReal
      sharpExampleSet_parts.1
      (by rw [sharpExampleSet_parts.2.2]; exact zero_lt_one)
      (by rw [sharpExampleSet_parts.2.2]; exact ENNReal.one_lt_top)
      sharpExample_tiles_ae
  have hne_int : sharpExampleLambda ≠ Set.range (Int.cast : ℤ → ℝ) := by
    intro h
    have hmem : (1 / 2 : ℝ) ∈ sharpExampleLambda := ⟨0, Or.inr (by norm_num)⟩
    rw [h] at hmem
    obtain ⟨k, hk⟩ := hmem
    have : 2 * k = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
    omega
  exact ⟨sharpExampleSet_parts, ⟨h0, hdisc⟩, ⟨htile_by, sharpExample_tiles_ae⟩,
    sharpExample_spectrum, hne_int⟩

end SharpExample

end Papers.arxiv_2508_15159

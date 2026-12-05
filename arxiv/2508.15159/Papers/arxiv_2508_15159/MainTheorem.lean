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

public import PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrality
public import PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrumProjection
public import PaperLib.Analysis.Fourier.SpectralMeasure.SpectralWeakTiling
public import PaperLib.Analysis.Fourier.SpectralMeasure.WeakTiling
public import PaperLib.Analysis.TranslationalTiling.PackingTilingEquiv
public import Papers.arxiv_2508_15159.NearIntervalOverlap
public import Papers.arxiv_2508_15159.LatticeWeakTiling
public import Papers.arxiv_2508_15159.SecondFactorSpectrality

/-!
# Spectrality of Product Sets with a Perturbed Interval Factor: Main Theorem

Formalization of the main theorem and literature framework from Sections 1, 2, and 4 of
Ramabadran and van Vliet (2025):

1. **Product spectrality framework (Section 1 & Section 2)**:
   - `conjecture_1_1`: Kolountzakis's product spectrality conjecture
     (`ProductSpectralityConjecture`).
   - `kolountzakis_product_spectral_of_factors` and
     `kolountzakis_product_spectral_of_factors_real`:
     products of spectral sets are spectral (`[Kol24]`).
   - `thm_2_2` and `thm_2_2_real`: Kolountzakis's packing--tiling equivalence (`[K99]`).
   - `thm_2_3`: product spectrum projection and volume obstruction (`[K16]`, `[GL20]`).
   - `thm_2_4` and `thm_2_4_real`: Lev--Matolcsi weak tiling theorem (`[LM22]`).
   - `thm_2_5`: product weak tiling characterization (`[KLM]`).
2. **Main theorem (Section 4)**:
   - `thm_main`: if $E \subseteq [0, 3/2 - \varepsilon]$ ($\varepsilon > 0$) and
     $F \subseteq \mathbb{R}^n$ are bounded measurable sets of Lebesgue measure $1$ such that
     $E \times F$ is spectral, then both $E$ and $F$ are spectral.
   - `thm_main_iff`: under the same hypotheses, $E \times F$ is spectral if and only if both
     $E$ and $F$ are spectral.
   - `thm_main_nonvacuous`: explicit witness $E = [0, 1)$, $F = [0, 1)^n$, $\varepsilon = 1/4$
     jointly satisfying all hypotheses of `thm_main`.

## Source correspondence

`paper.tex`: Abstract (lines 98--100), Section 1 (lines 103--138,
`\label{thm_main}`), Section 2 (lines 146--186), and Section 4 (lines 271--277).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_15159

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise

/-! ### 1. Product Spectrality Conjecture and Literature Preliminaries -/

section Preliminaries

/-- **Kolountzakis's product spectrality conjecture**: for bounded measurable sets
$E \subseteq \mathbb{R}^m$ and $F \subseteq \mathbb{R}^n$, $E \times F$ is spectral if and only
if both $E$ and $F$ are spectral. -/
def conjecture_1_1 (m n : ℕ) : Prop :=
  MeasureTheory.ProductSpectralityConjecture m n

/-- Definitional equality for `conjecture_1_1`. -/
theorem conjecture_1_1_def (m n : ℕ) :
    conjecture_1_1 m n = MeasureTheory.ProductSpectralityConjecture m n := by rfl

@[simp]
theorem conjecture_1_1_iff {m n : ℕ} :
    conjecture_1_1 m n ↔
      ∀ (E : Set (EuclideanSpace ℝ (Fin m))) (F : Set (EuclideanSpace ℝ (Fin n))),
        Bornology.IsBounded E → MeasurableSet E →
        Bornology.IsBounded F → MeasurableSet F →
        (IsSpectralSet (prodEuclideanSet E F) ↔ IsSpectralSet E ∧ IsSpectralSet F) := by
  rw [conjecture_1_1_def, productSpectralityConjecture_iff]

/-- **Product of spectral sets**: if $E \subseteq \mathbb{R}^m$ and $F \subseteq \mathbb{R}^n$
are spectral sets, then their product `prodEuclideanSet E F` is spectral in
$\mathbb{R}^{m + n}$. -/
theorem kolountzakis_product_spectral_of_factors {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsSpectralSet E) (hF : IsSpectralSet F) :
    IsSpectralSet (prodEuclideanSet E F) :=
  hE.prodEuclideanSet hF

/-- One-dimensional first-factor companion for products of spectral sets: if $E \subseteq
\mathbb{R}$ is spectral (`IsSpectralSetReal E`) and $F \subseteq \mathbb{R}^n$ is spectral, then
`prodEuclideanSet (finOne '' E) F` is spectral in $\mathbb{R}^{1 + n}$. -/
theorem kolountzakis_product_spectral_of_factors_real {n : ℕ}
    {E : Set ℝ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsSpectralSetReal E) (hF : IsSpectralSet F) :
    IsSpectralSet (prodEuclideanSet (finOne '' E) F) :=
  (isSpectralSetReal_iff.mp hE).prodEuclideanSet hF

/-- **Kolountzakis's packing--tiling equivalence**: if $f, g : \mathbb{R}^d \to \mathbb{R}$ are
nonnegative with $\int f = \int g = 1$ and both functionally pack $\mathbb{R}^d$ almost
everywhere along $\Lambda$, then $f$ tiles $\mathbb{R}^d$ a.e. at level $1$ along $\Lambda$ if
and only if $g$ does. -/
theorem thm_2_2 {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_one : ∫ x, f x ∂volume = 1) (hg_one : ∫ x, g x ∂volume = 1)
    (hf_pack : IsFunctionalPackingAE f Λ) (hg_pack : IsFunctionalPackingAE g Λ) :
    TilesAtLevelAE f Λ 1 ↔ TilesAtLevelAE g Λ 1 := by
  have hf_int : Integrable f volume := by
    by_contra h
    rw [integral_undef h] at hf_one
    exact zero_ne_one hf_one
  have hg_int : Integrable g volume := by
    by_contra h
    rw [integral_undef h] at hg_one
    exact zero_ne_one hg_one
  exact tilesAtLevelAE_iff_of_isFunctionalPackingAE hf_int hg_int hf_nn hg_nn
    hf_one hg_one hf_pack hg_pack

/-- One-dimensional **Kolountzakis's packing--tiling equivalence**: if $f, g : \mathbb{R} \to
\mathbb{R}$ are nonnegative with $\int f = \int g = 1$ and both functionally pack $\mathbb{R}$
almost everywhere along $\Lambda$, then $f$ tiles $\mathbb{R}$ a.e. at level $1$ along $\Lambda$
if and only if $g$ does. -/
theorem thm_2_2_real {f g : ℝ → ℝ} {Λ : Set ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_one : ∫ x, f x ∂volume = 1) (hg_one : ∫ x, g x ∂volume = 1)
    (hf_pack : IsFunctionalPackingAEReal f Λ) (hg_pack : IsFunctionalPackingAEReal g Λ) :
    TilesAtLevelAEReal f Λ 1 ↔ TilesAtLevelAEReal g Λ 1 := by
  have hf_int : Integrable f volume := by
    by_contra h
    rw [integral_undef h] at hf_one
    exact zero_ne_one hf_one
  have hg_int : Integrable g volume := by
    by_contra h
    rw [integral_undef h] at hg_one
    exact zero_ne_one hg_one
  exact tilesAtLevelAEReal_iff_of_isFunctionalPackingAEReal hf_int hg_int hf_nn hg_nn
    hf_one hg_one hf_pack hg_pack

/-- **Product spectrum projection and volume obstruction**: suppose $E, D \subseteq \mathbb{R}^m$
and $F \subseteq \mathbb{R}^n$ are measurable sets with $\mathrm{vol}(E) = \mathrm{vol}(F) = 1$
such that $\widehat{\mathbf{1}_E}(d_1 - d_2) \neq 0$ for all $d_1, d_2 \in D$. Then:
1. if $\mathrm{vol}(D) = 1$ and `prodEuclideanSet E F` is spectral, then $F$ is spectral;
2. if $\mathrm{vol}(D) > 1$, then neither $E$ nor `prodEuclideanSet E F` is spectral. -/
theorem thm_2_3 {m n : ℕ}
    {E D : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE_meas : MeasurableSet E) (hE_vol : volume E = 1)
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1)
    (hD_meas : MeasurableSet D)
    (hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, fourierMeasure (volume.restrict E) (d₁ - d₂) ≠ 0) :
    (volume D = 1 → IsSpectralSet (prodEuclideanSet E F) → IsSpectralSet F) ∧
      (1 < volume D → ¬ IsSpectralSet E ∧ ¬ IsSpectralSet (prodEuclideanSet E F)) :=
  ⟨fun hD_vol hprod ↦ isSpectralSet_of_prodEuclideanSet_spectral
      hE_meas hE_vol hF_meas hF_vol hD_meas hD_vol hdiff hprod,
   fun hD_vol ↦
    ⟨not_isSpectralSet_of_difference_avoiding hE_meas hE_vol hD_meas hD_vol hdiff,
     not_isSpectralSet_of_prodEuclideanSet_of_volume_gt_one
       hE_meas hE_vol hF_meas hF_vol hD_meas hD_vol hdiff⟩⟩

/-- **Lev--Matolcsi weak tiling theorem**: every bounded spectral set
$\Omega \subseteq \mathbb{R}^d$ weakly tiles its complement. -/
theorem thm_2_4 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω) (hspec : IsSpectralSet Ω) :
    WeaklyTilesComplement Ω :=
  hspec.weaklyTilesComplement hbdd

/-- One-dimensional **Lev--Matolcsi weak tiling theorem**: every bounded spectral set
$E \subseteq \mathbb{R}$ weakly tiles its complement. -/
theorem thm_2_4_real {E : Set ℝ}
    (hbdd : Bornology.IsBounded E) (hspec : IsSpectralSetReal E) :
    WeaklyTilesComplementReal E := by
  have hspec' := isSpectralSetReal_iff.mp hspec
  rw [finOne_def] at hspec'
  exact IsSpectralSet.weaklyTilesComplementReal hbdd hspec'

/-- **Product weak tiling characterization**: for bounded measurable sets
$E \subseteq \mathbb{R}^m$ and $F \subseteq \mathbb{R}^n$, `prodEuclideanSet E F` weakly tiles its
complement if and only if both $E$ and $F$ weakly tile their complements. -/
theorem thm_2_5 {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hbddE : Bornology.IsBounded E) (hmeasE : MeasurableSet E)
    (hbddF : Bornology.IsBounded F) (hmeasF : MeasurableSet F) :
    WeaklyTilesComplement (prodEuclideanSet E F) ↔
      WeaklyTilesComplement E ∧ WeaklyTilesComplement F :=
  weaklyTilesComplement_prodEuclideanSet_iff hbddE hmeasE hbddF hmeasF

end Preliminaries

/-! ### 2. Main Theorem and Non-Vacuity Witness -/

section MainTheorem

private lemma norm_finOne (t : ℝ) : ‖finOne t‖ = |t| := by
  have hsq : ‖finOne t‖ ^ 2 = |t| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [finOne_apply, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma isBounded_image_finOne_of_subset_Icc {E : Set ℝ} {L : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) : Bornology.IsBounded (finOne '' E) := by
  have hEbdd : Bornology.IsBounded E := isCompact_Icc.isBounded.subset hsub
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hEbdd
  rw [Metric.isBounded_image_iff]
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, ← finOne_sub, norm_finOne, ← Real.dist_eq]
  exact hC hx hy

private lemma tilesAtLevelAEReal_indicator_congr_ae {E E' Λ : Set ℝ}
    (hΛ : Λ.Countable) (hae : E' =ᵐ[volume] E)
    (htile : TilesAtLevelAEReal (E'.indicator 1) Λ 1) :
    TilesAtLevelAEReal (E.indicator 1) Λ 1 := by
  let Δ : Set ℝ := (E' \ E) ∪ (E \ E')
  have hΔ : volume Δ = 0 :=
    measure_union_null (ae_eq_set.mp hae).1 (ae_eq_set.mp hae).2
  have hU : volume (⋃ t ∈ Λ, t +ᵥ Δ) = 0 :=
    (measure_biUnion_null_iff hΛ).mpr fun t _ ↦ by rw [measure_vadd]; exact hΔ
  have hae_not : ∀ᵐ ξ ∂volume, ξ ∉ ⋃ t ∈ Λ, t +ᵥ Δ := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hU
  rw [tilesAtLevelAEReal_iff] at htile ⊢
  filter_upwards [htile, hae_not] with ξ ⟨hsumm, hsum⟩ hnot
  have hfun : (fun s : Λ ↦ E.indicator (1 : ℝ → ℝ) (ξ - s.1)) =
      fun s : Λ ↦ E'.indicator (1 : ℝ → ℝ) (ξ - s.1) := by
    ext s
    have hnotΔ : ξ - s.1 ∉ Δ := fun hmem ↦ hnot <| Set.mem_iUnion₂.mpr ⟨s.1, s.2, by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hmem⟩
    have heq_mem : ξ - s.1 ∈ E ↔ ξ - s.1 ∈ E' :=
      ⟨fun hE ↦ by_contra fun hE' ↦ hnotΔ (Or.inr ⟨hE, hE'⟩),
       fun hE' ↦ by_contra fun hE ↦ hnotΔ (Or.inl ⟨hE', hE⟩)⟩
    by_cases hE : ξ - s.1 ∈ E
    · simp [hE, heq_mem.mp hE]
    · simp [hE, mt heq_mem.mpr hE]
  rw [hfun]
  exact ⟨hsumm, hsum⟩

/-- **Main theorem**: if $E \subseteq [0, 3/2 - \varepsilon]$ ($\varepsilon > 0$) is measurable
with Lebesgue measure $1$, $F \subseteq \mathbb{R}^n$ is bounded and measurable with Lebesgue
measure $1$, and `prodEuclideanSet (finOne '' E) F` is spectral in $\mathbb{R}^{1 + n}$, then $E$
is spectral in $\mathbb{R}$ (`IsSpectralSetReal E`) and $F$ is spectral in $\mathbb{R}^n$
(`IsSpectralSet F`). -/
theorem thm_main {n : ℕ} {E : Set ℝ} {F : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hε : 0 < ε) (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc 0 (3 / 2 - ε))
    (hE_vol : volume E = 1) (hF_bdd : Bornology.IsBounded F)
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1)
    (hprod : IsSpectralSet (prodEuclideanSet (finOne '' E) F)) :
    IsSpectralSetReal E ∧ IsSpectralSet F := by
  have hE_fin_meas : MeasurableSet (finOne '' E) := measurableSet_image_finOne_iff.mpr hE_meas
  have hE_fin_bdd : Bornology.IsBounded (finOne '' E) :=
    isBounded_image_finOne_of_subset_Icc hE_sub
  have hprod_bdd : Bornology.IsBounded (prodEuclideanSet (finOne '' E) F) :=
    isBounded_prodEuclideanSet_iff.mpr (Or.inr (Or.inr ⟨hE_fin_bdd, hF_bdd⟩))
  have hwt_prod : WeaklyTilesComplement (prodEuclideanSet (finOne '' E) F) :=
    thm_2_4 hprod_bdd hprod
  have hwt_finOne : WeaklyTilesComplement (finOne '' E) :=
    ((thm_2_5 hE_fin_bdd hE_fin_meas hF_bdd hF_meas).mp hwt_prod).1
  have hwt_E : WeaklyTilesComplementReal E := by
    refine (weaklyTilesComplementReal_iff_finOne E).mpr ?_
    rwa [← finOne_def]
  obtain ⟨E', hE'_meas, _, hE'_sub, hae_E', hE'_vol, hE'_sup, hE'_inf⟩ :=
    exists_ae_eq_subset_essSup_essInf hE_meas hE_sub hE_vol
  have hwt_E' : WeaklyTilesComplementReal E' := hwt_E.congr_ae hE'_meas hae_E'.symm
  obtain ⟨μ, hμ⟩ := weaklyTilesComplementReal_iff.mp hwt_E'
  have htile_E' : TilesAtLevelAEReal (E'.indicator 1) (Set.range (Int.cast : ℤ → ℝ)) 1 :=
    prop_3_1_tiles_int rfl hε hE'_meas hE'_sub hE'_vol hE'_sup hE'_inf hμ
  have htile_E : TilesAtLevelAEReal (E.indicator 1) (Set.range (Int.cast : ℤ → ℝ)) 1 :=
    tilesAtLevelAEReal_indicator_congr_ae (Set.countable_range _) hae_E' htile_E'
  have hE_pos : 0 < volume E := by rw [hE_vol]; exact zero_lt_one
  have hE_fin : volume E < ⊤ := by rw [hE_vol]; exact ENNReal.one_lt_top
  have htile_by : IsTranslationalTileByReal E (Set.range (Int.cast : ℤ → ℝ)) :=
    isTranslationalTileByReal_of_tilesAtLevelAEReal hE_meas hE_pos hE_fin htile_E
  obtain ⟨_, hpair_E⟩ := isSpectralPairReal_of_tilesAtLevelAEReal_int hE_meas htile_E
  have hE_spec : IsSpectralSetReal E := by
    rw [isSpectralSetReal_iff_exists_spectrum]
    refine ⟨Set.range (Int.cast : ℤ → ℝ), ?_⟩
    rw [isSpectrumOfReal_iff]
    refine ⟨hE_meas, hE_pos, hE_fin, ?_⟩
    have hvol1 : volume (finOne '' E) = 1 := (volume_image_finOne E).trans hE_vol
    rw [hvol1, inv_one, one_smul, finOne_def]
    exact hpair_E
  have hF_spec : IsSpectralSet F :=
    prop_3_3 rfl hε hE_meas hE_sub hE_vol htile_by hF_meas hF_vol hprod
  exact ⟨hE_spec, hF_spec⟩

/-- Characterization of spectrality for products with a perturbed interval factor: under the
hypotheses of `thm_main`, `prodEuclideanSet (finOne '' E) F` is spectral if and only if both
`E` and `F` are spectral. -/
theorem thm_main_iff {n : ℕ} {E : Set ℝ} {F : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hε : 0 < ε) (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc 0 (3 / 2 - ε))
    (hE_vol : volume E = 1) (hF_bdd : Bornology.IsBounded F)
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1) :
    IsSpectralSet (prodEuclideanSet (finOne '' E) F) ↔ IsSpectralSetReal E ∧ IsSpectralSet F :=
  ⟨thm_main hε hE_meas hE_sub hE_vol hF_bdd hF_meas hF_vol,
   fun ⟨hE, hF⟩ ↦ kolountzakis_product_spectral_of_factors_real hE hF⟩

/-- Explicit non-vacuity witness for `thm_main` in every dimension `n : ℕ`: the half-open unit
interval $E = [0, 1)$, the unit cube $F = [0, 1)^n$, and $\varepsilon = 1/4$ jointly satisfy
every hypothesis of `thm_main`. -/
theorem thm_main_nonvacuous (n : ℕ) :
    let E : Set ℝ := Set.Ico 0 1
    let F : Set (EuclideanSpace ℝ (Fin n)) := unitCubeIco n
    let ε : ℝ := 1 / 4
    0 < ε ∧ MeasurableSet E ∧ E ⊆ Set.Icc 0 (3 / 2 - ε) ∧ volume E = 1 ∧
      Bornology.IsBounded F ∧ MeasurableSet F ∧ volume F = 1 ∧
      IsSpectralSet (prodEuclideanSet (finOne '' E) F) := by
  have hE_eq : finOne '' Set.Ico (0 : ℝ) 1 = unitCubeIco 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ico, mem_unitCubeIco_iff]
    refine ⟨?_, fun hx ↦ ⟨x 0, hx 0, finOne_coord_zero x⟩⟩
    rintro ⟨t, ht, rfl⟩ i
    simpa [finOne_apply] using ht
  have hprod :
      IsSpectralSet (prodEuclideanSet (finOne '' Set.Ico (0 : ℝ) 1) (unitCubeIco n)) := by
    rw [hE_eq]
    exact (isSpectralSet_unitCubeIco 1).prodEuclideanSet (isSpectralSet_unitCubeIco n)
  exact ⟨by norm_num, measurableSet_Ico, fun _ ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩,
    by rw [Real.volume_Ico]; norm_num,
    (isCompact_unitCube n).isBounded.subset (unitCubeIco_subset_unitCube n),
    measurableSet_unitCubeIco n, volume_unitCubeIco n, hprod⟩

end MainTheorem

end Papers.arxiv_2508_15159

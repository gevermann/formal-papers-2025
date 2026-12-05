module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis,
"Fuglede's conjecture on orthogonal bases of exponentials", arXiv:2509.05782 (v1),
https://arxiv.org/abs/2509.05782v1. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2509_05782/README.md.
-/

public import PaperLib.Analysis.Fourier.LatticeFuglede.LatticeTheorem

/-!
# Introduction, Definitions, and Fuglede's Lattice Theorem (`arXiv:2509.05782`, §1–§2)

Formalizes Section 1 (`\label{conj:fuglede}`, `\eqref{tiling}`, `\eqref{f-tiling}`,
spectrality, translation non-uniqueness of spectra, and Theorem 1 `\label{th:lattice}`) and
formalizable remarks in Section 2 (spectral probability measures and the connection to the
unbounded formulation) of Mihail N. Kolountzakis, *Fuglede's conjecture on orthogonal bases of
exponentials* (`arXiv:2509.05782v1`).

1. **Conjecture 1**: `MeasureTheory.FugledeConjectureBounded d`,
   equivalences with `IsSpectralSet` and finite-volume bounded formulations (noting that
   `MeasurableSet Ω` is explicit in the Lebesgue $L^2(\Omega)$ model and `volume Ω < ⊤` follows
   automatically from `Bornology.IsBounded Ω`), conditional forward/backward eliminators, link
   to `MeasureTheory.FugledeConjecture`, and the $d = 0$ base case.
2. **Translational tiling and level-$\ell$ functional tiling (`\eqref{tiling}`,
   `\eqref{f-tiling}`)**:
   characterization of `IsTranslationalTile` and `IsTranslationalTileWith` via countable
   translation sets satisfying $\sum_{t \in T} \mathbf{1}_\Omega(x - t) = 1$ a.e.
   (`TilesAtLevelAE`), specialization of functional tiling at level $\ell$ to indicator tiling at
   level $1$, scaling/translation invariances, and uniform density for integrable nonnegative tiles
   at positive level $\ell$.
3. **Spectrality and translation non-uniqueness of spectra**: `HilbertBasis` characterization of
   `IsExponentialOrthogonalBasis` and `IsSpectralSet`, invariance under frequency translations
   $a + \Lambda$, existence of infinitely many distinct shifted spectra in every dimension $d \ge 1$
   via uniform discreteness, and uniqueness in $d = 0$.
4. **Theorem 1 and spectral probability measures**: intrinsic Pontryagin
   dual characterization of $A^{-\mathsf{T}}\mathbb{Z}^d$, Fuglede's lattice theorem in both
   nonsingular matrix form and continuous linear equivalence form (including `IsSpectralPair`
   formulations for normalized Lebesgue probability measures), and a discrete singular spectral
   probability measure remark in $\mathbb{R}^2$.
5. **Intended-domain non-vacuity witnesses (`d = 2`)**: sheared/dilated fundamental
   parallelogram $A[0, 1)^2$ and dilated cube $[0, 2)^2$ with positive lattice/dual-spectrum and
   shifted-spectrum witnesses, contrasted with $[0, 1)^2$ failing lattice tiling/spectrality for
   $A\mathbb{Z}^2$ / $A^{-\mathsf{T}}\mathbb{Z}^2$ and $2\mathbb{Z}^2$ / $\frac{1}{2}\mathbb{Z}^2$.

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* `fugledeConjectureBounded_iff_isSpectralSet`,
  `fugledeConjectureBounded_iff_of_lt_top`,
  `isTranslationalTile_iff_exists_isExponentialOrthogonalBasis_of_bounded`,
  `exists_isExponentialOrthogonalBasis_of_isTranslationalTile_of_bounded`,
  `isTranslationalTile_of_isExponentialOrthogonalBasis_of_bounded`,
  `isSpectralSet_iff_isTranslationalTile_of_fugledeConjectureBounded`,
  `isSpectralSet_iff_isTranslationalTile_of_fugledeConjecture_of_bounded`,
  `dim_zero_tiling_and_spectrum`
* `isTranslationalTileWith_iff_ae_tsum_indicator_eq_one`,
  `isTranslationalTile_iff_exists_countable_ae_tsum_eq_one`,
  `tilesAtLevelAE_indicator_one_iff_isTranslationalTileWith`,
  `tilesAtLevelAE_const_mul`,
  `tilesAtLevelAE_iff_level_one`,
  `tilesAtLevelAE_level_nonneg`,
  `nonempty_of_tilesAtLevelAE_of_pos`,
  `tilesAtLevelAE_vadd_right_iff`,
  `integral_pos_of_tilesAtLevelAE_of_pos`,
  `hasUniformDensity_of_tilesAtLevelAE_pos`
* `isExponentialOrthogonalBasis_iff_exists_hilbertBasis`,
  `isSpectralSet_iff_exists_hilbertBasis_exp`,
  `exists_vadd_ne_spectrum_of_isExponentialOrthogonalBasis`,
  `exists_ne_spectrum_of_isExponentialOrthogonalBasis`,
  `infinite_spectra_of_isExponentialOrthogonalBasis`,
  `unique_spectrum_dim_zero`
* `mem_dualMatrixLattice_iff_forall_inner_int`,
  `isTranslationalTileWith_matrixLattice_iff_isSpectralPair`,
  `isTranslationalTileWith_matrixLattice_iff_isSpectralPair_of_pos_fin`,
  `isTranslationalTile_and_isSpectralSet_of_isTranslationalTileWith_matrixLattice`,
  `isTranslationalTileWith_image_zLattice_iff_isSpectralPair`,
  `isSpectralMeasure_normalized_restrict_iff_exists_spectrum`,
  `exists_singular_isSpectralPair_finTwo`
* `shearDilateMatFinTwo`,
  `shearDilateMatFinTwo_def`,
  `det_shearDilateMatFinTwo`,
  `shearParallelogramFinTwo`,
  `shearParallelogramFinTwo_def`,
  `measurableSet_shearParallelogramFinTwo`,
  `isBounded_shearParallelogramFinTwo`,
  `volume_shearParallelogramFinTwo`,
  `positive_witness_shearParallelogram_finTwo`,
  `positive_witness_dilatedCube_finTwo`,
  `negative_witness_unitCubeIco_shear_finTwo`,
  `negative_witness_dilatedCube_and_centeredCube_finTwo`

## Source correspondence

`mk.tex` (`arXiv:2509.05782v1`):
* `\label{conj:fuglede}` (lines 168–170): `FugledeConjectureBounded`,
  `fugledeConjectureBounded_iff_isSpectralSet`, `fugledeConjectureBounded_iff_of_lt_top`,
  `isTranslationalTile_iff_exists_isExponentialOrthogonalBasis_of_bounded`,
  `exists_isExponentialOrthogonalBasis_of_isTranslationalTile_of_bounded`,
  `isTranslationalTile_of_isExponentialOrthogonalBasis_of_bounded`,
  `isSpectralSet_iff_isTranslationalTile_of_fugledeConjectureBounded`,
  `isSpectralSet_iff_isTranslationalTile_of_fugledeConjecture_of_bounded`,
  `dim_zero_tiling_and_spectrum`.
* `\eqref{tiling}` & `\eqref{f-tiling}` (lines 172–180):
  `isTranslationalTileWith_iff_ae_tsum_indicator_eq_one`,
  `isTranslationalTile_iff_exists_countable_ae_tsum_eq_one`,
  `tilesAtLevelAE_indicator_one_iff_isTranslationalTileWith`, `tilesAtLevelAE_const_mul`,
  `tilesAtLevelAE_iff_level_one`, `tilesAtLevelAE_level_nonneg`,
  `nonempty_of_tilesAtLevelAE_of_pos`, `tilesAtLevelAE_vadd_right_iff`,
  `integral_pos_of_tilesAtLevelAE_of_pos`, `hasUniformDensity_of_tilesAtLevelAE_pos`.
* Spectrality & non-uniqueness of spectra (lines 182–188):
  `isExponentialOrthogonalBasis_iff_exists_hilbertBasis`,
  `isSpectralSet_iff_exists_hilbertBasis_exp`, `isExponentialOrthogonalBasis_vadd_right_iff`,
  `exists_vadd_ne_spectrum_of_isExponentialOrthogonalBasis`,
  `exists_ne_spectrum_of_isExponentialOrthogonalBasis`,
  `infinite_spectra_of_isExponentialOrthogonalBasis`, `unique_spectrum_dim_zero`.
* Theorem 1 (`\label{th:lattice}`, lines 190–194): `mem_dualMatrixLattice_iff_forall_inner_int`,
  `isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual`,
  `isTranslationalTileWith_matrixLattice_iff_isSpectralPair`,
  `isTranslationalTileWith_matrixLattice_iff_isSpectralPair_of_pos_fin`,
  `isTranslationalTile_and_isSpectralSet_of_isTranslationalTileWith_matrixLattice`,
  `isTranslationalTileWith_image_zLattice_iff`,
  `isTranslationalTileWith_image_zLattice_iff_isSpectralPair`.
* Section 2 remarks (lines 195–200): `FugledeConjecture.fugledeConjectureBounded`,
  `isSpectralMeasure_normalized_restrict_iff_exists_spectrum`,
  `exists_singular_isSpectralPair_finTwo`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace
  Topology

/-! ### 1. Conjecture 1 (Bounded Fuglede Conjecture) -/

section Conjecture1

/-- Reformulation of `MeasureTheory.FugledeConjectureBounded` in terms of `IsSpectralSet`:
every bounded measurable set $\Omega \subseteq \mathbb{R}^d$ of positive measure tiles by
translations if and only if $\Omega$ is spectral. Note that `MeasurableSet Ω` is explicit in the
Lebesgue $L^2(\Omega)$ formulation, while `volume Ω < ⊤` follows automatically from
`Bornology.IsBounded Ω`. -/
theorem fugledeConjectureBounded_iff_isSpectralSet (d : ℕ) :
    FugledeConjectureBounded d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω →
          (IsTranslationalTile Ω ↔ IsSpectralSet Ω) := by
  rw [fugledeConjectureBounded_iff]
  simp_rw [exists_isExponentialOrthogonalBasis_iff_isSpectralSet]

/-- Equivalent bounded formulation explicitly carrying `volume Ω < ⊤`, which is automatic from
`Bornology.IsBounded Ω` via `Bornology.IsBounded.measure_lt_top`. -/
theorem fugledeConjectureBounded_iff_of_lt_top (d : ℕ) :
    FugledeConjectureBounded d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω → volume Ω < ⊤ →
          (IsTranslationalTile Ω ↔ ∃ Λ, IsExponentialOrthogonalBasis Ω Λ) := by
  rw [fugledeConjectureBounded_iff]
  exact forall_congr' fun Ω ↦ imp_congr_right fun _ ↦ imp_congr_right fun hbd ↦
    imp_congr_right fun _ ↦ ⟨fun h _ ↦ h, fun h ↦ h hbd.measure_lt_top⟩

/-- Conditional equivalence on a bounded measurable set of positive measure under
`FugledeConjectureBounded d` (under standard Lean axioms). -/
theorem isTranslationalTile_iff_exists_isExponentialOrthogonalBasis_of_bounded {d : ℕ}
    (h : FugledeConjectureBounded d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hbd : Bornology.IsBounded Ω) (hpos : 0 < volume Ω) :
    IsTranslationalTile Ω ↔ ∃ Λ, IsExponentialOrthogonalBasis Ω Λ :=
  (fugledeConjectureBounded_iff.mp h) Ω hmeas hbd hpos

/-- Conditional forward eliminator ("tiling implies spectrality") on bounded translational tiles
under `FugledeConjectureBounded d` (under standard Lean axioms). -/
theorem exists_isExponentialOrthogonalBasis_of_isTranslationalTile_of_bounded {d : ℕ}
    (h : FugledeConjectureBounded d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded Ω) (htile : IsTranslationalTile Ω) :
    ∃ Λ, IsExponentialOrthogonalBasis Ω Λ :=
  ((fugledeConjectureBounded_iff.mp h) Ω htile.measurableSet hbd htile.volume_pos).mp htile

/-- Conditional backward eliminator ("spectrality implies tiling") on bounded sets admitting an
exponential orthogonal basis under `FugledeConjectureBounded d` (under standard Lean axioms). -/
theorem isTranslationalTile_of_isExponentialOrthogonalBasis_of_bounded {d : ℕ}
    (h : FugledeConjectureBounded d) {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded Ω) (hspec : IsExponentialOrthogonalBasis Ω Λ) :
    IsTranslationalTile Ω :=
  ((fugledeConjectureBounded_iff.mp h) Ω hspec.measurableSet hbd hspec.volume_pos).mpr ⟨Λ, hspec⟩

/-- On any bounded set $\Omega \subseteq \mathbb{R}^d$, `FugledeConjectureBounded d` implies
`IsSpectralSet Ω ↔ IsTranslationalTile Ω` without extra measurability or positivity guards, since
both predicates carry them. -/
theorem isSpectralSet_iff_isTranslationalTile_of_fugledeConjectureBounded {d : ℕ}
    (h : FugledeConjectureBounded d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded Ω) :
    IsSpectralSet Ω ↔ IsTranslationalTile Ω := by
  by_cases hg : MeasurableSet Ω ∧ 0 < volume Ω
  · exact ((fugledeConjectureBounded_iff_isSpectralSet d).mp h Ω hg.1 hbd hg.2).symm
  · exact ⟨fun hs ↦ absurd ⟨hs.measurableSet, hs.volume_pos⟩ hg,
      fun ht ↦ absurd ⟨ht.measurableSet, ht.volume_pos⟩ hg⟩

/-- Conditional bounded equivalence derived from the general (finite-volume) `FugledeConjecture d`
via `FugledeConjecture.fugledeConjectureBounded`. -/
theorem isSpectralSet_iff_isTranslationalTile_of_fugledeConjecture_of_bounded {d : ℕ}
    (h : FugledeConjecture d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded Ω) :
    IsSpectralSet Ω ↔ IsTranslationalTile Ω :=
  isSpectralSet_iff_isTranslationalTile_of_fugledeConjectureBounded h.fugledeConjectureBounded hbd

/-- Explicit $d = 0$ base case: every positive-measure subset of $\mathbb{R}^0$ equals
`unitCubeIcc 0`, tiles by translations, admits `{0}` as an exponential orthogonal basis, and is a
spectral set. -/
theorem dim_zero_tiling_and_spectrum {Ω : Set (EuclideanSpace ℝ (Fin 0))} (hpos : 0 < volume Ω) :
    IsTranslationalTile Ω ∧ IsExponentialOrthogonalBasis Ω {0} ∧ IsSpectralSet Ω := by
  have huniv : Ω = unitCubeIcc 0 := by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty (s := Ω).mpr fun h ↦ by
      rw [h, measure_empty] at hpos; exact lt_irrefl _ hpos
    ext y
    simp only [mem_unitCubeIcc_iff, IsEmpty.forall_iff, iff_true]
    exact Subsingleton.elim x y ▸ hx
  rw [huniv]
  refine ⟨isTranslationalTile_unitCube 0, ?_, isSpectralSet_unitCube 0⟩
  rw [isExponentialOrthogonalBasis_iff_isSpectralPair]
  refine ⟨measurableSet_unitCubeIcc 0, by simp, by simp, ?_⟩
  rw [volume_unitCubeIcc, inv_one, one_smul]
  have hsing : Set.range (zLatticeVec (d := 0)) = ({0} : Set (EuclideanSpace ℝ (Fin 0))) := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hx ↦ ⟨0, hx ▸ zLatticeVec_zero 0⟩⟩
  simpa [hsing] using isSpectralPair_restrict_unitCube 0

end Conjecture1

/-! ### 2. Translational Tiling and Level-$\ell$ Functional Tiling -/

section TilingAndLevelEll

variable {d : ℕ}

/-- Explicit series-sum characterization of `IsTranslationalTileWith`: a measurable set
$\Omega$ of positive finite volume tiles along $T$ (a.e. disjoint translates covering $\mathbb{R}^d$
up to measure $0$) if and only if $T$ is countable and
$\sum_{t \in T} \mathbf{1}_\Omega(x - t) = 1$ for almost every $x \in \mathbb{R}^d$. -/
theorem isTranslationalTileWith_iff_ae_tsum_indicator_eq_one
    {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsTranslationalTileWith Ω T ↔
      T.Countable ∧
        ∀ᵐ x ∂volume,
          Summable (fun t : T ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t.1)) ∧
            (∑' t : T, Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t.1)) = 1 := by
  rw [isTranslationalTileWith_iff_tilesAtLevelAE_indicator, tilesAtLevelAE_iff]
  refine ⟨fun ⟨_, _, _, hae⟩ ↦ ⟨?_, hae⟩, fun ⟨_, hae⟩ ↦ ⟨hmeas, hpos, hfin, hae⟩⟩
  exact ((isTranslationalTileWith_iff_tilesAtLevelAE_indicator).mpr
    ⟨hmeas, hpos, hfin, (tilesAtLevelAE_iff).mpr hae⟩).countable

/-- Explicit series-sum characterization of `IsTranslationalTile`: $\Omega$ tiles space by
translations if and only if it is measurable of positive finite volume and there exists a
countable set $T \subseteq \mathbb{R}^d$ with $\sum_{t \in T} \mathbf{1}_\Omega(x - t) = 1$ for
almost every $x \in \mathbb{R}^d$. -/
theorem isTranslationalTile_iff_exists_countable_ae_tsum_eq_one
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTile Ω ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        ∃ T : Set (EuclideanSpace ℝ (Fin d)), T.Countable ∧
          ∀ᵐ x ∂volume,
            Summable (fun t : T ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t.1)) ∧
              (∑' t : T, Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t.1)) = 1 := by
  rw [isTranslationalTile_iff_exists_tilesAtLevelAE_indicator]
  simp_rw [tilesAtLevelAE_iff]

/-- Specialization of level-$\ell$ functional tiling to $f = \mathbf{1}_\Omega$ and level
$\ell = 1$: when $\Omega$ is measurable with $0 < \mathrm{vol}(\Omega) < \infty$,
`TilesAtLevelAE (Ω.indicator 1) T 1` is equivalent to `IsTranslationalTileWith Ω T`. -/
theorem tilesAtLevelAE_indicator_one_iff_isTranslationalTileWith
    {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1 ↔ IsTranslationalTileWith Ω T := by
  rw [isTranslationalTileWith_iff_tilesAtLevelAE_indicator]
  exact ⟨fun ht ↦ ⟨hmeas, hpos, hfin, ht⟩, fun ⟨_, _, _, ht⟩ ↦ ht⟩

/-- Scaling a functional tile $f$ by $c \in \mathbb{R}$ scales its tiling level $\ell$ by $c$. -/
theorem tilesAtLevelAE_const_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ} (c : ℝ) (h : TilesAtLevelAE f T ℓ) :
    TilesAtLevelAE (fun x ↦ c * f x) T (c * ℓ) := by
  rw [tilesAtLevelAE_iff] at h ⊢
  filter_upwards [h] with x ⟨hsumm, hsum⟩
  exact ⟨hsumm.mul_left c, by rw [tsum_mul_left, hsum]⟩

/-- Reduction of level-$\ell$ functional tiling ($\ell \ne 0$) to level $1$ tiling of
$\ell^{-1} f$. -/
theorem tilesAtLevelAE_iff_level_one {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    TilesAtLevelAE f T ℓ ↔ TilesAtLevelAE (fun x ↦ ℓ⁻¹ * f x) T 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [inv_mul_cancel₀ hℓ] using tilesAtLevelAE_const_mul ℓ⁻¹ h
  · have hmul := tilesAtLevelAE_const_mul ℓ h
    simpa only [← mul_assoc, mul_inv_cancel₀ hℓ, one_mul, mul_one] using hmul

/-- Any nonnegative function $f \ge 0$ tiling almost everywhere at level $\ell$ forces
$0 \le \ell$. -/
theorem tilesAtLevelAE_level_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ}
    (hf : ∀ x, 0 ≤ f x) (htile : TilesAtLevelAE f T ℓ) : 0 ≤ ℓ := by
  rw [tilesAtLevelAE_iff] at htile
  have hnonempty : {x : EuclideanSpace ℝ (Fin d) |
      Summable (fun t : T ↦ f (x - t.1)) ∧ (∑' t : T, f (x - t.1)) = ℓ}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [← Set.compl_empty, ← hemp]
      exact mem_ae_iff.mp htile
    have hpos : (0 : ℝ≥0∞) < volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      (Measure.measure_pos_of_nonempty_interior volume
        (by simp [Set.univ_nonempty])).trans_le (le_refl _)
    exact hpos.ne' hzero
  obtain ⟨x, _, hsum⟩ := hnonempty
  rw [← hsum]
  exact tsum_nonneg fun t ↦ hf (x - t.1)

/-- Any function tiling almost everywhere at a positive level $\ell > 0$ requires a nonempty
translation set $T$. -/
theorem nonempty_of_tilesAtLevelAE_of_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ} (hℓ : 0 < ℓ) (htile : TilesAtLevelAE f T ℓ) :
    T.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  rw [tilesAtLevelAE_iff] at htile
  simp only [tsum_empty, summable_empty, true_and] at htile
  have h0 : ℓ = 0 := by
    have hset : {x : EuclideanSpace ℝ (Fin d) | (0 : ℝ) = ℓ} = Set.univ ∨
        {x : EuclideanSpace ℝ (Fin d) | (0 : ℝ) = ℓ} = ∅ := by
      by_cases he : (0 : ℝ) = ℓ
      · left; ext x; simp [he]
      · right; ext x; simp [he]
    have hbad : volume {x : EuclideanSpace ℝ (Fin d) | ¬ ((0 : ℝ) = ℓ)} = 0 := mem_ae_iff.mp htile
    by_contra hne
    have hne' : (0 : ℝ) ≠ ℓ := Ne.symm hne
    have huniv : {x : EuclideanSpace ℝ (Fin d) | ¬ ((0 : ℝ) = ℓ)} = Set.univ := by
      ext x; simp [hne']
    rw [huniv] at hbad
    have h1 : (0 : ℝ≥0∞) < volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = volume (unitCubeIcc d) := (volume_unitCubeIcc d).symm
        _ ≤ volume Set.univ := measure_mono (Set.subset_univ _)
    exact h1.ne' hbad
  exact hℓ.ne' h0

/-- Translation invariance of level-$\ell$ functional tiling in the translation set $T$. -/
theorem tilesAtLevelAE_vadd_right_iff (a : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (T : Set (EuclideanSpace ℝ (Fin d))) (ℓ : ℝ) :
    TilesAtLevelAE f (a +ᵥ T) ℓ ↔ TilesAtLevelAE f T ℓ := by
  let e : T ≃ (a +ᵥ T : Set (EuclideanSpace ℝ (Fin d))) :=
    Equiv.Set.image (a + ·) T (add_right_injective a)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (Summable (fun s : (a +ᵥ T : Set (EuclideanSpace ℝ (Fin d))) ↦ f (x - s.1)) ∧
        (∑' s : (a +ᵥ T : Set (EuclideanSpace ℝ (Fin d))), f (x - s.1)) = ℓ) ↔
      (Summable (fun t : T ↦ f ((x - a) - t.1)) ∧
        (∑' t : T, f ((x - a) - t.1)) = ℓ) := fun x ↦ by
    have hsub : ∀ t : T, x - (e t).1 = (x - a) - t.1 := fun t ↦ by
      change x - (a + t.1) = (x - a) - t.1
      rw [sub_add_eq_sub_sub]
    rw [← e.summable_iff, ← e.tsum_eq]
    simp only [Function.comp_def, hsub]
  rw [tilesAtLevelAE_iff, tilesAtLevelAE_iff]
  constructor
  · intro h
    have hq := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      a).quasiMeasurePreserving.ae h
    filter_upwards [hq] with y hy
    have hy' := (hpt (y + a)).mp hy
    rwa [add_sub_cancel_right] at hy'
  · intro h
    have hq := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      a).quasiMeasurePreserving.ae h
    filter_upwards [hq] with x hx
    exact (hpt x).mpr hx

/-- For an integrable a.e. nonnegative function $f$ tiling along a countable set $T$ at a
positive level $\ell > 0$, the integral $\int_{\mathbb{R}^d} f$ is strictly positive. -/
theorem integral_pos_of_tilesAtLevelAE_of_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ} (hf_int : Integrable f volume)
    (hf_nn : 0 ≤ᵐ[volume] f) (hT : T.Countable) (hℓ : 0 < ℓ) (htile : TilesAtLevelAE f T ℓ) :
    0 < ∫ x, f x := by
  let H₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ℓ⁻¹ * f x
  have hH₁_int : Integrable H₁ volume := hf_int.const_mul ℓ⁻¹
  have hH₁_nn : 0 ≤ᵐ[volume] H₁ :=
    hf_nn.mono fun _ hx ↦ mul_nonneg (inv_nonneg.mpr hℓ.le) hx
  have htile₁ : TilesAtLevelAE H₁ T 1 := (tilesAtLevelAE_iff_level_one hℓ.ne').mp htile
  have hpos_lint := lintegral_ofReal_pos_of_tilesAtLevelAE
    hH₁_int.aestronglyMeasurable hH₁_nn hT htile₁
  rw [← ofReal_integral_eq_lintegral_ofReal hH₁_int hH₁_nn, ENNReal.ofReal_pos] at hpos_lint
  simp only [H₁, integral_const_mul] at hpos_lint
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hℓ)).mp hpos_lint

/-- Level-$\ell$ Kolountzakis–Lagarias uniform density law: if an integrable a.e. nonnegative
function $f$ tiles $\mathbb{R}^d$ almost everywhere along a countable set $T$ at positive level
$\ell > 0$, then $T$ has uniform density $\ell / \int_{\mathbb{R}^d} f$. -/
theorem hasUniformDensity_of_tilesAtLevelAE_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ} (hf_int : Integrable f volume)
    (hf_nn : 0 ≤ᵐ[volume] f) (hT : T.Countable) (hℓ : 0 < ℓ) (htile : TilesAtLevelAE f T ℓ) :
    HasUniformDensity T (ℓ * (∫ x, f x)⁻¹) := by
  let H₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ℓ⁻¹ * f x
  have hH₁_int : Integrable H₁ volume := hf_int.const_mul ℓ⁻¹
  have hH₁_nn : 0 ≤ᵐ[volume] H₁ :=
    hf_nn.mono fun _ hx ↦ mul_nonneg (inv_nonneg.mpr hℓ.le) hx
  have htile₁ : TilesAtLevelAE H₁ T 1 := (tilesAtLevelAE_iff_level_one hℓ.ne').mp htile
  have hdens := hasUniformDensity_of_tilesAtLevelAE
    hH₁_int.aestronglyMeasurable hH₁_nn hT htile₁
  have hint_pos : 0 < ∫ x, f x :=
    integral_pos_of_tilesAtLevelAE_of_pos hf_int hf_nn hT hℓ htile
  have hH₁_pos : 0 < ∫ x, H₁ x := by
    simp only [H₁, integral_const_mul]
    exact mul_pos (inv_pos.mpr hℓ) hint_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hH₁_int hH₁_nn,
    ← ENNReal.ofReal_inv_of_pos hH₁_pos,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hH₁_pos.le)] at hdens
  have hval : (∫ x, H₁ x)⁻¹ = ℓ * (∫ x, f x)⁻¹ := by
    dsimp only [H₁]
    rw [integral_const_mul, mul_inv, inv_inv, mul_comm]
  rwa [hval] at hdens

end TilingAndLevelEll

/-! ### 3. Spectrality and Translation Non-Uniqueness of Spectra -/

section SpectralityAndNonUniqueness

variable {d : ℕ}

/-- `IsExponentialOrthogonalBasis Ω Λ` holds if and only if $\Omega$ is measurable of positive
finite volume and the normalized exponentials $\mathrm{vol}(\Omega)^{-1/2} e_\lambda^+$
($\lambda \in \Lambda$) form a `HilbertBasis` of $L^2(\Omega)$. -/
theorem isExponentialOrthogonalBasis_iff_exists_hilbertBasis
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      ∃ (_ : MeasurableSet Ω) (_ : 0 < volume Ω) (hf : volume Ω < ⊤)
        (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
          ∀ l : Λ, b l = ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hf.ne l.1 := by
  constructor
  · intro h
    have hm := h.measurableSet
    have hp := h.volume_pos
    have hf := h.volume_lt_top
    have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hp.ne' hf.ne
    have hc : 0 < Real.sqrt (volume Ω).toReal := Real.sqrt_pos.mpr hvr
    let v : Λ → Lp ℂ 2 (volume.restrict Ω) :=
      fun l ↦ ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hf.ne l.1
    have horth : Orthonormal ℂ v := by
      refine ⟨fun l ↦ ?_, fun a b hab ↦ ?_⟩
      · dsimp only [v]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le,
          ← Real.sqrt_sq (norm_nonneg _), norm_expBasisLp_sq, inv_mul_cancel₀ hc.ne']
      · dsimp only [v]
        rw [inner_smul_left, inner_smul_right, h.pairwise hf.ne hab, mul_zero, mul_zero]
    have hspan_eq : Submodule.span ℂ (Set.range v) =
        Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hf.ne l.1) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨l, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        dsimp only
        rw [show expBasisLp Ω hf.ne l.1 =
          (Real.sqrt (volume Ω).toReal : ℂ) • v l by
            simp only [v, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),
              one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hdense : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
      rw [hspan_eq]
      exact h.dense_span hf.ne
    refine ⟨hm, hp, hf, HilbertBasis.mk horth hdense.ge, fun l ↦ ?_⟩
    exact congrFun (HilbertBasis.coe_mk horth hdense.ge) l
  · rintro ⟨hm, hp, hf, b, hb⟩
    have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hp.ne' hf.ne
    have hc : 0 < Real.sqrt (volume Ω).toReal := Real.sqrt_pos.mpr hvr
    have hc_ne : ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
    have hfun : (fun l : Λ ↦ ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hf.ne l.1) =
        (b : Λ → Lp ℂ 2 (volume.restrict Ω)) := funext fun l ↦ (hb l).symm
    have horth : Orthonormal ℂ
        (fun l : Λ ↦ ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hf.ne l.1) :=
      hfun ▸ b.orthonormal
    have hpair :
        Pairwise (fun a b : Λ ↦ ⟪expBasisLp Ω hf.ne a.1, expBasisLp Ω hf.ne b.1⟫_ℂ = 0) := by
      intro l₁ l₂ hne
      have h0 := horth.2 hne
      dsimp only at h0
      rw [inner_smul_left, inner_smul_right, mul_eq_zero, mul_eq_zero] at h0
      exact (h0.resolve_left (star_ne_zero.mpr hc_ne)).resolve_left hc_ne
    have hspan_eq : Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hf.ne l.1) =
        Submodule.span ℂ (Set.range (b : Λ → Lp ℂ 2 (volume.restrict Ω))) := by
      rw [← hfun]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨l, rfl⟩
        dsimp only
        rw [show expBasisLp Ω hf.ne l.1 =
          (Real.sqrt (volume Ω).toReal : ℂ) •
            (((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hf.ne l.1) by
            simp only [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hdense :
        (Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hf.ne l.1)).topologicalClosure =
          ⊤ := by
      rw [hspan_eq]
      exact b.dense_span
    exact (isExponentialOrthogonalBasis_iff).mpr ⟨hm, hp, hf, hpair, hdense⟩

/-- Characterization of `IsSpectralSet Ω` via existence of a `HilbertBasis` of normalized
exponential functions in $L^2(\Omega)$. -/
theorem isSpectralSet_iff_exists_hilbertBasis_exp {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectralSet Ω ↔
      ∃ (_ : MeasurableSet Ω) (_ : 0 < volume Ω) (hf : volume Ω < ⊤)
        (Λ : Set (EuclideanSpace ℝ (Fin d)))
        (b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω))),
          ∀ l : Λ,
            b l = ((Real.sqrt (volume Ω).toReal : ℂ)⁻¹) • expBasisLp Ω hf.ne l.1 := by
  rw [← exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
  simp_rw [isExponentialOrthogonalBasis_iff_exists_hilbertBasis]
  exact ⟨fun ⟨Λ, hm, hp, hf, b, hb⟩ ↦ ⟨hm, hp, hf, Λ, b, hb⟩,
    fun ⟨hm, hp, hf, Λ, b, hb⟩ ↦ ⟨Λ, hm, hp, hf, b, hb⟩⟩

private lemma vadd_single_ne_of_lt_uniformlyDiscrete [NeZero d]
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ)
    {δ t₁ t₂ : ℝ} (hsep : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ dist x y)
    (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ < δ) :
    (t₁ • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) +ᵥ Λ ≠
      (t₂ • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) +ᵥ Λ := by
  have hne_empty : Λ ≠ ∅ := fun hemp ↦ by
    rw [hemp] at h
    exact not_isExponentialOrthogonalBasis_empty_spectrum h.volume_pos h
  obtain ⟨l₀, hl₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  intro heq
  have hmem : (t₂ • e₀) +ᵥ l₀ ∈ (t₁ • e₀) +ᵥ Λ := by
    rw [heq]
    exact Set.vadd_mem_vadd_set hl₀
  obtain ⟨l₁, hl₁, hl₁_eq⟩ := (Set.mem_vadd_set).mp hmem
  have hdiff : l₁ - l₀ = (t₂ - t₁) • e₀ := by
    have hv : (t₁ • e₀) + l₁ = (t₂ • e₀) + l₀ := hl₁_eq
    rw [sub_smul]
    exact eq_sub_of_add_eq (by
      calc (l₁ - l₀) + (t₁ • e₀) = (t₁ • e₀ + l₁) - l₀ := by abel
        _ = (t₂ • e₀ + l₀) - l₀ := by rw [hv]
        _ = t₂ • e₀ := by abel)
  have hpos_diff : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hnorm_diff : ‖l₁ - l₀‖ = t₂ - t₁ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hpos_diff.le, he₀_norm, mul_one]
  have hne : l₁ ≠ l₀ := fun heq' ↦ by
    rw [heq', sub_self, norm_zero] at hnorm_diff
    linarith
  have hle : δ ≤ dist l₁ l₀ := hsep l₁ hl₁ l₀ hl₀ hne
  rw [dist_eq_norm, hnorm_diff] at hle
  linarith

/-- In every positive dimension $d \ge 1$, a spectrum $\Lambda$ is never unique: there exists a
translation vector $a \in \mathbb{R}^d$ such that $a + \Lambda \ne \Lambda$ and $a + \Lambda$ is
also a spectrum of $\Omega$. -/
theorem exists_vadd_ne_spectrum_of_isExponentialOrthogonalBasis [NeZero d]
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ) :
    ∃ a : EuclideanSpace ℝ (Fin d), a +ᵥ Λ ≠ Λ ∧ IsExponentialOrthogonalBasis Ω (a +ᵥ Λ) := by
  obtain ⟨δ, hδ, hsep⟩ := Metric.isUniformlyDiscrete_iff.mp h.isUniformlyDiscrete
  let a : EuclideanSpace ℝ (Fin d) := (δ / 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  refine ⟨a, ?_, h.vadd_right a⟩
  have hne := vadd_single_ne_of_lt_uniformlyDiscrete h hsep (le_refl 0) (half_pos hδ)
    (half_lt_self hδ)
  simpa [a] using hne.symm

/-- In every positive dimension $d \ge 1$, any domain admitting a spectrum $\Lambda_1$ admits a
strictly distinct spectrum $\Lambda_2 \ne \Lambda_1$. -/
theorem exists_ne_spectrum_of_isExponentialOrthogonalBasis [NeZero d]
    {Ω Λ₁ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ₁) :
    ∃ Λ₂ : Set (EuclideanSpace ℝ (Fin d)), Λ₂ ≠ Λ₁ ∧ IsExponentialOrthogonalBasis Ω Λ₂ :=
  let ⟨a, hne, ha⟩ := exists_vadd_ne_spectrum_of_isExponentialOrthogonalBasis h
  ⟨a +ᵥ Λ₁, hne, ha⟩

/-- In every positive dimension $d \ge 1$, every spectral set has infinitely many distinct spectra
generated by translations of any given spectrum. -/
theorem infinite_spectra_of_isExponentialOrthogonalBasis [NeZero d]
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ) :
    {Γ : Set (EuclideanSpace ℝ (Fin d)) | IsExponentialOrthogonalBasis Ω Γ}.Infinite := by
  obtain ⟨δ, hδ, hsep⟩ := Metric.isUniformlyDiscrete_iff.mp h.isUniformlyDiscrete
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let seq : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ ((δ / ((n : ℝ) + 2)) • e₀) +ᵥ Λ
  refine Set.infinite_of_injective_forall_mem (f := seq) (fun m n hmn ↦ ?_)
    (fun n ↦ h.vadd_right _)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : δ / ((n : ℝ) + 2) < δ / ((m : ℝ) + 2) := by
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hcast : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
      exact div_lt_div_of_pos_left hδ hm2 hcast
    have hlt_d : δ / ((m : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact (vadd_single_ne_of_lt_uniformlyDiscrete h hsep (by positivity) hstep hlt_d) hmn.symm
  · have hstep : δ / ((m : ℝ) + 2) < δ / ((n : ℝ) + 2) := by
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcast : (n : ℝ) + 2 < (m : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hgt 2
      exact div_lt_div_of_pos_left hδ hn2 hcast
    have hlt_d : δ / ((n : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (vadd_single_ne_of_lt_uniformlyDiscrete h hsep (by positivity) hstep hlt_d) hmn

/-- Dimension sharpness for spectrum non-uniqueness: in dimension $d = 0$, the spectrum `{0}` is
unique (`Λ₁ = Λ₂`). -/
theorem unique_spectrum_dim_zero {Ω Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin 0))}
    (h₁ : IsExponentialOrthogonalBasis Ω Λ₁) (h₂ : IsExponentialOrthogonalBasis Ω Λ₂) :
    Λ₁ = Λ₂ := by
  have hsub : ∀ {Γ : Set (EuclideanSpace ℝ (Fin 0))},
      IsExponentialOrthogonalBasis Ω Γ → Γ = {0} := fun {Γ} hΓ ↦ by
    have hne : Γ ≠ ∅ := fun hemp ↦ by
      rw [hemp] at hΓ
      exact not_isExponentialOrthogonalBasis_empty_spectrum hΓ.volume_pos hΓ
    obtain ⟨g, hg⟩ := Set.nonempty_iff_ne_empty.mpr hne
    ext x
    refine ⟨fun _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim _ _), fun hx ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact Subsingleton.elim g 0 ▸ hg
  exact (hsub h₁).trans (hsub h₂).symm

end SpectralityAndNonUniqueness

/-! ### 4. Theorem 1 (Fuglede's Lattice Theorem) and Spectral Probability Measures -/

section LatticeTheoremAndMeasures

variable {d : ℕ}

/-- Intrinsic Pontryagin duality characterization of the dual lattice
$L^* = A^{-\mathsf{T}}\mathbb{Z}^d$ for a nonsingular matrix $A \in \mathrm{GL}_d(\mathbb{R})$:
$x \in A^{-\mathsf{T}}\mathbb{Z}^d$ if and only if $\langle x, y \rangle \in \mathbb{Z}$ for
every $y \in A\mathbb{Z}^d$. -/
theorem mem_dualMatrixLattice_iff_forall_inner_int {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ dualMatrixLattice A ↔ ∀ y ∈ matrixLattice A, ∃ c : ℤ, ⟪x, y⟫_ℝ = c := by
  have hAT : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hinvT : A⁻¹ᵀ = (Aᵀ)⁻¹ := Matrix.transpose_nonsing_inv A
  constructor
  · intro hx y hy
    rw [dualMatrixLattice_def, mem_matrixLattice_iff] at hx
    rw [mem_matrixLattice_iff] at hy
    obtain ⟨m, hm⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨∑ i : Fin d, m i * k i, ?_⟩
    rw [← hm, ← hk, hinvT, Matrix.inner_toEuclideanCLM_left, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, Matrix.toEuclideanCLM_inv_apply_toEuclideanCLM_apply hA,
      PiLp.inner_apply]
    simp only [zLatticeVec_apply, RCLike.inner_apply, conj_trivial, Int.cast_sum, Int.cast_mul,
      mul_comm]
  · intro h
    have hcoord : ∀ j : Fin d, ∃ c : ℤ, (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ x) j = c := fun j ↦ by
      have hy : Matrix.toEuclideanCLM (𝕜 := ℝ) A (zLatticeVec (Pi.single j (1 : ℤ))) ∈
          matrixLattice A := (mem_matrixLattice_iff).mpr ⟨Pi.single j 1, rfl⟩
      obtain ⟨c, hc⟩ := h _ hy
      refine ⟨c, ?_⟩
      rw [Matrix.inner_toEuclideanCLM_right, zLatticeVec_single_one,
        EuclideanSpace.inner_single_right] at hc
      simpa using hc
    choose m hm using hcoord
    rw [dualMatrixLattice_def, mem_matrixLattice_iff]
    refine ⟨m, ?_⟩
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ x = zLatticeVec m := by
      ext j; rw [zLatticeVec_apply, hm j]
    rw [hinvT, ← heq, Matrix.toEuclideanCLM_inv_apply_toEuclideanCLM_apply hAT]

/-- Normalized Lebesgue probability measure form of Fuglede's Lattice Theorem: for `hA : A.det ≠
0`, $\Omega$ tiles $\mathbb{R}^d$ along
$A\mathbb{Z}^d$ if and only if $\Omega$ is measurable of positive finite volume and
$(|\Omega|^{-1}\mathrm{vol}|_\Omega, A^{-\mathsf{T}}\mathbb{Z}^d)$ is a spectral pair. -/
theorem isTranslationalTileWith_matrixLattice_iff_isSpectralPair {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith Ω (matrixLattice A) ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) (dualMatrixLattice A) := by
  rw [isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual hA Ω,
    isExponentialOrthogonalBasis_iff_isSpectralPair]

/-- Probability-measure specialization of Fuglede's Lattice Theorem assuming
`MeasurableSet Ω`, `0 < volume Ω`, and `volume Ω < ⊤`. -/
theorem isTranslationalTileWith_matrixLattice_iff_isSpectralPair_of_pos_fin
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsTranslationalTileWith Ω (matrixLattice A) ↔
      IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) (dualMatrixLattice A) := by
  rw [isTranslationalTileWith_matrixLattice_iff_isSpectralPair hA Ω]
  exact ⟨fun ⟨_, _, _, hsp⟩ ↦ hsp, fun hsp ↦ ⟨hmeas, hpos, hfin, hsp⟩⟩

/-- Any domain tiling $\mathbb{R}^d$ along a nonsingular matrix lattice $A\mathbb{Z}^d$ is both a
translational tile and a spectral set. -/
theorem isTranslationalTile_and_isSpectralSet_of_isTranslationalTileWith_matrixLattice
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTileWith Ω (matrixLattice A)) :
    IsTranslationalTile Ω ∧ IsSpectralSet Ω :=
  ⟨h.isTranslationalTile, exists_isExponentialOrthogonalBasis_iff_isSpectralSet.mp
    ⟨dualMatrixLattice A,
      (isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual hA Ω).mp h⟩⟩

/-- Continuous-linear-automorphism `IsSpectralPair` form of Fuglede's Lattice Theorem:
for `L : ℝ^d ≃L[ℝ] ℝ^d`, $\Omega$ tiles along $L(\mathbb{Z}^d)$ iff $\Omega$ is measurable of
positive finite volume and $((L^{-1})^*)(\mathbb{Z}^d)$ is a spectrum of the normalized Lebesgue
probability measure on $\Omega$. -/
theorem isTranslationalTileWith_image_zLattice_iff_isSpectralPair
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith Ω (L '' Set.range (zLatticeVec (d := d))) ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
          ((ContinuousLinearMap.adjoint
            (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) ''
            Set.range (zLatticeVec (d := d))) := by
  rw [isTranslationalTileWith_image_zLattice_iff L Ω,
    isExponentialOrthogonalBasis_iff_isSpectralPair]

/-- Spectral-measure bridge: for a measurable set $\Omega$ with $0 < \mathrm{vol}(\Omega) < \infty$,
the normalized Lebesgue probability measure $\mathrm{vol}(\Omega)^{-1} \mathrm{vol}|_\Omega$ is
a spectral measure if and only if $L^2(\Omega)$ admits an exponential orthogonal basis. -/
theorem isSpectralMeasure_normalized_restrict_iff_exists_spectrum
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsSpectralMeasure ((volume Ω)⁻¹ • volume.restrict Ω) ↔
      ∃ Λ, IsExponentialOrthogonalBasis Ω Λ := by
  rw [exists_isExponentialOrthogonalBasis_iff_isSpectralSet, isSpectralSet_iff]
  exact ⟨fun hs ↦ ⟨hmeas, hpos, hfin, hs⟩, fun ⟨_, _, _, hs⟩ ↦ hs⟩

/-- Planar discrete spectral-measure witness in $\mathbb{R}^2$: spectrality also applies to
general probability measures (such as discrete uniform measures on two points), where translational
tiling of a domain is not directly defined. -/
theorem exists_singular_isSpectralPair_finTwo :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (Λ : Set (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure μ ∧ IsSpectralPair μ Λ ∧ IsSpectralMeasure μ :=
  ⟨ProbabilityTheory.uniformOn ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin 2))),
    {0, (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)},
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨0, by simp⟩,
    isSpectralPair_uniformOn_pair, isSpectralMeasure_uniformOn_pair⟩

end LatticeTheoremAndMeasures

/-! ### 5. Intended-Domain Non-Vacuity Witnesses (`d = 2`) -/

section Witnesses

/-- Nonsingular $2 \times 2$ shear-and-dilation matrix $\begin{pmatrix} 2 & 1 \\ 0 & 1
\end{pmatrix}$ of determinant $2$. -/
def shearDilateMatFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 1)

lemma shearDilateMatFinTwo_def :
    shearDilateMatFinTwo = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 1)) := rfl

/-- The determinant of `shearDilateMatFinTwo` equals `2`. -/
@[simp] theorem det_shearDilateMatFinTwo : shearDilateMatFinTwo.det = 2 := by
  rw [shearDilateMatFinTwo_def, Matrix.det_fin_two]
  norm_num

private lemma det_shearDilateMatFinTwo_ne_zero : shearDilateMatFinTwo.det ≠ 0 := by
  rw [det_shearDilateMatFinTwo]
  norm_num

/-- Sheared and dilated fundamental parallelogram $A[0, 1)^2 \subseteq \mathbb{R}^2$ for
`A = shearDilateMatFinTwo`. -/
def shearParallelogramFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) shearDilateMatFinTwo '' unitCubeIco 2

lemma shearParallelogramFinTwo_def :
    shearParallelogramFinTwo =
      Matrix.toEuclideanCLM (𝕜 := ℝ) shearDilateMatFinTwo '' unitCubeIco 2 := rfl

private lemma shearParallelogramFinTwo_eq_cle :
    shearParallelogramFinTwo =
      (shearDilateMatFinTwo.toEuclideanCLE det_shearDilateMatFinTwo_ne_zero) '' unitCubeIco 2 := by
  ext x
  simp [shearParallelogramFinTwo_def, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]

/-- `shearParallelogramFinTwo` is Borel measurable. -/
theorem measurableSet_shearParallelogramFinTwo : MeasurableSet shearParallelogramFinTwo := by
  rw [shearParallelogramFinTwo_eq_cle]
  exact ((shearDilateMatFinTwo.toEuclideanCLE
    det_shearDilateMatFinTwo_ne_zero).toHomeomorph.measurableEmbedding.measurableSet_image).mpr
    (measurableSet_unitCubeIco 2)

/-- `shearParallelogramFinTwo` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_shearParallelogramFinTwo : Bornology.IsBounded shearParallelogramFinTwo := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) shearDilateMatFinTwo
  have hcomp : IsCompact (L '' unitCubeIcc 2) := (isCompact_unitCubeIcc 2).image L.continuous
  refine hcomp.isBounded.subset ?_
  rw [shearParallelogramFinTwo_def]
  exact Set.image_mono (unitCubeIco_subset_unitCubeIcc 2)

/-- `shearParallelogramFinTwo` has Lebesgue volume `2`. -/
@[simp] theorem volume_shearParallelogramFinTwo : volume shearParallelogramFinTwo = 2 := by
  rw [shearParallelogramFinTwo_eq_cle, Measure.addHaar_image_continuousLinearEquiv,
    Matrix.det_toEuclideanCLE shearDilateMatFinTwo det_shearDilateMatFinTwo_ne_zero,
    det_shearDilateMatFinTwo, volume_unitCubeIco, mul_one]
  norm_num

/-- Positive intended-domain witness in $\mathbb{R}^2$: the sheared-and-dilated parallelogram
$A[0, 1)^2$ is bounded, measurable, of volume $2$, tiles $\mathbb{R}^2$ along $A\mathbb{Z}^2$,
admits $A^{-\mathsf{T}}\mathbb{Z}^2$ as an exponential orthogonal basis (and spectral pair with
the normalized Lebesgue probability measure), and also admits a strictly distinct translated
spectrum. -/
theorem positive_witness_shearParallelogram_finTwo :
    MeasurableSet shearParallelogramFinTwo ∧
      Bornology.IsBounded shearParallelogramFinTwo ∧
      0 < volume shearParallelogramFinTwo ∧
      volume shearParallelogramFinTwo = 2 ∧
      IsTranslationalTileWith shearParallelogramFinTwo (matrixLattice shearDilateMatFinTwo) ∧
      IsTranslationalTile shearParallelogramFinTwo ∧
      IsExponentialOrthogonalBasis shearParallelogramFinTwo
        (dualMatrixLattice shearDilateMatFinTwo) ∧
      IsSpectralPair
        ((volume shearParallelogramFinTwo)⁻¹ • volume.restrict shearParallelogramFinTwo)
        (dualMatrixLattice shearDilateMatFinTwo) ∧
      IsSpectralSet shearParallelogramFinTwo ∧
      ∃ Λ₂, Λ₂ ≠ dualMatrixLattice shearDilateMatFinTwo ∧
        IsExponentialOrthogonalBasis shearParallelogramFinTwo Λ₂ := by
  have htile_with : IsTranslationalTileWith shearParallelogramFinTwo
      (matrixLattice shearDilateMatFinTwo) := by
    rw [shearParallelogramFinTwo_def, matrixLattice_eq_image_toEuclideanCLM]
    exact (isTranslationalTileWith_image_matrix_iff det_shearDilateMatFinTwo_ne_zero _ _).mpr
      (isTranslationalTileWith_unitCubeIco 2)
  have hbasis : IsExponentialOrthogonalBasis shearParallelogramFinTwo
      (dualMatrixLattice shearDilateMatFinTwo) :=
    (isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual
      det_shearDilateMatFinTwo_ne_zero _).mp htile_with
  have hsp : IsSpectralPair
      ((volume shearParallelogramFinTwo)⁻¹ • volume.restrict shearParallelogramFinTwo)
      (dualMatrixLattice shearDilateMatFinTwo) :=
    (isTranslationalTileWith_matrixLattice_iff_isSpectralPair_of_pos_fin
      det_shearDilateMatFinTwo_ne_zero measurableSet_shearParallelogramFinTwo
      (by simp) (by simp)).mp htile_with
  obtain ⟨Λ₂, hne, hbasis₂⟩ := exists_ne_spectrum_of_isExponentialOrthogonalBasis hbasis
  exact ⟨measurableSet_shearParallelogramFinTwo, isBounded_shearParallelogramFinTwo,
    by simp, volume_shearParallelogramFinTwo, htile_with, htile_with.isTranslationalTile,
    hbasis, hsp,
    exists_isExponentialOrthogonalBasis_iff_isSpectralSet.mp ⟨_, hbasis⟩,
    ⟨Λ₂, hne, hbasis₂⟩⟩

/-- Positive intended-domain witness in $\mathbb{R}^2$: the dilated square $[0, 2)^2$ is bounded,
measurable, of volume $4$, tiles $\mathbb{R}^2$ along $2\mathbb{Z}^2$, and admits
$\frac{1}{2}\mathbb{Z}^2$ as a dual-lattice spectrum. -/
theorem positive_witness_dilatedCube_finTwo :
    let Q₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2}
    MeasurableSet Q₂ ∧
      Bornology.IsBounded Q₂ ∧
      volume Q₂ = 4 ∧
      IsTranslationalTileWith Q₂ (matrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      IsExponentialOrthogonalBasis Q₂
        (dualMatrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  let Q₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2}
  have hdet2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  have himg : Q₂ = (2 : ℝ) • unitCubeIco 2 := by
    ext x
    simp only [Q₂, Set.mem_ofPred_eq, Set.mem_smul_set, mem_unitCubeIco_iff, Set.mem_Ico]
    constructor
    · intro hx
      refine ⟨(1 / 2 : ℝ) • x, fun i ↦ ?_, by simp [smul_smul]⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · rintro ⟨y, hy, rfl⟩ i
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  have hbd : Bornology.IsBounded Q₂ := by
    rw [himg, show (2 : ℝ) • unitCubeIco 2 = ((2 : ℝ) • ·) '' unitCubeIco 2 from rfl]
    exact ((isCompact_unitCubeIcc 2).image (continuous_const_smul (2 : ℝ))).isBounded.subset
      (Set.image_mono (unitCubeIco_subset_unitCubeIcc 2))
  have hvol : volume Q₂ = 4 := by
    rw [himg, Measure.addHaar_smul, finrank_euclideanSpace_fin, volume_unitCubeIco, mul_one]
    norm_num
  have htile := isTranslationalTileWith_two_smul_unitCubeIco_finTwo
  have hspec := isExponentialOrthogonalBasis_two_smul_unitCubeIco_finTwo
  have hmeas : MeasurableSet Q₂ := htile.measurableSet
  exact ⟨hmeas, hbd, hvol, htile, hspec⟩

/-- Negative witness in $\mathbb{R}^2$: the unit cube $[0, 1)^2$ is bounded and measurable of
volume $1$, yet fails to tile $\mathbb{R}^2$ along `matrixLattice shearDilateMatFinTwo` and fails
to admit `dualMatrixLattice shearDilateMatFinTwo` as an exponential orthogonal basis. -/
theorem negative_witness_unitCubeIco_shear_finTwo :
    MeasurableSet (unitCubeIco 2) ∧
      Bornology.IsBounded (unitCubeIco 2) ∧
      volume (unitCubeIco 2) = 1 ∧
      ¬ IsTranslationalTileWith (unitCubeIco 2) (matrixLattice shearDilateMatFinTwo) ∧
      ¬ IsExponentialOrthogonalBasis (unitCubeIco 2)
        (dualMatrixLattice shearDilateMatFinTwo) := by
  have hbd : Bornology.IsBounded (unitCubeIco 2) :=
    (isCompact_unitCubeIcc 2).isBounded.subset (unitCubeIco_subset_unitCubeIcc 2)
  have hnot_tile :
      ¬ IsTranslationalTileWith (unitCubeIco 2) (matrixLattice shearDilateMatFinTwo) := by
    intro h
    let L := shearDilateMatFinTwo.toEuclideanCLE det_shearDilateMatFinTwo_ne_zero
    have himg : unitCubeIco 2 = L '' (L.symm '' unitCubeIco 2) := by ext x; simp
    have hpull : IsTranslationalTileWith (L.symm '' unitCubeIco 2)
        (Set.range (zLatticeVec (d := 2))) := by
      rw [matrixLattice_eq_image_toEuclideanCLE det_shearDilateMatFinTwo_ne_zero] at h
      conv_lhs at h => rw [himg]
      exact (isTranslationalTileWith_image_continuousLinearEquiv_iff L _ _).mp h
    have hvol_unit : volume (L.symm '' unitCubeIco 2) = 1 := by
      have hspec : IsExponentialOrthogonalBasis (L.symm '' unitCubeIco 2)
          (Set.range (zLatticeVec (d := 2))) :=
        (isTranslationalTileWith_zLattice_iff_isExponentialOrthogonalBasis _).mp hpull
      have hdens := (hasUniformDensity_of_isExponentialOrthogonalBasis hspec).unique
        (hasUniformDensity_range_zLatticeVec 2)
      rw [← ENNReal.ofReal_toReal hspec.volume_ne_top, hdens, ENNReal.ofReal_one]
    have hdet_symm :
        |LinearMap.det (L.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| =
          1 / 2 := by
      have he : (L.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          L.toLinearEquiv.symm := rfl
      have hdetL : LinearMap.det (L.toLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          shearDilateMatFinTwo.det :=
        Matrix.det_toEuclideanCLE shearDilateMatFinTwo det_shearDilateMatFinTwo_ne_zero
      rw [he, LinearEquiv.det_coe_symm, hdetL, det_shearDilateMatFinTwo]
      norm_num
    rw [Measure.addHaar_image_continuousLinearEquiv, hdet_symm,
      volume_unitCubeIco, mul_one] at hvol_unit
    have hreal := congrArg ENNReal.toReal hvol_unit
    norm_num at hreal
  have hnot_spec :
      ¬ IsExponentialOrthogonalBasis (unitCubeIco 2)
        (dualMatrixLattice shearDilateMatFinTwo) := by
    rw [← isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual
      det_shearDilateMatFinTwo_ne_zero]
    exact hnot_tile
  exact ⟨measurableSet_unitCubeIco 2, hbd, volume_unitCubeIco 2, hnot_tile, hnot_spec⟩

/-- Additional negative witnesses in $\mathbb{R}^2$: $[0, 1)^2$ fails to tile along $2\mathbb{Z}^2$
or admit $\frac{1}{2}\mathbb{Z}^2$ as a spectrum, while on $[-1/2, 1/2)^2$ the set $\{0\}$ is
orthogonal yet incomplete and $\{0, \frac{1}{2}e_0\}$ fails to be exponentially orthogonal. -/
theorem negative_witness_dilatedCube_and_centeredCube_finTwo :
    ¬ IsTranslationalTileWith (unitCubeIco 2)
        (matrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      ¬ IsExponentialOrthogonalBasis (unitCubeIco 2)
        (dualMatrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (IsExponentialOrthogonal (centeredCube 2) {0} ∧
        ¬ IsExponentialOrthogonalBasis (centeredCube 2) {0}) ∧
      ¬ IsExponentialOrthogonal (centeredCube 2)
        {0, (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :=
  ⟨not_isTranslationalTileWith_unitCubeIco_two_smul_one_finTwo,
    not_isExponentialOrthogonalBasis_unitCubeIco_dual_two_smul_one_finTwo,
    not_isExponentialOrthogonalBasis_centeredCube_singleton_zero_finTwo,
    not_isExponentialOrthogonal_centeredCube_half_single_finTwo⟩

end Witnesses

end Papers.arxiv_2509_05782

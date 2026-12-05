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

public import Papers.arxiv_2509_05782.Introduction

/-!
# Spectrality as Tiling (`arXiv:2509.05782`, §3)

Formalizes Section 3 of Mihail N. Kolountzakis, *Fuglede's conjecture on orthogonal bases of
exponentials* (`arXiv:2509.05782v1`, lines 201–222):

1. **Triangle tiling with reflections and translations**: concrete geometric witness in
   $\mathbb{R}^2$ showing that the standard right triangle $T_0 = \{(x_0, x_1) : x_0 \ge 0,\,
   x_1 \ge 0,\, x_0 + x_1 \le 1\}$ and its shifted origin-reflection $(1, 1) - T_0$ cover
   $[0, 1]^2$ with null diagonal overlap, so translates of $T_0$ and $-T_0$ tile $\mathbb{R}^2$
   up to Lebesgue measure zero.
2. **Bessel's inequality and Parseval completeness criterion**: for finite-measure $\Omega$ and
   exponentially orthogonal $\Lambda$,
   $\sum_{\lambda \in \Lambda} |\langle f, e_\lambda \rangle_{L^2(\Omega)}|^2 \le
   \mathrm{vol}(\Omega) \|f\|_2^2$, with equality for all $f \in L^2(\Omega)$ if and only if
   $E(\Lambda)$ is complete in $L^2(\Omega)$.
3. **Spectrum-as-tiling identity `\eqref{spectrum-as-tiling}` and trigonometric polynomial
   density**: applying Parseval's identity to $f(x) = e^{2\pi i t \cdot x}$ yields
   $\sum_{\lambda \in \Lambda} |\widehat{\mathbf{1}_\Omega}(t - \lambda)|^2 =
   \mathrm{vol}(\Omega)^2$; moreover $|\widehat{\mathbf{1}_\Omega}|^2 \in L^1(\mathbb{R}^d)$
   with integral $\mathrm{vol}(\Omega)$, any spectrum has uniform density $\mathrm{vol}(\Omega)$,
   trigonometric polynomials are dense in $L^2(\Omega)$, and `\eqref{spectrum-as-tiling}` (even
   a.e.) implies both orthogonality of $E(\Lambda)$ and Parseval's identity for all
   $f \in L^2(\Omega)$.
4. **Symmetric reformulation of Conjecture 1 and level rigidity**: equivalence between
   `FugledeConjectureBounded d` and the symmetric statement that $\Omega$ tiles by translations
   iff $|\widehat{\mathbf{1}_\Omega}|^2$ tiles by translations at level $\mathrm{vol}(\Omega)^2$,
   together with level rigidity under orthogonality and a non-orthogonal multi-tiling example at
   level $2$ for the centered unit square.
5. **Inner product and Fourier zero-set characterization of orthogonality**:
   $\langle e_\lambda, e_\mu \rangle_{L^2(\Omega)} = \widehat{\mathbf{1}_\Omega}(\lambda - \mu)$
   and orthogonality of $E(\Lambda)$ iff $\Lambda - \Lambda \subseteq
   \{\widehat{\mathbf{1}_\Omega} = 0\} \cup \{0\}$, with planar witnesses.

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* `stdRightTriangle`, `stdRightTriangle_def`,
  `mem_stdRightTriangle_iff`, `measurableSet_stdRightTriangle`,
  `isBounded_stdRightTriangle`, `diagOneFinTwo`,
  `diagOneFinTwo_def`, `stdRightTriangle_union_reflected_eq_unitCube`,
  `volume_stdRightTriangle_inter_reflected_eq_zero`,
  `volume_stdRightTriangle`, `triangleTilePiece`,
  `triangleTilePiece_def`,
  `stdRightTriangle_tiles_by_translations_and_reflections`
* `bessel_inequality_expBasisLp`,
  `dense_span_expBasisLp_iff_parseval`,
  `isExponentialOrthogonalBasis_iff_orthogonal_and_parseval`
* `dense_span_range_expBasisLp`,
  `tsum_norm_fourier_indicator_sq_of_isExponentialOrthogonalBasis`,
  `fourier_indicator_norm_sq_integrable_and_integral`,
  `spectrumAsTiling_properties_of_isExponentialOrthogonalBasis`,
  `parseval_forall_of_tilesAtLevelAE_fourier`,
  `isExponentialOrthogonalBasis_iff_spectrum_as_tiling`,
  `isExponentialOrthogonalBasis_iff_spectrum_as_tiling_ae`,
  `tilesAtLevel_fourier_iff_tilesAtLevelAE_fourier`
* `kolountzakis_conjecture1_symmetric_ae_iff`,
  `kolountzakis_conjecture1_symmetric_pointwise_iff`,
  `tilesAtLevelAE_fourier_level_eq_volume_sq_of_isExponentialOrthogonal`,
  `tilesAtLevel_fourier_centeredCube_level_two_finTwo`
* `inner_expBasisLp_eq_integral_and_fourier`,
  `pairwise_orthogonal_expBasisLp_iff_sub_mem_zeros`,
  `isExponentialOrthogonal_iff_diff_subset_zeros`,
  `witness_spectrumAsTiling_and_zeros_centeredCube_finTwo`,
  `witness_non_orthogonal_sub_not_mem_zeros_finTwo`

## Source correspondence

`mk.tex` (`arXiv:2509.05782v1`, Section 3):
* Triangle reflection+translation remark (line 203): `stdRightTriangle`,
  `stdRightTriangle_union_reflected_eq_unitCube`,
  `volume_stdRightTriangle_inter_reflected_eq_zero`, `volume_stdRightTriangle`,
  `stdRightTriangle_tiles_by_translations_and_reflections`.
* Bessel's inequality and Parseval completeness criterion (lines 207–212):
  `bessel_inequality_expBasisLp`, `dense_span_expBasisLp_iff_parseval`,
  `isExponentialOrthogonalBasis_iff_orthogonal_and_parseval`.
* `\eqref{spectrum-as-tiling}` and trigonometric polynomial density (lines 213–217):
  `dense_span_range_expBasisLp`, `tsum_norm_fourier_indicator_sq_of_isExponentialOrthogonalBasis`,
  `fourier_indicator_norm_sq_integrable_and_integral`,
  `spectrumAsTiling_properties_of_isExponentialOrthogonalBasis`,
  `parseval_forall_of_tilesAtLevelAE_fourier`,
  `isExponentialOrthogonalBasis_iff_spectrum_as_tiling`,
  `isExponentialOrthogonalBasis_iff_spectrum_as_tiling_ae`,
  `tilesAtLevel_fourier_iff_tilesAtLevelAE_fourier`.
* Symmetric Conjecture 1 reformulation (lines 217–220):
  `kolountzakis_conjecture1_symmetric_ae_iff`,
  `kolountzakis_conjecture1_symmetric_pointwise_iff`,
  `tilesAtLevelAE_fourier_level_eq_volume_sq_of_isExponentialOrthogonal`,
  `tilesAtLevel_fourier_centeredCube_level_two_finTwo`.
* Inner product and Fourier zero-set characterization (lines 221–222):
  `inner_expBasisLp_eq_integral_and_fourier`,
  `pairwise_orthogonal_expBasisLp_iff_sub_mem_zeros`,
  `isExponentialOrthogonal_iff_diff_subset_zeros`,
  `witness_spectrumAsTiling_and_zeros_centeredCube_finTwo`,
  `witness_non_orthogonal_sub_not_mem_zeros_finTwo`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise
  RealInnerProductSpace Topology

/-! ### 1. Triangle Tiling with Reflections and Translations -/

section TriangleReflectionTiling

/-- Standard right triangle in $\mathbb{R}^2$ with vertices $(0, 0)$, $(1, 0)$, and $(0, 1)$. -/
def stdRightTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

lemma stdRightTriangle_def :
    stdRightTriangle =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := rfl

@[simp, grind =] lemma mem_stdRightTriangle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdRightTriangle ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := Iff.rfl

/-- `stdRightTriangle` is Borel measurable. -/
theorem measurableSet_stdRightTriangle : MeasurableSet stdRightTriangle := by
  have heq : stdRightTriangle =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 1}) := by
    ext x; simp [stdRightTriangle_def]
  rw [heq]
  have h0 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurableSet
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).measurableSet
  have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 1} :=
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous) continuous_const).measurableSet
  exact h0.inter (h1.inter h2)

/-- `stdRightTriangle` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_stdRightTriangle : Bornology.IsBounded stdRightTriangle := by
  refine (isCompact_unitCubeIcc 2).isBounded.subset fun x hx ↦ ?_
  rw [mem_stdRightTriangle_iff] at hx
  rw [mem_unitCubeIcc_iff, Fin.forall_fin_two]
  exact ⟨⟨hx.1, by linarith⟩, ⟨hx.2.1, by linarith⟩⟩

/-- Diagonal translation vector `(1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def diagOneFinTwo : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

lemma diagOneFinTwo_def :
    diagOneFinTwo = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := rfl

private lemma mem_diagOne_vadd_neg_triangle_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ diagOneFinTwo +ᵥ (-stdRightTriangle) ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, mem_stdRightTriangle_iff]
  simp only [PiLp.neg_apply, PiLp.add_apply, diagOneFinTwo_def]
  constructor <;> rintro ⟨h0, h1, hsum⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- The standard right triangle and its shifted origin-reflection `(1, 1) - T₀` cover `[0, 1]^2`. -/
theorem stdRightTriangle_union_reflected_eq_unitCube :
    stdRightTriangle ∪ (diagOneFinTwo +ᵥ (-stdRightTriangle)) = unitCubeIcc 2 := by
  ext x
  rw [Set.mem_union, mem_stdRightTriangle_iff, mem_diagOne_vadd_neg_triangle_iff,
    mem_unitCubeIcc_iff, Fin.forall_fin_two]
  constructor
  · rintro (⟨h0, h1, hsum⟩ | ⟨h0, h1, hsum⟩)
    · exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
    · exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h1⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    rcases le_total (x 0 + x 1) 1 with hle | hge
    · exact Or.inl ⟨h0l, h1l, hle⟩
    · exact Or.inr ⟨h0u, h1u, hge⟩

/-- The overlap between `stdRightTriangle` and `(1, 1) - stdRightTriangle` lies in the diagonal
line `x 0 + x 1 = 1` and has Lebesgue measure `0`. -/
theorem volume_stdRightTriangle_inter_reflected_eq_zero :
    volume (stdRightTriangle ∩ (diagOneFinTwo +ᵥ (-stdRightTriangle))) = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    EuclideanSpace.projₗ (𝕜 := ℝ) 0 + EuclideanSpace.projₗ (𝕜 := ℝ) 1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker f
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : e₀ ∈ K := htop ▸ Submodule.mem_top
    have hf : f e₀ = 0 := (LinearMap.mem_ker).mp hmem
    have hf1 : f e₀ = 1 := by
      change (e₀ 0 + e₀ 1 : ℝ) = 1
      simp [e₀, EuclideanSpace.single]
    linarith
  have hK_zero : volume (K : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  have hdiag_eq : {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 1} = e₀ +ᵥ (K : Set _) := by
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe, LinearMap.mem_ker]
    change x 0 + x 1 = 1 ↔ (-e₀ + x) 0 + (-e₀ + x) 1 = 0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [PiLp.add_apply, PiLp.neg_apply, e₀, EuclideanSpace.single, PiLp.single_apply,
      ↓reduceIte, h10]
    constructor <;> intro h <;> linarith
  have hdiag_zero : volume {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 1} = 0 := by
    rw [hdiag_eq, measure_vadd, hK_zero]
  refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hdiag_zero
  rw [mem_stdRightTriangle_iff] at hx1
  rw [mem_diagOne_vadd_neg_triangle_iff] at hx2
  exact le_antisymm hx1.2.2 hx2.2.2

/-- The standard right triangle `stdRightTriangle` has Lebesgue area `1 / 2`. -/
theorem volume_stdRightTriangle : volume stdRightTriangle = 1 / 2 := by
  have hneg : volume (-stdRightTriangle) = volume stdRightTriangle := by
    have hsm : (-1 : ℝ) • stdRightTriangle = -stdRightTriangle := by
      ext x; simp
    rw [← hsm, Measure.addHaar_smul, finrank_euclideanSpace_fin]
    simp
  have hrefl_vol : volume (diagOneFinTwo +ᵥ (-stdRightTriangle)) = volume stdRightTriangle := by
    rw [measure_vadd, hneg]
  have hrefl_meas : MeasurableSet (diagOneFinTwo +ᵥ (-stdRightTriangle)) :=
    (measurableSet_stdRightTriangle.neg).const_vadd diagOneFinTwo
  have hadd := measure_union_add_inter (μ := volume) stdRightTriangle hrefl_meas
  rw [stdRightTriangle_union_reflected_eq_unitCube, volume_unitCubeIcc,
    volume_stdRightTriangle_inter_reflected_eq_zero, add_zero, hrefl_vol] at hadd
  have hfin : volume stdRightTriangle ≠ ⊤ := by
    have hle : volume stdRightTriangle ≤ volume (unitCubeIcc 2) :=
      measure_mono (stdRightTriangle_union_reflected_eq_unitCube ▸ Set.subset_union_left)
    rw [volume_unitCubeIcc] at hle
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_one, ENNReal.toReal_add hfin hfin] at hreal
  have hr : (volume stdRightTriangle).toReal = 1 / 2 := by linarith
  rw [← ENNReal.ofReal_toReal hfin, hr, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- Indexed tile pieces `(k, b) ↦ k + T₀` (if `b`) or `(k + (1, 1)) + (-T₀)` (if `¬ b`)
partitioning `ℝ^2` up to measure zero using translations and origin reflections of `T₀`. -/
def triangleTilePiece (p : (Fin 2 → ℤ) × Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if p.2 then zLatticeVec p.1 +ᵥ stdRightTriangle
  else (zLatticeVec p.1 + diagOneFinTwo) +ᵥ (-stdRightTriangle)

lemma triangleTilePiece_def (p : (Fin 2 → ℤ) × Bool) :
    triangleTilePiece p =
      if p.2 then zLatticeVec p.1 +ᵥ stdRightTriangle
      else (zLatticeVec p.1 + diagOneFinTwo) +ᵥ (-stdRightTriangle) := rfl

private lemma triangleTilePiece_pair_union (k : Fin 2 → ℤ) :
    triangleTilePiece (k, true) ∪ triangleTilePiece (k, false) =
      zLatticeVec k +ᵥ unitCubeIcc 2 := by
  simp only [triangleTilePiece_def, ↓reduceIte, Bool.false_eq_true]
  rw [← vadd_vadd, ← Set.vadd_set_union, stdRightTriangle_union_reflected_eq_unitCube]

private lemma triangleTilePiece_subset_unitCube (p : (Fin 2 → ℤ) × Bool) :
    triangleTilePiece p ⊆ zLatticeVec p.1 +ᵥ unitCubeIcc 2 := by
  rcases p with ⟨k, b⟩
  cases b
  · rw [← triangleTilePiece_pair_union k]; exact Set.subset_union_right
  · rw [← triangleTilePiece_pair_union k]; exact Set.subset_union_left

private lemma triangleTilePiece_pair_inter_eq_zero (k : Fin 2 → ℤ) :
    volume (triangleTilePiece (k, true) ∩ triangleTilePiece (k, false)) = 0 := by
  simp only [triangleTilePiece_def, ↓reduceIte, Bool.false_eq_true]
  rw [← vadd_vadd]
  have hinter : (zLatticeVec k +ᵥ stdRightTriangle) ∩
      (zLatticeVec k +ᵥ (diagOneFinTwo +ᵥ (-stdRightTriangle))) =
      zLatticeVec k +ᵥ (stdRightTriangle ∩ (diagOneFinTwo +ᵥ (-stdRightTriangle))) := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [hinter, measure_vadd, volume_stdRightTriangle_inter_reflected_eq_zero]

/-- Witness showing that although `stdRightTriangle` cannot tile by translations alone, it
tiles $\mathbb{R}^2$ up to Lebesgue measure zero when origin reflections (`-stdRightTriangle`) are
allowed alongside translations: the pieces `triangleTilePiece p` are translates of
`stdRightTriangle` or `-stdRightTriangle`, pairwise a.e. disjoint, and cover $\mathbb{R}^2$ a.e.
uniquely. -/
theorem stdRightTriangle_tiles_by_translations_and_reflections :
    (∀ k : Fin 2 → ℤ, triangleTilePiece (k, true) = zLatticeVec k +ᵥ stdRightTriangle ∧
      triangleTilePiece (k, false) = (zLatticeVec k + diagOneFinTwo) +ᵥ (-stdRightTriangle)) ∧
      Pairwise (AEDisjoint (volume : Measure (EuclideanSpace ℝ (Fin 2))) on triangleTilePiece) ∧
      volume (Set.univ \ ⋃ p : (Fin 2 → ℤ) × Bool, triangleTilePiece p) = 0 ∧
      (∀ᵐ x ∂volume, ∃! p : (Fin 2 → ℤ) × Bool, x ∈ triangleTilePiece p) := by
  have hcube : IsTranslationalTileWith (unitCubeIcc 2) (Set.range (zLatticeVec (d := 2))) :=
    (isTranslationalTileWith_unitCubeIco 2).congr_ae_left
      (measurableSet_unitCubeIcc 2) (unitCubeIco_ae_eq_unitCubeIcc 2)
  have hdisj :
      Pairwise (AEDisjoint (volume : Measure (EuclideanSpace ℝ (Fin 2))) on triangleTilePiece) := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hne
    change volume (triangleTilePiece (k₁, b₁) ∩ triangleTilePiece (k₂, b₂)) = 0
    by_cases hk : k₁ = k₂
    · subst hk
      have hb : b₁ ≠ b₂ := fun h ↦ hne (by subst h; rfl)
      cases b₁ <;> cases b₂
      · exact absurd rfl hb
      · rw [Set.inter_comm]
        exact triangleTilePiece_pair_inter_eq_zero k₁
      · exact triangleTilePiece_pair_inter_eq_zero k₁
      · exact absurd rfl hb
    · refine measure_mono_null (Set.inter_subset_inter
        (triangleTilePiece_subset_unitCube (k₁, b₁))
        (triangleTilePiece_subset_unitCube (k₂, b₂))) ?_
      exact hcube.measure_inter_eq_zero ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        (fun heq ↦ hk (zLatticeVec_injective 2 heq))
  have hunion_eq :
      (⋃ p : (Fin 2 → ℤ) × Bool, triangleTilePiece p) =
        ⋃ t ∈ Set.range (zLatticeVec (d := 2)), t +ᵥ unitCubeIcc 2 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
    constructor
    · rintro ⟨⟨k, b⟩, hx⟩
      exact ⟨zLatticeVec k, ⟨k, rfl⟩, triangleTilePiece_subset_unitCube (k, b) hx⟩
    · rintro ⟨_, ⟨k, rfl⟩, hx⟩
      rw [← triangleTilePiece_pair_union k, Set.mem_union] at hx
      rcases hx with hx | hx
      · exact ⟨(k, true), hx⟩
      · exact ⟨(k, false), hx⟩
  have hcov : volume (Set.univ \ ⋃ p : (Fin 2 → ℤ) × Bool, triangleTilePiece p) = 0 := by
    rw [hunion_eq]
    exact hcube.measure_univ_sdiff_eq_zero
  have hae_uniq : ∀ᵐ x ∂volume, ∃! p : (Fin 2 → ℤ) × Bool, x ∈ triangleTilePiece p := by
    rw [ae_iff]
    let Over := ⋃ p₁ : (Fin 2 → ℤ) × Bool, ⋃ p₂ : (Fin 2 → ℤ) × Bool,
      ⋃ (_ : p₁ ≠ p₂), triangleTilePiece p₁ ∩ triangleTilePiece p₂
    have hOver : volume Over = 0 := measure_iUnion_null fun p₁ ↦
      measure_iUnion_null fun p₂ ↦ measure_iUnion_null fun hne ↦ hdisj hne
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hcov hOver)
    by_cases hmem : x ∈ ⋃ p : (Fin 2 → ℤ) × Bool, triangleTilePiece p
    · right
      obtain ⟨p₁, hp₁⟩ := Set.mem_iUnion.mp hmem
      by_contra hnot
      apply hx
      refine ⟨p₁, hp₁, fun p₂ hp₂ ↦ ?_⟩
      by_contra hne
      exact hnot (Set.mem_iUnion.mpr ⟨p₂, Set.mem_iUnion.mpr ⟨p₁,
        Set.mem_iUnion.mpr ⟨hne, hp₂, hp₁⟩⟩⟩)
    · exact Or.inl ⟨Set.mem_univ x, hmem⟩
  exact ⟨fun k ↦ ⟨rfl, rfl⟩, hdisj, hcov, hae_uniq⟩

end TriangleReflectionTiling

/-! ### 2. Bessel's Inequality and Parseval Completeness Criterion -/

section BesselAndParseval

variable {d : ℕ}

/-- **Bessel's inequality**: if $\Omega \subseteq \mathbb{R}^d$ has finite Lebesgue measure and
$E(\Lambda)$ is orthogonal in $L^2(\Omega)$, then for every $f \in L^2(\Omega)$, the squared
inner products are summable and satisfy
$\sum_{\lambda \in \Lambda} |\langle f, e_\lambda \rangle_{L^2(\Omega)}|^2 \le
\mathrm{vol}(\Omega) \|f\|_2^2$. -/
theorem bessel_inequality_expBasisLp {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (h : IsExponentialOrthogonal Ω Λ)
    (f : Lp ℂ 2 (volume.restrict Ω)) :
    Summable (fun l : Λ ↦ ‖⟪f, expBasisLp Ω hΩ l.1⟫_ℂ‖ ^ 2) ∧
      ∑' l : Λ, ‖⟪f, expBasisLp Ω hΩ l.1⟫_ℂ‖ ^ 2 ≤ (volume Ω).toReal * ‖f‖ ^ 2 :=
  ⟨summable_norm_inner_expBasisLp_sq hΩ h f, tsum_norm_inner_expBasisLp_sq_le hΩ h f⟩

/-- **Parseval completeness criterion**: for finite-measure $\Omega$ and exponentially orthogonal
$\Lambda$, $E(\Lambda)$ is complete in $L^2(\Omega)$ (dense linear span) if and only if Bessel's
inequality holds with equality for every $f \in L^2(\Omega)$. -/
theorem dense_span_expBasisLp_iff_parseval {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (h : IsExponentialOrthogonal Ω Λ) :
    (Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hΩ l.1)).topologicalClosure = ⊤ ↔
      ∀ f : Lp ℂ 2 (volume.restrict Ω),
        ∑' l : Λ, ‖⟪f, expBasisLp Ω hΩ l.1⟫_ℂ‖ ^ 2 = (volume Ω).toReal * ‖f‖ ^ 2 :=
  parseval_expBasisLp_iff_dense_span hΩ h

/-- Orthogonal-basis equivalence in terms of orthogonality and Parseval equality for all
$f \in L^2(\Omega)$. -/
theorem isExponentialOrthogonalBasis_iff_orthogonal_and_parseval
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hΩ : volume Ω ≠ ⊤) :
    IsExponentialOrthogonalBasis Ω Λ ↔
      IsExponentialOrthogonal Ω Λ ∧
        ∀ f : Lp ℂ 2 (volume.restrict Ω),
          ∑' l : Λ, ‖⟪f, expBasisLp Ω hΩ l.1⟫_ℂ‖ ^ 2 = (volume Ω).toReal * ‖f‖ ^ 2 := by
  constructor
  · intro hb
    exact ⟨hb.isExponentialOrthogonal,
      (parseval_expBasisLp_iff_dense_span hΩ hb.isExponentialOrthogonal).mp (hb.dense_span hΩ)⟩
  · rintro ⟨horth, hpar⟩
    have hdense := (parseval_expBasisLp_iff_dense_span hΩ horth).mpr hpar
    exact (isExponentialOrthogonalBasis_iff).mpr
      ⟨hmeas, hpos, lt_top_iff_ne_top.mpr hΩ, horth.pairwise hΩ, hdense⟩

end BesselAndParseval

/-! ### 3. Trigonometric Polynomial Density and Spectrum-as-Tiling (`\eqref{spectrum-as-tiling}`) -/

section SpectrumAsTiling

variable {d : ℕ}

/-- **Density of trigonometric polynomials in $L^2(\Omega)$**: for any measurable set
$\Omega \subseteq \mathbb{R}^d$ of finite Lebesgue measure, the linear span of all exponential
functions $\{x \mapsto e^{2\pi i \xi \cdot x} : \xi \in \mathbb{R}^d\}$ is dense in
$L^2(\Omega)$. -/
theorem dense_span_range_expBasisLp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    (Submodule.span ℂ (Set.range (expBasisLp Ω hΩ))).topologicalClosure = ⊤ := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hzero : ∀ ξ : EuclideanSpace ℝ (Fin d), ⟪f, expBasisLp Ω hΩ ξ⟫_ℂ = 0 := fun ξ ↦ by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hf _
      (Submodule.subset_span ⟨ξ, rfl⟩), map_zero]
  let fstar : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ star ((f : EuclideanSpace ℝ (Fin d) → ℂ) x)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator fstar
  have hfstar2 : MemLp fstar 2 (volume.restrict Ω) := (Lp.memLp f).star
  have hg2 : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr hfstar2
  have hg1 : Integrable g volume :=
    (integrable_indicator_iff hmeas).mpr (hfstar2.integrable one_le_two)
  have hFg : 𝓕 g = 0 := by
    ext η
    have h0 := hzero (-η)
    rw [L2.inner_def] at h0
    have hcongr : ∫ x in Ω, ⟪(f : EuclideanSpace ℝ (Fin d) → ℂ) x,
        (expBasisLp Ω hΩ (-η) : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ ∂volume =
        ∫ x in Ω, fstar x * expBasisFun (-η) x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_expBasisLp Ω hΩ (-η)] with x hx
      rw [hx, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    rw [Real.fourier_eq', Pi.zero_apply]
    rw [hcongr, ← integral_indicator hmeas] at h0
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h0
    by_cases hx : x ∈ Ω
    · simp only [g, Set.indicator_of_mem hx, smul_eq_mul, expBasisFun_def, neg_neg, expChar_def]
      rw [mul_comm (fstar x)]; congr 2; rw [real_inner_comm]; push_cast; ring
    · simp [g, Set.indicator_of_notMem hx]
  have hel0 : eLpNorm g 2 volume = 0 := by
    rw [← hg1.eLpNorm_fourier_two_eq hg2, hFg, eLpNorm_zero]
  have hae : g =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp hel0
  refine Lp.ext ?_
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hmeas,
    Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hxg hxΩ hz
  rw [hz]
  have h1 : g x = 0 := hxg
  simp only [g, Set.indicator_of_mem hxΩ, fstar, star_eq_zero] at h1
  exact h1

/-- Applying Parseval's equality to $f(x) = e^{2\pi i t \cdot x}$ (`expBasisLp Ω hΩ t`) gives the
spectrum-as-tiling identity for every $t \in \mathbb{R}^d$:
$\sum_{\lambda \in \Lambda} |\widehat{\mathbf{1}_\Omega}(t - \lambda)|^2 =
\mathrm{vol}(\Omega)^2$. -/
theorem tsum_norm_fourier_indicator_sq_of_isExponentialOrthogonalBasis
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonalBasis Ω Λ) (t : EuclideanSpace ℝ (Fin d)) :
    Summable (fun l : Λ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (t - l.1)‖ ^ 2) ∧
      (∑' l : Λ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (t - l.1)‖ ^ 2) =
        (volume Ω).toReal ^ 2 := by
  have htile := (isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier.mp h).2.2.2
  exact (tilesAtLevel_iff.mp htile) t

/-- For any measurable finite-volume set $\Omega \subseteq \mathbb{R}^d$, the nonnegative tile
$|\widehat{\mathbf{1}_\Omega}|^2$ lies in $L^1(\mathbb{R}^d)$ with Lebesgue integral equal to
$\mathrm{vol}(\Omega)$. -/
theorem fourier_indicator_norm_sq_integrable_and_integral
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    Integrable (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) volume ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        0 ≤ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) ∧
      ∫ ξ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 = (volume Ω).toReal :=
  ⟨integrable_norm_fourier_indicator_sq hmeas hΩ,
    fun _ ↦ sq_nonneg _,
    integral_norm_fourier_indicator_sq hmeas hΩ⟩

/-- Bundled spectrum-as-tiling consequences for any spectrum $\Lambda$ of $\Omega$:
$|\widehat{\mathbf{1}_\Omega}|^2$ tiles $\mathbb{R}^d$ pointwise along $\Lambda$ at level
$\mathrm{vol}(\Omega)^2$, lies in $L^1(\mathbb{R}^d)$ with integral $\mathrm{vol}(\Omega)$, and
forces $\Lambda$ to have uniform density $\mathrm{vol}(\Omega)$. -/
theorem spectrumAsTiling_properties_of_isExponentialOrthogonalBasis
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExponentialOrthogonalBasis Ω Λ) :
    TilesAtLevel (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) Λ ((volume Ω).toReal ^ 2) ∧
      Integrable (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) volume ∧
      ∫ ξ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 = (volume Ω).toReal ∧
      HasUniformDensity Λ (volume Ω).toReal :=
  ⟨(isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier.mp h).2.2.2,
    integrable_norm_fourier_indicator_sq h.measurableSet h.volume_ne_top,
    integral_norm_fourier_indicator_sq h.measurableSet h.volume_ne_top,
    hasUniformDensity_of_isExponentialOrthogonalBasis h⟩

private lemma continuous_expBasisLp_local {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤) :
    Continuous (expBasisLp Ω hΩ) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  rw [Metric.continuous_iff]
  intro ξ₀ ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_fourierMeasure (volume.restrict Ω)).continuousAt (ε ^ 2 / 2) hε2
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  rw [dist_eq_norm]
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin d),
      ⟪expBasisLp Ω hΩ a, expBasisLp Ω hΩ b⟫_ℂ = fourierMeasure (volume.restrict Ω) (a - b) := by
    intro a b
    rw [inner_expBasisLp_eq_integral, fourierMeasure_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [expBasisFun_def, neg_sub]
  have hsq : ‖expBasisLp Ω hΩ ξ - expBasisLp Ω hΩ ξ₀‖ ^ 2 =
      2 * (fourierMeasure (volume.restrict Ω) 0 -
        fourierMeasure (volume.restrict Ω) (ξ - ξ₀)).re := by
    rw [@norm_sub_sq ℂ, norm_expBasisLp_sq, norm_expBasisLp_sq,
      hinner ξ ξ₀, fourierMeasure_zero, Measure.real_def,
      Measure.restrict_apply_univ]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re]
    ring
  have hre : (fourierMeasure (volume.restrict Ω) 0 -
      fourierMeasure (volume.restrict Ω) (ξ - ξ₀)).re < ε ^ 2 / 2 := by
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    exact hball (by simpa [dist_eq_norm] using hξ)
  nlinarith [norm_nonneg (expBasisLp Ω hΩ ξ - expBasisLp Ω hΩ ξ₀)]

/-- **Converse via density of trigonometric polynomials**: if $\Omega$ is measurable of positive
finite volume and $|\widehat{\mathbf{1}_\Omega}|^2$ tiles $\mathbb{R}^d$ a.e. along $\Lambda$ at
level $\mathrm{vol}(\Omega)^2$, then $E(\Lambda)$ is orthogonal in $L^2(\Omega)$ and Parseval's
equality $\sum_{\lambda \in \Lambda} |\langle f, e_\lambda \rangle_{L^2(\Omega)}|^2 =
\mathrm{vol}(\Omega) \|f\|_2^2$ holds for every $f \in L^2(\Omega)$. -/
theorem parseval_forall_of_tilesAtLevelAE_fourier {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (htile_ae : TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
      Λ ((volume Ω).toReal ^ 2)) :
    IsExponentialOrthogonal Ω Λ ∧
      ∀ f : Lp ℂ 2 (volume.restrict Ω),
        ∑' l : Λ, ‖⟪f, expBasisLp Ω hfin.ne l.1⟫_ℂ‖ ^ 2 = (volume Ω).toReal * ‖f‖ ^ 2 := by
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  let w : ℝ := (volume Ω).toReal ^ 2
  have h1 : Integrable (Ω.indicator (fun _ ↦ (1 : ℂ))) volume :=
    (integrable_indicator_iff hmeas).mpr (integrableOn_const (C := (1 : ℂ)) (hs := hfin.ne))
  have hcont : Continuous H := (h1.continuous_fourier.norm).pow 2
  have hfin_le : ∀ (F : Finset Λ) (ξ : EuclideanSpace ℝ (Fin d)), ∑ l ∈ F, H (ξ - l.1) ≤ w :=
    fun F ξ ↦ by
      by_contra hgt
      push Not at hgt
      let U : Set (EuclideanSpace ℝ (Fin d)) := {η | w < ∑ l ∈ F, H (η - l.1)}
      have hU_open : IsOpen U := isOpen_lt continuous_const <|
        continuous_finsetSum F fun l _ ↦ hcont.comp (continuous_id.sub continuous_const)
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨ξ, hgt⟩
      have hU_null : volume U = 0 := by
        refine measure_mono_null (t := {η | ¬ (Summable (fun l : Λ ↦ H (η - l.1)) ∧
          (∑' l : Λ, H (η - l.1)) = w)}) (fun η hη ⟨hsumm, hsum⟩ ↦ ?_)
          (mem_ae_iff.mp (tilesAtLevelAE_iff.mp htile_ae))
        have hle := hsumm.sum_le_tsum F fun _ _ ↦ sq_nonneg _
        rw [hsum] at hle
        exact not_lt_of_ge hle hη
      exact hU_pos.ne' hU_null
  have hzero0 : H 0 = w := by
    simp only [H, w, fourier_indicator_eq_fourierMeasure hmeas, fourierMeasure_zero,
      Measure.real_def, Measure.restrict_apply_univ, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have horth : IsExponentialOrthogonal Ω Λ := by
    rw [isExponentialOrthogonal_iff_fourier_sub_eq_zero hmeas hfin.ne]
    intro l₁ h₁ l₂ h₂ hne
    let a : Λ := ⟨l₁, h₁⟩
    let b : Λ := ⟨l₂, h₂⟩
    have hab : a ≠ b := fun heq ↦ hne (congrArg Subtype.val heq)
    have hle : ∑ l ∈ ({a, b} : Finset Λ), H (l₁ - l.1) ≤ w := hfin_le {a, b} l₁
    rw [Finset.sum_pair hab, show l₁ - a.1 = 0 by simp [a], hzero0] at hle
    have hb0 : H (l₁ - b.1) = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)
  let S := Submodule.span ℂ (Set.range fun l : Λ ↦ expBasisLp Ω hfin.ne l.1)
  let V := S.topologicalClosure
  have : CompleteSpace V := S.isClosed_topologicalClosure.completeSpace_coe
  have hmem_ae : ∀ᵐ ξ ∂volume, expBasisLp Ω hfin.ne ξ ∈ V := by
    filter_upwards [tilesAtLevelAE_iff.mp htile_ae] with ξ ⟨_, hsum⟩
    let u := expBasisLp Ω hfin.ne ξ
    have hproj_add := V.starProjection_add_starProjection_orthogonal u
    have hnorm_sq := V.norm_sq_eq_add_norm_sq_starProjection u
    have hsum_u : ∑' l : Λ, ‖⟪V.starProjection u, expBasisLp Ω hfin.ne l.1⟫_ℂ‖ ^ 2 = w := by
      refine (tsum_congr fun l ↦ ?_).trans hsum
      have horth_l : ⟪Vᗮ.starProjection u, expBasisLp Ω hfin.ne l.1⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        have hmem_l : expBasisLp Ω hfin.ne l.1 ∈ V :=
          Submodule.le_topologicalClosure S (Submodule.subset_span ⟨l, rfl⟩)
        have hmem_orth : Vᗮ.starProjection u ∈ Vᗮ := Submodule.coe_mem _
        rw [(Submodule.mem_orthogonal V _).mp hmem_orth _ hmem_l, map_zero]
      have heq_in : ⟪u, expBasisLp Ω hfin.ne l.1⟫_ℂ =
          ⟪V.starProjection u, expBasisLp Ω hfin.ne l.1⟫_ℂ := by
        nth_rw 1 [← hproj_add]
        rw [inner_add_left, horth_l, add_zero]
      rw [← heq_in, inner_expBasisLp_eq_fourier_indicator hmeas hfin.ne]
    have hbes := tsum_norm_inner_expBasisLp_sq_le hfin.ne horth (V.starProjection u)
    have hw_eq : w = (volume Ω).toReal * ‖u‖ ^ 2 := by
      dsimp only [w, u]; rw [norm_expBasisLp_sq, sq]
    rw [hsum_u, hw_eq] at hbes
    have hvr : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hle_norm : ‖u‖ ^ 2 ≤ ‖V.starProjection u‖ ^ 2 :=
      le_of_mul_le_mul_left hbes hvr
    have horth_zero : Vᗮ.starProjection u = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hu_eq : V.starProjection u = u := by rwa [horth_zero, add_zero] at hproj_add
    change u ∈ V
    rw [← hu_eq]
    exact Submodule.coe_mem _
  have hclosed : IsClosed {ξ : EuclideanSpace ℝ (Fin d) | expBasisLp Ω hfin.ne ξ ∈ V} :=
    S.isClosed_topologicalClosure.preimage (continuous_expBasisLp_local hfin.ne)
  have hcompl_empty : {ξ : EuclideanSpace ℝ (Fin d) | expBasisLp Ω hfin.ne ξ ∈ V}ᶜ = ∅ :=
    (hclosed.isOpen_compl.measure_eq_zero_iff volume).mp (mem_ae_iff.mp hmem_ae)
  have hmem_all : ∀ ξ : EuclideanSpace ℝ (Fin d), expBasisLp Ω hfin.ne ξ ∈ V := fun ξ ↦ by
    by_contra hnot
    have hx : ξ ∈ ({η : EuclideanSpace ℝ (Fin d) | expBasisLp Ω hfin.ne η ∈ V}ᶜ) := hnot
    rw [hcompl_empty] at hx
    exact hx
  have hsub_span : Submodule.span ℂ (Set.range (expBasisLp Ω hfin.ne)) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨ξ, rfl⟩; exact hmem_all ξ)
  have hdense_V : V = ⊤ := by
    rw [eq_top_iff, ← dense_span_range_expBasisLp hmeas hfin.ne]
    exact Submodule.topologicalClosure_minimal _ hsub_span S.isClosed_topologicalClosure
  exact ⟨horth, (parseval_expBasisLp_iff_dense_span hfin.ne horth).mp hdense_V⟩

/-- Pointwise spectrum-as-tiling equivalence. -/
theorem isExponentialOrthogonalBasis_iff_spectrum_as_tiling
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        TilesAtLevel (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
          Λ ((volume Ω).toReal ^ 2) :=
  isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier

/-- Almost-everywhere spectrum-as-tiling equivalence. -/
theorem isExponentialOrthogonalBasis_iff_spectrum_as_tiling_ae
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExponentialOrthogonalBasis Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
          Λ ((volume Ω).toReal ^ 2) :=
  isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier

/-- Because $|\widehat{\mathbf{1}_\Omega}|^2$ is continuous, tiling along $\Lambda$ at level
$\mathrm{vol}(\Omega)^2$ almost everywhere is equivalent to tiling everywhere pointwise. -/
theorem tilesAtLevel_fourier_iff_tilesAtLevelAE_fourier
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    TilesAtLevel (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
        Λ ((volume Ω).toReal ^ 2) ↔
      TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
        Λ ((volume Ω).toReal ^ 2) := by
  refine ⟨fun h ↦ h.tilesAtLevelAE, fun h ↦ ?_⟩
  exact (isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier.mp
    (isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier.mpr
      ⟨hmeas, hpos, hfin, h⟩)).2.2.2

end SpectrumAsTiling

/-! ### 4. Symmetric Reformulation of Conjecture 1 and Level Rigidity -/

section SymmetricConjectureAndLevel

variable {d : ℕ}

/-- **Symmetric reformulation of `FugledeConjectureBounded` (a.e. tiling form)**:
`FugledeConjectureBounded d` holds if and only if for every bounded measurable
$\Omega \subseteq \mathbb{R}^d$ of positive volume, $\mathbf{1}_\Omega$ tiles $\mathbb{R}^d$
a.e. at level $1$ along a countable set $T$ iff $|\widehat{\mathbf{1}_\Omega}|^2$ tiles
$\mathbb{R}^d$ a.e. at level $\mathrm{vol}(\Omega)^2$ along a countable set $\Lambda$. -/
theorem kolountzakis_conjecture1_symmetric_ae_iff (d : ℕ) :
    FugledeConjectureBounded d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω →
          ((∃ T : Set (EuclideanSpace ℝ (Fin d)), T.Countable ∧
              TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1) ↔
            (∃ Λ : Set (EuclideanSpace ℝ (Fin d)), Λ.Countable ∧
              TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
                Λ ((volume Ω).toReal ^ 2))) := by
  rw [fugledeConjectureBounded_iff_tilesAtLevelAE_fourier d]
  refine forall_congr' fun Ω ↦ imp_congr_right fun hmeas ↦ imp_congr_right fun hbd ↦
    imp_congr_right fun hpos ↦ ?_
  have hfin : volume Ω < ⊤ := hbd.measure_lt_top
  have hL : (∃ T, TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1) ↔
      (∃ T, T.Countable ∧ TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1) := by
    constructor
    · rintro ⟨T, hT⟩
      have htw := (tilesAtLevelAE_indicator_one_iff_isTranslationalTileWith hmeas hpos hfin).mp hT
      exact ⟨T, htw.countable, hT⟩
    · rintro ⟨T, _, hT⟩
      exact ⟨T, hT⟩
  have hR : (∃ Λ, TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
        Λ ((volume Ω).toReal ^ 2)) ↔
      (∃ Λ, Λ.Countable ∧
        TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
          Λ ((volume Ω).toReal ^ 2)) := by
    constructor
    · rintro ⟨Λ, hΛ⟩
      have hb := isExponentialOrthogonalBasis_iff_tilesAtLevelAE_fourier.mpr ⟨hmeas, hpos, hfin, hΛ⟩
      exact ⟨Λ, hb.countable, hΛ⟩
    · rintro ⟨Λ, _, hΛ⟩
      exact ⟨Λ, hΛ⟩
  rw [← hL, ← hR]

/-- **Symmetric reformulation of `FugledeConjectureBounded` (pointwise Fourier tiling form)**:
`FugledeConjectureBounded d` holds iff every bounded measurable $\Omega \subseteq \mathbb{R}^d$ of
positive volume tiles by translations iff $|\widehat{\mathbf{1}_\Omega}|^2$ tiles pointwise at
level $\mathrm{vol}(\Omega)^2$ along a countable set $\Lambda$. -/
theorem kolountzakis_conjecture1_symmetric_pointwise_iff (d : ℕ) :
    FugledeConjectureBounded d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω → Bornology.IsBounded Ω → 0 < volume Ω →
          (IsTranslationalTile Ω ↔
            ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), Λ.Countable ∧
              TilesAtLevel (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
                Λ ((volume Ω).toReal ^ 2)) := by
  rw [fugledeConjectureBounded_iff]
  refine forall_congr' fun Ω ↦ imp_congr_right fun hmeas ↦ imp_congr_right fun hbd ↦
    imp_congr_right fun hpos ↦ ?_
  have hfin : volume Ω < ⊤ := hbd.measure_lt_top
  refine iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨Λ, hΛ⟩
    exact ⟨Λ, hΛ.countable, (isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier.mp hΛ).2.2.2⟩
  · rintro ⟨Λ, _, hΛ⟩
    exact ⟨Λ, isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier.mpr ⟨hmeas, hpos, hfin, hΛ⟩⟩

/-- **Level rigidity under orthogonality**: if $\Omega$ is measurable of finite volume,
$E(\Lambda)$ is orthogonal in $L^2(\Omega)$, and $|\widehat{\mathbf{1}_\Omega}|^2$ tiles a.e.
along $\Lambda$ at a positive level $\ell > 0$, then necessarily $\ell = \mathrm{vol}(\Omega)^2$. -/
theorem tilesAtLevelAE_fourier_level_eq_volume_sq_of_isExponentialOrthogonal
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} {ℓ : ℝ}
    (hmeas : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    (horth : IsExponentialOrthogonal Ω Λ) (hℓ : 0 < ℓ)
    (htile : TilesAtLevelAE (fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) Λ ℓ) :
    ℓ = (volume Ω).toReal ^ 2 := by
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  let w : ℝ := (volume Ω).toReal ^ 2
  have h1 : Integrable (Ω.indicator (fun _ ↦ (1 : ℂ))) volume :=
    (integrable_indicator_iff hmeas).mpr (integrableOn_const (C := (1 : ℂ)) (hs := hfin.ne))
  have hcont : Continuous H := (h1.continuous_fourier.norm).pow 2
  have hzero0 : H 0 = w := by
    simp only [H, w, fourier_indicator_eq_fourierMeasure hmeas, fourierMeasure_zero,
      Measure.real_def, Measure.restrict_apply_univ, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hle_w : ℓ ≤ w := by
    have hae_le : ∀ᵐ t ∂volume, (∑' l : Λ, H (t - l.1)) ≤ w := by
      refine ae_of_all volume fun t ↦ ?_
      have hbes := tsum_norm_inner_expBasisLp_sq_le hfin.ne horth (expBasisLp Ω hfin.ne t)
      rw [norm_expBasisLp_sq, ← sq] at hbes
      simpa only [H, w, inner_expBasisLp_eq_fourier_indicator hmeas hfin.ne] using hbes
    have hnonempty : {t : EuclideanSpace ℝ (Fin d) |
        (Summable (fun l : Λ ↦ H (t - l.1)) ∧ (∑' l : Λ, H (t - l.1)) = ℓ) ∧
        (∑' l : Λ, H (t - l.1)) ≤ w}.Nonempty := by
      have hae_both := (tilesAtLevelAE_iff.mp htile).and hae_le
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hzero : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
        rw [← Set.compl_empty, ← hemp]
        exact mem_ae_iff.mp hae_both
      have h1pos : (0 : ℝ≥0∞) < volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
        calc (0 : ℝ≥0∞) < 1 := zero_lt_one
          _ = volume (unitCubeIcc d) := (volume_unitCubeIcc d).symm
          _ ≤ volume Set.univ := measure_mono (Set.subset_univ _)
      exact h1pos.ne' hzero
    obtain ⟨t, ⟨_, hsum⟩, hle⟩ := hnonempty
    exact hsum ▸ hle
  have hge_w : w ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨l₀, hl₀⟩ := nonempty_of_tilesAtLevelAE_of_pos hℓ htile
    let U : Set (EuclideanSpace ℝ (Fin d)) := {t | ℓ < H (t - l₀)}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (hcont.comp (continuous_id.sub continuous_const))
    have hU_ne : U.Nonempty := ⟨l₀, by simpa [U, hzero0] using hlt⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_null : volume U = 0 := by
      refine measure_mono_null (t := {t | ¬ (Summable (fun l : Λ ↦ H (t - l.1)) ∧
        (∑' l : Λ, H (t - l.1)) = ℓ)}) (fun t ht ⟨hsumm, hsum⟩ ↦ ?_)
        (mem_ae_iff.mp (tilesAtLevelAE_iff.mp htile))
      have hle_sum : H (t - l₀) ≤ ∑' l : Λ, H (t - l.1) :=
        hsumm.le_tsum ⟨l₀, hl₀⟩ fun _ _ ↦ sq_nonneg _
      rw [hsum] at hle_sum
      exact not_lt_of_ge hle_sum ht
    exact hU_pos.ne' hU_null
  exact le_antisymm hle_w hge_w

/-- Sharpness witness for the level condition in the symmetric reformulation (`d = 2`):
without orthogonality, $|\widehat{\mathbf{1}_{[-1/2, 1/2)^2}}|^2$ tiles $\mathbb{R}^2$
pointwise at level $2 \ne 1^2 = \mathrm{vol}([-1/2, 1/2)^2)^2$ along the non-orthogonal union
$\mathbb{Z}^2 \cup (\frac{1}{2}e_0 + \mathbb{Z}^2)$. -/
theorem tilesAtLevel_fourier_centeredCube_level_two_finTwo :
    let a : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let Λ₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Set.range (zLatticeVec (d := 2)) ∪ (a +ᵥ Set.range (zLatticeVec (d := 2)))
    TilesAtLevel (fun ξ ↦ ‖𝓕 ((centeredCube 2).indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) Λ₂ 2 ∧
      ¬ IsExponentialOrthogonal (centeredCube 2) Λ₂ := by
  let a : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := Set.range (zLatticeVec (d := 2))
  let Λ₂ : Set (EuclideanSpace ℝ (Fin 2)) := Z ∪ (a +ᵥ Z)
  let H : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ ‖𝓕 ((centeredCube 2).indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  have hdisj : Disjoint Z (a +ᵥ Z) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k₁, rfl⟩ ⟨_, ⟨k₂, rfl⟩, hmem⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem
    change (a + zLatticeVec k₂) 0 = (zLatticeVec k₁) 0 at h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zLatticeVec_apply, a,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one] at h0
    have h2 : (2 * (k₁ 0 - k₂ 0) : ℤ) = 1 := by
      exact_mod_cast (by push_cast; linarith : 2 * ((k₁ 0 - k₂ 0 : ℤ) : ℝ) = 1)
    omega
  have hZ_tile : TilesAtLevel H Z 1 := tilesAtLevel_fourier_centeredCube_finTwo
  have haZ_tile : TilesAtLevel H (a +ᵥ Z) 1 := by
    rw [tilesAtLevel_iff]
    intro ξ
    let e : Z ≃ (a +ᵥ Z : Set (EuclideanSpace ℝ (Fin 2))) :=
      Equiv.Set.image (a + ·) Z (add_right_injective a)
    have hsub : ∀ l : Z, ξ - (e l).1 = (ξ - a) - l.1 := fun l ↦ by
      change ξ - (a + l.1) = (ξ - a) - l.1
      rw [sub_add_eq_sub_sub]
    obtain ⟨hsumm, hsum⟩ := (tilesAtLevel_iff.mp hZ_tile) (ξ - a)
    refine ⟨e.summable_iff.mp (hsumm.congr fun l ↦ ?_), ?_⟩
    · simp only [Function.comp_def, hsub]
    · rw [← e.tsum_eq]
      simpa only [Function.comp_def, hsub] using hsum
  have htile2 : TilesAtLevel H Λ₂ 2 := by
    rw [tilesAtLevel_iff]
    intro ξ
    obtain ⟨hs1, ht1⟩ := (tilesAtLevel_iff.mp hZ_tile) ξ
    obtain ⟨hs2, ht2⟩ := (tilesAtLevel_iff.mp haZ_tile) ξ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun l ↦ H (ξ - l)
    have hhas : HasSum (fun l : Λ₂ ↦ f l.1) (1 + 1) := by
      have h1' : HasSum (f ∘ Subtype.val : Z → ℝ) 1 := ht1 ▸ hs1.hasSum
      have h2' : HasSum (f ∘ Subtype.val : ↥(a +ᵥ Z) → ℝ) 1 := ht2 ▸ hs2.hasSum
      exact h1'.add_disjoint hdisj h2'
    refine ⟨hhas.summable, ?_⟩
    simpa [f] using hhas.tsum_eq.trans (by norm_num)
  have hnot_orth : ¬ IsExponentialOrthogonal (centeredCube 2) Λ₂ := fun h ↦ by
    have hsub : ({0, a} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Λ₂ := by
      intro x hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨0, zLatticeVec_zero 2⟩
      · exact Or.inr ⟨0, ⟨0, zLatticeVec_zero 2⟩, by simp⟩
    exact not_isExponentialOrthogonal_centeredCube_half_single_finTwo (h.mono hsub)
  exact ⟨htile2, hnot_orth⟩

end SymmetricConjectureAndLevel

/-! ### 5. Inner Product and Fourier Zero-Set Characterization of Orthogonality -/

section FourierZeroSet

variable {d : ℕ}

/-- Explicit $L^2(\Omega)$ inner product formula: $\langle e_\lambda, e_\mu \rangle_{L^2(\Omega)} =
\int_\Omega \overline{e_\lambda(x)} e_\mu(x)\,dx = \widehat{\mathbf{1}_\Omega}(\lambda - \mu)$. -/
theorem inner_expBasisLp_eq_integral_and_fourier {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) (l μ : EuclideanSpace ℝ (Fin d)) :
    ⟪expBasisLp Ω hΩ l, expBasisLp Ω hΩ μ⟫_ℂ =
        ∫ x in Ω, star (expBasisFun l x) * expBasisFun μ x ∧
      ⟪expBasisLp Ω hΩ l, expBasisLp Ω hΩ μ⟫_ℂ =
        𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (l - μ) := by
  refine ⟨?_, inner_expBasisLp_eq_fourier_indicator hmeas hΩ l μ⟩
  rw [inner_expBasisLp_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (star_mul_expBasisFun l μ x).symm

/-- Direct pairwise inner-product form of the Fourier zero-set characterization: for measurable
finite-measure $\Omega$, `{expBasisLp Ω hΩ l : l ∈ Λ}` is pairwise orthogonal in $L^2(\Omega)$
if and only if $\Lambda - \Lambda \subseteq \{\widehat{\mathbf{1}_\Omega} = 0\} \cup \{0\}$. -/
theorem pairwise_orthogonal_expBasisLp_iff_sub_mem_zeros
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hΩ : volume Ω ≠ ⊤) :
    Pairwise (fun a b : Λ ↦ ⟪expBasisLp Ω hΩ a.1, expBasisLp Ω hΩ b.1⟫_ℂ = 0) ↔
      Λ - Λ ⊆ {ξ | 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ = 0} ∪ {0} := by
  rw [← isExponentialOrthogonal_iff_of_ne_top hΩ]
  exact isExponentialOrthogonal_iff_sub_mem_zeros hmeas hΩ

/-- `IsExponentialOrthogonal Ω Λ` holds if and only if $\Omega$ has finite measure and
$\Lambda - \Lambda \subseteq \{\widehat{\mathbf{1}_\Omega} = 0\} \cup \{0\}$. -/
theorem isExponentialOrthogonal_iff_diff_subset_zeros
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω) :
    IsExponentialOrthogonal Ω Λ ↔
      volume Ω ≠ ⊤ ∧ Λ - Λ ⊆ {ξ | 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ = 0} ∪ {0} :=
  ⟨fun h ↦
      ⟨h.volume_ne_top, (isExponentialOrthogonal_iff_sub_mem_zeros hmeas h.volume_ne_top).mp h⟩,
    fun ⟨hΩ, hsub⟩ ↦ (isExponentialOrthogonal_iff_sub_mem_zeros hmeas hΩ).mpr hsub⟩

/-- Positive planar witness: on `centeredCube 2`, the integer lattice $\mathbb{Z}^2$ satisfies
both the difference-set zero containment and the spectrum-as-tiling identity at level $1$. -/
theorem witness_spectrumAsTiling_and_zeros_centeredCube_finTwo :
    let Z : Set (EuclideanSpace ℝ (Fin 2)) := Set.range (zLatticeVec (d := 2))
    Z - Z ⊆ {ξ | 𝓕 ((centeredCube 2).indicator (fun _ ↦ (1 : ℂ))) ξ = 0} ∪ {0} ∧
      TilesAtLevel (fun ξ ↦ ‖𝓕 ((centeredCube 2).indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) Z 1 :=
  ⟨(isExponentialOrthogonal_iff_sub_mem_zeros (measurableSet_centeredCube 2) (by simp)).mp
      (isExponentialOrthogonalBasis_centeredCube_finTwo.isExponentialOrthogonal),
    tilesAtLevel_fourier_centeredCube_finTwo⟩

/-- Negative planar witness: for $\Lambda = \{0, \frac{1}{2}e_0\}$ on `centeredCube 2`, the
difference set $\Lambda - \Lambda$ fails to lie in
$\{\widehat{\mathbf{1}_{[-1/2, 1/2)^2}} = 0\} \cup \{0\}$. -/
theorem witness_non_orthogonal_sub_not_mem_zeros_finTwo :
    let Λ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {0, (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    ¬ (Λ - Λ ⊆ {ξ | 𝓕 ((centeredCube 2).indicator (fun _ ↦ (1 : ℂ))) ξ = 0} ∪ {0}) := by
  intro Λ hsub
  exact not_isExponentialOrthogonal_centeredCube_half_single_finTwo
    ((isExponentialOrthogonal_iff_sub_mem_zeros (measurableSet_centeredCube 2)
      (by simp)).mpr hsub)

end FourierZeroSet

end Papers.arxiv_2509_05782

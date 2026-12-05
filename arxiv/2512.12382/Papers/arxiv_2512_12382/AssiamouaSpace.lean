module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, Isiaka Aremua, "Spectral
   Barron spaces of vector-valued functions on compact groups", arXiv:2512.12382,
   https://arxiv.org/abs/2512.12382v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactGroupVector

/-!
# Assiamoua Spaces and Vector-Valued Fourier Analysis on Compact Groups

This module formalizes Section 2 (*Harmonic analysis of vector-valued functions on compact groups*)
of Yaogan Mensah and Isiaka Aremua, *Spectral Barron spaces of vector-valued functions on compact
groups* (`arXiv:2512.12382`), reusing `CompactGroupHarmonic` vector-valued Fourier analysis and
`CompactGroupHarmonic.SchattenSeq`.

## Main definitions and statements

* `Papers.arxiv_2512_12382.matrixCoeffEntry`, `integral_matrixCoeffEntry_mul_star`: matrix
  coefficient entries and Schur orthogonality.
* `Papers.arxiv_2512_12382.fourierCoeffBasis`, `fourierCoeff`,
  `fourierCoeffBasis_eq_fourierSesqFun`: vector-valued Fourier coefficients on `L¹(G, A)` and
  bridge to `fourierSesqFun`.
* `Papers.arxiv_2512_12382.CoeffFamily`, `MemAssiamouaSpace`, `AssiamouaSpace`,
  `sesqOfCoeffFamily`, `fourierSesqOfLp`: Assiamoua spaces `𝒮_p(Ĝ, A)` via `SchattenSeq`.
* `Papers.arxiv_2512_12382.continuousMapToLp`, `fourierSynthesisCont`,
  `fourierCoeffBasis_toLp_fourierSynthesisCont`, `eq_zero_of_fourierCoeffBasis_eq_zero`,
  `toLp_fourierSynthesisCont_eq`: Fourier synthesis on `𝒮_1(Ĝ, A)` and Peter--Weyl inversion.
-/

public section

namespace Papers.arxiv_2512_12382

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

/-! ### Matrix coefficient entries and Schur orthogonality -/

section MatrixCoefficients

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The `(i, j)`-th matrix coefficient entry `x ↦ ⟪m.basis i, m.rep x (m.basis j)⟫_ℂ` of a
unitary irreducible representation model `m`. -/
noncomputable def matrixCoeffEntry (m : TauCeti.IrrepModel ℂ G) (i j : Fin m.dim) : C(G, ℂ) where
  toFun x := ⟪m.basis i, m.rep x (m.basis j)⟫_ℂ
  continuous_toFun :=
    Continuous.inner continuous_const (m.continuous_rep.clm_apply continuous_const)

@[simp]
theorem matrixCoeffEntry_apply (m : TauCeti.IrrepModel ℂ G) (i j : Fin m.dim) (x : G) :
    matrixCoeffEntry m i j x = ⟪m.basis i, m.rep x (m.basis j)⟫_ℂ := by
  unfold matrixCoeffEntry; rfl

/-- Relation between `matrixCoeffEntry` and `ContRepresentation.matrixCoeff`. -/
theorem matrixCoeffEntry_eq_star_matrixCoeff (m : TauCeti.IrrepModel ℂ G) (i j : Fin m.dim)
    (x : G) :
    matrixCoeffEntry m i j x =
      starRingEnd ℂ (ContRepresentation.matrixCoeff m.rep m.continuous_rep
        (m.basis j) (m.basis i) x) := by
  rw [matrixCoeffEntry_apply, ContRepresentation.matrixCoeff_apply, inner_conj_symm]

/-- Every matrix coefficient entry of a unitary irreducible representation model has modulus at
most `1`. -/
theorem norm_matrixCoeffEntry_le_one (m : TauCeti.IrrepModel ℂ G) (i j : Fin m.dim) (x : G) :
    ‖matrixCoeffEntry m i j x‖ ≤ 1 := by
  rw [matrixCoeffEntry_apply]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [m.isUnitary.norm_map, m.basis.norm_eq_one, m.basis.norm_eq_one, one_mul]

/-- Schur orthogonality for matrix coefficient entries of a skeleton of unitary irreducible
representations with respect to the normalized Haar probability measure. -/
theorem integral_matrixCoeffEntry_mul_star [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {ι : Type*} [DecidableEq ι]
    {models : ι → TauCeti.IrrepModel ℂ G} (hskel : TauCeti.IsIrrepSkeleton models)
    (σ σ' : ι) (i j : Fin (models σ).dim) (k l : Fin (models σ').dim) :
    ∫ x, matrixCoeffEntry (models σ) i j x *
        starRingEnd ℂ (matrixCoeffEntry (models σ') k l x) ∂(TauCeti.haarProb G) =
      if h : σ = σ' then
        if i = h ▸ k ∧ j = h ▸ l then ((models σ).dim : ℂ)⁻¹ else 0
      else 0 := by
  classical
  have hinner :
      ∫ x, matrixCoeffEntry (models σ) i j x *
          starRingEnd ℂ (matrixCoeffEntry (models σ') k l x) ∂(TauCeti.haarProb G) =
        ⟪ContRepresentation.matrixCoeffLp (models σ).rep (models σ).continuous_rep
            ((models σ).basis j) ((models σ).basis i),
          ContRepresentation.matrixCoeffLp (models σ').rep (models σ').continuous_rep
            ((models σ').basis l) ((models σ').basis k)⟫_ℂ := by
    rw [ContRepresentation.inner_matrixCoeffLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [matrixCoeffEntry_apply, inner_conj_symm, mul_comm]
  rw [hinner]
  by_cases h : σ = σ'
  · subst h
    rw [(models σ).rep.schur_orthogonality_basis (models σ).continuous_rep (models σ).isUnitary
      (models σ).isIrreducible (models σ).basis i j k l]
    simp only [↓reduceDIte]
    split_ifs <;> simp_all
  · simp only [h, ↓reduceDIte]
    exact ContRepresentation.schur_orthogonality (models σ).rep (models σ).continuous_rep
      (models σ').rep (models σ').continuous_rep (models σ').isUnitary (models σ).isIrreducible
      (models σ').isIrreducible (hskel.pairwise_isEmpty_equiv h) _ _ _ _

end MatrixCoefficients

/-! ### Vector-valued Fourier coefficients -/

section FourierCoefficients

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

private theorem integrable_inner_rep_smul (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    Integrable (fun x ↦ ⟪m.rep x η, ξ⟫_ℂ • f x) (TauCeti.haarProb G) := by
  refine ((L1.integrable_coeFn f).norm.const_mul (‖η‖ * ‖ξ‖)).mono' ?_ ?_
  · exact ((Continuous.inner (m.continuous_rep.clm_apply continuous_const)
      continuous_const).aestronglyMeasurable).smul (Lp.aestronglyMeasurable f)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((norm_inner_le_norm _ _).trans_eq (by rw [m.isUnitary.norm_map])) (norm_nonneg _)

omit [NormedSpace ℂ A] in
private theorem integrable_inv_coeFn (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    Integrable (fun x ↦ f x⁻¹) (TauCeti.haarProb G) :=
  (Measure.measurePreserving_inv (TauCeti.haarProb G)).integrable_comp_emb
    (MeasurableEquiv.inv G).measurableEmbedding |>.mpr (L1.integrable_coeFn f)

/-- The `(j, i)`-th basis Fourier coefficient of a Bochner integrable function `f ∈ L¹(G, A)`
with respect to a unitary irreducible representation model `m`. -/
noncomputable def fourierCoeffBasis
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) : A :=
  ∫ x, ⟪m.rep x (m.basis i), m.basis j⟫_ℂ • f x ∂(TauCeti.haarProb G)

theorem fourierCoeffBasis_def
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeffBasis f m j i =
      ∫ x, ⟪m.rep x (m.basis i), m.basis j⟫_ℂ • f x ∂(TauCeti.haarProb G) := by
  unfold fourierCoeffBasis; rfl

/-- Bridge between `fourierCoeffBasis` and `CompactGroupHarmonic.fourierSesqFun` via inversion
invariance of the normalized Haar probability measure. -/
theorem fourierCoeffBasis_eq_fourierSesqFun
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeffBasis f m j i =
      CompactGroupHarmonic.fourierSesqFun m (fun x ↦ f x⁻¹) (m.basis i) (m.basis j) := by
  rw [fourierCoeffBasis_def, CompactGroupHarmonic.fourierSesqFun_def,
    ← integral_inv_eq_self (μ := TauCeti.haarProb G)
      (fun x : G ↦ ⟪(m.rep x).adjoint (m.basis i), m.basis j⟫_ℂ • f x⁻¹)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [m.isUnitary.adjoint_eq_inv]

/-- The vector-valued Fourier coefficient of `f ∈ L¹(G, A)` at a unitary irreducible model `m`,
viewed as a sesquilinear map `(ξ, η) ↦ ∫ x, ⟪m.rep x η, ξ⟫_ℂ • f x ∂(haarProb G)`. -/
noncomputable def fourierCoeff
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (m : TauCeti.IrrepModel ℂ G) :
    EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] EuclideanSpace ℂ (Fin m.dim) →ₗ⋆[ℂ] A where
  toFun ξ :=
    { toFun := fun η ↦ ∫ x, ⟪m.rep x η, ξ⟫_ℂ • f x ∂(TauCeti.haarProb G)
      map_add' := fun η₁ η₂ ↦ by
        simp_rw [map_add, inner_add_left, add_smul]
        exact integral_add (integrable_inner_rep_smul f m ξ η₁)
          (integrable_inner_rep_smul f m ξ η₂)
      map_smul' := fun c η ↦ by
        simp only [map_smul, inner_smul_left, mul_smul]
        exact integral_smul (starRingEnd ℂ c) _ }
  map_add' ξ₁ ξ₂ := by
    ext η; simp_rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_right, add_smul]
    exact integral_add (integrable_inner_rep_smul f m ξ₁ η) (integrable_inner_rep_smul f m ξ₂ η)
  map_smul' c ξ := by
    ext η; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      inner_smul_right, mul_smul]; exact integral_smul c _

@[simp]
theorem fourierCoeff_apply
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (ξ η : EuclideanSpace ℂ (Fin m.dim)) :
    fourierCoeff f m ξ η = ∫ x, ⟪m.rep x η, ξ⟫_ℂ • f x ∂(TauCeti.haarProb G) := by
  unfold fourierCoeff; rfl

theorem fourierCoeff_apply_basis
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeff f m (m.basis j) (m.basis i) = fourierCoeffBasis f m j i := by
  rw [fourierCoeff_apply, fourierCoeffBasis_def]

@[simp]
theorem fourierCoeffBasis_zero (m : TauCeti.IrrepModel ℂ G)
    (j i : Fin m.dim) :
    fourierCoeffBasis (0 : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) m j i = 0 := by
  rw [fourierCoeffBasis_def]
  refine (integral_congr_ae ?_).trans (integral_zero G A)
  filter_upwards [Lp.coeFn_zero A 1 (TauCeti.haarProb G)] with x hx
  simp only [hx, Pi.zero_apply, smul_zero]

theorem fourierCoeffBasis_add
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeffBasis (f + g) m j i =
      fourierCoeffBasis f m j i + fourierCoeffBasis g m j i := by
  rw [fourierCoeffBasis_def, fourierCoeffBasis_def, fourierCoeffBasis_def, ← integral_add
    (integrable_inner_rep_smul f m (m.basis j) (m.basis i))
    (integrable_inner_rep_smul g m (m.basis j) (m.basis i))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  simp only [hx, Pi.add_apply, smul_add]

theorem fourierCoeffBasis_neg
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeffBasis (-f) m j i = -fourierCoeffBasis f m j i := by
  rw [fourierCoeffBasis_def, fourierCoeffBasis_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg f] with x hx
  simp only [hx, Pi.neg_apply, smul_neg]

theorem fourierCoeffBasis_sub
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeffBasis (f - g) m j i =
      fourierCoeffBasis f m j i - fourierCoeffBasis g m j i := by
  rw [sub_eq_add_neg, fourierCoeffBasis_add, fourierCoeffBasis_neg, sub_eq_add_neg]

theorem fourierCoeffBasis_smul (c : ℂ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeffBasis (c • f) m j i = c • fourierCoeffBasis f m j i := by
  rw [fourierCoeffBasis_def, fourierCoeffBasis_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  simp only [hx, Pi.smul_apply, smul_comm _ c]

/-- Each basis Fourier coefficient of `f ∈ L¹(G, A)` has norm bounded by `‖f‖_{L¹}`. -/
theorem norm_fourierCoeffBasis_le
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    ‖fourierCoeffBasis f m j i‖ ≤ ‖f‖ := by
  rw [fourierCoeffBasis_eq_fourierSesqFun]
  refine (CompactGroupHarmonic.norm_fourierSesqFun_le m (integrable_inv_coeFn f)
    (m.basis i) (m.basis j)).trans_eq ?_
  simp only [m.basis.norm_eq_one, mul_one, one_mul,
    integral_inv_eq_self (μ := TauCeti.haarProb G) (fun x ↦ ‖f x‖),
    ← L1.norm_eq_integral_norm]

end FourierCoefficients

/-! ### Assiamoua spaces `𝒮_p(Ĝ, A)` via `CompactGroupHarmonic.SchattenSeq` -/

section AssiamouaSpaceSection

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- A family of matrix-valued Fourier coefficients indexed by `models`. -/
abbrev CoeffFamily (models : ι → TauCeti.IrrepModel ℂ G) (A : Type*) : Type _ :=
  ∀ σ : ι, Fin (models σ).dim → Fin (models σ).dim → A

/-- Membership predicate for the Assiamoua space `𝒮_p(Ĝ, A)`, reusing
`CompactGroupHarmonic.MemSchattenSeq`. -/
abbrev MemAssiamouaSpace (models : ι → TauCeti.IrrepModel ℂ G) (p : ℝ≥0∞)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (φ : CompactGroupHarmonic.SchattenSesq models A) : Prop :=
  CompactGroupHarmonic.MemSchattenSeq models p φ

/-- The Assiamoua space `𝒮_p(Ĝ, A)` (`1 ≤ p ≤ ∞`), reusing `CompactGroupHarmonic.SchattenSeq`. -/
abbrev AssiamouaSpace (models : ι → TauCeti.IrrepModel ℂ G) (p : ℝ≥0∞)
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] : Type _ :=
  CompactGroupHarmonic.SchattenSeq models p A

/-- `ℂ`-linear equivalence identifying matrix coefficient families `CoeffFamily models A` with
sesquilinear families `CompactGroupHarmonic.SchattenSesq models A`. -/
noncomputable def sesqOfCoeffFamily (models : ι → TauCeti.IrrepModel ℂ G)
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] :
    CoeffFamily models A ≃ₗ[ℂ] CompactGroupHarmonic.SchattenSesq models A where
  toFun M σ :=
    { toFun := fun ξ ↦
        { toFun := fun η ↦
            ∑ a : Fin (models σ).dim, ∑ b : Fin (models σ).dim,
              (starRingEnd ℂ ((models σ).basis.repr ξ b) *
                (models σ).basis.repr η a) • M σ a b
          map_add' := fun η₁ η₂ ↦ by
            simp only [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c η ↦ by
            simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            congr 1; ring }
      map_add' := fun ξ₁ ξ₂ ↦ LinearMap.ext fun η ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ LinearMap.ext fun η ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_mul, mul_assoc] }
  invFun φ σ j i := φ σ ((models σ).basis i) ((models σ).basis j)
  left_inv M := by
    ext σ j i
    exact CompactGroupHarmonic.sesq_basis_eval (models σ).basis (fun ab ↦ M σ ab.1 ab.2) j i
  right_inv φ := by
    ext σ ξ η; exact (CompactGroupHarmonic.sesq_basis_reconstruct (models σ).basis (φ σ) ξ η).symm
  map_add' M₁ M₂ := by
    ext σ ξ η; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply,
      smul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    ext σ ξ η; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, LinearMap.smul_apply,
      RingHom.id_apply, Finset.smul_sum, smul_smul, mul_comm c]

@[simp]
theorem sesqOfCoeffFamily_apply_basis (models : ι → TauCeti.IrrepModel ℂ G)
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    (M : CoeffFamily models A) (σ : ι) (i j : Fin (models σ).dim) :
    sesqOfCoeffFamily models A M σ ((models σ).basis i) ((models σ).basis j) = M σ j i := by
  unfold sesqOfCoeffFamily
  exact CompactGroupHarmonic.sesq_basis_eval (models σ).basis (fun ab ↦ M σ ab.1 ab.2) j i

@[simp]
theorem sesqOfCoeffFamily_symm_apply (models : ι → TauCeti.IrrepModel ℂ G)
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    (φ : CompactGroupHarmonic.SchattenSesq models A) (σ : ι) (j i : Fin (models σ).dim) :
    (sesqOfCoeffFamily models A).symm φ σ j i =
      φ σ ((models σ).basis i) ((models σ).basis j) := by
  unfold sesqOfCoeffFamily; rfl

/-- Sigma-indexed summability characterization of `MemAssiamouaSpace` for `0 < p`. -/
theorem memAssiamouaSpace_ofReal_iff_summable {models : ι → TauCeti.IrrepModel ℂ G}
    {p : ℝ} (hp : 0 < p) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (φ : CompactGroupHarmonic.SchattenSesq models A) :
    MemAssiamouaSpace models (ENNReal.ofReal p) φ ↔
      Summable fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
        ((models x.1).dim : ℝ) *
          ‖φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ ^ p := by
  rw [MemAssiamouaSpace, CompactGroupHarmonic.memSchattenSeq_ofReal_iff models hp φ,
    summable_sigma_of_nonneg (fun _ ↦ by positivity), and_iff_right (fun _ ↦ Summable.of_finite)]
  refine summable_congr fun σ ↦ ?_
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]

/-- Sigma-indexed summability characterization of `MemAssiamouaSpace models 1 φ`. -/
theorem memAssiamouaSpace_one_iff_summable {models : ι → TauCeti.IrrepModel ℂ G}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (φ : CompactGroupHarmonic.SchattenSesq models A) :
    MemAssiamouaSpace models 1 φ ↔
      Summable fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
        ((models x.1).dim : ℝ) *
          ‖φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ := by
  simpa only [ENNReal.ofReal_one, Real.rpow_one] using
    memAssiamouaSpace_ofReal_iff_summable zero_lt_one φ

/-- Sigma-indexed summability characterization of `MemAssiamouaSpace models 2 φ`. -/
theorem memAssiamouaSpace_two_iff_summable {models : ι → TauCeti.IrrepModel ℂ G}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (φ : CompactGroupHarmonic.SchattenSesq models A) :
    MemAssiamouaSpace models 2 φ ↔
      Summable fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
        ((models x.1).dim : ℝ) *
          ‖φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ ^ 2 := by
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_two] using
    memAssiamouaSpace_ofReal_iff_summable (zero_lt_two' ℝ) φ

private theorem tsum_sigma_dim_mul_rpow {models : ι → TauCeti.IrrepModel ℂ G}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (φ : CompactGroupHarmonic.SchattenSesq models A) (r : ℝ)
    (hsum : Summable fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
      ((models x.1).dim : ℝ) *
        ‖φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ ^ r) :
    (∑' σ : ι, ((models σ).dim : ℝ) * ∑ a : Fin (models σ).dim, ∑ b : Fin (models σ).dim,
      ‖φ σ ((models σ).basis b) ((models σ).basis a)‖ ^ r) =
      ∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) *
          ‖φ x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ ^ r := by
  rw [hsum.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun σ ↦ ?_
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]

namespace AssiamouaSpace

variable {models : ι → TauCeti.IrrepModel ℂ G} {A : Type*}
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Norm-power formula in `AssiamouaSpace models (ENNReal.ofReal p) A` (`0 < p`) as a Sigma-indexed
`tsum`. -/
theorem norm_ofReal_rpow_eq_tsum {p : ℝ} (hp : 0 < p)
    (φ : AssiamouaSpace models (ENNReal.ofReal p) A) :
    ‖φ‖ ^ p =
      ∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) *
          ‖φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ ^ p := by
  have hsum := (memAssiamouaSpace_ofReal_iff_summable hp φ.toSesq).mp φ.mem_schatten
  rw [CompactGroupHarmonic.schattenSeq_ofReal_norm_rpow_eq hp φ,
    tsum_sigma_dim_mul_rpow φ.toSesq p hsum]

/-- Norm formula in `AssiamouaSpace models (ENNReal.ofReal p) A` (`0 < p`) as a Sigma-indexed
`tsum`. -/
theorem norm_ofReal_eq_tsum {p : ℝ} (hp : 0 < p)
    (φ : AssiamouaSpace models (ENNReal.ofReal p) A) :
    ‖φ‖ =
      (∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) *
          ‖φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ ^ p) ^ (1 / p) := by
  have hsum := (memAssiamouaSpace_ofReal_iff_summable hp φ.toSesq).mp φ.mem_schatten
  rw [CompactGroupHarmonic.schattenSeq_ofReal_norm_eq hp φ,
    tsum_sigma_dim_mul_rpow φ.toSesq p hsum]

/-- Norm formula in `AssiamouaSpace models 1 A` as a Sigma-indexed `tsum`. -/
theorem norm_one_eq_tsum (φ : AssiamouaSpace models 1 A) :
    ‖φ‖ =
      ∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) *
          ‖φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ := by
  have hsum := (memAssiamouaSpace_one_iff_summable φ.toSesq).mp φ.mem_schatten
  have hnorm := CompactGroupHarmonic.schattenSeq_norm_rpow_eq
    (models := models) (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top φ
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    hnorm.trans (tsum_sigma_dim_mul_rpow φ.toSesq 1 (by simpa using hsum))

/-- Squared norm formula in `AssiamouaSpace models 2 A` as a Sigma-indexed `tsum`. -/
theorem norm_two_sq_eq_tsum (φ : AssiamouaSpace models 2 A) :
    ‖φ‖ ^ 2 =
      ∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) *
          ‖φ.toSesq x.1 ((models x.1).basis x.2.2) ((models x.1).basis x.2.1)‖ ^ 2 := by
  have hsum := (memAssiamouaSpace_two_iff_summable φ.toSesq).mp φ.mem_schatten
  have hnorm := CompactGroupHarmonic.schattenSeq_norm_rpow_eq
    (models := models) (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top φ
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hnorm.trans (tsum_sigma_dim_mul_rpow φ.toSesq 2 (by simpa using hsum))

/-- Completeness of `AssiamouaSpace models p A` for `[Fact (1 ≤ p)]` and `[CompleteSpace A]`. -/
theorem completeSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] [CompleteSpace A] :
    CompleteSpace (AssiamouaSpace models p A) :=
  inferInstance

/-- Completeness of `AssiamouaSpace models (ENNReal.ofReal p) A` for
`[Fact (1 ≤ ENNReal.ofReal p)]` and `[CompleteSpace A]`. -/
theorem completeSpace_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [CompleteSpace A] :
    CompleteSpace (AssiamouaSpace models (ENNReal.ofReal p) A) :=
  inferInstance

end AssiamouaSpace

end AssiamouaSpaceSection

section FourierSesqOfLp

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

private noncomputable def toCoeffFamilyLinear
    (models : ι → TauCeti.IrrepModel ℂ G) :
    MeasureTheory.Lp A 1 (TauCeti.haarProb G) →ₗ[ℂ] CoeffFamily models A where
  toFun f τ j i := fourierCoeffBasis f (models τ) j i
  map_add' f g := by ext τ j i; exact fourierCoeffBasis_add f g (models τ) j i
  map_smul' c f := by
    ext τ j i
    simp only [RingHom.id_apply, Pi.smul_apply, fourierCoeffBasis_smul]

private noncomputable def fourierSesqLinear
    (models : ι → TauCeti.IrrepModel ℂ G) :
    MeasureTheory.Lp A 1 (TauCeti.haarProb G) →ₗ[ℂ] CompactGroupHarmonic.SchattenSesq models A :=
  (sesqOfCoeffFamily models A).toLinearMap.comp (toCoeffFamilyLinear models)

/-- The sesquilinear Fourier coefficient family of `f ∈ L¹(G, A)`, agreeing on basis vectors
`((models σ).basis i, (models σ).basis j)` with `fourierCoeffBasis f (models σ) j i`. -/
noncomputable def fourierSesqOfLp (models : ι → TauCeti.IrrepModel ℂ G)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (σ : ι) :
    EuclideanSpace ℂ (Fin (models σ).dim) →ₗ⋆[ℂ]
      EuclideanSpace ℂ (Fin (models σ).dim) →ₗ[ℂ] A :=
  fourierSesqLinear models f σ

@[simp]
theorem fourierSesqOfLp_apply_basis (models : ι → TauCeti.IrrepModel ℂ G)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (σ : ι) (i j : Fin (models σ).dim) :
    fourierSesqOfLp models f σ ((models σ).basis i) ((models σ).basis j) =
      fourierCoeffBasis f (models σ) j i := by
  unfold fourierSesqOfLp fourierSesqLinear toCoeffFamilyLinear
  exact sesqOfCoeffFamily_apply_basis models A
    (fun τ j' i' ↦ fourierCoeffBasis f (models τ) j' i') σ i j

@[simp]
theorem fourierSesqOfLp_zero (models : ι → TauCeti.IrrepModel ℂ G) :
    fourierSesqOfLp (G := G) (A := A) models 0 = 0 :=
  map_zero (fourierSesqLinear models)

theorem fourierSesqOfLp_add {models : ι → TauCeti.IrrepModel ℂ G}
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    fourierSesqOfLp models (f + g) = fourierSesqOfLp models f + fourierSesqOfLp models g :=
  map_add (fourierSesqLinear models) f g

theorem fourierSesqOfLp_neg {models : ι → TauCeti.IrrepModel ℂ G}
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    fourierSesqOfLp models (-f) = -fourierSesqOfLp models f :=
  map_neg (fourierSesqLinear models) f

theorem fourierSesqOfLp_sub {models : ι → TauCeti.IrrepModel ℂ G}
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    fourierSesqOfLp models (f - g) = fourierSesqOfLp models f - fourierSesqOfLp models g :=
  map_sub (fourierSesqLinear models) f g

theorem fourierSesqOfLp_smul {models : ι → TauCeti.IrrepModel ℂ G}
    (c : ℂ) (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    fourierSesqOfLp models (c • f) = c • fourierSesqOfLp models f :=
  map_smul (fourierSesqLinear models) c f

end FourierSesqOfLp

/-! ### Fourier synthesis on `𝒮_1(Ĝ, A)`, injectivity, and Peter--Weyl inversion -/

section Inversion

variable {G A : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup A]

/-- Every continuous map `f : C(G, A)` on a compact group `G` belongs to `L^p(G, A)` for all
`p : ℝ≥0∞`, without any second-countability assumption. -/
private theorem memLp_continuousMap [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) (f : C(G, A)) :
    MemLp f p (TauCeti.haarProb G) :=
  MemLp.of_bound (TauCeti.integrable_continuousMap G f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall f.norm_coe_le_norm)

/-- Canonical `L^p(G, A)` class of a continuous map `f : C(G, A)` on a compact group `G`,
constructed without any second-countability assumption. -/
noncomputable def continuousMapToLp [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) (f : C(G, A)) :
    MeasureTheory.Lp A p (TauCeti.haarProb G) :=
  (memLp_continuousMap p f).toLp f

/-- Almost everywhere, `continuousMapToLp p f` agrees pointwise with `f`. -/
theorem coeFn_continuousMapToLp [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) (f : C(G, A)) :
    (continuousMapToLp p f : G → A) =ᵐ[TauCeti.haarProb G] f :=
  (memLp_continuousMap p f).coeFn_toLp

/-- For every `p : ℝ≥0∞`, `‖continuousMapToLp p f‖ ≤ ‖f‖`. -/
theorem norm_continuousMapToLp_le [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) (f : C(G, A)) :
    ‖continuousMapToLp p f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_continuousMapToLp p f)]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) ?_
  simpa [measure_univ] using eLpNorm_le_of_ae_bound (memLp_continuousMap p f).aestronglyMeasurable
    (Filter.Eventually.of_forall f.norm_coe_le_norm)

@[simp]
theorem continuousMapToLp_zero [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) :
    continuousMapToLp p (0 : C(G, A)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousMapToLp p (0 : C(G, A)),
    Lp.coeFn_zero A p (TauCeti.haarProb G)] with x h₁ h₂
  rw [h₁, h₂, ContinuousMap.zero_apply, Pi.zero_apply]

theorem continuousMapToLp_add [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) (f g : C(G, A)) :
    continuousMapToLp p (f + g) = continuousMapToLp p f + continuousMapToLp p g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousMapToLp p (f + g),
    Lp.coeFn_add (continuousMapToLp p f) (continuousMapToLp p g),
    coeFn_continuousMapToLp p f, coeFn_continuousMapToLp p g] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, ContinuousMap.add_apply]

theorem continuousMapToLp_neg [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) (f : C(G, A)) :
    continuousMapToLp p (-f) = -continuousMapToLp p f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousMapToLp p (-f),
    Lp.coeFn_neg (continuousMapToLp p f), coeFn_continuousMapToLp p f] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.neg_apply, h₃, ContinuousMap.neg_apply]

theorem continuousMapToLp_sub [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) (f g : C(G, A)) :
    continuousMapToLp p (f - g) = continuousMapToLp p f - continuousMapToLp p g := by
  rw [sub_eq_add_neg, continuousMapToLp_add, continuousMapToLp_neg, ← sub_eq_add_neg]

theorem continuousMapToLp_smul [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedSpace ℂ A]
    (p : ℝ≥0∞) (c : ℂ) (f : C(G, A)) :
    continuousMapToLp p (c • f) = c • continuousMapToLp p f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousMapToLp p (c • f),
    Lp.coeFn_smul c (continuousMapToLp p f), coeFn_continuousMapToLp p f] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, ContinuousMap.smul_apply]

variable {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G} [NormedSpace ℂ A]

private theorem summable_norm_vecFourierSynthesis_singleton [CompactSpace G]
    (φ : AssiamouaSpace models 1 A) :
    Summable fun σ : ι ↦ ‖CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq‖ := by
  have hmem := (CompactGroupHarmonic.memSchattenSeq_one_iff models φ.toSesq).mp φ.mem_schatten
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun σ ↦ ?_) hmem
  simpa using CompactGroupHarmonic.norm_vecFourierSynthesis_le models {σ} φ.toSesq

private theorem summable_vecFourierSynthesis_singleton [CompactSpace G] [CompleteSpace A]
    (φ : AssiamouaSpace models 1 A) :
    Summable fun σ : ι ↦ CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq :=
  have : CompleteSpace C(G, A) :=
    (ContinuousMap.isometryEquivBoundedOfCompact G A).completeSpace_iff.2 inferInstance
  (summable_norm_vecFourierSynthesis_singleton φ).of_norm

private theorem summable_vecFourierSynthesis_eval [CompactSpace G] [CompleteSpace A]
    (φ : AssiamouaSpace models 1 A) (x : G) :
    Summable fun σ : ι ↦ CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq x := by
  simpa [Function.comp_apply] using
    (ContinuousMap.evalCLM ℂ x).summable (summable_vecFourierSynthesis_singleton φ)

/-- Fourier synthesis on `𝒮_1(Ĝ, A)`: maps `φ ∈ 𝒮_1(Ĝ, A)` to the continuous `A`-valued
function `(∑' σ : ι, CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq).comp
(Homeomorph.inv G)`, matching `u^σ_{ji}(x) φ(σ)(e_i, e_j)`. -/
noncomputable def fourierSynthesisCont [IsTopologicalGroup G]
    (φ : AssiamouaSpace models 1 A) : C(G, A) :=
  (∑' σ : ι, CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq).comp
    (Homeomorph.inv G : C(G, G))

@[simp]
theorem fourierSynthesisCont_apply [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A]
    (φ : AssiamouaSpace models 1 A) (x : G) :
    fourierSynthesisCont φ x =
      ∑' σ : ι, CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq x⁻¹ := by
  rw [fourierSynthesisCont, ContinuousMap.comp_apply]
  change (∑' σ : ι, CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq) x⁻¹ = _
  exact (ContinuousMap.evalCLM ℂ x⁻¹).map_tsum (summable_vecFourierSynthesis_singleton φ)

/-- Pointwise uniform bound `‖fourierSynthesisCont φ x‖ ≤ ‖φ‖` for `φ ∈ 𝒮_1(Ĝ, A)`. -/
theorem norm_fourierSynthesisCont_apply_le [IsTopologicalGroup G] [CompactSpace G]
    (φ : AssiamouaSpace models 1 A) (x : G) :
    ‖fourierSynthesisCont φ x‖ ≤ ‖φ‖ := by
  have hsum := summable_norm_vecFourierSynthesis_singleton φ
  have hmem := (CompactGroupHarmonic.memSchattenSeq_one_iff models φ.toSesq).mp φ.mem_schatten
  calc ‖fourierSynthesisCont φ x‖
      ≤ ‖∑' σ : ι, CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq‖ := by
        rw [fourierSynthesisCont,
          ContinuousMap.comp_apply]; exact ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ∑' σ : ι, ‖CompactGroupHarmonic.vecFourierSynthesis models {σ} φ.toSesq‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' σ : ι, ((models σ).dim : ℝ) * ∑ a : Fin (models σ).dim, ∑ b : Fin (models σ).dim,
          ‖φ.toSesq σ ((models σ).basis b) ((models σ).basis a)‖ :=
        hsum.tsum_le_tsum (fun σ ↦ by
          simpa using CompactGroupHarmonic.norm_vecFourierSynthesis_le models {σ} φ.toSesq) hmem
    _ = ‖φ‖ := by
        simpa using (CompactGroupHarmonic.schattenSeq_norm_eq one_ne_zero ENNReal.one_ne_top φ).symm

/-- Uniform norm bound `‖fourierSynthesisCont φ‖ ≤ ‖φ‖` in `C(G, A)`. -/
theorem norm_fourierSynthesisCont_le [IsTopologicalGroup G] [CompactSpace G]
    (φ : AssiamouaSpace models 1 A) :
    ‖fourierSynthesisCont φ‖ ≤ ‖φ‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr (norm_fourierSynthesisCont_apply_le φ)

theorem fourierSynthesisCont_add [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A]
    (φ ψ : AssiamouaSpace models 1 A) :
    fourierSynthesisCont (φ + ψ) = fourierSynthesisCont φ + fourierSynthesisCont ψ := by
  ext x
  simp only [fourierSynthesisCont_apply, ContinuousMap.add_apply]
  rw [← (summable_vecFourierSynthesis_eval φ x⁻¹).tsum_add
    (summable_vecFourierSynthesis_eval ψ x⁻¹)]
  refine tsum_congr fun σ ↦ ?_
  simp only [CompactGroupHarmonic.vecFourierSynthesis_apply, Finset.sum_singleton,
    CompactGroupHarmonic.SchattenSeq.add_toSesq, Pi.add_apply, LinearMap.add_apply,
    smul_add, Finset.sum_add_distrib]

theorem fourierSynthesisCont_smul [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A]
    (c : ℂ) (φ : AssiamouaSpace models 1 A) :
    fourierSynthesisCont (c • φ) = c • fourierSynthesisCont φ := by
  ext x
  simp only [fourierSynthesisCont_apply, ContinuousMap.smul_apply]
  rw [← (summable_vecFourierSynthesis_eval φ x⁻¹).tsum_const_smul c]
  refine tsum_congr fun σ ↦ ?_
  simp only [CompactGroupHarmonic.vecFourierSynthesis_apply, Finset.sum_singleton,
    CompactGroupHarmonic.SchattenSeq.smul_toSesq, Pi.smul_apply, LinearMap.smul_apply]
  simp_rw [smul_comm _ c, ← Finset.smul_sum]; rw [smul_comm _ c]

/-- Taking the `(j, i)`-th Fourier coefficient of the `L¹`-class of `fourierSynthesisCont φ`
recovers `φ.toSesq σ ((models σ).basis i) ((models σ).basis j)` when `models` is a skeleton of
the unitary dual. -/
theorem fourierCoeffBasis_toLp_fourierSynthesisCont [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompleteSpace A]
    (hskel : TauCeti.IsIrrepSkeleton models)
    (φ : AssiamouaSpace models 1 A) (σ : ι) (j i : Fin (models σ).dim) :
    fourierCoeffBasis (continuousMapToLp 1 (fourierSynthesisCont φ)) (models σ) j i =
      φ.toSesq σ ((models σ).basis i) ((models σ).basis j) := by
  classical
  let g : C(G, A) := ∑' τ : ι, CompactGroupHarmonic.vecFourierSynthesis models {τ} φ.toSesq
  have hae : (fun x ↦ continuousMapToLp 1 (fourierSynthesisCont φ) x⁻¹) =ᵐ[TauCeti.haarProb G]
      (g : G → A) :=
    ((Measure.measurePreserving_inv (TauCeti.haarProb G)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_continuousMapToLp 1 (fourierSynthesisCont φ))).mono fun x hx ↦ by
        simpa [fourierSynthesisCont, g] using hx
  rw [fourierCoeffBasis_eq_fourierSesqFun,
    CompactGroupHarmonic.fourierSesqFun_congr_ae (models σ) hae ((models σ).basis i)
      ((models σ).basis j)]
  let L : C(G, A) →L[ℂ] A := LinearMap.mkContinuous
    { toFun := fun f ↦
        CompactGroupHarmonic.fourierSesqFun (models σ) f ((models σ).basis i) ((models σ).basis j)
      map_add' := fun f₁ f₂ ↦ CompactGroupHarmonic.fourierSesqFun_add (models σ)
        (TauCeti.integrable_continuousMap G f₁) (TauCeti.integrable_continuousMap G f₂) _ _
      map_smul' := fun c f ↦ CompactGroupHarmonic.fourierSesqFun_smul (models σ) c f _ _ }
    (‖(models σ).basis i‖ * ‖(models σ).basis j‖) fun f ↦
      (CompactGroupHarmonic.norm_fourierSesqFun_le (models σ)
        (TauCeti.integrable_continuousMap G f) _ _).trans
        (mul_le_mul_of_nonneg_left (by
          simpa using integral_mono (TauCeti.integrable_continuousMap G f).norm
            (integrable_const ‖f‖) fun x ↦ f.norm_coe_le_norm x)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have htend_g : Tendsto (fun S : Finset ι ↦
      CompactGroupHarmonic.vecFourierSynthesis models S φ.toSesq) atTop (𝓝 g) := by
    have hsum_eq : (fun S : Finset ι ↦
        ∑ τ ∈ S, CompactGroupHarmonic.vecFourierSynthesis models {τ} φ.toSesq) =
        fun S : Finset ι ↦ CompactGroupHarmonic.vecFourierSynthesis models S φ.toSesq := by
      ext S x; simp [CompactGroupHarmonic.vecFourierSynthesis_apply]
    simpa [HasSum, hsum_eq, g] using (summable_vecFourierSynthesis_singleton φ).hasSum
  have hevent : ∀ᶠ S : Finset ι in atTop,
      L (CompactGroupHarmonic.vecFourierSynthesis models S φ.toSesq) =
        φ.toSesq σ ((models σ).basis i) ((models σ).basis j) := by
    refine Filter.eventually_atTop.2 ⟨{σ}, fun S hS ↦ ?_⟩
    change CompactGroupHarmonic.fourierSesqFun (models σ)
      (CompactGroupHarmonic.vecFourierSynthesis models S φ.toSesq)
      ((models σ).basis i) ((models σ).basis j) = _
    rw [CompactGroupHarmonic.fourierSesqFun_vecFourierSynthesis hskel S φ.toSesq σ,
      ite_eq_left (hS (Finset.mem_singleton_self σ))]
  exact tendsto_nhds_unique ((L.continuous.tendsto g).comp htend_g)
    (tendsto_const_nhds.congr' (hevent.mono fun _ hx ↦ hx.symm))

/-- **Injectivity of the vector-valued Fourier transform on `L¹(G, A)`**: if all basis Fourier
coefficients of `f ∈ L¹(G, A)` with respect to a skeleton of unitary irreducible representations
vanish, then `f = 0`. -/
theorem eq_zero_of_fourierCoeffBasis_eq_zero [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompleteSpace A]
    (hskel : TauCeti.IsIrrepSkeleton models)
    {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : ∀ σ j i, fourierCoeffBasis f (models σ) j i = 0) :
    f = 0 := by
  have hg_zero : (fun x ↦ f x⁻¹) =ᵐ[TauCeti.haarProb G] 0 := by
    refine CompactGroupHarmonic.ae_eq_zero_of_fourierSesqFun_eq_zero hskel
      (integrable_inv_coeFn f) fun σ ξ η ↦ ?_
    rw [← CompactGroupHarmonic.fourierSesq_apply (models σ) (integrable_inv_coeFn f) ξ η,
      CompactGroupHarmonic.sesq_basis_reconstruct (models σ).basis
        (CompactGroupHarmonic.fourierSesq (models σ) (integrable_inv_coeFn f)) ξ η]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    rw [CompactGroupHarmonic.fourierSesq_apply, ← fourierCoeffBasis_eq_fourierSesqFun,
      hf σ a b, smul_zero]
  have hf_ae : (f : G → A) =ᵐ[TauCeti.haarProb G] 0 := by
    have hcomp :=
      (Measure.measurePreserving_inv
        (TauCeti.haarProb G)).quasiMeasurePreserving.ae_eq_comp hg_zero
    filter_upwards [hcomp] with x hx
    simpa using hx
  exact Lp.ext (hf_ae.trans (Lp.coeFn_zero A 1 (TauCeti.haarProb G)).symm)

/-- **Peter--Weyl inversion in `L¹(G, A)`**: if `f ∈ L¹(G, A)` has Fourier coefficients
represented by `φ ∈ 𝒮_1(Ĝ, A)`, then its Fourier synthesis recovers `f` in `L¹(G, A)`. -/
theorem toLp_fourierSynthesisCont_eq [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompleteSpace A]
    (hskel : TauCeti.IsIrrepSkeleton models)
    {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)} (φ : AssiamouaSpace models 1 A)
    (hφ : ∀ σ j i, φ.toSesq σ ((models σ).basis i) ((models σ).basis j) =
      fourierCoeffBasis f (models σ) j i) :
    continuousMapToLp 1 (fourierSynthesisCont φ) = f := by
  refine sub_eq_zero.mp (eq_zero_of_fourierCoeffBasis_eq_zero hskel fun σ j i ↦ ?_)
  rw [fourierCoeffBasis_sub, fourierCoeffBasis_toLp_fourierSynthesisCont hskel φ σ j i,
    hφ σ j i, sub_self]

end Inversion

end Papers.arxiv_2512_12382

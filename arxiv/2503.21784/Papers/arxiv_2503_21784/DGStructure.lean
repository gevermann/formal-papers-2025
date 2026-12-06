module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Oleg Muravev,
   "Description of the structure of DG--algebras via characters on a groupoid",
   arXiv:2503.21784, https://arxiv.org/abs/2503.21784, DOI: https://doi.org/10.46298/cm.15775.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Equiv
public import Papers.arxiv_2503_21784.Characters

/-!
# DG-Algebra Structures on Graded Group Algebras via Groupoid Characters

Formalizes Section 4 up to Corollary 4.5 of Arutyunov and Muravev,
*"Description of the structure of DG--algebras via characters on a groupoid"*
(`arXiv:2503.21784v6`, `cimart.tex`), under standard Lean axioms:

- **Degree subgroupoids `Γ_{A_i}` and Theorem 4.2**: cochain DG-algebras via
  `TauCeti.IsDGAlgebra (gradeByDeg K deg) d`, chain DG-algebras via `IsChainDGAlgebra`, full
  subgroupoids `GammaDegSubgroupoid deg i`, and Theorem 4.2 characterizing when
  `derivationOfCharacter χ` defines a DG-algebra via zero convolution and support in `Γ_{A_1}`.
- **DG-algebra equivalences (`TauCeti.DGAlgEquiv`), Theorem 4.4, and Corollary 4.5**: matrices
  `charMatrix` and `linMatrix`, the intertwining identity `X₂ C = C X₁`, the sharp graded
  automorphism theorem, genuine counterexamples for omitted gradedness and `C X₂ = X₁ C`, and the
  `Aut(G)` specialization.

## Main declarations

- **Chain DG-algebras and degree subgroupoids**: `Papers.«arxiv-2503.21784».IsChainDGAlgebra`,
  `Papers.«arxiv-2503.21784».degVal_signedSource_eq_sub`,
  `Papers.«arxiv-2503.21784».degVal_signedTarget_eq_sub`,
  `Papers.«arxiv-2503.21784».GammaDegSubgroupoid`,
  `Papers.«arxiv-2503.21784».gammaDegIncl`, `Papers.«arxiv-2503.21784».degVal_sub_eq_of_hom`.
- **Theorem 4.2**: `Papers.«arxiv-2503.21784».IsZeroCharConvolution`,
  `Papers.«arxiv-2503.21784».IsSupportedOnDegSubgroupoid`,
  `Papers.«arxiv-2503.21784».isSupportedOnDegSubgroupoid_iff_evalPair_pos`,
  `Papers.«arxiv-2503.21784».sq_zero_derivationOfCharacter_iff`,
  `Papers.«arxiv-2503.21784».map_gradeByDeg_succ_iff`,
  `Papers.«arxiv-2503.21784».isDGAlgebra_derivationOfCharacter_iff`,
  `Papers.«arxiv-2503.21784».isDGAlgebra_iff_charOfDerivation`,
  `Papers.«arxiv-2503.21784».isChainDGAlgebra_derivationOfCharacter_iff`.
- **Theorem 4.4, counterexamples, and Corollary 4.5**: `Papers.«arxiv-2503.21784».charMatrix`,
  `Papers.«arxiv-2503.21784».linMatrix`,
  `Papers.«arxiv-2503.21784».intertwines_iff_charMatrix_conj`,
  `Papers.«arxiv-2503.21784».dgAlgEquivOfGradedAutAndEquality`,
  `Papers.«arxiv-2503.21784».nonempty_dgAlgEquiv_iff`,
  `Papers.«arxiv-2503.21784».dgAlgEquivEquivGradedAut`,
  `Papers.«arxiv-2503.21784».ungraded_aut_not_dgAlgEquiv_witness`,
  `Papers.«arxiv-2503.21784».ungraded_aut_conj_not_isDGAlgebra_witness`,
  `Papers.«arxiv-2503.21784».dgAlgEquiv_reversed_matrix_order_false_witness`,
  `Papers.«arxiv-2503.21784».mapGammaObj`, `Papers.«arxiv-2503.21784».mapGammaHom`,
  `Papers.«arxiv-2503.21784».mapGammaFunctor`, `Papers.«arxiv-2503.21784».pullbackAltCharacter`,
  `Papers.«arxiv-2503.21784».domCongr_lifts_to_dgAlgEquiv_iff`,
  `Papers.«arxiv-2503.21784».domCongr_lifts_to_dgAlgEquiv_iff_evalPair`.

## Source correspondence

- Definition 4.1: `TauCeti.IsDGAlgebra`, `IsChainDGAlgebra`, `isChainDGAlgebra_iff`.
- Theorem 4.2: `GammaDegSubgroupoid`,
  `IsZeroCharConvolution`, `IsSupportedOnDegSubgroupoid`, `sq_zero_derivationOfCharacter_iff`,
  `map_gradeByDeg_succ_iff`, `isDGAlgebra_derivationOfCharacter_iff`,
  `isDGAlgebra_iff_charOfDerivation`, `isChainDGAlgebra_derivationOfCharacter_iff`.
- Definition 4.3 and Theorem 4.4: `TauCeti.DGAlgEquiv`,
  `charMatrix`, `linMatrix`, `intertwines_iff_charMatrix_conj`,
  `dgAlgEquivOfGradedAutAndEquality`, `nonempty_dgAlgEquiv_iff`, `dgAlgEquivEquivGradedAut`.
- Corollary 4.5: `mapGammaObj`, `mapGammaHom`, `mapGammaFunctor`, `pullbackAltCharacter`,
  `domCongr_lifts_to_dgAlgEquiv_iff`, `domCongr_lifts_to_dgAlgEquiv_iff_evalPair`.

## Formalization notes

- **Omitted gradedness in Theorem 4.4(2)**: Definition 4.3(1) requires `f(A^i) ⊆ A^i`, whereas
  Theorem 4.4(2) only states `f ∈ Aut(ℂ[G])`. On `G = Multiplicative ℤ`, `f(g) = g⁻¹` satisfies
  Eq. (9) for `d = 0` yet fails `gradeByDeg`
  (`ungraded_aut_not_dgAlgEquiv_witness`), and conjugating the odd-parity DG-differential on
  `Multiplicative ℤ` by `f` satisfies Eq. (9) while failing `TauCeti.IsDGAlgebra`
  (`ungraded_aut_conj_not_isDGAlgebra_witness`).
- **Transposed matrix order `C X₂ = X₁ C` vs `X₂ C = C X₁` in Theorem 4.4(1)**: With `X(x, h) =
  χ(x, h)` and `f(g) = ∑_h c_h^g h` (`C_{h,g} = c_h^g`), Eq. (9) (`∑_h c_h^g
  χ₂(x, h) = ∑_h χ₁(h, g) c_x^h`) is `X₂ C = C X₁`, not `C X₂ = X₁ C`
  (`dgAlgEquiv_reversed_matrix_order_false_witness`).
-/

public section

open DirectSum CategoryTheory MonoidAlgebra

namespace Papers.arxiv_2503_21784

private lemma monoidAlgebra_expand {K G : Type*} [Semiring K] (x : MonoidAlgebra K G) :
    x = ∑ g ∈ x.coeff.support, x.coeff g • single g (1 : K) := by
  simp_rw [smul_single, smul_eq_mul, mul_one]
  exact (coeff_injective <| by rw [coeff_sum]; exact Finsupp.sum_single x.coeff).symm

private lemma linearMap_coeff_apply {K G : Type*} [CommSemiring K]
    (L : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) (y : MonoidAlgebra K G) (x : G) :
    (L y).coeff x = ∑ h ∈ y.coeff.support, y.coeff h * (L (single h 1)).coeff x := by
  conv_lhs => rw [monoidAlgebra_expand y]
  rw [map_sum, coeff_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [LinearMap.map_smul, coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-! ### 1. Definition 3.1, Degree Subgroupoids `Γ_{A_i}`, and Theorem 3.1 -/

section DegreeSubgroupoidAndTheorem31
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

variable (K) in
/-- Chain-complex differential graded algebra structure (degree `-1` case in `gradeByDeg`). -/
def IsChainDGAlgebra (deg : G →* Multiplicative ℤ)
    (d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) : Prop :=
  TauCeti.IsGradedDerivation (gradeByDeg K deg) (-1) d ∧ ∀ a : MonoidAlgebra K G, d (d a) = 0

@[simp, grind =] theorem isChainDGAlgebra_iff (deg : G →* Multiplicative ℤ)
    (d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) :
    IsChainDGAlgebra K deg d ↔
      TauCeti.IsGradedDerivation (gradeByDeg K deg) (-1) d ∧
        ∀ a : MonoidAlgebra K G, d (d a) = 0 := by rfl

/-- Degree-`-1` derivations `TauCeti.IsGradedDerivation (gradeByDeg K deg) (-1) d` coincide with
`IsPaperGradedDerivation` operators lowering homogeneous degrees by `1`. -/
theorem isGradedDerivation_neg_one_iff_isPaperGradedDerivation {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} :
    TauCeti.IsGradedDerivation (gradeByDeg K deg) (-1) d ↔
      IsPaperGradedDerivation K deg d ∧ ∀ ⦃i : ℤ⦄ ⦃u : MonoidAlgebra K G⦄,
        u ∈ gradeByDeg K deg i → d u ∈ gradeByDeg K deg (i + -1) := by
  rw [TauCeti.isGradedDerivation_iff, isPaperGradedDerivation_iff_homogeneous_left, and_comm]
  refine and_congr_left' <| forall₂_congr fun i _ ↦
    imp_congr_right fun _ ↦ forall_congr' fun _ ↦ by rw [neg_one_mul, Int.negOnePow_neg]

/-- The group degree of `signedSource deg u v` equals `degVal deg u.2 - degVal deg v.2`. -/
theorem degVal_signedSource_eq_sub (deg : G →* Multiplicative ℤ)
    (u v : SignedGroup G) :
    degVal deg (signedSource deg u v).2 = degVal deg u.2 - degVal deg v.2 := by
  rw [signedSource_snd, one_mul, degVal_mul, degVal_inv, sub_eq_add_neg, add_comm]

/-- The group degree of `signedTarget u v` equals `degVal deg u.2 - degVal deg v.2`. -/
theorem degVal_signedTarget_eq_sub (deg : G →* Multiplicative ℤ)
    (u v : SignedGroup G) :
    degVal deg (signedTarget u v).2 = degVal deg u.2 - degVal deg v.2 := by
  rw [signedTarget_snd, degVal_mul, degVal_inv, sub_eq_add_neg]

/-- Every morphism in `Γ` preserves the `ℤ`-grading of objects. -/
theorem degVal_source_eq_degVal_target {deg : G →* Multiplicative ℤ} {a b : GammaObj deg}
    (f : a ⟶ b) : degVal deg a.toSigned.2 = degVal deg b.toSigned.2 := by
  rw [← GammaHom.source_eq f, ← GammaHom.target_eq f, degVal_signedSource_eq_sub,
    degVal_signedTarget_eq_sub]

/-- Full subgroupoid `Γ_{A_i}` of `Γ` on objects `a ∈ ±G` of homogeneous degree `i`. -/
@[ext] structure GammaDegSubgroupoid (deg : G →* Multiplicative ℤ) (i : ℤ) where
  /-- Underlying object in `GammaObj deg`. -/
  obj : GammaObj deg
  /-- Proof that `obj.toSigned.2` has degree `i`. -/
  deg_eq : degVal deg obj.toSigned.2 = i

/-- Full subgroupoid `Groupoid` instance on `GammaDegSubgroupoid deg i`. -/
instance instGroupoidGammaDegSubgroupoid (deg : G →* Multiplicative ℤ) (i : ℤ) :
    Groupoid (GammaDegSubgroupoid deg i) where
  Hom x y := x.obj ⟶ y.obj; id x := 𝟙 x.obj; comp f g := f ≫ g
  id_comp := Category.id_comp; comp_id := Category.comp_id; assoc := Category.assoc
  inv f := Groupoid.inv f; inv_comp := Groupoid.inv_comp; comp_inv := Groupoid.comp_inv

/-- Full and faithful inclusion functor `Γ_{A_i} ⥤ Γ`. -/
def gammaDegIncl (deg : G →* Multiplicative ℤ) (i : ℤ) :
    GammaDegSubgroupoid deg i ⥤ GammaObj deg where obj x := x.obj; map f := f

/-- `gammaDegIncl deg i` is faithful. -/
instance instFaithfulGammaDegIncl (deg : G →* Multiplicative ℤ) (i : ℤ) :
    (gammaDegIncl deg i).Faithful where

/-- `gammaDegIncl deg i` is full. -/
instance instFullGammaDegIncl (deg : G →* Multiplicative ℤ) (i : ℤ) :
    (gammaDegIncl deg i).Full where map_surjective f := ⟨f, rfl⟩

/-- Every morphism `f : x ⟶ y` in `GammaDegSubgroupoid deg i` has degree difference `i`. -/
theorem degVal_sub_eq_of_hom {deg : G →* Multiplicative ℤ} {i : ℤ}
    {x y : GammaDegSubgroupoid deg i} (f : x ⟶ y) :
    degVal deg (GammaHom.val f).1.2 - degVal deg (GammaHom.val f).2.2 = i := by
  rw [← degVal_signedTarget_eq_sub deg, GammaHom.target_eq f, y.deg_eq]

/-- Vanishing of the character self-convolution `∑ᶠ h : G, χ(h, g) χ(x, h) = 0`. -/
def IsZeroCharConvolution {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) : Prop :=
  ∀ g x : G, ∑ᶠ h : G, χ.evalPair (pos h) (pos g) * χ.evalPair (pos x) (pos h) = 0

@[simp, grind =] theorem isZeroCharConvolution_iff {deg : G →* Multiplicative ℤ}
    {χ : LocallyFiniteAltCharacter K deg} :
    IsZeroCharConvolution χ ↔
      ∀ g x : G, ∑ᶠ h : G, χ.evalPair (pos h) (pos g) * χ.evalPair (pos x) (pos h) = 0 := by rfl

/-- Support condition on `Γ_{A_{i₀}}`: `χ` vanishes on `Hom(Γ_{A_i})` for every `i ≠ i₀`. -/
def IsSupportedOnDegSubgroupoid {deg : G →* Multiplicative ℤ} (i₀ : ℤ)
    (χ : LocallyFiniteAltCharacter K deg) : Prop :=
  ∀ i : ℤ, i ≠ i₀ → ∀ (a b : GammaDegSubgroupoid deg i) (f : a ⟶ b),
    χ.toGammaCharacter.toFun f = 0

@[simp, grind =] theorem isSupportedOnDegSubgroupoid_iff {deg : G →* Multiplicative ℤ} {i₀ : ℤ}
    {χ : LocallyFiniteAltCharacter K deg} :
    IsSupportedOnDegSubgroupoid i₀ χ ↔
      ∀ i : ℤ, i ≠ i₀ → ∀ (a b : GammaDegSubgroupoid deg i) (f : a ⟶ b),
        χ.toGammaCharacter.toFun f = 0 := by rfl

/-- Vanishing of `χ` outside `Γ_{A_{i₀}}` is equivalent to `χ(pos h, pos g) = 0` whenever
`degVal deg h ≠ degVal deg g + i₀`. -/
theorem isSupportedOnDegSubgroupoid_iff_evalPair_pos {deg : G →* Multiplicative ℤ} {i₀ : ℤ}
    {χ : LocallyFiniteAltCharacter K deg} :
    IsSupportedOnDegSubgroupoid i₀ χ ↔
      ∀ h g : G, degVal deg h ≠ degVal deg g + i₀ → χ.evalPair (pos h) (pos g) = 0 := by
  rw [isSupportedOnDegSubgroupoid_iff]
  refine ⟨fun H h g hne ↦ ?_, fun H i _ _ _ f ↦ ?_⟩
  · rw [LocallyFiniteAltCharacter.evalPair_def, GammaCharacter.evalPair_def]
    exact H (degVal deg h - degVal deg g) (fun heq ↦ hne (by omega))
      ⟨⟨signedSource deg (pos h) (pos g)⟩, degVal_signedSource_eq_sub deg (pos h) (pos g)⟩
      ⟨⟨signedTarget (pos h) (pos g)⟩, degVal_signedTarget_eq_sub deg (pos h) (pos g)⟩
      (gammaHomOfPair deg (pos h) (pos g))
  · rw [χ.toGammaCharacter.toFun_eq_evalPair f, ← LocallyFiniteAltCharacter.evalPair_def,
      χ.evalPair_eq_smul_pos]
    have hdeg := degVal_sub_eq_of_hom f
    rw [H _ _ (by omega), smul_zero]

/-- Expansion of `((derivationOfCharacter χ)^2 (single g 1)).coeff x` as character convolution. -/
theorem coeff_sq_derivationOfCharacter_single {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) (g x : G) :
    ((derivationOfCharacter χ).1 ((derivationOfCharacter χ).1 (single g 1))).coeff x =
      ∑ᶠ h : G, χ.evalPair (pos h) (pos g) * χ.evalPair (pos x) (pos h) := by
  classical
  let d := (derivationOfCharacter χ).1
  rw [linearMap_coeff_apply d (d (single g 1)) x]
  simp only [d, coeff_derivationOfCharacter_single]
  refine (finsum_eq_sum_of_support_subset _ fun h hh ↦ ?_).symm
  rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_derivationOfCharacter_single]
  exact fun h0 ↦ hh (by change χ.evalPair (pos h) (pos g) * _ = 0; rw [h0, zero_mul])

/-- `derivationOfCharacter χ` squares to zero iff `IsZeroCharConvolution χ`. -/
theorem sq_zero_derivationOfCharacter_iff {deg : G →* Multiplicative ℤ}
    {χ : LocallyFiniteAltCharacter K deg} :
    (∀ a : MonoidAlgebra K G,
      (derivationOfCharacter χ).1 ((derivationOfCharacter χ).1 a) = 0) ↔
      IsZeroCharConvolution χ := by
  rw [isZeroCharConvolution_iff]
  refine ⟨fun hsq g x ↦ ?_, fun hconv a ↦ ?_⟩
  · rw [← coeff_sq_derivationOfCharacter_single χ g x, hsq (single g 1), coeff_zero,
      Finsupp.zero_apply]
  · have hbasis : ((derivationOfCharacter χ).1 ∘ₗ (derivationOfCharacter χ).1) = 0 :=
      (MonoidAlgebra.basis G K).ext fun g ↦ by
        ext x
        rw [MonoidAlgebra.basis_apply, LinearMap.comp_apply, LinearMap.zero_apply, coeff_zero,
          Finsupp.zero_apply, coeff_sq_derivationOfCharacter_single, hconv g x]
    exact LinearMap.congr_fun hbasis a

/-- `derivationOfCharacter χ` shifts degrees by `k` iff `IsSupportedOnDegSubgroupoid k χ`. -/
theorem map_gradeByDeg_shift_iff {deg : G →* Multiplicative ℤ} (k : ℤ)
    {χ : LocallyFiniteAltCharacter K deg} :
    (∀ ⦃i : ℤ⦄ ⦃u : MonoidAlgebra K G⦄,
      u ∈ gradeByDeg K deg i → (derivationOfCharacter χ).1 u ∈ gradeByDeg K deg (i + k)) ↔
      IsSupportedOnDegSubgroupoid k χ := by
  rw [isSupportedOnDegSubgroupoid_iff_evalPair_pos]
  refine ⟨fun hshift h g hne ↦ ?_, fun hsupp i u hu ↦ ?_⟩
  · have hmem := (mem_gradeByDeg_iff deg (degVal deg g + k) _).mp
      (hshift (single_mem_gradeByDeg deg g (1 : K))) h
    by_contra hnz
    exact hne (hmem (Finsupp.mem_support_iff.mpr (by rwa [coeff_derivationOfCharacter_single])))
  · classical
    rw [monoidAlgebra_expand u, map_sum]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    rw [LinearMap.map_smul]
    refine Submodule.smul_mem _ _ ((mem_gradeByDeg_iff deg (i + k) _).mpr fun h hh ↦ ?_)
    have hgi : degVal deg g = i := (mem_gradeByDeg_iff deg i u).mp hu g hg
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hh)
      (by rw [coeff_derivationOfCharacter_single, hsupp h g (hgi ▸ hne)])

/-- Specialization to degree `+1`: `d_χ(A^i) ⊆ A^{i+1}` iff `IsSupportedOnDegSubgroupoid 1 χ`. -/
theorem map_gradeByDeg_succ_iff {deg : G →* Multiplicative ℤ}
    {χ : LocallyFiniteAltCharacter K deg} :
    (∀ ⦃i : ℤ⦄ ⦃u : MonoidAlgebra K G⦄,
      u ∈ gradeByDeg K deg i → (derivationOfCharacter χ).1 u ∈ gradeByDeg K deg (i + 1)) ↔
      IsSupportedOnDegSubgroupoid 1 χ :=
  map_gradeByDeg_shift_iff 1

/-- **Coalgebra/cochain DG-algebra criterion**: `derivationOfCharacter χ` defines a
`TauCeti.IsDGAlgebra` iff `χ` has trivial self-convolution and vanishes outside `Γ_{A_1}`. -/
theorem isDGAlgebra_derivationOfCharacter_iff {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) :
    TauCeti.IsDGAlgebra (gradeByDeg K deg) (derivationOfCharacter χ).1 ↔
      IsZeroCharConvolution χ ∧ IsSupportedOnDegSubgroupoid 1 χ := by
  rw [TauCeti.isDGAlgebra_iff_isGradedDerivation_and_sq_zero,
    isGradedDerivation_one_iff_isPaperGradedDerivation, map_gradeByDeg_succ_iff,
    sq_zero_derivationOfCharacter_iff]
  exact ⟨fun ⟨⟨_, hsupp⟩, hconv⟩ ↦ ⟨hconv, hsupp⟩,
    fun ⟨hconv, hsupp⟩ ↦ ⟨⟨(derivationOfCharacter χ).2, hsupp⟩, hconv⟩⟩

/-- Symmetric DG-algebra criterion for any paper graded derivation via `charOfDerivation`. -/
theorem isDGAlgebra_iff_charOfDerivation {deg : G →* Multiplicative ℤ}
    (d : paperGradedDerivationSubmodule K deg) :
    TauCeti.IsDGAlgebra (gradeByDeg K deg) d.1 ↔
      IsZeroCharConvolution (charOfDerivation d) ∧
        IsSupportedOnDegSubgroupoid 1 (charOfDerivation d) := by
  have hd : (derivationOfCharacter (charOfDerivation d)).1 = d.1 := by
    simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply] using
      congrArg Subtype.val ((derivationEquivCharacter K deg).symm_apply_apply d)
  rw [← hd, isDGAlgebra_derivationOfCharacter_iff]

/-- **Chain DG-algebra criterion (degree `-1`)**: `derivationOfCharacter χ` defines an
`IsChainDGAlgebra` iff `χ` has trivial self-convolution and vanishes outside `Γ_{A_{-1}}`. -/
theorem isChainDGAlgebra_derivationOfCharacter_iff {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) :
    IsChainDGAlgebra K deg (derivationOfCharacter χ).1 ↔
      IsZeroCharConvolution χ ∧ IsSupportedOnDegSubgroupoid (-1) χ := by
  rw [isChainDGAlgebra_iff, isGradedDerivation_neg_one_iff_isPaperGradedDerivation,
    map_gradeByDeg_shift_iff (-1), sq_zero_derivationOfCharacter_iff]
  exact ⟨fun ⟨⟨_, hsupp⟩, hconv⟩ ↦ ⟨hconv, hsupp⟩,
    fun ⟨hconv, hsupp⟩ ↦ ⟨⟨(derivationOfCharacter χ).2, hsupp⟩, hconv⟩⟩

end DegreeSubgroupoidAndTheorem31

/-! ### 2. Definition 3.2, Character & Automorphism Matrices, and Theorem 3.2 -/

section Matrices
variable {K G : Type*} [CommRing K]

/-- Matrix `C_f : G → G → K` of `f : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G` in the group
basis, `C_f(h, g) = (f (single g 1)).coeff h`. -/
noncomputable def linMatrix (f : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) (h g : G) : K :=
  (f (single g 1)).coeff h

theorem linMatrix_def (f : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) :
    linMatrix f = fun h g ↦ (f (single g 1)).coeff h := by rfl

@[simp, grind =] theorem linMatrix_apply (f : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G)
    (h g : G) : linMatrix f h g = (f (single g 1)).coeff h := by rfl

end Matrices

section Theorem32
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- Character matrix `X_χ : G → G → K` sending `(x, h)` to `χ(pos x, pos h)`. -/
def charMatrix {deg : G →* Multiplicative ℤ} (χ : LocallyFiniteAltCharacter K deg)
    (x h : G) : K :=
  χ.evalPair (pos x) (pos h)

theorem charMatrix_def {deg : G →* Multiplicative ℤ} (χ : LocallyFiniteAltCharacter K deg) :
    charMatrix χ = fun x h ↦ χ.evalPair (pos x) (pos h) := by rfl

@[simp, grind =] theorem charMatrix_apply {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) (x h : G) :
    charMatrix χ x h = χ.evalPair (pos x) (pos h) := by rfl

/-- Coordinate intertwining criterion: for any `K`-linear map `f` and characters `χ₁, χ₂`,
`f ∘ d_{χ₁} = d_{χ₂} ∘ f` holds iff `∑ᶠ h, c_h^g χ₂(x, h) = ∑ᶠ h, χ₁(h, g) c_x^h` (`X₂ C = C X₁`).
-/
theorem intertwines_iff_charMatrix_conj {deg : G →* Multiplicative ℤ}
    (f : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G)
    (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) :
    (∀ a : MonoidAlgebra K G,
      f ((derivationOfCharacter χ₁).1 a) = (derivationOfCharacter χ₂).1 (f a)) ↔
      ∀ g x : G, ∑ᶠ h : G, linMatrix f h g * charMatrix χ₂ x h =
        ∑ᶠ h : G, charMatrix χ₁ h g * linMatrix f x h := by
  classical
  have lhs_coeff (g x : G) :
      (f ((derivationOfCharacter χ₁).1 (single g 1))).coeff x =
        ∑ᶠ h : G, charMatrix χ₁ h g * linMatrix f x h := by
    rw [linearMap_coeff_apply f ((derivationOfCharacter χ₁).1 (single g 1)) x]
    simp only [coeff_derivationOfCharacter_single]
    refine (finsum_eq_sum_of_support_subset _ fun h hh ↦ ?_).symm
    rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_derivationOfCharacter_single]
    exact fun h0 ↦ hh (by change charMatrix χ₁ h g * _ = 0; rw [charMatrix_apply, h0, zero_mul])
  have rhs_coeff (g x : G) :
      ((derivationOfCharacter χ₂).1 (f (single g 1))).coeff x =
        ∑ᶠ h : G, linMatrix f h g * charMatrix χ₂ x h := by
    rw [linearMap_coeff_apply (derivationOfCharacter χ₂).1 (f (single g 1)) x]
    simp only [coeff_derivationOfCharacter_single]
    refine (finsum_eq_sum_of_support_subset _ fun h hh ↦ ?_).symm
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    exact fun h0 ↦ hh (by change linMatrix f h g * _ = 0; rw [linMatrix_apply, h0, zero_mul])
  refine ⟨fun hint g x ↦ by rw [← rhs_coeff g x, ← lhs_coeff g x, hint (single g 1)],
    fun heq a ↦ ?_⟩
  have hlin : f ∘ₗ (derivationOfCharacter χ₁).1 = (derivationOfCharacter χ₂).1 ∘ₗ f :=
    (MonoidAlgebra.basis G K).ext fun g ↦ by
      ext x
      rw [MonoidAlgebra.basis_apply, LinearMap.comp_apply, LinearMap.comp_apply, lhs_coeff,
        rhs_coeff, heq g x]
  exact LinearMap.congr_fun hlin a

/-- Canonical paper-derivation submodule element attached to `h : TauCeti.IsDGAlgebra`. -/
def dgPaperDerivation {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h : TauCeti.IsDGAlgebra (gradeByDeg K deg) d) : paperGradedDerivationSubmodule K deg :=
  ⟨d, (isGradedDerivation_one_iff_isPaperGradedDerivation.mp h.isGradedDerivation).1⟩

@[simp, grind =] theorem coe_dgPaperDerivation {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h : TauCeti.IsDGAlgebra (gradeByDeg K deg) d) :
    (dgPaperDerivation h).1 = d := by rfl

/-- Construct `TauCeti.DGAlgEquiv h₁ h₂` from a grade-preserving algebra automorphism `f`
satisfying the character-matrix identity `X₂ C = C X₁`. -/
noncomputable def dgAlgEquivOfGradedAutAndEquality {deg : G →* Multiplicative ℤ}
    {d₁ d₂ : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁)
    (h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂)
    (f : MonoidAlgebra K G ≃ₐ[K] MonoidAlgebra K G)
    (hgrad : ∀ ⦃i : ℤ⦄ ⦃a : MonoidAlgebra K G⦄, a ∈ gradeByDeg K deg i → f a ∈ gradeByDeg K deg i)
    (heq : ∀ g x : G,
      ∑ᶠ h : G, linMatrix f.toLinearMap h g *
          charMatrix (charOfDerivation (dgPaperDerivation h₂)) x h =
        ∑ᶠ h : G, charMatrix (charOfDerivation (dgPaperDerivation h₁)) h g *
          linMatrix f.toLinearMap x h) :
    TauCeti.DGAlgEquiv h₁ h₂ where
  toAlgEquiv := f
  map_mem' ha := hgrad ha
  map_d' a := by
    have hd₁ : (derivationOfCharacter (charOfDerivation (dgPaperDerivation h₁))).1 = d₁ := by
      simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply,
        coe_dgPaperDerivation] using congrArg Subtype.val
        ((derivationEquivCharacter K deg).symm_apply_apply (dgPaperDerivation h₁))
    have hd₂ : (derivationOfCharacter (charOfDerivation (dgPaperDerivation h₂))).1 = d₂ := by
      simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply,
        coe_dgPaperDerivation] using congrArg Subtype.val
        ((derivationEquivCharacter K deg).symm_apply_apply (dgPaperDerivation h₂))
    have hint := (intertwines_iff_charMatrix_conj f.toLinearMap
      (charOfDerivation (dgPaperDerivation h₁))
      (charOfDerivation (dgPaperDerivation h₂))).mpr heq a
    rw [hd₁, hd₂] at hint
    exact hint.symm

/-- **Bundled DG-equivalence classification**: `TauCeti.DGAlgEquiv h₁ h₂` corresponds bijectively
to grade-preserving `K`-algebra automorphisms satisfying `X₂ C = C X₁`. -/
noncomputable def dgAlgEquivEquivGradedAut {deg : G →* Multiplicative ℤ}
    {d₁ d₂ : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁)
    (h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂) :
    TauCeti.DGAlgEquiv h₁ h₂ ≃
      { f : MonoidAlgebra K G ≃ₐ[K] MonoidAlgebra K G //
        (∀ ⦃i : ℤ⦄ ⦃a : MonoidAlgebra K G⦄,
          a ∈ gradeByDeg K deg i → f a ∈ gradeByDeg K deg i) ∧
        ∀ g x : G,
          ∑ᶠ h : G, linMatrix f.toLinearMap h g *
              charMatrix (charOfDerivation (dgPaperDerivation h₂)) x h =
            ∑ᶠ h : G, charMatrix (charOfDerivation (dgPaperDerivation h₁)) h g *
              linMatrix f.toLinearMap x h } where
  toFun e := ⟨e.toAlgEquiv, ⟨fun {_ _} ha ↦ e.map_mem' ha, by
    have hd₁ : (derivationOfCharacter (charOfDerivation (dgPaperDerivation h₁))).1 = d₁ := by
      simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply,
        coe_dgPaperDerivation] using congrArg Subtype.val
        ((derivationEquivCharacter K deg).symm_apply_apply (dgPaperDerivation h₁))
    have hd₂ : (derivationOfCharacter (charOfDerivation (dgPaperDerivation h₂))).1 = d₂ := by
      simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply,
        coe_dgPaperDerivation] using congrArg Subtype.val
        ((derivationEquivCharacter K deg).symm_apply_apply (dgPaperDerivation h₂))
    refine (intertwines_iff_charMatrix_conj e.toAlgEquiv.toLinearMap
      (charOfDerivation (dgPaperDerivation h₁))
      (charOfDerivation (dgPaperDerivation h₂))).mp fun a ↦ ?_
    rw [hd₁, hd₂]; exact (e.map_d a).symm⟩⟩
  invFun f := dgAlgEquivOfGradedAutAndEquality h₁ h₂ f.1 f.2.1 f.2.2
  left_inv _ := TauCeti.DGAlgEquiv.toAlgEquiv_injective rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem dgAlgEquivEquivGradedAut_apply_coe {deg : G →* Multiplicative ℤ}
    {d₁ d₂ : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁)
    (h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂)
    (e : TauCeti.DGAlgEquiv h₁ h₂) :
    ((dgAlgEquivEquivGradedAut h₁ h₂ e).1 : MonoidAlgebra K G ≃ₐ[K] MonoidAlgebra K G) =
      e.toAlgEquiv := by rfl

/-- **DG-isomorphism criterion**: `Nonempty (TauCeti.DGAlgEquiv h₁ h₂)` holds iff there exists a
grade-preserving `K`-algebra automorphism satisfying `X₂ C = C X₁`. -/
theorem nonempty_dgAlgEquiv_iff {deg : G →* Multiplicative ℤ}
    {d₁ d₂ : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁)
    (h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂) :
    Nonempty (TauCeti.DGAlgEquiv h₁ h₂) ↔
      ∃ f : MonoidAlgebra K G ≃ₐ[K] MonoidAlgebra K G,
        (∀ ⦃i : ℤ⦄ ⦃a : MonoidAlgebra K G⦄,
          a ∈ gradeByDeg K deg i → f a ∈ gradeByDeg K deg i) ∧
        ∀ g x : G,
          ∑ᶠ h : G, linMatrix f.toLinearMap h g *
              charMatrix (charOfDerivation (dgPaperDerivation h₂)) x h =
            ∑ᶠ h : G, charMatrix (charOfDerivation (dgPaperDerivation h₁)) h g *
              linMatrix f.toLinearMap x h :=
  (Equiv.nonempty_congr (dgAlgEquivEquivGradedAut h₁ h₂)).trans nonempty_subtype

end Theorem32

/-! ### 3. Standing-Assumption Counterexamples for Theorem 3.2 -/

section CounterexamplesTheorem32
variable {K : Type*} [CommRing K]

private noncomputable def oddCentralDGDerivation {G : Type*} [Group G]
    (deg : G →* Multiplicative ℤ) (z : G) :
    MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G := by
  classical
  exact (MonoidAlgebra.basis G K).constr K fun g ↦
    if Odd (degVal deg g) then single (g * z) (1 : K) else 0

private lemma oddCentralDGDerivation_single {G : Type*} [Group G]
    (deg : G →* Multiplicative ℤ) (z g : G) [Decidable (Odd (degVal deg g))] :
    oddCentralDGDerivation (K := K) deg z (single g 1) =
      if Odd (degVal deg g) then single (g * z) (1 : K) else 0 := by
  rw [oddCentralDGDerivation, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  split_ifs <;> rfl

private lemma isPaperGradedDerivation_oddCentralDGDerivation {G : Type*} [Group G]
    (deg : G →* Multiplicative ℤ) {z : G} (hz_cent : ∀ g : G, g * z = z * g) :
    IsPaperGradedDerivation K deg (oddCentralDGDerivation deg z) := by
  classical
  refine isPaperGradedDerivation_iff_single.mpr fun g₂ g₁ ↦ ?_
  rw [oddCentralDGDerivation_single, oddCentralDGDerivation_single, oddCentralDGDerivation_single,
    degVal_mul]
  rcases Int.even_or_odd (degVal deg g₂) with h₂ | h₂ <;>
    rcases Int.even_or_odd (degVal deg g₁) with h₁ | h₁
  · simp [Int.not_odd_iff_even.mpr h₂, Int.not_odd_iff_even.mpr h₁,
      Int.not_odd_iff_even.mpr (h₂.add h₁)]
  · rw [Int.negOnePow_even _ h₂]
    simp [Int.not_odd_iff_even.mpr h₂, h₁, h₂.add_odd h₁, single_mul_single, mul_assoc]
  · simp only [h₂, Int.not_odd_iff_even.mpr h₁, h₂.add_even h₁, ↓reduceIte, mul_zero, smul_zero,
      add_zero, single_mul_single, one_mul]
    rw [mul_assoc g₂ z g₁, ← hz_cent g₁, ← mul_assoc]
  · rw [Int.negOnePow_odd _ h₂]
    simp only [h₂, h₁, Int.not_odd_iff_even.mpr (h₂.add_odd h₁), ↓reduceIte, single_mul_single,
      one_mul, Units.neg_smul, one_smul]
    rw [mul_assoc g₂ z g₁, ← hz_cent g₁, ← mul_assoc, add_neg_cancel]

private lemma isDGAlgebra_oddCentralDGDerivation {G : Type*} [Group G]
    (deg : G →* Multiplicative ℤ) {z : G} (hz_cent : ∀ g : G, g * z = z * g)
    (hz_deg : degVal deg z = 1) :
    TauCeti.IsDGAlgebra (gradeByDeg K deg) (oddCentralDGDerivation deg z) := by
  classical
  rw [TauCeti.isDGAlgebra_iff_isGradedDerivation_and_sq_zero,
    isGradedDerivation_one_iff_isPaperGradedDerivation]
  refine ⟨⟨isPaperGradedDerivation_oddCentralDGDerivation deg hz_cent,
    fun i u hu ↦ ?_⟩, fun a ↦ ?_⟩
  · rw [monoidAlgebra_expand u, map_sum]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    rw [LinearMap.map_smul, oddCentralDGDerivation_single]
    refine Submodule.smul_mem _ _ ?_
    split_ifs
    · exact single_mem_gradeByDeg_of_eq deg
        (by rw [degVal_mul, (mem_gradeByDeg_iff deg i u).mp hu g hg, hz_deg]) 1
    · exact zero_mem _
  · have hsq : oddCentralDGDerivation (K := K) deg z ∘ₗ oddCentralDGDerivation deg z = 0 :=
      (MonoidAlgebra.basis G K).ext fun g ↦ by
        rw [MonoidAlgebra.basis_apply, LinearMap.comp_apply, LinearMap.zero_apply,
          oddCentralDGDerivation_single]
        by_cases hg : Odd (degVal deg g)
        · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hg).elim), oddCentralDGDerivation_single]
          have hnodd : ¬Odd (degVal deg (g * z)) := by
            rw [degVal_mul, hz_deg]; exact Int.not_odd_iff_even.mpr (hg.add_odd odd_one)
          rw [ite_eq_right_iff.mpr (fun ho ↦ (hnodd ho).elim)]
        · rw [ite_eq_right_iff.mpr (fun ho ↦ (hg ho).elim), map_zero]
    exact LinearMap.congr_fun hsq a

variable (K) in
/-- **Ungraded automorphism counterexample (`d = 0`)**: on `Multiplicative ℤ` graded by
`MonoidHom.id`, `f(g) = g⁻¹` satisfies `X₂ C = C X₁` for `d₁ = d₂ = 0` yet fails to preserve
`gradeByDeg` and does not lift to `TauCeti.DGAlgEquiv`. -/
theorem ungraded_aut_not_dgAlgEquiv_witness [Nontrivial K] :
    let deg := MonoidHom.id (Multiplicative ℤ)
    let h₀ : TauCeti.IsDGAlgebra (gradeByDeg K deg) 0 := TauCeti.isDGAlgebra_zero _
    let f : MonoidAlgebra K (Multiplicative ℤ) ≃ₐ[K] MonoidAlgebra K (Multiplicative ℤ) :=
      MonoidAlgebra.domCongr K K (MulEquiv.inv (Multiplicative ℤ))
    (∀ g x : Multiplicative ℤ,
      ∑ᶠ h, linMatrix f.toLinearMap h g *
          charMatrix (charOfDerivation (dgPaperDerivation h₀)) x h =
        ∑ᶠ h, charMatrix (charOfDerivation (dgPaperDerivation h₀)) h g *
          linMatrix f.toLinearMap x h) ∧
    single (Multiplicative.ofAdd 1) (1 : K) ∈ gradeByDeg K deg 1 ∧
    f (single (Multiplicative.ofAdd 1) (1 : K)) ∉ gradeByDeg K deg 1 ∧
    ¬∃ e : TauCeti.DGAlgEquiv h₀ h₀, e.toAlgEquiv = f := by
  intro deg h₀ f
  have hnot_mem : f (single (Multiplicative.ofAdd 1) (1 : K)) ∉ gradeByDeg K deg 1 :=
    fun hmem ↦ by
      have hdeg := (mem_gradeByDeg_iff deg 1 _).mp hmem (Multiplicative.ofAdd (-1))
      have hsupp : Multiplicative.ofAdd (-1) ∈
          (f (single (Multiplicative.ofAdd 1) (1 : K))).coeff.support := by
        simp [f, MulEquiv.inv_apply, ← ofAdd_neg]
      exact (by decide : (-1 : ℤ) ≠ 1) (hdeg hsupp)
  refine ⟨fun g x ↦ ?_, single_mem_gradeByDeg_of_eq deg rfl 1, hnot_mem, fun ⟨e, hef⟩ ↦ ?_⟩
  · have h0 (h x : Multiplicative ℤ) :
        charMatrix (charOfDerivation (dgPaperDerivation h₀)) x h = 0 := by
      rw [charMatrix_apply, charOfDerivation_evalPair_pos, coe_dgPaperDerivation]; simp
    simp only [h0, mul_zero, zero_mul, finsum_zero]
  · have hmem := e.map_mem' (single_mem_gradeByDeg_of_eq deg (g := Multiplicative.ofAdd 1) rfl 1)
    rw [hef] at hmem; exact hnot_mem hmem

variable (K) in
/-- **Ungraded conjugation counterexample (`d₁ ≠ 0`)**: conjugating the odd-parity DG-differential
`d₁` on `Multiplicative ℤ` by `f(g) = g⁻¹` yields a paper graded derivation `d₂` satisfying
`X₂ C = C X₁` with `f` that fails `TauCeti.IsDGAlgebra`. -/
theorem ungraded_aut_conj_not_isDGAlgebra_witness [Nontrivial K] :
    let deg := MonoidHom.id (Multiplicative ℤ)
    let f : MonoidAlgebra K (Multiplicative ℤ) ≃ₐ[K] MonoidAlgebra K (Multiplicative ℤ) :=
      MonoidAlgebra.domCongr K K (MulEquiv.inv (Multiplicative ℤ))
    ∃ (d₁ d₂ : paperGradedDerivationSubmodule K deg),
      TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁.1 ∧
      (∀ g x : Multiplicative ℤ,
        ∑ᶠ h, linMatrix f.toLinearMap h g * charMatrix (charOfDerivation d₂) x h =
          ∑ᶠ h, charMatrix (charOfDerivation d₁) h g * linMatrix f.toLinearMap x h) ∧
      ¬TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂.1 := by
  classical
  intro deg f
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hd₁_dg : TauCeti.IsDGAlgebra (gradeByDeg K deg) (oddCentralDGDerivation deg z) :=
    isDGAlgebra_oddCentralDGDerivation deg (fun g ↦ mul_comm g z) rfl
  let d₁ : paperGradedDerivationSubmodule K deg := dgPaperDerivation hd₁_dg
  have hd₂_mem : IsPaperGradedDerivation K deg (f.toLinearMap ∘ₗ d₁.1 ∘ₗ f.symm.toLinearMap) := by
    refine isPaperGradedDerivation_iff_single.mpr fun g₂ g₁ ↦ ?_
    change f (d₁.1 (f.symm (single (g₂ * g₁) 1))) =
      f (d₁.1 (f.symm (single g₂ 1))) * single g₁ 1 +
        (degVal deg g₂).negOnePow • (single g₂ 1 * f (d₁.1 (f.symm (single g₁ 1))))
    have hs (g : Multiplicative ℤ) : f.symm (single g 1) = single g⁻¹ 1 := by
      change domCongr K K (MulEquiv.inv (Multiplicative ℤ)).symm (single g 1) = _
      rw [domCongr_single, MulEquiv.inv_symm, MulEquiv.inv_apply]
    have hf_inv (g : Multiplicative ℤ) : f (single g⁻¹ 1) = single g 1 := by
      change domCongr K K (MulEquiv.inv (Multiplicative ℤ)) (single g⁻¹ 1) = _
      rw [domCongr_single, MulEquiv.inv_apply, inv_inv]
    have hsmul (u : ℤˣ) (a : MonoidAlgebra K (Multiplicative ℤ)) : f (u • a) = u • f a := by
      rcases Int.units_eq_one_or u with hu | hu <;> simp [hu]
    rw [hs (g₂ * g₁), hs g₂, hs g₁, mul_inv,
      isPaperGradedDerivation_iff_single.mp d₁.2 g₂⁻¹ g₁⁻¹, map_add, map_mul, hsmul, map_mul,
      hf_inv g₁, hf_inv g₂, degVal_inv, Int.negOnePow_neg]
  let d₂ : paperGradedDerivationSubmodule K deg :=
    ⟨f.toLinearMap ∘ₗ d₁.1 ∘ₗ f.symm.toLinearMap, hd₂_mem⟩
  refine ⟨d₁, d₂, hd₁_dg, ?_, fun hd₂_dg ↦ ?_⟩
  · have hd₁_eq : (derivationOfCharacter (charOfDerivation d₁)).1 = d₁.1 := by
      simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply] using
        congrArg Subtype.val ((derivationEquivCharacter K deg).symm_apply_apply d₁)
    have hd₂_eq : (derivationOfCharacter (charOfDerivation d₂)).1 = d₂.1 := by
      simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply] using
        congrArg Subtype.val ((derivationEquivCharacter K deg).symm_apply_apply d₂)
    refine (intertwines_iff_charMatrix_conj f.toLinearMap
      (charOfDerivation d₁) (charOfDerivation d₂)).mp fun a ↦ ?_
    rw [hd₁_eq, hd₂_eq]; simp [d₂, LinearMap.comp_apply]
  · have hmem := hd₂_dg.map_mem (single_mem_gradeByDeg_of_eq deg (g := z) rfl 1)
    have hval : d₂.1 (single z (1 : K)) = single 1 (1 : K) := by
      change domCongr K K (MulEquiv.inv (Multiplicative ℤ))
        (oddCentralDGDerivation deg z
          (domCongr K K (MulEquiv.inv (Multiplicative ℤ)).symm (single z 1))) = single 1 1
      rw [domCongr_single, MulEquiv.inv_symm, MulEquiv.inv_apply, oddCentralDGDerivation_single]
      have hodd : Odd (degVal deg z⁻¹) := by rw [degVal_inv]; exact ⟨-1, by decide⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hodd).elim), inv_mul_cancel, domCongr_single,
        MulEquiv.inv_apply, inv_one]
    rw [hval] at hmem
    have hdeg := (mem_gradeByDeg_iff deg (1 + 1) _).mp hmem 1 (by simp)
    rw [degVal_one] at hdeg; exact (by decide : (0 : ℤ) ≠ 1 + 1) hdeg

variable (K) in
/-- **Transposed matrix-order counterexample (`C X₂ = X₁ C` vs `X₂ C = C X₁`)**: on
`Multiplicative ℤ × Multiplicative ℤ` graded by `MonoidHom.fst`, two DG-algebras `h₁, h₂` and
`e : TauCeti.DGAlgEquiv h₁ h₂` satisfy `X₂ C = C X₁`, whereas `(C X₂)_{x, g} = (X₁ C)_{x, g}`
fails at `g = (ofAdd 1, 1)` and `x = (ofAdd 2, ofAdd 3)`. -/
theorem dgAlgEquiv_reversed_matrix_order_false_witness [Nontrivial K] :
    let G0 := Multiplicative ℤ × Multiplicative ℤ
    let deg := MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)
    ∃ (d₁ d₂ : MonoidAlgebra K G0 →ₗ[K] MonoidAlgebra K G0)
      (h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁)
      (h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂)
      (e : TauCeti.DGAlgEquiv h₁ h₂),
      (∀ g x : G0,
        ∑ᶠ h : G0, linMatrix e.toAlgEquiv.toLinearMap h g *
            charMatrix (charOfDerivation (dgPaperDerivation h₂)) x h =
          ∑ᶠ h : G0, charMatrix (charOfDerivation (dgPaperDerivation h₁)) h g *
            linMatrix e.toAlgEquiv.toLinearMap x h) ∧
      ¬(∀ g x : G0,
        ∑ᶠ h : G0, linMatrix e.toAlgEquiv.toLinearMap x h *
            charMatrix (charOfDerivation (dgPaperDerivation h₂)) h g =
          ∑ᶠ h : G0, charMatrix (charOfDerivation (dgPaperDerivation h₁)) x h *
            linMatrix e.toAlgEquiv.toLinearMap h g) := by
  classical
  intro G0 deg
  let φ : G0 ≃* G0 :=
    { toFun := fun p ↦ (p.1, p.1 * p.2)
      invFun := fun p ↦ (p.1, p.1⁻¹ * p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      map_mul' := fun p q ↦ Prod.ext rfl (by
        change p.1 * q.1 * (p.2 * q.2) = p.1 * p.2 * (q.1 * q.2)
        simp [mul_assoc, mul_left_comm]) }
  let f : MonoidAlgebra K G0 ≃ₐ[K] MonoidAlgebra K G0 := MonoidAlgebra.domCongr K K φ
  have hgrad_aux (ψ : G0 ≃* G0) (hψ : ∀ p : G0, (ψ p).1 = p.1) {i : ℤ} {a : MonoidAlgebra K G0}
      (ha : a ∈ gradeByDeg K deg i) : domCongr K K ψ a ∈ gradeByDeg K deg i := by
    rw [mem_gradeByDeg_iff] at ha ⊢
    intro m hm
    rw [domCongr_support, Finset.mem_map] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    exact (congrArg Multiplicative.toAdd (hψ n)).trans (ha n hn)
  let z : G0 := (Multiplicative.ofAdd 1, 1)
  let d₁ : MonoidAlgebra K G0 →ₗ[K] MonoidAlgebra K G0 := oddCentralDGDerivation deg z
  have h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁ :=
    isDGAlgebra_oddCentralDGDerivation deg (fun g ↦ mul_comm g z) rfl
  let d₂ : MonoidAlgebra K G0 →ₗ[K] MonoidAlgebra K G0 :=
    f.toLinearMap ∘ₗ d₁ ∘ₗ f.symm.toLinearMap
  have h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂ :=
    { map_mem := fun ha ↦
        hgrad_aux φ (fun _ ↦ rfl) (h₁.map_mem (hgrad_aux φ.symm (fun _ ↦ rfl) ha))
      sq_zero := fun a ↦ by
        simp only [d₂, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
          AlgEquiv.symm_apply_apply, h₁.sq_zero, map_zero]
      leibniz := fun {p a} ha b ↦ by
        have ha' : f.symm a ∈ gradeByDeg K deg p := hgrad_aux φ.symm (fun _ ↦ rfl) ha
        simp only [d₂, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
          h₁.leibniz ha' (f.symm b), map_add, LinearMap.map_smul_of_tower,
          AlgEquiv.apply_symm_apply] }
  let e : TauCeti.DGAlgEquiv h₁ h₂ :=
    { toAlgEquiv := f
      map_mem' := fun ha ↦ hgrad_aux φ (fun _ ↦ rfl) ha
      map_d' := fun a ↦ by simp [d₂, LinearMap.comp_apply] }
  refine ⟨d₁, d₂, h₁, h₂, e, ((dgAlgEquivEquivGradedAut h₁ h₂) e).2.2, fun hrev ↦ ?_⟩
  let g₀ : G0 := (Multiplicative.ofAdd 1, 1)
  let x₀ : G0 := (Multiplicative.ofAdd 2, Multiplicative.ofAdd 3)
  let h₀ : G0 := (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)
  let h₁_pt : G0 := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have heval := hrev g₀ x₀
  have hlhs : (∑ᶠ h : G0, linMatrix e.toAlgEquiv.toLinearMap x₀ h *
      charMatrix (charOfDerivation (dgPaperDerivation h₂)) h g₀) = 1 := by
    rw [finsum_eq_single _ h₀]
    · have hc : linMatrix e.toAlgEquiv.toLinearMap x₀ h₀ = 1 := by
        rw [linMatrix_apply]; change (domCongr K K φ (single h₀ 1)).coeff x₀ = 1
        have hφ : φ h₀ = x₀ := Prod.ext rfl (by
          change Multiplicative.ofAdd 2 * Multiplicative.ofAdd 1 = _; rw [← ofAdd_add]; rfl)
        rw [domCongr_single, hφ, coeff_single, Finsupp.single_eq_same]
      have hx₂ : charMatrix (charOfDerivation (dgPaperDerivation h₂)) h₀ g₀ = 1 := by
        rw [charMatrix_apply, charOfDerivation_evalPair_pos, coe_dgPaperDerivation]
        change (domCongr K K φ
          (oddCentralDGDerivation deg z (domCongr K K φ.symm (single g₀ 1)))).coeff h₀ = 1
        have hodd : Odd (degVal deg (φ.symm g₀)) := odd_one
        rw [domCongr_single, oddCentralDGDerivation_single,
          ite_eq_left_iff.mpr (fun hn ↦ (hn hodd).elim), domCongr_single]
        have heq_h₀ : φ (φ.symm g₀ * z) = h₀ := Prod.ext
          (by change Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 = _; rw [← ofAdd_add]; rfl)
          (by change Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 *
                ((Multiplicative.ofAdd 1)⁻¹ * 1 * 1) = Multiplicative.ofAdd 1; simp)
        rw [heq_h₀, coeff_single, Finsupp.single_eq_same]
      rw [hc, hx₂, one_mul]
    · intro h hh
      have hc0 : linMatrix e.toAlgEquiv.toLinearMap x₀ h = 0 := by
        rw [linMatrix_apply]; change (domCongr K K φ (single h 1)).coeff x₀ = 0
        rw [domCongr_single, coeff_single, Finsupp.single_eq_of_ne]
        intro heq; apply hh
        have hinv := congrArg φ.symm heq
        rw [MulEquiv.symm_apply_apply] at hinv
        have hsymm_x₀ : φ.symm x₀ = h₀ := Prod.ext rfl (by
          change (Multiplicative.ofAdd (2 : ℤ))⁻¹ * Multiplicative.ofAdd (3 : ℤ) = _
          rw [← ofAdd_neg, ← ofAdd_add]; rfl)
        exact hinv.symm.trans hsymm_x₀
      rw [hc0, zero_mul]
  have hrhs : (∑ᶠ h : G0, charMatrix (charOfDerivation (dgPaperDerivation h₁)) x₀ h *
      linMatrix e.toAlgEquiv.toLinearMap h g₀) = 0 := by
    rw [finsum_eq_single _ h₁_pt]
    · have hx₁ : charMatrix (charOfDerivation (dgPaperDerivation h₁)) x₀ h₁_pt = 0 := by
        rw [charMatrix_apply, charOfDerivation_evalPair_pos, coe_dgPaperDerivation]
        change (oddCentralDGDerivation deg z (single h₁_pt 1)).coeff x₀ = 0
        have hodd : Odd (degVal deg h₁_pt) := odd_one
        rw [oddCentralDGDerivation_single, ite_eq_left_iff.mpr (fun hn ↦ (hn hodd).elim),
          coeff_single, Finsupp.single_eq_of_ne]
        exact fun hc ↦ (by decide : (3 : ℤ) ≠ 1)
          (congrArg (fun p : G0 ↦ Multiplicative.toAdd p.2) hc)
      rw [hx₁, zero_mul]
    · intro h hh
      have hc0 : linMatrix e.toAlgEquiv.toLinearMap h g₀ = 0 := by
        rw [linMatrix_apply]; change (domCongr K K φ (single g₀ 1)).coeff h = 0
        rw [domCongr_single, coeff_single, Finsupp.single_eq_of_ne]
        exact fun heq ↦ hh (heq.trans (Prod.ext rfl (mul_one (Multiplicative.ofAdd (1 : ℤ)))))
      rw [hc0, mul_zero]
  rw [hlhs, hrhs] at heval; exact one_ne_zero heval

end CounterexamplesTheorem32

/-! ### 4. Corollary 3.1 (`Aut(G)` Action on `Γ` and DG-Equivalences) -/

section Corollary31
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- Action of a group homomorphism `φ : G →* G` on `SignedGroup G`: `(ε, g) ↦ (ε, φ g)`. -/
def mapSignedGroup (φ : G →* G) (u : SignedGroup G) : SignedGroup G := (u.1, φ u.2)

@[simp, grind =] theorem mapSignedGroup_fst (φ : G →* G) (u : SignedGroup G) :
    (mapSignedGroup φ u).1 = u.1 := by rfl
@[simp, grind =] theorem mapSignedGroup_snd (φ : G →* G) (u : SignedGroup G) :
    (mapSignedGroup φ u).2 = φ u.2 := by rfl
@[simp, grind =] theorem mapSignedGroup_pos (φ : G →* G) (g : G) :
    mapSignedGroup φ (pos g) = pos (φ g) := Prod.ext rfl rfl
@[simp, grind =] theorem mapSignedGroup_negSign (φ : G →* G) (u : SignedGroup G) :
    mapSignedGroup φ (negSign u) = negSign (mapSignedGroup φ u) := Prod.ext rfl rfl
@[simp] theorem mapSignedGroup_one (φ : G →* G) : mapSignedGroup φ 1 = 1 :=
  Prod.ext rfl (map_one φ)
@[simp] theorem mapSignedGroup_mul (φ : G →* G) (u v : SignedGroup G) :
    mapSignedGroup φ (u * v) = mapSignedGroup φ u * mapSignedGroup φ v :=
  Prod.ext rfl (map_mul φ u.2 v.2)
@[simp] theorem mapSignedGroup_inv (φ : G →* G) (u : SignedGroup G) :
    mapSignedGroup φ u⁻¹ = (mapSignedGroup φ u)⁻¹ :=
  Prod.ext rfl (map_inv φ u.2)

theorem mapSignedGroup_signedDegSign {deg : G →* Multiplicative ℤ} (φ : G →* G)
    (hdeg : ∀ g : G, deg (φ g) = deg g) (v : SignedGroup G) :
    mapSignedGroup φ (signedDegSign deg v) = signedDegSign deg (mapSignedGroup φ v) :=
  Prod.ext (by simp [degVal_def, hdeg]) (map_one φ)

theorem mapSignedGroup_signedSource {deg : G →* Multiplicative ℤ} (φ : G →* G)
    (hdeg : ∀ g : G, deg (φ g) = deg g) (u v : SignedGroup G) :
    mapSignedGroup φ (signedSource deg u v) =
      signedSource deg (mapSignedGroup φ u) (mapSignedGroup φ v) := by
  rw [signedSource_def, signedSource_def, mapSignedGroup_mul, mapSignedGroup_mul,
    mapSignedGroup_inv, mapSignedGroup_signedDegSign φ hdeg]

theorem mapSignedGroup_signedTarget (φ : G →* G) (u v : SignedGroup G) :
    mapSignedGroup φ (signedTarget u v) =
      signedTarget (mapSignedGroup φ u) (mapSignedGroup φ v) := by
  rw [signedTarget_def, signedTarget_def, mapSignedGroup_mul, mapSignedGroup_inv]

/-- Action of a degree-preserving group endomorphism `φ` on objects of `Γ`. -/
def mapGammaObj {deg : G →* Multiplicative ℤ} (φ : G →* G) (a : GammaObj deg) : GammaObj deg :=
  ⟨mapSignedGroup φ a.toSigned⟩

@[simp, grind =] theorem mapGammaObj_toSigned {deg : G →* Multiplicative ℤ} (φ : G →* G)
    (a : GammaObj deg) : (mapGammaObj φ a).toSigned = mapSignedGroup φ a.toSigned := by rfl

/-- Action of a degree-preserving group endomorphism `φ` on morphisms of `Γ`. -/
def mapGammaHom {deg : G →* Multiplicative ℤ} (φ : G →* G) (hdeg : ∀ g : G, deg (φ g) = deg g)
    {a b : GammaObj deg} (f : a ⟶ b) : mapGammaObj φ a ⟶ mapGammaObj φ b :=
  GammaHom.mk (mapSignedGroup φ (GammaHom.val f).1, mapSignedGroup φ (GammaHom.val f).2)
    ((mapSignedGroup_signedSource φ hdeg _ _).symm.trans
      (congrArg (mapSignedGroup φ) f.source_eq))
    ((mapSignedGroup_signedTarget φ _ _).symm.trans (congrArg (mapSignedGroup φ) f.target_eq))

@[simp, grind =] theorem mapGammaHom_val {deg : G →* Multiplicative ℤ} (φ : G →* G)
    (hdeg : ∀ g : G, deg (φ g) = deg g) {a b : GammaObj deg} (f : a ⟶ b) :
    GammaHom.val (mapGammaHom φ hdeg f) =
      (mapSignedGroup φ (GammaHom.val f).1, mapSignedGroup φ (GammaHom.val f).2) := by rfl

/-- Groupoid endofunctor on `Γ` induced by a degree-preserving group endomorphism `φ`. -/
def mapGammaFunctor {deg : G →* Multiplicative ℤ} (φ : G →* G)
    (hdeg : ∀ g : G, deg (φ g) = deg g) : GammaObj deg ⥤ GammaObj deg where
  obj := mapGammaObj φ; map := mapGammaHom φ hdeg
  map_id _ := hom_ext <| Prod.ext rfl (mapSignedGroup_one φ)
  map_comp _ _ := hom_ext <| Prod.ext (by simp [mapSignedGroup_signedDegSign φ hdeg]) (by simp)

/-- Pullback of a locally finite alternating character `χ` along a degree-preserving group
automorphism `φ : G ≃* G`, sending `(u, v)` to `χ(φ(u), φ(v))`. -/
def pullbackAltCharacter {deg : G →* Multiplicative ℤ} (φ : G ≃* G)
    (hdeg : ∀ g : G, deg (φ g) = deg g)
    (χ : LocallyFiniteAltCharacter K deg) : LocallyFiniteAltCharacter K deg where
  toGammaCharacter :=
    { toFun := fun f ↦ χ.toGammaCharacter.toFun ((mapGammaFunctor (φ : G →* G) hdeg).map f)
      map_comp' := fun f g ↦ by
        rw [(mapGammaFunctor (φ : G →* G) hdeg).map_comp, χ.toGammaCharacter.map_comp] }
  locallyFinite' v := by
    let ψ : SignedGroup G ≃ SignedGroup G := Equiv.prodCongr (Equiv.refl _) φ.toEquiv
    refine ((χ.locallyFinite' (ψ v)).preimage ψ.injective.injOn).subset fun u hu ↦ ?_
    change χ.toGammaCharacter.toFun ((mapGammaFunctor (φ : G →* G) hdeg).map
      (gammaHomOfPair deg u v)) ≠ 0 at hu
    rwa [χ.toGammaCharacter.toFun_eq_evalPair] at hu
  alt' u v := by
    change χ.toGammaCharacter.toFun (mapGammaHom (φ : G →* G) hdeg
        (gammaHomOfPair deg (negSign u) v)) =
      -χ.toGammaCharacter.toFun (mapGammaHom (φ : G →* G) hdeg (gammaHomOfPair deg u v)) ∧
      χ.toGammaCharacter.toFun (mapGammaHom (φ : G →* G) hdeg
        (gammaHomOfPair deg u (negSign v))) =
      -χ.toGammaCharacter.toFun (mapGammaHom (φ : G →* G) hdeg (gammaHomOfPair deg u v))
    simp only [χ.toGammaCharacter.toFun_eq_evalPair, mapGammaHom_val, gammaHomOfPair_val,
      mapSignedGroup_negSign, ← LocallyFiniteAltCharacter.evalPair_def,
      χ.evalPair_negSign_left, χ.evalPair_negSign_right, and_self]

@[simp, grind =] theorem pullbackAltCharacter_evalPair {deg : G →* Multiplicative ℤ} (φ : G ≃* G)
    (hdeg : ∀ g : G, deg (φ g) = deg g) (χ : LocallyFiniteAltCharacter K deg)
    (u v : SignedGroup G) :
    (pullbackAltCharacter φ hdeg χ).evalPair u v =
      χ.evalPair (mapSignedGroup (φ : G →* G) u) (mapSignedGroup (φ : G →* G) v) := by
  change χ.toGammaCharacter.toFun (mapGammaHom (φ : G →* G) hdeg (gammaHomOfPair deg u v)) = _
  rw [χ.toGammaCharacter.toFun_eq_evalPair, mapGammaHom_val, gammaHomOfPair_val,
    LocallyFiniteAltCharacter.evalPair_def]

/-- **`Aut(G)` DG-equivalence specialization**: for a degree-preserving group automorphism
`φ : G ≃* G` (`∀ g, deg (φ g) = deg g`), `MonoidAlgebra.domCongr K K φ` lifts to
`TauCeti.DGAlgEquiv h₁ h₂` iff `χ₁(h, g) = χ₂(φ(h), φ(g))` for all `h, g : G`. -/
theorem domCongr_lifts_to_dgAlgEquiv_iff {deg : G →* Multiplicative ℤ}
    {d₁ d₂ : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁)
    (h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂)
    (φ : G ≃* G) (hdeg : ∀ g : G, deg (φ g) = deg g) :
    (∃ e : TauCeti.DGAlgEquiv h₁ h₂, e.toAlgEquiv = MonoidAlgebra.domCongr K K φ) ↔
      ∀ h g : G, (charOfDerivation (dgPaperDerivation h₁)).evalPair (pos h) (pos g) =
        (charOfDerivation (dgPaperDerivation h₂)).evalPair (pos (φ h)) (pos (φ g)) := by
  classical
  let f : MonoidAlgebra K G ≃ₐ[K] MonoidAlgebra K G := MonoidAlgebra.domCongr K K φ
  let χ₁ := charOfDerivation (dgPaperDerivation h₁)
  let χ₂ := charOfDerivation (dgPaperDerivation h₂)
  have hf_grad : ∀ ⦃i : ℤ⦄ ⦃a : MonoidAlgebra K G⦄,
      a ∈ gradeByDeg K deg i → f a ∈ gradeByDeg K deg i := fun {i a} ha ↦ by
    rw [mem_gradeByDeg_iff] at ha ⊢
    intro m hm
    change m ∈ (domCongr K K φ a).coeff.support at hm
    rw [domCongr_support, Finset.mem_map] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    change degVal deg (φ n) = i
    rw [degVal_def, hdeg n, ← degVal_def]; exact ha n hn
  have hlin_lhs (g x : G) :
      (∑ᶠ h : G, linMatrix f.toLinearMap h g * charMatrix χ₂ x h) =
        χ₂.evalPair (pos x) (pos (φ g)) := by
    rw [finsum_eq_single _ (φ g)]
    · rw [linMatrix_apply, charMatrix_apply]
      change (domCongr K K φ (single g 1)).coeff (φ g) * _ = _
      rw [domCongr_single, coeff_single, Finsupp.single_eq_same, one_mul]
    · intro h hh
      have hc0 : linMatrix f.toLinearMap h g = 0 := by
        rw [linMatrix_apply]; change (domCongr K K φ (single g 1)).coeff h = 0
        rw [domCongr_single, coeff_single, Finsupp.single_eq_of_ne hh]
      rw [hc0, zero_mul]
  have hlin_rhs (g x : G) :
      (∑ᶠ h : G, charMatrix χ₁ h g * linMatrix f.toLinearMap x h) =
        χ₁.evalPair (pos (φ.symm x)) (pos g) := by
    rw [finsum_eq_single _ (φ.symm x)]
    · rw [linMatrix_apply, charMatrix_apply]
      change _ * (domCongr K K φ (single (φ.symm x) 1)).coeff x = _
      rw [domCongr_single, φ.apply_symm_apply, coeff_single, Finsupp.single_eq_same, mul_one]
    · intro h hh
      have hc0 : linMatrix f.toLinearMap x h = 0 := by
        rw [linMatrix_apply]; change (domCongr K K φ (single h 1)).coeff x = 0
        rw [domCongr_single, coeff_single,
          Finsupp.single_eq_of_ne (fun heq ↦ hh (φ.eq_symm_apply.mpr heq.symm))]
      rw [hc0, mul_zero]
  refine ⟨fun ⟨e, hef⟩ h g ↦ ?_, fun hchar ↦ ?_⟩
  · have heq := ((dgAlgEquivEquivGradedAut h₁ h₂) e).2.2 g (φ h)
    rw [dgAlgEquivEquivGradedAut_apply_coe, hef] at heq
    have hr := hlin_rhs g (φ h); rw [φ.symm_apply_apply] at hr
    exact hr.symm.trans (heq.symm.trans (hlin_lhs g (φ h)))
  · refine ⟨dgAlgEquivOfGradedAutAndEquality h₁ h₂ f hf_grad fun g x ↦ ?_, rfl⟩
    rw [hlin_lhs, hlin_rhs, hchar (φ.symm x) g, φ.apply_symm_apply]

/-- `Aut(G)` DG-equivalence criterion on all signed pairs `(u, v) ∈ ±G × ±G`. -/
theorem domCongr_lifts_to_dgAlgEquiv_iff_evalPair {deg : G →* Multiplicative ℤ}
    {d₁ d₂ : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (h₁ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₁)
    (h₂ : TauCeti.IsDGAlgebra (gradeByDeg K deg) d₂)
    (φ : G ≃* G) (hdeg : ∀ g : G, deg (φ g) = deg g) :
    (∃ e : TauCeti.DGAlgEquiv h₁ h₂, e.toAlgEquiv = MonoidAlgebra.domCongr K K φ) ↔
      ∀ u v : SignedGroup G, (charOfDerivation (dgPaperDerivation h₁)).evalPair u v =
        (charOfDerivation (dgPaperDerivation h₂)).evalPair (u.1, φ u.2) (v.1, φ v.2) := by
  rw [domCongr_lifts_to_dgAlgEquiv_iff h₁ h₂ φ hdeg]
  refine ⟨fun h u v ↦ ?_, fun h a g ↦ h (pos a) (pos g)⟩
  rw [(charOfDerivation (dgPaperDerivation h₁)).evalPair_eq_smul_pos,
    (charOfDerivation (dgPaperDerivation h₂)).evalPair_eq_smul_pos, h u.2 v.2]

end Corollary31

end Papers.arxiv_2503_21784

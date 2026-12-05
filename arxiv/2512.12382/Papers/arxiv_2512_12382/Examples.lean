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

public import Papers.arxiv_2512_12382.SpectralBarronSpace
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.RepresentationTheory.SU2.Exhaustion

/-!
# Concrete Examples of Spectral Barron Spaces on `𝕋` and `SU(2)`

This module formalizes the two concrete examples in Subsection 3.1 of Yaogan Mensah and Isiaka
Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*
(`arXiv:2512.12382v4`): Example 3.2 on the one-dimensional torus `𝕋` and Example 3.3 on the
special unitary group `SU(2)`.

## Main definitions

* `Papers.arxiv_2512_12382.TorusGroup`: abbreviation for `Multiplicative (AddCircle (1 : ℝ))`.
* `Papers.arxiv_2512_12382.torusIndexEquiv`: canonical identification of the Peter--Weyl matrix
  coefficient index type of `TauCeti.fourierIrrepModel (1 : ℝ)` with `ℤ`.
* `Papers.arxiv_2512_12382.su2IrrepModel`: canonical `ℕ`-indexed unitary irreducible
  representation model of `TauCeti.SU2` obtained by unitarizing `TauCeti.SU2.symPowerModel d`.

## Main statements

* `Papers.arxiv_2512_12382.fourierCoeffBasis_torus`: on `𝕋 = Multiplicative (AddCircle (1 : ℝ))`,
  the `(0, 0)`-th Fourier coefficient is `∫ x, fourier (-n) (Multiplicative.toAdd x) • f x`.
* `Papers.arxiv_2512_12382.memSpectralBarronSpace_torus_iff` and
  `Papers.arxiv_2512_12382.norm_spectralBarronSpace_torus`: characterization and norm formula
  `‖f‖ = ∑' n : ℤ, barronWeight γ s n * ‖fourierCoeffBasis f.toLp (fourierIrrepModel 1 n) 0 0‖`
  on the torus.
* `Papers.arxiv_2512_12382.isIrrepSkeleton_su2IrrepModel`,
  `Papers.arxiv_2512_12382.memSpectralBarronSpace_su2_iff`, and
  `Papers.arxiv_2512_12382.norm_spectralBarronSpace_su2`: skeleton property, membership
  characterization, and explicit norm formula
  `‖f‖ = ∑' d : ℕ, (d + 1) * barronWeight γ s d * ∑ i, ∑ j, ‖fourierCoeffBasis f.toLp ... j i‖`
  on `SU(2) = TauCeti.SU2`.

## Source correspondence

Formalizes Subsection 3.1 (Example 3.2, lines 230--240, and Example 3.3, lines 242--278) of
`Spectral_Barron_space_Assiamoua.tex`.

## References

* Y. Mensah, I. Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*,
  arXiv:2512.12382v4 (2026).
-/

public section

namespace Papers.arxiv_2512_12382

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

local instance instNeZeroIrrepModelDimExamples {𝕜 G : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] (m : TauCeti.IrrepModel 𝕜 G) : NeZero m.dim :=
  ⟨m.dim_pos.ne'⟩

/-! ### Subsection 3.1, Example 3.2: Spectral Barron spaces on the torus `𝕋` -/

section TorusExample

/-- Abbreviation for the one-dimensional torus `𝕋 = Multiplicative (AddCircle (1 : ℝ))`. -/
abbrev TorusGroup : Type := Multiplicative (AddCircle (1 : ℝ))

/-- Canonical equivalence between `ℤ` and the matrix-coefficient index type of the Fourier
representation skeleton `TauCeti.fourierIrrepModel (1 : ℝ)`. -/
noncomputable def torusIndexEquiv :
    ℤ ≃ Σ n : ℤ,
      Fin (TauCeti.fourierIrrepModel (1 : ℝ) n).dim ×
        Fin (TauCeti.fourierIrrepModel (1 : ℝ) n).dim where
  toFun n := ⟨n, 0, 0⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨n, i, j⟩
    have hsub : Subsingleton (Fin (TauCeti.fourierIrrepModel (1 : ℝ) n).dim) :=
      (finCongr (TauCeti.fourierIrrepModel_dim (1 : ℝ) n)).subsingleton
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    rfl

@[simp]
theorem torusIndexEquiv_apply (n : ℤ) : torusIndexEquiv n = ⟨n, 0, 0⟩ := by
  unfold torusIndexEquiv
  rfl

@[simp]
theorem torusIndexEquiv_symm_apply
    (x : Σ n : ℤ,
      Fin (TauCeti.fourierIrrepModel (1 : ℝ) n).dim ×
        Fin (TauCeti.fourierIrrepModel (1 : ℝ) n).dim) :
    torusIndexEquiv.symm x = x.1 := by
  unfold torusIndexEquiv
  rfl

/-- Every unitary irreducible representation model in `TauCeti.fourierIrrepModel (1 : ℝ)` is
one-dimensional. -/
theorem fourierIrrepModel_one_dim (n : ℤ) :
    (TauCeti.fourierIrrepModel (1 : ℝ) n).dim = 1 :=
  TauCeti.fourierIrrepModel_dim (1 : ℝ) n

/-- Explicit character integral formula for the `n`-th Fourier coefficient of `f ∈ L¹(𝕋, A)`
with respect to `TauCeti.fourierIrrepModel (1 : ℝ)`. -/
theorem fourierCoeffBasis_torus {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb TorusGroup)) (n : ℤ) :
    fourierCoeffBasis f (TauCeti.fourierIrrepModel (1 : ℝ) n) 0 0 =
      ∫ x : TorusGroup,
        fourier (-n) (Multiplicative.toAdd x) • f x ∂(TauCeti.haarProb TorusGroup) := by
  rw [fourierCoeffBasis_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.fourierIrrepModel_rep_apply (1 : ℝ) n x, inner_smul_left]
  have hunit :
      ⟪(TauCeti.fourierIrrepModel (1 : ℝ) n).basis 0,
        (TauCeti.fourierIrrepModel (1 : ℝ) n).basis 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ((TauCeti.fourierIrrepModel (1 : ℝ) n).basis).norm_eq_one]
    simp
  rw [hunit, mul_one, ← fourier_neg]

/-- Membership characterization for the spectral Barron space `𝔅^s_γ(𝕋, A)` on the torus. -/
theorem memSpectralBarronSpace_torus_iff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (γ : ℤ → ℝ) (s : ℝ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb TorusGroup)) :
    MemSpectralBarronSpace (TauCeti.fourierIrrepModel (1 : ℝ)) γ s f ↔
      Summable fun n : ℤ ↦
        barronWeight γ s n *
          ‖fourierCoeffBasis f (TauCeti.fourierIrrepModel (1 : ℝ) n) 0 0‖ := by
  rw [memSpectralBarronSpace_iff_summable, ← torusIndexEquiv.summable_iff]
  refine summable_congr fun n ↦ ?_
  dsimp only [torusIndexEquiv]
  simp

/-- Explicit norm formula for `f ∈ 𝔅^s_γ(𝕋, A)`:
`‖f‖ = ∑' n : ℤ, barronWeight γ s n * ‖fourierCoeffBasis f.toLp (fourierIrrepModel 1 n) 0 0‖`. -/
theorem norm_spectralBarronSpace_torus {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] {γ : ℤ → ℝ} {s : ℝ}
    (f : SpectralBarronSpace (TauCeti.fourierIrrepModel (1 : ℝ)) γ s A) :
    ‖f‖ =
      ∑' n : ℤ,
        barronWeight γ s n *
          ‖fourierCoeffBasis f.toLp (TauCeti.fourierIrrepModel (1 : ℝ) n) 0 0‖ := by
  rw [SpectralBarronSpace.norm_eq_tsum, ← torusIndexEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [torusIndexEquiv]
  simp

end TorusExample

/-! ### Subsection 3.1, Example 3.3: Spectral Barron spaces on `SU(2)` -/

section SU2Example

/-- Canonical `ℕ`-indexed unitary irreducible representation model of `SU(2)` for spin `l = d / 2`,
constructed by unitarizing `TauCeti.SU2.symPowerModel d` on `EuclideanSpace ℂ (Fin (d + 1))`. -/
noncomputable def su2IrrepModel (d : ℕ) : TauCeti.IrrepModel ℂ TauCeti.SU2 :=
  let hunit :=
    ContRepresentation.exists_isUnitary_congr
      (TauCeti.SU2.symPowerModel d) (TauCeti.SU2.continuous_symPowerModel d)
  { dim := d + 1
    rep := ContinuousLinearEquiv.congr hunit.choose (TauCeti.SU2.symPowerModel d)
    continuous_rep :=
      ContinuousLinearEquiv.continuous_congr hunit.choose (TauCeti.SU2.continuous_symPowerModel d)
    isUnitary := hunit.choose_spec
    isIrreducible :=
      ContinuousLinearEquiv.isIrreducible_congr hunit.choose
        (TauCeti.SU2.isIrreducible_symPowerModel d) }

/-- For spin `l = d / 2` (`d : ℕ`), the `d`-th unitary irreducible model `su2IrrepModel d` of
`SU(2)` has dimension `2l + 1 = d + 1`. -/
@[simp]
theorem su2IrrepModel_dim_eq (d : ℕ) : (su2IrrepModel d).dim = d + 1 := by
  unfold su2IrrepModel
  rfl

/-- The underlying `ℂ[SU(2)]`-representation of `su2IrrepModel d` is equivalent to
`TauCeti.SU2.symPower d`. -/
theorem nonempty_equiv_su2IrrepModel (d : ℕ) :
    Nonempty ((TauCeti.SU2.symPower d).Equiv (su2IrrepModel d).rep.toRepresentation) := by
  let e := (ContRepresentation.exists_isUnitary_congr
    (TauCeti.SU2.symPowerModel d) (TauCeti.SU2.continuous_symPowerModel d)).choose
  have hrep : (su2IrrepModel d).rep =
      ContinuousLinearEquiv.congr e (TauCeti.SU2.symPowerModel d) := by
    unfold su2IrrepModel; rfl
  obtain ⟨φ⟩ := ContRepresentation.nonempty_equiv_iff.mp
    ⟨(TauCeti.SU2.symPowerModel d).congrEquiv e⟩
  exact ⟨(TauCeti.SU2.symPowerModelEquiv d).trans (hrep ▸ φ)⟩

/-- Exhaustive unitary irreducible skeleton property for `(su2IrrepModel d)_{d ∈ ℕ}` on `SU(2)`. -/
theorem isIrrepSkeleton_su2IrrepModel : TauCeti.IsIrrepSkeleton su2IrrepModel where
  pairwise_isEmpty_equiv m n hmn :=
    ⟨fun φ ↦ hmn <| (TauCeti.SU2.nonempty_equiv_symPower_iff m n).mp <| by
      obtain ⟨ψm⟩ := nonempty_equiv_su2IrrepModel m
      obtain ⟨ψn⟩ := nonempty_equiv_su2IrrepModel n
      obtain ⟨φ'⟩ := ContRepresentation.nonempty_equiv_iff.mp ⟨φ⟩
      exact ⟨ψm.trans (φ'.trans ψn.symm)⟩⟩
  exists_congr_eq n π hπ hu hirr := by
    obtain ⟨d, ⟨φ⟩⟩ := TauCeti.SU2.exists_nonempty_equiv_symPower π hπ hirr
    obtain ⟨ψd⟩ := nonempty_equiv_su2IrrepModel d
    obtain ⟨ξ⟩ := ContRepresentation.nonempty_equiv_iff.mpr ⟨φ.symm.trans ψd⟩
    obtain ⟨e, he⟩ := ContRepresentation.exists_linearIsometryEquiv_congr_eq hu
      (su2IrrepModel d).isUnitary hirr ξ
    exact ⟨d, e, he⟩

private noncomputable def su2IndexEquiv :
    (Σ d : ℕ, Fin (d + 1) × Fin (d + 1)) ≃
      (Σ d : ℕ, Fin (su2IrrepModel d).dim × Fin (su2IrrepModel d).dim) where
  toFun x :=
    ⟨x.1,
      (finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.1,
      (finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.2⟩
  invFun x :=
    ⟨x.1,
      finCongr (su2IrrepModel_dim_eq x.1) x.2.1,
      finCongr (su2IrrepModel_dim_eq x.1) x.2.2⟩
  left_inv x := by
    rcases x with ⟨d, j, i⟩
    simp
  right_inv x := by
    rcases x with ⟨d, j, i⟩
    simp

private theorem summable_sigma_fintype_of_nonneg {β : ℕ → Type*} [∀ d, Fintype (β d)]
    {g : (Σ d : ℕ, β d) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    Summable g ↔ Summable fun d : ℕ ↦ ∑ p : β d, g ⟨d, p⟩ := by
  refine ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩
  · refine summable_of_sum_le (c := ∑' x, g x)
        (fun d ↦ Finset.sum_nonneg fun p _ ↦ hg _) fun T ↦ ?_
    rw [← Finset.sum_sigma]
    exact hsum.sum_le_tsum _ fun x _ ↦ hg x
  · refine summable_of_sum_le (c := ∑' d : ℕ, ∑ p : β d, g ⟨d, p⟩) hg fun S ↦ ?_
    classical
    let T : Finset ℕ := S.image Sigma.fst
    have hsub : S ⊆ T.sigma fun _ ↦ Finset.univ := by
      intro x hx
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    calc
      ∑ x ∈ S, g x ≤ ∑ x ∈ T.sigma fun _ ↦ Finset.univ, g x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hg x
      _ = ∑ d ∈ T, ∑ p : β d, g ⟨d, p⟩ := Finset.sum_sigma _ _ _
      _ ≤ ∑' d : ℕ, ∑ p : β d, g ⟨d, p⟩ :=
        hsum.sum_le_tsum T fun d _ ↦ Finset.sum_nonneg fun p _ ↦ hg _

/-- Membership characterization for the spectral Barron space `𝔅^s_γ(SU(2), A)`. -/
theorem memSpectralBarronSpace_su2_iff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (γ : ℕ → ℝ) (s : ℝ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb TauCeti.SU2)) :
    MemSpectralBarronSpace su2IrrepModel γ s f ↔
      Summable fun d : ℕ ↦
        ((d + 1 : ℕ) : ℝ) * barronWeight γ s d *
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            ‖fourierCoeffBasis f (su2IrrepModel d)
              ((finCongr (su2IrrepModel_dim_eq d)).symm j)
              ((finCongr (su2IrrepModel_dim_eq d)).symm i)‖ := by
  rw [memSpectralBarronSpace_iff_summable, ← su2IndexEquiv.summable_iff]
  have hterm :
      ((fun x : Σ d : ℕ, Fin (su2IrrepModel d).dim × Fin (su2IrrepModel d).dim ↦
        ((su2IrrepModel x.1).dim : ℝ) * barronWeight γ s x.1 *
          ‖fourierCoeffBasis f (su2IrrepModel x.1) x.2.1 x.2.2‖) ∘
        su2IndexEquiv) =
      fun x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1) ↦
        ((x.1 + 1 : ℕ) : ℝ) * barronWeight γ s x.1 *
          ‖fourierCoeffBasis f (su2IrrepModel x.1)
            ((finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.1)
            ((finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.2)‖ := by
    ext ⟨d, j, i⟩
    simp only [Function.comp_apply, su2IndexEquiv, Equiv.coe_fn_mk, su2IrrepModel_dim_eq]
  rw [hterm, summable_sigma_fintype_of_nonneg
      (fun x ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s x.1).le)
        (norm_nonneg _))]
  refine summable_congr fun d ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

/-- Explicit norm formula for `f ∈ 𝔅^s_γ(SU(2), A)`:
`‖f‖ = ∑' d : ℕ, (d + 1) * barronWeight γ s d * ∑ i, ∑ j, ‖fourierCoeffBasis f.toLp ... j i‖`. -/
theorem norm_spectralBarronSpace_su2 {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] {γ : ℕ → ℝ} {s : ℝ}
    (f : SpectralBarronSpace su2IrrepModel γ s A) :
    ‖f‖ =
      ∑' d : ℕ,
        ((d + 1 : ℕ) : ℝ) * barronWeight γ s d *
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            ‖fourierCoeffBasis f.toLp (su2IrrepModel d)
              ((finCongr (su2IrrepModel_dim_eq d)).symm j)
              ((finCongr (su2IrrepModel_dim_eq d)).symm i)‖ := by
  rw [SpectralBarronSpace.norm_eq_tsum, ← su2IndexEquiv.tsum_eq]
  have hfp :
      Summable fun x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1) ↦
        ((x.1 + 1 : ℕ) : ℝ) * barronWeight γ s x.1 *
          ‖fourierCoeffBasis f.toLp (su2IrrepModel x.1)
            ((finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.1)
            ((finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.2)‖ := by
    have hp := (memSpectralBarronSpace_iff_summable
      su2IrrepModel γ s f.toLp).mp f.property
    rw [← su2IndexEquiv.summable_iff] at hp
    refine hp.congr fun ⟨d, j, i⟩ ↦ ?_
    simp only [Function.comp_apply, su2IndexEquiv, Equiv.coe_fn_mk, su2IrrepModel_dim_eq]
  have hterm :
      (fun x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1) ↦
        ((su2IrrepModel (su2IndexEquiv x).1).dim : ℝ) *
          barronWeight γ s (su2IndexEquiv x).1 *
          ‖fourierCoeffBasis f.toLp (su2IrrepModel (su2IndexEquiv x).1)
            (su2IndexEquiv x).2.1 (su2IndexEquiv x).2.2‖) =
      fun x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1) ↦
        ((x.1 + 1 : ℕ) : ℝ) * barronWeight γ s x.1 *
          ‖fourierCoeffBasis f.toLp (su2IrrepModel x.1)
            ((finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.1)
            ((finCongr (su2IrrepModel_dim_eq x.1)).symm x.2.2)‖ := by
    ext ⟨d, j, i⟩
    simp only [su2IndexEquiv, Equiv.coe_fn_mk, su2IrrepModel_dim_eq]
  rw [hterm, hfp.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun d ↦ ?_
  dsimp only
  rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

end SU2Example

end Papers.arxiv_2512_12382
